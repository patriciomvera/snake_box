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
    let pair : Nat × Nat := if page<107 then (if page<53 then (if page<26 then (if page<13 then (if page<6 then (if page<3 then (if page<1 then (0x1b331a101fc0321204311100807380c032f8501eb04400c307f090107201f0c0303c0082418040301e32d2f32fb0208018620090809160c0303c008291304032d32cf020238446012020807290c04019d5b2eab02bb552b4020080501c3041910040401f630b61a1601901a160f11090601f630e601c0160a09070f0803019d5b30e6018040160a10010e0a035b30fd03d9111403081113090436f21c25030503c520020518031d0704042a030612040602e933c6710704040801020c0a031b02a201d920010f040b0803048632a9640a0c0614070432a60304190c050b070436fb182403090309070201b5030903211808080804080b025b33a10401a4040c030306090203ad04030c3d050303b1010703ad0403113805032f8d02b449082f290824080336ee04350305040321140321060336f22d0803041d06032d329401cd01c007110f100803070710140e0301b55b34ed1112130b0d080302bd33d2205b39050407140d0f1124060401d50a0c1a04042d33cf0180220d2506053793010603d5010603d1010603cd010603c9010603c5010603c020020501d729120e051006040a100f050c010e050b050804030d010205020034e801012eef02cb261909081f018d08010183010131ba1f200908703c070103a938040321050130a303b357201d050133d001801a03010c0401d70a07070c0415090108019f1009172107080d09012eef02ea40019104022eef03aa08018904021001d11b010209040c080101c0201c030905011868601807090305073f01050c01308801841f1805010218215f210711040e0137a401025b200183051305020402040300,603) else (if page<2 then (0x33c618474004023c0102039d300c03240502328c08670303202002021c010201e531ca01fc0d32602024080334e8251c03140502300103101002020c010233d42001970303380103180103080802020404020132a77c0460070950070232d357204039050532d3774029040601bd01cf020f10010e070301cf140d030531b8297e180406018732ff020832a701e0020701a70a0e0208050435bb01072d33d901e010010707070301e007090b040401bd01d71a030501d709110a0441060201d7190b04033e060204872f8503b3231d143c070203d92fcc018d305001840c1108052d329c018d3001cf051c010e11300b0236d7032404282506023484671040392f060333c609073048070a070b0d120e0c0304872f8603b240280504049d2ebc03ee100f21071907210a0201c0300f031e0502318a018040200404318a0180411f040433d44017091805032d02a530e62f1008396008042eea1b02bb166a40200704028f01cc31d21d192a06082f2011100c0301cc30b6301f30102110300f050410080e03715b30e61f30102140200907180c0203b1030809270503070a022a0a0903090803378a042503041404081d0705032eab028b30027e4f0908100904019d0c40030d03150702018732e718686018070908072e130c02028d432eac02eb064238080f111f0b03019c31e128561107020f08210a0401c0201807040302b3019f2139040402b301c0201906050336e31c03112702021108022f32ff55018b100807320f090203c4041c19040303c8041c09100c03050800,570) else (0x1fc030309040204b52ebc1c03a90188050301c11628030332c202e901bd022605032eef02b33d0183201f0603028f2d33c60c0401a10604378a09200304180d04081d0b060301b632f5306e3a0504019f2138030433b101b7071921050401c020020501c11f1807040301e118060303338d03d8380319010408080231881f1c0445572907080201872d02a52d32a8045c350803378a010603c0010603bc042510040331863b040801991c0c030c090101c020100f04030c25110709030c0309090101e02f32a5570801910843080201e01008073c05023801022f8503b3241804031d2b08022020020218010230010310100202329601c03f100c050208010231c604172107018806033c01031c01030c01032f8502b301e11e080408070136e6052b1421050203db2fb103a310542018070201bb061a24040333ad01cf111c03110602110e050c140b0d070231880180043d3b080c070230a40482120e15050333ad01cf111c03050401e32d339b0f090c010b204f200908100102090812021b02bb1601b119100f07035b33ab5b680315101408040f151b03061806052d592d30d102e91008490f09270a0710030c100330fa01b60c36070901060809030a09080305039b3a080715030507080106010133d973450107071f070230da38780828071107190904049d329c0204081f10200a0710160c02019d5b30e601801f280f0a1001150b0202a101a9480107100313080233db01d71c050730060333fb01b6014107100f0702019d31a801e802080707090f09031c0f140d07080705050900,578))) else (if page<4 then (0x2d5a34ce1807020f083009025b01f72f8502b301801f192808032f8502b301804020050332b102b121780e0a100f11090334a93741080709100f0809270b02018903ab30fe780708190f080a260b023192743b1804042ffd01f90f09100f060432c51b03cd0214100807191f0a0236e605300f1c050233fb300801c7040301af0848030301cf210b042005035a33de205137050434a601b730030401c02702045b01f631d10f0907061a60090631e121380718081807035b019d329b7c040401f83291473f040401b5019d32d8073811060301b5019d32df38030e060308130908040332c701af49030434ab0186020535aa0742030401af1138030402a301af1237040402a338284f41050501c03008030401c1300707040336f22d0b0418050238019f09100f0505018732ff38019f09110e0821090331861f1c0401a11c0603019d5b30e672020c2f1808071a0b0302e9019d32d40c10200a1708032f8502bb01c106191006036001900f0918200605262f2b3d1008081b06010502010f0e0302bb01af14030602bb01c0031d04054601dd1801c016020807090f0a02318a0180610304318a7b085e18050320401f09080f11110803019f1031030501af11200110050301c0011f030501c10619030502e9019d32d11f110f07030710010e0c02019f1c44030334e82002042d018834a50183110709170804019f300c24040334e825020432ff506b20051f060303c51b0c030333ad01c31821040401c0201c03040e3103060f0903070301e11c02041c0e1b010205033a03d61a02010c0c050800,579) else (if page<5 then (0x1e32d01f72f850494120507080201c00116220403019901020b370418070301c0011f18040436e3380505120106070204872f8503ea0c38050336f60c142404032d3488716c020a070c0803028e34e8072218030603028e34e82021010204070237820c2c0202050236ff201803030114070101f931881f1c044537070402a5328804082f202907022f9002f8041f14240f1a080231884f350704323b070331884f350704311b21080331880180043706050631880180043c011f011b080902028e02a53288045a02010306120107130d0101b55b01f72f8502eb0181460703019d31a901eb030307071002120a012eef02b35d234f08092208020601900a060107010612210a02318a01800858180a0602328a5d030117010207080201db100e01020304070201c00f020501c30c111f040301c02f1003110501328804018303024001023001022f85028b01ff0a07100b07020801020410020133cd0411076e18020242090201b434bd0265020c360301230a0236da0107038c182904061e0602019c0b0c2a0401090218090231bc03ea340d040f060301b63086039f4b231e040609150a0235a6172a04060e10070231b47e020c551b0c070201e32fda01c4040810030c1009380206083017080a0710010b1602623707071a1a02040121020f0c010201f72f8502b3206001870702319368184057050232f7080f41073f4907022d2f33f1026319060401a70a0707020f060334b30198020535b219010e04032d30eb01e8480e010938481007080c0301e0100b0404032d32cf01806022050433d1700c060138060232d10180700c0606060301d709100f0533060231863b0410018c050301a01818030433ef0f020634e24f01190f08300c050900,638) else (0x38c044106090c0602038c0441060e07060236da250335040303ad0403082d050301c708111c04033191247428251a0a070808030b0201bb061a22040301bb061f1d04032c3b7907180d011b0102180b0133d160100309062f070236de241a03140916070101c0201c0304039538040612030315080131b8019f181804030189018734c8020606171108033001cf12120c30060201e0130c032d050232fd28580f2005032008781f040301b718082804022e2d33af01be061427070201f92f8503ea0921050301c10e1203032f8502d80192200a1e06022d35b0090718081117080236d70711112e05032d33fb01b7030533fb420273040533f930018601300504182018030301c0012003043696010810570a4f270a0e070334b3774903042d35ae45030401c038020401b72819030435b2350408040436a05f210707050301c039020401f1070106040301b22317030401c12614041005022d5a33d118630b11073a090336ef11070729050301b501cb318a3e126e1921080301b55b01f72f8502eb0188210704019f22020501b70a2003040187339d021c124e041b070a190b04019f30020501b718020533b101be11030501c00f1217040336de24190a0404019b1c0c1904010512080304b52ebb03a62504182a021311100b0302ff30f93101970405019f1838030401c02f020401c12e020432f003f63018040432f004b7020504a80f07090714050700,525)))) else (if page<9 then (if page<7 then (0x30e003a64107111017070433df01f8020501c01f020501885b34ed0208070811080330fc019008292f050402850804032d050403860d010219060707052d33b1280201c60f24041109042d31ba01ee0280112c040704048631d97b0507370208080336960a3e050c270a0704048631d8180841270b1e10090502e9019d32e0091b0c07020107070b0202a301af301a040331a93001873a04042d33f901df12080624070101892c31bb03bf0c0427091206010608110823100101af302003032d33f901df120e050301c01f19030430fc0190085808070321080101c0011f1807126207024001022d33a901f807213306022d33d901f0080724060220010232a96e0c090402080102042002010c038408020b171e0703028f2d33cf67090c060f0805028f2d33cf67090c0606090301130c0236da28020603a024020636fa0819040605035b33e608103118071108081c0401050e1f1001318604374504082f202109022d01f931866f1c042c251c0902019d5b30e672020c2f1808071a0b02318a018008391f1806024330df7a064021060331850185241802021c0401170a022ed302a7287a0204183708110a03019d5b30e672020c2f180f0a0a0302a52fc201c41c1f0938040408301f09080e0302eb33ec03300c0a0604049d329c0204081f28110107100b02318a018040200f05035c02fd31d9780f19170a08044330df7a02040858010e0903328a260e0c170505019d5b2e8f02be01991004030702080f1008110f0401e233c90201b3080a0707042d35aa080907110f0b0607091b0c01318a01801f221622060230fa2837202011103f0a07110b02048631d978080c0427110709011a0c0136de180c0c2c050201e32d31ab01ff0907311f180d0b200c0336e313090314050301bb140c240402000636eb3c0204038c0c350c031018050800,675) else (if page<8 then (0x10038c1c09031904062d09012e019d31a93030081878080230b71b02ff4c0601080938090201f730cf0180103137060230a402cd0184010809182008022f853f02fc03053192740c2f04040c0c041804032d33a4028408384f010207180a04030c0c150705032d33b12801c80f190b0419090231f3010501cb31a930302067060331d91719120e47190711090231f3207003032ee901ef38280180081007110f1809080d024331d9021c1f061a0a072b0a0101805b150c030917070236e6240c14040236da301d0328050103ad30ce3017100801a0070201b5019d2f8603b3271632070231b801800838040331b8018002052eef02b33d4304052eef02b35d2337092f0702019d2f8602d3370709212027090331b8018037030432f003e70718040401b52eef03da101805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09030714040b0d05032f8502a20191430c050334e8070a072005021f01402830050332f003a641071424060304872ee903f6102005032f8502b301804017050331b80180400116050301b72808180402029059019d31e170030c21070f110b0230a302a34d4b2830060334970807110f050201c11e02042e33e77c0417050401ef010701bd2001b61a080712070301b5019d32b926013007030e0902338d2020600a0608070230a402f10179300503019d30f12030501f08191f062b0b0331d601ea6901af040402a301af30030401da071f0304030702021b050401d6030710080719070332c7600187030401892d31ba03a6410738070401018802d02eea02e906374808300a0432fd28580827050434c21008311f11060602d031ef2a1f200709072009042d31ba03a64107111017110724050c00,632) else (0x31924f1015033818070202e833f21c070403028e33d1019c0211050201b52d33d004019405042d31d101f807113057070401e12d34cc1c09050333d1220278040f060236de010503941d07030336da1c09030436e31804030c050202e8338e10402015010b07090201d70910010806060201b55b33e7600102250b04440a0101e0100807040301d709100b040341070101e133844043210502101002021801030c0c04090403080802021c01030c010304040202349511020240050136e3080403040333d9770d060121060203a4180403113f06012ebb02a7287c0408100f30090233d23037030301cc31b850121806082f080331e231280718050335c103023b11201720080234a2200840381f060231865b20083d1b0602318a018008381705025b02a531860180044209070332b206083809020c070201f92f8502b301804f050333d4371803032f8502b30180400f0503318c0180082f1008083c0801432d32900a1e37210702328908182f2108103b08012ebb02a728018008100f3005370a0131ef40412536050104872f8602e940412806022fac028c183f1811401808330a0131b87a060859050201f92f8503b337040303db31d45b09082f2a07023293441b12040233ce06084f04035a31952020210f30070333ce010631b87a064017050304b430fe68100708190f080a0a0231b86f0b0e1f3109070204872f8602e940040431b837202069013207012e32d650121e37200b310901038c0c090329050436f2010603a4101904062d050700,561))) else (if page<11 then (if page<10 then (0x1c038020401e018060111050102d75028060105040612100a014d0e25020502020f03100a02338c048a020f07050407050e0a011001d0100e04061001d01707010504060a0901019d020849040301c020100f0402019f213e030301c0201e030301c030020401e0100e010905012c040802051d04070101b1020e020d053c07020291022e0208050501e102060205051c070230b630024e304f0504081002120c0301f9010e0918201207050201de020e020d0504080210260201c601090608030d0f0b1024020206110031c204052801c3050104872eea1c03a9019c05012d30fc02b3423e0193060133d903284c0d670601018701e132f6106c0c0b070202ba33d153080902610701048931e1042d0403048931a6600c2f050231865b20081c0503318601800c131c050235a9083851040335d5404504080f5c070132f326020c670953070102b343020402db1b3d41040201b632fc20401822060232df02db1642281906022602b31842040402f63d380952050101b42d5a2f338c08403d06510a01338e08085428050202ba33bd145324050236da180409035006012e2d30fc03b3040531d7010830fc02eb0642040531d702eb06043e3806064f090133a31812025a18040849090136da15020433af01fc0c181b4d0c070436de08020536e303090318050236e6090310040336e31309030805022d34a30185080220024808015a2e2d3284141101f807031e17780c022d34aa040183012806022d34b2042054111f070236da0105038c0c020435a60b010c040336da1104031c050235a90838601844050700,585) else (0x1c0201801060f020808001e01030e0103060240030102a301c11e19072206013e01030e0103060220030101c0032c03041001e107070907120701300102100102180802021e0103060210030101c02018030401e10e0907050d06013801020801023e01031e01030e020803010401011e0102300103101002020e02020133fe1903050741060231a93001801030080721080231d802d10188011c0c301108022d338b1f20080199100f09090201892d01b3019d32d2171f0f0306081f0c0335b10a130507300f0201070a0002de062310050a060202e30f0e100b05035b32fb01c0100807120e1308070b0202d219200704130603334001be11290705190b09041009020423050602eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f0080601410501060c040c020d0405060711100503073b1630120102d24010280601050406220a0101b7390203082058680808060107120f0b0201c0300807040230030606040201c0300e030301c038020401f0080601210501038f040c0c06160601050406090c0201c02502180819060101c0201807040201b7291b04040201c0201e0111060600,460)) else (if page<12 then (0x31b84140104628060334a9780a021c172107042d33af01bb250405339e4906018022050501c020020501c11f18030402bf01c3290c07090604018a45181e051306055a03dd07050407060301b70a38030402b301c0020602cf0408165a10080e0220190b04517f050c1106060301b90739030501c01920040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c060131d902d2019718083006025b019d2f8603a32f3f060330e002cb20510f0729070230a102bb01c00f210503019d5a2eac02bb01c0160605019d31c101af12150a10070336d70f091f1a0f0f070201c0011f030532dc01c0160a10010e070201af141d1003050302eb3487290c1001020c0802019d5a30e7754b160a1005090332dc01cf0220040a060201895b30fc02cd1e064218031c073a0708090f010a290609060516070201c020100f0306060101ac29040803041d070230e6018040201014060202eb33ef0c21160a0903130903019f28082104045b32dd4f0a1109041226310a0501c020020501c11f10030432ac3050018404090f0f080330e601c02011040435ad1c7f0908012f010e090301c02011040a05060201c0201f030401c030020501e0100f030204060101e0100f0603050101b532f10c284c1b0750080233fe100711040330a403ad020c1f17020f080332f70187170305348707070a040433fe01075b33b601a01704062c5b32ff01e00e0208073f090234b37e3a0107071f0702028f2eef03b340041d1716080231a2183f0a072a2e170a1e0a0301c0011f18040401c0211707040301c01722060f02080700,594) else (0x2d33a95001a807210f20080333ae297738040433ae2901882718050331bc03f02e11040435ad7e12070920060f080301af12020501c0013003042d33a95001af111001200e0903634f2907050906035b34ab0801c0040401a70e23030501af30020607051c0f081106044e2b0190030501c030020501c1010633c6404510052f0605019f0e2c030534a83501aa030603018027030608018720110405180703020c0807070333d47a4a030401b93709030401e70a080605050201c0300f030401f0080703021c060133a7670731040302e833a7600707052c0819090130a102bb01801f10410602318a0180370c142106022eea1b02bb166a1f41070330a102bb018040201006022d02a52ed54101b7290707020807181118100916111f0a1405019d31911871373f07030707090b0235ab021c29371807060b15040e0c04019d2eea02a718670180040d0805192603020c050502eb33b5373f0a050632db01913f03070506019d31911871373f070307070504180d0134880180570a18170601328a183f0a071102150801019d5a30df58683f060230e11b02d11a064219020b011106020f0e0332d301a70a0e0a0730070204872f8503cb3f11170602019f1111200e10060201895b30fc02cd041a60031c090f290c0333d0180801a118050332f004aa0d070907060202b301c020180106060201c01724030301e001170102041107012d32eb018e2f3b077f0807050d0f0c0101b22c040e050e060201c0201807040301e0180304030e060131bc03ee112c040f06045a03a42d04080705100802318a01804020180c06022ed802b2018038280504318a01804020190503318a0180570a180b0c080800,619))))) else (if page<19 then (if page<16 then (if page<14 then (0x300103100808030101c0201008070501400103200206030120100f0184040501328c010531b101051008473f0402201f0202300103100f0202380103180103080701090400442eac038b18370960070161480c0305073507420f0f0b022d33d901d9020510060433bf01f9020601b430e301c101e00e02080741090130fe039013220d3140070133fe10090f040301e010020501e30d0807033e060133fe19020501e010020501e10f0807040301e0100906040301e00118020405060201e0100f030401e018020501f0080703023c060132d32603486705023488018037071939060101f92f8503b33729050231b80180370c1d050232f701940f0c050c30070136d70711020c020807122f0a0135a30e0119040536d70f0a0f08071907025c2d34a9780f09100807080a07280d01348701bf02080720060201e1170106051b0602029033cb7c072105052d33a95001a80711100f110f0a02039b043e030301b5019d31e17e38030e070230fe03d249030301a40c28030430df039b2908110503019d31a9724e2e0a060330fe03d24103042d31d6020730a402a301c0030533ef071130040402a301c0012f0805032d3294038d0742050401c031020449724e01070721070101c31c110f040301c038020401c0300807031e060132934030080c0502019d172eef01cf5401981003150d32051c080e00,503) else (if page<15 then (0x403050222050133a767070a27050234a601b7280818050201c11e020f0f050201b728080a0e05020187339f3801a70811060336ef1008071108060333a70191020401b6338d18682905042d33f901df0305339f3801a7030535b129020533d7018027030501c01f020536ef1008071207071f080101af121e120e051a07013192740c1f10311016080133fe100711040333fe170a0730050201e0130507052b060204b531a51c0401851728070230a403e3380710050201c0012e030432f004b7020536ef380709040301c03305070402028e34e8020635af019b09030536fb041724040f06012f8602b27709404406024330df7a064f1101170803049d329c06084304110107100a030c03038908060102071404030c09080c040c110201c12e0907040301e0010e090106050a080133ef0f190f191f060234a601af112718050333fe3a020401c0270a030401b70930010e050334a601af1127110504019d31a901af08092e0a0718090201f00807030213060235901d04387f0702180f090201b70c1e1e080706011731873b20202f11080315050e0213050406110131b87a06612602050a08000180010131a701d709100c03422b010b470b0103ad020408470502180840030138082003012d31f11302b4110f121806080a5e0c03400103041c0240203e021e080101cb2fa1018801b63a010701970802103002022020020220100202380810030140020e03010838020220180202301008090400,542) else (0x30e11c02d2019f031a1c03040d0a0133fa0920030533fa1a0807051b150702048931e1020604872d31b6045c41060304872d31b604702d060331b47e02611b050302e9019d32d11b24090107020703040c0d025b651b1014050335ea01072d358d5b045c0505019f1c41030401c13b020401c01b21030433ad01bb25030501c020020501cf1c02181c050401875b30e002e97e07111f08110a0501d101f93f0a0710060401eb021804140403070301e11b0102040302fb5e020702ae01aa1c0218021a0201090a0201fc0303060402048731e304253741080408090101f72f8503b331300707090f090233ad32370722154e0506080a0230df03d10408071506033a03d4021a0201090305090101c020100f03020c070036c6010134e3010133b0010132bd010104a601010492010136b867020130010122010101801d020110010101fc03040e040101e01e01090b050120100f060401040101020b02002ef002d13207230204081f17024e0c0132dc50301f280502038320181f160a080702019f2f8503b32721073f070103860d0102023330070131f3120e78040201f9010d010918160a080231f32071030301895a34c7010603050912060f0b05028f33c97e07070109180708070307260e0103df010403da010403d7010403d2010403cf010403cb01040c027203040385012120040c02220a0900,504))) else (if page<17 then (0x700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b06014001021001020420020102a432a3020208180201318a6120105e0913070140010320010304020e030131c6011a031f0612760802043c02022020020230010310100202300103100c04030101c020100c030501400103019d3382152904032001031002020d0400018060100c03033e07012d32cf7e026b05042d32cf6b0904080319100f09012606170f022d30d101fe4c0e11090f0805050710030c09012605010b0c160233d1600b120b0502027e6010020d0603018060100c03050302bd60120a020109070232d16b10086d1206032d32cf0180700c060603018060100f04040180601c0305018070020601e0100c03030638070134b02403641009020405170a0236e60c2414210501048632a93702200e07121c090103d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a070234b875018b030536da0106038f0c41030436da113c030403982b11030436eb010603ad010603a5010603a00106039d01060398300c030918060101f8319030101f0917191809072017081108081102542b030608030904140901348401bb0b152411060133fd60130903320f070101c0201c03030e0c0700,465) else (if page<18 then (0x101002027e01031e01030e0240030120043c0301018001032001031001030208020201f00f043804014001021001020220020108010201bd4101180401201010030140010320010302040c0301329c060841370906012008020204040803012f8502cc0231330201860702202002022d31fd019f411e0109670803201e020230010332ac01c03f0a0711060310010331910198283f0a070808010e020f0c000180600d060c023f070130ff01f00f0504384c0614090233a16a060e060502018060100e01053c0701018060100e0109060202b770040a01030607020180600d120404018060100f0404018070020601e0100e01050438070103940a2907070121070136e60a290f061b060136d80e30030f050336e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a190717120801423e601f060b0f0a18090201c502191e040335ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a18060b060101c020020501c31d1e030432ce01c01d150c010907022f864503c7041a010306080201e01e010504080601021e021c0102030606090130b801c020100906030e080001800d0200,442) else (0x2f8501bb01af141d280602318a1c03110c03090418780a0130c001c00f280d0506022eea1b01bb01961931280177090131b20117020f082807032eef03aa08137605012eac02f06a03022eac03ad022b040203ad020c1f6105012eef02ea404604022eef03aa083e4b050101e0100f03023c060101e01f020501f00f03020438060131f008170a070722271f310a012eef03aa085e2b0501500a262604021b0f0869062a060104872f8603a96a27050132ae01801f08194808200801038a10086f0c050301c0300f03021c0601019e2f85038a100189050202be32f3180741710602180a5e030233bd09681804023381107613040201c0300f030301c0350204020a02290a0906023381100183030401c03f03020418060134e7030840301f11070130a20390030710046e060a0e0a0131e1010431c320200185040231ad0c74030231f920018303032eef03aa087b04032ef002ca2028180713070403bb0a68030301c0201f03020c06011731c2202066200b070131e110019903022eef02ea4003032eef038a020431c320200189040231b10878030202a52dfe03a203043180202071040231db40026f04022eef03aa1b030330a302f32f090c0e6e070201c0201f09040220200185030331cc200f091a6a060301c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010104a05002016020400f0400,519)))) else (if page<22 then (if page<20 then (0x2f850104432eac048a030330b801c00197030320200202200103101010030101b5328d0180184b1c03043a090232bd61020c09085a061f0504380c0232bb7010124e1f09013709020180600718051329070202ff2d2eac02cf0c10601f07201a0b025d2d592d01ca2fad7b01a9040a0102020507220f4f20091815026e2f8502bb6858050402a132200717014f07045b319602a12f071c0205170102113c200e0302a5328604480f09081008026001900f091f1a0f070233fe21020536ef180f180403309f01a90f300a0e060330b61801a83f0a0806090f090132dc01af180f0a11060240010320020e030132d05c643e0d0501338b3947440402018630eb02b0030d0f090f0d0408072101170f2024120201c00f3003061b0602019d31913001900f28080a1a090230df03d10408070c060236eb3c03090705022004020202a5328a480f0504081003090202e933c618103f0a0605379c041701020c06012f8603a9043c1236060201d110061830050201e00718032d050202eb308503bf6704032eef02b33d0183172806022f8502bb019f241d17060233af010331d9027b030340010320080202019d5a2eac02bb019f21161a070902019f300206120e0a18040302060202040408030101bd12111f0905060101bb14111f09031107002f851a0380030330a302da40080199050131ef400191030132af010331d94002032eef038a2008040231d3250b151b040189070131e601025b31b902022dfe03ad020c0180050131ad4002020382200b021379100700,565) else (if page<21 then (0x1b03d12903032001031001032d339b1f051b05082d339b1f09170a1818270f080b0202060202040438030132ef0408301070060232c51b02ce7c10201030080102bd32ee0e01210f090807091a2520052b0f0132ac245b20081949070231f06f1009170a26070133c401032e3380061277050233cd010333ae4f02033398010418370203019d32b3022b40050233986702033010020233ae06126e040333fb0104019d32e0020432ca010432914f02047032d6020532a93737030334ab0104019d3390020432fa010432a967070920050132c51b02cd02020189060531bd1b02cd047a0e010908300a0201f0030c091b1d060235a30e010325050301f00f05051e05032c015a33c902018308090e11190b024330b70180403f0a071f080140010310021e030140010310041c03012f8502b36120105e060233fe102018040234e90103400103100103019d339702043381010432910186020408783e0908050259019d31a9357a3f02080709020206020201c0300b030304041803012fe13001c0030c09180f0910085f1009170f010f0919110f050336f018110e01091507012f8503ea02032eef02f07a03032eef03905a030332a237400302103010110400,448) else (0x36e3390301130502039535030404040395380202021206020390281409040436e3010603a5010603a00106039c010603990106039501060390380403042f3583067203221d020103060e0c0234b10e73040725090b09090236960a3e050c270a0e08030709101d0a090510080132ac245c5f081a070107100a020c3303020202020608040c3303020406020c040c0a0150741c1f030e20100f0a27241c0d0301c0011f011b050301b55b34c70711101a0304170a0336fc1d020633a40287018c1c0216030912030a0201bb061f1d040301e9019e021b23030913080301e00b0218041405070333af01fc020a14247e03080501c020011b010209070136e339031404030395380402120907070131860180041b221a0522080201c0201c0303060601028e34cc1c0716050313038c0502160204122b0902328f201030061d02051e090231a769772010050201e32d34c7071148060360019b042216210707024028170505180605080101be1d021c010207070201c02018070302140700368f0101018001012ed41c038a5060050104892fd901c91f0c05070f1a19270b0202eb2fda1b5101fc0254070502eb2fda1b02cd0202523709084f0b011b02d1018903031b03d1092004021b02d10199030333ab226d0303020467030330ff01f00f09384f06031b03cc021c040310104003012f8501eb01e01f090306070220010310023e03012001031004020202023c03012c5b32ff01cf08090e1108025b01f730f001806001022508032c5b32ff01d7090e020f38110a00,567))) else (if page<24 then (if page<23 then (0x754b0d280a050108080232f11b03d21230070713080101804038030401804137030401a907030e2a07060301c03b03011105020180403e0305018078020601c0380601050c10070136f02907050207050e080101a320020532e102c901881e040501c1021d1e040336fc010701be0107241d030912050301bd12110f0f0109070101bd061d1e010207070101c0201e030403aa1d030912010504080132f901b221030334e807221807031607000180010131d21603071007080a0802041c027204016001010801020440020128010124010135ad7e0711312206011e0101100101380802013288018302023c010238080202040415030001872d0187019e2d5b2fce01af490722730c0132ef01020c2120101a12140803410d01028e34cc041807160602028e33d1019c020214060236da1c020534e04d01881309050436de1d020536e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c042407012f32945e019101867203041127090b0336e4010534d4010503a10105039637020432fc7d033404045e019101f807050c2c070407061b1c040401c304021804050336d70309182001031410140a00,452) else (0x2eda02ae1c1f0908030c1110030c0a2b3c0f02028e028f2ef02d02e3031b04070a490201030612100230fa01a20204183f0a070402bd019d2e31a604020609010603021b300a26200901071008160132e102ca02061709170908100f0a0f0709072908090807150131e120018503023288010431db047c030231df40037a040340107302040501329f035d20040231d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f0600201200102080102024002011030020104a82802012d32cf01f8071110202108014331d9066104024040020238082003010180010340010308041c030104c0010201c038070190040202b30836060309107708020180010340010308100202040c10030101ef3801c007110f181108032f85028b01c03f090810070202bd32f518091719080107180f111f11080809110120180803014001032001030204040301201e02023808020201c03e01050c01870603380103180103020602030101cf111e0117050036e1010603a20106039f01060397010603920106038f1806011130060134a57e070301171d0a08020180350b35040606022d328901e201803607180a1f01210b014331c7018040380606070235901b7e07071a1a07080301804d022f04044001883601051c1e060418600b05018040380601051c07014201b60711012906010e13160b00,504)) else (if page<25 then (0x1bb061a22040301c021020435bf200a18020406010180601f060b35060201b90720190602060131b2018040271d011907002f851a02d0091b01a506012f850104432eac038a03032eef02ea202001890501328a01022d31df02022eef01042eac02f043030231d702f5023c040230a3038a02022505022eef03902303022eef01052eac03ad0204018005012ed702f4407f04013394170a0e1805022eef038a201004022f8501b301c01709220579080131fb18087104012f8501b301c01739700601308a01c02018031606022f8501ba01b91739016f070133d6126e030101f92f850204028f432eac02f279050201b52eef02f210694806012eef03b30203039023020303ad02043d4305015b5930a302b3423e3e42080102d81318303f41060101e0180703023c0601019d31a9681810301f31080101e0051a030301e0180711040201e01f020501f807020512060103020c300701018633ac2b0907150308070307100f0901262029120133cd1051030232a738312804012eef03b3020302f0435d230401019d2f8603a3030430a3038a1907700502019d329118106705022eac03a31027040303a310081f40050210081f30040333c637102010050233c511081f310f0602018931d802d91018080a07100f09010f17260a1911012f85028b43250b370e083f0306080c020f1012060742060330fa5f2020213f0a0718090131d802d91018080b0610190f173008110e0130a303a31708611006012f32945e01912066720304110807110709140c110104872f88029c0f100818030620070a264108181000,584) else (0x851271f040232f70187161a0402590e20030302ea33bc1f310718060234b377221628050132be0e0377392706012ef003a33737040232ac01b0103f030202210801329118020333ae0612030333b80e6f0302400102082002012f8602b201c10e111f0601348818103060050334ab08701f2a050201ff050d1e12050201a0070a0720050330cf02ab1c150a1f070a260c140a0c0202be32ce2e10511f32070301f631b2018d020826230708022f85029501804f2604060702021e020134a2202001801018060102bd2f6f2f8502ca081801b108022f85028b01c0013e1117070133ef071f3104025001a807121e20060201872d31bc03a64838180702100102018802d131e010180811290f10072010080e0230a402db01c0030335bc03072a040330fe03d2410804035c2d33a9380a01b60106110f180a07070e0232c401e70a08061006010830481f07120f070132ef01032eef03905a400402083802022f850104432eac048a03032eef03bb4f0303202008030130a102bb01801f1041060230fe01eb01e00304055b30fc01eb01806001021c110903018060031c0c0530070201c10e08210402338c03f301160a17060202be2e32cb437a1606025b019d31e00f192021070e112010110d02019d5a2eac028b01c03f111008022f8602a3101c018b1d2b0907090101804f260a05130602028b01ff03020c110602028b01ff050c01100602081801c00303400103200206030108781f230505010180403f11130502400103200404190400,557)))))) else (if page<39 then (if page<32 then (if page<29 then (if page<27 then (0x200c020e02011b070004b1010101c0201c03040201c03c02010181050136dd0106039e1c02011130060134d4350321040136dd010503920105038f0105038b3c03091805012cd6067a030231b2018d0208291d0a1706090101bd0a160a18050201c007160a170105070102831e1e031b03031a080033ac01a702010180010130ff02d20810606706012f31a602a10d0334103308022f33d40370076006012d32cf01f80711014e070130a502d2083f50050201fb0411074805010232cf01f807110e06025a33d77908100741070134af1301870302028e2f32f5306f05025a33864050040233c60e3248081806022f33f10273040332f94d450303180802021337490704020233cf019e030334d8010432d4516e03035b34ce020433e767020433a54f1f030335bf010434e8010433cf0197020433a567070140050120010308023e030101ff030e13040220010308043c03015b30fc02f1423e01053b080101f80106121e0502348101042f33d4019a03032001030810020230a102d843201f190f0702020e020234c2018007030d0502040c30030132d301d8020232f7010430a502d267030332f7472050040234c208781f28190600,439) else (if page<28 then (0x202002023c01031c0402023e01031e010302020180030120010201fe0109081305020401020240020134ec043e03015b34ea04033b05010180601f06030835070110300201338f6007050c0c0402060c290b0101ff041e1a26050101fc0309191f21060140010201fe01090833050201fe01020718050301fe01111023050201fc03091821050240200202042002010180401b08040201fe0111072c041c0701081802010180403f06030815070131df403a202006060103f031bf3c18286006020180601f030501806f10060338060233e960220e0403018732bb0180146b09020204300a0230fa01802503183f06040180471820061b06020180403f060318060201807f060308100507014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02020233e961021c113001040801018040201c030501403e02020180601f03060833070220200202600103201e02023c01031c0402027c01033c01031c0202030102b001c00204018040201e04024331dc020431df40020431bc207d0303018060020401c0201c02011b0600,407) else (0x1fe0105040810060134b1100f0301039023084f20031e07000180010134e801031c0440030103f0010220010304023e030134d66b0407390501200103040838030120010304100202080830030102e9019e328f180809370703038c0b060605202407014001020420020133cd7c010b08301f0701028b01c718201113060131ce01bd0a4651121107011010020101cf102003150c06012020040301018061021c030638070230c0745b111f090126061a21030c0104ac010201c03f1468040230e203ee11074205020180601f060b310602338f6030072a0502038d0242030436d8023f030418060236d7251d0e1105022002021d0400328601022d31db018003012ef102d92018077d06012ef102d50438070503308601e022010d050231a24206081006060870090101e01c03030638060101e01c03030e050201e01f020501fc0303060830060101f731b7018024040130a403a9085f09150601039d0105039801050394010503900105038d010503883c0311040231b60401830e10050132ae48380a36102f090810040b012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080230a3039f1b027105022ef002ca2047080a690702019d172ffa01c03f0908106022021c0c0003af01801b0300,477))) else (if page<30 then (0x180403f0504090f0701019d319101804044040c0c080132d40180180711102f070230cd0199100f300a060301c10e3005050e060235ab081708180a07100f0a0f100720110f035c2d33a9384878010620180a0707090e0101b532f518091719090e0a16111f1108080f01308501f601f1182711070504200a00018001015b33c5086d040335d81e384704031e0240030120010302043c0301200103020838030120010302100202040c020208083003013e022003012d31ab727e0f090731012f01090f290e0234e8437e0a080d23070201ff050c0d20031f070135f7661f1a0605020204020235b2024037031c23031c09014001030208020201ff021606260418070136da22020501091b1d030913070132ee10317f050c060235ad019d020635ab0201801b200504081109011b01cd01ff0c271d060240010302100202080810030134ab02130d04010180403f090b040a0701328c084f0303202002030132bd6f20044d1f093808020180601f090906290702019d319101804048050401c03f06030810011f080032b201023287010217328501800301338201bd06241a7f06012fa802cd2004170a780701338201be054a7305012f861902b1490710040b080330b201c31d28050a06022fb3018d01cf020f130c09080330c001cf111f05040169080101e01e01050438060101e01f020501fe0105040830060133ac067d1f040102eb1b021c041f030914090101c03f050408101e0700,538) else (if page<31 then (0x19d3191018040450318070134eb3f080801b0050334881b023c7f0503018041023c0a0502018040013e050517070135f7630c10061d030a11090132e102c908018841050230a102bb01802f18050330e60180430419050235af3c473804032d34e34703053006035b2d31ba02e6031d2041070809270c0301f72fd701dd04180e0110091709200809271f100301ef3801c00711101711080230ff02ce1c01a20403019d31910180404205030180403f030401c7041c18030e06020180470830040432c202e97e07111017050c0902028a3f0201c40b050201f72eac028b01804048060335aa01072d34e93f081801a0060435aa1010217f050430a1028b01c003052ed7028b655b040535af010735901d3c403f050435af3c4f300404338a256002019a1f2002030517030933200f0402a532860408400f09070334b8757c3f040535b03b450a30050535af010734b07d0207359815019b030634a5047720040601c31c2003052d35ad018b0918030c030609030180403f05040401807f020601c03f020634a306087837050602a601cf300302040603028a6060450308060231d902c90801c20403019d319101804049050335ad010634eb420201bb04042d34e93f08380180060432fb02b0070205170e1105760a0402ed30c0020282040203313f400a042f85028b01c03f040401c1023c03042d5b2d34a30201830830080432df028a447c01061127080433c9020c5738200a070335aa08380180040534a30608783705060435ab7e07111017030205090301c03f0604040332e15201ff050c313942040107100c010180430438120f200700,597) else (0xc03140a030c09080803019d309101c046030770070234e70b0769040233862d0b0721481f07010180010340021e0301018001034004020202021c0301018008180301018a01020180010340100202020e0202040c02020808100301133810700402338408470908471907080101da01f00f090137070206210a0002e9019d329118101860070132e002da1017694006012d32bb6f2008491f070302860180600f10063b070101b5328d01800f401107203909015f30700504030180601f0302043807015b5a328d6309030908130c11301f0a0e0232e6018f0838111f09013709010180601f03020c060201eb01e01f060b050203d92f8502b21b027c1f0908030180601f03050180631c030605030180601f05040401807f020601e01f0302040806020180601f0505050335ad021c7f0901070702018732bb0180124e011e0704060a020180601f03090530070135901b021c7f0908012f09010180601f03060b06020180601f060c05032f8501eb01e01f0909022d080101b543319742021c3007032d33e960220e0706020180601f0a080629070132d903fe0f030d06030909260a01018901b532ac4808304e31080232ac0180470830050233ac47060209272107010180400b34031e0601019d319101801828441c070130c0743b141d07180a4c090235f760031c06031a070335f760031c060b12070301b55b33e7600324100b031b0a0132ac01c708300302021a0801318a6f200305318a018708022f200602318a018008391f0502328f0192020448071811180902432fe001dd4f0a271a150a073f050c030180403f03020418200800,597)))) else (if page<35 then (if page<33 then (0x32b80103432eac03b303032eef02f043030333ae2802032eef0390233704022f850104712dfe03bb03032eef02f04b03032eef03900204052b02032eef03b3020430a402f043030428082f030231e40718050c2d060203b101041028020231f0054a0a040340031518030726070203c401032540020120043c0301018008020204043803010180010320100202020e0202040c0202080830030131d702f21e7a04022f8503b302032eef01052eac02f04303032eef039023030332b2060203328601042d31db0204329c01052eac03ad0204570502432fdf01b7090f1101170708500b02712dfe03bb030332b20e020332860104329c020c0303328a01042eef03b30204329c060204328801050204084f04022f8602ca20291e080a070332b80908460402404002022f850104432eac03ea030330a3039a084804033288043703032eef03bb020432880c0204328c010561082f03032020020231ba1f060317050831ba1f05010b0f21080809271f200d010701090e02170181070202b126190908701f210800,391) else (if page<34 then (0x39b010603970106038f08060121200601018043350601110601373e02493e0504018040380601050c070132c401804027110a060132c601903030040401c0032d08070326070001800101500101044002011801011401010e01014008020108040321019b05022d34a107111020018f07023c010238080202040425030033a74f0d071031060136da0c09030434e04d0190030536e3010603a4010603a00106039d010603990106039501060390080403210502039d0403101120060136d703110403101918080136fe041904060e060130e0038d020c091b130a0c0901338d03ca0711132c060231e75a0394083018060234d80a06110f090f070202cd3e050330050401b70a260a0e050231c2027701051c1d11080301af12020501b70a300707050235aa1237030434c90f053408010605080101c0300807030224070001c03f0307040302ca4302043f03010607018f06010180010102d0182a0678050132fd40080b020c060232b801037131b102032eef02f04303032eef039023086f050102f310020d020708070201f93f0a1701020705036d0a01018b01c01827180504270414180967060127041418040307071108180a07110e0a0a02019d2fb5029c300f0a0710030c0901660d0131c330204740210600,471) else (0x37092051061206012eff01fc03070911210f0a025b0a0f0d0130c702b30130070184060233b80104329b0e7203023384101a25630502309b01bd221c03100d14510e0a0135de0711201910113a040904018934a91820191008093b0308110c022d01b331fe01c82801060809180a0431fe01c828010e090315160a080b0132cf30100183040233977902026f32aa205906050132d201042f32a5047c040245328a2065040232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f0302042807000180010103f050020110010208010202400201060207051c2106012020020101fe0118092017060140400202780103380810030104b401020180010340010308040c0301041ad00202041acf02024001020180700e010917060210010230080202020802013b1a9602043d1a95043c040235a307070a10050301ff050d0f2f05027032a0043b0408500414090230100202300e0202380802023801030801f702051a082707030806020301030c212001270600432ce70180030136e1050a180623060136e1010603a20106039e0806012120260700,428))) else (if page<37 then (if page<36 then (0x30a102da40030230a1038a020330a302da3010040233ab0104019d3290020431fa07090189040133c4010232d40102019d01032d32a90202329301027132a3020430a3039d020433b4010532970c02040180050131fa10100277050130bb02b81f02380771070101b431c401e70502041607056c0a0133bb010332cf40020330a3038a10030331e037020433ad010532900709200402338407090f29050331ac01c03f03021c0f69080132ec3f0604170f0267080130bc018801b1030531db019a47030431c401c335030431ab01cf2911040532ec030c0c092004080a1e0a0231c401f1070c1c05022e32cc0110073f060433840e0a161a050a0960090134aa0731030407020f19071921070234aa07311908100907023288380401050203190c015f0b0133c6225e030101e15b7131f01008081031070809400d01329010043d093f060101f008020506020703023c06012eac038a10563305015a33a026182f1029070101cb30a901c0032e303f070201f0080721040201f00f02050609020501f80703021c20060132fa310a13070458070231d9420e4718050335de071109171910070a3a0408190d0132fd4071030232911868030201b433c30c04590502019e01052e70329f200403019e2faf02b53f09070c5108022ed4038620072a0a4618080131fa1076030232a302046d13050133b209710612280600,508) else (0x8200202021e0202041c020201b432ee1010018711060236d30c20030101e334d70703021c1f070130e203ee0830040233d41f180303308803ee081020050235aa08091017050233cf0801800f180818070135a301020c082b02130801319c435f0302400102081002015c2d33a90180780a023c080201b632f134480721060333cb04086a061018200f09015c2d33f82b02047807420902018d01f90608090e2307022d33a901f80721050301f807120f040334d231780e0e0c21070235a307071a170a060202010234af027007091820010e090101803d1229070509070133fb010333cd010333ae4f4003020838020202e9201110191f370702019d2f8603bb352a050230a303bb4f030333eb4002033010020233ae30500f0402019d32e0020432914f37030334ab010433de4f070908050130a402a3604f49050230e203e70708410502018902d02f8602e9110f0b2f0f0709380c0230a402a301af3019050235b30710200a07100f0a0f1007200d035b33ce07020f091729070a0a0734a9090f0910071910080916111708110f022d34a30711101a070529024f080c023492370742040336d70106038d071230040336a03707142e05035001af1206200a06035b019d31a9382830302e0307070b014330e570503807051b1424120b02400103100206030133d9018a2e0b04024001031004020236eb04271103040601019d319b0180433207030b03290a0035b1102001a1280500,536)) else (if page<38 then (0x32cf40200303338f081863040234b20103019d339702033381010332910180060c040271329b020433870501800303319801f20d10080a5107032e2ff503957c0408022c0800018001015c2d34a9018f04022e2d34b103035c018733d703032e3584080187040233a75f020235b2721d030235d3010334d0010333f6010334b301045d34b1020433d701040377020301b633a54f10040234b3010433cf087e030335aa070903022d35b0020334d8010333fe010331d90187020334dd018202030134a93057040308010335b1010434a901860108040233a102913058040301e334ce090740050132e002e920111019060302e9200b06100f0a1f080202e92011290e113f070110010308023e030131aa2d2801c80f1908071928010e10033d0f0110010308043c030132ac018047183805012ef003bb0a0d1e32060133ef0106018732cf01f80711050433cf08701008070731080134af020c6407070218080235a307070c0e2f060135a30721012e05012d35b8020301e334de020334860103358c010433d70187020332a013029d0f2103130a47090310010335b101040397092020290500,422) else (0x1fe0126020818060240010302080803010801f60105021a081808070a013e010201fe01051c2d050236e10106038f0e0121150502301002020e010201fe011e0a2006022f08003390010232d301024332d102024332cf0180030101f00e010938050101f00f020401fe01091820050132be02087d040231d76b3f030232c2142b0c0401338a010432c901044532c70878082e060031bc3e02019204010180010132bf212e1001030605095b0a0131ba021e7404020c0440030132c21402021001030408380301100103042002020818020231d5047808120514200801400102300102041002010e010132c901800903013c0102301002020c040201022d02002fb30390018f030132d001022d32a5020245328f0180030101f00c030938050101f00c0321040201f00f020401fc03091820050132851f3e02130501019d3290040183040232857502050e0501019d3390020432fa02080b040131fb430c3a07040601349001020187338d02027131e030100183050201cb2ed803ad70040201b430a302f210306b022c0800,396))))) else (if page<46 then (if page<42 then (if page<40 then (0x35af7c0f090315060232c502e80202018909081020090135ad7e0f090712060234ba019060030b01020708110a0235ad7e0f030535ad0185080918011f070101f00f03061b050235af7c0f030535ab027c020d0918070301f00f09031503060235aa08187022050301f0030c031f05032d33b101f00f0919060334c90f091801021d070130891b02cf7c010e28070231ff01f00f031e050333b301f00e01051c060331ff01f30c03061807070201f0010e0919050301e332d701f00f0a1806070231c0780843041906011b01db762b4f0f030621090231ff01f00f0918030617080101811e213f040234a5021b682117060201ff030607040401ff030904110f060202e833f6081018050330e601802f14040811070103db31d260063720050c080101f730e1019f0838110f092e0a0a012f86028a019f08191f29070235ad023c7f040430e201a404183f05040180430c30040434a50c6f2020030607021c028a01c12e1305040180403f03020408070132840f280742050232e15201ff212136103a08022d33a90801f00106080918190a0235aa080801b0040335ad023c7f04034330b701a2021c050431907f2008190504432fdf58682001170711080a0430b85868170a1e1101073f0a03018041023c04030e0901090e0f0a0702319001a20e103f0505070234a7010901882d34a3027c07080918180107300d00018001010e02400301100103020838030110010302200202081820030101f00c03211d050101ff0509131d1206013001023e021003010c2f0200,567) else (if page<41 then (0x1f067a030202bc019d31e1486705022fa002ba35030205175f080230a303a322030333c6180a4504024040020201f72eac03da03034a01033392023b03032eac03a3370303019d2f8603ad022b0503019d2f8603bb030402f04b020433c6181f0303180a1503031030020233c62020191817092f080231f201d429020c0c24070201bb440908101b060234ac350505174817100801018001030e161a020e0501018001034004020202020c03011001ec030a03340b070131fb186e0302329301043291183737040235b2081632301e20070233c40104019d32a90204329367020333c6184f0303019d32e0020432ca010433c637300709050101800103400808030134a220204838050301f9328f0302050e031509281f0a06310e0031bb0304080903110c0801900a0131c2310f0189040131f3120e78040133d0381921570501018858338e104011500701339f1d1040110f09070201f00f03020438060132ac018047183105012d32ab01ff1809170a370f210a025b35a30708040435a30906031e050201f00f03021c05022d33f82b02018b05042d32a501d32b0518140c410f0a0432f37c010e04042d33b101f1020c050434a77c010d04050192020b0109050301f00f0306040301f00f05030401ff03020418050201f106080a040301f00f05051720300700,489) else (0x5040105020a060109560a02071127030205070722470a023e01b70a07070907120e1110180a0d01712fb2019501f5030c0c105c04360b00018001014201014001010a010101a50102400102040802014040020201c1370721210502780103380802020404020103df010303da010303d6010303d3010303cf010303cb040333040036d703041e040436d70107038c030919040436f8010503ad041d030336fc100d03090501452d99067a0605012d33eb018d02200e3b07080201804f20090601053208000180010133be02047704012fa002ba3505050e096f080131d70390130f6805012ee902e73f18090712070202b702161812260a56080133ac4f020233c4010333ae010431b7183703022dfe02ea2020040302ea20190730050230a303902b030330a303a3020418181f0302019d018831b0030431fa17101018050233c622154004011004020202023c03011008020202060202040438030131c201890f30040130a303bb1f162a050102d231da350505174827080110200202021e0202041c0202081820030101ea01807f0603081f070103907317030103907a10310400,419))) else (if page<44 then (if page<43 then (0x32f94307090763060101c335060121050201c0380601051c0602019d309b01b706381b060331b601c3390212050301b706380a040401c03807110403019d309b01c03e06050401c03e020601f80601050c050302bb0e3107070310070231b601f51209040431b601f5150604046b01f50a0e03010f07020a01b63f0306010707053f0302040105020a060a0a0231b601f509060c070960080131b601c03828015f060102b2232005110603070a560a0102e70707070310060302cb3f0a0707030603070903101a070707030d070408102b07110607030e520a0101c0380601052b06024201b60711111f01111f0902018701a60f08200a07070a090318019f06182307170118090201c03b03011c050301c03f11050204140702019d31e9101a150504101a070e040401a33f070710050302b803152a040501cb38071704043c01071e21070704053f070304090712070201b7182603057a01b71b230a050401b718290601210f07020280080907200a26070301942601c70b060105020a060f0b03019d31df01330c0910080803019d31e0092a0c0913050a090201c0380728080502182006010512011107090201c038072e040301b706420826020602319802b8112a070e06040e2a070502072107037501af113106080e1301510a0101b52d31a402a4400a070721010e02410d0101e333d61009170a260a0f083a0b01018733d0050c310707220610102b0c0131f006030f2907392a080133f501fe01050c1016061c280a01018771329b0e2807051c22090101f807020401fe01111020050133019501b709172828083b160a01338b120e11070a5f070202b13f03070406010d1806130505070a100a030302040105020a060a560a360c00,635) else (0x34a57e07130e050333cd01831809040301e332cf018078180e0217080234a50185180a160502018d01f801060809121508023485018006731e0c14070232f102047837050303d83190430608700708091f0a0335aa1818030333e76007190611060335a307020535a406210f040301ff081a0e040335aa0809130c080a0701400103083802023e010335aa400a3e1127020808015c31d701f00305060109182030220c035c32c9018606730e031020090236d802041e040335aa2020500a0c1d0702420180360710020f1a080201fe01110d0a19060201fe011117081107070135aa1030481e1d020508012f33a30201960265020c080331d94e0201fa020518071e021d2b0c0435901b027c0e050435a4020b0136050201020708021021070235aa4048030436d70106030436d703041e2005025c33c6211f51171e070204010201fe01061b031d0304080130a303a317085005024001020802020135a3030411040435a307050c042c060234a77c0708090d23070233c0600206348818103069050333d401f807111020060201f8030413020a02041c0902018933a901f807110718070333a90188700709180f1101370a0004b1010133b60102338801024332c902024332c70202019d329b02023285018002017132c30408780501338a010433b404080276050101c0380601050c06020801d502081706030908700a0102a73f060b010a65070131a501b13708040332f91b1e0a071063360800,540)) else (if page<45 then (0x1b633c906067b050201b72d33e810560503060240030132f102047818050235ad020183030335aa1030030435aa202048040335ad018104113105010801030210020201f807050c013006012d35a406080b2f06010701090709170a07100f0a27290d0130a502c9050379240124080134a2103069040234ab087028040235aa01062d34b1771030050435aa20204804032d34b17a027c050434b370020435b020203b072106022d35a4060819050201b530bd1302ab0940291018090201fb04080910050208105a06200806025b33cf0f2020292607035b32cf01f807110e02210801080103022002021010020201f80711070a050201f803042101200601368036110b1f0501039803041f0404039807051a040401f807070a070702041d090135aa2020483005022d33a901f80721050333d473071110050301ff050d0f0f0502338649781f0a0e12070132f95506570402338c42061f38050271308901a2020c100f30080232f301830810200502338a313001c0020d210f09010710271b0e0301fe0105041805032d33a50601f9060813070301ff0e0a09040335ad01840415031d060201ff0e0a0c040333ef01021f02011a070234a20f31482105032d33a901ff080404348821780e011906035c2d33a901807818060434a24048030535a3010633ab01072d33a901f807110504019907070a040433ab01ff020633d801857a080910170a370900,523) else (0x2b1180188030435a30106110403339e3111710e050301f80705030401ff03020c040301ff060b0303018831bd1b02ce2c08381808090a0333ab01f8070a0710060234ae106519040301f807050d040332fa01f807080a050301d201ff050c010f060235a307080b0e050201ff030e030d050235a406110709050233d970071f04035a34c90206018732cf01f803065b32cf7a027c07110e02200a0131b801800839040201f807050c040335802d0183030501fb04080911050234a24048030401f9020421040318202048040533d401f8071110011f070101f807030e13050201f80711070c1d06015a32fa01f8073005020199071020040233ef071f030301e332cf7a027c07110e110902019d07031e040301ff03110d040334b201800870100f07020f110a0132a4200180410f0f050c080103f17130cd3c1818103f0909015b33ae22132d37280703010605060709061a06380a002e2d34a20304018733c82020018a050103af01023808020201e107110707021a070180090140010308047c030102a3140d21070772070140010308100202040c7003013801c0071110170a07043801c007050c2705050710690b0128019828170a07100304620a0140010308200202041c6003010402a4021e1d050e155d0901029f06012e1207071b07090202a62020290601500701071a210707234f070134b30f0840040334b3171030194906012f33c60e02304842370800,529)))) else (if page<49 then (if page<47 then (0x1fe0102071820060204872d31b6043d25060301fe011110031d06025b30fd02c92071171b070235a4020b1103021b070332cb7e0f091807120729070121031a03031001023b020031c2102901860401338901022d338702022d33850180030131f3080a0e6e0501019d329002080b1161070101d001fc020141050101807c03030301807e020401fc02012120050131ba081870091816070132ca02022013050131fb18401f0f050101b4019e31d00818395f080709013381067a0302019d309101c0490710055b080231e0370918085106070102bf32f07c010c0233043a090001800101028f019d31d9420402019d32910a7d040171329b0e2f040202f033101f4005013c010108100202020e300301082020030101ff0c1014140501329b0e67030202f033105704024040020238080201018002060301040101019d31de7a3f0139060032c63007290710210a4e090131bf0450280a3e060131f501880f084019070938090131f501882848071031070135af7c07030e050201f80703020c050231d9780d030301f807060b30050101cb30d90180302028070513090228380a0607090f29080133a748071f040233ef07031504035a34c9020633ef0106018732cf01f80711070722080130a102b301800838050201f80703021c050201f807061b040235a3010608040335a307030519050234b37007100403018d01ff08081120380700,519) else (if page<48 then (0x1ff090510040301fe01090f0612060201fe010905130f060201fe01020f130c11070134c901021f02011a033e090031ae01c03e0101820501018001015a329104104005015b31d902c901880339060138010132df02ce0183030e2b0601404002023c040201018001034002023d040034a2202047010203033509012f33ff0184067203030e080235af7c06030401fc0303060830060101e233cd7c0f0b0525070135ab0f09100807080a07100f11070d0301fc0303011d050201fc03030618050201fc030a17040201e233cd7c0113050301fc0309030401ff03060810050201e233cd7c0f0b0a060201fc030c0c0920060101fc03090811050201fc01020918011f070101fc0311130419060101895b33d70f090f0811100f110806021406021812012eef028b018523183f060201ff110b05071405070136d701020702191d023c0900348301012f850102432eac049003012eef02f001a003010180010132fb40760301328d0271030130a301042eac03ad026104012eef02ea4010560501020240030101b331ab7202018b103131021c260b0102bb2eef02eb0180040231d702f240392505010401030220020232e102ca20081c0c1007110107071e0d0231b2018d020826050334c903041806050201fc03041d0120060101fc03041e0e1206014c0311110b01020909090101fe011110031a0607016a02140504013c01023e0204030103f1172ed902ea1f023f030715230b0235aa1030410a1820033b0900,547) else (0x19d5a2fdd01f908050202a42619070a15060302a5251905020a100502590a0101f72fb70284040f0904055709012f9f02b13f092705020220280303019d3091180e01b20e110f1109032e338f0818040207029d071f19071a070330f301f92620040501993f050202180f070207110e0217071f0a5109011001b0102f06031018080233ae1810085005010e3011010906124e0801019d30911801c02e1109070331ad01d00a0e040501d0030e030601c02619070307070306180a0231d401c03f030301b40101f62ecf02df290711080201e8030e1007030e4808012f30a25d3004018c67080a09021f031d0a071111070802019d31d1180e200a07091809031f05020a0f070a110e0901470c01019d2fd502023801c003041f021e020711263a100132a7102831040101ff0302040830060110070220071107120e10290b012ed44302b34828202107010110071108032d07041f090f08030e1f0a27090201ff03020418050201ff03020c10200601039a0206010508040408040a02056502144005000180010102043c030103f001020404380301040c02020808300301019d329b096c040230a103a20266040240400202023e023f0400592dd90180030101fe01050408050201fe010c053005015b32c8018e2226280106030d2b0b0135aa083847040432b301f00e01091b041936090401fe01050418050201fe01050c040301fe0109030401ff0207030401ff05040810050201fe0105130920060135aa08384b15050301fe0109080d061d070106080a09061a060101fe010504150a060201fe01111502193e0700,588))) else (if page<51 then (if page<50 then (0x1ff0903150f0c060102ea0408090d0b0303092110440c022d32ab335301ff0513095710250b0c0134a506780718180602028c2f8b320201fc010f0f200302013b07110817110233ef071f030333d10197071104022f8502b3018040040334a506780e040434a70183020531cb01fc0d171b48071a080301ff0503190f050203d930d90180030531a831080199040301f90611110e08060134b21001800303104828101807060133ef0711101106410700048a0101338301022d338102022f32ff0202019d3291020231fb010232e61b0180030131b7057b030133ac067a030132fb4071030104111017030e06022fac02b31020090503020b0109180f0306080301c03f020601df20030204087007010503042d3034018c0c0309030b11080908026e12012ed44202a50f4805023c0e020232fd40080302019d31d10e290b020c076909015d01c0011a24070a0b08022ed402e70f410704650701030108151b071a07020d6401c00f171909070301fd0f3005040401c03f03020405030c0c091b07050401fd0f3005020218070201c03f030e04035d01c0112e040502a426190904042f30ff01c044040501c03f05030501ff030204040402a42619070208060331ac01c03f030502b126190a040426019a2619070307100802041e1a18040301fd3f0502110960070132f1401f5e040101c03f060308155b070133b50e020302d3328f100810050233cb01032f6f32af0859400600,534) else (0x21e0202041c0202081802020290339f30591205021010020201ff03020c07050232f330660520050134b2101769040213081711070940070201b630a102db180f3039070201b45b31e701e008170602030630100f031e0f0201b630a102db2750050301e4319f0426021c2001d00f091718091f08191002028f33ce090f05041721011e10110c0233cd0c2f410711081f08012d31bc6f01fb04211750131d0a0135ab0f09100807080a07100f11071d0e0201fc03030618050201fc0309081005020389030b06060a060201ff040d0709050201ff030613040301ff031504051b060101ff0c0c0a040234c901020418061a070133d7100659081f06022e33fb081006591116080234d001050008018732cf01ff11070719070130850386202048050234cc0c0c0c040235af7d0c120818060133d40104318a018008380402318a6f20022f05023384500828122e060234a70c700721050234a7040182030301fb04031e040233ab01ff080217050201b533a97c018304045c32fc0185730705042d33a901f9030533d801857406040435ab027e051105032d33a901f8070a0710070201990711020e050233cd7c0715040334a77c07070e0c17070101fb0411030301ff05030911050201a011070a040234b3010501e332cf018602772101160801318a0180082f040334cc03190c040201ff110b050714060103880c11030d050201a0070a07070613070135af01891203035d2d32a901ff21175b05080335af0197020401ff1804140c410600,558)) else (if page<52 then (0x33f006021d11050210100202100c020218010308080202180103080103040404030101d127020301e010080403050120010308020245040007071a0f1907051d43090144019c100f03061c100f090a01018060100c030306070132d36710402910010e05090101e01008070302440700038a0180020140027e03014004020202027c030140080202020678030140100202020e0202040c020231a937290707090602080870030140200202021e0202041c0202081802021010600301202858030132f93d180657050101b534a504770402028f33c90e030301e333cf086f040201895a33cf18040335b205135f040203060a09372840070133d90f0810493f06015b34b60864023e06012d018834a906010907110f0a07101f0d0333b56b01be0601100b02130505051c060906033d120103105f04040202023c030134a30e6f08040202060202040438030135d806185f0937060131d240330233050135ab027b030334a50477030335b2050c101d031d0713100a02020e0202040c0202080802022d33e0450183030506022d35aa0302033006012f33ff018a7503010d2b080103d931d95047040235d80677030331cd02830816401a2020410900,444) else (0x338e410751040131a50401d10b10123e40080131a701e00e0a37123f070132f91b2103031b10113f040235c14031030232f91b3203031b10222e0402338c080204339301402130050102db16014021062a07015c34af0a403905023384403703034031060228050135e2202f090721060101f008020506020703021c06013393014039090f060133964045030201e0180703040612060103020c0701338620403906050132b601e0031c0405018a308d02d0072a10050a03063c0b0232b801af31100f0306013b090201e0100f030204480700018001011001020801020220020104a0180201200102080102021002016020020210100202100808030101800404030110100202100e0202180103080802022d328402a708064257070318010308010302060247040033b507090f19100f0a16030d06150d01018060100e010504460800018001012d31f102bc0324293b240801100102080102042002010f0c0411040131a701cf0809110a463208022001020801020410020160200202700103101002027c01031c01030c0408450400,401))))))) else (if page<80 then (if page<66 then (if page<59 then (if page<56 then (if page<54 then (0x10010308021e030110010308041c030134b177070207051b070130fc02d813483f050234f901032f33d47a030302eb2542200402101002021808020233d1010401e333cf019e030333d413018603035b34ce020433e7671f030335bf010434e801045b34e60204348e010433cf0197020434da3037070110060101f801061111050201f80712060a050220010308020e03013680361c0d04012001030804020233e9630c19030c06011b02cc02018c04031b02d10189030331d86b01ff063b072807031b03cc020c04031b03d109200402081802021b02d1019903031b03cc021c0403101002022d339b1f09170a181808052d339b1f200a18021616110f0b021001030808080301200103100206030120010310040202020204030132cd0180600d0a070601490900018934a8080801a1050132f61f01019104015b3587020233d2010233a701022f33a50180030133a106122a6f050101b530bd02c74061050134c601043395010401b53393020432f41f020409160140040232ef07110e020837070233a1063c1e51480600,397) else (if page<55 then (0x201de10020d050401e0100c0309050301e01c020601f00c0303063806022d339b0318090c070d080301f1030c15080403050c300a025b33c7030c090c0606030c1124400d0102c4040c020d0405330803090f09020a03041907180a0b023201ae0b070d031009160a02083b0d0132ad181b03cd02300601181b03d1030218038666030230b71b02ea1057050230b71b02fa084f05022d30b51b02cb1f09170a18180d2e0c0132c51b02ce018c02081b070101f00c03091805011802ec019a14040101e01c0303060806012d33ba100183040233fa010433cd027e03022d31bb01e01f0603083052024c0b0001800101181b02d1018d22050104010202100201602004030101f00c030301701002020c0202030101f00e020201fc02014b040001f92fae01d61a0f033e160214124a0c000180010101e333d7020331d90801870302019d31d9503f04025b01b333c6030434aa50221d040235d301032d35a8020333f6010331e177020331d9502f10040232f50878030335b250300f040233cf06027e040335aa0104038c010432fd284f0709050235db01032d35b0020333fe010333cf010432f50187020334bd02730303368237020308010335b101040393010434a9060180030401e3339836010820490700,468) else (0x31cf01e01e0601380a070201f00e01054102390701020c090a0f024738080101f00e010918050101e01e010504084e070003b20102039a010202fd01021c01030c040180030110027e0301200103100878030120010310400202083840030101ad4f032e04010c04200301100103040818030135af7c0609101406016001031010020234e8010333af01fc0f0c295b06031c04020201895b33c6406002021008015b34a70c76011d0f070104020e030133cd019f030d04015b34e60407090501200103040808030131d501e0100f410116200802601c020210100202700103100c04030170010915031d050517200f090315030f01018060031c03060907022001031002024d0400181b02cc0201b10501181b02d101ae040133fa010233d101022d33cf018003012d31cf01db0c090c06070301db0c090f03017d070102bd010802b510020a02010907022d31cf01e0100c06060301e0100c03030678070132ad1802e5083875060101db150c03031d060301e7090c0309171c070231fa0201de100216270703031107150309081f0c450a012d31cf4001a01c0606181c090202b510020d0918100c44090102c110020a020141070201e0100c03033e060202c40808020607060402850808080403053c404c0a00,469))) else (if page<57 then (0x1b02d101890303020457030331d501e0100f411706031001030386660910100501028f2f02a42de31b02cd020261101809080f0e0104a001020180010320020e0301018001032004020202020c0301018001032008020202060202040408030101d7181003020351070001f00f0302041806010180601f0302040850080003af0102101002020e020180030120010310047c030120010310010302087803012001030240020201bd23100e014006010e022003011001030208180301101002021e0210030120010302040c03012001030208080301600103021e020210100202700103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e01050478070101f30d0304020801090c1f0203480d016301e007090e0141070201e0100e01053c060231a902af100414050331f801072d31cd01e0100e0a060301e0100e0109050301ed060c0207050301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22090202ab0e0a080f05041820090202a6100e060407050428100a0202af10040b093503404e0900,404) else (if page<58 then (0x42002011e01011010020118010233cb0c573804031c04080301060101018219d60209018219d52002085806021e09021c0102180802020404020102550200349e01022d33f502022d33f3020233f302018003010187328101e007090b04413409012f33e60810311f250701038d04030c15050104030c0312050101e134e4110301039801050394010503910105038d0105038804031110050134ef01022e2d30fc03a304045b30fc02f132103e060701359c01022d34f102022f33d4019d0302349901850202349e01042f33f1027e04022f31ff01e007090b044101310a022f319702b10e02070702070f43300c02329401e01f0908032d013f09032f33c70e110904040f0a180e0a270a0e0235c601035b34ed020333d710473f040334b00a0e0a07111807122d0a0303a6010403a30104039e0104039b01040397010403930104180402621805030c020a030333e701800604025406000180010130b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a30467030233f83e2f0302602010510400,404) else (0x20e0202040c10030130a403833037040260200202348101042f33d47a030302d83842030308180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f040201b533a567030334d001045b34ce020433f6010433d47a1807015906002d2ec50180030132e102c9107821050134a22068041d050101f807030e1005012ef01b018801a70f31181020180a0201ff030509070906012f2ec1047c0458060034f2010101800101039a5a020101892e3483100641060230fc02db1006063b42070102ea0c3d03025b30fc02f10110310602180731030302f62d104104010004411f02022eef02b33d43081722070106022003011c0101080103021010030118074137040201ff05010b0d0a06011801021e020803010401011e0102180802020602020101f80106030401f9020411040333c906087010081001570900349c01022d33f1018003010235ce1a1852050101e333cf01800302028f33d2790422050135c838020335e818361c040101f806011110560600018001010820550300,393)))) else (if page<62 then (if page<60 then (0x18001010404180301080810030103f1172ed902ea1f025e07026020025f040001e901fe01050c050201fe0105040810060101fe01050108050301fe010504050a095e08000180010104021e0301040802020206180301181b02d1018d040204100202020e10030131a101fc0318295b06026020020234cc0103041c040301018001032001032eea03e7051902025d070035af7c06030301fc03030e10050132ee080877110b025c08002d34ee02012f850102432eac03f003010180010130a302da40084e05012eef02ea20204605012eef01042eac03ad024104012eef02ea40083e050131d940103604012eef1a02e120100f09012c090102022003011801012eac03a3102716050135af7c0f0c0a050130ff02c9206107180607011c01021e020403011e01021c04020202025b0300349d01022d349b02022d34990180030131d701be0e2c0711012d080101d001fc020401807c020121050132932807030332932b0418070501349501042f3493067a065a060001800101028f2eef02d33d23050201f82eac02d35a02043f070108021e03010804020202021c0301081010590400,420) else (if page<61 then (0x1e01f060338050301e01f060b040401ff0603083005030196019a0e1104050b07050196019a0e1107020803080546019a1f090902131a05090201e01f0306083306030603040a0707020404181b023b0d0103ab2eac02f203035b33ed020433ce1f0140040234c8011030390501338c0818062238060102a80e1109040430093709011503020401070a2608033d01e0090610090b0f060111060a0d0201f91f06031a1e010936090101e007180c040501e01f0903082d0f0702080907064002083108011f03020c121e0109082e0a0101a91f060b33112c070132b101be2317071106021f0302043807030e2809015b33c7180a0202030a04200a0338182203020711070c050711181909021f050c03071f0908010e0a1818080231d01f050408271007035b33ca2304120c180704020b1111071217071209025b319702c80e1138060301a001901f090f19100f08031f05010b0f05061f09090e04065b33c70e1104050b0c0a180e0b03011e0a0737080a070202b00e0a070908072908045b31f102bf10090f0821180903011e05020b150a10050a0901270d0134c20103135a26030118039a4d021d050135ab0d12090803111c24090235ab0e1109081401041701090810021c0f0130e31b6b01e003250830261a0a0130fc02d31868040233950161030201e333ed01035e18060134c2010333e76d020234f0066703025a1313030101e50a090730390602319902be181138050401e333e6090f08090107100f0a170c0232eb0e32030435a90f3149040301ff03020408050233de0968060210060135ca67070108090601045a20030335ca6e0c0204600600,603) else (0x1b534a5047720050102021c030135ab027b08040202060202040418030102e9019d329118370502280102020e0202040c0202080810030131c201890f6104001c03ea020134c00102349701022d3495020233e901025b33e70202338f010234af010333d41302025b34dd120180040133d01f0179040101e01f020603011107030204087009011802e702316c050133ef01045b33ed0110040202e7021c1008690601039159020138010321171849040101e01f03020438060201e01f03020c0503019a020b1109050401e01f0306040401e01f05030501ff030204040401e01f06030805031801e00711070a07070331e901e00127040430070201e01f03060b2d060231e901e001021c05064101e001020b110908080401e31c0903050f210702030319090305141c0802019d31d2020b0110090b080504180908030c0a17080201020b1109080f0a07100a0232ef0102150e0208072009400b0131e901e028030602b00e1109040430070302b00e1103060b060402b00e1109010a060401e01f0909022d060302b00e011009040b29013f0a010201fd050705020529023e0a0102ad0c130903080c24080231e901e01f0908012f070301e00f10090b2d060302b00e011009020d070401e01f090b042906030f02a10e030905070208220e030c0231e901e0280831023d07010401dc041b0304020434043c600c00,509))) else (if page<64 then (if page<63 then (0x31a101fc01021804021e410f0901670d0001e333d4018d030134e601022d34bd02022d34bb020233e30180020134ab7d060f04012d32ab01ff101117500407660a000180010101e333de4031130501080102041002010e01010801020c0408030104020a0208680402020e0a020c0102080802020404020102650200339e420183030134e801022d34bf02022d34bd018003012d34b640310a0e060135e601022d35bd02022d35bb020234e301023489010234dd010333d4018d020234bd01042f34bb027e04022f34b0082063050233ce1f014033050231d9018012030235b1010303a6010303a20103039f0103039b010303970103039301030c02720c0402018833d7018003035d34b10c740a0264070031c2019802010386010202ea0180020120027e030102027c03012008020202060202040478030120100202020e0202040c0202080870030101f9030903090725020a024d0b01043c020208380202103040030120230e07090109050a26610b00,370) else (0x32eb0e122049050235c101045d31f102be0940050334b7202031040235ba010834af020f190719210f080901018934b17e030233d70a0272040234b1092057040231ff01d808100305074101150a0233cf0878030334b10971030301b732eb40030434ce0f314906027007000180010102040c0301040408030101b333d40240160502020e026f04000180010104020e0301040802020206080301040c046d040033d1010301e333cf08018704010180010102bd32fd020301e32b33a408285f0601019d31d93003032e01e033ac28203f0601019d32890f2030050133d70277030233a7010332d451020332fa2b4f10040108020e03010804020202020c030101e333cf0187030233cf050182030232fa2b5703020808020231d602d30828071039070302d12f8502d3080f08402107090235aa010403940701080401100402020202046904006f2ee50202592ee30180030131d0110f200b3d090868090001b733d4018c0301018001012d34a1070701090718110829200c0106021003010c010133d90180020234a90878080905010801020e020803010e0102080802020602670300,420)) else (if page<65 then (0x432fc9018003015b2fab067a0674060035db010135ad010134ff010134d6010101e301025b01022d34d4020133fc0101018001012e35a2670301349e01032f33f10261040101f72f8501b301cf1118072608010801010401010273020001e134d50201358d01022d358b01800301018934a10303080109022a04080703340e0101b633cf018003023585067a030234b10940310402338101fc0608064f210406720a000180010132f620402804012e01b42eef02bb170719490a150a0135ad01042d35ab027b10050102020c03012eab02f012400f09060135ab027b030332ad18039a4b08050202060202040408710400358a010234e101025b01032f34df02022f34dd020234b30102018901035b34b1020201e30103018833d702022d358b0203018934af0203018833d5020180040101e333ce1079040134af020a0274050131c21f0169040130ff01f001132319013f08013591010335b1010433ce10020334b109400302359301045d34b8202039050135ba60020201e333de401920050134a9087803025b34ba7108700500,399) else (0x1cb04022b03033e110801018119d60205018319d504027c0406017c02027b040001fc0201216005011b02da1010570501181b02ff52040101fc020141040201fc03020401fe01212040050103852d133f04011b02da20401705011b01b201bf110f0a100f0a0d7a0b000180010101e133ad0f04085c06011c03c9020232e1038b3e030232e1018a01c00f58081008080102020479040035b00102358701022d358502022f3583020234ab0102018934a902025b5b33cf030203ac31d90180030101b633cf067a040101e333e60701035e060101895a33de030331e00820030230fc02ea07011051060131a202a5030418180849080101e3319702b00a020339070233b2010632ab010631cf01f80d1b040332a601fd0c0319200602319702b0260202021c070234a3030309190b11044009015c2d5a33ca0c040527070307380c0134a60a031817090c3408012d34ba0203018934af0940040235c1010431e8202031040133ca020c090d03201d23090130f701f80f0b0c41060233e607014021050101e333d610180811100f19090134ff0d124107030e1008013395201110120502349901910718181127070335aa010b31d1070810181108100f0a0f780c0001800101020602770400018001012f3583067508050104020603012d31f502f0040609151b0802040102023e3c020402040701080202750400,506))))) else (if page<73 then (if page<69 then (if page<67 then (0x39f0101039b0101039701012eef02f055030133c707110e02203207012eef039d022604012eef02da4008040201020235040435b9020205300b0423080101c0300807040201c0010538060121040102cb26190908101a07013f05050711050328170a0710010613080101c020180711050102d811090f201806022ef002cb2619091806031c010702d81a0f110805052d34da120707090f0b080101c020100f040201c0201e0109050119072018040201c020100f040201c02018030301c030020401e01008070305010e012120071a07020186090001800181020030810180020131d302040539040e280180090001807f020035ad01022d35ab01807e040001800101181b02ff4d040201ff413b03021b02ea10401205021b01bb01b6110f0a100f0a08027d0c0035af01022d35ad0180030133af01fc0d2611050233af028306260c0540070133af01fc0d1244050231a22901fc1f07040237210901338f029c0d262d07030e0c090135d8010435ab027e030232ad181b02ff4e050235a820204304025b31cf01f807110e02203a09022d32f902b707310a0e2b027c0a000384010202ec010202cf0102020202022d35ab02010180050135aa06020876050135aa060218040235aa060a1066050135aa060238040235aa061a204605010240407b0400,485) else (if page<68 then (0x1910e0121160a06042d32fb020732a101c0020632fb0108018801b60207019f0a3003050289010730a901087901c0020701b12e020807050301f10703042105020804030d090204251c09020a350505070709011709020f0402b70a040305072c150a022f8501b301c0172805035b32af019f1f3a050402ac07180238050401c00137030401cf0108019f1802201805045b32af01b707231707070301c0380205121709060106060301d70a1a03041a0501040611030408030703021a040803020c0e021e060633ca04180704021a1a080502d7021e021805021108026701d50209100e1909100e0a0201e11707050c05022eea1b01b2019804062eea1b516a018f10300704010e0a0f08070830080301910e011908070f0a1f09035102bc1d03042f851a02e120040501af121f03052f8501bb01c0031d0505018d0401cb040d050531dc01af140c070a06055a01f13f090810060401c00f120f0f05030a0f070a06010e0703019d30c101c00f070a10030c090301b101e2020802ca4603071001030b080302ca01090287010901ff010901e70a160a1005050a01b60a20030d050a0803029f380705041808050909020f05050f08071b08080806080c0212200601060b060302b61e122108050302cb0f09180f09180f03060a020b0c2f0703041d040101870a0033e6010133b8010131c2010103ab010103a7010103a301860200,515) else (0x1e01030e0103080705040705030208090101bd031d0a18050301c0200717011106020b029d07050c140e0a04060c02080e0e0201af181910040422070818090f060332fa29080a0e10080703200b0507030503070801019f1031030501c020020501af121f030501af18191004041c140c0309040f0703011e0504080f220e08030304081005011f0c10030c0b0302d90830070805030c140c100309030505090102b30806015e05023e0102202002021e010201c0201e01160502300103101002020e0102380103180103080802020602020101a0040d100f050301b40d1003052f01b1040c010e060301b7010801a70a020702be0505040c040b07030401dc040c010608070302b70718030531de0198110e0a05042d2f2d31ff01e010060501895a319702bf17050631a701e0020702be0a0e030601c1030b020807060331a701e007090b050431a701e0100803050401e0100206328101e702070902040703550401d20a0410040403410a0231a701e010030602be0a0e020b04033e080201c1030b0d09020208070d340b025f01990711100f11300802010e0a0f08071907035b34a1030903150c07050a0a280c0201a701092e020f06037501af020f31050401c0032e0e04030f01a007420404019107113804040199072103050106120f28050407050c0e021e0a07210101870b00,498))) else (if page<71 then (if page<70 then (0x1c31a020502a407110818050501bd0a160a180503019f1038030401af1120070a050301c02007170404251a02081f180805050710010e0902028809100f1905041c080c11130503019f1034100403141104080703090703019f241d0305043401ac0c04040719080502ca1f090b0c0908100804018d01d6030709070307031902b120410404019d2eeb4a029c0f10081809190a0407070a0706030807111801020c0d026004018c030c09073110040a032d02e3031804040390030e0a030b060201b60d040f0a10060402ca0a1603070e0a07050a0a0709050a0a0202d1121e030402b7071107110504510291100f3005030702dc0205018d0401cb0424050331d0281703071e060301af121f0304180217030409100f08110504281703070717060302ac22370304080f041d040402d9082003050708090729050609100f110810060402e120070907050302ca20410304100f39030412200703040b1d100106050302ca49020501d70a1a04040302d90804200c04060402d4042d0303050302b423020b131a050208031a1f05010805021001d010080a07063107090201a71a0906330503038902081a0403050a08010a080602080709081a020309090d0138010201c03806010523060220200202180102300103101002020801023e010301c03f050425020801870800,492) else (0x711010f1a07060401b718290601051c070201b001c33c03044902b7022d0e050301c038070509130602029e41070e040f060201c0200f0f040401c801f90e01090601090802060204110404050304030e1f060302d3061a1e0106030f080107070a1f121e0603210707050b05030185019f07183a050401b201bf1029040401c020020505051008071118070401e10e0907040301d007021e021d0205080202a937040c0c0703020d090101e010070701053907022d2f2d31ff01d70910070402be0117020f050301e0100906040302bf0a061504040401ec0405030338070201e01906053305020705030a0f020d1908030c09030506020f08111f0a0202aa0e3a080403029e18290e011e06021b01a201af080a100f0704081c0c030430bf02b1090e19020420080332a101c0271804035b32f901b7390f050301b709310e040301c0013703042f8502d9111819050407090f081105045b32f901c030040501b60a2e020807060301f10a0418040202ac03300f09050301b7093f0315050201f0080703021306025538019e0119050602bc010838019f09100f050501c1010610090603052f8501bb01c303063801a81003073801ab0d0b04190604018d0401c308040d0604019d31df010907090f08070a100b036001900f09073106056001900f091820030d08030f05230305190f20030401913f0a03050707310307050504060e030407090f1907090f0a01870900,530)) else (if page<72 then (0x7111335040330b8019f19170404018733c7071f020f060401c10e29030302b4190f052405030a0e0208071106041c0c110c180503019f30020501b718020501cf1811030501c00f02051008010612050402b00106071a1a0717080301b0071831040401cf010701b70107019801a618022f050402c9010602bd31020501c02102050f3003070e050402b30141030502c9010602bd01061001b038030502cd010601e901061001c0020601a618022804051001db0d030502fa010602ee010602e501063e010601ff030e0b2a0506300107100f12030601d80a02063801073f0307030606070709040301c033020401b718240507050201b7182a030312061a10040302ca0f11370a05030609060b1e05042101fd020903130220051701060c0201cf080a1a04030a0707050704060202b81f1108071f060307180a070f1a050212090130010220200202100102380103180802023e01031e01030602100301029e091e01083906024201b607120f1a070703029d08081512020902010301210c0201b718260a051c0f01870800,397) else (0x20010230100202380103080802023e01030e0103060220030102ba0509011829060202ba0503071e230602080d100f2005030117020807081807032d32f901df030501af30020502ab1802080a0e020807190707035b31f8087901b73304020906031f0c0101c0300807051d0601070731030205070709190a0102ba1509011127060202a022201c04020c12200a18050201c0350a050c07060201ac019f1f11040401ac01be020f2f05036e01fa0306152021070301c0031d031b050301c00f11070404241f0104170503266401c0071110170a071001180c010c10030503042c070232f002070509110703130a130b020804215401a801020b1120070307070c16100101c020020501d7091e030401bd061a0a17010513080101a31e0204040d11030402a718070e040331a701e00e020807060301e00712030402a7150a08060503110c070804300602029e1e0a0e121e06021a02b106120703021320090302c910111e040302c9010602bd01061001b010210e050302d40e2a07050906032d32fb01c038040402c9070829040432a101df19030401c031020502d9210205073012030501cd01db02060e10019f3b070707070301f107030410050201c03807050c0d060201c807180139050301c901076001980711103806030185019f071804360603019f2435071201870600,495)))) else (if page<76 then (if page<74 then (0x1c001060f050418201f060401c030020501e0100f03042c0b05030c0504281007030505040c141c03090303020401880a0001e0070c080442060110100202180103080802021e01030e010306024003015a33951102023e060101e0100807053d060134a30303010809100807083a0b012d34a10714041406040711030d080304113109010711070a0818060202a40b071e12050202aa110601210f30070101cf10190601052b070132b32801c8010d010907090f0a032d2801c80e010910090619290b0102b6010702af050901211728070101b70a040c040b06030008319902d60208040402c81003050720060201f709190f0818060231f3018801b61a0807060408070d0b04110603018801b629020f050336030c045d01c0030b010202050703020303021309140331e801e10f2116020f07024f01b0220e12050301b728080a040302b1070831040402b8081021090e060201a80705020a020e28080302bd1002061f0208071905032001c018070514060301c02b0d030301c0032d03042d32fb02062e2d32f901df0405338701d00205019f29020501c31c110304030c0c092004080703070402a5030701c107073b04042d32f901df03050a0e02080712060401c201077501a9172a07070707022601ca0f071008071b0509022d32f901b7390b0422070134aa0731030334aa071120040307020f1907192101870800,513) else (if page<75 then (0x1ff0a0e0a07032d070231d501b3019f5904032f8501a201b00752050301e3028d432ec7080190019f3008041b02d112070302132908036f60019807182906045b02d02eac2302d005052f850107028f432eac01b301c00505432eac2302b61a200604432eac1b0802b6291118080332b101be022117050302c9010601bf1001b0102f050402b401071001b01028070907110801321404030a0410070102c9102f030501a201b20e310e050502c42807030d050301c038020418070804290504029c3f030e100706031f1a0303091504030e0901380707070310010d08012e309902b13311070510080201c020180705050201c0201f030401e018020537040c04080703020c090101d70910030501e007090f040401b1040c040b0335070230881b02cb0f090d1a09180903019101ac142803050f0702318e0d1a0a0e0a060301bb019609111f020f10010e0a02018d0401bc04120a04100b0902308d02d70a200405018d01b60a160a10050a080231d52707018d018f21090f070213160c030283111e0f0109050908010801d80808080a050336080a010401ab020208291b0703019f2808210404019f1031030501c00106020b01091820060501c31d10030401980401a403101904060207090b0401e308050f040301c1021d13040401c1022d030501c30429030530f92d031d030d030c080304019b04081c1914070404019f3d10040502d40420030602ec0107029101070401dc040c040b060301d6070d130a150a0306090101c020100f040319071005020503050401880a00,573) else (0x1c020020501c11f1c0309050201c0201f030401db2103030608060101c020100f040301cf1810080302018c07000201f72f8502d32f0502080840030108043c0301380820030108021e03010804020202021c03011030020220100202380810030140040c0301083802022001030818020210100202300103100808030102b30806011f2018070201c020100807050140010320040401890400328101d10f1004050403090403050741080102b201060401d10b100f050301cf14100c04030198071a030501e0100807040301e010090204050301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e30070130a101a301b7093f0502061b0f030401b71a0807031d060202a5071110280503319601e7040d040331c401c02e0a0403019d30a901c02905020807032d32f901c00305018801b60a31040401c50106019f2912070721060101a71a0807031f1f070101b7280818040301a7013711040301c038020403110d2807031e070101c030080705050201c0300f030401f0080703021c060102ac3f0a080609060202b13f030e0703060702182703020c07050418090101d908010605091301880800,451))) else (if page<78 then (if page<77 then (0x1920401a811071c041f020301070c0101c0031d030d0f0602141d0b080c0502019d30b30201be021b220203090a0202f404030904030803018e0900101002021b02d1092004030c0440030120023e03012001031001030408020202063803012101ff0418051b02030e210a014001021001020420020101c00b10081c050108180201201010030101c020100f040101bb0c2406040240010320010302b13c060510050304020e0301400802020206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101c01b21030201c0201c030201c030020301e0100c030401400103200103100202018d040001e0100c0303063807010402a606022e02052e0801030c0c0920020a0222090102b00c24140402030c090c0c200321080102c5010602c0010602bd010602b8010602b5010602b0300c030905020402a7040109170b05140702180c0101e10311103c050301f903041d011f060401bb0c020501c007191c040332ad01bb0b1a011b03070201ae0201e01505020111080101c0201c03030e060101c01b24040d0501019f1c41030908018c0700,425) else (0x2ea32f91b3711050102a70c103003020c030d090101c0201f03020c060130873602c910100b0d1007090a0101c0201f09040201c03f020501e01f0302040806011c040711030301030609010199010e110f030d0901170a0402c91f010a110504221d020109060c0309090202e80b11030502e0100c03030604019008001e0240030120010310043c03014001021001020220020101c01f110f051d06010818020101fe01091b040240010320010302040c0301040408030102e23e020220200202201e0202319601f0080718050230010310100202300103100e020202c30a0e1c12020802080101c020100e01018f060001e015020701053c070101b001e0100f040401b001cf0e21040501b001e01e030501b001f0020601e0100e0105043807014e02b20e0a080f050418200a0102c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060130cf02c60e2003100602019f1e2022040301c02002050183019f0d1e161e060402ca0711101a011d0704019f1e2a17010906022d02bf043a04052d02bc07033705051902f302072d02df041a010306070201c0201f030401c03e020501e01e01050408018e0700,451)) else (if page<79 then (0x2f850104432eac038a0303202002022001031010020202a40f05042c0f090310090102bc010701d009100305029107090f04042f8502e3100305071907036c01c0030c042c0a0710090201c03f0505080f06020e2908030213090f080140010320020e0301050407200a1a0602030c091b2010060202c03c0309070502400103200402021c03080429050301c708111c030c0601030c090d121c12070201b90720030401c019071906050201e007110f0a10060332fb1106110f1109050a090101c00f30030223060202d9170a1e04021018020230bc02be12030732fa0a0806020f2007032f8502f3270810050201fb04030d040240010320010301c0201908040202d92117030302d908180810050301bf1001c0171805041001b01028070907070202060202019f3030030304010301ae0201db120f0104070202b81f021e1f050332fa1206020f0f11090502080b0104872f8603a90907050130cf02c60e0f0e03130702328302ec12020705060101bb14111f090301910700369801013590010101e0100f03023c060101e0100f05040301e01f020501f00f03020438060101c030050a21050101c0300f03021c060101c0300f030301f0050a09040201c03f020501f00f0302041806014d01df040d0f05040a0e01091601900d00,478) else (0x2fa0e0907040202d70217071f050302d007021e021d0205080101c02018070302019407001b02cc020c04031b02d1092004021b02d119030310010301f00f03020310060202b8050a100840060120010310023e03012001031004020202023c030102ee050a1008053b07011b02cc022c04031b02d12903032001031008020202060202040438030104080907140c3007015b34a40c0c041808030609020504072003020427080132cd40020220200202018731fa020301f72eac038a03032f851a02f003033001032eef02f01a100402019d31e0020402c0010402b337020333ab0104019d3290020402dc070920040101f0030c091b050301f30c0907141d060234a6040711090f08111f090140010310021e030140010310041c030101ff090310251b0601319802c927030308040321031806022fd81b4f01fd020903090c20130b0201e130be02e80f020f06027901e702080e0502400103019d31f62a0303100103019d32970908040233c90718180404018901b532fa11090f19070331c401c02e0a0705020206020202a430200303040418030131ef010343319640030210301001910400,425)))))) else (if page<93 then (if page<86 then (if page<83 then (if page<81 then (0x1c0201e030402d61d02010912010504090102b70318071105030f02ab041404060b032d090201b70c1d180403100f1907030607070202cb2817032104030196080060010108010204400201103002012801012401011e01011001013808020140010304020603013c0102380802020404020102c4093309040202c841020302dd010402d9010402d4010402d1010402cd010402c83804030401400103080202019504000402a90205070a020202420a0102a4180d030402bc0409030839060102ad130c030402b02503080435060102bc010602b9010602b4010602b1010602ad18040311300601030c190308040d28080102a10303152905040402c70904031904061e090102b8142904060915070102b937020502cb040218040c0414080102bd010602b8010602b4010602b1010602ad010602a83804060e10060102a1030c190309042b080201bb14200d0309060101c020020501cf111c030306060102d90f121e040202cd1721030301ab110722040402d9010502d5010501e9010501c52018070501940600,393) else (if page<82 then (0x2b4100f19040430d60a0e021e0a0709070901400103200206030134a60418440402018b0201c03d070406021109024001032004020202d9010501e9201803040201b101a0070119390204080131d708100c1b1f060201b90720030401c019071906050202d7021e11040430d60117021e0a0709050201990b0001e0180703023c060101e01807030301e01d0211040202bf020407030e060201e01f020501f80703020c30060101d71018110729060102be37040606040c070202ae37041404030402a4021e1d05050e08090201c0201f030204019807002001020801020240020110300201380820030103c010020133b518080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806040201c020150603010197070002ba010602b7010602b2010602af010602aa010602a71806011105020703040a0a0402040e300a010105041806011108280901050901060901082908024201b607031e1a07070302aa35020502c3040216060111070201b706380a040401c0380601050c100701071101060a38060201bd061d031b0503241d0201091201090801029f08160801090828080202a70509010708011120080801960c00,456) else (0x33f92002021808020233d001045b33ce1f030302b7010502ac0718030333ce0916030334bf010433e801045b33e6020402a616020402ab11070140050120010308023e030120010308043c0301338e180202338e0612030231f302b007071811060220010308010301b53393020402af1801100402020e020202cb09070303040c020202ab28020402af010602a81d07080430060102ad180403112b060120010201ff0305280828060130fe02cb0304110c212208014001020820020102b007070a0e23060201f807051d200502021e020110010232ef07090f072908070202c9100f19040332fb01b60a1f1101070710090101c03f0302040f060101c01f1907030d060102af28020602c4081904060e0b070131ef400202083802022f85038a2003022018020202a8021e1d0a0e0308080102bc1d020301e107070119050301e107111038050202bd10080729050201e1030c1504030d28080202cd1b1d030207031e031d18060202d90f12030302a80711101907011708020f0504100807190703018b01c02602171110070202d9210e030302d92807090701990600,414))) else (if page<84 then (0x240020131e801e103041e033d070133ec01045b33ea04033b050110010202af1c020930050133ec07112a040131cd0401fb04111f0826080101b001bb20030201e01e010917050201e01e01110f24060101fe01091b040301020f0211050301fe01180c1d23060101b001c01d22040101fc03041e1f21060140010201fc030918210502040102022002010818020102de0e0511040101b90719071906060120200202201c02023e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a52040301fc0309084b05033c01031c0402023c01031c0202030101fc03090830050201b001c0201e0402019f5d020301b001e0020401c0201c0201019b060003b1010102b6010602b3010602ae010602a7010602a31c02011130060102b2024101041d060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d02010918070102b20241050902120701221d030608110203019a090001f80703021348060101895a33d7030333d4031047040131d101f807050c050302b007070a0e4101990700,417) else (if page<85 then (0x400103021002020808100301019d329002130d050120200202021e02030102cf031d031b0502019d31d404080910080f111001019f0c0001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe01050408300601232001de01051a06040216200b0101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440030101fc030c0c093f060102f0010220010304023e030133e8040739040101fc0303250402200103040838030101fc030c0c18050220010304100202020e0202080830030102b11c0308042c06010303220311050202b41c03080927060140010204200201100102030c0918031d0310080101bb06201608050102c3101904060e060202a4301d0309070601202004030160019c03211d041b070260019c0328280d0602018101c11d03160503070102b23c020104180602221d030303081107020202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a83c03030915060102a8010602a53c03030e100601432eac03ad02019c05006d01fe020301fc020160040120010201fc031111040201fc030c0c0a05020440019b0300,448) else (0x1c02f102022008020202060202040438030120100202020e0202040c3003012f850104432eac02ea0303202020030140021e03014004020202021c030140100202020e0202040c1001a1040001e01f0302040830070133ca0418050103080708210a011c01e00309130603081409021c01e309130603080f051c0a01018b01c31c2003060602018b01c03f06031806014f3c01c30319051b07031d02cd0407010907081809031d02cd040809101711080204111017030e060201d6019107050c270507030703021c1703020c080202ce0c10090305080707090302d2070a07071905020a0902018b01c1023c0404018b01c31c20090503018b01c33c03060503018b01c03f030501c0011f1f05050401c03f020603060718080302040803018b01ff060308050229273a01c3040810200a090301c11e2005050710070121171803024e01fd3f051305025b01f62eea370c641801a80f30090f0c021a02b118270404018b01c31c2011050302b10a3503070502070901a00a001e0240030102f0010220010302043c0301200103020838030102a20d130b35050120010302100202080830030101e00502170128060101ff0504152022060102ea2102023e0220030102041c03014001030208180301018b01c03f05040811019f0800,476)))) else (if page<89 then (if page<87 then (0x70302020406041e0e120a0102b1170118090f11070102ba0e0118061a09070102a3030e1028050307062a030402c91f19030302b30a022e040434a30e01050616180807090201cf2e02080205060201b70930030401b70a2f0b040301a6070034fb01015001010801020440020102bc09040330050120010201f00c020301f8040320040118010114010101f8010611311206010e010102b00d23100c050102b82b0c090401400102380102040802013c0102380802020404020102bf010302b445020202c03d020302cd010402c8010402bd010402b8380403040140010308020201a5040002ad030c030402ad0804031805030804030d08030425080102bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c1808011302a4020308040e1112130a0102bc0c041904060e070102b8050307170a130d080102b00c0305070c10190c090102b81138030301c0012f0107070602010e09181908060301c03107010605060101b7092718040301c030020501df110807030201a4070035b752020120023e030102023c01a10400,412) else (if page<88 then (0x20e0201291001ec030d170409100406090c0132cd01036f31e04003020838020230100202019d31e0020402bb010402ac370203019d3290020402e307090804012e308d02c91f040302be1e020307240c03032e32cc1804020b060302bd0106028910080704030f0c18030401fc031503090f041908020289180705140502328801cb0806012f060301e130be02e8030401cf29110303080403210404150318090c0806022d32aa028011270a06032d31f202b8030e2a070707090101f00f03020736060240010310020603014001031004020201c001300703040601072d01f00f0504012d0e0301a90b0001f0080703023c060101f0080721040201f00f020501f80703021c20060101c0300f03020401a807001001020801020240020120200201380810030140010308040c030140010210010202080201300e0202380103080802023801030806020202e30e0302040101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a7040406041e06020a050504011802072001a60a00,399) else (0x5b34aa10030234aa010402b7010402a4070903025b01042d34b0020308010334b10104018901b532fa030402be010840040110010308023e030110010308043c030101e5020809073006012d32ab01f8010621060202b001050191071011040201ff03020c040301ff060b10040201fd07130e040201f807140d04020f04029d071f050331d101f807110e022f070131d101f80721012e06012e30c1028a0228050234e301032d34b8020333e0010310010334b1010402be010402ba010402ab09020308200202021e0202041c020201ff03021318050231c401b7111704025a30a402cb070817110702318e01f90e02080720070102a80c0c030302bc080403211b060101af0104083002021820020221170202030c18090318060101e130f602b0080711060133b301024001020810020102b007070a0707022008020804030d0b041107022f8a02c02808090502437c01b7092702070f080102b0010632ab01f807071a21060202c9010501b7031c0303080403180412060202b106050231050301e132f2041e0e04080a080202b1070831090e01a90700,409))) else (if page<91 then (if page<90 then (0x1f00f091906190101af080001f00e010938050101f00e0121040201f00f020401fe01091820050133ab0103019d3290040f04012101fd02090315200e08016f32c30c030101c03e0105040801ae07006f32d202010c0440030101fc03031504024e0201fc0104140602100103040838030101a90315031028060101f00f03061823060110010304200202081820030140010230010201ff030618230502041002010e01010304090b04100c07013c01023719920205391991020836050201ff0418052b0502301002020c04020132b301f0010d010918070401f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101ff090304022f060101f00c020401f9030321040201f00f020401fc03091820050102a40a030f2015060102a1030a033405021001ec03030109072d080202b30a17101010060102e002080b04011a02b1112e050408040801339001026f32a302020187328d020201f72eac039d03022f851a0383030233b20103019d3297020302f7010302f2010302ef010302ea010302e7010302e30c0201ac040002b0070302024901a90700,425) else (0x2bb30070904010206080301020408092703020104060a0101c03e0105040501b1070001f00f03020438060101f10608050537060101f00f03021c05025b32b301f1020c050402aa010732b301f1020b0109060301f00f0306040301f00f020501f10e05030401ff03020418050201f00f050517050201f00f03091505020501030401031007030105040503060a0e0802030c09030a0b060206080a0f0820060101f00f0504191f060101f00f03061b050201f0030c030532b301f0010d010907140802030309090c0c03070202b0010732b301f00e010919060301ff05040118050301f00f090316021d07017601f0060903061f070201f00f0a1806050201f00f0c1804190601030c0903090c0c1408010503050410080f07020c09070c0805030c091305030c0602040809100b040811080132ef0f050718040c0d08010303090309150603030c0903090c140702030c09030414110c080101a90e01090714060313029d0e01091806042d01f00f0901170313080213029d0e0124050432862d01f00e01091b040f0a0a0101a601c027180302040702018b01c03f06030801b007000e0240030110010302083803011001030220020208182003013001023e010301ff111015021006010c010101fe010504053a060240010302080803013e0102301002020e0201af0300,493)) else (if page<92 then (0x1ff050c100120060102130a061d0501329601b10721040302b007120f0f12060102a60e0901210f060101fb04030e27050201ff05011b1d05020204110d1a050232ab01ff070a07050401ff11010609050301e404180504170a0701083802023e010302a607031502190208080101fe0105011b05030501050c070320070201fe01061c021d060201fe01051c071906022301fe010508110a0316090201fe0105012a1107070101c40408090c200507010204020232a701fd02060635010408014c0401fb030b0a2d0308014001020802020102b7070a070917090101b7090003b1010101f503070e33050101f806011130050101ff081029040101f8060121040201f807020401fe0111102005010801f60105020a080d1b0801b60b004201014001012501f8070315072707010a0101380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002be041d02010901b2070002c950020110023e030102023c03011008020202060202040438030110200202041c02020818200301103010030140020e030102020c03010201fd020403053302010a0a01019d31e0020431ca010402c030070901b10500,440) else (0x3c0101020e300301021e0202101020030103030903020418170801380802010401b902002501f8070302020139080101f80703020c050201f807060b30050101f107050c040401a907020601ac04070a070722070102b0071107070121070101f80703021c0502319902b106081905022d2f2d31cf01f807060431d101072501f8010611050301f80705030401ff03020c040301e10106070a050331d101f8070a0710060201f80711030d050202a50713020c0502042501f8030601e1010601c1010601a90702055b31cf01f8010611060402b0010731fe02a507070a0e060330bf010802b0071103055a31d101f80308019907070a07070220080101f807050c11050202b0071110011f060102b007110707041e070101f807031e031d060102b0071f0202021c070101f80703022b050202b007030411050301f107070c05050301f807140418050202b70302021805030f04029d07110e11070202b00705021a0f060201e331cf01f807180a0e070202a5071f04020b1101b8080006024003012501f9060502013a0701080103021030030102a4021303022501f8030411042d070132ab01f8071110050201f906051309050202b0010631d101f807110e02210701080103022002021010020201f80705130a2001b70700,474))))) else (if page<100 then (if page<96 then (if page<94 then (0x40c0202080830030102200202041c02021010200301023e02021d02cd040809270201bf080001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a080102070505041107011101be0a0004023e0301380101021e2003013c010201ff09180b04050140020201bd040001fc0303060830060101fc0303090c050201fc03030e0729060101fc03030618050201fc0309030401ff03060810050201fc030c0c040301ff030e07040301fc03140409050201ff040d0b0520060101fc030319040301ff0301180c19060102a40b010b050b0218080101fc03180414050201fc0318090f1106011401eb0a0a0d03110c080130bf02b102031306071c0201bc0a00338301012f85010201f72eac0390030102024003010401030220020201fc03110b0620060102f520080e040101ff110b061a0606013c01023e020403010402020101fc03040d111f060201fc01022107190101bb08005001fc020141050131a502a50e02023306014e0201fc01040d32070101f903031e2305016d01fc03030301fc0201212005012d01f00f020205011703130a015101f90802160a06080f090101f9060a1719050201ce02110e021706020402a00b0102020c0b0213070b014302a4020111070b07034f02b5070810021e0201ba0900,495) else (if page<95 then (0x420020120010208010204100201181b02d1290c050110100202100802021c01030c0408030101e00711030201e01008070401200206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c5040001e0010f01070705070101e0100807030201c4070002023c0301020602020404380301020e0202040c02020808300301021e0202041c020208180202101020030101ff03011d040201ff040d030301fc03090810050201fc030315091b060101fb04031e040201fb041110040201a007011704035b31cf01f906110504042501ff03062c010701f808090e0217060101ff0301180c050201fc0311130414060101ff04081014050201ff0c1c080c050131d101f80708171108070101f50a161a0601c10600038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102103001bf0400,376) else (0x1f00e020201fc020101cb04002d34a8020301e333ce10030234aa010402b7070903025b01042d34b0020332fe010308010302be010820040110010308021e030110010308041c030101ff030510180501101002021808020233d01f020302b7010502ac0718030333e801045b33e6070110050120010308020e030120010308040c03011b02cc020c200502081802021b02d11903031010020202ec09180303100103080808030120010310020603012001031004020202020401c9040001f008020506020703021c060101e018050211050101e0180703020c060101e0100f03020401c8070001f8060130040110010208010202200201200102080102021002011e01030e0208030110100202100e020218010308080202180103080602030101e01002043201c607210208060101c7090001b001e0100e01050401c60800100102082001c50300,329))) else (if page<98 then (if page<97 then (0x2af010402ab18040201d405000390010210021e03011004020202021c0301100802020206020204041803011b02d1091010050103a0010220020e03012004020202020c03011c02f10202200802020206020204040801d1040001f00f0302041806016b01e01f0302040801d008000e0220030110010302081803011e0210030120010302040c03012001030208080301021e020210100202020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c04200301100103040818030101ff030910140501101002021c0410030101fc030309150f060120010304020e03012001030408020202a103180d03080601041c020210100202100103040c04030101f0030c09040401f00f05040118060220010310020201cd0400181b02cc02310501181b02d12e040101f00c03041d050101f00c030918050101e01c0303060801cc070020100201101004030101f00c030301101002020c020201cb0400,356) else (0x18010101fc030c0c0a05011c01021e020403011e01021c040202020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c1003010818080301200206030120040202020204030133d018020302b7010502ac010502a40711070101d9060001f807030e1005015201ff050c010f060101e1030301110c0401d8080006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d703002d33f3020101f806010e13050101f8060111100501040f0c0404015b33ca1c04040301d60700080102042002011e0101101002011c040803010601011c010218080202040402010201d5020002b004031110050102a20d11020b050102b11805060401349c01022d33f1020234c6010333ef01035b33ed020302be010402bb010402b6010402b318040201d40500,342)) else (if page<99 then (0x801020e020803010e010208080202060201e70300080102041002010e01010801020c040803010c010208080202040402010201e5020002a608020234a40d01020b050134e601025b01032d34bd02025b01032d34bb020201e333e10202338901022d358b020334b101032d029132fa030302be010302ba010302b7010302b3010302af010302ab0c0201e4040002021c0301020602020404180301020e0202040c020208081001e104001c02ea020131c219020101ff030204081001e0070002041c03010208020204041803010390010202100202040c0202080810030101f8060111070501021e0201df040001fe0105040810060131cb01ff0501080d0601de080004021e030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090031a901022f85010201892eef0202432eac02f0030102022001db0400,334) else (0x1ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d02000288010102840289020002020401f90400020404030102060201f7040004020603010404020108020201f5040035b501013589010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f3020002020c03010206020204040801f1040002040c0301020802020404080301020e0201ef040004020e0301040c04030110020201ed040008020e03010804020202020c03015b34aa02032d34a8020301e333ce02030808020234aa010402b7070108040110020603011004020202020401e9040006021003010c01e70200,306)))) else (if page<103 then (if page<101 then (0x1c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f102970200,278) else (if page<102 then (0x1ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d0010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001d5010101c902bf0200,280) else (0x34d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b902df0200,278))) else (if page<105 then (if page<104 then (0x7303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a0101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019a01010195010101910101018e038f020001a40101019c01010197010101940101018f038d020001a8010101a40101019c010101930389020001930101018f0101018703810200,274) else (0x4303d902005f01015c01015801015303d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015901015601015203cb02006701016401016001015c01015701015303c902006901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c01017703a90200,222)) else (if page<106 then (0x2701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501012e03ef02004301013f01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005101014901014501014101013e03df02005301014b01014701014401013f03dd02005701015401014f01014c01014703d90200,216) else (0x2b37ab02002b36ff02002b36fd02002d36fb02002d36d102002d01012b36cf02005b01012d36cd0200018701015901012b36a30200018701012b36a102002b35f702002b35f50200018d35f202005901012b35c902002d01b602015901012b35c702002b359d02002b359b0200029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f702002d32c902002b2ff10200152df702001804e7020002a701022d712f8504cb04003504ca02002f01012701012301011b048102003101012d01012901012501012101011e03ff02003301012f01012b03fd0200,273)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810).symm
def seedValue (i : Nat) : Nat := bankIn (if i<6846 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<6846, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨1531,0x24a08003e01c20c105802801220870340184052020,71,0x4450bdf956d25b02a64b6e114822842a5889c9a5333aa69f8d131a0b34366868d0b9a18342c5560b7985fb212e06d83a8074d22f01de8ca40390114c2148b7318dc27d835240de8b551f1e32ec800891212ae6aa4d531aa235386a5431a83e72942057003a9a9635326a90d539aac20d02558038033132626af44ac0920126231b40d1800f⟩,
⟨1531,0x12503e01c20c105802801220870340184052020,27,0x6d85e110970f3a4278bce979e0bf624c4800891212ae31b44ab1aa9354c6a88d4e1a950c6a0570c989abd12b0003c49014a1⟩,
⟨1531,0x9281f00e106082c014009104381a00c2029,43,0x49d086a0fbb0e9a1fb43aa05fb19764004489199e07200cc445308521262068cd549aa63544255cd5c106535326a909f60d49354e6ab0834095635386a5431a815c294206f4c989abd12b031b40078920⟩,
⟨1914,0x1bab07c03841820b7058028012208703c01a008203701900c0052020,62,0x3c213b52ab05d9cd0d1a7e33aa6748869952d0bf20fac5eb897c2edc240884b8fb2208c04642bd8bf421440fe0c8c007000ea6a584430f9b0e9a435093a0fbb11146aa4d531aa2357041949f60d4935386a540de88a610a40e40198893103466a64d521aa7355841a031a815c32626af400794a1⟩,
⟨1531,0x4940f807083041600a0048821c0d0029,71,0x61f4ba40f5f2ab05da0d291a1a34fc6750cea99d221a669dc5eb884112f854b4bce8902212e3ec8823151b023215ec40d87f90ef4435093a0fbb1f362228443089b159c3dd02fd93ec35323524d521aa735706ab0832906812ac06f41c8007506622298429093118da068cd549aa635446a70d4a863502b864c4d5e8958001e2480a508957⟩,
⟨1914,0x3757a6e12503f81f20e1064830417808003c0184070030013808003e018,31,0x4220bb40c0934fe2254a96905f31cc17e44be079d0e5a26643b507730eba4278cdf9aa635446a70d4a863529425e70d4b1a990ea06520d5e8c6d⟩,
⟨2113,0xff07c83841920c105e02dc1600a0,11,0x5fe8b7298d834365590aac170d2de65b98bce17ee⟩,
⟨2322,0x1babd3709281f20e1064830416e0b0050024410e07803080e0060027010006002800c,13,0xcbf0ef44278420874d22f00f9c636863529425e70d4b1a99⟩,
⟨2322,0xdd5e9b84940f907083241820b7058028012208703c0184070030013806002800c,10,0x8bc074d10a01d504890c6d0c6a5284bce1a99⟩,
⟨2710,0x12504001c20c906082dc1600a004f8244110087,4,0x21a25d3ca8d9178⟩,
⟨4308,0x89023c10007083601920b0050024410e06001f008003e016,8,0x88e3bfc2410f5d22726944ce993ec⟩,
⟨6846,0xd6388941f20e1064830416e078,9,0x16f62fe8628882d971334e65b98bce17ee⟩,
⟨1531,0x24a07083041600a0048821c0d0029,49,0x10d32dd4206c42890d43430674cd5f074d152c22742f18ace1ee82448bf713ec35323524d521aa714265e702fd895712ea2558c8f01bd10a40e400380075066224c463681a3354c6a88d4e1a950c6a0570c989abd12b0003c49014a1⟩,
⟨1531,0x12503841820b0050021c0d0029,21,0x106814266ab0d539aa435326a5803e05fb066264c4d5e8958124052844ba893118da068c0078956⟩,
⟨375,0x1baa12503841820b004381a0062029,38,0xbb995532266420c83016c1a9219847ba049c09222b383a69a96143c0738d4c9aa4354e6ab080a1ab4001e25d44ab084e2a764e2c514891c35381324d4a04c40a2031b49de85fb⟩,
⟨1633,0x92823811807c03841820a103c00c4052005,28,0xc7e1a547ba02c000f812702488ace0e9a6a580e71a9935486a9cd56106829420224a9d9a9409884ef4d531aa2353813242880c6d⟩,
⟨914,0x1bd707c83841820a1030810407802e01600a4020005,22,0x1c9058802860b00090807c09221d34d4b0f902942022449881a3109c54eca8a9a9409884ef4c859918⟩,
⟨375,0x12503841820b004381a0062029,36,0x24846ab0c6e9aa735346a900c701ce159c3dd01c906613230642cd5e8177354c6a88d4e04c40992240c4830510145252840078975126231b44ab084e277a54eca8a85fb⟩,
⟨462,0xcd204702200e106082840c20410180060010005,10,0x71b02d70188026c39685f9092252844271515⟩,
⟨914,0xdd5085428011c070830414206102080c0052005,34,0x1a871a093818fc3a80e521d781a3c71981440286073881c9aa635446a703a69a95033624c4427153b2a2a01f0d4b1a9935486a9cd561ab4277a5284c8498fc⟩,
⟨1633,0xd37674441214008803841820a1030010406e0300148060022005,30,0x2030ef112f836b02318d001a0e025016782d701880308063009b17e81d342fc86040c6a068c427153b2a2a01f0d4b1a99277a5284cbc1913⟩,
⟨398,0x1baa12503841820a103400c0052005,46,0x37a00c4017e2fd038d89de0e9a0e740a201430cc20204d5304c4354406381058204159c3dd01c9194431f86424c89992d325e64b0198812100f86a58d4c9aa4354e6ab0d5a14a1011224c463681a3109c4ef4a9d9515⟩,
⟨375,0x9281c20c1058021c0d0029,21,0x106814266ab0d539aa435326a5824880f0074e64c4d5e818e02ee21382fd895618da02240078975⟩,
⟨398,0x369da6ece889282500f9070832412208804381c40d003a01b80c005200c,28,0x30ce69d48231a2810cc102495009a0133249d04be0fbb1f48221844517fd35526a98d511a9c2fdc214803f0331126231b40d1800f⟩,
⟨914,0x1b4ed37674449412807c83c81c20c104f824411008703881a005200c,28,0x34202ad88e396e52dae2b240c708a610a424c40d1800f14c033906738c6d17ae4f6cbfe9aa9354c6a88d4e17ee24804f840bb8975⟩,
⟨1531,0x6d3b591a9b0c805c02000f907903841920be05d82e014009f04e824411008704001c40d0030,16,0x2a9238409a689f333e4374488c928a22da5368bfe9aa9354c4fb0bf7113e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨914,0x1b4ed6409283200f9079038418209f048821c10007103400a4040018,42,0x38003ea07d01cb42fc81210bf66668c89992d325e64b01c9044024fa44f83bb000f14c033a06720cdf19ce31b4d511a9c17ae4f6cd4a863529424fb0246924027c205dc4ba8555352c6a64d521aa7⟩,
⟨398,0xdd5674449412807c8384182091044021c0d0029,46,0xd3a9713345062a8950170a23962b1055b1a102dca5b5c564818e114c01c042903311262068c0078a6019d033906738c6d17ae4f6cd521aa735584048bfe9ab835546aa4bf7124031b86a98d511a9c35684f840bb8975⟩,
⟨1633,0x1bd6d3709282fc14008003e41c20d006483041760a004f01c40c203801b80c0040018,33,0x109d13865d5c8440eff2f3455bcd3f9a5112f854b482f8999212c1e543cc87620bfa2f5c8391ab135526a98d511a9c352a32ec63697ee0e9a6a6431a94a1⟩,
⟨914,0x6ea84940e1060824410e06803080a4040018,62,0x7e18c080ed41dcc84e8fbb2e1a5c288240aa834205b94b6b8ac90cc26510cdc992d325664c40c7074d07245fb8246904b27d85ff49200cbb35706ac4c6e101235546aa4d531072354433089ed9a9c352a18d4a508975126229806740ce419be339c636855527c205dcd4b1a9935486a9cd561ab4⟩,
⟨449,0x1baace809281f00e1060824410e07803401840ac029,16,0x27d8245011101c1354c4068743106920ce41b0a508c6d001e29809f08177⟩,
⟨1633,0x1baa07c83c01c20c806082a010e048,3,0x63889200d4c⟩,
⟨2322,0x1baad63886041820907802000f006803081500a00480228104070030012008002800a,9,0xcf6073e34304f30a03202440e4ca5199a⟩,
⟨2324,0x37559a2125064025210007c83c01b00d006482f81700ae056028013e09104382000f006803081580a805002400e0060024010005c028008,35,0x5fe882e92db34e66898cf919ef26805368b241aa2354c24486878016088049f438d8084050444f83bb0c6d00240224007992c325a64c0c7f992b0be213042aa9a94⟩,
⟨2336,0xdd56b1c43020c10483c010007803401840ac0540280120082038018009004001f00c8040010005,17,0x427086e0e7c00b063f13cc280c4890e56202440e40449ab40238644cc77199a⟩,
⟨2390,0x23007c83c81c20d806483041700b7,2,0xbfd16e5⟩,
⟨449,0x6eab3a024a07083041220870340184052020,69,0x171334ea5c24d141a2425b0343c00b044024fa48fc8a28ab6155068404ab0d482dae59205669aa2354c2480180074f1228130482593ec0cc20704d4a1a95294225d40d18ce819c8337c673855527c24f4c9ea8162325864b4c98014302d817c4176893118da04701ba00891d8c38cc3478ebc02886424c97815c14c005dc0078392⟩,
⟨449,0x375424a07083041220870340184052020,47,0x109c042039f086e0a0800b09e614062480489101220726a98d511a9c03823af03478e3302d80510176814333346424c7718ff326064b4c97992c325605701ba011c02c40e480090089126231b40d1800f14c015549f08177⟩,
⟨914,0xd37674428012807c02dc100071034010407403701800a4040005,8,0x13321e544be089d0362214849881a3⟩,
⟨2324,0x6f5b3759a30a004001fe0e106c03341820bc05d828013a09104382000c004101c00dc060020,24,0x212c53b8a1c0bf326044e343ca9a7e33d81d88d281a540e9a3d70898152227e44c7cd589aa9354c6a88d4e1a95⟩,
⟨914,0x6ea84940e1060824410e07903400a4040018,66,0xd1c1a521c123d74c14127222824fb07f88e101a9227e44f981b81ba224502fc995632980210c97992b07243b18ccd1944038a070042d8cc6038841c804489310346003c5300ce819be33986369a9635322b38b720f7403822f5c9ed9aa4354e6ab0d5a101227c205dcd589aa935706aa8d531aa235386a5431a94a1⟩,
⟨914,0x375424a070830412208703400a4040018,42,0xd1392a034e849cc7ac98441eb43c94d2897fc2fdc12349f61abe2480419c1c918dc35526a98d511a9c352a18d4a50897519d0339066f8c6d0aaa4f840bb9a9635326a90d539aac35685b907ba01c1⟩,
⟨2324,0x13388242f014006081e40d005902080f8070030012008002e014,7,0x15d85fa07ae0bb81798b720ace⟩,
⟨2391,0x8142e014004001c40d0050027810407c03a01c00c004000a,5,0x3c2138c26645020795⟩,
⟨2392,0x1bd6dd4ed3042020910285c02800e106082f81700b7059027c12c08e04381e00e206802c813c09204101f00e80700320180090040019,18,0x8df1a0d315e67bc7db934b1cd042742bb0cc8198e2fd04ab8d540d0a022408e000f⟩,
⟨2392,0x1bd6dd508404122050b8056028010007c03c01c20c105f02e016e0ae056028013e096048821c0f006803001640ac04101f00e00640300120080032008,30,0x93e99d608803d3400b112427d834187408d4b1a582560b6b8bd72c906a887091aa620346ad4c700e8620d2419c836011c001e44f878e0ec6⟩,
⟨1633,0x1bd6dd505c01f20f007083381900c105b82a013e08703c01a0082030,11,0x33204f6909d1c2448acc6e18e40cc23fec9201ab4⟩,
⟨1633,0x1bd6dd508404122050b8056028010007803841820be05c02dc15c0ac054028013e096048821c0f006803001640ac04101f00e00640300120080032008,16,0x2c1100683127d1a58449082593ec1b3819844ac0f1c227c04700078ec6⟩,
⟨449,0x1baa125038418209104381a0052020,81,0x9f91390109c4be0bf40e5a26647dd80160aec46fc6830e762ff834b09201ab812223a18c6e101235546aa4d5316d717ae6a889ed9a9c0e9e198448a0ec60bcc17c41ce814405da050ccd41975321263bcccd1944325c64bcc96192b05ee0e9c0a0015c06e804701c916e4159c3dd00e094a1011225d449881a3001e29806740ce419be339c636855527c24f4c9ea817735486a9cd561ab4⟩,
⟨398,0x375424a07083041220870340184052018,41,0x1930333a06382fd848d20964900839074d198420243aa097514c033a06720cdf19ce1554d4b1a99101a070463693db35486a9cd56101227c205dcc6e1ab435706aa8d531aa235386a5431a94a1⟩,
⟨914,0x1baada76c844ce17809402000f206801c00c0052024,8,0x1f6824c07d208a510ac21485671072⟩,
⟨1633,0x6c8b58e10007f83841b00cd06082f816e0a004f824410e060,7,0x3cac78d9551238e44f8c6e13f2⟩,
⟨2321,0x369db22ce885c025210007f83c01c20c105f02f01760b7050024410e07903881800b204902080c0052021,41,0x16ee29de612872e130227546a0ccf61a50349e69507ae1522263e206c33093f21ba206e06b20c722942003c4989aaf35326a90d539aac101a6aa4c6e1aa635446a708390ec6329864accab192f⟩,
⟨2392,0x2000ff07903841b00d4068030416e0a004f824410e060,5,0x19f226963d348e3913e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨448,0x375426708003c01c20c105f02f01760ae056028012208703c81a00c004101800a4042018,59,0x4248a7096ed34fc6a0ca631a5034a2693cd2a0f5c2a5a206c4ac0f532eae42589f606011a922444cba992f32580e48763199a038807140db81c010b641c849881a3001e6a64d521aa735581fe4406901231b86ad0816903935706aa8d5a9ab035526a98d511a9c352a18d4a5096e4⟩,
⟨398,0x1baa125038418209104381a0052018,49,0x1a27254069d09398f5930883d68d288f25357c5ff0bf7048d27d8490083381c02dc83dd00c718dc35526a98d5113db35386a5431a94a112ea29806740ce419be339c6730c6d0aaa4f849e993d502ee6a58d4c9aa4354e6ab0d5a01c1⟩,
⟨448,0x99c4122050bc02000f206801f00f00700290120084032014,9,0x5d40b8024a87ca0fb40b0664e02c28ace⟩,
⟨452,0x369821c10486d829011808003e01c20d9064030417c0bc05c02dc1640a4050027c13a091047021c0c003c01c00dc052019,25,0x127d22524c949150f2b30ba616ca359430281641182bb05e600b80bbc76314a1034604701ba0089001e471cce89a3f⟩,
⟨452,0xdd4ed3358c21c0db04001f00e1064030417c0bc05c02dc1640a4050027c13a091047021c100071034018007803801b80c0052019,22,0x7de91c01c3e427450209ed1aa8384878e01c41a9664c4c96190932ac64bcccd192d02b8003cd5311c7⟩,
⟨452,0x6ea81f00e106082dc16209104381e00d004101b80a4042019,68,0x1c1049c8aa48e121c3e3e501168ff1002c27e42200dd324fa4a2889213ec03886834cf79a3a33a24d00423938e29b4471c40e96d7101c1d3cd4a964835386a88d53101a356a56d0d54906920ce41b0a508ce819c8337c6738ce627c24f4c9ea880d06e8022432a064432561614c9607f9126204700d1999a325a05700078a60⟩,
⟨1537,0x7e03d010007c83c01c20c806082e0150087,5,0x15da2e6c6300c5c1240⟩,
⟨2321,0xdd567402000f907803841820be05c02dc15c0ac054028012208703c010404201e,13,0x95620ba5fb83009a5a108e21188e3881d101c1d3cd4a94a1⟩,
⟨398,0xdd509281c20c1048821c0d0029,53,0x1a27254069d09398f5930883d68d288f25357c5ff0bf7112427d84900c6e1aa635446a7048881c403805b9056719a81ee864b8c96192b0c8819500ae011c031c1fec40687f903826ad04ba89310346003c5300ce819c8337c6738c6d27c24f4c9ea8177⟩,
⟨449,0x33a2128078038419007903901a00c204101800a4040005,17,0x18a357238cc816093631bc6ab05aa9aa7038607c80f98975037a6a708390f8f⟩,
⟨452,0x6b1c1c20d906482601000790340150082037,4,0x355e2c147368ec6⟩,
⟨2321,0x24a070830413e09104381e40d006101e00dc052020,61,0x1130025e54b46e885f903da6a58808897c35323e907d10fa31d6a3ed05c88ea81974427844e0aef07d21e54674191800e001d41989aa91f1e4fb03c11948111422184290b20038807045c7093133564f8442e01a3197a6a98d511a9c352a18d40ae1931357a06380078a6002ee31b4a508776⟩,
⟨2321,0x125038418209f048821c0f206803080dc052020,61,0x1a7e34a06218ab797572aa23fb0099909e352c21847d11aa4167a425c1e0897b078425f065d0bf313322fd8488808919d0337c9e993d5323001f819893ec0f046520445088610a407100e08b8e126266ac9f0885c034632f4d531aa235386a5431a815c32626af40c7000f14c005dc63694a1⟩,
⟨3186,0x19bb03c819807402e,3,0x3e884d59a99⟩,
⟨2321,0x9281c20c1048821c0f206803080dc052020,61,0x128a04ca675880a975b1f746ab0bab84821dc46a9c84f0446129c6a9059e85df078225f065d099917ec1e543ce87620bfa1d346390911110c22283c1008919be339c67313d327aa6478ca4085207200cc40d181c1171c32f449899ab352a18d40ae14a132626af40c713e114c005dc0078c6d⟩,
⟨394,0xd3783c01c2079034018408203601800a4040005,9,0xe33031424d880a9aac35726a9cd529aa4⟩,
⟨3867,0x334824a08e02f81760b805b829814009f04c024410e036010006002800c,11,0x17e41f414da0e004d00cf89a0f156c471c89f16d7⟩,
⟨4091,0xd6383841b20c904c02000f20720340150052027,4,0x355e22387368ec6⟩,
⟨4400,0x1b4ed9085e01000790340160070027,5,0xfa411483ed07540b7c⟩,
⟨4461,0xdd5ed3b591a9b12508242000ff07083601a00bc05d828013a07903801b40c205b02200fc07803801b009002800c,21,0x156f3050694c2109a811bf05da4bab952d1b5c3ea084b8fb4208415f8cc79965357a6aa4d530fec⟩,
⟨4901,0xd646a6c4fc1ce0e506402980ee068032418c0a004e824411c088030816c08800c,5,0x135808425ffc9450ee2⟩,
⟨4461,0x37579a412504001fe0f0070832417c0bc05d82e016e0a004c024411008703c81c00da068030811007e03c01b00a404e02000f806002800c,55,0x450899291cb312055bc55b0aa834a668d4d151a1033ac6a04d3e9a822ed25d5ca968b911f5022907d60283324c45b4d560094202a40444a61a8d00246460cb288a6355241c89f616d71ff621700d1800f171c24c4cd59abd197a31b4d531aa235386a5431a8fec⟩,
⟨4901,0x19a412504702000ff07e83e81d80e1066832417c0bc05c02dc1640ae0560298140098048822010e036010006002800c,12,0xbf24a281f411420e002ad8a631a1033ac6a08c431818⟩,
⟨2138,0x6eac494100078038417c0bc05d82e015c0ac050026012208703c81a00c203c01b00c0052020,50,0x719885a126c2414d560dd1264a5d5c84b840e03da45b47f6040a12f81d643ae879532900e4003f1aa2353807045c70cbd33562f5cb6b874d1e366a585649a95114c214803a8070066224c40d1991835320628636863502b864c4d5e800f⟩,
⟨449,0x4940e1060824410e0790340184052020,74,0x708045e053c6ab037905f1202a2530d078449088e27985540472112a38cc75b904812f82df065d0bf213322fd842d074d1e365b5c5eb9a9615924f6cd4c818a122207045c70cbd002433a06720cdf19ce33989f093d327aa6460c8f196b333c66ac038007506622298429093118da068cd531aa235386a5431a815c32626af40c7000f14c005dca509072⟩,
⟨449,0x24a070830412208703c81a0052020,33,0x1011198c3e903ca8fb417ec06d444e888a2dc82b387ba01c127c26520429093118da068cd549aa635446a70d4a863502b864c4d5e818e001e29800bb94a1⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨2138,0x6eaf3460e106082c412207903901a00c2041014809c042006,48,0x310a5d5caa8952d167e2024145874d352c3fb07f8992627b66a6450189e61f2a3e8884b90113570229082418dc1f6841088980ea8111c2df041508280ea852844988a6019d04f84ccf19ab357a6aa4d531aa235386a54839080d⟩,
⟨449,0x125038418209104381e40d0029,67,0x69f8d2817981eb860607f60dd1081406cc4c813ec17ae26c80f993db35426a9c8230ec61f4440445c8890e036a221844501bf03b6071445296e4159c3dd042d0588101a1fe40e09072002425d46740cdf27c24f4c9ea885200e001d4198893118da068cd549aa635446a70d4a863502b864c4d5e818e001e29800bb94a1⟩,
⟨2138,0xdebe7441e00c1054021c100078038019808203801b80c005c027012008002800c,11,0x6a901fc1aa71f48284c808900135526a98d511a9c⟩,
⟨436,0x1bd7ce883c01c20c8060829810e07803881980c204802080dc060029,10,0x69c01b4248007c8a50800f12ea24c45aa8f8f⟩,
⟨1016,0xdebe7441f008003c019808203801b80c005c027012008002800c,6,0xd521aa707f06ab07cd9068⟩,
⟨436,0xdd584001e00e106082f010e08003c01a00c204101b80c0052020,41,0x1a7f2ec4417cc0c10971fd83744207040a133206cc4be1aa4354e284c1fc01b410b41e08443088a12ea65200de807000ea0cc445308521262068cd531aa235386a5431a815c32626af400794a1⟩,
⟨2138,0x9281c20c1048821c1000700340184052020,52,0x2e1a2aa03bd1a100e9a255878d96d715924f6cd521a96354e6388bf70f75142640440e1900112ea339066f8ce7323001c003a8331114c214849881a335526a98d511a9c352a18d40ae1931357a003ca5081b4038206389f08ce619d029800bb8c6d⟩,
⟨2321,0x6eaf59024a08003f41d80e106482f81780bb05c02b81580a6050026012208804382000e206101e00e006c030010006002800c,26,0x6e881ed264a25f0bab87590eba1e54636800f32906a88d4e0bd72dae1d3478d8ac9352a6a58c8c1abd35326a90d538635⟩,
⟨391,0x9281f00e1060824410e0800340184052020,69,0x1a0f053c2ad82f88e10088e385871c09e608e422544be0bf2133224447f60187212e1d340db0f1b2dae2f5cd4b0ac927b66a640f99aa4354e6ab0834001212ea339066f8ce727a64f54c8c191e333c0e40038007506622298429093103466a88d4e1a950c6a0570c989abd001e52840da01c1031c4f846730ce814c005dc636885a⟩,
⟨391,0x4940e1060824410e0800340184052020,53,0x105b12ac69c4d081a0b15885c343bd074d1e365b5cbf70ac927b63524d521a96354e3e405098187036825d46740ce419be339c67313e1323006f4038007506622298429093118da068cd531aa235386a5431a815c32626af40c7000f14c005dca5081c1⟩,
⟨391,0x24a07083041220870340184052020,45,0x152d2f3417e4bab9a962c8669fc7ba905f07e442780e1900113b83bb86090cbf1976061c67413e127a64f54c8c007000ea0cc44988c6d03466aa4d531aa235386a5431a815c32626af40c7000f14c005dca5081c1⟩,
⟨436,0x37af9d107c03c010007803901a00cc05002080e006e030017009002800c,15,0x25f0d52057f354e3ec82098a0335583e6c7fa9068333c6a98d511a9c⟩,
⟨1914,0xda76b235360f906c03401920a004e824411c08804381b40cc02d,10,0x94512df1ba249d04ce8fbb1f486388d549aa6⟩,
⟨436,0x1bab070830416209104381e00d006102080dc052021,59,0x674c82f928a212e374420701b320221de8205099017ae26c8bf713ec27b66a8489f08091a926a903a69a96354e3e4050981b4110c22284ba8ce819be4f849e993d5037a21481c80070354c6a88d4e1a950c6a0570a50880d0ea820a02c407f900ea0cc4c988a600346003c4989abd⟩,
⟨1914,0x37af9d112503e01e00ae05602000f007203401840a0030014809c04200c,21,0x9b213206a842099aa4112a3e90d5389e60fda6ae0d560ff520ca41a0636999e35526a98d511a9c⟩,
⟨391,0x125038418209104381a00c2029,52,0x268067bc8e39abe29b42b249ed913e10123524d52074d352c6a9c7c80a130ef406d02c408280ea820343fc818712ea337c67393e127a64f540de885200e001d4198893118da068cd531aa235386a5431a815c32626af40c7000f14c005dca5081c1⟩,
⟨436,0x6f5f3a20c1054021c100078033010407c03801b80c005c027012008002800c,9,0x1aa412f86a9c4cc8a130f2a0fe03c11948⟩,
⟨1016,0xdebe7441f00f005702b00f0072033010405c00c,13,0x1aa113646a904c81aa708266ab07cd8ff520d06a98d511a9c⟩,
⟨436,0xdd584001e00e106082dc15c0ac054028012208703c01980c004802080e006e03201800b804e024010006002800c,35,0x54b42fc909707e43fa877b040a1eb82640d289a9613646af8bf713ec35326a846a49aa4354e284c1fc057b0b102fd00da1918357a6a98d511a9c352a18d4a50889d⟩,
⟨391,0x9281c20c1048821c0d0029,62,0x7a88dd1212e06cc20690111f2c3e907d9040a13202f5c4d917ee27d84f6cd508d4935486a9c50983f80af616203fc81b4110c222844d96e4159c3dd00c381c135526a98d511a9c352a01d4038063510a40cc40de815c32626af40c713d527a64f84a5089751262068c0078a6019d0337c0bb8c6d⟩,
⟨398,0xce809282520c104c02400f206801800a4040005,21,0x14012283dd008e0146024e18d40f49a95126231b40d1938b20e464b0c84992f328864b4cd4192e⟩,
⟨396,0xdd567444ce0e106082c412008704001e40d00410148080038014,62,0xb7d92742ff24df87dd8d492cc05a042e0018c202802043be04c40bf218d084b02ed0b12022466f9ab5356064b0c9c192b321264bcb72103931b8177084e8779037e2b38cd4192e328864b49c59ab835546a98d511a9c20e44e30c98833100f86a58d4c9aa4354e6ab0d5a14a114c024c40d1800f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨396,0x375424a070830410e08003c81a0052020,34,0x60c0b900f2a16982d1818c01080224ca2192d335064b85670f7419840638198807c352c6a64d521aa735586ad049881a3030e29800bb800f294231b48390975⟩,
⟨436,0x99c41220503c81c8078038014809c048014,6,0x7da0f940aec222844d8ace⟩,
⟨449,0x1ac8ce884001fe0fd07d03c81e20e106e03041780b705702b014006000c004401a005,26,0xc2113052a00616ca6319ec1ebe6a04d411308303460747a918100bf2374404d809d08805284d4b1a9935486a9cd511a9c⟩,
⟨449,0x35919d108e04402000ff07e83e81e40f1070830417c0bc05b82b81580a004801800820300100060010005,21,0x1a83349e5dd87af98283056384072502d605b6070405804c40c685284d4b1a9935486a9cd511a9c⟩,
⟨1913,0x4ce2090bc05002300c103c81a00b204101f00e00600240100064028008,2,0x48a02ed⟩,
⟨396,0x1baa125038418208703c81a0052020,56,0x2381de40a201c12eae5b08b301681213a337066d0ccf18240630c6e16e4354c3dd0d510cc235380638cd4194431f86424c89992e325a64bcc961931066201f0d4b1a9935486a9cd561ab4294225d449881a3001e29806740cdf19ce33980bb8c6d27184e2c0c39072⟩,
⟨398,0x37579bb07883841b40d806803241820b104e824011008704001e40d006102080e004e020,15,0x31c8452089317221e749bf1a26222a2f54bfb96602d02298066f9a99⟩,
⟨1913,0xcdd850025008003c810406e030014809c048020,4,0x18e41e084430856⟩,
⟨398,0x24a070830410e08003c81a0052020,48,0x31c06280e10f74159c1de42fc03f31dc439907fd885c3230652042904c401e00e40038007503e825d481b1aa635446a70d4a8635074e0224d561aa735486a64d4b007c066264c4d5e818c14c005dc4988c6d0346003c0c394a1⟩,
⟨396,0x125038418208703c81a0052020,23,0x3e887da0856036a5b905671070031c6a64d4b007c066264c4d5e818c294224c463681a3001e29800bb8187⟩,
⟨398,0x2670bc04a410007903901a00b203e01e00e00520240108078028006,11,0x17b413f85bb1d82160c0e001b4159c64b0c7f992b⟩,
⟨437,0x1fe0e705f02f01760b805b82c414009f04e8250120087,6,0x8df1a0d26e85368b6b91c7⟩,
⟨398,0xdd509281c20c104381e40d0029,81,0x100314085b0823c829105a206d4195053b213a3eec30b0b3d090c2cd45b58b90023e027c2d2059b0b5216980c7073c10221d5403e199a32ea648cc7e194c10246a58c96992f32563b184ec9aa4072407140db81bf2dc82b38d539ab81ee86ab0d550cc2356800484ba81a3001e29806740ce419be339c673017727184e2c3fc87fb171e20344988c6d20e46a98d511a9c10960630a508187⟩,
⟨396,0x9281c20c104381e40d0029,30,0x48716e4159c3dd0415088e35586a9cd521a99352c01f0429033132626af40c70b8f109620340c61072294224c463681a3001e29800bb8187⟩,
⟨398,0x6eab2ec12907c83841b00c10588274120080030812008203701600a404000a,22,0xd39979526fc42583cc8d4e2cc026f44e5901407841df03c1093114c0337c9c6138b326264acca2192d⟩,
⟨398,0x37559d009483e41c20c1058824010006102080a4040005,39,0xf0823187500504063816e809c098838cc76300250336049cd4a01e416d807a4d4a8012011224c4530007c352c6a64d521aa735586ad0a5098ff3256644cc96190931f864bcca2192d⟩,
⟨437,0xd37674425210007c83c41d00e105c02c415c0ac0500260120080030810406e0290100070030005,31,0x4120b9b887a34e622189bf18e612f842584cc8a780f321e5404084c40bf218d0044893127186a58d4c9931327064ac5aa8f8f0f042980ca2192d⟩,
⟨439,0x6b2353611008003f41f20f107083241820b105002400f00500100070010005,17,0x9d05b613106e8871a2f1a4df8d3f905f14c06a58d4c9aa4354e6a98b409660⟩,
⟨447,0x19e07f838417c0bb050027c13a087,3,0x487caa894da⟩,
⟨437,0xdd504a41e20e106082c412008704001e00c204101b80a404001c,57,0x5e905da04700df871a0988427404087890f3242580db99f22e3c3b8872b0d491c661a3c763016c0288050c0da98c82d845980b408089126229806740ce419be339c9c6007c352c6a64d521aa735586ad0a509931321263f0c979944325a6a98d511a9c031c419c9c5800f⟩,
⟨437,0x6ea84940e1060821c10006803080dc052020,57,0xd9084e25f021b839f002c280c4f309121c661a3c0a2011c0c6836703be1240200606d40420782011225d4c9818ee32586424c7e192f32886668c96903931b86a98d511a9c031c0cc403e1a9635326a90d539aac2942298049881a320ce06309c5818702ee003c6369ab4⟩,
⟨195,0x49421008e044010007201d00c005202000e8044010005,8,0x8dc0b3c06180c0017e026c4988c6d⟩,
⟨239,0x6eab3a20fd07883841820b104e82400f006102080a4022005,21,0xef30d43524bca905f34e64df86740cdf354e6ab0c6e1ab42d025980c64106727166a98d511a9c⟩,
⟨450,0x1b4ed64674423011008003e41ca0e105c0260120087030810407e03a018008002200d,17,0x2160154352423a126e12f8374404e009d001e4e2cd4b1a9935486a9cd511a9c⟩,
⟨450,0x369dac8ce8e5d841211808804001f20e105c026012008703e818408203f01d00e00640300120080028008,19,0x33d82a20216002c0b6c0e10e801f5015d808c000f27166a58d4c9aa4354e65282620bf3⟩,
⟨450,0x37adbaace889284202090a004602200f1070830416209004382000f006101900a4040018,53,0xfa8134249b84c10dd11a922f9823a0544042c38d816782db013e16980e1079917e6425807785f90186131031a0931034629806740ce418da4e30833938b354201f0d4b1a99001e5284c8999b320726ae0d551aa635446a705eb96c235486a9cd561ab4⟩,
⟨450,0x1bd6dd56744494210104850023011007883841820b1048021c10007803080d8052020,46,0x96f1a27247e44a4d3a0ab62e266840c5517e12dca46fc6a48ec60be205b00a202ed0238070853596d717ae6320b61093119d033906738c6d20ce4e2c03e1a963532003ca5098dc354c6a88d4e0ac935486a9cd561ab4⟩,
⟨453,0x1b4ed6467443f81b60cf04a41f20e106082f814009004382000e206803081040700360180080030008,29,0x74d154a1d40504897c1ba2027004e80d905ae152426206340c6a5284007938b352c6a64c7e192f32886668c969aa235382b24d521aa7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨398,0x375424a070830410e0800340184052020,70,0x21b82d712f8280c06889200ea038cc347828202880bb40a1811c038a6840d3f99ef12ac6af8bf70d9c2480400c0e10ac9036a6ae0c6e1aaa354c6a88d4e018e002425d46720cdf19ce419c0c6138b326264b0c97193031fe64acc8498fc325e6510ccd192d066201f0d4b1a9935486a9cd561ab4030e52845300177126231b40d1800f⟩,
⟨437,0xdd567404ce12907c83841820b104802000c00410148080038005,35,0x5b1cbca8f5c34e65bd49bf152d212c2fccb3016810f2a40500a0077c1d8c1c6c31a9a9403d26a54a50893114c033a066f938c271664c4c84992f328864b456716e4⟩,
⟨450,0x6eab3a212907883841820b70588240100078030010406e0290100070030005,60,0x181e27245d80fbb2eaa3b88b8510481e1c5c00b9b9795213a69ccb5e937e31cc42584be0bf313321e5404084c40bf218d0a508089126233a06720cdf19ce33989c61a96353264c4cdc99ac32561e085301944325a6ae0d5516812cc05b08d521aa735586ad0c64106727166a98d511a9c⟩,
⟨450,0x375424a09483c41c20c1058824010e08003c0180052020,66,0x8440c0f2ed42724d3f109d34e45af4b94109612f83eecc550bf3133246fc3ca8ec60be017c40a0014405da04700e116d731905b086740ce419ce33989c6007c352c6a64d521aa735586ad0a509931337264acc84992f2dc81e08ca2192d35706aa8d531aa2353806d40420ace126202245300f7420ce4e2c0078c6d⟩,
⟨398,0x1baa125038418208704001a0052020,69,0xfa4139000a84be09f9007626646830e761ba21e546960f43028005100a1811c34a21c6831a1abe2fdc36703be124020060708d5c18dc35546a98d511a9c036a02103c116e4159c3dd00c7199a328865d4c84992d325e0cc403e1a9635326a90d539aac20ce6ad0a50808912ea24c40d1800f14c033a066f817718da4e2c0c3818c⟩,
⟨437,0x6f5c182098048021c0f006801c00c0052020,24,0x356640a05099aac31ba6a9cd53103635486a88d4d1a9935386a58d4a807c0c6a0cc41d39931011225d40d1800f⟩,
⟨450,0x6eab58f9d008e04602000f907a03c41c20d806082e01200870300104060020,7,0x5cb03d998c831ba5284d5c9abc⟩,
⟨450,0xdeb674049421008e04601f20f407883841b00c1058824010e081030013004001e,33,0x1bf213a67c838d8cd134a8030084b0f5c17ac14e0b24010330206a886e99aa603845980b40800f14c033a06720cdf19ce31b49c61abd09886a50d4a874f⟩,
⟨450,0x1bd6ce809284202090ac04602200e106082c412008704081e0052020,42,0x488100303841edc6ce0d2c1cec41182bb05e62dc82b381810f7402383af076301270c6a6a505b601e9352a25d449881a314c0419c9c58bf418da01f0d4b1a9935486a9cd561ab4357a003ca509913⟩,
⟨239,0xdeb674449421008c04401c20c1058824010207803080a4040005,28,0xbf203bc060003509882f5c31a16c20288425880a0e401d7832f865d8c6d14c04e309c5807c352c6a64d521aa735586ad0d5e94a1⟩,
⟨453,0x1baad36e5d84ce11008003c41c20d906082f81760a004801e00c004101800a4040005,34,0xbbb182b2eac6a0c0c59a4f18fc3d7cc0018261c20605429d0e4a1ba206f03db8ee21a923c38c2e17ee1d8c4e30d539aac35682b38c64106727166a98d5104c4⟩,
⟨927,0xd646a6f2ec2090a804402000f907903a01c20d806082e016e0a004801c00c004101e00dc0600290100074028005,24,0x3165ca87a88dd11a4c3d707250d001dec0b5816d83f0018c026c9c6007c352c6a64d521aa72942644cd5304c4⟩,
⟨1435,0x1ac8d4de5d822010007c83c81e20e807083601820b805b828013a090030012408203701800a4040005,9,0x18b2e543d447a298101ba21edc9c61aa6⟩,
⟨1435,0xdeb69b72ec11007883841b00c105b82c413a09004382040f006002080dc052020,39,0x4274c2f8cd1308842587ad0f5d26fc69447929abe00a835242cd8a6019d0339066f938c00f86a58d4c9aa4354e6ab0d5a000f29426374d5c9abc2d025980c64106727166af4d531aa2⟩,
⟨453,0xdeb69b44ce2090a804401e20e106082ec16209004382040f006002080a4040018,32,0x73e17e4090859b038a18d0a50800f14c033a06720cdf19ce2fd0d4b1a9935486a9cd561ab431ba6ae4d5e0ace2dc84094c64106727166af4d531aa2⟩,
⟨395,0xdeb67444ce2090ac054023011007883841820b1048021c1020780300104052020,58,0x2cd81930bd21d34913970d0316694c84e1a751ccc34b0b940fb71cec62a82bb11bf1d8c17982f8839d02880bb40a1811c038a5b5cc6416c2011224c40d18a6019d0339066f8ce72718419c9c58bf400f86a58d4c9aa4354e6ab0d5a1abd001e5284c899aa635446a7056716e4⟩,
⟨239,0x9281c20c104381a0052020,66,0x73b05761a5817980a202ed0286047031a031e34e461a0b95170d2fdc5ff06ce0cdb2480400c0c596e4159c3dd007798dd354c6a88d4e01c232ea65c0c7e1909325c64bcc96033100f86a58d4c9aa4354e2fd0d561ab9031c419cd5a1abc357a06d4a5089751262068c0078a6019d0339066f817718da4e2c0c3818c⟩,
⟨395,0xdeb6ea44942310bf038417c0bc05d82e016e0ae056028013e09d043820006e021,16,0x1620412077f909d2110451c90f81bf299a211cd0819f218da471cb6b94da⟩,
⟨398,0x1baa08003841b20c1050024010e07802080c0052021,26,0x7250802037854a47710d491e1c6170bf70ec6001e6a98d511a9c10962014833938b10226a58d4c9aa4354e6ab0d5a14a1⟩,
⟨437,0x37adbaadd4e74449417e07c83c41c20d806082dc16209f04e821c06e021,20,0x2dca062cc6416c22cc05a046720cdf19ce33984068c6d31b86a98d511a9c35486a9cd561ab4⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨239,0x6ea84940e1060821c0d0029,63,0x49b0c220e10260c27cc98d8dd11e86672ccf6172512ac5ff09201003036a200c0c7199a337264b4c9599310662204403e0812352c6a64b720ace35483dd0d539ab8100a6370d561aaa20ce6ad04ba89310346003c5300ce819c8337c673017727184e2c0c6080d18da6a98d511a9c109603bca508187⟩,
⟨239,0x4940e1060821c0d0029,22,0x8340a1335586a9cd521a99352c01f01989931357a03bc0c6018714c005dc0d1893112ea5284636800f⟩,
⟨375,0x1b7cd916b1f34424a0d406782380f1070836418209f04b024410e06102400a004000c,22,0xbf494db1a921c6c47c83e823381c00674934126943e2863693bd354e6ab008e06352942003cd54913e⟩,
⟨391,0x49421508e00f007402000f007402800c,3,0x1c001f503e8⟩,
⟨396,0xdbe6c8753819108003c81e20d806803041780b8058028013e091044021c090028,10,0x86e8d492a8623e4aae119c3402674cd0d19d5⟩,
⟨396,0xdbe6c8b58f9d012503c41c20c1048821c0f2072034018406e031,57,0x11a91a921d2047c8ce92c180630a8d871b030e05dcd0099ed33ac674cce89292094644f82e885f100e064d4c8982080f88155c0a68057335266a0cd30b02160603bc5300a290fe828e850d0c6d0aaa4ef4d539aac0238003c34f8635352a5284812979b27f06aa4c6e1ab8⟩,
⟨398,0x37adb7cd916c8423210007883701a00c105001e40d005802080d8062028,19,0x22f0b1d8a2c2d304120bb70fa81d5032587d619a9192064245300a3a35486a9cd561ab8⟩,
⟨437,0x10007903401840b005502200e003a014,5,0x19a90b202d8c39a0e7f⟩,
⟨450,0xd916b1c2300e106c830412208703c81a00c2048022010406c031014007403200c,26,0x8240ea81458669c8c0991411f20fcc6a482031cac39b40da87f4147428689de9aaf35486a9cd56011c001e1a7c74d94a1⟩,
⟨453,0x6df3643a9c08c03c81e20e106c830416c0b004e8244110087030810406c028,25,0x17c0221c4b64d141a1d22e64520d019a0033fe4934bf2913823384614b1d960c040622f0a50800f277a6a90bcd93f8⟩,
⟨453,0x37adb7cd916b1f3a00f1070836418209104381e40d006102080d8062028,56,0x11f2492c6a48fa8212c39b47da1042033c15f453584a3326a66a8cd419a61d50412051616e6038a546c38d81c200fc01c03e2017200ae0e980c70f890112298051487f4147428682aa93bd355e6a9cd56011c001e1a7c31a9a9529424094bcd93f831b86ac4d549ab8⟩,
⟨798,0x6f5b6f9b22d63e6881e20e10680304140079034018408203601880a0010005,22,0x6e8821b303054b464b19a932266a880c70c8b3212641802a80460fe82868d56069f0c6a5284bcd9aa9⟩,
⟨927,0x1b7cd90ea702300f1070836016c0b00500260122087030810406c028,6,0xb1d9180040622f00079aa4⟩,
⟨1435,0x3755b7cd90e9b01e40f1070830416e0b0048822010e028,15,0x59208c388e534ce43549489a0123064670b1b88f9277a5e6c9fc16e6⟩,
⟨1467,0xdeb6eab58f9d012504601e20e1060824410e079034018406201d,47,0x669cc8a0c9607e64ed472b16b4031269a43a793b823202a58bfc8d490b360e7c53007f4354e6ab0bcd9aa931b807141c8007700e006d403f031e031840e4d5513f835684ef4077869f023818d4d4a94a1001e286851d0c6d⟩,
⟨1467,0x6f5b755ac7ce809281e20e1060824410e079034018406201d,26,0x1f99913190864182dd81b50fe828e850d011c0d3e18d4a50807000fc0c780c6103935544fe0d4a9ab4277a03bc636800f⟩,
⟨927,0xdd56b1f3a024a08c03c41c20d8060827412208804381e40d0061024011006200c,43,0x378420e1960031237587f619a60e9e38409d80ea8152c4634bfc8dd120903524d5111711458166cb73039f001e03bc5300a3a18da4ef4d539aac0d3e18d4d4a94a12f366aa4c6e018c355440e4d5a151b⟩,
⟨396,0x37adbaad63e7404940f1070830412208703c81a00c2031,29,0xc962a5a66a40c71909073e1c6c2dd807e00e001dc1c8031e038a0630d551039355231b400780ef277a6ad034f8635352a5284bcd93f8⟩,
⟨398,0x1a6c12503c41c20de06483041600a904f8258122087,16,0x29b44b449a09346340267b4c3f99d333a244e08be113e277a4fe0892161d⟩,
⟨396,0x1bd6dd567404940f1070830412208703c81a00c2031,36,0x2c904cc447290d5226844e48c18acd041206382f88f8a0aae46108c291240d0823e41111aa2354c06309fc179b01de29803fa0a1a18da4ef408e000f0d3e18d4d4a94a1⟩,
⟨453,0x37adb4ed90eb233a00f0070830412208703c81c80e206102080dc062028,69,0x64c22724b20471176333a86804d3f19f033de67b8453152d269621e838d909d166c5db8bce83f316183ea07d210961c9c3ed0821019e0aec29c0c8983c2327066e42f88070227c66a8cd319a50f88155c02b83a6041005405848b0816aa02245300a2b14521fd051d0a1a277a41c87c7811c001e1a7c31a9a9529426ac44ca89b7⟩,
⟨927,0x353811808003401900c10500274130091044021c0e2061024010406c031,12,0x2c904c7886a9281230629646a48203001e2980d520a38⟩,
⟨450,0x3645ac7cd104601c20d9060824410e07903881a00c204802080d8062028,59,0x6160aac10c814586868d3588bc33aa674489c12910904112477582820ac41634c7f9919334c66945b18e7f2fce39b41cf951b0e3607087c58f851d3600485300a2b145228e89de9aaf35486a9cd56107231b80e9804487c400e001f802b85f10aae28683fa011c001e1a7c31a94a1⟩,
⟨1182,0x35919d012504602000e1064030413809104381e40e206102a00d8062028,41,0x42132c4435c86d0581322a460c0c483f912fa296424f10d11a9208881018a60145215549de9aa4354e04704ca89b714700e9804481720f8801c003f00570d3e18d450d07f418da5284d4a800f⟩,
⟨1467,0x369db2107083601920b00548280122087,2,0x8c01624⟩,
⟨1182,0xda76c875919d012504602000e106c030413809104381e40e206102a00d8062028,46,0x70b02750fb8112439b8771330463c8c8c858132266448363818907f21d3c54b08bc143616ec24f001214c028ac5148a3a0aaa4ef4d521aa7023826dc1d300890f8801c002b869f0c6a28683fa0c6d2942003c38d9a95⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨1182,0x6f5b69db21d646740494118070836018209c048821c0f2071034018406c031,24,0x32260fd0cd31096192c5e7424f01b50e3603bc51d011c356201c003f00570d3e18d450d07f418da5284d4a800f⟩,
⟨927,0x37adba9d9104602000e1064030413a096048822010e07903881a00c2058024010406c031,29,0x1a1815585560b79909d17fe66e4cd28ea81c2048e882413f414b228b01cf8d490444080ca50800f14c028ac51d13bd35486a9cd56151b⟩,
⟨450,0x37adb4ed916b1f3a024a08c04001c20c1048821c0f2071034018406c031,56,0xeda36883ee0419083e6614cb0195933526698cd28de11bb83aa00c48dd120901d3c8b88a2c152c5b98d5108bc11f216ec1cf8a6014744ef4d521aa731b86ac43e2007000fc015c2f8855714341fd008e069f2a3612780e10172001e18d4a509a9501de31b4d549aac⟩,
⟨927,0x6f5b755b2108083c81c20c103c81c40d006102c010406200a,25,0xc09149a3bac5f78bea17a266cc1e119b9334c669484b0c96213a5e74bcf0a2b145228e88391ab1132a26dcd5a9ab0⟩,
⟨1055,0x8e01840b603c01d808003a014,2,0x39b856c⟩,
⟨1182,0xa401c40d006102c012408c005,2,0x1188d59⟩,
⟨450,0x1bd6dd56b1f3a024a070830412208703c81a00c2031,45,0x5bb1cda352424f08bc14583490824176e1d5032585b199a932aa32403421909321007081cf81c535704048c6e1aaa20726aa4044800f01de298051d0a1a18da4ef4d579aa4354e6ab0d5a069f0c6a6a54a50818c⟩,
⟨453,0x37adbaad3667404cc0f0070832418209104381e40d005802080dc062028,53,0xb0c050c393c43d019e14e064e0cdc992512fa66a8cd319a5167a26dc4ca8b00213a4060aa31a8331c86388c6d18d933a244e08bd913e041005405aa801214c028ac9de9ab9357823e49f60582074c1a103fa0089143428a451d011c0c6a6a54a50800f⟩,
⟨396,0xdeb6eab3a024a070830412208703c81a00c2031,67,0x6ae880d109d0f8c2ff85e50f951c9e3ed073f8562089206243b69947323266e43a78e1233546698cd29558090445ec8c70ea82bd244e0471904831b228b08c0923a159a07142c103a62c1844909f6068411f20888d511aa60384063004480ef14c028ac51487f41474286863693bd35683e3c08e000f0d3e18d4d4a94a1⟩,
⟨450,0xdd56b1f34417808e04601c20c1048821c0f20680308104062028,36,0x1cda16ec10188bc1458546c38d8b0707e66ae072b1aaa355229809de9aaf35486a9cd561ab420e42d8c0380057209017bc7540a3a0aae28683fa011c001e1a7c31a94a1⟩,
⟨453,0x6c881ec0c105b82a41400910438160082031,2,0x5161181⟩,
⟨396,0x6eab3a024a070830412208703c81a00c2031,35,0x3e8489c0b360cd62b340e293ec11f20888d511aa6038441207da0ea816f866acc8f19183216063034f8635352a528400780ef145628e850d0c6d277a6ad0d5c9abc⟩,
⟨450,0xdeb6ea76f9ac8ce8e68c2fc0f207883841820b0054824410e08003c818407c037,35,0x302059e909d2ea0591c7f8876d230e5ad4aae16790e9a3840d339a1921aa45f086d1a01340443e88ce163b27f05e6c9de9a9935486a9cb06112335526a98d511a9c⟩,
⟨1612,0x6d3b642209102852016c07903901c40d006102c012407c03c01c00dc064005,10,0x3a857600d63ed07ca0a61034e12786ac9938⟩,
⟨1913,0x6eab3a20e106082a412208703c81a00c205802080dc062018,55,0xfac2fc81210e9a1100869917b226449349f60d490c9829c051c0a1d2024070831a94a1001e29805158a290fe84ef4d4b1a9935486a9cd56160c22466370d5a102d171e28685aa8f8f335666e4cd29913334c6554cd40b0714746aa48391ab835546a98d511a9c⟩,
⟨1913,0x6eab3a2118070830415209104381e40d006102c010406e031,63,0x4258a8a16471cf41c6c9d9819a0b1a06d473f9a7e33d059e43a68e6d1f163e24d0010d522f644c82dd924f249a4fb003f05d11a9201182ab816c02381de4c8999a633562c1ca50800f14c028a43fa13bd355e6a64d521aa7355858308919aa931b86ad08168b8f143428e88391ab835546a98d511a9c⟩,
⟨1914,0x6df36420f1070830416e0b0054824410e036,20,0x2c9e461c558914234ce6864d05929234026808d0019ff23064670b1d979b277a5830891923a⟩,
⟨645,0x37559d1070830412208703c81a00c205802080d8062028,52,0x10fe387c68a0d491f764eccb8596f3213a2ffc70810da23060a141cf89b720241de8cdc992533506694cd58ea8209007148c08ac9002402240078a6014564ef489188f735486a9cd561aa931b86ad08168b8f143428e88391ab835546a98d511a9c⟩,
⟨645,0x1baace8838418209104381e40d006102c0104062028,12,0xef22c0814288f735486a9cd561ab4171e286851d1072⟩,
⟨396,0x375424a070830412208703c81a00c2031,21,0xd490b7635d4763028535706aa8d549aa6354423dcd4e018c18da03bc53013bd35486a9cd561ab4⟩,
⟨645,0xdd56b1f3a00e106082e016e09104381e40d005802080dc062028,47,0x68044711a18169e3524aae0a2c22f05db8bce8fa8212c3ed08210576334c66acaa085e6160e08202ab814a074c1f10d5c0b02205a6aa881c9aa90112298051487f4147428689de9aa735586ad0839011c0c6a6a54a50800f⟩,
⟨645,0x6eab3a00e106082e016e09104381e40d005802080dc062028,22,0x89c8d4b11c644f80a501c52474448c104868411f26a88d530285001e29803fa13bd356818d4d4a94a1⟩,
⟨1913,0x1bd6dd4e74049417907903841b00c9060824410e079030016c076031,29,0x6f00c74425854b0f502f3c427456d8a6533666464cdc99a7334c66945300a2b147431b49de96e40c6a6a54a5093ec224829c05670f74⟩,
⟨1396,0xdeb6eab753b7bce8092823010007c03c81c20d80648304122087030016c076031,29,0xf50212c42742ba05b000f41744181074f152c29805158a290fe828e850d0c6d277a5b9008e0635352a528400793ec224829c05670f74⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨1396,0x37adbaad63e740494118070830415009104381e40d0031,42,0x5c81042167a425884e979d2f3c15d03bc8a3a143441c8c6e102d20721a68d5a9ab03552286c7838d4911f21a2831a9a9529423b1814296e4159c3dd07b1818c01de4ef45301aa4354e6ab0d5a0c6d⟩,
⟨1396,0x1baad63e740494118070830415009104381e40d0031,39,0x16c82e8874f152c423456f8ade0ae829c050d8f072248352447c8a6014561fd051d13bd35486a9cd560ec60d1440b481c869a050a5b905670f741ec606300778c6d356818d4d4a94a1⟩,
⟨1435,0xdd56b1f3a024a070830415209104381e40d0031,73,0xb49052629786928482340867fc688045e11c4387c7d40fa41bae09307080dd121b445c48c1871b211a15a85320a6615be2b7853807c6202465acca4059b0cf8352c35205bb230248e8891801214c028ac51487f414744ef4d539aac20e404700078ec60d146aa4c6e102d20721a6814296e4159c3dd07b1818c01de31b4d5a0635352a5284d5c1aaa⟩,
⟨1396,0x6eab58f9d0125038418209104381e40d0031,52,0xde018e884b0a961ea05e7884e8a6514e02bec50d99a933666464783912427d8641cc849906320a642c6a4857411f2166c34d102d31b840e45300a2b14744ef4d521aa735586ad076306930d140a14b720ace1ee83d8c0c600ef18da18d4d4a94a1⟩,
⟨1435,0x69b33a024a08f04001cc0e407083601920c1048821c0c0031,18,0x86a18a20ba22c543a78a9614c028ac3fa0c6d277a2b38b720f740c6a6a54a509124⟩,
⟨1456,0xdd569b01e40e907083601920b70580244110028,6,0x46f9a042b6858809e388f9⟩,
⟨645,0x37559d0125038418209104381e40d0031,37,0x1a10245428f458a96db31b216c0676859b2c365870c8f118124744490473867c11f2352cd511aa60ae81a2876302850c6a6a54a508c6d01de29809de8f63159c5b907ba018c⟩,
⟨1396,0x1baad6384001ee0c105f02e016e0b00548280122087,14,0xc5515a3317a46489671a0134305570961112324744604c6e1ab4⟩,
⟨1435,0x6eab3a20f807083041700b7054824410e06802c010406e031,42,0x5268c0f17de2f4450e9096213a4048bce979e2f3615d0cd999b9334c6694cd58b5420902c1c0e28a60145628a49de9aa4354e6ab0c6e1ab4205a2e3c50d0a3a35706aa8d5a9ab035526a98d511a9c⟩,
⟨1913,0xdbe6c842000f107083041700b705802a4122087,13,0x164f230e5570d339a1934026808d00119c2c7646048c193bd⟩,
⟨1971,0xdd56b1c2000c105c02dc1600a9050027c122087,5,0x57421e655048919181⟩,
⟨1887,0x4001fc0f205b01f00ec06e01f,3,0x1d7c59e8a70⟩,
⟨2029,0x37adbaadd4e74734610007083041700b7054824410e07902d810406e031,35,0x62a88d095a32c8e46488ca9a0134306858aac16f3213a1d7c3a687b314702874809077914c028ac51d1a9935486a9cd561ab4247446049de9aa935546a98d511a9c⟩,
⟨2029,0x6f5b7559d107083041700b7054824410e079034010406e031,40,0x334e299c5c80a7020842cf450e9096213a4048bce979e2f361fb45159aa4205a2e3c50d0a3a0c6a1a90a508d731a9216ec7631aa935706aa89de8a60354e6ab0d5a1aa635446a702cd9072⟩,
⟨2138,0x37559d113384001c20c105c02a412208703c81a0082031,49,0xfb41f482e4044185f00bc616b436a876c143a38403a6901221b41ecc3bc918314561fd051d0a1a35326a9089186350d4852846b98d490b763b18d549ab835544ef45301aa735586ad0d531aa23538166c839191e33561fb4b720ace⟩,
⟨396,0x1baa125038418209104381e40d0031,39,0x423456f8ade143a4048bcd885a0fda35cc6a485bb1d8c166cd5c102d35546aa4d531aa2171e23dcd4e02852dc82b387b18f74031841c80778a601474286863693bd35486a9cd561ab4⟩,
⟨645,0x8003c81e20e8070833c19a0b00500244110087,3,0x6758b5310da⟩,
⟨1435,0x369db210a401a00c20580278124010005,6,0x7d20d14045408c41b20d53⟩,
⟨2029,0xdeb6eab58fa6dcd103e41c20c8060824410e0680308160082031,41,0x3f40e3611008b9913533ac5a98708059b212c4fa46e8806432aa644cc841906319001dc0b612401a9229803fa13bd354e6ab0d5498dc356840b481c9ab835545848bce1aa2023818d4a50800f⟩,
⟨2138,0xdeb6eab58fa6dce8038418209104381e00d006102c010406e031,38,0xc830202041029c07d41096227c286cb941795276e44e480917ee20c4412c82707ed2942003c5300a2914344ef4d521aa735586ad0816903935706aa8b9d16122f38419cd549a95⟩,
⟨2138,0x6eab58fa6dce8038418209104381e00d006102c010406e031,21,0x1139209644f86a4820802d8642c42d000f14c04ef4d539aac35685ce8bce1067355218d4d4a94a1⟩,
⟨2138,0x1baad6383841820b6048821c0f00680308104062028,43,0x4500aae1a152ee028e0bc9972422325cb09db913920243b888311124209641389f60e561a921a3c34486921d8c216845e0a60277a6370b9d179c11f218d4d4a88f72c24419cd549aa4354e6ab0d5a14a1⟩,
⟨2029,0x6eab58fa6dcd103e41c20c8060824410e0680308160082031,10,0xc85816c0fda35240079aa735586ad031a94a1⟩,
⟨2175,0x1baad6383841920c105b82c0122078,11,0x62a8b7b1728276e5fb883113bd2e745e708339aa9⟩,
⟨2029,0xdd56b1c1c20c1048821c0f00680308104062028,18,0x34487ed1a9221fc42d0635352a23e447b961220ce6aa4a508a6035486a9cd561ab4⟩,
⟨2029,0x6ea81c20c1048821c0f00680308104062028,47,0x435cbda98b211ca4b64c2c155814582b34d141a1d34d659e81049a03340067fc8a410d522f64b1889c124d2bd25f9cbf28f8b1d8c56d0c7008e720ce414cb09160c22484fb047c822235446a983f694a1001e29809de9ab4⟩,
⟨2138,0xd91099c32210007c83a01b20c105e0280082031,6,0xc3a0a2c2aca2980b720ec6⟩,
⟨2138,0x1bd6dd56b1f5362670c885f81e20e106c83041700a003c010406201f,33,0xfbb0ed24274b8510482c8a5c3082f174f2cce5dc042d1a6934e66758cea99d333a229805158a3a35585b90c6e1ab4205a40e4d5c1aaa2f3863208339aa9⟩,
⟨2138,0x1bd6dd56b1f5379d013386442fc0e106c830417009104381e0082031,14,0x3a7917e10b467449de92402c2421fcb720a6020ce6aa4c6e1ab4⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨2320,0x334411c07083741b60c102080c402800c,4,0xe360fdca948ef6⟩,
⟨2321,0x3645ac7d4d84642000f107403841b80db06082f01700b704881800b0051024810406e031,20,0x304c38407af8d5034a63744d0d181b27ce55705ac8b54145829805158a3a14344ef4d5613f8⟩,
⟨2138,0x1baad6389281c20c1048821c0d0031,85,0xb210b923e903b58cf4045412d072b001d0e661cd44e583f211e41c6cba7951b2cce24442e8874f1e3a2440220113510b4128ccb79935322666e484b006732106418c82990b1dc4011808e15681e1c617076300770c6a2cccc6413f8204a3524d511a95248023e447b979c2c246ae0833887f205a6370d551039355252840078a600fe828682aa93bd35486a9cd561ab41ec62b38b720f740fda06300778c6d⟩,
⟨396,0xdd509281c20c1048821c0d0031,70,0x2250d2b10bc64782d9007a00ee29c033e05d1060425f4104874f136e265489f04821e0a0a4caae17d31c242d505a4955821b42978d0c99d534d66810d011a0333fe4648ada18e020781a1008e10670c6a460491d11232c246a5447c9a9c35446a9842d16e4159c3d8c7ba07ed03185284009000f01de29805158a290fe8286863693bd⟩,
⟨2029,0xce809281c20c105b02a012208703c81a00c2031,37,0x19d4227267c06a4934b354e4278d560b3d227c17c45828ea80410155c45e016c0d3e1a0808e0635352a52840078a600fe828e850d0c6d277a642ccd59abd031841c847c80ef⟩,
⟨2138,0x3757ac7d3784001e20d806803241600a004882000f206802f00f8070037,15,0x3edc56b98b01676425cb5a8aed34d24ee4bfb907235586378d539aa4⟩,
⟨2029,0xd6389281c20c105b02a012208703c81a00c2031,70,0x6880e11053c6a04bb18d11114622982f8887a0b823ea45308b36049809946e905ff14c804b853808a802665db84db89951624405442d0e331d6e3ad05829aac03884fb0d5c9aa716722e206a50683354a6a9046588bb11ee1fb4a508012001e29805158a290fe84ef4c8c193e32d641c85b18a3a33566af40c60a1a18da6a5847a80ef⟩,
⟨2320,0x6eaf3a00e106082dc1400790340184082031,21,0x1a1b147a5560b79909e16e228b0bb71048212e3aa0354069f0c6a6a54a508a6014742868cd59abd⟩,
⟨1986,0xdd5e9bc2000e106082dc16009104382000f20680308160070020,37,0x7c21c8444e486d175e15222a4ccea9a7e34166868d0b9a162ab85db8b798fa9212e42788240fb420842dc47540b7c277a661ccd59abd2dcc2d547c79ab9354a6ab0d539aa4⟩,
⟨2321,0x6eaf4de10007883601a00c906082dc14009103c8170082031,4,0x195e5fdc5300a3a⟩,
⟨1986,0x6b1c4940e106082a012208703c81a00c2031,76,0x17fe3f2013a909e31ea5560c81110b050004cc2d68449212e1b545e40fa91150093013289b7132a40544888dd20bfe546c2fc81790e9a2a5889213ec1a943adc75a0d751d8c1f08c6f1aac1dac3a40771063535726a9c5c40683354a6a9047b891016aa1fb4d4b08f52942004800780ef14c028ac3fa0a3a143431b42aa93bd32306478cdc19bf357a06307c79072⟩,
⟨2029,0x1babce803841820b8048821c0f2068030810406e031,36,0x343467c4382134b213c025c89f0b3d0ba22c6c1040a60277a64605c70b631d5028e803800570be2155c34f8a1a0fe80470007990b2f3a425c3540635352a5284cd59abd⟩,
⟨2322,0x37afac7d4e89f82000fd07083701780b805802a414009104382000f206803080e0040019,26,0xbb19a7e21f4674886d0e110fa0405492598ae1a483f288160b781f461a9cc6f1aac354e2e388918ea81f682df034f99ab⟩,
⟨2324,0xdd5eb1f53610007e83d81e20e106e03241780b805802a4140098048821c0f207203401900c205802a011007000c,25,0x182b08425ab876818da30fe629c7e5109e1f342dc47379aaf303a5f9cbf28e6d1f14492c8c2961d23086594d5e93ec⟩,
⟨2336,0xd916b1f5379a20a604701c20c905c02c01520a0048821c0c205602a011008200c,12,0x263e108438d913221b4025c9268e5631b86ab00079123⟩,
⟨2569,0xd91e9bb34411c08003fc1e40f007083241820bc05b02a4122087030810406c031,20,0x3343358562918022645a20b10924d2766003c5300a290fe828e89de960c35442b3451c1015⟩,
⟨2324,0xd63e7404940e106082d812208703c81a00c2031,66,0x8c719d61c206a083e817681da01aacc6f18da30fe2824692109e202a3e685bc0b7112402450101891235442b343f683ab2edc5e742f790481f68411803f0070212e3aa05be055700ae1aa034f8682023818d4d4a94a1351a02240078a600fe84ef4c85991832ca41c85c70b63147466acd5e818c143431b4b0607c2⟩,
⟨2569,0xc883c81e20b805802a4110087,3,0x58d887d19d6⟩,
⟨3211,0xd646a6f34814c08e03c81e20e105c02c01520a004c024410e06102d8124040018,11,0x8a02108dd10260110094090da14124fe00079123⟩,
⟨3345,0x37afb21d6469bb3a20f207082e01520a004c024410e08003c81840b6058024810407c03801b80c8062020,21,0x6b81da61bd83ee0a661ab228745678c8b029a003c530190b32306594cc399ab35446a70d4b1a99⟩,
⟨3345,0x6f5f58f9d1070830415209104381e40d006102c010406e031,33,0xf9e2c3658708cc01c41a923444d5c902c354e3e88c6e1aac166c2c1458d94a114c028ac3fa13bd35522e385b1960c35383aa053d0fb416f8286851d19ab⟩,
⟨3345,0xd6389281c20c105b024410e07903401840b0031,51,0x46389268e111a941f4024f101124966ac87d49aac1f883f2cd5c8133354e6a587d10c6e17101a0cd529aa415902b24688976e2f3a425c7da10421d502df0a509a8d001e29803fa0a3a143431b49de991832b066acd5e818c20e458303e10914⟩,
⟨3819,0x3757ac9d63e6eb34610007883841820a9048821c0f205e02d810406e031,26,0x378109708922bb43a6848234d445ec94913d1141258e09fc0a6014561fd051d13bd323c66e0d5e90722c18448cd5618de⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨3819,0x1ac712503841900c105b024410e079034018406e031,65,0x179834fc3fb0d000e2e2324228c45315a3208c21e87d48b35166c09301328dd222e204cc0970a7015aa28748088eeb357240b0d590ca431bc6ab0d4b1aa7353235246a5000f14c028ac51487f4277a6460c9f199e171c286851d0c6d33566af4b0607c2353824507630d751d6e38cc31a869f1a22528459c818c⟩,
⟨3867,0x1b22d63e9bb3a211c06803241820ba05802a4140098048821c0f206102c80f0076020,11,0x434c097124d1d5c6370007960c22461a7cd4b1a99⟩,
⟨3819,0xd6389281c20c105b024410e079034018406e031,43,0x6758d4110d3212604b856f0eac2c423c6cd4b1a9912f862a451c09b7132a586cb0e1011233046102dd93ec1dd62ce4a50800f14c028a43fa0a3a18da4ef4c8c1abd03186aa489187c212283b1834f8d11⟩,
⟨2324,0x6b1c4940e106082d812208703c81a00c2031,13,0x162323306a9c6a51aa415923bac6ba8ec61a22245053007c2⟩,
⟨3345,0x1bab070830416e0a9048821c0f20680308160082031,25,0x15a923242b10d009a0b34306858aac16f3213c2dc40e290481d50298051d0a1a33566af4b060b551f1e48e88c093bd⟩,
⟨3819,0x6b242000f1070830416e0b0054824410e036,21,0x164f2582461c5591a0b34d46800cff914227a243f094916382c18448c91d1181355863788c193bd⟩,
⟨3922,0x6b1c4940e1064030412208703c81a00c2031,63,0x6864d01155823244278ad18bbd1f52387c12602651ba445c40970a1d20223bac70890da23066ae476b102c35643290c6f1aac352c6a9cd4c8d491a9452840078a60145628a43fa1918337e2e3850d0a3a33566af4b06112316aa3e3c91d1181353824409de8ec60d3e35d475b8d1112281f080c60c6d⟩,
⟨1986,0x358e24a070830412208703c81a00c2031,45,0x11832f3a434c84b812e17903ab0b109a961e366a644be18a9147026dc4ca961c2022586c8cc11840b764fb07a90eb40d3e3b1868889101228448c3e114a1001e298051487f4147431b49de991833706af40c61aa9⟩,
⟨2324,0x35920c1054021c0f0028,4,0x11b841a0c6f1aac⟩,
⟨3345,0x34dc0f207883841920c105e02e01600a804f824410e028,26,0x88717e52cba5a4c86e88f22a865a24aae16b52fea5e6c9f6112433a26758d0e99d2344c674cd0d1a6933aa44e489f13bd⟩,
⟨3867,0x3757b22d646b1f5379a208003c01c20c906082f01600ad048823811808703c01840b005602a811008200c,28,0x1fd844c420e0de11bb849ec7fa8dd12a5a417c94490970e36165409c9965357a6a5008e06352942003c9f611242070674c89c93bd⟩,
⟨1056,0x3757b22d6389282000e106082e015009f048821c0f006102c0158062028,50,0x210130622e21c6cbf480971dc4395878d819a11e4550ca9f155c14526460cb29aa2224801f8cf419d23434675489c913e277a34441fe007000ae28683fa011c31b835240b60635352a23dca508c6d32166af400788f935486a9c48a0a60⟩,
⟨3867,0x33c101070830414009f04b02380c2041,3,0x4d287c68ced⟩,
⟨1056,0x6eaf645ac712503841820a8048821c0f006102c00dc062028,55,0x2ef450d8ecf1c423fd47440e1023525530aa48f8a1dfe1d209a50ce92e74108078d909e269667b4ceb19d1227217c489f07760aae08205300a2b147428689de99bf354404706a4816c11f2053c31a9a9511ee6a90d5389142942642cd5e87f418da003c81c18dc⟩,
⟨3922,0x19d008f024411e08702f010406e019,4,0xe9e112089f0482⟩,
⟨417,0xdebeb235360cc03281700a004a01d80e006e005,2,0xd081a9⟩,
⟨3957,0x1babda76c87591a9bce8092838010007083601820b805b024410e07102f01700a004a01d80dc06201c,20,0xe0842783248b0e1f4806848b8800f14c0286863693bd327c66fcd5e8635294229c038d9a95⟩,
⟨4091,0x6eaf69db210808384182080038816c07c037,4,0x1f483b5c575179d⟩,
⟨1056,0x3757b22d6389281c20c1054024410e07803080dc062028,81,0x11cb26964b603a7909e2f7e19245870fa81f4806849c694331eea3feca8d871b14c8107c5380a1b35703fd481491a922284464d0d1a2633d067b4ceb19d533a66748ce891391ea43b8872b068f1c663adc75a0ec60840637081c0a60145628a451d0a1a277a6460c8f193e337e6aa4d51011c27d844906a4816c11f22d547c7814f0c6a6a5447b9aa4354e2450a50990b357a1fd0636800f⟩,
⟨4363,0xd91eb1c4940e1064830415009104381e0062019,26,0xa339172344e4a74d0e99d621b869d0d39171720b662e0c32187f30a65fb8921173a0cd041a0a508c6d14c04ef49f61124⟩,
⟨4400,0xc884001fa0f207883401920c105b82c0140091,7,0x5ad0bfa93b534d26868ceb19d5⟩,
⟨4461,0x3645ac8d63ea6c2c010007e83c41c20c906082dc16009d048821c10006102c015804001f,13,0x7dc1bc21db46eb0dd11c2045cc86d1130277a4fb089218dc⟩,
⟨4647,0x1babd646b1f53619108003dc1e00e106483041780b7058025812208703c01c80c203e,25,0x11411c200a485ff95d42fa64278aae15581fea6868d5f1a6b33aa674cce88012001e4ef4cdf9abd27d84490b731048⟩,
⟨4901,0x3757b22d6384001c20c1054024410e07803081600aa04101b00c405001f,50,0x55816d72dd423c88a2931e21aa44e4899122722da425c38d8595027229805158a3a330e6a889f611241a9205b047c90382dcc01f82f8855714580ff0038005702384ef445e013c1434003c31a9a9511ee6a90d53891429421fd0c859abd⟩,
⟨4647,0x3757ac712504001c20c1054024410e0780308160062028,53,0x17f5244e67588c6918e084245c438d97e9012e3b8872b132502781d3c54b0a6014566460cb29aa2224840e0c6e16e600fc17c42ab8a2c07f801c002b8a1a0fe804709de88bc0840442c6a4816c18da642cd5e800f11f218d4d4a88f729426a90d538914⟩,
⟨4647,0x1babd6389281c20c1054024410e0780308160062028,45,0xe561d223b505df85951436425c84f0ff52f3a5e78bce179b244e412051603fc00fc01c002b8a2b0fe828e850d13bd337e047081c08bc0840442c6a4816c18da642cd5e800f11f218d4d4a88f729426a90d538914⟩,
⟨4901,0xd3704001e40f107083681b00c906082dc1600a804e824410e028,13,0x16ea11e455708ba90d5343667588d493bd27d84490b73151b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨1056,0x1babd6389282000e106082a012208703c0184062028,63,0x4eb847918b32b624ed0c529114343443202f899d633aa67442d691390daa2f2850d8a3817be4c94a8d871b0c7e1d3c54b0a60145628a43fa0a3a277a6460c8f13ec224840e0c6e08bc08403b1875a0eb71dc43958349110b1a9205b0636990b357a003c47c868f244e18d4d4a88f735486a9c48a14a1⟩,
⟨1056,0xdd5eb1c4940e106082a012208703c0184062028,44,0x180a3e905e69ab814363b5c84f102917be5e74bcf179c2f36108072b068f1d6e3ad03490ec6244e40e08858d4902d818d4d4a88f735486a9c48a08f92942003c5300a2b145228e863693bd321666fcd5e9aa9⟩,
⟨4647,0xdebeb1f53610007c03c41c20b805802a4140098048821c10007803401840b004901f00dc040018,47,0x8987cd8e7c1a283fb072b007e0fb808c4b5a05d9088e1db42cd8d5334ce1d342410e10340245ec94890da2c7646706458a0927f0003cc8c191e32b06594cc39aa922466370d5c1066352c6a64d521aa7355841a0d4a8635⟩,
⟨5006,0x9b02d80ae04701f00e006e032,3,0x170469005ec⟩,
⟨6383,0x3757ac7d4d84001c20c1054824410e07803401840b004902080dc062018,58,0x6e8841722e829900970e56271c3ec82bf976e00ea425c1b3123b048808041150fbb1f36298453800a7034e28746ac849e1fea489c5aa800f14c028ac51487f4147428689de9918327c6560cb29abd1f1e6aa4b06103835704198d4b1a9935486a9cd5610682c246a5431a94a1⟩,
⟨6383,0xdd5eb1c2000e1064030415209104381e00d006102c0104062018,38,0xb858fbb213c34505ff8e10093c43688240ff5230607143bd0ac931de3524d4e1a950c6a298051593bd32b066fcd5e9aa9224640e0d5c106635486a9cd5610682c240888a50800f⟩,
⟨6847,0xf207883841700b0054827c122087,3,0x45f05049123⟩,
⟨6848,0xd646a6f4d819108e04001e40c105e02e81600a9050027c12208703080f0050020,22,0xc5298b324764c2c962019a2b425914a9f08e63434680487d19d633aa674cce9000f2c18448cd4a9a9c⟩,
⟨3646,0x1babd6384001c20c806082a412208703c01840b004101b80c4050019,64,0x35045e6096110972a7c48e46f70fec2c9010706f0819a1f0c38f8693928f0e8c45ec86d1ac0208c15fc4be8a38136e26547fa9abf227c1744104014f14c028a49de991832ca5830891903831b80888a5083a60112155c03f03fc352a6a706a4816c354e6ab08341612023801c0023190b357a1fd050d000f⟩,
⟨3646,0xdd5eb1c2000e1064030415209104381e00d006102c0104062028,46,0xd0c0aac2ab05bcc84f0bff1c2043688240ff52306071491d077a159a38f81fe1a95353801c02f88d49008c155c0b6011c31de298051587f414344ef4c8599bf357a6aa4891906620706a9cd5610682c240888a50800f⟩,
⟨6383,0x1e40f107082e01600a9050024411c087,3,0x4a485049123⟩,
⟨3957,0xdd5eb1f3a024a08003841900c1048821c0f006102c80dc062028,62,0xae4819a11c449f07d419d534020684d0d1a18342c45c47ba871b14c815b0538097d147026dc4ca8ff531de35247a9069502d8047031a9a9514c028ac51487f414344ef4c859918323c6af4d54960c224640e0c6e1ab820cc6a9cd5610682c24108011114a118da003c7630eb41d6e38cc5aa8f8f⟩,
⟨3957,0xd6389282000e10640304122087034018406e031,56,0x6c201c053084191f3608a00d08dd122e229900970a70143a3fd4645816c1d603524d4e0f7516aa29805158a290fe828689de990b323064f8cac1965357a3e3cb06103831b86a58d4c9aa4354e6ab08341612044452840078ec61d6838cc71f04200f8406300778c6d⟩,
⟨2637,0x1ac8d63e74032014e0a6047823811808003e01c20c806082f016e0a6048822010e0710308164082031,44,0x52634942f89a161a200bb49da0a4d00fc59202110416033411006d0127c1ba22f2886b897d1a921a540b6011c0c6a6a540090a290fe82868d538eb41d6e38cc70810da277a298011114a1001e26544db8a38⟩,
⟨2637,0x6b1c494100070832018209104381a00c2031,61,0xf9b06c637b00380cf1083236801140dd122e204b80b60eb01a922874d4e0a4d1c203fd486d07792306460491d02031eea38cc75a0ec61c7c298051487f4277a642cc8c191e32b06594cb59abd35525830891906620706a58d4c9aa4354e6ab083416120840063007787c204445284636800f⟩,
⟨3646,0x19d008c04041c20be05802a4140098048821c0c205802080e006e020,8,0xbe2155c08e0f800c6a0820d4a800f⟩,
⟨3957,0x3757b4ed916b1c2020e1064030415209104381c40d006102c010406e031,31,0x39589c7049e046c29c06a48a1d353838f87fd8b552942003c5300a2b0fe828e850d13bd321664f8cac1abd1f1e6aa4d521aa7355833b484b979d⟩,
⟨3957,0x1babda76c8b58e10107083201820a9048821c0e20680308160082031,34,0x8e51859155869ac87d19d333a243687080bff2090071491d02031eea298051593bd321666fcd5e960c2c24448cc6e1aa4354e6ab011114a1001e33b484f179e⟩,
⟨2637,0x358e24a070832018209104381a00c2031,38,0x7580bb51db42f446028fa417c63adc75a0f75130828e04db8995212e42787fa979d2f3c5e6c5268a2b145228e863699b8337e6af4d5490383570419883416120840063007787c2⟩,
⟨3957,0x13308c045a22110e87c02000f207883a01c20de06e03641920c105802a4122087,21,0x165524b84cd8be011872d6a4614af49132249a5830bf297e734b84b648a41138277a448cd1413ec⟩,
⟨6848,0xd37099844221d0e404601e40e806a03401920c105d02c01520a004f026012208d0438160082037,22,0xbe0940c221c509099095a121a65b44b23820816aa003c86a9a1d25b2452089c10d83390448c926960c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨1986,0x1ac7125038418209104381a00c2031,72,0x2de65b4883c140e2f304220be094cf29ac509088717fe26624c7899095a12c8228e07fa8f752766436096c9a67345069f8d0e99c834ee68a8cf097e92fca3e2c7c50f8922906810d009a0234066800cff917b21aa44c886d05bb2c4844e0927924d27d82934d5c18dc2070419883411232c24583021007c23552528463680ef14c04ef40c60f8f⟩,
⟨2029,0xdd5e9b01c20c105c024410e0790340184082031,5,0xacd0fda24409de9a9c⟩,
⟨2637,0x1b22d3609282300f107083241820a9048821c0c2031,33,0xf7534d4680cd0019ff31b256e892c81c524742b34104818e0be2155c7c50f891d8c58748c2179b14c01fd050d0c6d277a3e3c08e0635352a6a70a50800f⟩,
⟨121,0x3757b7ed6303c01c20c1054824410e06102c010406e031,50,0x572909312fa1c6c4db8995213c01e478d90172a8c69f8d4199ed31c06388c6d18d9318062e0ce919d1227045ec335820914c028ac9de991e337066fc9f60222357201542f8855714341fd008e000f32166af431a9a9535386a88d5314a1⟩,
⟨121,0x1babd6303c01c20c1048821c0f006102c0104062028,64,0x11ca3e2c5da89b411ce1bb84dd9005089230206050bff0eda42783a78e122ab012088bd90d521b440a0af4913811c64120c6c81c524742b3403c83fc0b1001c01d30055011229805158a290fe828e850d13bd32166478cdf9abd27d84490111160c023818d4d4a9a9c2942003c834106b2c2423e4d511aa6⟩,
⟨2789,0x1ac612504781d20e106082a4122087030816406e031,41,0x11712f6a519cb3d12d81e36566491f923923926898d0e99ed0d403374c2999d333a4674489c11390cd62d545300a2b277a3e3c9f611242c1818d4d4a9a9c35443b18b0d8222354c5284636800f⟩,
⟨121,0x125038418209104381a00c2031,38,0x55988df232a68108a11620259a44e069e123a159a2b944738ec600f2293483407ed2c24583089213ec11f208601111aa2354c1f08a508c6d001e03bc53013bd32166478d5e818c⟩,
⟨1986,0x3757b22d6389282000e106082a012208703c8180062028,51,0x3d70d29152d33a8425c89c871b17d412081fb85b30b6a111803805d106041a68763074f04102a5889213ec1a92053408e0635352a23dcd521aa7355852840078a60145628a43fa0a3a143431b49de990b32306478cdc1abd159c5b907ba08f9⟩,
⟨2029,0x6eaf3a019108003c81e20e106c03401820b805b82c0140079030016c082037,20,0xde018e884b95511ea02c4477f8f5d34a469a4d0d19d433aa6748c8f19b8357a18d4d4a94a1⟩,
⟨2637,0x6a773a019008f03c41c20b0050024411008702d810406e019,7,0x1db03a78f52227c384494910da⟩,
⟨2789,0x3757a6dce804001e20e106403041700b7048821c0f206002c810406e031,34,0xd0d9a542ab83d04aa0874f06000e40526951b0e360fcc22011350fda6378d538d490d30053408e0635352a52840078a600fe84ef4c859918323c6af476313f8⟩,
⟨3867,0x3757b23d4e86441e40f107083041700b704881e40d006002080dc062005,26,0x1270ad71ba4425c7968f501eb02c4477f8f5d34a469a4d0d19d433aa67485300a1a277a6af459c8ec6160a28e89fc1aa7⟩,
⟨4216,0xd6484001b00d006082e016e0b0050027c13a060,6,0xd0d9a542ab83d04aa0951b⟩,
⟨6849,0x19d10e004001820bc05c02dc1600ac0540280122028,4,0x2dd423c4aae13b4⟩,
⟨2809,0x3757b2307883841900c105c02dc15009104381e40d006002080dc062028,41,0xaf930be54b4a940f5d1eb8694cd0d1ac122ea546c04a0440226a3c6cc709aa7171635283419aa5354823dc57293f82942003c53007f414344ef4c8c1abd20e42ce447c9a9611ea3b185828a3a⟩,
⟨3867,0xdd5ec8f3a21c007083201820b705802a014008003c81c40d003801b80b8058028,9,0x15582edc427856a8adf171622a047b9abd⟩,
⟨3867,0xdd5ec8c4941c007083201820b705402440f207103400dc062028,23,0x556084f176e15be2b5450d86980d0418d4d4a8f1b2942298050d13bd357a41c847c8b05147426544db8c6d⟩,
⟨1534,0xd9189281c20c806082a012208703c81a0062018,55,0x3ea47df824c1ec009946e9152d22e242782ff0ad535726a9c56f8a7017166a94d5208a811ee6a5431a94a1001e29805158a290fe828689de9abd167223d47630b05147426544db8a38342c69f8d0b9a5334343c6c80a8af91ec631b4b720ace1ee801e40c600ef⟩,
⟨1534,0x6c8c4940e1064030415009104381e40d0031,54,0xbb0984a31283d8051e952d2de61c6c84f056a31bc5db856f8a70352a6a9c56a8a1b11ee352434c0682029a04702ff1a5334fc686cd0d1a171e36405457c800f14561fd050d13bd32166af47b196e420e42ce40c608f901de3b185828ace1ee801e451d0c6d⟩,
⟨2321,0x1babd63e9bc2000f106803241820b705002440f206802c810406e031,12,0x1cc83b4473a1aa710b42444d520a60145628e850d0ec6⟩,
⟨2809,0x358e19108003c41c20d8064828012208703001680ac054,8,0x1cbe3b408d48f5a34a46758cea13ec⟩,
⟨4031,0x1b23d6387202000f107083601920b0050024410e07203001680ac054,7,0x3b4072f987f1fee463c57c9025⟩,
⟨4031,0x6eaf647ac707883841920c105b82a013c09104381e40d006002080dc062028,48,0x34fc674884991391fee1c6c5f50482195e0fcc2da84460b663efcd13007021a80bb4348011c0ba2062431a874f352a23dc48890252942003c5300a2b14521fd09de990b32306478cdc0b8e143466acd5e8b391d8c2c1451d13ec⟩,
⟨6849,0x3757b23d63e7441e00e1068030416e0a805001e40d006002080dc062028,26,0x7320b6415be2cfc84f0f5019626384d539aa5354822a047b8a60143466acd5e907216726acc7630b05147426544db9015⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨1534,0x358e24a070830415009104381e40d0031,72,0x34fc5d9cd280fec1eb8107438a952d32b665e484b8dd11ca01a74821104622e2546c2d9057f07f20498538007e00f401c050d82ed0d201a0808e05d1031218d43a79a95358240547df8a9622484fb02ff0ec6160a1f08d5108f92942003c0778a6014561fd09de990b323065947b196e420e42e3850d0a3a18da66acd5e8b3903182b387ba0079⟩,
⟨1986,0x1b220bc030416e0a9050024410e0790340160082031,4,0x209007147540a3a⟩,
⟨304,0x1b22d63853023c11c06703201820b7054827813009104681e40b203e010006001c005,24,0x82c1bd06d00d50045011246e8876c026035c4708044c1a926a883a6862b0c6a6a58d4c9aa4354e6ab07630440⟩,
⟨4031,0x4001c20c806082e016e0b0054827c122087,19,0x551cbe9134a052667b4d119a162584557087991c7227c5504009000f224648e88c093bd⟩,
⟨6849,0xd916b1c32014c08f04701a00ce064030416e0b0054828013c09804882200f205901f0080030005,4,0x90404c09489281⟩,
⟨304,0x37afb22d6383381980c806082dc15209e04c024411a07902c814007c0370188080030005,32,0xd7017984be0ed30b661bd04cb04730832105c098044032306478cb29a951ace1d34d4c9aa40c6a08a06d00dd11c206a886b88d490c563b18d539aac⟩,
⟨304,0x1bd7d916b1c3200e106703201820b7054827812208803c816407c0370188080030005,39,0x10d44be04160daa1bd04dd844908bc120893e01301b4008a06e893f21c946b043b6074d1ace35c47080d4935446a543158635294229809de9918323c6594cb59a9935486a9cd560ec6⟩,
⟨304,0x6f5f645ac712504001c20c806082a412208703c81800b2031,45,0xe4a082c349c94792910de43d482d685b300fc01c03b605d106041d3cd4a8e103538352c6a4869a029a04700980fbf2942003c51587f4143431b4c85991e32ca3d8c56710da23065b907ba13bd22462980d539aac⟩,
⟨304,0x3645ac7125038418209104381e40d0031,27,0x4654b231a042dd4435478f13b327d804c076307c231b831b453019ab357a448c8c091830bfc4ef4b720b3903182b387ba0079⟩,
⟨1986,0x1bab0d484001e20e106c03401820bc05c02dc1600a003c8180082037,11,0x3bfc58895581eba699cd0c9a5334026808d019a00⟩,
⟨2833,0x1babd91eb1f4da10007883841820b805b82c015209104381e40e406002d0164082037,12,0x1af034cc768187f200c466c3e113f8204a46049de8ec6⟩,
⟨6850,0xd3706402380d006082e81600a004c024411008701d808003e018,11,0xfac2fc81210880434c940800f352a18d4d4b1a99⟩,
⟨2802,0x6eaf6a1b23d6469b41c20cc06403041700b7054824410e07903881a00b404101d80dc06201f,46,0xaac1a19213c6808376919204f21780c7a15a31106387c7608e501f523e6856b0d6715e409306a48dd11c206a9c009000f14561fd02aa991e337e2e3850d19ab357a48e88c090da23062ce49de912314c02c1451d1aa2⟩,
⟨6851,0x6f5f64608003c81a00aa03c01c00dc064005,3,0x2b581008e7f⟩,
⟨2802,0x6eaf647ac707083201820b805b82a412208703c81a00c005a02080dc062018,41,0xed01af061fc8161ab91a922bc8d538e6435864fc8d610a70143a28e080a8b110e9a6a645c5800f14521fd0c8c0b8e143466acd5e912323064ef47df8b3914c018ac7630b0514746a5431a94a1⟩,
⟨2833,0x3757b23ce884001e20e106c03041700b705802a412208703c8180082037,22,0xd0b14482ab85ba8b2398a92c644018b1a119b232a45083e110d525244fe08129123247446048c193bd⟩,
⟨6852,0x6eaf64610007e83c81c20d8068030416e0b005001e40e4071030016c082037,8,0x16682c3084f1ab91ea040b0cdf9abd⟩,
⟨4783,0x3757b23ce884001fa0e106c03401820ba05b82c015209104381e40e4071030016c082037,13,0x12af21a6591cc5498c031706b1086a94a1224648e88c193bd⟩,
⟨6853,0x1babd3704001fa0f207083041780b7054828013c08804381e40e205b02080dc062018,34,0x9101a01350404b4d0c9a17343068589610ed32ab05bcc35c109e0daa2b7c538074d352c2874d4c800f14c028ac51487f414746460d5e923a352a18d4a508a38⟩,
⟨564,0xdebe9bc1c20d1067032012207903881a00b6005,13,0xd101c3e34507688da41c22099411a0d4a354865ac72513f2⟩,
⟨564,0x3757b23d6383841900c105c02dc15209104381e40d006002080dc062018,42,0xd0b14482ab05bcc2f8909e0b642b7c538074d358a2874d4c8234255e2b5451c101516222bc8d4a86352942003c51587f4171c2868cd59abd2474460486d1183277a448c7630b0514743efc59c8a60⟩,
⟨2802,0x6eaf64610007883841900c105c02dc15209104381e40c005902080dc062028,15,0x5920472919515ca1f0886a8b1125244fe053011232302460c9de8ec6⟩,
⟨1813,0x1babd91eb1f3a019008003841900c105e029813c091044021c0f207203881800b4059022010406e031014009003200c,48,0x34fc5d9cd000fec11c41074a968fa90e2a425cd5c8fb4208441188160dd10afe0fac1fc995b32f22c5486b87c61ca01a6034e94a114c028ac5148a1a277a6460ca4196520e404700a806901a9605343fa000f32166af451c074f⟩,
⟨6853,0xdeb816c07c03b01b808003e016,2,0x2d90a70⟩,
⟨1813,0x6eaf647ac7ce809282000e1064030415209104381e40e406002c80c4050019,52,0x142e6a9cb418d4907821f18d62931e24f8120838d844607e61c5403f007a00e01744181074f352a52840448a2b14522868c8c191e3290448c91d118123064ef47df8a60023805343fa000f32166af44ca89b71470405457916e4159c3dd07b18c6d⟩,
⟨564,0x358e24a070832018209104381e40d0031,54,0xad18fa923240930d009ab91ba4686081613f22ab06378957909e354e2b5456f8d490d302874d4e0715147040545790682029a08d000780ef14c01fd0c858f6320e42e3850d19ab357a2ce40c6123a230217f8b7213bd1d8c2c140980ace1ee801e451d0c6d⟩,
⟨304,0x1ac7125038418209104381e40d0031,26,0xb2316ea232a4b08d0210d51e3c4fb011a0ec6160a04c08c1923a224617f859c8a60147431b49de818c159c5b907ba0079⟩,
⟨564,0x12506442000da06082f81700b0050027c12c08e,8,0x29e255709a01a1a33c267b4cea99d1⟩,
⟨1534,0xd916b1f34419008e04001e20e106c03041700b7058027c12208703001580a8020,21,0x1a5334343d70aae15252a361c6c1f98440226a39609fc13bd023818d4a50800f355e637072b1541⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨1813,0xd916b1c49410007083201820a8048821c0d0031,74,0x6ec970b2aa2374484f11712a362ff438d8fa41f7629982b51ab81106356050d90661ff4236c2ff02341c203c7089f15411dc417982f805e30be21d3c72b0ec605da0c003428672029401dc6a48a6014561fd051d0a1a18da4ef4c859918333c66fcd5e818c1ec62b38b720f7400f26aa4d5108f9023818d4d4a88f735486a9c48a013001de528400798dc⟩,
⟨2583,0xdbe6c843900f107083601920c1058024410e060,6,0x8c799d62ff23c609de9124⟩,
⟨1813,0x6c8b58e24a08003841820a8048821c0d0031,66,0xaac1a1a213c675458811390ddc3d483588e8f1d1a546c695885e07f26b145380a1b2002285c8331abe344c01e803810d41d8c0c082e882080e9e2a588920d9c0e2a29805158a290fe828e850d0c6d277a642cc8c191e337e6af40c60ace2dc83dd003c9aa9023818d4d4a88f735486a9c48a013001de52840079038⟩,
⟨1813,0x3645ac712503841820a8048821c0d0031,34,0x3730fc30d703e905380bd1145c6ae050d9097213c4198800979d2f3c5e70bcd8715145628e863699b8337e6af40c60ace1ee801e4d549aa4354e245009800ef⟩,
⟨1813,0x1ac712503841820a8048821c0d0031,45,0x151b2ac81d24aa097170e9e3b18180014a00ee6364c6c186430fe614c6a49242221619a08340715023818d4d4a88f735486a9c48a08f92942003c0778a600fe831b49de990b357a06307b18ace2dc83dd003c8130⟩,
⟨2802,0x369db22d9085202000ce06403041700b7054828013c098048821c0e206802c010406e031,23,0x3eecc5e8d1421ee68041189a1734303550aae0e1016a83524d5101c50412003c530112323026a9cd560a38⟩,
⟨3545,0x37579d0080038419c0c806082f016e0a9053028013c08804001e00e4071030016407c03c01c00dc06202e01600a0040005,36,0x11c8680452f1a1825845560b79909e17fa3a3c7468d2b10bc6b14538097d1c2035246a5807a00ee0bb408e05d10c6a1d3cd4a94a114c0642ccdf9abd354e6ab08341612⟩,
⟨4363,0x67442fc17007c02000fe07803881a00a004f026810406e01f,6,0x6f60f9b1c5c2c38710876e⟩,
⟨4783,0x36f9b21d3767441fe0e106082e81700b705802a4122087,14,0xc5611a12b46591c8c9119534026860d0b15582de648e88c093bd⟩,
⟨6854,0x19d10c805f82e011c07c038418209e048822010e07f03c01c40d005002080dc062018,22,0x6e893f222166b083a6863529421fd051d1a9914702874d521aa71c206a88d4e1aac20d043689de8a60⟩,
⟨2802,0x3757ac708003841900c105c02dc15209104381e00d006002080dc062028,52,0x178a299872b0685358c3000710909e255e35507080a701a926a8850e9a9c1bb22bc87df94a1001e28ac51487f414742868c8c1958333c66fcd5e923a230240e0d5c1aa4354e6ab086d1183277a448c4ca89b7147040043bc906620d02980b091aa9⟩,
⟨2802,0x1babd6384001c20c105c02dc15209104381e00d006002080dc062028,15,0x7147630b540b764ecc5790a60355246049de98dc357041988341612⟩,
⟨3545,0x1bd7d916b1c16e07d02d016007803801b8080032005,9,0x19f1cac17982ea8557074c0470044990b⟩,
⟨6854,0x19d00c883f81e40e106082e016e0a904f824410e031,13,0x117d30b22978d3599ed21f46758ce88a602c24448c8c093bd⟩,
⟨6854,0x19d008083c81c20c105f02e016e0a904f824410e031,20,0x2f14297814a9a6d33e467bc9a5183422f66b188e3913e0024003c5301123247446049de979e⟩,
⟨6855,0x358f9d012503841900c1048821c0d0031,54,0x35c06e61f862f445380fa412fa21a46a4807e00f401dc181074f358c047031a9a952942003c5158a3a1434642ccdf9abd31b86ae08331aa7355841a0676909e2f3c425cbce8995136e4004bcd8af22dc82b387ba0f6300f2063007796120e2a04c0d548c6d⟩,
⟨6855,0x1ac712503841900c1048821c0d0031,41,0x6e61f863e9035c024417a229c06a48a1d35386b1c0078a2b147466fcd5e9ab820cc6a90d539aac20d04004bcd961235524278bcf10972f3a2bc838a81302dc82b387ba0f6300f203bc636818c⟩,
⟨304,0xd6389281c20c1048821c0d0031,53,0x74d358418d450e8dd904103b1889f05bb249a44e09f61ac71ff628e084b90012f3a5e6c5791a9935486a9cd5c18dc3558419883411232c241c540981aa92942003c0778a60145628a43fa0a3a143431b49de990b32306af40c60f63159c5b907ba0079⟩,
⟨1813,0xd4d092823010007083201820a9048821c0c0031,18,0x18100770e9e352c7df8a60143431b47b196e41ee8047031a9a9535386a88a50800f⟩,
⟨1813,0x6a6849411808003841820910438180062028,25,0x119525a83b18b2408e522902c5410490d522722a589f6071523065284636800f14c04ef456716e41ee8448c47c9aa2⟩,
⟨2794,0x6eaf4d810107083041700b7054824410e078024810406e031,33,0xecf15d43ffc346187f1f426b1808c874f0bcc0c001768077029428ac51487f41434642cd5e811c001e33b43340635352a6a70a5090972f3a6ae48359612⟩,
⟨453,0x1a6c08083841820b805b82a412208702c010406e031,12,0x358c636410481c5001e4ef467686680c6a6a54d4e14a1⟩,
⟨121,0x9281c20c1048821c0d0031,38,0x3b70e120e9e3d488a09ac6227034f076301c527d8352c575109e16725e7867687150c6a6a5447c9a9c35446a9809816e4159c3d8c7ba0079323c642cd5e818c277a528463680ef⟩,
⟨304,0x6d3b6420b603901a00c204902080f80700370190064022005,15,0xa44530859b09b43a40caa994c32700430c8419050d1205b00090071⟩,
⟨396,0x1baadd4ec8758f9d008003c41c20c906082e816c0b004382000d006102c010407c03c01c00dc06402e01600a0040011,42,0x9a7153e22865744b5a874f1f0869d0d3385d131cc5e5482f976e0b7042581430fbb022e3f24bf7173a20ce64e0c928b02320a642c05a001220726370d5a1ab8023818d4d4a94a1001e5f84bfc9aaa⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨304,0x6eab58e100070830416c0a8048021c0d006102080dc062028,66,0x84b01a1178c08b46d00dd12cd859d04790e101fd85a34b5096b42d6a5e407d20fbb1dc43f24b9d0e5620ce1a3c3490e331d681a7c763018c2ff25f846a48130098818d4d4a1014352a29c05eb89c0133028c847b8a1e35486a9cd5c18dc35586aa881c9ab42942003c5300a2b14521fd051d0a1a27184e2cd5108f9⟩,
⟨396,0x19d1064030416c0a80438184082028,7,0x41c848a08cb354e3528d5208f7⟩,
⟨453,0x4601900c105b02a01300900438184082028,11,0x6a9c48a0d490d3e05b064e8635352a063000788f9⟩,
⟨1813,0x8c0304150098048021c10006802c010406e028,8,0x160a2450d561aa7354823dcd4a8c9d⟩,
⟨2251,0xdd5ed3b643a6ece804001e40f107403601a00c906082f01700b0054028013e08804382000bc05b01f00ec05001c,22,0x96f1a2624e8699c7dd966e180a3fc44790bcd177a54f884f155c0e08686c88a19bf357a1dd85eb8ee2⟩,
⟨2794,0x6eaf69db21d3704001e20e806803181820bf054029813e08003081780b604101f00ec06e028,17,0x15c234ca3eec824166e180a2c347f88bcd177a23c884f153e2a8866fcd5e8bd7⟩,
⟨2251,0x6eaf645b21d63e7402000f807083601920c105e02e01600a8050027c12c08704001e00e006102f016c08203e01d80dc05001c,24,0x213c4d2c5e299ed1fe26858aad955c15d444ac894912111965fe4bf09ab820024198cdf9abd35486a9c48a18dc⟩,
⟨2794,0x6eaf3a010007c83c41c20d806483041700b005002000bc05b01f00ec03c01c,12,0x177a3fc484f16b50e085e40b9217f62fc266fcd5e8ee2⟩,
⟨2251,0x1babd916c8758f9d008003841920c105e02e01600a8050027c12c08704001c00c205b02c810407c03b01c00dc05001c,44,0x1fec44b0d1397da0d4269d00d0944430d03e907dd9048180a2c347f88bcd177a427838217242ffa404457508cb001e6a8847c99bf1d8c3ad075b8e330eec245034f8635352a5284d5790381dc42990d5e8a70⟩,
⟨2802,0x37afb4ed90eb2353624a0ce02f014009d04a02000fe05e02e016c0a003e01d80e006e005,10,0xd094071f481c0060286b8179a66fc5320a70⟩,
⟨3545,0x1babda76c87591a9b12504001e40f107403841b00c906082f016c0b0050027c13a09604a022010e08002f01700b605001f00ec070037,21,0x4591c2029848a204821f764d2c884909e15e467b0cf91114001e64f8cb58ee214c86af453817e1⟩,
⟨2802,0x1babda76c87591a9b12503f81d00c605e029814009d04a02000c205e02e016c0a003e01d80e006e005,14,0xae10fbb2090679c6028b0d1fe22bc85e68bbd213c31b4cdf9abd⟩,
⟨2251,0xdd5ec8b643ac7ce809282000e106483041780b605802a013e09d04b021c10007002c81580a803e01d80e006e028,43,0x3b9c5e60fec212e5ad0b5b9a6833e04d2c579112b225244846ec97e12ff26ae080090662e7450cc4658e5631b831b4d5108f933703b1875a0eb71c6609a40079abd0e78245034f8635352a52847ba16e4⟩,
⟨2251,0x6eaf58f9d012504001c20c105b02a012008702c80dc062028,46,0x7680e5f30fe2ba8b9d08da202a41a04658a1e35486a9c48a052b0be21cf034f84c40eec049c0cd8c8804c818d4d4a0b6c041e09a4d4a800f14c028ac3fa0a3a14344e2cc8c01c532166af463694a11d8c3adc7ba16e4⟩,
⟨304,0x6b1c494100070830416c0a804381a006e031,58,0x82415c1197444a47da110924e862c07d498a734ca5a60b5b00b0213c425c56f8ade2fc21480a8d8ff7202a1310099060a0c681a7c757891431bc6ab0d5c9aa7354a40d8d5208f711963b1838a81c533566460c859abd02603dd0b7214a1001e298051d0c6d00f26a5847a80ef⟩,
⟨453,0x6d3b643ac8d4d85202000e106e03401820b704f821c0d006002c0124022008,9,0xfa4045434501b302311c2014f0792000f⟩,
⟨265,0x1b4ed916a6f3a010007903c41d00e106082dc12008703901a00b004902080ec06e031,39,0x686caae010916a8019c51605b12a361744089874f038a040cc080dd10210298051587f427165b98d560a7004243e3c5aa811c00e21310d4a000f0c6a644cc83195532103274d4a94a1⟩,
⟨265,0xdd56b1f4db9d012504001c20c105b821c0e006802c00ec06e031,40,0x212c045cab38fc92fdc3524084900d20ce2c08c858c9d14c028a451d0a1a18da4e30d5116e620726370d5c1aaa354e6ab0d5a0998138008487c78b5520284e2c03c811c0c6a6a54a50800f⟩,
⟨2251,0x6eab58fa6dce809282000e1064030416e0b0048021c0e005901f00ec06e020,29,0x5b10ba21d3c107922334e62d30d0d96e51cac403434286870d483524b7318dc354e6ab0d5a0a700424003c7c78b550c6a6a54a508ec6⟩,
⟨2266,0xe084001e40e807083601a00c9050027c10e060,9,0x17bd1eb849c07a69a53344c686cd0d1a18⟩,
⟨2802,0x69b849410007903a01c20d806803241820ba05b82c01500a004f821c0c0028,16,0x2f7a3d709380f4d34a868a49a2114311e4546cb33955c11b4471caa096e6⟩,
⟨265,0x6eab58e24a08003841820a804381a006e031,54,0x8b90961f92559c833869a0b621744c85874f041e2bc8bfc97e111963b18084811c0c6a40501091a9514e02f5c4e00998146423dc50f1aa4354e6ae0c6e1aac355440e4d5a14a1001e29805158a290fe82868636938c271601e447c80ef2dcc3e3c5aa8130⟩,
⟨2251,0x6f5f645ac7d36e7402000e1064030416e0a8050024010e06802c810406e031,64,0x52a120869282d006c202741140dd1169e3d149738a3d34a66710d0d9a1a34305570a8d871b0ad43fe872b053b0d141a1450f0d4935486a9cc6e1aac00242980515938b35445b987c798fe32b03b185b6021332902d545148a3a2a82471c10784c4352804701c186350bcc049cd4a990b294228683fa000f⟩,
⟨3545,0x1babd91eb1c1c20c105b82a013e08704001d80b204901f00ec064019,13,0xc0a179a299884f0ed024561a2cc3f924220d01a28cdf9abd⟩,
⟨3972,0x3757b23d64e6882000f1070830417c0b805802a014008704001d80d003c01c00a0040011,19,0x69f8bb29a171f5255707da00dd2edc6ae45c80b912058245081d18de001e6460cd59abd⟩,
⟨2251,0x1babd63e7402000e1064030416e0a8050024010e06802080dc062028,33,0xdd9143c3524d521aa71f0840544658a60145623e4b7307150c6a084cca40a291474550410784c4352817c05aa85e6024e6a54c859abd294228683fa000f⟩,
⟨3545,0x1babd916b1f344100070830417c0b8058028013e08003c81d80d006002c80f007603801b8080022005,16,0x34a63d80d0d15512ab8427806e976e15be2e4434d1918357a3b1831a94a1⟩,
⟨4095,0xd916c8758e24a08003c41c20d806483041740b705802a014009f04381e00c0028,9,0x10662ff25fd857917e131b86a90d539aac⟩,
⟨3545,0xd916b1f3a024a08003841820a804381a006e031,47,0x686c9119abe12ac5ff48088ff51ffe37645eb8a1e35486a9cc6e1038355829809c596e61f1e3b1838a8213329028a451d1541041e1310d4a05f0024e6a54c8594a10fe82d5446582051434003cd5e8109026001e40778c6d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨4095,0x19a208e04001fa0e106c03401820be05c02c014006001e0080022005,6,0xd299a1a1eb8557006e976e⟩,
⟨4643,0x12508902000f907403601820b7058028013e087,2,0xd0c1223⟩,
⟨2251,0x6b1f3a024a08003841820a804381a006e031,40,0x24466af8bfb106817223ffcbf090151bb2232c2f804c42a82049c1099a94041e0814d4a800f14c028a43fa0a1a2dcc3e3c5aa813032306520763071532166af40848079147403bc63694a1⟩,
⟨3545,0x1babd37e74734810007083201820b705402400f205902080dc062005,39,0x1ae076986f5020c60407250f502a2a427884b8a640bf22b7c56f0a70018a148080a84c40c1418d03450b8b1a9452845300a2b0fe828e850d0f8f16aa6460d5e8ec635586378d539aa4⟩,
⟨3972,0x1babd64e6884ce100070830417c0b805802a014009004382000d004101e00e0050020,13,0xf840be04054262012704266a50a50800f32166520d5e9aac⟩,
⟨6596,0x1babd64e6902000e106c03241820b7058028013e08704001e40e407003400f0070037,24,0x35215ec53a0ad720842e4484b976e0242557083c08da2fc23fdc80a94a1001e5b987c78b55357a6ab0c6f1541⟩,
⟨6854,0x1ac7d3785e01f00a804c024010007903881a0082031,5,0x6a70cfc1828d539aa4⟩,
⟨3972,0x1babd63e747344100070830416e0a8050024010e06802080dc062028,23,0x2b7c84f05202de61a9c2620f840c6a6a50a508a6014521fd051d0a1a2dcc2d54cd59abd12286a9cd5208f7⟩,
⟨6855,0xdd5eb242000e106c03401820b7058028010007903400f807803b01c00dc03e005,13,0xf50213c425c3af87601cc86b0c5380f8f16aa6af4d5618de⟩,
⟨3545,0xdd5eb1f3a2100070830416e0a8050024010e06802080dc062028,57,0x155c2a36686c38d09ad1e320fdc2398070072016cc22302ed0d4e04702f4863409881480d63874d1f0867105300a2b14521fd050d16e61f1e2d54c8c191e1d8c23d87fb90362fc24054d6308dc31bc66acd560dd912286a9cd5208f70e2a642cd5e8a3a29426a5847a800f⟩,
⟨3972,0x6f5f593ac7cd1092816e09c04c024010007903901a007c03801b8080028005,12,0xad402c42f305d10d4e131038d81270c6a6a50c8599ab⟩,
⟨300,0x1bd7d64eb1f34809c04c02000f206801f00f007603801b808003e005,6,0xd6285d10d4e04b053819ab⟩,
⟨265,0x358e24a08003841820a804381a006e031,40,0xb6605d036406a70bd2127024884c40a4004b03a68f8402425454a9d8dd912286a9c81b1aa411ee232ccd5991e32306af408481302942003c5158a290fe828e850d0c6d00f26a5847a80ef⟩,
⟨300,0x1820b60540260120087030810406c028,13,0x190b193a6af434f9ab412286ab031a9aa7352a6a9045d88bc⟩,
⟨304,0x36f9b22d63e9b73440f1070830414009003c81a00c204101b00c4050005,14,0xbf08d49063c0408c858c9d0d3e6a9cd56007109886a5031a94a1⟩,
⟨798,0x1bd6dd56b1f4db9d008c04001e20e8070830416e0b0048021c100078030810407c03c01d80e006c020,48,0x3374046053d8bbd212c2adc84e90571fe25c28b56123e2d685ad47d20fbb34205e407e497e12dca3b886a485f11d6e3b1872b016c024e2db064e8c8827185b98c6e1ab835546a9cd561ab417ae047031a9a952942003c833938b⟩,
⟨2251,0xdd56c8758fa9b08c84001e20e8070830416e0b004381e00d006102c0124022008,23,0x5a8c7d4179020c649b01150ee21c2037441b3010c0b36019029e800f20726ab0d5a1ab83554419ccaa9908⟩,
⟨2251,0xdd56b1f4db9d012504642000f107403841820b7050021c0f00680308160076031,35,0x28b0a8d970a02263eec9118fc9357c5fb86a488cb14c01fd06369aa22dcc6370d5c1aaa354e6ab0d5a011c00e21310d4a000f0c6a6a54a509067271601e4c899906⟩,
⟨2251,0x37adbaad63e9b73a024a08003c41d00e106082dc14008703400ec06c031,49,0xbbd1fe24274b5a884134ce546cd5f17e10e3639586a480c40d1e1a483448eb71d68232cc8999b9320c641418f0a60145628a43fa0a3a14344e30d539aac0c6a52842621a9420ce04c0d4a9aaa35683dd056700ef001e31b49c58079⟩,
⟨304,0xdd56b1f4db9d012504001c20c105b828010e07003400ec06c031,51,0x11942248e100daa5a843a78fbb24465e407e49abe1dc4352475b8ec61cac05b05b60c9d19106478c8588cb201a419c098000f01de298051587f4143431b4d510f74159c5b98c6e1ab835546a9cd561ab420284e2c31a94a109886a50d4a8079⟩,
⟨304,0x3755ac712504001c20c1054021c0d0031,45,0x100d063c0ffc34f8b6c193a641c04d99140e36044c13495152a7604c008e04c40c6a6a5080a1a95146423dc50f1aa4354e6ab0d5a000f14c028ac51487f4147428689c588f902583dd0567010900f203bc63694a1⟩,
⟨798,0x6eaf645b21d63e7402000f107083601920c105e02dc14009f04381e00bc05b02080ec06201c,23,0x5f00c5896b424e0556c51e9a68344c5fe4d0d9a1934306858833155c15d455043bb0a60145628e8b7317e1⟩,
⟨2251,0x6c8b643ac707883a4192078,3,0x4198bfc97f6⟩,
⟨2794,0x1b4ed9085f82000f1074034018c0b7058021c10007f02f016c07c03b,11,0x570891f1a6520903eecb5a8c0a180a3fc45e68bbd⟩,
⟨3545,0x3fc1e20e8070833c1920c105e02dc1600a0,4,0x2ab660acb7996e6⟩,
⟨798,0x1babd916c87591ac7d4de7402000f107083601920c105e02dc14008703c01780b604101d80c4038011,26,0xbc810662d6a6ae07f88aea177a42786ec88cb24e4384023284490daa1d3c18f17e114c028ac3fa0a3a323c66fcd5e8ee2⟩,
⟨798,0x3757b22d90eb2358fa9bce809282000e106c03241820bc05b828010e07802f01580a803b018807002e011,35,0x29ec2e9923e0d7041207dd86d5181430143a78bcd2446684084f1abe12ac2104bfe90111fea0c7872b18dc207029805158a3a2dcc66fcd5e8635352a52842958c6d⟩,
⟨798,0x358f9d012504001c20c1054021c0d0031,52,0x21262eecd3f909e206a6af8420924220d00c7850f0d4935486a9c48a073c1d6e3ad0763016c098824400cd8127193a3220132063535282db01349a95001e298051587f414344e2cd5108f902583dd0567010900f203bc63694a132166460d5e8130⟩,
⟨2320,0x668823009804801e40c2041,3,0x1a7c64e8635⟩,
⟨3972,0xdd5e9bf34810007883841820b705001e40d006102c0104062005,36,0x1a945fdc0b616b602663e18bcc1a6834fc6864d0b9558316c5db87d490971f684108823109e16f82dc4a508a6014742868c85991833566af4d5c9aa535586378d539aa4⟩,
⟨3972,0x3757a6fce8e6902000e106082dc1500a0048021c0f20700340184082031,34,0xd0c96b72ab0425c84f0bc917741480bf08ff72a3613106a501320c6835d434f8eb71f0852840078a60145666fcd5e903631bc2e2050d0a3a202a6ab0d539aa4⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨265,0x1ac712504001c20c1054021c0d0031,36,0x93802d834f813602641d34a8a953b1f082440d6308dc12286378d561aa7354823dc18f19ab32166af4098012c1ee82b3808494a1001e1fd051d0c6d00f26a5847a80ef⟩,
⟨304,0x37540f00540240082031,6,0xd521aa714646ab08019ab4⟩,
⟨798,0x1010708304150090034010406e031,11,0x28c88008b3c167228e89c5979c2f3c5e74098179b⟩,
⟨2607,0x6b1c2020e106082a01200790340184082031,10,0x30506a8145e528484b979d33566af4098179b⟩,
⟨265,0xd6389281c20c1054021c0d0031,16,0x354828c8d539001122828bc7ba0ace063c5e70bcd810918da03bc9c58079⟩,
⟨798,0x19a204c02400f20720340184082037,3,0x19b84880635⟩,
⟨2607,0x369d9a40a404d816c09804801e40d006102c012407c03801b80c8022005,8,0x14c23e90118806b0a7a0de4044938b⟩,
⟨3972,0x6d3b539a6d08003c81e20e807083041740b0054828012008704001e40d006102c010407c03c01c00dc064018,47,0x4c1888713312cba590cb44955c2a3617e4b5a96b4018e67a0d149a2121f25a58d009a0033fe56e8af4912a2fc248d06a48a2f14c46554c89993833506698cd28b03001e4e2cb060b551f1e6a882620634352c6a64d5214a1⟩,
⟨6854,0x1baad90eb1f4da0f107082e01600a904381e40c2059,15,0x681088b124f22545f847710d491d5c35d47631ab835546a9cd561ab4⟩,
⟨3972,0x6eab58e100070830415209004381e40d006102080dc062018,40,0x18417e43a699132a2a54eccd30f8416066b18801101414e02f5c2958522098818d00078a60145628a451d0a1a27165830c6e1ab835546a58d4c9aa4354e6ab0d5a1a9c352a0c7881c94a1⟩,
⟨6855,0x1a6ece8e5dc49423010e88543e01c80e204c023810007903c41d00e1064830415209f044021c06202800f005002000c,27,0x4438bf2965d24885a4ca9e15442d12550caae151b0e34061c25196b52fc2409451487f418da6a58d4c95e914c05830a9d9a60⟩,
⟨3972,0xdd56b1c494100070830410e079034018406e031,79,0x5f7021092311cb63b880e20e5614c406785380a1d20066b1cd339a28343a6810d009a03340067fcb12124f0e9a64d4cb01913327013106a4807e00e00e402e899aa335266a0cd319a502a002d80a500460aae0e98581866e0d3e04707c21aa235386a5418f14a10112003c0778a60145628a43fa0a3a143431b49c580792c18042481c9aaf31b86ae0d551a9935486a9cd561ab4⟩,
⟨6855,0x334409804802000f20720340160082037,2,0x5810c9d⟩,
⟨6856,0x10007d03c81d80d005b01f00ec070032,4,0x334e299c5c81042⟩,
⟨6857,0x6df3643a6c0e083c417c0ba05c02a414c087,8,0x2c9048c09219a013432685cd0c1ab8⟩,
⟨6858,0x6ea73440c105e81f00b603e01d80c8040014,5,0x56a0e364258a8d976e⟩,
⟨6858,0xdd56ea76f9b21cd104001f00f2078830417c0b0054829814008704001e40ec06802d816407c03b01c00c8040019,13,0x6a4359257a4aae1aca35902f5cb061aa735586ad008e000f⟩,
⟨6859,0x3c81e20e807083681b00c905b82c0152087,2,0xbf09247⟩,
⟨6860,0x6eab58f9a213384001c20c1054824010e079034010406e031,39,0x6b2865085f0024e550453806840416148c3521acb1dc41a687631ac72004405029584c40c6a6a50a50800f14c028ac3fa0a3a14344e309c5961220726aa8c6e1aa735586ad091d16e4⟩,
⟨6861,0x369db2110486a01d00b805802a414c08703c80f0070032,8,0x1f6815d87d405a710ec494491792c8⟩,
⟨5954,0x6f5b753b22d63888443a20907883bc1da0e106c83241820ba04001e40d006002c013407803801b80c8018005,13,0x10961bc05d0801301a600f45f9cbf28e6d03385284d5798dc⟩,
⟨5954,0x6ea769db22d90eb1f4da10007883a01c20c105d02c01520a604382000f2068030016008203c01c00dc064011,33,0x17c0223a4b6c93097422d685ad4bf0912a1a9202740840dd134ce68a0b4b1a043402680cd0019ff359a6554cd419a633562c0c007960c31b86a9cd561aa2⟩,
⟨6862,0x1b4ed90e9bb3a222508003c81e20e806082f81740b00548298140087,11,0x68649a7155c2c8e44849291243259056e4d00960c⟩,
⟨6863,0x369db21d37674449410007903c41d00da06082e816e0b0054828013e087,13,0x1340228653c4b3c955c3430678ccf79ace238e5504b06123a⟩,
⟨6864,0xda76c874dd9d111284001e40f107403041740b705802a4140087,7,0x591cb419243359c6804b06123a⟩,
⟨6865,0x6ea7591a9b13388902000f207883a01c20c105f82c015207e02d812407c03b0190068022005,16,0x83214e4114009d1da6374435c0a6432ca5a5884e96082de65830b720bd7⟩,
⟨6863,0x6ea769db21d64668c4ce24a08003c81e20e807083041600a9050021c10007902d812407c03b01b8080030011,31,0x1ad45e61912212c030826e85f92a365db8aae1ad134306b4036a875f0e9a6b3ca50800f2c186a58d4c9aa4354e5b90d511a9c352a2f5c5380ee2⟩,
⟨48,0xdd56b1f34626712504001e20e807083041600a9048021c10007902c812407c03b01c00dc040018,42,0x84b102a179842207e506b51f48644801800c209ba1b542fc874d2a2a54ec6709acf1ae20de46368089001e4e309c5960c20726370d5c1aaa24745b902620634352c6a64d521aa735586ad0a508a70⟩,
⟨5954,0xdd56b1c494100070830410e07903400dc062018,51,0x5f0088e96b425b64984d1495ef2fc256e889512481a9200c07631742200440505380bd70a5614882620634294229805158a290fe828e850d138c27166370d5c1aaa352c6a64d521aa735586ad091d16e435386a54d660f741f08042403c8c6d⟩,
⟨6863,0x3755ac7d3683e01e20e807082dc1600a904381e40b2019,9,0x1acb1dc41a9034d0ec631b86a9cd561ab4⟩,
⟨412,0x3755ac7d3684001e20e106082dc1600a9048021c100079034018008203c01c00dc040019,32,0x1e9254ec930819c032e5f84add05e6098835242ab83a6016805345811acf2c765284044938b2c2440e4d5518dc35326a90d539aac356848e808e000f⟩,
⟨6865,0x6ea769db21d4e69b72ee10007903841820b705802a410007903901c40d005802080f00700370190080032005,23,0x5db8aae10962bd241086a4857a2a8254ec1d3014d335466ac0cb8b0816065284044960c2c246a64d52011c⟩,
⟨6866,0x34dd9d1125087438010006082e81700b7058028013e087,7,0x450c9a196792a3655708e39541⟩,
⟨6867,0xdd4e9bb347977125087438010007083041740b805b82c014008704001e40b604d01f00ec06e020,17,0x10962edc2f1caac19b2213a16b0d6286d50ebe17a43a69ad229426a64d4a8a70⟩,
⟨412,0x6eab58e24a080038418208703c81a006e031,63,0x64481f585ac014417a43a68495093854ecd698dd12fb467fc92396242bd2492077106a40d343b18d688a700988287451c052b2006067008e174235446a70d4a9acc2dc83dd07c21a9635326a90d539ab831b86ab0d551039356852840078a60145628a43fa0a3a143431b49c6138b00f25830b090109⟩,
⟨3972,0x1babce809282000e106082a412007903400dc062005,46,0x588109e1dfe62508440f602ed02978d299a7e34366868d0b955c208c0374bb7154117202e44b7205f01d8c3dd02620127358e2440d4a020f040a6a54a508a6014521fd0b06190b323066fc5c719ab357a286851d0c6d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨5954,0x1bd705b02000f207203801980c806102d81600ac03e01d80e006e03201880a0040005,21,0x7dc1da611a035c04490daa09fc2dc00b6050c299825109c00024642cc8f193e330e6498c800f95⟩,
⟨6860,0x1a9cd36e5dc23010007f83c81c20c105e02c015207902c00dc040005,13,0x15e92ab83524aa2153b029a065c31a14a12c186a58d4c9aa4⟩,
⟨6865,0x6eaf645ac7ce884001c20c105b02a412007903401840b004101b80c4050005,35,0x5d08295852209886b30bb71097167e2cd87da104214f46ae07540b7c1606298051587f427165848c858b8e35386370d521aa7355839585b18a1a164028e8cd59abd⟩,
⟨6865,0xd916b1c4cc24a080038418208703c81a006e031,66,0x2360e1008921b54bee074d22285510d02155c21f05454a8d909e1a6604b456f8bd70a561488af4912a0988352431a0d750d3e3adc75a0ec635a23b8872b0b2016c60c785aa8f74294203bc5300a2b14521fd0b061918323c2e38cd59abd143428e86369aa235383e100ce010900f2003cc6e1a9635326a90d539aac⟩,
⟨1387,0x3757b22d63e7444ce0e106082400f206802c010406e031,30,0x2b585f90a4454542620a2c0c685db82ab90970be0412082105a61d502df0a508a2b0fe828e850d190b33566af4d4b1a9935486a9cd5616e4⟩,
⟨6867,0x6eaf645ac7d3683841820b705802a412008003c816407c03b01b8080020005,24,0x2ab04278af4849c177c2b7c6a4856a0d34053408e063409885284b06190b357a6370d4b1a9935486a9cd560a70⟩,
⟨6868,0x6eaf34810007903841820b705802a414008704001e40b603e01d80dc040018,21,0x56a0bf204849101a7e34026864d0b9a18342c5560bb7109e212e2b7c56f14a1001e6af45eb8a70⟩,
⟨6869,0x1babd916b1f3a224a08003841820b7054828010e07903901800b203b01b80c4030011,51,0x217803d0e5605a0113004e84651ba238403a697da2fb83928d690f1933fe56e887c15e9225434cc6a48d7135a8003c5300a2b14521fd051d0a1a2c1863f8c8f1abd35446a70c6e1a9635326a90d539aac24743b185eb8a700a5631b431a94a1⟩,
⟨6869,0xdd5ec8b58f9d112504001c20c105b82a410e07903901800b203b01b80c4030011,16,0x18417e43a695152a766b5431a94a1001e6460d5e9a9635326a90d539aac⟩,
⟨6867,0x3757b22d63e7444ce24a08003841820a9048021c0f207202c80ec06e031,44,0xe361d34a8a953b2ab85db843d909e212e17c02f195e915be2b781768d490ad402c834d0071029a0470d6a9ad314e0003c5300a2b0fe828e850d0c6d2c18642cc9f1abd35386370d4c9aa4354e6ab0b720f8f⟩,
⟨6866,0x1a6ece8892843a1c008003041700b7058028013e087,4,0x2ab85d3caa09ad2⟩,
⟨6869,0x1ac8d4de5dc29811e08c033013c09802d814009403e01c00dc040005,14,0x20c807e00e016cc17685e90e9a6a5008e0634352c6a64d521aa7⟩,
⟨1387,0x6c8b58e24a080038418208703c81a006e031,56,0x35a454ecd6a8da01ba23840bed17dc1c9467fc92392c82bd244a87710d331a921a680a68634098828742911ad31d8c15ac91d16e435a26a58d4c9aa4354e6370d5614a114c028ac3fa160c32166478cb28b8e33566af450d0a3a18da6a88d4e0f840338042403c800f⟩,
⟨6865,0x1bd7d91e6ec1c20d805c02d81600a904382000f206803081780a004801f00ec070037,23,0x344070f8a6104ca384480a97da2fb85f8493195ea14c83b88d538d4a17106a90d4d1a99001e64f8cb58a70⟩,
⟨6870,0x33a210007883a01c20d806483041780ba05802a4140087,22,0xb3617b52c865f00b4492702ab84984d141a1d34306810d019a0024aa5ad0b5a90f821f25f84895160c⟩,
⟨6871,0x6eaf6479d1cd204001c20c1054828010e07903401840b804101d80dc062011,59,0x591cb4415193020557008295eb023e41202bf8cba03523ed07d498b0314e492c099909e212e6ae45320adf179240b065218de354e35246a51ad614c028acb0619651d8c38cc5eb8a70202a34cc2958af7171c66ac50d1a9c2a3617e40621918357a28a400787f429421a7c5828a3a⟩,
⟨6865,0x3757b23ce884001c20c105b02a412008703c81a00c205c02080ec06e031,25,0x151535ae17e406204c40c686a58d6894a1001e29805158a290fe82868b061918357a3b1857b8eb71c661a7c5828a3a⟩,
⟨6871,0xd91e6ec1c20d805c02a410e08003c81a00c204802080e8070031,13,0x12632fc257a87711aa7202a35285c41aa414386a68d4c8a60⟩,
⟨6865,0x1babd9189282000e106082d815208703c81a006e031,34,0x93197e12bd43b88d5c9aa7202a35285c41aa5354814ac29104c40c686a58d6b9ad10d3e2bdc75a8f742dc852845300a1a2c183e1003c800f1d8c2c1451d0c6d⟩,
⟨6871,0x1a6ece88928380100074030416e0b0054828013e087,6,0x929155c33fe5504d69160c⟩,
⟨6872,0xd63e9b84941c008003c81c20c1050021c0f206801d80dc062018,42,0x7d48fb424962e400580b3f16765560a8d85f901841d34d6b8a602c185848c8c0f84001e6accd688635202a4018084856b0a56131031a1a963532528403c9ab920582e38cd59abd0338286851d0c6d⟩,
⟨6872,0x6b1f4dc24a08003c81c20c1050021c0f206801d80dc062018,32,0x269c4484b27964721ee56d8adc9a013432685cd0c1ad8200c2980b060f84001e48e8d68819c02122f5c80a852b098818d0d4b1a99294201e4636856b⟩,
⟨6873,0x37579a408003e81e80e106082dc14007902d81040760370188060022005,15,0x69f8d0b97682ab002c0bb7109e212e2b7c56f14a114c028e8c8c1abd⟩,
⟨6872,0x358fa9c12504001c20c1050021c0f206801d80dc062018,43,0x5db8d6b0b911a6635245910d781cbe3b40d6c98da31b061fcd6c0a60171c66acd4e0f841d8c2c14d68810917ae6b0c5381abd0338286851d0a29001e405429584c40c686a58d4c9aa4294201e4636856b⟩,
⟨6872,0x1ac7d4e09282000e1060821c0f206801d80dc062018,18,0x6105f90e9a5454a9d9ad8098818d0d4b1a993548003c03c9918357a067031a94a1⟩,
⟨6873,0xdeb816c07c03b019008003a005,2,0x2b5011d⟩,
⟨6874,0x4001fe0fd07903841820ba05b82c01520900438070030010,13,0x122034fc6804d0c9a1734306858aac05f809121310a50976e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨6872,0xd6389282000e1060821c0f206801d80dc062018,66,0x7d496971f6804185c804681da617c022486b81a946b1436a9a990e9c6a582fc95152a765560d659246200c40542959ada35b25bccbb7109e212e6ae45320a6615be2b78771102c1cc86378d539ad82942298051587f400f264785c719ab1d8c2c145aa9ad102122f5cd618a700ad66af40ce0a1a147428a4636800f⟩,
⟨6875,0xdd5ec8f58fa9cce8e5dc49410007903841820b7054828010e07903901640a803b01b80c4032010,59,0x4278376955804f2387cbb718f41c2016dc72610971ca01a747608fb420844054d62813b2fb85f843a685e91e326b5cadd15e92c4252840090a60145628a451d0a1a2c185848c8f193e337e6a88763123a1f1e2d54538015035286a64d52112a1a926a700a687f418da003cc859abd⟩,
⟨6875,0x6eaf647ac7d4e67472ee24a08003841820b7054828010e07903901640a803b01b80c4032010,27,0x69f8d0b90932ab01c6884f0bbe35b22b7c56f0ed01cbe61fcd6d9a9635326a905300a2b147429c00a8000f0fe831b4c859abd⟩,
⟨6873,0x1ac712504001c20c1050021c0f206801d80dc062010,49,0x1a960e346a649100d4a34fc6804af49a19342e6860d0b15582edc427884b9ad915be2b7835398de354e6b6c5300a2b2c182e38cd58f84160a6b440848bd7358629c02b58a1a147428a40a69ad80fe831b4007990b357a06702620079⟩,
⟨6875,0x1bd7cdd65dc1c20c105080ec0700370100064020005,14,0x3803e805da1c682f48495352c5284c85991802386a50a9d9515⟩,
⟨6876,0x1b23d63e6ec2f00f8070836016e0b0054821c1000790340120082019,12,0x202a6b2c33f0ee20d4e5884d5398dd1a946a90d4d1a99⟩,
⟨6873,0xd6389282000e1060821c0f206801d80dc062010,23,0x6b6cd6c84c4143401e4d6e014d0fe8003cc859ad835a23b18582856b33566af40ce1612021228e85300c6d⟩,
⟨6877,0x1babce884001e20e807303841820bc05b82c01520a004382000f205902400ec06e019,16,0x34305560adc909e31bc2b7cd5386981a926b58b061abd35383b1891d0bd7⟩,
⟨6872,0x6b1c494100070830410e07903400ec06e031,60,0x33fe512092c98a7016e492c2b500dd0e361d34a8a953b19c46b747e50f9a1f685db85c80b910be017c41768d33202a02c8038852b35b26b700a6811c35b029c05300a2b14521fd0b061612321664605c719ab357a2868d4e0f8400f2003c7630b05147431b45aa923a35a215ac0ce0109⟩,
⟨6873,0x6d434de10007903c41d00e106c03241700b0054828010e060,4,0x1e325f84af5112a⟩,
⟨6877,0x6eaf6fbac7cd287002000f807083041780b805b828010005b01f00e806e031,17,0xc080ee426ec3a70b3f213c26b4aa095582ab82980cdf9abd35306374d4d1a96⟩,
⟨6878,0x36a1b23d6387042f00f807883a01820b705802a410e08003c81a0070037,19,0x2e4059f8fb423803ea489295a924a243f0ac295b93402682cd0c1a162c186acc91d18dd⟩,
⟨6873,0x1babdbeeb1f2ee1c008003c41d00e106c030416e0a9050021c0f204101d00dc062018,30,0xba07380de017e084b951b2edc6b745c59ad9001e29805158a290fe828e850d160c2c246460cdc1abd1f1e2d54d4c98dd35346a5831a14a1⟩,
⟨6851,0x6f5f6460b704001e40d005501e00e006e005,4,0x14e86b0c5b219ab⟩,
⟨6873,0x3757b23d6384001c20c105b82a412008703c81a008203a01b80c4030010,43,0x11242398ed112f605d021a86c807e6399008e874e091254ecd6c9ade200c6a9c80a98dd35482870d4d1a99352c18d026214a114c028ac3fa161232306478cd59ab31d8c2c14d619abd143428e8514800f⟩,
⟨6873,0x3757b23d63e7442000e106082dc15209004381e40d004101d00dc062018,38,0x7da0fa91720492c0580b3f16765560a8a951b0bf26b78062963831c26ae4d539a96202a6a94d5205210a561488d6c94a1001e29803fa0a1a2c185848c8c19ab357a6acc5828a3a⟩,
⟨6877,0x11804001e40f107403841b00c9050022010e060,2,0x78c97e1⟩,
⟨6879,0x358fa6ecbb89282000f2070830414008703c81a006e031,60,0x2c9e2698aae097c2a3611cc38d044607e61a60d6e9a04340043f0038039005da1d342f49ad735bc34cc80a8a1d294228acb061918323c6a707c78b5502386a58d6e014d0fe8642cd6c9ad81f08003c03c9ad11d8c2c142b5961202122980d4a1ab920582e38cd59abd0338286851d0c6d⟩,
⟨6879,0x1ac7cbb89282000f2070830414008703c81a006e031,38,0x80a867e35ba1a9cb1095ea22546a9c6a51aa435be6ae48160a602c1858485c719ab14343b185828a3a1f1e2d540a69ad935b06b442b58f84021201e43fa0c6d001e642cd5e819c⟩,
⟨4704,0x1b23ce884001e60e106c03041520a6050021c0e40600240104074031,23,0x5ee8bdb16b424e03d70d2a1a2934424980bf095ba1a6640546a48a1d354e62a4c6f18da318062e05301a9c⟩,
⟨4704,0x6b1c494100070830414008703c81a006e031,40,0x2fc23c64af5112a1a6640546a5052b0a441310d5c9adf20584980530160c171c66ac50d1a9c1d8c2c1451d123a1f1e2d540a69ad935b06b442b58f84021201e43fa0c6d001e642cd5e819c⟩,
⟨6879,0x1babd91eb1f3a39ba08003c81c20c1054828412008703c81a008203a01b80c4032010,54,0xb54910e2d30498459d97e124d04054d339a28343a2874d021a0134066800cff9aa42c424940d538ef60d301a741f903f300e00e4017685e909381310a508a600fe85830b09190b32306a707630b050238003cd4b0ce12a766ae48160b8e33566af450d0a3a⟩,
⟨6880,0x6f5f37424a04f02700e403a01b8064022005,5,0x71b0e9a02c4059190b⟩,
⟨412,0x358e24a080038418208703c81a006e031,44,0x7e601c076802ed1cbe61fc2f49adf09381310d7015152a764980d4b1adc029a054008e1ad935866b60d688ec6160a15ac7c20b8e33566460c859abd033852840078a6014521fd051d0a1a18da01e4b090109⟩,
⟨1387,0x1b4ed63e69029009804801a00c205a02c0124022005,4,0xd214f41bc8089⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨1268,0x358e26608003c41c20d906082e81600a9050024010e07803401840b404101e00e0040018,55,0x4b04a8d84f42b4617e492e110e018e68a0d0e96b42d6a5a58d021a0134066800cff90f92fce5f9492795e9225435242b58f8a1f123e14763000f2c186370d5c191832b06af483384c40c686a58d4c9aa4354e6ab0d511a9c352a18d4a50963b271641988341612⟩,
⟨4704,0x1b7cd90e69023810007903c41c20d806483041740b0054828010e06102080f0030011,15,0x17e4063951b2d2c6b58927800f2c186ae0d511a9c352a18d4a50963b⟩,
⟨1268,0x1ac713304001e20e106082e81600a9050024010e07803401840b404101e00e0040018,27,0x15ac6a48eb024c013d000798dc35704198c8c1958357a419c9c584c40c686a58d4c9aa4354e6ab0834161235386a5431a94a1⟩,
⟨1387,0x37ae05d02d80f8076032,3,0x1ae076986f6⟩,
⟨6865,0x1b22d63e9b42c011807083681b209804802000c205e02e0104040005,10,0x10b0d490fb85fa47631a9635326a90d539aac⟩,
⟨6872,0x369db21ce884001e40f107403841820bf05802a413e08704001e00b605001f00ec070037,26,0xd08f9b2d2c30145e69243213c54f0aa2000f2c1866fcd521aa7355841a05eb9aa235382998532056b14e06af48339612⟩,
⟨6873,0xdd5ed3b59024a08003c41d00e105e02e01600a904f026012008702d814007c03b01c00dc040018,35,0x5a9cc1101a11c203ea02361088249602c022486b8212e1b543b0074d18da003c9c59918323c131031a1a9635326a90d539aa235386a5431a8a6614c815ac5381abd⟩,
⟨4704,0x1ac713309282000e1060828010e06801d80dc062018,59,0x44a487d9ace3402686cd0c155c35b06b6429e8d4924c06b442b5951b025c299877104f41ee8003c5300a2b14521fd051d0a1a2c186370d5c190b3230661cd5e906717ae29c0d4e1a950c6a58ec800852b098818d0d4b1a9935486a9cd5614a118da4e2c03c906620d00670b090109⟩,
⟨4704,0xd6389282000e1060828010e06801d80dc062018,72,0x1e8459b87ad12383044384023602d00a720de46a4809d35ac374476316963408680051616472c102d50b41955c2a3617e4061074d35ae699cd289a1835a048e87c796e424c058ec8009aa20a566a702621a950c6818d4a508089001e29803fa0c6d2c186370d5c106631fc6460d5e9067271601e4d4b1a9935486a9cd561068033858480848bd7⟩,
⟨6862,0x35919770d484702000f207883a01c20c906082e81600a9050021c0c2041,32,0x2cba4438b2397e52d126b58aae151b0e34060c6e896b52d2c5f840079a9635326a90d539aa235386a54d4a15e921f244a8b0619ff343a6800d141a03⟩,
⟨6865,0x1babda76c875edac7d3765dc3f81c008003841b20c906082e01600a003080f007603801b8080032005,31,0x59c4a9e17982ab83ea0823109707f608042bf819f00e039700cb83a6008c5f9cbf28f891d8c52840449a96353229c008e1a953528053cc859abd⟩,
⟨328,0x6eaf645ac7cbb870035210007c03a01c20d806082e014008804381840b404101d80dc062019,45,0x16712a785e60aae152d208c0fec84b871a223a15fc038014802723a040cb83a6008c395834a94a1011229805148a1a31b86a58d4c9aa414e004700a78d4902981fd0c859abd001e6a70d4a9a94354e6ab0d3f1a00⟩,
⟨328,0xd90eb1f2ee10007083041520a004381e00c204101d80dc062019,64,0x161842787cd954403426b54725155c1cb644502b58bbe14c839e4771014835a2404cd671a2834fc6810d019a002c48493caf4912a1a9205300a794a1001e29805158a290fe828e850d160c355e6370d5c106632166460c8f1965337e6af48339a9635326a90d539aac20d058485eb8a7035446a70d4a9a94⟩,
⟨6865,0x6df3643a6ece888942000f207883041740b705802a4140087,3,0x6b40b1d9ab8⟩,
⟨6869,0x4001f00f207803a41900c105e02dc1600a9050027c110087,11,0x5f5cad198bd258843cc91d1a0134305570b061541⟩,
⟨6872,0x1babd646a6c33c0e106082f814009f04b022410e08003b01c40bc03e,9,0xbfd1c204278aa4934b22504484cdf9abd⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<108 then (if page<54 then (if page<27 then (if page<13 then (if page<6 then (if page<3 then (if page<1 then 0x7e00f801e803c007600e801c8038006e00d801a8034006600c801880c3005e00b8016802c005600a80148028004e00980128024004600880108020003e007800e801c0036006800c8018002e005800a8014002600480088010001e0038006800c001600280048008000e00180028004000600080008000 else (if page<2 then 0xf801ec03d007800ee01d803a807400e601c8038807000de01b8036806c00d601a8034806800ce0198032859b00c8018c031006100c0017c02f005d00b8016c02d005900b0015c02b005500a8014c029005100a0013c027004d0098012c02501b7009201200238046008a011002181ce038201080208040 else 0x35c002e805c80b8016e02d805a80b4016602c805880b0015e02b805680ac01566b6c05500a90150029c05300a50148028c05100a10140027c04f009d0138026c04d00990130025c04b00950128024c04900910120023c047008d0118022c04500890110021c04300850108020c0410081010001fc03f007d)) else (if page<4 then 0x1f428bc07c80f801ee03d807a80f401e603c807880f001dc03b407600eb01d403a407400e701cc039407200e301c4038407000df01bc03747ff80dc01b6036806c80d801ae035806a80d401a6034806880d0019e033806680cc0196032806480c8018e031806280c40184030406000bf017c02f405e00bb else (if page<5 then 0x27804ec09d0139027004dc09b0135026804cc0990131025e6b04097012d025604a80948128024e04980928124024604880908120023e047808e811c0236046808c8118022e045808a8114022604480888110021e0438086810c021604280840107020c041408201030204040408000ff01fc03f407e00fb else 0x2fc05f40be017b02f405e40bc017602ea05d00b9817202e205c00b7816e02da05b00b5816a02d205a00b3816602ca05900b1816202c205800af815e02ba05700ad815a02b205600ab815602aa05500a9815202a205400a7814e029a05300a5814a0292051c0a301450288050c0a10141028004fc09f013d))) else (if page<9 then (if page<7 then 0x39607280e481c8038e07180e181be037a06f00dd81ba037206e00db01b3036406c40d801af035c06b40d601ab035406a40d401a7034c06940d201a3034406800cf819e033a066c0cd01990330065cd660196032a06500c98192032206400c7818d03145d080c48188030c06140c20183030406040c0017f else (if page<8 then 0x410081c103020504086b0c0d082030404080410001ff0c983e100ff01fd03f807ec0fd01f903f007dc0fb01f503e807cc0f901f103e007bc0f701ed03d807ac0f501e903d0079c0f301e503c8078c0f101e103c0077c0ef01dd03b8076c0ed01d903b0075c0eb01d503a8074c0e901d103a0073c0e681cc else 0x490091c12302450488090c1210241048008fc11f023d047808ec11d0239047008dc11b0235046608c824f0231046008bc117022d045808ac11502290450089c11302250448088c11102210440087c10f021d0438086c10d02190430085c10b02150428084c10902110420083c107020d0418082c1050209)) else (if page<11 then (if page<10 then 0x5120a20143828605080a0c1410281050009fc13f027d04f809ec13d027904f009dc13b027504e809cc139027104e009bc137026d04d809ac135026904d0099c133026504c8098c131026104c0097c12f025d04b8096c12d025904b0095c12b025504a8094c129025104a0093c127024d0498092c1250249 else 0x5920b2016382c6058a0b1016182c205820b0015f82be057a0af015d82ba05720ae015b82b6056a0ad015982b205620ac015782ae055a0ab015582aa05520aa015382a6054a0a9015182a205420a8014f829e053a0a7014d829a05320a6014b8296052a0a50149829205220a40147828e051a0a30145828a) else (if page<12 then 0x6100c1c183030506080c0c181030106000bfc17f02fd05f80bec17d02f905f00bdc17b02f505e80bcc17902f105e00bbc17702ed038a0bb017582ea05d20ba017382e605ca0b9017182e205c20b8016f82de05ba0b7016d82da05b20b6016b82d605aa0b5016982d205a20b4016782ce059a0b3016582ca else 0x6920d201a38346068a0d101a1834206820d0019f833e067a0cf019d833a06720ce019b8336066a0cd0199833206620cc0197832e065a0cb0195832a06520ca01938326064a0c90191832206420c8018f831d06380c6c18d031906300c5c18b031506280c4c189031106200c3c187030d06180c2c1850309)))) else (if page<20 then (if page<16 then (if page<14 then 0x7120e201c38386070a0e101c1838207020e001bf837e06fa0df01bd837a06f20de01bb837606ea0dd01b9837206e20dc01b7836e06da0db01b5836a06d20da01b3836606ca0d901b1836206c20d801af835e06ba0d701ad835a06b20d601ab835606aa0d501a9835206a20d401a7834e069a0d301a5834a else (if page<15 then 0x7940f241e403c7078c0f141e203c307840f041e003bf077c0ef41de03bb07740ee41dc03b7076c0ed41da03b307640ec41d803af12ae0eb81d683ac07560ea81d483a8074e0e981d283a407460e881d083a0073c0e741ce039b07340e641cc0397072c0e541ca039307220e401c7838e071a0e301c5838a else 0x810101c203040502ee10102018402080210001ff83fe07fa0ff01fd83fa07f20fdc1fb03f507e80fcc1f903f107e00fbc1f703ed07d80fac0c383ea07d20fa01f383e607ca0f901f183e207c20f801ef83de07ba0f701ed83da07b20f601eb83d607aa0f501e983d207a20f401e783ce079a0e7c1e603cb)) else (if page<18 then (if page<17 then 0x890111c22304450888110c2210441088010fc21f043d087810ec21d0439087010dc21b0435086810cc2190431086010bc217042d085810ac21504290850109c21304250848108c2110421083c107420e041b0834106420c0417082c105449003f80828104c20904110820103c207040d0818102c2050409 else 0x910121c24304850908120c2410481090011fc23f047d08f811ec23d047908f011dc23b047508e811cc239047108e011bc237046d08d811ac235046908d0119c233046508c8118c231046108c0117c22f045d08b8116c22d045908b0115c22b045508a8114c229045108a0113c227044d0898112c2250449) else (if page<19 then 0x990131c26304c50988130c26104c1098012fc25f04bd097812ec25d04b9097012dc25b04b5096812cc25904b1096012bc25704ad095812ac25504a90950129c25304a50948128c25104a10940127c24e849c0936126824c8498092e125824a8494092612482488490091e1238246848c091612282449ada else 0xa12142028385060a0a141028185020a02140027f84fe09fa13f027d84fa09f213e027b84f609ea13cc27904f109e013bc27704ed09d813ac27504e909d0139c27304e509c8138c27104e109c0137c26f04dd09b8136c26d04d909b0135c26b04d509a8134c26904d109a0133c26704cd0998132c26504c9))) else (if page<23 then (if page<21 then 0xa9215202a385460a8a15102a185420a82150029f853e0a7a14f029d853a0a7214e029b85360a6a14d029985320a6214c0297852e0a5a14b0295852a0a5214a029385260a4a149029185220a42148028f851e0a3a147028d851a0a32146028b85160a2a145028985120a221440287850e0a1a1430285850a else (if page<22 then 0xb0e16182c285840b0616082c085800afe15f82be857c0af615e82bc85780aee15d82ba85730ae415c40da05700ade15b80da856d083e15b02b505690ad0159c2b305650ac8158c2b105610ac0157c2af055d0ab807002ad855a0ab215602ab85560aaa15502a985520aa215402a7854e0a9a15302a5854a else 0xb90171c2e305c50b88170c2e105c10b8016fc2df05bd0b7816e82dc85b80b6e16d886a05b50b6816ccd6285b20b6216bc2d705ad0b5816ac2d505a90b50169c2d305a50b48168c2d105a10b40167c2cf059d0b3816682cc85980b2e16582ca85940b2616482c885900b1e16382c6858c0b1616282c48588)) else (if page<25 then (if page<24 then 0xc0a181030186020c0017fc64584f4244e6b5001805fd0bf86b082fd05f90bf017dc2fb05f50be817cc2f905f10be017bc2f705ed0bd817ac2f505e90bd0179c2f305e50bc8178c2f105e10bc0177c2ef05dd0bb8176c2ed05d90bb0175c2eb05d50ba8174c2e905d10ba0173c2e705cd0b98172c2e505c9 else 0xc88190c32106410c8018fc31f063d0c7818ec31d06390c7018dc31b06350c6818cc31906310c6018bc317062d0c5818ac31506290c50189c31306250c48188c31106210c40187c30f061d0c38186c30d06190c30185c30b06150c28184c30906110c20183c307060d0c18182c30506090c10181c9300606) else (if page<26 then 0xd0019fc33f067d0cf819ecd6e067a0cf219e033b86760cea19d033986720ce219c0337866e1ea42934336866c0cd619a833486680290199c33306650cc8198c33106600cbe197832e865c0cb6196832c86580cae195832a86540ca6194832886500c9e2448327064d3594192c32506490c90191c3230645 else 0xd7e1af835e86bc0d761ae835c86b80d6e1ad835a86b40d661ac835886b00d5e1ab835686ac0d561aa835486a80d4e1a9835286a40d466b3c35106a10d401a7c34f069d0d381a6c34d06990d301a5c34b06950d281a4c34906910d201a3c347068d0d181a2c34506890d101a1c34306850d081a0c3410681))))) else (if page<40 then (if page<33 then (if page<30 then (if page<28 then 0xdfe1bf837e86fc0df61be837c86f80dee1bd837a86f40de61bc837886f00dde1bb837686ec0dd61ba837486e80dce1b9837286e40dc61b8837086e00dbe1b7836e86dc0db61b6836c86d80dae1b5836a86d40da61b4836886d00d9e1b3836686cc0d961b2836486c80d8e1b1836286c40d861b0836086c0 else (if page<29 then 0xe801cfc39f073d0e781cec39d07390e701cdc39b07350e681ccc39907310e601cbc397072d0e581cac39507290e501c9c39307250e481c8c39107210e401c7c38f071d0e381c6c38d07190e301c5c38b07140e261c4838887100e1e1c38386870c0e161c2838487080e0e1c1838287040e061c083808700 else 0xf001dfc3bf077d0ef81dec3bc07770eec1dd43ba07730ee41dc43b8076f0edc1db43b6076b0ed41da43b407670ecc1d943b2110b0ec61d883b0875f0ec01d783ae875c0eb61d683ac87580eae1d583aa87540ea645b43a907510ea01d3c3a7074d0e981d2c3a507490e901d1c3a307450e881d0c3a10741)) else (if page<31 then 0xf801efc3df07bd0f781eec71f07ba0f721ee03db87b60f6a1ed03d907b10f601ebc3d707ad0f581eac3d507a90f501e9c3d307a50f481e8c3d107a10f401e7c3cf079d0f381e6c3cd07990f301e5c3cb07950f281e4c3c907910f201e3c3c7078d0f181e2c3c507890f101e1c3c307850f081e0c3c10781 else (if page<32 then 0x10001ffc3ff07fd0ff81fec3fd07f90ff01fdc3fb018b0fea1fd03f987f20fe21fc03f787ee0fd81fac3f507e90fd01f9c3f307e50fc817f83f187e20fc21f803ef87de0fba1f703ed87da0fb21f603eb87d60faa1f503e987d20fa21f403e787ce0f9a1f303e587ca0f921f203e387c60f8a1f103e187c1 else 0x108020fc41f083d107820ec41d0839107020dc41b0835106820cc4190831106020bc417082d105820ac41508291050209c41308251048208c41108211040207c40f081d1038206c40d08191030205c40b08151028204c40908111020203c407080d1018202c40508091010201c40308051008200c4010801))) else (if page<36 then (if page<34 then 0x11042204440087e10fa21f043d887a10f221e043b887610ea21d0439887210e221c0437886e10da21b0435886a10d221a0433886610ca2190431886210c2218042f885e10ba217042d885910b0215c1c9085610aa2150429885210a22140427884e109a2130425884a109221204238846108a21104218842 else (if page<35 then 0x117c1c5445e88bc117622e845c812c08403c6c45c08b7116c22d445a08b3116422c445808af115c22b445608ab115422a445408a7114c229445208a311442284450089f113c227444e089b1134226444c0897112c225444a089311242244448088f111c2234446088b111422244440887110c22144420883 else 0x11f423e447c08f711ec23d447a08f311e423c447808ef11dc23b447608eb11d423a447408e711cc239447208e311c4238447008df0b60237846e88dc11b6344499288d911b0245046b88d611aa235057908d311a4234446808cf119c2334466018c1194232446408c7118c231446208c31184230446008bf)) else (if page<38 then (if page<37 then 0x127e24f849e893c127624e849c8938126e24d849a8934126624c84988930125e24b8496892c125624a84948928124e2498492892412462488490891f123c247448e091b1234246448c0917122c2454489890f121c2434486090b121424244840907120c241448209031204240448008ff11fc23f447e08fb else 0x130226004bf897e12fa25f04bd897a12f225e04bb897612ea25d04b9897212e225c04b7896e12da25b04b5896a12d225a04b3896612ca25904b1896212c225804af895e12ba25704ad895a12b203bc4aa895412a625484a88950129e25384a6894c129625284a48948128e25184a28944128625084a08940) else (if page<39 then 0x138026fc4df09bd137826ec4dd09b9137026dc4db09b5136826cc4d909b1136026bc4d709ad135831c84d589aa135226a04d389a6134a26904d189a2134226804cf899e133a26704cd899a133226604cb8996132a26504c98992132226404c7898e131a26304c5898a131226204c38986130a26104c18982 else 0x140027fc4ff09fd13f827ec4fd09f913f027dc4fb09f513e827cc4f909f113e027bc4f709ed13d827ac4f509e913d0279c4f309e513c8278c4f109e113c0277c4ef09dd13b8276c4ed09d913b0275c4eb09d513a8274c4e909d113a0273c4e709cd1398272c4e509c91390271c4e309c51388270c4e109c1)))) else (if page<47 then (if page<43 then (if page<41 then 0x147a04c051e0a3b147428e451c0a37146c28d451a0a33146428c45180a2e145a28b05158a2a145228a05138a26144a28905118a221442288050f8a1e143a287050d8a1a1432067050c091115ca6b4c50b0a151428284c5090a110bf628405078a0e141a28305058a0a1410281c5030a051408280c5010a01 else (if page<42 then 0x14f029dc53b0a7514e829cc5390a7114e029bc5370a6d14d829ac5350a6914d0299c5330a650ad629905319acd35902988530938e14c0297c52f0a5d14b8296c52d0a5914b0295c52b0a5514a8294c5290a5114a0293c5270a4c149629280848079149229205238a46148a29105218a421482290051f8a3e else 0x156e2ad855a8ab415662ac85588ab0155e2ab85568aac15562aa85548aa8154e2a985528aa415462a885508aa0153e2a7854e8a9c15362a6854c8a98152e1de87758a9515282a4c5490a9115202a3c5470a8d15182a2c5450a8915102a1c5430a8515082a0c5410a81150029fc53f0a7d14f829ec53d0a79)) else (if page<45 then (if page<44 then 0x15ea2bd05798af115e02bbc57701c215da2bb05758ffb15d22ba05738ae615c82b8c5710ae115c02b7c56f0add15b82b6c56d0ad915b06b7856b8ad615aa2b505698ad215a22b40567885a33882b385668acc15962b285648ac8158e2b185628ac415862b085608ac0157e2af855e8abc15762ae855c8ab8 else 0x165e2cb85968b2c16562ca85948b28164e2c985928b2416462c885908b20163e2c7858e8b1c16362c6858c8b18162e2c5858a8b1416262c4818f07c216222c405878b0e161a2c303f69ac416166b005850b0916102c1c5830b0516082c0c5811ac716022c0057f8afe15fa2bf057d8afa03882be057b8af6) else (if page<46 then 0x16de2db85b68b6c16d62da85b48b6816ce2d985b28b6416c62d885b08b6016be2d785ae8b5c16b62d685ac8b5816ae2d585aa8b5416a62d485a88b50169e2d385a68b4c16962d285a48b48168e2d185a28b4416862d085a08b40167e2cf859e8b3c16762ce859c8b38166e2cd859a8b3416662cc85988b30 else 0x175e2eb85d68bac17562ea85d48ba8174e2e985d28ba417462e885d08ba0173e2e785ce8b9c17362e685cc8b98172e2e585ca8b9417262e485c88b90171e2e385c68b8c17162e285c48b88170e2e185c28b8417062e085c08b8016fe2df85be8b7c16f62de85bc8b7816ee2dd85ba8b7416e62dc85b88b70))) else (if page<50 then (if page<48 then 0x17dc2fb45f60beb17d42fa45f40be717cc2f945f20be317c42f845f00bdf17bc2f745ee0bdb17b42f645ec0bd717ac2f545ea0bd317a42f445e80bcf179c2f345e60bcb17942f245e40bc7178c2f145e20bc317842f045e00bbf177c2ba85de8bbc17762ee85dc8bb8176e2ed85da8bb417662ec85d88bb0 else (if page<49 then 0x185a30b06158c2a185230a06138c26184a30906118c221842308060f8c1e183a307060d8c1a1832306060b8c16182a30506098c12182230406078c0e181a30306058c0a35b030246040c07180c30146020c03180430046000bff17fc2ff45fe0bfb17f42fe45fc0bf717ec2fd45fa0bf317e42fc45f80bef else 0x18da31b06358c6a18d231a06338c6618ca31906318c6218c2318062f8c5e18ba317062d8c5a18b2316062b8c5618aa31506298c5218a231406278c4e189a31306258c4a189231206238c46188a31106218c421882310061f8c3e187a30f061d8c3a187230e061b8c36186a30d06198c32186230c06178c2e)) else (if page<52 then (if page<51 then 0x195e32b86568cac195632a86548ca8194e32986528ca4194632886508ca0193e327864e8c9c1936326864c8c98192e325864a8c94192632486488c90191e32386468c8c191432246440c87190c32146420c83190432046400c7f18fc31f463e0c7b18f431e463c0c7718ec31d463a0c7318e231c06378c6e else 0x19da33b06758cea19d233a06738ce619ca33906718ce219c2338066f8cde19ba337066d8cda19b2336066b8cd619aa33506698cd219a233406678cce199a33306658cca199233206638cc6198a33106618cc2359c33046600cbf197c244065e8cbc197632e865c8cb8196e32d865a8cb4196632c86588cb0) else (if page<53 then 0x1a5c34b46960d2b1a5434a46940d271a4c34946920d231a4434846900d1f1a3c347468e0d1b1a34346468c0d171a2c345468a0d131a2434406878d0e1a1a34306858d0a1a1234206838d061a0a34106818d021a02340067f8cfe19fa33f067d8cfa19f233e067b8cf619ea33d06798cf219e233c06778cee else 0x1adc35b46b60d6b1ad435a46b40d671acc35946b20d631ac435846b00d5f1abc35746ae0d5b1ab435646ac0d571aac35546aa0d531aa435446a80d4f1a9c35346a60d4b1a9435246a40d471a8c35146a20d431a8435046a00d3f1a7c34f469e0d3b1a7434e469c0d371a6c34d469a0d331a6434c46980d2f)))))) else (if page<81 then (if page<67 then (if page<60 then (if page<57 then (if page<55 then 0x1b5c36b46d60dab1b5436a46d40da71b4c36946d20da31b4436846d00d9f1b3c36746ce0d9b1b3436646cc0d971b2c36546ca0d931b2436446c80d8f1b1c36346c60d8b1b1436246c40d871b0c36146c20d831b0436046c00d7f1afc35f46be0d7b1af435e46bc0d771aec35d46ba0d731ae435c46b80d6f else (if page<56 then 0x1bde37b86f68dec1bd637a86f48de81bce37986f28de41bc637886f08de01bbe37786ee8ddc1bb637686ec0dd71bac37546ea0dd31ba437446e80dcf1b9c37346e60dcb1b9437246e40dc71b8c37146e20dc31b8437046e00dbf1b7c36f46de0dbb1b7436e46dc0db71b6c36d46da0db31b6436c46d80daf else 0x1c5e38b87168e2c1c5638a87148e281c4e38987128e241c4638887108e201c3e387870e8e1c1c36386870c8e181c2e385870a8e141c2638487088e101c1e38387068e0c1c1638287048e081c0e38187028e041c0638087008e001bfe37f86fe8dfc1bf637e86fc8df81bee37d86fa8df41be637c86f88df0)) else (if page<58 then 0x1cde39b87368e6c1cd639a87348e681cce39987328e641cc639887308e601cbe397872e8e5c1cb6396872c8e581cae395872a8e541ca639487288e501c9e39387268e4c1c962be47250e491c90391c7230e451c88390c7210e411c8038fc71e8e3c1c7638e871c8e381c6e38d871a8e341c6638c87188e30 else (if page<59 then 0x1d5e3ab87568eac1d563aa87548ea81d4e3a987528ea41d463a887508ea01d3e3a7874e8e9c1d363a6874c8e981d2e3a5874a8e941d263a487488e901d1e3a387468e8c1d163a287448e881d0e3a187428e841d063a087408e801cfe39f873e8e7c1cf639e873c8e781cee39d873a8e741ce639c87388e70 else 0x1dde3bb87768eec1dd43ba47740ee71dcc3b947720ee31dc43b847700edf1dbc3b7476e0edb1db43b6476c0ed71dac3b5476a0ed31da43b447680ecf1d9c3b347660ecb1d943b247640ec71d8c3b147620ec31d843b047600ebf1d7c3af475e0ebb1d743ae4d630eb81d6e3ad875a8eb41d663ac87588eb0))) else (if page<63 then (if page<61 then 0x1e563ca87948f281e4e3c987928f241e4623687910f211e403c7c50b8f1e1e3a3c704ac06611e346b7478c8f181e2e3c5878a8f141e263c487888f101e1e3c387868f0c1e163c287848f081e0e3c187828f041e063c087808f001dfe3bf877e8efc1df63be877c8ef81dee3bd877a8ef41de63bc87788ef0 else (if page<62 then 0x1ed63da87b48f681ece3d987b28f641ec63d887b08f601ebe3d787ae8f5c1eb63d687ac8f581eae3d587aa8f541ea63d447a80f4f1e9c3d347a60f4b1e943d247a40f471e8c3d147a20f431e843d0483c0f401e7e3cf879e8f3c1e763ce879c8f381e6e3cd879a8f341e663cc87988f301e5e3cb87968f2c else 0x1f5a3eb07d58faa1f523ea07d38fa61f4a3e907d18fa21f423e807cf8f9e1f3a3e707cd8f9a1f323e607cb8f961f2a3e507c98f921f223e407c78f8e1f1a3e307c58f8a1f123e207c38f861f0a3e0c7c10f811f003dfc7bf0f7d1ef83dec7bd0f791ef03ddc7bb0f741ee63dc87b88f701ede3db87b68f6c)) else (if page<65 then (if page<64 then 0x1fdc3fb47f60feb1fd43fa47f40fe71fcc3f947f20fe31fc43f847f00fdf1fbc3f747ee0fdb1fb43f647ec0fd71fac3f547ea0fd31fa43f447e80fcf1f9c3f347e60fcb1f943f247e40fc71f8c3f147e20fc31f843f047e00fbe1f7a3ef07dd8fba1f723ee07db8fb61f6a3ed07d98fb21f623ec07d78fae else 0x206040bc817102d205840ac81510292050409c81310252048408c81110212040407c80f101d2038406c80d10192030405c80b10152028404c80910112020403c807100d2018402c80510092010401c80310052008400c801100120003ff87fe8ffc1ff43fe47fc0ff71fec3fd47fa0ff31fe43fc47f80fef) else (if page<66 then 0x20da41b0835906a20d241a0833906620ca4190831906211964184830105f20bc417482e105b20b4416482c1abe20ae415882a905420a641488289050209e21fc827104d2098412c82510492090411c82310452088410c8211041208040fc81f103d207840ec81d1039207040dc81b1035206840cc8191031 else 0x215c42b485610ab215442a485410a7214c429485210a321444284850109f213c427484e109b2134426484c1097212c425484a109321244244848108f211c4234846108b211442248441087210c4214842108321044204840107f20fc41f483e107b20f441e483b907620ea41d0839907220e241c0837906e)))) else (if page<74 then (if page<70 then (if page<68 then 0x21da43b087590ea21d243a087390e621ca439087190e221c2438086f90de21ba437086d90da21b20a1486c10d721ac435454b10d321a4434486810cf219c433486610cb2194432486410c7218c431486210c32184430486010bf217c42f485e10bb217442e485c10b7216c42d485a10b3216442c485810af else (if page<69 then 0x225844ac89511292250449c89311252248448c89111212240447c88f111d2238446c88d11192230445c88b11152228444c88911112220443c887110d221844288849108220e4418882910422064408880910021fe282487f10fd21f843ec87d10f921f043dc87b10f521e843ccd6a90f221e243c087790ee else 0x22d645a88b4916822ce45988b2916422c645888b0916022be45788ae915c22b645688ac915822ae45588aa915422a645488a89150229e45388a6914c229606388a511492290451c8a311452288450c8a11141228044fc89f113d227844ec89d1139227063bc89b9136226a44d08999132226244bc897112d)) else (if page<72 then (if page<71 then 0x2348468c8d111a12340467c8cf119d2338466c8cd11991eea46608cb91960ef24abc8ca9194232646488c89190231e46388c6918c231646288c49188230e46188c29184230646088c085bb230015d08bf917e22fa45f08bd9abf1f7e45e88bc91780f6645dc8bb117522e845cc8b9117122e045bc8b7116c else 0x23c8478c8f111e123c0477c8ef11dd23b8476c8ed11d923b0475c8eb11d523a8474c8e911d123a0473c8e711cd2398472c8e511c92390471c8e311c52388470c8e111c1238046fc8df11bd237846ec8dd11b9237046dc8db11b5236846cc8d911b1236046bc8d711ad235846ac8d511a92350469c8d311a5) else (if page<73 then 0x35ae48889109220037e487c90f121d2438486c90d12192430485c90b12152428484c90912112420483c907120d2418482c90512092410481c90312052408480c9011201240047fc8ff11fd23f847ec8fd11f923f047dc8fb11f523e847cc8f911f123e047bc8f711ed23d847ac8f511e923d0479c8f311e5 else 0x24b8496c92d125924b0495c92b125524a8494c929125124a0493c927124d2498492c925124924906b2c9239246248a4910921924224824900300923f247c48f491e123b247448e491c1237246c48d4d649234246648c89189230245e6b589171ad135a048b4916122b245448a49141226244a48909119ad2))) else (if page<77 then (if page<75 then 0x253a4a7094d929a25324a6094b9296252a4a50949929225224a40947928e251a4a30945928a25124a209439286250a4a10941928225024a0093f927e24fa49f093d927a24f249e093b927624ea49d0939927224e249c0937926e24da49b0935926a24d249a0933926624ca4990931926224c2497c92f125d else (if page<76 then 0x25bc4b7496e12db25b44b6496c12d725ac4b5496a12d325a44b4496812cf259c4b3496612cb25944b2496412c7258c4b1496212c325844b0496012bf257c4af495e12bb25744ae495c12b7256c4ad495a12b325644ac495812ae255a4ab095592aa25524aa095392a6254a4a9095192a225424a8094f929e else 0x263c4c7498e131b26344c6498c1317262c4c5498a131326244c44988130f261c4c34986130b26144c249841307260c4c14982130326044c0498012ff25fc4bf497e12fb25f44be497c12f725ec4bd497a12f325e44bc497812ef25dc4bb497612eb25d44ba497412e725cc4b9497212e325c44b8497012df)) else (if page<79 then (if page<78 then 0x26bc4d749ae135b26b44d649ac135726ac4d549aa135326a44d449a8134f269c4d349a6134b26944d249a4134704684d189a2934426864d089a09340267e4cf899e933c26764ce899c9338266e4cd899a933426664cc89989330265e4cb8996932c26564ca89949328264e4c98992132326444c84990131f else 0x273e4e789ce939c27364e689cc9398272e4e589ca939427264e489c89390271e4e349c6138b27144e249c41387270c4e149c2138327044e049c0137f26fc4df49be137b26f44de49bc137726ec4dd49ba137326e44dc49b8136f26dc4db49b6136b26d44da49b4136726cc4d949b2136326c44d849b0135f) else (if page<80 then 0x27bc4f749ee13db27b44f649ec13d727ac4f549ea13d327a44f449e813cf279c4f349e613cb27944f249e413c7278c4f149e213c327844f049e013bf277c4ef49de13bb27744ee49dc13b7276c4ed489813b427664ec89d893b0275e4eb89d693ac27564ea89d493a8274e4e989d293a427464e889d093a0 else 0x283c5074a0e141b28345064a0c1417282c5054a0a141328245044a08140f281c5034a06140b28145024a041407280c5014a02140328045004a0013ff27fc4ff49fe13fb27f44fe49fc13f727ec4fd49fa13f327e44fc49f813ef27dc4fb49f613eb27d44fa49f413e727cc4f949f213e327c44f849f013df))))) else (if page<94 then (if page<87 then (if page<84 then (if page<82 then 0x28bc5174a2e145b28b45164a2c145728ac5154a2a145328a45144a28144f289c5134a26144b28945124a241447288c5114a22144328845104a20143f287c50f4a1e143b287450e4a1c1437286c50d4a1a1433286450c4a18142f285c50b4a16142b285450a4a141427284c5094a12142328445084a10141f else (if page<83 then 0x293c5274a4e149b29345264a4c1497292c5254a4a149329245244a48148f291c5234a46148b29145224a441487290c5214a42148329045204a40147f28fc51f4a3e147b28f451e4a3c147728ec51d4a3a147328e451c4a38146f28dc51b4a36146b28d451a4a34146728cc5194a32146328c45184a30145f else 0x29bc5374a6e14db29b45364a6c14d729ac5354a6a14d329a45344a6814cf299c5334a6614cb29945324a6414c7298c5314a6214c329845304a6014bf297c52f4a5e14bb297452e4a5c14b7296c52d4a5a14b3296452c4a5814af295c52b4a5614ab295452a4a5414a7294c5294a5214a329445284a50149f)) else (if page<85 then 0x2a3c5474a8e151b2a345464a8c15172a2c5454a8a15132a245444a88150f2a1c5434a86150b2a145424a8415072a0c5414a8215032a045404a8014ff29fc53f4a7e14fb29f453e4a7c14f729ec53d4a7a14f329e453c4a7814ef29dc53b4a7614eb29d453a4a7414e729cc5394a7214e329c45384a7014df else (if page<86 then 0x2ab8556caad15592ab021046ec95572aac5554aaa15532aa45544aa8154f2a9c5534aa6154b2a945524aa415472a8c5514aa215432a845504aa0153f2a7c54f4a9e153b2a7454e4a9c15372a6c54d4a9a15332a6454c4a98152f2a5c54b4a96152b2a5454a4a9415272a4c5494a9215232a445484a90151f else 0x2b38566cacd15992b30565cacb15952b28564cac915912b20563cac7158d2b18562cac515892b10561cac315852b08560cac115812b0055fcabf157d2af855ecabd15792af055dcabb15752ae855ccab915712ae055bcab7156d2ad855acab515692ad0559cab315652ac8558cab115612ac0557caaf155d))) else (if page<90 then (if page<88 then 0x2bb8576caed15d92bb0575caeb15d52ba8574cae915d12ba0573cae715cd2b98572cae515c92b90571cae315c52b88570cae115c12b8056fcadf15bd2b7856ecadd15b92b7056dcadb15b52b6856ccad915b12b6056bcad715ad2b5856acad515a92b50569cad315a52b48568cad115a12b40567cacf159d else (if page<89 then 0x2c38586cb0d16192c30585cb0b16152c28584cb0916112c20583cb07160d2c18582cb0516092c10581cb0316052c08580cb0116012c0057fcaff15fd2bf857ecafd15f92bf057dcafb15f52be857ccaf915f12be057bcaf715ed2bd857acaf515e92bd0579caf315e52bc8578caf115e12bc0577caef15dd else 0x2cb8596cb2d16592cb0595cb2b16552ca8594cb2916512ca0593cb27164d2c98592cb2516492c90591cb2316452c88590cb2116412c8058fcb1f163d2c7858ecb1d16392c7058dcb1b16352c6858ccb1916312c6058bcb17162d2c5858acb1516292c50589cb1316252c48588cb1116212c40587cb0f161d)) else (if page<92 then (if page<91 then 0x2d385a6cb4d16992d305a5cb4b16952d285a4cb4916912d205a3cb47168d2d185a2cb4516892d105a1cb4316852d085a0cb4116812d0059fcb3f167d2cf859ecb3d16792cf059dcb3b16752ce859ccb3916712ce059bcb37166d2cd859acb3516692cd0599cb3316652cc8598cb3116612cc0597cb2f165d else 0x2db85b6cb6d16d92db05b5cb6b16d52da85b4cb6916d12da05b3cb6716cd2d985b2cb6516c92d905b1cb6316c52d885b0cb6116c12d805afcb5f16bd2d785aecb5d16b92d705adcb5b16b52d685accb5916b12d605abcb5716ad2d585aacb5516a92d505a9cb5316a52d485a8cb5116a12d405a7cb4f169d) else (if page<93 then 0x2e365c68b8c97182e2e5c58b8a97142e265c48b8897102e1e5c38b86970c2e165c28b8497082e0e5c18b8297042e065c08b8097002dfe5bf8b7e96fc2df65be8b7c96f82dee5bd8b7a96f42de65bc8b7896f02dde5bb8b7696ec2dd65ba8b7496e82dce5b98b7289562dc85b8cb7116e12dc05b7cb6f16dd else 0x2eb85d6cbad17592eb05d5cbab17552ea85d4cba917512ea05d3cba7174d2e985d2cba517492e905d1cba317452e885d0cba097402e7e5cf8b9e973c2e765ce8b9c97382e6e5cd8b9a97342e665cc8b9897302e5e5cb8b96972c2e565ca8b9497282e4e5c98b9297242e465c88b9097202e3e5c78b8e971c)))) else (if page<101 then (if page<97 then (if page<95 then 0x2f385e6cbcd17992f305e5cbcb17952f285e4cbc917912f205e3cbc7178d2f185e2cbc517892f105e1cbc317852f085e0cbc117812f005dfcbbf177d2ef85decbbd17792ef05ddcbbb17752ee85dccbb917712ee05dbcbb7176d2ed85dacbb517692ed05d9cbb317652ec85d8cbb117612ec05d7cbaf175d else (if page<96 then 0x2fb85f6cbed17d92fb05f5cbeb17d52fa85f4cbe917d12fa05f3cbe717cd2f985f2cbe517c92f905f1cbe317c52f885f0cbe117c12f805efcbdf17bd2f785eecbdd17b92f705edcbdb17b52f685eccbd917b12f605ebcbd717ad2f585eacbd517a92f505e9cbd317a52f485e8cbd117a12f405e7cbcf179d else 0x3038606cc0d18193030605cc0b18153028604cc0918113020603cc07180d3018602cc0518093010601cc0318053008600cc01180130005ffcbff17fd2ff85fecbfd17f92ff05fdcbfb17f52fe85fccbf917f12fe05fbcbf717ed2fd85facbf517e92fd05f9cbf317e52fc85f8cbf117e12fc05f7cbef17dd)) else (if page<99 then (if page<98 then 0x30b8616cc2d185930b0615cc2b185530a8614cc29185130a0613cc27184d3098612cc2518493090611cc2318453088610cc211841308060fcc1f183d307860ecc1d1839307060dcc1b1835306860ccc191831306060bcc17182d305860acc1518293050609cc1318253048608cc1118213040607cc0f181d else 0x3138626cc4d18993130625cc4b18953128624cc4918913120623cc47188d3118622cc4518893110621cc4318853108620cc411881310061fcc3f187d30f861ecc3d187930f061dcc3b187530e861ccc39187130e061bcc37186d30d861acc35186930d0619cc33186530c8618cc31186130c0617cc2f185d) else (if page<100 then 0x31b8636cc6d18d931b0635cc6b18d531a8634cc6918d131a0633cc6718cd3198632cc6518c93190631cc6318c53188630cc6118c1318062fcc5f18bd317862ecc5d18b9317062dcc5b18b5316862ccc5918b1316062bcc5718ad315862acc5518a93150629cc5318a53148628cc5118a13140627cc4f189d else 0x323a6470c8d991a32326460c8b9916322a6450c89991232226440c87990e321a6430c85990a32126420c839906320a6410c81990232026400c7f98fe31fa63f0c7d98fa31f263e0c7b98f631ea63d0c7998f231e263c0c7718ed31d863acc7518e931d0639cc7318e531c8638cc7118e131c0637cc6f18dd))) else (if page<104 then (if page<102 then 0x32ba6570cad995a32b26560cab995632aa6550ca9995232a26540ca7994e329a6530ca5994a32926520ca39946328a6510ca1994232826500c9f993e327a64f0c9d993a327264e0c9b9936326a64d0c999932326264c0c97992e325a64b0c95992a325264a0c939926324a6490c91992232426480c8f991e else (if page<103 then 0x333a6670ccd999a33326660ccb9996332a6650cc9999233226640cc7998e331a6630cc5998a33126620cc39986330a6610cc1998233026600cbf997e32fa65f0cbd997a32f265e0cbb997632ea65d0cb9997232e265c0cb7996e32da65b0cb5996a32d265a0cb3996632ca6590cb1996232c26580caf995e else 0x33bc6774cee19db33b46764cec19d733ac6754cea19d333a46744ce819cf339c6734ce619cb33946724ce419c7338c6714ce199c233826700cdf99be337a66f0cdd99ba337266e0cdb99b6336a66d0cd999b2336266c0cd799ae335a66b0cd599aa335266a0cd399a6334a6690cd199a233426680ccf999e)) else (if page<106 then (if page<105 then 0x343c6874d0e1a1b34346864d0c1a17342c6854d0a1a1334246844d081a0f341c6834d061a0b34146824d041a07340c6814d021a0334046804d0019ff33fc67f4cfe19fb33f467e4cfc19f733ec67d4cfa19f333e467c4cf819ef33dc67b4cf619eb33d467a4cf419e733cc6794cf219e333c46784cf019df else 0x34bc6974d2e1a5b34b46964d2c1a5734ac6954d2a1a5334a46944d281a4f349c6934d261a4b34946924d241a47348c6914d221a4334846904d201a3f347c68f4d1e1a3b347468e4d1c1a37346c68d4d1a1a33346468c4d181a2f345c68b4d161a2b345468a4d141a27344c6894d121a2334446884d101a1f) else (if page<107 then 0x353c6a74d4e1a9b35346a64d4c1a97352c6a54d4a1a9335246a44d481a8f351c6a34d461a8b35146a24d441a87350c6a14d421a8335046a04d401a7f34fc69f4d3e1a7b34f469e4d3c1a7734ec69d4d3a1a7334e469c4d381a6f34dc69b4d361a6b34d469a4d341a6734cc6994d321a6334c46984d301a5f else 0x6af4d5e1abb35746ae4d5c1ab7356c6ad4d5a1ab335646ac4d581aaf355c6ab4d561aab35546aa4d541aa7354c6a94d521aa335446a84d501a9f))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5696 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5760 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5824 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5888 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5952 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6016 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6080 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6144 : ∀ i : Fin 64, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6208 : ∀ i : Fin 64, wantedMask (6208+i.val)=outRhs (6208+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6272 : ∀ i : Fin 64, wantedMask (6272+i.val)=outRhs (6272+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6336 : ∀ i : Fin 64, wantedMask (6336+i.val)=outRhs (6336+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6400 : ∀ i : Fin 64, wantedMask (6400+i.val)=outRhs (6400+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6464 : ∀ i : Fin 64, wantedMask (6464+i.val)=outRhs (6464+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6528 : ∀ i : Fin 64, wantedMask (6528+i.val)=outRhs (6528+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6592 : ∀ i : Fin 64, wantedMask (6592+i.val)=outRhs (6592+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6656 : ∀ i : Fin 64, wantedMask (6656+i.val)=outRhs (6656+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6720 : ∀ i : Fin 64, wantedMask (6720+i.val)=outRhs (6720+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6784 : ∀ i : Fin 64, wantedMask (6784+i.val)=outRhs (6784+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6848 : ∀ i : Fin 31, wantedMask (6848+i.val)=outRhs (6848+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.u25Bank65352]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<6879) : wantedMask i=outRhs i := by
  by_cases hh54 : i<3456
  · by_cases hh27 : i<1728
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
      · by_cases hh20 : i<1280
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
        · by_cases hh23 : i<1472
          · by_cases hh21 : i<1344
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
              · have h := outPg1664 ⟨i-1664,by omega⟩
                rw [show 1664+(i-1664)=i by omega] at h
                exact h
    · by_cases hh40 : i<2560
      · by_cases hh33 : i<2112
        · by_cases hh30 : i<1920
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
        · by_cases hh36 : i<2304
          · by_cases hh34 : i<2176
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
      · by_cases hh47 : i<3008
        · by_cases hh43 : i<2752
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
              · have h := outPg2944 ⟨i-2944,by omega⟩
                rw [show 2944+(i-2944)=i by omega] at h
                exact h
        · by_cases hh50 : i<3200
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
  · by_cases hh81 : i<5184
    · by_cases hh67 : i<4288
      · by_cases hh60 : i<3840
        · by_cases hh57 : i<3648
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
        · by_cases hh63 : i<4032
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
              · have h := outPg4224 ⟨i-4224,by omega⟩
                rw [show 4224+(i-4224)=i by omega] at h
                exact h
      · by_cases hh74 : i<4736
        · by_cases hh70 : i<4480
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
              · have h := outPg4672 ⟨i-4672,by omega⟩
                rw [show 4672+(i-4672)=i by omega] at h
                exact h
        · by_cases hh77 : i<4928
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
          · by_cases hh79 : i<5056
            · by_cases hh78 : i<4992
              · have h := outPg4928 ⟨i-4928,by omega⟩
                rw [show 4928+(i-4928)=i by omega] at h
                exact h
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
    · by_cases hh94 : i<6016
      · by_cases hh87 : i<5568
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
          · by_cases hh92 : i<5888
            · by_cases hh91 : i<5824
              · have h := outPg5760 ⟨i-5760,by omega⟩
                rw [show 5760+(i-5760)=i by omega] at h
                exact h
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
      · by_cases hh101 : i<6464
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
        · by_cases hh104 : i<6656
          · by_cases hh102 : i<6528
            · have h := outPg6464 ⟨i-6464,by omega⟩
              rw [show 6464+(i-6464)=i by omega] at h
              exact h
            · by_cases hh103 : i<6592
              · have h := outPg6528 ⟨i-6528,by omega⟩
                rw [show 6528+(i-6528)=i by omega] at h
                exact h
              · have h := outPg6592 ⟨i-6592,by omega⟩
                rw [show 6592+(i-6592)=i by omega] at h
                exact h
          · by_cases hh106 : i<6784
            · by_cases hh105 : i<6720
              · have h := outPg6656 ⟨i-6656,by omega⟩
                rw [show 6656+(i-6656)=i by omega] at h
                exact h
              · have h := outPg6720 ⟨i-6720,by omega⟩
                rw [show 6720+(i-6720)=i by omega] at h
                exact h
            · by_cases hh107 : i<6848
              · have h := outPg6784 ⟨i-6784,by omega⟩
                rw [show 6784+(i-6784)=i by omega] at h
                exact h
              · have h := outPg6848 ⟨i-6848,by omega⟩
                rw [show 6848+(i-6848)=i by omega] at h
                exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<6846, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank64810) j)) : ∀ i<6879, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  exact U25CarryPilot.exactCore
