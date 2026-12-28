import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
    let pair : Nat × Nat := if page<91 then (if page<45 then (if page<22 then (if page<11 then (if page<5 then (if page<2 then (if page<1 then (0x1404081d070503019d0c40030d03150702028d432eac02eb064238080f111f0b0335aa1110210e100603019c31e128561107020f08210a0401c0201807040302b301c0201906050336e31c03112702021108022f32ff55018b100807320f090203c4041c19040303c8041c09100c06022f8501eb04400c307f090107201f0c0303c0082418040303c00829130403019d5b2eab02bb552b4020080501c3041910040401f630e601c0160a09070f0803019d5b30e6018040160a10010e0a0336f21c25030503c520020518031d070c05031b02a201d920010f040b0803048632a9640a0c0614070436ef100f0520030d070436fb182403090309070201b5030903211808080804080b025b33a10401a4040c030306090203ad04030c3d050303b1010703ad04031138050336ee04350305040321140321060336f22d0803041d060337820c2518040301b55b34ed1112130b0d080303b00451030402bd33d2205b39050401d50a0c1a04042d33cf0180220d2506053793010603d5010603d1010603cd010603c9010603c5010603c020020501d729120e051006040a100f050c010e050b050804030d010205020034e801012eef02cb261909081f018d08010183010131ba1f200908703c070103a938040321050130a303b357201d050133d001801a03010c0401d70a07070c0415090108019f1009172107080d09012eef02ea40019104022eef03aa08018904021001d11b010209040c080101c0201c0309050137a401020402040300,554) else (0x1c01030c01032f8502b301e11e08040807012d32cf0180700c06013d080236e6052b1421050203db2fb103a310542018070201bb061a2404033381500190030533ad01cf111c03110602110e050c140b0d070230a40482020601b433fb01b629120e150808021b02bb1601b119100f070330fa01b60c3607090106080903039b3a080715030507080106010133d973450107071f0702049d329c0204081f10200a0710160c02019d5b30e601801f280f0a1001150b0202a101a9480107100313080233db01d71c050730060333fb01b6014107100f07021c0f140d07080705080133c618474004023c0102039d300c03240502328c08670303202002021c010234e8251c03140502300103101002020c010233d42001970303380103180103080802020404020132a77c0460070950070232d357204039050532d377402910010e070331b8297e180406018732ff020832a701e0020701a70a0e0208050435bb01072d33d901e010010707070301e007090b040401bd01d71a030501d709110a0441060201d7190b04033e060204872f8503b3231d143c070236d7032404282506023484671040392f060304872f8603b240280504049d2ebc03ee100f21071907210a0201c0300f031e0502318a018040200404318a0180411f040433d44017091805032d02a530e62f1008396008042eea1b02bb166a40201018090203b1030809270503378a0425071503050700,527)) else (if page<3 then (0x2d02a5318601830434200704018732ff38019f09110e0821090331861f1c0401a11c0603019d5b30e672020c2f1808071a0b0302e9019d32d40c10200a1708032f8502bb01c106190504019c2f8503a340180f111008036001900f091820010f080302bb01af14030602bb01c0031d04054601dd1801c016020807090f0a02318a0180610304318a7b085e18050320401f09080f11110803019f1031030501af1120011005032d338b1f20080199060501c0011f030501c1061910010e0602019f1c44030334e820020401c11a0204019f300c24040334e825020432ff506b20051f060303c51b0c030333ad01c31821040401c0201c03040301e11c0203033a03d61a02010c060201fc030309040201c11628030332c202e901bd022605032eef02b33d0183201f0603028f2d33c60c0401a10604378a09200b0403019f2138030433b101b7071921050401c020020501c11f1807040301e118060303338d03d8380319010408080231881f1c044557290708022d329801c101f00b04350703063004080304150703378a010603c0010603bc042510040331863b040801991c0c070301c13b0309030c060101c020100f04030c25110709030c0309090101e02f32a5570801910843080201e01008073c05023801022020020218010230010310100202329601c03f10040336a04338040117070c080208010231c604172107018806033c0408050400,522) else (if page<4 then (0x2a5328804082f2029070231865b2011353b060331884f350704311b210809020d0308173f1c020103130a0101b55b01f72f8502eb0181460703019d31a901eb030307071002120a012eef02b35d234f0809220802318a01800858180a0602328a5d030117010207080201c00f020501c30c111f040301c02f1003110501328804018303024001023001022f85028b01ff0a07100b07020801020410020133a01c046421034107025b31be0395130902010839090201b434bd0265020c360301230a0236da0107038c182904061e0602019c0b0c2a0401090218090231bc03ea340d040f060301b63086039f4b231e040609150a0235a6172a04060e10070231b47e020c551b0c070201b901e0080f0508030930080f0b010201f72f8502b320600187070231936818405705022d2f33f1026319060433fe17020501a70a020733d70180080707020f070334b30198010e040301e0100b04040333ac10107504052d32cf01807012050433d1700c0604040180700f030138060232d10180700c0606060301d709100f0533060231863b0410018c050334e24f01190f083007022f8502b3018040202706023192743b1819050303db31ff0c0401ac111f070236e605300f040336eb2b11031c05023801045a33de205137050434a601b730030401c027020431e121380718081807035b019d329b7c040401f83291473f11050301b5019d32df38030e060308130908040332c701af49030434ab018642030401c03008030401c1300707040336f22d0b04180c050700,566) else (0x36eb3c0204038c0c350c031006025a32fb20401f1a0f200c090234d432091407050236da250335040303ad0403082d0503601f0908030c21070301c708111c03050201bb061a0304601f06031722060301bb061f1d0218060133d160100309062f070236de241a03140916070101c0201c03031506012eef02b33720201117213f090201e0130c032d050232fd28580f2005032008781f040301b7180828040232c63740492805032e2d33af01be061427070232c46e0c06402e21070201f92f8503ea0921050301c10e1203032f8502d80192200a1e06022d35b009071808111708022d33fb01b7030533fb420273040533f9300186013018060330a302f043082810200f080301c00120030410570a4f270a0e07032d35ae45030401c038020401b72819030435b2350408040436a05f210707050301c039020401f1070106040301b22317030401c126140410050236ef11070729050301b501cb318a3e126e1921080301b55b01f72f8502eb018821070401b70a2003040187339d021c124e041b070a190b0401b718020533b101be11030501c00f12030431a27a060838200117080302ff30f931019738050401c02f020401c12e020432f003f63018040432f004b7020504a80f0709040301e32d01f72f850494120507080201c00116220403019901020b37041806080204872f8503ea0c38050336f60c14240403028e34e80722180304070237820c2c0202140601319e5b20090730064313050a00,544)))) else (if page<8 then (if page<6 then (0x31b8018002052eef02b33d4304052eef02b35d2337092f0702019d2f8602d3370709212027090331b8018037030401b52eef03da101805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09032f8502a20191430c050334e8070a072005021f01402830050304872ee903f6102005032f8502b301804017050301b72808180402029059019d31e170030c21070f110b0230a302a34d4b28300603019d2f8602a30198280d23070334970807110f050201c11e020401ef010701bd2001b61a080712070301b5019d32b926013007030e090230a402f1017930050301da071f0304030702021b050401d6030710080719070332c7600187030432fd28580827050433df01f8020501c01f020501885b34ed0208070811080330fc019008292f050403860d0102190607110804048631d97b0507370208080302e9019d32e0091b0c07020107070b0231a93001873a04042d33f901df1208062407012d33f901df120e050301c01f19030430fc0190085808070321080101c0011f1807126207024001022d33d901f0080724060220010232a96e0c0904020801020420020136da28020636fa081904060e1f07012d01f931866f1c042c251c0902019d5b30e672020c2f1808071a0b02318a018008391f1806024330df7a064021060331850185241802021c0401170a0231e628100b04190603019d5b30e672020c2f180f0a0a0302eb33ec03300c0a07100802318a018040200f0503328a260e0c171107091b090133a31812025a1102053b1a0a0132ff506b041c050336e313090314050301bb140c24040236eb3c031018050600,594) else (if page<7 then (0x1b55b33e7600102250b04440a011b02834902018c09100f080301e0100807040301d709100b040341070101e133844043210502101002021801030c0c04090403080802021c01030c0103040440030136e3080403040333d9770d060121060203a4180403113f060133d23037030335c103023b11201720080234a2200840381f060231865b20083d1b0602318a0180083817050232b206083809020c070201f92f8502b301804f050333d4371803032f8502b30180400f083c0701432d32900a1e372107021818171e1b3b06012ebb02a728018008100f3005370a01019d31a90180401f05042f853f02fc2f18080735080130a102b31818271107114009032eef02b33d4308382033080131b87a060859050201f92f8503b337040303db31d45b09082f2a070233ce06084f040333ce010631b87a0640170a060231b86f0b0e1f3109070235aa110c04031d013208012e32d650121e37200b310901038c0c090329050436f2010603a410020510038c1c09031904062d09012e019d31a93030081878080230b71b02ff4c0601080938090201f730cf0180103137060230a402cd01840108091820080235a3010607040635a307020501091b1d08022f853f02fc03053192740c2f1805032d33a4028408384f010207180a04030c0c150705032d33b12801c80f190b0419090231f3010501cb31a93030206711070231f32070030335a307070109130815082b0a0101805b150c030917070236e6240c14040236da301d0328050101b5019d2f8603b3271632070231b8018008382f24050700,577) else (0x2d75028060105040612100a01338c048a020f07050407050e0a011001d0100e010504060a0901019d020849040301c020100f0402019f213e030301c0201e030301c030020401e0100e010905012c040802051d04070101b1020e020d053c070201e102060205051c070230b630024e304f0504081002120c030201de020e020d050402060a0031c204052801c305012d30fc02b3423e019306012d2ed902da30070909100817740b0133d903284c0d670601018701e132f6106c0c0b070202ba33d153080902610701048931e10205318958042d0403048931a6600c2f050231865b20081c0503318601800c131c050235a9083851040335d5404504080f5c070131b80180081721050232f326020c67050332d47010370953060102b343020402db1b3d4104022602b31842040402f63d3809520501338e08085428050236da180409035006012e2d30fc02db5805045b30fc02db16423e060332df02db1642281606032e2d30fc03b3040531d7010830fc02eb0642040531d702eb06043e3806064f090136da15020436de08020536e303090318050236e6090310040336da0421030436e3130903084806015a2e2d3284141101f807031e17780c022d34aa0401830128060236da0105038c0c020435a60b010c040336da1104031c050235a9083860040331924f1015033818070202e833f21c0711050201b52d33d004019405042d31d101f807113057070401e12d34cc1c090f060236da1c09030436e31804030c050201d7091001080644050800,562))) else (if page<9 then (0x33fe01075b33b601a01704062c5b32ff01e00e0208073f090234b37e3a0107071f0702028f2eef03b340041d1716080231a2183f0a072a2e170a1e0a033001a70907180821070401c0211707040301c01722030401c0201801060f0208080002a301c11e19072206013e01030e0103060220030101c0032c03041001e107070907120701300102100102180802021e0103060210030101c02018030401e10e0907050d06013801020801023e01031e01030e020803010401011e0102300103101002020e02020133fe1903050741060231a93001801030080721080231d802d10188011c0c301108022d338b1f20080199100f09090201892d01b3019d32d2171f0f0306081f0201070f0002de062310050a060202e30f0e100b05035b32fb01c0100807120e1308070b0202d219200704130603334001be11290705190b09041009020423050602eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301f008060141050101b7390203082058680808060107120f0b0201c0300807040230030606040201c038060121050101c02502180819060101c0201807040201b7291b04040201c0201e030301c038060111060600,465) else (if page<10 then (0x328a183f0a071102150801019d5a30df58683f060230e11b02d11a064219020b011106020f0e0332d301a70a0e0a0730070204872f8503cb3f1117060201895b30fc02cd041a60031c090f290c0333d0180801a1040401f72eac02b301c02018060332f004aa0d070907060201c017240411050101b22c040e050e060201c0201807040301e0180304030e060132f003f33803075a03a42d04080705100802318a01804020180c06022ed802b2018038280504318a01804020190503318a0180570a180b060231b8414010462806032d33af01bb250405339e4906018022050501c020020501c11f18030432c402eb7c3f1110060402bf01c3290c07090604018a45181e051306055a03dd07050407060301b70a38030402b301c020190404517f050c1106060301b90739030501c01920040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c060130a102bb01c00f210503019d5a2eac02bb01c0160605019d31c101af12150a10070336d70f091f1a0f0f070201c0011f030532dc01c0160a10010e070201af141d10030c0602019d5a30e7754b160a10050a0a0201895b30fc02cd1e064218031c073a0708090f0101c020100f0306060101ac29040803041d070230e6018040201014060202eb33ef0c21160a0903130903019f280821040401c020020501c11f100f040330e601c02011040435ad1c7f0908012f010e090301c02011040a05060201c0201f030401c030020501e0100f030204060101e0100f0603050101b532f10c284c1b0750080233fe100711040330a403ad020c1f17020f0803348707070a073f02080800,606) else (0x1e010020501e30d0807033e060133fe19020501e010020501e10f0807040301e0100906040301e00118020405060201e0100f030401e018020501f0080703023c060132d32603486705023488018037071939060101f92f8503b33729050231b80180370c1d30060135a30e0119040536d70f0a0f080719280801348701bf02080720060201e1170106051b060201b5019d31e17e38030e070230fe03d249030301a40c28030430df039b2908110503019d31a9724e2e0a06032d31d6020730a402a301c030040402a301c0012f08050301c031070721050101c31c110f040301c038020401c0300807031e060132934030080c0502019d172eef01cf5401981003150d320b0333ae2901882718050331bc03f02e11040435ad7e12070920060f080301c001300e0403634f29070509060301a70e231104044e2b0190030501c030020501c1010633c6404510052f0605019f0e2c030534a83501aa030603018027030608018720110405180703020c0807070301b93709030401e70a080605050201c0300f030401f0080703021c060133a7670731040302e833a7600707052c0819090130a102bb01801f10410602318a0180370c142106022eea1b02bb166a1f41070330a102bb01804020050330a402d2183822064808100902019d31911871373f0a0707090a0235ab021c29371807060b15040e0c04192603020c050502eb33b5373f0a050632db01913f03070506019d31911871373f07030707050418080e00,548))))) else (if page<16 then (if page<13 then (if page<12 then (0x1b6338d18682905042d33f901df0305339f3801a7030535b129020533d7018027030501c01f020536ef1008071207071f08013192740c1f10311016080133fe100711040333fe170a0730050201e0130507052b060230a403e3380710050201b7181217040301c0012e030432f004b7020536ef380709040301c03305070402028e34e8020635af019b09030536fb041724040f06012f8602b27709404406024330df7a064f1101170c090201c12e0907040332d4620e7018050501e0010e090106050a080133fe3a020401c0270a030401b70930010e18060201f00807030213060202eb33b5373f0a0e05040f090201b70c1e1e0807060131b87a06612602050a08000180010103ad020408474006012d31f11302b4110f121806080a5e0c03400103041c0240203e06032d32db01df1108074101150e3b021e0d0101cb2fa1018801b63a0107019708025f01031030020220200202380810030140020e030138010230100202100808030101c0201008070501400206030120100f0184040501328c01051008470303180a3d3f0402201f0202300103100f0202380103180103080701090400442eac038b18370960070161480c0305073507420f0f0b022d33d901d9020510060433bf01f9020601b430e301c101e00e02080741080a00,480) else (0x3a5010603a00106039d300c030918060130e60180400719100602542b030608030904140901348401bb0b152411060133fd60130903320f070101c0201c03030e060133fa0920030533fa1a0807051b150702048931e1045c4105032d30db1f1c04019c21070331b47e02611b0c06025b651b1014050335ea01072d358d5b045c0505019f1c41030401c13b020401c01b21030433ad01bb25030501c020020501cf1c02181c03060301e11b0102040302fb5e020702ae01aa1c0218021a0201090a0201fc03030608050101f72f8503b331300707090f090230df03d10408071506033a03d4021a0201090305090101c020100f03020c070036c6010134e3010133b0010132bd010130010122010101801d020110010101fc03040e040101e01e01090b0501040101020b020032dc50301f280502038320181f160a080702019f2f8503b32721073f070131f3120e780402019501f0010d010918160a090231f320710726050103df010403da010403d7010403d2010403cf010403cb01040c02720c04030403050222050133a767070a27050234a601b7280818050201c11e020f0f050201b728080a0e0502039b37090804020187339f3801a70811060336ef1008071108060333a7019107071f0a0600,466)) else (if page<14 then (0x39e01060397300e010918060131b201803d0a19071712080101c502191e040335ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a18060b060101c020020501c31d1e030432ce01c01d150c010908080130b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b06012d2fa502bb24110c0c732409014001021001020420020102a432a3020208180201318a6120105e0913070140010320010304020e030131c6011a031f0612760802043c02022020020230010310100202300103100c04030101c020100c030501400103019d3382152904032002020d0400018060100c03033e07012d32cf7e026b06170702027e6010020d0603018060100c03050302bd60120a02010907022d32cf0180700c060603018060100f04040180601c0305018070020601e0100c030306380701048631d908420234060c2513220b0136e60c2414210501048632a93702200e07121c090101b401b5019d32df01022e07131b0a0103d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a070234b875018b030536da0106038f0c41030436da113c030403982b11030436eb300c0309180c0700,461) else (if page<15 then (0x1c0350a09040201c03f03020418060134e7030840301f11070131e1010431c320200185040231ad0c74030231f920018303032eef03aa087b040303bb0a68030301c0201f03020c060131e110019903022eef02ea4003032eef038a200189040231b10878030202a52dfe03a203043180202071040231db40026f04022eef03aa1b030330a302f32f090c0e6e070201c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010104a0500201602002021e02400301018001032001031001030208020201f00f043804014001021001020220020108180201201010030140010320010302040c0301329c0608413709060104040803012f8502cc0231330201860702451731e202087d290702202002022d31fd019f411e0109670803201e020230010332ac01c03f0a07110603100e020f04000180600d060c023f070133a16a060e060502018060100e01053c0701018060100e0109060202b770040a0103060702018060100f04040180700e01050438070103940a2907070121070136e60a290f061b060136d80e30030f050336e9010603a6010603a3300e0109180e0700,431) else (0x20020e030132d05c643e0d050101c00f3003061b060230df03d10408070c060236eb3c03090705022004020202e933c618103f0a0605379c041701020c06012f8702d911241408271e1a1908050a0d01049d1731b23010090b021b1f061a09010f08060912012f8603a9043c1236060201d110061830050201e00718032d050202eb308503bf6704032eef02b33d0183172806022f8502bb019f241d17060233af010331d9027b030340010320080202019d5a2eac02bb019f21161a070902120e0a180608060101bd12111f0905060101bb14111f09031107002f851a0380030330a302da40080199050131ef400191030132af010331d94002032eef038a2008040231d3250b151b040189070131e601025b31b902022dfe03ad020c0180050131ad407903012f8501bb01af141d280602318a1c03110c03090418780a012f8502cb300f182206022f8502d90a18071917070330a302cb0e0130181012080230c001c00f280d0506022eea1b01bb01961931280177090131b20117020f082807032eef03aa081376050131b3171928130d6907012eac02f06a03022eac03ad022b040202ea202011040303ad020c1f6105012eef02ea404604022eef03aa083e4b050101e01f020501f00f03020438060131f008170a070722271f310a012eef03aa085e2b05011b0f0869062a060104872f8603a96a27050132ae01801f081948060332ae01802808103f090820090101c0300f03021c0601019e2f85038a100189050202be32f3180741710602180a5e030233bd09681818100600,573)))) else (if page<19 then (if page<17 then (0x33ae06126e040333fb0104019d32e0020432ca010432914f02047032d6020532a93737030334ab0104019d3390020432fa010432a967070920050132c51b02cd02020189060531bd1b02cd047a0e010908300a0235ad01850809191f060201f0030c091b1d060235a30e010325050301f00f05051e1906024330b70180403f0a071f080140010310021e030140010310041c03012f8502b36120105e060233fe102018040234e90103400103100103019d339702043381010432910186020408783e090805020206020201c0300b0303040418030136d830020636f018110e01091507012f8503ea02032eef02f07a030332a2374003022f850104432eac048a030330b801c00197030320200202200103101010030101b5328d0180184b1c03043a090201895b30e11b02ca071a1f421e090b0332bd61020c09085a061f0504380c0232bb7010124e1f09013709022d01f72f8501eb01e01f09092f090233e9601f03112d060202ff2d2eac02cf0c10601f07201a0b0230a1028b01c03f070218070202e932ee3f03020401071713063f0a170e026e2f8502bb6858050402a132200717014f20080302a5328604480f09081008026001900f091f1a0f070233fe21020536ef180f18040302e9019d32e0091816110703309f01a90f300a0e090f080132dc01af180f0a11060240020e110400,499) else (if page<18 then (0x39901060395010603903804060e050234b10e73040725090b09090202e9019d2eea03f33307020f0203100b0132ac245c5f081a070107100a020c3303020406020c040c0a0135f7601f060317051f080201bb061f011b050336fc1d020633a40287018c1c0216030912030a0201bb061f1d040333af01fc020a14247e03080501c020011b010209070136e339031404030395380402120907070101c0201c0303060601028e34cc1c07162b0602328f201030061d02051e090231a7697720100502402817050518060301c0200117010605070101be1d021c010207070201c02018070302140700018001012ed41c038a5060050103db328f045c50050104892fd901c91f0c05070f1a19270b0202eb2fda1b02cd0202523709084f0b011b02d1018903031b03d1092004021b02cc02019c04031b02d10199030333ab226d0303020467030330ff01f00f09384f06031b03cc021c040310104003012f8501eb01e01f090306070220010310023e03012001031004020202023c03015b01f730f001806001022508032c5b32ff01d7090e020f08021b03d12903032001031008020202060202040438030132ef0408301070060232c51b02ce7c10201030080131f06f1009170a060202bf019c2fd2020282040203317f0901260d0133c401032e3380061277050233cd010333ae4f02033398010418370203019d32b3022b4005023398670203301020110400,525) else (0x380103180103020602030101cf111e0117050036e1010603a2010603970106038f180601113006014331c7018040380606070201804d022f0404018040380601051c07014201b60711012906010e130a010180403807040301c03b03011105020180403e0305018078020601c0380601050c10070136f02907050207050e080101a320020501c1021d1e040336fc010701be1d030912050301bd12110f0f0109070101c0201e010504060134e807221807031607000180010130a901c02e02080722070231d21603071007080a0802041c02720401600101080102044002012801012401011e0101100101380802013288018302023c0102040415030001872d0187019e2d5b2fce01af490722730c01028e33d1019c020214060236da1c020534e04d01881309050436e3010603a40106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c0424070136ee042a030123060136e4010534d4010503a101050396370414040236e3390301130502039535030404040395380202021206020390281409040436e3010603a00106039c3804060e10140700,422))) else (if page<20 then (0x5b5930a302b3423e3e42080102d81318303f41060101e0180703023c0601019d31a9681810301f31080101e0051a030301e01807030301f8050211040201e01f020512060103020c30070133812858030233cd10020332a008110751050202d32f8502d91a2f091947080232a738312804012eef03b3020302f0435d230401019d2f86028b01a808103f0703018f08110711251a09200901019d2f8603a3030430a3038a1907700502019d329118106705022eac03a31027040303a310081f40050233c637102010050233c511081f310f060233d6084f07091906012f85028b43250b370e083f030608180d0131c940190769050230a303a317086110060130fa01a20204183f0a0710080a0131e120018503023288010431db047c03020390237a02040501329f035d200402329f010631dc037a020103180700019d5a30f83e0227018107010180010103f0600201080102024002011030020104a82802012d32867501c03106080e1407071130210e014331d9066104024040020238082003010180041c030104c0010201c038070190040202b30836060309107708020180010340010308100202040c1003012f85028b01c03f09081009080120180803014001032001030204040301201e02023808020201c03e01050c01870602170900,481) else (if page<21 then (0x30a402db01c0030335bc03072a040330fe03d241080710060132ef01032eef03905a400402083802022f85048a02032eef03bb4f0303202008030130a102bb01801f1041060230fe01eb01e00304055b30fc01eb01806001021c110903018060031c0c0530070201c10e08210402338c03f301160a17060202be2e32cb437a160602019d5a2eac028b01c03f110703019d3191018022021c3f09080903107040071812071008022f8602a3101c018b1d2b09070901028b01ff03020c110602028b01ff050c01100602081801c00303400103200206030108781f230505010180403f111305024001032004020201bb061a22040301c021020435bf200a18020406010180601f060b3502070131b2018040271d011907002f850104432eac038a03032eef02ea202001890501328a01022d31df02022eef01042eac02f043030231d702f5023c04022eef01042eac039023030230a3018b01c03f0908100808022eef01052eac03ad0204018005012ed702f4407f04013394170a0e1805022eef038a2010040230a3038a1019040330a3039a08110705022f8501b301c0170922057908012f8501b301c01739700601308a01c02018031606022f8501ba01b91739016f070133d6126e030101b52eef02f2106905022eef6b01e001021c0908300838480c0102ea20204604022eef03b30203039023020303ad02043d0402038a1019073643180700,520) else (0x31bc207d030301c0201c0303200c020e02011b070004b1010134d4350321040136dd010503920105038f0105038b3c030918050131b2018d0208291d0a1706090101bd0a160a18051a070033ac01a70201018001010232cf01f807110e41070134af13018703022f33f10273040332f94d450303180802020233cf019e030334d8010432d4516e030335bf010434e8010433cf0197020433a567070140050108023e030101f80711030301ff030e13040220010308043c03015b30fc02f1423e01053b0801348101042f33d4019a03030810020230a102d843201f190f0702020e020234c2018007030d0502040c30030132d301d8020232f7010430a502d267030332f7472050040233ef0708090720060234c2087803030851271f040232f70187161a2805012ef003a33737210501329118020333ae0612030333b80e6f0302400102082002013488181030602a060231b2018d0208291d060330cf02ab1c150a1f070a260c140a0c0202be32ce2e10511f32070301f631b2018d020826230708022f85029501804f2604060702021e020102bd2f6f2f8502ca081801b108022f85028b01c0013e1117070133ef071f31040202e902a531b108282e1107021010190300,453)))))) else (if page<33 then (if page<27 then (if page<24 then (if page<23 then (0x2f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080230a3039f1b027105022ef002ca2047080a690702019d172ffa01c03f0908106022021c0c0003af0102202002023c01031c0402023e01031e0103020201800301018a0a0401b20a041c10050a09016c0d0120010201fe0109081305020401020240020134ec043e03015b34ea04033b05010180601f0603083507011030020101ff041e1a26050101fc0309191f21060140010201fe01090833050201fe01020718050301fe01111023050201fc03091821050240200202042002010180401b08040201fe0111072c041c0701081802010180403f06030815070131df403a202006060103f031bf3c18286006020180601f030501806f10060338060233e960220e0403018732bb0180146b09020204300a0230fa01802503183f061b08020180403f060318060201807f060308100507014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02020233e961021c113001040801403e02020180601f030608330702600103201e02023c01031c0402027c01031c0202030102b001c0201e04024331dc020431df407d02011b0600,443) else (0x1b01cd01ff0c271d060240010302100202080810030134ab02130d04010180403f090b040a070120200203010180601f090906290702019d319101804048050401c03f06030810011f080032b2010232870102173285018003012fa802cd2004170a780701338201be054a7305012f861902b1490710040b080330b201c31d28050a06022fb3018d01cf020f130c09080330c001cf111f05040169080101e01f020501fe0105040830060133ac067d1f040102eb1b021c041f030914090101fe0105040810060134b1100f0301039023084f20031e07000180010135af7c0606084f060134e801031c0440030103f0010204023e0301200103040838030120010304100202080830030102e9019e328f180809370703038c0b060605202407014001020420020133cd7c010b08301f07011010020101cf102003150c06012020040301018061021c03063803080104ac0102338f6030072a0502038d0242030436d8023f03041806022002021d0400328601022d31db018003012ef102d92018077d0601308601e022010d050231a24206081006060870090101e01c03030e050201e01f020501fc0303060830060101f731b7018024040130a403a9085f0915060103980105038d3c0311040231b60401830e101c0600,471)) else (if page<25 then (0x35aa01072d34e93f081801a0060435aa1010217f050430a1028b01c003052ed7028b655b040535af010735901d3c400405019d2f86028b0180053b3f070435af3c4f30040402a532860408400f09070334b8757c3f0405018a34a5040187040635b03b450a30050535af0107359815019b030634a5047720040601c31c20030605030180403f05040401807f020601c03f020602a601cf300302040603028a6060450308060231d902c90801c20403019d319101804049050335ad010634eb420201bb04042d34e93f08380180060432fb02b0070205170e1105760a0402ed30c0020282040203313f400a042f85028b01c03f040401c1023c030433c9020c5738200a070335aa08380180040534a3060878370505070301c03f0604040332e15201ff050c313942040107100c0101804304381205020180403f0504090f0701019d319101804044040c0c080130cd0199100f300a0e090801308501f601f1182711070504200a000180010135d81e384704031e0240030102043c0301200103020838030120010302100202080830030101ff050c0d202206013e0220030134e8437e0a080d23070201fe01090522111f070135f7661f1a0605020204020235b2024037031c23031c09014001030208020201ff021606260418070136da221d030913060132ee10317f050c060235ad019d020635ab0201801b20050408111f0a00,514) else (if page<26 then (0x2e9019d329118101860070132e002da1017694006012d32bb6f2008491f070302860180600f10063b07015b5c30fd1a02b0020c121f053c07110d02391001018732bb6f110f084907035a2d32bb01800f0838112809022d01cb2f8501eb0192024c1f09090231ad01f0030c090830301f03060b025f30700504030180601f0302043807010180601f03020c060232e102c921600718060b080203d92f8502b21b027c1f0908030180601f03050180631c030605030180601f05040401807f0302040806020180601f0505050335ad021c7f0901070702018732bb0180124e011e0704060a020180601f03090530070135901b021c7f0908012f09010180601f03060b06020180601f060c05032f8501eb01e01f090906035b32e7018060280801022d09012f8501eb1601ca1f090d2b080101b543319742021c300708020180601f0a08062907010180400b34031e0601019d319101801828441c070135f760031c06031a070335f760031c060b12070301b55b33e7600324100b031b0a01318a6f200305318a018708022f200602318a018008391f0502432fe001dd4f0a271a150a073f050c030180403f0302040602019d31910180404503060230a1028b0198283f070218080134eb3f080801b0050334881b023c7f0503018041023c04031e018060010618060b0f0a0a02018040013e050517070135f7601f06031a030912090135f7630c10061d030a11090132e102c908018841050202e933c610121e050332c41d038d3d071138070230a102bb01802f18050330e60180430419050235af3c473804032d31bc03a7470805042d34e347030530060301ef3801c00711101711080230ff02ce1c01a20403019d31910180404205030180403f030e05020180470830050c0602028a3f0201c40b050201f72eac028b018040480810200900,674) else (0x2eef0390233704022f850104712dfe03bb03032eef02f04b03032eef03900204052b02032eef03b3020428082f030203b10104102802022f8602ca204712050331f0054a0a040340031518030706032ef002ea371008090126080203c4010325400201020e0202040c0202080830030131d702f21e7a04022f8503b302032eef01052eac02f04303032eef039023030332b206020332860104329c01052eac03ad0204570502712dfe03bb0303712fb101cf110127060332b20e020332860104329c020c03032eef03b302040204084f04022f8602ca20291e080a070332b80908460402404002022f850104432eac03ea030330a3039a084804033288043703032eef03bb020432880c0204328c010561082f03031731a24018111126070320202003010701090e02170181070202b1261909080503019d309101c0460307700702019d31d1180e2a072101471f0a010180021e0301018001034004020202021c0301018a01020180010340100202020e0202040c02020808100301133810700402338408470908471907210900,398)))) else (if page<30 then (if page<28 then (0x3d1a95043c040201ff050d0f2f050230100202300e0202380802023801030801f702051a082707030806020301030c21200127060036e1050a180623060136e1010603a20106038f08060121200601018043350601110601373e02493e0504018040380601050c070132c401804027110a060132c601903030040401c0032d08070326070001800101500101044002011801011401010e010108040321019b05022d34a107111020018f07023c01023808020204042503002d3298029c2020390c240802028e31d901f00f21203c0c02220a0236da0c09030434e04d0190030536e3010603a40106039d01060395080403210502039d0403101120060136d703110403101918080136fe041904060e060130e0038d020c091b130a0c090101b70a260a0e050231c2027701051c1d11080301af12020501b70a300707050234c90f053408010605080102e9019d2eea048e041407020f02030b0101c0300807030224070001c03f0307040302ca430607018f05010180010101cf102003072670070132b801037131b102032eef02f04303032eef039023086f050102f310020d020708070201f93f0a1701020705036d0a01270414180a66060132b80103432eac03b303032eef02f043030333ae283740210500,468) else (if page<29 then (0x33840e0a161a050a0960090134aa0731192105023288380401050203190c015f0b0133c6225e0301348819210f50050131fa104148040101e15b7131f01008081031070809400d0101f008020506020703023c06012eac038a10563305015a33a026182f1029070101cb30a901c0032e303f070201f0080721040201f00f0205060903021c20060132fa310a1307045819080132fd40710302329118680302019e01052e70329f200403019e2faf02b53f09070c5108022ed4038620072a0a4618080137092051040302b31007201a050a09014706120c0130c702b30130070184060233b80104329b0e7203023384101a25630502309b01bd221c03100d14510e0a0130e101c829060802021d160a080b0132cf30100183040233977902026f32aa2003036f2fb402d7300509015906090132d201042f32a5047c040245328a2065040232ff0105713290020532d13010018304037132a97a030333c6010532a96e0c030301c0300f0302042807000180010103f050020110010208010202400201060207051c2106012020020101fe0118092017060140400202780810030104b4010240010308040c0301041ad00202041acf020240010210010230080202020802013b1a96043c02270600,461) else (0x1e334d70703021c1f070130e203ee08300402308803ee081020050234b377211718050135a301020c082b02130801319c435f030240010208100201020e020133fb010333cd010333ae4f020333de1f40030208380202019d2f8603bb352a050230a303bb4f030333eb4002033010020233ae30500f0402019d32e0020432914f37030334ab010433de4f07090805012d34a30711101a070529024f080c023492370742040336d707123007070601400103100206030133d9018a2e0b04024001031004020236eb04271103040601019d319b0180433207030b03290a0035b1102001a1040130a102da40030230a1038a020330a302da3010040233ab0104019d3290020431fa07090189040133c4010232d40102019d01032d32a902023293010231e03007090905027132a3020430a3039d020433b4010532970c02040180050130bb02b81f02380771070133bb010332cf40020330a3038a10030331e037020433ad010532900709200402338407090f290f69070130bc018801b1030531db019a47030431c401c335030431ab01cf2911080a1e070231c401f1070c1c05022e32cc0110073f0a0960280a00,430))) else (if page<31 then (0x2fb30390018f030132d001022d32a5020245328f0180030101f00c030938050101f00c0321040201f00f020401fc03091820050132851f3e02130501019d3290040183040232857502050e0501019d3390020432fa02080b040131fb430c3a07040601349001027131e030100183050201cb2ed803ad70040201b430a302f210306b060232cf40200303338f081863040234b20103019d339702033381010332910180060c040271329b01800303319801f20d10080a5107032e2ff503957c0408022c0800018001012e2d34b103035c018733d703032e358402045b33cf020431d9080203358b03020301885b33d5020187050233a75f020234aa092f19211e060233f610020231d908780f040234b3010401e333d5027e0905022d35b0020334d8010333fe010331d9018702030134a93057040335b1010434a90186010840050108023e030108043c030102eb30a202ca20430412071f380a012ef003bb0a0d1e3206012d35b8020301e334de020334860103358c010433d70187020335b10104039709020308200202021e0202041c020201b432ee1010018711060236d30c20290400,421) else (if page<32 then (0x34a50c6f2020030607020180403f03020408070131f32071030232840f280742050235aa080801b0040335ad023c7f04034330b701a2021c050431907f2008190504432fdf58682001170711083f0b03018041023c04030e0901090e0f0a0702319001a20e103f050507300900018001010e02400301100103020838030110010302200202081820030101f00c03211d05013001023e021003010c010101fe0126020818060240010302080803010801f60105021a081808070a013e010201fe01051c2d050236e10e0121150502301002020e010201fe011e0a200602070132d7780870081004171d012f0b003390010232d301024332d102024332cf0180030101f00f020401fe01091820050131d76b3f030232c2132c0c0401338a01044532c70878082e060031bc3e02019204010180010131ba021e7404020c0440030132c21402021001030408380301100103042002020818020231d5047808120514200801400102300102041002010e010132c901800903013c0102301002020c040201022d0200,390) else (0x31fb186e0302329301043291183737040235b2081632301e20070233c40104019d32a90204329367020333c6184f0303019d32e0020432ca010433c637300709050140080831040031bb0304080903110c0801900a0131c2310f0189040131f3120e78040133d0381921570501018858338e10401150070101862d32ab018f0407339f1d1040110f09070201f00f0302043806015b35a30708040435a30906031e050201f00f03021c05022d33f82b02018b050432f37c010e04042d33b101f1020c050434a77c010d04050192020b0109050301f00f0306040301f00f05030401ff03020418050201f00f050517050235af7c0f090315060232c502e80202018909081020090135ad7e0f090712060235ad7e0f030535ad0185080918011f070101f00f03061b050235af7c0f030535ab027c020d0918070301f00f09031503060235aa08187022050301f0030c031f05032d33b101f00f0919060334c90f091801021d070130891b02cf7c010e28070231ff01f00f031e050331ff01f30c03061807070201f0010e0919050301e332d701f00f0a1806070231c0780843041906011b01db762b4f0f030621090231ff01f00f0918030617080101811e213f040234a5021b682117060201ff030607040401ff030904110f060230e601802f14040811070131891818173910060101f730e1019f0838110f092e090231fc01f00f09180102130a090132f37c0708091818070235ad023c7f040430e201a404183f030608300900,551))))) else (if page<39 then (if page<36 then (if page<34 then (0x3cb040333040036d703041e040436d70107038c030919040436f8010503ad04020436fa021d030336fc100d0309050101804f20030501805f10090601053208000180010133be02047704012fa002ba3505050e096f080131d70390130f6805012ee902e73f18090712070202b702161812260a56080133ac4f020233c4010333ae010431b7183703022dfe02ea2020040302ea20190730050230a303902b030330a303a3020418181f0302019d018831b01018050233c6221540040110043c03011008020202060202040438030130a303bb1f162a050102d231da350505174827080110200202021e0202041c20030101ea01807f0603081f0701039073170301039001031f067a030203d9010502bc019d31e1486705022fa002ba35030205175f080235ba48184f040230a303a322030333c6180a4504024040020201f72eac03da03034a01033392023b03032eac03a3370303019d2f8603ad022b0503019d2f8603bb030402f04b020433c6181f03031030020231f201d429020c0c24070234ac350505174817100801018001030e161a020e0501018001034004020202020c03011001ec030a03340b310800,432) else (if page<35 then (0x1c335060121050201c0380601051c0602019d309b01b706381b060331b601c3390212050301b706380a040401c03807110403019d309b01c03e06050401c03e020601f80601050c050302bb0e3107070310070231b601f51209040431b601f5150604046b01f50a0e03010f070231b601f509060c070960080131b601c03828015f060102bb0a3005070307100a560a0102cb3f0a0707030603070903101a070707030d070408102b07110607030e520a0101c0380601052b06024201b60711111f01111f090201c03b03011c050301c03f11050204140702019d31e9101a150504101a070e10050331b601c34d0d040302b803152a1705043c01070e2e030707090712080201b7182603057a01b71b230a050401b718290601210f0702019d31df01330c0910080803019d31e0092a0c0913050a090201c038072808050201c038072e040301b706420826020602319802b8112a070e06040e2a070502072107037501af113106080e1301510a01018733d0050c310707220610102b0c0131f006030f2907392a0801018771329b0e2807051c22090101f807020401fe011110200501338b120e11070a5f070233c31059030202b13f03070406010d1806130505070a100a0305040105020a060109560a0207112703020507072209030a01c035030601071019470a0b01712fb2019501f5030c0c105c04360b00018001014201014001010a010101a508020140400202780802020404020103da010303d6010303d30403330400,553) else (0x2a62020290601500701071a210707234f070132ac245b20081949070101b633c906067b0502060240030135ad020183030335aa202048113106010801030210020201f807050c013006012d35a406080b2f060130a502c9050379240124080134a2103069040234b370072121050108200202101020030132f955065704025b01870233c90185080927080232f30183081020050201fe01050418050301ff0e0a09040335ad01840415031d060201ff0e0a0c040301fe0109080d06060333ef01021f02011a070235a3071110040334a57e07130e050333cd0183180904035c33c90c7910080603170a0a01083802023e020803015d2d34a02020410f161d090201fe01110d0a19060201fe011117081107070135aa1030481e1d0205080135901b027c0e050435a4020b013605025c33c610111f5135070201020708021021070236d701061e2005020404020130a303a317085005024001020802020135a3030411040435a307050c042c060234a77c0708090d230137090004b1010133b60102338801024332c902024332c70202019d329b02023285018002017132c30408780501338a010433b404080276050101c0380601050c060202cb01090801d502081706030908700a0102a73f060b010a65070131a501b13708040332f91b1e0a0710060232f94307090763360700,495))) else (if page<37 then (0x2d338702022d33850180030131f3080a0e6e0501019d329002080b1161070101807c03030301807e020401fc02012120050131ba081870091816070132c208022015050103f02ed51b03cd0203080223120a0131fb18401f0f050101b4019e31d00818395f080709013381067a0302019d309101c0490710055b080231e03709180851060231e040203b021406070102bf32f07c010c0233043a090001800101019d32910a7d040171329b0e2f040202f033101f4005013c01010820200301329b0e67030202f03310570402380802010439020031bf0450280a3e060132c401800f10021f060235af7c07030e050201f80703020c30060130a102b301800838050201f80703021c050234a24048030435a30106110403339e3111710e050301f80705030401ff03020c040335af0183080910050201f807050d0f050233d970071f040334ca06110e0220060131b8018008391f050101f807030e131d060132a4200180410f0f050c080103f17130cd3c1818103f0909015b33ae22132d37281a06380a00018733c82020018a050103af010238080180030140010308047c030102a3140d21070772070140010308100202040c7003013801c0071110170a07043801c007050c2705050710690b0128019828170a07100304620a0140010308200202041c6003010402a4021e1d050e155d0901029f06012e1207071b0750370b00,514) else (if page<38 then (0x1ff05040810050201fe0105130920060135aa08384b15050301fe0109080d061d070101fe010504150a060201fe0111150219060101ff090510040301fe01090f0612060201fe010905130f110701028101fe01092f09060134c901021f02011a033e090031ae01c03e0101820501018001015a3291041040050138010103ad2d3284241008500702404002023c040201018001034002023d040035af7c06030401fc0303060830060101e233cd7c0f0b0525070101fc0303011d050201fc03030618050201fc030a17040201e233cd7c0113050301fc0309030401ff03060810050201e233cd7c0f0b0a060201fc030c0c0920060101fc030908111f060101fc031113041906012eef028b018523183f060201ff110b05071405070136d701020702191d023c0900348301012f850102432eac049003012eef02f001a003010180010132fb40760301328d0271030130a301042eac03ad026104012eef02ea4010560501020240030102bb2eef02eb0180040231d702f240392505010401030220020231b2018d020826062007016a02140504013c01023e0204030103f1172ed902ea1f023f030715230b0235aa1030410a050401fe0102071820060204872d31b6043d25060301fe011110031d060235a4020b1103021b03030901023b020031c2102901860401338901803a0300,496) else (0x26019a26190703071008023001c00f09180f11010f0902041e1a18040301fd3f0502110960070132f1401f5e04016426019a1f071909070401c03f0603081506022f309b642601a910072a070e5b0b0133b50e10030233cb01032f6f32af0303019d5a2fdd01f908050202a42619070a15060302a5251905020a100502590a012f9f02b13f092705020220280303019d3091180e01b20e110f11090333bd01042e338f0818040207029d071f19071a070330f301f92620040501993f050202180f070207110e0217071f0a5109011001b0102f06031018080233ae1810085005010e3011010906120702221d030e100109084e090131ad01d00a0e040501c02619070307070306180a0231d401c03f030301b40101f62ecf02df290711080201e8030e1007030e4808012f30a25d3004018c67080a09021f031d0a071111070802019d31d1180e200a0709180903019d2f8602cb0f0907070a2007180901470e011f071909082a060232ee0e01291f1112070240200b460401019d2fd502023801c003041f021e020711263a1001670102402b0d39040132a7102831040101ff030204083006010110071108032d07041f090f08030e1f0a27090201ff0302041820060132ff3f091007361b0701056502144005000180010102043c03010404380301040c300301019d329b096c040230a103a20266040240400202023e023f040001fe01050408050201fe010c0530050135aa083847040401fe01050418050201fe01050c040301fe0109030401ff02070810203e0700,568)))) else (if page<42 then (if page<40 then (0x1fc03030618050201fc0309081005020389030b06060a060201ff031504051b060111130c0a07100324080311100f0504081023041e0a0201ff0c0c0a1a050134cc0c0c0c18050133d40104318a0180083804023384500828122e060235af0183020435a4061110170501318a0180082f040334cc03190c040201ff110b050714060103880c11030d13060135af01891203035d2d32a901ff21175b05080335af0197020401ff180414040201ff0903150f050201af4d030923040c07012d32ab335301ff0513095710250b0c012f8502b30180400f08060134b21001800303104828101807410700048a010133ac0102338301022d338102022f32ff0202019d3291020231fb010232e61b0180030131b7057b030133ac067a030132fb4071030104111017030e06022fac02b3102009050301c03f020601df20030204087007010503042d3034018c0c0309030b11080908026e12013302d8272304023c0e020232fd40080302019d31d10e290b020c076909015d01c0011a24070a0b650901030108151b071a07020d6401c00f171909070301fd0f3005040401c03f03020405030c0c091b070218070201c03f030e0403019d309101c0013e05055d01c0112e040502a426190904042f30ff01c044040501c03f05030501ff030204040402a426190702080603019d2f8602cb1f060b19070431ac01c03f030502b126190a071060400800,519) else (if page<41 then (0x100102080102042002010f0c0411040131a701cf0809110a4632080220010208010204100201700103101008030110100202100c020218080202080103040404030101e01008040345060007071a0f1907051d43090144019c100f03061c100f090a01018060100c030306070132d36710402910010e05090101e01008070302440700038a0180020140027e03014004020202027c0301400878030140100202020e0202040c020231a937290707090602080870030101e301f631d9183867060140200202021e0202041c02021010600301028f33c90e030301e333cf086f040203060a09372840070133d90f0810493f06015b34b60864023e060103105f04040202023c030102060202040438030135d806185f0937060135ab027b030334a50477030335b2050c101d031d0713100a02020e0202040c0202080802022d35aa03020330060102e930a303a310121e27070103d931d95047040235d80677030331cd02830816401a200702021e0202041c0202081802021010020232f330660520050134b2101769040201b630a102db180f30391f410900,409) else (0x101002021001030808080301200103100206030120010310040202020204030132cd0180600d0a070601490900018934a8080801a1050132f61f01019104015b3587020233d2010233a701022f33a50180030134a906122a6f050101b530bd02c74061050134c6010401b53393020432f41f020409160140040232ef07110e020837070233a1063c1e0402338e410751040131a50401d10b10123e40080131a701e00e0a37120602338e092807090f0a070201b5338c290807090f03073f0a0132f91b2103031b10113f040235c14031030232f91b3203031b10222e0402338c080204339301402130050102db16014021062a07014031060228050101f008020506020703021c060101e0180703040612060103020c070132b601e0031c0405018a308d02d0072a10050a03063c0b0201e0100f030204480700018001011001020801020220020104a018020120010208010202100201602002021010080301018004040301100e02022d328402a70806425707031801030801030e0a06050403020602470400018060100e010504460800018001012d31f102bc0324293b24450900,419))) else (if page<43 then (0x2c4040c020d0405330803090f09020a03041907180a0b023201ae0b070d031009160a02083b0d0132ad181b03cd040301e32d30b51b02fa401302300901181b03d103021803866603022d30b51b02cb1f09170a18180d2e0c0132c51b02ce018c02081b070101f00c03091805011802ec019a14040101e01c0303060806012d33ba100183040233fa010433cd027e024c050001800101181b02d1018d22050104100201602004030101f00c0303010c0202030101f00e014b040001f92fae01d61a0f033e160214124a0c000180010101e333d7020331d90801870302019d31d9503f04025b01b333c6030434aa50221d040232f50878030335b250300f040233cf06027e0905022d35b0020333fe010333cf010432f50187020334bd02730303368237020335b101040393010434a9060180030401e3339836010820060108021e030108041c030130fc02d813483f050233d4130186030335bf010434e801045b34e60204348e010433cf0197020434da3037070110060108020e03010804020233e9630c19030c06011b02cc02018c04031b02d1018903031b03cc020c04031b03d109200402081802021b02d1019903032d31ab01f0010e09384f08031b03cc021c040332c51b03cd021b1008490800,466) else (if page<44 then (0xf03060a0e01051a22090202ab0e0a080f05041820090202a6100e060407050428100a0202af10040b09350340080131cf01e01e0601380a070201e0100e0146050301f00e01054102390701020c090a0f0247380801018633a3200807110807220f2a4e0c0003b20102039a010202fd01021c01030c040180030110027e030120010310087803012001031040020208384003010c0420030110010304081803011010020234e8010333af01fc0f0c295b06031c041003015b34a70c76011d0f070104020e030133cd019f030d04015b34e60407090501200103040808030131d501e0100f4101162008021010040301018060031c03060907022001031002024d0400181b02cc0201b10501181b02d101ae040133fa010233d101022d33cf018003012d31cf01db0c090c06070301db0c090f03017d070102bd010802b510020a02010907022d31cf01e0100c060678080132ad1802e5083875060101db150c03031d060301e7090c0309171c0702031107150309081f0c450a0130023e018c0311030409020d3d0c0202b510020d0918100c44090102c110020a020141070201e0100c03033e060202c40808020607060402850808080403053c08020201de10020d050401e0100c0309050301e01c020601f00c0303063806022d339b0318090c070d080301f1030c15080403050c30404c0c00,501) else (0x180402621805030c020a03032f3493020533e701800604025406000180010130b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a30467030233f83e2f03021b02d10189030331d501e0100f411706031001030386660910100501028f2f02a42de31b02cd020261101809080f0e0104a0010220020e03012004020202020c0301018001032008020202060202040408030101d7181003020351070001f00f0302041806010180601f0302040850080003af0102101002020e020180030120010310047c0301200103100103020878030120010302404003010e0220030110010302081803011e0210030102040c03012001030208080301601e020210100202020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e0105047807016301e007090e0141070201e0100e01053c060231a902af100414050331f801072d31cd01e0100e0a060301e0100e0109050301e0100f030501e01e020601f00e01050438404e0800,380))))))) else (if page<68 then (if page<56 then (if page<50 then (if page<47 then (if page<46 then (0x180731030302f62d104104011c01010810100301180741370a05011801021e020803010401011e01020602570300349c01022d33f1018003010235ce1a1852050101e333cf01800302028f33d2790422050135c838020335e818361c040101f80601111056060001800101080102042002011e01011010020118010233cb0c573804031c04080301060101018219d60209018219d52002085806021e09021c01020404020102550200349e01022d33f502022d33f3020233f30201800301038d04030c15050104030c0312050101e134e4110301039801050394010503910105038d0105038804031110050134ef01022e2d30fc03a304045b30fc02f132103e060701359c01022d34f10202348101032f33d4019d0302349e01042f33f1027e04022f31ff01e007090b044101310a02329401e01f0908032d013f0a0a0235c601035b34ed020333d710473f040303a6010403a30104039e0104039b0104039701040393180402540500,362) else (0x20e10030131a101fc0318295b060234cc0103041c0403012d03d92f8502cd02019b06032002025d040035af7c06030301fc03030e10050132ee080877110b025c08002d34ee02012f850102432eac03f003010180010130a302da40084e05012eef02ea20204605012eef01042eac03ad024104012eef02ea4003032eef038a20083e050131d940103604012eef1a02e120100f09012c090102022003011801012eac03a3102716050135af7c0f0c0a05011c01021e020403011e01021c04020202025b0300349d01022d349b02022d349901800301671f0201349501042f3493067a065a060001800101028f2eef02d33d23050201f82eac02d35a02043f0701300a0e03050a07070907122e070108021e030108041c0301020e0202040c10030130a403833037040260200803010180010320020603011c03ed02020180010320040202020204030101b533a567030334d018070159050032e102c9107821050101f807030e1058060034f2010101800101039a5a020101892e3483100641060230fc02db1006063b42070102ea0c3d03025b30fc02f101103141570800,415)) else (if page<48 then (0x33ce1f0140040234c8011030040201e0031c0c053006030c10090b2d0739070102a80e1109040430093709011503020401070a260a360a0101e007180c040501e01f0903082d0f0702080907064002083108016b4001bf060308102808300a01011e09080f2106051f03020c121e0109082e0a0103110b090b042903112c0a011f0302043807030e28090138182203020711070c05071118080302b00f0907090f19101909021f0908010e0a181808025b33ca2304120c180704020b1111071217071209025b319702c80e1138060301a001901f090f19100f08035b33d617110f0a1507045b33d6100711200e070418070612190709050a0903011e0a073705045b01f731de01102127080a090201b430bf02bf170a074107030b3d4801980e11070a161a0502110d031f05020307160a10050a0901270d0134c20103135a020234c80a0719071a070226090118039a4d021d050135ab0d12090803111c241c0a0130e31b6b01e003250830261a0a0101e131bd01e1020d0f09083027190b0130fc02d3186804023395016118040134c2010333e76d020234f00667130401319902be1811380a17070232eb0e32030435a90f3149040301ff03020408050233de0968060210060101e130ed5046019a100f0702080a0731995046019a1f0702010304161a052211081001045a20030335ca6e0c020460060001800101040418030103f1172ed902ea1f025e07022d01cb30c001bf041d100f090126025f0d0001e901fe01050c050201fe0105040810060101fe01050108050301fe010504050a095e080001800101040802020206180301181b02d1018d04020410105d0400,608) else (if page<49 then (0x2008780301080870030130fe02d208161a600601083840030102021c030101cd2ed803b21f18050102e9019d329118370502280102020e0202040c106104001c03ea020134c00102349701022d3495020233e901025b33e70202338f010234af010333d41302025b34dd120180040133d01f0179040101e01f020603011107030204087009011802e702316c05015b33ed0110040202e7021c1008690601039159020138010321171849040101e01f03020438060201e01f03020c0503019a020b1109050401e01f0306040401e01f05030501ff030204040401e01f06030805031801e00711070a060401e01f050507050331e901e00127040430070201e01f03060b2d060231e901e001021c09080f210902030319090305141c080201020b1109080f0a07100a0232ef0102150e0208072009400b0131e901e02803065b31e701e01f040702b00e1109040430070302b00e1103060b060402b00e1109010a2d013f09010201fd050705020529023e0a0131e901e01f0908012f070301e00f10090b2d060301e01f090b0429033d080101e01f060338050301e01f060b040401ff0603083005030199030b11070204041609040196019a0e1104050b07050196019a0e1107020803080546019a1f090902131a05090201e01f0306083306030603040a0707020404181b023b0d0103ab2eac02f203035b33ed014039600600,512) else (0x31d908483609050132fa2b57030231d602d30828071039070302d12f8502d3080f08402107090235aa07010804011004020202020469040002e979020102e9205968040001b733d4018c03010180010106021003010c010133d90180020234a90878080905010801020e020803010e0102060267030001e333d4018d030134e601022d34bd02022d34bb020233e3018002012d32ab01ff101117500407660a000180010101e333de4031130501080102041002010e01010801020c040803010c01020404020102650200339e420183030134e801022d34bf02022d34bd0180030135a406021304012d34b640310a0e060135e601022d35bd02022d35bb020234e301023489010234dd010333d4018d020234bd01042f34bb027e040233ce1f014033050231d9018012030235b1010303a6010303a20103039f0103039b010303970103039301030c02720c04025d34b10c740a0264070031c2019802010386010202ea0180610300,360)))) else (if page<53 then (if page<51 then (0x34b10940310402338101fc0608064f210406720a000180010132f620402804012e01b42eef02bb170719490a150a0135ad01042d35ab027b10050102020c03012eab02f012400f09060132ad18039a4b08050202060202040408710400358a010234e101025b01032f34df02022f34dd020234b30102018901035b34b1020201e30103018833d702022d358b0203018934af0203018833d5020180040134af020a0274050131c21f0169040135b1010433ce104003025d34b8202004025c31d701f00e061c200739090135ba6020030101e3329f01f00f180a17070134a9087803025b34ba71030235c101045d31f102be0940050334b7202031080501018934b17e030233d70a0272040231ff01d808100305074101150a0233cf0878030334b10971030301b732eb40030434ce0f314906027007000180010102040c030133d40240160402020e026f04000180010104020e03010408080301040c046d040033d108018703010180010102bd32fd0203019c31d908285f050135b208480302019d31d93003032e01e033ac03040328203f040133d7027710040135b2082850040235b23020300f690600,427) else (if page<52 then (0x2db1067030101e133ad0f04085c06014f010102c42e0a0710200601590e02011c03c908030102020479040035b00102358701022d358502022f3583020234ab0102018934a902025b5b33cf030203ac31d90180030101b633cf067a040133cf12026c040101895a33de0303015a33d6030431e00820030230fc02ea07011051060101e3319702b00a020339070233b2010632ab010631cf01f80d1b040332a601fd0c0319200602319702b0260202021c070234a3030309190b110440090134a60a031817090c3408012d34ba0203018934af0940040235c1010431e8202031040133ca020c090d03201d23090130f701f80f0b0c41060233e607014021050134ff0d124107030e10080133e8203a0302339520111012050231ff01d0101008030441010f780b000180770200018001010402060301040475030035db010135ad010134ff010134d6010101e301025b01022d34d4020133fc0101018001012e35a2670301349e01032f33f1026104010801010401010273020001e134d50201358d01022d358b0180030101b633cf018003023585067a06720500,411) else (0x338627040607070602010202350b0423070101c0300807040201c0010538060121040102cb26190908101a07013f050507110613070101c020180711050102d811090f201806022ef002cb2619091806031c110803052d34da120707090f0702013a07071005032eef02d91a2f0907080b080101c020100f040201c0201e0109050101c020100f040201c02018030301c030020401e010080703050132fc0a2e0208072107020e012120071a07020186090001800181020001807f020035ad01022d35ab01807e040001800101181b02ff4d040201ff413b03021b01bb01b6110f0a100f0a08027d0c0035af01022d35ad0180030133af01fc0d2611050233af028306260c0540070133af01fc0d1244050231a22901fc1f0704023721090135ab027e030232ad181b02ff4e05025b31cf01f807110e02203a09022d32f902b707310a0e2b027c0a000384010202ec010202cf0102020202022d35ab02010180050135aa06020876050135aa060218040235aa060a1066050135aa060238040235aa060a30040235aa061a2046050101cb04022b03033e110801018119d60205018319d504027c0406017c02027b040001fc0201216005011b02da1010570501181b02ff52040101fc03020401fe01212040050103852d133f04011b02da2040177a060033f501010180790200,493))) else (if page<54 then (0x2f8501b301c0172805035b32af019f1f3a050402ac07180238050401b70a020501c0013703042f8501b301d7041d050401cf0108019f1802201805045b32af01b707231707070301c0380205121709060106060301d70a1a03041a0501040611030408030703021a040803020c0e021e060633ca04180704021a1a080502d7021e021805021108026701d50209100e190910090302ce062307090e060201e11707050c05022eea1b01b2019804062eea1b516a018f10300704010e0a0f080708300803018d01c003130a07021608035102bc1d03042f851a02e120040501af121f03052f8501bb01c0031d0505018d0401cb040d05055a01f102086a01e13f090810060401c00f120f0f05032d6004018c030c091812060107140d0401b101e2020802ca4603071001030b080301c8070a160a15060402ca01090287010901ff010901e70a160a1005050a01b60a20030d050a080302ca2117190404029f38070504180807040207200603070509080212200601060b060302b61e122108050302cb0f09180f09180f03060a02550401d205051404070438050b020b0c2f0703041d0703030c091803130a130c05040101870d0033e6010133b8010131c2010103ab010103a7010103a30101039f0101039b0101039701012eef02f055030133c707110e022032070135aa01020c0918202a08012eef039d022604012eef02da40082301860600,519) else (if page<55 then (0x202002021e010201c0201e01160502300103101002020e0102380103180103080802020602020101a0040d100f050301b40d1003052f01b1040c010e060301b7010801a70a020702be0505040c040b07030401dc040c010608070302b70718030531de0198110e04051302ab0a07070a06042d2f2d31ff01e01006050198070e0c040501895a319702bf17050631a701e0020702be0a0e020807060331a701e007090b050431a701e0100803050401e0100206328101e702070902040703550401d20a0410040403410a0231a701e010030602be0a0e020b04033e08025f01990711100f0604019107071a040602b007070a1008071130090230bf02b00f09100506010e0a0f08071907035b34a1030903150c07050a0a280c0201a701092e020f06037501af020f31050401c0032e0e04030f01a007420404019107113804040199072103050106120f28050407050c0e021e060501910e0121160a0604019f013903052d32fb020732a101c0020601cf010732fb0108018801b60207019f0a3003050289010730a901087901c0020701b101070f0302042e050631d10e0109071413070630a901b7020801a8280f0208072107020804030d090204251c09020a35050507070901170101870b00,462) else (0x34a60b0110072011070534a30e01100720060702ca0109019d31d40c0907070a160a0709050a0d0202d1121e030402b7071107110504510291100f3005030702dc0205018d0401cb0424050301af121f0304180217030409100f08110504281703070717060302d90523120e10060302ac2237030402d9082003050708090729050609100f110810060402e120070907050302ca20410304100f39030412200703040b1d100106050302ca49020501d70a1a04040302d90804200c04060402d4042d0303050332fb11060a16110e070402b423020b131a060501830201be140c030e090502080b021001d010080a07063107090201a71a090633050301e0031b0102070603038902081a0403050a08010a080602080709081a020309090d0138010201c03806010523060220200202180102300103101002020801023e010301c03f05042505031e01030e0103080705040705030208090101bd031d0a18050301c0200717011106020b029d07050c140e0a04060c02080e0e0201af1819100404220708180405330c0a0e090f06032f8502d9220315080a060806200b0507030503070801019f1031030501c020020501af121f030501af18191004041c140c0309040f070302d90830070805030c140c100309030505090102b30806015e05023e0201870300,487))))) else (if page<62 then (if page<59 then (if page<57 then (0x1d007021e021d0205080202a937040c0c0703020d090101e010070701053907022d2f2d31ff01d70910070402be0117020f050301e0100906040302bf0a061504040401ec0405030338070201e01906053305020705030a0f020d1908030c09030506020f08111f0a0202aa0e3a080403029e18290e011e0602081c0c030430bf02b1090e19020420080332a101c0271804035b32f901b7390f050301b709310e040301c0013703042f8502d91118040531e807090f1905045b32f901c030040501b60a2e020807060301f10a0418040202ac03300f09050301b7093f0315050201f0080703021306025538019e0119050602bc010838019f09100f050501c1010610090603052f8501bb01c303063801a81003073801ab0d0b04190604018d0401c308040d1007036001900f09073106056001900f091820030d0803190f20030402cb260a0f07050501e7040311040401913f0a03050707310307050504060e03042d34c0020807090f1904050a072003040a07090f090201c31a020501bd0a160a18050301af1120070a0503019f1e2a030501c0200717040401a8202307070709010e0902028809100f1905041c080c11130503019f1034100403141104080703090703019f241d0305043401ac0c04040719100904018d01d6030709070307031902b12041020c06022d02e3031804040390030e0a030b060201b60d040f0a10050a0a01870a00,522) else (if page<58 then (0x1008010612050402b00106071a1a0717080301b0071831040401b70107019801a618022f050402c9010602bd31020501c02102050f3003070e050402b30141030502c9010602bd01061001b038030502cd010601e901061001c0020601a618022804051001db0d03050a0e111108050502fa010602ee010602e501063e010601ff030e0b2a05063012020601d80a02063801073f0307030606070709040301c0330507040201b7182a030312061a10040302ca0f11370a05030609060b1e0106070201cf080a1a04050202b81f1108071f060307180a070f1a050212090130010220200202100102380103180802023e01031e01030602100301029e091e0108390602029e2701081805034201b607120f1a0721080201b718260a04040711010f1a07060401b718290601051c070201b001c33c03044902b7022d0e130602029e41070e040f060201c0200f0f040401c801f90e01090601090802060204111f050302d3061a1e0106030f080107070a1f121e0603210707050b05030185019f07183a050401c020020505051008071118070401e10e0907050d01870700,414) else (0x80d100f2005035b32e001d03304020f07032d32f901df030501af3002050a0e0208071907031f090101c0300807051d06010117081f050506070731030205070709190a0102ba1509011127060202a022201c040201c0350a050c07060201ac019f1f11040401ac01be020f2f050301c0031d031b050301c00f11070404241f0104170503019d2f872d5d01c048081001180a010c10030503042c16080101c020020501d7091e010513060101a31e0204040d11030402a718070e040302be0117030502be0a0e0a040431a701e00e020807060301e00712060403110c070804300602029e1e0a0e121e06022f8502d90109073806031a02b1061207030213080402ca0e01240420060302c910111e040302ca030c0b1d0b15070302c9010602bd01061001b010210e05032d32fb01c03804042f8502d9011031050402c9070829040432a101df1903042f8602cb180e19070a070401c031020502d921020507301203050e10019f3b07050525021a06010707070301f107030410050201c03807050c0d060201c807180139050301c901076001980711103806030185019f071804360603019f24020407111335040330b8019f19170404018733c7071f020f060401c10e2903030a0e0208071106041c0c110c180503019f30020501b718020501cf1811030501c00f1217071201870700,498))) else (if page<60 then (0x1e0100807053d060102e920020234a30303010809100807083a0b012d34a10714041406040711030d080304113109010711070a0818060202a40b071e12050202aa110601210f30070101cf10190601052b070102b00f09030d08071929090102b6010702af050901211728070101b70a040c040b060300083199010701b530bd02d602080720070231f3018801b61a0807060408070d0b04110603018801b629020f050331e801e10f2116020f07024f01b0220e120503010e03020427060401b728080a040302b1070831040402b8081021090e060202d22f8502da10181808070201a80705020a020e28080302b00e010907090f070402b00e0119040602bd1002061f0208071905032001c018070514060301c02b0d030301c0032d03042d32fb01df0305338701d00205019f29020501c31c020534b11804020b050534b118020807050531f302b30b0a0e020b041109045401a803180407030c0c0920040604019d2fa1018801a80e012116080502d231df180208070f02080903070402a5030701c107073b04040a0e02080712060401f201077501a9172a07070707022d32f901b7390b0422070133d038020334aa0731030307020f19071921070120010230100202380103080802023e01030e0103060220030102ba0509011829060202ba0503071e23060202b10e0a1e12111f01870800,503) else (if page<61 then (0x2c9102f030501a201b20e310e050502c42807030d050301c038020418070804290504029c3f030e100706031f1a0303091504030e0901380707070310010d08012e309902b13311070510080201c020180705050201c0201f030401e018020537040c04080703020c090101d70910030501e007090f0335060230881b02cb0f090d1a09180903019101ac142803050f0702318e0d1a0a0e0a0e070201c3041910030c0602018d0401bc04120a04100b0902018d01b60a0f070a150703308d02d70a200405018d01b60a160406018d019f17110f0a10050a090231d52707018d018f21090f070213160c030283111e0f0109050908010801d80808080a050336090201b72c040c03030603030a080b01019f2808210404019f1031030501c00106020b01091820060501c31d10030401980401a403101904060207090b0401e308050f040301c1021d13040401c1022d030501c30429030530f92d031d030d030c080304019b04081c1914070404019f3d10040502ec0107029101070401dc040c040b060301d6070d130a150a0306090101c020100f04031907100502050305080201c001060f050418201f060401c030020501e0100f03042c0b05030c0504281007030505040c141c03090303020401880a0001eb0e0a06010707070201d709030d0b050301e0070c080442060110100202180103080802021e01030e010306024003015a33951102023e01870700,528) else (0x201f72f8502d32f0502080840030108043c0301380820030108021e03010804020202021c030120100202380810030140040c0301083802022001030818020210100202300103100808030102b30806011f2018070201c020100807050120040401890400328101d10f100305074108010401d10b100f050301cf14100c04030198071a030501e010020502cb18070302040807080301e010090204033e070101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e30070130a101a301b7093f0502061b0f030401b71a0807031d060202a5071110280503319601e7040d040331c401c02e0a0403019d30a901c02905020807032d32f901c00305018801b60a31040401c50106019f2912070721060101a71a0807031f1f070101a7013711040301c038020403110d2807031e070101c030080705050201c0300f030401f0080703021c060102b13f030e07030618080101d9080106050913070101ff0a0e0a07032d070231d501b3019f5904032f8501a201b00752050301e3028d432ec7080190019f3008041b02d112070302132908036f60019807182906045b02d02eac2302d005052f850107028f432eac01b301c00505432eac2302b61a2018070332b101be022117050302c9102f030402b410280709071101880800,487)))) else (if page<65 then (if page<63 then (0x1c0201f030401e01e01050408060101920401a811071c041f020301070c0101c0031d030d0f0602141d0b080c050202f404030904030803018e0900101002021b02d1092004030c044003012001031001030408020202063803014001021001020420020108180201201010030101c020100f040101bb0c2406040240010320010302b13c060510050304020e03010206080301043c020220200202201c020230100202300103100c020202bf0409131112050504090101c01b21030201c0201c030201c030020301e0100c030401400103200103100202018d040001e0100c0303063807010402a606022e02052e0801030c0c0920020a0222090102b00c24140402030c090c0c200321080102c5010602c0010602bd010602b8010602b5010602b0300c030905020402a7040109170b05140702180c0101e10311103c050301f903041d011f060401bb0c020501c007191c040302c510200c030d0311080101c0201c03030e060101c01b24040d0501019f1c41030401c020020501c11f1c0309050201c0201f030401db2103030608060101c020100f0302018c0700,414) else (if page<64 then (0x1f00f03020438060101c030050a21050101c0300f03021c060101c0300f030301f0050a09040201c03f020501f00f0302041806014d01df040d0f05040a0e0109160c0102ea32f91b3711050101c0201f03020c060130873602c910100b0d100709021e0802b3112f11010204090202e80b1103030109070101c0201f09040201c03f020501e01f03020408060102c91f010a110504221d020109060c0309090202e80b11030502e0100c03030604019008001e0240030110043c03014001021001020220020101c01f110f051d06010818020101fe01091b040220010302040c0301040408030102e23e020220200202201e0202319601f0080718050230010310100202300103100e020202c30a0e1c12020802080101c020100e01018f060001e015020701053c070101b001e0100f040401b001e01e030501b001f0020601e0100e0105043807014e02b20e0a080f050418200a0102c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060130cf02c60e2003100602019f1e2022040301c02002050183019f0d1e1605051f03020408121e0704019f1e2a170109060201e0031b01020706021902f302072d02df041a01030608018e0900,463) else (0x1ff090310251b0601319802c9270303080403210318060201e130be02e80f020f06027901e702080e05026f32a00203400103019d31f62a0303100103019d32970908040233c9071818190706020206020202a430200303040418030131ef0103433196400302103002022f850104432eac038a0303202002022001031010020202a40f05042c0f090310090102bc010701d009100305029107090f1910060201c03f0505080f06020e2908030213090f080140010320020e030102c03c03090705024001032004020201c708111c030c0601030c090d121c12070201b90720030401c019071906050201e007110f0a10060332fb1106110f1109050a090101c00f3003022306021018020232fa0a0806020f2007032f8502f32708040330200410040201fb04030d040240010320010301c0201908040202d92117030302d90818081007060202060202019f3030030304010301ae0201db120f0104070202b81f021e1f050332fa1206020f0f11090502080b0104872f8603a90907050130cf02c60e0f0e031305080101bb14111f090301910700369801013590010101e0100f03023c060101e0100f05040301e01f0302043801900700,441))) else (if page<66 then (0x2b1010602ad18040311300601030c190308040d28080102a10303152905040402c70904031904061e090102b8142904060915070102b937020502cb040218040c0414080102bd010602b8010602b4010602b1010602ad010602a83804060e10060102a1030c190309042b080201bb14200d0309060101c020020501cf111c030306060102d90f121e040202cd1721030301ab110722040402d9010502d5010501e9010501c52018030302fa0e0907040202d70217071f050302d007021e021d0205080101c02018070302019407001b02cc020c04031b02d1092004021b02d1190303101040030120010310023e03012001031004020202023c030102ee050a1008053b07011b02cc022c04031b02d12903032001031008020202060202040438030132cd40020220200202018731fa020330a1010401f72eac038a03032f851a02f003033001032eef02f01a100402019d31e0020402c0010402b337020333ab0104019d3290020402dc070920040101f0030c091b1d1f070140010310021e030140010310041c01910400,396) else (if page<67 then (0x33b5180803012001030204040301201e020238080202380103180602030101a33d020401c0201806040201c020150603010197070002ba010602b7010602b2010602af010602aa010602a71806011105020703040a0a0402040e300a01050901060901082908024201b607031e1a07070302aa35020502c3040216060111070201b706380a040401c0380601050c100701071101060a380602241d0201091201090801029f08160801090828080202a7050901070801112008080b0101c0201e010504060102b7031807112d060201b70c1d1807050202cb2817032104030196080060010101fc03031e470501080102044002012801012401011e01011001013808020140010304020603013c01022001dc030a13060e330802380802020404020102c4093309040202c841020302dd010402d9010402d4010402d1010402cd010402c83804030401400103080202019504000402a90205070a020202420a0102a4180d030402bc0409030839060102ad130c030402b02503080435060102bc010602b9010602b4180403113001940700,401) else (0x2a81d07080430060102ad180403112b060120010201ff0305280828060130fe02cb0304110c212208014001020820020102b007070a0e23060201f807051d200502021e020110010232ef07090f072908070202c9100f19040332fb01b60a1f1101070710090101c0350a09040201c03f0302040f060102af281904060e0b070131ef400202083802022f85038a20030202a8021e1d0a0e0308080102bc1d020301e107070119050301e107111038050202bd10080729050202cd1b1d030207031e031d18060202d90f12030302a80711101907011708020f0504100807190703018b01c02602171110070202d928020402b4100f19040430d60a0e021e0a0709070901400103200206030134a60418440402018b0201c03d070406021109024001032004020202d9010501e9201803040201b101a0070119390204080131d708100c1b1f060201b90720030401c019071906050202d7021e11040430d60117021e0a0709050201990b0001e0180703023c060101e0180711040202bf020407030e060201e01f020501f80703020c30060101d7101811072906015b01f72f8502f52e10060102be37040606040c070202ae37041404030402a4021e1d05050e08090201c0201f03020401980700200102080102024002011030020103c01001970300,483)))))) else (if page<79 then (if page<73 then (if page<70 then (if page<69 then (0x201c02023e01031e0204030101b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a52040301fc0309084b05033c01031c0402023c01031c01031e6c01c00f111f210102020a0101fc03090830050201b001c0201e0402019f5d020301b001e0020401c0201c0201019b060003b1010102b3010602a7010602a31c02011130060102b2024101041d060102b7010602b2010602aa010602a7010602a33c02010918060102b2024105090212019a080001f80703021348060101895a33d7030333d4031047040131d101f807050c050302b007070a0e41060133f92002021808020233d001045b33ce1f030302b7010502ac0718030333ce0916030334bf01045b33e6020402ab11070140050120010308023e030120010308043c030102a4180d0308340601338e180202338e0612030231f302b00707181106022d33ee020320010308010301b53393020402be010502af1801100402020e020202cb09070303040c020202ab28020402af1d0708043001990700,383) else (0x1fc030c0c093f060102f0010220010304023e030133e8040739040101fc0303250402200103040838030101fc030c0c18050220010304100202020e0202080830030102b11c0308042c060102b41c03080927060140010204200201100102030c0918031d0310080101bb06201608050102c3101904060e060202a4301d0309070601202004030160019c0328280d03070102b23c0201041806020202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a83c03030915060102a8010602a53c03030e100601432eac03ad02019c05006d01fe020301fc020160040101ff0c020e0242060120010201fc031111040201fc030c0c0a05020401020240020131e801e103041e033d070133ec01045b33ea04033b050110010202af1c020930050133ec07112a040131cd0401fb04111f0826080101e01e010917050201e01e01110f24060101020f0211050301fe01180c1d23060101b001c01d22040101fc03041e1f21060140010201fc030918210502040102022002010818020102de0e0511040101b907190719060601202004019b0400,425)) else (if page<71 then (0x200838030120100202020e0202040c3003012f850104432eac02ea0303202020030140021e030140041c0301040c1001a1040001e01f03020408300701018b01c31c2003060602018b01c03f06031806014f3c01c30319051b11080204111017030e060201d6019107050c270507030703021c1703020c080202d2070a07071905020a0902018b01c1023c0404018b01c31c20090503018b01c33c03060503018b01c03f030501c0011f1f0405010e03020c100f05080401c03f0302040503018b01ff060308050201c11e2005050710070121171803024e01fd3f051305025b01f62eea370c641801a80f30090f0c021a02b118270404018b01c31c2011070901a008001e0240030102f0010202043c0301200103020838030102a20d130b35050120010302100202080830030101e00502170128060102ea2102023e022003014001030208180301018b01c03f050408110701400103021002020808100301019d329002130d050120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe01050408300601232001de01051a06040216200b0101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440019d0400,464) else (if page<72 then (0x2a708060121050202a7040406041e06020a05050401180207200901070302020406041e0e120a0102b1170118090f11070102ba0e0118061a09070102a3030e1028050307062a030402c91f19030302b30a022e0807060201cf2e02080205060201b70930030401b70a2f0b040301a6070034fb01015001010801020440020101fc03111037050102bc09040330050120010201f00c020301f8040320040118010114010101f8010611311206010e010102b00d23100c050102b82b0c090401400102380102040802013c0102380802020404020102bf010302b445020202cd010402c8010402bd010402b8380403040140010308020201a5040002ad030c030402ad0804031805030804030d08030425080102bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c1808011302a4020308040e1112130a0102bc0c041904060e070102b8050307170a130d080102b81138030301c0012f010707060201c03107010605060101b7092718040301c030020501df110807030201a4070035b752020120023e030102023c01a10400,413) else (0x2c9010501b7031c0303080403180412060202b106050231050301e132f2041e0e04080a080202b1070831090502020e020132cd01036f31e002032f851a02c040040230100202019d31e0020402bb010402ac370203019d3290020402e3070908040131f302b1020b01212007022e308d02c91f040302be1e020307240c03032e32cc1804020b060302bd0106028910080704030f0c18030401fc031503090f0419080201e130be02e8030401cf29020415031804110503080403210404150318090c0806022d32aa028011270a06032d31f202b8030e2a0707070901010e09181908060240010310020603014001031004020201c001300703040601072d01f00f0504012d0e0301a90b0001f0080703023c060101f0080721040201f00f020501f80703021c20060101c030050a09050101c0300f03020401a8070010010208010202400201380810030140010308040c030140010210010202080201300e0202380103080802020806020202e30e0302040101c03008060101a7060002ba010602b6010602b3010602af080601212001a60700,405)))) else (if page<76 then (if page<74 then (0x1f72eac039d03022f851a0383030233b20103019d3297020302f7010302f2010302ef010302ea010302e7010302e30c0201ac040002b0070302024906015b34aa10030234aa010402b7010402a4070903025b01042d34b0020308010334b1010402be010840040110010308023e030110010308043c030101e5020809073006012d32ab01f8010621060202b001050191071011040201ff03020c040301ff060b10040201fd07130e040201f807140d04020f04029d071f050331d101f807110e022f070131d101f80721012e06012d34b8020333e0010310010334b1010402ba010402ab09020308200202021e0202041c020201ff03021318050231c401b7111704025a30a402cb070817110702318e01f90e02080720070102a80c0c030302bc080403211b060101af0104083002021820020221170202030c18090318060101e130f602b0080711060133b301024001020810020102b007070a0707022008020804030d0b04110702437c01b7092702070f080102b0010632ab01f807071a210e01a90800,391) else (if page<75 then (0x220020208182003013001023e010301ff111015021006010c010101fe010504053a060240010302080803013e0102301002020e02020101f00f091906190101af080001f00e010938050101f00e0121040201f00f020401fe01091820050133ab0103019d3290040f04012101fd02090315200e08016f32c30c030101c03e0105040801ae07006f32d202010c0440030101fc03031504024e0201fc0104140602100103040838030101a90315031028060101f00f03061823060110010304200202081820030140010230010201ff030618230502041002010e01010304090b04100c07013c01023719920205391991020836050201ff0418052b0502301002020c04020132b301f0010d010918070401f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101ff090304022f060101f00c0321040201f00f020401fc03091820050102a1030a033405021001ec03030109072d080202b30a17101010060102e3010402e002080b04011a02b1112e050408040801339001026f32a302020187328d0201ac0400,409) else (0x2c950020110023e030102023c0301100838030110200202041c200301103010030140020e030102020c03010201fd020403053302010a0a01019d31e0020431ca010402c0010402bb3007090401020408092703020104060a0101c03e0105040501b1070001f00f03020438060101f10608050537060101f00f03021c05025b32b3020730ce01f1020c040402aa010732b301f1020b0109060301f00f0306040301f00f020501f10e05030401ff03020418050201f00f050517050201f00f03091505020501030401031007030105040503060a0e0802030c09030a05030c090304060b060206080a0f080502020b01090e04020420090101f00f0504191f060101f00f03061b050201f3010601f0030c030532b301f0010d010907140802030309090c0c03070202b0010732b301f00e010919060301ff05040118050301f00f090316021d070101f00f0a1806050201f00f0c1804190601030c0903090c0c1408010503050410080f07020c091305030c0602040809100b0408110801030c0903090c140702030c09030414110c080101a90e01090714060313029d0e01091806042d01f00f0901170313080213029d0e0124050432862d01f00e01091b040f0a0a0101a601c027180302040702018b01c03f06030801b007000e02400301100103020838030110202001af0400,495))) else (if page<77 then (0x1f107070c05050301f807140418050202b70302021805030f04029d07110e11070202b00705021a0f060201e331cf01f807180a0e070202a5071f04020b1101b8080006024003012501f9060502013a0701080103021030030102a4021303022501f8030411042d070132ab01f8071110050201f906051309050202b0010631d101f807110e02210701080103022002021010020201f80705130a050201ff050c100120060102130a061d0501329601b10721040302b007120f0f12060102a60e0901210f060101fb04030e27050201ff05011b1d05020204110d1a0a0601083802023e010302a607031502190208080101fe0105011b05030501050c070320070201fe01061c021d060201fe0105012a1107070101c40408090c200507010204020232a701fd02060635010408014c0401fb030b0a2d0308014001020802020102b7070a070917060302b707111808090101b7080003b1010101f503070e33050101f806011130050101ff081029040101f8060121040201f807020401fe0111102001b606004201014001012501f8070315072707010a0101380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002be041d02010901b20700,457) else (if page<78 then (0x1f72eac039003010202400301040103022020030102f520080e04013c0402010402020101fc0102110729060201fc03040d111f060201fc01022107190101bb08005001fc020141050131a502a50e02023306014e0201fc01040d32070101f903031e2305016d01fc03030301fc0201212005012d01f00f020205011703130a015101f90802160a06080f090101f9060a1719050201ce02110e02170707014f02b5070810021e0201ba09003c0101020e300301021e02021010200301380802010401b902002501f807030202013908012501f803040701020235090101f80703020c050201f807060b30050101f107050c040401a907020601ac04070a070722070102b0071107070121070101f80703021c0502319902b106081905022d2f2d31cf01f807060431d101072501f8010611050301f80705030401ff03020c040301e10106070a050331d101f8070a0710060201f80711030d050202a50713020c0502042501f8030601e1010601c9010601c1010601a90702055b31cf01f8010611060402b0010731fe02a507070a0e060330bf010802b007110305019907070a07070220080101f807050c11050202b0071110011f060102b007110707041e070101f807031e031d060102b0071f0202021c070101f80703022b050202b007030411181101b80800,489) else (0x21e0202041c020208180202101020030101ff03011d040201ff040d030301fc03090810050201fc030315091b060101fb04031e040201fb041110040201a007011704035b31cf01f906110504042501ff03062c010701f808090e0217060101fc0311130414060101ff040810040301fc03180414050201ff0c1c080c050131d101f8070817110801c10800038a010101ff0302040830060101ff03020418050201ff03020c040301ff030608102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c02021010200301023e02021d02cd040809270201bf080001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a01be090004023e0301380101021e2003013c010201ff09180b04050140020201bd040001fc0303060830060101fc0303090c050201fc03030e0729060101fc03030618050201fc0309030401ff03060810050201fc030c0c040301fc03140409050201ff040d0b0520060101fc030319040301ff0301180c19060101fc03180414050201fc0318090f1106011401eb0a0a0d03110c01bc0900338301012f85039001bb0300,447))))) else (if page<85 then (if page<82 then (if page<80 then (0x2ec09180303100103080808030120010310020603012001031004020202020401c9040001f0080703021c060101e0051307040201e018050211050101e0180703020c060101e0100f03020401c8070001f8060130040110010208010202200201200102080102021002011e01030e0208030110100202100e020218010308080202080602030101e01002043201c607210208060101c7090001b001e0100e01050401c608001001020801020420020120010208010204100201181b02d1290c050110100202100802021c01030c0408030101e00711030201e010080704012002060301100c020208080202180103080103040404030101e0100c030201db1d020301e018020301f0080403040120010310010308020201c5040001e0010f01070705070101e0100807030201c4070002023c0301020602020404380301020e0202040c020208083001c10400,333) else (if page<81 then (0x1f00e010918050101e01e0105040801ce07000c04200301100103040818030101ff030910140501101002021c0410030101fc030309150f060120020e030102cb030309100302040b09012001030408020202a103180d03080601041c020210100202100103040c04030101f0030c09040401f00f05040118060220010310020201cd0400181b02cc02310501181b02d12e040101f00c03041d050101f00c030918050101e01c0303060801cc070020100201101004030101f00c030301101002020c0202030101f00e020201fc020101cb04002d34a8020301e333ce10030234aa010402b7070903025b01042d34b0020332fe010308010334b1010402be010820040110010308021e030110010308041c030101ff030510180501101002021808020233d01f020302b7010502ac0718030333e801045b33e6070110050120010308020e030120010308040c03011b02cc020c200502081802021b02d119030310100801c90400,360) else (0x1f8071101060a06011801021e020803010401011e010218080202060201d703002d33f3020101f806010e13050101f80601111001d60600080102042002011e0101101002011c040803010601011c010218080202040402010201d5020002b004031110050102a20d11020b050102b11805060401349c01022d33f1020234c6010333ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c0301100802020206020204041803011b02d1091010050103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f0302041806016b01e01f03020406026b01e01f06030801d007000e02200301100103020818030101fe010c02101206011e0210030120040c03012001030208080301021e020210100202020e0201cf040003b101ce0200,330))) else (if page<83 then (0x2be010302ba010302b7010302b3010302af010302ab0c0201e4040002021c0301020602020404180301020e0202040c020208081001e104001c02ea020131c219020101ff030204081001e0070002041c030102080202040418030103900102021002020808100301021e0201df040001fe0105040810060131cb01ff0501080d0601de080004021e030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090031a901022f85010201892eef0202432eac02f00301020220030118010101fc030c0c0a05011c0402011e0102020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c100301081808030120040202020204030133d001045b33ce18030302b7010502ac010502a40711070101d9060001f807030e1005015201ff050c010f060101e1030301110c0401d8080006022003011c010108010302101001d70400,367) else (if page<84 then (0x20404030102060201f7040004020603010404020108020201f5040035b501013589010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f3020002020c03010206020204040801f1040002040c03010208020204040801ef040004020e0301040c04030110020201ed040008020e03010804020202020c03015b34aa02032d34a8020301e333ce02030808020234aa010402b70701080401100206030110040401e9040006021003010c01010801020e020803010e010208080202060201e70300080102041002010e01010801020c040803010c010208080202040402010201e5020002a608020234a40d01020b050134e601022d34bd02025b01032d34bb020201e333e10202338901022d358b020334b10c0201e40400,302) else (0x1e4010101df010101db02a9020001f2010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e302a1020035b8010101f6010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101fc010101f7028d02000288010102840289020002020401f90400,283)))) else (if page<88 then (if page<86 then (0x1bb010101b3010101af010101ac02dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb02d102003588010101c9010101c6010101c2010101bd010101b602cf0200358a010101cb010101c4010101bf010101bc02cd020001cd010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ca010101c6010101c1010101be02c7020001d0010101c402c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001c602bf020035a0010101d9010101d6010101d1010101ce02b7020001e3010101e0010101d7010101d302b1020035ae010101f0010101eb010101e802a90200,284) else (if page<87 then (0x1a201010195010101910101018e038f020001a40101019c01010197010101940101018f038d020001a8010101a4010101930389020001930101018f010101870381020034d801010199010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c02fd02000195010101910101018a02fb020034de02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f10200019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001a602df0200,286) else (0x6501015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a0101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b03910200,259))) else (if page<89 then (0x4c01014701014301013f01013b03e102005101014901014501014101013e03df02005301014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015303d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501015901015601015203cb02006701016401016001015c01015701015303c902006901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016903bf0200,218) else (if page<90 then (0x1533a502002d33a302002b32f702002d32c902001804e7020002a701022d712f8504cb04003504ca02002f01012701012301011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501012e03ef02004301013f01013701013401012f03ed02004701014301014001013c01013303e902004f03e10200,232) else (0x2b37ab02002b36ff02002d36fb02002d36d102002d01012b36cf02005b01012d36cd0200018701015901012b36a30200018701012b36a102002b35f702002b35f50200018d35f202005901012b35c902002d01b602015901012b35c702002b359d02002b359b0200029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d102000396010101b301014301011533bb0200,171)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830).symm
def seedValue (i : Nat) : Nat := bankIn (if i<5798 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<5798, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨1606,0x780380162079,66,0xa34947527324e6c9c78c92191c20ac411045a07644df881207580ff823b4b3f867b14482870323077d2626234028c864c25fe4eac33e0c380aaa33fc6580c8a1a0033f4b47168f2d1853d0b4d95542b0e5668ad096a52d3a5a54b48168d1a903528358167c1a9659b0b390d4919f62ecc5cf0a04132e30bc6808875⟩,
⟨1612,0x1258380162079,17,0x78c0ea64120919857f0b242ed02f0912c0af835246a3967c1a9633ec5cf0646⟩,
⟨1659,0x1ac9cdd65dc3300d805c02dc14009c04c82000c204101b80c004001a,14,0x253046f20c6178c2eb90b90b961fe4a9695542d4a5a74b4a967f⟩,
⟨1014,0x7002c40f2059,43,0x3fcc1fb067b0a3215b85cd96a52d3a5a546a395ca1a8a2498510967f0ff80fdc1e0904c0ece4c4c43a88d029662810b48168d14381ac06178d012cfc59f4b3e0d4b19f62e7891a864614464eac3260997⟩,
⟨1014,0x380162079,43,0x2b58a1b8ae317884df820808e311c823981fb03c10ece4c4c468123520984bc897f94b327561930a0a864610ea33f4b47968c29e8561cb52969d2d2a5a40b4686b02cd8352467d8b9e1408265c6178d01⟩,
⟨1015,0x3c01c0079,53,0x7a9073c0da43150251049820ac411044008b40ec016f8f5824b21d4cb3f877d2626146433e0c380aaa33fc6580c8a1a0033f4b4714f42d36544caaa15872b345a94b4e96952d205a346a506b02cf8352caf88d4919f62e784930a04132e30bc68083f6⟩,
⟨1040,0x1258380150079,45,0xf420f6a1f188080f710f18190c31704db0afe15b85cd8753107e16842c9059917681784515112c0af833f4aaa15872d4a5a74b4a96902d1a1ac0b3e0d4b2b943514ae98d4819f62ecc5cf09261408265c6178d01⟩,
⟨1365,0xe006081e4036011,26,0x22e13c10b2e34842d705a82b545a94b4e86b02ca8352467d8b9e1408265c61783f6282a0fdcb4a94f42d205a346808cfd⟩,
⟨1606,0x6b273759770e006602000d806082dc1600a004c82000c204101b80c004001a,3,0x19ec4829316⟩,
⟨1612,0x33759770a00304142099040010406e030,3,0x1fe486e10d8⟩,
⟨1365,0x337424a07001e40b2030,40,0x8aa2b5833989fb0c8c19ec32615542d4a5a74b4a96902d1a1ac0b038d492b943514502099707ec234098b131329662e6c2aa83d30a3215b86178d012cf8352c5d98b9e2cfe0fdc67d93ab⟩,
⟨979,0x19ba07002a00f2059,43,0x19d022e087910f6220c46e8435108621142aa83d30a3215b8ac396a52d3a1ac0b2a0d492cfc59f4b3e0d4b19f62ecc5cf0a04132e30bc1fb141507ee5a54a7a16902d1a340467e93ab11a052cc208167f⟩,
⟨1365,0x12503800f2058,31,0x2c2c9fe0b1325d219dc5c408e311c82398b47968c2d3a1ac0b2a0d4919f62e785020997185e0fd8a0a83f72d2a53d0b48168d1a0233f446814b3⟩,
⟨979,0x380150079,40,0x16764ba433a0d271a4221e443d88d810fc220c41c88450ff80f4c2aa931311a052cc9d584102b0e5a94b4e86b02ca8352467d8b9e1408265c61783f6282a0fdcb4a94f42d205a346808cfd⟩,
⟨1040,0x92c1c0079,31,0x33f026d857f0adc16482cc85e1225815f0ac396a52d3a3524358167c1a9633ec5cf0a04132e30bc1fb141507ee5a54a7a16902d1a340467e83d3⟩,
⟨1606,0x11603a01820bd05d02dc1600a9,5,0x127a238c4a6c8f495f1⟩,
⟨1612,0xfc07001e406000d,40,0x6d21ecc4ff0bbd19a8191469095aa2d4a5a743580a04132e2340b3f851921e44c4ca59941507ee5a5467e83f629e85a40b46924527560f4caf88d490adc15542080c2f1a0259f06a58cfb⟩,
⟨1651,0x3801a2079,20,0xcce2c2c56b13fc27f433f4ac396a52d3a5a54b48168d0d6033ec5cf0a04132e30bc68083f7⟩,
⟨1659,0x800380174079,41,0xd2726e8194897412e708b8561cad816a52d3a351c3581654173c28104cb88d007603d6098994b307ec50541fb969529e85a40b468d4a2be235242b70555082030bc6808cfd1a9633ec1e98673⟩,
⟨1659,0x380174079,27,0x34844fd13c1143e19ec323169d1a9233ec5cf099707ec50541fb969529e85a40b468d0119fa49149d583d3262652cc2080673⟩,
⟨1612,0x7001e40a0030,42,0x976064c1a4e0930329168e2a26561cad816a52d3a1ac0b2a0b9e1408265c46802df07603d6098994b307ec50541fb969529e85a40b468d4a2be235242b70555082030bc6808cfd1a9633ec1e98673⟩,
⟨1618,0x4041c0079,20,0x1a4227e89e08a1f2d3a5a54b48168d1a022e784cb83f607ee49141e9867326f219ec9d58410⟩,
⟨979,0x1c0079,31,0x193022e08580ca419ec1d80f580adc4c4c2aa94b3275610401e9941507ee0fd84cb96542be235286a48d4b19f630bc67e969529e85a40b468d01⟩,
⟨1014,0x337426612584001ae0d006082dc10e0790388144030011,31,0x53089d7115b265859a4728966217f458f0b1d917518061448a220bee15ac2c2c231045608b05a34886912c0a0c3100680851b07a63c0867e8e59⟩,
⟨1015,0x496100078035c1820b1054021c10007901b0080030011,40,0x18a42adc69087cd0f961f4038c80b8105620881fb072511a0544cacd073912801454278875319605a6cb47167e0a3444341e98cfd0188003043a95432d4a5a74b4a8c8a2d205a346808d00⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨1040,0x690b3a21ce0e607281e00ee06f03681a00cd06302c415008e04001e40da0650260080022005,31,0x2c0ca11045815903ec005c14380e381c5c6908c8e0f9a3180a89959a07a632286800cb02d365a3806208752a865a94b4e96952d205a346809688⟩,
⟨1040,0x49610007803a41820b1054021c10007902a8080030011,62,0xd901ba08203758b0e10b02c42585cb1e163b28fa3064a6988fc19ae31a00f6018511a4245047b08d507ee1ce4781094028ca146c28a84f10a3014183a980c400183330b47968c29e85a70aa195a12d4a5a7443a8c4016da2dac6450d0019605a6cb4a96902d1a5a38b3f051a221a0f4c67e8d01⟩,
⟨1040,0x24b08003c01d20c105882a010007902a8080030011,17,0x2c605581d4cb3f85192cf8352c20816902d1a44341e98cfd1a0221d418d057c⟩,
⟨1365,0x337424b08003501820b103c81a0030010,25,0xbcf2ba858ec93d927a208a4108820105507c0519428c851b0a2a1460283167f2d205a348868cfd1a0244b062003d3⟩,
⟨1612,0x1a42cdd892c2000fd07b03b01b80d806a03401820b1057029810e07903880d8030010,23,0x22e88c915fd1cb20f3cb2014651f18307828b8fb007a00f8094010502d205a348868cfd1a0231001e988ca⟩,
⟨1612,0x24b08003c01b00c1058821c10007902a80a4030010,56,0x2cd25288afc9147115425003261316287023286908c8e02b81fcc63001b20fac31489fc87110e262b583678067026606140a8800c1998550c2be112c19605a6cb47167e0a3444341e98cfd0aaa2db4156087519ae24503bc95a12d4a5a74b4a8c8a2d205a346808d00⟩,
⟨1040,0x92c2000f007483041620a804001e40b4020,40,0x17a040a882a85140a2e574cb1d83b22cf835286a40d451a9619305cd89170ef21d4c2aa84102d1c443467e912c18800f4c5b68b530ae45a3cb4615a12d4a5a74b4a8c8a2d205a346808d00⟩,
⟨1618,0x12584041e00c103c8144060011,19,0x34342308434188032c0b4d968e277c4efc46808f907a65a74b4a8c8a2d205a346808d00⟩,
⟨1618,0x337424b08083c01820b104001e40aa018,39,0x316036f891400ce0544156077900181d1c6a583e02cf8146428a967f2b425a94b3f051a221a33f46908652104e349c9df969d191434009df03d319605a6cb4a96902d1a5a386808875⟩,
⟨1618,0x24b08083c01820b105402000f205a,30,0x36f86e418b028e048a09170ef21d4c3290d271a424efc9df03d316a632c0b4d968e0ae45a3cb4615a12d4a5a74b4a8c8a2d205a346808d00⟩,
⟨1651,0x34859d107e03c015008003c8140060028,20,0xfe01c5c62907d0103e20ac411159a2d4a32286800cb02d365a38690969d2d2a5a40b468d01⟩,
⟨1659,0x19ba12584001f80f006b83401820a804001e40880300108060028011,36,0x7ec1c9446808d302ac1ba000c035d05a419cc6908c8a1a0032c0b4d968e2cfc14684a0051509e203100060d4b0d9244341e98cfd08ce550cb52969d2d2a5a40b468d01⟩,
⟨1014,0xcdd092c2000f006a03401820a8050021c10007901b00c0030011,39,0x42c8b1e932e28fa30646938722105620881fb0e590e4a2340acd0c8a1a0032c0b4d968e2cfc14682830c4009e23c08a328518221a0f4c67e80c40018550cb52969d2d2a5a40b468d01⟩,
⟨1659,0xcdd092c3c210007b03c01bc0d706082c415008003c81980ca0440108060028011,44,0xa24395c7c60bfa1f601c7064714380f9a06c833d86cc0a0c3100b440f020e72031043a95432cfc14684a0051509e207b0658169b2d1c322868016a52d3a5a54b48168d0018352c364910d07a633f46808467⟩,
⟨1014,0x19ba12584001e00c105882a010007902a8084030011,49,0x1ba0cf651f460c8cd71a4e245047a88d211ec23541fb0739018803c80060d4b12805194364851509e2146028316a22a865684b52969d10ea31005b68b6b19143400658169b2d2a5a40b46968e2cfc146888683d319fa34043660467⟩,
⟨1014,0x12584001e00c105882a010007902a8084030011,10,0x16302ac0ea60fd8b48168d1a0221d418d057c⟩,
⟨1014,0x24b07803041620a804001e40b4021,41,0xbd020aa145028b95d32c760ec8b3e0d4a1a9035146a5864c1736245c3bc87530aaa0fd8366168e221a33f48960c4007a62db45a985722d1e5a30ad096a52d3a5a5464516902d1a34046800652⟩,
⟨1015,0x337424b08003c01d00c105882a010007902a8080030011,47,0x3c24a3e8c1919ae349c48a073911ea23d846a80c407ee00306a5967c1280519428c851b0a2a13c428c05062cfe5a88aa195a12d4a5a7443a8c4016da2dac6450d0019605a6cb4a96902d1a5a38b3f051a221a0f4c67e8d01⟩,
⟨1015,0x24b08003c01d00c105882a010007902a8080030011,10,0x16302ac0ea60fdcb48168d1a0221d418d057c⟩,
⟨1014,0x12583c01820b105402000f205a,43,0x2f4081510550a28145cae9963b076459f06a50d481a8a352c3260b9b122e1de43a9855507ee10401fb06522d1c443467e912c18800f4c5b68b530ae45a3cb4615a12d4a5a74b4a8c8a2d205a346808d00⟩,
⟨389,0x3c01620a804001e40b4040,80,0x159251104628bfa1cb22330a1c015c1f604a3c6908c8e0f501ef436f81b20ec63148388871315ac1b3c0c281511e04003082a8d4b0768335c51c03e02cf80b1848a091728ca1464b4382ac0ef2145427885180a0c59fc27b072e13bc0fd8b42167e0a3415c8666168f2d18550cad096a52d3a443467e887518800f4c18d057c13c82db45a98c8a1a0032c0b4d96952d205a34b470d01⟩,
⟨1014,0x12587001fe0fd070830416e0a0,3,0x46d09909316⟩,
⟨1015,0x65d83f81c807483941b00d006302f010207903880c0040011,24,0x49e0b7c04004561ec42b589ef938419fa544cb5283d31a52348465a169d2d2a5a40b468d0108ce00306a5967c⟩,
⟨1040,0x34859d108802a01020710368194060028010007c022005,5,0x38d0e2e02343e68b38⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨1015,0x690b3759a3cbb03c01d20d806b83401780a805002040f206002a80c0040011,45,0x6dd037410402f98e5721600558a6a8c5a29840fdcb3496132c7858f4b1d8c192d44544c5b68b6b19143400694967e28fa349c65a8cb02d365a381e98f0219fa03100060d4b2cf8550cb52969d2d2a5a40b468d01⟩,
⟨915,0xcffe6e81fe0fd06c035c1a20c105001e40c003a0180080030011,30,0x75b8408265c0e581c993131616023461313fb1676544cb52969d2d2a5a40b4684670a3451f40060f021a9659f028c910d07a63404b3f8cfd⟩,
⟨915,0xcdd092c1e00c105402040f20550180080030011,59,0x4600289138b17ea4f809f08db629844f187b41481218859a4b098f092c7858f41fb8c19072634a49c90d2119681418620051b12801454278947d1a4e32d4658169b2d1c3c08a32851816da1d50062000c1a9659f028c967f2a865a94b4e96952d205a34b3f051a221a0f4c67e8d01⟩,
⟨1015,0x690b3a22660fe07202000ff07e83a41ca0d806803181780a803c81c40c005c02200c0022005,25,0x3900e2e091c16f8b0d0308020022b0f6218502b589ef938419fa544cab603d30188550cb52969d2d2a5a40b468d01⟩,
⟨1015,0x337426612584001fe0fd07803a41a00bc05882a014007902c8154030011,62,0x5f98fb00a24450872b8c8e273042c00f606dd02ac534ca6a8c7518b453081fb8a380b585a88b52969d10ea15f08960b6b19143400658169b2d2a5a38b3f051a12801454278947d00183c086a5967c0a3259fca328518221a59b8b1d96132c7a59a4b1e0c190a0c33f4b48168d1a0231001e98b6d⟩,
⟨409,0xcdd092c2000ff07e83c01d20d006082c415007902a8084030011,58,0x7d8071c17e61f3464704e0036407b06290586147223dc0cc891a07ee24b0392931307ec5820b200c192b4215f05b68b6b19143400658169b2d1c4e482830c400a3659f828d16881280145427880c40018352cb3e0519221a0f4c67e967f10ea550cb52969d2d2a5a40b468d01⟩,
⟨1015,0x92c1fe0fd07083601ae0c606082dc140087,6,0xb0410b507ec4cb872c947d⟩,
⟨409,0x66e84960f006082c415008103c8154030011,57,0xfd2288053a0a0f8c28271a4f809c20db629844f187b414812cd2584cb1096171e1258f0b1e963b03323064613131307ee0e4c7810d4b28fa59f0a3285190a361460283110d19fa21d462003d316da34a46938cb52724348465a0cb02d365a38b4e96952d205a34680967f⟩,
⟨409,0x337424b07803041620a804081e40b4011,51,0x3b45fd147d1e04003061314652812352c26c04d90d901b24366025d04d2335c1628564093215b42a681992d1e5a30a9015a12d4a443467e8c4007a60c682be0b6d16a632286800d211968349c65a8cb02d365a38b4e96952d205a346808467⟩,
⟨409,0x24b07803041620a804081e40b4011,10,0x16302ac0ea60664b48168d1a0221d418d057c⟩,
⟨915,0x92c2000ff07e83d81d20dc06c03501a00bc050025810e079,22,0x8ac946529522fe8a698f0329844e20a3516692cdc58f0b1d8c1e19fa53d0b48168d1a0244b062003d3⟩,
⟨305,0xcdd092c1820a103c8160032005,10,0x98902c2a405a94b4e96952d205a3468083d3⟩,
⟨915,0x12584001fe0fd07483601a00c1058828010e07903401600aa019,51,0x3e308968fb022b246508a11145191c52a49cc06dd29a63168a61138800c6019ca3516692cdc575412e963c2c76590026c8c1e07265a88b4714f42a4044b06200b6d16d64e482a68cd70ac85684b52969d2d2a5a40076800c09325a3468083d3⟩,
⟨1032,0x19ba125836c1820b103c8160070005,12,0x342412ca9016a52d3a5a54b48168d221a0f4c67e8d01⟩,
⟨915,0x12584001fe0fd06c035c1a00c1058828010e07903401600aa019,19,0x3c241c98c1e19fa310066b85642b425a94b4e96952d2003b400604992d1a3404a3e83d3⟩,
⟨305,0x19ba12584001fe0fd06082c410e07903401600aa019,18,0x613131307260fdc781146528121020098800c19fa5a40b468d0118800f4c5b6854d⟩,
⟨915,0xcdd092c2000ff07e83c01820b105401e40b4010,25,0xc1920544154a04963b078235106a281310a7e15b42aa8cfd2d1e5a3043a8c4007a62db45a98c8a2d205a346808d00⟩,
⟨1032,0xcdd81e40e203a01b80c0052005,13,0x7d60da4057068015432d4a5a74b4a96902d1a3404b400151⟩,
⟨361,0x24b08003fc1fa0d4068030416e0a003c80c0052005,15,0x5a46048c1f2c7e51a8b03960407ec53d0b48168d1a0244b062003d3⟩,
⟨1040,0x4960e106082840e2010,2,0x1e8102c⟩,
⟨361,0x66ec4960c105002040f207102a80c0052005,26,0xb48c2611942340204047102a203c867e96a50af831001e98b6d16d634a46908cb41a4e32d4b4e96952d205a346808779⟩,
⟨361,0x12583c01820b105402040f205a,40,0x2812306482a85172c760ec8b3e0d451a9600300b4841005e81d4c1c98199221a33f443a8c4007a60c682be0b6d16a632286800d291a4232d06938cb519605a6cb47169d2d2a5a40b468d01⟩,
⟨409,0x30015007902000c0022005,18,0x39700e201883400b47968c2a40550cb52969d2d2a5a40b46910d07a633f468089e4⟩,
⟨730,0x2000ff07e83c01a80d006002a014008703c8100060018,62,0x8c08e571cb24a3c9cc10b00f7a534ca6a8763298431749ef82da0d9e3d88798815105581de4b09966e2c043c08a3e872e2c7a58ecb2003e02d0e5194b3f0505075e146427b05150a30141828d0ccc2d445a38aa196a52d3a5a548868cfd188027901e98c8a2d205a346808d002cfe27780cc800c⟩,
⟨730,0x10007f83f41e00d006002a014008703c8168080030,54,0x9ea93df1e343d8889696132c165754ae28e571bac58f4b200f6717f43068781147d281251e07bf81e4293e4e00b3d0cd70e5c03b42b2053f0ada0b68b47968c2a405684b52969d2d2a443467e912c188027901e98b6d19143400079000c16a65a40b468d01⟩,
⟨915,0x7803001500a103c8100060010,8,0xe5c14fc1f283b41a020f4c4f209de⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨730,0x4001fe0fd078030015008703c8168080030,33,0x56411ee146446801ec07c030989fc905505b40e4c0cc800c2b425a94b4e910d19fa31004f203d316a632286800cb02d365a54b48168d2d1c3404b3f89de⟩,
⟨361,0x1e00b105401e40b4040,34,0x60c903020aa5024b1d88052cf835106a28d4b05b427780b48d271a4232d465a0d29030a33f4b4e8875188027901e98b6d16a632c0b4d96952d205a34b470d01⟩,
⟨730,0x19ba125834015c0ac054821c0f2018,12,0x24f63bc828a85180a0c5a40b46910d19fa340462003d3⟩,
⟨915,0x24b08003501a00c105882a410e08003c81c40d0018,39,0x4e64649147d105610cc231166e08cc58441f00da828ca50248a385140b6e45143ac02da19985a3888688750af844b062003d30f484964a7a16952d205a346809037243648746df8cfd⟩,
⟨1032,0x1e00d104001e4060005,20,0x162a07b0585882b27f24fec59d8cfd2d4a5a741e98c8a1a0032c0b4d96952d205a34b470d01⟩,
⟨915,0x4960f006a03041620a904382000f2018,34,0x231081e07c023408a38514277e4ef847c875807260b68204000c2d3a443467e8875225831001e98c8a1a0032c0b4d96952d205a34b470d010f4840dc90d921d⟩,
⟨915,0x12583c01820b105482000f205a,25,0x51424f459f06a48d4b072615c8b47968c2b425a94b4e9695221a0f4c67e8b6d16a63228b48168d1a02340090d921d⟩,
⟨495,0x19ba12583c41820b105401e4030005,10,0xf785152cfe4130b3f051a221a0f4c67e8d01⟩,
⟨195,0x12583c41820b105401e4030005,18,0x1f000c30a281ce897a01ef1a003330b4a96902d1a44341e98cfd1a0221d465e904c⟩,
⟨389,0x3041620a804001e40b4040,33,0x3e022ba026c2d985b50d8e1ce83a901e40a8415b4061800c2098265865e81851a005a3cb4615202d4a5a74b4a96902d1a44341e98cfd1a0215f089609e4⟩,
⟨389,0x1820b104001e40b4040,4,0x72648d40c289e4⟩,
⟨195,0x1820b105401e40b4040,35,0xf808ae809b0b6616d4363873a0ea4079029e856d0a9a030c006104c132c32f40b48d002d1e5a30a9016a52d3a5a54b48168d221a0f4c67e8d0110ea15f089609e4⟩,
⟨495,0xcdd092c1fe0fd06a030415c0ac054821c0f2018,16,0x7ee4c4c7810c2628ca0b6828d85180a0c5a40b46910d19fa340462003d3⟩,
⟨495,0x92c2000ff07e83501820b1054821c0f2018,52,0x18ea53080f6107c287058488478f671b50369c613046628fa3c081f014652812451c2d991430a2816dc3ac01ef2d4a5a74886857c225831001e987a424b253d09229037243648746450d00196048d4b4d96952d205a34b470d01272400306df8cfd⟩,
⟨305,0x49610007f83f41820b1054821c0f205a,42,0x6130f6708cc51f478103cf28ca50242d985b50b6e1d6007681310ada07bc0790dbf00185a3cb46057c225831001e98b6d16a61e9092c94f419fa40dc6450d00196048d4b4d96952d205a34b470d01⟩,
⟨195,0xc105881e40b4040,47,0xb1413484990ada15341e806cc0a2846cc93d16072cf835246a581311a4e348465a8cb41960487490d9037248a48d40618d29030a3400b47168f2d185a6ca9016a52d3a5a5488683d319fa0c682be09e416a65a40b468d01⟩,
⟨305,0xcdd092c1e20b104381e4030010,17,0x104917c80f801d785150a301464b4a96902d1a44346808c402cfe50001e98cfd⟩,
⟨389,0x7883001620a803c8160080028,18,0x39481e412b44e0039715202d4a5a74b4a96902d1a44341e98cfd1a0227900060996⟩,
⟨305,0xb105401e40b4040,19,0x14f40c2856d0a9a04c40cc800c132c05a468016902d1a5a3cb460d0110ea27904ef00c3⟩,
⟨361,0x19a4125878033410007f03a01b00d7068031817408804001e40e20680180060022005,29,0x5d801483484270143817881b306018f671808511056b0b0b031e10c86938ccc2a5a5a94b4e96952d205a348868cfd1a0244b062003d3⟩,
⟨361,0x337424b0f006682000e8068031811008003c81c40d00550180060022005,36,0x1228335c49290b0014842f427005121788300c7b386cc28fa30640b4952d2b425a94b4e9695225859fc28a94650a304434b48168d16da58447b4050618800f4c67e8d01⟩,
⟨389,0x34819fd10e83f81bc0d806b821c0f2077,16,0x1cb2233085808fc19ae3400b47968c29e85a70b4a96902d1a34047810cfd⟩,
⟨389,0xd2067f443a1a807f03601ae0a904382000f20710340154060011,25,0x132c2160530872c8d971198235448a018528882c2c21915a12d4a5a741e9925929e85a54b48168d1a0236fc7810cfd⟩,
⟨399,0x12588742020ff06c035c1a008704001e40e206802a80e0060011,29,0xad829d44c4c5818e591bac2c2c58690b008b0335c40109142b423c0867e9621295410c469094b907a65668b52969d2d2a5a40b468d01⟩,
⟨361,0x2c410e08003c8168080018,55,0x230c7a8132e1d88233046a892e031e06140b495d52c2249407790f5e1ed010206580c8a1e040f8091b968428ca40e8b3f05180a0c146427b051a1a005a38b4d910d10ea44b062009e407a62db45a9967f13bc030c92c94f42d2a5a40b468d01001836fc67e8131⟩,
⟨361,0x16208704001e40b4040,42,0x1f0009b13b81b1c499847125020790375121c243c40e46290917123015c82b6854d02d23400b47968c2a405684b52969d2d2a44341e98cfd0af827905b589de018604c4079000c16a65a40b468d01⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨119,0x68030015208704081e40e205502000c0030011,72,0x73a1bc046607130f50023444382170426061022b007700fc3f8885e8ad6172c28e049484e00a2450e00768bc40d98300c7b38c141ebc4940779168e2a2654b4aa6156c2d4a44b0b3f925929e836fc00780f2001834a427b0506188013c4b42167e0a343c086908cb428fa349c65a969d2d2a519428c09e4221a33f44ef16902d1a34045b683d3⟩,
⟨119,0x16208703c8168080018,55,0x48fc85a8c5a265c396462e931303d830989fc807728fa349c6908cb5196832c06450f02246e51941f0103a2cfc1460283051909ec146868016a22d1c5a6cb52969d221a21d462009e407a62db45a9967f13bc030c92c813129e85a54b48168d1a0233f40060169⟩,
⟨389,0x19ba12584001fe0fd05481e40ee05800c8050022005,24,0x184c305026c06cc2812097404c809e058a5480b52969d18800f4c18d057c24b253d0b4a96902d1a340467e854d⟩,
⟨399,0x10007f83701b40d406802a40f2060,13,0x147d18544940a32940907a64964a7a16952d205a346808cfd⟩,
⟨409,0x1b60c005882a4080010,4,0x12b00f204f209de⟩,
⟨361,0x1e00b104381e40b4040,43,0x23dc46801ec184c4fe40c78199030a03b46938919122c15906580c8a19fa5a38b4d95a12d4a5a74b4a8c4013c80f4c5b689de018604c4079000c16a634a40b4854d0ada01dcb47968c1a005a40b468d01⟩,
⟨119,0xb104381e40b4040,35,0xf8004d89dc0d8e49ec5f201a12438487881c940002d215b42a680771b7e0030680168f2d185480b52969d2d2a5a40b46910d19fa340462009e407a627780618131⟩,
⟨119,0x5881e40b4040,38,0x162826907be1b2481d04990ada1534499967e0a3225644ee167d2cf8352c03b81312cfe27780618b531a005a3cb4615202d4a5a74b4a96902d1a44341e98cfd1a020c682be09e4⟩,
⟨155,0x3041620a803c8100030005,13,0xfc0a0044341e98cfd1a0217842c905a100ee15f089609e4⟩,
⟨195,0x92c1fc08003d01e40e206802f00c0022005,15,0x234047a8461178c064069396a22d1c56c0b52969d2d2a5a40b468d01⟩,
⟨252,0x92c1f80f005402000f205b01c00c0050011,23,0x1184468067311a22ed42d809400b7c1d4c2f085920b4215f08960c8a1a0032c0b4d96952d205a34b470d01⟩,
⟨305,0x67444960ff07e83601a80d006082a014008704001e80f207103401500740300140050022008,35,0x1fb85868029157828f80e98c5a275c20ac411019208c24c4c1fb96692c783c0860c8b5c19fa5a88b47159a2d4a5a74b4a96902d1a3404620000c1a504efc1e98d25⟩,
⟨252,0x4960f006082a010e08003c816c0700300140050022008,46,0x4110461191c4c4c9c583f62cd25820b1e164028ea33f85ed8131272403f09df80c308105668b52969d18802d945da85ae0b6016842be112c28122ecc67e800c17621d4c1e98c8a1a0032c0b4d96952d205a34b470d01⟩,
⟨305,0x337426612584001fe0fd07083741b00d7068030410e05b,10,0x6ec144017ea395c6140bb0287046006200bb1⟩,
⟨361,0x34df9ba12587842000ff07e83a41bc0dc06c035c18c0bc058828010e05b,17,0xf8c1f604a605d811421cae4e6085814d3290253089c4112c2cdc58ecb34963c⟩,
⟨305,0x33741e108003fc1fa0d4068030416208703c8140080011,41,0x138401ac530852094811dfe3c240b481311e0451a85ae14f42ad85a94b4e969516ca16b42d4857c28122ecc67e96902d1a340400613922c2658f4b34963c26260fd8b041640176201dc4f203d3⟩,
⟨305,0xcdd04001fe0fd07803401820b104381e4080011,41,0x109b139841fc8a101ee253032389c5947519fc04c4230931307ec59a4b04163c2c7a58ecb200bdb225831002d8057c28122ecc67e800c17620f4c03b89e419605a6cb4a96902d1a5a386809392⟩,
⟨155,0x1820b1054021c0f2040,58,0x38a87cb072020841c58b1518ba2b580f60b0b27f24fec59d81311a4e348465a8cb41a5203f016283e0196032283a387520b7c1cd83a980ee0a7a153404d800c1a0033f4b47169b2b345a94b4e96952d205a3468083d310ea0c682f08bb50b5c16a42c905a100ee15f089609e4⟩,
⟨252,0xb105402180f2040,16,0x175032c0b3e09961a965a38b4d96952d205a3488683d319fa34044f20077⟩,
⟨155,0x5882a00f2040,20,0x132024c00d3009b001803f05c316902d1a44341e98cfd1a022d945da85a100ee15f089609e4⟩,
⟨252,0x12583c01820ae05602a410e08003c816c060011,51,0x1f5c9d708020170064823086cc08cc1534b3491b30b7c1408b09127b2c104efc6d40ef201861020a89959a2d4a5a7488685e10b5c16c02c905a10af844b0a048bb307a64964a7a124519143400658169b2d2a5a40b46968e1a0200306df8cfd⟩,
⟨305,0x19ba06082c40f2040,42,0x1fb13132c0c309893c81310b7c2ec467e8c4007a617842c9112c0af834a46908cb41a4e32d407e0d4b2cf80f8081b87360f48487490d807713c821d4658123501365a6cb47169d2d2a5a40b468d01⟩,
⟨252,0x6082c40f2040,66,0xa1c00d6031e02249c3024c2cd21b30b090c141b500b142308c26228e1408233075802624e486938d21196a32d069480fc1b7e00306a5967c07c032c039b121d243640dc91a968e2d36544cab616a52d3a443443a912c18800c682d805ad0b5215f04f21409176601dc1e987a424b2026ca7a16952d205a346808cfd⟩,
⟨305,0x4960fc04001e40e206802d80e0060011,10,0x23088d010042344b4a96902d1a34042d8057c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨361,0x5882000f2040,70,0x3d4007f01700930230931309a6096c3660c14297204c4b0895f21b503bc806184082d44544ca90159a2d4a5a7443a8c400b5c16c0a048bb324b253d02a68c8a1a0032c091b969b2d2a5a386df82c507c040e8499898f170c5a40b468b650b4244b05da809b063415f0077000c1a9659f05da050313bc03f04f20077221a0f4c67e8d01⟩,
⟨389,0x6eaf3a226606001f80f807a03881000740300100044010005,12,0x161a0e4055e07a8010001fc046824c08c2544cb5289e4⟩,
⟨389,0x6802c40f2040,68,0x250247787f38f50042e48e47621313030a136412d86cc2be4305077915202d4a21d462005b028122ecc92c94f40a9a36fc16283e020740c6800780ee0018352cb3e0bb40a06277888683d319fa34a46908cb41a4e32d40b48cb0246e24cc4c78b8616ca03f02d0857c2258026c5da807713c85a6cb47169d2d2a5a40b468d01⟩,
⟨119,0x2c40f2040,68,0x249c323891f8ebf104231687620a41162a317498980d603d82c2c61313f927f62cec0c28d271a4232d465a0169001832c064503e01a9648dc81d167c12662ed04c789de01f8496404d94090b4216a42d68bb516ca2ecc03b8c40225815f04f20d0019fa5a88b4714f4170c5a6cab6159a2d4a5a74b4a96902d1a34041e98875⟩,
⟨155,0x132079,4,0x221a340467e83d3⟩,
⟨252,0x23406102d00e8042019,6,0x2bf057c13c814902940537⟩,
⟨361,0x668817c0b704f82680c2021,18,0x7df15dc2b94379c6e9051a0b980f8029b85d3082a4eac4f2112c2cfa395835806cc⟩,
⟨389,0xf2049,2,0x5540cfd⟩,
⟨494,0x3f81e40e2037,23,0x16bc5a98c6f122823d447d8cb511aa15f063c0c7b2b605684b52969d2d2a5a88b48168e19985a341e98d01⟩,
⟨495,0x7f03c81c40b0038,8,0x123a32d463d96952d203330b468d01⟩,
⟨730,0x8003c81d80e2058,10,0x5c38c7b2b425a94b4e96952d203330b468d01⟩,
⟨915,0xf206701800bc052024,11,0x1b3c37d079a0ef2550cb52969d2d2a5a40b468d01⟩,
⟨968,0x3c80c0052008,12,0x54e31e03cd07792a865a94b4e96952d205a341e98d01⟩,
⟨1015,0x1e6079,4,0x29e85a40b468d01⟩,
⟨1235,0xf2057,4,0x170c5a40b468d01⟩,
⟨1280,0x3c00f2070,7,0x32c0b4d96952d205a38b468d01⟩,
⟨1285,0xf20580100064022005,10,0x1d005b0a9a5480b52969d2d2a5a40b468d01⟩,
⟨1365,0x7903b01a00aa019,11,0x24682b18b6b0a9a5684b52969d2d2a5a40b468d01⟩,
⟨1380,0x1e40b4054,4,0x16a65a40b468d01⟩,
⟨1612,0xf007683140f2005,16,0x366318c62d13e01482322864716a52d3a5a54b5116902d1c5a346808d00⟩,
⟨1618,0x9280f2068,2,0x63c03d3⟩,
⟨1651,0x1e008003c81680b0038,12,0x12362dac5a98c8a2b425a94b4e96952d205a346808d00⟩,
⟨1659,0x10007903401680b0038,10,0x48d8b6b16a65684b52969d2d2a5a40b468d01⟩,
⟨1770,0xc105d02c4122028,17,0x770ab01cec418051a2d2059f8b46874e0e90352493d10372080410880b8875⟩,
⟨1826,0xcbb092c28011004801040700300100074010005,33,0xab414722f0051b0012067a0548595030e01480e74a94157c2a0e542ca840245049807cc03f03e00c5a18b807785880bc217442eb800f14540c68896057c⟩,
⟨1833,0x33740a904c82240e2031,15,0x10ec1ef89592cfe4eac87e8c2f10cc59f8b3e967c1a963dc06dd8c38⟩,
⟨1846,0xd9182000e40710360140092030,5,0x82215325668b52969d⟩,
⟨674,0x38819c07c03801780a401c008,7,0xdf8a9e82a20df41fc03b2878f⟩,
⟨1849,0x36a1b23cff67441520a50248050022005,11,0x1ef403f8018036c31688ef11e00dd85a94b4e82d3⟩,
⟨1863,0xda76c843500c905c02c0152087,6,0xa620ec51dbc3d4c92e0dbf⟩,
⟨1864,0x9281e40d806482a4122086,11,0x52cc9898f5824b034dcaf88d4a1a9240dc9d58f74⟩,
⟨1895,0x34d81a807402e8152091,5,0xf5b1b701d306a687a4⟩,
⟨1917,0x1a6ece886a01d00ba0548280110040,10,0x4e2160723d235247ad0f511b1048c492289df⟩,
⟨2044,0x6b243f010006d0360152078,6,0x92f0cbf19e83340a7a1695⟩,
⟨2150,0x4001f20f40648280132094,8,0x268253bc99d966020d441a488490fa⟩,
⟨2174,0x19908003e41d00d806482e0110087,3,0x367cb3015ce⟩,
⟨566,0x2a00f2061,62,0x8a18fed0ea422f88d393162324335c48f87250be645a48b784a6094413641348274047008d82e582c505dc0f7c2b705570a3259fc3a9831b27781e6864106b0124c33e8b0395fc2cf859f86a38d491a9630e863c0efe275627906208c402b425480b52969d2d2a5a40b4683f701360f4c6808d00⟩,
⟨1874,0x3c00f2061,8,0x190431e062016902d1a0fdc1e98d01⟩,
⟨2257,0x3538079,2,0xb468d01⟩,
⟨2258,0x1ac7078030416e0a903801840b2037,7,0x3278b49124a17360f4c620890f⟩,
⟨2259,0x7c8304152059,2,0x5cd924a⟩,
⟨2264,0x35eda6f03e8184092005,7,0x2ed80e316a52d3a5a54b48168d⟩,
⟨2269,0x69bc4960800388184092008,15,0x9082d50b922b0e5a94b4e96952d205a34620031a0af829fc5540c38⟩,
⟨2268,0x6c8b58e11907f03f010007101b80b8058005,7,0xc2846e151a199c5a68b490070⟩,
⟨2275,0xf105882a40c2021,19,0x310835e0cf419b25a54b48168d24f81ae835c06b00d7c0f4c62013ab243c487081c9235⟩,
⟨2276,0x66ec102061,10,0x62009e414080f4c67a0c422d2a5a40b469682⟩,
⟨2278,0x1fe0f907882dc152081,24,0x295245648ab146327d8480ca6b1209297e51d0a689362267049049b096732cc248e8694912c275649b89261246⟩,
⟨1698,0x6082c4150079,56,0x28c64f749f68f651838307c7b40c1e173608e016285192cfe1a8869603c106361ce882614002c765844ae515b42cf81e6863d8c8a191235286a28d4b2626234063c0efe186a288450e0a251454340067e83d301360fdc6660d012a405a94b4e96952d20234403b8236⟩,
⟨1850,0xb105401e40e206802c8060022005,34,0x2fe871709b81f1805286430c84250034f0b9a01c203342338d002a5a550c896059c14185550b52969d2d2a5a40468857c2756249803b86a210ea59f828d009b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨2285,0xcdd668c1f80d806b834019a0c0058822010e07903a01c40b8059,37,0x10b32c28395c7b1119c0be64f44693858c18b426303ff09f813fe25b8690863a2aa856a8b52969d10ea24982be13ab1418335c50580772d445a3868096952d2023447810cfd⟩,
⟨2293,0x334810007f03f41d80da06b834019a0ba05882a014009104001e40ee018,35,0x401485004e0271616144b987fe0c86263068294a22cd25988aed963c2c76590060d009b2aa85a9443a892600ee08d82be13ab0d4450e01e98d272d3a5a54b4808d1⟩,
⟨2297,0xcdd030016207f03c81c4040018,18,0x26e060c0bae190c321009b2aa85a94b4e96952d20234443a857c22584eac5060077⟩,
⟨2327,0x3d81d80e106e03681b00d7068033418c0c005d02dc1620a605002741220880438180098036,9,0x12b411742314afe0ac91aa82fe872c8fa2⟩,
⟨2333,0x23007603701b40d8068028011808804381e40c004c,13,0xda32844307456416402c405868b0b0cfd07a65a4056b08d1⟩,
⟨2345,0x6eb04041fa0fb06f835c0fe07b03c81dc0b2055,3,0x34285b183d3⟩,
⟨2444,0xcd209982020fd07603681b00d005882a0140091044021c10007f03d81e40ee05902a8130042018,38,0x6858b6412522b60a200bfa1baa375878715c5123a3e8827005850ffc263004d95542d4a5a74b4a8875124c01dc11b057c27561a8866b8f0228ca5a405b68cfd28700f4c56b08d1⟩,
⟨400,0xcdd03f81b00d005882a010e07903881a00aa018,70,0x72b87b717f42608a220b2c16742cdc55d0190131823e447a87cd191c06cc4680c5811f8349c1fb968f2d185a84b4d95b0046c335c51c0b9a1a000ed01f005191e0450e047694650a304eac5b683af2cfe33f439d0b610a34026c48d89262b425a94b4e86a207a62b580c70a0b16d65a88b470a0c00ee003043a96952d20333068088d1⟩,
⟨400,0x66e81b00d005882a010e07903881a00aa018,52,0x1e341448ae28e571bac59005fd0c1a28fa52e40c8143811da3c081f01465075e146428c03b42cfe33f41e9823627561a885b68cd70a34026c5b08ad6031c282cb51168e10ea3330680873a12362dac4930a0c00ee5684b52969d2d2a5a40468800c⟩,
⟨2293,0x26607b03b01b80da06c03501a00c605b82c415c0a8053028012208804381e4098036,20,0x2ba844b44628917228e2b60a20144423362fe872c946507a65a4011b112c27561a8856b08d1⟩,
⟨2293,0x13303d81d80dc06c03501a00c605b82c415c0a8053028012208804381e4098036,18,0x5640fa42c3849ecb1e164022a216dc60408f507a608d82be112c27561a8856b08d1⟩,
⟨400,0x1e00b1054021c0f205a,83,0x3eb848e927609be0f4828a15f72be60f807fe08f50b0a1b30a1c07fe0c8623286470d210e0605703f981b313f03c0c3eb0c5218d41c4438982df0d9e1df814c01510ea6064039d167e15ac28e028d018e19ae10202ce0a18123615c85058a0c191432c06800cfd07a6026c666168f2d185a88b470d012d36550caaa15a12d4a5a74b4a969011a221d44930077046c15f09d586a200182db45b58564⟩,
⟨1850,0x7883681740b1048821c0f2060,7,0x41245ea8cfd07ee5a404688cbd⟩,
⟨2293,0xcdd02c415008003c80a0040018,26,0x2fe84dc0e2e175c3e306430c5c5550b52969d2d2a5a404688875124c01dc2be112c2cfc14684a0051509e24eac351009b⟩,
⟨2293,0x66e81620a804381e40b4018,54,0x8bf84e029801c88a40966905be3c24b1e0f67289a51f46938a1411ea0254324863d019a1a781f0073a1e04519428c85180a2a141804d83f72a2654b4aaa16a52d3a5a54b4808d110ea249803b823627561a880060b6d0ac8505c6809400032033f41e9967f⟩,
⟨2293,0x33740b1054021c0f205a,48,0xc86183050a05f31a4e466ca3e8f671e0403b4a32940905be192431e81a104d206b029c056d0aac23d4680009b2d1e5a30a9015542d4a5a74b4a969011a221d4493007727561a885b680f20ac80030a0b8d012800064067e83d3⟩,
⟨2331,0x1620a804382000f205a,69,0x112f28504600a1c1440183c304c97f14491a4258f88ff95d512dc1b30b0a16112c2c1ff83218f680e063c0c3eb0c6a0e241c4466b8b9b1242246cb51168e2aa8568411b112c16da505ca00019019fa0f4c23880f20af84eac3510b6b0ac80b7c1e407130d9e21d40a8800c0f341d4c47a8d012a865a94b4e96952d2023444930077⟩,
⟨2444,0x49610007f83f41e20d405d822010e079,25,0x14c9271c4e689cc96692cdc5848b08947d1b505194a0491470b6e45148a2169011a215f089614171a02500067e83d3⟩,
⟨2454,0x1a42cdd83c4162091,3,0x4a008219041⟩,
⟨2455,0x197712584001fe0fd07403601a80d0044021c0f2060020806002800c,25,0x32b0bae1b3026f8c1923002f10b1f0f672c2836a0680952d2d4a5a74b4a8f0219fa51f4a32851701365a4046883d3⟩,
⟨400,0xb1054021c0f205a,47,0x50244cb851707c026584a0098c1a4e348450a0a131a52246c02d02df08e214f41e400c402a21d4c47a9400282e06400790b6b16da159067e8d0107a6026caa196a52d3a5a54b4808d110ea249803b82360af84eac351000c⟩,
⟨2293,0xf005882a010e079,46,0x3eb07030e22190c32383ab2a6e55ec27c86cf0ef8054407087530a0615485060c8a1960340004d81852d445a38680969b2a865550b52969d2d2a5a404688875124c01dc11b000c0bc216842c90190225815f09d586a2⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨2331,0x33740b1054021c100079,70,0xb1f9654289a5138a23944b2870510056b0ad90100349c12287ea073a4aa038b871c09a81f18321862e2a2655505da94091766505ca000cfd296a23d469085a82b540f4c29e88752d1025002df05920bc21684896025b058a0f805da031a0af82498077000c2a405a94b4e96952d20234429c05560a064eac3510190013601dc6800d01⟩,
⟨2554,0x24b0e484001fe0fd06c03501a009604381e80f20540180080022008,27,0x2c341258d0601004c4c56b132e287042c0a268f0228d42d7067e83d307ee544cb52969d2d2a5a40468800c2c225848b1f1614⟩,
⟨2554,0xcdd092c39210007f83f41d00d004b021c0f206002d80c0040011,34,0x400ad604963ab85858bb0288e44f8a268c1e28e251d44fd163e2c28544cb52969d2d2a44b00060b650b6050245d983d32d20234467e82c50a06026c18d057c⟩,
⟨2555,0x4960ff07e83c41b80d806b82f010e079,18,0xa601389290259a4784963c289a0fdcb4a969011a2505c680940019fa52d4a3e83d3⟩,
⟨2564,0xdeb830009a04402080e006002f0100064022005,12,0xc5a0e74374824501380200a899554058a0c682be13ab⟩,
⟨2331,0x19ba05882a010e079,65,0xb5c13f64f40a1c0ad614084a7838e07c00052290477f89fa1a4e285048d84d904b60b14b4403e0128014e0077053d0aac16f82818bb41a00026ca900875124c08d818d000c16ca2ed42f085a10b2444b0a048bb3282e3404a000cfd296a23d469085a8032015f09d586a200ee56a8b52969d2d2a5a4046883d3⟩,
⟨400,0x5882a010e079,30,0x1f0073a09b6140829e80c40ea6246c47a85920bc22ecc0c8000c1a02026caa196a52d3a5a54b4808d110ea249803b82360af844b09d586a2⟩,
⟨1366,0xcdd02c4150079,33,0x2c504d20f0429c04990ada14f42ab05640a322ed0b3f8d0001365a3cb460d012a405a94b4e96952d20234443a892600ee0c682be13ab0d4459f06a58190⟩,
⟨1850,0xfd05882a00f2005,73,0x8ca118a05703f98c1d0fac50e0388871315ac1b3c0c701511a00550c6a4963b1a8a59f8b3e940920aa33f480e15d31a900f4c896059c2aa8245050604f70ef808d866604d3030a1e68ad096a52d3a51e05d08ba8196041201d902c607900c682be0d470a285a6cb4a968e1a02145c29e87530aac21d4493007701364eac351167c1a960640b4808d1⟩,
⟨1850,0x7e82c4150079,61,0xc192972349c62c06ed0444000039d15432c763514a04905519fa4070ae98d480a2e0f4c896091414181e68ad096a52d3a2db427b877c046c33305d40cb020900ec816303c8063415f06a385142d365a54b470d012cf8352c0c8009b0a7a1d4c2ab13ab0d4421d4b4808d1124c01dc2698185⟩,
⟨400,0x2c4150079,73,0x142227ca2b0c7b10fb027a21ef056b0c5a0fa0323857589f813fc348439d168828f025005b58ba10b3813dc2d60ba814181df0658104820aa50241d905170a280b1816f853d07901d4c2ab16192c365844b3e0d471a8a352c0c8031a0af84eac351023619fa0f4c04d818509a63330b51168e1a025a6caaa15aa2d4a5a74b4a969011a221d44930077⟩,
⟨1271,0x23105d02c4152091,3,0x49ec8191034⟩,
⟨1366,0x66e84960f0058821c0f205a,51,0x63ca5c8d2711f21a7827b943811da51947790ad60a3014685cd05ac031c159420406731430282c5060c8a1960340004d8ccc2d445a38680969b2b425a94b4e96952d20234443a8926001836fc67e81900af831001e98a2a00ee2db45b58564⟩,
⟨1381,0x337424b06c034015c0ac054821c0f2018,8,0x1de449ec28c051519fa026cb4808d1⟩,
⟨1698,0x66e849609003c816807e0380100070032005,20,0xb020f80262050508d015b4680168f2d183404a9016a52d3a5a54b4808d10af844b00790564⟩,
⟨1381,0x19ba125834015c0ac054821c0f2018,6,0x2b2850619fa340462003d3⟩,
⟨1366,0x337424b058821c0f205a,48,0x22ba16cc8cd927b289a0f80a3292501de450240768505034215b42b286490c7a1a7890f121c280040e42ab00f216da159068003d301365a3cb460d012a405a94b4e969510ea249892d81902d20234467e800c0af844b05150077⟩,
⟨1280,0x19ba12582c410e079,25,0x127b1de4487890e14000a0015482df14090a0616482f08bb30aac44b02be0d0019fa34041e9809b2d20234403b8190⟩,
⟨1366,0x9281c2087,2,0x77f13ab⟩,
⟨1850,0x1e007e83e81b00d706802800f20710340180098041,20,0x156a2340a2008ee288852e460e8c1e2d1e5a30b51168e1a025a74b4a969028700f4c56b08d1⟩,
⟨535,0x3500d806b83401620a1048821c0f2071,31,0x396410b87b50f8c190c3210fdb0d985a38680925b032033f4007800c0a00167050615542d4a5a74b4a969011a215f04930a2a0aac0f4c03b8875⟩,
⟨2285,0x11882c410e07d03c81d00e2059,32,0x247e1ed462d07d00ffc27e04ff096e2d445a3868095aa24b6064067e85000b382830aaa16a52d3a5a544930a2a00ee21d42d6057c0aac0f4cb4808d1⟩,
⟨535,0x3f41b00d406802c412208703c81c40d004c,25,0x73a042e51948a385b709ee01dc2be112c188015581e995f22c2c58f8b0a0da515ac340492d969011a236fc67e8190⟩,
⟨1850,0xfd07801fa0da06c03401740a003c81c40d006002c8154098041,23,0x342c5b209291a0a349ca5c8c1d183c1ce8b4e8a0b16d65a88b470d012d2a50e01e98ad628ca5a404688b6d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨535,0xf0058821c0f205a,67,0x22e872c8ec40f661ed43e306430c842028366073a28ca2fd87ff02171a4223b4b1f16622bee5798afe96142c2258586d28ad6031c335c20406730b3828605058a0c191432c0680009b19985a88b470d012d365550b52969d2d2a21d4493125b2d2023440060dbf19fa06402be0c40145401dc280055607a62db45b58564⟩,
⟨535,0x58821c0f205a,50,0x3f506430fae28509c70d272cd22630b0906490c7a36a0a04869d228e16dc2d985b5228825009400955243c4870a001039042e2db42b20d0101365550b52969d2d2a21d4493125b2d2023446df8cfd032015f08960a2a00ee14002ab03d3⟩,
⟨1032,0x7802c410e079,57,0x82b126c11840c706480c8e1b3060a14b91a50030c1f004db09dc10202a90a0c191432c0680009b19985a88b470d012d36555043a892624b606400060c40145414002f085a10b5c16c02c9112c28122ecc67e8d210b50085c2be055607a601dcad516a52d3a5a54b4808d1⟩,
⟨535,0x2c410e079,56,0x140806e43eb8c5a15ac4e381f0143a2cd217982bf91470a044510b09127b1b503bc8a5a921e2438500081c84081a4250242c905a80b4217845d982170a0028a8896057c0aac36fc00603d301365a88b470d012b545a94b4e969510ea249803b925b03205a404688cfd⟩,
⟨1032,0x19bacbb82000f2068,15,0x15c828c8bb42cfe026cb47968c1a025684b52969d2d2a5a404688652⟩,
⟨1262,0xf005881e4040018,33,0x5fd09b61ea42eb87c60c86190804d912c0b3828a8aaa16a52d3a15f0329092610ea10205060cb02d365a54b470d0100ee3228b4808d11a0059f06a58217⟩,
⟨1280,0x3601ae0d005881e40ee06f,21,0xf7b1ed048089f40c6a18e03248b51168e1a025a5492d81902d20234467e8d492c22351410b8cd7⟩,
⟨1262,0xf006802c40f205a,74,0x1fd04db076417f43ff071b0f5225b83e893aa1a42301439d0ad61058206828006cc09dc5a204a014650a2e145048a0b6d0ae419cc2b2009b07ee5a3cb46159a2b421e900c80d4a2ccc3524b1d96741a8a574c6a40752143033f41e9912c0b3828a8aaa16a52d3a15f0329092610ea10205060cb02d365a54b470d0100ee3228b4808d11a0059f06a58217⟩,
⟨1280,0x7802c40f205b,21,0x4db0aa416482f0809b00ee59f06a5821719605a6cb4a968e1a0215f0896065219145a404688d00⟩,
⟨1262,0x3c0162079,33,0x937161620ac9fd8b3b09dc1400204059c145415f03290a0c191432c06800cfd07a65a38680969b2aa85a94b4e96952d20234443a892600ee59f06a58217⟩,
⟨119,0x162079,35,0x15fc13b0237058a2e641ef05b30b6a0c7c896057c0a2835049d59233243c487091a903909dc59f06a48d4b042e064003b8d001a02026ca9016a52d3a5a54b4808d1⟩,
⟨400,0x19ba07e83c01a009103c8168098041,41,0x15c52cce380039d0d5a076836e423380770ea444b050c0cfd07a6352cb3e04080ac82e6833d89260a3015c8b47968c2b425a94b4e8a0c19605a6cb4a968e1a02026c3290c8a2d20340056b08d1⟩,
⟨535,0xcdd03c015009003c8168082030,44,0xbfa137038b87c6014a0334321864207c01a78a9695540af844b0515000c1a9659f02040940173419ec49304f10ca459f828d05722d1e5a30ad096a52d3a32286800a0c19605a6cb4a969011a25a38680809b⟩,
⟨400,0xcdd03c01a009103c8168098041,47,0x4f447b10c5a2c2627e06ad8d21076806406dc84672d4401dc8960a1807a62e6833d89261e0451945b685640a3015c8b47968c2b425a94b4e809b0ca433f46a5967c081032286800a0c19605a6cb4a96902d1c340456b08d1⟩,
⟨400,0x66e81e00d003c8168082030,58,0x3d385fd0c0a3b4026e07c624b602943218642042e0f8034f0190031c0fdc666152d2aa801dc2be112c1454286067e83d30018352cb3e04081228159028c0940173419ec49304f10ca459f828d05722d1e5a30ad096a52d3a32286800a0c19605a6cb4a969011a25a38680809b⟩,
⟨400,0x33740f006801e40b4041,36,0x1c240f801da125b087620f40c8167e09e214682b9009b2d1e5a30ad096a52d3a01dc5150652143033f41e98d4b2cf810206450d00141832c0b4d96952d202344b470d01⟩,
⟨400,0x19ba07803400f2041,14,0x2a905030320026c658169b2d2a5a38680865219145a404688d00⟩,
⟨535,0x13303c01b80da068031815c0a6050024410e07902a8130082036,38,0xae20e00118a451c55a944028882fe872c946500ee1d488960a2a0ca4286067e83d316da335c48a0c8a1a002830658169b2d1c340449315a12d4a5a74b4a969015ac23444650190⟩,
⟨535,0x9981e00dc068031815c0a6050024410e07902a8130082036,25,0xe212880571456c164022b2302010b80770ea444b03290c8a1a0028605060cb02d365a54b470d0119fa0f4cb4808d1⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨535,0x78034015008703c8168082030,81,0x91d11603eb872c928028ca250026f85170a280f8010b858512e61b30a1c07fe0c8623286470d210e0605703f981b213f03c0c3eb0c5218d41c4438986cf05be05443bf03c80ea6038404d96a22a8601dc3a90a1819fa0f4cb4001900ae45a3cb460b6d147019ec66b859c2aa815f0515065215ac063800609140ac8283049315a12d4a5a746450d00199832c0b4d96952d205a3868088d1⟩,
⟨535,0x3c01a008703c8168082030,39,0x23d863408ca1d8a48e48fb92262c2c36946df925b042e2b580c7000c19985a8803b8a1819fa0f4c0c80b6b122815906450d00141832c0b4d968e1a022498ad096a52d3a5a54b4808d1⟩,
⟨1262,0x78034015007902d0130082030,64,0xfa027f83de0d211f481ce856b15aa0ea4286067e8b6b0ac816b033d96661a9258ecb4409400b3855504930f122038574c6a405140a2e0f4c89600772b80351416f83b2058c0b10b3e0a2a063415f032907530320352c10b85722d1e5a30ad096a52d3a32286800a0c19605a6cb4a969011a25a38680809b⟩,
⟨1262,0x3c01a00a803c8168082030,36,0xdda08c83eb0c52000031c00c7081a09dc1d4c66615432b340c680c809140ac856842ce15542d4a5a742be0926145419486450d00141832c0b4d96952d202344b470d01⟩,
⟨1280,0x1b40d806b83401740a904d824410c079,25,0xd3d1fca4fa07908f531eb03cc480e0f7407a60fdc03b8d4a2bd657c46a495c02c223514ae98d4824b65a404688cfd⟩,
⟨1510,0x65dc4960980208084030011,5,0x4db07f40ffc2be112c⟩,
⟨535,0x1e00d003c8168082030,47,0x17f426d87a90bae1f1832186420bcc0ec828004ee28ca145c28a167c1a96085c2ce009b2aa815f089609261454194850c0cfd07a606402b9168f2d185684b52969d191434005060cb02d365a54b4808d12d1c34045b68564⟩,
⟨535,0xf006801e40b4041,43,0x29946a583e02cf8136c36607530b10163c2ca04400edc20d810b857201360614b47968c2aa85684b52969d00ee15f08960926145419486450d0014302830658169b2d2a5a386808cfd07a65a404688190⟩,
⟨1262,0xf006802a00f2041,48,0xfac1c0c38886430c8e0eaca9b957b0d9e13e40a8877c01c21d4c0c296a22a865550b52969d0ea424985060a2a106c16840c8000c1a9659f026d85e1013616482be112c0ca432282a902171a0032c0b4d96952d202344b470d01⟩,
⟨400,0x7803400f2041,48,0x253253000c912051d8a4c4cb088ebb1da036a07698dbf24b613b80060d4b2cf8137841b04db0aa416482d805a10bc22ecc10b96800320026c1fb80770af844b03290c8a1a0028605060cb02d365a54b470d0119fa0f4cb4808d1⟩,
⟨400,0x3c00f2041,38,0x26d85720b10163c2d0883608100f80220081316162b589fd93f920aa2cec0c80a0c19fa0f4c04d968f2d185684b52969d19605a6cb4a968e1a0215f0896065219145a404688d00⟩,
⟨535,0xcdd03c01a009104381e40aa018,53,0xfa20a24247475b94382b8a348470006df03a20558a6a93d518b452f09ef864c14823d886d416132c16356c1da0db908ce0f4c1fb96a22d4a5a7403b8cb02d365a54b47112c0a0c1d4868085151e04519428c009b0ca43228680169011a22db467e800c⟩,
⟨1246,0xd2167441fa0f006d03601a00cd05d02a014009d03c81dc050021,31,0x1d3895e116a11f847a046689ca0d1c2700b04163c2c8030789df0d0007ee5a3cb460d012d425a6cb4a969011a201dc3a9072e03201d508ba83d3⟩,
⟨722,0xd2167441e00da06c034019a0ba054028013a08003c81640aa0380180084022005,51,0x32387c9163f12c83eb860e86ec0dd21c70a22001800962c2c169045806ba200869084de22ea45bc1e995aa00ee1d48658169b2d1c51945b6968801e41cb806215431a0206404908b6b2b425a94b4e96950b5815f03290c8a1a005a404688a38⟩,
⟨722,0x19ba078034019a0a804001e40b205501c00c0042018,59,0x349c9df8c74183e2588b1e943821642fe82c2919b1cae138028902d219605a6cb47167f0a0c1d484a004f10a2a3c08a32851816da33f428d872e01880f8010b95431a0200306a5967c08100640b3f051a01360f4c66b892116d65684b52969d2d2a16b02be065219143400b4808d1⟩,
⟨1246,0x690b3a20fd07803681b00d006682e81500a004e81e40ee028,33,0x74e257845a847e11e8119a27288d609c02c1058f0b200c1e277c0fdcb47968c1a025a84b4d969500ee1d483290c8a2d202344680072e03201d508ba83d3⟩,
⟨1246,0x690b3a20f006d03601ae0d005d02a014009d04382000f207702600e0060011,52,0x27442c0c4e508fc12202ad4b109608119a4c4cb1d96401bac396460e8bfa28882c2c5868458100413788ba83d307ee5a3cb4616a22d4201dc3a90cb02d365a386450d001e0433f439701900ea80310aa196a52d3a5a54b480d0100182b584688cd7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨722,0x33740f006802a010007902d0130070030,59,0x3484a1c05d817f402908cd8e5709c0144826f02d20b58335c33d89212a5a15f05b5967f0a0c1d484a004f10a2a3c08a32851816da33f428d872e01880f8010b85642a8600306a5967c08100640b3f051a01360f4c2b9168f2d183404ad096a52d3a5a543290c8a2d20340056b08d1⟩,
⟨1246,0xfd07803701b00d006082e0140079,13,0x163f2c0e30788d613be07a601dc3a9065219145a404688d00⟩,
⟨1074,0x1e00df06b81e4060011,15,0x2c2c219144428fa0f4cb4e8cb02d365a54b470d0119145a404688d00⟩,
⟨1262,0x26607803701b00d706803181820ba05c02dc14009604001e4060011,25,0xd232cc410cc693963b265c348460e8bfa09bc0f4c666169d0ea432c0b4d96952d1c34043290c8a2d2023446800432⟩,
⟨722,0x19ba078034015008003c8168098030,77,0xd0d181e1188b04082313881fc094d87170e381f408c9096412d01448690896222ea50e05e204ee1cb2234049608d5125c24941690ad607ee5668ad5007719605a6cb470b6b0a0c1d48b44094009e2145478114650a302db467e851b0e5c03101f002170ac8550c0060d4b2cf810200c8167e0a34026c1e985722d1e5a3068095a12d4a5a74b4a865219145a404688d00⟩,
⟨722,0xcdd03c01a00a804001e40b4030,41,0x7170fe01f2c6290822102e206822b02d22b3432c0b4d968e2cfc14684a004f10a2a194804d80c407c0085c2b9168f2d1856842b215432d4a5a74b4a8d010018352cb3e040819145a404688d00⟩,
⟨722,0x66e81e00d004001e40b4030,46,0x66b90b01242584472c092e1b503aec7698dbf24b60b4821903e0042e3c086a594652cfc59f028c05150a0c1468204057219fa026c1fb968f2d183404ad096a52d3a5a5403b87520ca43228b4808d11a002db45b58564⟩,
⟨1032,0xcdd04001fe0fd07803601a00a803c8154060018,48,0x1f644e2c7c2918024f4144895e119426d4426c4e511ac2cd25820aed963f2c78590060b93920a361cb806203e0042e00306a5967c2cfc146428a851a1a020f4c04d95432d4a5a74b4a80770ea41948645169011a234000c8167f⟩,
⟨1074,0xf006e03601a80d005d02a014009104382040f2028,33,0x11b20e5c4564b348d662c103568b1e164018320f4c03b8752225819486450d00032034a46908cb41a4e32d4658169b2d1c3404b4e96952d2023446dc8cfd⟩,
⟨1074,0xf006e03601a80d005d02a012208704081e4050010,6,0x397102c07ca10c81e98190⟩,
⟨1262,0xcdd03d81e00dc06c03501a00a8048021c10207902c00e0050010,44,0xc983d886dd13b92cd2584c5fd136a2c7858f4781147d09bc305c8dd14650e5c06840f203e019fa0f4c04d95202d4a1d483290c8a1a0006406948d211968349c65a8cb02d365a38680969d2d2a5a40468800c⟩,
⟨1074,0x66e81ec0f006e03601a80d0054021c10207902c00e0050010,18,0x4c9072e228a4e0021904ee19fa0f4c03b875222581948645169011a234000c80d29⟩,
⟨1074,0xcdd03c01b00d0054021c10207902c0154050019,49,0x10b02c763c08a3e84d9182e5194366025d0e5c027828282c501c410c8076800c19fa0f4c04d968f2d185480b528752063415f0329019016da34a46908cb41a4e32d4658169b2d1c3404b4e96950a9a126466b855519145a404688d00⟩,
⟨1032,0xcdd03c01b00d005401e40b4030,38,0x39711ba2cfc3064b3e963b2cf835146a584320ada14f42a6840807a65a3cb4607520ca43228680019016da15906948d211968349c65a82d219605a6cb470d012d3a5a54b4808d1⟩,
⟨1032,0x66e81e00d005401e40b4030,45,0x11b22cd25820b1e1640181240b00d0800c0e5c14f449591591a88527c8a98506281250185cd840819fa0f4c04d95202d4a01dc3a9112c0ca4322868001901a52348465a02d219605a6cb470d012d3a5a54b4808d1⟩,
⟨1262,0x33740f006d03601a00cc054828413807c03c81700aa018,54,0x7c98c570f7a47a00e985d512e63b4c779000c06565a1c6a58f9d06b6126c27b167c2038138028d83b409e4146428a83d301360fdc66616a22a5a5a94b4e8cb02d365a54b470d01225819486450d00032059fcadc95d22454496cb480cfd00ee1b3056b08d1⟩,
⟨1262,0x66e81e00d806801e40b4030,47,0x76822a093215b42a684ee230050e05e206cc031e3064a26163d24540f4cb47968c2a405a9403b8752063415f03290c8a1a002db42b20d291a4232d06938cb505a432c0b4d968e1a025a74b4a925b08105a404688cfd⟩,
⟨1362,0x3fc1ec0d006783341740a904b024410e079,18,0x93d8fa41d863c40ae282131baa38c47808d0100ee496cb4808d11b7e33f4007800c⟩,
⟨1602,0x9981f40f006701f80f807903b8174060005,22,0x6380c521042074c56d8bc115782c2ca20159a2d4a5a74658169b2d2a5a38680865219145a404688d00⟩,
⟨722,0x33740f006801e40b4030,71,0x57c410c8d971d88233062d08f703a607b056b05520c84125803384d809b209a423409330d9810405f3809e0342003c66b8dbf00185a1024c85550a9a25608ac85b71a88527c2831409173613b892d84081a4e32d465a0d2905a433f41e9809b2d445480b52969d00ee1d48658169b2d2a5a38680857c22581948645169011a234000c80564⟩,
⟨1032,0xcdd03c01a00a803c8154062018,17,0xd4b2cf8085c28c84e9013632c0b4d96952d1c34043290c8a2d202344680167f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨1262,0xf003c81d00b00310148064028005,27,0x7d837f028e007811c403001510eca1d88aa195a12d4a5a74658169b2d2a5a38680831a0af81948645169011a234002a6800f⟩,
⟨1074,0x33740f006802a010e08103c81600aa031,41,0x11b22cd25820b1e16401812104041e809e12b04564a4f9409086413b8076800c19fa0f4ca9016a500ee1d48896065216d6126469489190a9a10206450d0019605a6cb470d012d3a5a54b4808d1⟩,
⟨1032,0x33740f006802a00f205a,42,0x8a08c1910d85024ae9963b2cf835106a40d451a9610c86938cb51a5215b42b9040819fa0f4cb47968c2b425a94b4e875219605a6cb4a968e1a0244b05b6856410b40b483290c8a2d2023446800185⟩,
⟨535,0xcdd03c01a00a903c8154062018,31,0x10ec92283e01da6085c6a5967c09e4146428c04f10a0c33f404d83f700ee1d48658169b2d2a5a3868081902cfe21683290c8a2d2023446800185⟩,
⟨1074,0x19ba08003fc1e00d005d02a410e07903601600aa019,61,0x138c261259b445c123f1eae3b1091c88cc29a423dc62d0c520366019c26c893304d211a081606cc17ce5a100d0895822b2527c0c780ed1b7e00301e9809b07ee5a88a9016a500ee1d48896065203202db45b5925b19fa126448c854d19605a6cb470d012d3a5a5466b855519145a404688d00⟩,
⟨535,0x19ba07803400f205a,53,0x3df087659f8280114112b259f460a140928c2574cb3e0d441a90352c2190d271232219065a8d290ada15c82a6821724b6102042d02d22cfe33f41e9818507ee5a3cb4615a12d4a5a743a90cb02d365a54b470d0122581948645169011a234005b68564⟩,
⟨722,0x66ec1e00d806802800f206602200e8052005,27,0x137898b1438119434840ae06df0fac07b062903d32a865a94b4e8cb02d365a54b470d0119145a404688d002d0027780c80151⟩,
⟨915,0x7803601a007902d00c0052005,48,0x1a4e30546908cb51a520d1048a07a911941c441c986d205a40fdcad080770ea41040163031a07a6277810b819019605a6cb470d0100ce01681e4047101e415f03290b6b0ac81b3c0a88c8a1a00550cb52969d2d2a5a404688779⟩,
⟨495,0x3c01a008703c8168060029,54,0xae28e212c800f3c3210712196830248ac919e22fc125848d01ef0ce62478a048b9b07261b3c033815101e4003067e95432b425a94b4e80770ea444b05b585640ef2104016303c8063415f01e989de042e0640658169b2d2a5a38680865219145a404688d00⟩,
⟨1032,0xcdd87003340f006d02e810007903a0190060029,31,0x4efc4df8d27119431603b309212b425a94b4e80770ef2104016303c8063415f01e989de032032c0b4d96952d1c1948645169011a234006290d01⟩,
⟨495,0x1e00d003c8168060029,51,0x349c60c8cb51a521020376822200000e4ca0485170a28574cb1d96072cf835206a28d491a9607bc20802c60a7a1de41e40cfd07a6026caa196a52d3a1d48658169b2d2a5a38680831a0af81948645169011a234005b68b6b0ac8277810b8190⟩,
⟨546,0x12587801c20db06c0340182060,4,0x23723020a26112c⟩,
⟨398,0x66ec3200f006d822010e08003c81680b0030,42,0x6b283cf08201160411893728802c3456c08d0031c23c816d04f00ae40f4c04d8ccc2d1e5a30acd15a12d4a5a7403b8cb02d365a54b470d0113bc0640006117e233c4564896065219145a404688d00⟩,
⟨398,0x1e00d004381e40b4030,51,0x6c80dd0c75191c3168a6114a22770348465a0d29031c2e6c111115922aa36b0af68edb1b1836fc00603d307ee5a743a90cb02d365a548960652191434002b2125b2d202344b20166d244c49144ef01902d445a3867e8d0100ee1d4c0f78217⟩,
⟨434,0x19bbca486a02020f005481e40b4030,40,0x7603d6021988ca11a0456c2b90910277e4ef869483d307ee3330b47968c2b425a94b4e875219605a6cb4a912c0ca43228680125b2d202344b339226248a27780c816a22d1c33f46808077⟩,
⟨398,0xf006801e40b4030,49,0x269058a12642a68b990d980f4828b919e22fc30244cd81b22be259f06a48d4b031c590091312450ea607bc67e83d301365a88a9016a52d3a01dc3a90cb02d365a54b470d0122580c682be065219145a404688d000ac8277810b8190⟩,
⟨307,0xf205501d80a4036005,8,0x2660544b52969d2d2a5a404688779⟩,
⟨434,0xf006802a00f205a,44,0x1a4e306465a8d29281215c81e904ea2c7659f06a28d4b001804cc213086a0ea620f867e83d301365a3cb4615a12d4a5a743a90cb02d365a54b470d010af81948645169011a234005b6856413bc085c0c8018e⟩,
⟨495,0x1e00d004382000f205a,60,0x1f4850a094214401c2238846e3841007c010f046508d00a2e13c0479057201365a3cb4615a12d4a5a74658169b2d2a3b6caf7115922582e6c1110dac2bda3620b40085a031c061492d83f71b7e590091312452d445a3867e8d0100ee06c84ef021703201948645169011a234003a903d3⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨495,0xf0068021c0f205a,45,0x4f00878141420806cc181234a40f78b9b044436b0af68d881b7e00301e9809b07ee1d48658169b2d2a44b0b40085a031c19486450d00030a496cb4808d12c80489892289de042e0640b51168e19fa340403b81b2⟩,
⟨398,0x7803400f205a,50,0x26d85880b1e10f01d9050028ca502428b8572196834848d6086b2cf8352c0f79225248a06c842d018e13bc085c5b6856419fa0f4c04d818507ee5a3cb4615a12d4a5a7403b8cb02d365a54b470d010af844b03290c8a2d2023446800190⟩,
⟨434,0x4041e00c104001e40b6038,17,0xc581a4e24885d393bf277c0f4cb4e8cb02d365a54b470d0119145a404688d00⟩,
⟨495,0x66e82000f006803040f2010,40,0x15ac2b9060591801760450060f8c1e139435686ac03e007ba5a38680969500ee1d480c805b00b5a50245d98cfd0b7c1648896057c0bc2352cb3e0bb417620f4c0c7065219145a404688d00⟩,
⟨195,0x66e81e00d006082000f2030,52,0x27164da864711ac104450e0b34960808c20648b1e16402626305c60a9392018604c40f781b207ee5668b52969d00ee1d48658169b2d2a5a3868085ae0b6015f0a048bb319fa1534281809b0018352cb3e0bb417620f4c0c7065219145a404688d00⟩,
⟨195,0x33740f006802a00f2030,55,0x4ee47d90f8523001d385d8136a21364af08ca11ac139459a4b0415db2c78590060b8d271a4232d465a0d2901862ec4397053d2d3a01dc3a90cb02d365a54b470d0103202ed4a048bb307a633f42df0592225815f02f0854d0a061948645169011a234000c7009b⟩,
⟨195,0x19ba0780340150079,24,0x36434a40f78439107a030c658169b2d2a5a386808bb50b4215f0896054d0a061948645169011a234000c7009b⟩,
⟨195,0xcdd03c01a0079,67,0x3e745d60c031f263050a5c9447254a349ca200ae403dc341856b08cc253224cca60127b262649148f413652b723b1476192501da03bc876c0ee21d76496c0618d4b2cf816f85da03f72d3a01dc3a90cb02d365a54b470d01032017842d085b00b5a1648896057c28122ecc1e98cfd2d082ed40c7065219145a404688d00⟩,
⟨305,0x780340150079,54,0x7b102db27be31686d40c5d2c260b483678d5b00ce05441f0000c058c0b7c6a585040a041de41e4167c0aa21d4c5d4083e01365a88aa196a52d3a01dc658169b2d2a5a38680831a0b4215f0896065219143400a048bb3031c0f4cb4808d119fa27780618190⟩,
⟨195,0x3c01a0079,35,0x153426d81b22cf834a46a589ba2ba43b60912922a248a496c09889de018650242c905e11766063867e83d301360fdcb4a80770af844b03290c8a2d2023446800190⟩,
⟨305,0x33480f006002a00f2055,39,0x1468b3f05550e5c23dc0b001ec11aa00304680d4b196c201440988670136550cb52969d19605a6cb4a968e1a023228b480d0003202cec82a8ad627f2510058593fb01860f4c67e88d1⟩,
⟨398,0x33740f006081e40aa030,54,0x85a132e1cb23c08a3285180aaa51a86a288f72c0e5810b0181ec13ac002c990931627244c4c4680d21196c32d0694881b1026026c1fb96a52d3a01dc658169b2d2a5a38680865219145a40680019016764ff456b13f928802c2c9fd80c307a633f44688b6d⟩,
⟨305,0x19ba07802a00f205a,40,0x1607b098b08f72626234065b0d290aaa15c8274818e026259fc04d968f2d185684b52969d00ee32c0b4d96952d1c34043290c8a2d202344680019020aa4fe4a2013fb01860f4c67e8564⟩,
⟨398,0x1e00d406081e4060029,50,0x85a932e1cb23c08a3514652c10581028b8d4b07ec0f801d90410262634841630cb6196814f41e4081b1026026c1fb969d19605a6cb4a968e1a020c682be065219145a406800b3b20aa4ff456b13f928802c2c9fd80c307a633f44688779⟩,
⟨305,0x7802a00f205a,30,0x603b7026616202c78426107c06383a989de026232c0b4d96952d1c34042be112c0ca43228b4808d11a00064082a80c307a633f45b68564⟩,
⟨398,0x33740f004381e40b4030,61,0x10b3265c39647801465249c14606470555104251a847b8b151d7e3bccaf815ee03d83b1076e800c01360fdcacd16a50ca44ff45b6856424b6206c6908cb411a0489891c9313196c204c59d8ad61616322868013f928804fec06183d32d3a32c0b4d96952d202344b51168e19fa340403b8131⟩,
⟨398,0x19ba07801e40b4030,44,0x4d212642b682c50a320f7c364967c1a96063846a88d0196c204c04d968f2d185480b52969d19605a6cb4a968e1a020c682be065219145a406800b3b20aa2b589fc944016164fec06183d319fa23442b2167f⟩,
⟨402,0x337424b06002a41300900388100062018,6,0x1f0043b0a3213c8278967f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨434,0x19ba07801e40b4019,38,0x60d4b03d81b2447b84680932234026c0cb60aaa15b42b9054d01365a3cb4615202b425a94b4e8cb02d365a54b470d0119145a404688d0020aa4fe4a2013fb01860f4c67e8564⟩,
⟨398,0xcdd03c00f205a,51,0x2bac1a98ae21a42559c04001b723580c3c0061225085610b46a5851b248a0f80b3e01920a3213c40d9018e2cfe026c1fb956c2d4a5a7403b8cb02d365a54b470d01063415f03290c8a2d2034000c8105515ac4fe40618cfd07a623442b20131⟩,
⟨402,0x7802040f205a,31,0x10408d004661a4232d865a169d19605a6cb4a968e1a021948645169011a234009fc944027f6030c1e99225248a27780c7019007ee04c467e8077⟩,
⟨434,0x78021c0f205a,45,0x9ba1a1a4564683140111a0574047b15ef2bda07b076e800c2d445684b52969d19605a6cb4a968e1a0244b03290c8a2d20234468013f928804fec06183d316d61590912924513bc06380c803f7026233f403b8192⟩,
⟨305,0x3c00f205a,44,0xb4c10f068303b20e54352c0d9085a102615c80c909de031c1e90098809b030a5a3cb4615a12d4a5a74658169b2d2a5a38680857c0ca43228b480d0003202cec82a8ad627f2510058593fb01860f4c67e88d1⟩,
⟨398,0x3c0150079,49,0x7150f960e401aa838b0100074c00602e61a960f80b3e0ba8013655b0b52969d19605a6cb4a968e1a020c6859d905515ac2c2c5da85a1225816b82d485ad11a034182d801310af851009fd93f9018633f41e9865219145a404688d00⟩,
⟨402,0x65d81e0079,50,0x647122314820d5462d0ebf01ac02000e98ec40018352c1f0167c2d4455b0b52969d00ee32c0b4d8b3b20aa4ff42d48ae40b5a5a5456b168e1a02496c91c818e262634182d801310af851009fd93f9018633f41e9865219145a404688d00⟩,
⟨195,0x1e0079,41,0x9d726424e484ef0bb40324489491c818e2972349c0f7131311a02b9068305ad0b6004c4a200ad627f64fe406181900af819486450cb01a0033f41e983f72d1c3404b4d969d2d2a5a404688077⟩,
⟨205,0x19ba125830015008003c81a00b40410180060022005,25,0x5fd0e2a13703e300a50c8618b834f00cd0cf62498a9695542d4a5a74b4a969011a215f089604f12cfc146804d8467⟩,
⟨205,0xcdd092c1800a804001e40d005a0180060022005,13,0x72e0188033468095432d4a5a74b4a969011a259f828d009b⟩,
⟨305,0x66e84960d804381e4030010,19,0x584c6ad8da807c00ebc1da0077282e3404a0000c319fa0f4c89605150a30146404d967f⟩,
⟨205,0x337424b06002a010e0790340168060018,40,0x289a58f8a3e92ea012a349c6908a14142634a439700cd018804c4a32967e0a30141828d009b07ee54b4aa196a52d3a5a54b4808d100ee505c6809400018633f41e98b6d0ac808d8b3f800c⟩,
⟨398,0xcdd092c1fe0f606a021c0f206802c0104032014,30,0x26c90b328fa3c08234140925d44b7434f01a113e81560680009b07ee5480b52969d2d2a5a404688077282e3404a0000c319fa0f4c006054d⟩,
⟨400,0x8003fc1b40d405d0280136091044021c0f2060,10,0x60c8d5a00ee5000061940907a65a404688cfd⟩,
⟨205,0x19ba125830015008703c81a00b4030,39,0xf94071019027003dfca4f81e40e5c06386938cd7122c34a429e85550ada15c82a680cd1a0033f41e9809b2d1e5a3068095202b425a94b4e96952d2023445b68236225803c80060564⟩,
⟨402,0xcdd092c1800a804381e4062018,12,0xe5c108821a81312cfc13c4283051a19fa340404d8236⟩,
⟨400,0x2000ff06d035017409b048821c0f2060,12,0x203857540c80bd507a60fdcb4808d1197a030c6dc8cfd⟩,
⟨434,0x12584001fe0f606d83001500790340100032005,24,0xfb44b0c08d12e10e5c5a104ee915922ac527caa196a52d3a5a54b4808d100ee505c6809400018633f41e9912c⟩,
⟨205,0xcdd092c1800a804381e40d005a,47,0x1b300860c190e5c3c240f2147d03205194a0481b2031c349c66b89161a5215542b685720a9a064842d00cd1a00026c0c2968f2d185480ad096a52d3a5a54b4808d1282e3404a0000c319fa0f4c5b68236225803c80060564⟩,
⟨398,0x33a224b06e03601ae0c0054021c10007901d00c0050020,18,0x3f50d270e2a27ec3e309730c8618b8aaa16a501862498324969d2d2a5a40468872e⟩,
⟨398,0x19ba12583501800a804381e4050018,40,0x2c7c5134975147d1a4e28500c700950c9218f434f092608ce1cb8a3281312cfc064828c04f10a0c146804d83f72a5a5a94b4e96952d20234403b94171a0250000618cfd07a608d8b3f800c⟩,
⟨402,0x337424b06002000f205a02080c0032005,15,0x190c351069e0a4a15606800d0101365550b52969d2d2a5a40468854d⟩,
⟨434,0x33a024b04381e40c0058,26,0x6b30bd507ca3dfca4f80e203c8340004d83f72d1e5a3068095202d4a5a74b4a969011a201dc65e9400018633f41e9800c⟩,
⟨402,0x337424b06303000f205a02080c0032005,36,0x1ece51f40768d270c9228506948192282e5000061940907a633f4a3281a116da0b7c134869e0ab0026c2b6968f2d18340468015202d4a5a74b4a969011a215340790564⟩,
⟨467,0xd21674737597711608a043a18e06c035c150090044021c10007903a0160070017,28,0x112a35482690fd72888466c77a90b318d4335c48c091f07a6026cb51168e2b425a94b4e96952d202344a0b80c31a023c0867e84d9⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨205,0x66e84960c0054021c0f205a,65,0x146a1a4e3d9c50a0d2903a625005e2085a2c285854b0916112b7e125823881921b502f9003382df07c03c08177846804d21414a3294090d3c06842ac072e036415b42a6818e0f340334079000c1a00026c0c283f72d1e5a30a9016a52d3a5a54b4808d1282e3404a0000c319fa0f4c5b68b6b0ac808d818d057c⟩,
⟨398,0x66eb29224b03c8160082014,20,0x58a09a41ef86a30ab0340068095202d4a5a74b4a969011a20c682be054d0a3259f004d967f⟩,
⟨205,0x337424b06002a00f205a,43,0x30648180d271a520f7c48b0542084414f43cd072e031c12642b6854d2cfc14644ac967d281258ecb3e0d441a8a352c0668d0001365a3cb460d012d3a5a54b4808d12800030c67e83d316da159011b167f⟩,
⟨402,0x2000d806b835014008703c81dc0c0037,20,0x1e123064a3e88fc19ae34001fb968f2d185a84b4d96952d202344a0b8d012800030c67e83d3⟩,
⟨467,0x19ba125870037c0fe07e837c1ae0c606082d80f2018,26,0xb2811fe259826f890592bd23004608289147e23360fdca0b8d01280033f428a809b13944ef006180770a360f4c5151392⟩,
⟨484,0x66e84960fe06b830410e079034018006e018,34,0x97414d72622594cb2b0f092c7c58ec60f81d311f43400b4e96952d202344a000f022c0458204e00bef0a0c505c67e8d012778030c28c009b1454146c1e98077⟩,
⟨492,0x67441fe0d806a030417e0ba05402800f2028,19,0x4a48b29874e2c7c4af060c83f72d2a5a404688077282e3404a000cfd046c4ef01e980c3⟩,
⟨494,0x70037c0fe06f835c1820ba05b028010e08003c81d80d2040,30,0x77a165218d426f86369182130251f88cd8bcc2d445a38ad816a5282e3404a000f0219fa26384e513bc07a6030c03b8d272d3a5a54b4808d1⟩,
⟨495,0x2000fe06f03601ae0b6050021c0f2060,17,0x12e829ae4c44b2996561e1258f8b1d8c1f1a0001dca0b8d012800030c67e83d3⟩,
⟨467,0x19ba12583501820a804381e4050018,37,0xcf91a4207b80e981ef03c8349c0f601920e4a5a74b4a85152cfc146878114652d202344b0109c00a30026c4e5160817de1418a0b8cfd1a0208d89de00c300ee146c1e98a2a⟩,
⟨196,0xcdd092c1820a804381e40aa018,55,0x594890014d629024b6063501e40e262b5814e07a7051c031402e041e08400544062079a03a624b04e00f0217de51944a001312cfc146c28c051509e2141828d009b07ee5a88b4715432d4a5a74b4a969011a201dca0b8cfd1a022db411b0a2a27780f4c061800c⟩,
⟨305,0x337424b0708304142010,3,0xf808dd102c⟩,
⟨467,0xce883fc1b00d406082a014009b04381e4080028,13,0x1ec228a2728b040bef00ee505c67e8d01046c4ef01e980c3⟩,
⟨484,0xcdd092c1820a103c8160032005,4,0xa0a04c436603d3⟩,
⟨492,0x67444960ff07b03501820a8050021c0f2028,29,0x74e2522594c96194c82c7c4b84604915922ac16dca0481d307ee5a54b4808d100ee505c680940019fa08d82be112c14544ef01e980c3⟩,
⟨60,0x24b06082a014008703c81a00b4019,38,0xa8c95a00406225038882620078011c07a02c803d8349c66b89160aaa134ca9015432d4a5a74b4a8b6d063415f000780f2001815902a681b20ada5a3cb460d012d2023446800236⟩,
⟨237,0x33a20fe06d03601820ba054028010e07903481600aa040,37,0xc1e2c7e03b4b2a0d21137c33e48c101ee233606480f7872513805194a000b6d01e400303cd0d272d3a5a54b4808d12c042728b040bef282e33f4680823627780f4c0618077⟩,
⟨237,0x66e84960fe06c030415008703c81a40b0055,34,0xb09963d1c4408880d080ed228a2728b0415c517de026ca9016a52d3a5a54b4808d100ee505c680940019fa44b051513bc07a6030c2a681b2046c0790062000c⟩,
⟨158,0x337424b07f030415008703c81a40b0055,43,0x37706aa89ca1b9a42dcb0415c92b8a4c58b1d96401ac20f74604809e034252742db919e28125018076809b2a405a94b4e96952d20234403b940019fa08d82be112c14544ef01e980c30a9a0790062000c⟩,
⟨158,0x337424b054021c0f205a,51,0x3eb470d12c61b8e594cadd95c52c7c58ecb200c09034216dc8bf140903a602783cd003c03c806c82b6854d01880030680009b07ee5a3cb4615202d4a5a74b4a969011a201dca0b8d01280033f45b68564046c15f08960a2a277803341e980c3⟩,
⟨158,0x19ba12582a00f205a,36,0x2304451460c8c13137c27288dd1316281258ecb2a16072c0259f04cd8d441a8a35246a5809e277828a8066969011a201dca0b8d012800030c67e83d316da159011b112c⟩,
⟨196,0x19bb07f030011008703c81a00aa04401d00e0060024,33,0x6e02ca852d4b0a88011ed01fa878187d618d431d05cd891413e6285069396a22d1c5684b52969d2d2a5a404688077282e3404a0000c319fa0f4c5b589de⟩,
⟨205,0x92c1fe0d8044021c0f20680300154082038013806002000c,31,0xf800c8099713184b7c6908a1312281c44a600c681b360fdcad096a52d3a5a54b4808d100ee505c680940019fa2db489600f2001852d806183d3⟩,
⟨196,0x66ec4960c0054021c0f2055,47,0x532097092df19ae45648ab09f4123450245cd80cd296c0310033805a05be1b3c156053d01c220fc4ef03f72a865684b52969d2d2a5a404688077282e50000618cfd07a62dac11b112c0ef21e6868081330af805440060753⟩,
⟨205,0x66ec4960da06c030410e07903a0110060029,33,0x8ca0da64c5837009ba2ca8584cb0a96082baa36a06ce02df0558550cb52969d2d2a5a404688077282e500067e912c0f3434040a8800c14544ef01e980c3⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨237,0x66ec1fc0da06c035c1820ba050026c10e079034018008003a,29,0x12cc0fae46003f9912d272446088cd88fa139407bc46516082c0457544e00bef2d3a5a54b4808d100ee505c680940019fa4ef01e980c3⟩,
⟨237,0x19bb12583f81b40d8060821c0f206002a8110052018,24,0xa220f808b4918c205803b4211885a019a51941e9809b030a5a404688b6d16d644b03cd0d01026600302be0a2a⟩,
⟨237,0x337624b07f030410e0790300168052018,37,0x13d527c04b189738eff2ca6584cb05963e2c7a58ec11105b701da28e05cd89161a4e0fdcb4e96952d20234403b9417280033f45b685640af844b03bc879a1a024ef01e980c3⟩,
⟨205,0x337624b06d036018208703c81d0060029,6,0x3380cd05585a40468800c⟩,
⟨402,0x1fe0d806b83501820a004381e40c0040,20,0x25d04e84b2989ca1e1258f8b040c1917de5a404688077282e3404a000cfd2778030ca3e83d3⟩,
⟨307,0xcdd892c1fe0da06c030410e0790300154052018,24,0xa2245a48c6019207c00640211885a019a519404d81852d2023445b68b6b225804cc006057c14544ef01e980c3⟩,
⟨307,0x66ec4960ff06c030410e0790300154052018,25,0x13d527c04b609738eff2ca6584cb05963e2c7a088809983f72d2a5a404688077282e3404a000cfd16da4ef01e980c3⟩,
⟨237,0x19bb125830410e0790300168052018,41,0xab511a0074047b8d21288031a0970144b29ac53209708cd722b2455848d1409173604cc07683f72b425a94b4e96952d20234403b9417280033f45b5856422581de43cd0d0100184ef01e980c3⟩,
⟨60,0x24b054021c0f205a,22,0x366010c007815b407680c400183400b47968c2a405a94b4e96952d2023442b202360f341d4c04f0d01⟩,
⟨196,0x337624b0e403601ae0c005401fc0f2055,34,0x15602df107e3da023893e80dc831a862c0c74094024504f98a142d445a38ad096a52d3a5a54b4808d1282e50000618cfd07a62dac2be07790f341d4c68089de⟩,
⟨196,0xcdde5dc4962240f807201b00c005401e40aa018,22,0x9ba12e825cc52d869380c428ca145028b809b2d3a5a54b4808d100ee505c6809400018633f41e98b6d⟩,
⟨237,0x49607902d0104052019,21,0x68504d21508164053d093215b4680168f2d183404a9016a52d3a5a54b4808d10ac80c682be0779⟩,
⟨196,0x24b06002a00f205a,21,0x14090188145c07689de19fa0f4c04d969011a215903a9809e1a8e59f06a596541a9258446a2803c⟩,
⟨237,0x11808903e01c00df06681b40d806a03041740b604d81e40c0040,19,0x46084df09ca182245049ba03f72d20234497392e82778505c68080772800030c67e83d3⟩,
⟨307,0x197712582ec0f2029,8,0xa7a145042d009b030a5a404688779⟩,
⟨60,0x12582a00f205a,46,0x98b00ed133608885cd89161a4e4dd009992e825ce4ef051500c42ba658ecb2a16072c0259f06a50d471a9035146a48d4b00781e683bc8753013c44b0b4e96952d20234403b94171a0250000618cfd07a62db42b20236⟩,
⟨60,0x2a00f205a,36,0x58a0f0411d056d0aae1464b3f967c0ea60c6c98988d01a961e689de0c350aac31e09d589e4007808d868003d301365a3cb460d012a405a94b4e96952d20234403b80c3⟩,
⟨158,0x66e84960d804381e40b4018,41,0x144421604ac098892e5296c4a90948965629801594b088ec51d9239607618ed01b50519475d85181a00026c1fb96952d2023445b685641b7e48a4b260ee2282e340401e00772800030c67e83d3⟩,
⟨196,0x3681b008703c81680b0038,40,0x1a4253380e80ca115ac34a48ea8918298031a0b09136a23d03b146d40ed81d760fdcb47968c2b425a94b4e96952d20234465e8b6b0ac800306df9229007801dca0003d3282e030c67e8d01⟩,
⟨158,0x337424b06c021c0f205a,40,0x1de638b4a650c6a123034a4a2601a1018815b42a6809e2c7a3b88680009b07ee5a3cb4616a22d1c5480ad096a52d3a5a54b4808d100ee505c6809400018633f41e98b6d16d6159001e000c⟩,
⟨237,0x8083e810e07903001680b0038,35,0x510076111f7156a234076281d011f6335c6350d271a42247c48c14b6296a34a41e996a22d1c5684b52969d2d2a5a404688077282e030c67e8d0116d6159001e000c⟩,
⟨307,0x4001ce0ba054824410e079,12,0x1c724b288fb8e2d1d8a0f4c1fb8077282e030c67e8d01⟩,
⟨158,0x19ba125821c0f205a,43,0x2b58571122825c05300099849600ce09a43660be701da06842a691590b6e1418a048b9b013c03c80060d0001360fdca9016a52d3a5a54b4808d100ee505c6809400018633f42b2003c0af844b062003d3⟩,
⟨158,0x19ba12583000f205a,39,0x9a416286c907be14004ee018e093215b42a6851928ca5024b3e0d441a960278b3f8d0001365a3cb460d012a405a94b4e96952d202344a0000c319fa0f4c5b68564007844b018d057c⟩,
⟨398,0x10e84041cc0d806b831816c09603c81d0082037,23,0x2f304c090b011c231b49888d2711ec52d86948d0007a65684ad816a52d3a5a54061965611ee31a0b4808d1⟩,
⟨196,0xcdd83681b008703c816808201b,43,0x27f85098d21299c3238650818e298016b046516111d8a3b2472c00c41da036a0a328ebb07ee5a3cb4615aa2d4a5a74b4a969011a232f45b68b6b0ac824986df9229007801dca0003d3282e030c67e8d01⟩,
⟨196,0x4960d8060021c0f205a,41,0x7a90b281f0c4ff061b0c7a16b069086cc01da52d46948c0828984564062163d1dc45550ad516a52d3a5a54b4808d100ee505c6809400018633f45b58564007815f08960c4007a624984ef009e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨307,0x12584001ce0db06002a410e079,18,0x6048ff02c7a578c099922d013601dca0000c319fa31001e9917e233c16dc2be112c⟩,
⟨196,0x24b060021c0f205a,34,0x6908a1325c02460a600c68026603b48ac9409173603101fb95a12d4a5a74b4a969011a201dca0b8d012800030c67e8b6b0ac800f08960c4007a624984ef009e⟩,
⟨237,0x12584041b40d806001e40b4059,36,0xc7a10d82f303b20a00168828a05ac0ac6026cad516a5280033f45b5803c0af844b049309de013c59f06a580c428ca2db42b20d291a4252d406183d32d3a5a54b4808d1⟩,
⟨237,0x92c2020da06c03000f205a,45,0x12c124f4480c90d120911944fa042d0cd711ca31a8404891f123003b4a5b14b51a520f4c0c296a22d1c5684b52969d2d2a01dca0b80c319fa34045b5803c124c277804f0d4a2be2352406214652d2023445b68564⟩,
⟨307,0x92c1b40d806001e40b4059,56,0xfae1fa8a6706431a4210d84ff05941428179869383b226e8140028a05ac0ac6026caaa15aa2d4a5a745b5857c225824984ef009e1a8e59f06a5946516da15909741417191c328407696952d20234465e968f2d1834041fb96541a92031001e00772800030c67e83d3⟩,
⟨398,0x4961fa0f8072038810007683601ae08003c81600aa041,35,0x456c55a943d11a02bc09ea944011ca4f1c96914d6299431a848c16a22d1c5684b52969d2d2a5a404688b6d16d644b0620092625d0505c68080772800030c67e83d3⟩,
⟨400,0x23005482040f2041,15,0x48bc6938d211428284c1fb969d2d2a5a4046880772800030c67e83d3⟩,
⟨237,0x4960da06c03000f205a,32,0x31c328409980ed28ca0fdcb47968c1a025a54b4808d100ee32f4a0000c319fa0f4c5b685642ca859986a496092c2235140c80d4a0188277804f003c⟩,
⟨237,0x24b06c03000f205a,20,0xab0145c5fb00ed1a00340404d9400018633f462003d313bc0278b3e0d4b2bc458ec6a280c4⟩,
⟨158,0x12583000f205a,32,0x58a0f78134855809321aa428b919e22fc50245cd80ed2cf8352c062092613bc02786800cfd1a020f4c04d95202d4a5a74b4a969011a2159018d057c⟩,
⟨196,0x24b06c0304152079,19,0x266c772022207ee505ca000c4014544ef01e980c32c80489892296a22d1c33f46808077⟩,
⟨237,0x125821c0f205a,40,0x1a424b800e80da215ac57b46c20d831b7e0030b52969d2d2a505ca000b6d0ac84b1091283f72778030cb071616244c4914b51168e1a0201dc5cd949f2812031004f003c07a65a404688cfd⟩,
⟨158,0x92c0f205a,43,0x9a424c854d058a145c1ef167c1a9603b481606cc181246788bf140917360310b201226248a4ef004f031a188044b02be009b2d445a3868095202d4a5a74b4a969011a201dca0000c319fa0f4c2b2003c⟩,
⟨237,0x7e83680f205a,34,0x9e393d52984533896c94172c1258446a28ca12ca835242ab1695197a5a3cb460d0107ee4ef09d5809e007801dca0000c328120f4c67e94652d2023445b68564⟩,
⟨237,0x3680f205a,48,0x11a023f061a818f123e2d985e2095f13fc25b869080ed1a005a84b4d95a12b545a94b4e8b6d16d6159049301901a9427906470ca12ca835242ab16952d20234465e968f2d1834041fb93bc2756027801e00772800030c67e83d3⟩,
⟨307,0x6c01e40b4059,54,0x1ad8ad6065a4b6426f8d2122d21b304ff03b218382d8425005631712026ca9695aa2d4a5a74a0b8b6b0ac859f06a5963b1a8a06406a509e4191c3284b2a0d492d2a5a404688cbd2d1e5a3068093bc275601dca0000c301da34dc67e855607a6027801e03f7⟩,
⟨307,0x3600f205a,55,0x2ef44ff0d21287a30d49ea88d0278c23949f814d6299431a848c01332d445a38ad095aa2d4a5a745b68b6b0ac82498b0496111a8a06406a509e425d0505c6470ca12ca835242ab16952d20234465e968f2d1834041fb93bc2756027801e00772800030c67e83d3⟩,
⟨60,0xf205a,73,0x5df13fc172c690967f271823289bd131a258a45b08f491f111a049e88e288e525184b0490894d6299431a848c0b9b026603b469f0c8e25d032840c815d62ca85924af8966c2cf848946a50d451a92352c92293bc124c15589d589e4013c00f05b5856407ee5a3cb4616a22d1c5684ad516a52d3a5a54b4808d100ee32f4a0b8d012800030c67e83d3⟩,
⟨158,0xcdd092c15008003c8164082005,51,0x50e056b0f9401000dcc122839d0e381c543e3062e0c8610d406382c52d100f8029c09400ab02e682818bb41a00026ca89955400ee505c680940019fa2ed418d05a12258249851514b51a4216a02be003c2b545a94b4e96952d20234406183d3⟩,
⟨237,0x337624b054021c0f2041,40,0x20383ca4b0895d52b8a36a05f203e005be136c28102ac0a7a031c41f875301365a5403b94171a025000061940917665a404688cfd18800f4c5da85e10b421648896003c0af82498515000c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨158,0x4960a804381e40b2041,59,0x5134a3514381e0e2b58502002914823bfcb09963e2ca2594897512ec086a031c1628d2707c014e050a00ee0ab002782818bb401da0030680009b07ee5a3803b94171a025000a048bb319fa2ed418d05a12258249851514b51a4216a02be003c2b545a94b4e96952d20234406183d3⟩,
⟨199,0x24b05402180f2041,15,0x1e302ac075309b62ed0b3e0d4b1a00340404d85e10b2444b001e057c⟩,
⟨158,0x12582a00f2041,21,0x9907c014e02ac050317680278076800c018e24986800d0101365480b52969d2d2a5a40468803c⟩,
⟨199,0x24b06002a010e079,20,0x17aa2eac6dc8bac034c27781fb969011a201dc65e9400018633f45d9803c18800f4c04f000c⟩,
⟨237,0x66e8496231050024410e079,8,0x175636e403b9400018633f41e9803c⟩,
⟨307,0x26612587001fa0c105d02800f2040,23,0x49e495409be25ce594cb1f0bdc00ee505c680940028122eccb4808d119fa31002d8057c00784ef01e980c3⟩,
⟨398,0x19ba12584001f80bf050021c100079,47,0x303056b0bb0013845005208c1f1dfe58fcb0996542ca44b9c3748c8e0b4e2ee4ad516a5280044b02d805ad0af80030281809b07c003b45f794091766505c67e8d0100ee030c62003d3176800f066a0d212d3a5a54b4808d1⟩,
⟨399,0x66e84960c104381e40b2040,42,0x9ee8c19183c3bfcb1f96132ca85948949127b2578349c67c818e1a4204cc98989ca138058205f78bb11734340004d83f72d3a5a5403b94171a025000a048bb300785a404688cfd18804ef01e980c3⟩,
⟨402,0x92c15008704001e40b2018,66,0xb2912001b7c4b90a6b0d9b1e06335c6470c6a12482ee425a08fa0266263810008ca26262728a8c89c02c1055ec5f784f90a081408680009b030a134cb51168e2a985684b52969d2d2a01dca0b940028122eccb4808d119fa31002d805ad0b2444b001e057c001e00309de03d301861de43cd0753031e031c04f0d01⟩,
⟨422,0xcdd892c18208703c8100052019,41,0x1141138057543e20ef60df81ea43eb87d6051c216808d02c80a7a0614aa196a52d3a5a5403b9417280050245d9969011a233f418d05a1225815f001e13bc07a6030cb4087790f3434040a8800c⟩,
⟨389,0x24b054021c0f2059,55,0x1c043d484b30fa6263810008fa02662728066951911944c4cb040b95172c55ec4e00bef032413e42820502034c1e683a9818f2778031c007800c01360614269954c2d4a5a74b4a8077282e030c680940917665a404688cfd18800f4c2d08592225800f02be009e⟩,
⟨399,0x12582180f2040,42,0x8c1114026e8307c4df09ca137e4ba09739141277827782bf8bb42ba658ecb2a16072c0259f06a38d481a8a35246a58077282e3404a0000c328122eccb4808d119fa31001e985e10b2444b001e057c⟩,
⟨237,0xcdd092c150079,59,0x3034b1f94402ca83418949107024f62ec095e11941a4e426c67c868e031c3484282813307c0272898980ed2c10576c4e00bef176216f82818bb401360fdcb4e969500ee505c680940028122eccb4808d119fa31002f085b00b2444b001e057c001806149de00c7031e02781e980c3⟩,
⟨158,0x92c150079,52,0x7c0108c70400cd0a021ef066a11940fa6348447d01331394232898996082b8a5a204e00bef1280136c2820502034c1e683a980ed2778031c0c7809e01365a74b4a8077282e030c680940917665a404688cfd18800f4c2f085a10b2444b001e057c⟩,
⟨199,0x7e8394152079,21,0xca1299c52d41fb968f2d185a5465e922928122ecc01e169011a201dca0003d3282e030c67e8d01⟩,
⟨205,0x92c10e079,61,0xd270b5e52d869487ed11ee4a443ed08cc24f624cc4c785a81a42031c5868d0623aa5300634161226263b14761936a23d036a07680ebb1de43b606df83f709a656a8ad816a52d3a5a545b285b00b4244b02be1684176a48a403b9400282e030c68080c4013c50245d9803c07a65a404688cfd⟩,
⟨158,0x496079,46,0x32187ea086c0fb03eb8d27076e031c91785581a42136c5da05a8032059f00c78d4a1a960334062009e0b2416842f0912c0af83400680809b07ee5550ad516a52d3a5a5403b9400018650245d9803c07a65a404688cfd⟩,
⟨196,0x110079,27,0x53089f813e01ed03d94a048bb300785a4046896111a8a4b9c97416541a921558a0b8d0127784eac04f00772800030c67e83d3⟩,
⟨205,0x150079,19,0x14642ac167f1a581d4c680009b13c81e6863c0d012cf8352cada0d450aac02781e980c4⟩,
⟨237,0x3f81e40ec037,30,0x5d30981130c2384ad816a52d3a5a54b4808d10078324897416541a92505c68093bc275601dca0000c319fa064006689e41a94155804f03d3⟩,
⟨307,0x1e40b2019,39,0x25804b70d21245e349c07688d0186a15b85ca0b9307ee56a8b52969d2d2a5a40468803c18f0323897396541a9201dca00141719fa34049de13ab0186064006689e41a94155804f03d3⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨196,0x3374079,58,0x7cf0f8525b234848b4896009341298251049f04d204cc28c86c92cfe026ca9015aa2d4a5a74b4a89262cf8352cadb95d61a8a323816f80c41a6e50245d9803c2d2023440c809e41a9434f892292e725d059506a494171a024ef09d580772800030c67e83f70aac02781e980cd⟩,
⟨155,0x3f40f2059,58,0x1c60390186a1ea4585895511a01f3ca2492c101da3168a610ad61a4e031c96c922f2d445a38ab916a52d3a5a546a50c921a7c491497392e82ca83524a0b8d0127784eac03b9400018603105ca0c78076404cc6a58d37019a1558a048bb300780f4cb4808d119fa02781fb809b⟩,
⟨155,0xf2059,32,0x12c025b8690809b172656a8b52969d2d2a5a40468803c18f0323897396541a9201dca00141719fa34049de13ab0186064006689e41a94155804f03d3⟩,
⟨155,0x1fa079,43,0x231898d11e6119449e88e288e525824844a6b8c752984031c91796952d202344afe15f1032027906a50d3e248a4b9c97416541a92505c68093bc275601dca0000c319fa0fdc2ab009e07a60334062009b⟩,
⟨60,0x79,31,0x25804b70cd41a42026c0c800cd191c4b9cb2a0d4a1a924ef02ab13ab13c8027801e1400282e030c03b95aa2d4a5a74b4a969011a20f4c6808cfd⟩,
⟨119,0x6f5f4dd9ba12588c441216c0a8052828c12606b8318162098048822010e08003e01d00e206803001680a204802080e006c0270120084030014,31,0x82c1c3858d18ba37541d384dc0f720f2c55502130f8c1614416081a1cb211c010488cb0af844b043a8b84001e0030ab9159a08ce59f828d0713⟩,
⟨155,0x6f5f37424b11883e01e00b1054026010e08003f81f00d006002d0164082018,59,0x1f183ff030d11c2057003b8f0216c40c44ac815742acc54ecaad04ff192c2d1c02f8cd32aec55dcabc968f0530054437707782d420ebc27d168b0eaa33c40c381a40cfe5a14b3f04f10a340c682be0875170859fc00615202a865550acd168d2d205a5467a04671ff857dc515003c⟩,
⟨158,0x6f5f4dc24b05402000fe06802080c0032005,5,0x7550a860478aa19554⟩,
⟨195,0x6c8b37424b0a003c01c20d806b032416c0b1054028013208003f816808202e,20,0xf8c1ff83d508e11250256044b149f17402dd0b47968b140028a843a8b8418805a34b481695⟩,
⟨155,0x37af9ba12588c41fa0f807803841a00b1054021c10007f03401680b2041,45,0x7ab2d16060cb478c9e15ae2dd05cf8de317402568a4f818701861fcc9098b751f6035f06e1900f1b6e026c1da046724283ff0afb95cf225828a85c20b9b18803494aa19554013c5a34b48169519e8003043a803c⟩,
⟨195,0x1bd7cdd092c3c01cc0e504041fa0f007083401620a804c02000d005a02c8104030005,50,0x6860fa215b02ae856a88140a24508858514400da032588cd944409fe2d1cb490cd3183a5a3c0a886ee0ef05a8434f06cc2d161d54678867f2d0a59f827885180a3428a843a8b8417363100a9015432b345290b4696902d2a33d0a5b803c⟩,
⟨196,0x1b22d6387801e00e106c03501a00c906002c415009b04c824410e060,19,0x484c7ec0fe72bea08387aa95cc2b9a57287810d7b1caa51906041012001e00306de14f2⟩,
⟨199,0x6d3b4dd9ba09403841500a104c81c4082005,4,0x1961d541f190ee⟩,
⟨205,0xdd5e6e849610107e83c01d20e106802c415008704001680b2041,43,0x51907430c08018e5730afa0ffc01885a845b68c9e19e42d1cb49168f2d16280006192172c8a5900b10161a01360278b4696902d2a349c67a14b9296e44b0515087517082e6c620000c1912550cb52803c⟩,
⟨237,0xdd5ea7446210007f03c01d20e106d03601ae0d0058828012208704001c40c0049,17,0x12b229a64ad857e164b2c76307ca220fe01e082c2c4078d2710ea3224acd16a5⟩,
⟨237,0x6eaf647a6f12588c42000fd07803a41c20da06c03401620a0048821c10005a,48,0x288038f468d141f28704e2c6490c8e10461cd8544131326ca4cc49ae16692cbc5884b0b963c2c7a58eca3e8c19290634a00768a7216da506ca3c0b5329ee5a40b470ccc2d1a21d46200d2519125668b528ba1195c53f067a003c⟩,
⟨307,0x1babd91ebdb4dd9d110484001e60e1068028013008003e01c40d006002c815808203a01800a4036005,24,0x17ba2b544b9881a08e02d881a4016a169a53d06658b9b2b345a3cb4596850ddc016802f82982a865a940a88778⟩,
⟨119,0x6eaf6479ba12588c41fa0f007483841a00b1054026010e08002d0164082018,69,0x14ba18cc4fbcb2e07b900ee1f18995882c1034208c23808cb16c40d200b5147816a63340b480a71283604ccac815742acc54ecaad005f00b40b7cabb957905300544377077809f41d540d2067f01da53f06570cf40af821d45c20b9b188034940060c892a865668b5280cd0768119c7fe15f7145413c45d085182d0a59f828d003c⟩,
⟨237,0x37579d1cdd092c4620fd07c03c01d20e106b83501a00c905882a014008704001680b2041,41,0x11812568395c72c939817f4534ca6a943829884f549ef8f622c26582cb37163d2c76307ca3e96a11a4e33c404d8b9b18803224b5280cd2c044850b49168f2d165a146dc8ffc2bee28a8781003c⟩,
⟨119,0x37579ba12588c41fa0f007483841a00b1054026010e08002d0164082018,44,0x28704f5460f0f622c765844b0494ba2822504c0768f021b7229c40d2168d16da2dd0b4814f2168e2e80b4a80772d1e5a2cb42967e09e2146028d03b417082e6c620000c1912550cb5280cd08ce3ff0afb8a2a⟩,
⟨237,0x3647a6f07481680b2019,10,0x539055a28362d4ca7b96902d1c5a3467a003c⟩,
⟨389,0x69b8496140054026010004101c00c005001c,11,0x1c582fe87c60c8618b82df86ab0eaa16702be0a2a⟩,
⟨119,0x1babcdd092c4620fd07803a41c20d005882a013008704001680b2041,16,0x2d2a5a40076968d030a149408f054c00ee28a843a800c1912550caaa16a5⟩,
⟨398,0x92c46210007e83e41c20d806802e8132091,11,0x59a484f963c22b24554a26106a201243e88961012⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨399,0xdd5892c4620fd07c03c01b40d806b02e81620a004c824410e08003f01a00b4041,30,0x4018adb2d162b5cb47859c161a2dd064f092e1a342e805cf8d6f1bc615f08960a2a10ea3494aaa159a2d4a36dc5ba8b842626403c67a003c⟩,
⟨119,0xdd5e6e849623107e83c01d20e106802c415008704001680b2041,40,0xf6327864707aa2d2e452c4ac149f2940063cb4696901a4e5a5404d8cf4031c4ad895a07f324263ec01b98dc31af836dc809007724283ff0afb95cf225828a85cd800c19125a94066803c⟩,
⟨399,0x19ba12588c02000fd07903841b00d40680280130018,6,0x2891180182230786201640⟩,
⟨400,0xdebec8f4df9ba12588c02000fd07483841a00a804c02000e205a02c8104060005,28,0x520b4c20303b40d98063c0b28a72147012805b6967e28362d4c278851a29ee5a40076968e2d1a2e6c64495132a86566867a003c⟩,
⟨307,0x1babd91ebdb4dd9ba12588c02000fd07083401620a804c02000e206802c8104030005,24,0x31e04cca389577183c13e836601a40cfe1d54b3f04f10a3415f0515087517082e6c6200d252a865a94b20003c⟩,
⟨307,0x6eaf6479ba12588c02000fd07803a41c20d005882a013008002d0164082005,17,0x1850a4a04782a60133032032b851508751912550caaa16a517425130b200b9b⟩,
⟨400,0x6f5f6459ba12588c02000fd07083601a00c00540260100018,16,0x31e51c4a790c1e2d1e1b30b45867f2d0a59f828d0c402c805a34b481695⟩,
⟨307,0x37579ba12588c02000fd07803a41c20d005882a013008002d0164082005,16,0x30a149408f054c03205a34b481695026628a843a8b9b1912550caaa16a5⟩,
⟨402,0x3757b23d7b69bf3741e008003dc1c20d8068032013208003881900c0030,15,0x10c063783e31a4e307ca41947e28f05a406290a7219985a3467a003c⟩,
⟨422,0x8c02000fd07c83841b40d80680280132060,9,0x134228fc2ff460f964021f44484a7e1661⟩,
⟨402,0xdd5ec8f5ed9ba11804001fa0f007483841b40d806802a01320800300104060005,22,0x65075507c643b80d3019218cc5300a0d14d519d0448487d14fc195c33d064495432d4a5900b30803c⟩,
⟨434,0x1b22d7a092c46010007e83c01d20e106c03401620a8050026410e041,19,0x5730afa0e861ff82dd0062168f2d16280090b81a617fa44b05150b8418805914a261640⟩,
⟨119,0x6eaf37424b07e83c01d20e106802c415008704001680b2041,23,0x3283aa83e321dc06c8b46969017405a540c9013317425130b200077019a550cb528875173631000060c89⟩,
⟨205,0x69b0180098,4,0xa3459f82ba1685⟩,
⟨307,0x3645ac7cdd092c3c010007e83841b00d40680280130018,5,0x5122300304860f0c40⟩,
⟨307,0x1baacdd092c1fa0e907083401740b1054026010005a02c8104020005,57,0x12950f7a46002fd04e009b80d8431408cb265659a4b2f163c2c7a04ccaa800132a7e54f803201510ef05a1c27e0755127e59f828b03b409e214682ad0a71147012805b694b729f850705a38b722d1e5a2c066857c225828a843a8b842cfe2e6c644968d2d205a54b4e803c⟩,
⟨402,0xd906bcc49605a,3,0x52805cf9697⟩,
⟨464,0x66e849623107e83c01d20e106802c415008704001680b2041,20,0x31c52dc679819216ea35ec6db90120266119c90a0ffc2bee573c5150b841736003003b803c⟩,
⟨307,0x1baacdd092c4600fd07803a41c20d005882a013008002d0164082005,40,0xc30119c46584fc0eaa1b30099967e031e145428c851a26561568a31944c14e22db4a5b94fc283832aca790b4716e45a3cb4580cd14542e10b3f8b9b19125a34b4816952d3a5900b30803c⟩,
⟨467,0xdd5092c3d00f807803a41b00a804c81800ac041,7,0x5a2c500168f242e2dc8b4e803c⟩,
⟨119,0x337424b07e83c01d20e106802c415008704001680b2041,35,0x18e0aa810d32a7e574006507782be61d547fe03e321dc404836601a6289852dc0e981332c8a59000e8168d2d205a54b4e8077225828a843a8b84173631000060c89⟩,
⟨307,0x10e86c02000ff07b03c01bc0c005882b015009b,5,0x1398256c4508909966e⟩,
⟨464,0x1babd91e9bf37424b11884001fa0f007483841a00c005882a014009804381f80b4059,40,0x1ca4510072b8d1a0a2450e07c292951f6004cc84d931326b84cc4b34965e2c7858f4b1d947d29063064a3c0b6d17422d4c28c169001da5a348960b9b18803494a7e0cf41a4e576cafb803c⟩,
⟨484,0x92c3c019a08003fc1fa0e106c03401740a0,8,0x225a46008cf8c1e183e51308960c40⟩,
⟨492,0x37afb23d3766e84960b605402600e206802080c0030005,15,0x1f183af848a00be05a814c0151119624a03aa967e09e21468aa1954c⟩,
⟨494,0x1a6e12588c443a1f80a004001fe0fd07c83c01c20d806b82c41500a002080e0050020,24,0xbae18b42e607e61f0a1c587d807d2213604cc9ae147d290644b051508752bb657dc393133129f859f84ad0755⟩,
⟨495,0x1babd91ebdb58f9a20fe066832010007483841b40d006482e814009b048821c0f805902b0104040014,15,0xdcc787032d1ba417308968b611a3a2d346dc941b2a5a5a9467a003c⟩,
⟨495,0x3757b23d36e74043a1fc0cd06402000ff07e83a41c20da06b03401740b1050026c13009104381680b205602080dc040019,30,0x7e21142233e374894a85f509b251c4136825b169601842ad0a7103de5a40a3c0ba117363494b47968b2a405a9467a054c01dc0030b3f003c⟩,
⟨464,0x3757b23cdd092c4620fd07803a41c20d005882a014009804381680b2041,41,0x149f03de07b835587260eaa04782a601ec266259a4b2f163c2c7a58ec0f201d0225821d45c20b9b0018322469480cd2a865550b5294fc19e8349c5070cae00ee5714aea8ffc242857dc515003c⟩,
⟨464,0x1babd91e6e849623107e83c01d20e106802c415009804381680b2041,16,0xeaa03b417803b407ca1b300e804671ff857dc515031a0af821d464496a5⟩,
⟨494,0x6eac4cc24b0f004001fa0e106c034014007e,9,0xd1a288050e0a238c1e183e31006928d27⟩,
⟨495,0x3647a6fcdd092c3c011c08003fc1fa0e9070834014209802d0164082005,12,0x289a51f404a947807685a40076968d2cfe2e84a260b9b⟩,
⟨464,0xdd5ec8f37424b07e83c01d20e106802c415009804381680b2041,41,0x5bf0e440b14b3e809720620f94b3f07260eaa04782a601ec03de1b300f7131326625984b2001d01a4e2838a7e0cae19e80c682be0875173600306448d2900ee544ca90152d2a865550b52803c⟩,
⟨495,0x6d3b64223111288742000ff07803a41bc0d806b83401920c005882a0136087,20,0x23024a3c72b8e59273004cc85914d329aa53109ef8f621e04580890a166e2c2636e47fe15f7⟩,
⟨535,0x6c8b58e24b09403581a80a804c01a0060005,7,0x1d5408f10c90a2c5a34b481695⟩,
⟨566,0x3757b22d63892c4620fd07c03c01d20e106c035c1a00b1054021c102041,23,0x485cb2101ef2c7a58eca3e81e41a4e2838b508c9e19e434a4b49101c28f83ff090a15f714545754896003c⟩,
⟨684,0x6c8b58e1e00cd04001fa0e106d03601a80d005d0280136060,4,0x230044b460f0c12⟩,
⟨722,0x22907c83c81d20c9,3,0x52f4a089413⟩,
⟨730,0xd3704a01800a804c01a0092018,3,0x59f828d04fc⟩,
⟨731,0x1a6e094030015009803401640aa049,2,0x16d055a⟩,
⟨566,0x6eaf645ac712588c41fa0f007483841b00d706a03401920b1054021c102041,15,0xab0b1f101c05a448507fe02362bee57548960a2a188034a4a79147c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨464,0x6eaf37424b07e83c01d20e106802c415009804381680b2041,53,0x3f00eaa025406603dd1ec406449ef8c5418b2074456a9438289a51f46938a0e2d423278679141a2c80585811b0f0214e20b6c10b968d16da5a40a790b472d2a0740aa1952d2a265a9443a8b842cfe2e6c0060c891a5201dcb49168f2d160334515003c⟩,
⟨566,0x3591a9bcd203f41c20dd04c006001a005,5,0x8609c02b548c01438⟩,
⟨307,0x337424b07e83c01d20e106802c415009804381680b2041,47,0x4a54b3481332bee58f0b1d9640289a08d8009806402a2520ca3e8755143659f8a9f15430a2c146816d855a14e25a3451c04a016da5a405a3969528382868b4e81d02d1e5a2c066912c14542e10b3f8b9b001832246948077⟩,
⟨398,0x24b11884001fa0f907803841b00d006002c4150099,4,0x31c48507fe15f7⟩,
⟨464,0x3757b2312583f41e00e907083601a00b10540264102041,23,0x420884a947127be518ca60148329aa33a09ae144c2cc259000c70d27141c43e8a7e0cae19e828a8694803c⟩,
⟨840,0xdd5892c4620fd07803a41c20d806802c415009904382040b4041,43,0x2e808a50b7419de5a3c9ef968b1ec4280090b96422c2659b8b1e963b03dc349c5070c9e256806489098e5a16ea4c4c7d80f3c1af6403c6e18db720243ff00c715f72b9e44b05150b84188034a40e8003c⟩,
⟨434,0xdd5e6e84960fd07803a41c20d806802c415009904382040b4041,18,0x65075507c643b80d90ba0289859001a4168d2d205a540e815432d4a00306448d29⟩,
⟨464,0xdd5092c46210007e83c01d20e106c03401620a804c821c0b4041,20,0x16da5178a500d7b2c822d20a7b16971b6e40480e98cf31ff80638afb95cf14542e10620003c⟩,
⟨119,0x19ba12583f41e00e907083401620a804381680b2041,48,0x62544486995412ba0114006515f314e201783aa968519403ff08ae941a21ba0f8c877101221b21b3067481a621f4074ca2616612c8a59000e8168d2d205a54b4e81b2026634a403b8c89225828a843a8b8417363100006003c⟩,
⟨307,0xce8092c28009804001fc082030,3,0x14682a1967e⟩,
⟨158,0x6eaf37424b08083f41e00e106802c415009804381680b2041,26,0x6196402c40586804f009b18fe04ccb469690199c5a546938cf4297252dc694887500185a3cb4580cd14545550b52803c⟩,
⟨195,0x6eaf64624b0f006682000fd07803841b00d005d02a01300910400168082030,34,0x3cc081a0eaa2c5cb468b0a15aa5a4066411981826466c8968133230051c4a1c0d27183c307c0f2101c174251308960c402d1e5a2c0668a2a2aa85668b528cae⟩,
⟨434,0xdd5ec8f5eda6f0fe07e02000fd07b83a01c20bc04001c40d0030,19,0x206856b0c6f2708349c63514c0290651fca3c16a22d205a38b46959a2d4a33d0a77803c⟩,
⟨434,0x6eaf647af6cdd092c3f81f808003f41ee0e807082f016c0a804c02000e206802080e0060005,9,0x1850a4a04780f601b21454550caaa16a5⟩,
⟨464,0x34de1c807403681b00d0048821c0e2069,4,0x1b5036e45390a9e⟩,
⟨467,0x37afb23d37092c1e00b6054026010007f0348104070030,13,0x7c60ebe1ff83cc08e10eaa232c099954c0b3815f0aaa0a2a⟩,
⟨840,0x6eaf6479ba12588c42000fd07803a01c20d806802c415009804382000b4041,39,0x421c9c3947128bc5364a418d2703a607400d90ba12290426c9b2892e29de4d5ca4313322cd25978b09963c2c7a58ec06192141ff857dcaea912c145421d400616a5195c53f067a003c⟩,
⟨464,0x1babd7b69bf37424b0e403e41ee0e806d03601a00b6054026010e08003881a4082030,15,0x1c9447081331a4e520c32194780d3c5a400e807942d1a28a8aaa16a5⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<88 then (if page<44 then (if page<22 then (if page<11 then (if page<5 then (if page<2 then (if page<1 then 0x7e1c8801f003d007600e801c8038006e00d801a8034006600c80188030005e00b8016802c005600a80148028004e00980128024004600880108020003e007800e801c0036006800c8018002e005800a8014002600480088010001e0038006800c001600280048008000e00180028004000600080008000 else 0x10001fc03f007d00f801ec03d007900f001d803a807400e601c8038807000de01b8036806c00d601a8034806800ce0198032806400c60188030806000be017802e805c00b6016802c805800ae015802a805400a601480288050009e0138026804c009601280248048008e01180228044008601080208040) else (if page<3 then 0x17e02f805e80bc017602e805c80b8016e02d805a80b4016602c805880b0015e02b805680ac015602a805480a8014e029805280a40146028805080a0013e027404e009a013202605020097012c025439c8094012602480488090011e0238046808c011602280448088010e02180428084010608d80410081 else (if page<4 then 0x208040c0810101020003fc0f600fe01fa03ec07d00f901f003dc07b00f501e803cc07900f101e003bc07700ec01d603a807480e801ce039807280e401c6038807080e001be037806e80dc01b6036806c80d801ae035806a80d401a6034806880d0019e033806600cb0194032406400c6018a030806080c0 else 0x28c05140a20143028405040a0013f027c04f409e013b027404e409c0137026c04d409a0132026004bc097012d025804ac09501290250049c09301250248048c09101210240047c08f011d0238046c08d01190230045c08b01150228044c08901110220043c087010d0218042c08501090210041c0830105))) else (if page<8 then (if page<6 then 0x30c06c80c20183030423700c0818002fe05f80be817c02f605e80bc817802ee05d80ba817402e605c80b8817002de05b80b6816c02d605a80b4016702cc05940b2016302c405840b0015f02bc05740ae015b02b405640ac015702ac05540aa015302a405440a8014f029c05340a6014b029405240a40147 else (if page<7 then 0x39407240e401c711b007180e281c4038607080e081c0037e06f80de81bc037606e80dc81b8036e06d80da81b4036606c406381b0035e06b80d681ac035606a80d481a8034e06940d201a3034406840d0019f033c06740ce019b033406600cb8196032a06500c98217032206340c6018b031406240c40187 else 0x420083c107020d0418082c10502090410081c10302050408080c1010201040007fc0ff01fd03f807ec0fd01f903f007dc0fb01f503e807cc0f901f103e007b40f581ea03d207a00f381e603ca078c0f101e103c0077c0ef01dd03b8076c0ed01d903b0075c0eb01d503a807480e881cf039c07340e601cb)) else (if page<9 then 0x4a40a881288250049e0938126824c049609281248248048e09181228244048609081208240047e08f811e823c047608e811c8238046e08d411a0233046408c4118022f045c08b4116022b045408a41140227044c089411202230442088010f821e043a087010d821a0432086010b02150428084c1090211 else (if page<10 then 0x5240a44148028f051c0a34146028b05140a241440287050c0a14142028305040a04140027f04fc09f413e027b04f409e413c027704ec09d413a027304e409c4138026f04dc09b4136026b04d409a4134026704cc0994132026304c40984130025f04bc097412e025b04b4096412c025704ac095412a0253 else 0x5a80b4c16882d0059e0b3816682cc05960b2816482c8058e0b1816282c411ba0b0c16102c105800afc15f02bd05780aec15d02b905700adc15b02b505680acc15902b105600abc15702ad05560aa815482a8054e0a9815282a405460a84150029f053c0a7414e029b05340a6414c0297052c0a5414a0293)))) else (if page<16 then (if page<13 then (if page<12 then 0x62c0c5418a031306240c44188030f061c0c34186030b06140c241840307060c0c14182030306040c0418002ff05fc0bf417e02fb05f40be417c02f705ec0bd417a02f305e40bc417802ef05dc0bb417602eb05d40ba417402e705cc0b9417202e305c40b8417002df05bc0b7416e02d905b00b5c16b02d5 else 0x6ae0d581aa835406a60d481a88350069e0d381a6834c06960d281a48347068c0d141a2034306840d041a0033f067c0cf419e033b06740ce419c0337066c0cd419a033306640cc4198032f065c0cb4196032b06540ca41940327064c0c94192032306440c84190031f063c0c7418e031b06340c6418c0317) else (if page<14 then 0x7340e641cc0397072c0e541ca039207220e401c7838e071a0e301c5038907100e1c1c3038507080e0c1c1038107000dfc1bf037d06f80dec1bd037906f00ddc1bb037506e80dcc1b9037106e00dbc1b7036d06d80dac1b5036906d00d9c1b3036506c80d8c1b1036106c00d7c1af035d06b80d681ac8358 else (if page<15 then 0x7b80f6c1ed03d907b00f5c1eb03d507a80f4820803d107a00f3c1e703cd07980f280cc83c9078e0f181e283c407860f081e083c0077e0ef81de83bc07760ee81dc83b8076e0ed81da83b407660ec81d883af075c0eb41d603ab07540ea41d403a7074c0e941d203a307440e841d0039f073c0e741ce039b else 0x83e107820e841c0836106820c8418082e105820a841408261048208840f081c1034206040b0814102420384050808100c201040108000ffc1ff03fd07f80fec1fd03f907f00fd41fa03f307e40fc41f803ef07dc0fb41f603eb07d417981f483e807ce0f981f2813107c80f8c1f103e107c00f7c1ef03dd))) else (if page<19 then (if page<17 then 0x8c2118022f845e08ba117022d845a08b2116022b845608aa1150229845208a21140227844e089a1130225844a089211202238446088a111022184420882110021f843e087a10ec21d0439087010dc21b0435086810cc2188430085e10b8216842c085610a82148428084e10982128424084610882108420 else (if page<18 then 0x946128825084a0093e127824e849c0936126824c8498092e125424a049309241244248048f091c1234246048b091412242440487090c1214242048309041204240047f08fc11f423e047b08f411e423c047708ec11d423a047308e411c4238046f08dc11b4236046b08d411a4234046708ca11902318462 else 0x9ce139827284e409c6138827084e009ba137026d84da09b2136026b84d609aa135026904d109a0133c26704cd0998132c26504c90990131c26304c50988130c26104c1098012fc25f04bd097812ec25d04b9097012dc25b04b5096612c825884b0095e12b825684ac095612a825484a8094e129825284a4)) else (if page<20 then 0xa5c14b4296052b0a5414a429405270a4c149429205230a441484290051f0a3c147428e051b0a34146428c05170a2c145428a018f0a261448288050f0a1c1434286050b0a14142428405070320140c281050109fe13f827e82da09f613e827c04f609ea13d027984f209e213c027784ed09d813ac27504e8 else (if page<21 then 0xaf215e02bb85760aea15d02b985710ae015bc2b680ed0ad815ac2b505690ad0159c2b305620ac215802af855e0aba15702ad855a0ab215502a985510aa0153c2a7054c0a9615282a485480a8e15182a285440a8615042a0053f0a7c14f029d853a0a7214e029b80fc0a6c14d429a05330a6414c4298052f else 0xb7416e42dc05b70b6c16d42da05b30b6416c42d805af0b5c16b42d605ab0b5416a42d385a60b4a16902d185a20b4216802cf859e0b3a16702cd859a0b3216602cb85960b2a16502c985920b2216402c7858e0b1a16302c5858a0b1216202c385860b0a16102c185820b0216002bf857e0afa15f02bd857a))))) else (if page<33 then (if page<27 then (if page<24 then (if page<23 then 0xbf417e42fc05f70bec17d42fa05f30be417c42f805ef0bdc17b42f605eb0bd417a42f405e70bca17902f185e20bc217802ef85de0bba17702ed85da0bb217602eb85d60baa17502e985d20ba217402e785ce0b9a17302e585ca0b9217202e385c60b8a17102e185c20b8217000c285bf0b7c16f42de05bb else 0xc7618e831c86380c6e18d831a86340c6618c831886300c5e18b8316862c0c5618a831486280c4e189831286240c46188831086200c3e187830e861c0c34186430c06170c2c185430a06130c241844308060f0c1c1834306060b0c14182430406070c0c181430206030c04180430005ff0bfc17f42fe05fb) else (if page<25 then 0xd081a0c34106810d0019fc33f067d0cf819e833c86780cee19d833a86740ce419c4338066f0cdc19b4336066b0cd419a433406670ccc199433206630cc41984330065f0cbc197432e065b0cb4196432c06570cac195432a06530ca21940327864e0c9a192c32506450c88190c32086400c7e18f831e863c else (if page<26 then 0xd88238c0b486c30d841b0436006bf0d7c1af435e06bb0d741ae435c06b70d6c1ad435a06b30d641ac435806af0d5c1ab435606ab0d541aa035386a60d4a1a9035186a10d401a7c34f069d0d381a6c34d06990d301a5c34b06950d281a4c34906910d201a3c347068d0d181a2c34506890d101a1c3430685 else 0xe141c2438407070e0c1c1438207030e041c0438006ff0dfa1bf037d86fa0df21be037b86f60dea1bd037986f20de21bc037786ee0dd81bac37486e80dce1b9837286e40dc61b8837086df0dbc1b7436e06db0db41b6436c06d70dac1b5436a06d20da21b3c36706cd0d981b2c36506c90d901b1c36306c5))) else (if page<30 then (if page<28 then 0xea21d403a7874e0e9a1d303a5874a0e921ba83a307450e881d0c3a107410e801cfc39f073d0e781cec39c07370e6a1cd039987320e621cc0397872e0e5a1cb039587280e4e1c9839287240e461c84390071f0e3c1c7438e071b0e341c6438c07170e2c1c5438a07130e241c44388070f0e1c1c34386070b else (if page<29 then 0xf321e603cb87960f2a1e503c987920f221e403c7878e0f1a1e2c3c507890f101e1c3c307850f081e0c3c107810f001dfc3bd877a0ef01ddc3bb07750ee81dcc3b907710ee01dbc3b7076d0ed81dac3b507690ed01d943b207630ec41d843b0075f0ebc1d743ae075b0eb41d643ac07570eac1d543aa0753 else 0xfbe1f783ee87dc0fb61f683ec87d80faa1f503e907d00f9c1f343e607cb0f941f243e407c70f8c1f143e207c30f841f043e007bf0f7c1ef43de07bb0f741ee43dc07b70f6c1ed43da07b30f641ec43d807af0f5c1eb43d607ab0f541ea43d407a70f4c1e943d207a30f441e843d0079f0f3c1e743ce079b)) else (if page<31 then 0x103e207840e881c1034206440c0817102c205440a08131024204439b0810101e2038406880c1016202809981d00186202040388061008200c0e9880110001ffc3ff07fd0ff61fe83fc87f80fee1fd83fa87f40fe61fc83f887f00fde1fb83f687ec0fd61fa83f487e80fce1f983f287e40fc61f883f087e0 else (if page<32 then 0x10c2218042f885e10ba217042d885a10b2216042b885610aa2150429885210a22140427884e109a2130425884a109221204238846108a211042188421082210041f883d107820ec41d0839107020dc41b0835106820cc4190831106020bc417082d105820a84148828104e20984128824104620884108820 else 0x1148228c45108a11140227c44f089d1138226c44d08991130225c44b0893122e22484488890111e2238446888c111622284448888110e2218442888411062208440888010fe21f443e087b10f421e443c087710ec21d443a087310e421c4438086f10dc21b4436086b10d221a0433872910ca21904318862)))) else (if page<38 then (if page<35 then (if page<34 then 0x11e223c047788ec11d623a847488e811ce238847088e011be237846d88da11b2235c46b08d411a0233c46708cd1198232c46508c91190231c46308c51188230c46108c1118022fc45f08bd117822ec45d08b9117022dc45b08b5116822cc45908b1116022bc45708ad115822ac45508a91150229c45308a5 else 0x129625284a48948128e25184a28944128625084a08940127e24f849e893c127624e849c8938126a24d04998932126224c0497892e125a24a84940927124a248c490091c122a244c48909111220243c487090d1218242c48509091210241c48309051208240c4810901120023fc47f08fd11f023d046908f3) else (if page<36 then 0x131a262c4c509891310261c4c309851308260c4c10981130025fc4bf097d12f825ec4bd097912f025dc4bb097512e825cc4b9097112e025bc4b7096d12d825ac4b5096912ce25984b2896412c625884b0896012be25784ae895c12b625684ac895812ae25584aa895412a625484a88950129e25384a6894c else (if page<37 then 0x139c27344e609cb139427244e409c7138c27144e209c3138427044e009bf137c26f44de09bb137426e44dc09b7136c26d44da09b3136426c44d809af135c26b44d609ab135426a44d409a7134c26943be89a4134626884d089a0133e26784ce899c133626684cc8998132a26504c98992132226404c7898e else 0x142428445080a0f141c28345050a091410281c5030a05140628085008a0013fe27f84fe89fc13f20d2003b809e013627dc4fb09f513e427c44f809ef13dc27b44f609eb13d427a44f409e713cc27944f209e313c427844f009df13bc27744ee09db13b427644ec09d713ac27544ea09d313a427444e809cf))) else (if page<41 then (if page<39 then 0x14b2296052b8a5614aa29505298a5214a229405278a4e149a29305258a4a149229205238a46148a29105218a421482290051f8a3e147a28f051d8a3a147228e051b8a35146828cc5190a31146028bc5170a2d145828ac5150a291450289c5130a24144628885100a1f143c287450e0a1b1432285c50b0a15 else (if page<40 then 0x15302a5c54b0a9515282a4c5490a9115202a3c5470a8d15182a2c16d8a8a15122a205438a86150a2a105418a8215022a0053f8a7e14fa29f053d8a7a14f229e053b8a7614ea29d05398a7214e229c05378a6e14da29b05358a6a14d229a05338a6614ca29905318a6214c2298052f8a5e14ba297052d8a5a else 0x15b22b6056b8ad615aa2b505698ad215a22b405678ace159a2b305658aca15922b205638ac6158a2b105618ac215822b0055f8abe157a2af055d8aba15722ae055b0ab515682acc5590ab115602abc5570aad15582aac5550aa915502a9c5530aa515482a8c5510aa115402a7c54f0a9d15382a6c54d0a99)) else (if page<42 then 0x16342c6458c0b17162c2c5458a0b1316242c445880b0f161c2c345860b0b16142c245840b07160c2c145820b0316042c045800aff15fc2bf457e0afb15f42be457c0af715ec2bd457a0af315e42bc45780aef15dc2bb45760aeb15d42ba45740ae715cc2b945718ae215c22b8056f8ade15ba2b7056d8ada else (if page<43 then 0x16b62d685ac8b5816ae2d585aa8b5416a62d485a88b50169e2d385a68b4c16962d285a48b48168e2d185a28b4416862d085a08b40167e2cf859e8b3c16762ce459c0b37166c2cd459a0b3316642cc45980b2f165c2cb45960b2b16542ca45940b27164c2c945920b2316442c845900b1f163c2c7458e0b1b else 0x174c2e945d20ba3174406485d08ba0173e2e745ce0b9b11a62e605cb8b9217222e405c78b8e171a2e305c58b8a170c2e145c20b8317042e045c00b7f16fc2df45be0b7b16f42de45bc0b7716ec2dd45ba0b7316e42dc45b80b6f16dc2db45b60b6a16d22da05b38b6616ca2d885b08b6016be2d785ae8b5c)))))) else (if page<66 then (if page<55 then (if page<49 then (if page<46 then (if page<45 then 0x17d22fa05f38be617ca03105f20be317c42f845f00bdf17bc2f745ee0bda17b22f605eb8bd617aa2f505e98bd217a22f385e68bcc17962f285e48bc8178e2f145e20bc317842f045e00bbf177c2ef45de0bbb17742ee45dc0bb7176c2ed45da0bb317642ec45d80baf175c2eb45d60bab17542ea45d40ba7 else 0x185a30b06158c2a185230a06138c26044430946120c23184430846100c1f183c307460d8c1a1832306060b0c13182430446080c0f181c30346060c0b1814302460402ac180e30186028c04180630086008c0017fe2ff80d30bfd17f82fec5fd0bf917f02fdc5fb0bf417e42fc45f80bef17da2fb05f58bea) else (if page<47 then 0x18de31b86368c6c18d631a86348c6818ce31986328c6418c431846300c5f18bc317462e0c5b18b4316462b8c5618aa31506298c5218a231406278c4e189a31306258c4a189231206238c46188a31106218c421882310061f8c3e187a30f04720c3b187230e061b8c36186a30d06198c32186230c06178c2e else (if page<48 then 0x196432c46580caf195c32b46560cab195432a46540ca7194c32946520ca3194432846500c9f193c327464e0c9b1934326464c0c97192c325464a0c93192432446480c8f191c32346460c8b191432246440c87190c32146420c831902320063f8c7e18fa31f063d0c7918f031dc63b0c7518e631c86388c70 else 0x19ea33d06798cf219e233c06778cee19da33b06758cea19d233a06738ce619ca33906718ce219c21ff06700cdf19bc337466e0cdb19b4336466c0cd719ac33546698cd219a233406678cce199a33306658cca199233206638cc6198a33106618cc21982330065f8cbe197a32f065d8cba197232e065b8cb3))) else (if page<52 then (if page<50 then 0x1a7c34f069d8d3a1a7234e03a40d371a6c34d469a0d331a6434c46980d2f1a5c34b46960d2b1a5434a44730d281a4e34980f70d251a48348c6910d211a40347c68f0d1d1a38346c68d0d191a30345c68b0d151a28344c6890d111a20343c6870d0d1a1234206838d061a0a34106818d02007833e067b8cf6 else (if page<51 then 0x1afc35f46be0d7b1af435e46bc0d771aec35d46ba0d731ae435c46b80d6f1adc35b46b60d6b1ad435a46b40d671acc35946b20d631ac435846b00d5f1abc35746ae0d5b1ab435646ac0d571aac35546aa0d531aa435446a80d4f1a9c35346a60d4b1a9435246a40d471a8c35146a20d431a8435046a00d3f else 0x1b7e36f86de8dbc1b7636e86dc8db81b6e36d86da8db41b6636c86d88db01b5e36b86d68dac1b5636a86d48da81b4e36986d28da41b4436846d0087e1b3c36746ce0d9b1b3436646cc0d971b2c36546ca0d931b2436446c80d8f1b1c36346c60d8b1b1436246c40d871b0c36146c20d831b0436046c00d7f)) else (if page<53 then 0x1c0037fc6ff0dfd1bf837ec6fd0df91bf037dc6fb0df51be837cc6f90df11be037bc6f70ded1bd837ac6f50de91bd0379c6f30de51bc837886f08de01bbe37786ee8ddc1bb637686ec8dd81bae37586ea8dd41ba637486e88dd01b9e37386e68dcc1b9637286e48dc81b8e37186e28dc41b8637086e08dc0 else (if page<54 then 0x1c82390071f8e3e1c7a38f071d8e3a1c7238e071b8e361c6a38d07198e321c6038bc7170e2d1c5838ac7150e291c50389c7130e251c48388c7110e211c40387c70f0e1d1c38386c70d0e191c30385c70b0e151c28384c7090e111c20383c7070e0d1c18382c7050e091c10381c7030e051c08380c7010e01 else 0x1d023a0073f8e7e1cfa39f073d8e7a1cf239e073b8e761cea39d07398e721ce239c07378e6e1cda39b07358e6a1cd239a07338e661cca39907318e621cc2398072f8e5e1cba397072d8e5a1cb2396072b8e561caa39507298e521ca239407278e4e1c9a39307258e4a1c9239207238e461c8a39107218e42)))) else (if page<60 then (if page<57 then (if page<56 then 0x1d803afc75f0ebd1d783aec75d0eb91d703adc75b0eb51d683acc7590eb11d603abc75701ef1d5a3ab07558eaa1d523aa07538ea61d4a3a907518ea21d423a8074f8e9e1d3a3a7074d8e9a1d323a6074b8e961d2a3a507498e921d223a407478e8e1d1a3a307458e8a1d123a207438e861d0a3a107418e82 else 0x1dfe3bf877e8efc1df63be877c8ef81dee3bd877a8ef41de63bc87788ef01dde3bb87768eec1dd63ba87748ee81dce3b987728ee41dc63b887708ee01dbe3b7876e87471db83b6c76d0ed91db03b5c76b0ed51da83b4c7690ed11da03b3c7670ecd1d983b2c7650ec91d903b1c7630ec51d883b0c7610ec1) else (if page<58 then 0x1e7e3cf879e8f3c1e763ce879c8f381e6e3cd879a8f341e663cc87988f301e5e3cb87968f2c1e563ca87948f281e4e3c987928f241e463c887908f201e3e3c7878e8f1c1e363c6878c8f181e2e3c5878a8f141e263c487888f101e1e3c387868f0c1e163c282ab0f091e103c1c7830f051e083c0c7810f01 else (if page<59 then 0x1f063e087c08f801efc3df47be0f7a1ef23de07bb8f761eea3dd07b98f721ee23dc07b78f6e1eda3db07b58f6a1ed23da07b38f661eca3d907b18f621ec23d807af8f5e1eba3d707ad8f591eb03d5c7ab0f541ea63d487a88f501e9e3d387a68f4c1e963d287a48f481e8e3d187a28f441e863d087a08f40 else 0x1f863f087e08fc01f7e3ef87de8fbc1f763ee87dc8fb81f6e3ed87da8fb41f663ec87d88fb01f5e3eb87d68fac1f563ea87d48fa81f4e3e987d28fa41f463e887d08fa01f3e3e787ce8f9c1f363e687cc8f981f2e3e587ca8f941f263e487c88f901f1e3e387c68f8c1f163e287c48f881f0e3e187c28f84))) else (if page<63 then (if page<61 then 0x200c40148021003200440048000fff1ffc3ff47fe0ffb1ff43fe47fc0ff71fec3fd47fa0ff31fe43fc47f80fef1fdc3fb47f60feb1fd43fa47f40fe71fcc3f907f18fe21fc23f7c7ef0fdd1fb83f6c7ed0fd91fae3f587ea8fd41fa63f487e88fd01f9e3f387e68fcc1f963f287e48fc81f8e3f187e28fc4 else (if page<62 then 0x2088410c8211041208040fc81f103d0ece40f081d903a207240e081b903609ee40d481a1033206440c4818102f205c40b4816102b205440a48141027204c4094812102320444084810101f203c407480e101b2034406480c1017202c405480a101320244044808100f201c4034806100b201440248041007 else 0x21064208840908020fe41f883e907c20f641e883c907820ee41d883a907420e641c8838907020de41b8836886620d841ac835106920d0419c833106520c8418c831106120c0417c82f105d20b8416c82d105920b0415c82b105520a8414c829099620a2413c827104d2098412c82510492090411c8231045)) else (if page<64 then 0x2186430886090c0217e42f885e90bc217642e885c90b8216e42d885a90b4216642c885890b0215e42b885690ac215642a885490a8214e429885290a42146428885090a0213e427884e909c2136426884c9098212e425884a9094212642488489090211e4238846908c211642288449088210e42188429084 else (if page<65 then 0x2204440488010ff21fc43f487e10fb21f443e487c10f721ec43d487a10f3031c43c487810ef21dc43b487610eb21d443a487410e721cc439487210e321c4438487010df21bc437486e10db21b4436486c10d721ac435486a10d321a4434486810cf219c433486610cb2194033486490c8218e431886290c4 else 0x228445048a0113f227c44f489e113b227444e489c1137226c44d489a1133226444c4898112f225c44b4896112b225444a48941127224c4494892112322444484890111f223c447488e111b2234446488c1117222c445488a111322244444888110f221c4434886110b221444248841107220c44148821103))))) else (if page<77 then (if page<71 then (if page<68 then (if page<67 then 0x230a46108c19182230246008bf917e22fa45f08bd917a22f245e08bb917622ea45d08b9917222e245c08b7916e22da45b08b5916a22d245a08b3916622ca45908b1916222c245808af915e22ba45708ad915a22b245608ab915622aa45508a9115122a0453c8a7114d229845248a41147228c45148a21143 else 0x238a47108e191c2238247008df91be237a46f08dd91ba237246e08db91b6236a07908da11b3236246c08d791ae235a46b08d591aa235246a08d391a6234a46908d191a2234246808cf919e233a46708cd919a233246608cb9196232a46508c99192232246408c7918e231a46308c5918a231246208c39186) else (if page<69 then 0x240c481490212032404480490011ff23fc47f48fe11fb23f447e48fc11f723ec47d48fa11f323e447c48f811ef23dc47b48f611eb23d447a48f411e723cc47948f211e323c447848f011df23bc47748ee11db23b447648ec11d723ac47548ea11d323a447448e811cf239c47348e611cb239447248e411c7 else (if page<70 then 0x248c4914922124324844904920123f247c48f491e123b247448e491c1237246c48d491a1233246448c4918122e245a48b0915922a245248a09139226244a4890911922224424880323121f243c487490e121b2434486490c1217242c485490a121324244844908120f241c4834906120b241448249041207 else 0x25104a1c943128525084a0c9411281250049fc93f127d24f849ec93d127924f049dc93b127524e849cc939127124e049bc937126d24d849ac935126924d0499c933126524c8498c931126124c0497c92f125d24b8496892c125724ac495492a125324a44944928124f249c4934926124b249449249241247))) else (if page<74 then (if page<72 then 0x25944b2496412c7258c4b1496212c325844b0496012bf257c4af495e12bb25744ae495c12b7256c4ad495a12b325644ac495812af255c4ab495612ab25544aa495412a7254c4a9495212a325444a84950129f253c4a7494e129b25344a6094b9296252a4a50949929225224a40947928e251a4a2c9451289 else (if page<73 then 0x26164c289849308260e4c18982930426064c08980930025fe4bf897e92fc25f64be897c92f825ee4bd897a92f425e64bc897892f025de4bb897692eb25d44ba497412e725cc4b9497212e325c44b8497012df25bc4b7496e12db25b44b6496c12d725ac4b5496a12d325a44b4496812cf259c4b3496612cb else 0x26964d289a49348268e4d189a2934426864d089a09340267e4cf899e933c26764ce899c9338266e4cd899a933426664cc89989330265e4cb8996932c26564ca89949328264e4c98992932426464c889909320263e4c7898e931c26364c6898c9318262e4c5898a931426264c489889310261e4c38986930c)) else (if page<75 then 0x271a4e309c5938a27124e209c39386270a4e109c1938227024e009bf937e26fa4df09bd937926f04ddc9bb137526e64dc89b8937026de4db89b6936c26d64da89b4936826ce4d989b2936426c64d889b0936026be4d789ae935c26b64d689ac935826ae4d589aa935426a64d489a89350269e4d389a6934c else (if page<76 then 0x279c4f349e613cb27944f249e413c7278c4f149e213c327844f049e013bf277c4ef49de13bb27744ee49db93b6276a4ed09d993b227624ec09d793ae275a4eb09d593aa27524ea09d393a6274a4e909d193a227424e809cf939e273a4e709cd939a27324e609cb9396272a4e509c9939227224e409c7938e else 0x281e5038a06940c28165028a041407280c5014a02140328045004a0013ff27fc4ff49fe13fb27f44fe49fc13f727ec4fd49fa13f327e44fc49f813ef27dc4fb49f613eb27d44fa49f413e727cc4f949f213e327c44f849f013df27bc4f749ee13db27b44f649ec13d727ac4f549ea13d327a44f449e813cf)))) else (if page<82 then (if page<79 then (if page<78 then 0x28a0513ca27144d2898512ca2514492890511ca2314452888510ca211441288050fca1f143d287850eca1d1439287050dca1b1435286850cca191431286050bca17142d285850aca1514292850509ca1314252848508ca1114212840507ca0f141d2838506ca0d02d228325060a0b141428265048a089410 else 0x2920523ca47148d2918522ca4514892910521ca4314852908520ca411481290051fca3f147d28f851eca3d147928f051dca3b147528e851cca39147128e051bca37146d28d851aca35146928d0519ca33146528c8518ca31146128c0517ca2f145d28b8516ca2d145928b0515ca2b145528a8514ca291451) else (if page<80 then 0x29a0533ca6714cd2998532ca6514c92990531ca6314c52988530ca6114c1298052fca5f14bd297852eca5d14b9297052dca5b14b5296852cca5914b1296052bca5714ad295852aca5514a92950529ca5314a52948528ca5114a12940527ca4f149d2938526ca4d14992930525ca4b14952928524ca491491 else (if page<81 then 0x2a20543ca87150d2a18542ca8515092a10541ca8315052a08540ca8115012a0053fca7f14fd29f853eca7d14f929f053dca7b14f529e853cca7914f129e053bca7714ed29d853aca7514e929d0539ca7314e529c8538ca7114e129c0537ca6f14dd29b8536ca6d14d929b0535ca6b14d529a8534ca6914d1 else 0x2aa0553caa7154d2a98552caa515492a90551caa315452a88550caa115412a8054fca9f153d2a7854eca9d15392a7054dca9b15352a6854cca9915312a6054bca97152d2a5854aca9515292a50549ca9315252a48548ca9115212a40547ca8f151d2a38546ca8d15192a30545ca8b15152a28544ca891511))) else (if page<85 then (if page<83 then 0x2b20563cac7158d2b18562cac515892b10561cac315852b08560cac115812b0055fcabf157d2af855ecabd15792af055dcabb15752ae855ccab915712ae055bcab7156d2ad855acab515692ad0559cab315652ac8558cab115612ac0557caaf155d2ab8556caad15592ab0555caab15552aa8554caa91551 else (if page<84 then 0x2ba65748ae895d02b9e5738ae695cc2b965728ae415c72b8c5714ae215c32b845704ae015bf2b7c56f4ade15bb2b7456e4adc15b72b6c56d4ada15b32b6456c4ad815af2b5c56b4ad615ab2b5456a4ad415a72b4c5694ad215a32b44567cacf159d2b38566cacd15992b30565cacb15952b28564cac91591 else 0x2c265848b0896102c1e5838b06960c2c165828b0496082c0e5818b0296042c065808b0096002bfe57f8afe95fc2bf657e8afc95f82bee57d8afa95f42be657c8af895f02bde57b8af695ec2bd657a8af495e82bce5798af295e42bc65788af095e02bbe5778aee95dc2bb65768aec95d82bae5758aea95d4)) else (if page<86 then 0x2ca8594cb2916512ca0593cb27164d2c98592cb2516482c8e5918b2296442c865908b2096402c7e58f8b1e963c2c7658e8b1c96382c6e58d8b1a96342c6658c8b1896302c5e58b8b16962c2c5658a8b1496282c4e5898b1296242c465888b1096202c3e5878b0e961c2c365868b0c96182c2e5858b0a9614 else (if page<87 then 0x2d285a4cb4916912d205a3cb47168d2d185a2cb4516892d105a1cb4316852d085a0cb4116812d0059fcb3f167d2cf859ecb3d16792cf059dcb3b16752ce859ccb3916712ce059bcb37166d2cd859acb3516692cd0599cb3316652cc8598cb3116612cc0597cb2f165d2cb8596cb2d16592cb0595cb2b1655 else 0x2d4a5a90b5196a22d425a80b4f969e2d3a5a6cb4d16992d305a5cb4b1695))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 16, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<5584) : wantedMask i=outRhs i := by
  by_cases hh44 : i<2816
  · by_cases hh22 : i<1408
    · by_cases hh11 : i<704
      · by_cases hh5 : i<320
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
            · by_cases hh4 : i<256
              · have h := outPg192 ⟨i-192,by omega⟩
                rw [show 192+(i-192)=i by omega] at h
                exact h
              · have h := outPg256 ⟨i-256,by omega⟩
                rw [show 256+(i-256)=i by omega] at h
                exact h
        · by_cases hh8 : i<512
          · by_cases hh6 : i<384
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
          · by_cases hh9 : i<576
            · have h := outPg512 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
            · by_cases hh10 : i<640
              · have h := outPg576 ⟨i-576,by omega⟩
                rw [show 576+(i-576)=i by omega] at h
                exact h
              · have h := outPg640 ⟨i-640,by omega⟩
                rw [show 640+(i-640)=i by omega] at h
                exact h
      · by_cases hh16 : i<1024
        · by_cases hh13 : i<832
          · by_cases hh12 : i<768
            · have h := outPg704 ⟨i-704,by omega⟩
              rw [show 704+(i-704)=i by omega] at h
              exact h
            · have h := outPg768 ⟨i-768,by omega⟩
              rw [show 768+(i-768)=i by omega] at h
              exact h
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
        · by_cases hh19 : i<1216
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
    · by_cases hh33 : i<2112
      · by_cases hh27 : i<1728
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
            · by_cases hh26 : i<1664
              · have h := outPg1600 ⟨i-1600,by omega⟩
                rw [show 1600+(i-1600)=i by omega] at h
                exact h
              · have h := outPg1664 ⟨i-1664,by omega⟩
                rw [show 1664+(i-1664)=i by omega] at h
                exact h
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
      · by_cases hh38 : i<2432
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
        · by_cases hh41 : i<2624
          · by_cases hh39 : i<2496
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
          · by_cases hh42 : i<2688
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
  · by_cases hh66 : i<4224
    · by_cases hh55 : i<3520
      · by_cases hh49 : i<3136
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
            · by_cases hh48 : i<3072
              · have h := outPg3008 ⟨i-3008,by omega⟩
                rw [show 3008+(i-3008)=i by omega] at h
                exact h
              · have h := outPg3072 ⟨i-3072,by omega⟩
                rw [show 3072+(i-3072)=i by omega] at h
                exact h
        · by_cases hh52 : i<3328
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
          · by_cases hh53 : i<3392
            · have h := outPg3328 ⟨i-3328,by omega⟩
              rw [show 3328+(i-3328)=i by omega] at h
              exact h
            · by_cases hh54 : i<3456
              · have h := outPg3392 ⟨i-3392,by omega⟩
                rw [show 3392+(i-3392)=i by omega] at h
                exact h
              · have h := outPg3456 ⟨i-3456,by omega⟩
                rw [show 3456+(i-3456)=i by omega] at h
                exact h
      · by_cases hh60 : i<3840
        · by_cases hh57 : i<3648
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
          · by_cases hh64 : i<4096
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
    · by_cases hh77 : i<4928
      · by_cases hh71 : i<4544
        · by_cases hh68 : i<4352
          · by_cases hh67 : i<4288
            · have h := outPg4224 ⟨i-4224,by omega⟩
              rw [show 4224+(i-4224)=i by omega] at h
              exact h
            · have h := outPg4288 ⟨i-4288,by omega⟩
              rw [show 4288+(i-4288)=i by omega] at h
              exact h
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
        · by_cases hh74 : i<4736
          · by_cases hh72 : i<4608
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
      · by_cases hh82 : i<5248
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
            · by_cases hh81 : i<5184
              · have h := outPg5120 ⟨i-5120,by omega⟩
                rw [show 5120+(i-5120)=i by omega] at h
                exact h
              · have h := outPg5184 ⟨i-5184,by omega⟩
                rw [show 5184+(i-5184)=i by omega] at h
                exact h
        · by_cases hh85 : i<5440
          · by_cases hh83 : i<5312
            · have h := outPg5248 ⟨i-5248,by omega⟩
              rw [show 5248+(i-5248)=i by omega] at h
              exact h
            · by_cases hh84 : i<5376
              · have h := outPg5312 ⟨i-5312,by omega⟩
                rw [show 5312+(i-5312)=i by omega] at h
                exact h
              · have h := outPg5376 ⟨i-5376,by omega⟩
                rw [show 5376+(i-5376)=i by omega] at h
                exact h
          · by_cases hh86 : i<5504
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<5798, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank73830) j)) : ∀ i<5584, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  exact U25CarryPilot.exactCore
