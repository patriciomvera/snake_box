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
    let pair : Nat × Nat := if page<88 then (if page<44 then (if page<22 then (if page<11 then (if page<5 then (if page<2 then (if page<1 then (0x1404081d0705032eab028b3001804f0908100804019d0c40030d03150702028d432eac02eb064238080f111f0b03019c31e128561107020f08210a0401c0201807040302b301c0201906050336e31c03112702021108022f32ff55018b100807320f090203c4041c19040303c8041c09100c06022f8501eb04400c307f090107201f0c0303c0082418040303c00829130403019d5b2eab02bb552b4020080501c3041910040401f630e601c0160a09070f0803019d5b30e6018040160a10010e0a0336f21c25030503c520020518031d070c05031b02a201d920010f040b0803048632a9640a0c0614070436ef100f0520030d070436fb182403090309070201b5030903211808080804080b025b33a10401a4040c030306090203ad04030c3d050303b1010703ad04031138050336ee04350305040321140321060336f22d0803041d060337820c2518040301b55b34ed1112130b0d080303b00451030402bd33d2205b39050401d50a0c1a04042d33cf0180220d2506053793010603d5010603d1010603cd010603c9010603c5010603c020020501d729120e051006040a100f050c010e050b050804030d010205020034e801012eef02cb261909081f018d08010183010131ba1f200908703c070103a938040321050130a303b357201d050133d001801a03010c0401d70a07070c0415090108019f1009172107080d09012eef02ea40019104022eef03aa08018904021001d11b010209040c080101c0201c0309050137a401020402040300,558) else (0x3c01031c01030c01032f8502b301e11e08040807012d32cf0180700c06013d080236e6052b1421050203db2fb103a310542018070201bb061a24040333815001901c03110602110e050c140b0d070230a40482020601b433fb01b629120e150808021b02bb1601b119100f070330fa01b60c3607090106080903039b3a080715030507080106010133d973450107071f0702049d329c0204081f10200a0710160c02019d5b30e601801f280f0a1001150b0202a101a9480107100313080233db01d71c050730060333fb01b6014107100f07021c0f140d07080705080133c618474004023c0102039d300c03240502328c08670303202002021c010234e8251c03140502300103101002020c010233d42001970303380103180103080802020404020132a77c0460070950070232d357204039050532d377402910010e070331b8297e180406018732ff020832a701e0020701a70a0e0208050435bb01072d33d901e010010707070301e007090b040401bd01d71a030501d709110a0441060201d7190b04033e060204872f8503b3231d143c070236d7032404282506023484671040392f060304872f8603b240280504049d2ebc03ee100f21071907210a0201c0300f031e0502318a018040200404318a0180411f040433d44017091805032d02a530e62f1008396008042eea1b02bb166a40201018090203b1030809270503378a0425071503050700,523)) else (if page<3 then (0x2d02a5318601830434200704018732ff38019f09110e0821090331861f1c0401a11c0603019d5b30e672020c2f1808071a0b0302e9019d32d40c10200a1708032f8502bb01c106190504019c2f8503a340180f111008036001900f091820010f080302bb01af14030602bb01c0031d04054601dd1801c016020807090f0a02318a0180610304318a7b085e18050320401f09080f11110803019f1031030501af1120011005032d338b1f20080199060501c0011f030501c1061910010e0602019f1c44030334e820020401c11a0204019f300c24040334e825020432ff506b20051f060303c51b0c030333ad01c31821040401c0201c03040301e11c0203033a03d61a02010c060201fc030309040201c11628030332c202e901bd02260503028f2d33c60c0401a10604378a09200b040333b101b7071921050401c020020501c11f18030436977309030908010f07090301e118060303338d03d8380319010408080231881f1c044557290708022d02a52d32a8045c06042d329801c101f00b04350703063004080304150703378a010603c0010603bc042510040331863b040801991c0c070301c13b0309030c060101c020100f04030c25110709030c0309090101e02f32a5570801910843080201e01008073c05023801022020020218010230010310100202329601c03f10040336a04338040117070c08022d01f731a71c044501800b080208010231c60417210701880408050900,536) else (if page<4 then (0x4872f8503ea0c38050336f60c14240403028e34e80722180304070237820c2c0202140601319e5b200907300643080202a5328804082f2029070201b401b501b42eef03950e1027092711180c0231865b2011353b060331884f350704311b2108130a0101b55b01f72f8502eb0181460703019d31a901eb030307071002120a012eef02b35d234f0809220802318a01800858180a0602328a5d030117010207080201c00f020501c30c111f040301c02f1003110501328804018303024001023001022f85028b01ff0a07100b0702080102041002015b31be0395130902010839090201b434bd0265020c360301230a0236da0107038c182904061e0602019c0b0c2a0401090218090231bc03ea340d040f060301b63086039f4b231e040609150a0235a6172a04060e10070231b47e020c551b0c070201b901e0080f0508030930080f0b010201f72f8502b320600187070231936818405705022d2f33f1026319060433fe17020501a70a020733d70180080707020f070334b30198010e040301e0100b04040333ac10107504052d32cf01807012050433d1700c0604040180700f030138060232d10180700c0606060301d709100f0533060231863b0410018c050334e24f01190f083007022f8502b3018040202706023192743b1819050303db31ff0c0401ac111f070236e605300f040336eb2b11031c05025a33de205137050434a601b730030401c027020431e121380718081807035b019d329b7c11050301b5019d32df38030e060308130908040301c03008030401c1300707040336f22d0b04180c050700,587) else (0x318a018040200f0503328a260e0c171107091b090133a31812025a1102053b1a0a0132ff506b041c050336e313090314050301bb140c240402000636eb3c0204038c0c350c031006025a32fb20401f1a0f200c090234d432091407050236da250335040303ad0403082d0503601f0908030c21070301c708111c03050201bb061a0304601f06031722060301bb061f1d0218060133d160100309062f16080101c0201c030315060101e0130c032d050232fd28580f2005032008781f040301b7180828040232c63740492805032e2d33af01be061427070232c46e0c06402e21070201f92f8503ea0921050301c10e1203032f8502d80192200a1e06022d35b009071808111708022d33fb01b7030533fb420273040533f9300186013018060330a302f043082810200f080301c00120030410570a4f270a0e07032d35ae45030401c038020401b72819030435b2350408040436a05f210707050301c039020401f1070106040301b22317030401c126140410050236ef11070729050301b501cb318a3e126e1921080301b55b01f72f8502eb018821070401b70a2003040187339d021c124e041b070a190b0401b718020533b101be11030501c00f12030431a27a060838200117080302ff30f931019738050401c02f020401c12e020432f003f63018040432f004b7020504a80f0709040301e32d01f72f850494120507080201c00116220403019901020b3704180614050a00,533)))) else (if page<8 then (if page<6 then (0x31f32070030301882d02bc2eef4f0401f803060f0725060e10180f092709082b160101805b150c030917070236e6240c14040236da301d032805015b33ae1b027c0f3a0902270a0101b5019d2f8603b3271632070231b801800838040331b8018002052eef02b33d4304052eef02b35d2337092f0702019d2f8602d3370709212027090331b8018037030401b52eef03da101805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09032f8502a20191430c050334e8070a072005021f01402830050304872ee903f6102005032f8502b301804017050301b72808180402029059019d31e170030c21070f110b0230a302a34d4b28300603019d2f8602a30198280d23070334970807110f050201c11e020401ef010701bd2001b61a080712070301b5019d32b926013007030e090201da071f0304030702021b050401d6030710080719070332c7600187030432fd28580827050433df01f8020501c01f020501885b34ed0208070811080330fc019008292f050403860d0102190607110804048631d97b0507370208080302e9019d32e0091b0c07020107070b0231a93001873a04042d33f901df1208062407012d33f901df120e050301c01f19030430fc0190085808070321080101c0011f1807126207024001022d33d901f0080724060220010232a96e0c0904020801020420020136da28020636fa081904060e1f07012d01f931866f1c042c251c0902019d5b30e672020c2f1808071a0b02318a018008391f1806024330df7a064021060331850185241802021c0401170a0231e628100b04190603019d5b30e672020c2f180f0a0a0302eb33ec03300c0a07101b050a00,614) else (if page<7 then (0x35a60b010c040336da1104031c050235a9083860040331924f101503380603018733f21c18040202e833f21c0711050201b52d33d004019405042d31d101f807113057070401e12d34cc1c090f060236da1c09030436e31804030c050201d70910010806060201b55b33e7600102250b04440a011b02834902018c09100f080301e0100807040301d709100b040341070101e133844043210502101002021801030c0c04090403080802021c01030c0103040440030136e308040321050203a4180403113f060101e001b43192473907082830090233d23037030335c103023b11201720080234a2200840381f060231865b20083d1b0602318a0180083817050232b206083809020c070201f92f8502b301804f050333d4371803032f8502b30180400f083c0701432d32900a1e37213b08012ebb02a728018008100f3005370a01019d31a90180401f05042f853f02fc2f18080735080130a102b31818271107114009032eef02b33d4308382033080131b87a060859050201f92f8503b337040303db31d45b09082f2a070233ce06084f040333ce010631b87a0640170a060231b86f0b0e1f31093208012e32d650121e37200b310901038c0c090329050436f2010603a410020510038c1c09031904062d09012e019d31a9303008187808025b30fc02a352022c103038090201f730cf018010313706022f853f02fc03053192740c2f1805032d33a4028408384f010207180a04030c0c150705032d33b12801c80f190b0419090231f3010501cb31a930302067112b050900,571) else (0x2df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301f008060141050101b7390203082058680808060107120f0b0201c0300807040230030606040201c038060121050101c02502180819060101c0201807040201b7291b04040201c0201e030301c038060111050102d75028060105040612100a01338c048a020f07050407050e0a011001d0100e010504060a0901019d020849040301c020100f0402019f213e030301c0201e030301c030020401e0100e010905012c040802051d04070101b1020e020d053c070201e102060205051c070230b630024e304f0504081002120c030201de020e020d050402060a0031c204052801c305012d30fc02b3423e01930601018701e132f6106c0c0b610801048931e10205318958042d0403048931a6600c2f050231865b20081c0503318601800c131c050235a9083851040335d5404504080f5c070132f326020c67050332d47010370953060102b343020402db1b3d4104022602b31842040402f63d3809520501338e08085428050236da180409035006012e2d30fc02db5805045b30fc02db16423e060332df02db1642281606032e2d30fc03b3040531d7010830fc02eb0642040531d702eb06043e3806064f090136da15020436e303090318050236e6090310040336e3130903084806015a2e2d3284141101f807031e17780c022d34aa0401830128060236da0105038c0c0c1c44050600,540))) else (if page<9 then (0x1895b30fc02cd1e064218031c073a0708090f010a290609061b060201c020100f0306060101ac29040803041d070230e6018040201014060202eb33ef0c21160a0903130903019f280821040401c020020501c11f100f040330e601c02011040435ad1c7f0908012f010e090301c02011040a05060201c0201f030401c030020501e0100f030204060101e0100f0603050101b532f10c284c1b0750080233fe100711040330a403ad020c1f17020f0803348707070a040433fe01075b33b601a01704062c5b32ff01e00e0208073f090234b37e3a0107071f0702028f2eef03b340041d1716080231a2183f0a072a2e170a1e0a033001a70907180821070401c0211707040301c01722060f0208070002a301c11e19072206013e01030e0103060220030101c0032c03041001e107070907120701300102100102180802021e0103060210030101c02018030401e10e0907050d06013801020801023e01031e01030e02080301040101300103101002020e02020133fe1903050741060231a93001801030080721080231d802d10188011c0c301108022d338b1f20080199100f09090201892d01b3019d32d2171f0f0306081f0201070f0002de062310050a060202e30f0e100b07060202d219200704130603334001be11290705190b09041009020423050602eb010702e7010702e320100806010181060800,507) else (if page<10 then (0x8018720110405180703020c0807070301b93709030401e70a080605050201c0300f030401f0080703021c060133a7670731040302e833a7600707052c0819090130a102bb01801f10410602318a0180370c142106022eea1b02bb166a1f41070330a102bb01804020050330a402d2183822064808100902019d31911871373f0a0707090a0235ab021c29371807060b15040e0c04192603020c050502eb33b5373f0a050632db01913f03070506019d31911871373f070307070504180d01328a183f0a071102150801019d5a30df58683f060230e11b02d11a064219020b011106020f0e0332d301a70a0e0a0730070204872f8503cb3f1117060201895b30fc02cd041a60031c090f290c0333d0180801a1040401f72eac02b301c02018060332f004aa0d070907060201c017240411050101b22c040e050e060201c0201807040301e0180304030e060132f003f33803075a03a42d04080705100802318a01804020180c06022ed802b2018038280504318a01804020190503318a0180570a180b060231b8414010462806032d33af01bb250405339e4906018022050501c020020501c11f18030432c402eb7c3f1110060402bf01c3290c07090604018a45181e051306055a03dd07050407060301b70a38030402b301c020190404517f050c1106060301b90739030501c01920040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c060130a102bb01c00f210503019d5a2eac02bb01c0160605019d31c101af12150a10070336d70f091f1a0f0f070201c0011f030532dc01c0160a10010e070201af141d10030c0602019d5a30e7754b160a10050a09080c00,619) else (0x40020e0301380102100808030101c0201008070501400206030120100f0184040501328c01051008470303180a3d3f0402201f0202300103100f0202380103180103080701090400442eac038b18370960070130a403cb0f1018050261480c0305073507420f0f0b022d33d901d9020510060433bf01f9020601b430e301c101e00e02080741090101e010020501e30d0807033e060133fe19020501e010020501e10f0807040301e0100906040301e00118020405060201e0100f030401e018020501f0080703023c060132d32603486705023488018037071939060101f92f8503b33729050231b80180370c1d30060135a30e0119040536d70f0a0f080719280801348701bf02080720060201e1170106051b060201b5019d31e17e38030e070201a40c28030430df039b2908110503019d31a9724e2e0a06032d31d6020730a402a301c030040402a301c0012f08050301c031070721050101c31c110f040301c03807031e050132934030080c0502019d172eef01cf5401981003150d320b0333ae2901882718050331bc03f02e11040435ad7e12070920060f080301c001300e0403634f29070509060301a70e231104044e2b0190030501c030020501c1010633c6404510052f0605019f0e2c030534a83501aa030603018027110807051c080900,485))))) else (if page<16 then (if page<13 then (if page<12 then (0x20b020032dc50301f280502038320181f160a080702019f2f8503b32721073f070131f3120e780402019501f0010d010918160a090231f320710726050103df010403da010403d7010403d2010403cf010403cb01040c02720c04030403050222050133a767070a27050234a601b7280818050201c11e020f0f050201b728080a0e0502039b37090804020187339f3801a70811060336ef1008071108060333a70191020401b6338d18682905042d33f901df0305339f3801a7030535b129020533d7018027030501c01f020536ef1008071207071f08013192740c1f10311016080133fe100711040333fe170a0730050201e0130507052b060230a403e3380710050201b7181217040301c0012e030432f004b7020536ef380709040301c03305070402028e34e8020635af019b09030536fb041724040f06012f8602b27709404406024330df7a064f1101170c090201c12e0907040332d4620e7018050501e0010e090106050a080133fe3a020401c0270a030401b70930010e18060201f00807030213060202eb33b5373f0a0e05040f090201b70c1e1e0807060131b87a06612602050a08000180010103ad020408474006012d31f11302b4110f121806080a5e0c0340021e030101cb2fa1018801b63a0107019708025f01031030020220200202380810090400,491) else (0x19d3382152904032002020d0400018060100c03033e07012d32cf7e026b06170702027e6010020d0603018060100c03050302bd60120a02010907022d32cf0180700c060603018060100f04040180601c0305018070020601e0100c030306380701048631d908420234060c2513220b0136e60c2414210501048632a93702200e07121c090103d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a070234b875018b030536da0106038f0c41030436da113c030403982b11030436eb010603a5010603a00106039d300c030918060130e60180400719100602542b030608030904140901348401bb0b152411060133fd60130903320f070101c0201c03030e060133fa0920030533fa1a0807051b150702048931e1045c4105032d30db1f1c04019c21070331b47e02611b0c06025b651b1014050335ea01072d358d5b045c0505019f1c41030401c13b020401c01b21030433ad01bb25030501c020020501cf1c02181c03060301e11b0102040302fb5e020702ae01aa1c0218021a0201090a0201fc03030608050101f72f8503b331300707090f090230df03d10408071506033a03d4021a0201090305090101c020100f03020c070036c6010134e3010133b0010132bd010130010122010101801d020110010101fc03040e040101e01e01090b0501040b0200,492)) else (if page<14 then (0x201010030140010320010302040c0301329c0608413709060104040803012f8502cc0231330201860702202002022d31fd019f411e0109670803201e020230010332ac01c03f0a07110603100e020f04000180600d060c023f0701018060100e01053c0701018060100e0109060202b770040a0103060702018060100f04040180700e01050438070103940a2907070121070136e60a290f061b060136d80e30030f050336e9010603a6010603a30106039e01060397300e010918060131b201803d0a19071712080101c502191e040335ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a18060b060101c020020501c31d1e030432ce01c01d150c010908080130b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b06012d2fa502bb24110c0c732409014001021001020420020102a432a3020208180201318a6120105e0913070140010320010304020e030131c6011a031f0612760802043c02022020020230010310100202100c04030101c020100c0305014002020d0400,421) else (if page<15 then (0x2f8501bb01af141d280602318a1c03110c03090418780a012f8502cb300f182206022f8502d90a18071917070330a302cb0e0130181012080230c001c00f280d0506022eea1b01bb01961931280177090131b20117020f082807032eef03aa08137605012eac02f06a030202ea20203004022eac03ad022b040202ea202011040303ad020c1f6105012eef02ea404604022eef03aa083e4b050101e01f03020438060131f008170a070722271f310a011b0f08693005012eef03aa085e2b050104872f8603a96a27050132ae01801f081948060332ae01802808103f090820090101c0300f03021c0601019e2f85038a100189050202be32f3180741710602180a5e030233bd096818040201c0350a09040201c03f03020418060134e7030840301f11070131e1010431c320200185040231ad0c74030231f920018303032eef03aa087b040303bb0a68030301c0201f03020c060131e110019903022eef02ea4003032eef038a200189040231b10878030202a52dfe03a22071050231db40026f04022eef03aa1b030330a302f32f090c0e6e070201c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010104a0500201602002021e02400301018001032001031001030208020201f00f043804014001021001020220020108180f0300,494) else (0x1c0300b0303040418030136d830020636f018110e01091507012f8503ea02032eef02f07a030332a2374003022f850104432eac048a030330b801c00197030320200202200103101010030101b5328d0180184b1c03043a090201895b30e11b02ca071a1f421e09380c0232bb7010124e1f09013709022d01f72f8501eb01e01f09092f090233e9601f03112d060202ff2d2eac02cf0c10601f07201a0b0230a1028b01c03f070218070202e932ee3f03020401071713063f0a170e026e2f8502bb685820060302a5328604480f090810080233fe21020536ef180f18040302e9019d32e0091816110703309f01a90f300a0e090f080132dc01af180f0a11060240010320020e030132d05c643e0d050101c00f3003061b060230df03d10408070c060236eb3c03090705022004020202e933c618103f0a0605379c041701020c06012f8603a9043c1236060201d110061830050201e00718032d050202eb308503bf6704032eef02b33d0183172806022f8502bb019f241d17060233af010331d9027b030340010320080202019d5a2eac02bb019f21161a070902120e0a18060806012eac03b357200907060101bd12111f0905060101bb14111f09031107002f851a0380030330a302da40080199050131ef4002022eef02ea20200191050132af010331d94002032eef038a2008040231d3250b151b040189070131e601025b31b902022dfe03ad020c0180050131ad4079100400,535)))) else (if page<19 then (if page<17 then (0x1b03d1092004021b02cc02019c04031b02d10199030333ab226d0303020467030330ff01f00f09384f06031b03cc021c040310104003012f8501eb01e01f090306070220010310023e03012001031004020202023c03015b01f730f001806001022508032c5b32ff01d7090e020f08021b03d12903032001031008020202060202040438030132ef0408301070060232c51b02ce7c10201030080131f06f1009170a060202bf019c2fd2020282040203317f0901260d0133c401032e3380061277050233cd010333ae4f02033398010418370203019d32b3022b40050233986702033010020233ae06126e040333fb0104019d32e0020432914f02047032d6020532a93737030334ab0104019d3390020432fa010432a967070920050132c51b02cd02020189060531bd1b02cd047a0e010908300a0201f0030c091b1d060235a30e010325050301f00f05051e1906024330b70180403f0a071f080140010310021e030140010310041c03012f8502b36120105e060233fe102018040234e90103400103100103019d339702043381010432910186020408783e09080502020618110400,420) else (if page<18 then (0x41c02720401600101080102044002012801012401011e0101100101380802013288018302023c0102040415030001872d0187019e2d5b2fce01af490722730c0136da1c020534e04d01881309050436e3010603a40106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c0424070136ee042a030123060136e4010534d4010503a101050396370414040236e3390301130502039535030404040395380202021206020390281409040436e3010603a00106039c0106039901060395010603903804060e050234b10e73040725090b09090202e9019d2eea03f33307020f0203100b0132ac245c5f081a070107100a020c3303020406020c040c0a0135f7601f060317051f080201bb061f011b050336fc1d020633a40287018c1c0216030912030a0201bb061f1d040333af01fc020a14247e03080501c020011b010209070136e339031404030395380402120907070101c0201c0303060601028e34cc1c07162b0602328f201030061d02051e090231a7697720100502402817050518060301c0200117010605070101be1d021c010207070201c020180703021407000180010103db328f045c50050104892fd901c91f0c05070f1a19270b0202eb2fda1b02cd0202523709084f0b011b02d101892040110600,485) else (0x33c511081f310f060233d6084f07091906012f85028b43250b370e083f030608180d0131c940190769050230a303a317086110060130fa01a20204183f0a0710080a0131e120018503023288047c040401329f035d200402329f010631dc037a020103180700019d5a30f83e0227018107010180010103f0600201080102024002011030020104a82802014331d9066104024040020238082003010180041c030104c0010201c038070190040202b30836060309107708020180010340010308100202040c1003012f85028b01c03f09081009080120180803014001032001030204040301201e02023808020201c03e01050c01870603380103180103020602030101cf111e0117050036e1010603a2010603970106038f180601113006014331c7018040380606070201804d022f0404018040380601051c07010180403807040301c03b03011105020180403e0305018078020601c0380601050c10070136f02907050207050e080101a320020501c1021d1e040336fc010701be1d030912050301bd12110f0f0109070101c0201e010504060134e807221807031607000180010130a901c02e02080722070231d21603071007080a72150a00,443))) else (if page<20 then (0x19d3191018022021c3f09080903107040071812071008022f8602a3101c018b1d2b09070901028b01ff03020c110602028b01ff050c01100602081801c00303400103200206030108781f230505010180403f111305024001032004020201bb061a22040301c021020435bf200a18020406010180601f060b3502070131b2018040271d011907002f850104432eac038a03032eef02ea202001890501328a01022d31df02022eef01042eac02f043030231d702f5023c04022eef01042eac03902303022eef1b02b0030b11090404300a0330a3018b01c03f0908100808022eef03ad0204018005012ed702f4407f04013394170a0e1805022eef038a2010040230a3038a1019040330a3039a08110705022f8501b301c0170922057908012f8501b301c01739700601308a01c02018031606022f8501ba01b91739016f070133d6126e030101b502e82eef1b02b0031c090810181018680e012eef03b30203039023020303ad02043d4305015b5930a302b3423e3e42080102d81318303f41060101e0180703023c060132c6681810301f31070101e0051a030301e0180711040201e01f03020c30060133812858030233cd10020332a008110751050202d32f8502d91a2f091947080232a738312804012eef03b3020302f0435d230401019d2f86028b01a808103f09200901019d2f8603a3030430a3038a1907700502019d329118106705022eac03a3102740050233c63710201019180700,539) else (if page<21 then (0x3920105038f0105038b3c030918050131b2018d0208291d0a1706090101bd0a160a18051a070033ac01a702010180010134af13018703022f33f10273040332f94d450804020233cf019e030301b43386018f030334d8010432d4516e030335bf010434e8010433cf0197020433a567070140050108023e030108043c03015b30fc02f1423e01053b0801348101042f33d4019a03030810020230a102d843201f190f0702020e020234c2018007030d0502040c30030132d301d8020234c2087803030851271f2805012ef003a33737210501329118020333ae0612030333b80e6f0302082002013488181030602a060231b2018d0208291d060330cf02ab1c150a1f070a260c140a0c0202be32ce2e10511f32070301f631b2018d020826230708022f85029501804f2604060702021e020102bd2f6f2f8502ca081801b108022f85028b01c0013e1117070102e902a531b108282e11070210010230a402db01c0030335bc03072a0710060132ef01032eef03905a400402083802022f85048a02032eef03bb4f03032020020201b907201908050130a102bb01801f1041060230fe01eb01e00304055b30fc01eb01806001021c110903018060031c0c0530070201c10e08210402338c03f301160a17060202be2e32cb437a160602019d5a2eac028b01c03f111007190a00,493) else (0x2ef002ca2047080a690702019d172ffa01c03f0908106022021c0c0003af0102202002023c01031c0402023e01031e0103020201800301018a0a0401b20a041c10050a09016c0d0120010201fe0109081305020401020240020134ec043e03015b34ea04033b05010180601f0603083507011030020101fc0309191f21060140010201fe01090833050201fe01020718050301fe01111023050201fc03091821050240200202042002010180401b08040201fe0111072c041c0701081802010180403f06030815070131df403a202006060103f031bf3c18286006020180601f030501806f10060338060233e960220e0403018732bb0180146b09020204300a0230fa01802503183f061b08020180403f060318060201807f060308100507014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02020233e961021c113001040801403e02020180601f030608330702600103201e02023c01031c0402027c01031c0202030102b001c0201e04024331dc020431df40020431bc207d030301c0201c0303200c020e02011b070004b1010134d4350321040136dd3c0309181a0600,428)))))) else (if page<33 then (if page<27 then (if page<24 then (if page<23 then (0x180403f090b040a070120200203010180601f090906290702019d319101804048050401c03f06030810011f080032b2010232870102173285018003012fa802cd2004170a780701338201be054a7305012f861902b1490710040b080330b201c31d28050a06022fb3018d01cf020f130c09080330c001cf111f05040169080101e01f020501fe0105040830060133ac067d1f040102eb1b021c041f030914090101fe0105040810060134b1100f1e04000180010135af7c0606084f060134e801031c0440030103f0010204023e0301200103040838030120010304100202080830030102e9019e328f180809370703038c0b060605202407014001020420020133cd7c010b08301f07011010020101cf102003150c06012020040301018061021c03063803080104ac0102338f6030072a0502038d0242030436d8023f03041806022002021d0400328601022d31db018003012ef102d92018077d0601308601e022010d050231a24206081006060870090101e01c03030e050201e01f020501fc0303060830060101f731b7018024040130a403a9085f0915060103980105038d3c0311040231b60401830e10050130a3028b019810183f0908080c0a012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080230a3039f1b0271021c0700,493) else (0x2ed7028b655b040535af010735901d3c400405019d2f86028b0180053b3f070435af3c4f30040402a532860408400f09070334b8757c3f0405018a34a5040187040635b03b450a30050535af0107359815019b030634a5047720040601c31c20030605030180403f05040401807f020601c03f020602a601cf300302040603028a6060450308060231d902c90801c20403019d319101804049050335ad010634eb420201bb04042d34e93f08380180060432fb02b0070205170e1105760a0402ed30c0020282040203313f400a042f85028b01c03f040401c1023c030433c9020c5738200a070335aa08380180040534a3060878370505070301c03f0604040332e15201ff050c313942040107100c010180403f0504090f0701019d319101804044040c0c080130cd0199100f300a0e090801308501f601f1182711070504200a000180010135d81e384704031e0240030102043c0301200103020838030120010302100202080830030101ff050c0d202206013e0220030134e8437e0a080d23070201fe01090522111f070135f7661f1a0605020204020235b2024037031c23031c09014001030208020201ff021606260418070136da221d030913060132ee10317f050c060235ad019d020635ab0201801b200504081109011b01cd01ff0c271d060240010302100202080810030134ab02130d1f0500,505)) else (if page<25 then (0x20e0202040c0202080810030113381070040233840847090847190721090002e9019d329118101860070132e002da1017694006012d32bb6f2008491f070302860180600f10063b0701018732bb6f110f084907035a2d32bb01800f0838112809022d01cb2f8501eb0192024c1f09090231ad01f0030c090830301f03060b025f30700504030180601f0302043807010180601f03020c060203d92f8502b21b027c1f0908030180601f03050180631c030605030180601f05040401807f0302040806020180601f0505050335ad021c7f0901070702018732bb0180124e011e0704060a020180601f03090530070135901b021c7f0908012f09010180601f03060b06020180601f060c05032f8501eb01e01f090906035b32e7018060280801022d09012f8501eb1601ca1f090d2b080101b543319742021c300708020180601f0a08062907010180400b34031e0601019d319101801828441c070135f760031c06031a070335f760031c060b12070301b55b33e7600324100b031b0a01318a6f200305318a018708022f200602318a018008391f0502432fe001dd4f0a271a150a073f050c030180403f0302040602019d31910180404503060230a1028b0198283f070218080134eb3f080801b0050334881b023c7f0503018041023c0a0502018040013e050517070135f7601f06031a030912090135f7630c10061d030a11090132e102c908018841050202e933c610121e38060230a102bb01802f18050330e60180430419050230ff02ce1c01a20403019d31910180404205030180403f030e0502028a3f0201c40b050201f72eac028b01804048060335aa01072d34e93f081801a0060435aa1010217f050430a1028b01c03f090810200800,637) else (if page<26 then (0x270414180a660601400848030231e407180539050232b80103432eac03b303032eef02f043030333ae2802032eef0390233704022f850104712dfe03bb03032eef02f04b03032eef03900204052b02032eef03b3020428082f030203b10104102802022f8602ca204712050331f0054a0a040340031518030706032ef002ea371008090126080203c4010325400201020e0202040c0202080830030131d702f21e7a04022f8503b302032eef02f04303032eef039023030332b206020332860104329c01052eac03ad0204570502712dfe03bb030332b20e020332860104329c020c03032eef03b302040204084f04022f8602ca20291e080a070332b80908460402404002022f850104432eac03ea030330a3039a084804033288043703032eef03bb020432880c0204328c010561082f03031731a24018111126070320202003010701090e02170181070202b1261909080503019d309101c0460307700702019d31d1180e2a072101471f0a010180021e0301018001034004020202021c0301018a010201800103401010210400,399) else (0x780810030104b4010240010308040c0301041ad00202041acf020240010210010230080202020802013b1a9602043d1a95043c040230100202300e0202380802023801030801f702051a082707030806020301030c21200127060036e1050a180623060136e1010603a20106038f08060121200601018043350601110601373e02493e0504018040380601050c070132c401804027110a060132c601903030080703260800018001015001011801011401010e010108040321019b05022d34a107111020018f07023c01023808020204042503002d3298029c2020390c24080236da0c09030434e04d0190030536e3010603a40106039d01060395080403210502039d0403101120060136d703110403101918080136fe041904060e060130e0038d020c091b130a0c090101b70a260a0e050231c2027701051c1d11080301b70a300707050234c90f053408010605080101c0300807030224070001c03f0307040302ca430607018f05010180010101cf102003072670070132b801037131b102032eef02f04303032eef039023086f050102f310020d020708070201f93f0a1701020705036d210b00,426)))) else (if page<30 then (if page<28 then (0x7132a3020430a3039d020433b4010532970c02040180050130bb02b81f02380771070133bb010332cf40020330a3038a10030331e03702040709200302338407090f290f69070130bc018801b1030531db019a47030431c401c335030431ab01cf2911080a1e070231c401f1070c1c05022e32cc0110073f060433840e0a161a050a0960090134aa0731192105023288380401050203190c015f0b0133c6225e0301348819210f50050101f008020506020703023c06015a33a026182f1029070101cb30a901c0032e303f070201f0080721040201f00f0205060903021c20060132fa310a1307045819080132fd40710302329118680302019e01052e70329f200403019e2faf02b53f09070c5118090102b31007201a050a09014706120c0130c702b30130070184060233b80104329b0e7203023384101a25630502309b01bd221c03100d14510e0a0132cf30100183040233977902026f32aa2003036f2fb402d7300509015906090132d201042f32a5047c040245328a2065040232ff0105713290020532d13010018304037132a97a030333c6010532a96e0c030301c0300f0302042807000180010103f050020110010208010202400201060207051c2106012020020101fe01180920170601404010270400,470) else (if page<29 then (0x31d908780f040234b3010401e333d5027e0905022d35b0020334d8010333fe010331d9018702030134a93057040335b1010434a90186010840050108023e030108043c030102eb30a202ca20430412071f380a012d35b8020301e334de020334860103358c010433d70187020335b10104039709020308200202021e0202041c020201b432ee1010018711060236d30c20030101e334d70703021c1f070135a301020c082b02130801319c435f030208100201020e020133fb010333cd010333ae4f020333de1f40030208380202019d2f8603bb352a050230a303bb4f030333eb4002033010020233ae30500f0402019d32e0020432914f37030334ab010433de4f07090805012d34a30711101a070529024f08070d01400103100206030133d9018a2e0b04024001031004020236eb04271103040601019d319b0180433207030b03290a0035b1102001a1040130a102da40030230a1038a020330a302da3010040233ab0104019d3290020431fa07090189040133c4010232d40102019d01032d32a9020232930180280300,397) else (0x1fe011e0a200602070132d7780870081004171d012f0b003390010232d301024332d102024332cf0180030101f00f020401fe010918200501338a01044532c70878082e0600018001010c044003011001030408380301100103042002020818020231d5047808120514200801400102300102041002010e010132c901800903013c0102301002020c040201022d02002fb30390018f030132d001022d32a5020245328f0180030101f00c030938050101f00c0321040201f00f020401fc03091820050132851f3e02130501019d3290040183040232857502050e0501019d3390020432fa02080b040131fb430c3a07040601349001027131e030100183050201cb2ed803ad70040201b430a302f210306b060232cf40200303338f081863040234b20103019d339702033381010332910180060c040271329b01800303319801f20d10080a5107032e2ff503957c0408022c0800018001012e2d34b103035c018733d703032e358402045b33cf020431d9080203358b03020301885b33d5020187050233a75f020234aa092f19211e40290800,404))) else (if page<31 then (0x35af7c0f090315060232c502e80202018909081020090135ad7e0f090712060235ad7e0f0918011f070101f00f03061b050235af7c0f030535ab027c020d0918070301f00f09031503060235aa08187022050301f0030c031f05032d33b101f00f0919060334c90f091801021d070130891b02cf7c010e28070231ff01f00f031e050335a30e01051c050331ff01f30c03061807070201f0010e0919050301e332d701f00f0a1806070231c0780843041906011b01db762b4f0f030621090231ff01f00f0918030617080101811e213f04022f85028b01a818013e060201b5018701b52eef018301cf020f0e02081a0e1011070f08281302018831d86b46019a030d0f090816121007112619110201ff030607040401ff030904110f060230e601802f14040811070101f730e1019f0838110f092e090231fc01f00f09180102130a090101b401b530a302db3a0e1018011628090c0235ad023c7f040430e201a404183f050434a50c6f2020030607020180403f03020408070131f32071030235aa080801b0040335ad023c7f04034330b701a2021c050431907f2008190504432fdf58682001170711083f0b03018041023c04030e0901090e0f0a0702319001a20e103f050507300900018001010e02400301100103020838030110010302200202081820030101f00c03211d05013001023e021003010c010101fe0126020818060240010302080803010801f60105021a081808070a013e010201fe01051c2d050236e10e0121150502301002020e022f0300,565) else (if page<32 then (0x40438030130a303bb1f162a050102d231da350505174827080110200202021e0202041c20030101ea01807f0603081f0701039073170301039001031f067a030203d9010502bc019d31e1486705022fa002ba35030205175f080235ba48184f040230a303a322030333c6180a4504024040020201f72eac03da03034a01033392023b03032eac03a3370303019d2f8603ad022b0503019d2f8603bb030402f04b020433c6181f03031030020231f201d429020c0c24070234ac350505174817100801018001030e161a020e0501018001034004020202020c03011001ec030a03340b070131fb186e03023291183737040235b2081632301e20070233c40104019d32a90204329367020333c6184f0303019d32e0020432ca010433c637300709050140080831040031bb0304080903110c0801900a0131c2310f0189040131f3120e78040133d0381921570501018858338e10401150070101862d32ab018f0407339f1d1040110f09070201f00f03020438060135a30906031e050201f00f03021c05022d33f82b02018b050432f37c010e04042d33b101f1020c050434a77c010d04050192020b0109050301f00f0306040301f00f05030401ff03020418050201f00f05051720300700,460) else (0x3c01070e2e030707090712080201b7182603057a01b71b230a050401b718290601210f0702019d31df01330c0910080803019d31e0092a0c0913050a090201c038072808050201c038072e040301b706420826020602319802b8112a070e06040e2a070502072107037501af113106080e1301510a01018733d0050c310707220610102b0c0131f006030f2907392a080101fe0111102005010a0b05020201070307060603060b06030c09012714161601338b120e11070a5f070233c31059030202b13f03070406010d1806130505070a100a0305040105020a060109560a0207112703020507072209030a01c035030601071019470a0b01712fb2019501f5030c0c105c04360b00018001014201014001010a010101a508020140400202780802020404020103da010303d6010303d3010303cb040333040036d70107038c030919040436f8010503ad04020436fa021d030336fc100d0309050101804f20030501805f10090601053208000180010133be02047704012fa002ba3505050e096f080131d70390130f6805012ee902e73f18090712070202b702161812260a56080133ac4f020233c4010333ae010431b7183703022dfe02ea202030050230a303902b030330a303a3020418181f03023291101018040233c6221540040110043c030110080202020638310400,494))))) else (if page<38 then (if page<35 then (if page<34 then (0x8200202101020030132f9550657040201fe01050418050301ff0e0a09040335ad01840415031d060201ff0e0a0c040301fe0109080d06060333ef01021f02011a0a0801083802023e020803015d2d34a02020410f161d090201fe01110d0a19060201fe011117081107070135a4020b013605025c33c610111f513507020102070802102107020404020130a303a31708500502080237030004b1010133b60102338801024332c902024332c70202019d329b02023285018002017132c30408780501338a010433b404080276050101c0380601050c060202cb01090801d502081706030908700a0102a73f060b010a65070131a501b13708040332f91b1e0a0710060232f94307090763060101c335060121050201c0380601051c0602019d309b01b706381b060331b601c3390212050301b706380a040401c03807110403019d309b01c03e06050401c03e020601f80601050c050302bb0e3107070310070231b601f51209040431b601f5150604046b01f50a0e03010f070231b601f509060c070960080131b601c03828015f060102bb0a3005070307100a560a0102cb3f0a0707030603070903101a070707030d070408102b07110607030e520a0101c0380601052b06024201b60711111f01111f090201c03b03011c050301c03f11050204140702019d31e9101a150504101a070e10050331b601c34d0d040302b803152a17071251360900,522) else (0x6a02140504013c01023e0204030103f1172ed902ea1f023f030715230b0235aa1030410a050401fe0102071820060204872d31b6043d25060301fe011110031d060235a4020b1103021b03030901023b020031c2102901860401338901022d338702022d33850180030131f3080a0e6e0501019d329002080b1161070101807c03030301807e020401fc02012120050131ba081870091816070131fb18401f0f050101b4019e31d00818395f080709013381067a0302019d309101c0490710055b080231e03709180851060231e040203b021406070102bf32f07c010c0233043a090001800101019d32910a7d04013c0101329b0e67030202f03310570805010439020032c401800f10021f30070130a102b3018008380502339e3111710e1020070131b8018008391f050132a4200180410f0f050c080103f17130cd3c1818103f0909015b33ae22132d37281a06380a00018733c82020018a050103af010238080180030140010308047c030102a3140d21070772070140010308100202040c7003013801c0071110170a07043801c007050c2705050710690b0128019828170a07100304620a0140010308200202041c6003010402a4021e1d050e155d0901029f06012e1207071b07090202a62020290601500701071a210707234f070132ac245b200819490701081030030130a502c9050379240124080133d72f0a0e390f0822080134a210306921370600,527)) else (if page<36 then (0x2043c0301040c300301019d329b096c040230a103a20266040240400202023e023f040001fe01050408050201fe010c0530050135aa083847040401fe01050418050201fe01050c040301fe0109030401ff0207030401ff05040810050201fe0105130920060135aa08384b15050301fe0109080d061d070101fe010504150a060201fe0111150219060101ff090510040301fe01090f0612060201fe010905130f110701028101fe01092f09060134c901021f02011a033e090031ae01c03e0101820501018001015a3291041040050138010103ad2d3284241008500702404002023c040201018001034002023d040035af7c06030401fc0303060830060101e233cd7c0f0b0525070101fc03030618050201fc030a17040201e233cd7c0113050301fc0309030401ff03060810050201e233cd7c0f0b0a060201fc030c0c0920060101fc030908111f060101fc031113041906012eef028b018523183f060201ff110b05071405070136d701020702191d023c0900348301012f850102432eac049003012eef02f001a003010180010132fb40760301328d0271030130a301042eac03ad026104012eef02ea4010560501020240030102bb2eef02eb0180040231d702f240392505010401030220020231b2018d02082606203b0800,478) else (if page<37 then (0xd6401c00f171909070301fd0f3005040401c03f03020405030c0c091b070218070201c03f030e0403019d309101c0013e05055d01c0112e040502a426190904042f30ff01c044040501c03f05030501ff030204040402a426190702080603019d2f8602cb1f060b19070431ac01c03f030502b126190a040426019a26190703071008023001c00f09180f11010f0902041e1a18040301fd3f0502110960070132f1401f5e04016426019a1f071909070401c03f0603081506022f309b642601a910072a070e5b0b0133b50e10030233cb01032f6f32af0303019d5a2fdd01f908050202a42619070a15060302a5251905020a100502590a012f9f02b13f092705020220280303019d3091180e01b20e110f11090333bd01042e338f0818040207029d071f19071a070330f301f92620040501993f050202180f070207110e0217071f0a5109011001b0102f06031018080233ae1810085005010e3011010906120702221d030e100109084e0901019d30a901c02e1109060331ad01d00a0e040501c02619070307070306180a0231d401c03f030301b40101f62ecf02df290711080201e8030e1007030e4808012f30a25d3004018c67080a09021f031d0a071111070802019d31d1180e200a0709180903019d2f8602cb0f0907070a2007180901470e011f071909082a060232ee0e01291f1112070240200b460401019d2fd502023801c003041f021e020711263a100132a7102831040101ff030204083006010110071108032d07041f090f08030e1f0a27090201ff0302041820060132ff3f091007361b07010565021440050001803f0200,597) else (0x35d806185f0937060135ab027b030334a50477030335b2050c101d031d0713100a02020e0202040c30030102e930a303a310121e27070103d931d95047040235d80677030331cd02830816401a200702021e0202041c02021010020232f330660520050134b2101769040201b630a102db180f30391f080101fc03030618050201fc0309081005020389030b06060a060201ff031504051b060101ff0c0c0a1a0501018802e92eef1a02b1030d080709081f09101107261912012eef02ce0d0708111f0921090403f12eef02ca040d0f111f0910112d0c03049d2eef1a02b405080f111f09210701170e0118110133d40104318a0180083804023384500828122e170701318a0180082f040334cc03190c040201ff110b050714060103880c11030d13060135af01891203035d2d32a901ff21175b05080335af0197020401ff180414040201ff0903150f050201af4d030923040c07012d32ab335301ff0513095710250b0c012f8502b30180400f08060134b21001800303104828101807410700048a010133ac0102338301022d338102022f32ff0202019d3291020231fb010232e61b0180030131b7057b030133ac067a030132fb4071030104111017030e06022fac02b3102009050301c03f020601df20030204087007010503042d3034018c0c0309030b11080908026e12013302d8272304023c0e020232fd40080302019d31d10e290b020c076909015d01c0011a24070a0b650901030108151b071a60400900,549)))) else (if page<41 then (if page<39 then (0x6020703021c060101e0180703040612060103020c070132b601e0031c0405018a308d02d0072a10050a03063c0b0201e0100f030204480700018001011001020801020220020104a018020120010208010202100201602002021010080301018004040301100e02022d328402a70806425707031801030801030e0a06050403020602470400018060100e010504460800018001012d31f102bc0324293b240801100102080102042002010f0c0411040131a701cf0809110a4632080220010208010204100201701008030110100202100c020218080202080103040404030101e01008040345060007071a0f1907051d43090144019c100f03061c100f090a01018060100c030306070132d36710402910010e05090101e01008070302440700038a0180020140027e03014004020202027c03014008780301020e0202040c020231a9372907070970070101e301f631d9183867060140200202021e0202041c02021010600301028f33c90e6f040203060a0937284007015b34b60864023e060103105f04040202023c410400,398) else (if page<40 then (0x393010434a9060180030401e3339836010820060108021e030108041c030130fc02d813483f050233d4130186030335bf010434e801045b34e60204348e010433cf0197020434da3037070110060108020e030132c6681810300f06030804020233e9630c19030c06011b02cc02018c04031b02d1018903031b03cc020c04031b03d109200402081802021b02d1019903032d31ab01f0010e09384f08031b03cc021c040332c51b03cd021b0503101002021001030808080301200103100206030120010310040202020204030132cd0180600d0a070601490900018934a8080801a1050132f61f01019104015b3587020233d2010233a701022f33a50180030134a906122a6f050101b530bd02c74061050134c6010401b53393020432f41f020409160140040232ef07110e020837070233a1063c1e0402338e410751040131a50401d10b10123e40080131a701e00e0a37120602338e092807090f0a070201b5338c290807090f03073f0a0132f91b2103031b10113f040235c14031030232f91b3203031b10222e0402338c080204339301402130050102db16014021062a07014031060228050101f0080703021c480700,436) else (0x181b02cc0201b10501181b02d101ae040133fa010233d101022d33cf018003012d31cf01db0c090c06070301db0c090f03017d070102bd010802b510020a02010907022d31cf01e0100c060678080132ad1802e5083875060101db150c03031d060301e7090c0309171c0702031107150309081f0c450a0130023e018c0311030409020d3d0c0202b510020d0918100c44090102c110020a020141070201e0100c03033e060202c40808020607060402850808080403053c08020201de10020d050401e0100c0309050301e01c020601f00c0303063806022d339b0318090c070d080301f1030c15080403050c30400b0102c4040c020d0405330803090f09020a03041907180a0b023201ae0b070d031009160a02083b0d0132ad181b03cd040301e32d30b51b02fa401302300901181b03d103021803866603022d30b51b02cb1f09170a18180d2e0c0101f00c03091805011802ec019a14040101e01c0303060806012d33ba100183040233fa010433cd027e024c050001800101181b02d1018d22050104100201602004030101f00c0303010c0202030101f00e014b040001f92fae01d61a0f033e160214124a0c000180010101e333d7020331d90801870302019d31d9503f04025b01b333c6030434aa50221d040232f50878030335b250300f040233cf06027e0905022d35b0020333fe010333cf010432f50187020334bd02730303368237020335b1010820490500,531))) else (if page<42 then (0x20878030120010302404003010e0220030110010302081803011e0210030102040c03012001030208080301601e020210100202020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e0105047807016301e007090e0141070201e0100e01053c060231a902af100414050331f801072d31cd01e0100e0a060301e0100e0109050301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22090202ab0e0a080f05041820090202a6100e060407050428100a0202af10040b09350340080131cf01e01e0601380a070201e0100e0146050301f00e01054102390701020c090a0f0247380801018633a3200807110807220f2a4e0c0003b20102039a010202fd01021c01030c040180030110027e030120010310087803012001031040020208384003010c0420030110010304081803011010020234e8010333af01fc0f0c295b06031c0410030104020e030133cd019f030d04015b34e60407090501200103040808030131d501e0100f4101162008021010040301018060031c03060907022001031002024d0400,406) else (if page<43 then (0x38d04030c15050104030c0312050101e134e4110301039801050394010503910105038d0105038804031110050134ef01022e2d30fc03a304045b30fc02f132103e060701359c01022d34f10202348101032f33d4019d0302349e01042f33f1027e04022f31ff01e007090b044101310a02329401e01f0908032d013f0a0a0235c601035b34ed020333d710473f040303a6010403a30104039e0104039b01040397010403930104180402621805030c020a03032f3493020533e701800604025406000180010110021e03011004020202021c03011008020202060202040418030133a30467030233f83e2f03021b02d10189030331d501e0100f411706031001030386660910100501028f2f02a42de31b02cd020261101809080f0e0104a0010220020e03012004020202020c0301018001032008020202060202040408030101d7181003020351070001f00f0302041806010180601f0302040850080003af0102101002020e020180030120010310047c03012001031008784f0400,382) else (0x1c01021e020403011e01021c04020202025b03002d31a803f10301349d01022d349b02022d349901800301349501042f3493067a065a0600018001013818500301300a0e03050a07070907122e070130a403833037040260200803010180010320020603011c03ed02020180010320040202020204030101b533a567070159060034f2010101800101039a5a020101892e3483100641060230fc02db1006063b42070102ea0c3d03025b30fc02f10110310602180731030302f62d104104011c01010810100301180741370a05011801021e020803010401011e01020602570300349c01022d33f1018003010235ce1a1852050101e333cf01800302028f33d2790422050135c838020335e818361c040101f80601111056060001800101082002011e01011010020118010233cb0c573804031c040803010601011c01020404020102550200349e01022d33f502022d33f3020233f3020180540400,348))))))) else (if page<66 then (if page<55 then (if page<49 then (if page<46 then (if page<45 then (0x5b33d617110f0a1507045b33d6100711200e070418070612190709050a0903011e0a073705045b01f731de0110212707045b31e701f00f09040407090f090d02080a0f0201b430bf02bf170a074107030b3d4801980e11070a161a0502110d031f05020307160a10050a0901270d0134c20103135a020234c80a0719071a070226090118039a4d021d050135ab0d12090803111c241c0a0130e31b6b01e003250830261a0a0130fc02d3186804023395016118040134c2010333e76d020234f00667130401319902be1811380a17070232eb0e32030435a90f3149040301ff03020408050233de09680602100601045a20030335ca6e0c020460060001800101040418030103f1172ed902ea1f025e07022d01cb30c001bf041d100f090126025f0d0001e901fe01050c050201fe0105040810060101fe010504050a095e080001800101040802020206180301181b02d1018d040204100202020e10030131a101fc0318295b060234cc0103041c0403012d03d92f8502cd02019b06032002025d040035af7c06030301fc03030e10050132ee080877110b025c08002d34ee02012f850102432eac03f003010180010130a302da40084e05012eef02ea20204605012eef01042eac03ad024104012eef02ea4003032eef038a20083e050131d940103604012eef1a02e120100f09012c090102022003011801012eac03a3102716050135af7c0f0c0a5b0600,524) else (0x33d41302025b34dd120180040133d01f0179040101e01f020603011107030204087009011802e702316c05015b33ed0110040202e7021c10086906016b01ff0603080f610701039159020138010321171849040101e01f03020438060201e01f03020c0503019a020b1109050401e01f0306040401e01f05030501ff0302040805031801e00711070a060401e01f050507050331e901e00127040430070201e01f03060b2d0602030319090305141c40090131e901e02803065b31e701e01f040702b00e1109040430070302b00e1103060b060402b00e1109010a2d013f09010201fd050705020529023e0a0131e901e01f0908012f070301e00f10090b2d060301e01f090b0429033d080101e01f060338050301e01f060b040401ff0603083005035b31e746019a031c06090199030b11070204041609040196019a0e1104050b07050196019a0e1107020803080546019a1f090902131a05090201e01f0306083306030603040a0707020404181b023b0d0103ab2eac02f203035b33ed020433ce1f0140040234c8011030040202b0030418070208070401e0031c0c053006030c10090b2d0739070102a80e1109040430093709011503020401070a260a360a0101e007180c040501e01f0903082d0f0702080907064002083108016b4001bf060308102808300a011f03020c121e0109082e0a011f0302043807030e28090138182203020711070c05071118080302b00f0907090f19101909025b33ca2304120c180704020b1111071217071209025b319702c80e1138060301a001901f090f19100f0a27600b00,587)) else (if page<47 then (0xe020803010e0102060267030001e333d4018d030134e601022d34bd02022d34bb020233e3018002012d32ab01ff101117500407660a000180010101e333de4031130501081002010e01010801020c040803010c01020404020102650200339e420183030134e801022d34bf02022d34bd018003012d34b640310a0e060135e601022d35bd02022d35bb020234e301023489010234dd010333d4018d020234bd01042f34bb027e040233ce1f014033050231d9018012030235b1010303a6010303a20103039f0103039b010303970103039301030c02720c04025d34b10c740a0264070031c2019802010386010202ea018002012008780301080870030130fe02d208161a600601083840030132ba20020102021c030102e9019d329118370502280102020e0202040c106104001c03ea020134c00102349701022d3495020233e901025b33e70202338f010234af130180600400,341) else (if page<48 then (0x34e101025b01032f34df02022f34dd020234b30102018901035b34b1020201e30103018833d702022d358b0203018934af0203018833d5020180040134af020a0274050131c21f0169040135b1010433ce104003025d34b8202004025c31d701f00e061c200739090135ba6020030101e3329f01f00f180a17070134a9087803025b34ba71030235c101045d31f102be0940050334b7202031080501018934b17e030233d70a0272040231ff01d808100305074101150a0233cf0878030334b10971030301b732eb40030434ce0f314906027007000180010102040c030133d40240160402020e026f04000180010104020e03010408080301040c046d040033d108018703010180010102bd32fd0203019c31d908285f050135b208480302019d31d93003032e01e033ac03040328203f040135b2082850040235b23020300f050131d908483609050132fa2b57030231d602d30828071039070302d12f8502d3080f08402107080a011004020202020469040002e979020102e9205968040001b733d4018c0301018001010c010133d90180020234a90878080905010808670300,418) else (0x2f3583020234ab0102018934a902025b5b33cf030203ac31d90180030101b633cf067a040133cf12026c040101895a33de0303015a33d6030431e00820030230fc02ea07011051060101e3319702b00a020339070233b2010632ab010631cf01f80d1b040332a601fd0c0319200602319702b0260202021c070234a3030309190b110440090134a60a031817090c3408012d34ba0203018934af0940040231d101f826022f050235c1010431e8202031040133ca020c090d03201d23090130f701f80f0b0c41060233e607014021050134ff0d124107030e10080133e8203a0302339520111012050231ff01d0101008030441010f780b0001807702000180010104020675040035db010135ad010134ff010134d6010101e301025b01022d34d4020133fc0101018001012e35a2670301349e01032f33f1026104010801010401010273020001e134d50201358d01022d358b0180030101b633cf018003023585067a030234b10940310402338101fc0608064f210406720a000180010132f620402804012e01b42eef02bb170719490a150a0135ad01042d35ab027b10050102020c03012eab02f012400f09710700358a0180700300,439)))) else (if page<52 then (if page<50 then (0x10202350b0423070101c0010538060121040102cb26190908101a07013f050507110613070101c020180711050102d81a020502d811090f201806022ef002cb2619091806031c110803052d34da120707090f0702013a07071005032eef02d91a2f0907080b080101c020100f040201c0201e0109050101c020100f040201c02018030301c030020401e010080703050132fc0a2e0208072107020e012120071a0702018609000180010106083a0e280181060001807f020035ad01022d35ab0180030132c51b6b01e0031c090830227e0b0001800101181b02ff4d040201ff413b03021b01bb01b6110f0a100f0a08027d0c0035af01022d35ad0180030133af01fc0d2611050233af028306260c0540070133af01fc0d1244050231a22901fc1f0704023721090135ab027e030232ad181b02ff4e05025b31cf01f807110e02203a09022d32f902b707310a0e2b027c0a000384010202ec010202cf0102020202022d35ab02010180050135aa06020876050135aa060218040235aa060a1066050135aa060238040235aa060a30040235aa061a204605017c02027b040001fc0201216005011b02da1010570501181b02ff52040101fc03020401fe01212040050103852d133f04011b02da2040177a060079010035b00102358701022d35850180780400,486) else (if page<51 then (0x5b32af019f1f3a050402ac07180238050401b70a020501c0013703042f8501b301d7041d050401cf0108019f1802201805045b32af01b707231707070301c0380205121709060106060301d70a1a03041a0501040611030408030703021a040803020c0e021e060633ca04180704021a1a080502d7021e021805021108026701d50209100e190910090302ce062307090e060201e11707050c05022eea1b01b2019804062eea1b516a018f10300704010e0a0f080708300803018d01c003130a07021608035102bc1d03042f851a02e120040501af121f03052f8501bb01c0031d0505018d0401cb040d05055a01f102086a01e13f090810060401c00f120f0f05032d6004018c030c091812060107140d0401b101e2020802ca4603071001030b080301c8070a160a15060402ca01090287010901ff010901e70a160a1005050a01b60a20030d050a080302ca2117190404029f38070504180807040207200603070509080212200601060b060302b61e122108050302cb0f09180f09180f03060a02550401d205051404070438050b020b0c2f0703041d0703030c091803130a130c05040101870d0033e6010133b8010131c2010103ab010103a7010103a30101039f0101039b0101039701012eef02f055030133c707110e022032070135aa01020c0918202a08012eef039d022604012eef02da40080402338627040607072301860800,518) else (0x202002021e010201c0201e01160502300103101002020e0102380103180103080802020602020101a0040d100f050301b40d1003052f01b1040c010e060301b7010801a70a020702be0505040c040b07030401dc040c010608070302b70718030531de0198110e04051302ab0a07070a06042d2f2d31ff01e01006050198070e0c040501895a319702bf17050631a701e0020702be0a0e020807060331a701e007090b050431a701e0100803050401e0100902040503550401d20a0410040403410a0231a701e010030602be0a0e020b04033e080201990711100f0504019107071a040602b007070a1008071130090230bf02b00f09100506010e0a0f08071907035b34a1030903150c07050a0a280c0201a701092e020f06037501af020f31050401c0032e0e04030f01a007420404019107113804040199072103050106120f28050407050c0e021e060501910e0121160a0604019f013903052d32fb020732a101c0020601cf010732fb0108018801b60207019f0a3003050289010730a901087901c0020701b101070f0302042e050631d10e0109071413070630a901b7020801a8280f0208072107020804030d090204251c09020a350505070709011709022f8501b301c01728110101870800,464))) else (if page<53 then (0x1b60d040f0a10060434a60b0110072011070534a30e01100720060702ca0109019d31d40c0907070a160a0709050a0d0202d1121e030402b7071107110504510291100f3005030702dc0205018d0401cb0424050301af121f0304180217030409100f08110504281703070717060302d90523120e10060302ac2237030402d9082003050708090729050609100f110810060402e120070907050302ca20410304100f39030412200703040b1d100106050302ca49020501d70a1a04040302d90804200c04060402d4042d0303050332fb11060a16110e070401830201be140c030e090502080b021001d010080a07063107090201a71a090633050301e0031b0102070603038902081a0403050a08010a080602080709081a020309090d0138010201c03806010523060220200202180102300103101002020801023e010301c03f05042505031e01030e0103080705040705030208090101bd031d0a18050301c0200717011106020b029d07050c140e0a04060c02080e0e0201af1819100404220708180405330c0a0e090f06032f8502d9220315080a060806200b0507030503070801019f1031030501c020020501af121f030501af18191004041c140c0309040f070302d90830070805030c140c100309030505090102b30806015e05023e0201870300,487) else (if page<54 then (0x5051008071118070401e10e0907040301d007021e021d0205080202a937040c0c0703020d090101e010070701053907022d2f2d31ff01d70910070402be0117020f050301e0100906040302bf0a061504040401ec0405030338070201e01906053305020705030a0f020d1908030c09030506020f08111f0a0202aa0e3a080403029e18290e011e0602081c0c20040332a101c0271804035b32f901b7390f050301b709310e040301c0013703042f8502d91118040531e807090f1905045b32f901c030040501b60a2e020807060301f10a0418040202ac03300f09050301b7093f0315050201f0080703021306025538019e0119050602bc010838019f09100f050501c1010610090603052f8501bb01c303063801a81003073801ab0d0b04190604018d0401c308040d1007036001900f09073106056001900f091820030d0803190f20030402cb260a0f07050501e7040311040401913f0a03050707310307050504060e03042d34c0020807090f1904050a072003040a07090f090201c31a020501bd0a160a18050301af1120070a0503019f1e2a030501c0200717040401a8202307070709010e0902028809100f1905041c080c11130503019f1034100403141104080703090703019f241d0305043401ac0c04040719100904018d01d6030709070307031902b12041020c06022d02e3031804040390030e0a030b0a01870800,516) else (0x1cf1811030501c00f02051008010612050402b00106071a1a0717080301b0071831040401b70107019801a618022f050402c9010602bd31020501c02102050f3003070e050402b30141030502c9010602bd01061001b038030502cd010601e901061001c0020601a618022804051001db0d03050a0e111108050502fa010602ee010602e501063e010601ff030e0b2a05063012020601d80a02063801073f0307030606070709040301c0330507040201b7182a030312061a10040302ca0f11370a05030609060b1e0106070201cf080a1a04050202b81f1108071f060307180a070f1a050212090130010220200202100102380103180802023e01031e01030602100301029e091e0108390602029e2701081805034201b607120f1a0721080201b718260a04040711010f1a07060401b718290601051c070201b001c33c03044902b7022d0e130602029e41070e040f060201c0200f0f040401c801f90e01090601090802060204111f050302d3061a1e0106030f080107070a1f121e0603210707050b05030185019f07183a050401c0201807050d01870700,411))))) else (if page<60 then (if page<57 then (if page<56 then (0x2b10e0a1e12110602080d100f2005035b32e001d03304020f07032d32f901df030501af3002050a0e0208071907031f090101c0300807051d06010117081f050506070731030205070709190a0102ba1509011127060202a022201c040201c0350a050c07060201ac019f1f11040401ac01be020f2f050301c0031d031b050301c00f11070404241f0104170503019d2f872d5d01c048081001180a010c10030503042c1608012d31f00c08029d010f070b06010707090f090d14120101c020020501d7091e010513060101a31e0204040d11030402a718070e040302be0117030502be0a0e0a040431a701e00e020807060301e00712060403110c070804300602029e1e0a0e121e06022f8502d90109073806031a02b1061207030213080402ca0e01240420060302c910111e040302ca030c0b1d0b15070302c9010602bd01061001b010210e05032d32fb01c03804042f8502d9011031050402c9070829040432a101df1903042f8602cb180e19070a070401c031020502d921020507301203050e10019f3b07050525021a06010707070301f107030410050201c03807050c0d060201c807180139050301c901076001980711103806030185019f071804360603019f24020407111335040330b8019f19170404018733c7071f020f060401c10e2903030a0e0208071106041c0c110c180503019f30020501b7181217071201870700,518) else (0x1e0100807053d060102e920020234a30303010809100807083a0b012d34a10714041406040711030d080304113109010711070a0818060202a40b071e12050202aa110601210f30070101cf10190601052b070102b00f09030d08071929090102b6010702af050901211728070101b70a040c040b060300083199010701b530bd02d602080720070231f3018801b61a0807060408070d0b04110603018801b629020f050331e801e10f2116020f07024f01b0220e120503010e03020427060401b728080a040302b1070831040402b8081021090e060202d22f8502da10181808070201a80705020a020e28080302b00e010907090f070402b00e0119040602bd1002061f0208071905032001c018070514060301c02b0d030301c0032d03042d32fb02062d32f901df0305338701d00205019f29020501c31c020534b11804020b050534b118020807050531f302b30b0a0e020b041109045401a803180407030c0c0920040604019d2fa1018801a80e012116080502d231df180208070f02080903070402a5030701c107073b04040a0e02080712060401f201077501a9172a07070707022d32f901b7390b0422070133d038020334aa0731030307020f19071921070120010230100202380103080802023e01030e0103060220030102ba0509011829060202ba0503071e231f01870800,499)) else (if page<58 then (0x2c9102f030501a201b20e310e050502c42807030d050301c038020418070804290504029c3f030e100706031f1a0303091504030e0901380707070310010d08012e309902b13311070510080201c020180705050201c0201f030401e018020537040c04080703020c090101d70910030501e007090f0335060230881b02cb0f090d1a09180903019101ac142803050f0702318e0d1a0a0e0a0e070201c3041910030c0602018d0401bc04120a04100b0902018d01b60a0f070a150703308d02d70a200405018d01b60a160406018d019f17110f0a10050a090231d52707018d018f21090f070213160c030283111e0f0109050908010801d80808080a050336090201b72c040c03030603030a080b01019f2808210404019f1031030501c00106020b01091820060501c31d10030401980401a403101904060207090b0401e308050f040301c1021d13040401c1022d030501c30429030530f92d031d030d030c080304019b04081c1914070404019f3d10040502ec0107029101070401dc040c040b060301d6070d130a150a0306090101c020100f04031907100502050305080201c001060f050418201f060401c030020501e0100f03042c0b05030c0504281007030505040c141c03090303020401880a0002e95a020101eb0e0a06010707070201d709030d0b050301e0070c080442060110100202180103080802021e01030e010306024001870400,524) else (if page<59 then (0x1c11f1c0309050201c0201f030401db2103030608060101c020100f0302018c0700080840030108043c030138082003010804020202021c030120100202380810030140040c0301083802022001030818020210100202300103100808030102b30806011f2018070201c020100807050120040401890400328101d10f100305074108010401d10b100f050301cf14100c04030198071a030501e010020502cb18070302040807080301e010090204033e070101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e30070130a101a301b7093f0502061b0f030401b71a0807031d060202a5071110280503319601e7040d040331c401c02e0a04032d32f901c00305018801b60a31040401c50106019f2912070721060101a7013711040301c038020403110d2807031e070101c030080705050201c0300f030401f0080703021c060102b13f030e07030618080101d9080106050913070101ff0a0e0a07032d070231d501b3019f5904032f8501a201b00752050301e3028d432ec7080190019f3008041b02d112070302132908036f60019807182906045b02d02eac2302d005052f850107028f432eac01b301c00505432eac2302b61a2018070332b101be022117050302c9102f030402b410280709071101880800,484) else (0x19f1e2a170109060201e0031b01020706021902f302072d02df041a010306070201c0201f030401e01e01050408060101920401a811071c041f020301070c0101c0031d030d0f0602141d0b080c050202f404030904030803018e0900101002021b02d1092004030c044003012001031001030408020202063803014001021001020420020108180201201010030101c020100f040101bb0c2406040240010320010302b13c060510050304020e03010206080301043c020220200202201c020230100202300103100c020202bf0409131112050504090101c01b21030201c0201c030201c030020301e0100c030401400103200103100202018d040001e0100c0303063807010402a606022e02052e0801030c0c0920020a0222090102b00c24140402030c090c0c200321080102c5010602c0010602bd010602b8010602b5010602b0300c030905020402a7040109170b05140702180c0101e10311103c050301f903041d011f060401bb0c020501c007191c040302c510200c030d0311080101c0201c03030e060101c01b24040d0501019f1c41030401c0201c030908018c0700,419)))) else (if page<63 then (if page<61 then (0x30cf02c60e0f0e031305080101bb14111f090301910700369801013590010101e0100f03023c060101e0100f05040301e01f020501f00f03020438060101c030050a21050101c0300f03021c060101c0300f030301f0050a09040201c03f020501f00f0302041806014d01df040d0f05040a0e0109160c0102ea32f91b3711050101c0201f03020c060130873602c910100b0d100709021e0802b3112f11010204090202e80b1103030109070101c0201f09040201c03f020501e01f03020408060102c91f010a110504221d020109060c0309090202e80b11030502e0100c03030604019008001e0240030110043c03014001021001020220020101c01f110f051d060101fe01091b040220010302040c0301040408030120200202201e0202319601f0080718050230010310100202300103100e02030101c020100e01018f060001e015020701053c070101b001e0100f040401b001e01e030501b001f0020601e0100e0105043807014e02b20e0a080f050418200a0102c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060130cf02c60e2003100602019f1e2022040301c02002050183019f0d1e1605051f03020408121e010908018e0b00,465) else (if page<62 then (0x1f0030c091b1d1f070140010310021e030140010310041c030101ff090310251b0601319802c9270303080403210318060231c401c02e11040201e130be02e80f020f06027901e702080e05026f32a00203400103019d31f62a0303100103019d3297020402f70908030233c9071818190706020206020202a430200303040418030131ef0103433196400302103002022f850104432eac038a0303202002022001031010020202a40f05042c0f090310090102bc010701d009100305029107090f1910060201c03f0505080f06020e2908030213090f080140010320020e030102c03c03090705024001032004020201c708111c030c0601030c090d121c12070201b90720030401c019071906050201e007110f0a10060332fb1106110f1109050a090101c00f3003022306021018020232fa0a0806020f2007032f8502f32708040330200410040201fb04030d040240010320010301c0201908040202d92117030302d90818081007060202060202019f3030030304010301ae0201db120f0104070202b81f021e1f050332fa1206020f0f11090502080b0104872f8603a9090701910600,423) else (0x2b02503080435060102bc010602b9010602b4010602b1010602ad18040311300601030c190308040d28080102a10303152905040402c70904031904061e090102b8142904060915070102b937020502cb040218040c0414080102bd010602b8010602b4010602b1010602ad010602a83804060e10060102a1030c190309042b080201bb14200d0309060101c020020501cf111c030306060102d90f121e040207052b29040302cd1721030301ab110722040402d9010502d5010501e9010501c52018030302fa0e0907040202d70217071f050302d007021e021d0205080101c02018070302019407001b02cc020c04031b02d1092004021b02d1190303101040030120010310023e03012001031004020202023c030102ee050a1008053b07011b02cc022c04031b02d12903032001031008020202060202040438030132cd0103018731ca4003022020020230a1010401f72eac038a03032f851a02f003033001032eef02f01a100402019d31e0020402c0010402b337020333ab0104019d3290020402dc07092001910500,397))) else (if page<64 then (0x80102024002011030020103c010020133b5180803012001030204040301201e020238080202380103180602030101a33d020401c0201806040201c020150603010197070002ba010602b7010602b2010602af010602aa010602a71806011105020703040a0a0402040e300a01050901060901082908024201b607031e1a07070302aa35020502c3040216060111070201b706380a040401c0380601050c100701071101060a380602241d0201091201090801029f08160801090828080202a7050901070801112008080b0101c0201e010504060102b7031807112d060201b70c1d1807050202cb2817032104030196080060010101fc03031e470501080102044002012801012401011e01011001013808020140010304020603013c01022001dc030a13060e330802380802020404020102c4093309040202c841020302dd010402d9010402d4010402d1010402cd010402c83804030401400103080202019504000402a90205070a020202420a0102a4180d030402bc0409030839060102ad130c08043501940700,394) else (if page<65 then (0x40c020202ab28020402af010602a81d07080430060102ad180403112b060120010201ff0305280828060130fe02cb0304110c212208014001020820020102b007070a0e23060201f807051d200502021e020110010232ef07090f072908070202c9100f19071006011a02b10304090f0908100f0a0301c0350a09040201c03f0302040f060102af281904060e0b070131ef400202083802022f85038a20030202a8021e1d0a0e0308080102bc1d020301e107070119050301e107111038050202bd10080729050202cd1b1d030207031e031d18060202d90f12030302a80711101907011708020f0504100807190703018b01c02602171110070202d928020402b4100f19040430d60a0e021e0a0709070901400103200206030134a60418440402018b0201c03d070406021109024001032004020202d9010501e9201803040201b101a0070119390204080131d708100c1b1f060201b90720030401c019071906050202d7021e11040430d60117021e0a0709050201990b0001e0180703023c060101e0180711040202bf020407030e060201e01f020501f80703020c30060101d71018110729060133ac2802015b01f72f8502f52e10060102be37040606040c070202ae37041404030402a4021e1d05050e08090201c0201f03020401980700204001970300,488) else (0x2de0e0511040101b90719071906060120200202201c02023e01031e0204030101b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a52040301fc0309084b05033c01031c0402023c01031c01031e6c01c00f111f210102020a0101fc03090830050201b001c0201e0402019f5d020301b001e0020401c0201c0201019b060003b1010102b3010602a7010602a31c02011130060102b2024101041d060102b7010602b2010602aa010602a7010602a33c02010918060102b2024105090212019a080001f80703021348060101895a33d7030333d4031047040131d101f807050c050302b007070a0e41060133f92002021808020233d001045b33ce1f030302b7010502ac0718030333ce0916030334bf01045b33e6020402ab11070140050120010308023e030120010308043c030102a4180d0308340601338e180202338e0612030231f302b00707181106022d33ee020320010308010301b53393020402be010502af1801100402020e020202cb09070c3001990600,387)))))) else (if page<77 then (if page<71 then (if page<68 then (if page<67 then (0x232001de01051a06040216200b0101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440030101fc030c0c093f060102f0010220010304023e030133e8040739040101fc0303250402200103040838030101fc030c0c18050220010304100202020e0202080830030102b11c0308042c060102b41c03080927060140010204200201100102030c0918031d0310080101bb06201608050102c3101904060e060202a4301d0309070601202004030160019c0328280d03070102b23c0201041806020202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a83c03030915060102a8010602a53c03030e100601432eac03ad02019c05006d01fe020301fc020160040101ff0c020e0242060120010201fc031111040201fc030c0c0a05020401020240020131e801e103041e033d07015b33ea04033b050110010202af1c020930050133ec07112a040131cd0401fb04111f0826080101e01e010917050201e01e01110f24060101b001c01d22040101fc03041e1f21060140010201fc030918210502040102022002010818019b0300,436) else (0x1b7092718040301c030020501df110807030201a4070035b752020120023e030102023c0301200838030120100202020e0202040c3003012f850104432eac02ea0303202020030140021e030140041c0301040c1001a1040001e01f030204083007016b46019a01021c0908161a0a01018b01c31c2003060602018b01c03f060318060104111017030e060201d6019107050c270507030703021c1703020c080202d2070a07071905020a0902018b01c1023c0404018b01c31c20090503018b01c33c03060503018b01c03f030501c0011f1f0405010e03020c100f05080401c03f0302040503018b01ff060308050201c11e2005050710070121171803024e01fd3f051305025b01f62eea370c641801a80f30090f0c021a02b118270404018b01c31c2011070901a008001e0240030102f0010202043c0301200103020838030102a20d130b35050120010302100202080830030101e00502170128060102ea2102023e022003014001030208180301018b01c03f050408110701400103021002020808100301019d329002130d050120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe0105040830019e0700,452)) else (if page<69 then (0x806020202e30e0302040101c03008060101a7060002ba010602b6010602b3010602af010602a708060121050202a7040406041e06020a05050401180207200901070302020406041e0e120a0102b1170118090f11070102ba0e0118061a09070102a3030e1028050307062a030402c91f19030302b30a022e0807060201cf2e02080205060201b70930030401b70a2f0b040301a6070034fb01015001010801020440020101fc03111037050102bc09040330050120010201f00c020301f8040320040118010114010101f8010611311206010e010102b00d23100c050102b82b0c090401400102380102040802013c0102380802020404020102bf010302b445020202cd010402c8010402bd010402b8380403040140010308020201a5040002ad030c030402ad0804031805030804030d08030425080102bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c1808011302a4020308040e1112130a0102bc0c041904060e070102b8050307170a130d080102b81138030301c0012f0107070501a40800,404) else (if page<70 then (0x4001020810020102b007070a0707022008020804030d0b04110702437c01b7092702070f080102b0010632ab01f807071a21060202c9010501b7031c0303080403180412060202b106050231050301e132f2041e0e04080a080202b1070831090502020e020132cd01036f31e002032f851a02c040040230100202019d31e0020402bb010402ac370203019d3290020402e307090804012e308d02c91f040302be1e020307240c03032e32cc1804020b060302bd0106028910080704030f0c18030401fc031503090f0419080201e130be02e8030401cf29020415031804110503080403210404150318090c0806022d32aa028011270a06032d31f202b8030e2a07070302c42704030307070701010e09181908060240010310020603014001031004020201c001300703040601072d01f00f0504012d0e0301a90b0001f0080703023c060101f0080721040201f00f020501f80703021c20060101c030050a09050101c0300f03020401a8070010010208010202400201380810030140010308040c030140010210010202080201300e020238010308080201a70400,413) else (0x2a1030a033405021001ec03030109072d080202b30a17101010060102e3010402e002080b04011a02b1112e050408040801339001026f32a302020187328d020201f72eac039d03022f851a0383030233b20103019d3297020302f7010302f2010302ef010302ea010302e7010302e30c0201ac040002b0070302024906015b34aa10030234aa010402b7010402a4070903025b01042d34b0020308010334b1010402be010840040110010308023e030110010308043c030101e5020809073006012d32ab01f8010621060202b001050191071011040201ff03020c040301ff060b10040201fd07130e040201f807140d04020f04029d071f050331d101f807110e022f070131d101f80721012e06012d34b8020310010302ba010402ab09020308200202021e0202041c020201ff03021318050231c401b7111704025a30a402cb070817110702318e01f90e02080720070102a80c0c030302bc080403211b060101af0104083002021820020221170202030c18090318060101e130f602b0080711060133b31001a90300,396)))) else (if page<74 then (if page<72 then (0x1a90e01090714060313029d0e01091806042d01f00f0901170313080213029d0e0124050432862d01f00e01091b040f0a0a0101a601c027180302040702018b01c03f06030801b007000e0240030110010302083803011001030220020208182003013001023e010301ff111015021006010c010101fe010504053a060240010302080803013e0102301002020e02020101f00f091906190101af080001f00e010938050101f00e0121040201f00f020401fe01091820050133ab0103019d3290040f04012101fd02090315200e08016f32c30c030101c03e0105040801ae07006f32d202010c0440030101fc03031504024e0201fc0104140602100103040838030101a90315031028060101f00f03061823060110010304200202081820030140010230010201ff030618230502041002010e01013c01023719920205391991020836050201ff0418052b0502301002020c04020132b301f0010d010918070401f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101f00c0321040201f00f020401fc0309182001ac0600,415) else (if page<73 then (0x4001012501f8070315072707010a0101380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002be041d02010901b2070002c950020110023e030102023c0301100838030110200202041c200301103010030140020e030102020c03010201fd020403053302010a0a01019d31e0020431ca010402c0010402bb3007090401020408092703020104060a0101c03e0105040501b1070001f00f03020438060101f10608050537060101f00f03021c050230ce01f1020c040402aa010732b301f1020b0109060301f00f0306040301f00f020501f10e05030401ff03020418050201f00f050517050201f00f03091505020501030401031007030105040503060a0e0802030c09030a05030c090304060b060206080a0f080502020b01090e04020420090101f00f0504191f060101f00f03061b050201f3010601f0030c030532b301f0010d010907140802030309090c0c03070202b0010732b301f00e010919060301ff05040118050301f00f090316021d070101f00f0a1806050201f00f0c1804190601030c0903090c0c1408010503050410080f07020c091305030c0602040809100b0408110801030c0903090c140702030c09030414110c01b00900,461) else (0x2b0010731fe02a507070a0e060330bf010802b007110305019907070a07070220080101f807050c11050202b0071110011f060102b007110707041e070101f807031e031d060102b0071f0202021c070101f80703022b050202b007030411050301f107070c05050301f807140418050202b70302021805030f04029d07110e11070202b00705021a0f060201e331cf01f807180a0e070202a5071f04020b1101b8080006024003012501f9060502013a0701080103021030030102a4021303022501f8030411042d070132ab01f8071110050201f906051309050202b0010631d101f807110e02210701080103022002021010020201f80705130a050201ff050c100120060102130a061d0501329601b10721040302b007120f0f12060102a60e0901210f060101fb04030e27050201ff05011b1d05020204110d1a0a0601083802023e010302a607031502190208080101fe0105011b05030501050c070320070201fe01061c021d060201fe0105012a1107070101c40408090c200507010204020232a701fd02060635010408014c0401fb030b0a2d0308014001020802020102b7070a070917060302b707111808090101b7080003b1010101f503070e33050101f806011130050101ff081029040101f8060121040201f807020401fe0111102001b606004201b30200,493))) else (if page<75 then (0x1fc03030e0729060101fc03030618050201fc0309030401ff03060810050201fc030c0c040301fc03140409050201ff040d0b0520060101fc030319040301ff0301180c19060101fc03180414050201fc0318090f1106011401eb0a0a0d03110c01bc0900338301012f85010201f72eac039003010202400301040103022020030102f520080e04010402020101fc0102110729060201fc03040d111f060201fc01022107190101bb08005001fc02014105014e0201fc01040d32070101f903031e2305016d01fc03030301fc0201212005012d01f00f020205011703130a015101f90802160a06080f090101f9060a1719050201ce02110e02170707014f02b5070810021e0201ba09003c0101020e300301021e02021010200301380802010401b902002501f807030202013908012501f803040701020235090101f80703020c050201f807060b30050101f107050c040401a907020601ac04070a070722070102b0071107070121070101f80703021c0502319902b106081905022d2f2d31cf01f807060431d101072501f8010611050301f80705030401ff03020c040301e10106070a050331d101f8070a0710060201f80711030d050202a50713020c0502042501f8030601e1010601c9010601c1010601a90702055b31cf01f80106110e022001b80a00,488) else (if page<76 then (0x1e0100c030201db1d020301e018020301f0080403040120010310010308020201c5040001e0010f01070705070101e0100807030201c4070002023c0301020602020404380301020e0202040c02020808300301021e0202041c020208180202101020030101ff03011d040201ff040d030301fc030908101b060101fb04031e040201fb041110040201a007011704035b31cf01f906110504042501ff03062c010701f808090e0217060101fc0311130414060101ff040810040301fc03180414050201ff0c1c080c050131d101f8070817110801c10800038a010101ff0302040830060101ff03020418050201ff03020c040301ff030608102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c02021010200301023e02021d02cd040809270201bf080001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a01be090004023e0301380101021e2003013c010201ff09180b04050140020201bd040001fc0303060830060101fc0303090c2901bc0700,413) else (0x1ff030510180501101002021808020233d01f020302b7010502ac071803035b33e6070110050120010308020e030120010308040c03011b02cc020c200502081802021b02d11903031010020202ec09180303100103080808030120010310020603012001031004020202020401c9040001f0080703021c060101e0051307040201e018050211050101e0180703020c060101e0100f03020401c8070001f8060130040110010208010202200201200102080102021002011e01030e0208030110100202100e020218010308080202080602030101e01002043201c607210208060101c7090001b001e0100e01050401c608001001020801020420020120010208010204100201181b02d1290c050110100202100802021c01030c0408030101e00711030201e010080704012002060301100c02020808020218010308010304040401c50400,326))))) else (if page<82 then (if page<79 then (if page<78 then (0x206020204040801d1040001f00f0302041806016b01e01f03020406026b01e01f06030801d007000e02200301100103020818030101fe010c02101206011e0210030120040c03012001030208080301021e020210100202020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c04200301100103040818030101ff030910140501101002021c0410030101fc030309150f060120020e030102cb030309100302040b09012001030408020202a103180d03080601041c020210100202100103040c04030101f0030c09040401f00f05040118060220010310020201cd0400181b02cc02310501181b02d12e040101f00c03041d050101f00c030918050101e01c0303060801cc070020100201101004030101f00c030301101002020c0202030101f00e020201fc020101cb04002d34a8020301e333ce10030234aa010402b7010402b0070903025b01042d34b0020308010302be010820040110010308021e030110010308041c01c90400,373) else (0x20e0202040c100301081808030120040202020204030133d001045b33ce18030302b7010502ac010502a40711070101d9060001f807030e1005015201ff050c010f060101e1030301110c0401d8080006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d703002d33f3020101f806010e13050101f80601111001d60600080102042002011e0101101002011c040803010601011c010218080202040402010201d5020002b004031110050102a20d11020b050102b11805060401349c01022d33f1020234c6010333ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c0301100802020206020204041803011b02d1091010050103a0010220020e03012004020202020c030120080801d10400,328)) else (if page<80 then (0xe01010801020c040803010c010208080202040402010201e5020002a608020234a40d01020b050134e601022d34bd02025b01032d34bb020201e333e10202338901022d358b020334b1010302be010302ba010302b7010302b3010302af010302ab0c0201e4040002021c0301020602020404180301020e0202040c020208081001e104001c02ea020131c219020101ff030204081001e0070002041c030102080202040418030103900102021002020808100301021e0201df040001fe0105040810060131cb01ff0501080d0601de080004021e030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090031a901022f85010201892eef0202432eac02f00301020220030118010101fc030c0c0a05011c0402011e0102020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108101001d90400,348) else (if page<81 then (0x280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101fc010101f7028d02000288010102840289020002020401f90400020404030102060201f7040004020603010404020108020201f5040035b501013589010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f3020002020c03010206020204040801f1040002040c03010208020204040801ef040004020e0301040c04030110020201ed040008020e03010804020202020c03015b34aa02032d34a8020301e333ce02030808020234aa010402b70701080401100206030110040401e9040006021003010c01010801020e020803010e010208080202060201e70300080102041001e50300,303) else (0x1cb010101c7010101c302c1020001c602bf020035a0010101d9010101d6010101d1010101ce02b7020001e3010101e0010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e302a1020035b8010101f6010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028402910200,282)))) else (if page<85 then (if page<83 then (0x1a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001a602df020001bb010101b3010101af010101ac02dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb02d102003588010101c9010101c6010101c2010101bd010101b602cf0200358a010101cb010101c4010101bf010101bc02cd020001cd010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ca010101c6010101c1010101be02c7020001d0010101c402c502003596010101d8010101d3010101cf02c10200,284) else (if page<84 then (0x18d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a201010195010101910101018e038f020001a40101019c01010197010101940101018f038d020001a8010101a4010101930389020001930101018f010101870381020034d801010199010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c02fd02000195010101910101018a02fb0200019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f10200019602ef020001ab010101a702ed0200,286) else (0x5c01015701015303c902006901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d0200019601010192039b0200,241))) else (if page<86 then (0x3b01013801013301012f01012b03f102004101013d01013a01013501012e03ef02004301013701013401012f03ed02004701014301014001013c01013303e902004f01014c01014701014301013f01013b03e102005101014901014501014101013e03df02005301014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015303d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501015901015601015203cb02006701016401016003c90200,218) else (if page<87 then (0x2b35c902002d01b602015901012b35c702002b359d02002b359b0200029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f702002d32c902001804e7020002a701022d712f8504cb04003504ca02002f01012701012301011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f03f10200,256) else (0x2b37ab02002b36ff02002d36fb02002d36d102002d01012b36cf02005b01012d36cd0200018701012b36a30200018701012b36a102002b35f702002b35f50200018d35f202005935c90200,75)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345).symm
def seedValue (i : Nat) : Nat := bankIn (if i<5584 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<5584, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨382,0x3757b23cdd092c2000fd07803a01c20d806802c415009804382000b4041,33,0x12b926223ef89d013ef272450209d90c670f421ea00bf0fd725322290a0f0af925164ed4933137b2b305630ab6154212d450ac5fd8c3e10240030ae78c43⟩,
⟨1953,0x37579ba12588c41fa0f807803841a00b1054026010e08003401680b2041,36,0x2a7e55a473890ee19f239047aa89d718ce4eac4f88967031041a4409000c28e4573c5670aab2b7456d88030ae52b7056ecae0017e12d025a457a15011e6a4534a918991⟩,
⟨1953,0x1babcdd092c4620fd07c03c01c20d005882a013008704001680b2041,34,0xa9f95691ce22d7067c8e411ed44f3880289d7179a28243d0914d1e6a548ca80906917243060add95c0159c2aac0bf096812d22bd0add15b6200c26445728c43⟩,
⟨1953,0xdd5e6e84960fd07c03c01c20d005882a013008704001680b2041,26,0x2c2811e09ec147026b87a117d6204800615bd28e4520cae78c182b7456d880309912b7056ecae0017e12d025a457a0c43⟩,
⟨1960,0x6c8849619a09404001fa0e807083401800ba054026012208703401640aa030,22,0xa9f95691ce22d7067c8e411eaa275c9d589f1031041a457a0b92001856e8adb1006159c56e0add95c0⟩,
⟨2407,0x1b22d63892c3c019a08003f41c20d806a0340174091,5,0xf5516b84dec8348b92⟩,
⟨2410,0x6eaf64424b11884001fa0f907803a01c20d806a03401620a804c021c100041,41,0xea619f2275c173070210cc1ea4633931f27644e4c842924b25324a2c9da95942b1254fcab4156912ce453479a95232a0241a41818542102456e8adb1006132251c8a4195cf2b7056ecae0142b⟩,
⟨382,0x6eaf37424b07e83c01c20d005882a013008704001680b2041,35,0x18e8134068705682db42c2939309ec14709bd84d72b1855b04b507a12b702b38add8aab2b8005f8181854210242b9457a0b9212d256e8adb10061322520cae78968⟩,
⟨1239,0x92c3c019a08003fc1fa0e106c0340174091,4,0x1eaa43b89bd9069⟩,
⟨1953,0x1e108003fc1fa0f907403841b009b,18,0x7e192b927404e348428fd7253250209d9141e25164ed4aca15892ad055a4ab3942b⟩,
⟨2410,0x24b11887802000ff07e83c01c20d806803001620a8,5,0x4d7229a3cd4a919501⟩,
⟨2410,0x3757b2312584001fa0f007403841b00d005882a0102041,22,0x9ee937c256e4e809c913b2283c4a649da927c2b3056304b5137b0f42319c4bd8bfb187c41a44c88c43⟩,
⟨5584,0x3645a6d12587201f00f007403601a00a804c024410e069,13,0xea619f2390480289d7179a282460c15ba2b6c56ecae00c43⟩,
⟨5585,0xda76a734db9d10e404a01d00d8068031816c0a801c00c004c005,12,0x1d4c0b204eb827a0294054c38108662b7a56e8adb15b8⟩,
⟨1960,0x1bab12588c42000fd07803a01c20d005882a013008704081680b2041,53,0xea619f2044027586642b5257443620bb9263e4eb89c98bf7210a25ec92592991148319c94593b50f4250acae815942b1254fcab415690f50259c8a68f352a4654048348812001856f4a2794722b9e56ecae00ace155625a857a15ba2b6c40184c88ae5⟩,
⟨5584,0xdd5ec8b34824b11804001fa0f907803a01c20d0054026010e08102c8154082030,51,0x2d041e189d7013a149025c01870b3a1a845dc85f117ee28ec47d097b256c2d5c633868727dc4a6445213ad27642db49d7127c276a41a45c9000c2b7a51c8a4195cf28422678adc15bb2b805630acc139326f655b057a15ba2b6c40184c88ace⟩,
⟨5585,0xd916b1f2ec23008803a01b40d8068032410e0710300134060020,9,0x238086801fc16403c319ce2d040061421⟩,
⟨5586,0x3539a6d09404401f00e106402a01420980268104060005,4,0xf5a3da84eb8180⟩,
⟨382,0x37579ba12583f41e00e106802c415009804381680b2041,49,0xb9e2b522ed80c395a8260c574471f95d214764d9c343937c16e04eb0633897b17d657409c9937b2ad85508a9d07a82b702b38add8aab2b8025a80bf096828e45108ae7881215ca56a857a0b92001825a4ade95ba2b6c40184c88c43⟩,
⟨1960,0x37559ba12588c01fa0f907803a01c20d806a03401920a804c021c082030,75,0x531417d0c66130851b8a36015602b21d1c38108662b5217e85208a6f1e1e31582b60c4721084b0451d934e26224d9c5dc93ee16ae4df067b0659275e4eb498f93b219dc2d049c9924b253222909da937b1c7e49bcacc15922b1855b0aa915462a8441a418185422b542e4800615c52b7a30645fc142128564f98ae595be2b7456d880309912b7056ecae015c7⟩,
⟨1960,0xdd566e84960fd07803a01c20d806a03401920b1054026010e041,32,0x2484492c7210e4125164ed473895892a7e56043d095692ace33e44b3914d1e6a548ca8087a820d22048ae3942b27cc2b4c57295ba2b6c40184c88c43⟩,
⟨2408,0x6c8b37424b11883f41f20f007403841b80d806a03401800b10540260118018,34,0x7900b4809c4453080013ad24483b048e593b524963f5caca158925081e84ab415691eaa259c79a95232a0e54b8a809069172456e8adb100627cc13a427304e7⟩,
⟨130,0x19ba12583f41e00e106802c415009804381680b2041,42,0x9d693b526f85630ab6096801040d68009806402941c08ad4946d09ce13ac4f8852413ae2f543d415b8133c11f056715bb27cc2aacae00ad32b8e05f8add15b6200c264457295aa15e800304b48c43⟩,
⟨382,0x12583f41f20f007403841b00d006002c4150099,6,0xac6128b205e40dc9f3142b⟩,
⟨1960,0xd4d092c2500f807803601500990300104060005,11,0x9fc032015b13b2052839189700e0856d861f0c43⟩,
⟨2408,0x1ac7cdd092c46010007e83c01d00e106c03401620a804c821c0b4041,33,0x5920b2e42e82dd15a916de2d9c0c001a528e4379456715cb2b9e2faca108aab18782b4cade881215ca2e4800615b82b76570061f017e13224decab60c43⟩,
⟨2408,0x337424b11804001fa0f007083401620a804381680b2041,38,0x4300130b2428f44cf047c21744d9c268806416de52a44ec814a205656a4a38146d12e01c10ad807a82b6c56e84b4081215ca2e480060539187c05f8041096915e82644ab60c43⟩,
⟨2410,0xd63092c4600fe07c03c01c20dc06802c41500990400164082005,36,0x14e24dcc3d79392159c3000a1284d1187e30f45040b6e298a52a463315cf13b240ac9e7146e28e051c84b815b00f5056d8add081215ca2bd05c90539187c3108ab60c43⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨2408,0x19ba12588c01fa0f007083401620a804381680b2041,64,0x228607f48a60ed61dd83b04a90950329f253dca7b0cbd19ee19707e706060b2417442cb85ba2b52435498f0d9303004e486f28b6e16ba0694a419472159c572c63395cf17d650845558c3c15a656f44b513d327d031a84b4156c20d220485728b92001e0030adc15bb2b8030f80bf008212d22bd04c88c43⟩,
⟨130,0xcdd092c1fa0f007083401620a804381680b2041,38,0x74401802126424084793ce15f02b54add07a828e4573c61e8afa15ac491c65e8f4819ee3d2c79a952329f625a0add95c0187c05f80410969001841a44c8881215ca2bd05c90c43⟩,
⟨382,0x24b07e83e01e00e106d03601a00b105402180b4041,49,0xe7c1ffe0b205b702940e464f4c4bc86eb16b856e0a390bcd159c2b54add95cb2b9e30605558af82b8030f05698c3e10242b945c914f62ace3218ad495a82b4e32307aa8f3529fe32248a695221914264483495bd2b7456d86470c43⟩,
⟨130,0x66e84960fd07803841a00b105401680b2041,32,0x12f6319c3d38bfb2b8e2d709d00b5116de135c9f3017e1eaa56e88a68f352b6c53fcab39522190a32386458c89190c322804110691322204857a0b92⟩,
⟨382,0x33759771258104042019,5,0x54709e813e02a11069⟩,
⟨1959,0x6eaf58e1e007e03e41e00e106d03601a00c005001800b405602080e0060020,11,0x4eb056a8c6715f026005b80bfb0bfc180c2fd8c60⟩,
⟨1959,0x19ba12583e41e00e106802c415009804301680b2041,53,0x148028de180814a097916da0ad03a4134b0dd6275cadc052415aa56ecae58aab15f05700adf15c70f4e05f87aa851c229a3cd427514ff2ace5488ac595a7190a32246430c8a191841a4181854210242b94ad50af417240208ae295bd2b7456d88030991⟩,
⟨2408,0x1ba909483f018007102080e0060020,7,0x17c8470897a28fe317ca371472⟩,
⟨2409,0xda76b2353624b09403e41d00d8068032415007d03a01c40b804101c00c0040014,31,0x1a3837f044d22361a8c3c9910c28000bcc51d8ba617541dd05ed895b0ad023544b714d228fc51f42f908e112f4264418185422b7056ecade95ba⟩,
⟨1413,0x1bd7d37092c15008002080c0040019,11,0xad02c2826809ec18e84c883030a8414e428e1483⟩,
⟨2410,0xdbe6c842500f001800a4032005,3,0x4643a415cb⟩,
⟨130,0x1baacdd092c1e00e106802c415005a02c8104040019,56,0x2a8039c4079958a19f412cc9da8feb27584ec872093ce200a56a4381096a12fc31a82c2944f18be25a44b4134b13ae0030292047c158c2b38ae587a72b8a15c0a108aab17f056f856995bd2b7456d829d051c0a7215084c8881215ca2bd004115b82b765700ae38c43⟩,
⟨1959,0x34dc24b0a002a010004101c00c0050020,10,0x2e105840d9616743b585f20c0c26444670702⟩,
⟨4143,0x1b22d4d092c1e00d804c8180090041,3,0x25c04ec95b6⟩,
⟨5584,0x34d99d00cf05001c20d706002c4140096040010405c029,13,0xf0221aa16e879011e90b7e1df43a8072311644ac846712dd⟩,
⟨5585,0x6d3b643a6c10e86f81c20d806b830017409604380bc052027,11,0x3fb042f92601c8a21a85dc86ae0d601e4c3641524⟩,
⟨5584,0x37afba9d646a6f4d99d00f006781f80e106c035c1800b105002580e206002080b8052005,11,0x4eb05b50a3b12fc31a80be15d029061d4046712dd⟩,
⟨5584,0x3755ac7d4de7402500fc07803001620870388104052005,68,0xf961b143ba097a1772317c722832e2ba007f4790077d0ea0574445909d71a7255a4a95950a09c253d87a10cbe15aa32fc0d2905d17140f0c0b68af809d656a095908ce279c2c38ad490690e9256b4adc15bb2b80571461e95bd2b9656f8007816a0232031c364068a05900168142814a0e845084ae387190e462b9496e8c43⟩,
⟨5586,0xcd1092c1f20f2070835c1920a004c8220030010,10,0xa7d8d39191839f01e195a709c256a09d59338⟩,
⟨5587,0x6641f20f207803841b40c906002c4150099,7,0x3cd469c9521190c53eca7c94f6⟩,
⟨5588,0x337424b0c803a01c20d806b832414009804b821c052009,19,0x2db87738e481c9c3e402710065056841a418185422b542e487ff90000018345867d0d95⟩,
⟨5589,0x11887801e00e106f03681b00c906002a014009e0488238110087,13,0x106a1dce45345b70e4e1a1a41a45c912dd29e45404a918f90⟩,
⟨5589,0xdd56b1c4620e106b8324180097048821c052008,41,0x968052a22844a80f6a118c1a1caea880a0e842fe09f3133f276a562caa08e481ce23e4096e87492b5a56e0add95c02842571cae293ab26964ce061e95bd1ffa3ffc8000d971a2c33e86ca8c43⟩,
⟨5590,0x3755ac7080838418004101800a4040008,16,0x52825a03a10bf827cc4f8c96e94212b8e571461e95bd2b9656f83918c43⟩,
⟨5591,0x3755ac70d003841ae0c90600284130097048021c052008,46,0x95c896826220a50677874217f04cc4752907220e63ca483494212b8a572cadf0fff1b2a1c8ca9b15942b103a88aa0158a276a575832c95ad0e364b7448c15b82b765700ae3874920004d2c7fe9338187a56f467d0c43⟩,
⟨5589,0xdd56b1c4620e106b832418009804b821c052008,49,0x96821740a50836074217f04cc89988b731d4c55acaeb95402b1656289da95d60e46196438d89182baa41a43a495ad2b7056ecae014212b8e5714ae595be26964ce061e95bd17244b747fe8fff200033e86ca92471b2e5404a890c43⟩,
⟨5588,0x6eab58e231070835c1920c004c025c10e029,19,0xe60aea02b205685754a7903030a844b74ad695b82b765700ae3934b267030f4ade8c43⟩,
⟨5588,0x3755ac7070835c1920c004c025c10e029,26,0xaeb00650cb21c6c48c13b516825630aea000c0e9256a8ad695b82b765700ae393ab26964ce061e95bd17244b748000c43⟩,
⟨5588,0x1baad6383841ae0c9060026012e029,28,0x2bac1fc49da82b402fc2544ac595a709b032346450c8c2ba84000181854225ba1d24ad695b82b765700ae3934b267030f4ade8c43⟩,
⟨5589,0x37adb4ed90e9b737597610603f81f20de06c03181800b604081d80ce04101b80c0052020,45,0x156a2a802dc07388f9013ae0e601e182c802a80450060828428de51e817a86a60ed6208c2f88b82281c21d44ba898418cc573c181814a00183230ad395c52b765700ae306b22b7456d82ac947f0e46150896e8c6a⟩,
⟨5591,0x13605b02040ec04101e80e006e026,3,0x1a9846f8823⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨5592,0xda76c874dd9d1cbb08301fc0f906f03681b00c606002d80ec06702080c0052020,51,0x3e0c273121c206e55fc941953f2a823e447390bdb0e8e0c9c633875911f417c4aeb89d70786016815a02c817ac059406082840d1451eca3915d518d417b0a3f83030a844b7439195ad0294003064615a72b765700ae306b210cc56e8adb15b0⟩,
⟨5593,0xd916a6f37597612584702000f907b83c41d00e506b832411003c0100078030010,24,0x2622aac51d84b609ac443881b9121250654f80060e7219180f0cad3854220d24eac573131f275456e8ae01400⟩,
⟨5593,0x1bd7d3767441f20f706b830010204101800a404c020,58,0x988a3b0018391c6421283206e2aac2a384ea161a57644eb95bb05680b203988bd60e90572cae002cc04f41a28adf13f22b8e1a6863385ca0eb223e82f895d7290651eca39145c20d20c0c2a112dd27562b9839195aa2b5a30809d513b2275e219893095bd2b7456d8ad80c6a⟩,
⟨5594,0x369da9cd36e6e849614108003c41d00e106f036018c0b603b018007c03801b80c0052026,23,0x55a85b8154007303a9815a02c826620b3013d09d70d3e0b9c353146e28ee51fca3e83030a8456f4add15b6⟩,
⟨5592,0xd3767441f20f706b830010204101800a404c020,58,0x5a384ea073042e815a02c80b220b3013d15d828de51e4a3d15d70b3a1a842f895da174c56ec62f8b822b962ed8ae0140e130021d44ba95be27e4571c4c20c662b9e5764181854225ba4eac39195aa2b5a308098f93ad20004ea89d913af10cc4984ae295bd2b7456d8ad80c6a⟩,
⟨5593,0x69bb3a20fe073030008203701800a404e020,20,0xed61d3c2f8855910ea520c63395cf2b7c572c5dc86ae0d64150896e87232b7a56e8adb15b0⟩,
⟨5592,0x34dd9d107c83dc1ae0c002080c0052020,44,0x94007bc47a020d05682ef413d068a174c1a7cae58bb60d4c123c43a95be27e451b8a21947729b03198ae7947f28fa520c2f615d82bb25714ade95ba2b6c2198ad803030a844b74573072318404ec893093af⟩,
⟨5594,0x19d012583e41ee0d704001fc08203701800a404c020,42,0x5cb8bb6177a4fb847a0590078e40dc250059709d607bc15a02cc04f41a28354048f28dc510ca3b94d828fe51f443a85e60606150857313b10e4630809d51261275e003c0a5000c1918569cad415a9⟩,
⟨5595,0x6eab4db9d012585041f20d701c00c0052026,35,0xf1c6cc84eb1f22275c1e182b40e8e1cb0166027a0d1451b8a3f947e20d20c0c2a113ab27624ac80a5000c1918569cad415a92b765700ae38c192b9656f8add15b6⟩,
⟨5594,0xdeb69b81f20f706b830010004101800a404c020,21,0x74a0ed61e282f906062bb621a8aed0c6615a8573c3a493ab15cc1c8c9d912612b482338aec12dd⟩,
⟨5595,0x34dd9d00a0030016c08002080e0060020,11,0x17082c2074a0b3a1dac2f906060bcc569046712dd⟩,
⟨5596,0x1baad2067402500f7073035c16c03801b00c0052027,34,0xa7c82001978344c1e383c309d60b203bb80c202320a1035806c4174c572c5db15be27e456f4add15b610d44c7c80013aa001e05280060c8c2b4e56a0ad486c8⟩,
⟨5597,0xdd56b1c1cc066,4,0x2b962ee4adf15bd⟩,
⟨5598,0x5f826c11605b02000fe076039815807c03801b806c030006,6,0xf784a0092023d84120c11⟩,
⟨5594,0x34dc0f907b835c18008002080c0052020,51,0x3d0879e13ee17722ed8ae58b9718185778803053a2b6c56e8aee86b210ea57706330ad428dc510ca3b94d82bb4573ca3f947d2906576c2a110690e924eac57313b10e4630809d513b224c24ebcad212b225ba003c0060c8c2b4e56a0ad495d8⟩,
⟨5596,0x34d80f906c03181800a604b024405c006,16,0x3fa344ca7b077d1d0a22c81e38cf7206e4ac8467100625ba56c06470444⟩,
⟨5598,0x7c83dc1b40c606082e816c0b005602981480a004d825812208e044021c080006,14,0x7d90ee3285442a4726923812703958a768201040007fc0fe929a⟩,
⟨5599,0x33a024b10202600b004401c0090028008,8,0x6a40048a24800c1918569cad415a9⟩,
⟨5600,0xd9068fb3a024b044815406e029,26,0x800840e522e5caef81a902ca05bc29204eb13b233dc67c82c802941c8860e0f3c2b7456f4076800c1918569cad415a9⟩,
⟨5601,0x19d012582600e405502480dc052026,18,0x5cb95df052006a40b2816f0a48052839100ed0018323015a04eb060e569cad415a9⟩,
⟨5602,0x8701820be05c02c01580a00488238110040,4,0x215224d472b152f⟩,
⟨5598,0x6c834d80f907b835c1820ba0580280136088043810007402e,35,0x393477194f11f6054cca988935215241a8a000d87246a4fa4a7e15082bc44510aef0d130eea1df43a813ab27624c7c9d6900024c24ebc94d000f001844ac79e08b2⟩,
⟨5396,0x1b2007c83981b00d705e02e81700b605802b815a0a80538280110087,19,0x3f1876e8faf19783934a0014fa29e248d89f515132a2e545068c913d27364ec48958f3c⟩,
⟨5603,0x36419d012588701f20f706b83041780b004400dc052026,40,0xc5e2a7c33e01770a623a985688b8613b2504c97712f418d4578449b04dc197854f4a9794f60e924c7c80013aa27644a680060c8c2b4e56a0ad48c1c2b7456f44c88f671e782ab05870ae6⟩,
⟨5396,0x1b20d3667404960f907b835c182029,61,0xea213b24c449fd15e12a7e3b2c65d15302a623b7449a906a1a2834480fe93e92a5453f0af1951423c61d8c35707930eca5778af015b111642ab07b38f8a25642338587099120d21d249d58ae627624c7c80013aa27644ebc94d000f00183230ad395a82b5221a89308c1c22563cf0add15bd⟩,
⟨5598,0x998494087,2,0x72493e2⟩,
⟨5600,0xce803e41cc0e106c035c1820ba054026c122040,14,0x704934927f64fb848d092227564ec494d0c8c2b4e56a0ad492ee⟩,
⟨5603,0x34d810007c83c41cc0d806b8304140040,9,0x13fb250e4facac4893812964eac9d8929a⟩,
⟨5604,0x6c841f20f20748398192030014808003200a,7,0x4fc0ae795cb05b24d049a60bd6⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨5605,0xd3667401f20f7070835c182029,48,0x181830444b5146e2b9e3120a1f144226de09d09960a9f16d42dc094215e41c12578c21303c30d0a578015a04eb21ea4bb85c9103a0e924eac9d893ad27544ebc94d0307001841a44c892b22a28577864615a72b5056a49239261⟩,
⟨5606,0xdd56df7645b21d3769b04960f2078038012003a01b80c005202000c8028010005,16,0xb581d401680114289651b8232143e287a09dc5970bfa1818052839100e9⟩,
⟨5607,0x6f5f4dda6cce8092c0ac0370148080032011,28,0x8be16b04d107500030128c08a0284059801f012402d028e4513c183814a161c233839104260e920170074800c1918569cad415a9⟩,
⟨5608,0x1b22d90e9bb4d99d012583f81e00e6070035c13009003b012006e029,39,0x8c41c281f904e801f03549440289a52185df86b228e051b05dc874812d4572caf30bfa18cc573caf3868509d62b989d88307001e2338ae284260e9201701e1800c1918569cad415a9⟩,
⟨5609,0x69b33a00f907b83c01d00d70648304120029,61,0x106a2152361c49a9144228644f40fe8a7d14e44d5c84a8e6525e8544ca7e150819c25648aab154219743380a7b0d9a1b3233f06e310292bd04eac610131f275a40009d513b2275e4a6870513b1001e0030adc15bb1c161d248348991256421a8a8a15de1918569cad415a9248e4984af28a0f⟩,
⟨5610,0x67404cc0fe07e03e41b00d70648280132091,14,0x84a8f922b2436647a113ab276241a495915de1918569cad415a9⟩,
⟨5611,0x1b21d3609f84cc10107f03e41e40f0068832418209104380e0052008,18,0x14287210e90572ca390bfa181831486270c1118903e487c7014a00185778ae292f4⟩,
⟨5609,0x34d99d007c83dc1e00e806b8324182029,34,0x6738e6a2bd60ad027595ea26de4bd06af8cf912343d9c7c515e927564ec49d513b2060e41a44c8872210d4545045908ce2564577864615a72b5056a49239261⟩,
⟨5104,0x1baad9083c81cc0e4,2,0x9f813f4⟩,
⟨2374,0x1a6cce803e41ee0e806b8324182029,59,0x41cc84d92bb258842549ab936f23d02518aca155e2b1a5624ac515882b0e4a1c903140027e0573caf394e8078613b893c928212344b8caf1894b0c944bc4af4939b27562b989d893aa27644ebc94d15b82b76382c3a4906913224ac843515142bbc3230ad395a82b52491c93095e5⟩,
⟨2374,0xd3667401f20f706b8324182029,32,0x2bd024886cd134528264d244a30a0f275630809d913af253438289d895b82b76382c3a4906913224ac843515142bbc3230ad395a82b52491c93095e5⟩,
⟨5609,0x3645b21d3769b33a024b09483f81e00e6070035c13009003b00dc052008,14,0x21702742bd01a1421303c32b5056a43a4944028e02fe8ae79472⟩,
⟨5609,0x3645b21d3769b33a024b07f03c01cc0e006b832012007603400dc052008,49,0x75e00fc1f183e08013006403b421701a9177e2b0c4ec8b2516582bd45bf15ba17144174af48bb62b984fc05fd15ce298a52f463315cf28dc51c0a36947201844e6c9d593b10294003064615a7161c1c88ae28426078656a0ad48749⟩,
⟨5610,0xd916c874d99d012583c01c00da04801a4092029,16,0xc1419dc57a94422b82573c5fe8bed0e561cc85870426078656a0ad48749⟩,
⟨5608,0x1b22d90e9bb4d99d012583f81e00e6070035c19009003b00dc052008,25,0xbf4171457a05dc828428e4573c5c107422b742764af515e927564ec40a5000c1918569c3910426078656a0ad48749⟩,
⟨5609,0xdd56c841cc0e006d03200b404801c00c00520240100064028008,6,0x1420257177256e84ed09d9⟩,
⟨5611,0x369db21ce8092c13005602480dc060029,12,0x154805bca3602e7183a0c1c0060c8c2b4e56a0ad48b0e⟩,
⟨5608,0xd3667401f20f706b8304120029,46,0xa25818602e62df8af595e92b9e579c07484ee20521a1caf192f12bd0017821303c327562b9861013aa27644ebc70513b102940030adc15bb1c161d244c88b0e0e4421a8a8a15de1918569cad415a9248e4984af28946⟩,
⟨5612,0x1baace803e41b00d706082e81600a004d82440c204902000e0060029,18,0xa26947002e60a146980bd6127024680de93ab25340528032000c1918569cad415a9⟩,
⟨5612,0xdd56c873a024b07f03e41c00d806b830416009102480dc060029,38,0x17d0b2918d42a7c49c0c9c298a31986980cf728dc51b0a3915eb0e640b9c5960b7e2bd85730ae713ab15cc4ec494d0c8c060e569cad415a920d2264446712b20e4457147b38c43⟩,
⟨5612,0x6c874d99d012583f81f20e006c035c18209102480dc060029,48,0x1cbe32e467b8a3d02e605ec59702e418c02f8097892f41a2624683be87500e562f5835702e7050a09e8a39144f2b9e57b09d5929a060e38289d88749029441a44c88722116423389590f8a1ece01900060c8c2b4e56a0ad48c43⟩,
⟨5613,0x1b4fce804d81f20f706b830416009904881c0070037,35,0x1b2069486a8192c240049a8be01a6c53d849c14e6197432e426e0d3019ee14e49d593b1263e40009d513b2253426449590f672bbc3230ad395a82b52491c9308c43⟩,
⟨5613,0x1bd7d3667401f20f706b8304092029,39,0xd4800f0525039405cc27595ed17720594a3d9472289e4eac57313af1c144ec40a50b0e0e443e28032000c101657b0af415e52a2821a8aef0c8c2b4e56a0ad4924724c24ec89d50749⟩,
⟨5603,0x1a6c07c83c41cc0d806b8304140040,2,0xaf192f1⟩,
⟨5614,0x674023006102a80e0052019,7,0xa7415a0539060e569cad415a9⟩,
⟨1244,0x19d007c83dc1ae0c105802a0122018,31,0x44f48648d29192c24d469b9513197453d86980cf709b813ac9d593b1263e40009d513b2275e4a684c892b21ece577864615a72b5056a49239261⟩,
⟨5615,0x6c8b3a011806402600c205a02b00e0052008,10,0xadd09d9155605cc14e800c1918569cad415a9⟩,
⟨5609,0x3645b21d3667401e00e6070035c19006102d00e0052019,23,0x57a408c072117ea51bcae7944c289e57bc28713ab15cc4ec40a5053905680c1c074800c1918569cad415a9⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨2374,0x69b33a00f907b835c182029,34,0x5fd15cf101657b4af609d92b742e08af484dc2bc63d9c7c515e8128c5794a8a072210d44ea89d913af1c144ec43a48991161c577864615a72b5056a49239261⟩,
⟨5396,0x6b1f3a024b07302400e405502480dc052019,13,0x15cf289e57740bc06b20a4857840060c8c2b4e56a0ad48539⟩,
⟨782,0x6eab3a00f907b835c1920c104c018006e029,40,0x61c01fc4090a3b12702da8ac492842bba49b89a593ab275a4a680060e0b25dc43d41e186852bc02e08add15b6128c38289d892b2132241a4aef0c8c2b4e56a0ad4924724c24ebc9d50749⟩,
⟨782,0x19d007c83dc1ae0c103000dc052019,45,0x18133c01f009f944f2b9e0c384eb9514029430600768aab161c2b98006051d2b7056ec70582b4060e0f0c34295e0170456e8adb09461c144ec4959099120d2577864615a72b5056a49239261275e4ea83a48539⟩,
⟨5396,0x6f5f5e9ac8d4de90334410007c83841b40d806482e016c0a003001540740360148080032011,32,0x17ac4a1008a8b600e94164851d807e004e027400c099e04b004fca39144f0294577892395ba01da003064605390a3a1d24adc15bb05680c1cad395a8⟩,
⟨782,0x19d007c83dc1ae0c90608180052019,61,0x282016c204854f8a3b12702dc05b51589176c4a1093713f02696573ca8a13ad2534052800608ce15f04eacad215bd15562c385730c180a3a56e0add8e0b05680c1c97710f507861a14af00b822b7456d84a30e0a27624ac84c890692bbc3230ad395a82b52491c93093af27541d2429c830e⟩,
⟨782,0xce803e41ee0d70608180052019,45,0x2ee02565774a47072c2b9e5130a25144f02f014900b789d7061c57805c113aa275e0c1c006106913224ac85558b0e2bbc491c5730c182b7456d84a30e0a276214e428e95b82b76382c64615a72b5056a43a49261⟩,
⟨775,0x67401f20f706b8304052019,53,0x2f307fc10001e1891a281c07605fd02ec05085774ae7944b2892513c12b95ee0a1c2e4818702b40a3a4eac9d513af060e0528adc15bb1c1641a44c888ce256456f40768aab2b7456d84a30e0a27621d2458715de248e4984573000c1918569cad415a9⟩,
⟨782,0x6eab58e0f906c035c1820a004c821c0c2040,16,0x127e5624941105a1b94503897381d820ba4eac9d8929a001856f481d0b8a⟩,
⟨444,0x3539a6dcd1092c2000f907403601ae0c105d0280132061,21,0x1bc13ae407880a0d9a250441689d593b12534003083494422b9e0c38add15b613223230ad395a8⟩,
⟨2147,0xdd5eb1f4819d00e004001cc0da06c03041700b60340184052018,30,0x5fb8bb923941ac0431877723d224f414787220886017006103991024407800609912b7a13b8aef0c8c2b4e56a09238b8a09d656a4a3915cf⟩,
⟨2147,0x69b73a010007c83981b00d706082d8052018,40,0x1b22ba04eb83c328164d2069815342a6454c44318bd603784eac94d000c161c4ac8ad215b82b76382c5c5030e170440e870513b10e9213ac27715ba2b6c2644aef12471918569cad415a9⟩,
⟨5396,0x67404cc16008e038012008003f81f40c2055,13,0x5d90c4e161021c80ac0cee0f0c00615de1918569cad415a9⟩,
⟨775,0x33a00f907b835c182029,37,0xf5009b8545063012f418d4218ca5b145c18ce573c1870b82207413ac2770307155656e8adb0946161c2644aef0e0a1918569cad415a90e922b989d893aa27644ebc9239261⟩,
⟨1244,0x1a9cd36899849612807f03f01f20d806b8304132091043819c06e029,17,0xf921b32425487009d72b1e32e80b28d3019ee00309d593b1253441a47a80f4a⟩,
⟨2374,0xd3683f01e00e0064026410006102d01580a0020,12,0xc582ba05648aaa17f62e28a5b15cf20ba56f4add15b6⟩,
⟨1244,0x69b44cc24b08083f81f20d806b8304132091033818406e029,31,0x2c344a309e713ae3abc74315a70cd2322464604dc1e942b9894d0b9418d4319c63012f428e4573c82e8b922b7a56e8adb15bb2b802fec5c512f1⟩,
⟨2374,0xd376747374266125844012008603f81f40c2029,12,0x48c10e41590404119a0f08ad3866919180c0c2a115aa⟩,
⟨5600,0x69bb3a39baca4892c25009003380dc052005,6,0x608404119a0f08ad395aa⟩,
⟨5601,0xd4de6eb2ee26612583c01d00d8064830417009904382000fe07d03081580a0020,21,0xa7218c629e467206272a8018a05550e8609da2c3429c8bfb171452d8ae7905d172456f4add0cfc⟩,
⟨5603,0xd3767442fc12804001fc0ce037014806c022005,9,0x564177a101002380c105640c0c39106b2⟩,
⟨1244,0x24b08083e41ee0d706082640c2029,77,0x5b81b0e44f42a90900040023ac53e8a7218c657847328ce12a142a7caaa15402a2c32c065f0d991d0c4ac4ad403970786578c67e09d702ca003c006094609b82198adc15bb29ba51c8a210bb92b80318063395cf17ee2fec82e8b8a0a721d249d58ae62762308098f93ad20004ea89d913af248e498494d15bd2b7456d8ad803070a8441a45c90b9418d44bd09789413⟩,
⟨2685,0xd916b1f4dd9bacbb892c1e00e606b82600c20370148080010005,19,0xa243a115dd2b9e513c13282570a5803a455584ea161a4eac57313b1172456a80a50722⟩,
⟨3718,0x3755b22d63e9b81fc0fc07903c012006101b80a402200a,11,0x1f2016684380e3c572c3a10bfa181856f460c0722⟩,
⟨5398,0xce8892c1fc0fc07c83c01cc0d706082d813009004382000c2029,36,0x5c101026384b60a0a02b021c94b628b851086300c672b9e3a181e18a7d10cc56e0add80651c14382c00607492762491cadd15b62b6041a41818542172456a83390b94⟩,
⟨5398,0x67444960fe07e03e41e00e606b830416c09804802000c2029,36,0x128c50fc62f8c662b705130a2795bb04ac570029604750a222aac1f682b209d4233458683c22b4e3230a8b067215cc491cae295bd2b7456d8ad803030a842e48ad50b94⟩,
⟨5601,0xd916b1c4cc24b07f03f01f40f004001840b405601c0080032008,16,0x152c14145fd14b218be3198ae7944b289e0958296047515565714ade8b92⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨5601,0x19d1cdd09984960fe07e03c013008604001840ac029,29,0x50409fa52d8a39144f152c3180ae78bfb2b8e578428882b4212a13a858695912b4e19a46450c8c2b7456d8ad81069060615085c915aa⟩,
⟨2685,0x3645ac7d3766eb2ee24b07803981ae09803080dc052005,7,0x29f415a067b09d40c0c2a115aa⟩,
⟨5605,0x6f5c49610107c83dc1ae0c103080a4040019,55,0x31847538f8118c0319c54f839d0b06076027805a709fa2aac67c852c13ae0b4008382dc296c51c8a2793ab263e4ea8add15b62b600c0c2a10b92088854589d78e0a27621c8843315b82b76382c3a480e90018578426e12f125e831a85ca0307248e49849d90ae6⟩,
⟨5605,0x49610107c83dc1ae0c103080a4040019,42,0x31b94b404ae51c0144874217f45774ae795e501d20ad09d593af2b7a56e8adb15b0060615085c90e0a27620528006072210cc56e0add8e0b2bc2137097892f418d42e5092393b215cc1d249308307⟩,
⟨5608,0x37ac24b08083e41ee0d70608184052018,52,0x1d4e2a7c6308cf90f901a304eb87172b961d080de8bfa2bba303062f8c662b9e4eac98f93aa2b8a56f40a5000c183038289d895ba2b6c56c043304e609bc56e0add8e0b2bc2491c5730749098e137ca8b04dc25e24bd06350307275e49849d90b94⟩,
⟨5609,0x3755a6ece884a01e00e601d00dc052024,8,0xe2e1a305fd15dd2b7a56e8adb15b0⟩,
⟨5612,0xd916a6c49616007c83dc1d00d706482e81600a0048821c10007f03e81840b4020,14,0x54f86281d4e357c6308cf927562b989d8931f2754491c9308b92⟩,
⟨5605,0x24b08083e41ee0d70608184052020,43,0x6d857409d72bd8318063395e9296c51c8af40aab09be131c26f04d609cc5794add15b62b60504ca8b13af1c144ec40a5000c10cc56e0add8e0b2bc2137097892f418d42e5092393b215cc1d249308307⟩,
⟨5612,0x1bd7d9102600fa06102d0154092005,3,0x6d84f98a0f⟩,
⟨5608,0x24b08083e41ee0d70608184052018,50,0x6318ce126de53c86af8c6119f2275caf60c6018ce57a4a390aab2bd0131c26b13ab263e4ea8add15b62b60504c70513b10294003043306871f0219e0af295b82b76382caf08b94248e2b983a4951609b84bc497a0c6a275e49849d90307⟩,
⟨5613,0x26612583dc1d00d706482e81600a0048821c0fe07d,11,0x318c670936f29e4357c6308cf927564ec498f93aa⟩,
⟨5616,0xdebeeaf645a9cd36892c1f80f907b83a01ae0ba058028012208704001840b0019,18,0x2780aab13ce06d84eb95ed18c0319c57313b2248e4984add15b60a842e4800614b6⟩,
⟨5616,0x37afb22d4e69b44960fc07c83dc1e00e806b82e81600a0048821c10006102c00dc052019,14,0x14487422bba57c0a3913b1275e56e8adb014a00180ad01818542⟩,
⟨1244,0x12584041f20f706b83040c2029,40,0x13ae57b40de8c5f18cc573caf8050c2bd03e0433c06872bca2198adc15bb1c14382c00615e12a2c1370a0992f125e831a83a48ae627624ec89d7924724c25714ade95ba2b6c56c01838b94⟩,
⟨3075,0x1b4ed9083f81f8071034019c0c204901b80a4036005,14,0x2b20bbf05d853606018c660f9051b8a36147213ca0594ae28303⟩,
⟨5398,0x92c2000f907403681b00c90630304122087,11,0x3d90753092a21d8246867c906913224a08941929a⟩,
⟨3075,0xdd5092c1f80f907b83c01ae0c104c021c0c2029,34,0x1e18e862a2c4d2c4eb8c0314fa1d085fd13ab27624c7c9d513b22b7a0c0c2a10b9409b857749d795cb2b7c56e8adb15b010cc56e0add95c02b8e4984183800c⟩,
⟨3718,0x35919d1133092c2000fa07c83c41d00e506d03601920c6060826010e07203080e0052020,28,0x78602dc958828224522048902131125ee4cb49b793571476019472395162b6c56c0ad50b94176c5000adc15bb02940030941929a⟩,
⟨3075,0x6ea84960fc07c83dc1ae0c104c021c0c2029,58,0x574022909ac14145c6148f2968317c633147028e427a40b2873100c8275c74310952b1a561c943864a281c300c9d5931f27544ec8923929a2b8a41a44c883030a842e485ca04dc27e056f49d895dd275e3064ae595be2b7456d8ad8072210cc56e0add95c02b8e4984183800c⟩,
⟨3718,0x69bb3a224b11888903f81c008003f41e80f107283681820b8,12,0x219648a4836108420e84b0049f93fd20d226449621501⟩,
⟨5605,0x1a6ece885f82e007f03881a00ce06102480dc05201b,6,0x38b87c30ac82e245df89e5⟩,
⟨3718,0x6eab3a224b08003f41f20f107283601ae0c1,18,0x74315942b125620943928224f250389d5929a2b7456d8ad814002b7056ecae015c7⟩,
⟨5605,0xd3767441fc071034019c0c204901b80a4036005,13,0x15e5298a5360633146e28d851c80b295c52b7a56e8adb15b0⟩,
⟨5608,0x3753a6ecd265d81fc09804801c40d006703080dc052005,13,0x7c317122efca628c6628dc51c821c028907861c78032814a⟩,
⟨3075,0x375424b07c83dc1ae0c104c021c0c2029,35,0x54589a595e813ae579453e874217f43a18601800c27564c7c9d513b22b8a1508ad50b9409b84fc0ade93b12bba56e8adb15b0275e2198adc15bb2b80571c9308307⟩,
⟨3075,0x1baa12583e41ee0d706082600c2029,44,0x4ae0b9823a871715562fe84eb88cd161a0ad0a05926f2b4e13603348c841916323060193ab15cc4ea894d03030a842e485ca04dc28004fc0ade95ba2b6c56c09d793b10e442198adc15bb2b80571c9308307⟩,
⟨3075,0xdd5092c1f20f706b83040c2029,52,0x6210f4141108405641310492900f078a3d28187000c2a021a74642105a0c94503882e853918061c8843315b82b76572c5db15c0183256f89f815c70e924eac9d893aa275e491c930929a2b7a56e8adb15b0060e41a44c883030a842e485ca04dc⟩,
⟨5608,0xd3767472ec24b11884402000f907883a01ca0da06c030413209003901a40cc0610180080010005,16,0x201e00c449f842d2b1226fc9438bb620d226446039282253454041e18c43⟩,
⟨5613,0x1a9cd3686602000f907403981c80d806b82e013208703901a40cc029,8,0x1bd2275c94587292b0e2e589f493b1⟩,
⟨5608,0x1a6ece8e5d849612808804001f20f107403981b00d7060826410e06101b80c0052008,30,0x48795872bd04a1caf68284052256c4ad792e70e44052800615bb1c16306070507492b7456d8ad812820c9426449d893ab29e453a093c929a⟩,
⟨5613,0x337424b0cc03601ae0c104c821c052009,6,0x1e28cbc05640b201818542⟩,
⟨5616,0x34dc24b0e004001b40d806082a0132031,4,0x203c130c4090539⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨5608,0x34dd9d112584a022010007c83c41d00e606c035c182099043818406e029,15,0x407891484ed256257a0af815ed0a721d245ca12e727624a089d5929a⟩,
⟨5617,0xd916b1f375977125846013006102b00a4040005,6,0x2960107155613a858695aa⟩,
⟨5618,0x1a6ecbb092c1f20f7074035c18208703080a4040019,41,0xa72143e091405b871c0ace15d41e18aab2a2c14b04eb810705b80ad09d58ae6263e4ea892395ba2b6c56c083483030a842e4826e1442289e573c601886624c20c1c0060e0a276256ec7058749⟩,
⟨5608,0x69b84960f907b83c41d00d7060821c0c2029,55,0x47d03bd121014de1ab851d8245059802dc26203c300ca138c459891a2452131c27315f22be257a032512e325044eac57313aa275e4a68ad795ba2b6c56c0834899106061508ad50b9409b85108a2794722b9e300c391086624c20c1c7058e0a27621d240a5000c⟩,
⟨5608,0x34dc24b07c83dc1e20d7060821c0c2029,32,0x5b8130c34382e3127e54d04eb93eb28164d149fd8bd62bd056ec705874927564ec49d7929a2b602644181854209b8513ca3915cf180621989308307⟩,
⟨5619,0xd6384001f20f106c035c170086,5,0x140b1908322c9d593b1⟩,
⟨5608,0x12583e41ee0f106b83040c2029,13,0x15b82b7657a070595f30e924ea894d15ba2b6c56c018384dc⟩,
⟨5620,0x6b1f4de2660b004001f20f007003601ae0c105401fc0c200a,22,0x17009d809d418dc9a495a717122e283348c84191632305fd8e0b2b8056ecadc13ab27624a68ad50b94⟩,
⟨5621,0x3593a6e09403c01cc086034018406e029,9,0x6a410062e283590bfb177057003a48722⟩,
⟨5621,0xd3769b449612808c04001f20f007303601ae0c1043018406e029,22,0x26c15f005b80b984eb95bb2bea2f589a495330cd232106458c8a0e924eac9d8929a2b7456d81818542⟩,
⟨5622,0x1bd7d9169bb3a39ba12583c81e00e604c01a00c204901b80c4052005,21,0x8a003a14a02b384c713ca1c5c5fa0bb902ca0ad8ade95ba2b6c56c083483030a8451c8a48814a⟩,
⟨5623,0x37afa6ece8892c2000f907a03c01d20e606c035c18209803080dc062029,31,0x3d5040309382a022fcc9f5926f26821fe04eb95f610244eac94d15bd2b7456d883489911728003070513b12b76382cafa9472289e56c03a48bd6⟩,
⟨5623,0x24b07c83dc1d20d706082600c2029,56,0x1a261de8101126f11661ab836400650590275c26384e60d140a4417301192bee4ec498f9000253456bcad50b940e44003c0a5000c2b76382cafa88662be852d863393b217240c0c2a115ba2b6c491c93095e828e4513cae78c0309b856c018393af27541d245eb1411⟩,
⟨5623,0x12583e41ee0e906b83040c2029,35,0x275c0b2934c17722fdc5c515f72b7a0030add8e0b2bea2198afa14b618ce4ec85c903030a8456e8adb124724c257a0a39144f2b9e300c26e15b0060e4ebc9d50749⟩,
⟨5613,0x358fa6ecdd092c38019809404001e00e606c035c1820990438184070029,11,0x2ee41420bf72bda57c05c50749275656f40a5000c⟩,
⟨5616,0x12583e41ee0d7060819c0c2029,50,0x26384042be405641e186722a2c275c0b2931f2b5456ec7058a7d2bda53ec93c92822bee4eac94d072200183828afa88662be852d863393b217240c0c2a1124724c251c8a2795cf180613709d513b10e9257a05ca15ba2b6c56c018393af⟩,
⟨5622,0x1bd7d37674449610007c83c01d00e606c035c18207103080dc062029,25,0x91a100c1fe0afb071d20d226440060e0a27621d24af694fb24f24a089d5929a2bea513c3911472172856e8adb15b0⟩,
⟨1244,0x92c1f20f706b83040c2029,61,0x7e0e9e08e026386ae087057c80a883c300ca19c8a8b09d705cc57d85fa0bb92be029f4af694fb250449e4afb95bb1c14382c00615f50e442198afa15e8296c51c8a27944218ce573c60184dc2b542e505c9074927564ec498f93aa27644ebc9239261253456f4add15b62b600c1c1818542⟩,
⟨2685,0x1b4fd6469bb3a226612587803801b00cd04001ee0f0070835c1920c105c02a0120072033018005c005,32,0x2fa1d3c0d6056c0aea31209b7932c153e28ec58e8b7016d42dcc83f091917e84eac57313b1275a4ea82a110691322526cae795be2b9656e8adb15b0⟩,
⟨2685,0x369fa6e12584001f20f7074035c18209802400dc060029,61,0x5830130009c0770b1d09d841f81e409a316ae4df05b809bf266219286038a7d0d5c0a440a8815900ca54584eb931f275a491c930906913221c88a2794722b9e56f8ae595aa2b5a4a0894215012a4649e400615bb1c1630605c10e0a19084eac9d5129a27621d24add15b62b600c1c26e0c43⟩,
⟨2685,0x1b4fd37092c2000f907b83a01ae0c104c00dc060029,49,0x52402122aac27610c616143d8c49f892b2b124a1c5cb064a02ca1ca417182e614fa2b989d7906913220c0c2a10722289e51c8ae795be2b9656b4941150124f2003060c0b821c1432109d593aa25344ec43a495ba2b6c56c018384dc⟩,
⟨2685,0xda7e9b849610007c83dc1d00d7060826006e029,25,0x128727d65624495881214fa2e08705150119084a0893c874927564ec49d513af253456e8adb15b0060e41a44c884dc⟩,
⟨2685,0x6d3f4dc24b07c83dc1d00d7060826006e029,26,0x15a04d8053021c47050bf4165a2e0863012f125dc4bd053e874927620c0c2a104dc18ce56f8ae595ba2b6c56c018393b2⟩,
⟨3075,0x1ac7d3783e41d00da06c0304150060,7,0x321070592ee2b762e04adc129a⟩,
⟨3939,0x24b07c83dc1e00e806b8304130029,64,0x1f6644747e591e9217443b496207c8153e1d085fd0b7016e6573c83f123a28e424640ac95161c124e6c9d8931f275a4ec8ad515ad0e442ee494215872a46003064208121256562493d140027e656f49d7928220d22644a80927925dc2e08ae30a7d10cc300c3a492612b7456d8ad8030709b84ea89d5929a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨2685,0x12583e41ee0e806b8304130029,59,0x275c2920e3c021228eca26803228e02aac0ac806509d80f208630b0a1f0e24fc3250f63102424ac00615012b121a74642128224f249e897715bb28002e08ae013f31772571853e8ae627624ebc94d15bd20d22644ad515ad0e44219860184dc2b7456d8ad813aa27561d249308307⟩,
⟨2685,0x92c1f20f7074035c182029,34,0x1640e7c0530249446692f129fe53d8ad38c84191232186460e0a165a2e0881d0a7d10cc56b4601874927564ec480013aa24c24a68add15b62b600c1c4c884dc⟩,
⟨3939,0x33a20f907903a41c00c105b018005200a,14,0x174080310cc4d287050b27165a2e045c107492b7456d8ad80c43⟩,
⟨5398,0x92c1f20f706b830410c029,48,0x28800918a3803c20d080a5454f8f810a200ad05b810ec09d443d046695aa05f620489a495672a66569caf9890b191632186450c8c0e924eac9d693aa253456e8adb15b013222f58a09903a1ec629f426e03030a840c1c93093b1⟩,
⟨5608,0xd3683e41e40e9070832018208701b80c005200a,12,0x28e4573c171940e13ae3824add15b617ac56ec7058749⟩,
⟨5608,0x69b449610007c83d01d20e607083601ae0c104380dc060029,32,0x9bc019408c8291125651c8a9a150127d6573c9379341269657a09d593b1253456e8adb106913220c0c2a10bd620740030ad515ad2b7056ec7058749⟩,
⟨5613,0x10007c83d01d20e607083601ae0c906082c0136040,9,0x92b2a6854049f5926f26824eac9d8929a⟩,
⟨1244,0x4960f907b835c182029,33,0x92b2a6854049f5940b27f63824af688122bd02198adc15bb1c1654587b19411282629f426e0303132241a42a1074927564ec49d51261275e4a68ad80307⟩,
⟨775,0xf907b835c182029,16,0x19082f5897715de178c4f8826e15ba2b6c56c0183929a27564ea89239261⟩,
⟨1244,0x69bb3a22660f004001c20de06c0300062029,15,0x4dbc7cc0c4816e02da8463056c0e361f644a815ad0e9215085c912dd⟩,
⟨2685,0x33a22660f007202000f907903a01cc0e106f036018c0c005c01a4062029,18,0x98892f724384cc45e109bf24e62ed8add87300e824fc460b15b809b81c744090c43⟩,
⟨3939,0x69bf3fa1c807403981c20d806483181800b603480c0052024,25,0x86709981c8c391051104f40b20a390ea62b9e4cc4ae38bc22b8026fc3618bb62b76412839d13f1182c56e05078c43⟩,
⟨5137,0x67442000f907b83a01c20d706482e00d2029,31,0x3e4032c8b701b881a1caec09502b5a3d8c5c912dd2b5e49ec0a5000c190856e8adb15b014fa4a1094193ab060e491c93093af27544eb498f93b1⟩,
⟨5398,0x34da0f007303200d2029,8,0x17841cec5dc15bb13ae1cb8add15b6⟩,
⟨2685,0x33a210007c83dc1d00e106b82e00d2029,51,0x44249fe92fc212a54d89f4958d2b145620ac38da0204e372832c93851f3454585b80b6a0d0e57604a8074105f6504453e874927364c7c9d693b2275e491c9309069060615085c912dd060e49e49419284190856e8adb15b024f64ec49d513ab⟩,
⟨5137,0x34dd9d1cdd08c433010007d83e41ee0f1074035c1980c8048021c060029,25,0x110927fa4bf084a953627d25634ac515882b0e36808138dca0cb21a1caec095027364ec49d513b2275e41a496e8307⟩,
⟨5137,0xce888c433010007d83e41ee0f1074035c19c0cc064024010e06802800e8060029,28,0xe4609f845489ac03502ee015b086714e028f0add89d805d256e0a0893af06061508ad7814a0018421083492dd116249841838749⟩,
⟨5137,0x19d108003e41ee0f107403841ae0d106402e0120029,41,0x14912b9e0a64ae381a81770570015b0a70147856ec4ec15b809b850442b6135f270a4dc462493ad275e491c93083030a844b741839279250849ec9d8800c19084eac9d515ba2b6c56c053e8a9f⟩,
⟨5608,0xce889983c010007803841bc0d80600240062029,7,0x5700add8bfb2b70201426e0749⟩,
⟨5613,0x69bf3a20f007303201800b603400c0052005,25,0x8a923de1da83bb074c0d60254c147816a28e4573c5fd95c71770570015b08672b76276017495b80606150896e95af⟩,
⟨5137,0xce884001f20f707403841ae0d106402e0120029,51,0xbe82b58bbf18325774a6294d813083198ae7946e28d851c814882c8197a1964343815d2bb021984a815ed05f657a0a08874918404eb49d913af248e4984181854225ba0c1cae295bd250849ec9d8800c19084eac9d515ba2b6c56c053e8a9f⟩,
⟨5616,0x67441e00e606703301900c005b02600d005602800c0052005,32,0x1358577413f15cf056c05584eb81ab14de28ecadd8aab2b8005880ae88a310cc2540af683032b7456d8ad8014a182215d42b60c4826de491c2a112dd⟩,
⟨5137,0x67442000f907b83a01c20d70688320170029,38,0xae015bb17f656e03ee04dc2be015b07a10c4821084dbc7cb0f9b1f303e68a088a9f0e922b989d693af248e49842a1106925ba0c1c93c9284001832109d593aa2b7456d8ad80a7d⟩,
⟨5616,0xce889983c010007803841bc0d806000e8062029,7,0x5700add8bfb2b701f7026e0749⟩,
⟨5618,0x33a21e008003e41ee0f0070835c19006801d00a4040005,10,0xaec09502bda57c09d693aa275e491c9308307⟩,
⟨5620,0x19d107c83dc1ae06801800a4040019,7,0x57604a802dd0606150896e8307⟩,
⟨5618,0x67442000f907b83a01c20d706402e0122029,44,0x225248707d9929428004fc426e08122be857c81cc08b1210042044658fcb1eaa3d2c222074927364ebc92392612a0249e40060c842b7456d8ad80a7d16ae41a43438b7028222e4896e8307275a4a109d513ab⟩,
⟨5618,0x67442000f907b83a01c20d706402e0062029,29,0x109c26d44ff4aaf121c2b104a50943940027e257a026e081227364ebc923926126f82d5ca08928427564ea883493ad17244b7418395f2⟩,
⟨5621,0x69bf3fa19a07303841b40c806002d814206801800a4030005,25,0x11ef0eec404035804cc12a60a3c06394722b9e571c5dc15c010ce56ec17495b820d20ac81cc02fb0e920c0c2a112dd⟩,
⟨5137,0x33a210007c83dc1d00e106b8320170029,26,0xaec09502bea57d0af9068716e050449d69261275e2e4896e83072b5e4a10a809279001832109d593aa2b7456d8ad80a7d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨5618,0x1a6ece8878033010007c83dc1c20d7064821c060029,13,0xf900cb22dc06e206872bb02540ad693ad27542e4896e8307⟩,
⟨5620,0x6a773fa1fa07f03841b40d1064830016c06803380c0052024,26,0x454897b10ce15b03da068c1478311c8420a7017844ca8999132c26622a7c923854220d24b7463394722b9e571cae015bb⟩,
⟨2685,0x33a210007c83dc1d00e106b82e0060029,45,0x4cc0e46219c142829105903a98afa14722b9e5634ae395871770570094395bb20940b749f895b82be44c7c9d91261275e0c0c2a112dd060e56bc941928424f64ec40a5000c19084eac9d515ba2b6c56c053e9411⟩,
⟨5620,0x67444cc1f00f0072033410007403941c20de06d03601a00c90630300062029,12,0x243857a09888f5525ee2dc08348b9210241fe096e8a0f⟩,
⟨5620,0x33a22660f8078039019a08003a01ca0e106f03681b00c90630300062029,4,0x2bd03e4099895f4⟩,
⟨2685,0x19d108003e41ee0e8070835c170029,19,0x57d09f884dc14fa49cca08950125084a0c93c93ab27624c7c9d693aa275e491c9308307⟩,
⟨5137,0xce889983c010007083781b00d10648300062029,3,0x57a07c81331⟩,
⟨5620,0x19d10f0072033410007c83dc1d00e106b8324062029,62,0x43059100300f0cad500ed08041f7455b856c0aea311c960109c2bd03d540a5000c2b285578ac68c8b2af855ecac015f40e924e6c9d593b20a844a6453e87f8141e573cae395c02b762dc09be0b5720d22e4896e82c81d4c269c51e130225ee504498f93f1275e56e026e0307248e49849d513ad⟩,
⟨5620,0xce8878039010007c83dc1d00e106b8324062029,19,0x57a067c8e3619105404a7f15f41d4c4c7c40913f109b84ebca088307248e49849d513ad⟩,
⟨5137,0x67443c010007c83dc1d00e106b8324062029,33,0x13fd2138487090315e81eaa55fcaaf15012a8254f8aa115f416ae4df05b8141127e213709cd93ab275a4ea89d7924724c241a45c908120ff0283c96e8307⟩,
⟨5608,0x7c039010007883a01ca0e106c032418c0b0,4,0x26224bdc90e1331⟩,
⟨5620,0x33a20f00600240062029,9,0x71b12a056e0add95c017f620143a492dd⟩,
⟨5621,0x19d10f084001f20f207303841b00c90630300062029,14,0x7388cf92be857a09a4157e2a7e4fa4645956a2ad2559cab60812⟩,
⟨5137,0x19d108003e41ee0e106b8324062029,13,0x134127e2504426e15f527624c7c9d693aa275e491c9308307⟩,
⟨5616,0x19d10f004001e00e106f03601900c005b0190062029,23,0x594006074c191851c84a995a72b9e1c6440495c717845700add87890ed42e904ec15b82be013703a49247⟩,
⟨5621,0x34df9d107803201800b603200c4052005,15,0x5943a6147212a6573c389070f0e32571c5e115c02b762e904ec15b8⟩,
⟨5621,0x67442000f907483981ca0e106f03601900c005b01d8062029,28,0xd641a98a3d8bb90acc158cae78bf70fb21fd040508a310cc2540afa800c191655b0af813fb176c1d242a112dd2b7a56e8adb15b0⟩,
⟨5622,0xce889982000f207303901c20de06c0300062029,4,0x2ace13709f493f1⟩,
⟨5623,0xd3767441e00e606401c008203701880a4048008,12,0x51251c85dc95cf17ee1fd0a8b07492b7a56e8adb15b0⟩,
⟨1244,0x1a6ece884001fc0e807303941c20de06d03601900c005b0260062029,38,0x9b791f4189046cc9b50d59243a4870afb8f9b188e0528abf158d29e423182b602b4001855a8ab3956c0e361fdc3ec84c20fe21370405086612a056b43a492470606150896e8812⟩,
⟨5624,0x35939d112582e816c098034019c09204601700b0052005,15,0x4ac55b84c70ace22d03a6086502ca150883494722922573cae395c0⟩,
⟨5625,0x6f5c4cc24b08003f81e20e807283841900bc05802900ec0680338118052004,16,0x24304e145ef90950d564414ac8957f0442322c6450000001841a41818542⟩,
⟨5626,0x35939d106002e816c098034019c09204601880b8052005,12,0x11521c383b515f825ba219c0b294722b9e571cae015af⟩,
⟨5626,0x1ac9ce8830016c098034019c09204601880b8052005,12,0x12a61dd83fb91ef2bf4059496e95af28e4573cae395c0⟩,
⟨1244,0xce884001f20f7070835c062029,41,0x15672be03218afc800c2bf41e0817714722b9e571cae015bb174827603a095b809b840dc8909299114829f4afa8bb62bec504440913ab276230809d693aa27644ebc92392610606150896e8307⟩,
⟨658,0x1a6fce884001f20f7070835c190029,25,0x141014fa57b4452000005240888a3915cf2b8e2ee0ae002b62b7627603a095b92b7049849d783030a844b7418384dc⟩,
⟨5137,0x69b42500e606401a007003701800a404800a,6,0x5dc15bb0d64275c34502e3⟩,
⟨5616,0x69b41fc0f907483981900c005b01d808203801b80c0052024,24,0x10461e7435309840d6421d4a0715dd28fe51dc63315cf28dc51b0a39141117ac0c0c2a112dd2b8a56f4add15b6⟩,
⟨5621,0xdeb69bb3a210007f03c81d00e607083781b00c806002e816c0a004881d8060029,41,0x157e2ad448705b813fd1f343e144c2079d18be208c3cb06a628fe51dca37146c05c61cc44eb95bb0d64570043a95dd27e0571c63315cf060615085c912dd2b8a56f4add15b62b60254043308a3⟩,
⟨5616,0x19d108003e41ee0e106b8320052024,51,0x57743cd028427fa0b2090e0c9b2afc4fa4645956a2ace55b05b80f9a1f0a5458a0894722bea1964331103714fa57c09d593b118404eb49d513b2275e41a45c915ba2b6c56c017d87490606150896e88661146498434395d812a00a4826e0307⟩,
⟨658,0xce884001f20f7070835c190029,40,0x52a51bc5eb02c8119a51e893c8e832b4e1a98110103719163224646075900000024006069a02941a7caf806872bb0228c433095005240bec3a493b118404ea893083030a844b7418384dc⟩,
⟨5616,0x1a6ece884001f20f707483841ae029,9,0x15f22ad4322ca7d934826924ec426e0292⟩,
⟨5616,0xd3767442000f907b83841ae029,24,0x1ce233e4a9f8c8b2ad255b05b80f900cb240dc53e95f00d0e57604a815ad263e4eb49d50b9225ba0c1c26e0292⟩,
⟨5618,0xcdd092c25010007403841bc0d8064831813006701c00c0052005,16,0x2ad455005b80e711f2005641cc15aa17240b2015a02b2050805281818542⟩,
⟨3939,0x34df9fd08003a01cc0e106f03601920c606002d80fe07601c00c0052005,30,0x41185f10d4c1a1c43a894f16e055a8aa013311ec62f08345068c0d642194af9014a17244b748250bb828e451eca4195cf2b8e5700add95b8⟩,
⟨525,0xcdd84d82500c005b01fc0ec06701c00c0052007,9,0x284041a1a7c24786a610ea21944a78221⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨525,0x67442000f907b83841ae029,52,0x18da3ac05b80ea62bd04cc428804ea2b540834ab3953d29c255fcad38c8619143230000000c1ec651eca390c672b9e2290ae38a7d177057009a095bb20944fc4adc15f0052413703a48c20263e4eb49d513b224c24ebc181854217244b7418395af⟩,
⟨658,0x1a6ece884a01fc0fc07903c01cc0c005b00c0052024,10,0x3460bf52bba1e6843309502b7a56e8adb15b0⟩,
⟨1244,0x67442520fe07e030016c030,18,0x3cb086612a056e0add95c02b8e51fc62f8c662b9e51b8a3915c52b7a56e8adb15b0⟩,
⟨658,0x37559d107e03e41ee0f006b8200060029,33,0x14f9191239f000602c80d48052834382910d640a48aed08a310cc2540adc15bb2b801cf460c95dd2b8e4ec480013aa275e56e8adb15b009b80c1c93093b2⟩,
⟨2685,0xdd5e9bb3a20fe07e030016c030,3,0x1e684330950⟩,
⟨658,0x67441f20f7070835c060029,54,0x27308b410ca21a03b1068c22361a78886130220941dd05ed8a3c153e27603e587bb0ad61f143d98bbf0e7c2f085dc15c02b7614409f88c162b7029f4a6e94c918c0319cae7829209b830809d513b2275e491c930854225ba0c1c635141328544f989f1820d⟩,
⟨3760,0x6b273a217e078039818008003f81d8062029,7,0x15ac5df871617842ee02a112dd⟩,
⟨3939,0x1babce883f81f80f0073030016c08003b0158062029,27,0x2aac0a4814a0ace158c0060bfb11c21f643f8880a11462540adc15bb1d6053746300c672b9e1d242a1106925ba56e8adb15b0⟩,
⟨525,0x33a20f907b83841ae029,19,0x56e0add89502b801fd4ae38f6305244f8c9f30c6a041a1d245730c20276449849d78307⟩,
⟨658,0x1a6c06002a0074031,2,0x3ed0954⟩,
⟨3939,0x1baace803981c20d706002d8062029,43,0x1c384a8874a10d204540b287310892275c2758b3f167603b45fc0aab2bba0f0c20e880a2b4856e0add95c02b8e4eac57313b120d22e4858712b200183230ad395a82b522048add15b60524233896e8749⟩,
⟨5616,0xdd5e7401f20f207883981c20de06c03001600a004881fc082037,18,0x63013fd0c2048709fd86642afc4fa4813156a2ace2dc07cd13e317244b74a4195cf⟩,
⟨5618,0xce8092c1f20e106b8324160010,12,0x194e33b87c80cf927564ec464615a707920f0cad415a9⟩,
⟨5621,0x3757a9cd36e7401f20f207303841bc0d8064030016c0b005002440fe07002080b8058029,20,0x17722fd00b295f00e9456904eb95b8119c4b740060c8c2b4e56a0ad495bd2b7456d8a3915cf⟩,
⟨5616,0x3e41ee0e106b8104062029,55,0x55f8ab5121c16e03e689fe8c6008c00bc4af813e301da2fec5f113ef156e3068ae015bb2bea57c817a83c307921c3838884050e321c8c9d893ad27540c0c2a10b92161c05280060c8c2b4e56a0ad488120524233896e874918ce3d8c1068307275e49849d90c43⟩,
⟨5622,0xdebea741f20f707883841ae0ba058028013609104381800aa024,27,0x6ac51e001826d40d6890e0d07059055f8a790c9b2ad455b05b8140c1f344f8c9d593ad27544fbcae015bb275e4ec4076800c⟩,
⟨1810,0xd4e83e41ee0e106b8244062029,46,0x8e287630eee219c0b289d80e241c3c4050bf42bec571855b8bb82b8056ec9d8906917242c380a5000c1918569cad415a92b7456d8149074928e4573c7b193af24c222a4af808ce25643da8af904441024083496e8307⟩,
⟨1810,0x3e41ee0e106b8244062029,62,0xd40a3b00304da81ad00e924384fec68384eb2afc4fa4a7910262ad4559cab60b701f344f8c5fb8bb91770059443482b612a220284eb95b80e2457c87b5044427624eb49d503030a842e480a5000c1918569cad415a9102456f4add15b60524233896e874928e4573c7b1820d060e4ebc93095f0⟩,
⟨1810,0x1f20f7070835c062029,59,0x14904ec017809d6391c81b953f252855f490e136a26be4f8c51e0be21784030cae00b9c28002ed855315bb05f00bd49f88c162b700ff820007180786201438915f0289e573c7b188120e924eac57313b1275449849d783030a842c3846712dd060e003064615a72b5056a41068c43⟩,
⟨3939,0x1ac9ce803981c20c005b00c0052011,39,0x47143b1877700fc1ac000f01520e82219c4e7104a205622a427589510e4614444348284018251c8ae795c7156e2ee0ae00b0e119c4ac80a5000c1918569cad415a905640c0c2a112dd⟩,
⟨5616,0x1a6e094030016c06701800a4022005,10,0x4a8872310d20a10060814a05640c0c2a112dd⟩,
⟨5622,0x1bd707c83dc1c20d70480124080029,43,0x10051d859016d449e481313e317ac0b9817195ba205640dc43495b6123025444aa074927624eb49d50b920294003064615a705640c0c2a112dd2b7056ec7b183c32b5056a4389020d060e4ebc9309472⟩,
⟨3794,0x1bd707c83dc1c20d70580240092029,69,0xed20f2642e885502f50f4001f81ad01f3003c51a05fe8b99172c30305510b98181a30445100a7218d416482c200ba0c125768394803e059805a81fc00c70e4657d857313b12764491c58708ce2564003c0a502b20606150896e94422906572c5dc95f028e456e0add8f6307861c480060c8c2b4e56a0ad4820d060e498479e13af⟩,
⟨5625,0x369fa9cce8050025011007f03e41c20d806b83201800b60480120060029,26,0x2c8127917ac4f9801f102b206e0fe0167079a0e4440184aa086a13ae27680060c8c2b4e0ac81e195a82b520c0c2a112dd⟩,
⟨5626,0x19d008003e41d00e106c035c13201c,7,0x41682c8102b206e4eac9d895a9⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨5627,0xa004a023011007c83dc1c20d70648240082029,59,0x4ad894c959427d228ec3d012842ad0559c03f95be093e2d5c11880432b740de8adb00f3200c57e863505920b0857685eb003e07f0031c39193ab27624eb49d513b220d22e4815903030a844b74ae58bb92be056e0add8f6307861c480060c8c2b4e56a0ad4820d060e498479e13af⟩,
⟨3794,0xdeb83e41ee0e106b82c0120029,57,0xc4718a049e4ac78bd62b7c4cc86580cbe052256e86cc8cfc205640dc43495b6123025444aa15fb2bf23b48ae58bb92be0520ca39144f28841d249d593b127544ec892390692564003064615a71e780ac8181854225ba56e0add8f63078656a0ad48712041a0c1c9d79261⟩,
⟨5625,0xdd56c87539a6d07c83941c20cd05c021c0d2029,9,0xe3c13ae4f8c39907472b9656f8add15b6⟩,
⟨5628,0x6d3b643a9cd36e68841210007c83941c20de06c03341400990300154052011,12,0x14c16400d4956c13ae2da871e000c1918569cad41037⟩,
⟨5625,0xdeb03e41ee0e106b8240080029,68,0x3f210d84f606a90f902efc5fa8c5f27c64f98afe15f9147600c8a43147028da51b035900c12b962aacaee95be2b7440ac81b88692b6c24604a889540e922b9861013ad2754491c5c90b0e001e05280060c8c2b4e0ac8181854225ba56e0add8f63078656a0ad48712041a0c1c9308c6627643cf4ae393f02b9e3cf09d793b1⟩,
⟨5628,0xce804001fa0f907b83c41d00e106b830013204101f00e0060011,20,0x28ae51f805e85f10b3a2dccafd102620564ec49d693aa1724003064615a72b5056a41fc12dd⟩,
⟨3794,0x3e41ee0e106b82c0120029,71,0x48004730a3b08c257540190ac628dc51c0a36813e0508572c5558c192bba56f8add00e92b6c13ac80315fc27f6317c5f688fa130025ec63515da07f01c8cafc8bb627e0571c63315cf1da42b989d88c20263e4eb49d513b22b562c38467014a00183230ad38f3d1e780ac8181854225ba56e0add8f63078656a0ad48712041a0c1c9d79261⟩,
⟨4608,0x1baa07c83dc1c20d704c0240082029,74,0x51380d018be23981ad0a3b1300118400b15d50064515c6330ac6133c010c088146e28e051b4a39013e05040a1c14215cb176c2aac60c95dd2b7c4fc0ae393ab15cc4ec4610131f275a4ea89d915ab161c23380a50f3d1e780ac818185420e4631a8aed03f825ba56e0add8f6307864ebc930871201d213ac0060c8c2b4e56a0ad4820d2b7456d88030307⟩,
⟨4608,0x7c83dc1c20d704c0240082029,53,0x5c40e9402d0049072d0ed616104eb81100be200f8afd81ed05b25374a419472289e510863395cf240003a4275900627564ec89238b0e119c003c0a5000c1918569c15903030a845690adc15bb1ec61c489d792610e460fe01e195a82b524b74183820d⟩,
⟨5589,0x1bd7ce8092c2000f907083601ae0990480104060029,19,0x57e85eb003e050a520ca3914420294003064615a705640c0c2a1072307f00f0cad415a9⟩,
⟨4608,0x3e41ee0e106b8240082029,33,0x15fc27f6317c5f688fa130025ec9f80c662b9e57549000c6a2bb40fe039193b127544ec896e8f3d1e7856e0add8f63078656a0ad48712041a0c1c9d79261⟩,
⟨3794,0x1f20f7070835c120029,42,0x917927b2ba636646e20bd613ae0a44afb1472205640dc43495f9123025444aa12001da456e0add8f6305640f0c3a493ab27624ea893093af20d20c0c2a112b225ba0c1c64615a72b5056a41068712⟩,
⟨4608,0x34da12807303200d003701800a404800a,2,0xa088722⟩,
⟨5137,0x1bd70fd04041fc0f907303841900c005b028013206402000c0052005,26,0x4f687b20d8a2f080a915bb17482738adc095110d24800a8b109527c64f98635124720d20c0c2a112dd02942550a3914c9⟩,
⟨5137,0xdeb83e41ee0e106b8264080029,56,0xd90054869489ce20d4254485d0869212a48007cd8bd616e02d1c82d141128e44c7c9d690002764491c93083030a842e480a5000c0e242550ae90cf7088814e4a7f15692b1e34c064615a72b5056a47b50bb627dc3d089d513ab2564083483492dd060e3b489d793b1⟩,
⟨5137,0x3e41ee0e106b8264080029,67,0x393868a8f9814de0d684d600130d5251b4a3606b2052221a40d482b612a2275cadc0bbf01da5458add8bf915562cecae015dd2b7c571c63315cf282232e4ae90cf7206e14e49d58ae6276230809d513b224c24ebc181854217242c3896e814a00183230ad395a82b521c482220f6a1da40834ae295bd2b7456d84aa0307⟩,
⟨1964,0x6f581f20f7070835c080029,77,0x136f147c1eb03dd92a618d41aa45b70b70177e55a8ac68bf50e7a1ac8aa0153d1f1a21a475315f226983e4067c895113ae5314adc044928dc51b0add82842b96570060c95dd2b7c571c63315cf2762308098f93ad27544ec89d7924724c22e48959014a0e2411107b50ed22b8a56f4add15b612a80ad0181854225ba0c1c28880e909d650440060c8c2b4e56a0ad4820d⟩,
⟨5622,0xf907b83841ae0c9053024411c087,10,0x67702021f2033e49d593b1263e4000007800c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨1964,0x1f20f7070835c080029,63,0x318019593fd17b60d6890e0d082afc4fa4a79156a2ace55b05b80f8d1f344f8ca8b15f61a261df43ab011410d22544adc15bb0d9057745dc0bd604f40a1008c94720f58144415a04eb282256e8adb095427624eb49d51261275e0c0c2a10b9225ba0c1c0a5000c1918569cad415a90e243da8769020d⟩,
⟨5137,0xdebe9b41f20f7070835c1900af0148080032008,44,0x2bea56ec633876b1efc301c5dc15c70be25458142011003da0b64a419472289e4eac9d893ad27544ec893093af0606150858712dd060e003c0a507121ed43b4839187ac01d2003064615a72b5056a41068793⟩,
⟨5621,0x1baad36e6881cc0d706401680820300148080032008,16,0x50e2ed80880c1927e0571c9d593b10294003064615a72b5056f4add15b6⟩,
⟨5137,0x4620f907b83841ae0d0064029811c029,46,0x6ad157e1f0855a88da951617ac2dc0a0882d90c06573cafa82c80cc813ac80302021e8453c89d5931f275a40009d513af20d20c0c2a10b92161c4ac896e8307001e003064615a72b5056a43890f6a1da4083439187ac⟩,
⟨5622,0x67404960f906c031814c0a004c825812208e,11,0x53e41000e8519ee40dc007800c1918569cad415a9⟩,
⟨5137,0xf907b83841ae0d0064029811c029,23,0x5768288066409d657d89f18c6a16e055b0a08931f275a40009d50b9225ba0c1cad487121ed43b4810687ac⟩,
⟨5625,0xf907b83841ae0d00640260110029,35,0x3e1064d956c2a2c2dc016c86032b9e57d415a066409d640189d593ad27544ebc83483030a842e4858712b225ba0c1c64615a72b5056a43890f6a1da4083439187ac⟩,
⟨5137,0x7c83dc1c20d7068032014c029,39,0x3ebc91a940022344724a7b94f627dc46bc64e0fce1d0a3d0869810372bf216482cb85ba1a26344867b141127564ec49d51261275e41a495912dd060e3230ad395a82b523da8769020d⟩,
⟨5625,0x33a024b07c83dc1c20d70688298132091,24,0x1d823f3884a8ed720d8563ca8214fe2bec34a4698131f20004ea89d910691918569cad415a91ed43e6c9239261⟩,
⟨5137,0x3e41ee0e106b832014c029,22,0xae795f505b20ad0a8b066409d64018afc8f9a28224ebc18185422b522c3810692dd060e1c4876907ac⟩,
⟨5621,0x33a00e606b832018009802080c0052026,19,0x51c8ae7827a2bea0ad033204eb200c0c0c2a10b0e25ba05280060c8c2b4e56a0ad48723⟩,
⟨5137,0x1f20f7070835c190029,47,0x4f985a390951dce0ee472a0e4d2286471489e951329ec563ca730cb91d0a34c081b95f51a3233f836414110e924eac9d893ad20004ea89d913af248e49848348b9225ba0c1c64615a72b5056a438904441ed43b4810687ac⟩,
⟨1810,0xf907b83841ae029,44,0x2a7e3a98ab495e416e056f463515ba2bb456d8288066409d640187c20cee1b3257c87c80cf928221eb07b504441da41c4864615a72b504ac8ad4820d17244eac9d8931f275a4ea89d790690606150896e8307⟩,
⟨1964,0x358fa6e09403e41ee0d703081040700300148090040008,8,0x18ce25d4aee95da05084ec89d78307⟩,
⟨1964,0x67401f20f706b8260082029,43,0x4d42c20aa904b409d8a2482f805e61d2838707110f585690adc15bb04ae0a78332052127562b989d512610e2456e8adb1006161c233815a03030a844b741838511029403a40060c8c2b4e56a027595a9⟩,
⟨3794,0xd9183e41ee0d706482c015009c048823810e070,26,0x8a2921a227a3960abf82022a3053a0aa08ea71af239c87c8934a17f64fbc9d593b1263e40009d51261275e003c0060cf9⟩,
⟨5137,0x6b235379d007c83dc1ae0c905802440e0061014808003a019,50,0x8a2921a227a55fc9b502022a30550451d8d791ce43e44099934b17ea4fc0a2515cf0b4814b0af700ff15563b4868905ba0b2e16ac3a493ab15cc4ec498f9000275449849d795bd2b742c3896e83070a22003c0060cf91918569cad415a9⟩,
⟨5137,0x19d007c83dc1ae0c904c0184062029,46,0x24786b20b965774a3b8c662b9e5124a27849905a01610a0888691014254438c15b82b760a7833e074918404ec893093af2b8a56f4add15b6200c0ad0181854225ba0c1c28880e900183230ad395a809d656a43d60812⟩,
⟨5137,0xce803e41ee0d70648260062029,46,0x7690d120aee16e81680687194e513c6bc8f9110d233e4ae78bf71014254438c15c72b8c2e045c1141110241d249d593b12754498483483030a844b7438915ba2b6c4018183851101d2003064615a72b5013acad487ac⟩,
⟨5621,0x358e0f207303800c003801800a4048008,9,0x284173a51c85db15cf27de571c5968b82⟩,
⟨5625,0xd3767401f20f706b8324130029,58,0x8b8bf40b5835e416802021a261df43ab011419f221a448c09510e924c7c80013aa24c2003c3d606c804f42ee4ade8aab053a513cae795dd0508095c33e00e9275657d4a08814a00183230ad395a80a220ad027595a90606150838913af276256e8adb1006161c4b741838ae6⟩,
⟨5137,0x67401f20f706b8324130029,25,0x15b82bf256ec14f15f528224ec49d787122b7456d880302b40606150896e83070a2213ac0a5000c1918569cad415a9⟩,
⟨5625,0x67401cc0e006d03201800b604c0184080029,32,0x51221a439895dd12a2573c4eb95b8289e56ec0bb8257053c14b833e15ba2b6c401858702b40606150896e8511029403a40060c8c2b4e56a027595a9⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨1964,0x33a00f907b835c130029,34,0xb28b9d02de21a45db09d712a24fbcadd8aa0165a2e045c10b832bf250443d6000c1918569cad40b0e2b524eac57313b124c24ebc96e87122b7456d88030307⟩,
⟨5137,0x19d107003601900c005b02600c0029,22,0x29084c212f21cb417415cf13ae21984a815c72b762cb45c08b8217061d24181854225ba56e8adb1006⟩,
⟨5625,0x69b81f20f706b8320130029,41,0xb9a03162a90144144c28945124233022401d20528297000c0568159c2b30822116c1fc426107d92bb019e4451886612a01d2457310690606150896e95ba2b6c4018a0887ac0e240c1c93093aa⟩,
⟨3760,0x34df9d107c83c81cc0c806002d813007f03b0184082029,39,0x482ca0d0c8b18c029c000609e713c22a609fd95f805541fdc387071110243ac0177029312ea1c8c92393f10e822bc015b09d80606150896e8bb828e45244a6e95cf2b8e5700add95b8⟩,
⟨5624,0x35939d1cdd030015009804301840b0008,15,0x11d412b051f156e13a858695a70cd2323096e95aa289e573cae395c0⟩,
⟨632,0x1f20f706b8320130029,44,0x4f022fc2b3810711521330433817502ca0030afc0eb028e4513c63395cf2b8e2ee0ae002b62b762bc04ec07412b7057e4a08874915cc4ec461013aa276449849d790690606150896e830727c21c48ad787ac⟩,
⟨3760,0xce884a01800ba05b01a00ce0400148064010005,9,0x76a11521d304338115051256bc0a50953⟩,
⟨3760,0x6c8f3a39ba07403681b00c9063030016c09804381c80ce06102c00a4032008,24,0x2a7e32707390f910e7c3ac067c88120a1219c83438284020e147c3a4906928e405280ba944f2b9e571c00612dd⟩,
⟨5137,0xd9183a01b40d806483181740a004d824410e07203380dc052008,15,0x54fc64e0e721f22204839f028405121c88a3915cf2b8e05280060cf9⟩,
⟨5137,0xd91e7f73740e806d03601920c606002e816c09804381c80ce0610148084030008,11,0x12d82cc85be0998219ca0886720d0e150883492dd⟩,
⟨5625,0xd2167442500c005b02600ce0360148090030008,8,0xe981c3838882840e46133043395af⟩,
⟨5627,0xa004d81800b603f81d80c204101c00dc04c020,5,0x8230d4c183c43a8975⟩,
⟨5628,0x19d109b030016c07f03b010007a03a01c00dc062026,5,0x7870e9a1a983b30823⟩,
⟨5629,0x6b273a39ba06002600fe06102000fc0780370188080030014,14,0x18a834e096c1d342e587870a8441a4a2e15cf2b8e570026392dd⟩,
⟨5630,0x7b83d01e20e8072835c19a0c905d02c0122087,21,0x202228a3c8888e921a221855fcaa0953d1af239c87c88cf927564ec498f90002754003c006136a⟩,
⟨5628,0x34de0f907b835c1300870308160052008,58,0x1e184022bfc28f00e208250d4c57f4afe15fb10241cf814202890d641c88afc941101da2adc45a04ea09ac131c75801752756308098f93aa24c24b7418395aa27c21c48ad787ac182c50009a093f104f02ee09d78c672764513ca39147b2906573cae395c02b7656e00a5000c⟩,
⟨5629,0xce8e6e818009804800c4052018,6,0x1e1840209d4131c96e95aa⟩,
⟨5631,0x35939d1cdd03001300900308164062029,9,0x3c308042c342b385302bfa150883492dd⟩,
⟨5632,0x69bf3a39ba13303dc1e80e807283801ae0c906002a01220870308164062019,43,0x2f6c90e012d18d429003120a722afe312051e15412bfc3e445080bfd0fb82c342b385750adc143029813b1263e4ea88348c162b725718a5b15cf2b8e570000605710a8456ecadc08120ff04b745078cf9⟩,
⟨5137,0x34de0f907b835c13008703080c4052008,69,0xf5a23b2446c3b104b82b6402181a70a3c2a82133000c15fe1ce457ec3590722133c03b45fe95f9156e1f7045a141109ac131cb000cf92bfe1fe040907492756308098f93aa248e498496e83072b544f8438915af0f58283c60b15b928004d049f8827817704ebcae30c67276451c8a3d94832b9e571cae015bb2b70052800615fc⟩,
⟨5137,0x1a6f07c83dc1ae0980438184052008,20,0x12a657e439187220a220a10a089261060e1eb05dc13af28e4573cae395c02b7656e00a5000c⟩,
⟨5625,0xcdd026c1300610208084036018,3,0x12d82cc85be⟩,
⟨5628,0xce8e6e82800c005b02600fe06101b00c0052018,17,0x74c0f141dac30305f22bf225d439184cc10ce150883495af1168131c27312dd⟩,
⟨5630,0x35939d1cdd030013007f030810007e037010006002800c,14,0x2cd83150e9a12d83c385cb0a8441a4a2e15cf2b8e570026392dd⟩,
⟨5630,0x1a6f07c83dc1ae0980438184060029,72,0x1a261de872803691dc80de825c04b600c4208c24786a62bfc1330afd86871cd03e10a9e8ea71af239c87c88bbd17fa1a2834606b20e4457f09d593b118404c7c9d5126120d256bc3d615b926824fc413c0bb8275e571863393b228e451eca4195cf2b8e5700add95b802940b2002f805a00ca56a800604e605685044181854227c21c4896e8307⟩,
⟨5632,0x4481f00f703f81e20e807303941a00ba058024411e087,6,0x8ec921a235e47946898d15⟩,
⟨3794,0xd3783e41ee0d704c021c0c2029,48,0x1dc8394076916002afe55d8734153f2a8254f47538e721f222ff43ee08122bfc1398263806505680b20a08800c0e924eac9d8931f27544ec883483030a844b7418395aa27c21c483d615b926824fc49d782782b8c5700add95b8⟩,
⟨3794,0x69bc1f20f706b82600c2029,27,0x11d412b05300568147c55b84ea161a569c3348c8c1da4513cae795c72b8056ecadc07490606150896e83072b544f8438907ac⟩,
⟨5137,0xdd5e9bb3a20fe06002a0130061,6,0x4ba863a18ce573c4a80679⟩,
⟨3794,0x1f20f706b82600c2029,37,0x2240a580a2055595dd2b8e50440a5000c0568159c41107590fe213083ec870e2bb019e443309501da41d2457313b224c24ebc83483030a844b7438915ba2b6c401818387ac⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨632,0xf907b835c130029,59,0x54fc64e0e721f223e1426c06590cc41a1c15a02c82bb057d44ab07d90d1c158c34f86a60d642e7443a947b28e42ed863395cf114621984a8134a27de571c5968b8117043b4850782780f5856e8adb10060e924eac9d88c20263e4ea89d91261275e41a4181854225ba0c1c9f08712⟩,
⟨3794,0x69bb3a20f907b835c0c0029,49,0x14fb1978321082d068705901e6caec15f517c42fec3ec868e0ac61a7c35306b2173a21d4a3d9472176c319cae793ef2b8e2cb45c115ba2b6c228c43309502b601d249d593b118404ea89d91261275e150896e83070e2440dc13c0c43⟩,
⟨5630,0xd9188c01f20d806b82e00ce04101b80c0052024,11,0x49e43cd8be217f61a385e193b128e4573cae38c43⟩,
⟨5633,0x3647af411803e41ee0d7048810407c03701800a4048006,24,0x2bb856d835706c82b741aa060b8b9d2bfc4c7c80013aa24c20c1c81b8278176c4fbc9d793b128f6573cae38723⟩,
⟨5634,0x3647a6d0cc83e41ee0d705d02801220870300120060029,29,0x7bc14de1cf85fa0c6a153e2cb46900d7920903664add09d72b6c4ec480013b22b762e0c38915c62b8e3d089d513ab20d24b741838278⟩,
⟨5635,0x6c8f5e819907c83dc1ae0ba050024410e0600240104060029,18,0xb00887510d45808930800f0294003063395c727643d089d513ab20d24b741838278⟩,
⟨5635,0x6c8f4dc0f907b835c1400910300120082029,31,0x3e445fd89d71938202814908122c061d2483495bb170623389590af6161c1c489d58d301d0a33dc64615a72b5056a496e8307275440dc13c0ed2⟩,
⟨5635,0x1b23d3703e41ee0d70300104052021,40,0x212a3e70a0d0c9c24f23e0c9fd8bfb02d4580cac78f421a6033dc1e183f827564ea89d9124724c241a481b827825644b74183800c1918569cad415a91da44fbc9d793b128e4573cae38687⟩,
⟨5636,0x1b23d3703e41ee0d70488180052021,48,0x10142fd0b010e720e924c7cae3134a1b8c55086580cfc13ae05945ce8b2d2b7456d85db13ef275e4ec4a3915cf2b8e21a44a89261001856ec5c1871212a8580c81b8687275441a495912dd060e4eac64615a72b5056a47690278⟩,
⟨5635,0xd91e9b81f20f706b8180052021,34,0x16603c30e3058103590b9d165a1c88add08692b6c25444aa160324c20c0c2a112dd060e1c480a5000c1918569cad415a91da42ed89f793af276251c8ae795c7⟩,
⟨5636,0x1b23d7a69b81800ba05b01fc0c803a0148080022005,24,0xed61d402f8827c10ea1c884aa086a2b6c56e860b8b9d2be00ac820e87490606150896e814a28e4520cae795c7⟩,
⟨5633,0xd91ebd34d823007c83dc1ae09101800a4048006,9,0x160110ea25504351261060e319cae393b2⟩,
⟨5633,0xd91e9b81f20f706b8180060029,48,0x12a221a439182e82bea0ad850795ba2c0456d8b0083030a84003c0a50f4220d23a1467b83c3275440dc1e396042c062ed89f793af2762319cae393b200183230ad395a82b522bd8587071227564ac846712dd060e498413c0ed2⟩,
⟨5633,0x6c8f4dc0f907b835c0c0029,45,0xc5124f23e7062213fb17f6327040508122c023d086980cf707860f1cb021603176c319c9f795c70e924ec49d513b2275e491c9309069206e09e046712b215ec2c3896e83070e244eac0060c8c2b4e56a0ad48ed2⟩,
⟨5634,0x6c8753423007c83941b00d704c82040fe04101b80c005200a,15,0x51c8ae782e317f427649fd8bd624de41684bd8c6a27564ec481b9400⟩,
⟨5635,0x6f5f4d80c005d02d810007601f00e0060021,11,0x127824805af10461e74a41947b0a844b744350954⟩,
⟨5241,0x1a6c06002e816c07f03b019c07a03a01c00c004c021,14,0x1b3079128f20df03a806a60b5e1dac411854225ba21d44aa086a⟩,
⟨5241,0xd3708c01f20f706b81fc0c0029,50,0x24f01ef091e510ca3b947d0f3a51e43590b252b9e580caed160210ea2b9861013aa0606150829c8278170c4ac8007800c1918569cad415a9165c1f683a48954119c3b4896e83070e4421a8adb15ba170458043891261176c4fb89d793b1⟩,
⟨5241,0x69b81f20f706b82440c0029,41,0xd79205e27640a986b228e42c945bf0c6618ce51e45db13ee1e844eac9d893aa27644ebc83482782b8a2e1895912dd00183230ad395a82b523b48597086a24c22550adb15ba170458043890307⟩,
⟨5634,0x3f81e40e607001f80c003801800a4048008,8,0x5082ee4a390b7e18cc319cae28b86⟩,
⟨5636,0x34dc0c005b02040ec06702080f806e0300148080022005,9,0x5f12bae51fca3b946e28d857c03590722⟩,
⟨3794,0x34dc0f907b835c0c0029,45,0x76b0ea017c413e148328e4573c5bf0bb92c0821d4b0115da07f00ac81e194790e441f684aa086a2b6c56e85c116010294003064615a72b502338ad48ed2170c1d249d88c20276449849d783030a844b741838712⟩,
⟨5241,0x6d3f4dc0f907b835c10006602080dc060029,28,0x24f21e6ca058bf72bba56e8adb0f420b0656c032805990b7c1950aed13ab27624ea89d7906925ba0c1c9f08712206e2e287690278⟩,
⟨5633,0x369fac7133092c1fc0f907303601ae0ba05802641220870380198082037,20,0x19383e7069810950d0e506830912792906502cae78bf72bba4ec481b8cf72b243d089d59069⟩,
⟨5241,0x369fa6e07c83dc1ae080033010406e029,25,0x8ce116456c0adb15ba2c021d5838707110fee1c6c3f8881228f21d249d513b2275e491c93092dd060e2e287690278⟩,
⟨5633,0xd3769b01f20f706b8200082029,9,0x15da0524195046715b00e924b741838ed2⟩,
⟨5241,0x1a6e07c83dc1ae080033010406e029,7,0x2ee4a3c93af2b7a56e8adb1601⟩,
⟨5634,0x40a0b603b015807c0370130078030006,4,0x3de123ca219477⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨5630,0x34dc0f907b835c10004101f00dc060029,50,0xaf485622b9e51ec6bc86a613ae208c0b2879d28d851f4b0115bb2b8057f80a5000f1960160c006066f0ca016642df06540cd21a1caed13ab15cc4ec461013aa24c24ebc2a1106925ba0c1c9f087120a7240dc13c0ed20e4658043591479⟩,
⟨5636,0x6b1f4dc24b07c83801ae0b60540264122076030810407c03801b80c404c021,21,0x15cf17f051ec62206a60ad8208864e07d91a60195034393ab248e15088348b8a10241fdc67b87f1⟩,
⟨5637,0xd3704dc18008001c00b8058020,9,0x614119c51f417a147728f00c0c2a112dd⟩,
⟨5241,0xd3703e41ee0d703f810406e029,29,0x2f428fc158cafd86a62c0a581038707110e3657f8359147910ea1d2461012610606150896e83070e2409e039195ba2b6c58044ba8ed2⟩,
⟨5241,0x69b81f20f706b81fc082029,14,0x3a5070e0e22576832a15a4119c2198a3c897524c24b741838ed2⟩,
⟨1704,0xd1f04d816c076032013409203e01680a404c008,12,0x2ca2e6ca38003508f21aa0353072210d205280060c8d⟩,
⟨1704,0x1a6dd1f674049622c0e406403180f907303941c00d806302d81640a004c825812208003f81d80c205001880b8052020,51,0xa9039895dd291c0ce4ae7947a28f051ec35401a8056c275c51d95bb0aba3a882ec85cb225044942c20fb20b563b9877186c81ca8397c72595f61a261da01a707750efa1d5883483030a8440dc58708692b7456d8006081219ee32345db1400⟩,
⟨1704,0x1a6e07c83dc1ae08003f80c4052020,54,0x7d910a81f9c41a8694911d227a1d8c3c987650d5048d4a898a9f29f453d864e14fe29cc500065e0cb91a604fb8aa10cf709963d0838c08120e924eac9d88c20263e40009d51261275e41a43890539206e09e076909542564254096e95b1191a2544a3c8307⟩,
⟨5240,0x1a6e07c83dc1ca0d705d02b414c09b04c824410e040,21,0xfb221503f3891a906a29f453d8a7f0cbc1a6034a467b84cb27564c7c9d512610a7240dca00111b⟩,
⟨5242,0x358e12907302d810007f03b01840ac0370178098030006,10,0x47a07910bb25774b0114d82b9e51b0a390787⟩,
⟨5240,0x1a6e07c83dc1ae08003f80c005e029,50,0xa3c113d27dc544ca7b0e8519600f1c1e182c8059809e8a3d07630d5c1e4c3b2874927562b989d88c2027544ebc83483030a8414e481b82781da44ac896e95b12b5056a44a815ba2b6c2550391086924c2003c0a5000c191a2544a3c8307⟩,
⟨5242,0x1a6dce804a01f20f706b82bc15808704001fc0c203801800a404c020,61,0x9d72b763a882ae91250bb23ebc2dd0ee6153e3f386c38e4b193839508a21143246a5398a8515f6285453dca7b13ee2a8432e46980d1324f23a1465803c707862f5815b02c805981a2813d13ab27624c7c9d69000275449849d7906906061508389103704f04ac896e83072b5056a40a5000c⟩,
⟨5630,0x3645a6dd1f67402900f907883601ae0ba04d82640ce06102d00a402000a,26,0x54f82a603520ad864e0ae813ae34c07c68d7919ee3d081e383c327564ec4ad415a90018323455595ba2b6c2b98add95c0⟩,
⟨5630,0x34dba3ece8099849612907c83981c00d806b826410007f03080c0052020,44,0x283438ec62f89d714762a7ca8a0186016e0fa822215fe2b76503855595c02bba4fc082e95c72880523ca5a14572b9e51b8a38146d28e41d2457313b120d20c0c2a11037161c4ac80060c8d2b8a56f4add15b6⟩,
⟨1023,0xdebe8fb3a026612584a01c007003080e006002d014809c040011,19,0x304450f86c314e410b411b80b707d401f81ff80c005641d24181854200183234a210c43⟩,
⟨1704,0xd3703e41ee0d704001fc052020,39,0x57d868983c707860ffcae795dd0d641b20a3d15fe0eea1df43ab14780d504c7c80013aa275e491c96e871217143b4813c0c8d2b5056a44a815ba2b6c2550391086912a251e41839261⟩,
⟨5240,0xd3688c02000f907303601ae0b803800dc052005,19,0x275c0a995bb28e41ac8ae015cf17722fec5fc0bf427f64d0493c93ee276256f4add15b6⟩,
⟨1023,0x1bd7d1f67404cc24b07001c00c203701800a4040011,11,0x1d581ff86ae059851c818185420e4405280060c8d⟩,
⟨1704,0x69b81f20f706b81fc052020,60,0x1c76275c51d8a9f030c02dc1f5146e2b760a080608bb6281c570060c95dd27e04174ae395cf07fe0ac838c03c31e8451e063506a80e924eac9d893aa275e491c83483030a841c4881b8b8a1da409e095912dd2b5056a44a8072210d24984ade95ba2b6c25500a5000c191a2544a3c8307⟩,
⟨5242,0x1a3e133092c44810107f03e41e20da05d0280122088,8,0x1f38425464e141a1f1a41a4646958f⟩,
⟨1704,0x34dc0f907b835c0fe029,60,0x1b0e1df42dd07870aa424004758a6f1a40275c0b295bb29ba51c8ae015cf17722fec5fc0bf428f431a8a3c150a1d0a3d08698066f0cee1a1c35415bd001856e84348c8d2b6c4ac84a8895412a051e49d593b118404eb480013aa27644ebc92392610a8441a496e8307206e2e287690278⟩,
⟨5240,0xdd569b747c26612583f81f20e607003601ae09904881c006e029,19,0x4174ade947a2b7451e0adb103700183d089d592b320d233dc69803c7088856bcad88c8d⟩,
⟨5240,0x69bb47c0f907b835c122029,43,0x56e84ec8bf805c64fec5eb126f24f231a8149160112a851e0a0013ee1e844ec49d513af248e41a4181854225ba1c4881b8b8a1da409e0a390c6615a8319c57313ab060e1d249d906a8119e4acc4349261⟩,
⟨5240,0x34dda3e07c83dc1ae029,28,0x7fe10741e1867728f056a0ad495af10d24acc46795b1248e498496e871217143b4813c0c6615a8319c57313ab060e1d249d906a8⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨5241,0x69b81f20f706b824006e029,47,0x30400615dd191656e81e192792b6c56a063508b2256456a4aed13fb0ab257609f8071b17da194079e13b127544ebc2a112dd27c21c4881b8b8a1da409e0a39148318cc2b506338ae627561d249d906a80e462544a3c0307⟩,
⟨5594,0x34da23007c83dc1ae09103f00dc060029,40,0x1f243a98757909513ae5068173905a2b965038adf105d2b7a56e8adb13b1263e4ea8923926120d20c0c2a112dd0e2409e0add95c02b8e51c86330ad418ce2b989d583070e924ec8aa11592⟩,
⟨5622,0xd3668fc4960ba,3,0x233845915b0⟩,
⟨5630,0x69b81f20f706b82e806e029,36,0x13ae05946bc800c2bba4174ade87f12b745768adb15f61e844ec49d513af20d24b7438902782b765700ae3947218cc2b506338ae627561d249d906a812a251e01839479⟩,
⟨5241,0x34dc0f907b835c06e029,27,0x32f0a7d86872bb433dcaec15b01904203c95911cf23de57f8a3c874927544b749f0871204f0571c63386a827642544a3c0307⟩,
⟨5592,0x1baad3685202500c803381840b405501c00a4014005,12,0x54606a41770731056c2ba04eb95bb2b80571cadd15b6⟩,
⟨5594,0x1f20f106c035c1920ba04d8264122087,4,0x1af23d089d593b1⟩,
⟨1704,0x1a6e07c83dc1ae029,47,0x57c01e1871b2bb457600060c8c2bba4174ade8ab32b4e56e857c15a82b6c4ac858715a910d42198a3c872312a251e0a48947218cc2b50ae38c670d503b483a493ab15cc4ea89d91261275e41a4181854225ba0c1c3890278⟩,
⟨2772,0x6eaf3a026608083e41e20e004801fc0c2055,7,0x3180a8a141a18d45170a5b15cf⟩,
⟨3794,0xd37892c2000f907883a01b40d806482640aa03a0148080022005,13,0xc3016c28f09958a9f13a0283ca2115cf2b8e5700add95b8⟩,
⟨5240,0x34df9d0133092c1f20e807003681b009904801fc052005,21,0x42d13b00bc07690ad407862adcad40677119c2c38ad483030a84571c5fd95c02b7656e05c50b81⟩,
⟨5241,0xd37e90737426606403001200670308168052005,27,0x22a439188cd05dc42101e182a313d210b40d489f505e02adc83494722922573cae395c02b7656e03a082b613b00c0c2a112dd⟩,
⟨5241,0x69bf3fb9ba064030016c0900338184052005,23,0x31c45483c30b062c342ac05670b4e51e4433816513b01d04923854220d24b74a3915cf2b8e5700add95b8⟩,
⟨5630,0x3e41ee0d7048021c0b6029,55,0x1b142ba028f162031a8159040225060f0c5080b0d0ace15c82ba856e0ae6308098f90690606150881b8bfb28e45374ae78cfc28f256bca3c0c672b8e4ec85f115c027622e2860b12dd248e4ea89d5800c177056ecadc13af17021aa09f08712060e498413c0c43⟩,
⟨5633,0x26607883a01c00d806b83241800bb05c0264120087,9,0xd1d255a15e02bd13ab2762150883492dd⟩,
⟨5634,0x33a212806002e816c06701d00a4022005,12,0x1152219c39180c1050810080a515af05640c0c2a112dd⟩,
⟨5636,0x9b02d80ec06701f00dc064029,3,0x1a983590722⟩,
⟨5637,0x19d1cdd050026c12807003001740b604801fc0ec06703080a4022005,14,0x30304050ca025d44a9874c2c08159841107890ed458082a112dd⟩,
⟨5638,0x50018008002080b4052020,4,0xbe41dac3870723⟩,
⟨5639,0xce8e6e82800c005d02d812007f03080e806c029,12,0xc0c1e28388874c2c0c19404ba88a910ce4b74ad788b4⟩,
⟨5640,0x19ba0a004d81800b604801fc0ec06102080e006e026,3,0x1940afd92dd⟩,
⟨5641,0x1a9d07c83dc1d00d706482e814009b04c821c0c203e,24,0x11d629c0635132d20b4366465813ab276230809d5103717704ebc5fd8b8a18ce4ec8a6e95cf2b8e5700add8cfc⟩,
⟨3266,0xd4ee6eb2ee0f407603a01ca0d8064829013608804382000fe076037019c0c205501f00f004001b,15,0x4c451e05471984176453808f411d65170a6e95cf2b8e5700add800c⟩,
⟨3266,0x1a40ce8e5dc1f20f706b832417408702a80dc05e029,57,0x12bd20dc474c83a155f1c8e3180618127e25062e306350cc20d0e58248ec911b2370208cb0207910f0e1e4c9cd93ab18404ea8930854220d24b7418393e1206e50009f88bb8275e2fec5f113b117142e043890c1618ce4ec8a3d95cf2b8e5700add95b80d5033f013c0c43⟩,
⟨5642,0x1b2307c83dc1d00e5070035c19209b04c821c102061,29,0x106e257a3f387ec13fd1cea557c7238c6019c030c093f1283171831a89cd93ab276240009d5103728002fec5c50c672b8e4ec867e0c43⟩,
⟨5643,0x353a0f1070034419208003f81840aa020,10,0x53c8a700c4e4cb454f94b62b9e571cae015bb⟩,
⟨5644,0x1a6fcbb83e41ee0e006b8324132087040015405a020,37,0x85062a16447e7076d1cea3180a7d941a1bcc2740b0593ab20004ea8ad513e1206e2fec5f113b117142e0460b0c6727645170ae795c72b8056ecadc0a0f19f803b40060c43⟩,
⟨3266,0x1f20f706b824010e029,66,0x2dc0d870aa42400a851609197c1a1cb06160a0e9a1de866108a92c101ac83911607119a56a01e196052c022adcaff0cfc28f256bca3c000c275630809d690002754491c930854220d24b7418393e1206e4fc45dc13af17f62f889d88b8a17021c4813c0c1618ce4ec8a39147b2906573cae395c02b7656e03540c43⟩,
⟨3266,0xf907b835c120029,59,0x90451f054707161544318023d08722c5820115a9212a318015908cd2b50506863515910784569c64206691914323066113ab2754491c93090690606150896e83072b544f8481b95ba2b6e2fec5f113b117142e043890278182c319c9d91442296c573cae395c02b7656e03540c43⟩,
⟨5241,0x69bf37426612583e41d00da06c026412c09104301fc0c2029,26,0x4f382f013b03abc6300b0d1cf85068a7b15a7076e32106430c8c0606150881b95ba2b6e571c5fd95c02b7656e05c50444⟩,
⟨5630,0xcdd65dc4960bb,5,0x10970af015e82a11069⟩,
⟨5637,0x34df9ba133092c1fc0f906c035c174099048821c0c2049,28,0x1f06327069803b01f3806e884a8c6028344168ac90f42275641a45fd8be227622e2860b15cf2b8e5700add95b80888003067b8c43⟩,
⟨5637,0x34df9ba133092c1fc0f906c035c190099048821c0c2029,11,0xbc04f48b09210815e02bd160513b041a41818542⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨775,0x7c83dc1ae029,58,0x9b78c631a2a443863001fd1faa506889e8e752a7c54f44e8151829f647bc7390f911af257685079605001e33dc00614791984319c5f10bfb2b8e5700a000b8a2b764fc45c08c162b701aa081b827827c21c4883492dd060e491c9d7926127641d249d593b1263e40009d50c43⟩,
⟨3266,0x1ee0e006b83241800bb04c824410e029,57,0x13f825804b2c6300c6712e825d463503aa2b28566473e153e2a7a53ec7390d79268c520c5fe0b8a2b9e57105c10ad32b7a56e8ae595b60e4630ecad8095121044210840880f25644acc3a493ab15cc4ec498f93ad20004ea8adc15bb2b8030f8183844420d24b7467c8c43⟩,
⟨5241,0x11883681b00ba04c8258122088,4,0x1e9239f0a8094fb⟩,
⟨5637,0x1babd3607e81fe0f706b83441920c005d02a0122061,19,0x25d02f3029210d415b06300c461f263e48923926227561508a4195cf0ca8255096e95b0⟩,
⟨5637,0x7c03dc1ae0c906002e8150099048821c0fc061,25,0x13101d4037949f716052760319cadb15ba2b7a30fc5f58c0017144c7caa115921af251e467c900027564ec49d50c43⟩,
⟨5639,0x1f00f00700324180060,8,0x2b6c2550add0971166030f896e8c43⟩,
⟨3266,0xf7070035c1920c004c824410e029,30,0x30989750ca81c8c46709542b6056d8a4195ba2b9e56f461f8beb180058145c516071af251e4661074927564ec480013aa060e4b7467c8c43⟩,
⟨5637,0x6f5c1f00f006002600c2029,19,0x13acad482d9171620285f187450e920c2460c15ba2b6c401833c95b82b76570061f0c43⟩,
⟨5640,0x3645ac7ce8092c2300da04c0184052005,7,0x14b055a84eb02ee2c38ad48749⟩,
⟨3266,0x7b83801ae0c9060024410e029,49,0x12ab21023e1490d93fd18c04fd04ba0c6a276018e8a0889502c1055fcaca15412a7c39c87c893462c0a513cae586792b9e30f05c10ad32b7a56e8adb1006198433e43a493ab15cc4c7c9d515b82b76570061f030720d24b740060c43⟩,
⟨5637,0x7c03801900c004c0158052005,23,0x4a04a804d002e61cc8a39144f2b96573c61e0b8215a656f4add09d72b6c40183a495b82b76570061f0c43⟩,
⟨5641,0x358f9d107c03801900c00308158052005,36,0xd842e98151818c03522ba055580470ace208845b02b60e461f644eb8bd212a00624ad80749061256e0add95c00a8441a496e95bd2b9630f061f14722922573c5698c43⟩,
⟨5642,0xda76c8b643a6d0a403200c205a02a8140052005,10,0x15381a90e640ad857409d7061256e0add95c0⟩,
⟨5641,0x1ac707b83801ae0c0048821c0c2029,51,0x491c9310c5918ce25d04ba86130ca81c8c4aa160a26de3e647cb8a9f1cd23e0ca7814f829f253d865e0aab078e4ac84670b0e2c125244a4195cb2b9e2fac61e0ad32b7a1d249d593aa187c111083492dd19ee2e28b028cc200180c1c5730c43⟩,
⟨5644,0xdebe9b049622407b835c1900a0048822010e0610248104060029,34,0x9238f9d24c432706300c671f1a25d04ba827f179c184c142948328e41d249d590690294003015b03092b7056ecae00c3e060e1c8c32a08b2119c4ac8ad80c43⟩,
⟨5637,0x7b83801ae0c0048821c0c2029,54,0x450a9f291e004c64e147028da3e340d480ed02b6300055609f8179c30fc61e95cf2c1853e065e08b205240f1c95908ce161c0ad84aa15b013b256d8add160917141d249d593aa061256e0add95c0187c111083492dd029433dcb028cc200180c1c5730c43⟩,
⟨3266,0x3dc1c00d7060024410e029,26,0x149015b119c1cc84aa15b028e4572c4ec95b62b9e3028add0c3d165c2cc05c31605198400303a493b1187c0c1c96e8c43⟩,
⟨3266,0x1ee0e006b8300122029,56,0x268c486c4eb93fd05ce3e749f70866248e4ec09310c6018ce3e0c4ba097517d618105c5948328e4572cae78c3c15a656f4ad487f10e4656e895895a812a256d8abf95a70cd22cd86468c8e191632206450c8c19841d2457313b1061256e0add95c0187c0c1c96e8c43⟩,
⟨5637,0x69bb2ee1e00cc05001c20de06c03241800960488104070030,13,0xe7c1d5e13a80bf060418d42dc07c815aa17244b747b495ad⟩,
⟨5641,0x1f00e106f036018009604882180ac029,34,0x14a02b617a4275cb02948328e4572cae78c3c15a656f4ad487f10e4656e8ad409512b6c559ca7b15a7191a32386430c8c0e920c24adc15bb2b8030f896e8c43⟩,
⟨5644,0xd3684a01f00c802080c0052005,12,0x2b961cc861e15bd02b656e84eb95b62b76570061f0c43⟩,
⟨5645,0x68f84480f107083681740a004d8244110087,3,0x32707c68f9a⟩,
⟨5646,0x12807b835c1900c00488104060029,45,0xd1303fa1df436415d10d4a572c3a28c3c2b7a56e83d4160d2a5453e0a7b0cbc19ee22c8803160c1ed44ac846701890e924eac98f95b82b76570061f106917244b74007800c2c12330818393aa20004eb45730c43⟩,
⟨5647,0x34dc24b054016c082031,5,0x7d90ace2c382a11069⟩,
⟨5648,0x6f5f3a20f805401a00aa04902080e0062027012006c010005,15,0x1b085cf02a303181a402b188b60fb256e0add95c0187c52440d48c43⟩,
⟨5649,0xdeb83dc1ae0c80600244082029,46,0x4f8819c16765840555960f008e1cc8ae58beb187856f415b15ba13ae56d8afb07560e1c1c443fb880a2c1c1c8c3a493b1061256e0add95c0187c15085c912dd02940030b048cc2060e4ea880013ad15cc513ca390c43⟩,
⟨5649,0x6f5c1ee0d70640300122029,60,0xefa1ac06898bb903fa4980364086902a40b984050be329ec2cec65e0cf709d6021039915cb003c30f060c15bd15660ad8add0af813ae56d87b50b0e2b5225444aa09502c2251c83a493ab27624c7c18495b82b76570061f0b9225ba003c0a5000c2c12330818393aa20004eb45730c43⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨5650,0x1b4cce8092c2520f706c026412208703881a00cc05502200b0048008,10,0x2cb80260b742b2c6950ba817761110076800c⟩,
⟨5651,0xc8038419e0a00488230110087,3,0x393868a8f98⟩,
⟨5646,0x1ee0d70640300122029,63,0x1a483b9161217500a644f10a712c260d68a478013180051c0a36960d29e058380d480ed29f053e44590292155832f067b8f6a2564233858702b6200c2550ad809d92b6c5720add0bce187e30f456995cf2c221d249d583092b7056ecae00c3e20d24b740a5000c2c12330818393aa20004eb45730c43⟩,
⟨5649,0x7b835c1a00c905d0264122087,13,0x131027dc3a80a0215421bca51e49d593b1263e40009d50cf9⟩,
⟨5650,0x6b1c1f00da06483001740a8048821c0c0031,12,0x17d62cfc40508122b7056ecae00c3e20d24b74ade8c43⟩,
⟨5652,0x33a00f706b8300122029,35,0x3e1059f8d7912d45848a3915cf18782b4cade95ba2b6c13ac8031611256456a43a493ab276230f88348b9225ba0030b048307275440009d68ae61f2058386610c43⟩,
⟨5653,0x36459d107883681920ba04d824410e060,8,0x1f0a2cfcadc15bb2b8056e8adb15b0⟩,
⟨5654,0xce883dc1ae07101780a404e005,21,0x12601772219835801552b7056ecae00c3e2b9630ecade94722b9e2b4cadd15b62b602b981838c43⟩,
⟨5649,0x1ee0d706002e8122029,62,0x750153d260407f45d50a3b1a260cc80be077a0e9e585802d06c811660a5035204c717c61cfc4b516152c2458443a493ab263e56b48348b9225ba003c0060cf92c124ea880013ad1f20583866115af0e462540adc15bb2b8030f860e95cb187656f4a3915cf15a656e8adb15b02c282b981838c43⟩,
⟨5650,0x33a224b07b83c01c20d706803241760880438104052010,51,0x3a809881151178855bcaa00cec066653eca7c94f62c2c016865e068a05280e602730be30e7e25a83a493ab27624c7c9d515ad2b7056ecae00c3e029400303918c1d2b9630ecade94722b9e2b4cadd15b62b602b9818391ef239e1fe05078c43⟩,
⟨5655,0xcc03841b00d704c8244110087,2,0x7a58cbc⟩,
⟨3266,0xf706b8300122029,64,0x10cc498007a8bb90be20a100f6824805681988273161729f635e4b0900ed15562c243fc05780af4232cb08948328e4513cae78ad32b7a56e8ae587232b6c30ec4a815b02c283e4067c8a0f2c1c0528007800c2c123308834854225ba4eac57313b1275a40009d515ad061256e0add95c0187c0c1c2220c43⟩,
⟨2309,0x1b22ce883c41c20d70648304122087,9,0x1082120a58549d593b120d226445c90e49⟩,
⟨5641,0x6df36439ba12584a01e00bb04c0120052005,3,0x25a827307f8⟩,
⟨2309,0x67444620f8070835c1920c104c024410e029,31,0x32607c091b22c122414a3915cf15a656f4add15b6187656c09d58ae62b5a56e0add95c0187c003050790691c92540465094f219f23d947c80c43⟩,
⟨2309,0x4620f8070835c1920c104c024410e029,7,0x329c7c4090519f239247b28f90⟩,
⟨2309,0x7b83841ae0c904c024410e029,18,0x988115128083a806738d792ae255084828f900e924eac9d8931f27540c1c6610cf9⟩,
⟨5646,0x4600f807b83c01ae0d006482a0110087,11,0x4c408a894041d40339c9d593b1263e4ea8aa11571⟩,
⟨5649,0x1ac7ce8092c1f00e006b8260052005,9,0x144f2c10573c5c10ad327562b9861f0c43⟩,
⟨5650,0xdd5e9b33a017e08c03e01ee0f006b82a013006102d016409e03800f806c028008,18,0x63388ec24c4127c5f582d1049014c433e0c20061256e0add95c0187c13acad48c43⟩,
⟨5650,0x1bd7ce8092c1ee0f0070035c13004f0268110052005,36,0xe6c2fac5970b862c2416105e9808606a4021000c14dd28e4513c3a4814a05680c24adc15bb2b8030f828880e909d656a42a10b0e116456d8add1611060e4ac84670c43⟩,
⟨5650,0x19d012583dc1e00e006b83381980980320110052005,17,0x50f170c1f6c61e95cf2c2428f45389611119c2c383a493ab060e13acad48c43⟩,
⟨5652,0x1bc0c606082f814c09f04b0244110087,7,0x542c1000f021a243d6c007800c⟩,
⟨5656,0x67404600f706b83241300910438190088029,55,0x13c027786282b6c52c8a2e85da12ee3198291944b2892513c12d05ba2c28224444a92620cf8491c435852227c42554b0900e9056813acad48ae6263e4eb48000c42061256e0add95c0187c33080060905153e3e3c7c7160e1af24eac9d893aa19f20c1c3a48c43⟩,
⟨2238,0x1babd3767441fc07603881a00ce06102f014009e029,9,0x717117c2c783de08ec1712319ca6e95cf⟩,
⟨5657,0x33a227e09403e01980b604381c4058029,14,0x3a7856c0a84055462415de10cc491cadc15bb2b8030f80060c43⟩,
⟨5656,0x4600f706b83241300910438190088029,43,0x29e445f0c6724c458640be949b28e4573c5238be317042b4c51d8a6f2b742f0cadb0b9e0e7e56c0b0c0ae6184056e0add95c0187c00304828a9f1f1c4dbc7c7960e1af24eac9d893aa19f20c1c3a48c43⟩,
⟨2238,0x19d107b83c01c00d706703300d00640280114052005,29,0x126210cc22f81448a7828e42aacae781ab17c62e085698a3b14de56e85e195b6173c56c05730c202b7056ecae00c3e060e05280338c43⟩,
⟨5657,0x1ac7ce803e01e00e006b8260052005,12,0x2d84f884aa95cf2c222f8c60c0b8215a62b9861f0c43⟩,
⟨5658,0x69b01fc0f807001c40d004f02680a4032005,14,0x5c48b860f7629f061e94c518cc573ca37147202321c846210c43⟩,
⟨5659,0xce803e01e00e6070035c0e006802a00a4048008,17,0x28910d62eeca3913e217f8573c5870c0a187e2ab060e0c0017d62b989d88c43⟩,
⟨2238,0x23007b83981ae0c904c024410e029,47,0x2be85870c3d2bbc573c923947224c40464b0d07212c362ad00d595b6147a29c4add161909d656a445f0bd61d44019c4d39618176c4fb8573131f029400304829542153e3e3c7c7160e1af24eac9d893aa19f20c1c3a48c43⟩,
⟨2238,0x11803dc1ae0c904c024410e029,14,0x677940427f222f8b070d792a8454e83a493ab27624ea81838cf9⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨5656,0x4621c807b83a01ce0d70648304122087,39,0x3b10a0b13d61276425464b11ad1ab6563483610842a6a3c6876b8f171f2433bc75313aa29e45404a74153427f24ec064b8d120404452c67c931f001e00308001069132257789239260⟩,
⟨5660,0x11888b043a0fe06883241820b6057024411e087,23,0x3b38a0b11211276439468a11b21ab642548420f1a1dae3c5c7c914f22a5c53a0a9a106913225778923958d⟩,
⟨5661,0x27e13308c44480f807803681a00b005002601220880438198090029,31,0x51c000b01ad0568046451f00ee06b42e7839f84e60ff042102bc0e52194e327018495aa2b5a56e0add95c0187c052800614f20a8441a4aef0c43⟩,
⟨2204,0x49623107c03c01ce0e006082c413c09804881d8052005,23,0x22702978b8216120464add05110af01cfcadb04de1f023e207c508122b5a56e0add95c0187c15088348c43⟩,
⟨2204,0x1ee0f0074039c1ae0c904c024410e029,57,0x2572b740464adb0511056803b8584873f2b601a1c27307f80af04ac8b0e8e6b11385870a9f95412a7a58609b790690a84344868a95de0404491c8a58c97276049805e213ab18404c7c80003092b5456b4adc15bb2b8030f81838cc2001e00305078cf9120a53c845f0c43⟩,
⟨5656,0x24b0cd03e01e00e006d03041420980488120052005,27,0x95cadd01192b6c1fe028882b401dc2c2439f95b01ea8132c7ad8f581ece1a1c18495aa2b5a56e0add95c0187c41a44c88c43⟩,
⟨5660,0x24b07c03c017609802b0120052005,17,0x15cf15a651c8add01192b6c1cfcad804e60ff04ac8ad695b82b76570061f0c43⟩,
⟨5661,0x49621d0c803e01e00d706803041300910440120052005,6,0x7358f802c3841a49d58ae6⟩,
⟨2431,0x4a41fc0f8070035c19c0760320184082037,17,0x8eb172e29c443a8c1418802b4ca6c097f18cc573ca36147227562b986210c43⟩,
⟨5662,0x34d812806082dc13006802080dc052005,5,0x523023613acad495b0⟩,
⟨5663,0xd6384a01f00f0070035c13006402080dc052005,8,0x173c1a38b0c8be3183030f80a50c43⟩,
⟨5661,0x1ee0f0074035c1a00c904c024410e029,52,0x490148c07482b4093213ac33e05ba2b5256c0adb15ba2c3e25fc68a9614110c49884488895248e21ac4ab872327c42554b0e8bb627d254f475313b118404c7c9d6900027540c24adc15bb2b8030f81838cc20018283c67c890529e422f844e0c43⟩,
⟨5663,0x1a6c04f02600c204101b80a4014005,11,0x92029180e905681264275867c0b7456a4ad80723⟩,
⟨5664,0x9281ee0f006b8338192098048821c0a0029,36,0xf7825cc38c8be30e8a30605698a6f2b7456d8b0f961424c4224444a924710d6255c9f1095515cc4c7c9d69000061256e0add95c0187c0c1c661000c141e33e44828c43⟩,
⟨5665,0x13388c41ee0de06d034418c0c105d0280136096048822010e040,15,0x24d48548f1a20d40808b0a124a11222254923886b001e0030a809534⟩,
⟨5666,0x4620fb07c03dc1cc0c105f02e816c0b00500274118040,12,0x2b1c560895312451d8050b87eb893b126a541ca9a10a9⟩,
⟨5666,0x8c41f60f807b83981a20c105d02d814009d048823c10e040,6,0x68a12d62c443c6876b952e⟩,
⟨5667,0x12584041f60f707803a01cc0e006b83381980c905b026011007202800e8052005,30,0x38b87bc17c62b4c53795ba2b6c1cfcad81612134e3a885db154127d45614ac11245285c31a857313b1263e4ea8adc15bb2b8030f81838c43⟩,
⟨5668,0x69b849623106082e8162091,2,0x7c08f88⟩,
⟨5667,0x1ee0f0074035c1920b604c024410e029,48,0x228844f41010d1425ac24ecb118749001e54b8a8c153411383e48608856c18905884b0c1501120a26448348cf920004eb498f93ab26de3e382a116242c38283c0060ae62c403e3c54f961d117c3308adc15bb2b8030f81838c43⟩,
⟨5669,0x67441fc0f8078033810007202b0140074029,14,0x38b87bc17c62b4c53795ba2b6c1cfcad815b82b76570061f0c43⟩,
⟨5670,0x67404960fe07b83c01c00d70670330130072038816807c02f014806401c005,20,0x2c2406b039a023e2c342b985388a3d05680c24adc15bb2b8030f828895b62b7458641838c43⟩,
⟨5670,0x33a024b11883dc1e00e6070035c19c0cc06082fc1740b704c022010e0800390168074029,45,0x28a0f22319c2ea0bbb187e2e185fe0c0017d658983a805ba07181dd410111b2229047b08660900263e4000007814a18144ec49310a7105680c24adc15bb2b8030f828884db29f64ea8adb15ba2c3200301838c43⟩,
⟨2204,0xf707803a01ae0c904c024410e029,49,0x10a920d424d46a596262c4a31a8931124a1262588cb12056c0aea304462416212c3858604c890690a8458809b78f8e1f1e2a7cb0e889c27562b9898f93ad200056e0add95c0187c0c1c661000c141e33e4482950d2a0254d045f0c43⟩,
⟨5661,0x19d012588c41a00c10580244110087,2,0x7b38ca7⟩,
⟨5667,0x49623110e83e01c00d70680304160098048822010e029,27,0x513c0ba95cf0a5e2e0856995ba161256d82bc04e60af456c0735961d20d215089d58ae62b5a56e0add95c0187c0030a790c43⟩,
⟨5671,0x8a043a1f00c806301f40f107703a01ca0d006082f81760b80590244110041,14,0x7718ee91f62418072913fe26d444a48ec898f1310486890e8f87⟩,
⟨2204,0x7b83a01ae0c904c024410e029,41,0x11e51a2a589c9e296001ae64fa4689926024c449284430894112a491c43593e212aa588cabf958d2aec54fcaa015412a7a39c87c88f8711384eac9d8931f27540c1c6610cf9120a53c8a7408be⟩,
⟨5667,0x11883e01ee0f107483801bc0d8064831818209804b024410e029,28,0x2c28587c44888952b6c491c43585222b744f884aa84eb18725874ad493401f2230d87c383092b7056ecae00c3e001833e4a020c43⟩,
⟨5664,0x12503dc1ae0c904c024410e029,38,0x53a0be3183029bcadd15b62c40587c68a96140404224444a924710d6255c9f10955061256e0add95c0187c003c0060a0f19f2588c44e08be120a330818393aa20004eb498f8c43⟩,
⟨5671,0x8c41b40d006082e81600a004d8244110087,5,0x11b219303284a791501⟩,
⟨5670,0x92c4620f707803981c00d706703301820bc05d02dc1600a004c022010e07202d0140074029,12,0x2c4a589863509351262498892513ab15cc0c1ca9a0991⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨5666,0xf706b83241600ae04c024410e029,46,0x83516221a24080889e962623a046c83a4800f2a3050109ab8a9f182215b02ba8c481a7e4dbc6b014f22c422644b13961c15cc5860b11889c275454044828a0f00180c1c83488be19f2330880013ad263e4eac2a11620⟩,
⟨5650,0x7b835c1920b004c024410e029,70,0xd5961b2c2458685db15b627d40ad051e8a712b74560826d9619248a5894a170c6a1276451070282021a2658882b60c11153e31209ab936f2c42589c69f8d6027620c24adc15bb2b8030f8007814a19f253eca79153417ac50102a1106913225860a8093ab2c385880b11889c117c241466113aa20004eb498f8a0f00180c1c5730c43⟩,
⟨2204,0x3dc1ae0c904c024410e029,22,0xb1216122c385880b11889c117c24145078ae6263e4eb480013aa2b7056ecae00c3e060e33080060c43⟩,
⟨2238,0x92c4620f806403041620980488158052005,17,0x15cf28e42b4c08c95ba17a456d826f0f881f1420483a495b82b76570061f0c43⟩,
⟨3976,0x1b4ed91674449614809401c40d006102480a4032005,16,0xace1c5c11481180a50150883495ba2b6c56c015b03092b7056ecae009e5⟩,
⟨5650,0x33a224b07c03c01c00c804c0158052005,28,0x4522ba026b0f88292251c84f295cf17c62e085698c1d056c56e8ae589d72b6c2f4861d95b00e9256b418495b82b76570061f0c43⟩,
⟨5656,0x1bd7d9168fb3a024b070035c1900980340124052005,18,0xf01ca010857bca39144f27562b980a50b0e05680c24adc15bb2b80144427595a9⟩,
⟨5658,0x4960f807803801ae0c804c01a0052005,23,0x5bc08c8aac0fb630f4ae796180e924eac61f0b0e119c13acad489d92bec56d8add1619256458485730c43⟩,
⟨5650,0x24b07c03c01c00d70640260052005,14,0x60e8bfd18141cac397961a13b256e8b0c961215cc4ec46208c43⟩,
⟨5658,0x1f00f207803200d2029,11,0x30745fe8c0a0e561cbc4ec95ba0e8a310461f0c43⟩,
⟨5659,0xd90e9b01f00f003400a4032005,7,0x464a3907212b9e2fac61e8c43⟩,
⟨5664,0x69b33a024b07c03c01ae0980340124052005,25,0x15cf003c1f6c042011902de2ab0b0d95f60e924eac573014a161c4ac846702b409d656a418495b82b76570061f0c43⟩,
⟨5664,0x33a024b07c03c01ae0980340124052005,26,0xa2783520a48573c00c8aab15a656e8adb162015cc052857c0b0e27560ad018495b82b76570061f051101d213acad48c43⟩,
⟨5665,0x19d012583e01e00d70640260052005,14,0xade961b2b74275c4ec962009d656a4add95c0187c58689d88c43⟩,
⟨5666,0x67441f009b03881a00ac049014806c032005,27,0x1b085cf012b15962aac22705670e2e011c08c80e90a22052815b03092b7056ecae00c3e28e45244ae78ad32b7456d8ad80c43⟩,
⟨2238,0x24b11883dc1e00d704c024410e029,51,0x1f346838c0421cc0d6893108a4003c0a541428aab0e2e13582639622299251c8ae78be315a6307415b15ba2b96275cadb0c3b2b6058847b29612117c41a42a10ae62b5a0c24adc15bb2b8030f8661014a0018586844e0307276253c8a9a0c43⟩,
⟨5667,0xce883e01e00c802b0104052005,16,0x28e405a8ae78be315a63074add15cb13ae56d861d95b02b76570061f0c43⟩,
⟨5657,0x12503dc1e00d70640260052005,16,0x3481488add04eb2c3256a4b118955178e2b989d50c3e2c340c1c9d88c43⟩,
⟨2238,0x3dc1e00d704c024410e029,61,0xc6a16d41f2c51d835001102efc3a78bb918ce58589301262003c0a3c14a8aab0e2e135826394c928e45888ae78be315a656f460e82b62b74572c4eb95b62ad830ecad80b921eca22f8b10961220d21508b0c961a15cc4ec49d693aa2b5a0c24adc15bb2b8030f81838cc20294003044e0c43⟩,
⟨5650,0x4960f107083781b00c10500244118087,8,0x2ad453c05b80d081f344bb45c90f87⟩,
⟨5654,0x19d112583dc1ae098048821c052018,60,0x12763b4ca998a6129e253b8a768d151a0e4bc85378a9f18c00a94b0515ec15d02e08b09035a003c06a455584e609ac0e5c9d5931f275a4ea8ad68444029400307c388be132233085e907492b9630ec15b09d711380c24adc15bb2b8030f8ade94912b9e2b4cadd15b62b602b981838c43⟩,
⟨5657,0x380130080031017007002000d,5,0x143328e80d041d4034e⟩,
⟨5669,0x19d112583e00e006803081580920400148064020005,40,0x13c20aa853902ee14402e782ba81aa1556006000f1619095213d402800ef020e14a00a50542289e52440748119022a011c28894722b9e2b4cadd15b62b600ad818495b82b76570061f0c43⟩,
⟨5654,0xce8892c1ee0d704c024410e029,47,0xa245cf0866035424c400c156c06b42dc0b090f9a25da3d94598162501d25858a3915cf15a60ad8add09d72b6c2f48ad8074927562b989d693aa061256e0add95c0187c0c1c222014a001822706038f87117c26446610c43⟩,
⟨5669,0x1fc0f807b83c41c20de06d03601820af05002440c0040,14,0xa021245125e55f8ac089312a6855a8ab3956c16e03e689768f87⟩,
⟨5670,0x1a3ece8092c1f00e006b83201300680300124052005,6,0xae78c3d2c302e1861f0c43⟩,
⟨5669,0x3f81f00f707883841bc0da06c03041740a0048821c0c0040,16,0x1ab250108d912452c4a53c8498956c1f0e5604ab3957e2ad42dc07cd12ed⟩,
⟨5669,0x7c03dc1e20e106b83041740a0048821c0c0040,19,0x48609f492d32760589449d957e2a6855a8ab3956c16e03e6897693ab27624eb49d50f87⟩,
⟨5669,0x12583dc1ae098048821c0c0029,24,0xe645898afb15cb13b256d860515ba165c2e185c11625276230f8183800c113822f84c892b21ece58586610c43⟩,
⟨2238,0x92c1ee0d704c024410e029,45,0x1303520d3855603a8022a04645e70c3d13b251d4a3795cf2b745130a25144f2c2257bc5c9162501d2144415a04eb161c56a4b0b09910e922b9818495b82b76570061f0307088833080a5000c1138301c45f0c43⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨5654,0x1fc0f807303201820b704c01d80c205602080dc052005,28,0xa5e21e02758bbd2b520754b0f15b013ae05945dc897529ba51c8a2795cb18ce573c61e0ad32b7a56e80d207492b76570061f0c43⟩,
⟨2238,0x1ee0d704c024410e029,25,0x15b02b6c56a4add04eb17041484b0b126024c4491c4358e492bbc255445f089c15cc30809d50c3e060e33080060c43⟩,
⟨3009,0x9281ee0d7048821c0c0029,35,0x35e44ec8bc102ca1a385dc94722b96573c6050c3d2b742cb85c30b8227564ec461f03070294003081d14fb19783d286610cf7117c4ea84aa886b24c0491caef0c43⟩,
⟨5654,0x10004041fc0f807903c01cc0e006703040ec070030810406e005,18,0x4758bbb10ea2ff0a6e8c67181429c40eb8c3f183856f46320c0017d64f806350c43⟩,
⟨5669,0xd6304a02020f8078839819c0c806082780ec06102080dc052005,21,0x7da117617d861f95c80b9417502df0bbb0b740594ad809d92b6c29c4add07490e4631a89790c43⟩,
⟨2431,0x4940f706b824410e029,58,0x4ec8a6f02ca23ac5dc887529ba2f8063395cf18302b4cade96251af258584bf8b8a17822ed868a8c6a27d258504430d3224c049884488895248e21acaef095527562b989d88c20263e4eb480015c0187c0c1c006103a1ea053d8a7d95a029f032f07a50cc219ee22f89d50c43⟩,
⟨3009,0x99c1ee0bf,3,0x2254923886b⟩,
⟨5654,0x21d07f03e01ee0d806302fc1740b604c8258122087,5,0xd2a192c491467b9581⟩,
⟨2238,0xf706b824410e029,39,0x4ff87d90f5a1f9c41a888e93e9247843308dd91ec24c0585849a892321c02644834897f1a6e53f0a7c14fa29ee53d865d0cbc1e943d4067b9036117c4eac9d8931f20004ea81838cc2⟩,
⟨2431,0x6f5f643a40cd188b044819a07c03941b40c105f82e816e0b004d824410007f03b019c05201b,24,0x6d62fac1bf11d911e83d683c8911b0b7041a83bd11bc219847b048015ad2b7056ecae00c3e2b5e56a4a6e8c43⟩,
⟨2431,0x4960f706b82dc122029,57,0xf021e28425c8f110a9126a25fc6350bb927da319c454126024c449289d593b118404eb48000c882a663228a848c8729fe3224ad495a82b7a573c5698ae62b9630f0add15b6191c150883489911f123d9866108b3119a56b495895a7191822f8adc15bb2b8030f81838c43⟩,
⟨5118,0x12808083e01ee0e606082d810c029,31,0x1a905c50803166c1d205f586b225e04bcc5dc92450e92561464515bd2b9630f0add15b6191c1c8843315a92b50569c64615b82b76570061f0c43⟩,
⟨5669,0x9403e01e00a0043010006e029,28,0x9d424444eb82b405900b9814888030e902fac3a483092b5456b4adc15bb2b803224ad38c8c2b7a572c61e15ba2b6c323861f0c43⟩,
⟨5670,0x8c03e010c06102d00dc032008,12,0x44814bc33483092b7056ecae00c3e2b7456d86470c43⟩,
⟨5672,0x1b2207883781b00c1050024410c060,6,0x5b80f9a25da2cd8ab38c86⟩,
⟨5673,0x8c03e010c06102d00dc052019,8,0x2c4c0ad018495b82b76570061f0c43⟩,
⟨2431,0x24b07b835c122029,60,0x45227a45740bd213ae4a8416403b8203c39f027516292c505894433124712fe4ac45868f661f1226443a493ab27624eb480013aa061256a8ad695b82b7657002220cc22a66564464514f6190c56a4ad415a71918572c61e0c3e289e51c8a4895cf15a656e8adb0c8e117c2b981838c43⟩,
⟨1648,0x1ee0d704c824406e029,75,0x25bc56406a215562314630028908a81f649790c6a1772319c2ce82e721c249809310beb0b222f484eb8bc1248e2e287e70fd8090419c075782c827c42cd87cf0e7c1e943d4081d10360e9240009d503092b5456b4adc15bb2b803308a998c8a29ec3218ad495a82b4e3230ade95cb187830f8a2e147229ae573c56995ba2b6c323845f0ae6060e25544bf8c43⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<89 then (if page<44 then (if page<22 then (if page<11 then (if page<5 then (if page<2 then (if page<1 then 0x7a584001e003b007400e401c0037006c00d401a0033006400c4018002f005c00b4016002b005400a40140027004c0094012002300440084010001f003c007400e001b0034006400c0017002c005400a00130024004400815e6001e0038006800c001600280048008000e00180028004000600080008000 else 0xf601e803c807800ee01d803a807400e601c803880702bb0587c037806e00da01b0035806a00d201a0033806600ca0190031806200c2018002f805e00ba017002d805a00b2016002b805600aa0150029805200a20140027804e009a0130025804a009201200238046008a011002180420082010001f803e) else (if page<3 then 0x17402e405c0ed2016e02d805a80b4016602c805880b0015e02b805680ac015602a805480a8014e029805280a401460288af180a10140027c04f009d0138026c04d00990130025c04b00950128024c04900910120023c047008d0118022c04500890110021c04300850108020c040808000fe01f803e807c else (if page<4 then 0x1f003dc07b00f501e803cc07900f101e003bc07700ed01d803ac07500e901d0039c07300e501c8038c07100e101c0037c06f00dd01b8036c06d00d901b0035c06b00d501a8034c06900d101a0033c06700cd0198032c06500c90190031c06300c52c04031006195f00184030406000bf017c02f405e00bb else 0x26604c80988130025e04b809695e5025804ac09501290250049c09301250248048c09101212c363e20090011f023c047408e011b12d4046808c8118022e045808a8114022604480888110021e0438086810c021604280848108020e0418082810402060408080810001fe03f807e962201f803ec07d00f9))) else (if page<8 then (if page<6 then 0x2ba005b00b5962302d405a40b4016702cc57800b2816402c658780b115ed02c205800af815e2c1805740ae015b02b405640ac015702ac05540aa015302a405440a8014f029c05340a6014b029405240a40147028c05140a20143028405040a015f1027e04f809e813c027604e809c8138026e04d809a8134 else (if page<7 then 0x34606880d081a0033e06780ce819c033606680cc8198032e06580ca8194032606480c88190031e06380c6818c031606280c48188030e06180c28184030606080c081800f5005fc0be817c02f605e8b08962128f058200bc817802ee05d80ba960a02e85880b0c017302e405c40b8016f02dc5824b0e016d else 0x3c607880f081e003be07780ee81dc03b607680ec81d803ae07580ea81d403a607480e881d0039e07380e681cc039607280e481c8038e07180e281c4038607080e081c0037e06f80de81bb037406e40dc01b72bd806d80da81b4036606c80d881b0035e06b80d681ac035606a80d481a8034e06980d281a4)) else (if page<9 then 0x44608881108220043e087810e821c0436086810c8218042e085810a8214042608481088210041e0838106020b041408241040207040c081410202030404080410001ff03fc07f40fe01fb03f407e4aee01f803ee07d80fa81f403e607c80f881f003de07b80f681ec03d607a80f481e803ce07980f281e4 else (if page<10 then 0x4c4098413015df04be097812e825c04b6096812c825804ae095812a825404a609481288250049e0938126824c049609281248248048e09181228244048609081208240047e08f811e823c047608e811c8238046e08d811a8234046608c81188230045e08b8116822c045608a81148228044e08981128224 else 0x53c0a7414e029b05340a64af78298052e0a5814a829405260a44148028f051c0a34146028b05140a2414415f7050e0a18142828405060a08afa8281050009fc13f027d04f809ec13d027904ee09d813a827404e65758139027104e009bc137026d04d809ac13502692c4c09a0758026704cc09941320263)))) else (if page<16 then (if page<13 then (if page<12 then 0x5b80b6c16d15e405b20b6016b82d605aa0b5016982d205a20b4016782ce059a0b3016582ca05920b2016382c6058a0b1016182c205820b0015f82be057a0af015d82ba05720ae015b82b6056a0ad015982b205620ac0afc02af055c0ab415602ab05540aa415402a7054c0a9415202a305440a84150029f else 0x63a0c7018d831a06320c6018b8316062a0c50189831206220c40187830d06180c2c185030906100c18182830406060c08180830005fe0bf817e82fc05f60be817c82f805ee0bd817a82f405e60bc817882f005de0bb817682ec05d60ba817482e805ce0b9817282e405c60b8890002e105c00b7c16f02dd) else (if page<14 then 0x6b80d6c1ad035906b00d5c1ab035506a80d4c1a9035106a00d3c1a7034d06980d2c1a5034906900d1c1a3034506880d0c1a1161906820d0019f833e067a0cf019d833a06720ce019b8336066a0cd0199833206620cc0197832e065a0cb0195832a06520ca01938326064a0c90191832206420c8018f831e else (if page<15 then 0x7360e681cc8398072e0e581ca95d207280e4c1c9039107200e3c1c7038d07180e2c1c5038907100e1c1c3038507080e0c1c1038107000dfc1bf037d06f80dec1bd037906f00ddc1bb037506e80dcc1b9037106e00dbc1b7036d06d80dac1b5036906d00d9c1b3036506c80d8c1b1036106c00d7c1af035d else 0x7b20f601eb83d607aa0f501e983d207a20f40af383cf079c0f341e615f207960f281e483c8078e0f181e283c407860f081e083c0077e0ef81de83bc07760ee81dc83b8076e0ed81da83b407660ec81d883b0075e0eb81d683ac07560ea81d483a8074e0e981d283a407460e881d083a0073e0e781ce839c))) else (if page<19 then (if page<17 then 0x830105c20b04150828104c20904110820103c207040d0818102c20504090810101c20304050808100c20104011ec610001ff03fd07f80fec1fd03f907f00fdc1fb03f507e80fcc1f903f107e00fbc1f703ed07d80fac1f503e907d00f9c1f303e507fe0f901f183e207c20f801ef83de07ba0f701ed83da else (if page<18 then 0x12d2115c22b045508a8114c229045108a0113c227044d0898112c22504490890111c22304450888110c2210441088010fc21f043d087810ec21d0439087010dc21b0435086810cc2190431086010bc217042d085810ac21504290850109c21304250848108c21104210840107c20f041d0838106c20d0419 else 0x92e125824a8494092612482488490091e1238246848c091612282448488090e1218242848409061208240848008fe11f823e847c08f611e823c847808ee11d823a847408e611c8238847008de11b8236846c08d611a8234846808ce1198232846408c61188230846008be117822e845c08b6116822c8458)) else (if page<20 then 0x9a6134826884d0099e133826684cc0996132826484c8098e131826284c40986130826084c0097e12f825e88632bfa57f025e04bb097412e425c04b72bf212d825a84b4096612c825884b0095e12b825684ac095612a825484a8094e129825284a40946128825084a0093e127824e849c0936126824c8498 else (if page<21 then 0x2bdc58a4288050f0a1c1434286050b02fc142828485080a0e141828285040104140c28105010a00161427f84fe09fa13f027d84fa09f213e027b84f609ea13d027984f209e213c027784ee09da13b027584ea09d213a027384e609ca139027184e209c2138026f84de09ba136c26d04d909b0135826a84d4 else 0xaa0153c2a7054d0a98152c2a505490a90151c2a305450a88150c2a105410a8014fc29f053d0a7814ec29d05390a7014dc29b05350a6814cc29905310a6014bc297052d0a5814ac29505290a50149c29305250a48148c29105210a40147c28f051d0a38146c28d05190a30145c28b05150a28144c2890511))))) else (if page<33 then (if page<27 then (if page<24 then (if page<23 then 0x2bf416402c7858e0b1a16302c5858a0b1216202c385860b08160c2c105810b0015fc2bf057d0af815ec2bd05790af015dc2bb05750ae815cc2b905710ae015bc2b7056d0ad815ac2b505690ad0159c2b305650ac8158c2b105610ac0157c2af055d0ab8156c2ad05590ab0155c2ab05550aa8154c2a90551 else 0xba0173c2e705cd0b98172c2e505c90b90171c2e305c50b88170c2e105c10b8016fc2df05bd0b7816ec2dd05b90b7016dc2db05b50b6816cc2d905b10b6016bc2d705ad0b5816ac2d505a90b50169c2d305a50b48168c2d105a10b40167c2cf059d0b38166c2cd05990b30165c2cb05950b28164c2c90591) else (if page<25 then 0xc14182430406070c0c181430206030c04180430005ff0bfc17f42fe15db0bf625a02fd05f90bf017dc2fb05f50be817cc2f905f10be017bc2f705ed0bd817ac2f505e90bd0179c2f305e50bc8178c2f105e10bc0177c2ef05dd2c0c1e9caec95fb0bb8176c2ed05d90bb0175c2eb05d50ba8174c2e905d1 else (if page<26 then 0xc90191c32306450c88190c32106410c8018fc31f063d2c0618f031d863a0c7218e031b86360c6a18d031986320c62582c318062f0c5c18b4316062b0c5418a431406270c4c189431206230c441884310061f0c3c187430e061b0c34186430c06170c2c185430a06130c241844308060f0c1c1834306060b else 0xd121a2034386860d0a1a1034186820d021a0033f867e0cfa19f033d867a0cf219e033b86760cea19d033986720ce219bc337066d0cd819ac33506690cd0199c33306650cc8198c33106610cc0197c32f065d0cb8196c32d06590cb0195c32b06550ca8194c32906510ca0193c327064d0c98192c3250649))) else (if page<30 then (if page<28 then 0xd8e1b1836286c40d861b0836086c00d7e1af835e86bc0d761ae835c86b80d6e1ad835a86b40d661ac835895d10d601abc35706ad0d581aac35506a92bae1a9c35306a50d481a8c35106a10d401a7c34f069d0d381a6c34d06990d301a5c34b06950d281a4c34906910d201a3c34715e90d1a1a30345868a else (if page<29 then 0xe0e1c1838287040e061c0838087000dfe1bf837e86fc0df61be837c86f80dee1bd837a86f40de61bc837886f00dde1bb837686ec0dd61ba837486e80dce1b9837286e40dc61b8837086e00dbe1b7836e86dc0db61b6836c86d80dae1b5836a86d40da61b4836886d00d9e1b3836686cc0d961b2836486c8 else 0xe7e1cf839e873c0e761ce839c87380e6e1cd839a87340e662518af087320e621cc0397872e2bd41cb4396072b0e541ca439407270e4c1c9439207230ce01c88b0215f40e421c8038f871e0e3a1c70aff871b0e341c6438c07170e2c1c5438a15d50e2657ac38887100e1e1c38386870c0e161c283848708)) else (if page<31 then 0xee01dbc3b7076d0ed81dac3b507690ed01d9c3b307650ec81d8c3b107610ec01d7c3af075d0eb81d6c3ad07590eb01d5c3ab07550ea81d4c3a907510ea01d3c3a7074d0e981d2c3a506a8060e083438907490f5809e0aea097f198422f844e090527fc1d203a387460e8a1d103a187420e825868a8b0740 else (if page<32 then 0xf661ec83d887b00f5e1eb83d687ab0f541ea43d307a50f481e8c3d116050f401e7c3cf079d0f381e6c3cd07990f301e5c3cb07950f281e4c3c907910f201e3c3c7078d0f181e2c3c507890f101e1c3c307850f081e0c3c107810f001dfc3bf077d0ef81dec3bd07790ef01ddc3bb07750ee81dcc3b90771 else 0xfde1fb83f687ec0fd61fa83f487e80fce1f983f2960f0fc81f8c3f107e10fc01f7c3ef02920fba1f703ed87da0fb21f603eb87d60faa1f503e987d20fa229f426e07d00f9e1f383e687cc0f961f283e487c80f8e1f183e287c40f861f083e087c00f7e1ef83de87bc0f761ee83dc87b80f6e1ed83da87b4)))) else (if page<38 then (if page<35 then (if page<34 then 0x105e20b8416882c105620a84148828104e20984128824104620884108820103e207840e881c1036206840c8818102e205840a8814102620484088810101e2038406880c101620284048808100e201840288041006200840088000ffe1ff83fe87fc0ff61fe83fc87f80fee1fd83fa87f40fe61fc83f887f0 else 0x10e021bc437086d10d821ac435086910d0219c433086510c82188430886010be217842e885c10b6216842c885810ae215842a885410a621484288850109e2138426884c109621284248848108e21184228844108621084208840107e20f841e883c107620e841c8838106e20d841a8834106620c84188830) else (if page<36 then 0x116222c045788ae115a22b045588aa115222a045388a6114a229045188a21142228044f889e113a226c44d08991130225c44b08951128224c44908911120223c447088d1118222c44508891110221c44308851108220c4410881110021fc43f087d10f821ec43d087910f021dc43b087510e821cc4390871 else (if page<37 then 0x11e423c447808ef11dc23b447608eb11d423a447408e711cc239447208e311c4238447008df11bc237446e08db11b4236446c08d711ac235446a08d311a4234446808cf119c233446608cb1194232446408c7118c231446208c31184230446008bf117a22f045d88ba117222e045b88b6116a22d045988b2 else 0x126224c0497892e125a24b0495892a125224a04938926124a249049189221242248048f891e123a247048d891a1232246048b8916122a2450489891212222440af1090f121c2434486090b121424244840907120c0c3848209031204240448008ff11fc23f447e08fb11f423e447c08f711ec23d447a08f3))) else (if page<41 then (if page<39 then 0x12ea25d04b9897212e225c04b7896e12da25b04b5896612ca25904b1896212c225804af895e12ba25704ad895a12b225604ab902f12ac25544aa095312a425444a8094f129c25344a6094b129425244a40947128a25104a189421282250049f893e127a24f049d893a127224e049b8936126a24d04998932 else (if page<40 then 0x136c26d44da09b3136426c44d809af135c26b44d609ab135426a44d409a7134c26944d209a3134426844d0099f133c26744ce099b133426644cc0997132c26544ca0993132426444c8098f131c26344c6098b131426244c40987130c26144c20983130426044c0097e12fa25f04bd897a12f225e04bb8976 else 0x13ec27d44fa09f313e427c44f809ef13dc27b44f609eb13d427a44f409e713cc27944f209e313c427844f009df13bc27744ee09db13b427644ec09d713ac27544ea09d313a427444e809cf139c27344e609cb139427244e409c7138c27144e209c3138427044e009bf137c26f44de09bb137426e44dc09b7)) else (if page<42 then 0x146c28d451a0a33146428c45180a2f145c28b45160a2b145428a45140a27144c28945120a23144428845100a1f143c287450e0a1b1434286450c0a17142c285450a0a13142428445080a0f141c28345060a0b141428245040a07140c28145020a031404280450009ff13fc27f44fe09fb13f427e44fc09f7 else (if page<43 then 0x14ec29d453a0a7314e429c45380a6f14dc29b45360a6b14d429a45340a6714cc29945320a6314c429845300a5f14bc297452e0a5b14b4296452c0a5714ac295452a0a5314a429445280a4f149c29345260a4b149429245240a47148c29145220a43148429045200a3f147c28f451e0a3b147428e451c0a37 else 0x156e2ad855a8ab415662ac85588ab0155e2ab85568aac15562aa85548aa8154e2a985528aa415462a885508aa0153e2a7854e8a9c15362a6854c8a98152e2a5854a8a9415262a485488a90151e2a385468a8c15162a285448a88150e2a185428a8415062a085408a8014fe29f853e0a7b14f429e453c0a77)))))) else (if page<66 then (if page<55 then (if page<49 then (if page<46 then (if page<45 then 0x15ec2bd457a0af315e42bc45780aef15dc2bb45760aeb15d42ba45740ae715cc2b945720ae315c42b845700adf15bc2b7456e0adb15b42b6456c0ad715ac2b545698ad215a22b405678ace159a2b305658ad42a282b285648ac8158e2b185628ac415862b085608ac0157e2af855e8abc15762ae855c8ab8 else 0x166a58a059a0b3316642cc45980b2f165c2cb45960b2b16542ca45940b27164c2c945920b2316442c845900b1f163c2c7458e0b1b16342c6458c0b17162c2c5458a0b1316242c445880b0f161c2c345860b0b16142c245840b07160c2c145820b0316042c045800aff15fc2bf457e0afb15f42be457c0af7) else (if page<47 then 0x18062dcc5b90b7116e02dbc5b70b6d16d82dac5b50b6916d02d9c5b30b6516c82d8c5b10b6116c02d7c5af0b5d16b82d6c5ad0b5916b02d5c5ab0b5516a82d4c5a90b5116a02d3c5a70b4d16982d2c5a50b4916902d1c5a30b4516882d0c5a10b411680585459f8b3e167a2cf059d8b3a16722ce059b8b36 else (if page<48 then 0x17602ebc5d70bad17582eac5d50ba917502e9c5d30ba517482e8c5d10ba117402e7c5cf0b9d17382e6c5cd0b9917302e5c5cb0b9517282e4c5c90b9117202e3c5c701bc28222e345c60b8b17142e245c40b87170c2e145c20b8317042e045c00b7f16fc2df45be0b7b16f42de45bc0b772c0e2dd85ba8b74 else 0x17e02fbc5f70bed17d82fac5f50be917d02f9c5f30be517c82f8c5f10be117c02f7c5ef0bdd17b82f6c5ed0bd917b02f5c5eb0bd517a82f4c5e90bd117a02f3c5e70bcd17982f2c5e50bc917902f1c5e30bc517882f0c5e10bc0177e2ef85de8bbc17762ee85dc8bb82bba2edc5db0bb517682ecc5d90bb1))) else (if page<52 then (if page<50 then 0x186230c06178c2e185a30b06158c2a185230a06138c26184a30906118c221842308060f8c1e183a307060d8c1a1832306060b8c16182a30506098c12182230406078c0e181a30306058c0a181230206038c06180a30106010c0118002ffc5ff0bfd17f82fec5fd0bf917f02fdc5fb0bf517e82fcc5f90bf1 else (if page<51 then 0x18e231c06378c6e18da31b06358c6a18d231a06338c6618ca31906318c6218c2318062f8c5e18ba317062d8c5a18b2316062b8c5618aa31506298c5218a231406278c4e189a31306258c4a189231206238c46188a31106218c421882310061f8c3e187a30f061d8c3a187230e061b8c36186a30d06198c32 else 0x195458746548ca8194e32986528ca4194632886508ca0193e327864e960d1938326c64d0c992c4e3260b0b8c972c28325864a8c94192632486488c902c26323c6470c8d1918322c6450c891910321c6430c85190857cc6418c821902320063f8c7e18fa31f063d8c7a18f231e063b8c7618ea31d06398c72)) else (if page<53 then 0x19d433a46740ce719cc33946720ce319c433846700cdf19bc337466e0cdb19b4336466c0cd719ac335466a0cd319a433446680ccf199c33346660ccb199433246640cc7198c33146620cc32c1c33046600cbf197c32f465e0cbb197432e465c0cb7196c32d465a0cb3196432c46580caf195c32b46560cab else (if page<54 then 0x1a4a3490aed0d231a4434846900d1f2c2c3478b008d1d1a38346c68d0d191a30345c68b0d151a2858006898d121a2234406878d0e1a1a34306858d0a1a1258486840d071a0c34146820d031a0434046800cff19fc33f467e0cfb19f433e467c0cf719ec33d467a0cf319e433c46780cef19dc33b46760ceb else 0x1aca35906b18d621ac235806af8d5e1aba35706ad8d5a1ab235606ab8d561aaa35506a98d521aa235406a78d4e1a9a35306a58d4a1a9235206a38d461a8a35106a18d421a82350069f8d3e1a7a34f069d8d3a1a7234e069b8d361a6a34d06998d321a6234c06978d2e1a5a34b06958d2a1a5234a06938d26)))) else (if page<60 then (if page<57 then (if page<56 then 0x1b4a36906d18da21b4236806cf8d9e1b3a36706cd8d9a1b3236606cb8d961b2a36506c98d921b2236406c78d8e1b1a36306c58d8a1b1236206c38d861b0a36106c18d821b0236006bf8d7e1afa35f06bd8d7a1af235e06bb8d761aea35d06b98d721ae235c06b78d6e1ada35b06b58d6a1ad235a06b38d66 else 0x1bca37906f18de21bc237806ef8dde1bba37706ed8dda1bb237606eb8dd61baa37506e98dd21ba237406e78dce1b9a37306e58dca1b9237206e38dc61b8a37106e18dc21b8237006df8dbe1b7a36f06dd8dba1b7236e06db8db61b6a36d06d98db21b6236c06d78dae1b5a36b06d58daa1b5236a06d38da6) else (if page<58 then 0x1c4a38907118e221c42388070f8e1e1c3a387070d8e1a1c32386070b8e161c2a38507098e121c2238407078e0e1c1a38307058e0a1c1238207038e061c0a38107018e021c0238006ff8dfe1bfa37f06fd8dfa1bf237e06fb8df61bea37d06f98df21be237c06f78dee1bda37b06f58dea1bd237a06f38de6 else (if page<59 then 0x1cc8398c7310e611cc0397c72f0e5d1cb8396c72d0e591cb0395c72b0e551ca8394c7290e511ca0393c7270e4d1c98392c72515de1c9239207238e461c8a39107218e421c82390071f8e3e1c7a38f071d8e3a1c7238e071b8e361c6a38d07198e321c6238c07178e2e1c5a38b07158e2a1c5238a07138e26 else 0x1d463a887508ea01d3e3a7874e8e9c1d363a6874c8e981d2e3a5874a8e941d263a487488e901d1e3a387468e8c1d163a287448e881d0e3a147420e831d043a047400e7f1cfc39f473e0e7b1cf439e473c0e771cec39d473a0e731ce439c4a3d0e701cde39b87368e6c1cd639a87348e681cce3998a3c8e65))) else (if page<63 then (if page<61 then 0x1dca3b907718ee21dc23b8076f8ede1dba3b7076d8eda1db23b6076b8ed61daa3b507698ed11da03b3c7670ecd1d983b2c7650ec91d903b1c7630ec51d883b0c7610ec11d803afc75f0ebd1d783aec75d0eb91d703adc75b0eb51d683acc7590eb11d5e3ab87568eac1d563aa87548ea81d4e3a987528ea4 else (if page<62 then 0x1e4a3c907918f221e423c8078f8f1e1e3a3c7078d8f1a1e323c6078b8f161e2a3c507898f121e223c407878f0e1e1a3c307858f0a1e123c207838f061e0a3c107818f021e023c0077f8efe1dfa3bf077d8efa1df23be077b8ef61dea3bd07798ef21de23bc07778eee1dda3bb07758eea1dd23ba07738ee6 else 0x1ecc3d947b20f621ec23d807af8f5e1eba3d707ad8f5a1eb23d607ab8f561eaa3d507a98f521ea23d407a78f4e1e9a3d307a58f4a1e923d207a38f461e8a3d107a18f421e823d0079f8f3e1e7a3cf079d8f3a1e723ce079b8f361e6a3cd07998f321e623cc07978f2e1e5a3cb07958f2a1e523ca07938f26)) else (if page<64 then 0x1f483e8c7d10fa11f403e7c7cf0f9d1f383e6c7cd0f991f303e5c7cb0f951f283e4c7c90f911f203e3c7c704d712ce3e347c60f8b1f143e247c38f861f0a3e107c18f821f0258907c00f7f1efc3df47be0f7b1ef43de47bc0f771eec3dd47ba0f731ee43dc47b80f6f1edc3db47b60f6b1ed43da47b40f67 else (if page<65 then 0x1fc83f8c7f10fe11fc03f7c7ef0fdd1fb83f6c7ed0fd91fb03f5c7eb0fd51fa83f4c7e90fd11fa03f3c7e70fcd1f983f2c7e50fc91f903f1c7e30fc51f883f0c7e10fc11f803efc7df0fbd1f783eec7dd0fb91f703edc7db0fb51f683ecc7d90fb11f603ebc7d70fad1f583eac7d50fa91f503e9c7d30fa5 else 0x2048408c81110212040407c80f101d2038406c80d10192030405c80b10152028404c80910112020403c807100d2018402c80510092010401c80310052008400c801100120003ffc7ff0ffd1ff83fec7fd0ff91ff03fdc7fb0ff51fe83fcc7f90ff11fe03fbc7f70fed1fd83fac7f50fe91fd03f9c7f30fe5))))) else (if page<77 then (if page<71 then (if page<68 then (if page<67 then 0x20c8418c831106120c0417c82f105d20b8416c82d105920b0415c82b105520a8414c829105120a0413c827104d2098412c82510492090411c82310452088410c8211041208040fc81f103d207840ec81d1039207040dc81b1035206840cc81910312060574c817102d205840ac81510292050409c8131025 else 0x2146428885090a0213e427884e909c2136426884c9098212e425884a9094212642488489090211e1e84847108d2118422c84510892110421c84310852108420c8411081210041fc83f107d20f841ec83d107920f041dc83b107520e841cc839107120e041bc837106d20d841ac835106920d0419c8331065) else (if page<69 then 0x21c6438887090e021be437886e90dc21b6436886c90d821ae435886a90d421a6434886890d0219e433886690cc2196432886490c8218e431886290c42186430886090c0217e42f885e90bc217642e885c90b8216e42d885a90b4216642c885890b0215e42b885690ac215642a885490a8214e429885290a4 else (if page<70 then 0x224644888909120223e447888e911c2236446888c9118222e445888a9114222644488889110221e4438886910c221644288849108220e4418882910422064408880910021fe43f887e90fc21f643e887c90f821ee43d887a90f421e643c887890f021de43b887690ec21d643a887490e821ce439887290e4 else 0x22c645888b0916022be45788ae915c22b645688ac915822ae45588aa915422a645488a89150229e45388a6914c229645288a49148228e45188a29144228645088a09140227e44f889e913c227644e889c9138226e44d889a9134226644c88989130225e44b8896912c225644a88949128224e44988929124))) else (if page<74 then (if page<72 then 0x234646888d091a0233e46788ce919c233646688cc9198232e46588ca9194232646488c89190231e46388c6918c231646288c49188230e46188c29184230646088c0918022fe45f88be917c22f645e88bc917822ee45d88ba917422e645c88b8917022de45b88b6916c22d645a88b4916822ce45988b29164 else (if page<73 then 0x23c647888f091e023be47788ee91dc23b647688ec91d823ae47588ea91d423a647488e891d0239e47388e691cc239647288e491c8238e47188e291c4238647088e091c0237e46f88de91bc237646e88dc91b8236e46d88da91b4236646c88d891b0235e46b88d691ac235646a88d491a8234e46988d291a4 else 0x244648889109220243e487890e921c2436486890c9218242e485890a9214242648489089210241e4838906920c241648289049208240e4818af412052408480c901120123fe47f88fe91fc23f647e88fc91f823ee47d88fa91f423e647c88f891f023de47b88f691ec23d647a88f491e823ce47988f291e4)) else (if page<75 then 0x24c64988930926024be497892e925c24b6496892c925824ae495892a925424a649489289250249e4938926924c249649289249248248e49189229244248649089209240247e48f891e923c247648e891c9238246e48d891a9234246648c89189230245e48b8916922c245648a89149228244e48989129224 else (if page<76 then 0x25464a8895092a0253e4a7894e929c25364a6894c9298252e4a5894a929425264a489489290251e4a38946928c25164a289449288250e4a18942928425064a08940928024fe49f893e927c24f649e893c927824ee49d893a927424e649c8938927024de49b8936926c24d649a8934926824ce49989329264 else 0x25c04b7c96f12dd25b84b6c96d12d925b02f0496b92d625aa4b5096992d225a24b4096792ce259a4b3096592ca25924b2096392c6258a4b1096192c225824b0095f92be257a4af095d92ba25724ae095b92b6256a4ad095992b2256257f895812af255c4ab495612ab25544aa4afb12a8254e4a9895292a4)))) else (if page<83 then (if page<80 then (if page<78 then 0x263e4c7898e931c26364c6898c9318262e4c5898a931426264c489889310261e4c38986930c26164c289849308260e4c18982930426064c08980930025fe4bf897e92fc25f64be897c92f825ee4bd897a92f425e64bc897892f025de4bb897692ec25d64ba897492e825ce4b9897292e425c63a1897112e1 else (if page<79 then 0x26be4d789ae935c26b64d689ac935826ae4d589aa935426a64d489a89350269e4d389a6934c26964d289a49348268e4d189a2934426864d089a09340267e4cf899e933c26764ce899c9338266e4cd899a933426664cc89989330265e4cb8996932c26564ca89949328264e4c98992932426464c889909320 else 0x273e4e789ce939c27364e689cc9398272e4e589ca939427264e489c89390271e4e389c6938c27164e289c49388270e4e189c2938427064e089c0938026fe4df89be937c26f64de89bc937826ee4dd89ba937426e64dc89b8937026de4db89b6936c26d64da89b4936826ce4d989b2936426c64d889b09360)) else (if page<81 then 0x27be4f789ee93dc27b64f689ec93d827ae4f589ea93d427a64f489e893d0279e4f389e693cc27964f289e493c8278e4f189e293c427864f089e093c0277e4ef89de93bc27764ee89dc93b8276e4ed89da93b427664ec89d893b0275e4eb89d693ac27564ea89d493a8274e4e989d293a427464e889d093a0 else (if page<82 then 0x28425080a0f941e283a5070a0d941a28325060a0b9416282a5050a0994122820503ca07140d2818502ca0514092810501ca0314052808500ca01140128004ffc9fe93fc27f64fe89fc93f827ee4fd89fa93f427e64fc89f893ef27e04fb89f693ec27d64fa89f493e827ce4f989f293e427c64f889f093e0 else 0x28c25180a2f945e28ba5170a2d945a28b25160a2b945628aa5150a29945228a25140a27944e289a5130a25944a28925120a239446288a5110a21944228825100a1f943e287a50f0a1d943a287250e0a1b9436286a50d0a199432286250c0a17942e285a50b0a15942a285250a0a139426284a5090a119422))) else (if page<86 then (if page<84 then 0x2948528ca5114a12940527ca4f149d2938526ca4d14992930525ca4b14952928524ca4914912920523ca47148d2918522ca4514892910521ca4314852908520ca411481290051fca3f147d28f851eca3b947628ea51d0a39947228e251c0a37946e28da51b0a35946a28d251a0a33946628ca5190a319462 else (if page<85 then 0x29c8538ca7114e129c0537ca6f14dd29b8536ca6d14d929b0535ca6b14d529a8534ca6914d129a0533ca6714cd2998532ca6514c92990531ca6314c52988530ca6114c1298052fca5f14bd297852eca5d14b9297052dca5b14b5296852cca5914b1296052bca5714ad295852aca5514a92950529ca5314a5 else 0x2a4c5494a9215232a445484a90151f2a3c5474a8e151b2a345464a8c15172a2a544ca8915112a20543ca87150d2a18542ca8515092a10541ca8315052a08540ca8115012a0053fca7f14fd29f853eca7d14f929f053dca7b14f529e853cca7914f129e053bca7714ed29d853aca7514e929d0539ca7314e5)) else (if page<87 then 0x2acc5594ab215632ac45584ab0155f2abc5574aae155b2ab45564aac15572aac5554aaa15532aa45544aa8154f2a9c5534aa6154b2a945524aa415472a8c5514aa215432a845504aa0153f2a7c54f4a9e153b2a7454e4a9c15372a6c54d4a9a15332a6454c4a98152f2a5c54b4a96152b2a5454a4a941527 else (if page<88 then 0x2b4c5694ad215a32b445684ad0159f2b3c5674ace159b2b345664acc15972b2c5654aca15932b245644ac8158f2b1c5634ac6158b2b145624ac415872b0c5614ac215832b045604ac0157f2afc55f4abe157b2af455e4abc15772aec55d4aba15732ae455c4ab8156f2adc55b4ab6156b2ad455a4ab41567 else 0x15cf2b9c5734ae615cb2b945724ae415c72b8c5714ae215c32b845704ae015bf2b7c56f4ade15bb2b7456e4adc15b72b6c56d4ada15b32b6456c4ad815af2b5c56b4ad615ab2b5456a4ad415a7))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 41, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1.u25Bank74932]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<5673) : wantedMask i=outRhs i := by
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
      · by_cases hh83 : i<5312
        · by_cases hh80 : i<5120
          · by_cases hh78 : i<4992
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
        · by_cases hh86 : i<5504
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<5584, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank74345) j)) : ∀ i<5673, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  exact U25CarryPilot.exactCore
