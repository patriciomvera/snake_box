import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
    let pair : Nat × Nat := if page<75 then (if page<37 then (if page<18 then (if page<9 then (if page<4 then (if page<2 then (if page<1 then (0x2eab028b3001804f0908100804019d0c40030d03150702048631d95040130c0809070a0309130d02028d432eac02eb064238080f111f0b0301c02018030402e9019d32917f0a07070907090302b301c0201906050336e31c0311270202110802019d31c178082f11201404100a022f32ff55018b100807320f090203c4041c19040303c8041c09100c06022f8501eb04400c307f090107201f0c0303c008241804033782010603c0082913040301c1021d030501c30419100f0503019d5b30e6018040160a10010e0a0336f21c25030503c520020518031d070c05031b02a201d920010f040b080304872f8503e51620090707080903048632a9640a0c0614070436ef100f0520030d070436fb182403090309070201b5030903211808080804080b025b33a10401a4040c0303060902432eac02b301c02f100c05080203ad04030c3d050303b1010703ad04031138050336ee04350305040321140321060336f22d0803041d060337820c2518040301b55b34ed1112130b0d080303b00451030402bd33d2205b39050401d50a0c1a04042d33cf01a20d2505053793010603d5010603d1010603cd010603c9010603c5010603c020020501d729120e051006040a100f050c010e050b0508040c022d5b0101b30230a102d90210505603070709070f020313010205020034e801012eef02cb261909081f018d08010183010101e301f632a9500f45060103a938040321050130a303b357201d050133d001801a03012eef02ea40019104022eef03aa0801890c050101c0201c030905010402040300,578) else (0x110e050c140b0d070230a40482020601b433fb01b629120e150808021b02bb1601b119100f0703039b3a080715030507080102bd32a52060610607051d0f0a0333d973450107071f0702019d5b30e601801f280f0a1001150b0233db01d71c050730060333fb01b6014107100f07021c0f140d07080705080133d420180187040233c618474004023c0102039d300c03240502328c08670303202002021c010234e8251c03140502300103101002020c010233d42001970303380103180103080802020404020132a77c046007095007022d592d32d3671069100f090332d357204039050532d377402910010e07032c5b32ff01e007070a0704018633a9020f150b3a2f080533a35b19030531b8297e180406018732ff020832a701e0020701a70a0e0208050435bb01072d33d901e010010707070301d60a0e02080106070301e007090b040401bd01d71a030501d709110a0441060201d7190b04033e060204872f8503b3231d143c0702048732b8084f09010728080236d7032404282506023484671040392f06032d01b432a56f403f0a270803049d2ebc03ee100f210719080401c027110721050201c0300f031e050201b55b33e748082f0908030d1c0b0336ef03211304091c070201b55b02d031df37090b0d200903318a018040200404318a0180411f1805032d02a530e62f1008396008042eea1b02bb166a4020070430e601802f141d1018070203b1030809270503378a042503041404081d071503050800,549)) else (if page<3 then (0x2f8502bb01c106040501c00304190404019c2f8503a340180f1110080301c0011f010f050302bb01af14030602bb01c0031d0405028f02a531951008394f1108054601dd1801c016020807090f0a02318a0180610304318a7b085e18050320401f09080f11110803019f1031030501af1120011005032d338b1f20080199060501c0011f030501c1061910010e0602019f1c44030334e8200204019f300c24040334e825020432ff506b20051f060303c51b0c030333ad01c31821040401c0201c030c050204862d31ac421b03422d080401b502d132b6360f1f0e0e0a090201c116020403ad07050c0728060332c202e901bd0226050332d658280838201f0703028f2d33c60c0401a10604378a09200b040333b101b70719040501c30c0821040401c020020501c11f18030436977309030908010f07090301e1180608040231881f1c044557290708022d02a52d32a8045c06042d329801c101f00b04350703063004080304150703378a010603c0010603bc042510040331863b040801991c0c030c090101c020100f0309060101e01008073c05023801022020020218010230010310100202329601c03f100c050208010231c604172107018806033c01031c010301ca308e01f00f091f19080180170a030c01032f8502b301e11e08040807012d32cf0180700c06013d080203db2fb103a310542018070233815001901c031107050800,519) else (0x1e32d01f72f850494120507080204872f8503ea0c38050336f60c14240403028e34e80722180304070231d95d2a09120d200e080337820c2c020214060102a5328804082f2029070201b401b501b42eef03950e1027092711180c022c0102d032b9082f0c0c20110a0231884f350704311b2108130a0101b55b01f72f8502eb0181460703019d31a901eb030307071002120a012eef02b35d234f0809220802318a01800858180a060201c00f020501c30c111f040301c02f1003110501328804018303024001023001022f85028b01ff0a07100b0702080102041002015b31be0395130902010839090201b434bd0265020c360301230a0231bc03ea340d040f060301b63086039f4b231e040609150a0235a6172a04060e10070201b901e0080f0508030930080f0b010201f72f8502b320600187070231936818405705022d2f33f1026319060433fe17020533d70180080707020f070334b30198010e040301e0100b04040333ac10107504052d32cf01807012050433d1700c0604040180700f030138060232d10180700c0606060301d709100f0533060231863b0410018c3006022f8502b30180402027060236e605300f040336eb2b11031c050233fa482a1d31083707032f8502a3381006241d2910170a0434e807112004035a33de200188040434a601b730030401c0271803035b019d329b7c040431f12a562611050301b5019d32df38030e060332c6680a4f37050402e9019d172eef038b0a460f31090401c12611030402e8019e3291060476060a080401c03008030401c1300707040336f22d0b041805022d02a5318601830434200704018732ff38019f09110e08210f0c050c00,618))) else (if page<6 then (if page<5 then (0x20010232a96e0c0904020801020420020136da28020636fa081904060e1f07014330df7a0640210603028f4331df4f121706022eea02d6166a4719060331e643040c0d1006025b028d432eac02b30180370b2d0903318a018040200f090602019d319101800189070b051b080133a31812025a1102053b1a0a0132ff506b041c050336e313090314050301bb140c240402000636eb3c0204038c0c350c031006025a32fb20401f1a0f200c090234d432091407050236da250335040303ad0403082d0503601f0908030c21070301c708111c0318060133d160100309062f16080101e0130c032d050232fd28580f2005032008781f040301b718082804022e2d33af01be061427070232c46e0c06402e21070201f92f8503ea0921050301c10e1203032f8502d80192200a1e0602019d31a93f20019905032d35b0090718081117080201b532f40801883f05032d33fb01b7030533fb4202733018060301c001200e04035b33f93801c004042d35ae45030401c038020401b72819030435b235040807050301c039020401f1070106040301c126140410050236ef11070729050301b501cb318a3e126e1921080301b55b01f72f8502eb018821070401b70a20030401b718020533b101be11030501c00f1217040302bc01cb31a10818190866190908100c0302ff30f931019738050401c02f020401c12e020432f003f63018040432f004b7020504a80f07090714050700,530) else (0x1f92f8503b3372a3206012e32d650121e37200b310901038c0c090329050436f2010603a4101904062d060101f730cf018010313706022f853f02fc03053192740c2f180503030c0c150705032d33b12801c80f190b0419090231f3010501cb31a930302067060330cf02a3300818300f391f110a0231f32070082b050101805b150c030917070236e6240c14040236da301d032805012f8502d308190f306f07025b01f72f8502b33e423738080201b5019d2f8603b3271632070231b801800838040331b8018002052eef02b35d2337092f070202d030ff60082f0b2d07022f8502d308193f050501b501e46e2f8502eb090f30301f0a0331b8018037030401b52eef03da101805032d5b2d32d3572040390f09032f8502a20191430c050334e8070a072005025b02e72eef02a3383523501f09021f014028040401e32c01cb31a82c0c300f2a16300b032f8502b301804017050331d908287215050301b7010535ab7d102808180602029059019d31e170030c21070f110b0234970807110f050201c11e020401ef1a0807120e060201da071f0304030702021b050401d6030710080719070332c760020532c530300187040432fd28580827050433df01f8020534e951020634d43801a7030501c01f020501885b34ed0208070811080330fc019008292f050435823801a708090504048631d97b0c370208070302e9019d32e0091b0c07020107070b0231a93001873a04042d33f901df1208062407012d33f901df120e050301c01f19030430fc019008580807032108014001022d33d901f008072420050800,586)) else (if page<7 then (0x18701e132f6106c0c0b610801048931e1042d0403048931a6600c2f0502318601800c131c050235a9083851040335d540450c0f5c060132d4701037095306015b33af0180030302b343020402db1b3d4104022602b31842040402f63d380952050136da180409035006012e2d30fc02db5805045b30fc02db16423e060332df02db1642281606032e2d30fc03b3040531d7010830fc02eb06423806064f08015b30fe2c34082f060b4b090136da15020436e303090318050236e6090310040336e3130903084806012d34aa0401830128060236da0105038c0c020435a60b010c1c050235a90838600403018733f21c18040202e833f21c0711050201b52d33d004019405042d31d101f807113057070401e12d34cc1c090f060201b5358a1b1c0705060302e8338e1040200910070436da1c09030436e31804030c050201d709100108064407011b02834902018c09100f080301e0100807040301d709100b040341070101e133844043210502101002021801030c0c04090403080802021c01030c0103040440030136e308040321050203a4180403113f060101e001b43192473907082830090233d2303720040234a2200840381f0602318a0180083817050201f92f8502b301804f05032f8502b30180400f05035b01f632a940030d020d083c0a01432d32900a1e37213b0801019d31a90180401f05042f853f02fc2f18080735080130a102b31818271107114020330b0131b87a06085932050700,543) else (if page<8 then (0x2c5b32ff01e00e0208073f090234b37e3a0107071f0702028f2eef03b340041d1716080201c0211707040301c01722060f0208070002a301c11e19072206013e01030e0103060220030101c0032c03041001e1070709071207011001021e0103060210030101c02018030401e10e0907050d06010801020e02080301301002030133fe1903050741060231a930019030080721070231d802d10188011c0c3011080201892d01b3019d32d2171f0f0306081f0201070f0002de062310050a060202e30f0e100b0706021009020423050602eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e0141050132f32112061a10056328090101b7390203082058680808060107120f0b0201c0300807040230030606040201c038060121050101c02502180819060101c0201807040201b7291b04040201c0201e030301c038060111050102d75028060105040612100a01338c048a020f07050407050e0a01019d020849040301c020100f04026f172f9d02c6112e08080138271007020e0201e0100e010905012c040802051d04070101b1020e020d053c070230b630024e304f0504081002120c030201de020e020d050402060a0031c204052801c30501300805130f019406012d30fc02b3423e019306013031020201cb31d930081818060259019d31d0050c0f21181008018b0b012f34fa0f31040335a9112f516b050600,540) else (0x2eb33ac0a75070a07050401170b01019d5a30df58683f060230e11b02d11a064219020b011106020f0e0332d301a70a0e0a0730070204872f8503cb3f1117060202d21731d20e020f03060a1e11150b06092f10110201895b30fc02cd041a60031c090f290c035b01f73197018622050401f72eac02b301c02018060302e932ee07413256060532f004aa0d070907060201c01724041105012f854702ec40140c14070332f003f33803075a03a42d04080705100802318a01804020180c0602318a01804020190503318a0180570a180b060231b84140104628060333e759271f2105042d33af01bb250405339e4906018022050501c020020501c11f18030432c402eb7c3f111006045a03dd07050407060301b70a38030402b301c020190404517f050c1106060301b90739030501c01920040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c060101b532a50180610607163308021b02bb186027084018080230a102bb01c00f210503019d5a2eac02bb01c0160605019d31c101af12150a10070336d70f091f1a0f0f070201c0011f030532dc01c0160a10010e0702019d5a30e7754b160a10050a090b010a290609061b060201c020100f0306060101ac29040803041d070230e601804020100503019d31a901b602280703040307070504140e0202eb33ef0c21160a0903130903019f280821040401c020020501c11f100f040301af110130040430e601c02011040435ad1c7f0908012f010e090301c02011040a05060201c0201f030401c030020501e0100f030204060101b532f10c284c1b0750080233fe100711040333fe01075b33b601a0170208073f02080a00,624))))) else (if page<13 then (if page<11 then (if page<10 then (0x61480c0305073507420f0f0b0203ab30df5828420d060201e332ff4f021101851008080233bf01f9020601b430e301c101e00e02080741090101e30d0807033e06015a33cf06020198050533fe19020501e010020501e10f0807040301e0100906040301e00118020405060201e0100f030401e018020501f0080703023c060101f92f8503b33729050231b80180370c1d30060135a30e0119040536d70f0a0f080719280801348701bf02080720060201e1170106051b060202d231b850303707041e0f090201b5019d31e17e380504019d31e110018026030e070201a40c28030430df039b2908110503019d31a9724e2e0a06032d31d6020730a402a301c03008050334a807010801b2050401c031070704022d32b101c8280f051c2001800106210c0101c31c110f040301c03807031e050132934030080c0502019d172eef01cf5401981003150d320b035b33ae270201af050433ae2901882718050331bc03f02e11040435ad7e12070920060f080301c001300e040336a10108634f29070509060301a70e2311040401c030020501c12f0205019f0e2c030533d50c06018028050534a83501aa030603018027030608018720110405180703020c0807070301b93709030401e70a080605050201c0300f030401f0080703021c060133a76707310819060130a102bb01801f10410602318a0180370c142106022eea1b02bb166a1f41070330a102bb0180402010060201e333c620217f1107090802192603020c0505019d319118680a373e070a07050418080e00,568) else (0x3d7010403d2010403cf010403cb01040c02720c04030403050222050133a767070a27050234a601b7280818050201c11e02052d5b2d33aa02019e08020f0f0a02039b37090804020187339f3801a70811060336ef1008071108060333a70191020401b6338d18682905042d33f901df0305339f3801a7030535b129020533d7018027030501c01f1207071f06013192740c1f10311016080133fe100711040333fe170a0730050201e0130507052b060230a403e33807100502338f180191030401b7181217040332f004b7020536ef380709040301c03305070402028e34e8020635af019b091724040f07014330df7a064f1101170c090201c12e0907040301e0010e090106050a080133fe3a020401c0270a030401b70930010e18060201f107010605050301f00807030213060201b70c1e1e08070a070001ca31fc100801870501018001012d31f11302b4110f121806080a5e0c0340021e03011030020220200202380810030140020e0301380802014002060301328c01051008470303180a3d3f0402201f0202300103100f020238010318010308070109040031b6018e354b0f09091f0802442eac038b18370960070101f81731fa181012250950090130a403cb0f101841080700,461)) else (if page<12 then (0x180010320023e03012f8502b3018040202b06012d2fa502bb24110c0c732409014001021001020420020108180201318a6120105e0913070140010320010304020e0301043c0202202002023010040301240c0f0312050301c020100c030501400103019d3382152904032002020d04002d32cf7e026b06170702027e6010020d0603018060100c030906022d32cf0180700c060603018060100f04040180601c0305018070020601e0100c03030638070136e60c2414210501048632a93702200e07121c090103d92d2fd501fc0303011d01ac0c0a0234b875018b030536da0106038f0c41030436da113c030436eb2b11030436eb010603a50106039d300c030918060130e6018040071910140701348401bb0b152411060133fd60130903320f070133fa0920051b150602048931e1020604872d31b6045c4106032d30db1f1c04019c210c080235ea045c0305019f1c41030401c01b21030433ad01bb25030501c0201c03090502048731e304253741080408090130df03d1040807150305080102e9019d3291430c370a0c0411030b0101c020100f03020c07000b01002c01b532c53828081847084f0a0132dc50301f280502038320181f160a080702019f2f8503b32721073f070131f3120e780402019501f0010d010918160a260a0103df010403da0c02220a0500,493) else (0x1c0300f03021c0601019e2f85038a100189050202be32f3180741710602180a5e030233bd096818040201c03f03020418060131e1010431c320200185040231ad0c74030231f920018303032eef03aa087b040303bb0a68030301c0201f03020c06012eef02ea4003032eef038a200189040231b10878030202a52dfe03a22071050231db40026f04022eef03aa1b030330a302f32f090c0e6e070201c0201f05040301c03f02051a0619030204081008000180010104a05002016020400301018001032008020201f00f043804014001021001020220020108180201201010030140010320010302040c030104040803012f8502cc0231330201860702201e0202300103100e020f04000180600d060c023f0701018060100e01053c0701018060100e01090602018060100f050438070136e60a290f061b060136d80e30030f050336e9010603a6010603a30106039e01060397300e010918060101c502191e040335ad4737120d23071701110a0101c0201e030432ce01c01d150c010908080130b801c020100906030e080001800101700103101002027c01031c01030c04400d0400,421))) else (if page<15 then (if page<14 then (0x200103101010030101b5328d0180184b1c03043a090201895b30e102e50709111f6009380b0201018601cb2fef01f907090f211047310c022d01f72f8501eb01e01f09092f090233e9601f03112d060230a1028b01c03f07021807026e2f8502bb685820060302a5328604480f090810080233fe210f18040302e9019d32e009181611070303996e2eea1b02eb700f2a0707090f0c015b33a901bd0d05110718080220020e030132d05c643e0d050130df03d10408070c060236eb3c030907050220040c030101e00718032d05022f8502bb019f241d17060233af01034001032008020230e36e01986a040a1068500903019d5a2eac02bb019f2116070402bc019d31c11701980506019d31c1019f1012151a070302e902019c2f8503f51f0e09070902120e0a18060806012eac03b357200907060101bd12111f0905060101bb14111f09031107002f8502d2180a0e1901a007012f851a0380030330a302da40080199050131ef4002022eef02ea2020019105015b01f731d7292017060232af010331d94002032eef038a2008040231d3250b151b040189070131e601025b31b90180030131ad407903012f8501bb01af141d280602318a1c03110c03090418780a012f8502cb300f182206022f8502d90a180719171208022eea1b01bb0196193128017709012eef03aa081376050102ea20203004022eac03ad022b040202ea202011040303ad020c1f6105012eef02ea404604022eef03aa083e4b05015b01f61731c9405d06025b01f731d729285444070101e01f0302043806012eef03aa085e2b050132ae01801f081948060332ae01802808103f090820100a00,607) else (0x10023e03012001031004020202023c03015b01f730f001806001022508032c5b32ff01d7090e020f08021b03d12903032001031008020202060202040438030132c51b02ce7c10201030080102bf019c2fd2020282040203317f0901260d0133c401032e3380061277050233cd010333ae4f02033398010418370203019d32b3022b400502339867020330100202019d31d80801b7040333ae06126e040333fb0104019d32e0020432914f02047032d6020532a93737030334ab0104019d3390020432a967070920050132c51b02cd02020189060531bd1b02cd047a0e010908300a0201f0030c091b1d060235a30e010325050301f00f05051e1906024330b70180403f0a071f080140010310021e030140010310041c0301049d31c2200121018d0602049d31e201211d70060233fe10201804022f071226041d121f0826110b0202e9019d32ec2b030e060234e9010331b7018f0203400103100103019d3397020432910186020431d8724d0908050232e9018801211d1356070302eb019c2f850395460f31070802049d31c90a0f0121097e06180a0136d830020636f018110e01091507012f8503ea020332a2374003022f850104432eac048a0303202010110400,452)) else (if page<16 then (0x36f02907050207050e080101bd12110f0f0109070134e807221807031607000180010131d21603071007080a0802041c02720401600101080102044002012801012401011e0101380802013288018302023c0415030001872d0187019e2d5b2fce01af490722730c0136da1c020534e04d01881309050436e3010603a40106039c01060399010603950106039018040311050235af01a4020536e3130903080930070136e4010534d4010503a101050396370414040236e3390301130502039535030404040395380202021206020390281409040436e3010603a00106039c01060395010603903804060e050234b10e73040725090b09090202e9019d2eea03f33307020f0203100b0101862d30d002a32f11100807212b0903151b0908110332ac245c5f081a070107100c0b0136e3390314040303953804021209070701028e34cc1c07162b060231a7697720100502402817050518060301c0200117010605070101c020180703021407000180010103db328f045c50050104892fd901c91f0c05070f1a19270b0202eb2fda1b02cd0202523709084f0b012d01883087039e7705021b02d1018903031b03d1092004021b02cc02019c04031b02d10199030333ab226d03031b03cc021c040310100202018730b5039a76020340070120023e110400,484) else (if page<17 then (0x5b5930a302b3423e3e42080102d81318303f41060101f80703023c050132c6681810301f31070101e51a020301f8071130040133812858030233cd10020332a008110751050202d32f8502d91a2f091947080232a738312804012eef03b35d230401019d2f86028b01a808103f09200901019d2f8603a307700502019d329118106705022eac03a3102740050233c511081f310f060233d6084f07091906012f85028b43250b370e083f030608180d011731fa28085f0806021730fa01800a1e191e2b0607110b0131c940190769050230a303a31708611006013288047c040401329f035d200402329f03372020060602329f010631dc037a020103180700019d5a30f83e0227018107010180010103f0600201080102024002011030020104a82802014331d906610402380820030104c0010201c038070190040202b30836060309107708020180010340010308100202040c1003012f85028b01c03f090810090801201808030140010320010302040403013808020201c03e01050c01870603380103180103020602030101cf111e0117050036e101060397180601113006014331c7018040380606070201804d022f0404018040380601051c070101804038071105020180403e0305018078020601c0380601050c10160800,476) else (0x33ae0612030333b80e6f0302082002013488181030602a06022f85029501804f2604060702021e020102bd2f6f2f8502ca081801b108022f85028b01c0013e1117070102e902a531b108282e11070210010231b801b70c1d0f050230a402db01c0030335bc03072a0710060132ef400202083802022f850104432eac048a03032eef03bb4f03032020020201b907201908050130a102bb01801f1041060230fe01eb01e00304055b30fc01eb01806001021c110903018060031c0c0530070232e76818601f1101022d090203f02eef02db0f111f094e01180a0301c10e08210402338c03f301160a17060202be2e32cb437a160602019d5a2eac028b01c0050502e930a303a3283f110603019d3191018022021c3f0908100a022f8602a3101c018b1d2b070334a807092001990709070801028b01ff03020c110602028b01ff050c01100602081801c00303400103200206030108781f230505010180403f1113050240010320040403010180601f060b35021908002f850104432eac038a03032eef02ea202001890501328a01022d31df020231d702f5023c04022eef01042eac039023030230a3018b01c03f0908100808022eef03ad0204018005012ed702f4407f04012eef038a2010040230a3038a1019040330a3039a0811077906012f8501b301c01739700601308a01c0201803166f070133d6126e03012eef03b30203039023020303ad02043d43180600,528)))))) else (if page<27 then (if page<22 then (if page<20 then (if page<19 then (0x1030020101fc0309191f21060140010201fe01090833050201fe01020718050301fe01111023050201fc030918210502402002020420020101fe0111072c041c0701081802010180403f06030815070103f031bf3c18286006020180601f030501806f10060338060233e960220e0403018732bb0180146b09020204300a0230fa01802503183f061b08020180403f060318060201807f06030810050701403c020220200202601c02023e01031e02020233e961021c113001040801403e0202601e02023c01031c0402027c020203014331dc020431bc207d030301c0201c0303200c020e02011b07001a010033ac01a702010180010134af13018703022f33f10273040332f94d4508040201b43386018f030334d8010432d4516e030335bf010434e801045b34e6020433cf0197020433a567070140050108023e030108010301b5019c2fad02b3100a160704164007043c0e015b30fc02f1423e01053b0801348101042f33d4019a03030810020230a102d843201f190f0702020e020234c2018007030d0502040c30030134c2087803030851271f2805012ef003a337372105013291186f20190500,427) else (0x1fe01090522111f0701400103020818030132ee10317f050c1107011b01cd01ff0c271d060202100202080810030134ab02130d04010180403f090b040a070120200203010180601f090906290702019d3191018040480810011f090032b2010232870102173285018003012fb3018d01cf020f130c09080330c001cf111f05040169080101e01f020501fe0105040830060133ac067d1f040101fe0105040810060134b1100f1e04000180010135af7c0606084f060134e801031c0440030103f03e02012001030408380301200103041002020808300301038c0b060605202407014001020420020133cd7c010b08301f0701018040013e0a0713070110100201202004030104ac021d0300328601022d31db018003012ef102d92018077d060101e01c03030e050201e01f020501fc0303060830060101f731b7018024040103980105038d3c03111005012f8504ad02022eef0390019d030230a3039f1b02710502019d172ffa01c03f0908106022021c0c001c0402021e0103020201800301018a0a0401b20a041c10050a09016c0d0120010201fe0109081305020401020240020134ec043e03015b34ea04033b05010180601f060308351b0800,446)) else (if page<21 then (0x33e9600f100905030180601f03060b06025b32e7018060011e09080309020180601f060c05032f8501eb01e01f090906035b32e7018060280801022d09012f8501eb1601ca1f090d2b08010180601f0a080629070130e302ec018910031d2107010180400b34031e0601019d319101801828441c0701318a018708022f2006020180403f0302040602019d31910180404503060230a1028b0198283f070218080134eb3f080801b0050334881b023c7f0503018041023c0a0502018040013e050517070101b501b431c111070918050430460b160d0130a102bb01802f18050330e601804304190502019d31910180404205030180403f030e050201f72eac028b01804048060335aa01072d34e93f081801a0060431cf01ff060b07090197070435aa1010217f050430a1028b01c0030535af010735901d3c400405019d2f86028b0180053b0605019e319001800a363f060435af010735802d3c4f30050435af3c5f20040402a532860408400f09070335b03b450a300505359815019b030601c31c20030605030180403f05040401807f020602a601cf30030204080702019d319101804049050335ad0201bb030402ed30c0020282040203313f400a042f85028b01c03f0a071007010180403f0504090f0701019d319101804044040c0c080130cd0199100f300a0e07020180403f140409060130a3028b0198283f0908080809010a760a3709152009011106200c000180010135d81e384704031e0240030120010302083803012001030210020208083003013e0220030134e8437e0a080d231f1f0900,583) else (0x7131b1086f0401270414180a66060133ac5f0202400848030232b80103432eac03b3030333ae2802032eef0390233704022f850104712dfe03bb03032eef03b3020428082f030210280202400315180307060332f5073208080709071101260b0225400201040c30030131d702f21e7a04022f8503b302032eef0390230303329c0204570402712dfe03bb030332860c02032eef03b302040204084f04022f850104432eac03ea030330a3039a084804032eef03bb2f0303202020030102b126190908700602019d31d1180e2a072101471f0a014004020202021c030140100202020e0202040c0202080810030102eb33ac0604360a3806080f0a0113381070040233840847090847190721090002e9019d3291181018600701019d319101801828015f07012d32bb6f2008491f070302860180600f10063b0701018732bb6f110f084907035a2d32bb01800f0838112809022d01cb2f8501eb0192024c1f09090231ad01f0030c090830301f03060b025f30700504030180601f03020438070133ac110f0849011e0c3509010180601f03020c060203d92f8502b21b027c1f0908030180601f03050180631c030605030180601f05040401807f030204050301807f06030805020180601f0505050335ad021c7f0901070702018732bb0180124e011e0704060a020180601f03090530070135901b021c7f0908012f200a00,512))) else (if page<24 then (if page<23 then (0x2f32a5047c040245328a2065040232ff10018303037132a97a030333c6010532a96e0c030301c0300f0302042807000180010103f0500201100102080102024002010207051c2105012020020101fe01180920170601780810030104b4010240010308040c03014001021001023008020202080201300e02022d01b530cf5f01dd09011706240f580c03380103020836044405050280080a0f01070307190f082d04360e030801f7021f0827060308060227040036e1050a180623060136e1010603a20106038f080601212006010180350b35040501110801018040380601050c070132c401804027110a060132c601903030080703260800018001015001011801011401010e010108040321019b05022d34a107111020018f07023c0102040425030036da0c09030434e04d0190030536e3010603a40106039d01060395080403210502039d0403101120060136d703110403101918080136fe041904060e060130e0038d020c091b130a0c090101b70a260a0e050231c2027701051c1d11080301b70a300707050234c90f053408010605080101c030080703022407000180010132b8086f210400,426) else (0x33ae30500f0402019d32e0020432914f37030334ab010403cb010433de4f0709080501029033cd0702104811162819070b01100206030133d9018a2e0b04024001031004020236eb04271103040601019d319b0180433207030b03290a0035b1102001a1040130a102da40030230a1038a020330a302da3010040233ab0104019d3290020431fa07090189040133c4010232d40102019d01032d32a902023293010230a3039d020433b4010532970c02040180050130bb02b81f02380771070133bb010332cf40020330a3038a10030331e03702040709200302338407090f290f69070130bc018801b147040431c401c3350a1e050231c401f1070c1c05022e32cc0110073f060433840e0a161a050a096009013488010434aa073119215f060133c6225e030101f80105020703023c05015a33a026182f1029070101cb30a901c0032e303f070201f8072103020903021c20050132fd40710302329118680302019e01052e70329f200403019e2faf02b53f09070c5118090102b31007201a050a09014706120c0130c702b30130070184060233b80104329b0e7203023384101a25630502309b01bd221c03100d14510e0a0133977902026f32aa2003036f2fb402d7300509015906090132d2047c04280500,468)) else (if page<25 then (0x2010320010231d8010502160a01ae040101e301f62fd901f818070722018f09010180010131d7010502203f6f040101e333e60a0e0928016e080120172f680401203e12030202ea019d2ee902e6110f30090f080a03200106160a0e31070a5e07012e2d34b103032e358402045b33cf020431d9080203358b03020301885b33d5020187050233a70103060228030332fd0a1e5f040234aa092f19211e060234b3010401e333d5027e0905022d35b0020334d8010333fe010331d9018702030134a93057040335b1010434a90186010840050108023e030108043c0301019d172ed41b02bb01800a07021c380b012d35b8020301e334de020334860103358c010433d7018702030101b5019c2f8502db10064a27090335b10104039709020308200202021e0202041c020201b432ee1010018711060236d30c20030101e334d70703021c1f070108100201020e02015b338c4811262b0d070131e130305f040233fb010333cd010333ae4f020333de1f40030208380202019d2f8603bb352a050201f81731fa28082f0828080230a303bb4f030333eb400203301008290400,415) else (if page<26 then (0x20838030110010302200202081820030101f00c03211d05013001023e021003010c010101fe0126020818060240010302080803013e010201fe01051c2d050236e10e0121150502301002020e010201fe011e0a200602070132d77808701804171d012f0a003390010232d301024332d102024332cf0180030101fe01091820050134ab040f0301338a01044532c70878082e0600018001010c0440030110010304083803011001030420200301400102041002010e010132c901800903013c0102301002020c040201022d020032d001022d32a5020245328f0180030101f00c030938050101f00c0321040201f00f020401fc030918200501019d32900401830e0501019d3390020432fa02080b040131fb430c3a070406013490010201cb2ed803ad70040201b430a302f210306b060232cf40200303338f081863040234b20103019d339702033381010332910180060c040271329b01800303319801f20d10080a5107032e2ff503957c0408022c080032f5022001ae290500,380) else (0x35b20816324e20060233c40104019d32a90204329367020333c6184f0303019d32e0020432ca300709040140080831040031bb0304080903110c0801900a0131c2310f0189040102bd019d31d3030531a82b023c040302bd019d31d00818210a01860801018858338e10401150070101862d32ab018f0407339f1d1040110f09070201f00f03020438060135a30906031e050201f00f03021c05022d33f82b02018b050432f37c010e04042d33b101f1020c050434a77c010d04050192020b0109050301f00f0306040301f00f05030401ff03020418050201f00f050517050235af7c0f0903150602019d31c11e0a300807190a25110b0232c502e80202018909081020090135ad7e0f0918011f070101f00f03061b050235af7c0f030535ab027c020d0918070301f00f09031503060235aa08187022050301f0030c031f05032d33b101f00f0919060334c90f091801021d070130891b02cf7c010e28070231ff01f00f031e050335a30e01051c050331ff01f30c03061807070201f0010e0919050301e332d701f00f0a1806070231c07808430419060131ff01f00f0918030617080101811e213f04022f85028b01a818013e060231a9301010012f08071221250b0201ff030607110f060230e601802f14040811070101f730e1019f0838110f092e0a0a0101f72f9748585f03060f092a0550090d0235ad023c7f030606020180403f03020408070135aa080801b0040335ad023c030435aa0818217f0503018041023c04030e0901090e0f0a07300900018001010e02402f0400,574))))) else (if page<32 then (if page<29 then (if page<28 then (0x1c038072808050201c038072e040301b706420826020602319802b8112a070e06040e2a070502072107037501af113106080e1301510a0101ff11102004010a0b05020201070307060603060b06030c09012714161601338b120e11070a5f0702010d1806130505070a100a0305040105020a060109560a0207112703020507072209030a01c035030601071019470a0b0171329b7b050401712fb2019501f5030c0c105c04360b00018001014201014001010a010103d6010303d3010303cb040333040001804f20030501805f1009060105320800018001012fa002ba3505050e096f080133c4185f03012ee902e73f1809071256080133ac4f020233c4010333ae010431b7183703022dfe02ea202030050230a303a3020418181f03023291101018040233c6221540040110043c03011008020202060202040438030130a303bb1f162a050102d231da350505174827080110200202021e20030103907317030103907a020203d931e14867040230a303a32245040201f72eac03da03034a01033392023b03032eac03a3370303019d2f8603ad022b0503019d2f8603bb1f04031030020230a303a34d1a1005010e161a020e05014004020202020c030133ac0104019d3291020431fb186e0302329118373709310600,473) else (0x71a210707234f0701081030030108200202101020030101fe01050418050301ff0e0a09040335ad01840415031d060201ff0e0a0c040333ef01021f02011a0a0801083802023e020803015d2d34a02020410f161d090201fe01110d0a19060201fe011117081107070135a4020b013604060130a303a31708500502080237030004b1010133b60102338801024332c902024332c70202019d329b020232850102338705018003017132c3040878050133b404080276050101c0380601050c060202cb01090801d502081706030908700a0102a73f060b010a65070131a501b13708040332f91b1e0a0710060232f94307090763060101c335060121050201c0380601051c0602019d309b01b706381b060331b601c3390212050301b706380a040401c03807110403019d309b01c03e06050401c03e020601f80601050c050302bb0e310707031007026b01f50a0e03010f070231b601f509060c070960080102bb0a3005070307100a560a0102cb3f0a070703060307090308102b07110607030e520a0101c0380601052b06024201b60711111f01111f090201c03b03011c050301c03f11050204140702019d31e9101a150504101a070e0404019d309b01f80c0910060331b601c34d0d040302b803152a1705043c0707090712060201f72fab02a50711270a0f10110a0201b718260a040401b718290601210f0702019d31df01330c0910080803019d31e0092a0c0913050a51360b00,537)) else (if page<30 then (0x1fe01090f0612110701028101fe01092f09060134c901021f02011a033e090031ae01c03e0101820501018001015a329104104005013801012d2fb002b0241d07185008023c0402014002023d040035af7c06030401fc0303060830060101fc03030618050201fc030a17040201e233cd7c0113050301fc0309030401ff03060810050201e233cd7c0f0b0a060201fc030c0c0920060101fc031113041906012eef028b018523183f060201ff110b050714053c0800348301012f850102432eac049003010180010130a303ad026104012eef02ea401056050102bb2eef02eb0180040231d702f240392505016a021405040135a4020b1103021b03030901023b020031c2102901860401338901022d338702022d33850180030131f3080a0e6e050101807c03030301807e020401fc02012120050131fb18401f0f050101b4019e31d00818395f080709013381067a0302019d309101c0490710055b080231e040203b021406070102bf32f07c010c0233043a090001800101019d32910a7d04013c0101329b0e670804010439020032c401800f10021f30070130a102b30180083820060131b8018008391f050103f17130cd3c1818103f09380a0003af010238080180030140010308047c030140100202040c70030108200202041c60370400,482) else (if page<31 then (0x2f30ff01c044040501c03f05030501ff030204040402a42619070208060331ac01c03f030502b126190a040426019a26190703071008023001c00f09180f11010f090201fd3f0502110960070132f1401f5e04016426019a1f071909070401c03f0603081506022f309b642601a910072a070e5b0b0133cb01032f6f32af0303019d5a2fdd01f908050202a42619070a15060302a5251905020a100502590a012f9f02b13f092705020220280303019d3091180e01b20e110f11090333bd01042e338f0818040207029d071f19071a070330f301f9262002180f070207110e0217071f0a51090133ae1810085005010e3011010906120702221d030e100109084e0901019d30a901c02e1109060331ad01d00a0e040501c02619070307070306180a0201b40101f62ecf02df2907114809011f031d0a071111070802019d31d1180e200a0709180903019d2f8602cb0f0907070a2007180901470e011f071909082a060240200b460401019d2fd502023801c003041f021e020711263a100132a7102831040101ff03020c30050131d80712382105031f090f08030e1f0a27090201ff03021c20050132ff3f091007361b070105650214040131d8074a0f122718084009000180010102043c0301040c300301019d329b096c040230a103a202660402023e023f040001fe01050408050201fe010c0530050101fe01050418050201fe01050c040301fe0109030401ff0207030401ff05040810050201fe0105130920060101fe010504150a060201fe0111150219060101ff09051012113e0700,577) else (0x18060100c030306070132d36710402910010e05090101e01008070302440700038a01800201028f33c90e6f040203060a0937284007015b34b60864023e060103105f04040202023c030135ab027b030334a50477030335b2050c101d031d0713100a02020e0202040c30030102e930a303a310121e27070103d931d95047040235ab027b030335d80677200402021e0202041c02021010020232f330660520050134b2101769040201b630a102db180f30391f080101fc03030618050201fc0309081005020389030b06060a060201ff031504051b060101ff0c0c0a1a0501318a0180083804023384500828122e170701318a0180082f040334cc03190c040201ff110b050714060103880c11030d13060135af0197020401ff180414040201ff0903150f050201af4d030923040c07012d32ab335301ff0513095710250b0c012f8502b30180400f08060134b21001800303018830cf02db183f39060310482810180741070033ac0102338301022d338102022f32ff0202019d3291020231fb0180020131b7057b030133ac067a03012fac02b3102009050301c03f020601df20030204087007013302d8272304023c0e020232fd400869040101c03f03020405030c0c091b070218070201c03f030e0403019d309101c0013e05055d01c0112e040502a4261909081060400800,496)))) else (if page<34 then (if page<33 then (0x32f41002032f34b0084061050131c601b31b270960060132f91b3203021b10225e040134c601043393010432f41f020409160140040232ef07110e020837070234a9010533a1063c1e0402338e410751040131a50401d10b10123e070231dc01e107031e40060101b530bd02d8082722060231a701e00e0a37050302d13281190e101206022f32fc090e22081007080a3f0b0102db160140272a060140370228040101f80105020703021c050101b530bd02d631180a2718080101f807020412060103020c060132b601e0031c0405018a308d02d0072a10050a03063c0b0201e0100f030204480700018001011001020801020220020104a018020120010208010202100201602002021010080301018004040301100e02022d328402a70806425707031801030801030e0a06050403020602470400018060100e010504460800018001012d31f102bc0324293b240801100102080102042002010f0c041104012d595b31a501d7091051080331a701cf0809110a463208022001020801020410020110100202100c020218080202080404030101e01008040345060044019c100f03061c100f09440b00,427) else (0x1f00c03030101f00e014b040001f92fae01d61a0f033e160214124a0c0001800101303147030101e333d7020332f5010431d90801870302019d31d9503f040234aa50221d040233cf06027e0905022d35b0020333fe010333cf010432f50187020335b101040393010434a9060180030401e3339836010820060108021e030108041c030130fc02d813483f050233d4130186030335bf010434e801045b34e60204348e010433cf0197020434da3037070110060101e301f6328029040301e301f6329019500f060108020e030132c6681810300f06030804020233e9630c19030c060101e32c339b1f070a37133509021b02cc02018c04031b02d1018903031b03cc020c04031b03d1092004021b02d1019903032d31ab01f0010e09384f080333c80e0109382a2507031b03cc021c040332c51b03cd021b0503101002021001030808080301200103100206030120010310040202020204490400018934a8080801a1050132f61f01019104015b3587020233d2010233a701022f33a50180030134a906122a040232f91b2103021b10116f040135c1010301b530bd02c74061480600,420)) else (if page<35 then (0x20c090a0f0247384e0900039a01021c01030c040180030120010310087803011040020208384003010c0420030110010304081803011010020234e8010333af01fc0f0c295b06031c0410030133cd019f030d04015b34e60407090501200103040808030131d501e0100f4101162008021010040301018060031c03060907022001031002024d0400181b02cc0201b10501181b02d101ae04012d30b502ec09200185060133fa010233d101022d33cf0180030102bd010802b510020a02010978080132ad1802e50838050232ad1802e510307506012d30b54202a40f091f0f0a640a0101eb0509010b0c0201070c1d510c0101e7090c0309171c45080130023e018c0311030409020d3d0c0202b510020d0918100c44090102c110020a020141070201e0100c03033e060202c40808020607060402850808080403053c08020201de10020d050401e0100c0309050301e01c020601f00c0303063806022d339b0318090c070d080301f1030c15080403050c30400b0102c4040c020d0405330803090f09020a03041907180a0b023201ae0b070d031009160a02083b0d0132ad181b03cd040301e32d30b51b02fa401302300901181b03d103021803866603022d30b51b02cb1f09170a18180d2e0c0101f00c03091805011802ec019a1404012d33ba100183040233fa010433cd027e024c050001800101181b02d1018d224b0600,515) else (if page<36 then (0x3930104180402621805030c020a030333e70180060402540600018001015b339f0204770501028009480302318c0280090f3905020280010501f010093f09050207180917091010070302b1070810091e02100808083f0c0110021e030102021c030110080202040418030133a3046703021b02d10189030331d501e0100f411706031001030386660910100501028f2f02a42de31b02cd020261101809080f0e0104a0010220020e03012004020202020c0301046810010e160a07012008020202060202040408030101d7181003020351070001f00f0302041806010180601f0302040850080003af010210100180030110047c0301100878030120404003010e0220030110010302081803011e021003012001030208080301601e020210100202020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e0105047807016301e007090e0141070231f801072d31cd01e0100e0a060301e0100e0109050301e0100f030501e01e020601f00e01050438060202ab0e0a080f05041820090202a6100e060407050428100a0202af10040b093503400801018633a320080711080722090201e0100e014602394e0800,438) else (0x200404030101b533a567070159060034f2010101800101039a5a020101892e3483100641060230fc02db1006063b42070102ea0c3d03025b30fc02f101103106025b349f0203180731030302f62d104104011c01010810100301180741370a05011e020803010401011e0102060257030001e333cf01a20301349c01022d33f101800301028f33d27926040135e818361c04015a2d33cf6b040756070001800101082002011e01011010020103db2eea02e508081150111e09022eea0286443c501001021c0c0a0118010233cb0c573804031c040803010601011c01020404020102550200349e01022d33f502022d33f301800301070c0312040101e134e411030103940104038d071110040134ef01022e2d30fc03a304045b30fc02f132103e060701359c01022d34f10202348101032f33d4019d0302349e01042f33f1027e04022f31ff01e007090b044101310a0235c601035b34ed020333d710473f040331c202c419212d050303a6010403a30104039e0104039b01040397180402540500,386))))))) else (if page<56 then (if page<46 then (if page<41 then (if page<39 then (if page<38 then (0x11e0a073705042801045b01f731de0110212707045b31e701f00f09040407090f090d02080a0f0201b430bf02bf170a074107030b3d4801980e11070a161a0502110d031f05020307160a10050a0901270d0134c20103135a020234b13009082a050234b1130617210f0b070234c80a0719071a070226090118039a4d021d050135ab0d12090803111c241c0a0130e31b6b01e003250830261a0a0134c2010333e76d020234f0066713040132eb0e32510402319902be1811380a17070201ff03020c040233de096e02106006000180010104041803012d01cb30c001bf041d100f090126025f0d0001e901fe01050c050201fe0105040810060101fe010504050a095e080001800101181b02d1018d0402020e10030131a101fc0318295b060234cc0103041c0403012d03d92f8502cd02019b06032002025d040035af7c06030301fc03030e10050132ee080877110b025c08002d34ee02012f850102432eac03f0030130a302da40084e05012eef02ea20204605012eef03ad024104012eef02ea4003032eef038a20083e050131d940103604012eef1a02e120100f09012c09011801012eac03a3102716050135af7c0f0c0a5b06002d31a803f10301349d01022d349b02022d349901800301349501042f3493067a065a060001800101381850030102d030ff60030301862f01b331f2040430a403833037080501200206590400,516) else (0x33d01f0179040101e01f020603011107030204087009011802e702316c05015b33ed0110040202e7021c10086906010810170960050134a30711070302040819570a013801032117184904015832f6110e02171948080101e01f03020438060201e01f03020c0503019a020b1109050401e01f0306040401e01f05030501ff0302040805031801e00711070a060401e01f050507050331e901e00127040430070201e01f03060b2d0602030319090305141c40090131e901e02803065b31e701e01f040702b00e1109040430070302b00e1103060b060402b00e1109010a2d013f09010201fd050705020529023e0a0131e901e01f0908012f070301e00f10090b2d060301e01f090b0429033d08015b31e746019a031c06090199030b11070204041609040196019a0e1104050b07050196019a0e1107020803080546019a1f090902131a05090201e01f0306083306030603040a0707020404181b023b0d0103ab2eac02f203035b33ed020433ce1f0140040234c8011030040202b0030418070208070401e0031c0c053006030c10090b2d0739070102a80e1109040430093709011503020401070a260a360a0101e007180c040501e01f0903082d0f3108011f03020c121e0109082e0a011f0302043807030e28090133e7010433ce07121f040307020f19073a060238182203020711070c05071118080302b00f0907090f19101909025b33ca2304120c180704020b1111071217071209025b319702c80e1138060301a001901f090f19100f080302d131e017110f1f06045b33d617110f0a1507045b33d6100711200e0a0a27600b00,595)) else (if page<40 then (0xe020803010e0102060267030001e333d4018d030134e601022d34bd02022d34bb020233e3010201e333e1018003012d32ab01ff101117500407660a000180010101e333de40440401081002010e01010801020c040803010c01020404020102650200339e420183030134e801022d34bf02022d34bd018003012d34b640310a0e060135e601022d35bd02022d35bb020234e301023489010231d90192020234dd010333d4018d020234bd01042f34bb027e040233ce1f014033050235b1010303a6010303a20103039f0103039b01030397010303930c02025d34b10c740a0264070031c20198020102ea0180020102bd019d31d33e18103707013019182f040132ba20020132ac018018281f050102021c030102e9019d329118370502280102020e0202040c1061040034c001023497010233e901025b33e70202338f010230fc02d318030234af010333d41302025b34dd120180040133950179600400,351) else (0x34b1094037720500018001012e01b42eef02bb170719490a150a0135ad027b10040131a802a50302050e640f080102020c710400358a010234e101025b01032f34df02022f34dd020234b30102018901035b34b1020201e30103018833d7020234a90802022d358b0203018934af0203018833d502018004015b34ba79030134af020a0274050131c21f0169040135c1010335b1010433ce1002035d31f102be094005025c31d701f00e061c200739090102ff30cf091006200a070907290b0131bb1b02ca0927103021080135ba6020030101e3329f01f00f180a170701018934b1020333cf087e030234b10977030233d70a0272040234ce0f314f040231ff01d8081003050741011502700c000180010102040c030133d40240160402020e026f04000180010104020e0301040c046d040033d108018703010180010102bd32fd020335b20104019c31d908285f050135b20848030235b20104019d31d93003032e01e033ac03040328203f040131d908483609050132fa2b57030231d602d30828071040070202d12f8502d3080f084028080901100404690400018001010c010133d901800903010808670300,431))) else (if page<43 then (if page<42 then (0x1c020100f040201c02018030301c030020401e010080703050132fc0a2e0208072102018609000180010106083a0e280181060001807f020035ad01022d35ab0180030132c51b6b01e0031c090830227e0b0001800101181b02ff4d040201ff413b03021b02da20401205021b01bb01b6110f0a100f0a08027d0c0035af01022d35ad0180030133af01fc0d261140060133af01fc0d1244050231a22901fc1f0704023721090135ab027e030232ad181b02ff4e05025b31cf01f807110e02203a09022d32f902b707310a0e2b027c0a0003840102020202022d35ab02010180050135aa06020876050135aa060218040235aa060a1066050135aa060238040235aa061a204605017c02027b04001b02da1010570501181b02ff52040101fc03020401fe01212040050103852d133f04011b02da2040177a060001807702000180010104020675040035db010135ad010134ff010134d6010101e301025b01022d34d4020133fc0101018001012f34bb027104012e35a2670301349e01032f33f1026104010801010401010273020001e134d5020101b633cf01860301358d01022d358b02023585060180720400,430) else (0x1c038020512170906010606030703021a040803020c0e021e060633ca04180704021a1a080502d7021e021805021108026701d50209100e190910090302ce062307090e060201e11707050c05022eea1b516a018f10303008031b02b2040105021a0f1102250b032f851a02e10f111f0603018d01c003130a07021608032f851a02e1200405019f22020601af121f03052f8501bb01c0031d0505018d0401cb040d0505019d30c101c0030c070a07056a01e13f090406019d2f8602cb260a0f070208100f0b030401dc010f0405019d30c10401d20a040c040b090301c8070a160a150604309a02b31007201a0605272a1c45019808020617041c03170d0502ca01090287010901ff010901e70a16030702d70a0f070a1006050a01b60a20030d050a080301b709013e08050302ca2117190404029f3807050418080509090212200601060b060302b61e1221080606020b0c2f0703041d070301af122f0f0404030c091803130a130c05040101870d0033e6010133b8010131c2010103ab010103a7010103a30101039f0101039b010103970101028d31ba071110050333c707110e0220060233c7070819011f32070135aa01020c0918202a08012eef039d022604012eef02da400804023386270406070723070101c038060121050102cb26190908101a070101c02018071105012ef002cb2619091806031c110803052d34da120707090f07022eef02d91a2f0907080b080101c020100f0901860600,543)) else (if page<44 then (0x2b30806015e05023e0102202002021e010201c0201e01160502300103101002020e0102380103180103080802020602020101a0040d100f050301b40d1003052f01b1040c010e060301b7010801a70a040c040b06030401dc040c010608070302b70718030531de0198110e04051302ab0a07070a06042d2f2d31ff01e01006050198070e0c040501895a319702bf17050631a701e0020702be0a0e020807060331a701e007090b050431a701e0020731ff01d010100803060401e01009020441060231a701e010030602be0a0e020b04033e080201990711100f11300702010e0a0f08071928080201a701092e020f06037501af020f31050401c0032e0e04030f01a007420404019107113804040199072128040407050c0e021e060501910e0121160a0604019f013903052d32fb020732a101c0020601cf010732fb0108018801b60207019f0a3003050289010730a901087901c0020701b101070f0302042e050630a901b7280f0208072108022f8501b301c0172805030199070729111f06035b32af019f1f3a050402ac07180238050401b70a020501c00137030401cf0108019f1802201805045b32af01b707231707110101870a00,442) else (if page<45 then (0x1a8202307070709010e0902028809100f19130603019f1034100403141104080703090703019f241d0305043401ac0c04040719100904018d01d603070907030c080201b60d040f0a10060434a60b0110072011070534a30e01100720060702ca0109019d31d40c0907070a160a0709050a0d0202b70711071130060332900104380104170104280103201d020402cb0c19052205035b319602d00702201f070331cf030e1008021e011e090301af121f17040301f72ff001f00f09010e18090f0a0302ac2237030402d90820030509100f11081006045b34b01702200f060502e120070305019101a41b041d030409070903100f39030412200703040b1d100106050302d90804200c040307030819010e0f1f060432fb11060a16110e070401830201be140c030e090502080b0201a71a090633050a07012001d00f090107140517200a020a080602080709081a020309090d0138010220200202180102300103101002020801023e010301c03f0504250503340201f00d09020115160a1f0b031e01030e0103080705040705030208090101bd031d0a18050301c02007170111060201af1819100404330c0a0e090f06032f8502d9220315080a060806200b050703050307080102da10030617210604019f1031030501c020020501af121f030501af18191004041c140c0309040f07030c140c10030903050501870a00,512) else (0x2b81f1108071f060307180a070f1a050212090130010220200202100102380103180802023e01031e01030602100301029e091e0108390602029e270108182106020711010f1a07060401b718290601051c070201b001c33c03044902b7022d0e130602029e41070e040f060201c0200f0f040401c801f90e01090601090802060204111f050302d3061a1e0106030f080107070a1f121e06030185019f07183a050401c02018030401e10e0907040301d007021e021d02050d090101e010070701053907022d2f2d31ff01d70910070402be0117020f050301e010090604030401ec0405030338070201e01906053305020705030a0f020d191f090202aa0e3a080403029e18290e011e0602081c0c2004035b32f901b7390f050301b709310e040301c0013703042f8502d91118040531e807090f1905045b32f901c030040501b60a2e020807060301f10a0418040202ac03300f09050301b7093f0315050201f00807030213060238019f09100f050501c1010610090603052f8501bb01c304191006036001900f09073106056001900f091820030d0803190f20030402cb260a0f07050501e7040311040404060e03042d34c0020807090f1904050a072003040a07090f090201bd0a160a18050301af1120070a0503019f1e2a030501c0200717010e0a01870800,491))))) else (if page<51 then (if page<48 then (if page<47 then (0x1c0350a050c07060201c00f110717011807010c10030503042c1608012d31f00c08029d010f070b06010707090f090d14120101a31e0204040d11030402a718070e040302be0117030502be0a0e0a040431a701e00e020807060301e00712060403110c070804300602029e1e0a0e12050330c302c4111c041e06022f8502d901090738060302c910111e040333952011030302c9010602bd01061001b010210e05032d32fb01c03804042f8502d9011031050402c9070829040432a101df19030401c031020525021a06010707070301f107030410050201c03807050c0d06026001980711103806030185019f071804360603019f24020407111335040330b8019f19170404018733c7071f020f060401c10e290303019708043d040402a507113004040a0e0208071106041c0c110c180503019f30020501b718020501c00f1217040301b0071831040402bd01061001b010030501b70107019801a618022f050401c0210e030402b30141030502c9010602bd01061001b038030502cd01061001c0020601a618022804051001db0d03050a0e111108050502fa010602ee010602e50106380707070907060201b7182a030312061a10060502030e10010e0f1f021201870a00,456) else (0x60240030101e0100807053d060133e820020234b11a17030201895a33d70f19073a07010711030d080304113109010711070a0818060202a40b071e12050202aa110601210f30070101cf10190601052b070102b00f09030d08071929090102af050901211728070101b70a040c040b060300083199010701b530bd02d602080720070231f3018801b61a0807060408070d0b04110603018801b629020f0f06024f01b0220e12050302b1070831040402b8081021090e060202d22f8502da10181808070201a80705020a020e2808031f0208071905032001c018070514060301c02b0d030301c0032d03042d32fb02062d32f901df0305019f29020501c31c020534b11804020b050534b118020807050531f302b30b0a0e020b041109045401a803180407030c0c0920040604019d2fa1018801a80e012116080502d231df180208070f0208090301c107073b04040a0e0208071206047501a9172a07070707022d32f901b7390b042207013488010333d038020334aa0731030307020f19071921070120010230100202380103080802023e01030e0103060220030102ba0509011829060202ba0503071e23060202b10e0a1e12110602080d100f2005032d32f901df030501af3002050a0e0208071907031f090101c0300807051d0601029d070305090107080120161a0c0102ba15090111271801870800,507)) else (if page<49 then (0x3110d2807031e070101c030080705050201c0300f030401f0080703021c060101d9080106050913070101ff0a0e0a07032d070231d501b3019f5904032f8501a201b00752050301e3028d432ec7080190019f302909032f850107028f432eac01b301c00505432eac2302b61a2018070332b101be022117050302c9102f090711060102c9102f030502c42807030d050334ff0d1241040401c0380204180708042907030e08012e309902b13311070510080201c020180705050201c0201f030401e0180703020c060101d70910030501e007090f033506022fd81b2702a303050817201a0a03019101ac142803050f070201c3041910030c0602018d01b60a0f070a150703308d02d70a200405018d01b60a160406018d019f17110f0a10050a09020283111e0f0109060302d7021e2103050907010801d80808080a050336080a01019f1031030501c00106020b01091820060501c31d10030401980401a403101904060207090f0c0301c1021d13040401c1022d030530f92d031d030d030c08030401dc040c040b060301d6070d130a1506040401af2d040c050a0306090101c020100f04031907100502050305080201c001060f050418201f060401c030020501e0100f03042c0b05030c0504281007030505040c141c03090303020401880a001002a705090106090108480a0101eb0e0a06010707070201d709030d0b050301e0070c080442060110100202180103080802021e01030e024001870400,545) else (if page<50 then (0x4020e03010206080301043c0202201c0202300103100c020202bf0409131112050504090101c0201c030201c0300c030401400103200103100202018d040001e0100c030306380701030c090c0c200321080102c5010602c0010602bd010602b8010602b5010602b0300c030918060101e10311103c050301bb0c020501c007191c040302c510200c030d0311080101c01b24040d0501019f1c41030401c0201c030908060101c020100f0302018c070008043c0301380820030108041c03012010020238081003010838020220010308180202300103100808030102b30806011f2018070201c020100807050120040401890400328101d10f100305074108010401d10b100f050301cf14100c04030198071a030501e010020502cb18070302040807033e0a0101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e30070130a101a301b7093f0502061b0f030401b71a0807031d060202a5071110280503319601e7040d040331c401c02e0a04032d32f901c00305018801b60a31040401c50106019f2912070721060101a7013711040301c03807031e01880600,426) else (0x4d01df040d0f05040a0e0109160c0102ea32f91b3711050101c0201f03020c060101f0100908181f060201f1181817090709070101c0201f09040231965101e00707010a06090810060207090808110201c03f020501e01f03020408019007001e0240030110043c03014001021001020220020101c01f110f051d060101fe01091b040220010302040c0301040408030120200202201e0202319601f0080718050230010310100202300103100e02030101c020100e01018f060001b001e0100f040401b001e01e030501b001f0020601e0100e01050438070102b510290e012106014e02b20e0a080f050418200a0102c3010602be010602bb010602b6010602af30020502b80a290e010918070130cf02c60e200310060201c02002050183019f0d1e1605051f03020408121e0704019f1e2a17010908070101920401a811071c041f020301070c0101c0031d030d0f0602141d0b080c050202f404030904030803018e0900101002020c044003012001031001030408020202063803014001021001020420020108180201201010030101c020100f040101bb0c2406040240010320010302b13c060510020e018d0800,434)))) else (if page<53 then (if page<52 then (0x30a31a02f0070920060101f0030c091b1d1f070140021e030140041c030101ff090310251b0601319802c92718040231c401c02e11040201e130be02e80f020f06027901e702080e05026f32a00203400103100103019d329702043281010402f7090803020206020202a430200303040418030131ef0103433196400302103002022f850104432eac038a030320200202201010030101d009100305029107090f19100f070140010320020e030102c03c03090705024001032004020201c708111c030c060101b90720030401c019071906050201e007110f0a10060332fb1106110f1109050a09011018020232fa0a0806020f2007032f8502f32708040330200410040201fb04030d040240010301c0201908040202d9211707040202060202019f303003030404020202b81f021e1f050332fa1206020f0f11090502080b0130cf02c60e0f0e031305080101bb14111f090301910700369801013590010101e0100f03023c060101e0100f05040301e01f020501f00f0302043806010501022b010101c0300f03021c06013019020201c0300f09040201f00f0302041801900700,419) else (0x80202019504000402a90205070a020202420a0102a4180d030402bc0409030839060102ad130c030402b02503080435060102bc010602b9010602b4010602b1010602ad18040311300601030c190308040d28080102a10303152905040402c70904031904061e090102b8142904060915070102b937020502cb040218040c0414080102bd010602b8010602b4010602b1010602ad3804060e10060102a1030c190309042b080201bb14200d0309060102d90f121e040207052b29040302cd1721030301ab110722040402d9010502d5010501e9010501c5201807040202d70217071f050302d007021e021d0205080101c02018070302019407001b02cc020c04031b02d1092004021b02d1190303101040030120010310023e03012001031004020202023c030102ee050a1008053b07011b02cc022c04031b02d1290303200103100802020206020204043803016b46019a01021c090808035b30fc6b46019a031c09040416290c0132cd0103018731ca4003022020020230a1010401f72eac038a030330100202019d31e0020402c0010402b337020333ab0104019d329007092001910600,423)) else (if page<54 then (0x1b90720030401c019071906050202d7021e11040430d60117021e0a0709050201990b0001e0180703023c060101e018020401e5130711040202bf020407030e060201e01f020501f80703020c30060133ac2802015b01f72f8502f52e10060102be37040606040c070202ae37041408050201c0201f0302040198070020010208010202400201103002012001030204040301201e020238080202180602030101a33d1806010197060002ba010602b7010602b2010602af010602aa010602a71806011105020703040a0a0402040e300a0102a41b0601110f210701050901060901082908024201b607031e1a07070302aa35020502c3040216060111070201c0380601050c100701071101060a38090701029f08160801090828080202a7050901070801112008080b0102b7031807112d060201b70c020501c0031d1807050202cb2817032104030196080060010101fc03031e470501044002012801012401011e01011001013808020140010304020603013c01022001dc030a13060e3308020404020102c841020302dd010402d9010402d4010402d1010402cd38040301950500,420) else (if page<55 then (0x31d101f807050c050302b007070a0e050230f701f80f0b0c41060133f92002021808020233d001045b33ce1f030302b7010502ac0718030333ce0916030334bf01045b010533e6010402ab1107030333d710060140050101f807050c10050201ff030e030d3f060120010308023e030120010308043c030102a4180d0308340601338e18020231f302b00707181106022d33ee020320010301b5339301100402020e020202cb09070303040c020202ab28020402af010602a81d07080430060102ad180403112b0601202802014001020820020101f807051d2005020201023801f807111f11011e08012d319602c9010f2f060210010232ef07090f072908070202c9100f190710060101c03f0302040f060102af28020602cc041904060e0b070131ef400202083802022f85038a2008040102bc1d38030202bd10080729050202cd1b1d030207031e031d18060202d90f12170402018b01c02602171110070202b4100f19040430d60a0e021e0a0709070901400206030134a604184404024004020202d9010501e920180304050131d708100c1b1f0201990800,412) else (0x1e01e01050c050201e01f050408300601232001de01051a06040216200b0101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440030101fc030c0c093f060133e8040739040101fc0303250402200103040838030101fc030c0c18050220010304100202080830030102b11c0308042c060102b41c03080927060140010204200201100102030c0918031d0310080102a4301d0309070601202004030160019c0328280d03070103ac02019d030001e01c03030e050201e01f020501fc0303060830060102a83c03030915060102a53c03030e100601432eac03ad02019c05006d01fe020301fc020160040101e10102041107093d08015b33ea04033b050133ec07112a040131cd0401fb04111f0826080101e01e01110f24060140010201fc030918210502040102022002010818020102de0e0511040101b907190719060601202002023e01031e02040301202002022d01fc03090341030907090201fc030a52040301fc0309084b05033c01031c0402030101fc030908300502019f5d020301c0201c0201019b0600019a010001f80703021348060101895a33d7030333cf08020333d403104701990500,444)))))) else (if page<65 then (if page<60 then (if page<58 then (if page<57 then (0x2cd010402c8010402bd380403040140010308020201a5040002ad030c030402ad0804031805030804030d08030425080102bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c1808011302a4020308040e1112130a0102b8050307170a130d080102b81138030301c0012f01070705070101c0300807030201a4070035b752020120023e030102023c030120100202040c3003012f850104432eac02ea0303202020030140021e01a104006b46019a01021c09081609025b31e746019a1f090803040f0a0202ab0830071a0501018b01c31c2003060602018b01c03f060318060102d2070a07071905020a0902018b01c1023c0404018b01c31c20090503018b01c33c03060503018b01c03f05040503018b01ff0603040302b1211e070208060201c11e2005050710070121171803024e01fd3f05130502018b01c31c2011070901a008001e02400301200103020838030102a20d130b35050120010302100202080830030101e0050217012806013e0220030103901c02014001030208180301018b01c03f050408110701400103021002020808100301019d329002130d0501202002019f040001e01e01050438019e0700,451) else (0x1e130be02e8030401cf29020415031804110503080403210404150318090c0806022d32aa028011270a07070801010e09181908060240020603014004020201c001300703040601072d01f00f0504012d0e0301a90b005b5b32f5232c050101f008020401f5030721040201f80703021c20060101c030050a09050101c0300f03020401a8070002400201380810030140010210010202080201300e0202380103080802020806020202e30e0302040101b709300e040201c03008060101a7060002ba010602b6010602b3010602af010602a708060121050202a7040406041e06020a05050401180207200901070302020406041e0e120a0102b1170118090f11070102a3030e1028050302c91f19030302b30a022e0807060201cf2e02080205060201b70930030401b70a2f0b040301a6070034fb01015001010801020440020101fc03111037050102bc09040330050120010201f00c020301f804032004011801011401010e010102b82b0c090401400102380102040802013c01020404020102bf010302b4450301a50400,398)) else (if page<59 then (0x8010334b1010840040110010308023e030110010308043c030102bf0809073005012d32ab01f8010621060202b001050191071011040201ff03020c040301ff060b10040201fd07130e040231d101f82603030f04029d071f050331d101f807110e022f070131d101f80721012e06012d34b8020331e8010310010302ba010402ab09020308200202021e0202041c020201ff03021318050231c401b7111704025a30a402cb070817110702318e01f90e0208050301f91001070720060102a80c0c030302bc080403211b06010830020218200202211718030130be02c0280f11050133b301024001020810020102b007070a0707022008020804030d0b04110f080102b007071a21050202c9031c0303080403180412060202b1060502310a060202b1070831090502020e020132cd01036f31e002032f851a02c040040230100202019d31e0020402bb010402ac370203019d3290020402e307090804012e308d02c91f040302be1e020307240c03032e32cc1804020b06032d31fc02cd030502bd0106028910080704030f0c1804190701a90700,406) else (0x40010302080803013e01020e0201af030001f00e010938050101f00e0121040201f00f020401fe01091820050133ab0103019d3290040f04012101fd02090315200e080101c03e0105040801ae07006f32d202010c0440030101fc0303150402100103040838030101a90315031028060101f00f030618230601100103042002020818200301400102300102041002010e01013c010201ff0418052b05020c04020132b301f0010d010918070401f00f0c15071906020703050c1518080308010201ad020001fc03090731050101f00c0321040201f00f020401fc03091820050102a1030a033405021001ec03030109072d100901019d3290020402e3010402e002080b04011a02b1112e050408040801339001026f32a3020201f72eac039d03022f851a0383030233b20103019d3297020302f7010302f2010302ef010302ea010302e7010302e30c0201ac040002b0070302024906012d34ba02025b34aa100302018934af020334aa010402b7010402a4070903025b01042d34b0084001a90500,387))) else (if page<62 then (if page<61 then (0x2f7010302f2010302ee010302eb010302e3040301b3040010023e030102023c0301100838030110200202041c20030140020e030102020c03010201fd020403053302010a0a0101c03e0105040501b1070001f00f03020438060101f10608050537060101f00f03021c050230ce01f1020c040402aa010732b301f1020b0109060301f00f0306040301f00f020501f10e05030401ff03020418050201f00f020501f906050517050201f00f0309150502070305050410060306080a0f080502020b01090e04020420090101f00f0504191f060101f00f03061b050201f3010601f0030c030532b301f0010d01090714080202b0010732b301f00e010919060301ff05040118050301f007080c16050301e331d701f00f091801021d090101f00f0a1806050201f00f0c18041906012801c80f090304090f03160a01030c0903090c0c14080101090503060a0e120e0901030c0903090c140c080101a90e01090714060313029d020801c107070121050413029d0e01091806042d01f00f09011703070302a40f09190213060213029d0e0124050432862d01f00e01091b040f0a0a0102b31020090801b006000e0240030110010302083803011001030220020208182003013001023e021003010c01af0200,467) else (0x1e1010601c9010601c1010601a90702055b31cf01f8010611060402b0010731fe02a507070a0e060330bf010802b007110305019907070a07070220080101f807050c11050202b0071110011f060102b007110707041e070101f807031e031d0601319702b026030502b0071f0202021c070101f807062a040201f107070c05050301f807140418050202b70302021805030f04029d07110e11070202b00705021a0f060201e331cf01f807180a0e070202a5071f04020b11070134a3030309190b110401b8090006024003012501f9060502013a0701080103021030030102a4021303022501f8030411042d070132ab01f8071110050201f906051309050202b0010631d101f807110e02210701080103022002021010020201f80705130a050201ff050c100120060102130a061d0501329601b10721040302b007120f0f12060102a60e0901210f060101fb04030e270a0601083802023e0208030101fe0105011b05030501050c07032007080132a701fd02060635010408014001020802020101f80711040c20060202b707111808090101b7080003b1010101f503070e33050101f806011130050101ff081029040101f8060121040201f80711102001b606004201014001012501f8070315072707010a01b30200,473)) else (if page<63 then (0x380101021e2003013c04020140020201bd040001fc0303060830060101fc0303090c050201fc03030e0729060101fc03030618050201fc0309030401ff03060810050201fc030c0c040301fc03140409050201ff040d0b0520060101fc030319040301ff0301180c19060101fc03180414050201fc0318090f1106011401eb0a0a0d03110c01bc0900338301012f85010201f70103432eac0390030101fc0102110729060201fc01022107190101bb08002d2ff40391030101f903031e23050101fc0201212005012d01f00f020205011703130a015101f90802160a06080f090131c20830030201f9060a1719050201ce02110e02170707014f02b5070810021e0201ba09003c0101020e300301021e02021010200301380802010401b9020001e3319702b00a020306022501f8070302020139080101f80703020c050201f807060b30050101f107050c040401a907020601ac04070a070722070102b0071107070121070101f80703021c050233b2010532ab010531cf01f80d1b040202a5070204319902b10608040332a601fd0c031905022d2f2d31cf01f807060431d101f8010611050301f80705030401ff03020c040301e10106070a050331d101f8070a0710060201f80711030d050202a50713020c050201e80810090402042501f807110e022001b80900,490) else (if page<64 then (0x3201c607210208060101c7090002fe0703040a0709010701090b0101b001e0100e010504070101d709030d0b040301c608001001020801020420020120010208010204100201181b02d1290c0501100802021c0408030101e00711030201e010080704012002060301100c0202180103080103040404030101e0100c030201db1d020301e018020301f0080403040120010308020201c5040001e0010f01070705070101e0100807030201c4070002023c0301020602020404380301020e0202040c02020808300301021e0202041c020208180202101020030101ff040d030301fc030908101b060101fb04031e040201fb04111004025b31cf01f906110e0217080101ff040810040301fc031804140c01c1070001ff0302040830060101ff03020418050201ff03020c102001c0070002043c030102f00102020802020404380301040c0202080830030102200202041c02021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe01090810200601010501030e0a061a01be090004023e01bd0400,404) else (0x10020201cd0400181b02cc02310501181b02d12e040101f00c03041d050101e01c0303060801cc0700101004030101f00c030301101002030101f00e0101cb040001895a33de03022d34a8020301e333ce10030234aa010402b7010402b0070903025b01042d34b00203015a33d6030331e0010308010302be010820040110010308021e030110010308041c030101ff030510180501101002021808020233d001045b33ce1f030302b7010502ac010502a40718030330fc02ea070110050120010308020e030120010308040c03011b02cc020c200502081802021b02d119030310100202100103080808030120010310020603012001031004020202020401c9040001f0080703021c060101e005130711050101e0180703020c060101e0100f03020401c8070001f80601300401100102080102022002012001020801020210020110100202100e0202080602030101e01008060101c70600,346))))) else (if page<70 then (if page<67 then (if page<66 then (0x1c040803011c010218080202040402010201d5020002a20d11020b050102b11805060401349c01022d33f1020234c6010333ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c03010206020204041803011b02d1091010050103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f0302041806016b01e01f0302040801d008000e02200301100103020818030101fe010c02101206011e021003012001030208080301021e020210100202020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c04200301100103040818030101ff030910140501101002021c0410030101fc030309150f06012001030408020202a103180d03080601041c020210100202100103040c04030101f0030c09040401f00f05040118060220020201cd0400,343) else (0x34b10103018934af020302be010302ba010302b7010302b3010302ab0c0201e4040002021c0301020602020404180301020e0202040c020208081001e1040031c219020101ff030204081001e0070002041c0301020802020404180301039001020808100301021e0201df040001fe0105040810060131cb01ff0501080d0601de080004021e030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090001db010030f201fd07030e070701da080008021e030108041c030108100202040c100301081808030120040202020204030133d001045b33ce18030302b7010502ac010502a40711070101d9060001f807030e10050101e1030301110c0401d8080006022003011c0101080103021010030101f8071101060a06011801021e020803011e010218080202060201d703002d33f3020101f806010e13050101f806011110050102b7041b0401d60500080102042002011e0101101001d50300,367)) else (if page<68 then (0x2f3583020134ab0101018934a902015b5b33cf030103ac31d901f80300020404030102060201f7040004020603010404020108020201f5040035b501013589010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f3020001b633cf0601f2040002020c03010206020204040801f1040002040c030104040801ef040004020e0301040c04030110020201ed040008020e030108040c03015b34aa02032d34a8020301e333ce02030808020234aa010402b707010801e9050006021003010c01010801020e020803010e010208080202060201e70300080102041002010e01010c040803010c010208080202040402010201e5020002a608020234a40d01020b050134e601022d34bd02025b01032d34bb020201e333e102023389010233cf120201e40400,314) else (if page<69 then (0x1e4010101df010101db02a9020001f2010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e302a1020035b8010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101fc010101f7028d020002020401f9040035b00101358701012d358501f80300,284) else (0x1b7010101b4010101af010101ab010101a7010101a302e1020001a602df020001bb010101b3010101ac02dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb02d102003588010101c9010101c6010101c2010101bd010101b602cf0200358a010101cb010101c4010101bf010101bc02cd020001cd010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ca010101c6010101c1010101be02c7020001d002c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001c602bf020035a0010101ce02b7020001d7010101d302b1020035ae010101f0010101eb010101e802a90200,288)))) else (if page<72 then (if page<71 then (0x1890101018601010182039b02000198010101940101018f0101018c010101870101018303990200018e010101890397020001a00101019c01010198010101930101018f0101018b0391020001a201010195010101910101018e038f020001a40101019c0101019701010194038d020001a8010101a4010101930389020001930101018f010101870381020034d801010199010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c02fd02000195010101910101018a02fb020001910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f10200019602ef020001ab010101a40101019c0101019702ed020001af010101a8010101a402e9020034f602e10200,290) else (0x6701016401016001015c01015701015303c902006901015603c702006b01016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016b03b102000188010101830101018001017c01017701017303a90200018a0101018501017e01017603a7020001900101018c0101018301017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d039b0200,240)) else (if page<73 then (0x2f01012c01012701012303f902003901013501012e01012603f702003f01013b01013801013301012f01012b03f102004101013d01013501012e03ef02004301013701013401012f03ed02004701014301014001013c01013303e902004f01014c01014701014301013f01013b03e102005101014501014101013e03df02005301014b01014701014401013f03dd02005701015401014c01014701014303d902005f01015c01015801015303d102006101015e01015501014e03cf02006301016001015c01015701015401014f03cd02006501015901015203cb0200,220) else (if page<74 then (0x2d36fb02002d36d102002d01012b36cf02005b01012d36cd0200018701012b36a30200018701012b36a102002b35f70200018d35f202005901012b35c902002d01b602015901012b35c702002b359d02002b359b0200029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f702002d32c902001804e7020002a701022d712f8504cb040004ca01002f01012701012301011b048102003101012d01012901012501011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012203fb02003701013303f90200,270) else (0x2b37ab02002b36ff0200,10)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank78680 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank78680).symm
def seedValue (i : Nat) : Nat := bankIn (if i<4738 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<4738, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank78680) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨452,0x3c4182090,58,0x1be0fa11c0c00100f9021e15100fd4394872e046e07f04a1844318c0211443d829514f63b0492e10ed21f8496c9368f09248a47c42bb035324b449a44bb0a9115262a54000000a0010071092e926024d64484937128124e643f487f0e8d1d3e3a646610cca1988428492b02c8⟩,
⟨892,0x6b201e20e806002c01300860308160040011,39,0x3c604510a7a119a0ef447d8462043008508a6911125020e8488f911e2242497011b876724b60a1023e87d0246c49682218a9615262a54930126b24dc49b49348d7524ac12706e202c8⟩,
⟨1398,0x3755a6ece8e5dc1e20d806482c013009004381840b0011,41,0x9f71e4605e853b0be70fda23ec2310214229a444488f911e224208a805100e9050811f41d0844f12ac1d9c665925d13a615d4930126d24d235d400410fd19941f3c0e210a124ac12706e202c8⟩,
⟨2171,0x1bd6dd56b235379d10a004a02000f107403601920b0048021c0c205101c0080022008,31,0x29d81200f231e9a27dc2560f8c027803183010f0c0bd223344510be7077e0ef447d8ccb198849b400410fd19941f3c935926e0388127092b10a1⟩,
⟨3725,0xd3767472ec14008d044012005a02801040740380100044010005,6,0x24f002d007e0e8424e1256⟩,
⟨2171,0xdd56b233a210007883a01b00c9058026012006102c0064022008,44,0x21ee2b5c57e8a6e0bd21fb030104ae09583a342a2887b22f8453488891402244447488f911e22364484051047d199633104e992691aea002087e8cca0f9e15d81be057524c00710935926e2142495824e0dc4⟩,
⟨55,0xd37674422009804801840a003000c0044010005,6,0x42020c006e15d49301256⟩,
⟨32,0xdeb6eab6459d108884001e20c9058026012006102c00e0022008,47,0x800438927114440444050f2d23fa48fc849909114ec29b83f687ec120e10cc21f81b8229a44748891110199643b4004037c0aea49f493887cf088421ec81110fd205c332893692691aea0710930126b24dc49cc92b10a1⟩,
⟨4738,0xdd56c8b3a397608804001e20c905802601200870308060022008,40,0x211c42f849510931ff824d891f11fc17ce3c305ff88fb119a228801b8218008633102ba902e21da002081110fd199449b49348d75085c1f3c0e2043412921108930126b24dc49cc8509256⟩,
⟨4739,0x1b4ed90e9bb3a210007c83a01b00c9058021c082039,6,0x2f48be21ef818343a810a1⟩,
⟨32,0x1baad9167442000f106482c01300900308160022008,25,0x2022284a0843d857625061f3c93e9271204443f41be057524c040b893692691aea0710935926e24e6332892b10a1⟩,
⟨32,0xdd56c8b3a2100078832416009804801840b0011,24,0x1ef82b3474d0296052a0080662125d06f840b82ba926024d649b8939902221fa332893692691aea07108509256⟩,
⟨1398,0x369db2108003e41d00d806482c0152087,4,0x17c43df074d10a1⟩,
⟨866,0x6b2353622408003c41d00c905d02c00c204c020807c032011,6,0x1b108cd0e5c3c3044e88a2⟩,
⟨32,0x6eab644100078832416009804801840b0011,52,0x211c42f88498ffc247c47f01b104ce114400fc021914d2222447c88f0c00048a0ec4488047f1ae81e942bb028408a0496c92b895724b8008093e902224e243f466210ed00100df08170cca24da49a46ba857524c049ac93712730388495885082c8⟩,
⟨866,0x6eaf59010007c83c41d00d806482c015009804801840b0011,29,0xf24202241404510f660a3602ec063860d0c0417a44e9125c0fc41e9451f12691aea00201be057524c049ac93701c4222844849409256⟩,
⟨866,0x3757ac808003e41e20e806c032416009804801840b0011,16,0x1ca430f87be0ad715fa3a681b10cc406f815d4930126b24dc07108509256⟩,
⟨2171,0x1b220d484001e20d806482c015209804801840b0011,45,0x42501440d7c3a707790a0606a00768546119a12bc49388a2202623ec7858bf023b8475c66209d321da44b88c001b822424a04010000806f840b8665126d24d235d42ba926024d649b893981c4093837108509256⟩,
⟨2171,0xd9104001e20d806482c015209804801840b0011,46,0x3bc81a811441454483842e1d001e3421a04420f9e431076780a201a82f305e50750188a2f145f1087b15fa33108a781b822424a04004037c0aea4980935926e24fa43f01b10020205c3328939926d24d235d40e21256⟩,
⟨866,0x6c882000f106c032416009804801840b0011,41,0x72e07220f184f100370958146c06301040c1a18082f489d224b81f8814b07a510f60d8892e800806f840b8665126d24d235d42ba926024d649b893981c4222844848a1914f2502008092b049c⟩,
⟨2171,0x6eaf4dc0f806002a01300900308160022005,27,0x1cb81c883c613c400dc256051b018c041030686020bd2274892e07e2052c1e9492e857524c044508909143229e4a0492b049c⟩,
⟨4738,0x6d3b591a9b08003fc1fa0f107402c015209004401840a2011,12,0x23b231147860f49119a22881e303bf077a33286621256⟩,
⟨4739,0x6d3b6420e806302dc1600a904b0238110087,6,0x8ed81e4188a2f2c0058008⟩,
⟨4740,0x6b233a21a908003c81e20de06b83401920b004c0240110087014006002200f,24,0x118a233481b8f0b039a482490011dc23ae49a46ba81c4001600203ae043424c049ac9370cc418000ca08509256⟩,
⟨4738,0x6c882000f106482c01300900308160070011,63,0x40f84680e80070a19d44fc90c40b842f302dc0bc5250840643948f4925060ca0048928214ee146c3f690881adc30003ae042e086610fc21a04420f9e028806a0cc421da4450890914f250249f487e063a15fa21ec8110362004000201be102e199449b49348d750aea4980935926e24e6071092b10a1⟩,
⟨32,0x3644100078832416009804801840b0011,40,0x95e06a01de88a21e1647708eb8be20ea01d38941087b24fa43f08110362037046008909281004033104e990ed00100df08170cca24da49a46ba857524c049ac9371273038812708509256⟩,
⟨866,0x6c8b53616006702000fe06102d0158040011,6,0x1df8542119a49cc4e99256⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨1199,0xd9106a41e20d906482c013009004401840b0011,58,0x29e83bd114438e48680e4721883c1082d83621e5029dc87090e714de0fbc4080c4e180003b40e28907129212c82a9118022424a0487e10fd1262408866209d300100df08170cca24da49a46ba857524c049ac9371273038829e801011d723b047f88ed923423b24958850849c⟩,
⟨1199,0x6c883520f106482c015209804801840b0011,49,0x94912ae07143e78bec0a5c3d243970a7314dc29d887290e621fa453888e928122fe45f08c01053202215488098bf0095e48fc8ee11da1996274c0040a7a00402bf41be102e199449b49348d750aea4980935926e24e607108509256⟩,
⟨3641,0x1baad90eb1c3500e606482c0152087,4,0x17c03a6886110fd⟩,
⟨3851,0x3645a9b0b0033010006102c0158040011,7,0x249c2a383bd114449cc4e99256⟩,
⟨4738,0x6b1c3500f107403601a00cd06482c0152087,13,0xf9e1c74390c5f011fb218031485f38bd01798310057e90a1⟩,
⟨1199,0x36440f106482c015209804801840b0011,44,0x23fc38d85f30f9e1fdc41387218be02180407494101c512923c2c25905520370460089092811c722f3062004af15fa274c004037c205c332893692691aea15d4930126b24dc49cc0e20a7a00404958850849c⟩,
⟨2171,0x34dc0f806002a01300900308160022005,3,0x21ec87e8cca⟩,
⟨3040,0x1bd7d37030015009804802000b0020,5,0x125c0fc4155889087a5⟩,
⟨3046,0x1b220b003f81f80c005402601200800308160022005,35,0x2bc212912901444528297872f0a5c1cb828403c30a9a151c48f0907096433284e987a5126c49b49348d7514ec29b85f0057524c049ac9371273199612706e21256⟩,
⟨32,0x1b22078832416009804801840b0011,33,0x125c0a6a1f888a7111d22fe45f05f3077714dc2f8087290e610f61e942578a7a004000201be0ccb0aea4980935926e24e640b8665126d24d235d40e21256⟩,
⟨1199,0xdeb6c8823010107882a013009003081600ac011,35,0x7d822180000010241c5f304b222fc45342aa8a7621ca439853d0ccb13a615d4930126d24d235d487e9281199417a492e07e20f4a0710935926e24e60b2024e1256⟩,
⟨2171,0x1bd6d9104601fc0f106482a013009004001840b0011,49,0x1042217c2f987fe0008246a47f454a123f2482424c31f100112540d884a48f0b096445f88a6855514ec332c4e9857524c040b8876902221fa4a04665126d24d235d42f4925c0fc41e940e2126b24dc49cc257893b0040428424e1256⟩,
⟨3046,0x1baad9104602000ff078832413009004382000b004101800a4040011,35,0x397886a05b813ee0508063123c227e424c8a58c000c7c10cc21f84420208002092e926024d649b8939902e204443f4665126d24d235d40e2125c0fc4183492b10a1⟩,
⟨3641,0xd3767442300c004c02180b0008,4,0x47c49682218a95⟩,
⟨2171,0xdeb6c882300f106482a013009004001840b0011,21,0xbe610f615d437392810bd212bc49d80201c7249703f107a5052c4974930126b24dc49cc0e21256⟩,
⟨3046,0xdd5669043a12807f83d81e20e8063026012004101800a4022005,11,0x397886a05b813ee0508063126d24d235d40e2060d⟩,
⟨1199,0x6f5b644118078832415009804801840b0011,62,0x7db90501be237b04510428006400ac8a0913e17cc29d84948a6e0fda1fb043d880a23fa492091f923d2478424c600063e120e10fc22101040278002071c84af0bd249703f10ccb0aea40b8373893b00401e9414b125d24c049ac9371273204443f4665127d24e24a0493692691aea071092b10a1⟩,
⟨2171,0x6eab34812807f83c41d00d8064826012008702080c0052011,19,0x48f08498e5e21a8435c60085b813ee0508063060d24da49a46ba81c421cc43f46650008⟩,
⟨3046,0x6f5b64414009404401fe0f106482c4150098048021c0c2011,48,0x1f6e41406f88dec125229b892404d70fd848f401f850b1144424c23f80432122114092d8d7424b817a443d8008199633102ba902e0dce24ec3d2829624ba4980935926e24e6408893692691aea071087310fd2502332892b10a1⟩,
⟨3046,0x37adb220a004a02200ff07883241620a804c02400c2011,28,0x125418f84a4909312ac490092d05d515262a545f310e624c049ac9371273205c24ec81110fd2502332893692691aea07108509256⟩,
⟨1199,0x37adb22078832415009804801840b0011,22,0x2aa868e0fda29d85f3114d2222450088f911e095e332c2ba92600dce00803d281c424d649b89399256⟩,
⟨1199,0x1b2207882a01300900308160090011,42,0x1f680ed124620304738907105200dc22100cc018c0288004060d1c7217a492e07e217c0450c8909114095e0a583d28a3e24ba15d4930126b149e49b493486e7127600804228d75038849b89399256⟩,
⟨32,0xd9103c41300900308160090011,47,0x2b804511022008643f4888928118004478890828412541f882280afd00103b484a48e8e24b82a2473b8e7812aa3a303e304af12761b9c0100cc40aea4980935902e108a49b89398cca21da49b49348d75038842841641256⟩,
⟨1199,0x3645ac7ce802600c2059,5,0x49108a0255c92e1256⟩,
⟨173,0xdeb6b233a211007883a01b00c9054826012006102080c0030011,45,0x2da0cc244ac32300ad063001b80328777084a22884668091006e29b80591011202623ec8728be70aec002021a0443199615d49300e8c24d649b866210fd199449f4938928124da49a46ba81c4093837108509256⟩,
⟨730,0x6eab645a9bce884401f20f106482c015206102c8080032011,19,0x2f9c8098a95119a49681b2895609701244930126b24dc49cc93689452142495824e0dc4⟩,
⟨173,0x6f5b5919d108803c41d00d806482a41300900308104030011,7,0x2b4217043424c049ac9371256⟩,
⟨173,0xdeb6c8b3a20f106c03241520980480184030011,39,0x15080dc0a7622fa447480988fb21cc29e8888911017ce15d800400ad0884110c66589d30aea498081707cf1d1849ac9371273198843f4665127d24e24a0493692691aea07108509256⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨173,0x37adb22078832415209804801840b2011,33,0x55414f42f9c2bb0a9522fa4968888895605b41244056927d24e243f4940857524c040b866509451d1812bc93692691aea0710935926e24e633108509256⟩,
⟨730,0x1b22d4de7442200f106482a412006102c8080032011,34,0x45112820086312457e800817fe404c54a88cd24b408601d08956097012441421260205c3328876926d128a1f3c0e20e8c24d649b89398cc424ac12706e202c8⟩,
⟨869,0x6c8b3a214007883601a00c90548260120018,29,0xee114f44310767843317982f283a790fc1d022f0c5eb8be7205c3328876926d24d235d43e781c41d183310221926b24dc49cc92b10a1⟩,
⟨173,0x1b22078832415209804801840b2011,30,0x978425114402c88088365001010b821a044305b4453c8971114015a15d493009450f9e12bc93692691aea49ac9371273038812706e21256⟩,
⟨730,0x6f5f4dd9d106002a01300900308164030011,14,0x47200370aac44502ba829624ba498030105e90f9e00202219256⟩,
⟨1398,0xd37674413009003081640ac051022010405201f00c0050022008,31,0x74c184024a03ac19180a100c605dc021889f8010222a44bc89c114b2294452421988e411c649742ba86020c1a10d0930000b027800202219256⟩,
⟨1398,0x1b2207883241300900308164030011,47,0x1fb453b043310f6453489f9112222000dc2bb128105b41094015080607ee04f048800080884110c665902e1994251414b125d24c0180830685e90f9e12bc935926e24e6130449b00ad24da49a46ba81c424ac12706e210a1⟩,
⟨3046,0x1a6ece884441e20e806c0324150098048021c0c2011,19,0x15543f68a7610f6453489f92812224444088a0ccb24ba15d493006020bd21f3c0e21256⟩,
⟨32,0x6c881e20980480184090011,65,0xeed20ba48d032b0a761f183d3432f07ed14f443f428a852822964a04080022602023d248098889119a234005d821817cc04f00748008152a499492d075c12ac12e026304910aec183430102960bd202b43e784af128a0080817126d108a49a46ba85751996332866201c424ba4980935926e24e6495824e0dc4⟩,
⟨173,0xd64674422010007903c41d00c904c82400fc06102800e8052011,42,0x8a18a760530417418f8eed0c8c195861d008602782ffc57d0008152a404c92d08cd24ca085010c075c1996331093492630c1a083010902850c04158c3e781c424c049ac93702c8214212706e21256⟩,
⟨1398,0x6b233a211007903c41d009904802040e406102c8120052011,37,0x3da13de20a4044813c01980318004113f152a452c8a5125a096a12b03b3875f015a08303f688e414f428f842292630ac64980301060d0f9e49ac93701c4050a127092b02c8⟩,
⟨3046,0x1bd6dd4eb235362050be04a02200f907883a019209904382000e4069030816409004101800a4040011,30,0x5c04bd11c41dd03f3077714dc43947bf0c52180227bc4f7101113ee20a445100c601762be80040a3e128a49b430692811b38495824e10a1⟩,
⟨527,0x1a6ece8899c41a07203801a409004101f00f00740300148080010005,7,0x22410782310278183489f872e⟩,
⟨561,0x6b233a214108803c41d009904802000e406102c8120052011,60,0xca21dc02c885920b300a600fc0000041e1cd439708e2077a1ddc30e021414dc29d83b390e521cc49685468a9517cc099093e8d9c24e243f489f9185232a4a048a5914a2292453c6658cca147c2514422856324c049b493492630c0418343e7926b24dc071014282c824ac12706e210a1⟩,
⟨561,0x35919d108803c81e20e805402641200720308164090011,39,0x29945370a761112450c1e283bd0530084846805ab06421ddc2cb872e043019182aa85160a50144c256050c046215d8665856324c0180830687cf03880a142f4926b24dc4958164049c⟩,
⟨1398,0x6f5b4dd9d109403c81e20e806c032413209001e80e8052011,48,0x194a32d86570bf818a42a6c91e0c0116ee2be88d707291b602e787bf0a8e1b7c0a6434090f721ca27dc3230a6e04a419783bb859719964980301060d0f9e07101428d9c21fa332893e9271250249b493492631b8842841641256⟩,
⟨561,0x1ac8ce883c81e20e805402641200720308164090011,47,0xb6404306460b5627b814c02510010164c5470a7a0a2a14d42bb026424fa3670256127121fa453489f928122244440887911404620a1430686020bd233284a288450ac61f3c0e2126024d649b8936926924c60b2092b049c⟩,
⟨1398,0xd916a6c46011107883441920990480184040011,28,0xa8822c41b10a6e14ec155087290e614f436f887e917d2502444488a0ccb13a640b866510ed24da23ec80988a2202249cc8509256⟩,
⟨1427,0x6f584fc23007903c41d00cc04c82400c20500278134082020,23,0x45388bf852d0a961cb84588a730eee23585370a7621ca439853d0dbe21fa4a046658cca0388274c92b10a1⟩,
⟨1617,0xd3767444fc1fa0a004041f20f10660300040011,14,0x1d484ad0a261cbc397103d1bba439487307cf14f4127092b0dc4⟩,
⟨2176,0x1babd916b1c4fc21d10005f02c014c08083f01f00cc064830013208703081680b2050026810404000c,22,0x7a4888005ca43e87ae076c100c2ee4495090712d215102a588b10eee29bc7e889d314f4252492b10a1⟩,
⟨1364,0x3645b21ce888c043a1980be058029814008083c41920c005c02641100870308164040011,49,0xf4517902ddc5bd90c01854368c6a4091712c624f02a0854b0a84235853b90e7110043f432889490aa841b053d09d30f9e49ac937123b248c495447d9053119a404c04388a220222b984a290ed205c49b4934926324e600208509256⟩,
⟨1617,0xd3767442800c005b0200040011,7,0xe8428984ad0e521d3c3e7849c⟩,
⟨2176,0xd916b1c43a19806c03241740b70548284132087,17,0x1e0180032b883a0dc51a9035186150b7717963658630000b001046f46e210a1⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨561,0xd9167441e20900308164090011,51,0x29a43f687ec0ca23d2444010fd1b7c15508cd118022cc453c2c988a2119a414c808901311f6475c5c88ae615ba2b3453d8d9418c03a306cb0231149e43b4817126d0ac6211493487cf24c6332866201c424c049ac93712730040251492b10a1⟩,
⟨1364,0x6eac4fc26606602040c2041,4,0x14d21fb43f61256⟩,
⟨3046,0x33a014c08e044019808103e81ec0c205c028013c09a011,13,0x20a00e4133817480af1428021c0040a9524b4496c92e1256⟩,
⟨3254,0x1b4ed90ebd358e0fd07883a01700b0054813408a005,8,0x1cf8433484009e9122e064c0c88810⟩,
⟨3851,0x6c8b58f9d00cc04781b00d505c026411006102780f806e011,10,0x5bb04f318540dc86a40926152a496892d925c⟩,
⟨3254,0x369db21d7a6b1c46010007e83d01e40f107003601a80cc06482f01700b0054828411008702e014009a00c,18,0x5ed8dc71b942bc050a82e9196c2b40004121a2498459894090fd1ef43aa46e210a1⟩,
⟨3003,0xd9167404600f207883601920b6054826412008103081700a0011,59,0x353c65b0c2a17762de083a0f0b0f1e29a45378be6010e2288466926d24d21f183e6072c0fa0155093e8a4022cc44c88971114148e4a0452e1053186c43f4808901315ba3de85dc0cca19880710935926e24e6274c4a48957001029e87a48afa152a496892d925c1b2c3aa48509256⟩,
⟨3046,0xd9108c01e20c905b02a41200810308164090011,20,0x107849a45e8126d18aa43b45dd8ea9128a24fc4720afa152a496892d925c046200808fb91ff⟩,
⟨3157,0x34d99d00fc03c41b00b605402641200810308140060011,23,0x36c087b90fd14dc4a0450887ec071002f43e985eb1996332851f01c40aee002054a925a24b6497053d1256⟩,
⟨3046,0x6c884600f106482d81200810308164090011,38,0x3e8055406ee414c87e85762022404c6df0bb8205c43b4936926918aa0ea05f31241199433100e2126b24dc49cc01009450ed015dc54a925a24b649701188a7a11c83d2492b10a1⟩,
⟨3157,0x1babd646a6f3a026606602040c205002080c0040011,15,0x2c426708d0025e15504510008152a496892d925c222844b89409256⟩,
⟨3254,0xd916b1c4621c908003fc1fa0f107403341920b6054026411c087,22,0xf28e6318002de086a0efd20e8417c7950da1246c47f48ff000b00102be88eb10191e9241408509256⟩,
⟨3254,0x6eaf645a9bce808c41e20e806c03241800b6054026410206102800c0040011,32,0x20e830007f68c5217fc32d862a901914ee29bc3f687ec0fa00ca01bb809122284a04935926e24e6002053d0f4915f42a5492d125b24b849b48509256⟩,
⟨3909,0xdd56c842000f207883a01b00cd06482e0110087,8,0x180242f86290bfa20223df887e90a1⟩,
⟨4740,0x1af4d6386601b00c906382e0132087,6,0x6a41077185430005be8afa⟩,
⟨4741,0x1b22d4de74033419808003e41e20e806a83241740b205402640bc05902800c0040011,45,0xa191e620c4c72011671a5444386e4031701643714279923d16ec206c49d8db01854241c8410d48124c002056312341f1823348098c52250849b44a4895715f42a5492d125b24b83df84a28d9c24e637108509256⟩,
⟨4742,0x3645a9bce808c41e20c905b02a013209004081840b2011,58,0x6e38fb51a8c353c8610ddd185442388488b78170041d0942903d20a6404c62912841e8a492492192181f183df86ce10fd196c0ea00e2126b24dc49cc4e989450ed015dc4a4895714f423904a00f4915f42a5492d125b24b846f08e10f3f198843b4817126d199437108509256⟩,
⟨4742,0x1b22d4de7404620f106482d813209004081840b2011,8,0x1b283a38943102e24da33284a29256⟩,
⟨4743,0x6c882800f106482d81200810308164090011,37,0x6680a2a0a641ea913f225204f0888110f0bd603ac1bb872f0d7c3a943968fa70fa649a494311dc17cc33100e209d300401da02bb8008152a496892d925c046223901641256⟩,
⟨981,0xd3668fb3a014006002a00c205902800dc040011,23,0x19a028a829907aa44fc8949110221e04f01bb85eb0e5e03ac1d107d30ed0002054a925a24b649701641256⟩,
⟨2367,0x364414007882d81200810308164090011,50,0x18b88cd06e0024478e112e2228315494090fd1ef847706258e9010562be46cb03d50744293c876872d1f4e1f4c9368845108e4a1c7a48cca198828f80e2126e24e600804a287680aee002054a925a24b649701188a7a127e23908509256⟩,
⟨4743,0x35e9ac7d1f66882000f2078836016e0a904c82400e40610240104040011,21,0x112e2502030487e8c2a1b7c2b2c5d7082b1d202be46650cc4147c00206cc8b77152a496892d90a1⟩,
⟨4743,0x36440f106402dc1200810308164090011,59,0x30a862c91bc21a848fc7b30dbe217c03047bd90fd13ea44a453b128104a2284488791140278183405e83770bd601a494387ed0744293c7d387d324da210842288471996332866201c424dc49cc4a287680aee25244ab800814f423906cc8b77152a496892d925c046200808509256⟩,
⟨2101,0x1bd6d9104001e20d806482dc13209004381f80f8048,19,0x41c89200b801a9036c07b30b6a106a43dc42510fd14dc29d89408ccb199433108508dc4⟩,
⟨4744,0x6c881e20b7054024010206102c8120082011,41,0x12f099c228805910111770349c06090ed24da49a47d38377225c445041a87ed0fd800804a285771292255c0040a9524b4496c92e0a7a11c84a1c1d4126b24dc49cc66207680462071092b10a1⟩,
⟨4744,0x36440f105b82a01200810308164090011,40,0xc7c2e0083a0d4816d443f4940902e21da44502f5126d06ee499093487d00f984a201d40cca19880710935926e24e600804a287680aee2a5492d125b24b808c453d08e4250e37108509256⟩,
⟨3120,0x6c8b2900f106c03241800ba05b82a4132040,20,0x110049b46180acb1af849a43e387c60f9849ac93712731b322ddc57d0ea917962a546e210a1⟩,
⟨4745,0x11804001fa0f407903c41cc0e006c03241740b8054826412c087,17,0xdc71f6e35206a30d4f219a404461510bd17702b7457d0ea9243449306e210a1⟩,
⟨3014,0x1b2207882dc1200810308164090011,35,0x49a4936884321da4a245e38bc614ee29bc3f687ec186043f46cc1241175c2f2c7549288250e2ddc6cc8cca198807104e98020128a2a5492d125b24b808c453d1256⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨3015,0x1b2207883241200810308164090011,31,0xddc1d10ea51f4e1f4c934928617cc33100e209d30ed015dc11888e4222245307be09451b38008042510fd2502453c49f8bc6199429e892b10a1⟩,
⟨2367,0xd9103c41200810308164090011,33,0xc4b052a0ddc1d1021a1f4e1f4c4228bc71ef8367042510fd22224a048a6114f127e2f184720a7a199433100e2126e24e600804a287680aee08c492b10a1⟩,
⟨882,0x6f5b645ac7d3667402fc16e09b04781e20e805b02a413209404801840b2011,54,0x50186690b58100c7a203720f0a13f475a892d125c24985370a7609e64210495107321ca439891f923816ec11242110f7c23b847688eb8c2a18962b7457c8ccb198828f824d09451292255c54a925a24b649703e981c421da1cb46ce10fd250233288509256⟩,
⟨882,0x1b22078832016c0900308164090011,56,0x5b202184f706470cd020a414c80c8027801302f5806906e4030442510fd227e44a48c4112f228c466c940914b229445248a785100e5a332851f126b004015dc4a4895700102a5492d125b24b824fc1d1076804621f4c422926e24e60710527926d108e0b2092b10a1⟩,
⟨1641,0x1ac8ce803c41900b705402401000720308164090011,56,0x246841088728e5f14dc416c60187e5119a3d8c4f708a211c40efc2dc09f71052010c1bb8248018c013042510fd222244fc940914c229645288a7813c0c1a273c2f580691996332851f057700102a5492d125b24b849b44238fa719880e883b407d3108a49b80e21256⟩,
⟨882,0xd9103c41900900308164090011,44,0x21fa4a047ac112e20e803046a40d521854490456e8bae10562be43348b771b320dc852790ed0fa649b442288471994331051f01c424dc49cc01009450aee25244ab8008152a496892d925c046224fc8509256⟩,
⟨1641,0x69b01e20e006c03241740b7054826410e048,22,0x64c0cae20e637146a40d4618542b745c911d710863a9457d0d9916ee2f2c5d711bf175a3aa46e210a1⟩,
⟨1641,0x6c881e20e006c03241740b7054826410e048,12,0x1100475c5cb0bac15ba43b493692690cd23aa457d0d99⟩,
⟨2176,0x6c875e9ac7d37668843a0de06c035c1920c606002dc15009904a8184040011,15,0x3043e8112e24c84a042f510fd0c7c357c5dc800816ee2a5492d125b⟩,
⟨2176,0x3645a9bce806601e20d806482dc15009904802000c2011,55,0x29dc1b110e723003ed40de92811b8e43f4577101120263d606291247247848588fd11f31100373c279893c09b041d026b8d481a8c353c6a90c2a25082e580e2126b24dc49cc4e985771292255c0040afa1b322ddc54a925a24b64970817126d1994371092b10a1⟩,
⟨2176,0x1b22d4de7401e20d806482dc15009904802000c2011,36,0x225c04bc2c984ce0fa02288466905301640ddc808901311f615d85dc11bc110040b8876926d199415dc0040a9524b4496c92e03a824d649b89398cc40ed0071092b10a1⟩,
⟨2176,0xd9103c416e0900308164090011,51,0x351826b8d2701542ee040608fb10520ddc21d80c6009844448b9113f2298452c8a50285139e17ac4218fa70fa649a444003a80cd2331051f01c424d649b893989d3093400804a287680aee002054a925a24b64970118893f06e4428492b02c8⟩,
⟨667,0x69b33a020909401c80e004802080dc052011,19,0xb6404309ee0c8e19a0414829901860a6c09e0008152a496892d925c07441da01641256⟩,
⟨1083,0x3643a6cce803c41c00c906002d813208002c8120040011,41,0x103d1bba414c87290e62022404c9230f7c17ce365075285f10bd60a6c6ce043b109443f48b9113f2502452c8a5114f0a201cb41d107d3147c12684a28768152a496892d925c1e9249586e210a1⟩,
⟨2274,0x1b21d7a6b235379d00cc05041e20d806482a413206102080c0040011,27,0x2f9c059093b09e624a85bb04491854030487e911122524a048a6114a229e12680040afa152a496892d925c24da36588509256⟩,
⟨1398,0x1b22d4de7401e20d806482a41320970480184060011,26,0x5905761786365049d84f312542dd82248b7b24e612682bb894912ae002054a925a24b64970876902e24da33288509256⟩,
⟨866,0x6c8b5379d007883601920b605482641200800308104060011,48,0x1cf02f9c33390130cf20d8853b1091170043f48bd9281127844a489710740182352061505760a5014404710ccb0388495c935926e24e615dc4a4895700102b748768d96198840b89368cca15f42a5492d125b24b842846e21256⟩,
⟨866,0x3645a9bce803c41b00c905b02a41320900400184082011,47,0xd8027e8422099c30a809788cd01822288809913022502b805dc0641057a0af06ca039607301b9c1b1076824ae49ac93712730aee00209420add21da33108170cca15f449b46cb0a9524b4496c92e094912ae495885082c8⟩,
⟨2274,0x1af4d63e8fb3440f207883a01b00c906002e816c0b00548284132094,45,0xfcc1bf8326872e8f061da8390869610bd1b903fe07f78dc520ee2dd82248b7b162630a824d11da189e47fc8de91e81e76475c568103d20a6404c5dc0f4915c036509420add1b2c2be854a925a24b637108509256⟩,
⟨866,0x1b22d4de7401e20d806482d815209904802000c2011,51,0x399463681e01ff432b85f98dc51a7e35206a30d4c1a9e238864191a7237a313c8ec11d7177047fc5680d940f8c1f401b11284186c2b746cb0cc4038849ac93712731292255c005800815f42a5492d125b24b843b4817126d199437108509256⟩,
⟨2944,0x66e81d00d806b832416c099048021c052011,8,0x21fa2e00940863e072833286620dc4⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨3014,0x6c8b58f9d007403601920c005b02a013209504802000c2011,28,0x229a44b028800c10fa049902e385ea170041d06a412600aee25244ab8008152a496892d925c075049ac937127319881da092b10a1⟩,
⟨3015,0x3591a9bce803c81e20e806c035c1920b805b02a013209404802000c2011,34,0x2c9914f119a414c28808a2202623ec3e80ae0177049908de05c70bd430a85c00c0016f049802bb8afa152a496892d925c075049ac9370cc40ed0071092b10a1⟩,
⟨3046,0x1bd6dd489983320f907903c41d00d806482e0132087,14,0x539905314dc29d8808901321ca43985dc0adf23782be892b10a1⟩,
⟨3120,0x6bd3591a9bce803c81e20e806c03541920b805b02a013209404802000ec05e014008002c011,60,0xcca38f872705bb1a5847f48ff11fb0de00c7c6e48dc818a40c20203040309ae02c827e84d809e62dd86151284186c2f9884110fd222244bc8a31281229845248a785100e5e1f4093205c70bd4332c665125700102be854a925a24b649707a4926d075049ac9370cc40ed007106e21256⟩,
⟨3203,0xd646a6c4cc14107903c41d00d806a832417009904a024010e06101800a4040011,22,0x58c8b76177a404461508a217cc420805d90fd22224a048a6114f199633280e209d300102be88509256⟩,
⟨3224,0x37adb22d4de7401e20c905c02d813209004001840b2011,61,0x12851e7e46fc6df0f8c21ca29b8458854422fa444405d83bd11442ed06e484d709b013cc5bb0c2a186c2f9887e92811996274c0040afa152a496892d925c1e920ea0935926e19881da0618041f125a24b84951077178e2f180e20362205c3328876926d1292255c2bb894524e6428492b0dc4⟩,
⟨3391,0x6b2353626611888b044820007e03e01e20ed074039c1c00c906303001740b0057829811c04c,6,0x64f0fcd1cc23f44870089d⟩,
⟨3120,0x1b22d4de7401e20c905c02d813209004001840b2011,70,0x49d8d3f1da2431087e0eeb21002ed04498bbd1b9231fc58c8b7616f62c4c6d09254240830a894211fc23fa47f88fd91bc17fc2e685dc0fed2022228805d9114193030c020f892d125c24a883b8bc713a615dc4a4895700102be854a925a24b649707a490ed075049ac937127319881da05e30362205c33289368945038849586e210a1⟩,
⟨561,0x6c881e20900308164090011,34,0x1b985ea0e5849903e8051e229e4a0487e8d9c0ea030c01d4036224d210ec7a4888006e424fc2bb8768046225146650cc4147c0710935926e24e6274c0101256⟩,
⟨883,0x3591a9bce803c41d00d806a83241720990480184022008,30,0x6d081bd23fa2ef457190111144010c57d0008152a49681d4125b0aee1da092e0cc4038849ac9370f9e1b2c445094090fd1b3833289369256⟩,
⟨883,0xd916a6c1e20d806482e416c0990480184052011,38,0x4680a691a6808603f687ec14f4146c25606510c04158c3e7837320e840b893681c41e921d407cc8d4e2228453c142839424c049ac9371273250243f46ce0cca24ac127085082c8⟩,
⟨883,0x6c881e20d806482e416c0990480184052011,11,0xe20931839024d20dcc51f128121fa36706651256⟩,
⟨883,0x36440f106c03241720b604c82400c2011,38,0x5dc0cb620320f1853b87ed0a36144081710ed07501f4093685770ed0499093485c70bd217542f505eb06e6453c94090fd1b2c36703a80cca19880710935926e24e63d248509256⟩,
⟨1083,0x1babd916a6f3a011c07e83c41b00c905b02641200810308104060011,28,0xaec30a865b11bc177040641e30a770fda03040e20f4906e643b4817126d199415dc4a4895700102be854a925a24b649708509256⟩,
⟨1083,0x1babd916a6f3a011c07e83c41b00c905b026412008103080c0050011,33,0x10c925122fcc6a40d5215a030a86ca057615ba17a893205ce0fa010ec53d0cc4038849ac937127313a60dcc876902e24da332857d0a9524b4496c92e1256⟩,
⟨1398,0x6c8b5379d00a003c41b00c905b026412008003080c0050011,12,0xfa0144093205c70bd40d880e2126b24dc49cc2bb9256⟩,
⟨1083,0x6f5f757b22d4de7401e20d806482d813209003080c0050011,33,0xd940bd42ee093200b20b9c1f4026707ec09d229bc0de843b038849ac937127321da40b89368cca0aee002054a925a24b6497088a112e0aec453c8509256⟩,
⟨1083,0x37afb22d4de7401e20d806482d813209003080c0050011,46,0x32607d009b404bc1af80bc099c2334059101300d4314802183bd250822885638f7e1e8a43f421d8a7a0aec453c8971114038849ac937127306e643b4817126d199415dc4a4895700102be854a925a24b6497092b10a1⟩,
⟨1398,0x6d3b643a6ecfe06a01e20c905c021c080028,3,0x2f882f505ce⟩,
⟨1398,0x1bd6d916b1f3a00f106c032416c090040818409e04d0240100060011,59,0x1e3c3ab8f0b0a9045f48c9112f11a84444887092a20e802ec5c005760e5849903e801c424c049ac937127313a608c43b40577001049f49388f7c077a2970829901318a43df89420be621fa332c4a489571e923d1453d0373205c4a0457d002021da2a5492d125b24b833288509256⟩,
⟨1398,0x37adb22d4de7401e20d806482d81200810308120060011,35,0x40645370a760fd81fb42bb08cd202631484510f7e1e8a29e89398afa25082f9887e9281205c33288768f49199649b41b98a9524b4496c92e094912ae008092b10a1⟩,
⟨1398,0x1bd6d916a6f3a00f106c032416c0900308120060011,52,0x6ee44443e8117d016a14f81de88a21768372426b850509b013cc5bb092a20e830a85e38bc606c415d861b0be621fa4a0466581c424d649b893989d304623d241b990ed205c49b466505771292255c0040afa152a496892d925c004049586e210a1⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨1083,0xd916a6f3a00f106c032416c0900308120060011,75,0x232c85810c41fa243f087008a621002ed044a08cd11a037b46e48c7f06f42c6453d0b76162622746d09254240848249000c2a23f847f48fd91fa23782ff85cd0bb81fda404449d8d48114424a883a00bb072810ec8c011140aec33100e2126024d649b893989d304623d241b990ed205c49b466505771292255c0040afa152a496892d925c004049588508dc4⟩,
⟨866,0x6c8b5379d007883601920b60480184090011,47,0x352047109170fa022b42aa1053177643f4451101311f636f85700bb814f44a106be0d9406c42b741d406e708762be854a925a1292496c3b4095724b833100e2126b24dc49cc7a48373004043b4817126d199442846e21256⟩,
⟨1083,0x3645ac7ce889981e20e806c0324170099048021c062011,27,0x414c52e101315c02ee09420d9415ba25242f484bd097018081d086e719882be887687cf24d649b893981c424ac428424e0dc4⟩,
⟨1398,0x1a6ece889f84cc23007903c41d00cc04c82400c2050027813406e030,14,0x87e8dbe0aa829e8289914f0b2633282b187cf038849808509256⟩,
⟨1427,0x3645a9b07883a01b00c905b024010e07b0308134052011,41,0x2400eae1f6c89f91952324320c6a402512220443c8871074017604f05c00285001043b4527874f0ac61f3c0e2126024d649b8939843b06c449b41b98f49004021f025e84c621424958164049c⟩,
⟨1398,0x1b22d4d83c41d00d806703301920b6048021c0c2011,24,0x1b283a302f485930aec29704669053198843b4394926b24dc10ec1b1126d06e63d24010087c077a22889399256⟩,
⟨1427,0x34dd9d111883c41d00d806482e8152099,2,0x6ca0e8c⟩,
⟨1935,0xd916a6c1e20e806c033c1920b6048021c0c2011,39,0x29e87bf051321fa320c6a4128120e8031c5c005e90b2631485ff8bb8202633286620a3e00102be887687290ac61f3c0e2126024d649b8939843b06c449b41b98f49004021f08509256⟩,
⟨883,0x6c8b5360f107403601920b6048021c0c2011,38,0x53d05131e8a320c6a4128120e8031c5c005e90b262ee080885760f1e10ec2b187290f9e43b41b1126d1994331051f01c424c049ac93712731e920dcc0040afa004021f08509256⟩,
⟨1083,0xdeb6ea74d9a3e13304041f20f106002a00c2011,16,0x6ee44441e1914c14ec29b84e790e621ca29e82be83a20fa61da09319256⟩,
⟨1398,0xdd503c41d00d806482e016c0a9048021c0c2011,24,0x207a414c6ee901120264398872924217ce3df08eb85f1189649a41b990fd24f233287a4863a15fa49586e210a1⟩,
⟨1935,0xdd5e9b01f20f107403601800b805b02a4110020,9,0xf7c0a60312c39687d3229e4a048509256⟩,
⟨2176,0xd91e7402000f907903c41d00d805c02a4110087,6,0x5688e8e1ef83de892b10a1⟩,
⟨1935,0x67401f20f207883a01b00c905c02d81520900438184060011,39,0x1f18294126b17bc0c7093700b20122244826703c3124413a453b8a6f037a43988728a7a11000d88934878f0388274c43e0f49001049704ab857715fa44508a792810aec428424e1256⟩,
⟨1935,0x33a00f207883a01b00c905c02d81520900438184060011,26,0x53b901917701fb428d91dc0a201cbc625872d0fa649a41b9802021fc1e3c8a792810aec071043e0f490aee2bf492b10a1⟩,
⟨2251,0x3c41720a90480184090011,4,0x21fc008074d0d96⟩,
⟨2274,0x69b01e20e806c032416c0a9048021c0c2011,23,0xecc87590ea21d21e3c928924c0e5e0e883b40e870be21cb47d387d324c633100e2063a0aec232c43e1256⟩,
⟨2338,0x33a00f907983c41d00d806482e0152087,8,0x1cb03a385e8124118983ad057e9256⟩,
⟨1398,0x67401e20e806c032416c0a9048021c0c2011,24,0x14e6414c808901314ee29bc5ef10e621ca1b9c440078f12443d2457e8576119621f087f037324d2238892b10a1⟩,
⟨1935,0x6a41f20f207883a01b00c905c02c0152087,28,0x1cf83fbc85e908420e62fe05f60f49207a3774836106b21cc43947be124223ae48fc8ed101120a6404c57311dc15fa428492b0dc4⟩,
⟨2274,0x6c8b5360f107403601920a9048021c0c2011,7,0x19a41b980201988274c43e1256⟩,
⟨2841,0xce883e41e40f107403601920ba05c02c0152087,3,0x1e3c5668afd⟩,
⟨2841,0x67441f20f207883a01b00c905d02e0152087,10,0x7bd0f3715ce3a708fd0e8c1d142c6457e90a1⟩,
⟨2274,0x33a20f107403601920a9048021c0c2011,18,0x72c0e8c17a049048608c4c1d6843588670b1921fc2388934926319882bf4465887c⟩,
⟨2944,0x6c8c1f20f207883a01b00c905c02c0152087,3,0x1e3c5688afd⟩,
⟨2176,0x6c8f3a00f907883a01b00c905d02e0152087,10,0x5f791d71e6e3a387450b8011002bf44911256⟩,
⟨2944,0x36440f106c032416e0a9048021c0c2011,6,0x33480201988274c43e1256⟩,
⟨1398,0xf107403601920a9048021c0c2011,8,0x110043f85c0057611c4232c662087c⟩,
⟨2176,0x19d008c03e41e60f107403601920b804c024010e061,18,0xc404980f4a1140491125824b80020840909021824358867126d24d235d40e21256⟩,
⟨2251,0x1bd7d3767473480c0054026012006102780dc040005,14,0x1aa044f043012b001d06020bd20a5888a114f0e5e1f3c24e1256⟩,
⟨2251,0x6eaf3480f907983c41d00d806482e0130090044021c0c2020,32,0x1d142b5c46585300e2e1f3c44008cd23ce2ffc5e80b7d247849046260f86001044848a7928121d243a87a110ef218243588670cc424d235d40e210a1⟩,
⟨199,0x6f5f4dd9d106002d815009804801c00c2005,13,0x354089e031c01d06020bd21ca42ba87a5052c49749301256⟩,
⟨2274,0xf9079830017209804801c00c2005,21,0x90c04de1d2492c00c7052c3a687a6875024ba498086091212502430893692691aea43588671256⟩,
⟨2176,0x1f20f307883a01b00c904c024010e061,52,0xeb819a8256024a1dfe1834301013c1ab61c5c2f489d2018e479c57e0af815fa0a543e792622478490446588801f0c23882ba8a3e0010420484810e921d43d0892e9260218233108909143229e4a04861126d24d235d40e210d6219c127092b10a1⟩,
⟨290,0x66902000fd06e83601aa0980300104038005,4,0x24410a083f8df4⟩,
⟨2251,0x1b22d6383e41b2060,3,0x425c4e310a1⟩,
⟨2274,0x1b23d7b6a734da0f907083640d2029,10,0x30a88451490407883e908924da49a492b10a1⟩,
⟨2338,0x6b1c1f20e006c8324152060,16,0x123a24284a3893b20ee2f7c54a101d2042406c4e408cb13843a688509256⟩,
⟨2944,0x3757ac8cff67443520f907903c41d00d6068830012207a02e012809204101c00c002e005,27,0x3bb832b0f61011c1a207b286860104228820e8f490e5c345852c1166250249a493191d7247e476847d90732108477092b10a1⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨2944,0x3647ac8cff67443520f907903581a20c406002c015209103d01c80b80580250124082038018005c010005,23,0x39ec4f50a6f032002083f90277012009b84380a34170049f8521115c22cc4a0493c926924c63a6876208fb⟩,
⟨2944,0x6c8f591a6ecff67443520f907903641ac0d106002c015209103d01c80bc05c0250124074038010805c010005,25,0xa770f103d942108f4914b028d02ae055d0d742e007fb108420e625148d0128124f21f3c8eb91dc247e476892b10a1⟩,
⟨3003,0xd91eb235360cc03901700b00500250124010005,12,0x13dc27703ff82760120063804108a222b845989409279⟩,
⟨2944,0x3647ac8d3767441f20f206c830015209804381c80b6049,56,0x62819f446683281468345060c8d16177617048020b8011f630848eb8acf16aa2bd867985680b02499421102290eb803c423e80e90510133422104ab097012fc26184c4098c13944a29260224245b0940927924d2498c31d0e9a1d881f3c00410a11b884958164049c⟩,
⟨3003,0x6b1c1f20e006c832012208703881800b4050,61,0x6a32206277053b867f0d001a9c53d0ec80b821ae88ee11d70f9e2b342230ec41d3449703ae0289052a10f021a0450089a09dc03b818f034e21c042290041adc422893f0d75038a29084c601ad128e25bc4e1094524c0270093709bf132e44848a1915c231e4a0493c88cb0010495816410a1⟩,
⟨3014,0x6c8c19807203881600a004f0268128092005,12,0x13b822d440a82e6032e02400c7087022b845989409279⟩,
⟨3015,0xd91e9b01f209803901c40c0005,12,0xec1b882f58450136e49706ba926322864a0493c82c8⟩,
⟨3046,0x358e0f906c834419009104381c40c005a,30,0xd489dc121420540cc819710e02288466884524d22f1c5240d151a2e41f48448bbb11f6251493709bf132e457094092791196252800410a1⟩,
⟨2667,0xd6383e41c20d906b03501a009104381c80e20650300140092010,54,0x92411b014d6306c6a08b161a562d447748e420cac3d08171907015501f4059a84461d3426dc93205e924c4499492e075c066410d0228044d05100a2414a90f704ee29bc0c801a424c027004cb8090128a4570940927910e0232c004109b2142371092b02c8⟩,
⟨2667,0xd7b6b1f5360f907083641ac0d4068024410e07203881800a0049,67,0x40dc651104b20b2428c5378a77142a1fc83f992482412480035286a721d646c08d786ba20e0306c3e80b35088c26dc93205e924c449701448295066410d0228044d04ee01dc0c78b12121423344680820102e20544ee0a6b213649804e009bf132e463c0700822032e00208ae128124f221c046589452142371092b02c8⟩,
⟨3055,0xd6383801b20d606a0320130060,5,0x121220de35d84e110a1⟩,
⟨3120,0xd3704a02300c005402600e206802c0124032005,8,0xfa049900c305ea0bd2044c3709256⟩,
⟨3120,0x69b825011806002a01300710340160092005,2,0x618043c⟩,
⟨3091,0xd646a6f4dc11807983841700a904c024410e07102c0144092019,40,0x1c0637148de8ec9192235688d78b5416a2304c60d8aa819e6108823800f10ad816045e587c708f4041c5890f490e5c2334451085a109e213447d9260001043a88758f4215ec42846e21256⟩,
⟨3091,0x3647ac8d63ea6c1e60e106c83001700a904c024410e0720388180092019,50,0x5e581df1e921088589088519e603c446688d0099a11f440a8d15068e12ac27287cf13b822884a5125803200638486082200b209dc03b819718262bd81e6894524c02700890915c250249e4005800810e043ac14412561b88127085082c8⟩,
⟨3203,0x3647ac7d3703cc18009804801c40d00580280124032005,19,0xb602b406c9047c1f3c92c090c00b201dc0481260222844848ae128124f20a2092b02c8⟩,
⟨3091,0xd6383e41e60e106c82a410e0720388180092019,24,0x24b808f892d83540770320c6098e9a136e25144e009bf22424a0493c887024d22f1c004099711960a2016410a1⟩,
⟨3203,0x1b23d63e9b81ac0d405402400e206802c0124032005,12,0x6a8038092d925824b817a408986de22864a0493c9256⟩,
⟨3224,0x23007c83cc1e00e106c83201700a8,7,0x39c47c892292136433886b10a1⟩,
⟨3091,0x358e0f907983841b20870388180092019,32,0xac2041068005e91c3c1eb48f90c9819d0320c7cd07fc1860304c4a289c0132e44848a1928124f2002043e0a3e2112426c83e88701498232c8509256⟩,
⟨3203,0xd3704a01f20f307803841b20b705402801300910340124030005,14,0x3dd04471930060c21e087c213610d0930125c08a03d348509256⟩,
⟨2667,0x1ac707c83cc1c20d904381c40c0049,70,0x5a086851b8a3b64924122b237a47246488e4a236046bc5aa0b510d742b345580aa817961f1c57b0446136e320c7a68b121e921cb846688a210b4213c4268a6b17cc0cc81aa00e01294497021a044f088411402268c1324d221c05e390eb1498251492e9260138026fc4cb9143250249e4465800810f828f8844909b20fa42846e21256⟩,
⟨3091,0x1ac707c83841b20870388180092018,35,0x2cd42230be60bd20cc81aa015b01c01f3c4a5125c089e1108228044d128a497493009c0132e450c940927911960020844907d131428f843e109514d637108509256⟩,
⟨3203,0x3647a6e11886a01e40e805c02a41300910438160032008,14,0x114847d0ad81ea86788ad115ec4980890928124f203a40041256⟩,
⟨3224,0x19ba08c02601200580208064010005,4,0x7615a023e9256⟩,
⟨3254,0x1b23d63e9b81ac0d4060026012007102c0124032005,14,0x1aa00e024b6496092e07cf19304980890928124f20a2092b02c8⟩,
⟨3203,0x1b23d3708c43500f907902a41300910438160032008,3,0x320c7620e9a⟩,
⟨2667,0xd6383e41c20d904381c40c0049,29,0x94a149025384380c30190632d81440c1323ae425884a098a14d641f484489451380265c8909143250249e4465800810f828f885082c8⟩,
⟨3091,0x1a6e08c02c41520980488160092019,10,0x2668cf3046807ec3eb87aa24c00a2092b02c8⟩,
⟨556,0x358e0f906c824410e0710300124082019,39,0x2a945f30581099a2e00116023403f61f5c93009bf10f80a2007491d915a2304c76209c21d342bd8618087012de26305358008228644849409279132e27004a288cb2142371092b02c8⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨556,0x1ac707c83641220870388180092019,41,0xc171624135c46688a201f4213c42681ad1776255c92e07cf04582b3c6098af6137e21f09348bc71d343b10618087012de2630004114322424a0493c89971380251446589c214d6127092b10a1⟩,
⟨556,0xd6383e41b20870388180092019,28,0x1ac063c1aa01ad24b6255c92e07cf193008b0144094524c027004cb912122b84a0493c8008131821c04b78a6b1196495885082c8⟩,
⟨556,0x6b1c1f20d904381c40c0049,56,0x3c82c4855988cd1144476c8eb884f109a2b3c5668be61776111857b035401ac40106b7018f038a06b44a3925c089e1108228044d04583b1074d0c3024d221c05e3898c12de2708535894524ba49804e009bf132e44848a1915c250249e4465800b001021f092b10a1⟩,
⟨2667,0xd6466902380ad04c024411a0550208080030005,10,0x9304dd114410a063e0c7a24d2498c92e0450⟩,
⟨3003,0x1b50d91ea734dc0f907883b01d00d006703341800b0050827413008c0438130030014,23,0x29e82ab0f2a07e048d88ed88981b9216049409279089e497492e045024ca1d7021a044d24c042846e21256⟩,
⟨3003,0x6d43647a9cd3703e41e20e806a03341900c004c024411e0880438130030014,32,0x2072224890212001c9846c08d791f506a02c105528bbb089e49741e68d04162431e86f5044a161c34587758ecf161e1134930125c08a042846e21256⟩,
⟨3003,0x36a1b23d4e69b81f20f107403341900c004c024411e08804381600aa018,22,0x6f490e507ce2eec68b1279124c03b40c7884524c60020682044a161c3b3c587844d24c049702281256⟩,
⟨3046,0x4001fa0f107403401740b00568274122088,11,0x30848da0dc9246448dc6390f2a18f43bc88508dc4⟩,
⟨3203,0xd91eb1f539a6e07e83e41a00c005802b413a09804882200e0018,17,0x43c108a28988160a1117cc439451a1143250249e4226926024c649702281256⟩,
⟨3254,0x6b1c1f20d906481800b4005,11,0x7144a3901d203c265c890928124f2232c92b10a1⟩,
⟨355,0x6b1c1fa0f906c83001600ad04e82441100700300154030005,37,0xe2e1d9039082f4816324fc4228521096a17de270868c90e5190643dc4a2915c250249e49348845196c110893009c024dc26fc931925c08a0265c51a08cb124c24908509256⟩,
⟨3203,0xd91e9b81800a804c01c8092018,8,0xc2a17a421e1143250249e492e0450⟩,
⟨355,0x6d4358e0f906c830015a09104781800aa018,35,0xf9c0b188a208942eec587094524f249a4076818f144c3a3051a022c089a2bd86418924108a32d82211260001049b84df926324b8114046584431380265c92b10a1⟩,
⟨355,0x358e0f906c835c1800ad04881800aa018,49,0xab31a2c3fa073e0eef219e42fc5e601e002c62bd8005892623ee38b88eb91b323b62f087210e9a1d1828d02268a261906232c1160845196c1108930000824dc26fc931925c08a0110c4e009971adc401093f0a42212024908509256⟩,
⟨3003,0x3757a6ece886d82020f907b03c41800a604b00c0040011,9,0x7900e3014a4328868614f4453c94087cf⟩,
⟨3391,0x1ac707c83c81d00d906002c015a0a904802240c0018,57,0xbc11f623347870f1b177642280e28947212c48dc8eb8e2e1cac39547210e9a2242113451a022c1dbe191833288a2005c0d50227842e08680a3092e9114250249e446585680f9e211465b044224c00020937126924c6497022809bf15f02bf022189c0132e495885082c8⟩,
⟨3565,0x36460f906c83001500980480180030008,28,0x190621144b78cb611c4013093685e924d21b084a5125c00101e946ba8434088411402219260138049b84df9143250249e48509256⟩,
⟨3565,0x1b2307c83641800a80480180030008,24,0x128e29244ab861502981b942f587d30014498c423926924da36b06d709971b4c36ec6f69143250249e48509256⟩,
⟨3660,0x1f20d90548264112060,6,0x9348a9724da2be44cb90a1⟩,
⟨3391,0x6f5c1f20e006c83001600a904802240c0018,34,0xd8086027a195869f81ad13840a54221000824b811401aa044f24ba49943ae043424c03310513022c108a49b84df8afd0886270093692691aea393092b10a1⟩,
⟨3391,0xd9183e41b20c004802240c0018,52,0x142a3ca80690f940cac394872a8e2e23b83e4482290b31a7e2288746052a144c28d02b4022c24da49941d087cf108a49a43ae035424b82bf057e80081aea10d022784500886393074d0ded052a497493009c024dc26fc88a128124f233108509256⟩,
⟨3660,0x8c01f20f107403841b20b8,3,0x3e4485990a1⟩,
⟨461,0xd646a6f4819ba118087422010007c83c81e20e806b833418c0b004c024011008701800a0040018,14,0x4881cd11f623347880f1c198849702280354089e49740058008⟩,
⟨461,0x1b2307c83641800a904c02400c0018,55,0x2f2c3288bbb14f407348020d6e211407144a389c21c9847888ee11d7159a3a304510a26146814a81160845196c15a093683a10f9e49a43ae035424b800206ba8434089e1108228044324ba49804e0126e137e4450890914f250249e46620d3f0c743a6892b10a1⟩,
⟨461,0xd9183e41b20c005482400c0018,43,0x1cb834308851f2a43ac468123f20dc02fc29511da23ae0e882ab8c4b06a83afc92d8a340ed0497016307d30014498c423926924da36b06d709971b4c36ec0e68e9a0c74445094092791a7e428492b02c8⟩,
⟨461,0x6c8c1f20d906002400c0018,15,0x49a4005126d00e8265c6d302961bda073492e9260138049b84df90a1⟩,
⟨1367,0x6c8f5340f906c8300150060,23,0x18540a60a49108e251c35f0dac1b5c36986dd876812ae17ac3e98d750014498c9349143250249e48509256⟩,
⟨1367,0x6c8c1f20d906002a00c0018,26,0x4b788e2190610f02f48845196c252892e00081aea11082280443132e49b42ab9260138049b84df9143250249e48509256⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨355,0x6c8f58e0f906c83000c0018,43,0x1a0476785c102c640106b701c5035a251c72611dc23ae2b345130a34045821143ae0cb624b82bd800404461aea10d02210450088611344cb9260138049b84df9121250249e40e6863a1d34155c92b10a1⟩,
⟨3003,0x10e871833419807d03c41cc0d606883201740a90500264122087,8,0x16383d248000d1b1a3037108509256⟩,
⟨3391,0x6c8f58c0f907403581900c005482440e4058,56,0x114833bc32b88b50d460b8c4ee08200d4e065c04806950dc621c051a0bbb14f43e5487590d6248247e48df88fb187047608eb8b8e171a17605658cf922b8463c94092791d3400283e985e20c740d601e68d7515ec2a5c42392641f4e3eb0931926924da49586e210a1⟩,
⟨3565,0x358c26607d034412204c,5,0x10531a2822984521256⟩,
⟨2851,0x11086401a20cd05802b41520a004c824410e04d,2,0x45e8b23⟩,
⟨3014,0x6c8c4cc1d007d03c01c00d106603200e4058026812408e005,8,0x178c2060468100b207a28d047d9256⟩,
⟨2851,0x3647ac60d483e81e00e006402a413209103901a00b0041,39,0x195c5918170178c37b47a48b1c1044065c47d8b35241e46ec8d991bd23b2476c8ec11d722b84a0493c800a152e178831d0358079a211c9320fa71f58498c934926d146837108509256⟩,
⟨2981,0x1b23d6308903500fa07803801a20c8054826412208e039016008e041,27,0x2e947a48657178c05c04520c19241a46c494092790014178831d0358079a2bd854b884724c83e9c7d6126324d249b451a1256⟩,
⟨2040,0x1b23d6303e41e80e907003441900c005482440e4058,67,0x206082988d005ca29a466b87f30ff01fe825186870a28137426b8d461a56390833a86570c8e06380b80ded1e922e205c291b9174a065c04808fb229e45708b3128124f2002854b925c0ed0211c9320f420dc628d0397871e06b00f346550b2321d63b1075f8a110fa635d47d38fac24c63a682f1126924da18e892b049c⟩,
⟨2042,0x1a6c11287f03b814008003e41e80f307483801800bc054824406002c,30,0x6a38cd70ff41a1c26e84d71a8c34ac72106750cae191c74d125c0ed049907d38fac1e841cbc38f035824c60f346ba85e20c741f4c8509256⟩,
⟨355,0x36460f906c83000c0018,61,0xa6f1db20b7c09e86650ff4024042d0f4917102e148dc924c245a48685528c220ff02c8c37190eb14683b1084e909c1d7e284469f8a49108e251c7d38dac1b5c36986dd8af606b0255c7d605e20fa635d454b800a24c649a493681630c74155c1e681cd128a453c8ae128124f249588508dc4⟩,
⟨461,0x6c8c1f20d9048821c0c0018,58,0x6978c7a1bd603b81fe007d0e2e2bf057c030518462c1468c91b3146847c48f691e40458112c3e00845213632d84c6126d24d217a4931925c088411402268448088e25f892e9260138049b84df9143250249e43fe0f9a00104204526109021d43d085e909b702c642846e21256⟩,
⟨1367,0xd91eb1c1f20d9060821c0e2060,14,0x422901e178e08b04c6099724dc26fc0040a4c17a426dc92b10a1⟩,
⟨461,0x36460f906c821c0c0018,34,0xc7890b01ac03741aa094724b620b06ce862712ae49705e385eb24c649a49368557146807100e69090149842045e90008128a45709409279136e058c8509256⟩,
⟨355,0x1b2307c83640c0018,9,0x9771b3a36e02218a94039a058c4e010a1⟩,
⟨355,0x7c83640c0018,13,0x9461b7836ec228095724b8498c934926d1196058c92b10a1⟩,
⟨461,0x34d812805401c4092019,4,0x2241b8800505eb⟩,
⟨2040,0x20503901a4092029,3,0x27583088612⟩,
⟨2042,0x1b2207c83801b2060,44,0x3aa08bc077800d002e022808807f8222a08cc0c78162108e407483c091a124c06b84b80946128a126892e09570ed0002c0748fa71f58498c1438476027817ac4db849b02c60028934926d1196495885082c8⟩,
⟨2072,0x68fb3a007203401600aa04902200a4032005,21,0x1d5045e03bc0068017011404400b1091a24b81da0005911504660a1c24d047601d204f092b02c8⟩,
⟨2092,0xd1f67400d0058014806401a005,7,0x450088f008a05fa126823b1256⟩,
⟨127,0x347d9d003901a00b004902200a4032005,13,0x8ff00fe2060119849a12ae03a41438476027820b092b02c8⟩,
⟨2072,0x1a6c0db04601e60b802c015c052019,17,0xe070e3a1cb42798422022c08bc077849a0936497093180e900140a1c23b02c8⟩,
⟨2430,0x1a6c0db03d81820b805902bc14c036,3,0x3bf8392072d⟩,
⟨2430,0xd7a69b02000d606a02e01500a00340160092019,34,0xab89d712fc16e0025811f2280447888e08181e8443a883811e40f8024ec4858190031e01fc00507680ff8126c7d38fac24c60a1c23b05eb1492428492b02c8⟩,
⟨2042,0xd9103e41b2060,32,0x2d61eb488e0f730c2828444bf084714923898812107d213642243fd05eb129226dc7cd07fc12ae126c005126324d249b446589450934058c8509256⟩,
⟨2072,0xd91e9b01f206002c00a4032005,49,0x3dd1016105012b871a0b70012c50888181f2a47903d38e2012da28d05e38a4c094400547cd0bd2099c0bf40ae89571f581d2824d8a9724c612688a1863a01d204f001c8476050e1604082042201de448494092792142127092b02c8⟩,
⟨1995,0xce803e41b20c10340180052005,70,0x70207a30cce38345df905323c822983e5909b1e8443ac8750a34161c26305e9004100fa08b054a83e5108a49682510cb624b613cc267016b05fa495c4ab925c138049b84df849a0c7403a409e00390b020410211126d24d220603fe0f9a02201b9c08985b80834012c8a1828708ec03bc0b19121250249e43fd094524ac127016410a1⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨769,0x2000f906c83040e40680300168052005,61,0x9230b1c0c044ee02f005e8023c485025700fa04741bf8717006c3d088751090210247902ab8bd20f802a184e0115c0c7403a409e05810208108807791210ff83e6808806e7022616e00259143250249e414384760f9625284228cb624da49a493709bf10301fe80b189450938428492b02c8⟩,
⟨895,0xd6384041f20d906082a00c0031,8,0xdb6263051a109b1fbc27003fd10a1⟩,
⟨769,0x7c83641820720340180052005,50,0x3e82f90c8c12e018080e902201c5c7a1042201de1f2c8750bd223c81f003fe09c00b70012c1438476108a40784c60a8606fe18e87cd06e70226450c2c0810422424a0493c926d24d249b84df88180ff4058c4a2849c1b88428492b02c8⟩,
⟨769,0x3e41b20c10340180052005,23,0x29301808bd2150c0dfc3738113228618e82c0810422424a0493c926d24d220603fd0163128a3e6892b10a1⟩,
⟨895,0x69b41f20d903981a40c0029,10,0x471094a12de253893709bf0ff449b493490a1⟩,
⟨769,0x1f20d90608180052005,28,0x13182a18682901e1fbc330842286270c2a0dfc1808f9a24dc26fc31d058102084484940927924da49a440c07fa02c6251492b10a1⟩,
⟨895,0x358e0f906c83240c0005,10,0x485092f123a272065b101d2036407892b10a1⟩,
⟨1995,0x1a6e06002a00b6031,4,0xf9e1b1c4ab9256⟩,
⟨38,0x1f20e006c8180052005,62,0x8d788c216242c101aa08cd11f60ad8182802604ea0aa080210880248006c0c781c5035a251c3e586e714682a540898c3024fc496830a8a42007825bc4e11260138012688a1915c0c740a1c23b00e9027816040821121250249e4180884506fe49b4934926e137e20603fd0163128a42841641256⟩,
⟨694,0x6c8f4dc0c003901a00b005502480a4032005,25,0x17c096a156c4ee06c20f9e0adc17e8124003612688ae063a050e11d809e01042242044c8a1928124f212701641256⟩,
⟨2251,0x36460f907903841b20cf06682c00e4070,7,0x48c878d8a1d2128426c51a10a1⟩,
⟨2251,0xd91e9bb3a226607c83841b20cd060029812c07203801b80ce05e02600e006c0310148090042008,24,0x23ce494438b905a1e84232c8298f66111209607a684bd0ab8157439486c20f9e49e431d109b14681b9c92b049c⟩,
⟨2455,0x4cc0f305c02dc1600af053028013e0960438180098036,5,0xb6d110a1c748758e03⟩,
⟨38,0x35ec0f906c8180052005,74,0x8270f2a217e28744cb92321ab63d34701872c0cda2a583e804f302ba232c2da8a0313b822880c8018e04e623ec210041e022c016448502b6083416e03738a340096044c0880c30149023884e0049a2286457031d013c007211d81438581020810880779121250249e4180884506fe49b4934926e137e20603fd0163128a422484d907d004c428492b02c8⟩,
⟨38,0xf906c8180052005,28,0x306185425c094e0f9e252892c0026108a0dfc180926d24d220604a289c024dc26fc0b19143250249e43fd063a093837108509256⟩,
⟨38,0x7c83640c0029,57,0x23d108a1cb85378ddd14ee3db0134096f13843f847f1109e213e426c51a0a861c403e68680023e0afe160492e023712ac1d9c7d5925b24da491492d126915282a445498a95001400200130476050e251493009c024dc26fc24d016322424a0493c87fa24ac42846e202c8⟩,
⟨573,0x7c83640c0004,24,0x124440783f087d024da26dc93485d5152c00280040945138049b84df849a02c6448494092790ff4009892b10a1⟩,
⟨694,0xd4e69b82300c8060026010c058,3,0x1f403f08a96⟩,
⟨769,0xda86c8c4cc23008083e41ec0f1074029810e06002f01600aa04902200f8028008,21,0x78513fa27f84fd0bc904ea414c46808851bba29dc1f38a6f21cc43948ae11a0250249e49230dc4⟩,
⟨545,0x1f20e006c83000c0040,63,0x47685e111e51ca41c34764030124821c505e5872c0e5c11e81108222045e13386b7108a24fc03e80c781c5148406b44a3896f138403a414405ce146849704ab87cf1d3428982f512640fa0009811602b622424a0493c87fa13802514422837f047a49b84df926d24d235d424d01630938495885082c8⟩,
⟨545,0xf906c83000c0040,41,0xb521794160076881071c841cb07170bea23b839301108a261d3417a893205ce0fa01f3c0130a3404580ad8890928124f227004a2884506fe08f493709bf24da49a46ba849a02c61fe892b10a1⟩,
⟨545,0x7c8364180060,62,0x7cb10e521ee42281f381c5035a251c0c70b80114425bc4e10d161c982cd491f91dc23b247685668581144c3a6857b0c13099a00ec2f48c98046807ec23e87d7044228d011602b6051021141bf926d24d235d44a29260138049b84df849a22424a0493c87fa004c03a411e816324ac42846e202c8⟩,
⟨556,0x37afa6e08003841ac0d406783041600a804701600920440140078032005,22,0x2e3811d0f3c2428706803809e6133889087fc0baa496093692690bd6014814405e90934127092b02c8⟩,
⟨556,0x6f5f591a6e08003e81c20d606a03041600a804881a00b004902200a0032005,26,0x18108a6207a1cb800a847a0b2c08bc1160b12119a234013a8277093444848ae00e90baa49a42f5925c0bd20a2092b02c8⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨38,0x3e41b2060,78,0x499078514ee234c7a8879011d2414c468070e114c29bc2e3872e1fa8047402c89dc114424280c8018e031e08b05088e4c249847903d68e20198417bc1440a381c4c426c4228557218a2fbc65b126d1e8443ac87510d6219c4240526108112ae3eb092c12690bac17542f485eb136e3e683fe0221047a00988d01121250249e43fd049a02c649b84df89451380495816410a1⟩,
⟨355,0x6b1f3a00f106c83041600a80300124032005,38,0x91191f1135a1ef83a809631bd608bc0cd04d7099c014807d018f122035d04ab925c128a1ff04cc1121250243f493800e905103f6868c8ce81984271887f002624ac127085082c8⟩,
⟨545,0xdeb81a00c005802b012408804001c00a404201e00a0040010005,15,0x44dc8aa833303bc0bd015b801504e609d4005914322b804f024e02c8⟩,
⟨355,0x358e0f106c83041600a80300124032005,39,0x445c89a01d50666055c27289e2122006400c78221007203bc0820476141617a40b183cd198425144e0000b0ff826ec8a181b822424a0487e9270133043f801300e90510495885082c8⟩,
⟨251,0x1ac707c03c015009802480a4032005,18,0x6ba016701f606e0890928121fa21d452790ed146a43f087f127624e0495824e0dc4⟩,
⟨251,0x358e0d906082c01500870300124032005,64,0xf72297c8f891bd10b421608d991af0e5c319023d047e162431ec11788cd1144135c2670354109e213407d03ba03fe244092d8e2612ae3eb092e05e901f6018c93481cd146a21d40b18945138049cc3fe09c621da293c4cc127624fa43f087f11212286457094090fd24e0009807482882142495824e02c8⟩,
⟨355,0x1ac7d3703e01820b10540160092028,18,0x1dd0a3512ae21e419d85ef0bd217ac3fe127624fa43f087f115c250243f49381256⟩,
⟨251,0x1ac706c83041500870300124032005,16,0x226186c0b186e701f625144e0127d21f843f88a1928121fa49c001310a1⟩,
⟨251,0xd6383641820a80438180032005,56,0x1602391463e104e1da03bdc4f488a21c0806500c887a3161c00542798d191fb40bf401c816e211035b86838910027811d81438e261ae805ac4ab8fac0bd6498c423884501f6251493712730ff827184dd899824fa43f087f1121250243f4938002601d2495885082c8⟩,
⟨355,0x69b01e40f10708304152087,10,0x2ec8af6038818e87d38fac24c642846e21256⟩,
⟨359,0xd3604602000f807803841bc0d406403181820a904c025812208702c00e003c005,30,0x8660d2b201c38f07370b4803c43cf06a091d924521e780c087c00f5a002c3fe0e990be018e87d60e2615ec13a42670b0e09e6498c92b10a1⟩,
⟨545,0xd3603e01e00e106a03401900c606082a4130096048821c03c006,30,0x8660d2b201c3cec71e0e6e17962d206a09226235e077c55405d8166a2d0874c85f00c743eb07130af609d2133858704f324c642846e21256⟩,
⟨359,0x69b02300f807803841bc0d906a032018c0c1054826012c0910438078032005,15,0x11e839681670f3c41881108b0e09e6251400587fc24c617c031d1256⟩,
⟨556,0xdd5eb23537a6c070830415209d04b024410e05802a80d8028005,16,0x3220f9c4510fdc16781c405e5872d1d3217c031d0e2624c62bd86f59256⟩,
⟨573,0x3757ac8d4de9b02020e106c83181820a904f027412c0910438154088014,28,0x153a46bc2ed0c1b1922228865507bd07ce2aa05510fdd1fb841884a287fc1d3217c031d0e261f4e3eb09318af61bd642846e21256⟩,
⟨556,0x1b4ed90ea6f4d80f807803841bc0d906403181820a904c02581220870388154032005,41,0xbdc13d20f9c0d488a21422345483011d9030238505a487c0047a01c801c847a045837ac26b84d80a12059c4a2927321fc1ff0890928121fa03a474c85f00c7449707d60e2624c6249892b10a1⟩,
⟨556,0xd6383641820870300120032005,66,0x6f804d7135a136091204f30f741bdc52f88cd048822881e383c011f61cb4397036b048611e81d382840b001d281aa022c146a058c80210881adc0714090094924b638983b4095724b817c09318847108a251493712730ff8271887689bb133049d893e90fc21fc4450890928121fa49c0013063a01f6495885082c8⟩,
⟨573,0xd63e9b01f00e106082a413008702c0124032005,40,0x10b21cb853b8a6f08f43f747ee022f069e133847d80fa077407fc0900949146a21d44ab925c02c6498c3fe10ed149e49d893e90fc21fc44848ae128121fa49c0074828824ac127016410a1⟩,
⟨769,0x1ac7080836418206002a8124032005,46,0x8911133093c0ccc01c84b608f4041c4ff872e13ca21640d300d614ee29bc13c8a3510ea3f747ee0fda14f425143fe09c621da293c93b127d21f843f8890915c23400a2048e818f01f44a0487e9270004c127092b02c8⟩,
⟨770,0x1ac7d4de5d82000f807803841820ba054828010e0580248110010005,19,0xd505a480d600c628d443a927321da293c93b127d21f843f88ae128121fa49c092b10a1⟩,
⟨819,0x358fa9bd3767472ec10007c03841820ba054821c0b00490220084010005,15,0x2f6868c81c4060447643de05610b021ff087690fe1d323a248509256⟩,
⟨827,0x6df3643a6ece884001e20e106082c0152087,8,0xf382bd87608d1903881ff092b10a1⟩,
⟨819,0x358fa9bd3704001f00e106082a410e05a02c015809204400f0070032005,33,0x85804f228d419d84bd093c448c88b01d50e5c087808383331d12133425004ce24c0002c87690fc21fc49d8890928121fa49c0074828824ac12706e202c8⟩,
⟨895,0x1ac707803641820870300154032005,56,0xf7448907448729135a375c1a7834b10b403580318279146a21d493987fc21da293c93b127d21f8457083a09260e5c11e84b1819a0e9c00e4199830101f4063c48e9269047a03ec0dc0998138c43f84e0112105104a0487e9270004c08b04a290a11b884958164049c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨819,0xd6383641820870300154032005,44,0x159e2c106740af61d8234640e205ef06fe0c1400b059600720ccc180894901f4063c48e89c021da43f00dc1121250243f493800e90c743a641441269047a08b007d8998138c43f8013094524ac428424e02c8⟩,
⟨895,0x358fa9bd3704001f00e106082a410e05b02c0124010005,50,0x3528a13104009b40cb8a6f07703f4c36b035413d227944510b49249006400c7006323dc0c0851a887509960cec93987fc21da293c93b127d21f843f88ae118f250243f49380e9912ac255074484cd09564980272895724ac428424e0dc4⟩,
⟨251,0x6b1c1b20c10438180032005,51,0x9b442c067012cc19183c189ff13ca199053b8a6f129828d44ad8fdd1fb83f6853d037f0970130c26204c612ae241c1999269047a0a2011600fb128a27004e3127624fa43f08d001b822424a0487e9270133043f801312560938371016410a1⟩,
⟨556,0x22110e86a01fc0c606082fc1740a904f0258122087,3,0x2a7467b8af6⟩,
⟨556,0xd63e9b82020f807083641820980438124030005,75,0x21683970159055e17f82f4822c0f7a37748f891d9248446cc8d891b0235e35385820b0018f637ac6f2842809c8111c0cd03541144249406b03e714de28d443a8fdd1fb842688310fda14f4251493987fc21da293c87e127622864570228844d089e497421a0d6e200810fc076926924c64970228018f120e110893001b822424a0487e927021fc49581640dc4⟩,
⟨573,0x1a6e08003841bc0d7068033c18c0c1058026012208c043818009c018,29,0xecf16023c087248f99207040dc4d687c30896231491111f12412480046111b2236646bc5890b040ff81144226926024b811408509256⟩,
⟨819,0x6df369b97606082400a2049,4,0x77028d41aa01c4⟩,
⟨573,0x6b1c1b20c1054021c0c0005,52,0x47a111c19988cd060a09d40ff801600c60a2409e0a0b0bd2251493b127d21f84570227925d12924220802043f01da49a40c78907088449800dc1121250243f4938022c108a498c92e045024dc49cc4dd80fb1330271887f00261380495816410a1⟩,
⟨251,0x358e0d9060821c0c0005,59,0x27880d488151144065c4668d1511f62ac0555828c052a46cc1810a3510ea47c419d844b1d123a6411e822c031e21149349263120e4970227844208a0113422880fb128a497493009c024dc49cc4e310ed149e26ec87e127622b806e0890928121fa49c04cc10fe004c428492b02c8⟩,
⟨251,0x1ac706c83040c0005,43,0x17b43de04760ea000e4250030101f4241c92e02881c4a25587d5925b108a49682218a9715222a5407d81b822424a0487e899813762718938094524c02700937127321fc00983fe10a124ac12706e202c8⟩,
⟨556,0x69b01f00c105882600b0005,10,0x940912121fa05ac66505ee1a0e3eb09319256⟩,
⟨573,0x6dfb4d812808003841b20c906082c013e09604880a4032005,35,0x3be47958ab80c5a2844731811f21ac3810705123620dc48b88e987c30f7646cc8d78cdc20342bdc585101420381ff07d607681c4c498c31d0b0e152e42846e21256⟩,
⟨769,0x6c841f00720348190092029,7,0x29004f0927d0c24186c93f1101⟩,
⟨24,0x3643ac608003e01c20d906080a4032005,66,0x6ee9050114c228482992421c1a42648f811ed0f481e8c3e1841a0b703810025811f0602345451788a40320073400c0847047a0f944080b0e0944005427984ce08440bf401c80ef020805ac09e0476050e18e888087fc152e3eb03b400e9045812684a28e2624c649a4936912122864a0487e8dc424ac428424e02c8⟩,
⟨287,0x358c14808c04001c20c105482600d005802480e0010005,13,0x18e114809dc68a88fb069e1d2806a1263152e49a49369256⟩,
⟨573,0x69b022009804801c4092008,10,0x12183b8074e16001aa076824b649709319256⟩,
⟨770,0xd90e9b02000f806082c014009802480d8050008,29,0x7241c9017705a88cf715ec08f451791ee0b901ee83dd87c717961cb454b9114250243f48f211d90f783a642f58fac24c61ff08509256⟩,
⟨287,0x6c8758c10007c038418205802480a0032005,19,0x284408f818108f40c08144022c09343898931912122b84a0487e85eb24d249b492b02c8⟩,
⟨24,0x1b21d6304001f00e106c8304032005,33,0x72d03f81f1c142058020e00d3c5a4901a20284070423811f0f783a642f5801822424a0487e87fc152e3eb0116049a128a3898931926924da0b208509256⟩,
⟨287,0x8003841b20c10548180032005,48,0x7211e80b3823c20f61cb45e80b7b142224ac2ed0b5117840a200da91d9108e418447d87bc16b02bd85a481631d3218e83fe0a971f5808b024d09451c4c294c8788e531994252c00c002612ae498c934926d01f6495816410a1⟩,
⟨127,0x1b20d3604600b004901b80a4032005,15,0xb5403f818f1210047417e89571f4e3eb0931849a01d2294c23b1256⟩,
⟨127,0x1b20d3603e00b004901b80a4032005,24,0x13ce064093d0257001a20b087f91400ff04a0488f111b224201fc7d38fac24c603a4529828708ec04f01641256⟩,
⟨127,0x8003841b20c10300124032005,45,0xc82136637145828d19168605b8844092b236646f48e481b5244847c48f687bc0f741eec7a6072d00fe21f03fe0a971f5808b024d09451c4c43c4665094b003000984ab92630bd6047c934926d01f637108509256⟩,
⟨24,0x4001c20d90608180032005,10,0x83b101a2038211c03f8018004c49b407d90a1⟩,
⟨127,0xd90e9b01f00f003900a4032005,3,0x187c08c8a2f⟩,
⟨281,0xd36087432c0fe079831817e0b604f0260122088,6,0x6b38a9d152e3eb09319256⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨281,0x69b01fc0f807803841b20d00648304032005,51,0x39087680d721c08379408c87bd1690400c8db11b0235e2aa02ec0b3519b80d343a500d408f41cb47a487c721d63a1057e8e990bd601fc890928121fa41d8524901a20381ff054b8fa71f5825244ab90fe045812684a28e2624c649588508dc4⟩,
⟨287,0x1a6c07c03c01b20d606a03401900b00500124032005,22,0x59a84870bd641b803f8a2f2426484483b0d771492251454b8fac1292255c93190fe093437108509256⟩,
⟨355,0x34d80fe07e03e01e00e106c83541a00c10400124032005,48,0x140623f480707511c861e4061612260f7a2cd474c8b4819f22aa05510af6039a08f40d31143222829dc5379281145e43f4484107e1aa006d849307fc152e255c3b40fa71f5808b024d09451c4c498c08c82881b88428492b02c8⟩,
⟨359,0xd3603f81f00f007083501a00c806303041600a904c0258122006,24,0x153a2f2c8d781e2183614243de8caa166a08845a40aa815442bd83fe0a971f4e3eb071312631d3237108509256⟩,
⟨24,0x1c20d90608180032005,34,0x88a023d250228bc87e8cca02ce17ac0b710041adc047c0b18288108e04647ee8fdc20c43f6853d00181c4c002c931822c093449a493680fb004c251492b02c8⟩,
⟨281,0x1bd7d4d04041f00f607003641900c104b0154032005,40,0x18ca353471187160e302f2c182872d0bd6006c23d04760ea016586f5803912c6135c26703ed00a447208f380fa031e0a2090a88471af4251454b925c24c649a424d00e92242495824e02c8⟩,
⟨287,0x37afac6056827411a0550120050010005,5,0x191114800546428305⟩,
⟨287,0xdd5eb184481b60ce06682020f606082fc16e0b0054828012c05802a8064010005,36,0x14de1dc08538a1512c631b8632811f1a9a1c5823d074e0b2c1d3001c8e421b8a13cc76b8e0717962a5c7d6126324d249b4074912123344a0453d0e991f7849588508dc4⟩,
⟨287,0x6eaf58c228112088443a19008083d81d00d7064830417e0b0054828012c05802a8064010005,38,0x69610f81a8039085378d1109e0333453805d800721d2823d0f3b0e5a3d2408f8a771f783f187d612630934249889092810c743a6457e8a9724d249b48f111bd238849588508dc4⟩,
⟨355,0x69b038019e0cd03781820be05c02c0140096,12,0x16dc371477b8deb0f7a1ff054b8fac24c642846e21256⟩,
⟨359,0x1bd7cd1088443a0c105f82f01740b8052027013005802a8134088014,13,0xd2a14ac3cec1f68e0709c035006e284d7124c46f48508dc4⟩,
⟨287,0xda76c8758c10107c03d81e40e006f035c1920c606082a414009602c0154032005,55,0x39885e58a9a153a31e86f281671df4390876f88a4216233345a68b4f19b60d500390284023e3ef07e30163237a472492a923123b247688ec11d71d0e2f8873f0be11d5c2bf474c8a9724b649707d38fac24c603a4116049a24d249b494090fd24ac371085082c8⟩,
⟨287,0x6c8758c10107c03d81e40e006f035c1920c6060828012c07202c0154032005,33,0x11fc189c2a94408102f1a202bdc00a82fd00fe05ac09e0476050e17ac08f8a971f58498c074822c093449a4936927d1480448494090fd2142371092b02c8⟩,
⟨281,0x1b21d6304041f00f207003641ae0c10390154032005,32,0xdfe4a0c621872d1d5c2bf423d05eb0e9404106750e230b02047c08c9263152e08b024d126924da251493e8a4022424a0487e908a1adc42208021256⟩,
⟨287,0x1b4ed90eb181f00f6079030414209602c0154032005,60,0x1bd0377476b8f511b8a46f43898718248c2ae08ec91d823ae310c72c08cf17c43ab857e8bcb04880f00423872d0e5c2290121823d08f41d4001883a7050828bc2f5874a06a80710151010419d4160454b8fac0ed0496c92e126304581268934926d2228448494090fd1b88428492b02c8⟩,
⟨355,0x1b4ed9084001f00e006c83041740b00548280130087,9,0xd7a17c4484c8ec87bc1d321ff08509256⟩,
⟨24,0xd90608180032005,58,0x91b11b31e2c306c6880af713d22290587084703280644279801b010200e417e807f02d604f023b02870bd6058c08f81191adc4228890907824fa4a044930a4021fa06b84e18970128c272400c022c0934251487f0026152e255c9320fa71f58498c934926d01f6495816410a1⟩,
⟨24,0x6c83040c0005,40,0x121e063c02c00d622b821b893e928106660a185178a4021fa49d81aa01c4138625c04a309c9108e2cbc6ce899608a0006092d895724b82a5c931926924da03ec4a290fe004c0b208509256⟩,
⟨251,0x1b7cd90e9b02500f407883341880b004c814409204502080c0010005,10,0x73e0ec11b2c17ac827004c13d2200c0c8127d⟩,
⟨281,0x1bd7cfe03c41da0cd02080c0022005,4,0xcae03487758a15⟩,
⟨287,0xdd5e9b03e00f107603a01a00cf06002c0060020,16,0xcf219b42940a771e0829e87948f281e541f4c7d38fac24c6453c9409256⟩,
⟨355,0x37ae04401c8030010005,3,0x542cb03f5⟩,
⟨359,0x37afa6ccbb03001200440180030010005,16,0xcd0145418b031c099c00fc0b182042228453c1c1035424c61f4c24e1256⟩,
⟨251,0x6df3643ac6cbb03e01e80dc06203001600990480124074005,45,0xf27218829e872292360a5031c06f5120709f0195c26b84ce11260218042030502ce046407d88a411f600b8517821a07440a181c102c606a81f4c92e12641f4e3eb0931926924da44508a1914f250243f492b02c8⟩,
⟨366,0x1b4ed90e9b02500c00540124074005,7,0x13030d82890d8617ac3e982c8⟩,
⟨545,0x6f5f6f9b21d6303c81e20d5054826412809104381600ae049,46,0x7830e622188295c60c0ed00810320463d05021b8a13cc606081416ec2df45bd8b130844233c79d91bf235030a48ed11d715622d9c5c78b8e1596311856a8ec11f5824ec57a8358079a498c934926d1b2c37108509256⟩,
⟨556,0xdebeb1813a09104681c4082005,12,0x2e0229032b8c7b18f449907d38fac24c649a49369256⟩,
⟨725,0x37afac607a02c015209904a024411c08d04381c4082005,27,0x34b479d8c8619102d5064811da237246ec8dd11b718522dd827984d809ae08b092e0fac15ea0d601e6926324d249b46cb1256⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨251,0x1c00d904c81800a8005,63,0x37146348b76171030a48ec91b9238846f48d891b0235e303016a8b12119e06644370a2f044236580b7035815ea0f3407d915c228649f449d907c20fc3fd86a812811480243c48c90fd138625c04a309c9128a1d884238996152a49684cc87d300303eb04ab926324d249b44cc10fe004c42846e21256⟩,
⟨409,0x6b181f00f007083641900c004c821c0ae005,37,0x100e21ac433883812260bb02cd468b88cf03322bd42f58a05058c056c5178945108e1f4c7d6126324d249b46c78dad1b5624ec88a114322b84a0487e8db52142371092b02c8⟩,
⟨545,0x3fc0ff07983c41c20cf,2,0x82d10b5⟩,
⟨770,0x27e07f036415209904881800a8005,74,0x2110b07080830ec377866d0fb219c83fb8685032e1cf040b89e1035629bc8268885207a251493f1101108e451c8ae119a2502493055910eb1422312c7a48b850e5e30706550d961550346439a8a7721fa36d43e9871e20e02a9c57a8fa71f58066454a925a1332265800c0d8f1276242c6d6894912ae498c934926d133043f80130dab01f6371092b10a1⟩,
⟨545,0x6c833c15209904881800a8005,60,0x14de41343c288a411a6212c0cb88d51028234039e83020e6a29dc1108945108e1f4c8ae11a0250243f46da924c24a22ac8875871e20e02a9c7d38d8f1422312c5540d190332265800c093b121636b44a489571b563eb093180fb24d249b44cc0af5152a49684cc90fe004c49588508dc4⟩,
⟨545,0x36415209904881800a8005,48,0x32e212c40a0885119e414c1108f4914222e146258945108e457094090fd1b6a2aa068c893b21d641c05538d8f15ea3e9c7d60199121625244ab926324d249b454a925a133226584cc10fe003000986d68dab01f649588508dc4⟩,
⟨545,0x1b209904881800a8005,44,0x49e1834144813c0d8617ac1109070154e2bd493f11010ec4211c3e98fa71f58363c8a1928121fa36d40cc890b1b5a25244ab926324d249b46d580fb152a49684cc8996133043f800c0026059042846e21256⟩,
⟨770,0xd9083e00e404902080a4022005,6,0x18086110198450c94090fd⟩,
⟨251,0xd904c81800a8005,48,0x76649449260b861e9204dc39790eb21d443a438f0baa0bd60c081d1038206a808840cc9114250224ec87e890b149236d46d58dad1b1e03ec3b10847132c2a5492d09990fa600604a4895724c649a4936899821fc009892b10a1⟩,
⟨359,0xd6365d81f00d906002641200720248110074005,46,0x6940d8f1d72312c8e391d918e031c46370e421dd637a873b8d46145e229032b84d7058c2be4043808601080c1488a05eb02ce4a0418103a2050c43f41aa0cca152a49683e9925c24c83e9c7d6126324d249b492b02c8⟩,
⟨409,0xdd589f84cc1fc07d03c41c206002c0154088014,5,0x3e7209a221481e9256⟩,
⟨545,0x6b183f81e80a603f41e60f107483841b20c805e013c08800c,13,0x2e9142a212c7dd88a412c642d08268fae108e49b487490eb⟩,
⟨545,0x3c41c20d905482640c0005,65,0xb0018f6351826b84e412c60668452092507ce29bc110806504ea23400cc8f4914222e2092610eb170a48988dc85d815502ac85d50aa71a32251492e0fa71f5803b457a8a9524b40d601e692630bc418e89348167031e249007d8847132c49b44cc0762133243f800c115c22cc4a0487e8db5004c37108509256⟩,
⟨895,0xd3608c01f00f007083581a80c80548264122087,29,0xb1c1e9240008df8d1a1a2e475c5c68acb0bb033e480710eb21ac4338839922923f23eb057a8358079a498c6cb05e20c7437108509256⟩,
⟨545,0x1c20d905482640c0005,52,0x24fa279452008150352344c0cb88a4119e3d2447d835116542e185920ba923680dfc5028a2f0442457094090fd1b6a36b44a2892615ea2a5492d0358079a498c2f1063a24d2059c0c7892401f6211c4cb126d13301d884cc90fe0030009892b10a1⟩,
⟨895,0x1bd7da76c8758c23106302a4132096048821c0d005802a8124082005,40,0xdde1ba40cd09f909c01e3073708a409ae1cbc0cb81e51832351839688fb195430a45c30b8e164847708da11bc001649707d38fac15ea0d601e692631b2c178831d126924da451c8ae1256⟩,
⟨1054,0x3757b4ed90e7f04cc0a904c82440e206802c015409a0490238104060005,18,0x4680a69102a335c3f98a7413ca195c0bb03e7035205c0076818f22b8463c9409256⟩,
⟨1105,0x6eaf69db21d63034419a0a904c82440e20490238104018005,17,0xcd70cae29bc17181a613ca20544678d1424c83e9c7d6126324d249b49409256⟩,
⟨1159,0x6eaf69db21d6307f03a01ce0e503d81e00e907003781a20c806302a413209104381c40d005802a8104060005,45,0xfcb170629dc7dd90cc219432907a492590fe629e877489e90cae2c4820f017607ce06a40b8100b206e22902288090032e23ec9320fa71f5803b40c7884706b00f3493185e20c7449a4936915c231e4a048509256⟩,
⟨895,0x1b4ed90eb1b2ec0f807b03c01d20e006f032018c0c0054826412c09103401600aa005,61,0xde21f6e0d403fa8a7a21941a1c86184dd1cca1e3073711af09ae1cbc0ef8c1b1a8c35306a9072d19542e206148b8523b246e45528487001649707d38fac124c2bd41ac03cd24c636582f1063a229e1b8c51792022418484090d124c06fe4a0487e87d324d22a5492d084724da428492b0dc4⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨895,0x6c8758d97607c03d81e40f007003781900c606002a413209604881600aa005,43,0x10784520f4908a22c700480197237e23ec8eb8b8d1596176067c837f10dc1b8c51788470fa649907d38fac15ea2a5492d0358079a498c6cb05e20c7449a4936927d148024908ae128121fa37108509256⟩,
⟨359,0xd905482640c0005,67,0x325c5870ef41b8a2aa868e0d461e920f9c6148b1c11482b2c8eb91e9237e46a08e58d161d822d6c5c78ad5163a0dfc802108821142de0520107821fa270c4a309c9044217886cb063a128a3eb04ab892601da2bd454a925a06b00f340b3818f124803ec42389960ec4266400c126324d249b44cc10fe004c42846e21256⟩,
⟨545,0x34d80f807003001500720300124074005,9,0x16e228649f49408a4021fa270c4e490fe⟩,
⟨251,0x6c82640c0005,27,0xc04308804c22864a0487e8db504420a2436185eb02ce249007d87d324d2211c936899613301d8887f0026003042841641256⟩,
⟨359,0x1a6ece884a01f00c806002a0074005,6,0xba06c224dc49cc87f07cf⟩,
⟨895,0x1babda76c874dd9d107903c41d00e106803001740a9048821c060018,17,0xad6183842d458b06b516683100622833215502bd81e692601d1842846e21256⟩,
⟨1054,0x34dc14009b04401800b604c02400ec0300130060010005,19,0x13f428a84250b3a00fc32887290e9e0d50227925d0ad01f3c92e045024c012706e21256⟩,
⟨409,0x6c81a40c80600180060010005,73,0x72e03321a146ee8f1f1e52492492192341cae3a445e5841e209c228846803b5076c0d501bf88fb04ec25144e31114228e453c8ae0443089e49743e790f401da063c0d7894908842114937127314223a3050701670868450c94090fd137643f82269260138027a4938126d24d235d400c127d21f6280c4ff05b413c4009892e045001f637108509256⟩,
⟨895,0xdd5ed3b643a6ece883c81e20e807083001740a9048821c060018,2,0x1bf8d19⟩,
⟨409,0x1b206903000c0030005,70,0x44b0c711dd639086f509630cac0c14214019a01a4005801609ef13dc05044fa88a2033200b8146056806a80dfc7460a0e142225144e3084524dc49cc88a0443089e49743e792650eb8113493e90f421f6249848d00ed035e2524221016724b8114021a126022864a0487e9270137649b49348d7501f643f800c0026138042841641256⟩,
⟨1105,0x35e9ac7cd203e01e20e8070834019e0cd06402c0130068032815409804900c0044010005,20,0x1e3422546f80305142a10a000b10c00b1c248c016014113ea4a0487e9270124c2468076818f⟩,
⟨1054,0x69b81f00f6070832018009804b02400d005802a80c0030005,64,0xe301e40289852814f4478878891d717c83a445e5841e0b6420844f489e208a23b0474608cd114428bc139827500c603701dd028c0ad00d5088a1147229e45702268443089e49744a484420f9e49f487a10fb031e2114937127321fc059c92e0450086849808a1928121fa49c093692691aea0b2092b10a1⟩,
⟨895,0x3757b7cd90e9bb3a20f107083001740a9048821c060018,4,0x6fe3b0493e90f4⟩,
⟨1105,0x1ac7d3767441f00e807083341740b00548280122087,18,0x5808c7c1dd43b3c8600bca1c922d645f28c4016ac2aa068a927021f62bd88508dc4⟩,
⟨1159,0x3537a6ece883e01d00e106302e81600a9050025812208703881a00b00550248104060005,30,0x9418f49162440f846688d014ee20543f989e202ec0f9c0d481961144114493990fe22b8463c94090fd24e049b493e90fb01da063c57b1256⟩,
⟨406,0xd4de7441f00e106603181600a9050025812208703881a00b00550248104060005,32,0x1796077c7a48b121a2e40f846688d014ee20543f989e202ec0f9c0d48196114449cc87f000b22b8463c94090fd24e049b493e90fb01da063c57b1256⟩,
⟨1206,0x37579fece8e5d81a00cd05802a414008803881600aa04d0220104020005,9,0x3501c843bb0774865607ce05c094080ed⟩,
⟨1264,0x1babd646a6c1fa0e106b833418c0ba05802a4140096048821c0e20680300124060006,20,0x19de39948d811af03be2ac058908cd0d2629dc85c0a7a12f2412c8c7928115ec34546e210a1⟩,
⟨406,0xd903000c0030005,73,0x12042360224c5820c7b085013904b18ff9219406684f48925034c29bc27804b61a2a06582438a1e06fe0cc82230af6079a10780cc894500162718221844f24ba1f3c932875c089a293893e90fb031e21149371273211435b8802044e124c06bc4a4844202ce4970228043424c0450c94090fd24e026ec93692691aea03ec87f0018004c270092b10a1⟩,
⟨406,0x6c8180030005,48,0x7ce228859a04511a323b041990a2f074210b835d06e7032c059c0c780ed035e43ec3e7894924b810d02210443089a11404a292601380271842289bb24dc49cc87f1143250243f4938126d24d235d407d8018004c42846e21256⟩,
⟨409,0x1b7cd90e9bb3a20fd07883841740b00548280122087,5,0xb341a323b048508dc4⟩,
⟨895,0x358fa6ece883e01c20ba05802a414009104381600aa04d0248110028008,11,0x213413c8a1e03320f9c87e927021da293c87e10fe⟩,
⟨1054,0x6a6f4dd9d107c03841b20a9048821c0aa04902080c4032005,47,0x3d245e5885803be12f458906ba119a287813a82a81d8228442288d1511440dfc8021074031e2498939800b22b8293c87e10fe0dce1b4457b042201e21604114847d01d22514890928121fa49c0936828824ac127016410a1⟩,
⟨1054,0x1a6ece883e01c20d906002a413008702480c4032005,52,0x14ee19cc79485c2142a48dc620095b129e2aa059a0d191d8228bc3ae06ba0970130c26204c6120e10782ae858115ec08a43688c9808fa1f3c4a29260234043f014401b822424a0487e927021fc49b49348d7501d218e837392562142371024e02c8⟩,
⟨1159,0xd4de8fb3a00f807082f01700b0054829814809d048821c0ba058024811001a008,18,0x13c8aa7060047644510b51167833b457b127324e043b493690fe1f5837108509256⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨1054,0xd90548180062005,69,0x11d918dc2f547758a2f00460ec02c00354090e39086f503200cae19305e582f9060a1cb00b1847a0ea0165801c819a09ae1338029126401f4063c3e801af129206184ab925c083c1b9c4e302b613802514074927d21f809f81440196108a26ec93712730370448494090fd24e043f8013126d24d235d400c00fb24ac127085082c8⟩,
⟨1159,0x3537a6ecfe67432ec0f807082a4130090043816009203000f806401a005,44,0x1e2229845ea8ec10b9c28bc1dc0889060c0c6832b88d0114404dc10f008601601a442c0035424e6445087680e924fa43f087f125a0c743eb00c307500e5c11e801c9121250243f4938126d0510495824e02c8⟩,
⟨1206,0x1e40f107082e01600a90500244118087,3,0x2b545828af6⟩,
⟨1159,0x19d006c82a40c0005,64,0x1954077c554006310f212d86098ced15ec121c5e583050e58058c23d0750007213388020d6e24c803e80c781c50fa006bc4a4818612ae3eb000589c622b843b415b09c0128a49f487e027e0510065842289bb24dc49cc0dc1121250243f493810fe004c49b49348d75003003ec20f10a11b88495824e02c8⟩,
⟨1264,0x3537a6ece883e01d20d006002e81520a004b024410e07103401600920380180034010005,40,0xd0e1bb43fa86e919de27e43c687291cca39b85e581df1624228841108cd236046bc426827304ea2c10048008f060a49cc0059147229e457094090fd24e049f487e126d21fc1f3c57b0cf3⟩,
⟨1282,0x1bd7d37674443a1a807c02e81700a9048821c0d0058024811008203800a0030010005,17,0x59c0f1a1ca44108e65179616e04f10b51028216542cc801504e6451c8ae0cf3⟩,
⟨405,0x69bb4db9d107c03c01c20ba05c02a4140091046021c0b0056024810407003000a0030010005,54,0x42d06a71e9229683fa867f1796412c2e10b5111261d7072190ca097013184f488a2120e06540c8018e031e20402811204248446c08d78b04231e18e850f0a4f16ac2aa0031887922b84a0487e927d24e049cc57b0cf321f849b493490fe24ac428424e0dc4⟩,
⟨1367,0xda76c8b537a6ece886a01740b8054824411a08702b012408a005,21,0x6810b842d44767875c1c8631f025c09e91144241c0c8018e031e49cc938126d0c7433cc24e0dc4⟩,
⟨405,0x34dda6dce883e01e00e106002e81700a9050025812208702c01580920380180050010005,29,0xab0235e233428102750aae06542780b560f9e28785278aa800c621e48ae128121fa49f487e127024da49a493990fe19e62bd86e210a1⟩,
⟨1282,0x6f5f4dd9d107c02d80d0058024811008203800a0030010005,11,0x1ba44f1064f028204f42ca801504e6451c8ae0729⟩,
⟨26,0x1ac7d3767441f00b603881a00b00490208064018005,25,0x81511a0065c4448858098c278800d0190031c04fc28110fe22b84a0487e9270051003a423e8f490e52495824e02c8⟩,
⟨26,0xd3769b73a20f807803841800a9048821c0b005602480c0032005,38,0x4510451109a13c0048001a1d2206540318879143c49cc8ae0a4f24fa43f087f0cf3099a07ec9300234084403c42c0822908fa1f3c0749121250243f4938126d24d20a201641256⟩,
⟨319,0x6c82a40c0005,54,0x56b10b518381ad458b0b5a16a42aa00cc8d191d8200682c08cf315ec13341148c98046807ec23e87cf090e107893009c621da43f0144084503700ad8890928121fa49c04dd926d24d235d400c00fb24dc49cc87f00261380251407481962142371092b02c8⟩,
⟨405,0xce883640c0005,34,0x1e81af129204f002586c7141617a40ba04800f9e27008a1928121fa49c01440845137649b4934926e24e643f80130d7501f600600cb013f0938495885082c8⟩,
⟨24,0x3640c0005,33,0x4ce01f400e40d7894908fe255c7d60195027e0a200cb11212502211487e89bb24e049b49348d7501f600604a289c024dc49cc87f002624ac127085082c8⟩,
⟨251,0x6b1f4dc0f807083041500980430160092007,35,0x3d307848729145e07cc36d8d06043e0fc4132047708ec244043b05d515221d9c4ab126024b8496c92d0a9524fa43f087f01ed088644848a1928121fa49c092b10a1⟩,
⟨24,0x1b2060,71,0x337c6f5891707e40fc410f81f308f41cb84510859109a0d4c53b81ff07743f7443c8a1e14de1e6c4bb0e131d123a6407d8e250ff80ad88ae112103da4a0493e884521fa110c4a4925c21f826ec5279270133225587d5925b24da470c8f8925a24d225e05478a93152a00000050008003049b893990fe004c497493009c0128a495816410a1⟩,
⟨251,0x3645ac707082600b4054,6,0x49c0917120e252492b10a1⟩,
⟨319,0x7d03e01e005a02a8124032004,26,0x10f81f308f41cb842d01ff090821e40f6800024fa43f0890915c250243f493803f1143c293c87f126d24d2002892b02c8⟩,
⟨319,0x69b81f00c10548180032004,64,0x43a07cc23d072e079008641d3057f06a60a543d58a7b1080211409f8ddd1fba28783cd89761c263a2474c8e250ff8000054a11db23e2491454991c01524497092d8fab24ba1d9c8768a4f24dc49cc88a1121250243f493803f101f6271087f095624c0496854a8008093449b4934800a24ac42846e202c8⟩,
⟨405,0x3757a6e13303841bc0d8064830012c08603880e0040008,23,0xed010c83530d12147429386ce236e487c547925c24b649743b3926024b42a5488a114f25021f4054b1256⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨405,0x1a6e07c03841b00c00548064010004,68,0x113a148c179821907420d4c62e8c44151228bc0ca82cf1c20128000207290e5c07c80f98422043a2a448ed8a9324b8496c7d5925d0ece43b488a112e20e8249848d884524dc49cc420048403e211f41f89121250243f49380000000a1f4054b00fb12ac498092d0a95093449b4934800a21fc2a5000412560938371016410a1⟩,
⟨319,0x34dc0f80548180032004,47,0x25d060d8cf31a1e0d4c0018284052a0654422848403e2001423e87d0027e0fc407d912124dc4a0493990fd138843f800c0000152c46bc547927024da49a4005125c24b612687d5925d12ac498092d0a950010428492b02c8⟩,
⟨405,0x69b81f20d80548064012004,22,0x53d8eb419e620fc1a9828805080a5400512401526497092d8fab24b42a54004125d24c03a681641256⟩,
⟨406,0xd3703e41d00d805802a4110086,9,0xa7b1d6849005498fab24b42a5474d1256⟩,
⟨409,0x1a6e07c83a41c20d805480e0040004,18,0x86105260d9c3af475d8eb7144c2a5092d0a9524da49a400507d01d3a2a580041256⟩,
⟨1010,0x1babd3704041f20e10600064010004,34,0x32d876c0916143851a023e0eee1b388cd114f224229bc293128124da49a4005125c24b62558930125a152a11f400287d0152c002024d0a7a216642d892b10a1⟩,
⟨6,0x69b81f20e106c02a4032004,56,0xc19904f803da0eee1f988ca86ea14dc07cc48e022b229645288a4914f043a07c4290052707e21b3807d8949146649e41f910b6216629e85468199000049dc938126d24d2002831d076712ac498092d0a951d3411f400287d01d3a2a58004049a032a495885082c8⟩,
⟨6,0x1a6e0548180032004,44,0x14ee43982808a340a661b381fb0462043a453c8908a7a25022a340f912791d8611604e309c2000c0654002847d0fa03a6874e813f0030000054a0a9624da49a4005125c24b6496854a80080934495885082c8⟩,
⟨1,0x6eac2020f907081c80e205602080e0040004,37,0x10fb4249488202cd09c80fcc48082bc093a140436302be074a1968299850f0a4c12b492e125b24b42a540040a7a1fb629dc85b912e229e4668940877714de42d8164049c⟩,
⟨319,0xd64e6ec1d00d805802a410c07f03e81c80e203b,21,0x10bd1c5a433c7290f58210e1ca04a5073109702a5092011db152643bc74d10fe24e6428424e0dc4⟩,
⟨1,0xd3783841b00a902080e0032004,45,0x84615041a5c394072e0d081ae409f8cf2093e0cd022c836808aa11bc2c0800124b42a54526927e127a3b189360a7a1fb628d08598a6f216c29dc85b8eb224802a4c00410fe24f249cc937126b24ac12706e210a1⟩,
⟨405,0xd9183e80e407102a8124032007,3,0x7a80f69256⟩,
⟨409,0x1a40cdd03c81d00e106c035c1920b8054826010c021,15,0x42f48010a83184e317467b057f0b022a508fd0a8f24b8496c92d0a95⟩,
⟨490,0x36a1b23d2066e81d00d806b82000fa07102e006402e004,25,0x9ea0eda433c26f0f5809401ca80f901f300004900549926224b8496c92d0a95001043f88cd128124f212706e202c8⟩,
⟨1,0x69bc1c20d805480e0032004,67,0x42f48010a83184e33d81a9800305080a5410e81ea098407c40cc8846032a0fc4843891212941d504ab076724ba1f343e7000100002a508fd0a8f24b8496c92d0a950934293493f10ef1d8c49b053d0fdb1d3428d08598a6f1bba42dc92290b61d644900549800821fc4484940927924e649b89359256059012708508dc4⟩,
⟨1,0x548180032004,62,0x6b60dfb1df81c583920e2d1cd242f48678e521e863d6c7ac072a210e1d503b3894a0f9a1f3825f047d08f41d383a60001233429bc74d1281216e42d87ed8a7a1d8c43f893c8eb221de49cc93709c524d849ac00300181528479892011db23d62a4c931125c24b6496854a80081b884958850849c⟩,
⟨6,0x7e03e41e40e106c02a410c08003f81c4080018,26,0x1dc06ab06a621cc36e0a81108c30d06bf8da9089e49743e687cf0f9c4700549125c24b6496854a8e9d1d3449586e210a1⟩,
⟨405,0xd91eb273740ba05482180c0018,50,0x423021410e00f201cf872e0d0815a81a986dc18c00a545408c341afe113c3b3925d23802a4892e125b24b42a5474e8e9a22284a045288ddd248a001853b90b724f228d085990b614f43ac89200a93138e43bc87f00180938371092b10a1⟩,
⟨409,0x3757a6f08083e41c20c00388124082030,8,0xe5c1a5c3420a7a216c29dc85b9256⟩,
⟨319,0x6b273760e806c02a410c07f03e81c4082031,4,0x27e1ae43738a51⟩,
⟨490,0xcbb8260076018,5,0x424094812a424e0dc4⟩,
⟨1011,0x6c8f5921f8074036016e08003e81c407801d,19,0x27a8867876d1eb0139084389121294139487f119a250249e493f0a4214a243bc8509256⟩,
⟨6,0x6c8f5920ba05482180c0018,48,0x150433c819803610b0214a0280842407e636a4423072803321a1009f9260032a496854a8e9d229e4a047618a9424fc29085288777000c29dc85b8a34216629e88778a6f216c3ac800c12401526271c87f127924ac12706e210a1⟩,
⟨6,0x3647ac905482180c0018,21,0x3cd069433142648e09000c28d08598eb2138e496854a924015263a7487f001824ac371024e10a1⟩,
⟨405,0x1babd3709981fc0fc07c82a414009904301c40c0011,30,0x61a02951d68085050883c8073e0e04549124024b8496c74d111425021d9c93006ce24b42a543e80e9d00302a586ee92451526495824e0dc4⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨812,0xd9184041c20a904301c40c0018,45,0xcad069430b860d8d1a19e635181978353065806543970ddd0d0842dc85b0d7f248a2a4c8d791b7151e4700549125c24b649e47d5844324ba4980367125a152a1f40935926e000c3a7487f0018152c371092b10a1⟩,
⟨815,0xd3703c81b00b80548218030010,9,0xc34065e0cb4549125a152a49802219256⟩,
⟨865,0x353811005482641120710180080022004,15,0xee0422821918c00a54005125c24b61d9c930126b24b42a540041256⟩,
⟨1054,0x364610105481c40c0004,53,0x71c1e8635a87ad8f58125424ec62203610f2014a0328839a07020cbc761894713840cb03670a9423cc49008ed8a9324da49a4005125c24b63a6888a114f250249e422187d01d3a43f800c0a9612ac4980935926e000c000492d0a95001029e892b10a1⟩,
⟨1054,0x1b2308082a40c0004,53,0x8a611a00ed41db072e108a08641cd03810742318014a832f1bba065875a10e621ca2a245130a34083c29e89201245152649b4934800a24b8496c74d1114229e4a0493c84430fa03a7487f0018152c1d9c930126b24dc0018000925a152a002092b0dc4⟩,
⟨1054,0xd9182a40c0004,16,0x1d6e2a3820f126024d649b80030e9a21fc006054a000824da49a40050001⟩,
⟨1143,0xdd5e9bb2ee10107d03e41c20c00248104022008,16,0x114c23401da83b604321cb888a068425020e8492e125b0ece0e049301256⟩,
⟨1159,0x35380f907903841b00a904c81c8022004,52,0x231a0b0853b1112221c44501dc0361142028cc23b8ddd216e42d88598a7a151a3b0c54a1245152649dc938126d24d20e8492e125b0ece0e043e80d9d152c0a544228c60186835fc7d591c01524365892d0a9500104980935800a059037108509256⟩,
⟨1,0x2a40c0004,65,0x8850e5c377428910b51e3e3c7045108cd11a02a241da83b6144a28bc10c836122284a0487e8487108a318014a8381074230d019787d01afe36586ce876708863eac930126b148449b852790ed12f049cc20f000100302a5054b1236248a2a4c8e00a9224e049b4934800a24b8496c92d0a950010371092b10a1⟩,
⟨4,0x34dc0f805c02640c0004,62,0x201ee1c1a081046682f30778228871089b10432148c1a9856a18b640583170a0b04c80a543069143222830d03e806c2250235fc6ce927d21da49cc87e89c421f843f800c0000152c487c54791c0152449c093692690014497092d8fab0baa000492e876724c0496854a800824ac371085082c8⟩,
⟨494,0xd3704a00d003801800a4010004,15,0x19182c881f704a60978000125c24b61d9c930125a152a002092b02c8⟩,
⟨755,0x6f5b5919ba0bd05c01f20f007083601a20910340104060004,30,0x7af8f4921ee297053707570fe41fcc3fd90530d62345468b9240152649dc3b3895624b42a540040a3324e049f4938928124da49a40051256⟩,
⟨755,0xd916a734dc10005c02640c0004,65,0x699119a1fc845110590d5829b842e099d13622654179927d146649c48c59192250244fc89e914303dc29f842290d8206428445470a942348487c547927724e0001093986c20ece497092d860d0fa0367454b05d500020a5461a0d7f12f03eac8e00018152443b493692690014496854a800824c042846e21256⟩,
⟨865,0x37adb22d4e69b82020fe07e03c01c209904480c0052004,37,0x72e0d0621688a588450d5844fc62d81ee24fa15a8519862c24e2090853b0a6e25022a5493b927024c043b49369269001418343e80d9d152c0a546ee92451526002092b0dc4⟩,
⟨755,0x6c8b539a6e05c02640c0004,44,0x18b621142b506170a4e07b88a7914306c242dc85b10b314f40bcc14a860d18681f403610d7f1b3a43b44bc0018152c4700549126d24d2002892e125b1f561754000876724c0496854a8008000849586e210a1⟩,
⟨865,0xd4e69b81700990448180082004,34,0x4b790b30c2a185c4228c5b0ad4149c53d0a8d142207b830686cf0ff8006092d0a9524da49a400512600baa002000080042286453c940927905e60a5492b10a1⟩,
⟨503,0x6a734dc0b804c82240c0004,62,0x49d892a0f7a35a87a007180e483bf87b1866a13f407dc0fc85b804bc49f836d87290c4e290851a0268128e25bc4e10e201b3a1ec03e78361052a000054891e623e22a4c8e00a9224da49a4005126224b8496c2ea800112ac1d703b392601f56496854a80080008450c940927905e6495885082c8⟩,
⟨505,0x69b81700990440180080004,18,0x4e10c341b3a1ec03e7801823802a4893692690014497092d925a152a00209301256⟩,
⟨2,0x1a6e0a004a01f20d806002e014209901c00c0052004,17,0xa11151c07b853d02850a4e00082c0925a152a00209369269001449801641256⟩,
⟨2,0x3539a6e05c02640c0004,36,0x1ad0377c3598d461f1c25dc6170c2b1868000830686cf0ff807e40fb914f22864a0493c82f300302a489200a93236e2a3c92e125b24b42a5493005d5001000040021256⟩,
⟨2,0x1a6e05c02640c0004,42,0x8598a8d0c4e28440f702950c1a450c61a07d00d844a046bf8d9d24f2271c52890ef24e649b8001000400302a588e00a9224da49a4005125c24b63eac2ea80010ece498092d0a950010428492b0dc4⟩,
⟨4,0x34dd9490a004a01920c004c822408203801b80c0052026,13,0x64f0a2a16442cb856a0490316c14a925c24b649689301256⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨491,0xf805b00e006e0300148058010004,22,0x4f104050b24165412401eb24b8496c92d0a95001007e00001143228e4a0487e927024da49a400502c8⟩,
⟨503,0x34dd9d109b02d8082038014809804a016,5,0x64f080216442ca8729⟩,
⟨2,0xd370180030004,70,0x5428cad1ada30706820c270c5c28442c101f706a60a140f58422185c001042282b0229e451c8a1926e250235fc93e927303f043f44e210fc21fc1f4036107291b38366c6cc875000041d9c92e85d508863eac930001800002a588d791b723f42a3c8da8a9023802a48938126d24d2002892e125b24b42a5400400011b880b208509256⟩,
⟨4,0xd64e5dc3f00e106c02e4150018,26,0x21204ab09ca2528843863e21261a1039406bc0bce1d783e7125d03d4113c7a68f9a1b3849e487f12730938371092b10a1⟩,
⟨503,0x1ac9d6383841b00c0054026010c018,34,0x21203f3094e1ddc394068814de28d02930684216e42d88598a7a151a1834360875e0f9c49e487f12730008490054981ea0bce4974227925a152a12706e210a1⟩,
⟨492,0x4c0180030004,61,0x58e0b2c247040309f613c6098c0f601fa050a244842303300860253481908f51508189c51a09b51fb637447d101f70bce4974226044f00002a508e00a9224da49a40050a4d24fc49b087790fe22864a0493c9273000849b893589c5000400049200a9324b42a54004001824ac0b208508dc4⟩,
⟨505,0xd3783841b00b804c80c0052004,52,0x1a9a1c5868e8f631ad4421c395094a0ea835fc4ab07670f9a1f382dc060d13f4097813182b203f400008f30a93236e2a3c8e00a9224c4497092d925a152a002093f126c21fc450c940927924e649b89358d9d0c560a244230da92142371092b02c8⟩,
⟨506,0xd9183c81c20d805c01c80e0004,10,0x54690b3143a28d0004126d24d2002887f10a1⟩,
⟨755,0x10007c83601ae0b805b8280132086,8,0x1aa434746cd0d6a24802a4c8db8a8f⟩,
⟨816,0x1a9dcdd04001c209904a824410c0710340180082030,32,0xfe61ac053b89a92122377c6e18d461aa400609200a93243e2a3c93c90fe24e635fc7d511c01524421c4a509261224255892d0a9524dc49588508dc4⟩,
⟨2,0x180030004,63,0x29a43f907f320a61ac868a8d17132434741980f4905e629f84931087186824484a50d7f033225587d505cd0bce07e4370087003f421186ce8da903d8001087f127924f043bc939926e138a293493580020030490054991a4236e2a3c8e00a9224da49a4005125c24b6496854a8008000249588508dc4⟩,
⟨492,0x6b1f4de0e106c03001700a804301c4032007,27,0x125854701f10a4c11bc2e685e708e81b80240125c24b643f8890928124f249cc51f03f11224253424d125a152a49b89359256⟩,
⟨492,0xd3782e00c0004,45,0x5de11ea3ea815485e7108c0a9c373903214221ed44da8fdb0ff807b04a681fa003000005488a9424b42a548f88a9323802a48004126d24d20028000849a000429344e290ef21fc49cc937126b24ac0b208508dc4⟩,
⟨505,0x1a6f08003841b00c005b02a010c07101c00c0032007,42,0x6139006067821188498284052a121024b021d03e207cc23783f1210e17182e685e71224252823a094d147c490054991fa151e497092d925a152a126887f1121250249e4939926e24d60b2092b10a1⟩,
⟨506,0xd3784001c20d806002f016c0a8052021808203801800a0032007,45,0x33c184e38c414202950d0a430410e9091200c42341f89087122425280f9846f12ac17182f38a9423f42a3c92e125b24b42a54890928124f228d08498a1d03f243bc5269240152643f8939926e24d60b208509256⟩,
⟨506,0x34de1000300104060004,65,0x10ac0d0a3cac4d889711a043378394049f14f8255825584c609ca31584a51016210e41d4315863e054e07e8548925a152a48d88d211fa243e2a3c8e00a92093449e47cc8e491e9228d08498a1d03f23d347cd075003d827140010001000043bc52692401526002087f127324dc49ac00c12561b88428424e02c8⟩,
⟨505,0x1a6f0800180060004,35,0x421c4a5063e12ac17343e701fa212628740fc801800004900549925c24b6496854a80080002000852689c521de1d407cd0f4d03d843f8939926e24d6428492b02c8⟩,
⟨505,0xd378180060004,29,0x6830b8c173453b8a6f08e842dc85b10b303f2497092d925a152a00200008002138a453c94092791f343d340f610fe24e649b89359256⟩,
⟨3,0x1a6f0300104050004,36,0x135c34648438003067825281d009560ece179c9200a93243e2a3c92e125b143a43bc52690b314681b800fc8f9a03d8496854a8008000243f8939926e24d6271492b10a1⟩,
⟨506,0x197706002a00b6031,6,0x36089560970495824e0dc4⟩,
⟨3,0x69bc0c0004,31,0xc2e6863e210e25280fd10932166287451a06e003f23e680f610fe21de49cc93709c5149a49ac00c12401526497092d925a152a002000090a1⟩,
⟨492,0x7c8180062004,28,0x12f03f6c51a07bc1c403e685488fab0dce1b3c36d8ce906a60e302ea925d0d841d9c92e125b0002496854a800824c0000c8509256⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨492,0x180062004,56,0x43e1070394848c1c201d4c89083f1125425d47ed128101f624d84a48a2f21fa271087f01ec19d20d4c1c606db0d9e1b083738018152247c4549927024da49a4005125c24b612687d5925d0ece2558930125a152a0a1c23b05d50006002000080021b88428492b02c8⟩,
⟨505,0x7c03040c0004,61,0xdfa2116269c3dc07530f8626c46828fda198438943fe0018152847ac8f892361526487c5478fab0ece43b449509361292249807d90fe12ac498024d0a11202c282c4e2062e03dc450c94090fd24e049b4934800a050e07b023b00020baa000c000925c24b6496854a80081b88495816410a1⟩,
⟨496,0x3e00c0004,71,0x2a1c3408a030e3019184f10dce135016442c904f1049007c80fa04220e52087429181f0000a1f400fc90160c5c282c0f7063e228644841f8892612544a0407d8936129243f44e210fe0030000054b11e623aa2a4c90f8a8f24e049b4934800a24b8496c24d076712ac498092d0a95050e11d82ea80030010000400101ec1b88495885082c8⟩,
⟨498,0x11807e02000f907883601ae029,4,0x2126436031f1090⟩,
⟨500,0x1ac7d3703e41e20e9054026010c041,5,0x12810fe2436c5089256⟩,
⟨500,0x358fa6e08003e41e20e106c02a010c0410180080032007,27,0x7d48a19121250249e448809260e5241cc7af052403e807c854a12401526497092d849a12ac498092d0a9508ec175492b10a1⟩,
⟨505,0xd63e9bb3a22300fc04001f20f007403841b00a802d01040740300148080032007,23,0x10088a386ee250209a493c8910124c07cc0fc10730e5218f852b8f5e2126149024d028708ec495885082c8⟩,
⟨755,0x1a6e074830015009801c00c0010004,24,0x108a49b813f093624e6447c81b127922824a040f707f11422496854a927024da49a400505d50fa02a580041256⟩,
⟨500,0x358fa6e08003e41d00e106c02a010c0410180080032007,14,0xfc81f415284900549925c24b617543b3895624c0496854a9256⟩,
⟨500,0x1a6e07c83841b00c005400c0032004,18,0x12103f203e800009369269001400143e80a9605e611d814385d5001012681641256⟩,
⟨5,0x3000c0004,38,0x7af072914f407d4230914322424a0493c89c603e80bcc00287d00030000054a0a9624da49a4005125c24b6496854a849a050e11d82ea80030010000400101ec03e0428492b02c8⟩,
⟨500,0x4000c0004,42,0x2420007108a49b807d897824e649e4940914303dc40c85088f8d151c006054a1240152649b4934800a24b8496c24d095624c0496854a828708ec17540018008000200080f60f9a000a07c01641256⟩,
⟨1,0xc0004,24,0x22864a040f712790c4e27184b78fde1fb607d000281f003d811d814385d500060008000926d24d2002800402c8⟩,
⟨2,0xd37050018008604000e0060019,8,0x8de149c3e8125a152c2a549301256⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<72 then (if page<36 then (if page<18 then (if page<9 then (if page<4 then (if page<2 then (if page<1 then 0x840104020003f007c00f464c003c007600e801c8038006c00d401a0033006400c40180e8d005e00b8016802c005600a80148028006e009c012802400460088010801f02c6007800e801c003600642810017002c005400a001300240044008000f001c0034006000b001400240040001000e07b80f58000 else 0x1040204040007e00fa01f003d807a00f201e003b807600ea01d0039807200e201c0037806e00da01b0035806a00d201a0033806600ca0190031806200c2018002f805e00ba017002d805a00b2016002b805600aa0150029805200a20140027804e009a0130025804a009201200238046008a0110021820f) else (if page<3 then 0x184030406000bf017c02f405e00bb017402e405c00b7016c02d405a00b3016402c405800af015c02b005580aa015202a005380a6014a029005180a20142028004f809e013a027004d809a0132026004b8096012a0250049809201220240047808e011a0230045808a105802240440087010c02140420083 else 0x202040007f80fe01fa03f007d00f901f003dc07b0a6b01ea03d007980f201e203c007780ee01da03b007580ea01d203a007380e601ca039007180e201c2038006f80de01ba037006d80da01b2036006b80d601aa035008c80d301a4034406800cf019c033406603020196032806480c8018c031406200c3)) else (if page<6 then (if page<5 then 0x28405040a0013e027a04f009d813a027204e009b8136026a04d00998132026204c0097812e025a04b0095812a025204a009381260244049409201230242048008f011d0238046c00d011a00fe046008b8116022a0450089811202220440087810e021a0430085810a021204200838106020a04100818102 else 0x2dc08840c18182030206000bf817e02fa05f00bd817a02f205e00bb817602ea05d00b9817202e205c00b7816d02d805ac0b5016902d005980b2816402c405840b0015f02bc05740ae015b02b405640ac015702ac05540aa015302a405440a8014f029c05340a6014b029405240a40147028c05140a20143) else (if page<7 then 0x38207000df81be037a06f00dd80c703742f1c0dc81b8036e06d80da81b4036606c80d881b0035e06b80d681ac035606a80d481a8034e06980d281a4034606880d081a0033e06780ce819c033606680cc01970328064c0c901910320063c0c7018d0318062c11602d5031406240c40187030c06140c20167 else (if page<8 then 0x41a0830105820a041208201038206040a08101018202040208000ff81fe03fa07f00fd81f803ec07d40f981f103de07b40f481e803ce07980f281e403c607880f081e003be07780ee81dc03b607680ec81d803ae07580ea81d403a607480e881d0039e07380e601cb039407240e401c7038c07140e181c2 else 0x4a0093c127024d0498092c12502490490091c12302450488090c1210241048008fc11f023c047608e811c8238046e08d811a823406fe08cc1190230045e08b8116822b045408a41140227044c089411202230444088010f821e043a087023b821b0434086410c0217042c085410a021304240844108020e)))) else (if page<13 then (if page<11 then (if page<10 then 0x51c0a34146028b05140a241440287050c0a141420283050438e4140823d050009fc13f027d04f809ec13d027904f009dc13b027504e809cc139027104e009bc137026d04d809ac135026904d0099c133026504c8098c131026104c0097c12f025d04b8096c12d025904b0095c12b025504a8094c1290251 else 0x5a00b3c16702cd05980b2c16502c905900b1c16302c505880b0c16102c105800afc15f02bd05780aec15d02b905700adc15a82b405660ac815882b0055e0ab815682ac05560aa815482a8054e0a9815282a405460a8815082a0053e0a7814e829c05340a6414c0297052c0a5414a029305240a44148028f) else (if page<12 then 0x62a0c50189831206220c40187830e061a0c30185830a06120c201838306060a0c10181830005fe0bf817e82fc05f60be817c82f805ee0bd817a82f405e40bc417802ef05dc0bb417602eb05d40ba417402e705cc0b9417202e305c40b8417002df05bc0b7416e02db05b20b6016b82d605a80b4c16902d1 else 0x6b20d601ab835606aa0d501a9835206a20d401a7834e069a0d301a5834a06920d201a38346068a0d101a1834206820d0019f833e067a0cf019d033906700cdc19b033506680cc8198832e065e0cb4195832a06520ca01938326064a0c90191832206420c8018f831e063a0c7018d831a06320c6018b8316)) else (if page<15 then (if page<14 then 0x7300e5c1cb039507280e4c1c900ad05360e441c8038f071c0e341c6038b07140e241c4087b070e0e181c2838407060e081c0838006fc19441be837c06f60de81bc837807aa0ddc62a837606ea0dd01b8837006de0db81b6836c06d60da81b4836806ce0d981b2036305b40d801af835e06ba0d701ad835a else 0x79e0f381e683cc08760dcc2bb03cb032a0f281e483c8078e0f181e283c407860f081e083c0077e0ef81de83bc07760ee81dc83b8076e0ed81da8362004008c41b9093f07680ecc1d903b107600ebc1d703ad07580eac1d503a907500e9c1d303a507480e8c1d103a107400e7c1cf039d07380e6c1cd0399) else (if page<16 then 0x82610482088410081e1038206840c081610282048408080e101820204030804100420003ff07fc0ff41fe03fb07f40fe41fc03f707ec0fd41fa03f107e00fbc1f703ed07d80fac1f503e907d00f9c1f303e507c80f8c1f103e107c00f7c1ef03dd07b80f6c1ed03d907b00f5c1eb03d407a60f481e883d0 else (if page<17 then 0x89e1138226844c089611282248448088e11181b284450888110c0fb8006065811082208440087e10f821e8c83087810e821c8438086e10d821a81ea086810cc2190431086010bc217042d085810ac21504290850109c21304250848108c21104210840107c20e841c0836106820c8418082e105820a8414 else 0x91c123424581cd091412242440c1312fc1218242848409061208240848008fe11f823e847c08f611e823c8478000411d823a847408e611c8238847008de11b8236846c08d611a8234846808ce1198232846408c61188230846008be117822e845c08b6116822c845808ae115822a84540008114c2290450))))) else (if page<27 then (if page<22 then (if page<20 then (if page<19 then 0x9a0133c26704cd0998132c26504c90990131c26304c50988130c26104c1098012fc25f04bd097812ec25d04b9097012dc25a84b4096612c825884b0095c12b425604ab095412a425404a7094c129425204a309441284250049f093c127424e049b0934126424c0497092c125424a049309241244248048f else 0xa221440287850e0a1a1430285850a0a12142028385060a0a141028185010a0013fc27f04fd09f813ec27d04f909f013dc27b04f509e813cc27904f109de13b827684ec09d613a827484e809ce139827284e409c6138827084e009be137826e83f309b8136c26d04d909b0135c26b04d509a8134c26904d1) else (if page<21 then 0x17c015402a7854e0a9a15302a5854a0a9215202a385460a8a15102a185420a82150029f853e0a7a14f029d853a0a7214e029b85360a6a14d029985320a6214c0297852e0a5a14b008f852b0a5414a429405270a4c149429185220a42148028f851e0a3a147028d851a0a32146028b85160a2a14502898512 else 0xb2a16502c905900b1e16382c6858c0b1616282c485880b0e16182c285840b0616082c085800afe15f82be857c0af615e82bc85780aee15d42ba05730ae415c42b8056f0adc15b42b6056b0ad415a42b405670acc15942b205630ac415842b0055f0abc15742ae055b0ab415642ac05560aaa154c2a90551)) else (if page<24 then (if page<23 then 0xbaa17502e985d20ba217402e785ce0b9a17302e585ca0b9217202e385c60b8a17102e185c20b8217002df85be0b7a16f02dd85ba0b7216e02db85b60b6a16d02d985b20b6216c02d785ae0b5a16b02d585aa0b5216a02d385a60b4a16902d185a20b4216802cf859e0b3a16702cd859a0b3216602cb8596 else 0xc2a18503fc06130c24184418086100c1e1838306860c0c16182830486080c0e181830286040c06180830086000bfe17f82fe85fc0bf617e82fc85f80bee17d82fa85f40be617c82f885f00bdc17b42f605eb0bd417a42f405e70bcc17942f205e30bc417842f005df0bbc17742ee05db0bb417602eb85d6) else (if page<25 then 0xcaa195032986520ca0193c327064d0c98192c32506490c90191c32306450c88190c32106410c8018fc31f063d0c7807c831d863a0c7218e031b86360c6a18d031986320c6218c0317862e0c5a18b0315862a0c5218a031386260c4a189031186220c42188030f861e0c3a187030d861a0c32186030b8616 else (if page<26 then 0xd2a1a5034986920d221a40347868e0d1a0cc034601990d161a2834406870d0c1a1434206830d041a04340067f0cfc19f433e067b0cf419e433c06770cec19d433a06730ce419c4338066f0cdc19b4336066b0cd419a033386660cca199033186620cc2198032f865e0cba197032d865a0cb2196032b8656 else 0xdaa1b5036986d20da21b4036786ce0d9a1b3036586ca0d921b2009f86c70d8a1b1036186c20d821b0035f86be0d7a1af035d86ba0d721ae035b86b60d6a1ad035986b20d621ac035786ae0d5a1ab035586aa0d521aa035386a60d4a1a9035186a20d421a8034f869e0d3a1a7034d869a0d321a6034b8696)))) else (if page<31 then (if page<29 then (if page<28 then 0xe281c4c38907110e201c3c387070d0e181c2c38507090e101c1c38307050e081c0c38107010e001bfc37f06fd0df81bec37d06f9132e1be037b06f50de81bcc37906f10de01bbc37706ed0dd81bac37506e90dd01b9c37306e50dc81b8c37106e10dc01b7c36f06dd0db61b6836c86d80dae1f2c0fd06d6 else 0xeaa1d503a987520ea21d403a7874e0e9a1d303a587490e901d1c3a307450e881d0c3a107410e801cfc39f073d0e781cec39d07390e701cdc39b07350e681ccc39907310e601cbc397072d0e581cac39507290e501c9c39307250e481c8c39107210e401c7c38f071d0e381c6c38d07190e301c5c38b0715) else (if page<30 then 0xf2e1e583ca87940f261e483c887900f1c1e343c6078b0f141e243c407870f0c1e143c207830f041e043c0077f0efc1df43be077b0ef41de43bc07770eec1dd43ba07730ee41dc43b8076f0edc1db43b6076b0ed41da43b407670ecc1d943b207630ec21d803af875e0eba1d703ad875a0eb21d603ab8756 else 0xfba1f703ed87da0fb01f5c3eb07d50fa81f4c3e907d10fa01f3c3e707cd0f981f283e487c80f8e1f183e287c40f861f083e087c00f7e1ef83de87bc0f761ee83dc87b80f6e1ed83da87b40f661ec83d887af0f5c1eb43d607ab0f541ea43d407a70f4c1e943d187a20f421e803cf879d0f361e683cc8798)) else (if page<33 then (if page<32 then 0x1040207c40f081d1038206c40d0819102e205840a8814102620484088810101e2038406880c101620284048808100e201840288041006200840088000ffe1ff83fe87fc0ff61fe43fb87f60fea1fd03f987f20fe21fc03f787ee0aa81fb43f607eb0fd41fa43f407e70fcc1f943f207e30fc41f803ef87de else 0x10be217842e833310b8216c42d085910b0215c42b085510a8214c429085110a0213c427084d1098212c42508491090211c42308451088210c4210841108020fc41f083d107820ec41d0839107020dc41b0834106620c84188830105e20b8334882d106a20ac41508291050209c41308251048208c4110821) else (if page<34 then 0x1140227c44f089d113837b444d889a1132226044b8896112a2250449889211222240447888e111a2230445888a111222204438886110a22104418882110221fc43f087d10f821e843c887810ee21d843a887410e621c8438887010de21b8436886c10d621a8434886810ce2198432886410c621884308860 else (if page<35 then 0x11c8238c47088e011be237846e88dc11b6236846c88d811ae235846a88d411a4234446808cf119c233446608ca1192232046388c6118a231046188c21182230045f88be117a22f045d88ba117222e045b88b6116a22d045988b2116222c045788ae115a22b045588aa115222a045388a6114a229045188a2 else 0x124a249049189211240247c48f091d1238246c48d09191230245c48b09151228244c48900fb12222440487890e121a2430485890a121224204838906120a241048189021202240047f88fe11fa23f047d88fa11f223e047b88f611e823cc47908f111e023bc47708ed11d823ac47508e911d0239c47308e5)))))) else (if page<54 then (if page<45 then (if page<40 then (if page<38 then (if page<37 then 0x12ca25904b1896212c225804af895e12ba25704ad895a12b225604ab895612aa25504a9895212a225404a7894e129a25304a5894a129225204a38946128a25102578943128425044a0093e056c24f449e093b127424e449c0937126c24d449a0933126224c0497892e125a24b0495892a125224a04938926 else 0x135626a84d489a8134e26984d289a4134626884d089a0133e26784ce899c133626684ca8994132626484c88990131e26384c6898c131626284c48988130e26184c28984130626084c0898012fe25f44be097b12f425e44bc097712ea25d04b9897212e225c04b7896e12da25b04b5896a12d225a04b38966) else (if page<39 then 0x13d627a84f489e813ce27984f289e413c627884f089e013be27784ee89dc13b627684ec89d813ae27584ea89d413a627484e8888013a0273c4e709cd1398272c4e509c91390271c4e309c51388270c4e109c1004c270000c09be137a26f04dd09b9137026dc4db09b5136826c84d889b0135e26b84d689ac else 0x145828ac5150a291450289c5130a251448288c5110a211440287c50f0a1d1438286c50d0a191430285c50b0a151428284c5090a111420283c5070a0d1418282c5050a091410281c5030a04140628085008a0013fe27f84fe89fc13f627e84fc89f813ee27d84fa89f413e627c84f889f013de27b84f689ec)) else (if page<42 then (if page<41 then 0x14da29b05350a6914d0299c5330a6514c8298c5310a6114c0297c52f0a5d14b8296c52d0a5914b0295c52b0a5514a8294c5290a5114a0293c5270a4d1498292c5250a491490291c5230a451488290c5210a41148028fc51f0a3d147828ec51d0a39147028dc51b0a35146828cc5190a31146028bc5170a2d else 0x155e2ab85568aac15562aa85548aa8154c2a945520aa315442a845500a9f153c2a7454e0a9b25062a6854c8a98152e2a5854a8a9415262a485488a90151e2a385468a8c15162a285448a88150c2a0c5410a81150029fc53f0a7d14f8065853d8a7a14f229e053b8a7614ea29d05398a7214e229c05378a6e) else (if page<43 then 0x15dc2bb45760aeb15d42ba45740ae715cc2b945720ae315c42b845700adf1e8a2b7856e8adc15b62b6856c8ad815ae2b5856a8ad415a62b485688ad0159e2b385668acc15962b285648ac8158e2b185628ac415862b085608ac0157e2af855e8abc15762ae855c8ab8156e2ad855a8ab415662ac85588ab0 else (if page<44 then 0x165c2cb45960b2b16542ca45940b27164c2eec5928b2416442c845900b1f163c2c7458e0b1b16342c6058b8b16162a2c505898b1216222c405878b0e161a2c305858b0a16122c205838b06160a2c105818b02096c2c045800aff15fc2bf457e0afb15f42be457c0af715ec2bd457a0af315e42bc45780aef else 0x16e02dbc5b70b6c16d62da85b48b6816ce2d985b28b6416c62d885b08b6016be2d785ae8b5c16b62d685ac8b5816ae2d585aa8b5416a62d485a88b50169e2d385a68b4c16962d285a48b48168e2d185a2845116882d045a00b3f167c2cf459e0b3b16742ce459c0b37166c2cd459a0b3316642cc45980b2f)))) else (if page<49 then (if page<47 then (if page<46 then 0x25082ecc5d90bb117602ebc5d70bad17582eac5d50ba8174e2e985d20ba317442e845d00b9f173c2e745ce0b9b17342e645cc0b97172c2e545ca0b9317242e445c80b8f171c2e345c60b8b17142e245c40b87170c2e145c20b8217022dfc5bf0b7d16f82dec5bd0b7916f02ddc5bb0b7516e82dcc5b90b71 else 0x17f02fdc5fb0bf517e82fcc5f90bf117e02fb85f68b1917d82fac5f50be917d02f9c941033b17ca2f905f18be217c21e3c5ef8bde17ba2f6c5ec8bd817ae2f585ea8bd417a62f485e88bd0179e2f385e68bcc17962f285e48bc8178a2f105e18bc217822f005df0bbd17782ee85dc8bb8176e2ed85da8bb4) else (if page<48 then 0x187430e461c0c37186c30d461a0c33186430c46178c2e185a30b06158c2a185230a06138c26184a2f986120c23184430846100c1f183c307460e0c1b1834306460b8c16182a30506090c111820303c6070c0d1818302c6050c091810301c6030c051808300c6010c0118002ffc5ff0bfd17f82fec5fd0bf9 else 0x18f631e863c8c7818ee31d863a8c7418e631c86388c7018de31b86368c6c18d631a86348c6818ce31986328c6418c631886308c6018be317862e8c5c18b6316862c8c5818ae315862a0c5318a431446280c4f189c31346260c4b189431246240c47188c31146220c43188431046200c3f187c30f461e0c3b)) else (if page<51 then (if page<50 then 0x197e32f865e8cbc197632e865c8cb8196e32d465a0cb3196432c46580caf195c32b06558caa195232a06538ca6194a32906518ca21942328064f8c9e193a327064d8c9a1932325c64b0c951928324c6490c911920323c6470c8d1918322c6450c891910321c6430c85190832086408c8018fe31f863e8c7c else 0x1a02340067f8cfe19fa33f067d8cfa19f233e067b8cf619ea33d06798cf219e233c06778cee19da33b06758cea19d233a06738ce619ca33906718ce219c2338066f8cde19ba337066d8cda19b2336066b0cd519a8334c6690cd119a0333c6670ccc199633286648cc8198e33180e20cc51988330c6608cc0) else (if page<52 then 0x1a88350c6a10d411a8034f869e8d3c1a7634e869c8d381a6e34d869a8d341a6634c86988d301a5e34b86968d2c1a5434a46940d271a4c34946920d231a4434846900d1f1a3c347468e0d1b1a34346468c0d171a2c345468a0d121a2234406878d0e1a1a34306858d0a1a1234206838d061a0a34106818d02 else (if page<53 then 0x1b0c36146c20d831b0436046c00d7f1afc35f46be0d7b1af435e46bc0d761aea35d06b98d721ae235c06b78d6e1ada35b06b58d6a1ad235a06b30d651ac8358c6b10d611ac0357c6af0d5d1ab8356c6ad0d591ab0355c6ab0d551aa8354c6a90d511aa0353c6a70d4d1a98352c6a50d491a90351c6a30d45 else 0x1b90371c6e30dc51b88370c6e10dc11b8036fc6df0dbd1b7836ec6dd0db91b7036dc6db0db51b6836cc6d90db11b6036bc6d70dac1b5436a46d40da71b4c36946d20da31b4436846d00d9f1b3c36746ce0d9b1b3436646cc0d970b2636586ca8d941b2636486c88d901b1c36346c60d8b1b1436246c40d87))))) else (if page<63 then (if page<58 then (if page<56 then (if page<55 then 0x1c1638287048e081c0e38187028e031c0438047000dff1bfc37f46fe0dfb1bf437e46fc0df71bec37d46fa0df31be437c46f80def1bdc37b06f58dea1bd237a06f38de61bca37906f18de21bc237806ef8dde1bba37706ed8dda1bb237606eb8dd61baa37506e98dd21ba0373c6e70dcd1b98372c6e50dc9 else 0x1c9e39387268e4b1c9439247240e471c8c39147220e431c8439047200e3f1c7c38f471e0e3b1c7438e071b8e361c6a38d07198e321c6038bc7170e2d1c5838ac7150e291c50389c7130e251c4838887108e201c3e387870e8e1c1c36386870c8e181c2e385870a8e141c2638487088e101c1e38387068e0c) else (if page<57 then 0x1d243a447480e8f1d1c3a307458e8a1d123a207438e861d0a3a107418e821d023a0073f8e7e1cfa39f073d8e7a1cf239e073b8e761cea39d07398e721ce239c07378e6e1cda39b07358e6a1cd0399c7330e651cc8398c7310e611cc0397c72f0e5d1cb8396c72d0e591cb0395c72a8e541ca639487288e50 else 0x1da43b447680ecf1d9c3b347660ecb1d943b247640ec71d8c3b147620ec31d843b047600ebf1d7c3af475e0ebb1d743ae475c0eb71d6c3ad475a0eb31d643ac47580eaf1d5c3ab47560eab1d543aa47540ea71d4c3a947520ea31d443a847500e9f1d3c3a7474e0e9b1d343a6474c0e971d2c3a5474a0e93)) else (if page<60 then (if page<59 then 0x1e303c5c78a8f141e263c487888f0f1e1c3c347860f0a1e123c207838f061e0a3c107818f021e023c0077f8efe1dfa3bf077d8efa1df23be077b8ef61dea3bd07798ef21de23bc07778eed1dd83bac7750ee91dd03b9c7730ee51dc83b8c7710ee11dc03b7c76f0edd1db83b6c76d0ed81dac3b5476a0ed3 else 0x1eb83d6c7ad0f591eb03d5c7ab0f551ea83d4c7a90f511ea03d3c7a70f4d1e983d2c7a50f491e903d1c7a30f441e863d087a08f401e7e3cf879e8f3c1e763ce879c8f381e6c3cd479a0f331e643cc47980f2f1e5c3cb47960f2b1e543ca47940f261e4a3c907918f221e423c8078f0f1d1e383c6c78d0f19) else (if page<61 then 0x1f3c3e747ce0f9b1f343e647cc0f971f2c3e547ca0f931f243e407c78f8e1f1a3e307c58f8a1f123e207c38f861f0a3e107c18f821f023e007bf8f7e1efa3df07bd8f7a1ef23de07bb8f761eea3dd07b90f711ee03dbc7b70f6d1ed83dac7b50f691ed03d9c7b30f651ec83d8c7b10f611ec03d7c7af0f5d else (if page<62 then 0x1fc43f847f00fdf1fbc3f747ee0fdb1fb43f647ec0fd71fac3f547e90fd11fa03f3c7e70fcd1f983f2c7e50fc91f903f1c7e30fc51f883f0c7e10fc11f803efc7df0fbd1f783eec7dd0fb91f703edc7db0fb51f683ecc7d90fb11f603ebc7d68fac1f563ea87d48fa81f4e3e987d28fa41f463e847d00f9f else 0x204c4094812102320444084810101f203c407480e101b2032406080b9016202a404c80910112020403c807100d2018402c80510092010401c80310052008400880090001ffe3ff87fe8ffc1ff63fe87fc8ff71fec3fd47fa0ff31fe43fc47f80fef1fdc3fb47f60feb1fd43fa47f40fe71fcc3f947f20fe3)))) else (if page<67 then (if page<65 then (if page<64 then 0x20d841ac835106920d0419c833106520c8418c82f905e20ba417082d905920b0415c82b105520a8414c829105120a0413c827104d2098412c82510492090411c82310452088410c8211041208040fc81f103d207840ec81d1039206e40d881a9034206640c88189030205c40b4816102b205440a48141027 else 0x216c42d485a10b3216442c485810af215c42b485590aa215242a085390a6214a429085190a22142428084f909d2130425c84a109321244244848108f211c4234846108b211442248441087210c421484210832104420483f907e20f841ec83d107920f041dc83b107520e841cc839107120e041bc837106d) else (if page<66 then 0x21ec43d487a10f321e443c487810ef21dc43b487610eb21d443a487410e721cc439487210e321c4438487010df21bc437486e10db21b4436486c10d721ac435486a10d321a4434486810cf219c433486610cb2194432486410c7218c431486210c32184430486010bf217c42f485e10bb217442e485c10b7 else 0x227244e089b1135226644c8898912f225c44b4896112b225444a48941127224c4494892112322444484890111f223c447488e111b2234446488c1117222c445488a111322244444888110f221c4434886110b221444248841107220c441488211032204440488010ff21fc43f487e10fb21f443e487c10f7)) else (if page<69 then (if page<68 then 0x22f445e48bc117722ec45d48ba117322e445c48b8116f22dc45b48b6116b22d445a48b4116722cc45948b2116322c445848b0115f22bc45748ae115b22b445648ac115722ac45508a9915222a245408a7914e229a45308a5914a229245208a39146228a45108a191422282450089f913e227a44f089d913a else 0x237a46f08dd91ba237246e08db91b4236646c88d891b0235e46b88d691ac235646a88d491a8234e46988d291a4234646888d091a0233e46788ce919c233646688cc9198232e46588ca9194232646488c89190231e46388c6918c231646288c49187230c46148c21183230446048c0117f22fc45f48be117b) else (if page<70 then 0x23fe47f88fe91fc23f647e88fc91f823ee47d88fa91f423e647c88f891f023de47b88f691ec23d647a88f491e823ce47988f291e423c647888f091e023be47788ee91dc23b647688ec91d823ae47588ea11d323a447448e811cf239c47348e611cb239447248e411c6238a47108e191c2238247008df91be else (if page<71 then 0x2482490091f923e247a48f091d923a247248e091b9236246a48d09199232246248c0917922e245a48b0915922a245248a09139226244a489091192222442488090f921e243a487090d921a2432486090b9216242a485090992122420483c907120d2418482c9051209241048189029204240648089009200 else 0x25024a0093f927e24fa49f093d927a24f249e093b927624ea49d0939927224e249c0937926e24da49b0935926a24d249a0933926624ca4990931926224c2498092f925e24ba497092d925a24b2496092b925624aa4950929925224a24940927924e249a4930925924a249249209239246248a49109219242))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank79207) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank79207]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank79207]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank79207]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank79207]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank79207]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank79207]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank79207]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank79207]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank79207]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank79207]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank79207]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank79207]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank79207]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank79207]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank79207]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank79207]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank79207]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank79207]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank79207]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank79207]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank79207]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank79207]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank79207]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank79207]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank79207]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank79207]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank79207]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank79207]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank79207]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank79207]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank79207]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank79207]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank79207]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank79207]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank79207]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank79207]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank79207]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank79207]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank79207]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank79207]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank79207]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank79207]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank79207]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank79207]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank79207]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank79207]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank79207]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank79207]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank79207]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank79207]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank79207]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank79207]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank79207]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank79207]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank79207]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank79207]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank79207]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank79207]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank79207]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank79207]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank79207]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank79207]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank79207]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank79207]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank79207]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank79207]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank79207]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank79207]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank79207]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank79207]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank79207]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank79207]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<4608) : wantedMask i=outRhs i := by
  by_cases hh36 : i<2304
  · by_cases hh18 : i<1152
    · by_cases hh9 : i<576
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
            · by_cases hh8 : i<512
              · have h := outPg448 ⟨i-448,by omega⟩
                rw [show 448+(i-448)=i by omega] at h
                exact h
              · have h := outPg512 ⟨i-512,by omega⟩
                rw [show 512+(i-512)=i by omega] at h
                exact h
      · by_cases hh13 : i<832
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
        · by_cases hh15 : i<960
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
    · by_cases hh27 : i<1728
      · by_cases hh22 : i<1408
        · by_cases hh20 : i<1280
          · by_cases hh19 : i<1216
            · have h := outPg1152 ⟨i-1152,by omega⟩
              rw [show 1152+(i-1152)=i by omega] at h
              exact h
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
            · by_cases hh26 : i<1664
              · have h := outPg1600 ⟨i-1600,by omega⟩
                rw [show 1600+(i-1600)=i by omega] at h
                exact h
              · have h := outPg1664 ⟨i-1664,by omega⟩
                rw [show 1664+(i-1664)=i by omega] at h
                exact h
      · by_cases hh31 : i<1984
        · by_cases hh29 : i<1856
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
            · have h := outPg1920 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
        · by_cases hh33 : i<2112
          · by_cases hh32 : i<2048
            · have h := outPg1984 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
            · have h := outPg2048 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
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
  · by_cases hh54 : i<3456
    · by_cases hh45 : i<2880
      · by_cases hh40 : i<2560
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
            · by_cases hh44 : i<2816
              · have h := outPg2752 ⟨i-2752,by omega⟩
                rw [show 2752+(i-2752)=i by omega] at h
                exact h
              · have h := outPg2816 ⟨i-2816,by omega⟩
                rw [show 2816+(i-2816)=i by omega] at h
                exact h
      · by_cases hh49 : i<3136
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
            · by_cases hh53 : i<3392
              · have h := outPg3328 ⟨i-3328,by omega⟩
                rw [show 3328+(i-3328)=i by omega] at h
                exact h
              · have h := outPg3392 ⟨i-3392,by omega⟩
                rw [show 3392+(i-3392)=i by omega] at h
                exact h
    · by_cases hh63 : i<4032
      · by_cases hh58 : i<3712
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
            · by_cases hh62 : i<3968
              · have h := outPg3904 ⟨i-3904,by omega⟩
                rw [show 3904+(i-3904)=i by omega] at h
                exact h
              · have h := outPg3968 ⟨i-3968,by omega⟩
                rw [show 3968+(i-3968)=i by omega] at h
                exact h
      · by_cases hh67 : i<4288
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
        · by_cases hh69 : i<4416
          · by_cases hh68 : i<4352
            · have h := outPg4288 ⟨i-4288,by omega⟩
              rw [show 4288+(i-4288)=i by omega] at h
              exact h
            · have h := outPg4352 ⟨i-4352,by omega⟩
              rw [show 4352+(i-4352)=i by omega] at h
              exact h
          · by_cases hh70 : i<4480
            · have h := outPg4416 ⟨i-4416,by omega⟩
              rw [show 4416+(i-4416)=i by omega] at h
              exact h
            · by_cases hh71 : i<4544
              · have h := outPg4480 ⟨i-4480,by omega⟩
                rw [show 4480+(i-4480)=i by omega] at h
                exact h
              · have h := outPg4544 ⟨i-4544,by omega⟩
                rw [show 4544+(i-4544)=i by omega] at h
                exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<4738, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank78680) j)) : ∀ i<4608, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  exact U25CarryPilot.exactCore
