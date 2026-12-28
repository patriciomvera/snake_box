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
    let pair : Nat × Nat := if page<72 then (if page<36 then (if page<18 then (if page<9 then (if page<4 then (if page<2 then (if page<1 then (0x3b1030809270503378a042503041404081d0705032eab028b3001804f0908100804019d0c40030d03150702048631d95040130c0809070a0309130d0231a20180083817280603028d432eac02eb064238080f111f0b0301c02018030402e9019d32917f0a07070907090302b301c0201906050336e31c03112702021108022f32ff55018b100807320f090203c4041c19040303c8041c09100c06022f8501eb04400c307f090107201f0c0303c008241804033782010603c00829130403019d5b30b6260a0180360a0f0702180c0401c1021d030501c30419100f0503019d5b30e6018040160a10010e0a0336f21c25030503c520020518031d070c05031b02a201d920010f040b080304872f8503e51620090707080903019d31c178082f112018070903048632a9640a0c0614070436fb182403090309070201b5030903211808080804080b025b33a10401a4040c0303060902432eac02b301c02f100c05080203ad04030c3d050303ad04031138050337930b2d030336ee04350305040321140321060336f22d0803041d060337820c2518040303b00451030402e9019d31d9424e100f050309240b0401d50a0c1a04042d33cf01a20d2505053793010603d5010603d1010603cd010603c9010603c5010603c020020501d729120e051006040a100f050c010e050b0508040c022d5b0101b30230a102d90210505603070709070f020313010205020034e801012eef02cb261909081f018d0801018301015c010101e301f632a9500f45060132c601c0300807210602427e010707130e0408010402040300,584) else (0x2d32cf0180700c06013d080203db2fb103a310542018070233815001901c0311060230a40482020601b433fb01b629120e150808021b02bb1601b119100f0703039b3a080715030507080102bd32a52060610607051d0f0a0333d973450107071f0702019d5b30e601801f280f0a1001150b0233db01d71c050730060333fb01b6014107100f07021c0f140d07080705080133d420180187040233c618474004023c0102039d300c03240502328c08670303202002021c010234e8251c03140502300103101002020c010233d42001970303380103180103080802020404020132a77c046007095007022d592d32d3671069100f090332d357204039050532d377402910010e07032c5b32ff01e007070a0704018633a9020f150b3a2f080533a35b19030531b8297e180406018732ff020832a701e0020701a70a0e0208050435bb01072d33d901e010010707070301d60a0e02080106070301e007090b040401bd01d71a030501d709110a0441060201d7190b04033e060204872f8503b3231d143c0702048732b8084f09010728080236d7032404282506023484671040392f06032d01b432a56f403f0a270803049d2ebc03ee100f210719080401c027110721050201c0300f031e050201b55b33e748082f0908030d1c0b0336ef03211304091c070201b55b02d031df37090b0d200903318a018040200404318a0180411f1805032d02a530e62f1008396008042eea1b02bb166a4020070430e601802f141d100603019d2eea5a039b020721070302020a07091803051100,571)) else (if page<3 then (0x36f22d0b041805022d02a5318601830434200704018732ff38019f09110e082109032f8502bb01c106040501c00304190404019c2f8503a340180f1110080301c0011f010f050302bb01af14030602bb01c0031d0405028f02a531951008394f1108054601dd1801c016020807090f0a02318a0180610304318a7b085e18050320401f09080f11110803019f1031030501af1120011005032d338b1f20080199060501c0011f030501c1061910010e0602019f1c44030334e82024030334e825020432ff506b20051f060303c51b0c030333ad01c31821040401c0201c030c050204862d31ac421b03422d080401b502d132b6360f1f0e0e0a090201c116020403ad07050c0728060332c202e901bd0226050332d658280838201f0703028f2d33c60c0401a10604378a09200b040333b101b70719040501c30c0821040401c020020501c11f18030436977309030908010f07090301e1180608040231881f1c044557290708022d02a52d32a8045c06042d329801c101f00b04350703063004080304150703378a010603c0010603bc042510040331863b040801991c0c030c090101c020100f0309060101e01008073c05023801022020020218010230010310100202329601c03f03046e32e8102f100c060208010231c604172107018806033c01031c010301ca308e01f00f091f19080180170a030c01032f8502b301e11e080408050800,519) else (0x32f004b7020504a80f0709040301e32d01f72f850494120507080204872f8503ea0c38050336f60c14240403028e34e80722180304070237820c2c020214060102a5328804082f2029070201b401b501b42eef03950e1027092711180c022c0102d032b9082f0c0c20110a0231884f350704311b070402a431886f15070438142108130b0101b55b01f72f8502eb0181460703019d31a901eb030307071002120a012eef02b35d234f0809220802318a01800858180a060201c00f020501c30c111f040301c02f1003110501328804018303024001023001022f85028b01ff0a07100b0702080102041002015b31be0395130902010839090201b434bd0265020c360301230a0231bc03ea340d040f060301b63086039f4b231e040609150a0235a6172a04060e10070201b901e0080f0508030930080f0b010201f72f8502b320600187070231936818405705022d2f33f1026319060433fe17020533d70180080707020f070334b30198010e040301e0100b04040333ac10107504052d32cf01807012050433d1700c0604040180700f030138060232d10180700c0606060301d709100f0533060231863b0410018c3006022f8502b30180402027060203db328b0420018c111f070236e605300f040336eb2b11031c050233fa482a1d31083707032f8502a3381006241d2910170a0434e807112004035a33de200188040434a601b730030401c027020434a9018629081805035b019d329b7c040431f12a562611050301b5019d32df38030e060332c6680a4f37050401c12611030402e8019e3291060476060a080401c03008030401c1300707180c050700,603))) else (if page<6 then (if page<5 then (0x30fc019008580807032108014001022d33d901f0080724060232a96e0c0904020801020420020136da28020636fa081904060e1f07014330df7a0640210603028f4331df4f121706022eea02d6166a4719060331e643040c0d1006025b028d432eac02b30180370b2d0903318a018040200f090602019d319101800189070b051b080133a31812025a1102053b1a0a0132ff506b041c050336e313090314050301bb140c240402000636eb3c0204038c0c350c031006025a32fb20401f1a0f200c090234d432091407050236da250335040303ad0403082d0503601f0908030c21070301c708111c0318060131a4032005033d381f25170a0133d160100309062f16080101e0130c032d050232fd28580f20050301b718082804022e2d33af01be061427070201f92f8503ea0921050301c10e1203032f8502d80192200a1e0602019d31a93f200199050301019c31d9080f2117180a2f020d190d032d35b0090718081117080201b532f4087e4905032d33fb01b7030533fb4202733018060301c001200e04035b33f93801c004042d35ae45030401c038020401b72819030435b235040807050301c039020401f1070106040301c126140410050236ef11070729050301b501cb318a3e126e1921080301b55b01f72f8502eb018821070401b70a20030401b718020533b101be11030501c00f1217040302bc01cb31a10818190866190908100c0302ff30f931019738050401c02f020401c12e020432f003f63018090714050800,553) else (0x2d01b532c468185f060332f41820183612170f0802019d31a90180401f05042f853f02fc2f18080735080130a102b31818271107114020330b0131b87a060859050201f92f8503b3372a3206012e32d650121e37200b310901038c0c090329050436f2010603a4101904062d060101f730cf018010313706022f853f02fc03053192740c2f180503030c0c150705032d33b12801c80f190b0419090231f3010501cb31a930302067060330cf02a3300818300f391f110a0231f32070082b050101805b150c030917070236e6240c14040236da301d032805015b01f72f8502b33e423738080201b5019d2f8603b3271632070231b801800838040331b8018002052eef02b35d2337092f070202d030ff60082f0b2d070201b501e46e2f8502eb090f30301f0a0331b8018037030401b52eef03da101805032f8502a20191430c050334e8070a072005025b02e72eef02a3383523501f09021f014028040401e32c01cb31a82c0c300f2a16300b032f8502b301804017050331d908287215050301b7010535ab7d102808180602029059019d31e170030c21070f110b0234970807110f050201c11e020401ef1a0807120e060201da071f0304030702021b050401d6030710080719070332c760020532c530300187040432fd28580827050433df01f8020534e951020634d43801a7030501c01f020501885b34ed0208070811080330fc019008292f050435823801a708090504048631d97b0c370208070302e9019d32e0091b0c07020107070b0231a93001873a04042d33f901df1208062407012d33f901df120e050301c01f19070321050700,597)) else (if page<7 then (0x2f34fa0f31040335a9112f516b0501018701e132f6106c0c0b610801048931e1042d0403048931a6600c2f0502318601800c131c050235a9083851040302e9019d32910a0e100820080335d540450c0f5c060101b732f3612601115b070132d4701037095306015b33af0180030302b343020402db1b3d4104022602b31842040402f63d380952050136da180409035006012e2d30fc02db5805045b30fc02db16423e060332df02db1642281606032e2d30fc03b3040531d7010830fc02eb06423806064f08015b30fe2c34082f060b4b090136da15020436e303090318050236e6090310040336e3130903084806012d34aa0401830128060236da0105038c0c020435a60b010c1c050235a90838600403018733f21c18040202e833f21c0711050201b52d33d004019405042d31d101f807113057070401e12d34cc1c090f060201b5358a1b1c0705060302e8338e1040200910070436da1c09030436e31804030c4406011b02834902018c09100f080301e010080703410601101002021801030c0c04090403080802021c01030c0103040440030136e308040321050203a4180403113f060101e001b4319247390708280803029134a90c041c0503029133d2440710050303010616300c0233d2303720040234a2200840381f0602318a0180083817050201f92f8502b301804f05032f8502b30180400f05035b01f632a940030d020d083c0a01432d32900a1e37213b0801019d31a9303008186e35050900,546) else (if page<8 then (0x19f280821040401c020020501c11f100f040301af110130040430e601c02011040435ad1c7f0908012f010e090301c02011040a05060201c0201f030401c030020501e0100f030204060101b532f10c284c1b0750080233fe100711040333fe01075b33b601a01704062c5b32ff01e00e0208073f090234b37e3a0107071f0702028f2eef03b340041d1716080201c0211707040301c01722060f020807000e0220030101c0032c03041001e1070709071207011e0210030101c0201807050d060108080201301002030101892d01b3019d32d2171f0f0306081f0201070f0002de062310050a060202e30f0e100b0706021009020423050602eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e0141050132f32112061a10056328090101b7390203082058680808060107120f0b0201c0300807040230030606040201c038060121050101c02502180819060101c0201807040201b7291b04040201c0201e030301c038060111050102d75028060105040612100a01338c048a020f07050407050e0a01019d020849040301c020100f040201e0100e010905012c040802051d04070101b1020e020d053c070230b630024e304f0504081002120c030201de020e020d050402060a0031c204052801c30501300805130f019406012d30fc02b3423e0193060101cb31d930081818060259019d31d0050c0f21181008018b050c00,544) else (0x33d50c06018028050534a83501aa030603018027030608018720110405180703020c0807070301b93709030401e70a080605050201c0300f030401f0080703021c060133a76707310819060130a102bb01801f10410602318a0180370c142106022eea1b02bb166a1f41070330a102bb0180402010060201e333c620217f1107090802192603020c0505019d319118680a373e070a070504180d0102eb33ac0a75070a07050401170b01019d5a30df58683f060232d301a70a0e0a0730070204872f8503cb3f1117060202d21731d20e020f03060a1e11150b06092f10110201895b30fc02cd041a60031c090f290c035b01f73197018622050401f72eac02b301c02018060302e932ee07413256060532f004aa0d070907060201c017240411050159019d31d917270a07090f0a2f030804053010022f854702ec40140c14070332f003f33804080705100802318a01804020180c0602318a01804020190503318a0180570a180b060231b8414010462806032d33af01bb250405339e4906018022050501c020020501c11f18030432c402eb7c3f111006045a03dd07050407060301b70a38030402b301c020190404517f050c1106060301b90739040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c060101b532a501806106071633080202bd01f730f6070118217708300a021b02bb186027084018080230a102bb01c00f210503019d5a2eac02bb01c0160605019d31c101af12150a10070336d70f091f1a0f0f070201c0011f030532dc01c0160a10010e0702019d5a30e7754b160a10050a090b010a290609061b060201c020100f0306060101ac29040803041d070230e6018040201014060202eb33ef0c21160a0903130504080c00,649))))) else (if page<13 then (if page<11 then (if page<10 then (0x380802014002060301328c01051008470303180a3d3f0402201f0202300103100f020238010318010308070109040031b6018e354b0f09091f0802442eac038b183709600701019d31b95828122e060201f81731fa181012250950090132dc78081f28050230a403cb0f1018050261480c0305073507420f0f0b0203ab30df5828420d060201e332ff4f021101851008080233bf01f9020601b430e301c101e00e02080741090101e30d0807033e06015a33cf06020198050533fe19020501e010020501e10f0807040301e0100906040301e00118020405060201e0100f030401e018020501f0080703023c060101f92f8503b33729050231b80180370c1d30060135a30e0119040536d70f0a0f080719280801348701bf02080720060201e1170106051b060202d231b850303707041e0f090201b5019d31e17e380504019d31e110018026030e070201a40c28030430df039b2908110503019d31a9724e2e0a06032d31d6020730a402a301c03008050334a807010801b2050401c031070704022d32b101c8280f051c2001800106210c0101c31c110f040301c03807031e050132934030080c0502019d172eef01cf5401981003150d320b035b33ae270201af050433ae2901882718050331bc03f02e11040435ad7e12070920060f080301c001300e040336a10108634f29070509060301a70e2311040401c030020501c12f0205019f0e2c0807051c080800,527) else (0x19f1c41030401c01b21030433ad01bb25030501c0201c03090502048731e304253741080408090130df03d1040807150305080102e9019d3291430c370a0c0411030b0101c020100f03020c07000b01002c01b532c53828081847084f0a0132dc50301f280502038320181f160a080702019f2f8503b32721073f070131f3120e780402019501f0010d010918160a260a0103df010403da010403d7010403d2010403cf010403cb01040c02720c04030403050222050133a767070a27050234a601b7280818050201c11e020f0f0502039b37090804020187339f3801a70811060336ef1008071108060333a70191020401b6338d18682905042d33f901df0305339f3801a7030535b129020533d7018027030501c01f1207071f06013192740c1f10311016080133fe100711040333fe170a0730050201e0130507052b060230a403e33807100502338f180191030401b7181217040332f004b7020536ef380709040301c03305070402028e34e8020635af019b091724040f07014330df7a064f1101170c090201c12e0907040301e0010e090106050a080133fe3a020401b70930010e18060201f107010605050301f00807030213060201b70c1e1e08070a070001ca31fc100801870501018001012d31f11302b4110f121806080a5e0c0340021e03011030020220200202380810030140020e090400,505)) else (if page<12 then (0x180600d060c023f0701018060100e01053c0701018060100e01090602018060100f050438070136e60a290f061b060136d80e30030f050336e9010603a6010603a30106039e01060397300e010918060101c502191e040335ad4737120d23071701110a0101c0201e030432ce01c01d150c010908080130b801c020100906030e080001800101700103101002020c044003010180010320023e03012f8502b3018040202b06012d2fa502bb24110c0c732409014001021001020420020108180201318a6120105e0913070140010320010304020e0301202002023010040301240c0f0312050301c020100c030501400103019d3382152904032002020d04002d32cf7e026b06170702027e6010020d0603018060100c030906022d32cf0180700c060603018060100f04040180601c0305018070020601e0100c03030638070136e60c2414210501048632a93702200e07121c090103d92d2fd501fc0303011d01ac0c0a0234b875018b030536da0106038f0c41030436da113c030436eb2b11030436eb0106039d300c030918060130e6018040071910140701348401bb0b152411060133fd60130903320f0701048931e1020604872d31b6045c4106032d30db1f1c04019c210c080235ea045c410309080c0800,470) else (0x5b01f731d7292017060232af010331d94002032eef038a2008040231d3250b151b040189070131e601025b31b90180030131ad407903012f8501bb01af141d280602318a1c03110c03090418780a012f8502cb300f182206022f8502d90a180719171208022eea1b01bb0196193128017709012eef03aa081376050102ea20203004022eac03ad022b040202ea202011040303ad020c1f6105012eef02ea404604022eef03aa083e4b05015b01f61731c9405d06025b01f731d729285444070101e01f0302043806012eef03aa085e2b050132ae01801f081948060332ae01802808103f090820090101c0300f03021c0601019e2f85038a100189050202be32f3180741710602180a5e030201c03f03020418060131e1010431c320200185040231ad0c74030231f920018303032eef03aa087b040303bb0a68020c05012eef02ea4003032eef038a200189040231db40026f040232fc1a200f2305032eef03aa1b6e040201c0201f05040301c03f02051a0619030204081008000180010104a05002016020400301018001032008020201f00f043804014001021001020220020108180201201010030140010320010302040c030104040803012f8502cc0231330201860702201e0202300103100e020f0400,468))) else (if page<15 then (if page<14 then (0x10021e030140010310041c0301049d31c2200121018d0602049d31e201211d70060233fe10201804022f071226041d121f08260a0301f731c1100e01091f3009121d1116110e02019c2fc701e101b60228070a080302e9019d32ec2b030e060234e9010331b7018f0203400103100103019d3397020432910186020431d8724d0908050232e9018801211d1356070302eb019c2f850395460f310703048630fc290e09100f3108094611070d02049d31c90a0f0121097e06180a0136d830020636f018110e01091507012f8503ea020332a2374003022f850104432eac048a0303202002021010100301019d319101800a3660060201b5328d0180184b1c03043a090233d70928101812250938090201018601cb2fef01f907090f211047310c022d01f72f8501eb01e01f09092f090233e9601f03112d060230a1028b01c03f07021807022e6e319001801847080919170a026e2f8502bb685820060301e32d01cb2eea039a4b20110f110a0302a5328604480f090810080233fe210f18040302e9019d32e009181611090f090120020e030132d05c643e0d050130df03d10408070c060236eb3c030907050220040c030101e00718032d05022f8502bb019f241d17060233af01034001032008020230e36e01986a040a1068500903019d5a2eac02bb019f21160704019d31c1019f1012151a070302e902019c2f8503f51f0e0907080a0102e9019d32911810082f0841070a0101bd12111f0905060101bb14111f09031107002f8502d2180a0e1901a007012f851a0380030330a302da40080199050131ef4002022eef02ea20200191100600,597) else (0x1c0200117010605070101c020180703021407000180010103db328f045c04022d02bd2e2fd802e508083118470a02018733aa09100f1326070409100f2019092650080104892fd901c91f0c05070f1a19270b0202bd308802e802035009071315110b0202eb2fda1b02cd0202523709084f0b012d01883087039e7705021b02d1018903031b03d1092004021b02cc02019c04031b02d10199030333ab226d03031b03cc021c040310100202018730b5039a76020340070120010310023e03012001031004020202023c03015b01f730f001806001022508032c5b32ff01d7090e020f08021b03d129030320010310080202020602020404380301018701cb31df190f1326070434b159082f19050234b161020534b129382f040434b1610f20081137070132c51b02ce7c10201030080102bf019c2fd2020282040203317f0901260d0133c401032e3380061277050233cd010333ae4f02033398010418370203019d32b3022b400502339867020330100202019d31d80801b7040333ae06126e040333fb0104019d32e0020432914f02047032d6020532a93737030334ab0104019d3390020432a967070920050132c51b02cd02020189060531bd1b02cd047a0e010908300a0201f0030c091b1d060235a30e010325050301f00f05051e1906024330b70180403f0a071f080140021e110400,500)) else (if page<16 then (0x2f85028b01c03f090810090801201808030140010320010302040403013808020201c03e01050c01870603380103180103020602030101cf111e0117050036e101060397180601113006014331c70180403806060702018040380601051c070101804038071105020180403e0305018078020601c0380601050c10070136f02907050207050e080101bd12110f0f0109070134e807221807031607000180010131d21603071007080a0802041c02720401600101080102044002012801012401011e01013c0415030001872d0187019e2d5b2fce01af490722730c0136da1c020534e04d01881309050436e3010603a40106039c01060399010603950106039018040311050235af01a4020536e3130903080930070136e4010534d4010503a101050396370414040236e3390301130502039535030404040395380202021206020390281409040436e3010603a00106039c01060395010603903804060e050234b10e73040725090b09090202e9019d2eea03f33307020f0203100b0101862d30d002a32f11100807212b0903151b0908100c130136e3390314040303953804021209070701028e34cc1c07162b060231a76977201005024028170505180605140900,451) else (if page<17 then (0x2d31df020231d702f5023c04022eef01042eac039023030230a3018b01c03f0908100808022eef03ad0204018005012ed702f4407f04012eef038a2010040230a3038a1019040330a3039a08110779060102d131914f190807201108780a012f8501b301c01739700601308a01c0201803166f070133d601030233e609181810126e08015a34a02326040234a220382315114807012eef03b30203039023020303ad02043d4305015b5930a302b3423e3e42080102d81318303f41060101f80703023c050101b533ae18102629060232c6681810301f31070101f8071130040133812858030233cd10020332a008110751050202d32f8502d91a2f091947080232a7383128040131df01032eef03b35d230401019d2f86028b01a808103f09200901019d2f8603a307700502019d329118106705022eac03a3102740050233c511081f310f060233d6084f07091906012f85028b43250b370e083f030608180d011731fa28085f0806021730fa01800a1e191e2b0607110b0131c940190769050230a303a31708611006013288047c040401329f035d200402329f03372020060602329f010631dc037a020103180700019d5a30f83e0227018107010180010103f06002010801020240020104a82802014331d906610402380820030104c0010201c038070190040202b30836060309107708020180010340010308100202040c10170400,517) else (0x8023e030108043c03015b30fc02f1423e01053b080132c4018037280402348101042f33d4019a03030810020232d667081107390603018832ec2a021c100838100f0a02020e020234c2018007030d0502040c30030134c2087803030851271f2805012ef003a33737210501329118020333ae0612030333b80e6f0302082002013488181030602a06022f85029501804f2604060702021e020102bd2f6f2f8502ca081801b108022f85028b01c0013e11060232ae01803a06480817070110010231b801b70c1d0f050230a402db01c0030335bc03072a0710060132ef400202083802022f850104432eac048a03032eef03bb4f03032020020201b907201908050130a102bb01801f1041060230fe01eb01e00304055b30fc01eb01806001021c110903018060031c0c0530070232e76818601f1101022d090203f02eef02db0f111f094e01180a0301c10e08210402338c03f301160a17060202be2e32cb437a160602019d5a2eac028b01c0050502e930a303a3283f110603019d3191018022021c3f0908100a022f8602a3101c018b1d2b070334a807092001990709070801028b01ff03020c110602028b01ff050c01100602081801c00303400103200206030108781f230505010180403f1113050240010320040403010180601f060b350219080002d22eff0297091f11019007012f850104432eac038a2001890501328a0180180300,519)))))) else (if page<27 then (if page<22 then (if page<20 then (if page<19 then (0x3980105038d3c03111005012f8504ad02022eef0390019d030230a3039f1b02710502019d172ffa01c03f0908106022021c0c001c0402021e0103020201800301018a0a0401b20a041c10050a09016c0d0120010201fe0109081305020401020240020134ec043e03015b34ea04033b05010180601f0603083507011030020101fc0309191f21060140010201fe01090833050201fe01020718050301fe01111023050201fc0309182105024020020204200201081802010180403f06030815070103f031bf3c18286006020180601f030501806f10060338060233e960220e30050230fa01802503183f061b08020180403f060318060201807f06030810050701403c020220200202601c02023e01031e02020233e961021c113001040801403e0202601e02023c01031c0402027c020203014331dc020431bc207d030301c0201c0303200c020e02011b07001a010033ac01a702010180010134af13018703022f33f10273040332f94d4508040201b43386018f030334d8010432d4516e030335bf010434e801045b34e6020433cf0197020433a567070140190600,414) else (0x2ed30c0020282040203313f400a042f85028b01c03f0a071007010180403f0504090f0701019d319101804044040c0c080130cd0199100f300a0e07020180403f140409060130a3028b0198283f0908080809010a760a3709152009011106200c000180010135d81e384704031e02400301200103020838030120010302103003013e0220030134e8437e0a080d23070201fe01090522111f0701400103020818030132ee10317f050c1107011b01cd01ff0c271d060202100202080810030134ab02130d04010180403f090b040a070120200203010180601f090906290702019d3191018040480810011f090032b20102328701021732850180030130c001cf111f05040169080101e01f020501fe0105040830060133ac067d1f040101fe0105040810060134b1100f1e04000180010135af7c0606084f060134e801031c0440030103f03e02012001030408380301200103041002020808300301038c0b06060520240701400102042002015a31d10290102137030c35090233cd7c010b08301f0701018040013e0a0713070110100201202004030104ac021d0300328601022d31db018003012ef102d92018077d060101e01c03030e050201e01f020501fc0303060830060101f731b70180241c0500,467)) else (if page<21 then (0x2e933ae181008102807022d01cb2f8501eb0192024c1f09090231ad01f0030c090830301f03060b025f30700504030180601f03020438070133ac110f0849011e0c3509010180601f03020c060203d92f8502b21b027c1f0908030180601f03050180631c030605030180601f05040401807f030204050301807f06030805020180601f0505050335ad021c7f0901070702018732bb0180124e011e0704060a020180601f03090530070135901b021c7f0908012f090133e9600f100905030180601f03060b06025b32e7018060011e09080309020180601f060c05032f8501eb01e01f090906035b32e7018060280801022d09012f8501eb1601ca1f090d2b08010180601f0a080629070130e302ec018910031d2107010180400b34031e0601019d319101801828441c0701318a018708022f2006020180403f0302040602019d31910180404503060230a1028b0198283f070218080134eb3f080801b0050334881b023c7f0503018041023c0a0502018040013e050517070101b501b431c111070918050430460b160d0102bf30fc01ff050418010f1001800a0230a102bb01802f18050330e601804304190502019d31910180404205030180403f030e050201f72eac028b01804048060335aa01072d34e93f081801a0060435aa1010217f050430a1028b01c0030535af010735901d3c400405019d2f86028b0180053b0605019e319001800a363f060435af010735802d3c4f30050435af3c5f20040402a532860408400f09070335b03b450a300505359815019b030601c31c20030605030180403f05040401807f020602a601cf30030204080702019d319101804049050335ad0201bb0a0710200700,623) else (0xe010108040321019b05023c0425030036da0c09030434e04d0190030536e3010603a40106039d01060395080403210502039d0403101120060136d703110403101918080136fe041904060e060130e0038d020c091b130a0c090101b70a260a0e050231c2027701051c1d11080301b70a300707050234c90f053408010605080101c030080703022407000180010132b801037131b1086f0401270414180a66060133ac5f0202400848030232b80103432eac03b3030333ae2802032eef0390233704022f8503bb02032eef03b3020428082f030210280202400315180307060332f5073208080709071101260b0225400201040c30030131d702f21e7a04022f8503b302032eef0390230303329c0204570402712dfe03bb030332860c02032eef03b302040204084f04022f850104432eac03ea030330a3039a084804032eef03bb2f0303202020030102b126190908700602019d31d1180e2a072101471f0a014004020202021c030140100202020e0202040c0202080810030102eb33ac0604360a3806080f0a01133810700721060002e9019d3291181018600701019d319101801828015f070102860180600f10063b0701018732bb6f110f084907035a2d32bb01800f0838112838200b00,463))) else (if page<24 then (if page<23 then (0x33c6225e030101f80105020703023c05015a33a026182f1029070101cb30a901c0032e303f070201f8072103020903021c20050132fd40710302329118680302019e01052e70329f200403019e2faf02b53f09070c5118090102b31007201a050a09014706120c0130c702b30130070184060233b80104329b0e7203023384101a25630502309b01bd221c03100d14510e0a0133977902026f32aa2003036f2fb402d7300509015906090132d201042f32a5047c040245328a2065040232ff10018303037132a97a030333c6010532a96e0c030301c0300f0302042807000180010103f0500201100102080102024002010207051c2105012020020101fe01180920170601780810030104b4010240010308040c03014001021001023008020202080201300e02022d01b530cf5f01dd09011706240f580c03380103020836044405050280080a0f01070307190f082d04360e030801f7021f0827060308060227040036e1050a180623060136e1010603a20106038f080601212006010180350b35040501110801018040380601050c070132c401804027110a060132c6019030300807032608000180010150010118010114250200,438) else (0x35b1010403970104039309020308200202021e0202041c020234a9018609051b050201b432ee1010018711060236d30c20030101e334d70703021c1f070108100201020e02015b338c4811262b0d070131e130305f040233fb010333cd010333ae4f020333de1f40030208380202019d2f8603bb352a050201f81731fa28082f0828080230a303bb4f030333eb4002033010020233ae30500f0402019d32e0020432914f37030334ab010403cb010433de4f0709080501029033cd0702104811162819070b01100206030133d9018a2e0b04024001031004020236eb04271103040601019d319b0180433207030b03290a0035b1102001a1040130a102da40030230a1038a10030233ab0104019d3290020431fa07090189040133c4010232d40102019d01032d32a902023293010230a3039d020433b4010532970c02040180050130bb02b81f02380771070133bb010332cf40020330a3038a10030331e03702040709200302338407090f290f69070130bc018801b147040431c401c3350a1e050231c401f1070c1c050233840e0a161a050a096009013488010434aa073119215f280700,422)) else (if page<25 then (0x45328f0180030101f00c030938050101f00c0321040201f00f0918200501019d32900401830e0501019d3390020432fa02080b040131fb430c3a070406013490010201cb2ed803ad70040201b430a302f210306b060232cf40200303338f081863040234b20103019d339702033381010332910180060c040271329b01800303319801f20d10080a5107032e2ff503957c0408022c080032f5010402010320010231d8010502160a03023801f80708190101ae070101e301f62fd901f818070722018f09010180010131d7010502203f6f040101e333e60a0e0928016e080120172f680401203e12030202ea019d2ee902e6110f30090f080a03200106160a0e31070a5e07012e2d34b103032e358402045b33cf020431d9080203358b03020301885b33d5020187050233a70103060228030332fd0a1e5f040234aa092f19211e060234b3010401e333d5027e0905022d35b0020334d8010333fe010331d9018702030134a93057040335b1010434a90186010840050108023e030108043c0301019d172ed41b02bb01800a07021c380b012d35b8020301e334de020334860103358c010433d7018702030101b5019c2f8502db10064a272020290c00,445) else (if page<26 then (0x35a30e01051c050331ff01f30c03061807070201f0010e0919050301e332d701f00f0a1806070231c07808430419060131ff01f00f0918030617080101811e213f04022f85028b01a818013e060231a9301010012f08071221250b0201e331ba1f4804040b1509081f0b0201ff030607110f060202bc32ee0818214f28070330e601802f14040811070101f730e1019f0838110f092e0a0a0135ad023c7f030606020180403f03020408070135aa080801b0040335ad023c030435aa0818217f0503018041023c04030e0901090e0f0a07300900018001010e02400301020838030110010302200202081820030101f00c03211d05013001023e021003010c010101fe0126020818060240010302080803013e010201fe01051c2d050236e10e0121150502301002020e010201fe011e0a200602070132d77808701804171d012f0a003390010232d301024332d102024332cf0180030134ab040f0301338a01044532c70878082e0600018001010c0440030110010304083803011001030420200301400102041002010e010132c901800903013c0102301002020c040201022d020032d001022d32a501802c0400,431) else (0x2d231da350505174827080110200202021e20030103907317030103907a020203d931e14867040230a303a32245040201f72eac03da03034a01033392023b03032eac03a3370303019d2f8603ad022b0503019d2f8603bb1f0403100103028e31d3102f2307020c30090230a303a34d1a1005014004020202020c030133ac0104019d3291020431fb186e03023291183737040235b20816324e20060233c40104019d32a90204329367020333c6184f0303019d32e0020432ca300709040140080831040031bb0304080903110c0801900a0131c2310f0189040102bd019d31d3030531a82b023c040302bd019d31d00818210a01860801018858338e10401150070101862d32ab018f0407339f1d1040110f09070201f00f03020438060135a30906031e050201f00f03021c05022d33f82b02018b050432f37c010e04042d33b101f1020c050434a77c010d04050192020b0109050301f00f0306040301f00f05030401ff03020418050201f00f050517050235af7c0f0903150602019d31c11e0a300807190a25110b0232c502e80202018909081020090135ad7e0f0918011f070101f00f03061b050235af7c0f030535ab027c020d0918070301f00f09031503060235aa08187022050301f0030c031f05032d33b101f00f0919060334c90f091801021d070130891b02cf7c010e28070231ff01f00f031e0719300800,512))))) else (if page<31 then (if page<29 then (if page<28 then (0x2bb0e310707031007026b01f50a0e03010f070231b601f509060c070960080102bb0a3005070307100a560a0102cb3f0a070703060307090308102b07110607030e520a0101c0380601052b06024201b60711111f01111f090201c03b03011c050301c03f11050204140702019d31e9101a150504101a070e0404019d309b01f80c0910060331b601c34d0d040302b803152a1705043c0707090712060201f72fab02a50711270a0f10110a0201b718260a040401b718290601210f0702019d31df01330c0910080803019d31e0092a0c0913050a090201c038072808050201c038072e040301b706420826020602319802b8112a070e06040e2a070502072107037501af113106080e1301510a0101ff111020040102f33b010701090601090f0a040a0b05020201070307060603060b06030c09012714161601010d1806130505070a100a0305040105020a060109560a0207112703020507072209030a01c035030601071019470a0b0171329b7b050401712fb2019501f5030c0c105c04360b00018001014201014001010a010103d6010303d3010303cb040333040001804f20030501805f1009060105320800018001012fa002ba3505050e096f080133c4185f03012ee902e73f1809071256080133ac4f020233c4010333ae010431b7183703022dfe02ea202030050230a303a3020418181f030233c6221540040110043c03011008020202060202040438030133ae010431b7184d030230a303bb1f162a310600,550) else (0x1b4019e31d00818395f080709013381067a0302019d309101c0490710055b080231e040203b021406070102bf32f07c010c0233043a090001800101019d32910a7d04013c0101329b0e670804010439020032c401800f10021f30070131b8018008391f050103f17130cd3c1818103f09380a0003af010238080180030140010308047c030140100202040c70030108200202041c600301071a210707234f0701081030030108200202101020030101fe01050418050301ff0e0a09040335ad01840415031d060201ff0e0a0c040333ef01021f02011a0a0801083802023e020803015d2d34a02020410f161d090201fe01110d0a19060201fe011117081107070135a4020b013604060130a303a31708500502080237030004b1010133b60102338801024332c902024332c70202019d329b020232850102338705018003017132c3040878050133b404080276050101c0380601050c060202cb01090801d502081706030908700a0102a73f060b010a65070131a501b13708040332f91b1e0a0710060232f94307090763060101c335060121050201c0380601051c0602019d309b01b706381b060331b601c3390212050301b706380a040401c03807110403019d309b01c03e06050401c03e020601f80601050c1060360800,475)) else (if page<30 then (0x1ff03020c30050131d80712382105031f090f08030e1f0a27090201ff03021c20050132ff3f091007361b070105650214040131d8074a0f1227180840090001800101040c300301019d329b096c040230a103a202660402023e023f040001fe01050408050201fe010c0530050101fe01050418050201fe01050c040301fe0109030401ff0207030401ff05040810050201fe0105130920060101fe010504150a060201fe0111150219060101ff090510040301fe01090f0612110701028101fe01092f09060134c901021f02011a033e090031ae01c03e0101820501018001015a329104104005013801012d2fb002b0241d07185008023c0402014002023d040035af7c06030401fc0303060830060101fc03030618050201fc030a17040201e233cd7c0113050301fc0309030401ff03060810050201e233cd7c0f0b0a060201fc030c0c0920060101fc031113041906012eef028b018523183f060201ff110b050714053c0800348301012f850102432eac049003010180010130a303ad026104012eef02ea401056050102bb2eef02eb01802505016a021405040135a4020b1103021b03030901023b020031c2102901860401338901022d338702022d33850180030131f3080a0e6e050101807c03030301807e020401fc02012120050131fb18401f0f3a0600,490) else (0x3880c11030d13060135af0197020401ff180414040201ff0903150f0c06012d32ab335301ff0513095710250b0c012f8502b30180400f08060134b21001800303018830cf02db183f39060310482810180741070033ac0102338301022d338102022f32ff0202019d3291020231fb0180020131b7057b030133ac067a030101c03f020601df20030204087007013302d8272304023c0e020232fd400869040101c03f03020405030c0c091b070218070201c03f030e0403019d309101c0013e05055d01c0112e040502a426190904042f30ff01c044040501c03f05030501ff030204040402a42619070208060331ac01c03f030502b126190a040426019a26190703071008023001c00f09180f11010f090201fd3f0502110960070132f1401f5e04016426019a1f071909070401c03f0603081506022f309b642601a910072a070e5b0b0133cb01032f6f32af08040202a42619070a15060302a5251905020a100502590a012f9f02b13f092705020220280303019d3091180e01b20e110f11090333bd01042e338f0818040207029d071f19071a070330f301f9262002180f070207110e0217071f0a51090133ae181008500501221d030e100109084e0901019d30a901c02e1109060331ad01d00a0e040501c02619070307070306180a0201b40101f62ecf02df290711480901019d31d1180e200a07091801470b011f071909082a060240200b460401019d2fd502023801c003041f021e020711263a100132a7102831400500,554))) else (if page<33 then (if page<32 then (0x801020220020104a018020120010208010202100201602002021010080301100e02022d328402a70806425707031801030801030e0a06050403020602470400018060100e010504460800018001012d31f102bc0324293b240801100102080102042002010f0c041104012d595b31a501d7091051080331a701cf0809110a463208022001020801020410020110100202100c020218080202080404030101e01008040345060044019c100f03061c100f090a01018060100c030306070132d36710402910010e05090101e01008070302440700038a01800201028f33c90e6f4005015b34b60864023e060102023c030135ab027b030334a50477030335b2050c101d031d0713100a02020e0202040c30030102e930a303a310121e27070103d931d95047040235ab027b030335d80677030332ad18039a4b200502021e0202041c02021010020232f330660520050134b2101769040201b630a102db180f30391f080101fc03030618050201fc0309081005020389030b06060a060201ff031504051b060101ff0c0c0a1a0501318a01800838170501318a0180082f040334cc03190c040201ff110b050714410700,432) else (0x32c6681810300f06030804020233e9630c19030c06012f03d731b5313f050201e32c339b1f070a37133509021b02cc02018c04031b02d1018903031b03cc020c04031b03d1092004021b02d1019903032d31ab01f0010e09384f080333c80e0109382a2507031b03cc021c040332c51b03cd021b0503101002021001030808080301200103100206030120010310040202020204490400018934a8080801a1050132f61f01019104015b3587020233d2010233a701022f33a50180030134a906122a040232f91b2103021b10116f040135c1010301b530bd02c7030332f41002032f34b0084061050131c601b31b270960060132f91b3203021b10225e040134c601043393010432f41f020409160140040232ef07110e020837070233a1063c1e0402338e410751040131a50401d10b10123e070231dc01e107031e40060101b530bd02d8082722060231a701e00e0a37050302d1328119030534b111080f0f030e101209022f32fc090e22081007080a3f0b0101b434a20f190f121e09090902340c0140370228040101f80105020703021c050101b530bd02d631180a2718080101f807020412060103020c060132b601e0031c0405018a308d02d0072a10050a03063c0b0201e0100f030204480700018001011020470300,474)) else (if page<34 then (0x2b510020a02010978080132ad1802e50838050232ad1802e510307506012d30b54202a40f091f0f0a640a0101eb0509010b0c0201070c1d510c0130e002ec2940040201e7090c0309171c45080130023e018c0311030409020d3d0c0202b510020d0918100c44090102c110020a020141070201e0100c03033e060202c40808020607060402850808080403053c08020201de10020d050401e0100c0309050301e01c020601f00c0303063806022d339b0318090c070d080301f1030c15080403050c30400b0102c4040c020d0405330803090f09020a03041907180a0b023201ae0b070d031009160a02083b0d0132ad181b03cd040301e32d30b51b02fa401302300901181b03d103021803866603022d30b51b02cb1f09170a18180d2e0c0101f00c03091805011802ec019a1404012d33ba100183040233fa010433cd027e024c05000180010101f00c03030101f00e014b040001f92fae01d61a0f033e160214124a0c000180010101e333d7020332f5010431d90801870302019d31d9503f040234aa50221d040233cf06027e0905022d35b0020333fe010333cf010432f50187020335b101040393010434a9060180030401e3339836010820060108021e030108041c030130fc02d813483f050233d4130186030335bf010434e801045b34e60204348e010433cf0197020434da3037070110060101e301f6328029040301e301f6329019500f060108020e490400,531) else (if page<35 then (0x20080202020608030101d7181003020351070001f00f0302041806010180601f0302040850080003af010210100180030110047c0301100878030120404003010e0220030110010302081803011e02100301200103020808030110100202020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e01050478070131f801072d31cd01e0100e0a060301e0100e0109050301e0100f030501e01e020601f00e01050438060202ab0e0a080f05041820090202a6100e060407050428100a0202af10040b093503400801018633a320080711080722090201e0100e014602390701020c090a0f0247384e0900039a01021c01030c040180030120010310087803011040020208384003010c0420030110010304081803011010020234e8010333af01fc0f0c295b06031c0410030133cd019f030d04015b34e60407090501200103040808030131d501e0100f4101162008021010040301018060031c03060907022001031002024d0400181b02cc0201b10501181b02d101ae04012d30b502ec09200185060133fa010233d101022d33cf01804c0400,411) else (0x82002011e0101101002012eea0286443c501001021c0c0a0118010233cb0c573804031c040803010601011c01020404020102550200349e01022d33f502022d33f301800301070c0312040101e134e411030103940104038d071110040134ef01025b33e64903032e2d30fc03a304045b30fc02f132103e060701359c01022d34f10202348101032f33d4019d0302349e01042f33f1027e04022f31ff01e007090b044101310a0235c601035b34ed020333d710473f040331c202c419212d050303a6010403a30104039e0104039b01040397010403930104180402621805030c020a030333e70180060402540600018001015b339f0204770501028009480302318c0280090f3905020280010501f010093f09050202b1070810091e02100808083f0c0110021e030102021c030110080202040418030133a3046703021b02d10189030331d501e0100f411706031001030386660910100501028f2f02a42de31b02cd020261101809080f0e0104a0010220020e03012004020202020c0301046810010e160a510800,394))))))) else (if page<54 then (if page<45 then (if page<40 then (if page<38 then (if page<37 then (0x1fe0105040810060101fe010504050a095e080001800101181b02d1018d0402020e10030131a101fc0318295b060234cc0103041c0403012d03d92f8502cd02019b06032002025d040035af7c06030301fc03030e10050132ee080877110b025c08002d34ee02012f850102432eac03f0030130a302da40084e05012eef02ea20204605012eef03ad024104012eef02ea4003032eef038a20083e050131d940103604012eef1a02e120100f09012c09011801012eac03a3102716050135af7c0f0c0a5b06002d31a803f10301349d01022d349b02022d349901800301349501042f3493067a065a06000180010138185003015b01f732b8030302d030ff60030301862f01b331f2040430a403833037080501200206030101b533a56707015906002e32d6500828122e58080034f2010101800101039a5a020101892e3483100641060230fc02db1006063b42070102ea0c3d03025b30fc02f101103106025b349f0203180731030302f62d104104011c0101180741370a05011e020803010401011e0102060257030001e333cf01a20301349c01022d33f101800301028f33d27926040135e818361c04015a2d33cf6b04075607000180550200,443) else (0x1e01f03060b2d0602030319090305141c40090131e901e02803065b31e701e01f040702b00e1109040430070302b00e1103060b060402b00e1109010a2d013f09010201fd050705020529023e0a0131e901e01f0908012f070301e00f10090b2d060301e01f090b0429033d08015b31e746019a031c06090199030b11070204041609040196019a0e1104050b07050196019a0e1107020803080546019a1f090902131a05090201e01f0306083306030603040a0707020404181b023b0d0102b0030418070208070401e0031c0c053006030c10090b2d0739070102a80e1109040430093709011503020401070a260a360a0101e007180c040501e01f0903082d0f3108011f03020c121e0109082e0a011f0302043807030e28090133e7010433ce07121f040307020f19073a060238182203020711070c05071118080302b00f0907090f19101909025b33ca2304120c180704020b1111071217071209025b319702c80e1138060301a001901f090f19100f080302d131e017110f1f06045b33d617110f0a1507045b33d6100711200e0a0803011e0a073705045b01f731de0110212707045b31e701f00f09040407090f090d02080a0f0201b430bf02bf170a074107030b3d4801980e11070a161a0502110d031f05020307160a10050a0901270d0134c20103135a020234b1130617210f0b070234c80a0719071a070226090118039a4d021d050135ab0d12090803111c241c0a0130e31b6b01e003250830261a0a0134c2010333e76d020234f0066713040132eb0e32510402319902be1811380a17070201ff03020c040233de096e02106006000180010104041803012d01cb30c001bf041d100f090126025f0d0001e901fe01050c105e0700,637)) else (if page<39 then (0x34e801022d34bf02022d34bd018003012d34b640310a0e060135e601022d35bd02022d35bb020234e301023489010231d90192020234dd010333d4018d020234bd01042f34bb027e040233ce1f014033050235b1010303a6010303a20103039f0103039b01030397010303930c02025d34b10c740a0264070031c20198020102ea0180020102bd019d31d33e18103707013019182f0401060209100f31080926090132ba20020132ac018018281f050102021c030102e9019d329118370502280102020e0202040c1061040034c001023497010233e901025b33e70202338f010230fc02d318030234af010333d41302025b34dd1201800401200102339501020279010101e01f020603011107030204087009011802e702316c050102e7021c10086906010810170960050134a30711070302040819570a013801032117184904015832f6110e02171948080101e01f030204380602019a020b1109050401e01f0306040401e01f05030501ff0302040805031801e00711070a060401e01f050507050331e901e0012704043040600900,401) else (0x18833d502018004015b34ba79030134af020a0274050131c21f0169040135c1010335b1010433ce1002035d31f102be094005025c31d701f00e061c200739090102ff30cf091006200a070907290b0131bb1b02ca0927103021080135ba6020030101e3329f01f00f180a170701018934b1020333cf087e030234b10977030233d70a0272040234ce0f314f040231ff01d8081003050741011502700c000180010102040c030133d40240160402020e026f04000180010104020e0301040c046d040033d108018703010180010102bd32fd020335b20104019c31d908285f050135b20848030235b20104019d31d93003032e01e033ac03040328203f040131d908483609050132fa2b57030231d602d30828071040080801100404690400018001010c010133d901800903010801020e020803010e0102060267030001e333d4018d030134e601022d34bd02022d34bb020233e3010201e333e1018003012d32ab01ff101117500407660a000180010101e333de40440401081002010e01010801020c040803010c01020404020102650200339e420183640400,411))) else (if page<42 then (if page<41 then (0x33af01fc0d261140060133af01fc0d124421060135ab027e030232ad181b02ff4e05025b31cf01f807110e02203a09022d32f902b707310a0e2b027c0a0003840102020202022d35ab02010180050135aa06020876050135aa060218040235aa060a1066050135aa060238040235aa061a204605017c02027b04001b02da1010570501181b02ff52040101fc03020401fe01212040050103852d133f04011b02da2040177a060001807702000180010104020675040035db010135ad010134ff010134d6010101e301025b01022d34d4020133fc0101018001012f34bb027104012e35a2670301349e01032f33f1026104010801010401010273020001e134d5020101b633cf01860301358d01022d358b02023585060180030134b1094037720500018001012e01b42eef02bb170719490a150a0135ad027b10040131a802a50302050e640f080102020c710400358a010234e101025b01032f34df02022f34dd020234b30102018901035b34b1020201e30103018833d7020234a90802022d358b0203018934af020180700500,398) else (0x2f8501bb01c0031d0505018d0401cb040d0505019d30c101c0030c070a07056a01e13f090406019d2f8602cb260a0f070208100f0b030401dc010f0405019d30c10401d20a040c040b090301c8070a160a150604272a1c45019808020617041c03170d0502ca01090287010901ff010901e70a16030702d70a0f070a1006050a01b60a20030d050a080301b709013e08050302ca2117190404029f3807050418080509090212200601060b060302b61e122104042d34b9220f070713080609020b0c2f0703041d070301af122f0f0404030c091803130a130c05040101870d0033e6010133b8010131c2010103ab010103a7010103a30101039f0101039b010103970101028d31ba071110050333c707110e0220060233c7070819011f32070135aa01020c0918202a08012eef039d022604012eef02da400804023386270406070723070102cb26190908101a07011c110803052d34da120707090f07022eef02d91a2f0907080b080101c020100f09050101c020100f040201c02018030301c030020401e010080703050132f5111028040432fc0a2e0208072102018609000180010106083a0e280181060001807f020035ad01022d35ab0180030132c51b6b01e0031c090830227e0b0001800101181b02ff4d040201ff413b03021b02da20401205021b01bb01b6110f0a100f0a08027d0c0035af01022d35ad01807c0400,513)) else (if page<43 then (0x401dc040c010608070302b70718030531de0198110e04051302ab0a07070a06042d2f2d31ff01e01006050198070e0c040501895a319702bf17050631a701e0020702be0a0e020807060331a701e007090b050431a701e0020731ff01d010100803060401e01009020441060231a701e010030602be0a0e020b04033e080201990711100f0504018934a10e0109100b0411300a02010e0a0f08071928080201a701092e020f06037501af020f31050401c0032e0e04030f01a007420404019107113804040199072128040407050c0e021e060501910e0121160a0604019f013903052d32fb020732a101c0020601cf010732fb0108018801b60207019f0a3003050289010730a901087901c0020701b101070f0302042e050630a901b7280f0208072108022f8501b301c0172805030199070729111f06035b32af019f1f3a050402ac07180238050401b70a020501c00137030401cf0108019f1802201805045b32af01b707231707070301c038020512170906010606030703021a040803020c0e021e060633ca04180704021a1a080502d7021e021805021108026701d50209100e190910090302ce062307090e060201e11707050c05022eea1b516a018f10303008031b02b2040105021a0f1102250b032f851a02e10f111f0603018d01c003130a07021608032f851a02e1200405019f22020601af121f100f090101870800,515) else (if page<44 then (0x201d020402cb0c19052205035b319602d00702201f070331cf030e1008021e011e090301af121f17040301f72ff001f00f09010e18090f0a0302ac2237030402d90820030509100f1108100604572c02019e090b1005090e110b055b34b01702200f060502e1200709070503100f39030412200703040b1d100106050302d90804200c040307030819010e0f1f060432fb11060a16110e070401830201be140c030e090502080b0201a71a090633050a07012001d00f09010714051720090b0138010220200202180102300103101002020801023e010301c03f0504250503340201f00d09020115160a1f0b031e01030e0103080705040705030208090101bd031d0a18050301c02007170111060201af1819100404330c0a0e090f06032f8502d9220315080a060806200b050703050307080102da10030617210604019f1031030501c020020501af121f030501af181910040401102908070906041c140c0309040f07030c140c100309030505090102b30806015e05023e0102202002021e010201c0201e01160502300103101002020e0102380103180103080802020602020101a0040d100f050301b40d1003052f01b1040c010e060301b7010801a70a040c040b410101870900,459) else (0x4902b7022d0e130602029e41070e040f060201c0200f0f01090602060204111f050302d3061a1e0106030f080107070a1f121e06030185019f07183a050401c02018030401e10e0907040301d007021e021d02050d090101e010070701053907022d2f2d31ff01d70910070402be0117020f050301e010090604030401ec0405030338070201e01906053305020705030a0f020d191f090202aa0e3a080403029e18290e011e0602081c0c2004035b32f901b7390f050301b709310e040301c0013703042f8502d91118040531e807090f1905045b32f901c030040501b60a2e020807060301f10a0418040202ac03300f09050301b7093f0315050201f00807030213060238019f09100f050501c1010610090603052f8501bb01c304191006036001900f09073106056001900f091820030d0803190f20030402cb260a0f07050501e7040311040404060e03042d34c0020807090f19040559019d31d91007141307060a072003040a07090f0902019f1e2a030501c0200717040401a8202307070709010e0902028809100f19130603019f1034100403141104080703090703019f241d0305043401ac0c04040719100904018d01d603070907030c080201b60d040f0a10060434a60b0110072011070534a30e01100720060702ca0109019d31d40c0907070a160a0709050a0d0202b7071107113006033290010438010417010428080a01870400,522))))) else (if page<49 then (if page<47 then (if page<46 then (0x2d32af01c00f020f1f0702029e1e0a0e12050330c302c4111c041e06022f8502d901090738060302c910111e040333952011030302c9010602bd01061001b010210e05032d32fb01c03804042f8502d9011031050432a101df19030401c031020525021a0601070710080201c03807050c0d06026001980711103806030185019f071804360603019f24020407111335040330b8019f19170404018733c7071f020f060401c10e290303019708043d040402a507113004040a0e0208071106041c0c110c180503019f30020501b718020501c00f1217040301b0071831040402bd01061001b010030501b70107019801a618022f050401c0210e030402b30141030502c9010602bd01061001b038030502cd01061001c0020601a618022804051001db0d03050a0e111108050502fa010602ee010602e507070907050201b7182a030312061a1006050202b81f1108071f060307180a070f1a050212090130010220200202100102380103180802023e01031e01030602100301029e091e0108390602029e270108182106020711010f1a07060401b718290601051c070201b001c33c0e130f01870700,426) else (0x2a40b071e12050202aa110601210f30070101cf10190601052b070102b00f09030d08071929090102af050901211728070101b70a040c040b060300083199010701b530bd02d602080720070208070d0b04110603018801b629020f050331d8070109100f0f020f09024f01b0220e12050302b1070831040402b8081021090e060202d22f8502da10181808070201a80705020a020e2808031f0208070404329f01b709100803041908035b01b3019d31d10f102011080301c02b0d030301c0032d03042d32fb02062d32f901df0305019f29020501b0070109100f060534b11804020b050534b118020807050531f302b30b0a0e020b04110904030c0c092004060402d231df180208070f0208090301c107073b04040a0e0208071206047501a9172a07070707022d32f901b7390b042207013488010333d038020334aa0731030307020f19071921070120010230100202380103080802023e01030e0103060220030102ba0509011829060202ba0503071e2306022d32f901df030501af3002050a0e0208071907031f090101c0300807051d0601029d070305090107080120161a0c0102ba1509011127060201c00f110717011807010c10030503042c1608012d31f00c08029d010f070b06010707090f090d141201040d11030402a718070e040302be0117030502be0a0e0a040431a701e00e020807060301e00712060403110c070804301201870800,526)) else (if page<48 then (0x1ff0a0e0a07032d070231d501b3019f5904032f8501a201b00752050301e3028d432ec7080190019f302909032f850107028f432eac01b301c00505432eac2302b61a2018070332b101be022117050302c9102f090711060102c9102f030d050334ff0d1241040401c0380204180708042907030e08012e309902b13311070510080201c020180705050201c0201f030401e0180703020c060101d70910030501e007090f033506022fd81b2702a303050817201a0a03019101ac142803050f0702030c0918160a0310080301c3041910030c0602018d01b60a0f070a150703308d02d70a200405018d01b60a160406018d019f17110f0a10050a09020283111e0f0109060302d7021e2103050907010801d80808080a050336080a01019f1031030501c00106020b01091820060501c31d100f040301c1021d13040401c1022d030530f92d031d030d030c08030401dc040c040b06030401af2d040c050a0306090101c020100f04031907100502050305080201c001060f050418201f060401c030020501e0100f03042c0b05030c0504281007030505040c141c03090303020401880a001002a705090106090108480a0101eb0e0a06010707070201d709030d0b050301e0070c080442060110100202180103080802021e01030e0103060240030101e0100807053d060133e820020234b11a17030201895a33d70f19073a07010711030d080304113109010711070a08183001870800,537) else (0x300103100c020202bf0409131112050504090101c0201c030201c0300c030401400103200103100202018d040001e0100c030306380701030c090c0c200321080102c5010602c0010602bd010602b8010602b5010602b0300c030918060101e10311103c050301bb0c020501c007191c040302c510200c030d0311080101c01b24040d0501019f1c41030401c0201c030908060101c020100f0302018c070008043c0301380820030108041c03012010020238081003010838020220010308180202300103100808030102b30806011f2018070201c020100807050120040401890400328101d10f1003050741080101cf14100c04030198071a030501e010020502cb18070302040807033e0a0101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e30070130a101a301b7093f0502061b0f030401b71a0807031d060202a5071110280503319601e7040d040331c401c02e0a04032d32f901c00305018801b60a31040401c50106019f2912070721060101a7013711040301c038020403110d2807031e070101c030080705050201c0300f030401f0080703021c060101d908010605091301880800,439))) else (if page<51 then (if page<50 then (0x4d01df040d0f05040a0e0109160c0102ea32f91b3711050101c0201f03020c060101f0100908181f060201f1181817090709070101c0201f09040231965101e00707010a06090810060207090808110201c03f020501e01f030204080190070010043c03014001021001020220020101c01f110f051d060101fe01091b040220010302040c030120200202201e0202319601f0080718050230010310100202300103100e02030101c020100e01018f060001b001e0100f040401b001e01e030501b001f0020601e0100e01050438070102b510290e012106014e02b20e0a080f050418200a0102c3010602be010602bb010602b6010602af30020502b80a290e010918070101c02002050183019f0d1e1605051f03020408121e0704019f1e2a17010908070101920401a811071c041f020301070c0101c0031d030d0f0602141d0b080c050202f404030904030803018e0900101002020c044003012001031001030408020202063803014001021001020420020108180201201010030101c020100f040140010320010302b13c060510050304020e03010206080301043c0202201c04018d0400,424) else (0x33ab0104019d3290020430a31a02f0070920060101f0030c091b1d1f070140021e030140041c030101ff090310251b0601319802c92718040231c401c02e11040201e130be02e80f020f06027901e702080e05026f32a00203400103100103019d329702043281010402f7090803020206020202a430200303040418030131ef0103433196400302103002022f850104432eac038a030320200202201010030101d009100305029107090f19100f070140010320020e030102c03c03090705024001032004020201c708111c030c060101b90720030401c019071906050201e007110f0a10060332fb1106110f1109050a09011018020232fa0a0806020f2007032f8502f3270810050201fb04030d040240010301c0201908040202d9211707040202060202019f303003030404020202b81f021e1f050332fa1206020f0f11090502080b0101bb14111f090301910700369801013590010101e0100f03023c060101e0100f05040301e01f020501f00f030204380601303102010501022b010101c0300f03021c060101c0300f09040201f00f0302041801900700,412)) else (if page<52 then (0x2dd010402d9010402d4010402d1010402cd380403019505000402a90205070a020202420a0102a4180d030402bc0409030839060102ad130c030402b02503080435060102bc010602b9010602b4010602b1010602ad18040311300601030c190308040d28080102a10303152905040402c70904031904061e090102b8142904060915070102b937020502cb040218040c0414080102bd010602b8010602b4010602ad3804060e10060102a1030c190309042b080201bb14200d0309060102d90f121e040207052b29040302cd1721030301ab110722040402d9010502d5010501e9010501c5201807040202d70217071f050302d007021e021d0205080101c02018070302019407001b02cc020c04031b02d1092004021b02d1190303101040030120010310023e03012001031004020202023c03011b02cc022c04031b02d1290303200103100802020206020204043803016b46019a01021c090808035b30fc6b46019a031c09040416290c0132cd0103018731ca4003022020020230a1010401f72eac038a030330100202019d31e0020402c0010402b337092001910500,416) else (if page<53 then (0x30d60a0e021e0a0709070901400206030134a604184404024004020202d9010501e920180304050131d708100c1b1f060201b90720030401c019071906050202d7021e11040430d60117021e0a0709050201990b0001e0180703023c060101e018020401e5130711040202bf020407030e060201f80703020c30060133ac2802015b01f72f8502f52e10060102be37040606040c070202ae37041408050201c0201f0302040198070020010208010202400201103002012001030204040301201e0202380802021806020197040002ba010602b7010602b2010602af010602aa010602a71806011105020703040a0a0402040e300a0102a41b0601110f210701050901060901082908024201b607031e1a07070302aa35020502c3040216060111070201c0380601050c100701071101060a38090701029f08160801090828080202a7050901070801112008080b0102b7031807112d060201b70c020501c0031d1807050202cb2817032104030196080060010101fc03031e470501044002012801012401011e01011001013808020140010304020603013c01022001dc030a13060e3308020404020102c841040301950500,435) else (0x1c0402030101fc030908300502019f5d020301c0201c0201019b0600019a010001f80703021348060101895a33d7030333cf08020333d4031047040131d101f807050c050302b007070a0e050230f701f80f0b0c41060133f92002021808020233d001045b33ce1f030302b7010502ac0718030333ce0916030334bf01045b010533e6010402ab1107030333d710060140050101f807050c10050201ff030e030d3f060120023e030120043c030102a4180d0308340601338e18020231f302b00707181106022d33ee020320010301b5339301100402020e020202cb09070303040c020202ab28020402af010602a81d07080430060102ad180403112b0601202802014001020820020101f807051d2005020201023801f807111f11011e08012d319602c9010f2f0602019d2fa002c009100f0f11080210010232ef07090f072908070202c9100f190710060101c03f0302040f060102af28020602cc041904060e0b070131ef4002022f85038a2008040102bc1d38030202bd10080729050202cd1b1d030207031e031d18060202d90f12170402018b01c02602171110070202b4100f1907090701990800,428)))))) else (if page<63 then (if page<58 then (if page<56 then (if page<55 then (0x1e0050217012806013e0220030103901c02014001030208180301018b01c03f050408110701401002020808100301019d329002130d0501202002019f040001e01e01050438060101e01e01050c050201e01f050408300601232001de01051a06040216200b0101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440030101fc030c0c093f060133e8040739040101fc0303250402200103040838030101fc030c0c18050220010304100202080830030102b11c0308042c060140010204200201100102030c0918031d0310080102a4301d0309070601202004030160019c0328280d03070103ac02019d030001e01c03030e050201e01f020501fc0303060830060102a83c03030915060102a53c03030e100601432eac03ad02019c05006d01fe020301fc020160040101e10102041107093d08015b33ea04033b050133ec07112a040131cd0401fb04111f0826080101e01e01110f24060140010201fc030918210502040102022002010818020102de0e05110401202002023e01031e02040301202002022d01fc03090341030907090201fc030a52040301fc0309084b05033c0402019b0400,440) else (0x1fc03111037050102bc09040330050120010201f804032004011801011401010e010102b82b0c090401400102380102040802013c01020404020102bf010302b445020202cd010402c8010402bd380403040140010308020201a5040002ad030c1804030804030d08030425080102bc010602b8010602b5010602b1010602ad010602a8080403212006011302a4020308040e1112130a0102b8050307170a130d080102b81138030301c0012f01070705070101c0300807030201a4070035b752020120023e030102023c030120100202040c3003012f850104432eac02ea030320202001a104006b46019a01021c09081609025b31e746019a1f090803040f0a0202ab0830071a0501018b01c31c2003060602018b01c03f060318060102d2070a07071905020a0902018b01c1023c0404018b01c31c20090503018b01c33c03060503018b01c03f05040503018b01ff0603040302b1211e070208060201c11e2005050710070121171803024e01fd3f05130502018b01c31c2011070901a008001e02400301200103020838030102a20d130b35050120010302100202080830019f0400,421)) else (if page<57 then (0x2b1070831090502020e020132cd01036f31e002032f851a02c0400402019d31e0020402bb010402ac370203019d3290020402e307090804012e308d02c91f040302be1e020307240c03032e32cc1804020b06032d31fc02cd030502bd0106028910080704030f0c180419050201e130be02e8030401cf29020415031804110503080403210404150318090c0806022d32aa028011270a07070801010e09181908060240020603014004020201c001300703040601072d01f00f0504012d0e0301a90b005b5b32f5232c050101f008020401f5030721040201f80703021c20060101c030050a09050101c0300f03020401a8070002400201380810030140010210010202080201380103080802020806020202e30e0302040101b709300e040201c03008060101a7060002ba010602b6010602b3010602af010602a708060121050202a7040406041e06020a05050401180207200901070302020406041e0e120a0102b1170118090f11070102a3030e1028050302c91f19030302b30a022e0807060201b70930030401b70a2f0b040301a6070034fb0101500101080102044001a50300,420) else (0x1f72eac039d03022f851a0383030233b20103019d3297020302f7010302f2010302ef010302ea010302e7010302e30c0201ac040002b0070302024906012d34ba02025b34aa100302018934af020334aa010402b7010402a4070903025b01042d34b0020308010334b1010840040110010308023e030110010308043c030102bf0809073005012d32ab01f8010621060202b001050191071011040201ff03020c040301ff060b10040201fd07130e040231d101f82603030f04029d071f050331d101f807110e022f070131d101f80721012e06012d34b8020331e8010310010302ba010402ab09020308200202021e0202041c020201ff03021318050231c401b7111704025a30a402cb070817110702318e01f90e0208050301f91001070720060102a80c0c030302bc080403211b06010830020218200202211718030130be02c0280f11050133b301024001020810020102b007070a0707022008020804030d0b04110f080102b007071a21050202c9031c0303080403180412060202b1060502310a0e01a90800,394))) else (if page<60 then (if page<59 then (0x1e331d701f00f091801021d090101f00f0a18061906012801c80f090304090f03160a01030c0903090c0c14080101090503060a0e120e0901030c0903090c140c080101a90e01090714060301c107070121050413029d0e01091806042d01f00f09011703070302a40f09190213060232862d01f00e01091b040f0a0a0102b31020090801b006000e0240030110010302083803011001030220020208182003013001023e021003010c010140010302080803013e01020e0201af030001f00e010938050101f00e0121040201f00f020401fe01091820050133ab0103019d3290040f04012101fd02090315200e080101c03e0105040801ae07006f32d202010c0440030101fc0303150402100103040838030101f00f030618230601100103042002020818200301400102300102041002010e01013c010201ff0418052b05020c04020132b301f0010d010918070401f00f0c15071906020703050c1518080308010201ad020001fc03090731050101f00c0321040201f00f020401fc03091820050102a1030a0334100601019d3290020402e002080b04011a02b1112e050408040801339001026f32a30201ac0400,433) else (0x80103022002021010020201f80705130a050201ff050c100120060102130a061d0501329601b10721040302b007120f0f12060102a60e0901210f060101fb04030e270a0601083802023e0208030101fe0105011b05030501050c07032007080132a701fd02060635010408014001020802020101f80711040c20060202b707111808090101b7080003b1010101f503070e33050101f806011130050101ff081029040101f80711102001b606004201014001012501f8070315072707010a010102f7010302f2010302ee010302eb010302e3040301b3040010023e030102023c03011008380301041c20030140020e030102020c03010201fd020403053302010a0a0101c03e0105040501b1070001f00f03020438060101f10608050537060101f00f03021c050230ce01f1020c040402aa010732b301f1020b0109060301f00f0306040301f00f020501f10e05030401ff03020418050201f906050517050201f00f0309150502070305050410060306080a0f080502020b01090e04020420090101f00f0504191f060101f00f03061b050201f0030c030532b301f0010d01090714080202b0010732b301f00e010919060301ff05040118050301f007080c16021d01b00800,456)) else (if page<61 then (0x3c0101020e300301021e02021010200301380802010401b9020001e3319702b00a020306022501f8070302020139080101f80703020c050201f807060b30050101f107050c040401a907020601ac04070a070722070101f80703021c050233b2010532ab010531cf01f80d1b040202a5070204319902b10608040332a601fd0c031905022d2f2d31cf01f807060431d101f8010611050301f80705030401ff03020c040301e10106070a050331d101f8070a0710060201f80711030d050202a50713020c050201e80810090402042501f8030601e1010601c9010601c1010601a90702055b31cf01f8010611060402b0010731fe02a507070a0e060330bf010802b007110305019907070a07070220080101f807050c11050202b0071110011f060101f807031e031d0601319702b026030502b0071f0202021c070101f807062a040201f107070c05050301f807140418050202b70302021805030f04029d07110e11070202b00705021a0f060201e331cf01f807180a0e070202a5071f04020b11070134a3030309190b110401b8090006024003012501f9060502013a0701080103021030030102a4021303022501f8030411042d070132ab01f8071110050201f906051309050202b0010631d101f807110e022101b70800,474) else (if page<62 then (0x20602020404380301020e0202040c02020808300301021e0202041c020208180202101020030101ff040d030301fc030908101b060101fb04031e040201fb04111004025b31cf01f906110e021701c1090001ff0302040830060101ff03020418050201ff03020c102001c0070002043c030102f00102020802020404380301040c0202080830030102200202041c02021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe01090810200601010501030e0a061a01be090004023e0301380101021e2003013c04020140020201bd040001fc0303060830060101fc0303090c050201fc03030e0729060101fc03030618050201fc0309030401ff03060810050201fc030c0c040301fc03140409050201ff040d0b0520060101fc030319040301ff0301180c19060101fc03180414050201fc0318090f1101bc0700338301012f85010201f70103432eac0390030101fc0102110729060201fc01022107190101bb08002d2ff40391030101f903031e23050101fc0201212005012d01f00f020205011703130a015101f90802160a06080f090101f9060a1719050201ce02110e02170707014f02b5070810021e0201ba0900,452) else (0x1ff030510180501101002021808020233d001045b33ce1f030302b7010502ac010502a40718030330fc02ea070110050120010308020e030120040c03011b02cc020c200502081802021b02d119030310100202100808030120010310020603012001031004020202020401c9040001f0080703021c060101e005130711050101e0180703020c060101e0100f03020401c8070001f806013004011001020801020220020120010208010202100201100e0202080602030101e01002043201c607210208060101c7090002fe0703040a0709010701090b0101b001e0100e010504070101d709030d0b040301c608001001020801020420020108010204100201181b02d1290c0501100802021c0408030101e00711030201e010080704012002060301100c0202180103080103040404030101e0100c030201db1d020301e018020301f0080403040120010308020201c5040001e0010f01070705070101e0100807030201c4070002023c01c10400,367))))) else (if page<67 then (if page<65 then (if page<64 then (0x10021e03011004020202021c03010206020204041803011b02d1091010050103a0010220020e03012004020202020c01d1040001f00f0302041806016b01e01f0302040801d008000e0220030110010302081803011e021003012001030208080301021e020210100202020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c04200301100103040818030101ff030910140501101002021c0410030101fc030309150f06012001030408020202a103180d03080601041c020210100202100103040c04030101f0030c09040401f00f05040118060220010310020201cd0400181b02cc02310501181b02d12e040101f00c03041d050101e01c0303060801cc0700101004030101f00c03030101f00e0101cb040001895a33de03022d34a8020301e333ce10030234aa010402b7010402b0070903025b34b00203015a33d6030331e0010308010302be010820040110010308021e030110010308041c01c90400,362) else (0x404180301020e0202040c020208081001e1040031c219020101ff030204081001e0070002041c03010208020204041803010390100201021e0201df040001fe0105040810060131cb01ff0501080d0601de080004021e030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090001db010030f201fd07030e070701da080008021e0301081010030133d001045b33ce18030302a40711070101d9060001f807030e10050101e1030301110c0401d8080006022003011c0101080103021010030101f8071101060a06011801021e020803011e010218080202060201d703002d33f3020101f806010e13050101f806011110050102b7041b0401d60500080102042002011e01011c040803011c0102040402010201d5020002a20d11020b050102b11805060401349c01022d33f1020234c6010333ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d4050003901e01d10300,373)) else (if page<66 then (0x8020201f5040035b501013589010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f3020001b633cf0601f2040002020c03010206020204040801f1040002040c030104040801ef040004020e0301040c04030110020201ed040008020e030108040c03015b34aa02032d34a8020301e333ce02030808020234aa010402b707010801e9050006021003010c01010801020e020803010e010208080202060201e70300080102041002010e01010c040803010c010208080202040402010201e5020002a608020234a40d01020b050134e601022d34bd02025b01032d34bb020201e333e102023389010233cf12020234b10103018934af020302be010302ba010302b7010302b3010302ab0c0201e4040002021c030102061801e10400,307) else (0x1e1010101de02a7020001f4010101ef010101e302a1020035b8010101ed010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101fc010101f7028d020002020401f9040035b00101358701012d358502012f3583020134ab0101018934a902015b5b33cf030103ac31d901f80300020404030102060201f704000402060301040401f50300,296))) else (if page<69 then (if page<68 then (0x1a302e1020001a602df020001bb010101b3010101ac02dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb02d102003588010101c9010101c6010101c2010101bd010101b602cf0200358a010101cb010101c4010101bf010101bc02cd020001cd010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001ca010101c6010101c1010101be02c7020001d002c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001c602bf020035a0010101ce02b7020001d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ea010101e602a70200,290) else (0x182039b02000198010101940101018f0101018c01010187010101830399020001a00101019c01010198010101930101018f0101018b0391020001a201010195010101910101018e038f020001a40101019c0101019701010194038d020001a8010101a4010101930389020001930101018f010101870381020034d801010199010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c02fd02000195010101910101018a02fb020001910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001ab010101a40101019c0101019702ed020001af010101a8010101a402e9020034f6010101b7010101b4010101af010101ab010101a702e10200,286)) else (if page<70 then (0x6701016401016001015c01015701015303c902006901015603c702006b01016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016b03b102000188010101830101018001017c01017701017303a90200018a01017e01017603a7020001900101018c0101018301017b03a1020001920101018e01010189010101850101018101017e039f020001940101018b010101870101018401017f039d02000196010101920101018d0101018901010186039b0200,240) else (if page<71 then (0x3701013301012f01012c01012701012303f902003901013501012e01012603f702003f01013b01013801013301012f01012b03f102004101013d01013501012e03ef02004301013701013401012f03ed02004701014301014001013c01013303e902004f01014c01014701014301013f01013b03e102005101014501014101013e03df02005301014b01014701014401013f03dd02005701015401014c01014703d902005f01015c01015801015303d102006101015e01015501014e03cf02006301015c01015701015401014f03cd02006501015901015203cb0200,220) else (0x2b37ab02002b36ff02002d36fb02002d36d102002d01012b36cf02005b01012d36cd0200018701012b36a30200018701012b36a102002b35f70200018d35f202005901012b35c902002d01b602015901012b35c702002b359d02002b359b0200029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f702002d32c902001804e7020002a701022d712f8504cb040004ca01002f01012701012301011b048102003101012d01012901012501011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012203fb0200,272)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank79207 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank79207).symm
def seedValue (i : Nat) : Nat := bankIn (if i<4608 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<4608, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank79207) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨4608,0x358fa6e08083e41c00a803000c0052019,59,0x344c30e8ae415ca2b808bd01c217ac2ae85f70921199c2b2066409310f141ecc3d90bc808e4119c17780120fd82090246106f20a426c02ff89ee1288281c11f8241022201d04c88a4c0916039c13c0466027400104ca894923d826688fb10aa219243548ff91f71332475081582b7⟩,
⟨4609,0xd7a6b1f3a00fe07c83c41d00e006482c01220870300154052019,42,0x5720bd61b6836181778d1c002410343f3020f020446642b6917a1504306059a0cce16662b205e3899101ce09e0233013a23f828544a489950c52070800210aa23fe47dc4cc848b205635ec8ea02b7⟩,
⟨4609,0x358fa6e08083e41c00a80438180052019,37,0x87002e20fc2ff8824240241bc0d489211288281c3c507b30f641b0824606cc08e42e684c8848b04f004e80020995129247b04cd10c923fe47dc4cc86d22400475081582b7⟩,
⟨4608,0x1ac7d3704041f20e00540180052019,12,0x13dc1ecc36386b914cc480490011f6133225244ca91d4⟩,
⟨2111,0xd63e9b81f80f907803841800a801880a4032005,38,0x1748017107e18144120344071e3d3035603c411fe4324855090423d829048ff88ec121e248c8f88a061406281c36106cc0da4122c07391ee04f0119809d048c23a8123481582b7⟩,
⟨4609,0x358fa6ece804041f20a80380180052019,68,0xe1a3468572871717a845e8086866a22d8459c89c0c170c6e2b204ae0ccd195601383c508ec05d211a4697022b12623d304c8848b148242a84f205a2046e2f204e6846721aa2930412060123d847c4503848c05de00483f609b90482094c8648a03107e40fc7bc046604f0039c09d000423fe281881e120023dc40ac8ea02b7⟩,
⟨4609,0x1ac7d3704041f20a80380180052019,36,0x3aa42fc33103c30ec019c433707b22402270c4dc82370482094c8648a49148247fc5030a030010039c8f7027808cc04e8820083f207e40f07bc1200000812348ea02b7⟩,
⟨4290,0x3757ac707f03f018006603201040700300138090028006,10,0x86109af03aa0f4c33107600ce219b85208a49⟩,
⟨4610,0x1bd7d1f06401a00a0048822010e07d03880c005c024,6,0x5ea02ef15c20b3032b0637⟩,
⟨4611,0x68f836c0f605f029812c036,2,0x3818717⟩,
⟨4290,0x6f5f58fa6e07f03f01e00e106002a010007103000c0052019,64,0x21a480c6d8062915ca2b806970bd40c2231283b906410b2a08e8335064224042f9c8b6116722702adc5640ccd19563d348f107b20f141ecc8610824136847b05248a410b44181c30709e423de119c088023704820444089912421aa43244c880080916039c8f7027808cc04e8002048c23a835ec81582b7⟩,
⟨4612,0x6eab58fa6e09484041f20e106c02a00e204001800a4032014,52,0xe322210146844b0d0613884550fea1b883fb86c98d1c238045e860b8bc7159018847e688240c520f0469707b20f14122c8f3848c23d847c48fb90a8218e443c46a86960c3640f08f711fb23de40fc820046721a243147bc04661498475015b8d7b⟩,
⟨2111,0xd63e9b82020f90540180052019,50,0x76880603a223fc41c044907861c64285066c0ec0481086890f92150427834b10c5218e4310861861b022647ec48791ef23ee290052411ff2184480441f9040207e40f07bc1200027411984c880081498122c073800423ea47b88ea048d⟩,
⟨4608,0xd63e9b82020f9070830015003601800a0032005,54,0x2cd82f7060807400e8866213a6083c2d289b900d804ec0ba83cd0ec01b5484f111f23f623b04878a401490434886890d0219e28188f791f70a1c114427c84690010293024580e723ea47b8498875108de3d3023007b323c4174c2e9103c207e410024691d4⟩,
⟨4609,0x1ac7d3769b73a00f907803841800a802080c4032005,19,0x428855034423fe34b85030a07071e1b30369048b23dc47687a609310ea2118081591d4⟩,
⟨4612,0xda76bd3591ac7d4de5d825011808803e41d00e106482a00fa07403881800820380180080032011,10,0x1e2821c008609d41de899101ce00108ea02b7⟩,
⟨260,0xd63e9b82020f906002a00c0019,58,0x25e84d407800f1422b0ccd06880ce890208ff0ec0426828511fb11d8248c69711f1148043482ed0a0623de47dc900050e08a213e40820469240240fc81e046008e41ecc23789911498477824580e7000847d48f705bf23ce17507a6093123c4174c8ec91da0ba420fc8ea102b⟩,
⟨260,0x6b1f4dc10107c82a00c0019,5,0x9641ef004102df883f⟩,
⟨960,0x69b040a11803f81f40e205602880c005201900b804401a005,18,0x17a86690b1a0ff031901d003a2020c16d808000101d448f0911f213c445024691d4⟩,
⟨960,0x34d820910284601f20f206483180fe07d03881800aa05101800a4040019,27,0x2f6060c0ca8198a0ce019d03c005de00343f3020f0440264424580e7091809e0233013a000847648ed11e111ea23548ea02b7⟩,
⟨960,0xdd56a681fc0fc07c83c01c007103000c0052019,45,0xa84156e331419c056c069c0f005e38fcd104c23548540a401490057c34b10c72188430c864900b0c36044c4800994142806a84cb094a124047dc4c880040916299c246093123b247688f091e723ea26708ea102b⟩,
⟨965,0x6b182e00f907903a01b00c906302000fe07d03880c0042019,22,0x60c0b1d1996220834208b511582c7866283380ad80d382b6848b14ce12308ec91da23c2479c8f591d4⟩,
⟨544,0xd6303f81f80f907803801500800388180060019,57,0x1d00b1a0434319004e041e08801e28bc72016445485108f5120026ac4d701aa132c252849008260c24181c4f20237048204400889124222643248550a49148247fc1e009910010122c0738a6709184768498875123c209e0233013a0ba8479c8f58004091a40ac8ea02b7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨800,0x1a6c13303e81f20f207203601920c103f81f4038010,14,0x55d0ccf1484331419003380674299c7a611d923b447848ea102b⟩,
⟨960,0x4fe21d07c83d81ce0d806b832416e087,5,0x1036177e34705e40b4b⟩,
⟨544,0x6b182020f90540180060019,82,0x81b0d201c1e45988b287011dce3bec8dd03c010fc02101900b4b0e301c64519810d05c224d4319075511ec01381748012179027083f609c9104c18a42d109cd0b3a18144f2100b046e09040888900223c432485509ee035425284900a49148247fc4a38a07037c08804c88a4c0916039c53389310ea2478479d8f7f1efc3dec13c046602741750002099c1ef012308f391eb091a475081582b7⟩,
⟨800,0xce803c81d00d8066832418c0b00500244110087,5,0xa821562332c8ea102b⟩,
⟨583,0xdd5ed3b58c0fe07e03e41e40e006b832414009104001800aa03801880a4028008,50,0x55f8bd8139245e88b991331372344c12384f209ee196432e84bd0c6402281778b4b009c004877603d603202914441032011583fa858f0338178e3f344c88a670ea204e800211d923b447848f3899c0da40dd48f591ff1482292431491d4⟩,
⟨260,0x34dc10107c82a00c0019,41,0x60502c42098123900b120027b80d5094a124047fc6540947140e06f836806cd044026707a3846604f03dec7bf0f7f1ef024c47a605d4091847848f391eb0208039c24580041498475081582b7⟩,
⟨354,0x6eaf69da6c08083e41ae0c806081a00c005501800a4030008,65,0x8701f1022e07fc89c91a382f244dc913913d03fa845685900866461c8bb875910fc18c826304c4127a1cd838c80830102021417788820280094c12808ff002e024c88f10c9148247fc5260751027435548070b470c52351c7bf0c8a06742c044c891d9104c47ac4b18a672042355822011da23c203ac00211d4⟩,
⟨544,0x1bd7cdd0240100071034014009204401800a4010005,8,0xff23fa8456869104c2012c88990e1⟩,
⟨354,0x6d3b4d99ba08083e41ae0c806081a00c005501800a4030008,36,0x4c2167086e89b9221e05c434a0a40149008800a00696074806f80b10a4c1efe3df87bd8c8b19140ce8580899123b2063841311eb12c6299c8108d56088047688f08004⟩,
⟨354,0x34d99ba08083e41ae0c806082a00c0018,38,0x11003a423fe28244ca0162031c180047a11f2104c019c49011eb23d81b4019d0c8a1734258c7bd8d5617362c044c880041498299c2ea093123b211008ed11e1201c408481591d4⟩,
⟨583,0x1a6c06402000e204101800a4022005,14,0x41380ca029643148ff90d121aa0d701b3075123c217d450891d4⟩,
⟨800,0x1baada76c87537a6c09403f01f20e106b830015009904001c40c0010,37,0x2cd0d3618c819f859100c6056c2c282421e9804e80020b470d5a1d442fa87b623ea28448b48af922722a4c563033a23b247684c8833e23c2299c8f891f723d6183c2ea11d4⟩,
⟨885,0x37adbaad90e9b02020f906b83201800a804c81c40c0048,35,0x19b086883ce218a431019000eb11fe1d804708a48148047ac820103f104e1ee03dc8991126204e848a85f523ea284412386ad0ea247843db05d4149800108fb91d4⟩,
⟨960,0xda76c874d820910285c02800c004001c40ac04901800a4020005,29,0x9b90d0c20b010202dc0c64126018284e6097a0b80006818e01d6236451389310ea2478409d05fc04f414402fa87b6211c12348ea02b7⟩,
⟨885,0x1bd6dd56c874d810107c835c1900c005402640e2060,43,0x130424a05730f9029205200a1a143023f8820103f142826508fd83c0221e446487d8510218a4310861814b028c17f01ba89310274245481085f523ea284412386ad0ea247843db05d41498001024691d4⟩,
⟨800,0xdd56c874d810107c835c1900c005402640e2060,20,0x64040fc41387b80f720560864837523ee264450882470d5a1d448f087b60ba8293000211d4⟩,
⟨885,0x1babd1f07e832010107c83841800a0048822010e07102080e0060024,14,0x9010cd70cc41c643388a491b2629043369040207e47fc8ea0d7b⟩,
⟨960,0x6f5f4d80c004001f40e2038018009c04800c,10,0x2ca86320ce00b303b0075123c21ed886a91d4⟩,
⟨965,0x34d81be0db05001fc0f6060025810007f01800bc052027,12,0xeca480c338058c0cc43d1c7a611e10bea1ed82d111d4⟩,
⟨472,0x6c874d810107c835c1900c005402640e2060,67,0x31683bc04e20ce013987d00aea0ca418c80ec03c51492423052083c00b44018c2c282420c2226644a4837523d620980ac10d5219247fc1901162227245a48a60a911526471057c8ac6191c0ce819f0247142226440040a4c027400108ec91da1e8e3d306aa9021168e299c31486ad0ea247842fa87b60ba840ac6bd91d4⟩,
⟨800,0x4a02020fd07c83d81740a004c822010e0700300104060029,12,0x2921ee44f20a07151840fc8371080132200106bd902b⟩,
⟨800,0x6eaf4d810107c835c1800990380180060029,47,0x2fb07b787191b8819b862d0c5915c0138824c07780ce01d8052083202274453054991d315f22b18647033a06cc15b428810d5219247fc4c88a4c23b247687a38f4c23c240388108b4714ce18a42fa87b623a840ac2468d7b⟩,
⟨472,0x3643a6c08083e41ae0c806002a0132060,43,0xf0c33608ff0ec0292052010d12188432412a817f04f403ac41308f423d624804cc894a132841bc837103c140c47dc19001d823ea24c409d0004201c4084356875123c217d43db05d4091a0adc81591d4⟩,
⟨965,0x1bd6dd485001fc0fc07803000aa04902080c0052005,13,0x3c3218819b047f8760028c292052011ff027417d4075848d⟩,
⟨354,0x1a6ccdd04041f20d706402a00c0018,30,0x190014602b043241e2814c104c410081f903c120447ac471099c144c47b80ec05f50d5a1ed80b10915000817504988751088047688f091d4⟩,
⟨472,0x36419d00fd064025010107e03e41ac0c8060022010e06002080c0052010,19,0x1c643368333028c24506c98826120a410081e11eb124a26708f70004126217d48ea0d7b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨800,0x3757a6c08083f01f20e106c03581900c004c80e0060021,47,0x3e907ce12031b822a3870c0add15c019582710b460666198824c07780e301c643388a490cda3d1c8bc914a22c444e489b113c17f62b185338d550ada364c82011c4191c0ce81b307b623b247687a611e123a812346bd902b⟩,
⟨800,0x1bd7d3604041f80f907083581900c004c8180060029,42,0x19f869b02b647ac3078826104e051850311f7064040f0002101823ac444c0ec113622782fec6aa856d238832387a60991158c0ce88ec91da06cc144086a8a4c0bea43243db0a6723c247508158d7b⟩,
⟨1110,0x1baad90e9b02500e00640300150060,11,0x20980bf91eb132826644cb11f700081d448f091d4⟩,
⟨1395,0x3757af4d63e8f844219008083f01f20e006c03581900ba050027c138099048821c08203f,22,0x8410a8c14923e1c3310d570cac366853d0af1122824108050ac622ee466080a8c8e225635ec81591d4⟩,
⟨472,0x6f5f4d810107e03e41ac0c806002a0132060,63,0x24505ef08d7110417e82fd803e0292005c13d082623d615cc1ea0ae005c003a026c84e2097a1260338076014821158490832003b024c409d00041e8e43248e20c8e1e9844e889b113c17f62b1819d036623b2476853389911aaa15b428810d514981ab43a891e10bea1ed82ea11d4056e12348158d7b⟩,
⟨472,0x37afa6c08083e41ac0c806002a0132060,38,0x1f7058c07f6194836c04bd0ce01328390071814922bf022b099c211840fc83701d806740d9828810d5219a43244c88a4c14ce47648ed0d550d5a1d448f085f50f6c175024691d4⟩,
⟨800,0xdeb69b02020fd07c83581900990300104060029,49,0xa7622762b1846a8b38067415b4158910f1228340c2fe0247149014408618255120a402c50311f50296051813d0920129426703dc908c207e41b84c880041498299c7a609310ea247648ed11e11aaa17d48fb91ff205635ec15b91d4⟩,
⟨1395,0x6f5b4d80fc07003581900c00540264100060,48,0x31a22080068af105c003a027104bd067412601b3056d0ce0141013d10d10ec0245041310c52188290048291eb08ac47d44900999133826445338931027400108ec91da0d5a1d448f085f50f6c17508fb91ff091a475015b902b⟩,
⟨1421,0xdeb6c874d812907f03f01e00c004000e0060005,21,0x12a0c6412f433104980ce01d805240a40140c47d43a891e123fe431028810d1218a1ed88ea048d⟩,
⟨1425,0xdd56c833a02240c803c01c20d6064026410e03801800a4020005,32,0x4761fd00c688d51158220853b0afb066e09e848a0602104c241450a11eb124a41e851311ee1e9824c409d0d48158c0ce88ec91da205635ec8ea02b7⟩,
⟨347,0x37ada6c07f03f01f20f006b03201800a804c82000c0010,56,0x135805dc2b8110f221c166438c869b06660cfc0ad858523d6183c5138826104e1d800a30a400b1a28188fa8591226c44ec89e0d9317f647105630c8e067426445338f4c027400108ec91da1aaa40608eb06ad0ea217d43db05d423ee47fc6a4057323c247506bd902b⟩,
⟨347,0x1a6c08083e41ac0c806002a0132060,18,0x4fa0247077a056c820103c0ae60c808ff81d80d5a1ed80020a4c0ba81d448f091d4⟩,
⟨375,0x1bd6da769b01fc0fc04802000e4071034015c09204001800a4010005,33,0x4db09301da80ca10dd219c447c2c809d30fee08c8887910d13721a4834a0171149029003a88c8b0540093434b03a4067447648ed11e1191412348ea02b7⟩,
⟨337,0xdd569b337410107f03f01e00e006b030412006002480c0052008,29,0x1510b3e063c3488220222605dc1268696120a26501d20600124025284cb01be23ee001052609310fb8322819d11d923b4478481591d4⟩,
⟨375,0xdebe6e812008003f81c40920300148044010005,6,0x456804b0cfa0e902fe1113⟩,
⟨205,0xd3666e82020f906402a00c0018,73,0x7a11dc836ec37e84e203f6023413087f4074422b443f11620126337889c87190b440f8848a0d031a1e0a7012680c1120a402c5a3060012400334503817721c2432484e8a4923fe054441311eb12c801c8368033a19143dec7bf0f7f1a8e355858087dc02b647b080c01621322293053391d6126204e82ea000423b2355422011da23c2475015b902b⟩,
⟨337,0x11808742500fa07c83dc1e40f00700324174099048021c0d006001d00c0052011,20,0x1134218c6448fea178c357060c8f050e320de4128117f231e09d855f0acb200c18a481582b7⟩,
⟨347,0x1a6c13f03e81e80d5068832414009903f81f40c0036,9,0xbf311342d184a688630e301c645658a67⟩,
⟨354,0x1bd7da76c874d803701800a4022005,12,0x17e18c84dc828a018017d03a891e10274432415b91d4⟩,
⟨375,0x6eaf4d810107c83241820990380180060029,46,0x5e30c191fd43c140ad871802c440183148f0f13dc2b104a50abe1f94281c4a380041aaa35586a38f7b19140ce858091d923b445fc89c8a9813222b2c6c991c4169c3d308f08a6723fe29047bf0a491efe40ac6bd91d4⟩,
⟨472,0x1babd6369004fe1c807f03f01f40c9054022010e0800388180060011,15,0x2acc44109e40d080ed845a91d71fd422b44c88a411492444c8ff91d4⟩,
⟨347,0x37afa6c13f08c03320fa07c83a01920a004c81fc0fa07103000c0052011,28,0x10608003190289051417d00ad88d5200c2af8314907315182b104c88f4c0ea2478409d00041596299c13b10c9056e40ac6bd91d4⟩,
⟨347,0x1babd3604041f20c906082a0132060,41,0x2741f9227900ad81d802ee43245248a4123fe29308f28d470da025906ab117f227809d819d0b0123b247682ea0d9323882d387a60f7f1efc458889c8a98132247845658a6723a835ec81582b7⟩,
⟨337,0xd3604041f20c906082a0132060,40,0x2a21a5854608d51588183c55f0fca132826580df11f702b6364c89c91c40da00ce86450a98169c3dec7bf0f7f1a8e35585808991000817507a6075123b247688f08acb14ce35ec81591d4⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨347,0x3753a6c07e03c81e20c904c82000e406002080c0052011,31,0x33906808b84098c1c6046a835306ee02d43b0109a218a290086910d121a0433c86a835c06cc26440020a6723b41d448f0885b0bea284481591d4⟩,
⟨347,0x3645a6c08083e41920990300104060029,24,0x16662a2819d033e02b647d44a50996133841b881e07c9132229307a611d923b447846aa8acb14ce40ac6bd91d4⟩,
⟨375,0x1b23d3603c01800a804001f40e4024,22,0x2c283c00c22281c86482e0097a126033807600d5a147c86a91ff23ee17d42ea075123c21ed88ea048d⟩,
⟨472,0x1a3e10e86401e20c905d0280122088,4,0x17ca33206bd902b⟩,
⟨375,0xd91e9b02020fa07c83601920c005402640e4024,48,0x1df62bf05428fca1036168884610800b0a2904308817710b643248df8375140e076089c913622782fec8e20a8a1aaa2b2c19d036623b247682b6851f21aa47fc52611f70bea175035687510f6c3d1c7a611e114ce47508158d7b⟩,
⟨375,0x6c8f4d810107d03e41b00c906002a0132024,44,0x15f83bb03149082199e2a305620b4d1f94287c0bb8375140e076089c913622782fec8e20a8a1aaa2b2c19d036623b247682b6851f21aa47fc52611f70bea175035687510f6c3d1c7a611e114ce47506bd902b⟩,
⟨205,0x69b337410107c82a00c0018,53,0x7200a8c1c6057e0a490c5242085150a8c15883f2883a017706ea281c0ec1136227844e48e2033a17f62a281b3056d0a3e43548ff91f702b617d435687b602a22b2c0668d551e8e11008ec813a0ea23d308ed05d414ce47844c88004149835ec81591d4⟩,
⟨337,0x3647a9bce804041f20f207803241320910438180060029,29,0x68a0c2242084550949133423545460b3215882c105a68fca149847ac8fb8a0717f60cf81de8d55183e45fc6470f4c132235ec81591d4⟩,
⟨347,0xdd5eb2353626608083e81f20e106701c40c0030,4,0xd0a218c4550fea⟩,
⟨337,0x3647a6dce804041f20f006482a01320910438180060029,40,0x169e35f06a58c3f18942cc4534815b0c3c29d86668d7720f041d0809015123d6479c50391ff23ee45dc8bf8c8e1e9844ec89f9139226c457c89e0bfb067c0ef44c88d55183e40ac6bd91d4⟩,
⟨347,0x3647a6ece804041f20f307803241800a804c824410e060,41,0xc4a1b1029a43840b4602b616c438c8a760cda33346bb907820e847ac8f391f71e9844ec8b11139226c44f05fd833e077a26446aa8c1f0f6647882e981510d98281c066810423bc35ec81591d4⟩,
⟨337,0x1b23d3767402020f907803241800a804c824410e060,68,0xb62378c2650df6097a26f827709c213d0198834b85aa0b4a22d48fe016a14921a2850a8880210428a845509491334332c46a8a8c16642b105820b4d1f94056c3d991e20ba6054489c917f17f6478c647033e23aa1d447a60991000829308f591e7019a04108ef0d55077a307c3660a0721aa444c89211ff23ee40ac8ea0d7b⟩,
⟨347,0xd91eb1f3a20f0068832412208003000e8060029,9,0x6110ce425244cd0ccd140e444c8ff91f7⟩,
⟨375,0x1b2307c83c81b00d00648280132087,4,0x16ce3f2c6aa902b⟩,
⟨337,0xd91e9b82020f907803241800a804c824410e060,35,0x458838411390ef02d905a306710d3a19b4820103f1aee05dc0ad8327094817d43d905d202a2435436611ff140e47dc4c88a4c23d6479c066810423bc35541de848d⟩,
⟨375,0xd916b1c1f20c904c824410e060,7,0x2bf45821076133226446aa902b⟩,
⟨337,0x34dc10107c83241800a804c824410e060,25,0x543067c15b45b38a49132a4354667106f20c640f08ff815123ee05dc4c88a4c23d6479c066810423bc35541de902b⟩,
⟨337,0x1a6e08083e41920c00540264122060,31,0x36546808d220d3a254035c8bf117e82fec5fc8bfc0f6644e48ec031614cc29905310a5f14ca054460f83bd132247ac8f380cd020847786aa91d4⟩,
⟨375,0xd63e9b82020c0054024010c060,21,0x951046247dc8ff90d50a2817d413b037406ca1ecc19c91d80b7e29985328a4c23b647788ea02b7⟩,
⟨472,0x1a6ecbb85001800a80400104060011,8,0xe6c145029191da06ca47648ef11d4⟩,
⟨544,0x19d0088014007e0300100044010005,7,0x12f4040830603fc023c8ea048d⟩,
⟨583,0xda86c8f5e9ac707c83c81b00d006482dc132087,12,0x1df640288df0d031a1a45f86720abb17062b2c7e5902b⟩,
⟨628,0x6bd358e23106482e014c09904b023810e060,7,0x2dfc0f0913e132200200020acb⟩,
⟨800,0x1af4d6386601920be05c02dc14c099047021c0c0036,11,0x1c008b28d0803be2fc05bf8991001000105658b46⟩,
⟨628,0x1ac7d3769001f20e0064830015009904382000c004101c80c0040011,51,0x37e46f187001e1e45885621139064009d04f40b9506a4194c2d284bd06160c18189008f11aa091c4908b46126216c42e985230e3417d42c00736132200106aa8acb1f9647f050a8949132a42743bc04a60a2a43548ff91f7133240ac8ea048d⟩,
⟨628,0x1a6e08083e41c00c906002a013206002080c0040011,27,0x184483700c10a1e13e413a0746094c14540020a4c190605dc0a88949219243548ff91f7133247ac8f380cd020847788ea048d⟩,
⟨628,0xd3704041f20e006483001500990300104060011,44,0x1e0c2e400630fff0b4412903088237047e17d40648276027417485a68a8a06cc15b413a0991000829306aa8c83159605dc0a88949132a432486a91ff23ee26648f591e7019a04108ef048d056e35ec81591d4⟩,
⟨800,0x35e9ac7d1f04041f20e0064826410e06001c00c0052011,33,0xa451fd43eb07d702470e2e1c6414506371492290405f906f20dc16743050611051203044c8885b23f828544a48995219247fc8fb8999027400108ea02b7⟩,
⟨583,0x69b82020f907003241800a804c8180060011,60,0x1134218c7ea0fea1e8c2f186ae0c1920143c148410efb1e1e2b1089c91bf22fe47045fd8a8a152a15b41ad08d5048e1c5c38c85f4064024842e9893123c41de43d982741322216c6aa8c83159605dc0a88fcb23f828544a48995213a47fc8fb899923d6479c066810423bc47508158d7b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨583,0x34dc10107c83801920c005402640c0011,13,0x5ea0b4c1ed03a886610c8e0e601c7824723cc320c0a891d4⟩,
⟨628,0xdd5e9bb4819a311804041f20f207403801b00c9060028013208701d00c005c029,35,0x2e5438a0a880e403fa0524862921043c3c5621139167a2a3c5a2877809c019c027306480ca618c452611de1aaa43548ff91e00bea1ec88ed114c23362a54565902b⟩,
⟨800,0x6eaf5e9ac708083e41e40e806c03241800ba05b828013208702080e006002f,22,0x81886711bc619886fc0d5c1492402878290821df63c3c562113916ca46fc5450d55159619a88158d7b⟩,
⟨583,0x1a6e08083e41c00c906002a0132060,46,0x2b706110b1819bc38a032004e82a2819385f502741ab03d905d212421d188ed09300ea0476419d024721aa43248ff8fcb23ee26544a48999132200105260d5519062b2c0bb815123d6479c066810423bc35ec81591d4⟩,
⟨628,0xdd583f81f80c002080e006002f,3,0x19883388a49⟩,
⟨800,0x358e0fe07e03e81f20f007083241800ba050026410e04101800bc052024,20,0xb1815b838c86961f6223545a691fb0c2041d84f911ef144647dc13a11ee0bea47506bd902b⟩,
⟨850,0xd916b1c2020f907083601920ba050026410e05a,25,0xd5c20143c147a18eec1e1e3fdc7d88ac422722d347e50923152c41d86c991c415143554565903f208047508158d7b⟩,
⟨800,0x69b82020f906483001500990300104052010,45,0x4910256126032706711482144c8ff8a0723ee0d4831883201b2647108ed0a8a12601d408ec831a067426446aa8c83159605dc8f591e7019a04108ef103c207e4100123813a000817a80a885f5091a35ec81591d4⟩,
⟨885,0x6c8f4dc10107c838418004101c00c0022005,18,0x32700d00c6212983b0036604e819c4520851323fe281c8fb903c207e410024691d4⟩,
⟨889,0x375610107c83c81c20d806483001740990438104070030,16,0x1b263ec48e20b4d15141c642b6866d0a263554565903f208035ec8ea102b⟩,
⟨561,0x34dc10107c83241800a804c8180082029,37,0x8d5169a1a582b680c923f608c430809f223de0de483b0a2206ea09d819005f50bd4264400211ee190605dc0a891eb23ce033408211de207840fc82002471af640ac15b91d4⟩,
⟨800,0x3647af6d4d87202020f9070836019209904381a4060029,15,0x220034288e31154243047f0b810c2218384f211eb159647dc503903c⟩,
⟨561,0x1a6e08083e41920c005402640c0029,42,0x38c8250070c0c8086491ff1b2609d850391f7238845fc19d0352151447646a4093123ac47683d905e7046226446aa8c83159605dc0a891eb23ce033408211de207840fc820024723a835ec15b902b⟩,
⟨337,0xd3704041f20c906002a0132060,54,0x3840b8313c81de05a30fb1070c145438a871921aa19b48ff8d9306cc0e488b10a0723ee471019d07b322720d4854511d923c42fec6a411d5126247682e985d20462410081f903c048e2b2c0bb8c8302a235544c88a4c23d6479c066810423bc40ac8ea0d7b⟩,
⟨561,0x6c8f4dc10107c838418009801c00c0048018,23,0xb8016604100c62126013a06710a2629048ff8a0723ee107c8ef07b223b4110081e103f208012346bd91d4⟩,
⟨583,0x3757a6ed20674436c10107c83d81c20d7060021c070030,13,0xb950e06194c3bc0b4b04e819c434f866d23c01ec881f9040⟩,
⟨800,0x3753a6ece883f81800a804c020007e01f,6,0x524054409e012603d9048d⟩,
⟨850,0x37adba907f03f018008003881a00aa04f02080f8074030014809003e014,16,0xb3015b827710c507920f3888f90d121a0433c33808ff0ec0292052005f5⟩,
⟨448,0xd3704041f20e10648300150060,73,0x3c611081d8834186700adc444c86a90c906a40c8027008aa1fd437107f70d931a3847008bd0bed23f6188430809f21f9c47bc1238bc70c52459c48200eb157c243c476092320ec28888f88231199a2b200e01040207e40f04c88a4c23ea47b88f591e7019a10c82170746087a1ab020f91de027400102fa87b20ba447682200151020847506bd902b⟩,
⟨247,0xd3704041fa0f90648300150060,47,0x46f88bf0efb157603dc0ad86110f6e41b8840099110b61ab020f8fcb201424000d48004124210b88fe0a1512922654564041e21aa47fc8fb8999038047ac8f380cd23bc17d43d905d223b41100526043202a204108ea102b⟩,
⟨561,0xdd5e9bb4819d107f03f01ec0d7063030012208804380e0060006,14,0x8b3070303c02e5457086530ef02d2c13a06710d3e19b88f007b2⟩,
⟨247,0x69b82020f90648300150060,57,0x1e10b442d245700abe0adc13800ad8611093041bc33802310ec0290407b8ac8083c151086a90c9178e18a48ff900a23ee24004908995129226640d481c00bea04e835607b20ba41d188ed041f085c10f4219044002a200200020a4c23d6479c066810423bc40ac24691d4⟩,
⟨337,0x34dc10107c8304150060,43,0x1c6412b88c5050c2fe48ed0d9308821d408ec86931492470c8ec060a0d8e47dc21905bf14c4298c53291ec140e26544a4899912c826687bd8f7e1efe3de079d8991149847ac8f380cd020847788ea0d7b⟩,
⟨347,0x358fa6e08083f81f80c005f02e016e0ac0540280132086030013006c01e,30,0x8030dc00e10343c7f50c5a18d0348844204e01b2647648a59139238645988ec0a5a02ee29905300a5f14c629944c891de0e3240ac8ea0d7b⟩,
⟨375,0x6b1c4580fe07e03e41e40be05b82bc14009f04c821c0c004c01c00d8060029,29,0x286151c08fc45b8dc118b4452889c8fea115a2ce04420d081e0c364c3800703238645984c88d550274001038c8b46172a2b988ea0d7b⟩,
⟨448,0x6c8c45a12805c028013209603e818007803801b00c005a029,13,0x1d401c408dc120828607d22fd066f913d1322002009d0004⟩,
⟨375,0xd63e9bb3a222c07f03f01f20be05b82b014009f04c821c0c004c01c00d8060029,8,0x1cf805dc6de870822cc2d186aa91d4⟩,
⟨583,0x6c8f4db9ba0db04a01900be05d82e016e09e04b021c08203601800a403c005,23,0x20908f605ff203015b849205a20c5204a049687000dee12f025c0d8923d6479c09d05f5205647506bd848d⟩,
⟨599,0x69b72ec1fa0ef066425010107c83dc1900ba05b828010e03801800a404c024,14,0x53b833a050c184c14482370adc18a4783113b205647506bd82b7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨575,0xd3684041f20f207303200d206001c00c0052027,8,0x47e40f0142061323d6479c09d0004⟩,
⟨375,0xdd5ec8f4dd9d108083f81f80f905402640c0030,70,0x64e8881067420900648149047e095c6be113f200c467089c8cdd19c02ce06840ee41e0c18a43800703172a39f012391d909c005dc38411c322cc07004c880f7027443242a58b4602b605a40020a410c9e18c413a04a409301de033885f50ba419b83d9056d0a8643548ff8a4c149235548f591e7019a04108ef069f02a240ac6bd848d⟩,
⟨448,0x1b22d37674425010107c82a00c003a,17,0x17d0c02209081e11ec133247c400211eb23ce033408211de01ee17483d90151⟩,
⟨375,0x3757a6ece884041fc0f905402640c0030,24,0x104847b00ac099a140e40fc83701770380129086a90c923fe001052600cd0208477807b85f50f6405442e9048d⟩,
⟨331,0x1a6ece884041fc0f905402640c0030,37,0x7190cd820e05240a400d2c43240a582a413e4209030b103f207847b08fd9076133247c48f78a2323ee05dc00211f523dc47ac8f380cd0208477807b85d20f6405448ea02b7⟩,
⟨375,0x1baad63e7442020f90540180082031,4,0x2078266435d11f7⟩,
⟨448,0xdd5ec8b4da12108083e41900ba058028013209104381fc0e006002d00ec070029,38,0x2550908120e238403081390c0209e853b0a411406209054a903f207847b083b099923e2264452611ee23d6479c09d00040e92129456311ff21bc42f088f90bb091a0adc8158d7b⟩,
⟨448,0x6eaf4da12108083e41900ba058028013209104381fc0e006002d00ec070029,40,0x954242045888aa00c009e846b0a8114ec209009c8a91152a47b05208995133441b881e0a070380447c86f10bb2178264452611eb23ce355409d00040e92129456311ff091a0adc8158d7b⟩,
⟨331,0xd3767442020fe07c82a0132060,33,0x520062843540e00a4923fe05dc24a849a0d7610741b905ea0d581ae436106cc0da4052c52611eb23ce033408211de01ee17d43d901510ba435ec24691d4⟩,
⟨331,0x69bb3a210107c82a0132060,23,0x560864882423fe281c8f60d7913322668837904002961ec82e9000423dc47ac8f380cd0208477807b8151⟩,
⟨375,0x358fa6ece803fc1f80f907b03d01e40f007283801b00c0054026410004101c00c0050018,46,0x5ef09141b3423806ab890018b245307ca913a23302a4454a8a8c151e2b805a284d9191c105027104bd067412603bc03660ada19c027c8d551e9824c453291d823b247683b00a4121aa47fc6bc91ee23a840ac6bd848d⟩,
⟨448,0x1a6ece805c02020ff07c83d01e40d8054027c132071034019c09203601800a0030010,31,0x1a4441c86682072194c62d0b9522981be854a8a8c15c0105019f033a14983d308410719168c29948ec11d923b436f038a85d323aa47508158d7b⟩,
⟨448,0x1a6e08083fc1f20a804c818008201e,50,0xff808106a209dc0e004e2097a4274889884d23aa26c038d0177137c06885208158219247fc6bc91ee034620908f6099a01ee00108fe0a1512921b305038999132a4208846106f2080052c0a891eb23ce03348ef01041498264415b91d4⟩,
⟨575,0xce805002200c004001c4092041018007c022005,6,0x110051507480d5413b82b7⟩,
⟨583,0x1a40cfe84041f20e9050026411008702080fc06c01f,7,0x2e5432986fa09d21de05a30715⟩,
⟨599,0x6f5f4819fd05b829c10e07103380f806000e,5,0x2f90cd0194c5ca85a2⟩,
⟨375,0xd3704041fe0f905402640c0041,78,0x33406910ca620e47548f6e0e06095c1828515048e45985460cdf08280cf819d023f1a02131826381c0168c1c5438c871a02ee174c4df09b002b021340d181a222264354864909d23f81b3041211ff142a281c8f60a411af226544a4899913344208846106f208026440020a4c23dc47ac8f380cd0208477807b81511aaa3d308ea8a6523b047648ed014b23a812346bd902b⟩,
⟨448,0x1b608083e41ea0be05c02dc12c036,3,0x1c1c83f8ee7⟩,
⟨575,0xbf02000fe06702f013c07c037,3,0x1dbc45a0729⟩,
⟨583,0x1b4ed4d878033817008083f41ae0a004e826412208003881a00c0030,14,0x45506831fdc22004c18c90205e47b84c8869b133247ac8f891f6⟩,
⟨583,0x6d3b5362000f006702020f8078035c14009d04c82441000680300154082030,25,0x8800f78369449e8983206a23fc7b88a41048e1f704c8911e0d36444c8ff908623dc26648f891f613e2289c8f591d4⟩,
⟨583,0x6d3b5362300ce06641f00f006b82e814009d04c82441000680300154082030,30,0x3de08ff127a2200520898112e225cc123869b132241f08f8899923ec444c88f11ff210c47b84f88a2723d646888e9913f227224006bd902b⟩,
⟨599,0x6d3b58e0f80780320150069,9,0x8240ba8215430c8a2720f847b08f891f6⟩,
⟨583,0x6d3b5379d011803e01e00e106b828013209104001a0082030,44,0x189436205ea0c5a1b882b806be024714ec44d88a3113f229444ec89e113a227223c85498b47201c3d304918931134e35a85630a6523b047648ed069b222647fc84311ee23e247d84f88a2723d635ec81591d4⟩,
⟨583,0x369da9bce808c01f00f0070828013209104001a0082030,68,0x1372274c52481a60d1240d444009830ec432746d40953228c19c02631136226844cc24c04c717c014302710ae50e742a405478bf41670351089d8a761228340c4821006048e1a6c56307dc20f847a48f611f121aa444c8ff908623dc3d30491893123ec001453291d823b247684d38d6a13e2289c8f591a2205635ec24691d4⟩,
⟨644,0x37579d013307801c20d806a828013a07102080fc060011,23,0x40e44c18984076823540478a49060c13c025e8da809b242748ff800514ca47608ec91da134e0d988ea048d⟩,
⟨639,0x358f9d011803e01e00e106b03401400990480200082030,64,0xe42adc54d89e40d140eb045507b804fe0a1800d87f012bc3dc481a8dc1130626108f611f11e98269c8e989141208248c4988081012003a000290b71a1e2d1427104c714ca476039d0504099a1318142071909fc14548d109f1144435a886a91ff210c47b81b3033a23b247683ee100620ec421c81591d4⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨639,0x1ac7ce808c01f00f007083581400990480200082030,74,0x6ae0072137a2a6c4e109e40d2e1a2845a8a49115437186e08c5a050c0c483dc0220011e0b1846a827f229444e4687873a168a024028204e20102133407404c7098c24501420904200c47b08f88f4c124624c40028a6523b041d88fd9085213a42dc88989a71ad427c4511108723441c6427f07780a2a0d9819d11d923b443548ff908623dc1f708ea102b⟩,
⟨644,0xce804401c20d806b828013205001f80c0040011,19,0x452862d11391b882a3c2710286060c0c48110008f000a1de05a38a6523b047648ed048d⟩,
⟨639,0xd63e7404600f807803841400990480200082030,36,0x1306034c7f7088011541ee01d503ac07482354142027f0a2a0d9819d07dc23e2001453291d823b2476884e90b721aa47fc84311ee134e35a84f88a22210e46888ea102b⟩,
⟨644,0xd6386a01f00f006402e8122069,12,0x104832dc12b885513c847b08f88a2220ec47ec8429087⟩,
⟨800,0x358fa6c11486a01f00e905b82c0152099047022010e028,7,0x41247d105c403c62e4c0040005⟩,
⟨850,0x10e839c1ae0a904b0238110087,5,0x1dc17962e500040005⟩,
⟨885,0x6b1f4d9a3e0d403e01cc0b004401c40de028,9,0x5ad0cd017104e6904923dc47ec8429087⟩,
⟨885,0x6b1f5359d007c03c01c20990488200082030,46,0x320864c192a26f45ca105206ea1a4434808d514ec47885ac0c9616be21541520f4702da1ee08f38f4c000a41d88fd90852192444c8ff908623dc269c6b50d4813e228888438ac614ca47608ec91da205635ec8ea02b7⟩,
⟨889,0x358fa9b07c03c01600a904c8244082030,56,0x1af836b458909651dd840705a38a3c149225783ea07d50fae293034d8f8713c83fa86690b1615362bec53b11fb210a444c8ff908623dc267c4f88a221522307857f91772276452889f913916bc2bf46a70a541ad441d88ef11e923d847c48438c941af040ac6bd91d4⟩,
⟨889,0x1ac7d4d83e01e00a904c8244082030,16,0x196232581bc8aff14a847788f491ec23e241d88438d6a192835e08ea102b⟩,
⟨920,0xd63e7441f00f004c824410e08102b010405200c,38,0x16809b90c62129c2b9014312461c50482095d12ae29243ea87d7149847a48f611f120ec47ec84290c923fe42188f70c94027433340ac8004133e27c451110871af012346bd902b⟩,
⟨960,0x358f9d107c01c408203a01b80a4018005,16,0x5a026e43188572028647a48f611f123f6421484390c923fe42188f7013a⟩,
⟨345,0x358f9d107c03c01620a804c824410e041,55,0x40444bc0955050a2bb089c91a223382d9c5480c921aa42d1838a03c014820514252039800c633342b7004a0bea04e84ed81590ba441d88fd9085219243548ff908623dc35a8002099f192835e036611e923d847c44f88a22210e1f7056309141af640ac24691d4⟩,
⟨345,0x1ac707c03c01620a804c824410e041,60,0x162435f07760dad1faa25947f5101c19a4335052489730faa1f5c526024705082be88ad113f2294468889e113917c629c05a3890012082384491893102b2245083b11fb210a32500b686cc23d247b08f887dc000843248ff908623dc267c4f88a22210e2bfc6b50d78158c40ac6bd91d4⟩,
⟨645,0x358f9d007c03c016e0a804c8244102041,65,0xea9165a3e7073d01dc203830f861d0987185436b45850d011af82c488a3113f22942bec4c3113d227444e48d1117912b62a445480c9202b22b1883b0f4c001029303eb899114921f540c5000523f6421486491ff210c47b88ef09990f9827c451111e923d847c48438b4614ca47608ec91da1aa440ac6bd91d4⟩,
⟨920,0xd646a6f4db9d008803841a20c805400c0040011,12,0x10c402f0015082400ce47b00028a6523b047648ed11d4⟩,
⟨1194,0x6f5f591a9bce803841a20a80388104050011,23,0x169405c816a115422007d68fab0730235484e86cc23d247b03ee0751000a29948ec11d923b40d982ea11d4⟩,
⟨645,0x1ac7ce803e01e00b70540264102041,47,0x2040ff84c61048019c219895d130c12a82ea036601940ce81428d52031405b424591de20ec47ec842909d219247fc36611e923d847c43ee000514ca47608ec91da0fae26444cc87cc14921f544f88a22210e42188f711d4⟩,
⟨1243,0xdd5e9bb3a00a804c02400e2041,31,0x22b4057039b10d212f438c834f0078013c19d028723b6477884e90d5000a29948ec11d90a1611b43ea87d408a2156836607dc088047688ff91d4⟩,
⟨1350,0x6eaf69db22d63e7401e00a804c01c40c0041,44,0x17da45f05c38a75233e46748d109851590333465584db203829243ea8a4c178e042822881c20ab434bc22011ee215447fc36611e923d847c43ee0f4c124624c40028a6523b047648ed0991133235ec81591d4⟩,
⟨1395,0x1babce809982000fd07083601a00b0050024411007e,10,0x5238a751e9829948ec11d923b447508158d7b⟩,
⟨1395,0x1ac7ce803e01e00a804882040c0041,36,0x14783fa86690cd40ae63bb014287d40faa1f5c52609910314001486491ff23bc26648f491ec23e22b180ac8a6523b047648ed054613e228888fd9085210c47b884391d4⟩,
⟨1421,0x358fa9b07c03c01c20d10540244100030,13,0x2570d3633348f891fb210a444c8ff908623dc27c45111087⟩,
⟨583,0xd63e7401f00f00540264122041,35,0x257012b89e4048e2be02c6857302b206288fd908523bc05b46b50d78000a29948ec11d923b443248ff908623dc1b308f491ec23e21f704cf89f11444421c81591d4⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨1395,0xd63e7401f00f00540264100041,47,0x7fc4120081050c2d8c2620a8a0b621ce889f04fe09f209fc84e90d50d981f707a6018a23bc47a48f611f11ad435e01b305d401940ce812390c923fe42188f7000514ca47608ec91da13e228888fd9085210e35ec81591d4⟩,
⟨1421,0xdd5ea734db9d0133032015007e03e00c0040011,14,0x4568869017800a84120067213a47fc0028a6523b047648ed11d4⟩,
⟨394,0x6b1f3a00f807802a0132041,62,0x6d183031af8401c5fa0b5016d42b2c2c68d462288023c8cf91a20736291c4c30eec14920a143ea07d50fae29302b985d409540d98065033a048e05b46b5018a133e35e08ef107623f6421484e90c923fe42188f706cc23d247b08f889f11444421c3ee0f4c000a29948ec11d923b447508158d7b⟩,
⟨394,0x358f9d007c03c0150041,21,0x7cc08a215182ad0440031447688fd908523fe42188f706cc23d247b08f889f11444421c3ee11d4⟩,
⟨583,0x1babd916b1f3a210007e832414007e03000d8052018,25,0xd1c169640703148bc7085610b86a10a64233a4688523898d0e281c648ef11e923d847c485511ff1322266452491d4⟩,
⟨645,0x358e0f807802a0102041,60,0x12d829d44790ccd02b2299449181760674476020f84a7094a1d403a4874f13720f002b902470faa1f5c5260824054e4784143006300d80c68060899923bc01a412989db0d9817d48fd90852192174800209a0031427c451111ff210c47b83ee11e923d847c4843902b1af6475024682b7⟩,
⟨583,0xdd5ec8b58f9d107e832414007e03000d8052018,4,0x2082091c5248999⟩,
⟨345,0x1ac707c03c01a00a804c824410e041,46,0x5f30aff02b22a446a9099120ec44e454807140780129014290d500c60a1818d00c113324778034825313b61b302fa91fb210a43242e90004134006284f88a2223fe42188f707dc23d247b08f89087205635ec8ea048d⟩,
⟨1194,0x11808741fc0fd07c03a41be0dc06c03541920c005d02dc14c099044021c06c006,16,0x18e836c06c381dc0e063e1080b8cf52028340c80711b9168c45888b40d7b⟩,
⟨1194,0x1ac707c03c01b80d0054026410e041,70,0x63a070303b81c343148bc7200e12a8641815913062d9c83b00080b4415b80360a4a048e29040a28d52234435084c88824054e47845a3116222d044e454807140780129014290d500c60a1818d00c113324778034825313b61b302fa91fb210a43242e90004134006284f88a2223fe42188f707dc23d247b08f890872056475024682b7⟩,
⟨1350,0x6eaf591a9b07f03841a20c904001c40d0030,4,0x11541a287d688d5⟩,
⟨345,0x6b1c1f00f0054026410e041,55,0x36544be033a202236b48178159095415185250247148205148f391a21a840c68060899923bc01a44c88824054e478438a03c009480a1486a806304a6276c36605f523f642148648004134047fc84311ee0fb817484f88a2223d247b08f890870314475024682b7⟩,
⟨345,0x358e0f807802a0132041,43,0x2fe48ec0a6214ca05646a9107613220a1818d00c11332477803487140780129014290d500c6094c4ed86cc0bea47ec84290c9000826808ff908623dc1f702e909f1144447a48f611f1210e06288ea048d⟩,
⟨1194,0x22807b03841b00d706803181800ba05b8298140091044021c06c006,9,0x1db15c23a9838687031a3e45a88b28b4b⟩,
⟨345,0x1ac707c03c0150041,85,0x6e20d063a405858dad1f1c22a873e043a1f2a2b905708ae017da30480ef917d22ec44d82550b4b178e240030e042b11d410b821e84320aaa05642a305431494091c38a0a410780051425202850b4415b818d000800d8018c0348286104803044cc80041322094c15385f523ce26804ed85d223c2062836607dc23bc47a48f611f123f6421485510c921aa444c8ff908623dc27c451110872056475024682b7⟩,
⟨394,0x6b1c4520f807083601920b70548244110087,11,0x41245e40aab17da396c8f711fb210a421c8ad117d⟩,
⟨583,0x358e0f80780384176098048821c092041,27,0x6b423a092d023210f435d84b81b7a3d308ef11e923d847c40ac8d2f0fb806d00029087215447fc84311ee23a840ac6bd848d⟩,
⟨645,0x358e22907c03c01c20d806802dc140098048822010e041,17,0xbe015c232b873c82471048062859211ec23e2421c0ac8d2f0fb844d88ad11d4⟩,
⟨960,0xd6388a41f00b7053026012008804381c4092041,42,0x107846d085c248c0e10b4b081a077c400826106240218046808f03fe0e901c8833a04da09f442891db213a438469787dc001006d000290aa23fe42188f7055523bc47a48f611f1210e475081582b7⟩,
⟨1350,0x6b1f4da1c807c03601a00b7054822010e048,13,0xbc82092305c7210e5b102020908f611f123dc47ec8429087⟩,
⟨645,0xd6388a41f00f006c034016e0a004c022010e041,31,0x2b845f00e79086c10f408f8997050a2c901e0054623bc47a48f611f1215447fc84311ee13e228888438d2f0fb800145c98159226c45688be91d4⟩,
⟨1395,0x358e22907c03c01c00d105b8280130091044021c092041,44,0x18822f485708901127a29e45908e79030614d421b043d12361f3008f8565132e47788f491ec23e244144f88a2223ce34bc3ee01b4000a421c85511ff210c47b871f0b93226c44b446a8b2402b2456842d91d4⟩,
⟨1395,0x1ac711483e01e00d105b8280130091044021c092041,43,0x4813c80e7088018d817785831b362f4c590818d02d429e85708cae0cd4220073c8cd2048e15cc8f491ec23e247fc84311ee13e2288884391e71a5e1f700028e3e172644d88968b2402b2456815b91d4⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨394,0xd6388a41f00f006c02dc140098048822010e041,34,0x22b87cc0aca22a84400997086c3330665818a171e20902b991e923d847c48fd9085220a47fc84311ee13e2288884391e71a5e1f705c9815922b4235414291d4⟩,
⟨394,0x6b1c4520f8078036016e0a004c022010e041,46,0x4f033a110010b84980f890fe0248c60a01c21790160c55f904918042aac72d882407800628142917d22ec45688ef11e923d847c48fd9085215447fc84311ee13e2288884391e71a5e1f700028e3e172605648ea102b⟩,
⟨645,0x6f5f3fc0ac04801c40ca04d0208090032005,7,0x47648ed033a0c8002780c9016a⟩,
⟨645,0x1ac70d403e01e00d106482dc130090044021c082019,53,0x35e06921208491832608881f304cb88aa1f563ea8440028523c61d1824e8df30b0626f43690c0215562e3c84e90d5220a47fc84309f11444479c69787dc000a38f85c98c830aaa47788f491ec23e2396c0ac91fb210a421c8f708d508da4750815848d⟩,
⟨1395,0x358e23007c03a01b00d1066832413008804381c4082019,20,0x124611100e107cc178e265c5588fab20ec421c855110523fe42188f7000511aa40ac24691d4⟩,
⟨1421,0xd63ea6c1f00e006601c40b40560280104040019,12,0xa6a120848087cc132e47c4843910523fe42188f711d4⟩,
⟨806,0x1a6e0a002601200800388104070010,5,0x6b8064c0ce83ee11d4⟩,
⟨1425,0x8801c40a0041010004401c005,2,0x478391⟩,
⟨1433,0x6b1c45a1c407c03a01b00d1066032416e0a604c02401100870388168082019,56,0xb280be432f07190c6228f08ed07d40faa1ae03a811d9064c0ce82c888b311543fa87d6858d13720c484e481e0157e2d2c5e381c2124647ec842909d21aa00200da10aa0aaa47788f491ec11aa11b48bf016a1100479c69787dc23e2421c8ff908623dc00148ea102b⟩,
⟨424,0x1ac707c03c01b00d106482dc130090044021c082019,42,0x13a8043067411200d406c01260127049885990ae645d08ae115b22b00a1484e91ff210c27c451111e71a5e1f700028b930aaa47788f491ec23e2396c0ac91fb210a421c8f708d5056e47506bd848d⟩,
⟨424,0xd6383e01e00d8068832416e098048022010e041,40,0x15562afc8ab917f22e807700f081dd06242d2c5e3808f08560ce820c841f085c10fc0d408d523b6427485511ff210c00200028b930aaa47788f491ec23e2396c0ac91fb210a421c8f711d4⟩,
⟨477,0xd6386d81f00f006c02dc130090044021c090041,60,0xc90141023686310faa10b825389311492248c78381c21c182ef4753866a1b1039d85e40df31bf2412460106d21c8445708bd0b9f102015180d40e5b104841d88fd9085215443548ff908623dc27c45110d2f0fb8001471f0b9302b2320c2aa91de23d247b08f8908723a812346bd902b⟩,
⟨645,0xd6383e01e00d004c02401100870248104060019,62,0x8d003c01fe82e4c7f80eec1492219c3ea8a4c115422b410402da0c6212d44988fe2010606b4440008f03fe0e9023a0517067426644c8803904da047c13e885123b642740ac91e71a5e06d000290aa0a1627c4511049d08da1f702aa91de23d247b08f8908721aa47fc84311ee23a8123481582b7⟩,
⟨960,0xd6383e01e00d004c024011008702d8104060019,45,0x8ad110a0b680420a49011e08043ea839b06c43bb00ee91671020247c0500275067424c0498909d2154056469780050a1627c4511049d08da1f702aa91de23d247b08f8908721aa47fc84311ee050a475015b848d⟩,
⟨1096,0x1babd916b1f3a223110e87801b00d706a034018c0b604c02401100870388104070030,44,0xb0e140c2d10a2a0c74078468e016a18de2d244400c771fc425bc7fa101c149225d00c307d50f9829302808714219a43548ff91e71a5e00200028c830a1615548ef11e923d847c43ee114422a635ec8ea102b⟩,
⟨1096,0x6b1c1f00f006c035c1a0098048022010e0550240104070030,46,0x4b7901c06b00e6c524899906741f5452607c223b214308ed04481dd807748bd1167182e393c40810aa21aa47fc28590860aaa47788f489f11444396c0ac91fb210a47b84800bc7104847b08f890871a5e1f706bd91d4⟩,
⟨1395,0x1bd7d3703641300900388104032005,10,0x19307cc0140264448f87dc2154435423691d4⟩,
⟨645,0x6b1c1f00f006802601200880438104060019,21,0x448038406b449183c0050a42a82368573000a27c451111ff210c47b88f491ec23e2421c8ea102b⟩,
⟨645,0x358e0f807803401300900438104060019,77,0x10141eac401c8e30b43233c46744c80ff014923bb03ea8a4c10ce082074b8e94115422b431886401fc40b68041808f01b007fc1d204ae096a24c428b833a035a2664136885108e812c048d882400722b245670286050a15cc8f18746093a142c236909d21aa43ac4f88a2202b2479c69787dc0368001485511ff210c47b8641855523bc47a48f611f1210e40ac8ea048d⟩,
⟨960,0x6a702200a904c02401120870388104060018,23,0x20420801ff00ec209056702861a5e1f700028555083e4768220033a087e476c8ef11e9091a35ec15b91d4⟩,
⟨1433,0x34dc11004c02400e204902080c0030005,17,0x81082007fc03b027d0aaa107c8ed0440067410fc8ed91de091a35ec15b91d4⟩,
⟨477,0x358e0f807803601a0098048021c082030,31,0x7748b387391020112069787dc23b411000d6842b085c477885503c002b21664142800513e2288884e91ff210c47b88f491ec23e2421c8ea102b⟩,
⟨477,0x1ac707c03c01a0098048021c082030,40,0x9a6104029a80b20f980eb87da8991123e07744120599085606b419d042e087e0a148ed909d215444148ff908623dc27c45110d2f0fb800142aa91de23d247b08f89087091a35ec8ea102b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨645,0x1bd7d916b1c1e00d904c02400e2061028010407e005,21,0x4100936134c0d685370a6a12842b9891f220a15548ef11e923d847c44d387cc091a35ec8ea102b⟩,
⟨1096,0x3645ac70b005002300f005b02601200710308104060005,17,0x7140a0247683e101ad0a843bb03ee055523bc47a48f611f1134e1f308ea102b⟩,
⟨424,0x6b1c1f00f006c03441920b704c024010e041,3,0x6a05670159⟩,
⟨645,0x1ac707c03c01300900438184082030,29,0x599023e20900d40448050a14543e6109d2154435488291ff210c47b84f88a221a5e1f70002855523bc47a48f611f1210e23540ee91d4⟩,
⟨1096,0x6f5f6440e1068826012007102b0124082005,30,0x318849d017802e423688620106166405d81ff07220ce8136827d23b6427485510d523ce34bc3ee055523bc47a48f611f111aa12348ea02b7⟩,
⟨1128,0x6eaf4dc27e06602d81300900388104060019,15,0xd8819304680faa28f0523050b08da1f7086a91ff0aaa477877611d4⟩,
⟨1128,0x3757a6e13f033016c09804801c40a004f02080c0058005,17,0xb90c620ce88ed043f088011a08ed909d23fe15548ef04ac145e3bb024691d4⟩,
⟨1511,0x1a6e04801c4082031,4,0x6740e4435c11d4⟩,
⟨424,0xd6383e01e00d104c024010e041,31,0x11a00b508aa1fd422007d68fab0350209022408d523ce34bc3ee01b4000a42a88ff908623dc26444cc82850bce27c451111e923d847c484391d4⟩,
⟨424,0x6b1c1f00f004c024010e041,9,0x1dd0350179c8f491ec23e227c45111087⟩,
⟨477,0x369db22d63e9b41c20c905d02a4122087,12,0x162c32706579144100e3edc4d391ee10b635ec81591d4⟩,
⟨645,0xd6389f84cc0f807803301300600248104060005,37,0xa49131c1f543eb86570c62476822001a5053006b425a84ac145e47a48f610e1222621440b511ff210c47b841609f11444063444011e71a5e1f708f89087056e4750815848d⟩,
⟨1096,0x3757a6e13304001fa0e106802e8152098048821c0fc018,12,0x148e29d418d043623bc0ef45638991134e47508158d7b⟩,
⟨1096,0xd6389981f00f007083301300910438124082030,47,0x224c3ef89b9095c12c813181ad04f20a6022407d50fae293066a06831fd422b4142818d105822008f491ec23e247ec84290e121d6444c8ff908623dc05648f3800510a234bc3ee09f11444421c4d38247091a475081582b7⟩,
⟨1128,0x7841c20d005d02a4122088,9,0xc9c17cc32bc8a21138233a46886bd902b⟩,
⟨1538,0x358e26607c03c01c20980438204092041,36,0x384248c80e032d1fe8291c2340fe219a4112012391de23d247b08f890aa23fe00145638159077a06a04c889a714981ac83eb8a490faa27c45111087210c47b88ea102b⟩,
⟨1538,0x1ac713303e01e00e104c021c102041,75,0x385867781e117ac41446950ae41ec62cd47e78fea239646208c00c47147845ec8bd0fe217da305867f8bc7203824000e101ad124624b46c684b81b12362c6de8d8a1d2244b889c01dd199a396c40388240c0429243ea07d50fae29308ef11e923d847c48fd9085215447fc84311ee13e228888438d2f0fb82b1c0d40159001000144c889a7205647506bd848d⟩,
⟨477,0xd6383e01e00e104c021c090041,50,0x77f8d1516962e4c71f0eec149218083ea81c20a1a248c236892d087a156435d84b81b12362c6de8f4c22ce0774403882423bc47a48f611f123f6421485510d523fe42188f709f11444421c0ac8d2f0fb800140d409a723a840ac6bd848d⟩,
⟨1564,0x11883fc1ae0ba05b82a4122087,13,0xd151d5237e473d8b21164832bc8ae11671c7c2e4c5a58eff⟩,
⟨1566,0x358e0f8078038416e09804382040b4041,48,0x8742c486d6914d130e062818d0121100234848d1061c20383bfc5a581c2035a248c8ef11e923d847c485510e123fe00145638159077a26444d388511a5e1f7012381dd035029303eb8a490faa27c45111087210c47b88ea102b⟩,
⟨127,0x1ac707c03c01c20b704c021c102041,52,0x200e30b880e02ef130e01fc6d68da219a423546be0dd6162445208a111a0229a062849504ae0964187852487d50fae29308ef11e923d847c487591ff210c47b84f88a22210e479c69787dc000a2b1c0ac8991134e091c0ee81a8205635ec8ea048d⟩,
⟨394,0x358e0ff07c03c01c20d605b826010e041,61,0xf8619e436a064e8df41a0e37ec7010d7c164245d45890a7814ec45208a1114d0d3606283520cb11254129c4988923200e07088ef11e923d847c48fd90852154444c8ff908623dc479c0028ac71322269c42d88511a5e1f704f88a22210e091c0ee81a81c7c2e4c0ac807f205635ec24691d4⟩,
⟨394,0x1ac707f83e01e00e105b826010e041,63,0x9e42200263031a18d84400b1219a432a48a50a7822ae3004322065a0da41a4441708b31be822a84e6904917922f2c690861c20383bfc5a5818a23d247b08f891fb210a438488991ff210c47b88f38005158e26444d388511a5e1f704f88a22210e091c0ee81a81c7c2e4c0ac807f056e47508158d7b⟩,
⟨1564,0x1b4ed90eb202e0148070834413c09804882000fe0710340124082005,24,0x4c626e413c8893088022f031b018d116a191032d088011541a6c6690cd411aa47a48f611e71a5e1f7015b91d4⟩,
⟨1566,0x6b1c1f00f0070833016e09e04c021c082031,58,0x3ef84ae0960224c0d68268137a0a6013c8df408802c8431b0a780cb41b488f491ec20ec43ac56381b42154091c71f0b9302b21870524818a00fe21440d4111321c247ec842816a23fe42188f7082c13e228880c6888023ce34bc3ee11f1210e0774002848d23a840ac15b8d7b⟩,
⟨1566,0x358e0f807803841980b704f026010e041,26,0x4dc89d30d0c1a4430f082c110047c48fd9085222647fc8f3885103ba34bc3ee09f11444421c03f8a49031442188f711d4⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨1569,0xdebeb201c20d006682e81700a9053027813009104382000fe0710340124082030,24,0x8a011b42ac043a18a82c8453c0ae4196222a833c067d23bc47a48f610d52226479c69787dc158e47508158d7b⟩,
⟨1564,0x1ac707c03c01c20b704f026010e041,48,0x21415604968b0d1bf61100590863614f0191032d06d20c42187830e11de23d247b08f891fb210a42a8870911323fe0014563885b10a234bc3ee09f11444421c12381dd035038f85c9815900fe29240c5108623dc40ac8ea0d7b⟩,
⟨1566,0x1ac707c03841a00ba05b82c01520a004b024411c087,18,0x8248df41f44302859081db14f047b88fd9085210e2b1c00400051c7c2e4c8158d7b⟩,
⟨1569,0x34dc14005d02c415209804882000fe041,4,0xcf032c436911d4⟩,
⟨127,0xd6383e01e00e105b826010e041,52,0xd48476820f844004f2098c4dc88931178063445a888011541a6c6690cd411aa18783108ae019442d2030e0a49031401fc8ef11e923d847c48fd908521aa438488991ff210c47b80ac91e7000a214469787dc13e22888843824703ba06a08ea02b7⟩,
⟨394,0x6c8b3a01180640260082005,9,0x10a0880156849891da1a5e1f7081591d4⟩,
⟨583,0x6c8b58e2660a403c01300710340124076005,16,0x530063841b81ad083e12b025391de23d247b08f882b723a840ac2468d7b⟩,
⟨281,0x7c03c013008702c0124082019,33,0x2470d483bb008c807f10b205644f88a2221c206d00c5085b1332047c01c90aa23fe42188f711eb23ce34bc3ee000523bc47a48f611f1210e09e415b91d4⟩,
⟨21,0x35379d107c03c41ae0b6058024410e06802a8124082019,41,0xeea1fe23fcc4500d1c236c44cc56a8fee15c80bbc4550801002a099009091e923d847c487089911332047c843818e081a03b82b6821a08e809e485511ff210c47b88f5846d01ce001481582b7⟩,
⟨547,0x6a6f3a20f807082e81600a0048821c0d205802a8124028008,12,0x1100088c58a085713c847a48f611f1210e47ac0c70005⟩,
⟨21,0x3e013008702d0124082019,54,0x4dc82a60304174830f0ae41154005413201210446330866b01190ab215b42068039043403b823a018e0384238449191de23d247b08f891fb210a432487081b40314216c073846d04f2266408f8005215447fc84311ee210e47ac8f38d2f0fb80adc8ea102b⟩,
⟨281,0xf107403841740b705802a4122087,6,0x53c0b2a19ac2b1c8158d7b⟩,
⟨216,0x6eaf69dac8ce8e5d81e40f107403841740b705802a413008702e012809204101d00e0028008,32,0x24020c0c78640137a160c7028baa1bbe3ae428880d807100ce82aa8119172638f88ef11ee23d6479c69787dc21d647fc00291e30e8c47a48f611d4⟩,
⟨547,0x3645af5ce8e5d84cc11004c02400f404902080e8010005,18,0x16d08ad03fc023c43383b500540e2019d055523bc47a48f611f11a5e1f7042d91d4⟩,
⟨216,0x3e01e20980438124082019,72,0x5de0b545690e99105439f082488ad031a2e486fd0b29175628bc4400c05153a29e058a0ac71254088c5180eec01b039b8497907623f6421484e90eb01ce11b44cc811f04da09e425a84b2095c23a047c01b40300129c0c5085b2154001486491ff210c47b88f591e71a5e1f7025e049c23bc47a48f611f1210e135400a91d4205635ec24682b7⟩,
⟨1564,0x1babd646a6f3fd9d1133038419a0b0054828012208704001e80e20680280138082030,13,0xcad0c8044d0344016a1500219c45508ad23fe001456391d4⟩,
⟨21,0x1f00980438124082019,55,0x193031889b90ccc22cc30e06900d2220dc30104481dd832c449506a400fe21640d409f101b0478c3a304bc0300127025384b509aa00544cc811f23bc47a48f611f1144447ec84290c92226062842d8005215447fc84311ee23d6479c69787dc210e47506bd848d⟩,
⟨216,0xda76c874dd9d10b802000e2068028013c074030,7,0x193031889b90ccc22cc3480691⟩,
⟨1096,0x26607c03c0130087028013c092041,30,0x4cc86020f980360352085913e228888fd90852226062842d8005215447fc84311ee23d6479c69787dc083e00548ef11e923d847c484391d4⟩,
⟨1564,0x1fe0f207883a01ce0d705802a4122087,8,0x1c18455c82e902016522f2c5ca1052⟩,
⟨1566,0x1babda76c841fa0f207883a01a80d005d02d81600a9048821c0ce06102c014009e04902080e006e020,30,0x5418f85164439388ba915c236446c08da8aa61d9c41c052484f813a4167882b0194137a1fd44e087dc219a435487091ff000a216c56391d4⟩,
⟨1566,0x3e01c00d005b0260122087028013c092041,49,0x5370f9c22c8524861c139a18785208199123615944cb907623f6441447081b4201c10ac21707390e2832c421e8e6e08903bb00c0041f002a47788f491ec23e2062842d90aa000a43248ff9086210a421c8f711eb23ce34bc3ee11d4⟩,
⟨1566,0x1f00d005b0260122087028013c092041,51,0x3a646f30e7c1f0a2e488248f3f1bf445d45910b29164c2c1858a0a7806341878807042b085c0ef45638cb1087a39b82240eec0300107c00a91de23d247b08f8818a10b642a800290c923fe4218842908723dc47ac8f38d2f0fb835ec81591d4⟩,
⟨1096,0xf805b0260122087028013c092041,33,0x5350f9e246c2b2888d1472265c4400a2b19ac3360669861e089047788f491ec23e244140da0005210e42a88ff908623dc47ac8f38d2f0fb8216c77611d4⟩,
⟨1096,0x7c02d8130091043813c092041,35,0x2c50737031a110028084cc882a105c20b42241085077a32c421e8180083e00548ef11e923d847c4864818a10b6001485511ff210c47b88f591e71a5e1f7084391d4⟩,
⟨1566,0x358f9d113f09981f00f1070834019e0ba054824410e018,21,0xa341fa828bc5530b1415000c688ef1076210c0ef45638cb123d247b08f88e6e210a421c8f711d4⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨1569,0xf807882d81300910438144092041,56,0x17ba44d02098761025c148429207ce0e4021a44400199105620bc2b289970c3c476c86a88e1085c06d08f187461dd81ce438a0ac7196210f40c0041f002a47788f491ec2192062842d8005215447fc84311ee23d622b457208aa089047c484391e71a5e1f7046a91d4⟩,
⟨645,0x7c02d81300910438144092041,55,0x41b47a308a02380260c4bf91331fdc2a00234031a050a26644c8883910621a904f8862111aa288877603bd158e32c421e8180083e43240c5085b000a22b45720bc911541120215842e002a47788f491ec23e2421c85511ff210c47b88f591e71a5e1f7081591d4⟩,
⟨1538,0x9981f00f007082c0130091044021c0d00500270104060018,32,0x114027b089986911fdc2a00301031a22260ef45720bc9115410ac21711de23d247b08f890aa23fe42188f709f11444421c8f591e71a5e1f7081591d4⟩,
⟨1538,0x7c03c016c098048821c092041,38,0x28087cc0aca265c30106a410b227c451110d51dd81c505638cb1087a060020f801523bc47a48f611f12192062842d8005215447fc84311ee23d6479c69787dc210e112014291d4⟩,
⟨1569,0x1babd9109f84cc0f106802c0152098048823810e08103e0184082018,27,0x3d44468bd610d22a983e787ce1498476c83b10b70368001485511ff23d6479c697843d23bc2b1c2b287dc23d247b08f891d4⟩,
⟨645,0x3e016c098048821c092041,50,0x27a841010d2134c44585350a5e18840cc891b0aca265c30f0cd50c040a1457208aa115a11206589105087a238421701b40300107c00a91de23d247b08f8818a10b642a88438005219247fc84311ee23d6479c69787dc1dd812346bd91d4⟩,
⟨645,0x1f00b604c021c092041,68,0x186a3b0c6d00e961be622a832000ad01060bbc20804130026220001e0131005429307370e3a08320ce820f027d0350155414287140e72421483b109d21aa10fc8ed89230300062842d90c923c61d1821e841f01d62384217001523bc47a48f611f10368421c85511ff210c47b88f591e71a5e1f70002848d1af6475015b902b⟩,
⟨1096,0x369db21d20674444a0f207883a01ae0c605b82c0152087,8,0x17763a0077e8b9d1c0c456471f0b93⟩,
⟨1538,0x6f5f4dd9d104c02401000440208060010005,20,0x9d218c420800830102006c28b041e0fb843542aa833a087e476c20c841f23bc12346bd91d4⟩,
⟨1566,0xda76c874819d108003c81e20e806b833c19a0ba05b82c0152087,3,0x112075a8bc9⟩,
⟨1566,0x1bd7da76b233a20f207883a01ae0b705482601200870248110082018,32,0x11e0b680fe83a2115418785260602110000a820c833a04fa15548f711eb23ce34bc3ee109d000a10fc8ed8746083e38e821e91de23d247b015b91d4⟩,
⟨1569,0x3e01e20cc04c021c092041,60,0x1686292409807ce082014d029a882b025a24044400a22216e44145a591570aca246c4cb8d332324456c59501190c3c063847081b4085610b88fd9076050a38e821e8e6e0300107c00a91de23d247b08f8818a10b642a800290c923fe4218842908723dc47ac8f38d2f0fb812346bd91d4⟩,
⟨281,0x1f00f104c021c092041,70,0x7d285ab0e06146c3350eac14923a007669070149832b47f387611978334c3108a41033215948db1162132e45608ab8a9e02322ca8563861e1cdc38e883b11fb210a43548f18746087a063847081b40c4838f85c98180083e062842d800521922d2c142842b085c00548ef11e923d847c484390aa23fe42188f711eb23ce34bc3ee11d4⟩,
⟨21,0xf804c021c092041,43,0x104024d84d30a2c14dc29a891b0f9820c42b289970d4801fc4f88119050a238420f842e002a062842d91de23d247b08f88a2221aa44140da0005210e42a88ff908623dc47ac8f38d2f0fb812346bd91d4⟩,
⟨127,0x3e01e00980438200082018,54,0x3310a490b563bfc8ab8703181030285a58b930ef01c5028b05010aca265c6588ace1cb6189035201dd035005644f88a2220ec47ec84290d523b411003a3043d083e2f1c215842e23bc47a485511ff210c47b88f591e7104800548f611f1210e34bc3ee11d4⟩,
⟨281,0x6c8b2ec0f104c02400c2048,2,0x1cf833a⟩,
⟨645,0x3757b22ce8e5d846022110e86683200f207883a01920c605d02a413008f04381840aa048,29,0xa411d380f786188df31afe1fc061c091f1cf835f06098be516662b845700cce023247fc0758005159c38e88f491ec23e245fc6bd902b⟩,
⟨1566,0x6eaf69db22d3683c416e0a904c021c090018,44,0x1f6020404cc8991050a45608ab91411c0e30285358aa508902e4c71f0e3a159c41d821f91db23b411003a3043d083e23840da0005178e3f1c8f70824169610ac21711de23d247b08f891eb23ce42a88ff91d4⟩,
⟨1569,0xd9103c41920980438104042018,14,0x4ad05650aaa1f7021e91de23d247b08f891da088040ac6bd91d4⟩,
⟨1623,0x6c882380e806c03401600a904c024410e0550240104040018,26,0x7a0e7c17ac2e485741138171a20408ed907623d6479c002843d23bc47a48ed0440159c20908f611f11a5e1f7081591d4⟩,
⟨244,0x6b2046211c07403401920b0054826012208702a8104040018,17,0xf41cf82f585c90ae81c0e44e08ed8005087a47788f491ec23b4110056711d4⟩,
⟨1682,0xd4de9033a20f806483141520a704382000c205802a8104070020,19,0x69044007621f1613f482485ac17281f708f8908721aa47fc84311ee23d6001431211d4⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨127,0x1f00980438200082018,62,0x14281dc227e45608ab8811180a1a48609917f01e834a048f8657199c256820f07390c3c38e856705440c423f1c03f907623f6421485b90d5001010fc8ed91da08801d1821e841f11c206d00028bc7085610b88ef11e9215447fc84311ee23d6479c412001523d847c48438d2f0fb840ac6bd91d4⟩,
⟨244,0x7c03c4152098048821c082018,46,0x7cb104918263b3830e11b522fe292407a07ce199c256883b10b711c206d00028bc7085610b885511ff210c01fc7e391ee23d6479c3108ace1048005469787dc1c7410f48ef11e923d847c484391da088040ac6bd91d4⟩,
⟨244,0x3e01e20a904c021c082018,26,0x7d804351332264408c80f421aa47fc84311ee23d6479c41200151a5e1f7021f91db23bc47a48f611f1210e476822011d4⟩,
⟨164,0x3e01e2098048021c082018,82,0x43b070e1d2c19a87fa02ef0c8018c443d8da5002402fc0520d191f602d2c44004130fd826e44e68999132202942d1002e007809080a38119067404fc14391fb210a427486490d5087e476c5e391e30e8c10f420f80eb11c206d0526007f1f8e18844120015083817d409d00050c52174807a11da088010ac21711de23d247b08f89087215447fc84311ee23d6479c69787dc205647502468d7b⟩,
⟨165,0xd6384001fe0fd07c03c41b00c906302c0122087,12,0x1d9e41588da104922fc2ab85f70fc723dc421c5640cce⟩,
⟨645,0x3e01e20e604c021c082018,72,0x57813340978f8b0826304c6c0917c17cc44e08d911b0236a018c767024120ac41644e6904923b647ec84290b721922f1c21580eb11c210b80da10aa23fe293003f813a000a2b208e40ed2134c3f1c284895a083818842fa85d201e842188f70cc2087a47788ed044023d233380520824002a47b08f8907623d6479c69787dc210e35ec81591d4⟩,
⟨164,0x1f00f104c021c082018,60,0x1b5c361477b8be614de44e08d911b0236a3d84768105d050a406469400a5239a45a87690509134c3338564095a1984029031485f50838174807a06211f8e41d821e91da08802f1c215842e23bc47a485511ff210c47b88f591e7104800548f611f1210e34bc3ee0a4c00fe35ec81591d4⟩,
⟨127,0xf804c021c082018,14,0x4cb87cc03ba27c4052007f144447ac8f38d2f0fb8421c00a91d4⟩,
⟨164,0x34dc11807e83c81d00e7068032418c0b0054824410e03f01c0080038019,26,0x65684bb03b83e387c983fc081a304c1df117f22ee45608ab891f1c0e2ca45c6800801ce0014567105217284750246902b⟩,
⟨164,0x3757a6ed2003c81d00e7068032418c0ba054824410e08002080c0040019,16,0x9d212f43198cb10148192028785040a2a111c3ee10aa21aa47fc23691d4⟩,
⟨164,0x1babd9103a01ce0e0068032418c0ba05482601220870388184082019,44,0x115422bc0f20537081a074008483be213e456c48e82ac16521a90322065a0da402905ca107623d6479c69790aa220a0020073800508da1d1824f85650fb8477886a91ff0f9847a48f611f1091a475015b8d7b⟩,
⟨165,0x6eaf645a4007403941c00c905482600e206102080c4032005,47,0x38ac52089011c7c0f7829d862c00e0074008483be0468237884f891d1262476815802ac0d48191032d06d21444441400401b4215447ac8f38d2f01ce11b424f85650fb847788f491ec23e243548ff87cc23a8123415b8d7b⟩,
⟨244,0x6c8b3a014008c026010006102080c0032014,13,0x3be123a0ffc8f591e71a5e11b42b287dc23d247b08f891d4⟩,
⟨645,0x37afac8d4d83f41e40e807303401920b705802b415209104381d00c2055,9,0x1a41100247c6200b9f14d40014567102b⟩,
⟨165,0x7c03c01cc0d005d026010e041,56,0x19620a1447085420e321c54320050123c003d032407620a1e1410052904920ec44140da10aa01ce0014236807f0350396c0ac882423f642148f18746093e15948ef10d523fe42188f707cc132e077400a89f1144447ac8f38d2f0fb847a48f611f1210e35ec8ea048d⟩,
⟨164,0x3e01e00d005d026010e041,25,0xa417900294843007f13e228880d40e5b02b220908f611f123f6421484391ee132e077400a91eb23ce34bc3ee11d4⟩,
⟨165,0x69b82800bb0400104070020,5,0x50d0d763d303ee11d4⟩,
⟨164,0xf8078026010e041,35,0x16342220ccb11aa029005287cc0aca265c0ee81a813e247a451110d5220a06d000290aa23fe42188f711eb23ce209000a91ec23e2421c69787dc08da01fc24691d4⟩,
⟨244,0x1f00d104c021c0c2041,39,0x4c02488534025a24704980901110004647d60fae199c23548ef0a22216e44140da0005215447fc84311ee23d6479c41200151a5e02904d385650fb847a48f611f1210e12346bd91d4⟩,
⟨355,0x3e0174098048021c0c2041,75,0x41c07638e9c1b60319c73f8c740e06406c8b49131153c29ac5cf8c0808902e4c71f071414820efc27b83de09222f1c206807001f6070871d0ace077c086847089230e8c17488ed091c12601d400b191d90232477883b11fb210a06d085511ff210c039c002846d00fe3f1c05211ee23d6479c41200151a5e15943ee11e923d847c484380f423a840ac2468d7b⟩,
⟨424,0x1b4ed90e9bb3a20e806302c012c08e044021c06c028,3,0x29ac38a05d2⟩,
⟨477,0x1fa0f106802c015a0a904e824411c088,6,0x89b8bd6194030f874e0df3⟩,
⟨645,0x369db21d3703f41e20e8068033c1920c605d02c015209d04b024410e036,11,0x456c0f20b2217241c400ee8a6b001000145640ae4⟩,
⟨1077,0xd3767f82800f1074034019e0c905b82c01580a804b024410e04101f00e0050020,14,0x76811b4149807902908b951d5c19202e785aa0fb8002000291d4⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨645,0x6a6c1fa0f8078834019e0c906302e812208703081600ac041010007c038019,55,0x41247c5886c14d8240449e9138226614b029d8bd6149830f874e0bea086a16c414284c623b406a02e511e30e8c0ff41fe03bf093447a48f611f123f6421486a91051f8e421c4d38ac8020410341df00e7000a11b485511ff210c47b88f58ae4205612346bd91d4⟩,
⟨1077,0x1babda76c842d810107882d80f806803081600aa04402080f80700370178090040005,19,0x26e42bd07290cc813e02c981a414921454292107014981f7086690d523fe284452091d4⟩,
⟨477,0x3757b4ed90e9bb4800f107403401740b6056824411c08804381f00c205a02c015409004402080e006e028012008003c01c,35,0x3d586bf0f3f238c46546200a9e23622f5476784350b74442c88390ae091e198432981dd1d383a503bb0e8a000a28444d389001482478066105d2097a35ec24691d4⟩,
⟨424,0x1babda76c874dda4007883a01a00c605d025812208e044021c0f806102d01600aa0480220104070028012008003c01c,13,0x1157164416ac5c9066a1d0007740d40a6b0ba4330825e91d4⟩,
⟨477,0x7c033c17409804381840b4041,78,0x31f02d7110044288710e2e219643284de8321149804e00bb049d093e12943a486610c8e1d180d405d2198412f41428ae423bc47ec84290d521d628447e380a401e80ef4564016301f604081490bc70384248c412001500c610341df0a4107bc01c010d056523d247b08f8846d090423840da1087215447fc073807f000a42188f711eb23ce34bc3ee048d1af6475081582b7⟩,
⟨645,0x1bd7da76b201e20c905802a413007c02d015408804101d80e00500240100040018005,33,0x63e05ae220088510e21c5c432c86509bd0642293009c0176093a127c25287490cc2191c8ef11e923d847b88f591e71a5e1f7086a90eb142212346bd91d4⟩,
⟨1077,0x6a6c4fc16c07c03300e006102c01580aa04f0208080032005,33,0x6450a0618f820488fd0ec41f3c16b01a408ae221848088800fb847c484390d521d644144d383be00c60f78038021a215411b48ff908623dc47ac07391d4⟩,
⟨1096,0x1ac708003f41f00f10668324152091,9,0xe342364412465e0e2e1f8e47b88438cb3⟩,
⟨304,0x1a9b07c033819807003081680ac04101d0080032005,25,0x48f026042c029a110c110c10d44808880144444144d3848201f623848ff908623dc47ac7f508aa23e2421c24691d4⟩,
⟨1077,0x50010007002080f807403801700a0040010,9,0x10cb05580c8432405150a421f7015b91d4⟩,
⟨424,0x1babda76c874dc0f1074034018c0ba048822010e08003e01840b405802a812008804101d00e005c0280120080038017,14,0x32784bb091c06a01fe043521aa47fc50883bd081a1d188ea048d⟩,
⟨645,0x7c02e815209804381840b4041,79,0x32b473c11581c682ca4824886b21022210206076f0cc419a833381a8127a14ec44308b20a6029248380a4c089004c01428cb323f64214882912414223f1c05209a701e80ef4564016301f60ef80810292178e07084918824002a018c52083de00e008682b291e923d811b424108e1036842a88ff80e700fe001484311ee23d63fa845501dd23e2421c8f38d2f0fb840ac8ea02b7⟩,
⟨304,0x3e017409804381840b4041,91,0x1c1c6fd0df91b6028a8650116b22cc16a83b788760cd4190832e8a490a5206a02289070149829a07f38c3f1b4c0ff027b85ca23c604c0263071501e6042425e91d50ea247682e985d2050a22a80ee8a4107bc10340380bc7052404081df021a01f6070824108e1124647ec8429105224806d085511ff210c039c002846d00fe28447e380a423dc47ac8f389a70aca47a407a0ac802c6209000a91ec23e2421c69787dc2056475024682b7⟩,
⟨424,0xd4d83e01e20c9048821c0c205b02c0104040019,50,0x7760fd514d622b45e30ae4110c0b604400448149229043e707cd14981748206807000c612882998102077c08688fd9085215443ac88291ff210c039c002846d1f8e47b84d38ac8065623e049891eb077a47788f491ec23e2421c8ea048d⟩,
⟨477,0x1a9b07c03c41b00d006482e815209104381840b6020,41,0x52a149822b47460a2f2092220073c0b921dd82ca45d68e311c5e2e345cf91fb210a44148ff90861f8e47b84d384b5065623e049883bd23bc47a48f611f122b82ccc83b11eb210e4750815848d⟩,
⟨244,0x1f00ba04c021c0c2041,48,0x139a09045570a4c04f004e84d305440d5817480ee891f03500cac253893111f004c056403bd02c647788fd9085219247fc84311ee23d6479c0028824002a34bc236807f014815943ee11e923d847c484380f4056e12346bd91d4⟩,
⟨244,0xf804c021c0c2041,44,0xdd60efc2e9040d097804081df00fb090423844968c84097036246c58dbd1e9803d02b291de23d206d085511ff210c039c002846d00fe3f1c05211ee23d6479c412001523d847c469787dc210e47506bd848d⟩,
⟨304,0x1a9b11883e01e20c9054821c0c005802b0110028010,34,0x1eb103d11c23a304980e7b20920ce8641888017282e484ac0bad1c5e2e341a111de23d247b08f89076210c3f1c8f709911f60266484391eb22b847506bd902b⟩,
⟨304,0x6a6c1f00f1064826010e06002c00e0040019,34,0x66089591e980a1c2e90130156e01c01430102013608688ed91de23d247b08f89076036842a88ff908601ce00147e391ee13223ec04cc908723d635ec81591d4⟩,
⟨355,0xd916b1c1e20c905d024410e060,7,0x2564660895c1f8e47b86bd902b⟩,
⟨424,0xdebec881e20c905402601220870300104040019,45,0x7030c521c482d1040d038400d811b820f124609e009d092d0b9e1aec25c0d8b1b7a3d307488eaa02c6459c4ae11e623bc47a48f611f121544324073800508da3f1c8f711eb23ce34bc3ee11d420560adc6bd848d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨477,0x4620f107603a01ce0e106c035c18c0c005e02e816e0ad04b02300d206501b00bc052027,10,0x2c78e0f0df8347c386862922ce45b02d1066a⟩,
⟨477,0x1bd7d9167444620fd078839c18c0ba04c01800b204802080c00520270100064010005,55,0x428c87d01d1100c12704800923200e07080ee8e9c0e281900318803603683f1c8f7082413222664206820f2154478c3a3049d23d247b08f887640c90140c0e6000808da435417780120fd8167451111eb23ce34bc3ee0a1102224324073813a1af6123481591d4⟩,
⟨304,0x11883e01500980438104052020,74,0x7fa070d06be023c1be066a1b5a0ce818201c8098c476425e804f1a5c47680ee8a410c901d802668bc80a0627342d101cc0a2212740a3813f0bd404e88fd9085213a432486a80081f8e26447d809990260320c1078287035003d00520824002a476c8ef11e923d847c4843846d01ce01fc00290aa23fe42188f711eb23ce34bc3ee116722d8475024682b7⟩,
⟨304,0x8c41f00a804c021c082020,72,0x172e4124386886e1d1436b44b785aa1482234804202ef0c901d803b2008f03ec113418203fc0b62131825e804f0a2200f019d11e30d4a476469711d50ea247682e9013022d8459c84e90d513223ec04cc8c83041e0a1c0d400f40148209000a91db23bc47a48f611f1210e11b4073807f000a42a88ff908623dc47ac8f38d2f0fb835ec8ea048d⟩,
⟨130,0x1babd9107c03c01cc0e503c41920a804c02400c00410140080032005,57,0x8751b5a3a404400fd00b542904041008405de3fb8324076003ec25bc226830407f8131825e851100780ce88f186a523b234b88ea875123b4174884e90d51f8e47b84c88fb0133247ac8f38d2f0fb8083c14391db23bc47a48f611f108da039c85511ff205635ec8ea048d⟩,
⟨153,0xdebec8b3a01cc0e507101fa0f1074039c1c80e106c034018a0a805302601200410148080032005,50,0x7e808751fce026468c8f8e1b5a0ce80e40629201c13188ec804f1a5c47688f591e71a5e103410790aa027e051c864849d05de00483f8028723b6477826686480a06073009d00e7001011b43ee05ea23d247b08f890d520560adc8ea048d⟩,
⟨130,0x1f00a804c021c082020,74,0x2c7824f1d303a70320063101322904324076023c627242818746139a16740e60511093a04440a3813f0bd404e80410acd178a2adc8da91a2230e46088bf917702600a1c64181a823b647788f48a2220ec47ec84290c921aa47fc843000801ce0014236807f14223f1c8f709911f60266407a11eb23ce0290412001523d847c48438d2f0fb84750246902b⟩,
⟨153,0xd63e7441f00f107083601920ba054821c082020,33,0x51c1482292481e8ece1d183a648248e7817282e4838a0e311c5e2e345cf8e3a0fb847a48f611f120ec47ec84290d523fe42187e391ee210e3ec081591d4⟩,
⟨130,0xf804c021c082020,60,0x13063fb86218c4618763a8c61a8ecd1d9c3a648248dfa1cf046b48cf8b94172407085d58ba8175a38c47178b8d12462ec04988099225c4570641881012b0020883b11fb210a42a88ff9086000a3f1c8f709911f60266407a11eb23ce0290412001523d847c48438d2f0fb835ec8ea102b⟩,
⟨21,0x7c026010e041,20,0x12b415642aa8460010403d0052007f104800548ef11e923d847c48438d2f0fb840ac6bd91d4⟩,
⟨127,0x1b2206803241600a9050024410c060,6,0x5f0094e184244cc52f902b⟩,
⟨127,0x3757b4ed9103c419209804882180c0041,57,0x70d1d601c504c28ed00b44273401b0511046e09e009d01740d58174803f8fc723dc43248b3116b2368298c8ce8a5f08da1d4022f843223b447644c881c20008248c49810aa23fe33586600a611e9632a88ef11e923d847c44cc91eb23ce34bc3ee11d814ca0adc8ea102b⟩,
⟨130,0xd9165dc2300c004c0158092019,3,0x9b413c82b7⟩,
⟨127,0xdd5ed3b6440f104c02180c0041,75,0x21d46d68e9c11003f403200a4101080bbc7f706480ec007d84b7844d06080ff0262849100421f98288821c041e02801c40275067201fc7d80824010406ac0e100e703682664002099123b647ac8f38d2f0fb8427485510d523fe460c8ce8a5f23022984236845f086447688ec89231260478c3a3075023bc3d2c8ec0a6523d247b08f8902b1af6475024682b7⟩,
⟨127,0x7c03c4130041,52,0x1f6124400003bf03d00f8047084540e2830241a105bf04ea09e01430fc704e4245c48e007f20ec47ec84290aa23fe42188f711eb23ce34bc3ee0a6422b6298c236893008be477821911e923d847c484391da23b247605328015091a35ec15b91d4⟩,
⟨164,0xd916b1c3c019a08003f41c20d806a0324174091,3,0x332466691d4⟩,
⟨21,0x3e0130041,68,0x98a25bc01088d50fcc08701a500a004ea0ce40520824201c020880e01ab0384039c0da0a49133200104c887d50f982930233850b0d7027c403f892323b4117c49807501e9647642369142233a47602190a6214be299400a90d5215442748ff9086144447b88f591e71a5e1f708ed91de23d247b08f890871af6475015b902b⟩,
⟨127,0x33759770f004001c20de06c0340132060,6,0x69f0d95130a25bc8ea0d7b⟩,
⟨244,0x6b232ee1e008804001c20df06c035c19209903000c0040011,19,0x22004ba83a8015c34f045504e01b2a3fb86e211de23d247b08f391e123b4476400211d4⟩,
⟨304,0x1e008003841b00d50680274132060,3,0x26106d40d3c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨244,0x32ee1e008003e01a00c90300104040011,35,0x24f40530984099a34f82628d950260401c07a007f23b6357800a909d216e47fc84311ee000826648f591e723c20e203a811de23b447648f491ec23e2421c8ea102b⟩,
⟨372,0x34dd9770f084401c20d804c80c0040011,18,0x2e90d3604ec34e0105114411a246887a5875023bc47688ec83bd1af640ac15b91d4⟩,
⟨244,0xcbb83e019206002080e0040011,41,0x631017205a8455088013e23eb47d58fb011aa03d00ba0a4c0a280e203ee075023bc47a48f611f11abc005451391fb2108427486a91ff210c47b80020999210e47ac8f391e123b447648ea102b⟩,
⟨372,0x197707c03841a20c902080e0040010,54,0x7760b7e1478292448211390faa24505af0a460a2834fc5328d361cb6142c7f505e7067205644f88fad1f5633347d807dc23b63d2c49189301abc41f451391fb210843548ff908623dc47ac8f391e123b4476419e801523bc47a48f611f1210e47508158d7b⟩,
⟨424,0x6d3b643a6e07903601a00c90548280132010,6,0x5b383171cb63538245902b⟩,
⟨477,0x6c8b2ee10007903a01a00c9050026410e060,23,0x4c08038d9515262a3c89f0acb170647788f491ec23e226648f591e7233e35146af11e123b4476481591d4⟩,
⟨477,0x364597708003c81d00d006482640c0010,35,0x37547c78f8c12d430545fa0c1f22f445cc89c833914c4297c53281dd1308476c7a59141233e35146af033d133247ac8f391e123b447648ef11e923d847c481591d4⟩,
⟨244,0x65dc1f00c90300104070020,31,0x144435601dd1f8e05640d40174067a03d03ee075023bc47a48f611f11abc00548fd907d210842188f70999210e47ac8f391e123b4476481591d4⟩,
⟨372,0x337597711403c81c20d805d02e0132088,6,0x69c0bf9228435ec81591d4⟩,
⟨591,0x32ee0f80708324082039,40,0x12082afc48a080e15562ea0531117d22ec45680ba0e5b1848174839c85f50e741f7042d8f4b124624c08ef11e923d847c46af0015210e47ec83e908423dc47ac8f391e123b447648ea102b⟩,
⟨645,0x32ee0f806482a40c0041,83,0x3dac5c50ed71b2a31586808ce71f622ba07710eec18043a382dd8f971be8190055f8b4702d43050482088013e245a48a0914c176a245089e913a1f563ec05b08b5f16a82d788bf917703500c5c69b0e5b1848353831207dc0916216c491893023c61d183a80f4b1abc005483e8a2723f642108ff908623dc00102b6836501e8093c4cc91eb23ce47848ed11d923bc47a48f611f1210e47506bd902b⟩,
⟨244,0x197707c03240c0041,53,0x15b02d23a285b386310ca612603bc0d5204e819c434f866e148240f481f01dd1f603f1c3560159050a0d942b680f4049e266400207dc0e8c1d408ef0f4b23d247b08f891e01abc0054843907d210847fc84311ee23d6479c8f091da23b240ac24691d4⟩,
⟨347,0x36459d108804001fe0fd07903c419209904482180fc06101d00c0052020,25,0x10071fde356844e88aa110008241d483780672307c14311db23bc47a48f611f11f8e47b88f591e723c22994531102b⟩,
⟨477,0x1b22ce884402000fd07903c41920ba050826411008603f0184074029,28,0x200e3e746ad08aa182e22001d588d507520de0649833223bc47a48f611f11abc3f1c8f711eb23ce47848bd0a5f2284298881591d4⟩,
⟨347,0xcbb84001fa0f8064826410c07e03080c0052020,50,0x7d18ed0209224507c60904200e349c60b8c151f663bb06a90bf417f207740ad917a227246d05310a5f14c63d2c3a80923126047788f491ec23e2357883e9084213a47fc7e38d78134e421c524908623dc47ac8f391e123b447648ea102b⟩,
⟨477,0x1b22cbb88c42000fd07a03a01a00c905e0280132087,32,0x15f030f048a0c2d1b522e206ce0904200e36548e38a93151e3514491893023bc47a48f611f11abc47ac8f391e123b44764565913e229244b88ea102b⟩,
⟨591,0x65dc1f00d606482e4150041,62,0x6c00eba098a41240968aae110024506780904200e476c49189301abc42dc0028acb1a1207745c2107d21083ecc7760d5214923cfc79d015b0f9c293028a10d523fe142435607500aa447782fa85d223d247b08f887dc210c3f1c6bc09a701e847b88f591e723c247688ec8015210e35ec8ea102b⟩,
⟨477,0x32ee0f806482e4150041,62,0x7f38d810f9e36547f50dc3238c2d105c2917b22f4305c3148b47178e403812781dd17083ecc7760d521e7e3ce86af107d21083f1c6bc09a714922b2c0ad87ce1498145086a91ff0a1217d484311ee23d6479c8f086ac0fb81d402e911da23b215488ef11e923d847c484380f4002a35ec8ea102b⟩,
⟨591,0x337597707f83d81e40f107403601ae0d006482e0132087,16,0x1b2a370c6808b8517e045ec8bd113e182e2e10565900e178e2d1c8ea102b⟩,
⟨645,0x65dc1f00d706482a0142041,60,0x1ea82b088e5117f17e033906c00da21a0213140968eec11003ecc7d6024f0c522d1c8ed8d5e20fa421085b8fc71af0269c52480051596056c3e70a4c0a2843548ff85090bea42188f711eb23ce478435607dc0ea017488ed11d90aa447788f491ec23e2421c07a001503ba35ec8ea102b⟩,
⟨728,0xd6465dc28011e08e03fc1fa0f106883240c205702080e0060005,27,0x1920318850307d613b01ff0491025a22a838c88801f5c3ecc7d607dc0ea0479c8f091da23b215488ef11e923d812346bd91d4⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨728,0x32ee0f806b0324150041,62,0x7638fea17fe41583e78eec16fe41246ad0ce4227c2ab87690b8405b024506818904200e248c4980d5e20fa421085b90ba1f8e35e04d38a49000a2b2c0ad87ce1498145086a91ff0a1217d484311ee23d6479c8f086ac0fb81d402e911da23b215488ef11e923d847c484380f4002a077481591d4⟩,
⟨347,0x197707c0324150041,84,0x7d80c1036d82fd19ce1ff84e884ec1b4434042b704e01b2a37f42c90dc312863e5c60a08aa0e323484561113a22fa3eb87d988d50cee2a285fa0bf9049e0a143148b47178e403816c01dd02742b2c002815b14921f3852605140a1217d435605d20fb83d2c3a80d5e20fa421086490d521e247fc843055223bc47a48f611f11f8e35e04d380f4002a47b88f591e723c247688ec9087091a47506bd902b⟩,
⟨244,0xcbb83e0192041,66,0x20683eb17e010d468084ec098a12443e7812d11543fa844007140e723bb07d70fac101a0ee40028b3317082a6c5268d4f1c7430906a7062402b63f1c6bc0552133e269c07a10d5217442dc8ff908623dc47ac83e8d5e23ce42108f091da0ea03d2c8ec87dc23b647788f491ec23e2421c00a885b091a35ec81591d4⟩,
⟨347,0x1af408e04401f00d906703301920610280104040011,18,0x570389097a1d4409691e1110422b06af0d60210e00540028a6523b003d08ea102b⟩,
⟨175,0xd64674023811007883441920a80308104022005,18,0x25e812d015e22008f38f4706b41a943a888d51f58320c2a80cce23bc47a48f611d4⟩,
⟨175,0x1f00f106883240c2041,38,0x44000b80bd4479c2e911e1015e0ee40ad89230a66441485b909d23fe0e78843033a0aa032286670fae1f583ec846a91de23d247b08f8908710b6001453291d801e8269c8ea102b⟩,
⟨347,0x1a6ecbb04401200610268104052020,9,0x276008217a819d000514ca476015b91d4⟩,
⟨477,0x19d111883e01e20d80680264122087,10,0x57c0c9319842bfc8f491ec23e2421c8a2102b⟩,
⟨591,0x19d107c03c41d00d806482a00c2041,48,0x18de35f00f08d01179016886a10ce4168c273414483ba018617a819d0c8303ba45108f710c9170847ac09d05f523fe41f48fd91e70ba41f4884211e123d247b08f8908715960054004000514ca476007a00af1af640ac15b91d4⟩,
⟨645,0x6f5f6459d007883a01b00c905b024010e07003080c0052011,4,0x23ce0ee81b691d4⟩,
⟨645,0xce803e01e20e806c032412006102080c0052020,31,0x479c8f5882220ec2e1067202851a02131801e02760bea421c42d800514ca47604cf8015015e476819d00f4213a43548ff9086191440ac8ea02b7⟩,
⟨645,0x1f00f107403601920a80480184082020,33,0xb8419c802f883b03a023d6479c2ea0285216e47fc84306a5067432288f491ec23e2005442d800514ca476007a00af23b41d444918931049e421c81591d4⟩,
⟨728,0x19d007883a01b00d00648264122087,10,0x53b0cc01a8a0cf81de8acb1e9840ac6bd91d4⟩,
⟨591,0x7c03c41d00d806482a00c2041,10,0x142856305b0093c00a8a6523b003d005791d4⟩,
⟨591,0x3e01e20d806482a00c2041,38,0x7e20a82103633202d1033e067415b8064813a0bea43243540f470ba847fc8f3908823d647e082487511e98413c7e10fc61f802790127885b000a2b2c53291d801e8005405791d4⟩,
⟨645,0x3757a6c07f83f41e20d006482641220870408104052020,34,0x2d106f20adc13fc4f2107420e641c876991641708473c8e511b514ec2a0819f0cc8077a1f7056585f5027400142f207511e8e3d308f090c923fe40ac6bd91d4⟩,
⟨591,0x1f00f106482a00c2041,53,0x28a0c6a1c6405f83b210100d6806180c906740a1452487ce1344287086a90c9213a14244918f4723fe179009d05f50ea224c47a610860ba815a48f088191ab635746af024f0fb847a48f611f1210e216c0028a6523b003d04cf8015015e0adc8ea102b⟩,
⟨645,0xdd5e9b33a01f007883a01a00b00308104070011,14,0x52487ce1da60d7028487dc0aa643548ff8f471e980e243a891d4⟩,
⟨863,0x67401f00f106482400c2041,34,0x5c986f20e2e1c681429162153c38c88ab8f470bb239486ad8d5d1abc0ee4843033a1914421c5658a6523b003d04d380af0c48353800a8e56049e3d3081591d4⟩,
⟨863,0x33a00f807883240c2041,23,0x203019f0aee19660ef41af8f4c23d847c4843885b14ca476007a09a7015e353800a8e56049e40ac6bd91d4⟩,
⟨175,0xf807883240c2041,21,0xc8403ba353c5db8d5e23c20d7c72b024f015e1f708f491ec23e2421c00a8a6523b003d081591d4⟩,
⟨591,0x35e59d007903a01b00d0064826410e010,10,0x4828a93122844f819a0ab715960cf88ea102b⟩,
⟨820,0x1af211883601a00a004c8244110087,6,0x482891415262be089f11d4⟩,
⟨820,0x6c835e59a208e03f41d20d00648280132087030815808200c,20,0x192045187c70f95227430482630b6a178e4038162890522ee45fc19a081910b63228565902b⟩,
⟨591,0x1b20d36050025011c07e83401920ba04c821c0c2041,46,0x281865209d816302710718151e2a1c89d8d0314ec23d048a08f50668018c121056e13c8093c56585690fb8476849289310d501d442fa813a0ba647887a38c8d067c47841de89a7191441e840c885b000a40ac6bd91d4⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨175,0x7c03240c2041,83,0x273c5df0bc713a227b04f2100b05f216146ce03080b18190432906480a0613b08a304c6097a44f089d11ca025a2d8c64908ac11043bb038c8ccc199633401278a490f9c293028485f513441aa02e98c8d124a478819f07511262476886a90c9216e3d1c2b491e1141047fc8f38aff077a284c84411eb1032322883d0a26141835e050100af133e269c3ee001510b6001453291d801e847508158d7b⟩,
⟨591,0x1f00d10648300122060,3,0x26306670ccd⟩,
⟨424,0x3e01e00d00648280082010,17,0x1a823f6056483b108523dc47ac3dc11e923d847c4843801510b6264405791d4⟩,
⟨424,0x19d007c0324122041,39,0x16882c2881b21922e108ff8a82211033208fc06a81e8e413c8f38fc21f8027908f582d81634058c0d4024f067c0ef43ee108710b62b2c53291d801e800544c880af1e981d4481591d4⟩,
⟨820,0x67401f00f30788324140041,32,0x73447188e5913a22722fd038d0b4a0e30206c41111e723d641d883a107320e41f70843885b159629948ec0015132202bc19d00f4210c32280d411d4⟩,
⟨558,0x6f5f4d80b60540104074030010007c022005,7,0x8b813b013a0ba81f7015b91d4⟩,
⟨863,0x67401f00f10680324140041,49,0x3b8182e401c7e3899923d6479c1170a4c0a1813885a606a50e742a4c5478bf41a6c3508545113e17080cd03ee11e923d847c48438005159629948ec0015132202bc8ed0f4c0ea20d9819d00f421aa47fc8430c8a035040ac6bd91d4⟩,
⟨863,0x33a00f80788340192041,47,0x340467204c60e2e00f00b102760bea175060803891e8e3f208fd915c23ce284c5c211eb129426584cb8d4806be421c0028acb14ca476000a8991015e47687a6075106cc0ce807a109d21aa47fc8430c8a0350475015b902b⟩,
⟨863,0x19d007c0340192041,24,0x17ee204072d91fb02b242146a411eb0f921f283dc035f210e216c5658a6523b003d000a8991015e32280d411d4⟩,
⟨888,0x35379d007c0324140041,43,0x49026688e1097a24500570b541cb635381c888aa110005645010fad1f563ec08fd899920ec42148f591f1210e00540028a6523b002bc4988366067403d084e90b723fe421864501a811aa0d7c8ea102b⟩,
⟨820,0x19d007c0324140041,31,0x2d7c729035a06683ec01c48f470f70479c1bc1087002a216c53291d8132202bc7a6075106cc0ce807a109d23fe421864501a811aa0d7c81591d4⟩,
⟨424,0xce803e0192041,54,0x6818bf011e834940920a9b1a9c138825e84dc0bb20d6805700b707123d1c456088223ce3eb87d60fb223d624804c609971a900cd046a835f216e42748ff8366210c0ce864501a80ea224c47a607dc210e00145658a6523b003d000a8991015e35ec8ea102b⟩,
⟨153,0xf806482a4142041,61,0xa4914701f542858a2f1f623fa81b107391dd82e045588a02176a2de04080e5b013235383ee085b159629948ec00f4132247ec83e908421aa47fc84311ee0ada0e203a7033d23bc47a48f611f1228845648be11411af834f069f0c83192826648f591e723c206a084380af002a47508158d7b⟩,
⟨153,0x7c0324142041,25,0xb841f60056404c91441af8320c69e0d3e1928005453291d801e841f4842099923d6479c8f081a8210e02bc8158d7b⟩,
⟨196,0x7c0324150041,56,0x94829301bb0130136c35f080380c40e2817a819d0c8315262a3c8cf8d4203ba451089f0d45170817d47e38fb00ba405643ee11e923d847c40028acb14ca476007a0015132241f48420999210e02bc86490d523fe42188f711eb23ce47840d40099091a40ac6bd91d4⟩,
⟨477,0x6c8b58e14c06601f40e2056028013408800c,6,0x470888c09640b5844a848d⟩,
⟨820,0x6eaf5399d113f06a01d00e506602e015208804381f009e04802080c0058011,17,0x63106d412b031d0a3c145e168838a0eec180416ec6fa11e923fe189024691d4⟩,
⟨153,0x3e0192041,63,0x12c816b0923112624104de8abf066807740b5008411543fa850107f0067422007d68fb011aa3050403917f22ee24503690ab1156e2ed45fb8b5f16a8396c6a700c4013243ac8ff9086133247b88f5907d23f6479c84211e1035026440578acb000a29948ec00f410b647b08f89087002a123481591d4⟩,
⟨175,0x358f9d111487381fa0f806f033c1980ca06403181620a904c821c0e20500268110060011,40,0x20a422887ea89bd1d4e3bb044988a5115a078c16b030f062412c00fc026101a809dc4f0882423c247b08f8800823f64214843909d21c243ac8ff908623dc284404200051228475024682b7⟩,
⟨196,0x358e23007e83e01bc0d8067833018c0b1050021c0e20500268110082011,38,0x26302be1b5a24f44c380eb149823841b3027f12624768057913c16bc026483b1087216e47fc84311ee231646881de8fcf2304267c1c88d78002a05645088084000a24508ea102b⟩,
⟨175,0x1ac711803f41f00de06c033c1980c6058821c0e20500268110082011,18,0x8a100af1a70352006200992316320c1de8fcf23040e446bc001502b228446bd902b⟩,
⟨196,0x11007c014009a04502080c0022005,12,0x23c20d9841201fe031a01c08f611f1210e026404211d4⟩,
⟨175,0x6b1c4600f806f036019e0cc06302c410e0710280134082011,15,0x290405781dd1228421c875808401880e4484e91ff210c47b800291d4⟩,
⟨244,0x8c01e40e807083601740b00548264110087,9,0x113f1a70455c5af0aa0153635386bd902b⟩,
⟨424,0x6a682200f806c02400e2041,10,0x15a87b823ce1f708438a11133e005415b91d4⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨175,0xd6388c01f00e806c034419808804381c4082011,37,0x2d2095c12c84918904179202bc0620084110006a048a00f41fd6321c0ac8d78072228448f880150132001446a9076210e427487591ff210c47b88c78c83077a123481591d4⟩,
⟨424,0x1bd707c02a00a00410180044018005,11,0x7f81b3006702dc47b08f890870132427486491d4⟩,
⟨820,0x8c01e40f107403601a20cc064031c1600a904c8240110087,15,0x40146818bc922b62fc06430c05180c03d06a7118f19062d305cc102b⟩,
⟨424,0xdeb83e01500500208044018005,13,0x38f0ea206a00e087dc23d247b08f890870132320c1de91d4⟩,
⟨863,0x1ac7ce803e0198061028013408202e016004401e005,37,0x2d310bc270887309ac06020ac002f020e02f812f43a88931144447ec84290e121d6021009690b723fe42188f70277031a20907a3863719060ef48f611f1210e026415b91d4⟩,
⟨820,0x1ac711803e01d00d806883301100870268104062011,68,0xda61c504708e09172800b852489cd027a09803e7020e1230148025384a5094c0e201af81f70036063413b88241e8e32184cb863701e80cd01be837f0da41f708f491ec23e202648fd9085213a433486a90e1231e15b45af0aad1a9c28080578c83077a41d88438015035002108ff908623dc2354002848d1af60adc8ea102b⟩,
⟨175,0xd6388c01f00e806c03441980880438134082011,45,0x82606b23bb00590b46097a2fc01ce812d017c265c4918b7c126247688f0882401760cd02b68b5e155a35380d400840fb847b08f880150132001446a9076210e427485b91ff210c320c1de8a02015e47b88ea102b⟩,
⟨820,0x35341100640140082011,8,0x4160d9813b91e1104c479c8ea02b7⟩,
⟨857,0x6b1f5360f8068826409c04c,7,0x35e07eb8862115422008f89087⟩,
⟨888,0x1ac7ce808c01f00e806c03441100870260124082011,48,0x1dd821a45a307ce0f9a2fc07f5035e108c02f85568fd7132e353850100f4071e0e4436900bc0fb847a48f6000520ec42dc8828c83077a22008f88359066842748ff908623dc235404c801523b41d441b309231262421c8ea102b⟩,
⟨928,0x35e9ac7cd103e01d00e006c02a412c0880438104040011,17,0xbf0155a02f86bc0997000a41d884390b723fe42188f70c83077a353800a91d4⟩,
⟨888,0xd63e7404600f807403601a20880438130082011,42,0x4bc8a4c120809fc48a0b7c1a9003d04d383a0168a1388057035a07123d1c412037812460d983a8893123b447b0002907619060ef444011f1210e0d6419a109d23fe42188f708d5013200548ea102b⟩,
⟨936,0x358e0f8068833c19a099,3,0x35e07eb0fd7⟩,
⟨952,0xdebe9bb3a227e030813c0980410180080022008,11,0x1c6438d0867093a12b010487dc213a43548ea048d⟩,
⟨954,0x6b1f3a227e11803e01d00e006c022010e04f0260104040011,51,0x2dc86c28a4909c01f381d004fc168c1c68776071910ce248c256049a094e1d241c4037d07702d7871d0aad1af0265c8ef11e920ec43548ff908623dc320c6a701c10fb80ef4002801504ee20908f091ec23e2421c04c902b1af6475024682b7⟩,
⟨954,0x6b1f3a227e11803e01d00d8044021c0a004f0260104040011,34,0x38c871a10ce127425602da03fc023c36900f4077447a400a9076213a43548ff908623dc320c0e087dc077a001413b882423c247b08f890870132475024682b7⟩,
⟨1004,0x37afb4ed916b1c4fc1a807402a411008702b013008203b,17,0x9bd02ec2aac38d0eec0e32219c47084ac094e12943a4800523dc47502468d7b⟩,
⟨888,0x6b1c4600f807403601a20880438130082011,66,0x6150c4e1a0625786be100d20383718524897f0faa1f5c52600d807d821645010914228e4504556913a133234fc5af8b6116bc155c1b185500ada0ee87f503a81a9c20900e091e106f00d6444007dc23bc47a48f611f1002a001483b11fb210a421c88991a219060ef419a109d23fe42188f708d5013240ac6bd91d4⟩,
⟨954,0x358f9d111803e01d00d8044021c0a004f0268104074011,32,0x140405a8556863116bc0c082b681f803fc0e208f49076213a320c1de8d4e035002108ff908623dc001400a8277104847848f611f1210e026481582b7⟩,
⟨1004,0x358f9d1ca408c01f00e806c02e81520a004c822010e05a0278134092008,22,0x4db01a504c6238442c8a0212282ab469f8b5e20ec421c87091ff210c47b86a711e1031a00148ea102b⟩,
⟨954,0x358f9d111803e01d80e806c022010e0500278134082011,54,0x82e8a49139a1f381070997153403d05260a020da413f00ff81fe0ada0fb08ec04a70ea01d2432383ba0036063413b882423c21f708ef11e923d847c404c907623f64214843909d21aa438464183bd1a9c06a004211ff210c47b8002801523a812346bd82b7⟩,
⟨928,0x1ac7ce803e01d00e006c022010e0500278134082011,34,0x31604ec06fa0dfc1a300ae097a2d18206812d0740265c00a909d216e42e80d4008423fe42188f7000523b41d448ea91e923d847c41b309231262421c8ea102b⟩,
⟨175,0x358e23007c03a01b00d1044021c082011,36,0xc6420900b500b9017628083690b7c01e80e801b30751077422a844d83a8035002bc042037823d847c400a800520ec421c64183bd066842748ff908623dc235404c91d4⟩,
⟨888,0x6b1c1f00d1044821c082011,28,0x40e12f41ac86a5010202101b307510350070456502860fb847a48f611f1210e005400283bd066842748ff908623dc235404c91d4⟩,
⟨928,0x19d008803e015004f02080a0022005,13,0xbc10481a942ea11e923d847c48438099077a1d441b311d4⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨954,0x358f9d011803e01b00d10438130082011,56,0x10f044ac4de89e80fae293089d02d0019e020413f8b5e0c6412f44120fda1a9002e405700bc1af00e4473709f807400d983a8908a23d841d88fd90852304461c8e503bd0192279005783782192001444011f1210e0d6419a109d23fe42188f708d50132005481591d4⟩,
⟨1004,0xd376744220071028013c09204101d0080022005,5,0x2da03fe164413b82b7⟩,
⟨1096,0x358e23007c03601a20870260104074011,61,0xc2a189c340c6be095e228c44fc8068dc6203844e889c897f16bc15b41f60a490faa1f5c52600d823d247ec88991a2190627904400359066842748ff908611aa20908f08d4e133e0e444fc1076211435e073701c1077402643ee03bd23d847c400280af06f0421484391ee002a40ac6bd91d4⟩,
⟨954,0x1ac711803e01b00d10438130082011,63,0x30a86270d031af825788a3113f201a371880e113a227229244bf8b5e0faa1f5c526056d0948127438d071910ce12b02240d780722267c73709f81a9c07041dd0fea075022003ee108a23d847c400a8005210a41d884390d52344320c1de8334213a47fc84311ee11aa02640578378205635ec24691d4⟩,
⟨1096,0x1ac7ce883e016c071034015809a04701f00ec070005,17,0x1a5136c238436a04a7094a43348ff908623dc1c508f491ec23e2421c2468d7b⟩,
⟨196,0x1ac7ce888c01f00d8068821c082011,63,0x28f03ea89e61fac1a4434788aa115a0c301810631089018e838a0eec03c644f05af0801062415b4130801b03f0014805d8277104847848f491ec23e200208709113066802644f2016a1af039b8842801501880e444fc01a8010841d8843908a015e0de01dd109d23fe42188f708d5000a475081582b7⟩,
⟨175,0xd6388c01f00d8068821c082011,49,0x965168a24f47f584e206a822a818003020c642930412027f017616446a403660ea203106bc016a0722267c73709f8035002101dd00af0fb842288f611f1002a00148429076210e42dc1de8334213a47fc84311ee11aa02641bc11d4⟩,
⟨196,0x1bd7d646a6f4d81f007883a01c006102c014008203a014007c022005,15,0x27a00678ec7149818c845500b2016002b82ec83890fb842741b211d4⟩,
⟨508,0x6b1f3a01f007c03a01b20d10268104022005,36,0x1fae0d7c455037d06fe07dc0fe00bb04ee206006204bd0ea247c419a109d0132247c1b20d781ad6421c00a812d132242dc31201a8010847fc84311ee11aa0adc81591d4⟩,
⟨508,0xd6388c01f00d10438134082011,65,0x6d30e282d180f00b9411c2129425309cd10020c48017038804ca09800fb801b22b604f405d818d04ee2a8040c0e3a23c207f04fc0d4e0350021084511e923d847c4004000520ec47ec842909d219a43848da8c83077a0de04cf8d780a660d9046a89911ad60054843891f015e44148ff908623dc123415b902b⟩,
⟨852,0x358f9d113f08c01f00ec06c83341100870278130082011,56,0x4dc41644e6904920ba29245208ec60f9c1f3452605200e341c6443384ac07100ee013b8aa013f0353840c0e3a038247843ee108a23d247b08f88099000a41d88fd908521aa43848ff908623dc46d464183bd123e267c1b209911af035ac843801523a8123415b902b⟩,
⟨863,0x6b1f3a023008003fc1fa0f807883b01d00b8054822010e0580278124040011,24,0x4dc41644e6904920ba2a6855006d2017809dc002907623f64214843909d21c247fc84311ee19060ef48ea02b7⟩,
⟨863,0xd63e74046010007f83f41f00f107602e015208804381c00b00500278104040011,26,0x7590656153402e42ec83891e8e20901af89f80c4842288f611f10132001483b1087213a47fc84311ee19060ef43a891d4⟩,
⟨103,0x6b1c4600f8068821c082011,51,0x53810583a00d4a019c1af8d521dd829244348a410f9c1f34526035e0ea20d507f50fdd07500d6444001fc124614cc6bc0364133e35ac4c8891f015e0de019a03bd23d247b08f89087002a026400288d5213a432488291ff210c47b88ea102b⟩,
⟨175,0x1b4ed90ea682500c806002a0074005,3,0x5fc41311e7⟩,
⟨508,0x6eaf5379d007c03c41c00ce066028012208703081600a0041,39,0x30f873d0c29165c451849e913d227844e829a0a871b443bb05248a410f9e1f383e6853e220a3d305630fea0aa613c425e88aa1a021318096888023e2421c00290b723fe476800a91d4⟩,
⟨852,0x1ac7ce803e01a20a8050024410e041,80,0x1c182ba84f609e41bec2f4417c8585194030f874e0e22061016303208ce616141948324113a2272337c5488503150e2d186a904ec1dd81c6428487cf149817d48f109a20d5017507a38918123e07f068084c6097a04b44550880015e154c7f50997198c33546698cd602b21f708f88099000a235483b11fb210a421c85b90c921aa47fc84311ee23b43d304988751158c005481591d4⟩,
⟨863,0xdebed3b64208003e81c40d00500278134092005,6,0x45989b91178068844a9113⟩,
⟨888,0x358fa9bce808c01f00d8068833010e041,70,0x51e07290c5a3bb02c48b930b44300445987f51c0026e44de81a511e42d98520835f056020904550fea0cb41b3866a016a0d643e1c1bc82841af0280854d8af5192c2d7c5af07dc0132001446a907623f642148ff908623dc45dc7a6075123aa47a48f6092312622b186a70354067447648ed033e00ce005444011f1210e475015b902b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨888,0x1ac7d4de7404600f8068833010e041,18,0xfe0cd51af035ac4c8891f06f0421c46a908623dc0cf800a833a23b24768033902b⟩,
⟨952,0x358e0f80688334132091,3,0x35e06690cd3⟩,
⟨800,0xd63e7404600f8078034410e041,40,0x1dd80c8051e0c6c22781f503ea8fea16be2d781ba80f419a835a83670d7814041f7083b1087210c47b85630d4e1e8e3d302e591e706f00ee03120354067c005419d11d923b4019c8ea102b⟩,
⟨885,0x8743b019a0cc03e01c00d906402e816e0a90500264122087,8,0x1f4e3e7c6818aed150e2b186bd902b⟩,
⟨954,0xd7a6b1f3441d80cc03e01c00d906a03201700a004c822010e05d,9,0xd01098c2fbc2698b4711e43e9c4cb91d4⟩,
⟨800,0x6b1f3a023007c034410e041,56,0x9c42d142798bef11c2342c48003ba0a6e14d43e78eec06ea154c8a0891f155a455c7f5099716b82bd47370b2b19aa335819005cb23ce0de01dc0d4e0c480d50563033a1246476419f09311e98476800a809911aa421483b1087220a47fc84311ee2326019c8ea102b⟩,
⟨888,0x3757b22d6389f84cc20d0cc03801b20d506602e014009904402000c205a0278134092037,15,0x1ca051e03f3111010343fa08b017de23846858900220a47fc48f91d4⟩,
⟨888,0xd6388c01f00f106c83441740a9050024410e041,62,0x4590a3c11760f7844580eb11e40de0856848f09ca248c29404b509581f3c51587141dd80dd48a08aad22ae2d707370b2b1a9c47a446a908520ec44148c98ac6198c3fa84550cd5031a20908f60099025a22001dc001523ce478419011f1210e265c66b0005216e47fc84311ee123e4750246902b⟩,
⟨954,0x19d10a403e01900a8030816009a005,11,0x9e802a05d213bc47a441211e123d847c484382b7⟩,
⟨888,0x358e23007c03c41b20d1050024410e041,51,0x29245a087ce1dd82b94824852819b0314c57f055b1b1a12e06c48d8b1d220de05ae07dc11aa41d88828cc6115433548b11157165642146a703ba123e265c66b08800770479c8f091f1210e0c8087091ff210c47b80028099002a47506bd848d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<70 then (if page<35 then (if page<17 then (if page<8 then (if page<4 then (if page<2 then (if page<1 then 0x7c00f401e003b007400e401c0037006c00d401a0602006600c80188030005e00b8016802c005600a811000290050009c01300250048008c01100210040007c00f001d0038006c00d00190030005c00b0014002600480088010001e0038006800c001600280048008000e00180028004000600080008000 else 0xfa01f003d81a800f401e403c007700ec01d403a007300e401c4038006f00dc01b4036006b00d401a4034006600ca0190031806200c2018002f805e00ba017002d805a00b2016002b805600aa0150029805200a20140111804f009c0134026004b009401240240047008c0114022004300840104020003f) else (if page<3 then 0x74002f805e83ec017802ec05d00b9017002dc05b00b5016802cc05900b10160031005700ad045c02b005580aa015202a005380a60146028805080a0013e027804e809c0136026804c0097012c025404a0093012402440480591011e0238046808c011602280448088010e0218042808401060204040007e else 0x202040007f80fe01fa03f007d80fa01f203e02cc80f601ea03cc07900f101e003bc07700ed01d803ac07500e901d0039c07300e501c8038c07100e101c0037c06f00dd01b8036c06d00d901ae035806a80d401a6034806880d0019e033806600cb0194032406400c7018c031406180c20182058806000bf)) else (if page<6 then (if page<5 then 0x28405040a0013f027c04f409e013b027404e409c0137026c04d409a0133026404c4097812e025a04b0095812a025204a00938126024a04900918122024215cc090011f023c047408e011b2402046808c0117022c045408a011302240444088010f021c0434086010b021404240840107020c04140818102 else 0x30e06180c28184030606080c08247015e06000bf817e02fa05f00bd817a02f205e00bb017502e605c80b8817002de05b80b6816c02d605a80b4816802ce05980b2816402c205800af815e02ba05700ad015802ae05580aa815402a605480a8014f029c05340a6014a02920f140a40147028c05140a20143) else (if page<7 then 0x38e07180e281c4038607080e081bf037c06f40de01bb037406e40dc01b7036c06d40da01b3036406c40d801af035c06b40d601ab035406a40d381a6077406940d201a3034406840d0019f033c06740ce019b033406640cc0197032c0d7c0ca8194032606480c88190031e06380c6818c031606280c48188 else 0x410081c10302050408080c1010201040007fc0ff01fd03f607e80fc81f803ee07d80fa81f403e607c80f881f003de07b80f681ec03d607a80f481e803ce07980f281e403c607880f081e003be07780ee01db03b40764255023103ae07580ea81d403a607480e881d0039e07380e681cc039607280e481c8))) else (if page<12 then (if page<10 then (if page<9 then 0x49c0934126024b049409241240246048a091012182420482090011f023d047808ec11d0239047008dc11b0235046808cc1190230045e08b4116022b045408a41140227044c089411202220442087c10f021d0438086c10d02190430085c10b02150428084c10902110420083c107020d0418082c1050209 else 0x5280a4c149029105200a3c147028d05180a2c145028905100a1c143028305040a04140027e04fa09f013d827a04f209e013b827604ea09cc139027104e009bc137026d04d809ac135026904d0099c133026504c8098c131026104c0097c12f025d04b8096c12d025904b0095812a825404a609481288250) else (if page<11 then 0x5a80b4c16902d105a00b3c16702cd05980b2c16502c905900b1c16302c505880b0c16102c105800afc15f02bd05780aec15d02b905700adc15b02b505680acc15902b105600abc15702ad05580aac15502a905500a9c15302a505480a8c15102a105400a7c14f029d05380a6c14d029905300a5c14b0295 else 0x6280c4c189031106200c3c187030d06180c2c185030906100c1c183030506080c0c181030106000bfc17f02fd05f80bec17d02f905f00bdc17b02f505e80bcc17902f105e00bbc17702ed05d80bac17502e905d00b9c17302e505c80b8c17102e105c00b7c16f02dd05b80b6c16d02d905ae0b580ee82d5)) else (if page<14 then (if page<13 then 0x6ae0d581aa835306a20d401a7834e069a0d301a5834a06920d201a38346068a0d101a1834206820d0019f833e067a0cf019d833a06720ce019b8336066a0ccc199033106600cbc197032d06580cac195032906500c98193832506480c8c1910321086a0c7c18f031d06380c6c18d031906300c5c18b0315 else 0x50a0e681cc8397072c0e541ca039307240e441c8038f071c0e341c6038b07140e241c40387070c0e141c20383070407601c0838006fe0df81be837c06f60de81bb837606e80dcc1b9037106e00dbc1b7036d06d80dac1b5036906d00d9c1b3036506c80d8c1b1036106c00d781ae835c06b60e601ad0358) else (if page<15 then 0x7bc0f741ee03db07b40f641ec03d707ac0f541ea03d307a40f441e803cf079c0f341e603cb07940f241e403c7078c0f101e183c207820efc1df03bd07780eec1dc83b7076c0ed41da03b307640ec41d803af075c0eb41d603ab07540ea41d383a6074a0e901d183a207420e7c1cf039d0738019c1cd8334 else (if page<16 then 0x83e107820e841c0836106820c83c00830105c20b04150828104c20904110820103c207040d0818102c20504090810101c20304050808100c201040108000ffc1ff03fd07f80fec1fd03f907f00fdc1fb03f507e80fc81f883f007de0fb81f683eb07d40fa41f403e707cc0f941f203e307c40f841f003df else 0x8c41184230045f08bc117422e045b08b4116422c045508a8114c229045108a0113c227044d0898112c2250449088e11182228444088611082208440087e10f821e843c087610e821c8438086e10d821a0433086410c40668430085e10b8216842c085610a82148428084e10982128424084610882108420))))) else (if page<26 then (if page<21 then (if page<19 then (if page<18 then 0x940127c24f049d0938126c24d04990930125c24b04950928124c24904910920123c247048d0918122c082048a091212202438486090a121024184820902120023f847e08fa11f023d847a08f211e023b8476010411d423a047308e411c4238046f08dc11b4236046b08d411a4233846608ca11908610463 else 0x9c4138427004df09bc137426e04da09b2136026b84d609aa135026984d209a2134026784ce099a133026584ca0992132026384c6098a131026184c20982130025f84be097a12f025d84ba097212e025b84b6096a12d025984b2096212c025784ae095a12b025584a90950129c25304a50948128c25104a1) else (if page<20 then 0xa44029429085200a3e147828e851c0a36146828c85180a2e145828a85140a261448288050f0a1c1434286050b0a14142428405070a0c141428205030a04140428004fe09fa13f00ad84fb09f413e427c04f709ec13d427a04f309e413c427804ef09dc13b427604eb09d413a427404e709cc139427204e3 else 0xac8158c2b105610ac0157c2af055d0ab8156c2ad05590ab0155c2ab05550aa8154c2a905510aa0153c2a7054d0a98152c2a505490a90151c2a285440a8615082a085400a7e14f429e053b0a7414e429c05370a6c14d429a05330a6414c4298052f0a5c14b4296052b0a5414a429405270a4c14942920523)) else (if page<23 then (if page<22 then 0xb50169c2d305a50b48168c2d105a10b40167c2cf059d0b38166c2cd05980b2e16582ca85940b2616482c8058f0b1c16302c5858a0b10161c2c305850b08160c2c105810b0015fc2bf057d0af815ec2bd05790af015dc2bb05750ae848082b905710ae015bc2b7056d0ad815ac2b505690ad0159c2b30565 else 0xbd617a82f485e80bcc17942f185e20bc217802ef85de0bba17702ed85da0bb217602eb85d60baa17502e985d20ba217402e785ce0b9a17302e585ca0b9217202e385c60b8a17102e185c20b8217002df85be0b7a16f02dd05b90b7016dc2db05b50b6816cc2d905b10b6016bc2d705ad0b5816ac2d505a9) else (if page<24 then 0xc6018bc317062c0c5618a831486280c4e189831286240c461888310061f0c3a186c30d06190c30185c30b06150c28184c30906110c20183c307060d0c18182c30506090c10181c30306050c08180c30086000bfe17f82fe85fc0bf617e82fc85f80bee17d82fa85f40be617c82f885f00bde17b82f685ec else (if page<25 then 0x1b019c4338066f0cdc19b4336066b0cd419a433406670ccc199433186620cc2198032f865e0cba197032d865a0cb2196013a06560caa195032986520ca21940327864e0c9a1930325864a0c92192032386460c8a191032186420c82190031f863e0c7a18f031d863a0c7218e031b86360c6818cc3190631 else 0xd621ac035786ae0d5a1ab035586aa0d521aa035386a60d4a1a9035186a20d421a8034f869e0d3a1a7034d869a0d321a6034b86960d2a1a5034986910d201a3c347068d0d181a2c34506890d101a1c34306850d081a0c34106810d0019fc33f067d0cf819ec33d03790cf209fc33c06760cea19d03398672)))) else (if page<30 then (if page<28 then (if page<27 then 0xde21bc037786ee0dda1bb037586ea0dd21ba037386e60dca1b9037186e10dc01b7c36f06dd0db81b6c36d06d90db01b5c36b06d50da81b4c36906d10da01b3c36706cd0d981b2c36506c90d901b1c36306c50d881b0c36106c10d801afc35f06bd0d781aec35d06b90d701adc35b06b50d68179c35986b2 else 0xe601cbc397072d0e581cac39507290e501c9c39307250e481c8c39107210e401c7c38f023f0e3a1c7038d871a0e321c6038b87160e2a1c5038987120e221c40387870e0e1a1c30385870a0e12070038407070e0c480c38287040e061c0838087000dfe1bf837d86fa0df21be037b86f60dea1bd037986f2) else (if page<29 then 0xee21dc03b7876e0eda1db03b5876a0ed21da03b387660ec81d8c3b107610ec01d7c3af075d0eb81d6c3ad07590eb01d5c3ab07550ea81d4c3a907510ea01d3c3a7074d0e981d2c3a507490e901d1c3a307450e881d0c3a107410e801cfc39f073d0e781cec39d07390e701cdc39b07350e681ccc3990731 else 0xf641ec43d807af0f5c1eb43d607ab0f541ea43d407a70f4c1e943d207a30f441e843d0079f0f3c1e743ce079b0f341e643cc07970f2c1e543ca07930f241e443c8078f0f1c1e343c6078b0f141e243c407870f0c1e143c207830f041e043c0077f0efc1df43be077b0ef41de03bb87760eea1dd03b98772)) else (if page<32 then (if page<31 then 0xfda1fb03f587ea0fd21fa03f387e60fca1f903f187e20fc21f803ef87de0fba02643ee0159002a0c801bc03540fb61f683ec84db0fb01f5c3eb07d50fa81f4c3e887d00f9e1f383e687cc0f961f240bb87c80f8e1f183e287c40f861f083e087c00f7e07f03df07bd0f781eec3dd07b90f701ed83da87b3 else 0x106020bc417082d105820ac4148828104e20984128824104620884108820103e207840e881c1036206840c0817102c205440a081310242044408080f0a8c202c4050809101004644038806100a20104018802100220003ff87fe0ffa1ff03fd87fa0ff21fe03fb87f60fea1fd03f987f20fe21fc03f787ee) else (if page<33 then 0x10ec21d443a087310e421c4437886d10d421a4434086710cc2194432086310c42184430035910be217842e885c10b6216842c885810ae215842a085310a42144428084f109c2130425884a109221204238846108a211042188421082210041f083d107820ec41d0839107020dc41b0835106820cc4190831 else (if page<34 then 0x117822ec45d08b9116c22d445a08b3116422c045788ae115a22b045588aa115222a045388a6114a229045188a11140227c44f089c1136226844c8898112e225844a8894112622484488890111e2238446888c111622284448888110e2218442888411062208440888010fe21f843e887c10f421e443c0877 else 0x11fa23f047d88fa11f223e047b88f611ea23d047988f211e223c047788ee11da23b047588ea11d223a047388e611ca239047188e211c2238046f88de11ba237046d88da11b2236046b88d611aa235046988d211a2234046788ce119a233046588ca1192232046388c61188230c46108c1118022fc45f08bd)))))) else (if page<52 then (if page<43 then (if page<39 then (if page<37 then (if page<36 then 0x127c24f449e093b127424e449c0937126c24d449a0933126424c4498092f125c24b4496092b125424a44940927124c2494492092312442484490091f123c247448e091b1234246448c0916122a2450489891212222440487890e121a2430485890a121224204838906120a241048189021202240047f88fe else 0x130626084c0898012fe25f84be897c12f625e84bb897612ea25c84b8897012de25b803f814b12da25b04b5813012d425a4127896812ce25984b2896412c425844b0095f12bc25700b1895b12b4255c4ab095412a625484a88950129e25344a6094b129425244a40947128c25144a20943128425044a0093f) else (if page<38 then 0x138227004df89be137a26f04dd89ba137226e04db89b6136a26d04d989b2136226c04d789ae135a26b04d589aa135226a04d389a6134a26904d189a2134226804cf899e133a26704cd899a133226604cb8996132a26504c98992132226404c7898e131a262c4c5098902a2262007b8456130e26184c28984 else 0x13fe27f84fe89fc13f627e84fc89f813ee27d84fa89f413e627c84f889f013de27b84f689ec13d627a84f489e813ce27984f289e413c627884f089e013be27784ee825713b80a104ed89da13b227604eb89d613aa27504e989d213a227404e789ce139a27304e589ca139227204e389c6138a27104e189c2)) else (if page<41 then (if page<40 then 0x147e28f851e8a3c147628e851c8a38146e28d851a8a34146628c85188a30145e28b85168a2c145628a85148a28144e28985128a24144628885108a20143e287850e8a1c1436286850c8a18142e285850a8a14142628485088a10141e28385068a0c141628285048a08140e28185028a04140628085008a00 else 0x150029fc53f0a7d14f829ec53d0a7914f029d853a8a7414e629c85388a7014de29b85368a6c06a429ac5350a6914d0299c5330a6514c8298c5310a6114c0297c52f0a5d14b8296c52d0a5914b0295c52b0a5514a629485288a50149e29385268a4c149629285248a48148e29185228a44148629085208a40) else (if page<42 then 0x158a2b105618ac215822b0055f8abe157a2af055d8ab915702adc55b0ab515682acc5590ab115602abc5568aac15562aa85548aa8154e2a945520aa315442a845500a9f153c2a7454e0a9b15322a6054b80f4152c2a5454a0a9315242a445480a8f151a2a305458a8a15122a205438a8615082a0c5410a81 else 0x16102c1c5830b0516080b605818b0216002bfc57f0afc15f62be457c0af715ec0dd457a0af315e42bc45780aef15dc2bb45758aea15d22ba05738ae615ca2b905718ae215c22b8056f8ade15ba2b7056d8ada15b22b6056b8ad615aa2b505698ad215a22b405678ace159a2b305658aca15922b205638ac6))) else (if page<47 then (if page<45 then (if page<44 then 0x16962d285a48b48168e2d185a28b4416862d085a08b40167e2cf859e8b3c16762ce859c8b38166e2cd859a0b3316642cc45980b2f165c2cb45960b2b16542ca430e0b28164e2c985928b2416462c885908b20163e2c7858e8b1c16362c6858c8b18162e2c545898b1216222c405878b0e161a2c305850b09 else 0x17282e4c5c90b91171e2e385c68b8c17162e285c48b88170c2e105c18b8217022e005bf8b7e16fa2df05bd8b7a16f22de05bb8b7616ea2dd05b98b7216e22dc05b78b6e16da2db05b58b6916d02d9c5b30b6516c42d805af8b5e16ba2d705ad8b5a16b22d605ab8b5616aa2d505a98b5216a22d385a68b4c) else (if page<46 then 0x17b02f5c5eb0bd517a82f4c5e90bd0179e2f385e68bcc17962f285e48bc8178e2f185e28bc417862f085e08bc0177e2ef85de8bbc17762ee85dc8bb8176c2ed45da0bb317642ec45d78bae17582eac5d50ba917502e9c5d30ba517482e8c5d10ba117402e7c5cf0b9d17382e6c5cd0b9917302e5c5cb0b95 else 0x183a307060d8c1a1832306060b8c151828304c6090c111820303c6070c0d1818302c6050c091810301c6030c051808300c6010c01180005d05ff0bfd17f62fe85fc8bf817ee2fd85fa8bf417e42fc05f78bee17da11a05f60beb17d22fa05f38be617ca2f905f10be117c02f7c5ef0bdd17b82f6c5ed0bd9)) else (if page<49 then (if page<48 then 0x18c0317c62f0c5d18b8316c62d0c5918b0315c62b0c5518a431446280c4f189c31346260c4b189431246240c47188c31146220c43188431046200c3f187c30f461d8c3a187230e061b8c36186a30d06198c32186230c06178c2e185a30b06158c2a185230a06138c26184a30906118c221842308060f8c1e else 0x1942328064f8c9e193a327064d8c9a19320ee064c0c97192c325464a0c93192432446480c8f191c32306458c8a191232206438c86190a32106418c821902320063f8c7e18fa31f063d8c7a18f231e063b8c7618ea31d06398c7218e231c06378c6e18da31b06358c6a18d2319c6330c6518c8318c6310c61) else (if page<50 then 0x19c2338066f8cde19ba337066d8cda19b2336066b8cd619aa33506698cd219a233406678cce199a33306658cca014833206638cc6198a33106618cc21982330065f8cbe197a32f065d8cba197232e065b8cb6196a32d06598cb2196232c06578cae195a32b06558caa195232a06538ca6194a32906518ca2 else (if page<51 then 0x1a4c34946920d231a42348068f8d1e1a3a347068d8d1a1a30345c68b0d151a28344c6890d111a20343c6870d0d1a18342c6850d091a10341c6830d051a08340c6810d011a0033fc67f0cfd19f833ec67d0cf919f033dc67b0cf519e833cc6790cf119dc33b46760ceb19d433a46740ce719cc33946718ce2 else 0x1adc35b46b60d6b1ad435a46b40d671acc35946b20d63075035886b08d5f1ab835646ac0d571aac35546aa0d531aa435446a80d4e1a9a35306a58d4a1a9235206a38d461a88350c6a08d401a7e34f869e8d3c1a7634e869c8d381a6e34d869a8d341a6634c86988d301a5e34b86968d2c1a5634a86948d28))))) else (if page<61 then (if page<56 then (if page<54 then (if page<53 then 0x1b5e36b86d68dac1b5636a86d48da81b4e36986d28da41b4436846d00d9f1b3c36746ce0d9b1b3436646cc0d971b2c36546ca0d931b2436446c80d8f1b1c36346c60d8b1b1436246c40d871b0c36146c20d831b0436046c00d7f1afc35f46be0d7b1af435e46bc0d771aec35d46ba0d731ae435c46b80d6f else 0x1be037bc6f70ded1bd837ac6f50de91bd0379c6f30de51bc8378c6f10de11bc0377c6ef0ddd1bb8376c6ed0dd91bb0375c6eb0dd41ba637486e88dd01b9e37386e68dcc1b9637286e48dc81b8e37186e28dc41b8637086e08dc01b7e36f86de8dbc1b7636e86dc8db81b6e36d86da8db41b6636c86d88db0) else (if page<55 then 0x1c6a38cc7190e311c6038b47160e2b1c5438a47140e271c4c38947120e231c4438847100e1f1c3c387470e0e1b1c34386470c0e171c2a38507098e121c2238407078e0e1c1a38307058e0a1c10381c7030e051c08380c7010e011c0037fc6ff0dfd1bf837ec6fd0df91bf037dc6fb0df51be837cc6f90df1 else 0x1cee39d873a8e741ce639c87388e701cde39b87368e6c1cd639a87348e681cce39987328e641cc639887308e601cbe397872e8e5c1cb6396872c8e581cae395872a8e541ca639487288e501c9a39307258e4a1c9239207238e461c8a39107218e421c82390071f8e3e1c7a38f071d8e3a1c7238e071b8e36)) else (if page<58 then (if page<57 then 0x1d703adc75b0eb51d683acc7590eb11d603abc7570ead1d583aac7550ea91d503a9c7530ea51d483a8c7510ea11d403a7c74f0e9d1d383a6c74d0e991d303a5c74b0e951d283a4c7490e911d203a3c7470e8d1d183a2c7450e891d103a1c7430e851d083a0c7410e811d0039f873e8e7c1cf639e873c8e78 else 0x1df03bdc77b0ef51de83bcc7790ef11de03bbc7770eed1dd83bac7750ee91dd03b9c7730ee51dc83b8c7710ee11dc03b7c76f0edd1db83b6c76d0ed91db03b5c76b0ed51da83b4c7690ed11da03b3c7670ecd1d983b2c7650ec91d903b1c7630ec51d883b0c7610ec11d803afc75f0ebd1d783aec75d0eb9) else (if page<59 then 0x1e703cdc79b0f351e683ccc7990f311e603cbc7970f2d1e583cac7950f291e503c9c7930f251e483c8c7910f211e403c7c78f0f1d1e383c6c78d0f191e303c5c78b0f151e283c4c7890f111e203c3c7870f0d1e183c2c7850f091e103c1c7830f051e083c0c7810f011e003bfc77f0efd1df83bec77d0ef9 else (if page<60 then 0x1ef03ddc7bb0f751ee83dcc7b90f711ee03dbc7b70f6d1ed83dac7b50f691ed03d9c7b30f651ec83d8c7b10f611ec03d7c7af0f5d1eb83d6c7ad0f591eb03d5c7ab0f551ea83d4c7a90f511ea03d3c7a70f4d1e983d2c7a50f491e903d1c7a30f451e883d0c7a10f411e803cfc79f0f3d1e783cec79d0f39 else 0x1f7e3ef87de8fbc1f763ee87dc8fb81f6c3ed07d98fb11f603ebc7d70fad1f583eac7d50fa91f503e987d28fa41f443e847d00f9f1f3c3e747ce0f9b1f343e647cc0f961f2a3e507c98f921f223e407c78f8e1f1a3e307c58f8a1f123e207c38f861f0a3e0c7c10f811f003dfc7bf0f7d1ef83dec7bd0f79)))) else (if page<65 then (if page<63 then (if page<62 then 0x200240007ff8ffe1ffa3ff07fd8ffa1ff23fe07fb8ff61fea3fd07f98ff21fe23fc07f78fee1fda3fb07f58fea1fd23fa07f38fe61fca3f907f18fe21fc23f807ef8fde1fba3f707ed8fda1fb23f607eb8fd61faa3f507e98fd21fa23f407e78fce1f9a3f307e58fca1f923f207e38fc61f8a3f107e18fc1 else 0x208e4118822904420864108820103f207c40f081d903a207240e081b9036206a40d08199032206040b8816902c205640a88149028204e4098812902420464088810901f203c407480e101b2034406480c1016202a4050809901220224040807900e201a4030805900a201240208039006200a40108019002) else (if page<64 then 0x210e4218842908421064208840908020fe41f883e907c20f641e883c907820ee41d883a907420e641c8838907020de41b8836906c20d641a8834906820ce4198832906420c64188830906020be417882e905c20b6416882c905820ae415882a905420a641488289050209e4138826904c209641288249048 else 0x2192432086390c6218a431086190c1218042fc85f10bd217842ec85d10b9217042dc85b10b5216842cc85910b1215e42b885690ac215642a885490a8214e429885290a42146428885090a0213e427884e909c2136426884c9098212e425884a9094212642488489090211e4238846908c211642288449088)) else (if page<67 then (if page<66 then 0x221444248841107220c441488211032204440488010ff21fc43f487e10fb21f443e487c10f721ec43d487a10f321e443c487810ef21dc43b487610eb21d443a487410e721cc439487210e321c4438487010df21bc437486e10db21b4436486c10d721ac435486a10d321a4434486810cf219a433086590ca else 0x22a0453c8a7114d229845288a49147228c45148a21143228445048a0113f227c44f489e113b227444e489c1137226c44d489a1133226444c4898112f225c44b0895912a225244a08939126224a449089191222242448088f911e223a447088d911a2232446088b9116222a444c88911112220443c887110d) else (if page<68 then 0x232446448c8118f231c46348c6118b231446248c41187230c46148c21182230246008bf917e22fa45f08bd917a22f245e08bb917522e845cc8b9117122e045bc8b7116d22d845ac8b5116922d0459c8b3116522c8458c8b1116122c0457c8af115d22b8456c8ad115922b0455c8ab115522a8454c8a91151 else (if page<69 then 0x23a447448e811cf239c47348e611cb239447248e411c7238c47148e211c3238447048e011bf237c46f48de11bb237446e48dc11b7236c46d48da11b3236446c48d811af235c46b48d611ab235446a48d411a7234c46948d211a3234446848d0119f233c46748ce119b233446648cc1197232c46548ca1193 else 0x47fc8ff11fd23f847ec8fd11f923f047dc8fb11f523e847cc8f891f023de47b88f691ec23d647a88f491e823ce47988f291e423c647888f091e023be47788ee91dc23b647688ec91d823ac47548ea11d3))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank79699) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank79699]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank79699]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank79699]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank79699]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank79699]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank79699]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank79699]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank79699]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank79699]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank79699]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank79699]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank79699]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank79699]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank79699]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank79699]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank79699]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank79699]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank79699]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank79699]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank79699]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank79699]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank79699]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank79699]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank79699]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank79699]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank79699]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank79699]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank79699]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank79699]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank79699]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank79699]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank79699]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank79699]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank79699]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank79699]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank79699]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank79699]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank79699]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank79699]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank79699]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank79699]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank79699]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank79699]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank79699]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank79699]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank79699]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank79699]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank79699]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank79699]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank79699]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank79699]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank79699]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank79699]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank79699]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank79699]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank79699]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank79699]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank79699]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank79699]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank79699]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank79699]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank79699]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank79699]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank79699]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank79699]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank79699]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank79699]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank79699]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank79699]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 43, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank79699]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<4459) : wantedMask i=outRhs i := by
  by_cases hh35 : i<2240
  · by_cases hh17 : i<1088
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
            · by_cases hh16 : i<1024
              · have h := outPg960 ⟨i-960,by omega⟩
                rw [show 960+(i-960)=i by omega] at h
                exact h
              · have h := outPg1024 ⟨i-1024,by omega⟩
                rw [show 1024+(i-1024)=i by omega] at h
                exact h
    · by_cases hh26 : i<1664
      · by_cases hh21 : i<1344
        · by_cases hh19 : i<1216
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
            · by_cases hh25 : i<1600
              · have h := outPg1536 ⟨i-1536,by omega⟩
                rw [show 1536+(i-1536)=i by omega] at h
                exact h
              · have h := outPg1600 ⟨i-1600,by omega⟩
                rw [show 1600+(i-1600)=i by omega] at h
                exact h
      · by_cases hh30 : i<1920
        · by_cases hh28 : i<1792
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
            · have h := outPg1856 ⟨i-1856,by omega⟩
              rw [show 1856+(i-1856)=i by omega] at h
              exact h
        · by_cases hh32 : i<2048
          · by_cases hh31 : i<1984
            · have h := outPg1920 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
            · have h := outPg1984 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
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
  · by_cases hh52 : i<3328
    · by_cases hh43 : i<2752
      · by_cases hh39 : i<2496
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
        · by_cases hh41 : i<2624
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
            · have h := outPg2688 ⟨i-2688,by omega⟩
              rw [show 2688+(i-2688)=i by omega] at h
              exact h
      · by_cases hh47 : i<3008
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
        · by_cases hh49 : i<3136
          · by_cases hh48 : i<3072
            · have h := outPg3008 ⟨i-3008,by omega⟩
              rw [show 3008+(i-3008)=i by omega] at h
              exact h
            · have h := outPg3072 ⟨i-3072,by omega⟩
              rw [show 3072+(i-3072)=i by omega] at h
              exact h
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
    · by_cases hh61 : i<3904
      · by_cases hh56 : i<3584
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
            · by_cases hh60 : i<3840
              · have h := outPg3776 ⟨i-3776,by omega⟩
                rw [show 3776+(i-3776)=i by omega] at h
                exact h
              · have h := outPg3840 ⟨i-3840,by omega⟩
                rw [show 3840+(i-3840)=i by omega] at h
                exact h
      · by_cases hh65 : i<4160
        · by_cases hh63 : i<4032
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
            · have h := outPg4096 ⟨i-4096,by omega⟩
              rw [show 4096+(i-4096)=i by omega] at h
              exact h
        · by_cases hh67 : i<4288
          · by_cases hh66 : i<4224
            · have h := outPg4160 ⟨i-4160,by omega⟩
              rw [show 4160+(i-4160)=i by omega] at h
              exact h
            · have h := outPg4224 ⟨i-4224,by omega⟩
              rw [show 4224+(i-4224)=i by omega] at h
              exact h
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<4608, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank79207) j)) : ∀ i<4459, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  exact U25CarryPilot.exactCore
