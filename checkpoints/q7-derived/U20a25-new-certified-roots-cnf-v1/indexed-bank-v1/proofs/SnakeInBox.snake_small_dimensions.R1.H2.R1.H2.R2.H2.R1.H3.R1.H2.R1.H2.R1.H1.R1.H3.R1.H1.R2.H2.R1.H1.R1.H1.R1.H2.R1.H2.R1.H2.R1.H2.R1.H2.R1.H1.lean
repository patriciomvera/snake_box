import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
    let pair : Nat × Nat := if page<88 then (if page<44 then (if page<22 then (if page<11 then (if page<5 then (if page<2 then (if page<1 then (0x1af143c031e0502318a018040200404318a0180411f1805032eea1b02bb166a40201018090230dd59304f0908030d02160a02070802022a0a09030909032eab028b30027e4f0908100904019d0c40030d0315070201c02018030431e902fc6b3f050c070907090302b301c020190611060201e01807030e050203c4041c190c050230e002cb20510f072907033782082913040302e933b40c022c300f0a07020e0f0c0332dc01c0160a10010e070303c520020518031d0704042901030612050602eb3487290c1001020c08031b02a201d920010f040b080332dc01cf0220040a09070203cd08180808080408080214111c030c05045b33a10401a4040c030306090236ee04350321050336f22d0803041d06030403211403091807032f8d02b449082f290810080431c1490829063107091409032ed802a148496f09010211090302bd33d2205b39050401af260a0c1a05042d33cf01800e140d2507053793010603d5010603d1010603cd010603c9010603c5010603c0201008040303120b050b0305040309010205020034e8010131be018602010183010101e0100807040201f008040341050104b43284380c0228060103ad010503a9010503a038040321050102e9019e2e31e1180809372024190b0131cc201805057a041408011001d0010f0c010209040c0a0101c020100f040201c0201c030905011001d70a0e10080706080101c02010080705060137a4010232c20102018501020402040300,543) else (0x349910102510080729080401c020100304019f2127090f050308042511070504030c09030425040c030309070133e5040801c80402380102202002021801023001031010020208010233d21c030c0d1c018f070333e5091728030185060333e50642030e7706033c01031c01030c0402022eea1b02d101e9020208070103db2fb103a310542018070230a402e1018021120e150808021b02bb1601b11910060404b5328a431d14040f070301b333990f1119074f3128090432dc507f071a050630fa01b60804360705040106080b03260a09081505040c080703120504039b0832080705100305070a0106010102a101a916320107100313090233b17a1048040333847a1702080730070301b718082804032f33fb42025a193007057131e601832718100f050801061ad20202061ad102023c01022ed903b308670403202002021c0102300103101002020c0102380103180103080802020404020101872f34bb0264071110080501cf140d0305018732ff01e0030701a708020e020806042d33d901e003071b028301ce1210010707410902328604083404173907022eea1b02bb166a2f3128080236d7032404280503031c0c1025050230ff01f00708063b582008043485120807110f060304872f8603b24028070603048631d0090e29018406053383224f132910042103050a00,496)) else (if page<3 then (0x2f8502b301804020050332b102b121780e0802100f11270b0231b83720206901260702329837060220504907032f8501eb440c0190031c0908200a033192743b18191f060236da0c44030336da0c35030436e605300f1c050232c542021c570729070401c027020431c61b213807180818080302ea6018072612060334a83d7249040401af1138030402a301af1237040401c1300707040336f22d08030418060201f008070315050201c03008070513060202bd32f2420c022c0f070602e933b40c022c030c30080502e933b40c022c0f091807080a170c0301c30419100403600197080c04320f070333b62f091728034620080502e933b40c022c161a0f070a0a054601dd1801a61a16020807090f0b02318a7b085d0118060332dc01af180f0a110603318a0180600117050401c10619030520401f09080f1110010e0a0232d05c643e0d0502019f1c44030333af01fc0d375b20060401c01b0204019f300c24040337241b0a0e0c06031008070520070603019f1c4103040332d001db1012040401e101061c0e1b010205033a03d61a02010c060204b52ebc1c03a90188050302eb308503bf67040435aa08385030050401c01728030332c202e901bd0226050302a728019f083005230703180d04081d0b0603318a01e11806040301e535b1020533b10280240304338d03d8380319010408080271018007071206060201872d02a52d32a8045c350803378a042510030c0601071c0d0709031f0a080133a155081311033c07022f8502bb01af11201f060336ef01083801a8100807290f0309050a00,582) else (if page<4 then (0x33ac095d190302021108032d33fb01b345040401c137020436a05f210707050332c401e70a08040401f1070106040371412317040401c126140410050232d5504f1f01390603019f3029030301b501cb318a3e126e19070402d001072d02a5318a01cf0821060301b55b01f72f8502eb018821070401c001200304018e320f1217050336de24190a12050302ff30f9310197380504018e322f030432f004b7020504a80f070907050201c02117030404b532ae380505120106080204872f8503ea0c38050336fb0417030436f60c14030402d2318a2501aa082406032d3488713e2e020208070c0a0330a1028b30027e4f210304140a012f9002f8041f14240f1a13090101b55b01f72f8502eb018146021209010601900a060107010612210a02318a01801f221622090702328a5d030117010207080201db100e01020304070201c00f111f0311060101b11ac6020201b31ac50202328804018303024001023001020801020410020133cd0411076e08100202420a0233f20c0a080302020807350a0201852f34bd0265020c35010301230c0236da0107038c180206039b142904061e0602029033d5020a0204260c022c01021d1f030205061d1302019c0b08042a05075b33ae1b027c0f10230204010902180e020f0385070f121c04010509150b0204b531eb1f241c1c0401170c0a0230b503953302030520030f09012f30871b028301804e121001460a0201a708020707020f070301e0100b030401e001100a0438060201d709100f0533060233d43003040c1406032d01f92fd601b0301c0606780b0a030199070f0918050433ef0f07120f08300c050900,604) else (0x1892d31ba1d03ca074907032f8502a318166a28073108035b30fc02cd027c071f020f090430a403e10207070a071908035623018703045b34b8020634a83d01a2030501c01f081104030187029032d57a3a050401872f34bb0264070824160707240c0130a402df3a0302040c343001110b022d33f901df120e050301af1138030430fc0190084f1105042f34ab0d01b3040530fc01900858040501c03008070321060101b11ab6020201b31ab502024001022d33a901f807213306022d33d901f0080724060220010232a96e0c09040208010204200201038c090309031c2507020c038408020b02151e13090236da28020636fa081904060e060202850804032d0807051f0901319179261811082107022d01f931866f1c042c251c090230c0743b141d07090f09014c1b0c02318a6f20022f201807024330df7a064021060331850185241802021c0401170a0230a102bb01802f04052f853f02fc2609180604028e33de7a10110719100802318a018040200f090602328a0e1808060c17110705041b0c01318a0180370a1621011a080133d16116380402318a0180410e0824060236da250335040301bb140c21040332a55940241b091803080232e14e01fc024201810301170102180c01039538040612030315080104872eea1c02e9400188060233b10b184f180741070231b8019f181804030189018734c8020606171108033001cf12120c30060201e0130c032d0502160a08781f050332d37128072105043384502047091728070201f92f8503ea0921050301e302a42f8502d80192200a1e080233ac303817141406022f8502b301b7092f05032d33fb01b730181014050800,614)))) else (if page<8 then (if page<6 then (0x2d2d2e2d3284141101f807030c1217780e0236da0c0c030336e30305071c050233a34c030c1018060202a531e66e1c0711060231d802da062a240441070301b52d33d0040194050401e12d33f25a1c0906032d32bb14020268144c0102150707020f0f02028e33bc0408550f15010b070a0201b55b33e76001021c090b04440b01018733f20c0709090f0242090101e0100807040301d709100b040341070101e1338440432105021010020218010308040c04090503080802021c01030c01030404020234851011020240060136e308040321050203a4180403113f060131865b20081c1c20070231865b20083d1b060231865b200838061a070202a7318a0180082f07190702318a018008380403318a6f20022f05030d5308182017060232b20608380801020c080201f92f8502b301804f05032f8502b30180400f083c070132ee152a1110030459080231d00807062a111007080a473b0c012ebb02a728018008100f3005370a0132d458062208381e35080131b87a060859050201f92f8503b3372a050201f92f8503b3370921060231b87a0640170a32070136da0c090324090603038c0c090329050436f210020510038c1c09031904062d090101f730cf018010313706023192740c2f180503030c0903150719070232c62f08060201a008112b090132f003e707181805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09030714040b0d050301e30d080720050232f003a641071424060301b7280818040230a502f16011012f060331b87a064017090f070201c11e020401ef010801bd2001b60812080712080334e56b0708190f080a0e24050b00,607) else (if page<7 then (0x60202012f33fb42027c30080721090236d1010703930107038b01070387010702ff402010080601070800021e0a07070709010e0a0a0233e10e020f11010707100b070b0202d219200704130603019b01ad02082908080806080a0302e30f0e100b050402eb010702e7010702e3010702df010702da010702d72010030502b31822120607030808040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f008060141050101b739020301bb350f030201c0300807040230030606040201c0300e030301c038020401f008060121050131f5150f111509016918090132ac2a56402a15090810090a0201c0201807040201c0201e030301c038020401e018060111050102d75028060105040612100a011001d0100e010504060a090101c020100f040201c0201e030301c030020401e0100e01090501042c040802051d04080101c02010080703060136d70e01070204142007051c0b023796020f0705040502050c0a0230b630024e304f0504081002120c030201de020e020d0504080210260201c60109060802010d0f0b1024020206120035bf0104123c01980301123a02050193050102cb0f0611110818220182090101e132f6040b0f23180712166c0b01018701e132f6106c0c0b610801019f2f8502cf026227105c0801123c05385b050102ba33bd145324500601018633ab0e16024c030c0702184b0c0133a31812025a18040849090136de080c030336da150318040236e31309030848050700,554) else (0x1b828100f3a08670704019f28082104042d31fd018e11411e010925410a0501c020020501c11f10030432ac3050018404090f0f0803080e0a0711050401c10629010e05030a764019120f05070401c02011040a05030801d808070a04020503050a0201c0201f030401c030020501e0100f030204060101e0100f06030501018e322117070503018e32201801060f0208090010100202180802021e01030e0103060240030120010230100202380103080802023e01030e0103060220030101c0380705090a1807015b33e76001271d03010e090102160d0102b201c30c111f05020180780705091006021001e10707090712070130010220200202100102380103180802023e01031e0103060210030101bd12020601c30c111e01090f070101c02018030401e10e0907050d060101e1170705030a0601380102180102300103101002020801023e01031e01030e020803010401013e01021e0102300103101002020e0102380103180103080802070400,370))) else (if page<9 then (0x4e12fda01bc241c030904101f030e20100e0235ab021c29371807060b1401040e0d04192603020c050502eb33b5373f0a050632db01913f030707070504180a01318a01800d3339050234880180570a180502348801804f200901170701328a183f0a07110603318a018060011701021508012ee91d02b2776226060234a6019d1a3a0e050334a6019d1a3a070710070232f004aa0d070907060235f6562a2a18050302b301c02018040431a702b301cf20090106110801338d03944f1e120e13070201b22c03010e050e070201c0201807040301d72404030e050101c11e1907140d06012f339177330214300f0a1f1f120e150e02318a01804020180503329302ad48086007090c08022ed802b2018038280504318a01804020190503318a0180570a180b060231b8414010462806031e625f19070519070310570a4f270a0e050b090334a9780a021c172107042d33af01bb250405339e4906018022050501c020020501c11f18030402bf01c329040807090704018a45181e0513060536d608490705050543380510030407070301b70a3803044601ed01a61129050502b301c0020602cf040806105a1006020e0220190d04517f050c100106070301d90719040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c060101e001180605050301d7190f03023306022d31d301b81f09100f3a08670a036001970809073206046001900f091f1a0f0f080201b7308503f50d290408070c0c090b0101e019040205050707010a290609060516070201c02010030401c00f18090f0306070130e60180402010050303d730dd2702065a1e0809340d140c023487320631070185060433f701c31d25100804080800,636) else (if page<10 then (0x201f020231e8470204300103610104100f0109040061480c0305073507420f0f410c0101e0100807040301bd01d60107120906033e090132d20180610f080c06021b02834e019207090f070333fe0712030501e010020501e10f0807040301e010090605050201e0100f030401e018020501f0080703023c060132d32603486705023488018037071939060131b80180370c1d30060131c3113f78040201892d35a10f0415060533ef0f020734b96a0e010712060536d70f0a0f080719280801348701bf02080720060201e1170106051b060201af1435030330a402a301be0230050402a301c0012f0807060202339f38018a2e0b060332ff01b808030421060101c0300807031e0601329702a80402019720060233ae29018803057131e601832718050301b1102f030435ad7e12070920060f080301af12300e04030e724f29070509070301c027020501c126020533df01dd0206348301b90206348f01ad020601a7080623040501af300206348f01b011070811060401c001060f03020430050501c1010633c6404510052f060531d0172945040e042e0805348701b52c030534a83501aa110405180703020c0806042e34fd061e5a180e051e07070b0301e70a080605050201c030020501c31c110f040401c038020501f0080703021c0601318a0180370c14210602318a7b083d201818080800,503) else (0x20b020001cb30f7010b091102013c1f0437370d01032119040f24060103af010503aa010503a7010503a20105039f0105039b0105300c0222203006040385012120040c0222080136ef1008071108071f0801594016290702081001150a0133ef0f071208071917080201c0330507040235af7229091724040f08012e2ed802b2770940172d0a090101f008070302130602379903041701020c070236fb1b0a17030408070a0900018001011010020218010308084003012001035919fa02045b19f91e023e050120043c030134ef71370301048220020238082003011e1ab802031e1ab7020340010308021e030102021c030101cb2fa1018801b60832010701970902103002022020020204a2010320100202380103180810030140010308020e030136cc4d1f0203040d0701420103083802022020020204a201032018020230010310100202018d333f03033001031008080301400103200103211ab20204231ab11e0206050120100f077d050240010320040202020204090400,381))))) else (if page<16 then (if page<13 then (if page<12 then (0x2d32cf7b08382522070332d16b10086d120603018060100f04040180601c030502b301f0020601807002065101801f030601e0100c03030638070134b00f15036410080102040517210d0130e3039d2b070a020a0702038c0c41030436eb010603ad010603a8010603a5010603a00106039d01060398300c030918060133af02a0071504403b0908030904140d01348401bb0b152405027c3b18111807083010151c03110d0101c0201c03030e0601048931e1045c41050331b47e02611b0c06025b651b1014050335ea01072d358d5b045c41060401c13b020401c11a21030401c020020501cf1c02181c050401eb021804140403070301e11b020532d07477110102060302fb5e020702ae01aa1c0218021a0201090a0201c0201f030401fc0303060402048731e304253741080408090135cb0c080a0e0513070233ad32370722154e040106080b0202ae01817e03043a03d4020802b101dd021a0201090305090101c020100f040301e00709070803020c080034e3010134e1010133b0010132bd0101049201010180010160010140010130010124010136b84423030122010110010101fc03040e040101e01e01090b050101fc030909040101c020100f060501040b0200,455) else (0x18070020601e0100e01050438070136e60a290f061b060136e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a19071712080160673701111027070460673701111f18070435ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a1701060b070101c0201e010905022f864503c7041a010306080201c03e020501e01e01050408060101c00f14100c050230b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e030120083803012f8502b3018040202b060133b1040c04080601290f0a5a0b024001021001020420020102a432a3020208180201318a6120105e0913070110300202201010030132880c065d0c06060240010320010304020e03014008080301043c020220200202201c020230010310100202300103100c04030101c020100c030501400103019d3382152904032001031002020d0400018060100c03033e07012d32cf0180610f18060233d1611b0c0402027e6010020d0603018060100c03050302b301dd031d0209380c0800,410)) else (if page<14 then (0x31e1010431c320200185040231f9200183030301c0201f03020c06011731c2202066200b07012eef02ea40090180050202a52dfe03a203043180202071040230a302f32f090c0e6e070201c0201f0306050220200185030331b11041030531b1210f051c156f070301c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010160200202700103101002027e01031e01030e024003010180010320010310043c0301018001032001031001030208020204043803012fda1b01db01856b0f091820210a014001021001020220020108180201103002022020020208180202201010030140010320010302040c0301200802020404080301202002022d31fd019f411e0109670803201e02021010020230010332ac01c03f0a07110603100103020e020f040030ff01f00f0504384c0614090233a16a060e060502018060100e01053c070130b71b01fd542c5d0310180902018060100e0109060202b770040a01030607020180600d120404018060100f04040180601e010504380e0800,396) else (if page<15 then (0x103002022f85048a020330b801c03f0355050320200202200103101010030130b61801a83f0a0806090f09010180403f0a071106020180403f1210050240010320020e030103db2f8502af5b045c44070201c00f3003061b06020180403f090b100602348f69671d07050240010320040c03012f8603a9043c1236060201d110061830050201e00718032d050232ac0180403f0502210702018d33170a1e05022f8504aa02034001032008020235e6030704030a0603020602020401030201914d030a12020408090101bd12111f09050236cc4d031c0207050701018d3320180705031108002eef038a200804022eab02d20e221905052eab02e003100f110807090701890b0131e601022f31b9018003012f851a02c739081f7a070131ad3f017904012ed2181b516a018f202011280a022f8501bb01af141d100603318a1c03110c03090418780a012eea1b01bb019619312801770901019f5a2eab02ca080e2b1007093f510c012eea0198340a01960c0d110303100a2927140f0201e0100f03023c060101e01f020501f00f030204380601500a26262a050104872f8603a9096127060101c0300f03021c060130e901d501b7070929060908190a01019e2f85038a100189050230a3038a10206905023381107613040201c0300f030301c0350204020a02290a090602338110018303042eef038a10086f0c060401c03f020501f00f03020418060134ae03100f040230a20390030710041559060a0e100c00,546) else (0x180010104892fd901c91f07020305070f1a19274f0e011b02d1018903031b03d1092004021b02d101990303101040030120010310023e03012001031004020202023c03015b01f730f00180600102250f09021b03d12903032001031008020202060202040438030132f91b3708213037070101ff060a20040232c51b02ce7c10201030080132ae552b1828442b070133c401032e338006127705027131e67a03033392023b400402202002023392026b0303339867020333b54a02033010020233b2126e030332914f02047032d63737040334ab0104019d339007092005010397702f8502e06e0c101120090201f00f05051e1906024330b70180403f0a071f080140010310021e03011b01db767a0f05043b080240010310041c03012f8502b36120105e060230861b02d8018230180602028a60601f2612060234e901033392027b0303400103100103019d3397020408783e0908050233d701e52d07070502020602020404020233f8482a0186040433f801ee030704031807014337400917050136f018110e010915070130a402cf7c0f0709310705130a012f850104432eac03ea030331d9023b03032eef03b3374010110600,439)))) else (if page<19 then (if page<17 then (0x24010135ad7e0711312206011e010110010103e01637090401380802010402060301308601e01c157205023c0102380802020404020140020215040001872d0187019e2d5b2fce01af490722730c0101b52d33d00401940914070236e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c0424070136e4010534d437020432fc7d0334040407061b1c0414060203953802020212060201872d34e248030203300f090336e3010603a5010603a00106039c01060399010603950106039038020507050307121c04060e090234b10e7304030425090b090a0236960a3e050c270a0e0803070801101d0a09070302eb308503f30c2711070510090132ac245c5f081a070107100a024c3303020202020608040c3303020406020c040c0a012ed802b201803f102a0602318a018708022f21180b0801038c0441060e07060236fc1d03030533a40287018c1c021602010912030b0201bb061f1c040433af01fc020a14247e031b0102090c0136e339031409070601601f0302041724070301c01b21030401c0201c0303060601018d2a183004022d31c2018d6001980708074a090301e32d34c70711480603019f222017070502402817050518060301c02117010605060101be1d021c010207070201c0201807030214070034843b040201ca110600,507) else (if page<18 then (0x40010308100202040c1003012f8501eb01e01f0908032d08022e2ed7028b01c03f090810090901200103081808030130a102d82a281009600c05090140010320010302040403012d31aa02d423180601500803201e02023808020201c03e01050c0187060338010318010302060217040036e1010603a20106039f0106039a01060397010603920106038f1806011130060136a136072101190707020180350b350406060236f00906011c030121080135901b7e070708120705019907120f1a0706034001883601051c1e060418600b05018040380601051c070132f11b03d21230070713080132b6018078030312060201804137030401a907030e2a0706030180403806040401c03b0301110502018040380704040180403e0305018078020601c0380601050c10070136f0290601050207050e090101a320020532e102c901881e040501c1021d1e040361241d02011b060336fc010801be0108241d02010912060301bd12110f0f01090701038e2316020109120102070a0101c0201e010504060134c612640a230e10070260019807120f38060332d42501b22107050201c02018030403018e301d1f0204031608000180010131b81a1603071007080a720a016001010801020440020128150200,465) else (0x20020603010a08781f2305060140010320040202358f022e200a1703070201c021180204050101bd120e0a1701050119090030a201a21001c0012e01910701338801b71811180301850701328a010231e101022d31df02022eef02f04303022eef03902303022eef01052eac03ad0204018005012ed702f4407f04012f8501b301c01709220579080133a5200e127105012ed701b3019f22371806022f8501b301c01709220e700801308a01c020180316060231b0180202021c18030c0a0a022f8501ba01b9170732016f080101b52eef02f210694806012eef03b33d43040101e0180703023c060101e0180711040201e01f020501f80703020c3006012ffa1001c0171803100f460902308a7c4420180a0f2b1b09022eea01ce7c442030012c1a290a0130a303a3170861050203903807030e1006013288010431db047c0302308601052fdb01fc156f040201c0201f0302040601329f035d200402028f31e1102e040531d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f0010201b201cf29071111600701200102080102024002011030020104a82802012d32cf01f8071110202108014331d9066104024040020278010338082003010180010340010308041c030104c0010201c038070190040201801010170400,482))) else (if page<20 then (0x34c6126e030333e7671f0303038c0718030334e8010433a56707030313370346060140070133ab01800d6b010e19070233d1010732f70d6b0f17023f070120010308023e030101ff030e13040220010308043c03010233cf019e01053b060101f8010612040301f807030f1e0502359901032d34ee020320010308010334ef01045b34ed020434c2060180030403931801100402020e0202040c30030134b80a087804030a0851271f28060132f9033047201b25070132ac01b0103f03020221080133ae06126f040203b2524103024001020820020133ae21060c026418070434b3770e19194107110e230a0201ff050d1e12050201f631b2018d02082623070802021e020134a21709200180101807013298710b0520571707015001a807120f0f20070201872d31bc03a6483818070210010230a402e07a41040335bc03072a071006010830481f07120f070133ac019f020232ef400202083802022f85048a02032eef03bb4f0303202002022018080301348859104e21200602318a018d330f080a17070202be2e32cb437a1606022f8502b308255b38082010070a016001980703152a0603348801b7072318050201804f26030705130702081801c00303400206190400,455) else (if page<21 then (0x2ed801ae01cf111c0c393c080220200202600103201c02023e01031e02040301018040201c030501403e020220200202600103201e02023285432d020f05023c01031c0402027c01033c01031c020203012d01ca31dc610403018040201e0402018931bc206f1005024331dc020431df407d03030180403c0303018060020401c0201c02011b060004b1010101c0201c03040201c0201e030301c03c02010181050136dd0106039e0106039b010603920106038f0106038b1c02011130060136dd0106039f0106039a01060396010603920106038f0106038b3c02052f35830672031c061d020109180c012cd6067a06040101bd0a020601c007160a170105070102831e1e031b03031a0800018001012f2f2d33e10264070807510a012d32cf01f80711014e070101fb0411074805012e2d33e701870402028e2f32f5306f05025a3385014050050230f501ff061337232d070234f901032d34ce020334817a2003022f33f1027304032d32ab01f8035448060332f94d4503031808020235b2050199030332d4516e0140190600,398) else (0x1c03f0306081106024001032002021d04003286010231dd01022d31db0180030130861001a12f1c060604740901308601e01c06010d060231a24206081006060870090101e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060101f731b70180240401319c1b0180061e050131b60401830303039d0106039801060394010603900106038d010603883c03030e10060131b7186806120c06011a0109090c0506012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080231f920087b040231d9401003033299080873040230a3039f1b0271050231d03f0505071a060a6809022eac03e0020302f0704d03023e02b13c021f023e030914021c0c0003af01020102040e101b250702202002023c01031c0402023e01031e010302020180030120010201fe010908130502040102024002010180601f06030835070110300201338f6007050c0c0402060c290b0101fc03041e1a26060101f731b724015b25060101fc0309191f21060140010201fe0102071823060201fc03091821050240200202042002010818020103da31d511501b01242a16090131df403a2020060601403c041b0400,450)))))) else (if page<33 then (if page<27 then (if page<24 then (if page<23 then (0x35ad01840c171907060201ff021606260418070136da22020601091b1d02010913080132ee10317f050c11070140010302100202080810030120200203010180601f090906290702019d3191018040480810011f090032b20102328701021732850180030130b201c01d0a170604780801338201be054a73050130b201bd0624210870070130b201bd0624170613070230b201c3242604032f861902b1490710040b080330b201c31d28050a06022f8601a101f20710040b09080330c001cf111f05040169080102bb432eac02eb0180050202bb2eef02eb255b42060101e01e01050438060101e01f020501fe0105040830060101c03e01050418060101c03e01050c050201c03f020501fe0105040810060134ae010433a5018903100f1e0600018001012d33ad01fc0c0344060433af01fc0c0f384c06031c0440030103f0010220010304023e030134af01ff12160402200103040838030120010304100202020e020208083003014001020420020136d703221d031e0601018633ac28083820011a08012f85028b01c7182009081308011010020101cf102003060f060202a13e3a7a0e0c0601202004030134885828086c0403070104ac010201c03f1468040233c20180550b1f09083108026003031903061a031c0902038d02420418050236d7251d0e11021d0700,492) else (0x32c46902850e2a5006050180470830050c060235aa01072d34e93f081801a0060430a1028b01c00305702f85028b556b05052ed7028b655b040535af3c403f0404018040033c04042f33ab3840152f3c07081917090c032d34e93f08380180060535b03b450a30050535af010734b07d0207359815019b20030606030180403f05040401807f020601c03f0302040503028a606045030806022f85028b01c0030532ac0180403f04043191552b400f300a070335aa08380180040501c10e300505050301c03f0604040332e15201ff050c313942040107100c010180403f0504090f0701019d319101804044040c0c080130851c02d85b570503702f85028b556b3f18070232d4018018071110200f080201c10e3005050e09070132ac0180403f0908090708011801b70a062003150306200a00018001013281080872040132c51c02cc01934c05015b33c5086d040335d81e384704031e0240030120010302043c0301200103020838030120010302100202040c0202080830030135ad01930a20220501318a02880206010f5507033e022003012d31ab727e0f090731012f01090f290e0234e8437e0a080d060332e102c90188030535ad01850e0a231f060135f7661f1a0605020204020235b2024037031c23031c0901011a020b1a1b060101ff0608221805024001030208020234e8437e0f040635ab027c040b0a062307181f0b00,517)) else (if page<25 then (0x32860104329c020457040232b20e0203328a084f0302404002022f850104432eac03ea03033280180817080a26070320202003010180010340021e0301018001034004020202021c03010180010340081803010180010340100202020e0202040c0202080810030130b858681709270a2620110f210c0001f831c010010608061103030b01a90c0102860180600f10063b070101b5328d01800f401107203909015f30700504030180601f030204380701018732f304180a08027c08020180601f03020c060201eb01e01f060b050203db30b201a01e221e060c0e1f0a0401f92f8501eb01e0031c0907030180601f030605030180601f05040401807f020601e01f0302040806020180601f0505073007010180601f060b01022d08011b01eb667a01021c09010e0a022d33e9601f030e06032d01f92fd6026a740c061633111f0c050729100132e90180630c10090809270901019e2f85028b5543283f070201e232ae552b0f0818110f02022c0c0231d702da063a191828172109010180400b34031e060135ec10102638051c070135f760031c060b12070401b55b33e7600324100b02011b0b0132ac01c708300302021a080135f7630c1009031403060902713191552b400f060432ac018047083505030180403f030204180701018040013e0505060202bf338b21101109050917350a0433b301ff2121361030050401170b0135f7630c10061d02010a110a0135c04b07281031060231bc3702b7030732c4690282030e2a5030080330e701a52024291320401f09080f110d020180403f030401c7041c18030e10200800,590) else (if page<26 then (0x180010150010135af7c1546040108010204400201202002011801011401010e010132936e0c090401400102380102040802013c0102380802020404020140020225040037040c04080703020c640a0136de0d07030403941503180425060101892d32d901f0080741010a0c0b220c0235ba044045040434e04d0190030536e3010603a4010603a00106039d0106039901060395010603900804032120060136d703110403101918080101b532c601801805190e2a03130a0136fe041904060e0601028f2d328b01e0100f030617350c03090d01338d03ca0711132c060202cd3e0503300a0e070234a908067211050501b70a020501c00130070705060101c030080703022407000180010101f83197053d027b06016a0101432eac03b3030302e053370302328a082f030231e40718050c2d4007010180010320023e0301018001032001032f8501cd01ff140a04060202023c030101800103200802020206020204043803010180010320100202020e0202040c020208083003014331d9025b040232b2065720210500,395) else (0x33b80e6e040e050132cf3010018304022e6f30a901c01f083a07032e319601c01f19290603339701046f32aa20590605014531fa02042f31e030100185050232d201042f32a5047c04022f329010206505023291186814040232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f0302042807000180010103f05002013c1a9802023c1a970202100102080102024002012020020101fe0118092017060140400202780103380810030104b401020180010340010308040c0301041ad00202041acf0202400102100102300802020208020143329235018d04023b1a9602043d1a95043c040201ff050d0f2f050230100202300e02023808020238010308060202019d329b7c0e0302270700432ce70180030136e1050a180623060136e1010603a20106039e0106039b010603970106038f08060121200601018040380305339301c11b011b0601050c09012f048530a03835542f070401c0032d080703260700,376)))) else (if page<30 then (if page<28 then (0x2fd30202830e2a410f0918200a0230a402a301af0f211906020230e001ef0830183806711305200c032f34b86b07211711070201852f34bd022d370742080336d70106038d01065001a8071230050336a03707142e05035001af1206200a070708014330e570503807051b1424120b0201af14240a0805024001031002060301400103100404290400018731fa100189040133c4010232d40102019d01032d32a90202329301023383010332d5010331e643020201b430a302f5022c05027132a3020430a3039d020433b40c02040180050133bb010332cf40020332ff1020030231ac01c03f03021c0f690801339001c00f210f0366070133c61d020232a020020330c101f007080663060132ee070404063b2662080131c401c335030431ab01cf2911040532ec030c0c092004080a1e600b0131c401b70c240a30060231c401f1070c1c050330d002c42107170504339421070c04071107033288380401050203190c015f0b0132ff1046030233c60103339801030390133d03021d20430301329010043d04033290102021093f060101f0080703040602060103023c07015a33a026182f1029070101f0080721040201f00f020501f80703021c20060132ec3f05050710010302134c130c0133ab070977040231fa10100265050233c6224c12040132d7350e720e280600,493) else (if page<29 then (0x233d70a027a050431d0172945040e01033d090110010308043c030101b432bb0718040301b432c20810040332ee1007295709060333ef070f0207050332d101f8071206073107012e237003022d5b34a2160a6821070234af0206066407070206120a0234b96a070708040e0702056b070916022f070135e301032d35b8020302be32f4020431d9018f020334a8080187030334e501045b34b80182030310010308010301e334dd02043485010433d701800601200502021e0202041c020236d30c20030101e334d7060103021c1f08012d33a901f807051c1718080130cb01f00f050418161108014001020810020133cb04080664061018200f0a0133a538065404022d33a901f80721050301f807120f21050201f80106210f12060234a5146a07070c25070334a5146a0721050434b96a07070812170a0802020e020101803d1229070509070133b55a020233cd010332d501047131e67a4004020838020233fd010332d501aa020301b532f2112a0180050333eb4002033010020233ae30500f040234a7112a0180040434a7112a2957060a070233fb010432ca37020302fa21300303019d3390020433de4f0709040230080803012f31bc02fc6b074907290800,452) else (0x1891ac60202018b1ac50202400102300102041002010e010132c9018002022f976e01b60a460a660a0909012c1ad802052c1ad70e023e05023c0102301002022c1ad802052c1ad73e020e05020c0402015b01b531c43801800a2e080a0224030f3e0e0201f0030c031f0619030801022d02002fb30390018f030133ab040f0182040132d001022d32a5020245328f01800301030c0c0920020a0222025e0b0101f00c030938050101f00c0321040201f00f020401fc030918200501019d3290040183040232857502050e050134ab0104019d3390020432fa02080b040132857c040a04013592051a40050501349001020187338d02027131e601bd03027131e030100183050201cb2ed803ad700402338f0818630402318001c03f0505170f5112090234b20103019d339702033381010333e351020332910180060c040271329b02043285018008022c05000180010135b20d018203025b34b377030334e57202032f34bd026b10050234dd0182020334e57a02032f34bd027304030808020233a75e020333d70671030401b63383224f0f050333fe070140040110010308023e290400,421))) else (if page<31 then (0x1ff050407180811070102bd2f32fe050408010906121d0504181010100132f10e061c4e220e12080201b432f10e061c4e1f030f090333856a010e130e01110e090132de255b2f180f0a07012f86028a019f08191f29070230e201a404183f0504018041023c0404048931e1045c20030607021c028a01c12e1305040180403f03020408070132e15201ff212136103a0802018041023c04032d33ab0801f10608210f0a090201b50c1e250507300700018001010e024003013c0101100103020838030110010302200202081820030101f00c03211d05013001023e021003010c010101fe0126020818060240010302080803013e010201fe01051c2d0502301002020e022f03003390010232d301024332d102024332cf0180030132bf0e28200a18060232d83107070907050d59090101f00e010938050101f00e0121040201f00f020401fe01091820050134ab040f0301338a010432c901044532c7087804023397022051040201c03e010504082e070033d40101018001012e33d301840602066a030308450b0131ba021e7404020c044003013e010132c2140202100103040838030101f0030c030618230701100103042002020818202d0400,445) else (if page<32 then (0x2f8a02c930080c33060301ca2fce01fb070d28060302e05b1f03031030020231f201d429020c0c24070234ac0c2905051748070335aa1030030534a217294821171007010180010340010301e332bb0e161a020e070134b96b06030507012b0d0901018001034004020202020c03011001ec030a033406022f33a70196026502030902330a0201b532ee020406020c64080631050b0d01012e2d2d34a02020501917060a0c0135b208061032301e20080201f831ce184f040333fb0104019d32e0020433c637300709050101800103400808030103db2fa002ef0a0e092007111020070c012fa002f40517090c54070234a217092048380a063109002d2e31d902d10e340e2851090101f00f03020438060130a3028b5535550502702f85028b557218310701338509104011070f112909015b33b301866a0708060433b301866a0906031e070201f00f03021c0502018932d502077131e60207029031d00185030702eb32c21303075b01e332c4116b03060531d001856b01020c06040192020b0305028e31a16201a10e113f0a02080b0a01090e0301f00f020501f106080306050302e9712fb4216001a30e113a050208110f020205110301e332d76f043c55060401f00f05030401ff030204040332f37c010e070218070235af7c0f09031520070135ad7e0f0918011f07017131e66b0f0918060301f00f090315031d070101f00f0622040235ec5b2f181905011b01db762b4f0f030621090231ff01f00f0702180306170901019e31cf1623087f060201811e213f040201ff030607110f060201ff060a180811300700,589) else (0x71329b4b35040133f501fe01050c1016061c280a0101f8060121040201f807020401fe011110200501010d1806130505070a10560b02070f02270302050707220a030a3503020505121908030a350307170b0e070332ee08080511191107090f0a470a0d01712fb203957c040201b430a302f520601c04360800018001014201014001010a010101a50102400102040802010601014040020201c1370721210502780103380802020404020103df010303da010303d6010303d3010303cf010303cb040333040003ad041d03040236d703041e040536d70108038c030919040536da1e04030536d822021d0201090701452d99067a06050101804f20090601053208000180010133be02047704012fa002ba3505050e096f08012fa0018801a708380a0e07052ee902e73f110709071256090131de01f00708061a40070110023e03011004020202023c0301100802020206020204043803015b2f30030102d231da0c290505174827090110200202021e0202041c02020818020201d301fe0108100a0620080101ea01807f0603081f07012fa002ba0c29030205175f0902404002027131e67a03033392023b03033398373010310500,439))))) else (if page<38 then (if page<35 then (if page<34 then (0x34b96b020b0135060301b55b34c80216062507032e35ab027c040635aa404107040536d701061e1f050336d703041e1d05045934d202116b0708161a030201040d01067e7b06110703041c04030b01400102080102780602030133ad02820b062a0a370711300a0201b533a9771030050434a20f01072969060334a2100729571220070233ab018d6b07210f11070201805f100c030137070004b1010133b601023388010232cb01024332c902024332c70202019d329b02023383010371010431e6350202019d329704018004017132c30408780501338a010433b404080276050101b430bd02ca3b030271070101c0380601050c70070132f91b1e0a071063070101c0380601051c060231b601c3390212050301c0380711040301c03e020601f80601050c050302bb0e31030601c80f2c0707070310080231b601f51209040431b601f5150305318a01f8100206010f60080131b601c03828015f060101b12a070e03100603101a070707030d070408102b071105060198083b070e030607030e520b0101c0380601052b060201c03b03011c14060231d702e00310080720070401a33f070710050302b803152a040501cb38071704041e21070704053f070304090712070201b7182906012106037a01c0043b0a080f0f080201c038072808050201c038072e02050231a701ae0327180a090e08032e213e0801b6030702151906040401090107080805090151170101b52d31a402a4400a070721010e0241360e00,548) else (0x34ab086521040334b3066a030533a73d0b070f12060201f801061110050201f80711010f05025b32cf01f807110e02210801080103022002021010020201f80711070a050201f8030421040301f807111001200601368036110b1f050134b201802202490b0c1c0803039803041f0404039807051a02041d07015b32cf01f80708171107022d33a901f803052f33a9019202640721070301ff050d0f0f1206012e028e32f1137208022e080235ad01850e2a0402018d1210301907112708022e121058111f06022d33a50601f9060813070301fe010e0a091d06022f85028b01c0031c041c070234a20f0e23482106032d33a901ff03052f33ab018d720819060334a20f31480f050401990707010712060334a217294804052d33a901f80711050433d801857a080905042f33ab01f8030734b96a070f0405019907070804052f33ab01ff08070210070334a5146a07130e060332e601e10707010710070401e332cf018078180e0217080234ad01807e1514050335ad01930a0a1605023485018006731e0c14070234b96a070f120f060301ff081a0e080a0601612601a61a1905020201070c040759090f017132f24c0302400103083802023e0208030134e8437e06040501fe0105090a29060201fe010e0a09050335ab02116b040b0d0620090235aa2020500a0c1d070201fe011117081107070134a70a0e64070807020c1b050b0235aa1030481e1d0205080101ff020c0a2c05020401022f33a3020196026401020c090435901b027c0e01350104370a00,565)) else (if page<36 then (0x5b30fd02b11801910612070201f80705030401ff03020c040301ff060b030333ab018e6a070a07060302b11801880f0210060201f807050d040332fa01f807080a050301d201ff050c010f060234b96a070807040e070201ff030e030d050233846b07081705035b32cf7a027c071107042f5a34c9070f020e070334c90711010d0220070101f807050c111f060101f807030e131d060101990707080120060234860188056b07051c070301f807140d0f11060134a20f0e03206917090801039a02060105080404080414080c01010605060709061a06090101b630871c03824803041127050103380d0003af01023808020206020180030140010308047c030102a3140d21070772070140010308100202040c700301029c07050c310707056d09010f02a0080205181e05130b620b0140010308010302200202041c02021010600301348d402056040233a538020332fc5110030332fc5a070654050102a620202108060150080132f102040d234806022e2d34a220204149070101b633c906067b050201b72d33e810560503060240030134b306090840191633080132f102047818050235ad027c071131060108010302103003012d34b96b060807042f080135aa01062d34b1771030050435aa202048040335ad01062d34b17a027c07060301f902042104022d35a402052f34bd026506081921370900,506) else (if page<37 then (0x32ff102003022eef02ea40105605017132c650030131b001d9070907030c0a4c09017c0402027e0103020240030130010102bb2eef02eb01802505010401030220020231b2018d0208260620070101cd01fe01020c13070b1109014c031110010b010209090a015b34bf6401020c070128090201fe011110031a0607016a02140504013c01023e0204030101fe0102071820060201fe011110031d03070102010132e102ca20081c0c1007110107071e0d0301fc03041d011f060201b331ab72027c0f103131021c0b045b32c90201fd0207152308035b30fd02c9170971171b02013b0b00338901022d338702022d338501800301019d329002080b1161070101d001fc020141050101807c03030301807e020401fc020121040201807f06081320060135af027a0212060a0219070a0133832b0180030233ac01043381067a030232fb4071060401019d329b096c02053a07000180010171329b0e2f4005013c010135aa08385632050108100202020e30030108200202021e20030140400202380802010180020603010439020035af7c07030e050201f80703020c30060132fe20044d07142d070134c907050c070722070130d002b118394f21060201f80703021c050201f807061b040230fd02b11809060188060330fd02b1180f72070f07032f35a3070305071220380900,495) else (0x1ff0306030401ff05040810200601056502144005000180010132e15201f807141c1278080102043c030103f001020404380301040c0202080830030133ad01fe061329430603041c020208180202101020030130a103a20266040240400202023e023f0400592dd90180030101fe0105040830060101fe01090b2d050101fe01050418050201fe01050c040301fe0109030401ff05040810050201fe0114030335ad7d080e040335ad01880b0d2005010601f8010612050406080a09061a060101fe0111150219060101fe01020f130c113e080031ae01c03e0101820501018001015a3291041040050104023e0301380101020e3003015b31d902c91771030c2d080132df02ce0183030e2b0601404002023c040201702f8502e001aa0403018001034002023d04002f33ff0184067203030e080201fc0303060830060101fc0303090c29060101fc0303011d050201fc03030618050201fc0309030401ff03060810050233a7018a08010564030506080e0b0201fc030c0c0920060101fc01020918011f070135af01910f0719050136d7010207021906037a027c0718481901021f02011d023c0f00348301012f850102432eac049003012eef02f001a003010180010132cf301076040132ff10086e3b0500,469)))) else (if page<41 then (if page<39 then (0x199070f02020e060234a7126a07070e0c17080101ff05030911050201a00f02070a050234ad01800184010b100716080103880c11030d13060135af018912140c050133d85101930418050233846e041f11050201f708061b0708060133ef070f02101106410800048a0101338301022d338102022f32ff0202019d3291020231fb010231e60103318c2b0180030131b7057b030133ac067a030101c03f020601df200302040870070131fb146c0301030306082b0306070301c03f030204050301fd0f0729050202180802030306082b030717080232ee03040e3b050301f103122a11050301c03f030e040302a4070f1019070a0703030603052b05052d3001c00f0504270908042f30ff01c044040501c03f05030501ff030204040402a4161019070208070306051c170a050426019a2619070201071009020301050a0e1b07070401fd16290502110960080134a2070e221917060233cb080202030306082b031e07080202a4161019070a150259090130f301f9261907050501991629050202180f080230fe01c03f1c080c060232ee152a18100851070132ec30140c0718034e08015d01c0112e090810164a090131ad01d00a0e040501d0030e030601c02619070307070306180a0231d20201be02201f060332ec490e101148060102e608080511190a0707090f0b0330a202d308030619030b0a470a0101ff030204083006013291552b0301018a21020101ff03020418050201ff03020c1020400700,546) else (if page<40 then (0x40027e03014004020202027c030140080202020678030140100202020e0202040c0202080870030140200202021e0202041c0202081802021010600301140d021518101207022ee902cf2d1218180908070a0a020e01cf22050405050401460a012d018834a50477050233d410644004015b34b60864023e060135b2185f04040202023c030133af02910a441c08060202060202040438030131d2403302330501019e5b318b224018060234a50477100402020e0202040c0202080802025b2d33e0450183030507022d33ab02062d33a901ff03020330070135af7c070e040235af01052ff602cf7c0c092a0601463e7b122a0901060b10160711270e0101ff03050c2405016a200202021e0202041c020208180202101020030135af7c0d17040201fc0309081005020389030b0602040a070201fc0311030401ff040d07091b060101ff0c0c0a040201ff110704061a0601019c2ee902fd09202048070235af7d0c120818060134a70c066a04042f31bc02e70f063b0721010707210c02318b2a1008112818070201b533a97c018304045c32fc0185730705042d33a901f9030533d801857406040435ab027e05040401fb0411030301f807050c04032f33ab01f8070a071017410900,459) else (0x18a308d02d0072a10050a0306013b0c0233fc054039040301e0100f0302044807000180010110010208010202200201200102080102021002016020020270010310100202100802027e0208030101800103200103100404030110100202100e020231cf01e35d3d040318010308080202180103080103020602470400018060100e010504460800018001012d31f102bc0324293b24080134b9063107440502100102080102042002010b040c04110501200102080102041002016020020270010310100202100802027c01031c01030c0408030101800206030110100202100c020218010308080202180103080103040404030101d127020301e0100804030501200103100103080202450400070708120f1907051d430a01018060100c030306070101d70a0f09040301d7091001080605070101e01008070302440700038a01800201019e31cf1623087f410700,336))) else (if page<42 then (0x5b34b8720303432f1003022d35b0020334e57a02032f34bd027304030808020201e333d7060180040333f60f0203038c07080120050133c8160a08711f060110010308021e030110010308041c030132f70d018a1804011010020231d101fb073509570603180802022eea01ce7c73222c02070233d4130186030334d001045b34ce1f030334e801045b34e60204348e070110040102d32e901b02e05b28100f080101f80712060a050220010308020e03013680361c0d040120010308040c03011b02d10189030330891b5101f94050060331fa01e30d501d200602081802021b02d10199030310100202100103080808030120010310020603012001031004020202020449040033d2010233a701022f33a50180030133a106122a6f050133950140030201b5339301053b050233a1063c1e51050132f91b213f040232f91b322e0402338c08402130050101f0080703040602060103021c07014b0738190401124026131805010b060140390612070101e0180703040612060103020c070131fe01e0030d50012610090901338620403906480600,406) else (if page<43 then (0x20010304080803012d31cd01e010143c1d200802600103041c020210100202700103100103040c0403012001031002024d0400181b02d101ae040133fa010233d101022d33cf0180030130b71b02d12908050201e10f070503047d070102c50f080403057c07012d31cf01e0100c06060301e0100c03030678070101e00b060b0309294f080131fc01e10a44040331fa0201de100216270c0802121b033004084507012d31cf4001a01c0606181c440a0101e0100c03033e060201e41b020502850808080403053c080231fa0201de10021606030201de10020d050401e0100c0309050301e0100f030501e01c020601f00c03030638060201e7090c03041c21070202af0c0a0c03091f1940090102c5080403053d060201e0100f09393f060130e21b018301dd03100f41013b0a01181b03d12e040101f00c03091805011802ec019a14040101e01c0303060806012d33ba100183040233fa010433cd027e030201cb2f8501bb01c00719100f090139024c0d0001800101181b02d1018d22050120010120010204010202100201602004030101f00c03030160200202700103101002020c0202030101f00e020201fc02014b0400018001012d35a8020334e5721020490500,454) else (0x208180301600103101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e0105047807010b0d06010701093048090101e0100e01053c060231cf01e30d18040331a902af100414050331f801e0100e0a050301e0100e0109050301ed060b010207060301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22400a0101cf0e10110144060202bf080601073d3d070101f00e01054102060233bc061103080e01050416100f0901390a0101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e0301200103100103040878030101cb04111c03094707012001031001030440020208384003012e52020201ad4f032e04010c0420030110010304081803016001031010020233af01fc0f0c295b06031c041003015b34a70c76011d0f070120010304020e4d0400,375))))))) else (if page<66 then (if page<55 then (if page<49 then (if page<46 then (if page<45 then (0x2d34f102023499018502022f33ce180801830502349e010433f301042f33f1027e04022f319702b10d0102070702070f43300d0201e134e40f0302329401e01f0908032d013f0a0a0235c6010334ef01035b34ed020303a6010403a30104039e0104039b010403970104039301041804026218050333e701800604025406000180010130b71b02d12e5b050230b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a30467030233f83e2f0302602002021b02d1018903035b31dd01e0100f0a060431d501e0100f410116070310101003010180010320020e0301181b03d11d0402018001032004020202020c030101800103200802020206020204040851040001f00f03020418060135df08057b0f11060130a302e0720701100907020180601f0302040850080003af0102101002021e01030e020180030120010310047c0301200103100103020878030120010310010302404003010e022003011008184f0400,371) else (0x2004020202020403015b33e7671f04025b34ce020433f61807015905002d2ec5018003012f8602b2771039050133832e23571905012d5b34a22068040b1208012e2360030201f807030e1005012f2ec1047c040232f3710b071d045807000180010106022003011c01d201f906051d06011c0101080103021010030135ad7e06010b0d0a07011801021e020803010401011e0102180802020602570300349c01022d33f302022d33f10180030135cd69020235c838020335e818361c040101e333cf01800e14050101f806011110050132f37c150a0b050134cc1c040756050001800101080102042002011e01011010020135aa0838560a0c06011801021c04080301060101018219d60209018219d52002085806021e09021c010233c801890d120402180802020404020102550200349e01022d33f502022d33f3018003012d33e8086124050104030b0103120601039c0105039801050394010503910105038d01050388040311100501359c02540300,370)) else (if page<47 then (0x180010159328101a30455030c1420090104021e030104080202020618030104100202020e02020808100301602002022d01f9308601e01c0c06052d31ff01e01c0309031408032d01f931e1280305090b0803041c0403011c03eb02020180010320010301f92f8503ce1c02025d070032e102c9087f0618060135af7c06030301fc03030e10050135af7c150f5c05002d34ee02012f850102432eac03f00301018001012eef039060030130a302da40084e05012f33ce20403e05017c04020202022003011801011c01021e020403011e01021c04020202025b0300022d5a34c70402349d01022d349b02022d34990180030101d001fc020401807c02012105012f35831e621e050102e0150261190501022d358918740c06012d43328f0629110709070f0307070f09071001349501042f3493067a065a06000180010108021e03010804020202021c030108100202020e0202040c10030101b52eef0383303705026020020234817a020301b52eef03b31f040308180803010180010320020603011c03ed020201800404590400,399) else (if page<48 then (0x2cb1573080f0501048931e1043d0403028e33ac04402d150a070108650a17096106001c03ea020134c00102349701022d3495020233e901025b33e70202338f010234af010333d413018003012905110179050101e01f0302040870070133ef01045b33ed011069050101e01f03020438060201e01f020603010d0b03020c070301e01f0306040401e01f05030501ff030204083006020705050806052407021404060b07082140080131e901e01f09040430013f090102ad0c130903080c243d090101e01f06030835060246019a1f07020902131a050a0201e01f03060833023b08015b33ed014039050102a80e1109040430093709011503020401070a260a360a0101e01f0903082d0f31080101ff03063803020a02022d0a0131e920281001971009201803040e2b0d010703090804291807020505073106112807015b33ca2304120c180712090201a001901f090f19100f08035001901f090f1913020a0a270b0134c20103135a26030130fc02d30e0a6818060134c2010333e76d020234f0066703025a1313030132eb0e3249040301ff030204081006015a1b0b030135a90f0829490602060a090106045a1c040435c00a6e080402046008000180010102041c0301040418030102100202040c020208081003016020020201cd30b201e01e0a050a080803021e025f040001fe01050408105e0700,506) else (0x8080202040402010265020034e801022d34bf02022d34bd018003012d34b640310a0e060103860d01020b0501339e427d06040135e601022d35bd02022d35bb020234dd018d02023384018502022f34bd02042f34bb027e04022f34b00840430502318b075e20040231d901801203023485010333df010433d409018003035b34bf7a030334b90140310e050303a6010403a20104039f0104039b0104039701040393010434b9780204080402720805035d34b10c7406040264080002df018a02010386010202ea0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c0202080870030122680201023e0202043c02020838020210304003016c01d00b08090304020734330b014b07092f04012a01b607090f05061f090f260b012d018834a5047720060102021c030135ab027b08040202060202040418030130a402d11e1b050408101f100a02020e0202040c0202080810030134b87b0f610400,368)))) else (if page<52 then (if page<50 then (0x2f34df02042f34dd02042d358b02067a05025d34b701202039060234a908067204035d31f102be0801403108080234b108012057050334b10801710602066a0800018001012e34b7112307070907120e100b0108020e03010804020202020c030101e532fa2b03030d235703022f34bd021c0e0c02043709022d35aa02032d35a8020334e57202032f34bd026b040308080803011002060301100402020202040301038c070107016906006f2ee50202592ee3018068040001b733d4018c03010180010106021003010c010133d90180020234a9080672080906010801020e020803010401010e01020808020206026703005935bb020101e333d4018d030134e601022d34bd02022d34bb018003015b34b207012063060134ab0e6f060f05012d32ab01ff101117500407090103ac31d90e720e05022f35aa020434b971040b046606000180010101e333dd01403113060133da01fc06021c20470702080102041002010e0101048931c5080854080c07012d31ab01f00f0a0631331009020801020c040803010601016f19e802077119e7086806020e07020c04650300,414) else (if page<51 then (0x2d35890180030102983f0402142404081e09012f3583018003023585067a030232cd02b00e0a0707041e4009022d34ba40310402338101fc0608064f21070334fd0106050911033c021d0a0301f92f8502cb0309093b0710090633e401990309093308070907080a0b04067210000180010102020c030132ad181b02ff4b080602020602020404020235b07a0602087106002d34e102022d34df02025b010334b301025b34b1020201e333d7018003015b34b9014039050131d70e2a0a171a16070132eb0e12204905020220203108050101b732eb404906027007000180010102040c0301040408030101e32d33ba02402e0602020e026f04000180010104020e0301040802020206080301040c0403011001037131e66c0e02026d07003481010133d30101019d32e6020132d001012f34b0018803010180010133d010205e04017132a30241040132ff10083e040133e3010232c620020133e8010204b431f01b0301100101080101040101026b02005935b702012d34e702022d34e502022d34e30180030134b10107018934af0801403106080801358a010434e1067a066a0500,419) else (0x181b02ff52040101fc020141040201fc03020401fe01212040050102ff330d103505011b6b01e01f05043813137a0a00018001011c03c908030102020479040035b00102358701022d3585020234ab0102018934a90180030101b633cf067a040101e3319702b00a02030732080233b2010632ab01f80d1b040332a601fd0c03071220070232822901f80a1c02021e40090134a3030a03181c040c34090134a301021211051e1b01230a01338701f80d124821060134a30e08120f12070721100a0101e3328601e70121180712080234ff0d12291807050d0f090134a30312110614041e20060a0132a702912a4504022d35be020634b8010633de2a0a3902047807000180010132c401b11e01c0171810120e09020206027704000180010134fe023e030234fe10304c04012f358306750805010402060301040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135d9010135ad010134ff010134d6010101e301025b01022d34d4020133fc0101018001012f34b8780301018933e17303012e35a267030103dd2ed803914604010801010401010273020001e134d50201358d01022d358b0180720400,443))) else (if page<53 then (0x359a010133e6010103ac318b65030101e0100807040201e0100e030301f008060141050101c0300807040201c0380601210501038215020101c0201807040201c0201e030301c038020401e01806011105013f0505071001091008011c110803052d34da1207070906031e190703060f0b070102f9080703020c08070202df100e0109060a070101c020100f040201c0201e030301e0100e0109050131be010203a7010203a30102039f0102039b010203970102039304020101c020100f040201c02018030301c030020401e0100807030501020d23080709020302110201860c00018001012d35ab066d0a0181060030810180020131d302040539040e280180090001807f020035ad01022d35ab01807e04000180010101ff413b027d050035af01022d35ad018003012d33ad01fc0c092f060233af01fc0d261140060133af01fc0d024431060130a402d20e2a111024070133af01fc0d12251f210701338702a40d261f131f0701338f029c0d262d07030e0c090135d8010435ab027e027c05000384010202ec010202cf01020202018003010240400301018119d60205018319d504027c0406017c01030202027b040001fc020121607a0600,444) else (if page<54 then (0x60202012f01b1040c010e060301b7010901a70802040c040b07030401dc040c01060807032d2f2d31ff01e010060530e31b018301dd030e060601c1030b020807060301e01008010641060201b728080a04045001a807210f11010e08037501a8070708021007050106120f28050401910e0121160a06042d32fb01c0300405319601e704050807060301f107030421050201c0310e051c0502162a01a016080602020108040b07170e040a3505040107070901170a022202af11010f3f060302c9010802bd01081001b01020010e1007035b02a52ed701b3019f1f06052ed7019a01b807183a06045b32af01b707231706043e0107060707090705030703021a040803020c0e021e1a070502840e1122040602d7021e0218050501b5338310110f02080703060502110d0201e11707050c050201e019060533050330e21b01833801a503100f29090430a201b101dc1d04040f061c030601af121f03052f8501bb019f2404062f8501bb01c0031d05051b2702b903081b018a01d61111050601c10602062f8501bb01c303073801a8100b041906052eea1b516a018f1030110805018d0401a229040d100f0803141104080703090c080302ca4603071001030b0803308d02d70208319501cf0a201005050a01b60a20030d050a08031612170307071007080401d12804030904030808031001d010080a0706032e07090b020f05050f08071b08080806080c02319601f00807180207070211190e0703060111080312200601060b06035602eb0e0109100604029f1e170b180601020708060b0205170303010d040101870900,590) else (0xa01b60d040f0a10050a0902510291100f30050301af121f17040302d9082003050f06130f19050508060a201110060402e120020602ca03050e111a0907080601b2019b1311190b06070805308a01c0200804030907080302ca3f0502030710010609030185019f07180439060401d70a1a04040302ca460307110303070331e80e0209060f021d080401ae112a070904010208031a1f050108050202d307060b1719071107090202e02902030517030403050a0b0138010201c03806010523060220200202180102300103101002020801023e01031e01030e0208030101c0200717011106020b029d07050c140e0a04060c02080e0e020e2306070b05021e190713040302b62611070c040308080201af181910040401c02007090f05030c2808030507080703200b020702b63707040507030503070a0101c9040b18090f03010609013801a81b04050330070301c020020501af18191004041c140c0309040f07030c018f20310b05030c08030289083007080505070104010102c9100f110807100f080207090f1907090f070302e2100f200907080703090102b30806015e05023e0102221ab60203221ab50203202002021e0102300103101002020e01022d1ac602042f1ac5040c040238010318010308080201870400,475))))) else (if page<60 then (if page<57 then (if page<56 then (0x609060b1e050401c227200117010607020a07070507040602319802c611110826060302b81f020f08071f070302b81f020f0f1a05020802041724030112060130010220200202100102380103180802023e01031e010306021003010711010f1a07060401b718290601051c070201b001c33c03044902b304022d0e060301b001c03f0509050301f9070f02101a070707130a02029e152c070e040f070218070804111f06031f0804111b05040804240804030f07010185019f07183a0504019f2237030407111335040407050a21040501b201bf1029040401c02018030401e10e090705050202a937040c0c0703020d090101e010090604031b01830401ca22040807040401ec0405030338070202aa0e3a080403029e18290e011e060232c503020c1005042d01e332be071f022f07032fd81b4f01fd020903090c20130b0301c0013707040301f10a0418040202ac03300f0915060202bc010838019f091004063801a807090f05053801ab0d0b04191007030f05230305190f20030433ab04060e0404190f020610090603060d0b041907090f070201c31a0a18040301c0200709010e0602028809100f19130603019f1034100403019f241d0305043401ac0c04040719100904018d01a63003070907030c09022d02e303180404038907030e0901030b08020c0804030c0a150a0a01870a00,502) else (0x33f4070e11111101070709022601ca0f071008071b0509022d32f901b7390b0422070120010201e0100f051d05023010020238010308080202221ab60203221ab502033e01030e0103060220030102ba0503071e23060234a307070404060c0f12110a022d32f901df030508020e0208071907031f0a0101c0300807051d060102ba1509011127060201b001c33203040c12200a180502010c15270e0a060201c0350a050c07060201c00f1107170118070101c020020501c007191e01051307010708061b073006025b319702bc0c0c02020f080401ff0a0e0a07052b0702019f180c1428050207080622081117070202d108061230050301cd01db0703050e10019f3b06010707080301f107030410050201f10707050b050201c80718013905036001980711103806030185019f071804360603019f2435030330fe5a028006030e020f2909036001980711102006041c0c110c180503019f30020501b718020501cf1811030501c00f1203041e01a2013707170603070806030e2a10070301b00718310404019801a618022f050402c931020502fe07180b070e06041809020802bf0611020f0811070502d0090f1108050502fa010602ee0106100f12030633941702080406380707070404121e0307020509070301b718240507050201b7182901061201870700,490)) else (if page<58 then (0x1807080429050434a3070708021021170804029c3f030e1007060301d72404030302e9600301030e060138060107070310010d090101c020180705050201c0201f030401e0180703020c060101e007090f040401b1040c040b03350702019101ac142803050f070231d527074d40018f21090f0702130c0a0e030283111e0f01090509080131b713172403010306080901019f2808210404019f1031030501c00106020b01091820060501c31d100f040301c30429030c05030401ab02020829060602d40420030602ec01070291040c040b050301d6070d130a150a070302f40403090403080306090101c020100f04031907100502050305080201c0201f030401c030020501e0100f03042c0b05030c05040c141c0309030302040901210612060e050201c0300f0603050101a701073011031c070202cb07111017110709160902318e0d1a0a0e0a0e070201880a00018419d40201018419d3020110100202180103080802021e01032419d202052419d1041c04030e010306024003015501d6010709090f070301e0100807053d060102a40b071e12050202aa110601210f30070101cf10190601052b070102b6010702af050901211728070101f709190f0818060202bd1008071905032001c01807051406032d32fb01df03052d34ad08071e050501c31c1108040331c401b60a1f040508020e0208071207072201870b00,514) else (if page<59 then (0x10100202300103100808030102b30806011f2018070201c02010080705012002060301400103200402020202040301019710102026020189070002b201060401d10b100f050301cf14100c04030198070812040501e0100807040301e70c08030401e010090204050301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e30070101f92f851b02b205050903100f11022e0d01018101d0140d2f0502061b0f031d050231f002d6020807110f070202a501075001a8071110050407140d2804030291010f0807190603019d30a901c0290502080703018801b60802310504019f082112070721070101a708120807031f1f080108062a030401b7280818040301c0010507060b380404060b10030503110d280404061b0f190404040309040b031607042d34a10721210707031e090101c030080705050201c0300f030401f0080703021c0601182703020c07050418090101d9080106050913070132d801e00e0b06052b070201e1061206031d06035001af12062011071008020198019f05020a0e112908031b6b1801ce120703021303260b03028f432eac01b301c0050531f102c61102200504019801a60a0e02080711180903432eac01b301c00406019001a6180220011707110901321404030a04100701050304030e1f060301a201b20e310e030d070301c0010507061b3807030e01880800,526) else (0x13029d0e01071d040f0a260a0102b329040f04022101fd020903070e200e240a0102ba2902080b050202c7010502c2010502bf010502ba010502b7010502b3300c0222050101e130f6028f210807020f080202bb010602ac07300908050202be1e190303028918070514050301e130be02e81108071f070107062a030502c91f1907040301cd022e02080205031c090102b82b0c091b050102c9300205080403210406090c0318090c0807051a0a011a02b118270405018b01c007111017110709160a0102bc1d3807040201e9201803040f060101051923040c020c0105040c0c0102d9010601e9010601c52018030402fa0e0907050a060102b32907092005022f8602d1302010050302d9081808100708070801070c02ab08010526040a0406180c0202ca0711101a011d010909032d02df041a01030608080202b329030d120207050304018a0b0010100202180103080840030108023e03012001031001030804020202023c030120200202380820030108021e03014001030804020202021c03011030020220100202380810030140020e03014004020202020c030108380202202002022001030818020230100801890400,437)))) else (if page<63 then (if page<61 then (0x1a11f3c030201c0201c030201c030020301e010020301e7090c030401400103200103100202018d04007e01e0110b0309060201e0100c03030638070102c5010602c0010602bd010602b8010602b5010602b0300c030918060101c007191c03050201ae0201e01505020111080101c0201c03040d3807030603030e080101c020020501c11f1c0309050201c0201f030401e01c03030608060101c020010f010e05070101c007190718050301c020100f040301e0070907080302018c080033e10101019d32c6020132b0010101fc02017004016001014001010105041802011d330801300101240101220101019f1e2a030301bd0327030334a307180a20180602019f1e301214050101bb05201f0402019f340205061d1e01021206011001010105041b2418060301be40020401e0071701060e060102bc23081601070d070101e01e01090b050101c0201f09090501019f10410303019f1031030401c020020401c7010501af1819100f050234c12a071001020c070201cf0828080706060104010102018b020002bb0729070927060113029d0e0107021807052d01f00f09011703130a26018a0b00,427) else (if page<62 then (0x20080202040408030120200202201e020230010310100202300103100e02030101c020100e01018f060001e015020701053c070101b001e01e030501b001f0020601e0100e01050438070102b20e33030502c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060101c02002050183019f0d1e161e010908022d02bf043a010306070201c0201f030401c03e020501e01e010504080601141d0b05030c03018e0800101002021b02d1092004031c01030c0440030120010310023e030120010310010304080202020638030170018c030c060a312308014001021001020420020101c00b10081c05010818020110300202201002023c0410030101c020100f040101bb0c2406040240010320010302b13c060510050304020e0301400802020206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504018d0a00,353) else (0x40418030102b10d02082019170701062219070315060131ef400202103002022f85038a020320200202200103101010030101f92eea1b02d20e2206052eea1b02e003100f1907090f0a0140010320020e0301400103200402021c0308042905031c030809081c030c080101d70907110f0a10050a090101e71803022b050201c00f300302041f070201fb04030d040232af01034001032008020202060202040103019f302d03040301ae0201db120f0104070202ed060a0303050201c02019060208060104872f8603a909070501328302ec12020705060101b71811180705030191080001e0100f03023c060101e0100f0306050201e0100f05040301e01f020501f00f03020438060101c0300f03021c060101c0300f0306050201c0300f05040301c03f020501f00f03020418060102ea32f91b3711050101c0201f03020c060101c0201f09040201c03f020501e01f0302040806011c0103071101020408031c0407110303010306090102e0100c03030604019008001e01030e0240030120010310010302043c03012008380301400102100102022002010818020140010320010302040c018f0400,428))) else (if page<64 then (0x2c841020302dd010402d9010402d4010402d1010402cd010402c83804030202c83306030305014001030802020301524201bd030e3111100101950a0002bc010602b9010602b4010602b1010602ad010602a81804031130060102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e1006016a4402019a1f0504081103021a0c0301bb14200d0309060101c020020501cf111c03030606010284010601c80e113a0705060101c02018070302019407001b02cc020c04031b02d10920040210010301f00f03020310060202b8050a100840060120010310023e03012001031004020202023c030102ee050a1008053b070120010310080202020602020404380301050407200302042708012020020232fd0103018731fa0203301020030101f0030c091b1d1f070140010310021e030101f00f03060734060201f0030c091f1c060240010310041c030107140d0f0818060240010310080202071101061805042f8502d307060b171907080202061801910400,383) else (if page<65 then (0x1f80703020c30060102b93807030e10060102ae37041408050201c0201f030204019807002001020801020240020110300201380820030140010308041c030140010308100202040c1003012020020233b50103200103081802023e02080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806010197060002ba010602b7010602b2010602af010602aa010602a718020507030e0a06011107020b02a60417060402040e300a0101050418060111082809014201b607031e1a0711080201c0380601050c0602080708012b07050903100a0102b30428070e03010f080102a7050901070801112008080b0101c0201e010504060102b70318071105030f02ab041404060b032d09020711133507050202cb281703210503221a02010306120102040301960c0060010108010204400201103002012801012401011e01011001013801023c0408030140010304020603013c010238080202040401950300,371) else (0x2a7010602a31c02011130060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d020109180701221d030608110203019a090001f807030213050202b7030401070948070131d101f807050c0e410701349101031808020233d01f020302b7071803035b33e6020402ab11070140050120010308023e030120010308043c030101f80703052805023499010320010308010334c6010433ef010401b53393020402be010502af1801100402020e0202040c30030132d801e00e0a07052b070101fb04031520050201ff030528082806014001020820020102b007070a0e23060201f807051d200502021e02010201f6020104180b150b1d0a0110010202ca0f0622190710070101c01f1907030d060131ef400202083802022f85038a0203202002022018020233ab1010080401400103200206030131d902cd041820240602018b0201c03d0502040602110a02400103200404030101b90720030401c01907190602060101bb061f1f03010199070001e0180703023c060101e0180711040201e01f03020c3001980700,403)))))) else (if page<77 then (if page<71 then (if page<68 then (if page<67 then (0x1ff120a202405014001020420020101ff1216191f050103901e020101f90309020c0c0429080201fc03181028050210100201202004030103120a0704021321080260019c03091f280d070201bb06200304018101c11d03160503070103ac01022001030202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a8010602a53c03030e1006012eae0103432eac03ad02019c05006d01fe0160040120010201fc031111040201fc030c0c0a05020401020240020133ec04033b040110010202af1c020930050101fe01091b040301fe01180c1d230601400102040102022002010818020101b90719071906060120200202201c020201fe01144a04033e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a5204033c01031c0402023c01031c0202030101b001c0201e040201b001e0020401c0201c0201019b060003b1010102b6010602b3010602ae010602aa1c02011130019a0700,393) else (0x1c03f02060f06032704060306071808030204080902060e13170a07100701040708012805052d34a6042117030e070909011a02b1010b1f14050202140401a00c001e0240030102f0010220010302043c0301200103020838030102a20d130b0402029d01060e110635070120010302100202040c0202080830030101e0110806050429070101e00502170128060102ea2102023e0220030102041c030101fe01060e3405024001030208180301018b01c03f05040811070140010302100202080810030133ab02130d040120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe0105040830060101c5020c1418050201e31c09080f210601232001de01051a06040216200b0101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e070001fc0309080b050201fc03120a4405011c0440030101fc030c0c093f060102f0010220010304023e030133e8040739040101fc0303250402200103040838030101fc03121e040220010304100202020e0202080830030102b11c0308042c060103031e04031127019d0800,424)) else (if page<69 then (0x14010101f8010611311206010e010102b00d23100c0501400102380102040802010c1ad802020c1ad702023c0102380802020404020102b445020202cd010402c8010402c5010402c1010402bd010402b8380403040140010308020201a5040002bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c18080102cc010602bc0c041904060e070102b00c0305070c10190c0901010e09181908060301c0300107010605070101b70927090f050301c0300807030201a4070002be32f952030120023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c020208083003012f8502ea0203202020030140021e03014004020202021c030140100202020e0202040c020208081001a1040001e01f03020408300701018b01c31c2003060602018b01c03f0302040602018b01c03f060318060104111017030e06020703021c1703020c0802018b01c03f03051b02da060a20050501c0011f1f0504081001a00900,381) else (if page<70 then (0x2e308d02c91f04030c030c180419060201f10711010609171108025001a8070a07012f08080230bb02c91f120707060101f00f0302073606027d19d202037f19d1020340010310020603017d19d202037f19d102034001031004020201c0012f0107030401a9080001f0080703023c060101f0080721040201f00807031e050201f00f020501f80703021c20060101c0300f03020401a807001001020801020240020120200201380810030140010308040c0301400102100102300802020208020130100202300e02023801030808020231990103380103080602030101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a609050a1e0320070102ba0e0118061a09070102a3030e1028050302f506220304061b071904030711101b0d050302b30802022e0807070201b70a2f0b040301c0300803040301a6070034fb01015001010801020440020120010201f00c020301f8040320040101ff110709171c06011801a50200,377) else (0x1fc03091820050102a1030a0334050202b30a17101010060133ab02080b0401339001026f32a3020201f72eac039d03022f851a02c73c040202d90804020e0226070233b20103019d32970c0201ac050002b007030202084107012d34aa02032d34a81003022d34b00203080802025b34aa0f030334aa070803035b34b2020402be010502ab01070140050110010308023e03014519d202034719d1020310010308043c030101e5020809073006012d2f2d31cf01f80706032d32ab01f8010605032d32ab01f8030421060201ff03020c10050201f807140d2f050131d101f8070f12012e07012d34ba02032d34b8020310010308010334b1010502be010502b7010502ab0801200402021e0202041c020201f8070315040301ff03021318050202c007100c20050101f708062a0402040e11110805020c030507150c031808012e30c1028a02280f11070133b301024001020810020101fd070f040e200f070132ab01f807070812210702020e02016f31e0400302083802026f329002033010020233ab0104019d32900709040230080801a90400,406)))) else (if page<74 then (if page<72 then (0x1f00f050517050201060809010f0820080101ff05040118021d070101f00f062204027601f0060903061f070201f00f0302071c060201f00f0a1806050201f00f0c18041901b00700441a940202441a9302020e024003013c01011001030208380301100103022002020818200301300102551a820204571a814003033e021003010c010101ff050108040301fe010504053a060240010302080803013e0102301002020e0201af030001f00e010938050101f00e0121040201f00f020401fe010918200501019d3290040f04016f32c30c030101c03e0105040801ae07006f32d202010c044003013e010101fc0303150402100103040838030101fc030903152f060101f00f030618230601100103042002020818200301400102300102041002010e01013c010237199202053919910208360502301002020c04020101f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101f00c020401f9030321040201f00f09182001ac0600,380) else (if page<73 then (0x106050913170a0701083802023e0208030101fe0105011b20060202040b10061a060201fe01051c0719060201fe0105012a1107070140010302040403014c0401fb030b0a26070309014001020802020102b007070a0e050402b007070a07070220080201f80705130a1f0101b7080003b1010101f806011130050101f8060121040201f807020401fe01111020050102b001070d2d0801b6070042010140010101fc03123804012501f8070315072707010a010140010204080201380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002c950020110023e03011004020202023c03011008020202060202040438030110200202021e0202041c02020818200301018731ca0203103010030140020e03014004020202020c030102060801b1040001f00f030204050201f00f060338050101f10608050537060101f00f03021c050201f00f061b04025b32b301f1020c09060301f00f0306040301f00f05030401ff030204040302aa010832b301f001020b010702182001b00b00,395) else (0x1fc0309030401ff03060810050201ff040d030401ff0405080b0520070101fc031216040201fc0303190c1906011401eb0a0a0d03110c01bc09002f850102432eac03900301020240030130010102f001020401030220020201fc03110b0620060102f520080e04013c01023e02040301040201bb03006d01fc03030301fc0201212005014e0201fc01040d2b0701ba09003c0101020e300301021e02021010200301380802010401b902002501f807030202010732090101f80703020c30060101f80703021c050201f807061b04022d2f2d31cf01f80711070301f80705030401ff03020c040331d101f801060f0210070201f80711030d050203040e030c0406025b31cf01f801061106042d32fa01a907070a0e0220090101f90605130a1f060102b007070a0707041e080101f80711070c050201f807031e031d060101f80703022b050202b00703040809060301f10707080405060301f80714041805020b02a50703040810070302b70302020a0e1111080101ff0819030c080901b80800060240030101f80304030e31060108010302103003012d32ab01f80711050332ab01f80707080210070231d101f807110e0221070108010302200202101020030101ff140e0e12050101ff06020402040e2a0a01b70600,473))) else (if page<75 then (0x18010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c504007e01e0100c030306070101e0100807030201c4070002023c0301020602020404380301020e0202040c0202080830030101ff040e030201fc0309092a0501021e0202041c020208180202101020030101fc030315091b060101fb04031e0402040e031017050101dd041e0504080d01c10800038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c0202081802021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a080101fe01141419050132a401fe01140a0d1601be080004023e0301380101020e300301021e2003013c04020140020201bd040001fc0303060830060101fc03030e0729060101fc0303011d050201fc030306182001bc0700,395) else (if page<76 then (0x2d33ce200302101002021808020233d01f020302b70718030333e8010402af11070110050120010308020e030120010308040c030102ec092003020818020210100202100103080808030120010310020603012001031004020202020401c9040001f0080703021c060101d00d0502080514070101e0180703020c060101e0100f03020401c807001001020801020220020101ed12060a1805012001020801020210020110100202100802021e01030e02080301200103100404030110100202100e020218010308080202180103080103020602030101e01008060101c706001001020801020420020120010208010204100201181b02d129040201d31008080c050110100202100802021c01030c0408030101e00711030201e01008070401200103100206030110100202100c0401c50400,307) else (0x206020204040801d1040001f00f030204050201f00f06031801d006000e0220030110010302081803011e0210030120010302040c03012001030208080301021e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c04200301100103040818030101fc03030e0b140601101002021c0410030120010304020e03012001030408080301041c020210100202100103040c04030101f00f05040118060220010310020201cd0400181b02d12e040101f00c030918050102a4030a070c14060101e01c0303060801cc070020010120010204010202100201101004030101f00c030301101002020c0103020202030101f00e020201fc020101cb040034d301032d34aa1003022d34b202032d34b002030808020234aa0708030302be010502ab01070120050110010308021e030110010308041c030101ff0305101801c90600,338))))) else (if page<82 then (if page<79 then (if page<78 then (0x804020202021c030108100202020e0202040c1003010818080301200206030120040202020204030133d018020302a40711070101d9060001f807030e1005015201ff050c010f01d8070006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d7030001f8060111100501040b040c0401d60600080102042002011e0101101002011801021c040803010601011c010218080202040402010201d5020002b4010502b0010502ac010502a504031110050102b118050604012d33f3020233ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c030110080202020602020404180301101010030103a0010220020e03012004020202020c030120080801d10400,313) else (0x60201e703005b34b6040301e60500080102041002010e01010801020c040803010601010c010208080202040402010201e5020034a40d01020b050134e601022d34bd02022d34bb02022d5c01b532fa0c05025b34b9020334b1010402be010402ba010402b7010402b3010402af010402ab08040201e4050002021c0301020602020404180301020e0202040c020208081001e104001c02ea020101ff030204081001e0070002041c030102080202040418030102100202040c0202080810030101f8060111070501021e0201df040001fe010504081001de070004021e0301020618030104100202020e100301041c04030120020201dd040001fc03030e1001dc060001e133ec020131a901022f85010203ab0103432eac02f0030102022003011801011c01021e020403011e01021c040202020201db03005001fc020121050130f201fd07030e070701da080008021e01d90400,342)) else (if page<80 then (0x284010101ff010101fb0289020002020201fb040002020401f90400020404030102060201f7040004020603010404020108020201f5040035b5010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f302002d01b633d501f2040002020c03010206020204040801f1040002040c0301020802020404080301121ac60203121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed04003381010132d3010132960101019d31e6020131d0010104b630de02011001010801010401010201eb020034e901ea020008020e03010804020202020c0301080808030110020603011004020202020403015b34aa08030302b7010502a40701070101e9060006021003010c01010801020e020803010401010e010208080201e70400,313) else (if page<81 then (0x1ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101f1010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d020002900101028802890200,278) else (0x1cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d0010101cc010101c8010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001da010101d5010101d1010101cd010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f202a70200,278)))) else (if page<85 then (if page<83 then (0x196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a9010101a5010101a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b9010101b602cf0200358a02cd0200,280) else (if page<84 then (0x1910101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c01010197010101940101018f038d020001a8010101a4010101a00101019c0101019701010193038902000197010101930101018f0101018b01010187010101830381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019902f70200,278) else (0x6301015f01015b03c102007201016d01016901016501016101015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a03970200,250))) else (if page<86 then (0x4301013f01013b03e102005101014901014501014101013e03df02005301015001014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015301014b03d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015e01015901015601015203cb02006701016401016001015c01015701015303c902006901016601016201015e01015901015603c702006b01016801016401016001015c01015703c502007001016b01016703c10200,216) else (if page<87 then (0x2d2ff404cb03003504ca02002f01012701012301011f01011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501013101012e03ef02004301013f01013c01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014703e10200,220) else (0x2b37ab02002b36ff02002b36fd02002b36d302002b36d102002b36cf0200018701015901012b36a3020002018702012b36a102002b35f702002b35f502005f35f202005901012b35c902005901012b35c702002b359d02002b359b020002bb0101029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd020003820101019b01012b33d1020001b301014301011533bb02001533a502002d33a302002b32f902002b32f702002d32c902002b2ff10200152df702001804e70200,204)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052).symm
def seedValue (i : Nat) : Nat := bankIn (if i<5612 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<5612, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨1541,0x6eac1d60a004c81c40c2030,66,0xda0a3c0fa621940b9817b10ec299c5cd07b40a8a151049509240fa05438a8395042a04540470687c10f7e357c53d8d6020e05774373905a2bb236000a3001414e2332caea8d2900244f60ae695c30a8218e831c860514b449d478f93b827844f509eb89d80a4c42105008c1e1304302c523144728c251cca5e15eb⟩,
⟨1541,0x37560eb05002640c2030,18,0x3ef892317fe251450013d82baa5764aee8c000c0a49d46088a01183c2608a3095eb⟩,
⟨916,0x1babd37e7401d60a004c81c40c2020,39,0xe5065b86b71a524fdc3cd15c31a282490ae20620128a57188ec91f424ea3c7c50083ff1816206038507740f3c18146658a670c44528caf58a5a183c27604c115d92baa33e45388a46⟩,
⟨916,0xdd5e9bc1d60a004c81c40c2020,51,0x358c93f0d1410ca35800bc817b10ec34a4009060a1734570c2a20943128824a875e89240dce20081ca0bbf0c3c4168aec8a6714e2575493a8f1f27a44f549eb85262108280460e0c0b28c2206038506050c44528caf58a5a148c30784ec0982⟩,
⟨2000,0xd3769044960eb,4,0x128a248c9ec1275⟩,
⟨379,0x37560eb05002640e2061,75,0x30a440c886502a436e05a513fb217832e485f0d1402e636c00bd8b9a14ce38342a2882f1ac0357c75e89241a52004853d95e420e01b9c40115c32bba150431d062c0c5a18e4315905a19f257a0aec839414e2575866595d50fa020043850a5a192647648fa12751e3e4ee09e113d427a44f549eb8526210828044c10c1c183c302c523145428e657ac40c0605⟩,
⟨916,0x37560eb05002640c2050,42,0x2ca0b340acc2be02db0aee1ab22c4030f861e13b03070a5195eb1030181431d0a6817522918aec15d327b633e45ff8a00140226089ec0c111b0034f48dc95d52bb2577460f11f423b230000bd8c0b⟩,
⟨379,0x1bab0758280132061,44,0x195e35644568aee10dc295852d83941b0029a069e8bff175246e450013d82baa3304aec8ccd2bba30000bd88180c0a5324af591d923e84ee09e113d427aa576caec15d327b627606088a01183c26086058a46⟩,
⟨916,0x6f5f6a1a6e0cc83ac13209104381c40c2049,24,0x1c3e18504be086e0f821efc30085ec0fc01854a5e146113b0280431d13d814b420048ec91f40fa030784c10a7c⟩,
⟨1541,0x6d43645a4007581f40e206102d0124040005,24,0x16682d5051b861f0c3c05cca50946f297452e03ec09d81838307853415d82ba64f6c52d080123b247d04c10a7c⟩,
⟨916,0xeb05002640e2061,75,0x18503e087bf28c052e4a5114a01b6018788b610be177e4978689138f27ee344c302839420de5694ac315062a0a54106b00d6720b433c85878a7c1002296865a93b827844f489ea89d82108307066715e22bb628005008c110fa0579c9f493d42b8c4e3031d098214d02ea49ec0a462bb0574c9ed80122b863c7c6c00d3d2372575c60f11f423b257940bd8c0b⟩,
⟨1541,0xda86bd358e17807303901000790340160092041,9,0xb3f16da2d646180b75138223b0aed890c⟩,
⟨379,0x758280132061,60,0x167e28dc2ca061f0c3c05cc2b30a560b6c2bb86ac86e10bc45180a5094702990531ca63060515002ffc65503941b0000485340b991a7a570c31d0ba92718579caee87d0237228009ec13e92bca575c0bd8a46181647648fa0f1f27704f089ea15d82ba64f6c4ec0c111402260860e0c1e⟩,
⟨916,0x1a6e12585001d609804001c4082020,9,0x4dd0bf412d840095c60fa04f608ec91f4⟩,
⟨1506,0x37ae0eb04c01c40c2030,23,0x570c00904b402300ac86498f1f2b8e0b142930b8827ae5764aea8a5a14a20e50a308653183c27604c10c11⟩,
⟨1556,0xce8092c2300980450160092041,5,0x15c3002457100ae95c6⟩,
⟨2016,0x3374140060026c13008002080ec04001b,5,0x60a09ba151024b892a⟩,
⟨1506,0x1bd707582600e2061,21,0x61410042e2052885e207283c7c608942012481f80a308653140242102930c1e13b026089eb9275⟩,
⟨1506,0xdeb83ac130061,18,0x27d84b60c282ea4ae313d814a05754aec95dd18001788a100f1f27b626086088c1e⟩,
⟨96,0x3ac130061,27,0x2ffc0860060002412d8aec95c317525718aee91b914004f60af295d72bd617888ec91f41e3e3044500898218380b142930c1e⟩,
⟨268,0x1bd707582400c2049,2,0x3e3080c⟩,
⟨280,0x1bd7d3783ac0e2061,28,0xac014f429b09241004046000915c3214e3e987d38faa02182968aec8a512baa49d478f93d7130430442931084183c195c0bd8060⟩,
⟨109,0xdd583ac0e2061,55,0x49685df907005c431c463b856600da0d781aa15d91a2801f8437043f12ac29401ee03fa0bd817e8300801202180e7082a08012b863ea89c606150fa046e450013d8023047648fa0f1f27aa4f6c4ec0c110a4c280460f09820cae05ec0301413285a5184a5e15eb⟩,
⟨109,0x6eac1d6061,14,0x7d5010c27b02940aea95d92bba300003695eb27b630440bd8060⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨96,0x1d6061,65,0xc814f82cfc48f086e17fe165004b861e0bd81f7c2b314a028be50a0a65009f28205044a07140d28de29a03dd011907e22940009039c10182e64aec95c31f5425145d4938c2bce57743e811b914004f609f495e52bae01b432b817b00c030705008c1e182227604c115d82ba64f6c9ea93d41e3e47d08ec8c93⟩,
⟨109,0x334424a08e04001f20f407503a01920a004c82280b2011,18,0x5c09230013638442be1506200056986f1925e1368416495100121a52570cae20b8f⟩,
⟨109,0x1ac9cd1092823810007c83a81920a004c82280b2011,16,0x1af837849b213bc201c01b498395dd27e041649510d871a52570cae20b8f⟩,
⟨268,0x33a024a08e03c81d40d805d02b81580a004c822811005b,15,0x48c024f8e852a023be477b0510136841649510d292b865710ae30ba7⟩,
⟨280,0x6eaf4de0ea04001f40f207103781b40d4038,12,0x18bc30844848c441a2c332c6378c862bac5774aec95d5⟩,
⟨379,0xcd1088423810007e83b01c20bc05d828013206102c8104022005,10,0x84d8fe5271e433c800057c01362e00a8715ae⟩,
⟨988,0x3757b50d64e68849419908003f41760a004c82280f20710308164060011,38,0x9d592821bde49d868c1237244437c83d8923010dc4e800bd95ae2a625414a81150100c050b4a6493f020b2004869495c32b88327c3e70c6f2bba0fe84ea09b4297857ac93692a2⟩,
⟨1506,0x33a024a0cc04701b00c9050026410e05b,8,0x2460127c7088510136841649510d87⟩,
⟨1619,0x6f5f5939a212508c03f819c0cd04001fa0ec07083681740a004c822810007903401840b2011,31,0x38b472b0ce00a4a15689d6135412103f949de936519ba433c86890000af8026c5c00060285a53249f800121a52570cae20b8f121826d094292a2⟩,
⟨1978,0x6d4353a0c9063821c0e206f,7,0x2bfc5778c551c9e394caee95d9⟩,
⟨109,0x6eaf4df9d012504001920a004c82280e206102c80c0040011,70,0x5df862324fe2f249de928e2756238471d01ae247a1ee868c0df20f6248c043713a00ca656b8a8715b32a0e0f70a8315052a04540494285e21a28046064f87ce19482e9c63787dd16f62430679806d285a528ca6495dd27e05764aea92a213a832181f689b429780180aeb00141b0e34a41b6807e0024570cae215c6282657ac1fd0b8f⟩,
⟨1990,0x6eac49410107c81c4060020,13,0x9570bd021b868a0d1827404ac095892a828c257ac4da12a2⟩,
⟨2015,0x6eaf4de24a08083a81000710350140060020,24,0xf6221b868c13a025644aa468a01180f9c31bc3ee890c19e61f18a5e14c92bd65774aec95d513684a8864315d6⟩,
⟨2060,0xcd104001f20f207503a01920b80500274132087,9,0xd7c277837906f184aa200014406c39066⟩,
⟨2060,0x1babd4ee68849410007c83241400990450184040011,35,0x4bb075893a01bf048c07408e112aa45418ad215a624bc4fdc5590d140222025c2be080c260e4198030142d2bd657749f815d91368416495100121b0e34a4ae195c4⟩,
⟨109,0x1babd37e7404940c9050026411407103080c0040011,22,0x62f08f60fba24004860cf3101801b49e895d62bba5764aea95c60fbe0fb4a5e15eb07f427504da0060⟩,
⟨2060,0x36a1b23cd106642f810007c83a01b00b8050022c10007d0388184078018,9,0x94b1876166892d849a2b4a5438a829502⟩,
⟨2390,0x6d4359224a0fc05f02000f907503a01b00b804001f40e2059,10,0x5c0894b246030ec923925b2bba4fc04ab89b4⟩,
⟨2434,0xd4e872038c19808e03a01cc0e506c03241700a004c822010c05c01e008003a011,12,0x1a784b4c81c0ead1d584af4559030c05c4111473c8e81⟩,
⟨2520,0x1bd7d37e74049410007c8324140099048022c0fa0710308164060020,66,0x9aa1323264a4b5054f12b325d63c4095e8aef0b682ac80e581c90618081410182ab1304318c61d8c21129600042cd009709345548aae15492a245460ad215a22b4256984ab080c12ae1440a09942d29ac332c4ea105925440fe864303ed07385710ae309b4297857586c88f031e3c419898395dd00c04fc0aec95d5⟩,
⟨2630,0x33a024a0cf050014009904582000c205d02c80f0060020,9,0x5c20bdc16d043b0f1010dc2e005c089b4⟩,
⟨2673,0x1ac90fe078039010007e83e41d00e106c035019a0c905e028012e088,8,0x26a84e1c81c128122103ac499392ec⟩,
⟨2831,0x33a024a11885001c00a004c822c100030,13,0x57f0b8421d82da086e1e204e804da15180934544828815c6⟩,
⟨2832,0x353a11c08003f41f20e807083241780b8050026411005c01e008003a011,20,0x15640c3053882e22004111473c8e812bb25418ad315ae2b445548ad215812b4a49789fb9066⟩,
⟨2520,0x3757a6fce809281f20c905002641200710308164060020,54,0x88410ef264e4bb057785b41564072c0e4830c040a080c1558b10161e000404d8a460b1c1268ac095122a305694ad3125e27ee4a1468a09d80a20504ca16946120b24a883ef83ed297857ac1fd09d4136801b41ce15c42b8c419898395dd00c04fc0aec95d5⟩,
⟨2434,0x1bd7d37e68849419808003e41920a004c822010c07d0388184040011,34,0x4c10c63187630844a595522a921668ad215a10af84978800100e1cf250b4a6b0ccb13a841649510c8607da52f0aeb1066260e577403013f02bb257544ab89b4⟩,
⟨3071,0x35939a212506602000fc07c83a81d00d8050026411601c,32,0x20fc43d469b10ca26a44e8081d923026c83c809ba124724bc4970ad195a729f83f84a89150f2a1a400024d057c0a2057749f8105925443c486c88f1e⟩,
⟨2060,0x1bd7d37e74049410007c8324140099048022c0fa0710308160060020,66,0x8f110e915d63da8ac795612a305684ad3125b18c62bbc2da12ec187630845e481cb03922ac84a5861c0c3c0004186059a012e2ffc10282030556260840609571a2c1440a09942d2946535865a8ccb13a8416495103fa190c0fb41ce15c42b8c26d0a5e15d61e24364478d8f041e3c419898395dd00c04fc0aec95d5⟩,
⟨2434,0x1a9d08e04001fa0f907083241780b8050026411006101e008003a011,23,0x2ac8538859220042c4073c8e812a0c5698ad715a22aa45690ac095a524bc4fdc83313072bba01809f815d9⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨2060,0x1babd37e7404940f906482801320900388184060020,53,0x10ef22102bbc2da132725d8072c0e48ab200020c30037020504060aac4c1058e0934560458795122b4a569892f13f7250a345040609d8260e41982881413285a5184aee93f02bb2575482c92a20fbe0fb4a5e15eb07f427504da006000da0e70ae215c6⟩,
⟨2434,0x1bd7cd109282000d8064828013209004581e40e206803080c004001c,43,0x1adc3cd024f124819e449505ee12f815dc18f0f960414080c76482ab1cf254b8a8195102a1e400024d057c0a20504ca239461196a41649510f121e363c7078d0f0312181f381fd039c2b8827504da14bc⟩,
⟨2520,0x1a9d0e603f41d80e1065032411804c,4,0x154c4c9c9760ab2⟩,
⟨2832,0xcbb04401200500180080018007,4,0x37e0b4c101839c⟩,
⟨3072,0x1a9dce806642c00fd076032414009904582000c205c02d8140098020,11,0x17582da06231e202760aae15132a0454047818f1e⟩,
⟨3083,0xd64e74033011c06c02e014009904401840b605602a00f004001d,8,0x204c16d059d840e200411147408e79⟩,
⟨109,0xdd5e9bf3a024a06482801320900388184060020,79,0x40947b3955b0f2043bc4ec05e70bda24903cd06b715de097c2da01cb039e07241028ec90556302c600030c06162c40000809b0f4c165c1d9858e0b3a260868a0ba70230327c5b38b4e16f62e3c3e708fb18de1f744860cf310183c787820f031e343c7078d806d0fbe32181f683fa07380180a09942d288e5184a5194bc299257acaeb15dd2bb25754ae215c613a826d082c92a2⟩,
⟨2060,0x6b2449410007c83a81b00c90500264122087,12,0x1af84d9070b125b24bc36f898395dd27e041649510ebe⟩,
⟨2434,0x6eaf4de0ea04001f40f20710350140070030,11,0x1f3808c0c6f190c1f74a5e15eb2bac5774aec95d5⟩,
⟨3072,0x3757a6f07502000fa0790388140082030,4,0x13ba260868b090c⟩,
⟨3089,0x6f5f4de27e0e707281d40da066032412208703c81c40de005,18,0x7ba8da51fa62bbc57f8c2103042ac89870ccb2bba576465207ba190c3224aeb15d5⟩,
⟨2543,0x6eaf4df9d012504001b00c905002641140710308140060020,63,0x27bc2ad05b4065237cc204840e05c62cec06b05970b1c4af02be0eaa1f4a3f48608955229f25438ab095552a265410a8115010bc42e9c5b38b4e16f623ec3dd0c6f190c34506448c000fba2430679880c00c050b4a5e14c92bd65758aee95d92baa56f895109d413683af803680121a52570cae215c6⟩,
⟨2543,0x3757a6fce809282000c905002641140710308140060020,20,0x191222f83ee886e19e64e808331065171e27bc03014bc2bd632d4aeb15dd2bb257544ea09b4⟩,
⟨3102,0x375624a04001f40f20680308144060020,11,0x4e804bc8b150be624244e10d16299257ac48609b4⟩,
⟨3255,0xd37e74049411c06c032418c0a004c823811408803c81840b2051,20,0x35c37c874e9501246017889d00b7b162a01809f815d92baa34a400a00122b865710ae30b2b⟩,
⟨3512,0x1babd37e74049410006c032414009904381c40d406102c0144060020,39,0x49fcad713272a04327c9d005e219ba1f8443708f2138223ec45f12851a2830786378c8627a250b4a5e14c92bd632d4aeb12a213a82ac855d090c19e6203003680602bba5764aea89b4⟩,
⟨3512,0x3757a6fce809282000d8064828013208a0388184060020,45,0x2eb0b1c4e80194857c246039842550e1129f65418aaa0b1d18ee1f846448c881b7032dc679880c00c01440a1694bc2bd65774aec89d4136841649510ebe1656393c6d28aef15ea27bcaea806d1a52570cae215c6⟩,
⟨2543,0x1babd37e740494100064828013208a0388184060020,52,0x213a2384adb907f03665594ab115661ee84e2499b9326247a37c845508be139448c0437131019e64e80831906620ca2e3c6dc0da51c9e2ac85778aba15ea2cac4f78060196a5774aec95d52b7c4a884ea09b41d7c01b469480140024570cae215c6⟩,
⟨2015,0x3757a6f12504041d40800388140060020,11,0x32243ee87df297857acaeb0cf30f8c5774aec95d5⟩,
⟨2212,0x1a6fce8092823810106c03341920c6050026412208e04501e40c2051,20,0x274021b847588a4257a32dc75515541dba57749f815d92baa416475f09fa254424304da0b2b⟩,
⟨2212,0xdd5e9bf3a024a064828013208a0388184060020,46,0x2bf85c210dc16ac2be13a01fee400083190651bc42290a81951329f053d86a98da51c9e2ac85778aba15ea1f7c4860cf30f8c27e84ff89ef1a520180a1694612bd65774aec95d52b865710ae312a213a826d075f006d⟩,
⟨2543,0xd6484001f20ea07083601920b80500244116088,17,0x122d248e497097112e624a4568cacd8eb229f653e0a7b0e5c1fa84c1caee93f0⟩,
⟨3255,0x6b273a024a0a004001f20ea06c0324140099048822c100030,12,0x248e56989180b0f274027bc98395dd27e041649510ebe⟩,
⟨3512,0x6b273a024a0c884701b00a004c822c11006102d81580a8020,12,0x1816163824d15032a1c53e0a7b85102b8c26d082c92a2⟩,
⟨2014,0xdebe9bf3a024a08003601920a004c82441160710308140060020,34,0x30d0ab215de3f487e987de1cc236e05b38b4e16f623ec6378c8619121f744860cf3196e0180a169461294652f0a6495d62bba5764aea89d413683af87818f04⟩,
⟨2014,0x6f5f4df9d012504001920a004c82441160710308140060020,19,0x322445f07dd10dc33cc9d0106620ca2e3c3ef0060297832d4aeb15dd2bb257544ea09b4⟩,
⟨5612,0x6c8c4941fc0fd07802000f407803841b00cf06682f01740a004001e40c2051,12,0x19fa341c99c13362500442099389ca162a01804da0b2b⟩,
⟨3255,0x6b273a024a0a004001e00d806783341920a004c82441160800308144060020,36,0xb8416d04370f10274057b02f7090c201440386798e79196e0180aee905925443c70a8995a729ec56b8a8194f82b0053e42c7049a2a1c53dc72e0b2b1d7c1440ae309b4⟩,
⟨2014,0x37afa6fce809282000c9050026412208b0388184060020,33,0x57f0b8424302da086e19e63c409d0106620ca32dc24d150e2a2653dca7b0ab215de397055d0af516561f782881461196a5774aec95d52b8c27504da0ebe⟩,
⟨3255,0x3646101078038418208003c81840a2041,4,0x13942c549548060⟩,
⟨109,0x6eaf4df9d012503241400990388184060020,34,0x2e105b410dc3c409d00cb70bdc163824d150e2a262430a7b94f619e63c203ef87c613f41f78452006d00c01440a3095eb196a5774aec95d52b8c4a884ea09b4⟩,
⟨2014,0x359224a08003e41d40c90500264122087,2,0x4061066⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨2060,0x6f5f4de24a0e707281980c9048821c0f207103080e0060005,22,0x4790b7b18b42e9c6108c11191206083ee93d100c052f066595d62bba5764adf09d413682ae855915d5⟩,
⟨109,0x3757a6fce809281920a004c81c40c2030,47,0x2bf03de0d1815de4ac46ef07de260e4198679880c1cd65548a7c95612aaa5410a808e7c1b4637c42da0399073815f069480120c6218d82db83bc0b0e195403680602bd632d4aee93f02bb25754ae195c42b8c4a884ea09b4⟩,
⟨2060,0x3757a6fce809282000e106c03241600a004c824410e080030816407c020,43,0x39ec2be0d140a60152c19890910b68368c6d3036d21fe39b86a7954129f253aca8395052a085408a8085e2174e2e0c5bd942d28685358af595c6136841649510ebe19e61f7803015dd2bb2575460e8fd4⟩,
⟨2212,0xdebe9bf3a01c80c803841b00c9058028012208804381e40e206102c0140082038,23,0x26d464403441622174847d85b418ee2bbc6d1836d1ba235607370060290e52f0a6495dd2bb257544ea0fd4⟩,
⟨2212,0x3757a6fce809282000e106c032414009904501c40c2050,60,0x21ae4cd89401108264a2ac89a801111be64008807057c21fe3a047000de109545504a8194f929f453e0452128513942030ad915822af8555076e8fd40a2050b4af58cb527e0275082c88180c5e1fdc3f392a21d7c004867987de07380f8803689b41a52570cae215c600c05774aec95d5⟩,
⟨4311,0x1babd37e74049410007003601920a004c821c0e2061,31,0x229c64305d80b6822a868c10ea247a3524918086e27405324a6e95eb2bac4a8840c0ebe19e61f781ce03e200da26d0ae215c600c05774aec95d5⟩,
⟨2060,0xdd5e9bf3a024a08003601920a004c82280e2061,46,0x99a1108269a53d89938eb015cc354c6d28e4f15642bbcac115662aa82ae857a89ca1dba22904060fd421ae32d49f809d420b2206031787f725443af867987de07380f8803689b41a52570cae215c600c05774aec95d5⟩,
⟨2060,0x6eaf4df9d012504001920a004c82280e2061,51,0x187c2e9080715de2dd46a985ad19c053e8a8988042a845504a9e923d220022a845f123010dc4a149d009ca20c641945c7880c19e61f7803014a3299257ac65a95dd2bb257544ea1059103018bc9510ebe07380f8803689b41a52570cae215c6⟩,
⟨2212,0xdd5ea773a024a08083e41b00c9058028013209104381c40c2020,32,0x15862ac83118d51163a2f08aa914f92a265410a808df21c2248c068a0d1827404ac095892a8260e0180a5195eb2bba4fc0aec89d41d7c27fc95109b4⟩,
⟨4311,0x37561010708304100079030816c0b203c,9,0xba212a0345068c0b8025524aa8a6b15eb⟩,
⟨2212,0x6eaf4df9d012503601920a004c82280e2061,47,0x4eb09e08dd01aa2201055912300c344e8086b8af515de354caa914f92a0c54102f10b7b0ff033cc4520060285a528caf595dd27e05764aea89d410301fcc3178ebe07380f880368d292b865710ae309ff13fc203095109b4⟩,
⟨2060,0x3757a6fce809281920a004c82280e2061,13,0xcf30ff041985c788a410180180aee95d92baa26d0951006d⟩,
⟨2212,0x1ac90fc04001f20f407503601920b8,4,0x24bc4c1caee93f0⟩,
⟨5613,0x69bf3a019808e03601700a004c82200f206102c80f004001d,6,0x6058b67169c2decaec95d5⟩,
⟨5614,0x19108003f41e80f207083701b00d406802f0140097,10,0x9a6938720744a0088414f62b5c53dcac014f9⟩,
⟨5615,0x6b2432210007e83c01d40e106c03241700a004c824411608002c00b8058028,27,0x1e4045f06b70d9a46647428e87270857b87ea13f01e363c68a7c94fb1d0240288010cf31148403873c8ebe2a06568ca7c15dd⟩,
⟨5615,0x34df9d012504702000f006c0324140099048822c10006101880b8058028,34,0x3f2123010dc4e80af789ca2bda33cc452100a201c3a0473c80602bba5764aea90590fe618bc4da12a21d7c53eca8195a329f01268a8714f71e10206028815c6⟩,
⟨5616,0xd6489283220f007503641920b004c822c110028,11,0x1b3474f08bf246021b89d0106620ca2e3caee93f0⟩,
⟨5617,0x1ac9ce809284601f80fb06602020f907503601920a004c822c110031,19,0x1f90437122d26d64e809b9925d1d164ac495413072bba4fc0740900e201439e482c92a2⟩,
⟨109,0x1babd37e7404940c905002640e2061,41,0x15ed0ff033ccaf895ef2be01268ad195032a1c566ca7d94f829ee53d8784080c1d7c0e701f1079e0ee81c2831787f3103001b40300510285a57ac65a95dd2bb25754ae215c613a826d082c92a2⟩,
⟨2060,0xdd5e9bf3a024a080036014009904802280e2061,60,0x21d44a4068c05b4248842989180b9f0bac2f2459d93a00c46431486110c4177e15e0adc15ac1e5633cc7708ee30652299c5300a6314dc400085e859d1564080c06000ba015001481f683e207780e70a0994a3297857acaee95d92baa27504da105925442968528806d0024570cae215c6⟩,
⟨5613,0xd3788743f01c00c806302e010007c83841b00c105c02c0140091044021c0e206102f0124082030,22,0x57f8c510fa41efc63b925c0f7825f057790ff1ab0353c65a95dd2bb2575452d0c860f8e275003015d6⟩,
⟨5615,0x6eaf4de24a0ce03e41c20bc05002741320910388184092005,13,0xf2b21883d0c0be0d1420924000aee95d92baa4a884ea09b4⟩,
⟨5613,0xdd5e9bf3a024a08003e41c20d805002641140710308164060020,42,0x6d785b40ab4103820480d60b1c15f0af789f813f257b4aa095a529f25438a7595052a085408a80849f17062e005338510285a52f0af589b420b24a88528806d002436004060d292b865710ae30c1d⟩,
⟨5616,0x6eaf4df9a212506642000f9070836014009904881c40c20490100050018005,28,0x277c4f0492f127d254a4fdc68a059a177e0b882c7057c2bde5694ad7150e2a0a5408a1695eb2bac5774aec95d51368416417492a2⟩,
⟨5617,0x10e83f41d40db06082f81780b2058826812208a,3,0x41e09390edf⟩,
⟨5618,0x8702000fd07c83841b80db06c03401780a0,5,0x138725024420ad6957d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨5613,0x6eaf4df9d012504001f20e106c028013208a0388184060020,56,0x2be227e473615ee2be434507ec055a0b342efc559135405b40b88088858e1b4c37cc80710080af838607408de1095457c01748053009e09a0af680600a2050b466595dd27e05764aea9059254429680090d80101834a4ae195c42b8c1f1ca5e15eb14a201b44ea09b4⟩,
⟨5619,0x1babda86b242000f906c030416e0a004c822010e0710308124082030,24,0x24c24ef09260c3b1a3030f462e8c510fa41efcad28c772a0a39f87408df200c052f0af595dd27e0275082c8a5a⟩,
⟨5613,0x1babd37e74049410007c836014009904501c40c2030,35,0x5438af795020f6c15f031506310c6c161caf693a0246057cca3095d92baa416495100121b00203069495c32b88571864307c7297857ac528806d13a826d003015d6⟩,
⟨5613,0xdd5e9bf3a024a080036014009904501c40c2030,22,0x4da817314dc29e067995ed0f8e51cca5e15eb2bba5764aea89d413682968528806d0024570cae215c6⟩,
⟨5615,0x3757a6fcd1092833210007c83841b00b0050026412208a0388184092020,27,0x39907ec0329156457c008880d60af857bc6a794f92a1c53aca8215022a020180a1695eb2baa26d095100121b0034a4ae195c4⟩,
⟨5615,0x1babd37e68849410007c83841b00b0050026412208a0388184092020,46,0x91693c1270c49848840da12b4c5680ac114f929ec3b747360fd8264a2ac89aa01111be437e06fb0da61be6401c805100e201015f070c0e811bc212a8af78510285a57acaec95d51368416495100121b0034a4ae195c4⟩,
⟨5616,0x3757a6fce809282000e006c02c014009904882281000610280124078020,28,0x14ce103830f80d60bb015f02da0d181b5a27f4872923d1a9237c891813a000c050b4a5195eb13684a880090d801a52570cae215c6⟩,
⟨5620,0xdebe9bc0f20710308124082005,9,0x173136a26d85370a7a28e652f04ea0a5a⟩,
⟨2060,0x6eaf4df9d012504001b00a004c82280e2061,23,0x57bcaf8062f0fe62060af6880c2544275052d0cf32be80048ae195c42b8c294403689b42bd65774aec95d5⟩,
⟨5613,0x1a6f0b801c40c20580248104022005,3,0x3001f689d4⟩,
⟨5615,0x1babce806642000f906e036c1780b7048821c0c205f02080dc060020,12,0x27124a0468c05f30bb017082d695ae2a265408a808876⟩,
⟨5615,0x3757ac9ce809282000e006d826412208704001e00c205802801240600240100050018005,38,0x5a28c4002e6108816e8a37105214f859a855a0bdc16502cd02da0b1c15f06d995ef177e0ba42f6861f0c3c50b4a309473294657acae312a219e657745d3923010ec21b89d009b4⟩,
⟨5615,0x6eaf4df9d0125040014009904501c40c2030,47,0x42243288da31b5a1ed82da057c0c6c16dc2c395ef00ac014c02782680f8e018066592a213a82968838087610dc37c891813a020e233ccafa15dd2bb25754694839c2bda2e3c40600122b86294403689b4297857acae215c6⟩,
⟨5616,0xdd5e740332100070036c1820b805b82c0140091044021c0c205f,14,0x68c05d82200353c2d6954129f253aca8995052a085408a808060⟩,
⟨2060,0x3757a6fce809282000a004c82280e2061,50,0x402124c247a16b068c05d416d42cd42ca057c201436cc6ae95f00c3e187831788182bde36001ce15ed24602e9c9d0107020e22e3c4060cf32be834a40090060294652f0af595dd2bb25754ae195c42b8c27504da105925442968528806d⟩,
⟨5615,0x6a773a0199070832014008b00c004401e00d,24,0x20702b807b28ae321de4c702da0aef0392072c5590001061801b824d150e2ac2544ca8115012b8c3c487820f1e⟩,
⟨5616,0x6b2734424a0cc04402000f907083601900a004c824011606102480c001a005,20,0x1a4253988d7150f17fe39e424d1049200001b805d00600a2057749f81059254436441ce15c4⟩,
⟨5621,0x359219806c02e014009f04c82200ac054,5,0xb3b204c40087408e79⟩,
⟨5622,0xd64e68849419808003e41d40e106c0320140099048022c11201c,13,0xd21235c53985ff950f209212682be05102bba4fc09510d91⟩,
⟨3378,0x10006082f016e0b0050027c132086,2,0x6991025⟩,
⟨5623,0x6b2449419808003e41d40de06d03601900a004f82701320960480238112086,12,0x235c41cc690900e2b4253907f08f672bba4fc082c92a2⟩,
⟨5616,0x1a9dce8092822010007c83841b40d8064028013209004581840ac05402480c001e00d,31,0x4420abe932315c04d5081315f726382ac8186059d2bec57d487785b415de07240e580012be057bc03005102bb241649510d911e080e70ae215c6⟩,
⟨5616,0xdebe9bf3a024a0800320140099048022c0e2061,58,0x12f86b70d4c0c78628879a04121f483df892418ee46202f3887620b05698918086e161e4e80af80ba719e6299c5300a6314dc2e3c102820304d0321814883ed07c40e700301413288e5184a5e0ccb2bac57749f815d92baa5710ae312a213a826d052d0a511e363c7078d0655⟩,
⟨5623,0x37afa9dce806783200e1060828012208b04401840bc05b028012408201d,22,0x19f81ea039c00042da0a8502223da85778ab213f230507ed0fd81cc03970a1694871e243c0c7820655⟩,
⟨5624,0x6eaf5921f808003e41b00c105d02e015c0ac05401c40c205c02d8124082030010007c03a008,25,0x6b7063c093c3df8c770f3449704920d1805d410f02e385b90b9a242c298040e0b000180a169447297857ac4ea058e⟩,
⟨5625,0x6781820b7050027c13208b,2,0x8728f0f⟩,
⟨1980,0x69bc33c0f007083441820a004f826812208e04001840bc030,11,0x1ef0874897c1ed42bbc60a0fda00c05774aec95d5⟩,
⟨5623,0x6eaf4df9d012506642000e106c028013207803881840b2030,57,0x122d278232ec67610f31ed43c584fc8f090f7857e42da15f81d7a0aacafb849a2b4a53e4a87159b2a265418a8295042a0454042880cb519964fc0af215c613a826d082c92a214b43c4878d8f1c1e343c1032a95f0101857ac67995dd2bb257545c00b83174e299c528806d⟩,
⟨5626,0xdd5e9bf34424a0cc04001d40e106c028013208b04001e00e206a02e014006001c,34,0x90e124c1a303fa893087cc228a4ef063b894c12ae568c5ff8d142a1e54348249000217a12682be051029ac57ac66593f0136841649510f1c19e65774aec95d5⟩,
⟨5624,0x3757a9d13f06602000f907083601900c1054028013209104581c40c205e02e016c092041018007c03a008,34,0x81c0ae01ee84ce07ed0aef039c0cb4249156100023f8468c15a101ac11142e695f80a6010382c0142d286857acaec89d420b23c6c78e0f1a1e083c7832a858e⟩,
⟨5627,0x34de21d07f03a81c20d0064028013e09904582000fe07102f014007c030,10,0x8130ae01eca43bc3dd87bd196a3c487821513⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨5627,0xdd5e9bc43a0fe07083401900c1054028013e09904581c40c205e02080f0060008,23,0x980376876b0f1e24903d2892d121657ec3d80d1800c05184af58cb513a829685288f1b1e383c68afc9513⟩,
⟨5627,0x6eaf4de21d07083201820a8050027c13209104581c40c205e02080f0060008,10,0x7b510f821d257ec3de1513196a27507890f04⟩,
⟨5628,0x6eaf53a1f808003f81f20e106f836817009f04001c40a0030,8,0x18ee49543e5135415de43cc87795d9⟩,
⟨1980,0xd3786783200f007083781820a004f82441160800308178082030,6,0x4fc8f091ed41ef07890f04⟩,
⟨3863,0x1ac90cc04001f20e106d03601700b7050027c13208b,6,0x8010fe126a8409478b95dd⟩,
⟨5629,0xd3789f83dc1ce07f03a81bc0d004582000fe07102f014007c030,10,0x97291e21ee82bac3dd87bd196a3c6c7820f1e⟩,
⟨5630,0x69bc4940f005b02a011607f01f80d8060008,13,0x2600dda1dac3c789240f4a24b448589b425443c6c78e0f1a⟩,
⟨1980,0xdd5e9bc4941f80c804001fc0f907083681700b6054028013e09104581c40c205e02800f0060008,20,0x1fb457f43de95fe2ac85648a8b07bc2bf81ec068c006028c257ac65a95d52b7c4a884ea09b4⟩,
⟨1980,0x3757a6fce809282000e106c028013207803881840b2030,60,0x15d63f68577956415fe329062895160fa41efc7b50c7721f043a492e07bc1e2e5684a7b15fb0b6857e075e82ab18161638afd15f7174e2e0c5c00a6714c0298ca1695c62b7c41649510a5a1e243c1078f06552be0203064307c7297857ac528806d13a826d003015d619e65774aec95d5⟩,
⟨5623,0xd4ee7403321600708304140091045822010006102c0140082018,25,0x5d20c3816d02c90f6a15de2ac84fc8c141fb43f607300e5c093453e4a8715132a085408a8095c61e243c0c7820655⟩,
⟨5624,0xdd5ea742000f407083601a80bc050025c12208b04401840ba01d,10,0xaf70e5c1fb02ac868a05920b342efc9f815d9⟩,
⟨5626,0x3757a9d07c83d01c20c805c028012208b04401840be01f,12,0x24ae568c57014f829ec39707ed0d1815de17602e90bc9⟩,
⟨5627,0x1babd4e88741c20d6064030414009f048822c0c205f,11,0x3f685700aef15f834608748f6a2a263c487820bc9⟩,
⟨801,0x1babd37e740494100070836014009903c01c40c2030,57,0x32114041efc5590c771fb0497872e15a129ec57ec81305b42bf4071c000804f05c41870afc058e0af84000801100a201c11147408e792bee0aac13407bc19e60180288142d28e6528c66595dd2bb25754ae310592544296832a95f010181f1ca5e15eb14a201b44ea09b4⟩,
⟨1980,0xdebe9bc0f20710308124082030,14,0x47d87dd14dc29e8486006029785324aeb15dd2bb257544ea0a5a⟩,
⟨801,0x6eaf4df9d012504001b00a004c81c40c2030,38,0x930924c2778346061d8c5d187a31443e907bf18ee491cad31230161e4e801908cf30f7832183e3806028c252f0af595d62bba4fc0aec95d513a826d082c92a214b42944036880c⟩,
⟨5628,0x3757a9dcd1092833210007c83841600a004c824411608003081780b805b01f00b8058028,32,0x1a0e4a0494285221a2814d42c68924150a1e685778ab20d6e3f687ec0c131e483c2424d14f92b5c5438a8215020a2057ac9510f1b1e383c687818f04⟩,
⟨2375,0xdd5e9bf34424a0cc04001c20d8058028013209104582000f006102f01700b605602a00f807801c,34,0x59d92571fe2304c68c12cf27783c244a3894c29f2568c5ae8bff1a285440a879049200012682be00600a205358a6e95eb19964fc082c92a219e65774aec95d5⟩,
⟨2375,0x3757a6fce809282000e106c02c0140099048822c10006102c812407c03c01c00b8058028,49,0xce0220611803c810e9204a16d02258d18092424d87f0851c088a10f49fb92850812345029a858d12481e6835b8ebd1816251cafe0cf317062e005338a6014c629b8a16943428a857acaee95d92baa571882c92a21e363c7078d0655⟩,
⟨5623,0xdebe9bf3a01990708304140099048822c0e206102c0124082031,35,0x9e40f60a74000230840888a0e156409d47ec06cd1e12126875e82ab29f25438afb95042a040180288142d28e6528c66595dd2bb25754ae309d414b4195440c070a⟩,
⟨3071,0x6eaf4df9a212506602000f907083601600a004c8244116071030816009201c,31,0x7a80008aef02f83f687ec02791e1231dc15594f917fe345073c95102092400024d057c00c01440a3995eb2bba5764aea89d4136841649510a5a⟩,
⟨5628,0x6eac4941fc0fd07e03c01c008003e41c20d806802e81700b005001840ba01d,14,0x67e929a270e341c87f9280254a4fdc9428d14221016685df92a2⟩,
⟨5626,0x6eaf53b9d010e87e033010007c83841b00c8060828013209104582200c205f,9,0x15fb0b6840ecafd1261201c3a0473c9059⟩,
⟨5630,0x359211c030817c0b803c01d808003e01d,6,0x21d0b35081217502eb052f⟩,
⟨5626,0x1babd4ee74049419808003e41c20d806803201600a004c824411608003081600a003c01700b005001d,37,0x15fb204c3d942da15fe12481e6835b8ebd2bf42f2430e15fc2b005504ad195ae2b4e544ca7c94fa29f053dca7b0f09285a528caf595d920b24a887890f1b1e383c687820655⟩,
⟨3071,0xdd5e9bf3a024a08003e41c20d805002640e2061,56,0x1cd00aaca89826f1ed428348748b351a3016d057c0afc15f417480f5061c000216480888aef156430507ed0fd82bf416745ff942d28e6528caec95d52b8c29687890f1a1e081954afb89470f3c1dd038507e70fee1fcc40c09d4064257c04060a5100da4a884da15eb⟩,
⟨2375,0x6eaf4df9d012504001c20d805002640e2061,43,0x36e073002ab16a62db413c88f211ec24004da89b614f433cc5ff894727a20180a16947329785774aec95d513a829685288f031e081954af8080c00da57ac40c07f30fee1f9c951070a0ee81e7819089b4⟩,
⟨3071,0x6740332160070028013208b04001840b6050,13,0x6230bac165c2da049a1e205438a8995022a021440ae30655⟩,
⟨3512,0x67403300d806082dc14009904580dc06201c,10,0x7f087e42a24400085e849a0af81440ae31059⟩,
⟨5616,0xdebe7401c00d806082dc14009904582000c205b02800f006e031,15,0x3f842229025081216d02a805d60c46165c6dc0bff285a528c82c8655⟩,
⟨5623,0x6b273a0199070028013208b030817c0ba05a,12,0x166a17502ca05b409343c40a8715132a04540428815c6⟩,
⟨801,0x3757a6fce809282000d805002640e2061,34,0x2da0d320ba84a1459a8d140b2816686dc15f70c3e187853395f0246021b89d009470fe6206019094a32bd65764aea92a213a826d052d0a5100da364432a880c⟩,
⟨2375,0x6d4b59217007083641320800388140092041,12,0x11e42e9c4db0a7a12184d50679906b20d241c4aee8b8f⟩,
⟨5616,0xdd5e7403300fb070036c1820b7050026411608804001840b005002080dc06001c,18,0x2f993890b8418842da151311b64094a868e7c093415f028815c61e243c1032a8876⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨5626,0x3757a6fce809282000a004c81c40c2030,48,0x2712346068a07b00b341638af8108320de0aac45f8b0f04d01f1ca308cb5199657749f812a21e243c78437123027402efc5e495f71738187c30f0b8f294619544a3832114b4294403689d4136852f0af593d100c02030aec95d5⟩,
⟨2020,0x1babce804001820b7050026411606102f80dc06201c,20,0x1a30176091e85b12a2615dc3f215122a1a400085e849a0af81440ae310591e243c0c5e48818⟩,
⟨801,0x1babd37e74049410005002640e2061,36,0xb6834c82ea1285166a34502ca059a0fc82060afd0b9c246021b830f861e2740251c5c783210caa364440613d100c0528ca5e15eb2bb2575495109d413682968528806d⟩,
⟨2020,0x1b2308083c01c20c10400184092041,6,0x4e50a6e19e64aa49540060⟩,
⟨2060,0x3757a6f08083040e206102c8124082037,25,0xc2112962e744ab8889173e22305ae8d141a304ac09588cf314ce298c537006029ac5374af58ccb2bba5764aea89d4⟩,
⟨5626,0x3757a6fce809281b00a004c82280e2061,45,0xc2112ce22985e115132a0205f84460e811a2834606c012b025620e706798df22bda57d0694801200c052f0a6e95eb1996570cae215c613fe48c0406086e27401f904ea15dd2bb2575465a832114a201b495109b4⟩,
⟨3512,0x1babd37e7404940d805002640e2061,32,0x1a2816689580db819e657dc3fc08050c3e18783ef86552bf40180a5195eb14b448c0406086e27401f904ea15dd2bb2575465a832114a201b495109b4⟩,
⟨5623,0x69bc2e00fc07502000fe0710320140092030,8,0x14e830843e607c719965774aec95d5⟩,
⟨5623,0x1babd37e7404940a004c82280e2061,45,0xbc22a30187c402062f2bee05f868a0d1827004ac0958839c19e637c8af695f41a52004803014a3297857acae195c42b8c29684ff89fe2460203043713a00fc82750aee95d92baa32d41908a5100da4a884da0db8⟩,
⟨109,0xdd5e9bf3a024a05002640e2061,32,0x2a3020103109380256233cc3fc07df0caa3c1078915f71b702030918086e27401f904ff09ff06422968528806d13a84a884da0060196a5774aec95d5⟩,
⟨801,0xd6484001f20ea06d03601920ba050026c132087,12,0x1af84d9092d925e1c2c56986fd130720b457749f80d87⟩,
⟨3512,0x19d01258500100079030817c082030,8,0xacc14f82c586010a4c280431d090c⟩,
⟨5623,0x37afa9dce8092c1fa0dc064828013209103c81840be01c,24,0x1cbc3d0c6d28fd3030a2bbc59a90be200017482ea057c0acc576460e0ba90024361c6948f122108570cae215c6⟩,
⟨5623,0x1bd7d4ee7404960c905002640f207103081600a0041,38,0x9b28e7f1be22d2855905b40b2804442c295f707380f886dc0bbf0c3e1878a169461294630705cd138c1752004831d0d871a523c4884215c32b8857184e5006013a85774aec8cb5⟩,
⟨5626,0x37af9d012581e40e206102c0144082030,26,0x15e85b90b9a2c64312856610dc36e02ff058b0bd81804a3094a3059c570cae215c618382ea44ea0a010c7424305788af5⟩,
⟨5627,0x6f5f4df9d012584001400990388184090041,38,0x54c09790c24322c5ba89c111e4201cafd0af115742bd4afb8b7b121833cc1908a4e14a24f44030146129925774aec95d524f04e305d48d291e244210ae195c42b8c2750500863a⟩,
⟨5613,0x1babd37e7402000a004c81c40c2041,54,0x2be0594217c2cd493f8a37277c05cc9e08c7724bc56c8ad30d621abe36000bc907020b40e705df8d1419e657b430f06180c4057d05338a5a2bf618e84ea1473294652f0af595d62bba5764aea8c1c24f02e689c60ba9002434a4789108400da570cae215c6⟩,
⟨5627,0x69bc2000da05d028013609904381840b4059,10,0x1908cf314a22dec5338b8f00c05774aec95d5⟩,
⟨5628,0x35edac9cd1092c4600d806301dc0be018,6,0x81104af16c82dac5e48ce0⟩,
⟨5630,0x6eaf4df9d012588c02000d806483041700a003c81c40c20580280100060018,42,0x25509900af80e7029983c3161c187cafe12850f96308462f0b750f7431bc6430c890fba0180a5194bc299257ac66595d62bba5764aea8526183849e05cd138c175234a478910842b865710ae30c01⟩,
⟨5630,0x6eaf4df9d0080030414009903881840a0048,33,0x1354200437cc6f084ab2a06266840c15fe1abe416428815ed2bf62ea46c38cf3064229445270d291e24570cae215c6271849e0842006d00c05774aec95d5⟩,
⟨5631,0x1babd37e7401b00c905002640f207103081600a0030,52,0x1dc23e94800057c073814cc1e18ab2161c187c0c107cb2bf830846af8c5e122a2dd447907ba18de321864487dd27a2018028814a329785324af58ccb2bac5774aec95d50a4c307093c0b9a27182ea40090d871a523c48842006d2b865710ae30c01⟩,
⟨5628,0xdebebdb53b9a212583601920a004c82000f206102f81680b001f,27,0x31dc5ba8eaf2bf85548a8315041d0212bc728018515de2d9059a85d20ba81440a6495d9183800486c38d291e244210ae195c4⟩,
⟨5632,0x3757a9dce8092c1b00c9050026410007903081600a0020,29,0x13651cfe2ac85a50df10b2416502da05662bf82efc68a061f0c3c1880a5195eb2bb230705cd138c1752361c6948f122108570cae215c6⟩,
⟨5633,0x1bd7d3786641d40da06482e81600a004d824411008704001e40e205e02e814001c005,26,0x51c8b1118420d105430a8e1822020c0c10aef265e2ac86a98dbf29f25584aaa95072a085404a4394bc19965774aec95d5⟩,
⟨5634,0x1bd7d37e9033440e006d03601920ba050026c13207903881840bc05a02c014008003a0188084036010,42,0x6440b1111f623c838786ed10d211985b20df320a824547408e11095458041a9853a08ea15f01b78533161c4f440300510294652f0a6495dd2bb257545cd00121b0e34a478915c3180220601ce15c4⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨5613,0x3757a6fce8040014009903881840a0048,49,0xaf8166a2bbc0c28d531b7e53e4a8395042a023a046f885b40a7658081ce03c32c002060aff89182bfc57ac2930c1c128a0048af695fb1752361c6008cf3064229445270d291e24570cae215c6271849e0842006d00c05774aec95d5⟩,
⟨5630,0xcd103701b00d0066832414009d04c824411c087,10,0x255150324c853e072f0e6b1e8640002880d87⟩,
⟨5635,0x3c81d40d8068032418c0a004f826411c087,5,0xe9d1d02350c6f88d87⟩,
⟨5613,0x1babd37e7402000a004c81c40c2048,38,0x2578e8126a8540c86114f82bfc39ac2be05850b68580c6d28e4f07382ac857783fa15742bd459595ed1b0e293852880600a204fc0aec95d5271834a4789108400da570cae215c6⟩,
⟨5636,0x3757a6fce8092c2000f906c028013208003081780a0049,51,0x3e945590d14157c05e05a513541fe04b3c9d713c124bc5698a810ee11ac4357c25510001b0015f01ce0533177e0f0c587061f00c01440a5195eb2bac57742930c1c20b405e4afd8d2924f0004878910842b865710ae30b9a27182ea4aec95d5⟩,
⟨5637,0xd37e68829010007e83e41e80da06c02e814009b04c82200c205f02e81680a0049,27,0x15f02ca10be166a49fc51b93be02e64f0463b925e2b6456986b10d5f2bac5774aec95d5002457ec6948f122b86571082d0bbf⟩,
⟨5638,0xdd5eb273a024b07c836014009904481840be01c,23,0x4dc88098ee31a302d9080005d80ba815f02b30b9a27182ea482d0bc91b0a36306948f122108570cae215c6⟩,
⟨5639,0x6bdb59214808003e4140099043817c0b405802a0140092005,7,0x31dc0b98de4200428dc5a50b35⟩,
⟨5637,0x3757a6fce8092c2000f906c028013206102f81740a0049,25,0x16062c0a16500bc8d1402f04d505ad960728e657ac0090b9a2bf634a478915c32b8857185d4938c24f04210aec95d5⟩,
⟨5636,0x1babd37e74049610007c836014009904001840a0049,53,0x115822c42f08a8f95131a8634608cf150126de491097113722b4c12b06b10d5f1b4636002da039c0a760f0c30f1605095e4d505ad96072c0805e482d00600a2051cca5195eb2bb257542930c1c17340048afd8d291e24570cae215c617524e3093c1084⟩,
⟨5636,0x3757a6fce804001b00a004c82000e2061,49,0x150e2a043e94740857c07380aac2ca0d14018809d02a60178095e06145ac816b16c82cd451c017316ea29e867996040a2051cca6495eb2bba5764aea852618382e6800915fb1a523c48ae195c42b8c2ea49c61278210801b452d15ed⟩,
⟨5637,0xd7b69bc49614808003fc1fa0f907503681b00ba050026411008702c0140092005,32,0x191633fc6108af1264828b05138ff402e64b3c626900218ee48c09d7135416c8497892613c626e456986b10d5f19965758aee95d92baa42109fb905a⟩,
⟨5640,0x34de10007e83e41b80d8050027413208a,16,0x277c4f0493f926124bc56c8ad30ee3217c4000aeb15dd2bb257549fb905a⟩,
⟨5640,0x37afaf6d37e6882000fd06c028013209004502040e206102e8160092008,25,0xff41dc6289080102741694203c2ca014f0af858205df941328e60048ae195c414b44fdc82d0cf318025774aec95d5⟩,
⟨5636,0x1babd37e7402000d805002640e2061,46,0x4ae043105c401b80b580d82c0c581c30e960807860e706c002ab2c0a33cc68c0d141802300c601160400c050b4a3994a32bd65774aec95d518382e6800915fb1a523c48ae195c42b8c2ea49c61278210801b452d15ed⟩,
⟨5613,0xdd5e9bf3a010005002640e2061,53,0x15031cee543c8000fa50af824541ce02ab0b28345047f00c404e815300bc1039030a2d640b58b64166a28e00b98b7514f4300467990702c082968af695fb28e65324af595dd2bb257542930c1c24f02e689c60ba9002434a4789108400da570cae215c6⟩,
⟨5627,0x1babd7b6a74460224110887433810107c83681b00c905d02e014009e04e825011408804381840ba059,38,0x7a30f6e1b483cf877b0f531fd23cac86a90be2560345090e0eb1158649249e2116a25cc2ac89d613f925784b009270ff426c82d285a68bbf260e577403013f02bb25550a9b94eb⟩,
⟨5636,0x3757ac911804041f20e806d03381920b803881780b405902a014009e00e,13,0xd1827f22c04927034426c828d85a50b35290e57ac9f80b9a⟩,
⟨5636,0x3757a9dce8092c46019908083e41b00c904c82500e206102f01700b201f,52,0x251249ac7f613f92596451090e1230249c3ac47561242277839406be135416b65810577932f1b620e701a983c30c46528caf58526183849e09c60ba91a3a4168ad315ac163a55506c38d291e244210ae195c42b8c4c1caee806027e05764a809505⟩,
⟨5627,0x3757a9dce8092c2020f906c032414009903881840b201c,35,0x4fe480984af1ca034605b205d816cc2f24b0215fb2a065408a808ee1095440002ee857c0acc1440aec8b9a1752361c82d0dfa271849e06948f122108570cae215c6⟩,
⟨5636,0x6eaf4de23010e870032018c08083f01f20ea07003681920ba05c028012208a044021c0e205e02e013c08003c,31,0x266c4be0d4f1dbe25a494f8d1827f2338092713bc15fe30ec6108c8612962eac68a14d629ba57ac65a8ccb2bac347498395dd27e05764aea95bd⟩,
⟨5636,0x6eaf4df9d006c028013207103081780b8059,66,0x9b6932d1ed225f04b48b0119c0346092713fb27ee58105778da31b620e7029903c30b0e188ca5194dd2bd6149860e0d1d20b455f058e95541bf44e3093c130700c04fc0a89950129d65408a7c95042a8254147408df10b681614afd8cf316f65774aec95ed2baa361c5288a67175234a4789108400da570cae215c6⟩,
⟨5638,0x6bdb53a0f9064826412c08703081740b201d,9,0xde926c82ac85a50592169a2efcaec905a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨5627,0x1babd37e7401b00a004c81c40c2059,55,0x47b88f10ae51bfe36a05778afc261c346095e93f91d584dbc8098d7e1ca02d905b30bc92c0858187408df10b681614afd95942acc5568aaa0dfa260e361c6798a5116f6299c0300cb52bba4fc0aec95d524f02e689c60ba91a523c48842006d2b865710ae315ed⟩,
⟨3006,0xd7b6a743380f906c032414009d04881f40c205d,7,0x3ec05a50ab2177c2d5056195d9⟩,
⟨3006,0x6eaf53b9d012584041f20d8064828013207103081780b001c,46,0x4b48b0119c0346092713fb27ee34505df0aef1b620e7029d03c3161c187ca5194dd2bd6149860e0b9a1752347458e95541bf44e3093c0d871a52570cae213072bba01809f815d90acc3b84800057c2b8c3c48842105a⟩,
⟨3006,0x3757a9dce8092c2020f906c032414009903881840b001c,29,0x13fb1a28346031005d80a762ef82b314a32bd6149868e8b1d2aa837e89c612781b0e34a478910842b865710ae313072bba01809f815d9⟩,
⟨5636,0x16007002000c205e02c014003a01b,3,0x14cc587061f⟩,
⟨5638,0x1babd7b6b2446010107c832413209604381840be04f,8,0x202639409fc8b641a302be057e0bc9⟩,
⟨3006,0x1babd4ee74049610107c83601920a004c81c40c2058,40,0xc3c16481e18ab207383abc6d88e4f15de5818b020df10b6816145df0b1d2aa837e8983905a00c0528caf595dd27e057642930c1c24f02e689c60ba91a3a361c6948f122108570cae215c6⟩,
⟨5623,0x6eaf4df9d006c032414009903881840a001c,44,0x20b212a848c16012c040e701a983c310302c38b0015ff2bee018028814a30a4c307093c09450024361c6948f122108570cae2057c2bf8159868e8cf3177c57b4aee95d92bf62e689c60ba900da5718aea95eb⟩,
⟨5623,0x3757a6fce803601920a004c81c40c201c,33,0x129d2b78431425414f92bfc39ac6d2839c15642bbc1fd0aba15ea2cacafb857c0a2032d460e12781b0e34a478910842b865710ae30bbe2bf657b403695d5⟩,
⟨3006,0x3757a6fce803601920a004c81c40c2050,41,0xb3515f006145778d521aa60e701e188182c085800aff94a32bd6149860e0ba9002434746798bbe2bf657b4aee95d92baa53e4a820e811be216d02c295f71b0e34a4789108400da570cae215c6⟩,
⟨3006,0x1babd37e7401b00c905002640e2061,21,0x16031b50393c5778af516562ef82da05852bee01809f815d92baa34a4789108400da570cae215c6⟩,
⟨5623,0x6f5c1f20f406d03601740a004d826411008702f01600ae050027812402c005,7,0x35846700c7708da05cc5139473⟩,
⟨5628,0x6eaf53a19c050027413209103081740b4056,7,0x3e945590d14157c2d7059a95d9⟩,
⟨5631,0xc8033c19a0a004e824411c088,3,0x39847eb8f43⟩,
⟨5623,0x1babd37e7401f20d80500274132071030817807c016,65,0xa3a184211b44b4864c19c034606b093fb259e313468a12b902f857fc6d28ff415de2d28afb8b4c2bf853e4a8215481dc212a86af817920b4018028814dd1996577493c001220002efc58715fb294657ac6c0039c0786186052d15d92baa3474af68a51177c2e689c60ba9183834a4789108400da570cae215c6⟩,
⟨5623,0x3757a6fce8036014009903881840bc01c,48,0x2a063a04a8784af2bf82d9051c017316ea29e867995f71b000e7029d047507862c3830c051028e6528ca6495eb2bba5764aea852618382e689c60ba9002434a478910842b86571068e95ed2bf629685288bbe0acc01b42be15c6⟩,
⟨5623,0x1babd37e7401b00a004c81c40c201c,38,0x43b88fe14f421b86798ab427f62af85aa93fc1a282cd45788d180c3c18802ea05d20bb014ecafb856629465324af595dd2bb257542930c1c175201b468e95ed2bf629685288bbe⟩,
⟨5632,0x6eaf5939d012584041f206102c014004001d,15,0x2da868c0b3527f6165068a061e0c402ea4b020d1d18381498a5195eb⟩,
⟨211,0x3757a6f07e03a810007102f81700b40580280124028005,10,0x61080d302fc2eac68a15eb19965774aec95d5⟩,
⟨5634,0x1fc0f906f03601ae0c606002e814009f04c8238110087,11,0x47708b112441a8640747b495372a2654047408df1⟩,
⟨211,0x1babd37e7401f20d805002640e2061,47,0x3600b010e5416c82bbc5b50afc1a304fec95800d31b460e7032583c32c000180aec95d524f02e689c60ba91a5203580090f122108570cae215c60b6816145e496042bee29685288bbe2bf63474af68c1c0a4c01b4a5195eb⟩,
⟨211,0xdd5e9bf3a00d805002640e2061,35,0x2d64218859402d62cd45b58b7514f433cc069960401ac57dc52d0a51177c57eca5194c92bd65774aec95d50a4c30705d480121e24421003695c32b88571868e95ed⟩,
⟨109,0x6eaf4df9d005002640e2061,52,0x2a06543c73b8fa5200015f048a859405560e7068a08fe086209d00620178207206145ac816b01b02d9059a8a3802e62dd453d0cf314b441c05270b8f01a63474af6801217343c485d4938c1838421003695c32b885718a3994c92bd65774aec95d5⟩,
⟨211,0x1ac908003f41f20ea07083601920c10500264110087,28,0x24f84b409c212c41d584d505388df81be63a04ac095522b5c5510a8315a52b485688ad310021148378c9fb928520b24c1caee93f0⟩,
⟨2014,0x6eaf4de24a08003e41d40e106c0324140099044021c10007102e01640a001c,52,0xaf4571c1ce07ff103001c03ed830115fe2b245778ab225dc4af45120eb11d5837e07409000200e5548a830de32b4856989de095618763084643094b12ae2eac68a00d30fbc0044a4014bc29ac57ac66595d61368416495113072bba4fc0aec95d5⟩,
⟨3006,0x6a744fc1c80e305c01d00e506c035819208804302000fa071033814009e030,9,0xab2257a2b2475607db1a782bfc5868c63⟩,
⟨3006,0x353a27e0e7072038c17007403941c20db06c032819208e044021810007d038819c0a0030,12,0x15921f6c5590ca4257a2bac756933625dc2bbc5df136b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨5613,0xdd5e9bc49410007e03e41d40e106c032414009904402000e205c02d01640a001c,53,0xab215924af44e90eac16a040e05a5135417342ef81f1039c200427bc24c8f1e1e0839e474095522ac2552469415122a0c5690ad095a612ac30ec6108c861296255c5d58d140a2052f0a6b15eb19965758adf09b420b24a8898395dd27e05764aea87de⟩,
⟨5623,0x3757a6f0fe07b02000fd07c83a81c20db06602f015808003881a80a0030,19,0x308462e8c4d0fb634608df8c9f271249f09409384297857ac65a8ccb2bba5764aea93f7⟩,
⟨5613,0x3757a6f12504001f20e106c032414009904401c40c205c02d01640a001c,48,0x24f84b4060992c41d623ab081c13542bee0f88538839c200427bc24c8c8e1e3439e474095812aa456b8ac515441a505448a8315a52b485688ad308a427ee4a14af687de0a2001b44ea09b420b24a8898395dd00c04fc0aec95d5⟩,
⟨5627,0x24a0e603941c20db066832819208c,5,0xa9e257a4c949760ad8⟩,
⟨5632,0x5c0100071036019c0a0030,3,0x31643ed87ce⟩,
⟨5638,0x1babd3789282000fc07c83a81c20d806482e014009004302000e205c02c8140038018,36,0x153e4af49760ab21592327cb0003e20738126478f0f032ab834a0a8915a22b4c255861d8c21190c252c4ab8bab1a2852f0a6b15eb199657584da13072bba4fc0aec95d5⟩,
⟨5639,0x4941fc0fd07802000fd07c83841b00cd06482fc1740a0,10,0x67e9295270e341c8841281264e4bb094292a2⟩,
⟨5613,0x3757a6f12504001f20e106c032414009903881840bc05c02d01640a001c,63,0x57f468c10e921de4bb82d90aef0392072c00080701564581c101820512f80f88882039c1f2c12647908f1a1e383c6cac095ae2b4e563cab08d282a605448ad295a22b425698452057c27ee4124b030ebe1d92361c15595ed0c941440a0995eb196a56f84ea09b420b24a8898395dd00c04fc0aec95d5⟩,
⟨5629,0x6b2449416008003e41c00d8064828013208003081780b8050,13,0xe111a505418ad312470caa48c031193a0260e577403013f0⟩,
⟨2014,0x3757a6f12504001f20ea07083601920a004c821c10007102e01640a001c,2,0x3ef0d87⟩,
⟨2390,0x1babd3789282000fc07c83a81c20d806482e014008804302000e205c02c8140038018,16,0x2b4a349c4ab09ef190c58185d58d1429ac57acaeb13072bba4fc0aec95d5⟩,
⟨2390,0x3757a6f12504001f20e106d03601920a004c82200e206102e01640a001c,37,0x127c18264b409620eb11d5840e05389354200439e474095812aa456b8aa215062b4a5690ad115a611484fdc94289560a20416495113072bba4fc0aec95d50fbc27504da0060⟩,
⟨2014,0xdd5e9bc49410007c836014009903881840bc05c02c814009001c,74,0x3c805e71e2e0ae82d901ca03921da8000830f00e02ac810182052c0e0f88882039c1f2c12646470f211e343c7078d95812b5c0b34ad38d282a605448a8315a52b445684ad308a40af84fdc82496061d7c3b2415589560fbc52402518b6916a62e9caf6864a2bfa1440a099461294657ac65a806d13a826d082c92a219f24c1c52895dd00c04fc0aec95d5⟩,
⟨2390,0x6eaf4de24a08003e41d00dc06c02dc14009904582200e206102800f806e020,43,0x1f3864f874224fe1b6c2f98f9610303a4887f90072014403846c08db1cf239f8a5e15eb196a275082c92a210ec26d0a8314fb2a5454c0aa115a62b5c568892393f000c05774aec95d51e363c68647006d⟩,
⟨2014,0x6eaf4de24a08003e41b00a004c81c40c205e02c814009001c,51,0x1da83cd077b069424902f702050bda0f881ce0ebe055625582e105b21e20126824c8f211e343c7078d8d281c225448a8c15062b4c491c43b123010dc2e003238b81177e1f78288141328c257ac03689d413684c1c52895dd00c04fc0aec95d5⟩,
⟨2014,0x3757a6f12503e41b00a004c81c40c205e02c814009001c,52,0x22a44b548a7915e15de1ab45808ca40f3c1dd04b105e00fbe2d703239249129631546108c8610fe259c4ab888c114c48c04370d141a304e8095812b12550486c3ef146129ac5374af58ccb2bac01b495109d413684c1c52895dd00c04fc0aec95d5⟩,
⟨2673,0x5f010007d03d01d00b8041,2,0x4a78957⟩,
⟨3863,0x3757a9d12504001f20d80648280132080030817c0b201c,47,0x407096a102826a84e2468a0a711a0e4a30926123d16a02d6c5778d18166a17482ec05d60b643c4024d0f211a463844a8915182a0c5684ad312470a205358af589b425444c1caee806027e057645e48b6616fc48c09d00b83⟩,
⟨2014,0x1babd3789281f20d805002640e206102c814009001c,52,0xb64571078815130738348c4710d301c0a30ec356875310fe32184a585d807c41e783ba070a0fe62d7468a0d180fbe4ac0958921b1e2e48c043713a016fc2d983240b830fbc4c1c03014d62bd6332caeb15dd27e05764aea806d14a24a884ea09b4⟩,
⟨3863,0x3757a6fce883f01d40e106c032417008804382000f207102e016c0a0041,29,0x12ec1af02ac8722119915921ab461d89d20f3c1dd03850818190c252c4940cd81800255c4ee8d1429ac57acaeb15dd27e05764aea8ba7⟩,
⟨5613,0x6f5f4de1c807403841b00c9044021c0f20710308140082011,22,0x6108aff03042bbc55912ee25d83ac43dd0c860fba0fb41f100602978332caeb15dd2bb257544ea0011⟩,
⟨5629,0x3f41ea0f207503a01b00c905c0280132087,6,0x6be0e79277a4d948070d87⟩,
⟨5638,0xda869bc46017008003f41e80e807083601920bc044021c10007903881840a0030,15,0x304c93f8eb1193e1ee83e707dd00c05758aaa15b218de5774aec95d5⟩,
⟨5639,0x23007903a81d00e106d036019a0c905c0280132087,8,0x1af84af095e8e871c9a4bb06c39554⟩,
⟨5640,0x1b50d91e5dc3f819908003f41e80e507083301920bc05c02c0140099048021c05001c,15,0x3cf879591d7219e4344800057a2b8e1ba872215282a1c53aca821502⟩,
⟨5641,0x359219806c02e0140099044021c0ac054,5,0xb3b200437cc73c8e81⟩,
⟨5638,0x69bc46017008003f41e80e807083601920bc044021c10007903881840a0030,9,0xc86191258183ee80602bac5774aec95d5⟩,
⟨5642,0x53019806b02e014009a005,5,0x79060a28145470c88⟩,
⟨5613,0xdebe9bc49419908003f41d00e106d03601920a004c821c0f207103081700a001c,35,0x582061d839c190c3744b05070a103058180c10ab22bda581cafe8060290052f0aeb15dd27e05764aea89d4136841640088d87250a4a88a8315ae2a0453e4aa91504⟩,
⟨5638,0xdd5ea743c01c808003f41c20d8066832418c0a004402000e206802b01500a0030,10,0x3e50aef26d84cd059d91081d604c9c97615d9⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨5638,0x3757a6f0f007202000fd07503a41c20d8064828011008704001e40e206a02b01500a0030,22,0x9770eaa15de4b3c57f8c3b1842060855916060f741f74a5e15eb19965774aec95d5002231dc64315d6⟩,
⟨5640,0x3757a6fce889282000fd07503a41c20da06c0324140099048021c10007903881a80bc05602a014004001c,48,0x114e1e4068c061121ca43a48480df9219e15e84a115c707381ab437586ea21fe0f883cf07740e141fcc40c1606190c5324a6e95eb2bac26d094295072a025548a8215412a0a55fca8196091b0e416495111992bba4fc0aec95d5⟩,
⟨5643,0x2e008003881ac0d0050,3,0x2c446448c88⟩,
⟨3863,0x1babd3789282000e106c032414009904381e40e206102f01700b605602a014004001c,49,0x18218762ac89678f451f5a3bd84a10dac1b481ab46ce8d950f3c1dd038508182c105818643160b233231dcaf6957f2aa453e4a8195042a02582478b8d870022364403014bc2bd65758aee93f02bb2575403689d4136841649510ba7⟩,
⟨5640,0x3757a6fce883f01d40e807083601920b804c82000f207102e016c0a0041,31,0x554c7569529257a4bb07498ab21d9244d856486ad187627483cf07740e142060643094b12503360600095713ba3450a6b15eb2bac5774aec95d5⟩,
⟨5644,0x6eaf4de19907e83a81c20c904302000e206f03501a00a0030,27,0x2bac99c12ee15de346057f8c5d18421f204ec0f1e1e083c0caae0d232ac25408a808ccb2bba5764aea8ca4193e1f38a5e15eb⟩,
⟨5645,0x4001fa0e807083781b00cd0648318140088,6,0xac0155222103ac499392ec⟩,
⟨5645,0x1babd3784001fa0ea07403841b00c905c028013208804302000f207103501640ac0540280104060020,39,0x56ccaa7928e1d6225f0977060015de242068c0aff18bc317461087c81564583481c103b20742cec8010e791d02583065207dd28c252f0a6495eb199624306378c862bac5774aec95d5⟩,
⟨5646,0xce8866414009904300a0038010,10,0x1ce04990db653e4a870d232a085408a808510⟩,
⟨5647,0x9c0480218038010,7,0x3c84ae38d290af40e6c1ce057b⟩,
⟨5648,0x67444940f207403841b40d8064828013208804301c406201c,14,0x36d8d2829f63a1c7ea160f200039e4b0703e20e1426d082c92a2⟩,
⟨5649,0x1babd37e74449410007e83a81d00e106d03601920a004c822010c08003c81c40b205602a014004001c,14,0x644960d0fba5840a5e15eb2bac57749f815d92baa26d082c92a2⟩,
⟨5650,0x6b2446010007603841b80da06c03341920a004601580a804c,11,0x4cd059d9312257844205530aa22b045580aad12ec⟩,
⟨5650,0x37afac9ce884001c20dc06d036019a0c9054028010c07903881a00c205602a01400980410180080022008,22,0xe7800104be02d435b079b1e343c6c6941612063c0ca40fe02050414504ca23890c193e1f384ea14bc⟩,
⟨5651,0x359223008003f41d80e106e03601a00bc050025c0ac054,7,0x2cec9b2903a24fe4420ad91582⟩,
⟨5650,0xdebeb273a224a0cc04001fa0e106d036019a0c9054028013209004301e40e206803081580a80500180080038008,19,0x3c5469415122c263f84800160f2c244c9c9760ad820b24a149510c9f0f9c27504da14bc⟩,
⟨5651,0x6eaf4de24a08003a01c20d8064828013207903881a80c205c02c814006001c,69,0x15812b62442086890cf0af4080c19105220a8824b8ae386ad0dd44ce0977060004be2bbc4840d18277a1a9857f8c5e18ba1eac61d8c210f021f205591612193e58303e707dd2826511ca3094bc299257ac665890c05563b2475f16112c1041649510f17170619285d38b7b16ce2d384ea09b400da31bc64300602bac5774aec95d5⟩,
⟨5652,0x674415009004301c4082031,13,0x6b60f363c6878d8d2907365714ae386ea07c41e783ba070a⟩,
⟨5640,0x1babd3789282000e807083601920a004c81e40e206102e01640a001c,27,0x3224b0987dd2c283af876496112c100180a5e15eb2bac5774aec95d500da27504da105925442e9c78b8b830c942d9c5a70b7b⟩,
⟨5649,0x1babd37e7441d40a804001f40f207102e016c0a0041,9,0x6ad0f3c1dd038509281800255ca6b15eb⟩,
⟨5651,0x4001fa0f407603841bc0d806683241780a0,6,0xac095b1221049fc99392ec⟩,
⟨5653,0x37afa9dce886602000fd07503841b00c905e02e01500a004c822010007903901c40de06802c81580a805002080c004001c,40,0xb8e16c8356874f0cb01160300067e106424203530c5e0f5630843c087c81564584c81d10280af82cec8001002201c1248afa8e791d02511ca2a146129925774aec890c2c16327c3e714bc⟩,
⟨3799,0x1babd3789282000e106c032414009903c81c40c205c02c814006001c,74,0xac095b122104344867857a04060c882910544125c571c35686ea2670180012f8aef121034609de86a615fe317862e87ab187630843c087c81564584876b8ebe0556585464f960c0f9c1f74a09944728c25324665905912182e9c78b8b830c942d9c5a70c862c1631dca5e15eb2bac4a1468a161123325820aee93f02bb257545bd89d4136801b403012a2⟩,
⟨3799,0xdd5e9bc49410007083601920a004c81e40e206102e01640a001c,39,0x14f022585b20af8124880015f51d023e7c75f160e0d5a1ba8b0a03e20f3c1dd038507f71dae4664b040f171706192803014342bd657749f815d92baa01b44da105925442dec5a70b67⟩,
⟨3863,0x6eaf4de24a07001f40f207103081700b6050,13,0x623174018bc4a80c0012ae0180a5194d62bd64a884ea09b4⟩,
⟨5640,0xda86a742000ff07e83b01d40e806c03241780b805b828013208703881bc0ac054,25,0x101d266a491459d8aef259a2bfc756127f18aa5548ad70e4b2a085408a8087ba2bfa37c87088d872bba4fc0aec8ca4⟩,
⟨5650,0x33216007002f816e0a004c821810006102e016c0a001c,13,0x5d60b64188c24d06551e423c3ca870d232a265408a808510⟩,
⟨5653,0x359219806c02e016e0a004c82200ac054,5,0xb3b200440a073c8e81⟩,
⟨5654,0x1ac90cc04001fe0ee06f036019e0c905f02e016e0a004c82580ac054,8,0x2b6e4a38810924525a82cec8010fe1⟩,
⟨5655,0x8b41fa0d806a8334192094,4,0x1fe64af09921365⟩,
⟨5654,0xd4e86602000ff07703601920be05c02dc14009904301840be05b02b015006e01c,16,0xb643c8424d0d282a2456e094708dc204a585857785d615f42f2428815d9⟩,
⟨5640,0xdd5e9bc49410007403801b00c905002640f207103081700b605602a014006001c,46,0x81285b31fc25714800039b2c1e34a41de05b70caa188cb0b0ebe2c2a5848b04123d193e34603e707b118de32186520c890fba0180a5194bc299257acaeb15dd2bb257544ea09b420b221b891813a0250a345078b92a2⟩,
⟨5656,0x375610007903801920c105e02dc14009904001840b805b028010406201c,21,0x5b209343c84699150e1a463848a9f153d220034602eb0b9f0c4618bc40c0510294657ac82c8ba7⟩,
⟨5657,0x1a6f11805e01fe0fd07b83a81d20d806682dc13208003c81580a8038,16,0x26483fd080112cf19ba2cec9d70908248a4f0467015d62bba5764aea8c77⟩,
⟨5658,0x65dc49419a06d03601780ba058828013c09904b024003c01c,6,0x7c7057a212016cc82c92a2⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨5658,0x1a6f12505e02000ff07e83b81d40e906d036019a0c905b82c414009904382000f205602a0078038010,28,0x1bd24c909b290f22c340e7076f927625224a38b0c93f02bb2575482c890c13684a1491e92a21b2237c8a8115062a0e56cca808e11⟩,
⟨3089,0x1bd7d3789282000ff07e83a41b40d806482dc1620a004c821c0f207103081580a805001b80c004201c,42,0x8780e280b641ba857786f815fe5710610839c0f903044559161a077816dca2394c9199656f86448ca40fba52f04ea09b42bac31dc8cc80602bba4fc0aec95d5247a4a8800895132aaa5584a808e11⟩,
⟨3089,0xdebe9bf3a224a08003fc1fa0e907003681b00c9050026410e07903881840b805602a014006001c,50,0x35807810df01eac4920ab218aa49d8b0c93c1251e4a385e485ed0c463044ad991002a0c54047090e11288e5184a5194c920b224304371285194846649f80c8619121f74aee95d92baa0180aeb07ce18ee27504da14bc247a4a8891813a0⟩,
⟨3089,0x6eaf4de24a08003601920a004c81e40e206102e01640a001c,52,0x204a16cc7f095c520000e6cb078d29077816dc32a86231d7c5858b0a9612182248f468c07b1190c329064496080fba58609428d141e2e48c043713a01dae0180a5194bc299257acaeb15dd27e05764aea806d13a826d082c92a2169c2d9c5d38b7b⟩,
⟨3799,0x37561010708304100079030816c0b2041,4,0x12ae345086b92a9⟩,
⟨3089,0x3757a6f12503601920a004c81e40e206102e01640a001c,24,0x114e32185cf88aa1a304ac868a086e1e2e4e8076b8c1100c05324a6e95eb2bac5774aec95d5254427504da0b7b⟩,
⟨3863,0xcc84001fa0f207503a01b80d806683241780b8050026412c087,8,0x1af84cac73f927f2bfa361cad71502⟩,
⟨4311,0x6eaf4de10007e83a81c00dc06d036019a0c906082dc14009904382000f207102f0140082037,35,0x4eb06f793bd245449fc64f87ce1030440091e8d18114e3218b058c771e2e56b8a9895062a0454047090df21c2252f0a6494dd2bd65758aee93f02bb2575482c9285⟩,
⟨5640,0x6641d80dc066832410c04c,9,0x12bb154c2a6878f0f032ab8348ca811501⟩,
⟨5650,0x11884001fe0f007003041780b80540280120086,7,0x3e5878d0f1b220034a0aa11530⟩,
⟨5654,0x1babd3784001fa0ea07003701b00c906082dc14009904302000f207102f01580a8050026010406e030,32,0x20502cec7f09365201c49fcad916121d7c3b24b0a9608193e34603e708a718de321864487dd29785324a6e95eb196a5758aee95d920b22ac8aea9285⟩,
⟨4311,0x3757a6fce884001fa0ea07003701b40d8064830416e0a004c82000f207102f01580a8050026010406e01c,13,0x16141d7c3b24b0a960e07c41c28b0b10d72bb2416455915d5⟩,
⟨2014,0xdd5e9bc4940d805002640e206102c814009001c,40,0x12d6234068c07f725641f7c86b8d14246021b85600b9e16b82df85c0064717022efc6088ba716ce2d385bd8cf30fbc0180a6e95eb2bb057509f815e42bba5764aea806d14a24a884ea09b4⟩,
⟨3089,0x1ac908003e41d40d806803241880b70500264038010,16,0x738126475f0d281d5a3844aa915122a0c5690ad31247260e1440aee93f0⟩,
⟨4311,0x6eaf4de10007e03a81b00d0066832416e0a004c82000e205c02080dc038010,21,0x9df119233606798c11257a30ec6108c861296255c5d58d1429925358af58ccb2bac5774aec95d5⟩,
⟨3089,0x359210007c83a81b00d006783341920b70500264038010,21,0x39c1d7c12647578d2825aa38449d415522a24541895e95a42b4456986089247260e1440aee93f0⟩,
⟨5654,0x1babd3783f81d40790388178082037,11,0x321845388aa1a305324a6e95eb2bac5774aec95d5⟩,
⟨5656,0xff07903681b00d006783341920b805b8280132087,11,0x404899a924526a45418a810e831c9e37c87088d87⟩,
⟨5657,0xdebe9bc4ce0790388184082029,15,0x1be037e870a00c0511ca3094bc299232d4aec95d52bb057504ea086e⟩,
⟨4311,0x6eaf4de24a08003801b00d006783341920a004c81c40c205e02e0164038010,40,0x1fe84af09b28b3b20503f8486290002c1e584875f0ec92c2a5838b0c96182c2c2e9c5b38b4e16f633cc608928521ae0180af58cb52bba4fc0aec95d500da27504da1059254421b891813a0⟩,
⟨5650,0xdd5e9bc49410107c83a810007102f017006e020,19,0x30844a588a60fe62eac68a0d180f8c4ac095894d629ba57ac66595dd2bb257544da12a2⟩,
⟨2014,0x6eaf4de24a06c0280132071030816409001c,40,0x1192277c6108c8619b0252c4ab8bab1a284ac8b0b0cf32c24435c43713a015642bbc5890b13162a19081fd0aba15ea2cac3ef006029925358af58ccb2bac5774aec95d514a24a884ea09b4⟩,
⟨4311,0x19d112508c43981c80b803a01ca0e106c033419209904001c40ce050,15,0x327c54f96001e3c3c0cb0a0d281d7c3b247268ead257a4bb056c09b4⟩,
⟨5650,0xe403a01b00d00678324132087,2,0x6bb8d87⟩,
⟨5654,0x1a9d118878039010007403841b00c9058028013206102f815c038010,13,0xf072c1e34a0b0910ca22104bb85778af816e45764a7d8bc9⟩,
⟨4311,0x1babd3789282000fc07c83841b00c905002640e206102e01600a001c,46,0x59a8ba02c2c18701f1062f10302d68b000bad13a42b2455910d72b025548aae15a52b485688ad3125018763084643094b12ae2eac68a14a329785358af58ccb2bac01b44ea09b420b24a8898395dd00c04fc0aec95d5⟩,
⟨211,0xd6484001fa0f907503841b00c90608280132087,2,0x698d87⟩,
⟨5654,0x1e008003f41c20de06c03341920a0,3,0x442099392ec⟩,
⟨5658,0xcf03781ae0a004f826813208e,2,0x8130f65⟩,
⟨5659,0x6a773759a30e706781c20d7065032414009a04c82380c205f,8,0x25dc2b8c96a0aef0ba416c8b0d0bc9⟩,
⟨5660,0x1babd3787f03d81e008003f41f20ea07083781b60d806482f01580a004e0218100071035014008201c,7,0x583c7ea03e2221057dc9c21616⟩,
⟨4311,0xdd5e9bc49410007c83841b00c905002640e206102e01600a001c,47,0x3b488840ff31cf24d8080113542c38586c5e4861c191c19547908f1e1e083c6869b8d2801a65604ad7158a2ac25460a8315a52b445684ad3057c114841249fb928521ae0180a5195eb2bba5764aea806d13a826d082c92a2⟩,
⟨5659,0x1ac911804001f20ea07083601ac0d006482e0110087,12,0x245a394c923925c1d624948ad315a02aa84c1caee93f0⟩,
⟨5659,0x1ac908003e41d40e106c03581a00c905c0280132087,12,0x1d6255486fc15a41d023858a83161b1b0e4c1caee93f0⟩,
⟨5660,0x3757a9dce888c02000fc07503841b80d806b03401920b8050026410007803901c40a0041,36,0x2c281f6c75f0ec918882c047588c2113b82bbc9730c631a30337499b122d248e4970452110824a432ecad315a02b045550a5e15eb2bc84c1c9f80d142c3633ccaee95d9⟩,
⟨5661,0x3757a6f12507e033819808003e41c20d806b032414009904582180fa071030814004001c,50,0x3c7835d0fb61ec049202052c2824e4b078ec9055625446220f9f1cf2410c9aa0c3b1a304038944125524b6491c92e08a428265184a5e14d62bd6572c4ea105925444c1caee93f02bb257544ab89b41e243c6c78e0c86191c01b403015d6⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨5660,0xdd5e9bc49410007e03841b00c905002640f007103081740a001c,36,0x23884af45530a9e2b145570ad1161d1e3c3c0c78d0d282a245418b0e161b25d82ac85b90ac316b834500300cb5199601b44ea09b420b24a8867995dd2bb257545df864e⟩,
⟨5661,0x6a7445a1fa07e83ec1c20df06c032417409903d01840ba056,11,0x2ac8b0b8ac020042e689aa0b6426d833f49c395d9⟩,
⟨5661,0xd4e88b43f410007e83ec1c20d806482e814009903d01840ba056,8,0x166a2af85600ab22c2c5874aec9581⟩,
⟨5662,0xd6489283c01cc08003f41f60e106e03601ac0cd065032414008c,7,0x4d5095e1387153c58589760ad8⟩,
⟨211,0x6eaf4de24a08003841b00c905002640f007103081600a001c,53,0x160f1e0e0f8840c1600184231348df961e16e458746838c9f250249f46470f1e1e063c6878e15812b5c5628aae15a71a5053ecad295a22b42569845200d320924fdc942961c177e435c03014bc2bd632d4665806d13a826d082c92a219e65774aec95d5⟩,
⟨211,0x3757a6f12504001b00c905002640f007103081600a001c,48,0x22083e5868a123d1d7c3b245ae0d1812ac17082ea05d8177e16c830f861e09343c4032a8f211e343c6c6940e112a605448a8c15062b4c491c918086e2740034c28814a32bd632d495109d413684c1c67995dd00c04fc0aec95d5⟩,
⟨2390,0xe806c034019e0c905b8280132087,4,0x2aa45410b090e11⟩,
⟨4311,0xdd5e9bc1f80f907003601920c105b828013207f03881840b8058028010406e01c,47,0x3f8446e100724ba44a8ad3160e1a50255895e92eb15642b2464f87422778580057787cc187630846430afc0c5e0ef032a894b17562c3830f14a329785358af58ccb2bac01b44ea1059260e577403013f02bb257544ab8d14⟩,
⟨211,0x1babd3789281b00c905002640f007103081600a001c,60,0x1fc2403846c137322ae5698b070d2812ac4bac3a112d524921ef43e58ca41842315431783bc0caa25a464308a60c3e2ac845c889516d42b0c5ae10d7111848c04370d141a304e8095812b12550034c9838cf300c0528ca6e95eb196a332caeb15dd27e05764aea806d13a826d082c92a2⟩,
⟨4311,0x1b230bc03a810007903881bc0b0041,6,0x62d08f6138032249e8890c⟩,
⟨5613,0x37afa6fce889281c20d8064828013208703c81c40d406102e01600a001c,45,0x11992bda1ab4b04851c0aa02e805d38b59106423c847c8b6d18de23d84800c8627a24fc082c890c0fe61fdc38507740f3c4aa44e50cb51b0e187031787dd21ae532403014bc2bac5774aec95d52544528c4ea09b4⟩,
⟨5613,0x1bd7d37e7444940e106c032414009904381e40e206102e01600a001c,34,0xb050ab22c2c560870406ad127057b45e4861c2900528c82c88180c5e1c283ba079e0fba435ca6494bc2bac4aa44e5006013a826d0aee95d92baa32d49510011⟩,
⟨5660,0x11804001fa0f207503a01c20dc06c03341920bc05c0280132087,7,0x4e1c94016072bfa56c8b0b1582⟩,
⟨5661,0x6f5c46010007e83c81d40e106e036019a0c905e02e014009904382000f207103701600a0041,10,0x93f8c9f19ba2c444e08c772c3856c8a5e14c9⟩,
⟨5661,0x37ae10007e83c81d40e106e036019a0c905e02e01600a004c821c10007903881b80b005002080a0038010,11,0x571c2bd06ea20000e707040ee31dba58749760d91⟩,
⟨5662,0x69bc46010007e83a81d00dc06c03401920bc05c0280132087,15,0x4eb89680e5324fe3ac472695fd2bac57749f815d92baa361caaa15b2⟩,
⟨5663,0x6d4b59217004001e40e206802d01600a0038,3,0x23c8b0595dd⟩,
⟨5662,0xdebe9bf3a223008003fc1fa0ea07403841b80d806482f01700b6050026410e08003c81b80d605e02c015c0a003e,18,0x41f84661248123093b0a2515de4bb8940161e2b64521cafe93f02bb2575449c0a8e⟩,
⟨2491,0x3757a6f12503841b00c9050026410e07103081600a001c,53,0xd902c3c38144dd86ad191624e06108c5a18ee587c59a8182157c2b00559161d17622efcaf680111b224f44a6e8ccb27e001b482c890c250a20603fb870a0ee81e781f107dd21ae5324a5e15eb2bac4aa44e500d300c027504da15dd2bb2575465a92a2⟩,
⟨5613,0x67444940d8064828013209004301c406201c,11,0x39e48000ec92c1e585082c92a22c1c1c281f109b4⟩,
⟨5648,0x6b273a224a0b803841b40d8064828013208603c81c40c205f02c014006201c,28,0xbac16c8375161f204c466463b93542c204f4403015dd27e027504860e811d7c40082be10001f3e57b4b07070a07c426d082c92a2⟩,
⟨5648,0x35939d112505c01c20d8064828013208603c81c40c205f02c014006201c,29,0xd280db65608af71108270858405e493f0250a4aa44e5006013a8577465a8fd41d023af880710021f3e57b4b07070a07c426d082c92a2⟩,
⟨2491,0x1babd3789281c20d8064828013207103081600a001c,58,0x2d990310af443fc88415c32a7a56081978d291a4634a01b686db1cdc57b85df861c2c2012488001002201c3a047cf8fd41d7c57b4b0709bb255250d0a5193f000da416494289ca196a206031787f725441c281f107dd21ae532403014bc2bd62750aeb15dd2bb2575406989b4⟩,
⟨211,0xdd5e9bc4940d8064828013207103081600a001c,44,0x1a463814a9e86ad2200323849c0898117c316863b923010dc587c9d007f8100a26ec3cf07740e1420603ee90d7250a272848600d327a20180a5194bc299257ac65a95d62bba5764aea806d13a826d082c92a2⟩,
⟨2491,0x1ac908003e41d40e106c034019e0c905c0280132087,10,0xa830e812aa837ccb09161b1b0e4c1caee93f0⟩,
⟨5613,0x4001f20e807283841b00d006683241700a004c8218038010,12,0x1d7c0e7075684992aa434a0a8915a42b4c4af49280510⟩,
⟨5648,0x1babd3783f01d408003881980b8041,11,0x30844a5895717563450a6b15eb19965774aec95d5⟩,
⟨2491,0x1babd3789281f20e106c032414009903881840a201c,32,0x1d5e554875f15a42c1e229082493f72c204b5463193ad2bda26ec58c12a813a826d082c92a216560fe85778af515642ae898395dd00c04fc0aec95d5⟩,
⟨5613,0x1bd7d6483800fe07d03881840be058028810407c038,5,0xb350c1a2e7c5b50644⟩,
⟨2491,0xdd5e9bc4940f906c032414009903881840b001c,36,0x12d2202445c85e916b8190cb0808a62bda255c4460d141a304ac09588c1110ec48c043713a013760180a6e95eb2bb24a884ea09b416560fe85778af515642ae806995d5⟩,
⟨3089,0x11804001fa0f2070836019e0cd0648318140088,7,0x4d4899b13342c2c3ac0ac11554⟩,
⟨5613,0x359210007e83841b00d006783341920b8050026410e04e,17,0x15802ac85858573133626a836986f990021d023b8ca830c111c9e361c6c893f0⟩,
⟨5654,0x6b2446010007e83841b00cf0668324140099,10,0x95e0ff426ca40089aa133626685858ac11327⟩,
⟨5661,0x35920fd07083601a00cf06683241820a004c8138038010,14,0x7308ebe073812647820f031a505448a7d96162bda4aa42881059⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨211,0x3757a6f1250360140099038818409001c,46,0x2bd10002b8639e4694960e12ac3b248cc95c70d5a323864a87ad0f0e24e045f1619246021b89d0161d139433cc4dd8ab215de0fe855d0af51656034c3ef105913a84a884da00602bd632d4aee93f02bb257540368a51⟩,
⟨2014,0x35921f808003e41d40d80648280132087,10,0x6be13641c2c496c452105a260e57749f80d87⟩,
⟨2491,0xdebe9bc49610007c83601920c1050026410e08003e81c40c2050,46,0x610960a158658005648c4d15604b1095d8818214a3ab0758899c064237e0918100a220a3a0470c0e112aa4551077195422a0c5690ad115a60fbc361c00894802978332c789108420b44c1caee806027e05764aea8a01⟩,
⟨2491,0x6f5f4de24b08003e41b00c9060828013208003e81c40c2050,29,0x102b1a6c3f84883136f275a4038944137424b6491c45214fd2a7a5404ad30d241a4634a04dd8f122108416898395dd00c04fc0aec95d5⟩,
⟨2491,0xdd5e9bc49610007e03e41b00c9050026410e08003881840a001c,58,0x3ff85701d1220601ce160000e015206108301175a3134b050ac915864b106ee8ab0257628908528eac1d6238646fc0df32460401c7408e181c225548aa20ee32a0c5690ad115a12b4c1f786c38011290052f066585261e24421082d13072bba01809f815d92baa26ec68a15eb⟩,
⟨5661,0x359224b08003e41d40d80648280132086,25,0x10f71a6c4d407f0936f275a4d90807137424b6491c45214fd2a0256986930d241a4634a0789108420b44c1caee93f0⟩,
⟨2491,0x3757a6f12584001f20d8064828013208003881840a001c,24,0x250242948508e191be6402874095ae1dc65418ad115a12b4c26ec3ef0d872c3a01809f815d92baa3c48842105a⟩,
⟨5662,0x34de1c807503a01b00d00668324110087,9,0x13ae257a394c7268eb12bac5774aec95d5⟩,
⟨5664,0x6f5f4de23007c83801b00cd06482e011008704001fc0fa07103501840b80500200070036018,41,0x2ba284802e4293836f06b8151c4b48ce024ba0d4c9de054d0c464eb81a20a2515f81ee87298a3c15de3ab097592bb2c3c521ca5194dd058a4c1caee93f02bb2575400895542b4c321803015d6⟩,
⟨5665,0x37afb7eda86a773a21c807c83601a00cc064828013208704001fc0e206c03081700a003a,36,0xd5a38b8a94031c06b61c3c40c150422880c0458887db1d024eb81a20afc14481ee86fc0e5314782bbc7268eb12c245200a4394bc20b44c1caee806027e057646c38ab2⟩,
⟨5666,0x1bd7da86b244962300cc83e81f20e406c03301920b8044021c10007f03881b00c205c02d01640a004d02000e8038018,30,0x5808af112c44c6c29d123006de492430d8070249c2cd4180936426be2d6c0b78d7c18764eb4a4014a329ba149860e13072bba01809f80011⟩,
⟨5667,0x37ae24b04001fc0ec06e03081700a001f,8,0xa7425a431185d8294653742930c1c⟩,
⟨5668,0x6a743a016007803801a20ce06602000fe06102e01680a004001d0078038018,6,0x1b7862307fe2bf07cf0aef⟩,
⟨5666,0xdebe9bc4962300cc83e81f20d806883301920b8044021c10007f03881b00d406102e01680b205002000e8038018,46,0x180807014480e707560dde1c9e589029596230dd43910387881816223380b000c5d24ba30849de0c4d2c4454a0a821480294652f065a8ccb0a4c421060e13072bba4fc0aec80112aa855acad30c8600c0575855915d5⟩,
⟨5665,0x6eaf4de24b11803f01f20d8064830414009904382000e206102e01640a001c,46,0x9da12c4245a3ab092e8df81be640387408e181bc23844b1116210a902e886810bad15922ac8b100c8617561440af595d600da149860e105a260e577403013f02bb257546c38d142a905550ad015a61402346095889bb⟩,
⟨5665,0x3757a6f12588c01f80f906c03241820a004c821c10007103081640a001c,37,0x142628f2149c5420354144a25a41a20b0115de4bacb0f0ab2126628d85b40ac316b82e745bf1621290e5374af58526260e577403013f02bb257546c38d142aa8346095889bb⟩,
⟨5664,0x3757a6f11803f01f20e006c032417008804382000fe07103081700b00500200070036018,15,0x6005ad0ab2166a58805b50bab161c5764aea80111a281538a5195eb⟩,
⟨5664,0x1babd37892c4600fc07c83601920c1050026410e08003881840a001c,44,0x284c51e42938a8406a628941a20b0114782bbc75612eb25765878499861f15642da85618b5c2c401538b108d1825622804288148729465374af585261838416898395dd00c04fc0aec95d51376361c68a1554⟩,
⟨5665,0x1f20f507903a81d00d80648280132087,7,0x35f06f093642778403882d0d87⟩,
⟨5664,0xdd5e9bc49623007e03e41b00c9050026410e08003881840a001c,17,0x13f9253e4974b1015bd2b4c32d460e105a1376588498395dd27e05764aea8060⟩,
⟨5666,0x6f5f4de26612587003200db06603241820bc05c02a014009e04e022010e08003f81f40e206102e0140038016,29,0x3a20a540e704be06ea1aa6266c38788180cac2c443ed862316022bf09978af115924c6c5591434294652f0aea8526183842948420a01⟩,
⟨5669,0x37afa9d0e003e41e80d806883341920c606082f01700a004402000fe07103601840a0040,22,0x4be09691336338040c125d0fb656945808afc2aa62bbc75612eb257652f0a6e93072bba01809f815d9⟩,
⟨5669,0x1bd7d4e87001f20f406f036019a0ca06483181820bc05c028011c08804001fc0fa071030814009a040,26,0x4cd881812f81f6c4b48b0115f83380577925d1ee85694ab095532a9e3ac4b128ada159252f0a6e93072bba01809f815d9⟩,
⟨5670,0x353a24b07f03e81f20f407403781b00d6065032418c0b805b023811004c,14,0x91693c424ba3dccad2959b2ac2554caa7932f1d622ad05581230⟩,
⟨5666,0x6eaf4de24b0e006402020f907a036c1b00d606483181820bc05c02d81500a004f027011c08804382000fa0710308140038016,19,0x5888b128ac32c4c34609588a012bd64c1caee806027e05764aea9230213e42948511084⟩,
⟨5669,0xdebe9bc1d408003e81c40d4068028013c09a005,10,0x6108aff03022c44a5e0ccb2bba5764aea8ac9⟩,
⟨5671,0x1babd37e7444cc24b07e036c1980c005402000e206102e0140038005,27,0x150431189180ba4573c29506eb0dd41d08b128548175a2bc4564931b15640180a5195eb2baa149860e0d1424e842948420bab⟩,
⟨5672,0x67442e00c004001c40d80680280100074029,5,0x7510de21e803e70b11⟩,
⟨5673,0x7242020fc07c83d01e00e807003601800b8,7,0x4fe494f925d2b785694aa91553⟩,
⟨5664,0x6eaf4de24b07e03e41b00c9050026410e08003881840a001c,47,0x589c56192bb15603ab075896292c4442949aa0e921bf037d86d30df11be612489181000200e40287408e181c223b8caa1152a29f65418b100d14196a01b460e0f12210841684dd80111b0e588498395dd27e05764aea8060⟩,
⟨5666,0x34de1c807c83dc1d40da064831816e088,9,0xeb326a84eb892212492bac5774aec95d5⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨5671,0xdebe9bf3a20e006002d810007603881b00d4065028011008002c014806c02c005,12,0x8c01d404898544105e1e900b416280e845150a5e09b3⟩,
⟨5674,0x6c01e00d106002c415808f,3,0x3e647c20f7d⟩,
⟨5671,0x1bd7d37e74449623011483f81f20da06c03581980c9063030014009904382000fe07103081700a0040,64,0x21ba2b945778d43160258a83ed913410303a4872206b42c4e12345870b6a166a01e02a68301140a2b1c61d916a27884b005ad922d26a8528ca5e0cb50a4c3070ab3157c2b403380643160a15640044a4015d62a5054b8987155a1d622890756162224ba5698b1093072bba4fc0aec95d520b455506c38060⟩,
⟨5675,0x99849621d08083f41f20ea06f03681b00d7066031817a0ba0500264110087,14,0x6d5132f2c043bd898d908523a04a2485f0f1221084ac09fd9507⟩,
⟨5671,0x1bd7d37e7444962300cc84041fa0f906d03601980c9063028013208704001fc0e206102e014008001c,53,0xf9e1b4636a0b01108520003fa4b15921c0aca588c62e8c5522884dbc6bd936d2c4e48c0b110eac1d6232d48420c1c1b0e4fecaa415542ad6338092e95a62c424c1caee93f02bb24168643160a15645754008948000c057584d792b02a045410a839501⟩,
⟨5668,0xdebe9bf3a224b11806642020fd07c83681b00cc064828013208704001fc0e206102e014008001c,43,0x24b8b120bc012d23ab457e12c00aa2588c57793ae26a81ee87278e531ca0589c28814a329ba32d42930c1c1b0e5550ab58ce024ba5698b1093072bba4fc0aec905a190c582855915d50022520003015d6⟩,
⟨5668,0x6f5f4df9d112588c033210107e83e41b00cc064828013208704001fc0e206102e014008001c,29,0xc2118ba3134b118d7c0a544d7cb120ccb0a4c42106c38ce024ba5698b1093072bba4fc0aec806020b4582855915d5002252004d792b0⟩,
⟨5671,0x3ec1c80e206601fc0f907b83a01b00cc0648280132087,10,0x96213b41d5848b46fc0df31d0238607088d87⟩,
⟨5675,0x6f5c10007f03881b80d805902b8140082021,5,0x62d12c41f6ca5e14dd⟩,
⟨5675,0x37afb50d6489984961c807c83541980c9063022010007f03881840b80500268110082005,28,0x5781520a3c8cff15122bc458087ae2c562c3830d8b6a166a01e02a68301140a2b1c61d8eb316b6528caee8c1c058a1498b051480⟩,
⟨5676,0x1bd7d37e7441c00a804001fc0ec07103701a80c205e02e014009a041,13,0x6ad0f021d083ed87c10f4a24b431689690c46528ca5e14dd⟩,
⟨5677,0x6a7449622110e84041fa0f907a03781b40d806b83441980c606282d81480a004c822010e04e,18,0x6d41602210a40007f4921c2512341467f92cb15de2bc4842105a25604feca839230⟩,
⟨5675,0x6f5f4de24b11804041fa0f906d03601980c9063028013208704001fc0e206102e014008201c,59,0xae8a1207810a4e1f6c3d2892d0c5a25a43118afc2c5a1544b118c5d18424db48a20c4d26a435f0b1592302c44528ca5e14dd19963070162852619c03218b050ab200225200aeb15012a04589c92e95a62c424168ad0154827f63ac45120eac260e577403013f02bb257546c39554⟩,
⟨5675,0x37afa6fce8892c46010107e83e41b00cc064831814009904382000fe07103081700a001c,57,0xdaa035c2bbc71c0afc1dec58b08e80df218ba35b893f122d1842451096813b4189a35f085290a124e84dac9af962b1d58332c60e0f122108361c00a15b219c05828559001129005404b1215282a08589c92e95a62c424168ad015542a904fec98395dd00c04fc0aec95d5⟩,
⟨5668,0x1bd7d37e74449623008083f41f20d8066032414009904382000fe07103081700a001c,42,0x4be08522c5825a44530afc15de48b462a87ba1c7837e07278e531ca058acb121627190c5828559148029ba575860e00111b0e4fecaa415542b40338092e95a62c424c1caee93f02bb25754030105a⟩,
⟨5668,0xdebe9bf3a224b11804041fa0f906c032414009904382000fe07103081700a001c,53,0xad91508239ca3b8859284844f42939531225415104be150126561544b118a2512d23a0491693ae16022bf06fc0e531ca028f05778e3b1d584bac95d961e2c48521ca6e95d60a4c361c9fd95542b40338092e95a62c424c1caee93f02bb25754030105a⟩,
⟨5666,0x34df9d112587f03901b60bf03f41f20f707a03a81b80c906303141800b704c821c10007f038817808001c,33,0x8591c70170c4be11ba23a048984b4891824fc317496809430a54429493a0c55275c58889248df22bba5764aea8526210841686c38ce0135e32184c195d6⟩,
⟨5675,0x6f5f6a1a6fce886a01920c005c021c10007f03b01c40dc06c02f014008001b,20,0x23d424603cd15cf0dd639103a1079d1030151058887db12d252f0a6e95dd2bb257544c189b3⟩,
⟨5666,0x1bd7d37e7444961fc0fb072033210107e83e41ee0ea06e03601ac0cc064831814009904382000fe07102f014008001c,58,0x8428f2f1a863cf86d5078b0f321d4448c0548251234146ef0cff25962bbc5788b010f5c58ac563935f187635f08b513b4245a48c0b110eac1d625374ae58526210841686c39621260e57749f815d927f6338055915d52a62541ca8094eb2a1c5408a941504190c260c95815d6⟩,
⟨5666,0xdebe9bf3a224b0fe07d839019908083f41f20f707503601ac0cc064828013208704001fc0e205e02e814008001c,21,0xa862c56289457787ba1c9e28f0b110c861306521caeb052620b44ac06700bbf15645754a941504⟩,
⟨5675,0x17e04001fc0ec07103701780b404d0208070036005,16,0x5e2049c3c080780ee81dec15d14240a4e322c3d285440b9a2f004b482c5⟩,
⟨5677,0x1a6f0b802000e206c0350140082029,3,0x1f383a1070a⟩,
⟨5678,0xce888b01c80a805280e805c028,3,0x1e2c3569131⟩,
⟨5678,0x1b50d91e7444fc24b116088443a1c80d806a02020fd07a03c01d00e406e03601aa0cc06483181800b805b0298140099048021c05c028,26,0x8428f2f1a863cf8b1511341c8858b87f4921c251234149658eac1d6242106c3950729d654389af90020a9033fc9180526⟩,
⟨5666,0xdebe9bf3a224b11804041fa0f906c03301920a004c821c10007f03881840a001c,60,0xf7458b8b168d7c22d449245638c4d1bbc31546108aef15e2321862e8b010f5c3224b15962216d42dc8a971528166a5414a8215022a022af8b138ab22978537465a8ccb2bac00446c392b027f65520aaa15a02b64338092e95a62c424c1caee93f02bb25754030105a177e153cb120526⟩,
⟨5666,0x6f5f4df9d112588c02020fd07c83601920a004c821c10007f03881840a001c,43,0x3cec55010cd29d644a8543909e26a454089958a251bd23a049d70b0115f837e07298e5014782bbc7560fd225d64aecb0f1622177e5890ab01554290e5758842105a1b0e588498395dd27e05764aea8060⟩,
⟨5668,0x6f5f647976125864019e0c9050022010e08003f81c40dc06102e014004201f,8,0x1aa620601ce07dc076c588c03014bc⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨5668,0x6f5f4df9a3133092c3200db06603241800a8050027813808804382000fe07103081700a004d,25,0x7c10e841c284d786ea0b64589032b062316022bf09978af126365828a4014a329785774aec95d5183800448529084⟩,
⟨5678,0x1bd7d37e7444960db06002d815008003f81c40c205c028013408001c,29,0xac72c5030843a108890dd614e843495cf0c4624602ec09430a5426bc4c18060294652f0a6e8ccb2bba5764aea95cb0a4c421060e1274⟩,
⟨5679,0x34de24b0b8036c15008003f81c40c2050026810404201c,17,0xc2118ba1f203e087420e141ba82ae05410b6e018066595dd2bb257542931084⟩,
⟨5668,0x6f5f4df9d112586401d00db06c032418c0c005b02a014009e04e023811008704001fc0e206102e014009a01c,21,0x15612a9e3dd075792eb15de2bf0311962f2c5c2b68b1214a32978575460e12300af8427c8511084⟩,
⟨5678,0x1bd7d37e7444960ea06d830016c0a804001fc0e205e028013408001c,24,0x158e58a061087421112170c37588692b9e24604a1852a135e260ca5e14dd19965774aec95d52b9614988421274⟩,
⟨5664,0x3757a6f12583e41b00c9050026410e08003881840a001c,65,0x15612a9e3dd075792eb26362bbc5788b012c562da030f962f2c5c2da8b048abe2c48589885110a5213e2e9c9aa0e921bf037d86d30df11be648c080010071d0238607088ee32a5453eca8316221a304fec95816202c42361c00894a329785374af5806d0a4c3070789108420b44c1caee806027e05764aea89bb⟩,
⟨5666,0xd37892c1f20e807003601920a004c822010c021,17,0x10f70cac3a2c800100e1cf24fc0aec95d520b434a0a808d232b8634a47891084⟩,
⟨5668,0x337594912582400c2021,5,0x39b2b8a0f08ae395c3⟩,
⟨5678,0x6eaf3760fc04001c40d806802e014005201b,5,0x7200a902eb4a5e15eb⟩,
⟨2355,0x1babd37892c1f80f906c032414009904302000fe07103081780b8050,35,0x2cd45ad092b0a8824cc2a3070510202b243e6162e0e841ba8b120ebe1d92588831194a329ac5374af5852618384c1caee806027e05764aea8d291e24421068a0bab⟩,
⟨5678,0x12583e41e40e806c0324140099044021803c01c,15,0x16cc87b857a1d1640008070e7920b434a0a808d232b8634a47891084⟩,
⟨2355,0xdd5e9bc4960fc07c83601920a004c82000fe07103081700a001c,30,0x3e607050e841ba8764962e0a8c2d682958b350bb02e7c5b5093317565358af58526260e577403013f02bb25754ae18d292c403c488420d14⟩,
⟨5679,0x1a6f12583e41d40d806b0324140099044021809801c,33,0xead15604af443713ae11b849248528d361d1649742ee900e2c5c3a0473c95d620b44c1caee93f02bb25550ad30d282a02348ca7e8d241e24421055915d5⟩,
⟨5680,0x6f5f4df9770e003041700a805002000fe07d03b01c40dc05e02e814008001c,16,0xaf442f4ae3899b0dd420603a107db16222ee4645897c178025a4a5e14dd⟩,
⟨5680,0x1bd7d37e5dc4961c007c83dc1d40c105c02a014008003f81f40e205e02e814009801c,18,0x6810a98156848c09248c5515e2321862e8b01191258c067015d62bba5764aea8a01⟩,
⟨2355,0x6eaf4de24b07e03e41b00c9050026410007f03881840a001c,45,0x7cc0e840f3c3750c952c1e4e28866935026c84974b180ebe1d9258bc5b50b7215862d70499929f1a3257ac65a8c1c20b44c1caee806027e05764aea89bb1a4c5698ade8d282a7a348cae18d292c403c488420d14⟩,
⟨5672,0xdd5e9bf3a397707e03a81800a804001d00e206602e014003801b,16,0x2c501d086220568184258402a30bab29785358af58ccb2bba5764aea8d14⟩,
⟨2355,0x3757a6f12583f01f20d8064828013208003881840a001c,52,0xe3c17dc1f106ea135e1958b07938a21ee43349a80b7216b858a06318ebe1d924eb473c93642778403866e925d27f24ac468c09331a285184af5806d0a4c307082d13072bba01809f815d92baa26ec69315a61a50540469195c31a5258807891084⟩,
⟨5666,0xd37892c2c00f906c0324140099044021810007f03081700a001c,11,0x1760311962e2c44307098395dd00c04fc0aec95d5⟩,
⟨5672,0x69bf3a39bb12584a01800a804802180e2008,7,0x98c3a1071e2c281ba84d78c95⟩,
⟨5666,0x37afa6fce8892c1f20d8064830014009904302000fe07103081700a001c,17,0x6230bb0589029596281d7c3b241559622288e528c2930c1c2b8634a47891084⟩,
⟨5678,0x1a6f12585f81f20f706c03241800a004c822010c08003f81c40c201c,32,0x18aa317492489691a6c173464305d80bba26bc64a903b2c5c3a2474095d620b44c1caee806027e05764aea95011a4653f469215c31a523c488420ce0⟩,
⟨2355,0x1babd37892c1f20d8064828013208003881840a001c,48,0x3ec0ca41f00f2b217c40001cd857a2b8a251029595c72c503af876482ab2c5c2efcb110d1824ba4fec9fb92b01266570ca8695a61a52348c69416201376504ca2394dd2bd601b42930f122108416898395dd00c04fc0aec95d5⟩,
⟨2355,0xdd5e9bc4960f906c032414009903881840a001c,28,0x2502429485093541be63a04801100a2b5c54186f195a22b4c58843ef0d871a2858746010d1d12664c1c03015dd27e05764aea9084⟩,
⟨280,0x6eaf4de24b07e03e00e206102f01700a0006,54,0xa0582bb032a0d341ad833e15e22a604370a3b11923084484098218880460485078a175a2b082a005490a9a15485bd8623161c521ca5194c9196a332c9f815e32bc8421060e02c50a8c1498a6b15eb19b034506378c861756300403015d619e65774aec95d5⟩,
⟨280,0xdd5e9bc4960fc07c01c40c205c0280070030005,43,0xf643ee82ba18bc509061085270170252c1b7853b12142dd44e5061e120c2dec2a8011818de32182a30bab00c0528ca5e14c929ac57ac65a8ccb2bac307016285261802005066c0d1419e65774aec95d5⟩,
⟨1930,0x1bd7d3783a810007d03c81d80e2058,16,0x12a4322c6440c21121430fc62d090416ea5324a6b0ccb2bba5764aea8cd8⟩,
⟨2434,0x6eaf6fdb23ce883f01ec0ea07403601920a004c821c10007903901c40d406602c014006c01b,34,0x70895060ef2555037586ad1d58390c2a40a240f40329040c095202d02c44729891512141f2c6220c5518de23d83998c21190c52f0a6b15eb0022361c66c0d14⟩,
⟨2434,0xdd5edfb6479d112583f01ec0ea074036019a0c9050026410e08003c81c80e206602c0140098036,28,0x2aa836407578e4f0d5a4cbc40c074620b22a603ee960b1306322c64487ad0f0e24e04c114bc2bd6149878910841b0e272865a886e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨280,0x1babd37892c1f80d8064828013208703881840a001c,69,0x918247a21344221531035c54046f90e110ef21ab43d00548162245a097209510f96311062a95cf122a24286108c860dd61ce0483160b233231dc4c10d1816da2dc4670078a13942ac845a8b7b15862d705ce811819b03450030051029785324a6b15eb196a332caeb13f000da14988420c0119e624ccaee95d92baa361c00a0011⟩,
⟨2434,0x37afa6f0e403a81d00d8064822010e07f03c81c40de06a,15,0x2ac80c112bb18423ac47560c5d0f74332caee95d92baa004464315d6⟩,
⟨2491,0x12587001fa0c105f02e01600a0,3,0x266c9428a01⟩,
⟨2434,0x1bd7d37e7444960fd07503a01b00c905c028013208704001fc0f407903881a80bc05602a0140074021,25,0x7510c5a26ec4be07750f3e20604b50b110fba2608aa095522a0a5410b0494bc29ba361c6378c862bac5774aec95d5⟩,
⟨5664,0x1bd7dbf6c8f3a20ea06002000fe07a03c81c40dc06802f0140074021,9,0x7510c5a1dd43cf896a16221f74a5e14dd⟩,
⟨2434,0x6f5f4df9d112583f41d00d8064828013208703f81e40e206a03081780b8050,32,0x3042a606108af118ba2c04b10123020ac41644c105450aa42d9c5a70b7b0c462c38a518ccb0a4c421060e0c01002231bc64300602bac5774aec95d5⟩,
⟨2434,0x37afa6fce8892c1fa0e806c032414009904381fc0f207103501840b8050,23,0x3084631017016ea10c406c0b5916f62cd45cf8b6a130431bc64300602992332caeb15dd2bb257546008011⟩,
⟨5666,0xdeb838010007f03d01e40dc06903081780b8050,5,0xb8a17802c38a5194dd⟩,
⟨2434,0xdd5e9bc4960fd07403601920a004c821c0fe07903881840b8050,35,0x2a600c00b5915e22cd45bd8afc173e58889180e050d5a20603a30b6c0fba582c6458c890f5a1e1c49c09821a320180a5e15eb2bac5774aec95d500da30706008011⟩,
⟨5666,0x12587001fe0fd06082e01600a0,4,0x13384ac89428a01⟩,
⟨5678,0xce8830015007102000e806202c,3,0x1bcc35a0751⟩,
⟨5678,0x67441800a803880e806202c,4,0xd5a1e78385162e⟩,
⟨5680,0x36a1ac9ce8892c1fe0fd06c03241700a004c821c0e205602a00e806202c,11,0x58b8b110e442a8254a0a8295042c1257746c38818⟩,
⟨5680,0x1b50d64e7444960ff07e83601920a004c821c0e205602a00e806202c,4,0x2c5c415082c9630⟩,
⟨5681,0x36fdb50d64e74449617007f83f41d40d8064828013208704001e40e206e02b01500a003a,6,0xb18077516221f7463795dd⟩,
⟨5682,0x1ac912583fc1fa0d806082c0140099044021c0ac054,5,0x15032a7e5824b111059⟩,
⟨5683,0x6d435939d112583fc1fa0e806d03601920a004c821c0e206f02b0150074031,21,0x15052a5238346c8105420a41bac35d15cf123025f4b1906f10ee81e80b18081827e03c488420d87⟩,
⟨5684,0x1ac912583fc1fa0ec07503a01b40d806483181820a004c821c0ac054,24,0x1be6404859d92cd252a4a688830eac24fe4a0caa095522b5c5418a8295042a045824afe92b2250a41649f80d87⟩,
⟨5685,0xdebed4353b9d112588a41d40e806c032411008704001e80f207203881bc0d405c0280128074030,32,0x246033fc6b70af10d5a45103d58aff032430ec6108077009e1e040c102fa15644aec5120eb11d585548a941480002800443dd07ce297831bcaee95d9⟩,
⟨5686,0xce884a01800a803c81bc0d004001d00c0058005,4,0x2661a6435a0751⟩,
⟨5687,0xdebe9bf3a224b0ce06681fa0a8050027813206a03401840b805b028010407003001700b0042005,21,0x2fa15643e9402c804f210a0e701318ba60c721ab43a99447290057545d3854d0a8a421029303bc⟩,
⟨5688,0xdebe9bc4cc24b07501e80f207103781a805e005,10,0x54c018215e230843d487ab19965774aec95d5⟩,
⟨5687,0x37afa6fce8892c33819a07e83001500a004f02640f206f03501a00c205c02d814007003001700b0042005,6,0xb1b9636288e15148420526⟩,
⟨5683,0x6f5f4df9d112583fc1fa0e806c032414009904381e40e206a03081780b8050,50,0x57f8af118422a603c207812c6e58e082a09151be248c0b048e811c225440a8515042c6a58d064f87ce2c661ee8b1885450a9a15485d38b67169c2dec3118b0e294652f066585262108307060080111b0e31bc64300602bac5774aec95d5⟩,
⟨5683,0xdebe9bf3a224b07f83f41d00d8064828013208703f01e40e206a03081700a001c,69,0x52a1abe1d3caaa09561d5e4bac7278342069a25083d205a515080dc0293949928f050e8a1314aa295c52bc3b2877516221f7451d8c5e184206140b8016d166a15305b5853b121824544898b75117c18784790b7b0aa058cc6378c8627a201802881487294652f0a648cb519965758aee95d92baa14988420c1c180200446c38d16⟩,
⟨5684,0x6a744cc24b0e403a01b00c9044021c0f404e,5,0xeaf1c9e33fc5778af1⟩,
⟨5685,0x16007002000f206102e015c0a004f,3,0x2c3857c0b67⟩,
⟨5689,0xd37e74737424b07f83f41d00d806482a414009904381e40e206102c8158074031,20,0x275a3758721039c2a500f80a8216322c122ea05a70b7b00c057749f815d92baa361c40c1054⟩,
⟨2434,0x3757a6f12583a01b00c9050026410e07103081700a001c,50,0x99792eb153058780c0018516b22cd42a716392c6a58d091815541c0a364082a06ad10301d183ee960b192a322c64487ad0f0e24e0b198d1813040180a5194bc2bd65758036852618383c488420c0119e624ccaee95d92baa00446c38118⟩,
⟨5683,0x16007002000fe07903081700ae050,3,0x2c385b50b67⟩,
⟨5689,0x6f5f4de24b07501fc0f407903881bc0d4005,14,0x54c018210dc30844640af118ba2c0466595dd2bb2575464315d6⟩,
⟨5664,0xdebe9bf3a224b03f81e40e2068030816c0a0005,31,0x515815c05a00c6c23383ba879f2c4025a85e00b110fba58e42a28540173e1548311006029465374aeb15dd2bb2575484202c50a4c582c60094bc⟩,
⟨5664,0xdebe9bf3a224b03f81e40e206803081700a0005,27,0x2bc454c0bc710dc2bf00c0091316ea22f85870b3511e42decb10163327a20180a5194c9196a5774aec95d51838582c60094bc⟩,
⟨5680,0x1b50d64e7444960ff07e83601920a8050026410e07102b0150074031,10,0xae786eb123025f437887742c6458c040c0d87⟩,
⟨5682,0xdebe9bf3a224b07f83f41d40d806082e01500a004c822010e07903881bc0d406802d81580a8030,35,0xe700560ba80d5a1d6c094078b2c703e5848a123023c648f44c80924220c4414b1912b2250a2804a238cb5002215482a290840a4c54b8a8215412a0a5824aec95d5⟩,
⟨5683,0x37afa6fce8892c43a19c07e83181800a8050026411008703c81bc0d406803081700b605001800b8058021,20,0x1b4606b8355839c1be204cc5d416370d5a1d4c00a150707782430b1b0545210814980089447⟩,
⟨5656,0x37afa6f12583fc1d40da06c03241700a004c821c0f407903881bc0d402f,16,0x2c304bac559018224602bbc61096380f521eac66595dd27e05764aea8011⟩,
⟨5656,0xdebe9bf3a224b07f83f41b00c905c02a014009904381e40e206803081700b2050,44,0x25d63aa857792bd15fe30ec6108ab20f081e04b1996182c645548a8715042a045404b048ccb2bba361c5d38622294615483dd16310f9c58c02a28b7b210814985b38b4e190c582c03015d62bb2575460094bc⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨3143,0x3757a6f06c028013208703881840b8059028012005801c,78,0xaff0c470af82cec2d90da02c0636949758ab2067e06083ca01aa18421a983558195073804cca5a946b28162ea01de06ad05780aec3a99636288e521c66582c500281888a5185500a9a15003dd163020b258e091810562c3046649f81631169c2d9c2a29084190c3460b10011800da57582a90b7b0a4c582c63b8982180252f00088cf312662944aee95d92baa034caf58060⟩,
⟨3143,0x1babd37836014009904381c40c205c02c814009001c,44,0x15fe2bc46108a980f081e04623923020ac58603e716302c6215142a90b67169c2dec6658526210804608cc93f0190c582c60094bc00c0575868c162018ee26080088cf312662944aee95d92baa034c03695eb⟩,
⟨2434,0xdd5e9bc1b00a004c821c0e206102e014009001c,46,0x8110df31ca04d546af8b5b1734159459a852a0dd424545b58ce0179214ec39c161f16ea2c3830f054e188e582c8cc8c7713044f4403014a329785324af593f00a4c421060e0c0119e624cc06995dd2bb257546c38a51⟩,
⟨3143,0x6b273a224b07503a01c80d806a032414009904381e4072028,18,0x492094312281ba893a0e9226a8401c6fb0df31bc23a047088d7d1af84fc06c38915⟩,
⟨5656,0x19ba12586641fc0f607903b01d40cd06082f01700b0057028013c099043810006c010,19,0xe708538f451ea23cd04228df21dec434c84d099b2a8254dca9895062a0a54047891084⟩,
⟨5680,0x6b273a224b0cc03b01b00cd06482f01700b0054028013208701b00b0050010,12,0x1e8a36507e906b60738401c4358e891bc238446c386ea⟩,
⟨5680,0x1ac9ce8892c1fc0f607603a81b00cd06483181780b8054029814009904381c408003601880bc058028,15,0x3e044cd8d432a825860a82963007b21ebc9f810841b0e1ba835a0818⟩,
⟨5680,0x6b273a224b0bf03d81b00cd06483181780b8054029814009904382000fe071036818409804001b00c4058028,14,0x57e0af112d42a602a405440d5a58c040800600a4c21b868c8c9f⟩,
⟨5680,0x1bd7d37e7444960fd06c032414009904381fc0f207103501840ba050,50,0xb1c8ca20fba58c094286b422d04664623878402d0394c6268abe030a28705ad8c5518422cd46310b712978537466593f01838004445f0cb50e70244c48a890c11e44f446700b7518de321803015d62bba5764aea94c916f6153c2930c01⟩,
⟨5681,0x1ac9ce8892c1fa0ea07403901b80d8066832414009904381e4072028,10,0x7fa0ee32578400862395fd27e03c488420915⟩,
⟨5682,0xd64892c1fe0fd06e03601ac0c105c02c0140099,13,0x10a526a84a00801100e2b5c3b88a9f162225644a147891084⟩,
⟨5683,0x19d106002a0080028,9,0x11ea0f3424603b7077a13661ad0ae786eb⟩,
⟨5686,0x6f5f4df9d1133092c2f40ea05401f80f807903881bc0d405a01d00b0050005,3,0x58e048e86ad⟩,
⟨5681,0x1bd7d37e7444cc24b07f83f41d40d8064828013208704001f80f207703881a80ba05702800e405001c,46,0x7fa12bc26ca40089a90d5f12862508b1b07840f9c1f7440c16322c661ba88cc96312994524c2b98ab2030431346108b6d16e42d30a5e0ccb27e042100088d871a2c2efc2a7852618de3218aeb15dd2bb2575448a890c⟩,
⟨5687,0x4960ff07e83d01d80dc06082e01600a0,6,0xad7153e24fe58889591285⟩,
⟨3818,0xf407603a01ca0c405c02c015208a,2,0x89b0eea⟩,
⟨3143,0x36fdac9ce8892c2e00ff07e83a81d00dc06c035019a0c9050026410e08003c81dc0e40710350140072028,22,0x77506b42c6e1dd440c0b110fba317861092bd2656313462395fd27e03c488420c6f190c577448a890c⟩,
⟨5682,0x1ac912583fc1fa0dc06c03041700b00500264110087,6,0xa818e812a7e37ccb111632⟩,
⟨3143,0x3757a6f12583601920a004c821c0e206a03081740a001c,77,0x1012203c2c0c6d00df3265e4d4854c0d5f0f28250c2a409420f4858d8a6594b3297c53008b40784107831546108c5e0f741f383ee88182c6458cc3751199188e2af80c28b5b166a58c468c163019c0243048a8b7511e41ce04370c6f117c32189e8806029785324af58cb5199657589f8006d2108307060080111b0e345808c0bbf16f6153c2930cf312665774aec95d5⟩,
⟨5680,0xdebe7444960b604001fc0d606102c014009e01c,17,0x9240aca20fc29d088d1780259c30f8afc294653742930c1c127032246458c95⟩,
⟨5633,0x6f5f4df9ba12588c01b00c905802a414009904381e40e206102f01740a004101d00b8038010,26,0xca940a2c0250901ce0e0d0a4e159431c85410b6e187c03014a327e05764aea9084183830046c3801400222dec2a78526⟩,
⟨280,0x6eaf4de0d8050026410e071030814009001c,61,0xdca1af806145ad839c1c1a2cd42ae855c15f01748b0083e0130658c868c16302c6848c0aaa0e051b20415035688180e8c31dc3ee960b192a322c64487ad0f0e24e06238b7b0a9e2efc4c101181b0e004403014bc2bd657589f8006d0a4c30707891084180233cc49980d314a25774aec95d5⟩,
⟨2434,0x1ac9ce8e5244961980b003601920a8050026410007903b81840b405802800e405001c,21,0xb6416d640a030f8fe112285890800092417343af82bd094424ee4e2874495c70dd43070ae18915⟩,
⟨3143,0xd37e6ec49622c11406a033017007503a01b00c105c02a414009904402000f207703881a80a0036,27,0x1d783c20e85184249d04a10c5e1df41f383ee9172103045807498e9219964fc0789108418de3218aeb15dd2bb257548038e79⟩,
⟨2434,0xdebe9bf3a394912588b04501a80cc03601920a004c81e40e206a03081680a001c,28,0x2332311c4d78e891d922608486091516ea22f8479073816f64f44a5194bc299232d49f80c012b8631bc64300602bac5774aec95d5⟩,
⟨3530,0xd64e5dc3300d805c028013208802b015003c01c,5,0x57a0b664000afa8e79⟩,
⟨1780,0x1a6fcdd84a01d40b603c81c40de06a02080e8058029,9,0xc210de81eac3af075319965774aec95d5⟩,
⟨1780,0xdebe9bf37797712586601b00a004c81e40e206a03081580a805001d00a403c01c,28,0xdec30843bc87840de826bc82b10591b940aac3ee82630e401c1438f9447297853246658c0118de321803015d62bba5764aea95c9⟩,
⟨1780,0x6f5f4df9d1ca4892c4582280d406601b00c905002640f207103501840a001c,16,0x1b943b2482a06ea0de82ea02a2854016d22d4c4c115d92baa149884215c3⟩,
⟨280,0x3757a6f06c0280132071030814009001c,35,0x39e4764905420001ab42bd07462b8e582c64a87ad0f0e24e037a15c32a4a54046948d271a4c348c08c0c0119e624cca5e15eb2bba5764aea806d14a23c4884200d3⟩,
⟨1780,0x12583e41d00d8067832414009904381c40c2051,10,0x6fd109b214a2c7caaa12302c2425588420b2b⟩,
⟨2355,0x6b2737594912586601b00c905c0280132010,6,0x1cd8ebe2b8a3a24ae395c3⟩,
⟨2434,0xdd5e9bf37627e12584041f20ea0388130062029,17,0x87f1a28346043712b025622a604d7854812541c283828ccb2bba5764aea8526⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨5633,0x1a6f12583e41d40d80680324140099044021809801c,14,0x9b58e872c5e416898395dd27e05764aea8d282a02348c7891084⟩,
⟨2434,0xdd5e9bc4960f906c032414009903881840a201c,45,0x71510dc098c3a10c95163e49ac95812b1217643344c116282c1e1ba875f0ec90556580449995012b5858746948d231a501bd0983905a00c0511caf595dd27e057640368f1221082cac55d03fa15e22bbc57a95d5⟩,
⟨5633,0x37afa6fce8892c1b00c905c02a014009904381e40e206a03081680a2028,74,0x7a88aa6177e327c8428efc1f1210c40b40da810b6541ca989012169430ec0d70e9d2a065408a8092bc259e28906f90e111d542c7448a15602aa824906af8b9a0a90426c852963315302c7c4860913087e338043708f216ea22f85bd93d1299232d49f805261e2442105958b1c15e22ac855d0d871c9e2bbc57a8014002231bc64300602bac5774aec95d5⟩,
⟨5679,0xd64e6e84fc24b07503601a00cf06482e0140099043816c098010,19,0x6b86f90da524603a74a80839c153058245d4055216d22d4c9f805261b0e393c00a0011⟩,
⟨5633,0x1bd7d37e7444960d806482e01500a004c821c0f207103081680a2028,5,0x6ad0f5a1e1c49c1601⟩,
⟨5633,0xdebe9bf3a224b06c03241700a8050026410e07903881840a2028,12,0x2c0258bc37500602bb22cac55d03fa15e22bbc57a95d5⟩,
⟨5680,0xdebe9bc4fc24b06c034019e0c905c028013208704001e40e206a0308130052010,21,0xc210df01bdc918086e0e0a2a60b1785450aa41ce003014472992332caee95d92baa14988420746⟩,
⟨5679,0x37afa6f12583601920b8050026410e07903881840a2029,25,0xb59120c2cd4b1788060fc232546458c89191058c038f874600c052f0a6495d916562ae81fd0b1c15e22bbc57a95d5⟩,
⟨5633,0x37afa6fce8892c1b00c905c028013208703c81c40c2051,21,0xd5f2136429458f9554246058484ab11992c0258bc03015dd27e057648420b2b15de2bd4aea8d87⟩,
⟨5679,0x34de27e12582e413208003c81c40c204c,17,0x8f218de2dec643055219162a609181056122a4f4403015d62bba5764aea8526⟩,
⟨5680,0xd37e6ef2ee24b0cc04a01b00b80500264100079038818405201c,20,0x4c60aac3828dca0a8a15005b48b530e761c7c293108418de321864a80602bac5774aec95d5⟩,
⟨211,0x1babd378360140099038818409001c,42,0x9d712bd25aa3ab47578ec923321ba8b1809332b865404aaa0d291a4634a0b00962f19e626085590aef15e22c701fd0aba15ea2cac08c0f122108034c03014472bd65758aee93f02bb257540368a51⟩,
⟨280,0x1babd3789f849621d0e0064031810107f03e41600a8050026411008704001d80e206e03601a80c2050027813405001d,45,0x132d1ed22dc86d38df1166a429c9c50b5a073825386a78efe1a28266c9580532076025f0b19862312d258b05868afc00c0528ca6b14dd2bd65764aea806d0b3a149860e05991e24421082d06ea2a2655e068c0592⟩,
⟨2434,0x1c80a603a01b00cf064822010e06c02e014009a00c,5,0xa2406023ab07578e4f⟩,
⟨280,0x1babd37892c3320f906c02c01500a004c821c10007103701b00d40610280134090028,33,0x11815de4cbc4c100760b245200af580d30022361ca8094eb2a0453e4aa915042a8233809fc925d2c424c1caee93f020b41f78ad2950514a25764aea8060⟩,
⟨280,0x6eaf4de24b0cc83e41b00a8050026410e08003881a80d20610280120062028,53,0x19528180f58a3c86ad15081e741a20a2512d228f057e0eac15de4aec975961e15640460406880e1030521ca6e95eb00da16142cc8536210814980698d8700280044aa9150419c034609fc925d2c424c1caee93f020b41f78ad2950514a25764aea8060⟩,
⟨5680,0x6eaf4df9d108083e41c00a804001fc0ec07103501840b80500278134060028,10,0x9580d142c662b24b1607db15f82c04a5e15eb⟩,
⟨1716,0x6eaf4df9d10e404041f20e006c032415008804382000fe07603881a80c205002680c005001d,22,0x8885870d684ac068a078115922608577963000ec1648a1694802bd64c1caee806027e05764aea8011⟩,
⟨280,0x3757a6f12586641f20d8054028013208704001c40d40690308140090028,68,0x272a345048f0aa00f10533879d86ad28f044981ae0a841520327c9d70344144a25a45e007db1ca628f057e0b011d582bbc95d8fd225d6587855906b4023034609fc8ce024ba1f78ad295522ab853aca8295042a04521ca5e14dd2bd65758036859d1838166429b10840a4c034c82d0d872c424c1caee8a5127e05764aea8060⟩,
⟨5680,0x7c83c81d40d8066832418c0b0050024411c088,3,0x3ac87360fd2⟩,
⟨5681,0x674415007101d00c4050011,3,0x1ab41eb03d9⟩,
⟨5686,0xce8e5d84cc24b07d03e41e40ea06c032418c0a8050023811008703880e8062028,9,0xeb21fa6354c997931b2c600e70b188818⟩,
⟨5673,0x69bc1f40f907a03c01d40e006e03601a80cd06483181780ba05c02c814c0a4050027012208e045022010e04d,19,0x58a493f0acf1b4256b876f8e612aa45540aa78eb22c3c3f48b1813072bba4fc0aec95d5⟩,
⟨5673,0x1bd7d37e7472ec26612583e81f20f407803701b00d4067032418c0bc05d02e01640a8053029014008e044021c0c205002680c005001d,25,0x58a0d5a0b881a7007e07600e70b14931b15de4cbc0301413285a57542ce8c1c1e2414d8842052601ac164803b0011⟩,
⟨5688,0x27e133092c1f40e806f036019e0ca064831811c088,7,0x5584571954f25d63abc98d8b0d⟩,
⟨5690,0x1f20f207503a01b00cf066032414009c04c825c122087,12,0x1eaa39847348dbc1d645544aaa0fd31bbc361c6d30df8⟩,
⟨5673,0x37afa6fce8e5d84cc24b07c83c01b00d406482f01640a8052028013209704382000c205002680c005001d,36,0x6d6188c03f03b0073858e856d0af12c7058a42c914132946167460e105a0022361cb1093072bba4fc00300da61bec37e093a10a1213e429485113541be65764aea9084⟩,
⟨5670,0x37afa6fce8892c3300f906c03241500a004c821c100071030814005001d,46,0x9fc925d1b425694aa915532a9e58489978ab02c4c2ad0b1496362144429484f93541bf037d86d30df3200e402880412301d123a046f08e181c2232d42ce85362108149882d0d872c424c1caee93f02bb2575403006ea⟩,
⟨5669,0xdd5e9bf3a210107c838015008003f81d80e206a03401840b80500278134050005,9,0x1633256058b068a0b0115f8589403015eb⟩,
⟨2434,0xdd5e9bf3a224b0e404041f20d806482a011008704001fc0ec07103501a00c205002680c405001d,23,0x4ac068a162e15921dd44c10aef2c4a01d82c914802bd6307029b10840a4c4c1caee806027e05764aea8011⟩,
⟨2434,0x6eaf4df9d1125877839019e0c804041fc0f906c03241500a0044021c10007603881a80d006102800c405001d,37,0x97c1ed225a49968df81b5839405808afc214e4e287560aef07384aec9758d512c3c2ac84c1163110305374af5859d183814d88420526260e577403013f02bb257543750d18⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨280,0xdd5e9bc4960f906c02a014009904382000e206a0308140090028,40,0x1d5e2ac857787ba0d681f283e909821a304fe4670125d0fbc5694aa914f92af0544c08c15052a085404b1314bc2bd601b40698c1c20b4361cb1093072bba29449f815d92baa321803015d6⟩,
⟨801,0x3757a6f12583e41b00c9054028013208704081c40c2028,35,0x47308520f961dbe0c848f19105134c2670ad715422a604028ad115a12b4c3450b198de30fbc30084ea0d1d196a01b4789108420b4588498395dd27e05764aea8060⟩,
⟨280,0x3757a6f12583e41b00a8050026410e0710308140090028,11,0x1ab43d6878702300c840368a510a6c421029300d3⟩,
⟨801,0x3757a6fce8892c39010107c836019208804381fc0e206102800c405201d,46,0x57e034715de4bacb0f0a8415642b245888c5d184206544a5859a0b1e51e0a058d1405764ac0b058751079e1c3c37886f30e1452f0a6b15eb199616142cc82c50a6c421029313072bba01809f815d92baa00500088d1d⟩,
⟨1716,0xdd5e9bc3900fe07503a01b00c9044021c1000710350140060029,20,0x15642b1c7578c2115de31743dd07ca0f9c1f483a10c86297857ac66595d62bba5764aea8d18⟩,
⟨801,0x3757a6f12586641f20d8050026410e0710308140090029,28,0xfb6322464406b4064234609fc8d1d24ba1f78ad295522a0a5410a5e15eb00da034c82d0d872c424c1caee8a5127e05764aea8060⟩,
⟨1716,0x6b2449619807c83a81b00c9050027013208703880e8062029,24,0x265e4c6cb1d163007383a241e787051030416898395dd27e048c07088da61bf042949aa0df31d02361c70c1084⟩,
⟨2434,0x1a6f133092c2e00fa075033810007103501a00a0030,11,0x30843e40aff15682bbc9978ccb2bba5764aea87d2⟩,
⟨5669,0xdd5e9bc4cc24b07d03e41e80ea06f03701b00ca06483181780a604702201000710350140060029,27,0x56b893f1153278c1f2c62a8c2115fe1f2857896381304327c65207ce0fa41d0864314bc2bd6332caeb13072bba4fc0aec95d5⟩,
⟨5669,0x6eaf4de26612583e81f20f407503781b80d8065032418c0bc05302381100800388140060029,6,0x3ed8c8919105894a5e15eb⟩,
⟨801,0x1babd37892c1f20d8050026410e0710308140090029,40,0x2b5c4a04ad10d140fbc300868e96250d684288852909f21424d506fc0df61b4c37cc80512301d02378470c0e110642167429b10840a4c034c82d0d872c424c1caee8a5127e05764aea8060⟩,
⟨1716,0x1ac90d403e41d40c905802a4132087,8,0x275a38d4721105220b44c1caee93f0⟩,
⟨5669,0x3757a6f12588843ec1a80cf06681fc0f707a03a019c0c905c02a414009c044021c10007103501840a0030,42,0x7b4908521364db49b5931b245a48c06fb036d257a35b87490344224c44d851c8c63187630844be0c3e193e1eec3ed8afc16021f28577932f290e52f0af58ccb2bba5764aea90841a30321803015d6⟩,
⟨5669,0x3757a6f12586641f20d8050026410e07103501840a0048,68,0x2c0442148e6936d26d63e6491691601b5235b8749113618c64ac061d8c211a282b1c564830100ec16485120ab21d583abc6ef0e4f2c4a3218a4015eb196a332caeb059d01a642100088d872a04544ca83959b2a0254b8aa90d1d27f24974b1093072bba4fc082d07de2b4a541440c06b42a50541008c032114a25764aea8060⟩,
⟨1716,0x1babd37892c3320f906c028013208703881840a0048,20,0xfb63224644162510301ad068e87de2b4a54a0a82950400c052f0af595d92baa294408c0321⟩,
⟨280,0xdd5e9bc4960f906c028013208703881840a0048,40,0x2c4e4fe495d925d1d583ac46d095a42aa65510acd95282a525498a928e921bf037d86d31007201440207408de11c301ad008c03212c42361c2ce80d320b44c1c52895dd00c04fc0aec95d5⟩,
⟨801,0x1ac9ce8e52449619808803601920b80540280132071030814005001d,18,0xe506ad00000c2c03701fc040a58c41d802ab12663a2437502c50a6c421029315c3⟩,
⟨1716,0x1ac9ca4892c3300d806482e014009903880e8062029,3,0x24cc1e78705⟩,
⟨5669,0x6eaf4de24b07c83a81b00c905002641100860388140060029,39,0x31549248c5d1a6c34603e910f720764fe43a10c861d16497464a900e1d1239e474094bc2bd6575882d13072bba4fc0ad30d282a02348ca7e8d242b8634a478910841a3a5874aec95d5⟩,
⟨5670,0x3757a6fce8892c2020f907501c40d405001d00c0052008,22,0x3a892b00f081f2c61086990d4c090c38f067804c61f383e90742288e52f0af58ccb2bba5764aea8d1d⟩,
⟨5669,0x6eaf4df9d112583e41d40d806482801320860388140074029,19,0x1f6c6448c882c4c0aacb1286b4297857ac82d0d292a02348c78910841a3a5874aec95d5⟩,
⟨280,0x6eaf4de24b07c836014009903881840a0048,39,0x34e481a116a22c03a4c749125d200e403873c8e811d920c84b1295202a4a5404ad30d291a48348c6940118260e416803014132bd657749f815d92baa01b45288f120a6c421029300d3⟩,
⟨5669,0x6eaf4df9d112586641b00c905c02a014008703c81c40d406102800c405001d,61,0x99b1dfc43a43d790a70d5a0e703c18dd018bc345061d8c212c4405c068c04312c4016500c28b352c662dac486091316ea23c86378c8627a20180a5e14c919965758aee95d92baa1674789160416f616646008c1c294657ac06b00112a0253e4aa915042a82541437508182c6214d88420526⟩,
⟨5671,0x19d105401ac074028,3,0x1ab43d68787⟩,
⟨5669,0xdd5e9bf3a224b0cc83601920a8050021c0f2071030814005001d,36,0x18bc1f74610962502e024542a60594166a2dac4898b7511e431bc643162727a20180a5e14c919965758aee95d92baa14d8842160416f616646008c1c0a4c528caf58011⟩,
⟨5673,0xd3785c00f207103081680a0029,4,0xe70582c3a30c01⟩,
⟨5669,0xdd5e9bc4960d8054028013208703881840a0048,30,0x8e686b6124821ac3bc886a1c2222f8b1296270dd6018065a806d14a214d8842052618022decb148cf302305774aec95d50b32034ca5e15eb⟩,
⟨5676,0xd6486a01d40c905802a4132087,8,0x275a38d47211052233257749f81054⟩,
⟨5686,0x1bd7d3788a41d40e006c032415209904382000f207102f81680b0050,26,0xc28b3525762dac7588eac16ea1ee86378c8619121f7440c162c2aa454a0a5e14c92bac00446c391992bba4fc0aec95d5⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨5669,0x6eaf4de24b06c028013208703881840a0048,50,0xb1a8b350b242bc40c28ab025964af47588eac2aa642946be952926a83a4880110071bf037d86f992301bc23a0470895042c6c41508cc96251b0e004403013f014a24210b020b7b0b32034c6008cf302305774aec95d518381498a5195eb⟩,
⟨801,0x35939d1ca4892c33011006c03241500a004c81e40e206102c014005001d,17,0x86a1248415845f12770642589c37586ea00c032d4aee85362108149860095c3⟩,
⟨280,0x3757a6f125836014009903881840a0048,49,0x9af188e27005ba87dd18de206045f0c861d2632548038e891cf23b2482a11990642570ca9295011a52349c6930d232c4a58a45bd8c0119e604609e88060282652f0a6495eb196a5758aee93f02bb257540368a510b32034c7891084⟩,
⟨801,0x1bd7d37e7444960d8064828013208703c81c40c2051,6,0xb00962f15742c705788af5⟩,
⟨801,0xdebe9bf3a224b06c032414009904381c40c2051,11,0x1bd09838cf306420180aee93f02bb22bbc57a95d5⟩,
⟨1780,0x35921c807503a01b00d00678334192088,7,0x4eb496a92bd1d5e3ab4aee93f0⟩,
⟨1716,0x3757a6f12583e41b00c905d02a014009903881840a203a,44,0x163e34544370d141a301c5495812b104c658a03a106b40dd4511cad6161d192a24cc82d0d2907f4540469182ab1d7c1bd098395dd27e05550694032100da57ac789108415642ae85778af516565764aea8060⟩,
⟨1716,0x3757a6f12583e41b00a004c81c40c2048,33,0xec90d681558854039b1d7c1bd098380602bba4fc0aec859d0a6c14980698b2b07f42bbc57a8ab21574575469495541a500c8408c0a5100da57ac7891084⟩,
⟨280,0x1babd37892c1b00a004c81c40c2048,36,0xde83b248cc86ea0e7624ccb178cf30d685404aaa0d291a4634a01908ab215de2bc458e03fa15742bd459581181e24166484200602bd657749f815d92baa01b452880d3⟩,
⟨801,0x1babd3786641f20d8054028013208703881840a0048,45,0x92c0d5a2bf03fb879e0ee81c2868a0d1815de33803ef92b025624bac92e87de2c3c5694aa915052a08537403689d420b24a886c38ab202220044a1695eb0b0e26d008c00d32c424c1caee8a5127e05764aea8060⟩,
⟨1716,0x6b2449419807c83a81b00cd0648280132087,11,0x586c97612a8274037cc9180e811c2241649510d87⟩,
⟨801,0x6eaf4de0f906c028013208703881840a0048,22,0x90d87de2c585694a9403212a0a541035a00602bb229445590111002250b4af585871368046006995d5⟩,
⟨2014,0x6f5f4df9d10700304150079038818408203701880a003a014,16,0x16f6104045f082f12701ab43fb879e0ee8018065a95dd2bb257544ea0587⟩,
⟨2355,0x1bd7d37e7444941c807403601920a8044021c0f2071030814005001d,26,0x64307ba19121f743ef086e1d584e8095d92ec2c3c0180a5e15d62bba576495109d401ac2ac80888011285a161c4da15d5⟩,
⟨3143,0x1bd7d37e7444940e005401e40e206101880a003a014,5,0x86e0fbc4e804da12a2⟩,
⟨5633,0xd3782000f206a03401840b4038,7,0x23c85bd93d100c05774aec95d5⟩,
⟨2355,0x1babd37e74449419906c03241500a0044021c0f2071030814005001d,36,0x2c0c1e7895486230d5a34502a8053500ea584420482e30b2e2da45a996012c1631dc4998060285a528ca5e15eb254427502c7058701ac004448609b42aa45410abf9503⟩,
⟨5638,0x37afa6f03c81c40c205002080a403a005,13,0x4f049e0b8c093070a2c521d18a1694472978161c06b090c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<89 then (if page<44 then (if page<22 then (if page<11 then (if page<5 then (if page<2 then (if page<1 then 0x7e00f801e803c007600e801c8038006e00d801a8034006600c80188030005e00b8016802c005600a80148028004e00980128024004600880108020003e007800e801c0036006800c8018002e005800a8014002600480088010001e0038006800c001600280048008000e00180028004000600080008000 else 0x102020003f807e00fa01f003d807a00f201e003b807600ea01d0039807200e201c0037806e00d801ac035006900d0019c033006500c8018c031006100be017802e805c00b6016802c805800ae015802a805400a601480288050009e0138026804c009601280248048008e01180228044008601080208040) else (if page<3 then 0x182030005f80be017a02f005d80ba017202e005b80b6016a02d005980b2016202c005780ae015a02b005580aa015202a005380a6014a029005180a20142028004f809e013a027004d809a0132026004b8096012a0250049809201220240047808e011a0230045808a011202200438086010a02100418082 else (if page<4 then 0x202040007f80fe01fa03f007d80fa01f203e007b80f601ea03d007980f201e203c007780ee01da03b007580ea01d203a007380e601ca039007180e201c2038006f80de01ba037006d80da01b2036006b80d601aa035006900d101a0033c06700cd0198032c06500c90190031c06300c5018805ec06180c2 else 0x282050009f813e027a04f009d813a027204e009b8136026a04d00998132026204c0097812e025a04b0095812a025204a00938126024a049009181220242048008f811e023a047008d811a0232045c08b01150228044cb03011202220440087962b021c0434085810a021204200838106020a04100818102))) else (if page<8 then (if page<6 then 0x2c1405fc0bf017d02f805e80bc817802ee05d8b02817502e805cc0b9017102e005bc0b7016d02d805ac0b5016902d0059c0b3016502c8058c0b1016102c0057c0af15f402ba05700ad815a02b205600ab815602aa05500a9815202a205400a7814e029a05300a5814a029205200a38146028a05100a18142 else (if page<7 then 0x37a06f00dd81ba037206e00db81b6036a06d00d981b2036206c00d781ae035a06b00d581aa035206a00d381a6034a06900d181a2034206800cf819e033a06700cd819a033206600cb8196032a06500c98192032206400c7818e031a06300c5818a031258e40c40187030c06140c21620030606080c08180 else 0x3f807ec0fd01f903f007dc0fb01f503e807cc0f901f103e007bc0f701ed03d807ac0f501e903d0079c0f301e503c8078c0f101e103c0077c0ef01dd03b8076c0ed01d903b0075c0eb01d503a8074c0e901d103a0073c0e701cd0398072c0e501c9162007200e381c6038a07100e181c2038207000df81be)) else (if page<9 then 0x47808ec11d0239047008dc11b0235046808cc1190231046008bc117022d045808ac11502290450089c11302250448088c11102210440087c10f021d0438086c10d02190430085c10b02150428084c10902110420083c107020d0418082c10502090410081c10302050408080c1010201040007fc0ff01fd else (if page<10 then 0x2c5009e813c827804ee09d813a827404e609c8138827004de09b8136826c04d609a8134826804ce099813282642c4c098c131026104c0097c12f025d04b8096c12d025904b0095c12b025504a8094c129025104a0093c127024d0498092c12502490490091c12302450488090c1210241048008fc11f023d else 0x5740ae415c02b7056c0ad415a02b305640ac415802af055c0ab415602ab05540aa415402a7054c0a9415202a305440a84150029f053c0a7414e029b05340a6414c0297052c0a5414a029305240a44148028f051c0a34146028b05140a241440287050c0a14142028305040a04140027f04fc09f413e027b)))) else (if page<16 then (if page<13 then (if page<12 then 0x5f40be417c02f705ec0bd417a02f305e40bc417802ef05dc0bb417602eb05d40ba417402e705cc0b9417202e305c40b8417002df05bc0b7416e02db05b40b6416c02d705ac0b5416a02d305a40b4416802cf059c0b3416602cb05940b2416402c7058c0b1416202c305840b0416002bf057c0af415e02bb else 0x6740ce419c0337066c0cd419a033306640cc4198032f065c0cb4196032b06540ca41940327064c0c94192032306440c8018f831e063a0c7018d831a06320c6018b8316062a0c50189831206220c40187830e061a0c30185830a06120c2018383062bde0c14182030306040c0418002ff05fc0bf417e02fb) else (if page<14 then 0x6f40de41bc037706ec0dd41ba037306e40dc41b8036f06dc0db41b6036b06d40da41b4036706cc0d941b2036306c40d841b0035f06bc0d741ae035b06b40d641ac035706ac0d541aa035306a40d441a8034f069c0d341a6034b06940d241a40347068c0d141a2034306840d041a0033f067c0cf419e033b else (if page<15 then 0x7700edc1db03b507680ecc1d903b107600ebc1d703ad07580eac1d503a907500e9c1d303a507480e8c1d103a107400e7c1cf039d07380e6c1cd039907300e5c1cb039507260e481c88390071e0e38b0c038d07180e2c1c5038907100e1c1c3038507080e0c1c1038107000dfc1bf160f2c1c0df41be037b else 0x7ee0fd81fa83f407e60fc81f883f007de0fb81f683ec07d60fa81f483e807ce0f981f283e407c60f881f083e007be0f781ee83dc07b60f681ec83d807ae0f581ea83d407a60f481e883d0079e0f381e683cc07960f281e483c8078e0f18b1883c507880f0c1e103c107800efc1df03bd07780eec1dd03b9))) else (if page<19 then (if page<17 then 0x86810cc2190431086010bc217042d085810ac21504290850109c21304250848108c21104210840107c20f041d0838106c20d04190830105c20b04150828104c2090c470fbc1044208040f081c1034206040b081410242040407080c101420204030804100420003ff07fc194c1fe83fc07f60fe81fc83f8 else (if page<18 then 0x8e811cc239047108e011bc237046d08d811ac235046908d0119c233046508c8118c231046108c0117c22f045d08b8116c22d045908b0115c22b045508a8114c229045108a0113c227044d0898112c22504490890111c22304450888110c2210441088010fc21f043d087810ec21d0439087010dc21b0435 else 0x96812cc25904b1096012bc25704ad095812ac25504a90950129c25304a50948128c25104a10940127c24f049d0938126c24d04990930125c24b04950928124c24904910920123c247048d0918122c24504890910121c24304850908120c2410481090011fc23f047d08f811ec23d047908f011dc23b0475)) else (if page<20 then 0x9e813cc27904f109e013bc27704ed09d813ac27504e909d0139c27304e509c8138c27104e109c0137c26f04dd09b8136c26d04d909b0135c26b04d509a8134c26904d109a0133c26704cd0998132c26504c90990131c26304c50988130c26104c1098012fc25f04bd097812ec25d04b9097012dc25b04b5 else (if page<21 then 0xa6814cc29905310a6014bc297052d0a5814ac29505290a50149c29305250a48148c29105210a40147c28f051d0a38146c28d05190a30145c28b05150a28144c28905110a20143c287050d0a18142c28505090a10141c28305050a08140c28105010a0013fc27f04fd09f813ec27d04f909f013dc27b04f5 else 0xae057c02b7856e0ada15b02b5856a0ad215a02b385660aca15902b185620ac215802af855e0aba15706e5055b0ab415642ac05570aac15542aa05530aa415442a8054f0a9c15342a6054b0a9415242a405470a8c15142a205430a8415043f005400a7e14f829e853c0a7614e829c85382c0814dc29b0535))))) else (if page<33 then (if page<27 then (if page<24 then (if page<23 then 0xb5616a82d485a80b4e16982d285a40b4616882d085a00b3e16782ce859c0b3657e02cd05990b30165c2cb05950b28164c2c905910b20163c2c7058d0b18162c2c505890b1024cc2c38c0b0b0c16142c205830b0416042c0057f0afc15f42be057b0af415e42bc05772bec15d82ba85740ae615c80698571 else 0xbd617a82f485e80bce17982f285e40bc617842f005df0bbc17742ee05db0bb417642ec05d70bac17542ea16230ba617482e885d00b9e17382e685cc0b9617282e485c80b8e17182e285c40b8617082e085c00b7e16f82de85bc0b7616e82dc85b80b6e16d82da85b40b6616c82d885b00b5e16b82d685ac) else (if page<25 then 0xc4e189831286240c46188831086200c3e187830e861c0c36186830c86180c2e185830a83940c26184830886100c1e1838306860c0c16182830486080c0e18183e30c1e0fbe181030186022c1a18043000a460bfe17f82fe85fc0bf617e82fc85f80bee17d82fa85f40be617c82f885f00bde17b82f685ec else (if page<26 then 0xcce199833286640cc6198833086600cbe197832e865c0cb6196832c86580cae195832a86542c48194832886500c9e1938326864c0c96192832486480c8e191832286440c86190832086400c7e18f831e863c0c7618e831c86380c6e18d831a86340c6618c831886300c5e18b8316862c0c5618a83148628 else 0xd4e1a9835286a40d461a8835086a00d3e1a7834e869c0d361a6834c86980d2e1a5834a86940d261a4834886900d1e1a38346868c0d161a2834486880d0e1a1834286840d061a0834086800cfe19f833e867c0cf619e833c86780cee19d833a86740ce619c833886700cde19b8336866c0cd619a83348668))) else (if page<30 then (if page<28 then 0xdcc1b9437206e30dc41b8437006df0dbc1b7436e06db0db41b6436c06d70dac1b5436a06d30da41b4436806cf0d9c1b3436606cb0d941b2436406c70d8c1b14b1986c40d861b0836096270d801afc35f06bd0d781aec35d06b90d701adc35b06b50d661ac835886b00d5e1ab835686ac0d561aa835486a8 else (if page<29 then 0xe4a1c9039187222c321c84b1687200e3e1c7838e871c0e361c6838c87180e2e1c5838a87140e261c4838887100e1e1c38386870c0e161c2838487080e0e1c1838287040e061c0838087000dfe1bf837e86fc0df61be837c86f80dee1bd837a86f30de41bc437806ef0ddc1bb437606eb0dd41ba437406e7 else 0xec61d883b087600ebe1d783ae962e0eb81d6c3ad07590eb01d5c3ab07550ea81d4c3a907510ea01d3c3a7074d0e981d2c3a507490e901d1c3a307450e881d0c3a107410e801cfc39f073d0e781cec39d07390e701cdc39b07350e681ccc39916290e621cc0397872e0e5a1cb0395872a0e521ca03938726)) else (if page<31 then 0xf481e8c3d107a10f401e7c3cf079d0f381e6c3cd07990f301e5c3cb07950f281e4c3c907910f201e3c3c7078d0f181e2c3c487880f0e1e183c287840f061e083c087800efe1df83be877c0ef61de83bc87780eee1dd83ba87740ee61dc83b887700ede1db83b6876c0ed61da83b487680ece1d983b28764 else (if page<32 then 0xfc21f743ee07db2bee1f683ec87d80fae1f583ea87d40fa61f483e887cf0f9c1f344c107cc2c182ef8b0007cb0f941f243e407c70f8a1f103e187c21b7057e860007c12be61ef03e007bf0f7c1ef43dd87b90f701edc3db07b50f681ecc3d907b10f601ebc3d707ad0f581eac3d507a90f501e9c3d307a5 else 0x1042208040f881e103a207040d881a1032206040b8816102a2050409881210222040407880e101a202c40508091010201c40308051008200c401080110001ffc3ff07fd2c281ff03fd87fa0ff21fe03fb87f60fea1fd03f987f20fe21fc03f787ee0fda1fb03f587ea0fd21fa03f387e60fca1f8c3f10b0f)))) else (if page<38 then (if page<35 then (if page<34 then 0x10c2218042f885e10ba217042d885a10b2216042b885610aa2150429885210a22140427884e109a2130425884a109221204238846108a211042188421082210041f883e107a20f041d883a107220e041b8836106a20d04198832106220c0417882e105a20b0415882a105220a04138826104a20904118822 else 0x1140227c44f089d1138226c44d08991130225c44b08951128224c406089211222240447888e111a2230445888a111222204438886110a221044188821102220043f887e10fa21f043d887a10f221e043b887610ea21d0439887210e221c0437886e10da21b0435886a10d221a0433886610ca21904318862) else (if page<36 then 0x11c2238046f88de11ba237046d88da11b2236046b88d611aa235046988d211a2234046788ce119a233046588ca1192232046388c6118a231046188c21182230045f88be117a22f045d88ba117222e045b88b6116a22d045988b2116222c045788ae115a22b045588aa115222a045388a6114a228c45108a1 else (if page<37 then 0x123e247848e891c1236246848c8918122e245848a8914122624484888910121e2438486890c121624284848908120e2418b0089051208240c4810901120023fc47f08fd11f823ec47d08f911f023dc47b08f511e823cc47908f111e023bcb0f88ee11da23b047588ea11d223a047388e611ca239047188e2 else 0x12c425844b0095f12bc25744ae095b12b425644ac095712aa25504a9895212a225404a7894e129a25304a5894a129225204a309451288250c4a10941128024fc49f093d127824ec49d0939127024dc49b0935126824c84988930125e24b8496892c125624a84948928124e24984928924124624884908920))) else (if page<41 then (if page<39 then 0x134626884d089a0133e26784ce899c133626684cc8998132e26584ca8994132626484c88990131e26384c6898c131626284c48988130e26184c28984130626044c0097f12fc25f44be097b12f425e44bc097712ec25d44ba097312e425c44b8096f12dc25b44b6096b12d425a44b4096712cc25944b20963 else (if page<40 then 0x13b627684ec89d713ac27544ea0a7113a62748b0809d113a0273c4e709cd1398272c76b89ca1392272086b89c7138c27144e209c3138427044e009bf137c26f44de09ba196e58444dc87e4137026dc30a0605128e26d84da89b4136626c84d889b0135e26b84d689ac135626a84d489a8134e26984d289a4 else 0x1438286c50d0a191430285c50b0a151428284c5090a111420283c5070a0d1418282c5050a091410281c5030a051408280c5010a01140027fc4ff09fd13f827ec4fd09f913f027dc4fb09f513e827cc4f909f113e027b84f689ec13d627a84f489e813ce27984f289e413c627884f089e013be27784ee89dc)) else (if page<42 then 0x14b6296852c8a5814ae295852a8a5414a629485288a50149e29385268a4c149629285248a48148e04605228a44148629085208321148028fc51f0a3d147828ec51d0a39147028dc51b0a35146828cc5190a31146028bc5170a2d145828ac5150a291450289c5130a251448288c5110a211440287c50f0a1d else (if page<43 then 0x15342a64b040a98152e58bc54b0a9515282a4c5490a9115202a3c5470a8d15182a2c5450a8915102a1c5430a8515082a0c5410a81150029fc53f0a7d14f829ec53d0a7914f029dc53b0a7514e829cc5390a7014de29b85368a6c14d629a85348a6814ce29985328a6414c629885308a6014be297852e8a5c else 0x15b22b6056b8ad615aa2b505698ad215a22b405678ace159a2b305658aca15922b205638ac6158a2b105618ac215822b0055f8abe157a2af055d8aba15722ae055b8ab6156a2ad05598ab215622ac05578aae155a2ab05558aaa15522aa05538aa613b02a945520aa315442a845500a9f153c2a7454e0a9b)))))) else (if page<66 then (if page<55 then (if page<49 then (if page<46 then (if page<45 then 0x162e2c5858a8b1416262c48588960b17fe2c385868b0c16162c285848b08160e2c185828b0416062c085808b0015fe2bf857e8afc15f62be857c8af815ee2bd857a8af415e62bc85788af015de2bb85768aec15d62ba85748ae815ce2b985728ae415c62b885708ae02bda2b7c56f0add2c682b7056d8ada else 0x16a62d485a88b50169e2d385a68b4c16962d285a48b48168e2d185a28b4416862d085a08b40167e2cf859e8b3c16762ce8b0a95f52c122ce459c0b37166c2cd459a0b3316642cc45980b2f165c2cb45960b2b16542ca45940b27164c2c945920b2316442c8459015ec163e2c7858e8b1c16362c6858c8b18) else (if page<47 then 0x17222e405c78b8e171a2e305c58b8a17122e205c38b86170a2e105c18b8217022e005bf8b7e16fa2df05bd8b7a16f22de03c50b7716ec2dd45ba0b7316e42dc45b80b6f16dc2db45b60b6b16d42da45b40b6716cc2d945b20b6316c42d845b00b5f16bc2d745ae15fc16b62d685ac8b5816ae2d585aa8b54 else (if page<48 then 0x17a02f3c5e70bcd17982f2c5e50bc917902f1c5e30bc517882f0c5e10bc117802efc5de8bbc17762ee85dc8bb8176e2ed85da8bb417662ec85d88bb0175e2eb85d68bac17562ea85d48ba8174e2e985d28ba4021817885d18ba217422e805cf8b9e173a2e705cd8b9a17322e605cb8b96172a2e505c98b92 else 0x182630486080c0f181c30346060c0a181230206038c06180a01b46020c03180430045ff0bfd17f82fec5fd0bf917f02fdc5fb0bf517e82fcc5f90bf117e02fbc5f70bed17d82fac5f50be917d02f9c5f30be517c82f8c5f10be117c02f7c5ef0bdd17b82f6c5ed0bd917b02f5c5eb0bd517a82f4c5e90bd1))) else (if page<52 then (if page<50 then 0x18a8314c6290c5118a0313c6270c4d1898312c6250c49189031186228c44188631086208c40187e30f861e8c3c187630e861c8c38186e30d861a8c34186630c86188c30185e30b86168c2c185630a86148c28184e30986128c24184630886108c20183e018060e8c1c1836306860c8c18182e305860a8c14 else (if page<51 then 0x1928324c6490c911920323c6470c8d1918322c6450c891910321c6430c851908320c6410c81190031fc63f0c7d18f831ec63d0c7918f031dc63b0c7518e831cc6390c7118e031bc6370c6d18d831ac6350c6918d0319c6330c6518c8318c6310c6118c0317c62f0c5d18b8316c62d0c5918b0315c62b0c55 else 0x19a8334c6690cd119a0333c6670ccd1998332c6650cc91990331c6630cc51988330c6610cc1198032fc65f0cbd197832ec65d0cb9197032d865a8cb4196632c86588cb0195e32b86568cac195632a86548ca8194e32986528ca41946328865087ba1940327c64f0c9d1938326c64d0c991930325c64b0c95)) else (if page<53 then 0x1a28344c6890d111a20343c6870d0d1a18342c6850d091a10341c6830d051a08340c6810d011a0033fc67f0cfd19f833ec67d0cf919f033dc67b0cf519e833cc6790cf119e033bc6770ced19d833ac6750ce919d0339c6730ce519c8338c6710ce119c0337c66f0cdd19b8336c66d0cd919b0335c66b0cd5 else (if page<54 then 0x1aa635486a88d501a9e35386a68d4c1a9635286a48d481a8e35186a28d442c04350c6a10d411a8034fc69f0d3d1a7834ec69d0d391a7034dc6990d361a6a34d06998d311a6034bc6970d2d1a5834ac6950d291a50349c6930d251a48348c6910d211a40347c68f0d1d1a38346c68d0d191a30345c68b0d15 else 0x1b2236406c78d8e1b1a36306c58d8a1b1236206c38d861b0a36106c18d821b0236006bf8d7e1afa35f06bd8d7a1af235e06bb961e1aec35d46ba0d731ae435c46b80d6f1adc35b46b60d6b1ad435a46b40d671acc3594b190d641ac635886b08d601abe35786ae8d5c1ab635686ac8d581aae35586aa8d54)))) else (if page<60 then (if page<57 then (if page<56 then 0x1ba237406e78dce1b9a37306e58dc91b90371c6e30dc51b88370c6e10dc11b8036fc6df0dbd1b7836ec6dd0db91b6e36d86da8db41b6636c86d88db01b5e36b86d68dac1b5636a86d48da81b4e36986d28da41b4636886d08da02c06367c6cf0d9d1b38366caff0d9a1b3236606cb8d961b2a36506c98d92 else 0x1c20383c7070e0d1c18382c7050e091c10381c7030e051c08380c7010e011c0037fc6ff0dfd1bf837ec6fd0df91bf037dc6fb0df51be837cc6f90df11be037bc6f70ded1bd837ac6f50de91e2e37a06f38de61bca37906f18de21bc237806ef8dde1bba37706ed8dda1bb237606eb8dd61baa37506e98dd2) else (if page<58 then 0x1c90391c7230e451c88390c7210e411c8038fc71f0e3d1c7838ec71d0e391c7038dc71b0e351c6838cc7190e311c6038bc7170e2d1c5838ac7150e291c50389c7130e252c2438907118e221c423880b160e1f1c3c387470e0e1b1c34386470c16211c2e1ad070b15fd2c0e3854b0e0e141c2638487088956 else (if page<59 then 0x1d0a3a107418e821d023a0073f8e7e1cfa39f073d8e7a1cf239e073b8e761cea39d07398e721ce239c07378e6e1cda39b0b1815ff1cd639a87348e681cce39987328e641cc639887308e601cbe397872e8e5c13de396c72d0e591cb0395c72b0e551ca8394c7290e511ca0393c7270e4d1c98392c7250e49 else 0x1d863b087608ec01d7e3af875e8ebc1d763ae875c8eb81d6e3ad837a0eb51d683acc7590eb11d603abc7570ead1d583aac7550ea91d503a9c7530ea51d483a8c7510ea11d403a7c74f0e9d1d383a6c74d0e991d303a5c74b0e951d283a4c7490e9118223a407478e8e1d1a3a307458e8a1d123a207438e86))) else (if page<63 then (if page<61 then 0x1e063c087808f001dfe3bf877e8efc1df63be877c8ef81dee3bd877a8ef41de63bc87788ef01dd43bbc7770eed1dd83bac7748ee81dce3b987728ee41dc63b887708ee01dbe57c476f0edd1db83b6c76d0ed91db03b5876a8ed41da63b487688ed01d9e3b387668ecc1d963b287648ec81d8e3b187628ec4 else (if page<62 then 0x1e843d047a00f3f1e7c3cf479e0f3b1e743ce479c15fb1e6e3cd879a8f341e663cc87988f301e5e3cb87968f2c1e563ca87948f281e4e3c987928f241e463c887908f201e3e3c7878e8f1c1e363c6878c8f181e2c3c5478a0f131e243c4478815f91e1e3c387868f0c1e163c287848f081e0e3c187828f04 else 0x1f023e007bf8f7e1efa3df07bd8f7a1ef23de07bb8f761eea3dd07b98f721ee23dc07b78f6e1eda3db07b58f6a2c343da47b40f671ecc3d947b20f631ec43d847b00f5f1ebc3d747ae0f5b1eb43d647ac0f571eac3d547aa0f531ea43d447a80f4f1e9c3d347a60f4b1e943d247a40f471e8c3d147a20f43)) else (if page<64 then 0x1f803efc7df0fbd1f783eec7dd0fb91f703edc7db0fb51f683ecc7d90fb11f603ebc7d70fad1f583eac7d50fa91f503e9c7d30fa51f483e8c7d10fa11f403e7c7cf0f9d1f383e6c7cd0f991f303e5c7cb0f951f283e4c7c90f911f203e3c7c70f8d1f183e2c7c50f891f103e1c7c30f851f0858a87c18f82 else (if page<65 then 0x1ffe3ff87fe8ffc1ff63fe87fc8ff81fee3fd87fa96171fe83fcc7f90ff11fe03fbc7f70fed1fd83fac7f50fe91fd03f9c7f30fe51fc83f8c7f10fe11fc03f7c7ef0fdd1fb83f6c7ed0fd91fb03f5c7eb0fd51fa83f4c7e90fd11fa03f3c7e70fcd1f983f2c7e50fc91f903f1c7e30fc51f883f0c7e10fc1 else 0x207c40f481e103b207440e481c1037206c40d481a1033206457b88189030205e40b8816902c205640a88149028204e40988129024204640888109020203e407880e901c2036406880c9018202e405880a9014202640488089010201e4038806900c201640288049008200e40188029004200640088009000))))) else (if page<77 then (if page<71 then (if page<68 then (if page<67 then 0x20fa41f083d907a20f241e083b907620ea41d0839907220e241c0837906e20da41b0835906a20d241a0833906620ca4190831906220c2418082f905e20ba417082d905a20b2416082b905620aa4150829905220a24140827904e209a4130b0b104b209441248241047208c4114822104320844104820103f else 0x217a42f085d90ba217242e085b90b6216a42d085990b2216242c085790ae215a42b085590aa215242a085390a6214a429085190a22142428084f909e213a427084d909a2132426084b9096212a4250849909221224240847908e211a4230845908a211242208439086210a421084190822102420083f907e) else (if page<69 then 0x21fc43f487e10fb21f443e487c10f721ec43d487a10f321e443c487810ef21dc43b487610eb21d443a487410e721cc439487210e321c4438487010df21bc437486e10db21b4436486c10d621aa435086990d221a2434086790ce219a433086590ca2192432086390c6218a431086190c22182430085f90be else (if page<70 then 0x227244e089b9136226a44d08999132226244c0897912e225a44b0895912a225244a08939126224a449089191222242448088f911e223a447088d911a2232446088b9116222a4450889911222224440887910e221a4430885910a22124420af91613220e4418882910422065888b1b89bb2204440488010ff else 0x22f245e08bb917622ea45d08b9917222e245c08b7916e22da45b08b5916a22d245a08b3916622ca45908b1916222c245808af915e22ba45708ad915a22b245608ab915622aa45508a9915222a245408a7914e229a45308a5914a229245208a39146228a45108a191422282450089f913e227a44f089d913a))) else (if page<74 then (if page<72 then 0x237246e08db91b6236a46d08d991b2236246c08d791ae235a46b08d591aa235246a08d391a6234a46908d191a2234246808cf919e233a46708cd919a233246608cb9196232a46508c99192232246408c7918e231a46308c5918a231246208c39186230a46108c19182230246008bf917e22fa45f08bd917a else (if page<73 then 0x23f247e08fb91f623ea47d08f991f223e247c08f791ee23da47b08f591ea23d247a08f391e623ca47908f191e223c247808ef91de23ba47708ed91da23b247608eb91d623aa47508e991d223a247408e791ce239a47308e591ca239247208e391c6238a47108e191c2238247008df91be237a46f08dd91ba else 0x247248e091b9236246a48d09199232246248c0917922e245a48b0915922a245248a09139226244a489091192222442488090f921e243a487090d921a2432486090b9216242a4850909921224224840907920e241a4830905920a241248209039206240a48109019202240248008ff91fe23fa47f08fd91fa)) else (if page<75 then 0x24f049dc93b127524e849cc939127124e049bc937126d24d849ac935126924d0499c933126524c8498c931126124c0497c92f125d24b8496c92d125924b0495c92b125524a8494c929125124a0493c92708a4249a4930925924a249249209239246248a491092192422482490091f923e247a48f091d923a else (if page<76 then 0x25704adc95b12b525684acc95912b125604abc95712ad25584aac95512a925504a9c95312a525484a8c95112a125404a7c94f129d25384a6c94d129925304a5c94b129525284a4c949129125204a3c947128d25184a2c945128925104a1c943128525084a0c9411281250049fc93f127d24f849ec93d1279 else 0x25f04bdc97b12f525e84bcc97912f125e04bbc97712ed25d84bac97512e925d04b9c97312e525c84b8c97112e125c04b7c96f12dd25b84b6c96d12d925b04b5c96b12d525a84b4c96912d125a04b3c96712cd25984b2c96512c925904b1c96312c525884b0c96112c125804afc95f12bd25784aec95d12b9)))) else (if page<83 then (if page<80 then (if page<78 then 0x26704cdc99b133526684ccc999133126604cbc997132d26584cac995132926504c9c993132526484c8c991132126404c7c98f131d26384c6c98d131926304c5c98b131526284c4c989131126204c3c987130d26184c2c985130926104c1c983130526084c0c981130126004bfc97f12fd25f84bec97d12f9 else (if page<79 then 0x26f04ddc9bb137526e84dcc9b9137126e04dbc9b7136d26d84dac9b5136926d04d9c9b3136526c84d8c9b1136126c04d7c9af135d26b84d6c9ad135926b04d5c9ab135526a84d4c9a9135126a04d3c9a7134d26984d2c9a5134926904d1c9a3134526884d0c9a1134126804cfc99f133d26784cec99d1339 else 0x27704edc9db13b527684ecc9d913b127604ebc9d713ad27584eac9d513a927504e9c9d313a527484e8c9d113a127404e7c9cf139d27384e6c9cd139927304e5c9cb139527284e4c9c9139127204e3c9c7138d27184e2c9c5138927104e1c9c3138527084e0c9c1138127004dfc9bf137d26f84dec9bd1379)) else (if page<81 then 0x27ee4fd89fa93f427e64fc89f893f027de4fb89f693ec27d64fa89f493e827ce4f989f293e427c64f889f093e027be4f789ee93dc27b64f689ec93d827ae4f583e813d527a84f4c9e913d127a04f3c9e713cd27984f2c9e513c927904f1c9e313c527884f0c9e113c127804efc9df13bd27784eec9dd13b9 else (if page<82 then 0x286e50d8a1a9434286650c8a189430285e50b8a16942c285650a8a149428284e5098a12942428465088a109420283e5078a0e941c28365068a0c9418282e5058a0a941428265048a089410281e5038a06940c28165028a049408280e5018a02940428065008a00940027fe4ff89fe93fc27f64fe89fc93f8 else 0x28ee51d8a3a947428e651c8a38947028de51b8a36946c28d651a8a34946828ce5198a32946428c65188a30946028be5178a2e945c28b65168a2c945828ae5158a2a945428a65148a289450289e5138a26944c28965128a249448288e5118a22944428865108a209440287e50f8a1e943c287650e8a1c9438))) else (if page<86 then (if page<84 then 0x296e52d8a5a94b4296652c8a5894b0295e52b8a5694ac295652a8a5494a8294e5298a5294a429465288a5094a0293e5278a4e949c29365268a4c9498292e5258a4a949429265248a489490291e5238a46948c29165228a449488290e5218a42948429065208a40948028fe51f8a3e947c28f651e8a3c9478 else (if page<85 then 0x29ee53d8a7a94f429e653c8a7894f029de53b8a7694ec29d653a8a7494e829ce5398a7294e429c65388a7094e029be5378a6e94dc29b65368a6c94d829ae5358a6a94d429a65348a6894d0299e5338a6694cc29965328a6494c8298e5318a6294c429865308a6094c0297e52f8a5e94bc297652e8a5c94b8 else 0x2a6e54d8a9a95342a6654c8a9895302a5e54b8a96952c2a5654a8a9495282a4e5498a9295242a465488a9095202a3e5478a8e951c2a365468a8c95182a2e5458a8a95142a265448a8895102a1e5438a86950c2a165428a8495082a0e5418a8295042a065408a80950029fe53f8a7e94fc29f653e8a7c94f8)) else (if page<87 then 0x2aee55d8aba95742ae655c8ab895702ade55b8ab6956c2ad655a8ab495682ace5598ab295642ac65588ab095602abe5578aae955c2ab65568aac95582aae5558aaa95542aa65548aa895502a9e5538aa6954c2a965528aa495482a8e5518aa295442a865508aa095402a7e54f8a9e953c2a7654e8a9c9538 else (if page<88 then 0x2b6e56d8ada95b42b6656c8ad895b02b5e56b8ad695ac2b5656a8ad495a82b4e5698ad295a42b465688ad095a02b3e5678ace959c2b365668acc95982b2e5658aca95942b265648ac895902b1e5638ac6958c2b165628ac495882b0e5618ac295842b065608ac095802afe55f8abe957c2af655e8abc9578 else 0x2bd657a8af495e82bce5798af295e42bc65788af095e02bbe5778aee95dc2bb65768aec95d82bae5758aea95d42ba65748ae895d02b9e5738ae695cc2b965728ae495c82b8e5718ae295c42b865708ae095c02b7e56f8ade95bc2b7656e8adc95b8))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 52, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<5684) : wantedMask i=outRhs i := by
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
theorem exactCore (f : Nat → Bool) (h : ∀ j<5612, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23052) j)) : ∀ i<5684, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  exact U25CarryPilot.exactCore
