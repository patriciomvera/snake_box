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
    let pair : Nat × Nat := if page<89 then (if page<44 then (if page<22 then (if page<11 then (if page<5 then (if page<2 then (if page<1 then (0x1af143c031e0502318a018040200404318a0180411f1805032eea1b02bb166a40201018090230dd59304f0908030d02160a02070802022a0a09030909032eab028b30027e4f0908100904019d0c40030d0315070201c02018030431e902fc6b3f050c070907090302b301c020190611060201e01807030e050203c4041c190c050230e002cb20510f072907033782082913040302e933b40c022c300f0a07020e0f0c0332dc01c0160a10010e070303c520020518031d0704042901030612050602eb3487290c1001020c08031b02a201d920010f040b080332dc01cf0220040a09070203cd08180808080408080214111c030c05045b33a10401a4040c030306090236ee04350321050336f22d0803041d06030403211403091807032f8d02b449082f290810080431c1490829063107091409032ed802a148496f09010211090302bd33d2205b39050401af260a0c1a05042d33cf01800e140d2507053793010603d5010603d1010603cd010603c9010603c5010603c0201008040303120b050b0305040309010205020034e8010131be018602010183010101e0100807040201f008040341050104b43284380c0228060103ad010503a9010503a038040321050102e9019e2e31e1180809372024190b0131cc201805057a041408011001d0010f0c010209040c0a0101c020100f040201c0201c030905011001d70a0e10080706080101c02010080705060137a4010232c20102018501020402040300,543) else (0x36ef01083801a80208349910102510080729080401c020100304019f2127090f050308042511070504030c09030425040c030309070133e5040801c80402380102202002021801023001031010020208010233d21c030c0d1c018f070333e5091728030185060333e50642030e7706033c01031c01030c0408030103db2fb103a310542018070230a402e1018021120e150808021b02bb1601b11910060404b5328a431d14040f070301b333990f1119074f3128090432dc507f071a050630fa01b60804360705040106080b03260a09081505040c080703120504039b0832080705100305070a0106010102a101a916320107100313090233847a1702080730070301b718082804032f33fb42025a193007057131e601832718100f050801061ad20202061ad102023c01022ed903b308670403202002021c0102300103101002020c0102380103180103080802020404020101872f34bb0264071110080501cf140d0305018732ff01e0030701a708020e020806042d33d901e003071b028301ce1210010707410902328604083404173907022eea1b02bb166a2f3128080236d7032404280503031c0c1025050230ff01f00708063b582008043485120807110f060304872f8603b24028070603048631d0090e29018406053383224f132910042103050a00,487)) else (if page<3 then (0x199070f0918050433ef0f07120f083007022f8502b301804020050332b102b121780e0802100f11270b0231b83720206901260702329837060220504907032f8501eb440c0190031c0908200a033192743b18191f060236da0c44030336da0c35030436e605300f1c050232c542021c570729070401c027020431c61b213807180818080302ea6018072612060334a83d7249040401af1138030402a301af1237040401c1300707040336f22d08030418060201f008070315050201c03008070513060202bd32f2420c022c0f070602e933b40c022c030c30080502e933b40c022c0f091807080a170c0301c30419100403600197080c04320f070333b62f091728034620080502e933b40c022c161a0f070a0a054601dd1801a61a16020807090f0b02318a7b085d0118060332dc01af180f0a110603318a0180600117050401c10619030520401f09080f1110010e0a0232d05c643e0d0502019f1c44030333af01fc0d375b20060401c01b0204019f300c24040337241b0a0e0c06031008070520070603019f1c4103040332d001db1012040401e101061c0e1b010205033a03d61a02010c060204b52ebc1c03a90188050302eb308503bf67040435aa08385030050401c01728030332c202e901bd0226050302a728019f083005230703180d04081d0b0603318a01e11806040301e535b1020533b10280240304338d03d8380319010408080271018007071206060201872d02a52d32a8045c350803378a042510030c0601071c0d0709031f0a080133a155081311033c07022f8502bb01af11201f0309050900,586) else (if page<4 then (0x2f8502b301b7092f05032d33fb01b73018050333ac095d190302021108032d33fb01b345040401c137020436a05f210707050332c401e70a08040401f1070106040371412317040401c126140410050232d5504f1f01390603019f3029030301b501cb318a3e126e19070402d001072d02a5318a01cf0821060301b55b01f72f8502eb018821070401c001200304018e320f1217050336de24190a12050302ff30f9310197380504018e322f030432f004b7020504a80f070907050201c02117030404b532ae380505120106080204872f8503ea0c38050336fb0417030436f60c14030402d2318a2501aa082406032d3488713e2e020208070c0a0330a1028b30027e4f210304140a012f9002f8041f14240f1a13090101b55b01f72f8502eb018146021209010601900a060107010612210a02318a01801f221622090702328a5d030117010207080201db100e01020304070201c00f111f0311060101b11ac6020201b31ac50202328804018303024001023001020801020410020133cd0411076e08100202420a0201852f34bd0265020c35010301230c0236da0107038c180206039b142904061e0602029033d5020a0204260c022c01021d1f030205061d1302019c0b08042a05075b33ae1b027c0f10230204010902180e020f0385070f121c04010509150b0204b531eb1f241c1c0401170c0a0230b503953302030520030f09012f30871b028301804e121001460a0201a708020707020f070301e0100b030401e001100a0438060201d709100f053306022f8102851c03110b25011b073808180d0333d43003040c1406032d01f92fd601b0301c0606780b300c050d00,610) else (0x1bd2001b60812080712080334e56b0708190f080a0e090201892d31ba1d03ca074907032f8502a318166a28073108035b30fc02cd027c071f020f090430a403e10207070a071908035623018703045b34b8020634a83d01a2030501c01f081104030187029032d57a3a050401872f34bb0264070824160707240c0130a402df3a0302040c343001110b022d33f901df120e050301af1138030430fc0190084f1105042f34ab0d01b3040530fc01900858040501c03008070321060101b11ab6020201b31ab502024001022d33a901f807213306022d33d901f0080724060220010232a96e0c09040208010204200201038c090309031c2507020c038408020b02151e13090236da28020636fa081904060e060202850804032d0807051f0901319179261811082107022d01f931866f1c042c251c090230c0743b141d07090f09014c1b0c02318a6f20022f201807024330df7a064021060331850185241802021c0401170a0230a102bb01802f04052f853f02fc26091819100802318a018040200f090602328a0e1808060c17110705041b0c01318a0180370a1621011a080133d16116380402318a0180410e0824060202e833f60810110f180c080236da250335040301bb140c21040332a55940241b091803080232e14e01fc024201810301170102180c0101fe0109050310040d0c2501160c01039538040612030315080104872eea1c02e9400188060231b8019f181804030189018734c8020606171108033001cf12120c30060201e0130c032d0502160a08781f050332d37128072105043384502047091728070201f92f8503ea0921050301e302a42f8502d80192200a1e080233ac303817141414050800,625)))) else (if page<8 then (if page<6 then (0x180610f0c034806012d2d2e2d3284141101f807030c1217780e0236da0c0c030336e30305071c050233a34c030c1018060231d802da062a240441070301b52d33d0040194050401e12d33f25a1c0906032d32bb14020268144c0102150707020f0f02028e33bc0408550f15010b0903018730a40283480102040f10021e1a0711012f0807120201b55b33e76001021c090b04440b01018733f20c0709090f0242090101e0100807040301d709100b040341070101e1338440432105021010020218010308040c04090503080802021c01030c01030404020234851011020240060136e308040321050203a4180403113f060131865b20081c1c20070231865b20083d1b060231865b200838061a070202a7318a0180082f07190702318a018008380403318a6f20022f05030d5308182017060232b20608380801020c080201f92f8502b301804f050302e833f608101805032f8502b30180400f083c070132ee152a1110030459080231d00807062a111007080a473b0c012ebb02a728018008100f3005370a0132d458062208381e35080131b87a060859050201f92f8503b3372a050201f92f8503b3370921060231b87a0640170a32070136da0c090324090603038c0c090329050436f210020510038c1c09031904062d090101f730cf018010313706023192740c2f180503030c0903150719070232c62f08060201a008112b090132f003e707181805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09030714040b0d050301e30d080720050232f003a641071424060301b7280818040230a502f16011012f060331b87a064017090f070201c11e020401ef08120807120e24050900,619) else (if page<7 then (0x36d1010703930107038b01070387010702ff402010080601070800021e0a07070709010e0a0a0233e10e020f11010707100b070b0202d219200704130603019b01ad02082908080806080a0302e30f0e100b050402eb010702e7010702e3010702df010702da010702d72010030502b31822120607030808040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f008060141050101b739020301bb350f030201c0300807040230030606040201c0300e030301c038020401f008060121050131f5150f111509016918090132ac2a56402a15090810090a0201c0201807040201c0201e030301c038020401e018060111050102d75028060105040612100a011001d0100e010504060a090101c020100f040201c0201e030301c030020401e0100e01090501042c040802051d04080101c02010080703060136d70e01070204142007051c0b023796020f0705040502050c0a0230b630024e304f0504081002120c030201de020e020d0504080210260201c60109060802010d0f0b1024020206120035bf0104123c01980301123a02050193050102cb0f0611110818220182090101e132f6040b0f23180712166c0b0102e830a402e16b0501080205650a01018701e132f6106c0c0b610801019f2f8502cf026227105c0801123c05385b050102ba33bd145324500601018633ab0e16024c030c0702180b0202e8019e2f8603cc06080907050c4b0b0133a31812025a18040849090136de080c030336da150318040236e31309030848050700,569) else (0x1c020020501c11f10030432ac3050018404090f0f0803080e0a0711050401c10629010e05030a764019120f05070401c02011040a05030801d808070a04020503050a0201c0201f030401c030020501e0100f030204060101e0100f06030501018e322117070503018e32201801060f0208090010100202180802021e01030e0103060240030120010230100202380103080802023e01030e0103060220030101c0380705090a1807015b33e76001271d03010e090102160d0102b201c30c111f05020180780705091006021001e10707090712070130010220200202100102380103180802023e01031e0103060210030101bd12020601c30c111e01090f070101c02018030401e10e0907050d060101e1170705030a0601380102180102300103101002020801023e01031e01030e0208030130e60180402010140507010401013e01021e0102300103101002020e010238010318010308080202060202012f33fb42027c3008072101070b00,366))) else (if page<9 then (0x2eb33b5373f0a050632db01913f030707070504180a01318a01800d3339050234880180570a180502348801804f200901170701328a183f0a07110603318a018060011701021508012ee91d02b2776226060234a6019d1a3a0e050334a6019d1a3a070710070232f004aa0d070907060235f6562a2a18050302b301c02018040431a702b301cf20090106110801338d03944f1e120e13070201b22c03010e050e070201c0201807040301d72404030e050101c11e1907140d06012f339177330214300f0a1f1f120e150e02318a01804020180503329302ad48086007090c08022ed802b2018038280504318a01804020190503318a0180570a180b060231b8414010462806031e625f19070519070310570a4f270a0e050b090334a9780a021c172107042d33af01bb250405339e4906018022050501c020020501c11f18030402bf01c329040807090704018a45181e0513060536d608490705050543380510030407070301b70a3803044601ed01a61129050502b301c0020602cf040806105a1006020e0220190d04517f050c100106070301d90719040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c060101e001180605050301d7190f03023306022d31d301b81f09100f3a08670a036001970809073206046001900f091f1a0f0f080201b7308503f50d290408070c0c090b0101e019040205050707010a290609060516070201c02010030401c00f18090f0306070130e60180402010050303d730dd2702065a1e0809340d140c023487320631070185060433f701c31d251008060201b828100f3a08670704019f28082104042d31fd018e11411e01092541100f0504080f00,628) else (if page<10 then (0x19e162ef002a36818180a15690a0161480c0305073507420f0f410c0101e0100807040301bd01d60107120906033e090132d20180610f080c06021b02834e019207090f070333fe0712030501e010020501e10f0807040301e010090605050201e0100f030401e018020501f0080703023c060132d32603486705023488018037071939060131b80180370c1d30060131c3113f78040201892d35a10f0415060533ef0f020734b96a0e010712060536d70f0a0f080719280801348701bf02080720060201e1170106051b060201af1435030302bc019e2f8602ca080f79071a160a0b0330a402a301be0230050402a301c0012f0807060202339f38018a2e0b060332ff01b808030421060101c0300807031e0601329702a80402019720060233ae29018803057131e601832718050301b1102f030435ad7e12070920060f080301af12300e04030e724f29070509070301c027020501c126020533df01dd0206348301b90206348f01ad020601a7080623040501af300206348f01b011070811060401c001060f03020430050501c1010633c6404510052f060531d0172945040e042e0805348701b52c030534a83501aa110405180703020c0806042e34fd061e5a180e051e07070b0301e70a080605050201c030020501c31c110f040401c038020501f0080703021c0601318a0180370c14210602318a7b083d2018060204e12fda01bc241c030904101f030e20100e0235ab021c29371807060b1401040e0d04192603020c07050418080a00,559) else (0x3a7010503a20105039f0105039b0105300c0222203006040385012120040c0222080136ef1008071108071f0801594016290702081001150a0133ef0f071208071917080201c0330507040235af7229091724040f08012e2ed802b2770940172d0a090101f008070302130602379903041701020c070236fb1b0a17030408070a0900018001011010020218010308084003012001035919fa02045b19f91e023e050120043c030134ef71370301048220020238082003011e1ab802031e1ab7020340010308021e030102021c030101cb2fa1018801b60832010701970902103002022020020204a2010320100202380103180810030140010308020e030136cc4d1f0203040d0701420103083802022020020204a201032018020230010310100202018d333f03033001031008080301400103200103211ab20204231ab11e0206050120100f077d0502400103200402020202040301201f020231e8470204300103610104100f01090400,364))))) else (if page<16 then (if page<13 then (if page<12 then (0x1807002065101801f030601e0100c03030638070134b00f15036410080102040517210d0130e3039d2b070a020a0702038c0c41030436eb010603ad010603a8010603a5010603a00106039d01060398300c030918060133af02a0071504403b0908030904140d01348401bb0b152405027c3b18111807083010151c03110d0101c0201c03030e0601048931e1045c41050331b47e02611b0c06025b651b1014050335ea01072d358d5b045c41060401c13b020401c11a21030401c020020501cf1c02181c050401eb021804140403070301e11b020532d07477110102060302fb5e020702ae01aa1c0218021a0201090a0201c0201f030401fc0303060402048731e304253741080408090135cb0c080a0e0513070233ad32370722154e040106080b0202ae01817e03043a03d4020802b101dd021a0201090305090101c020100f040301e00709070803020c080034e3010134e1010133b0010132bd0101049201010180010160010140010130010124010136b84423030122010110010101fc03040e040101e01e01090b050101fc030909040101c020100f060501040101020b020001cb30f7010b091102013c1f0437370d01032119040f24060103af010503aa300c02220a0600,458) else (0x3a6010603a30106039e01060397300e010918060131b201803d0a19071712080160673701111027070460673701111f18070435ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a1701060b070101c0201e010905022f864503c7041a010306080201c03e020501e01e01050408060101c00f14100c050230b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b060133b1040c04080601290f0a5a0b024001021001020420020102a432a3020208180201318a6120105e0913070110300202201010030132880c065d0c06060240010320010304020e03014008080301043c020220200202201c020230010310100202300103100c04030101c020100c030501400103019d33821529040320010310010301cd30b701b8192815730702020d0b00018060100c03033e07012d32cf0180610f18060233d1611b0c0402027e6010020d0603018060100c03050302b301dd031d020906022d32cf7b08382522070332d16b10086d120603018060100f04040180601c030502b301f00c030306380c0800,428)) else (if page<14 then (0x2eef02ea40090180050202a52dfe03a203043180202071040230a302f32f090c0e6e070201c0201f0306050220200185030331b11041030531b1210f051c156f070301c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010160200202700103101002027e01031e01030e024003010180010320010310043c0301018001032001031001030208020204043803012fda1b01db01856b0f091820210a014001021001020220020108180201103002022020020208180202201010030140010320010302040c0301200802020404080301202002022d31fd019f411e0109670803201e02021010020230010332ac01c03f0a07110603100103020e020f040030ff01f00f0504384c0614090233a16a060e060502018060100e01053c070130b71b01fd542c5d0310180902018060100e0109060202b770040a01030607020180600d120404018060100f04040180601e0305018070020601e0100e01050438070136e60a290f061b060136e9010603ab300e0109180e0700,391) else (if page<15 then (0x180403f0a071106020180403f1210050240010320020e030103db2f8502af5b045c44070201c00f3003061b06020180403f090b100602348f69671d07050240010320040c03012f8603a9043c1236060201d110061830050201e00718032d050232ac0180403f0502210702018d33170a1e05022f8504aa02034001032008020235e6030704030a0603020602020401030201914d030a12020408090101bd12111f09050236cc4d031c0207050701018d3320180705031108002eef038a200804022eab02d20e221905052eab02e003100f110807090701890b0131e601022f31b9018003012f851a02c739081f7a070131ad3f017904012ed2181b516a018f202011280a022f8501bb01af141d100603318a1c03110c03090418780a012eea1b01bb0196193128017709012eea0198340a01960c0d110303100a2927140f0201e0100f03023c060101e01f020501f00f030204380601500a26262a050104872f8603a909612706012eef01b2019b080406021d0c050408020e020512470a26140101c0300f03021c060130e901d501b7070929060908190a01019e2f85038a100189050230a3038a10206905023381107613040201c0300f030301c0350204020a02290a090602338110018303042eef038a10086f0c060401c03f020501f00f03020418060134ae03100f040230a20390030710041559060a0e0b0131e1010431c32020018504020c0a6a030230b801f907135e0c060231f9200183030301c0201f03020c06011731c2202066200b100800,563) else (0x2001031004020202023c03015b01f730f00180600102250f09021b03d12903032001031008020202060202040438030132f91b3708213037070101ff060a20040232c51b02ce7c10201030080132ae552b1828442b070133c401032e338006127705027131e67a03033392023b400402202002023392026b0303339867020333b54a02033010020233b2126e030332914f02047032d63737040334ab0104019d339007092005015b018702a72ed801b1019903421b070f1108100829100201f00f05051e1906024330b70180403f0a071f080140010310021e03011b01db767a0f05043b080240010310041c03012f8502b36120105e060230861b02d8018230180602028a60601f2612060234e901033392027b0303400103100103019d3397020408783e0908050233d701e52d07070502020602020404020233f8482a0186040433f801ee03070403180701433740030332a93737090917060136f018110e010915070130a402cf7c0f0709310705130a012f850104432eac03ea030331d9023b03032eef03b337400402103002022f85048a020330b801c03f0355050320200202200103101010030130b61801a83f0a0806090f110a00,441)))) else (if page<19 then (if page<17 then (0x40020215040001872d0187019e2d5b2fce01af490722730c0101b52d33d00401940914070236e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c0424070136e4010534d437020432fc7d0334040407061b1c0414060203953802020212060201872d34e248030203300f090336e3010603a5010603a00106039c01060399010603950106039038020507050307121c04060e090234b10e7304030425090b090a0236960a3e050c270a0e0803070801101d0a09070302eb308503f30c2711070510090132ac245c5f081a070107100a024c3303020202020608040c3303020406020c040c0a012ed802b201803f102a0602318a018708022f21180b080102e8019e2f8702ea382f081030090402e8019e31f11f192f0810200a06090b0d02038c0441060e07060236fc1d03030533a40287018c1c021602010912030b0201bb061f1c040433af01fc020a14247e031b0102090c0136e339031409070601601f0302041724070301c01b21030401c0201c0303060601018d2a183004022d31c2018d6001980708074a090301e32d34c70711480603019f222017070502402817050518060301c02117010605060101be1d021c010207070201c0201807030214070034843b040201ca05010180010104892fd901c91f07020305070f1a19274f0e01028e02a72ed81a346002019a03110b07201a070f0a071107084816011b02d1018903031b03d1092004021b02d101990303101040030120010310023e110400,571) else (if page<18 then (0x2d31aa02d423180601500803201e02023808020201c03e01050c0187060338010318010302060217040036e1010603a20106039f0106039a01060397010603920106038f1806011130060136a136072101190707020180350b350406060236f00906011c030121080135901b7e070708120705019907120f1a0706034001883601051c1e060418600b05018040380601051c070132f11b03d21230070713080132b6018078030312060201804137030401a907030e2a0706030180403806040401c03b0301110502018040380704040180403e0305018078020601c0380601050c10070136f0290601050207050e090101a320020532e102c901881e040501c1021d1e040361241d02011b060336fc010801be0108241d02010912060301bd12110f0f01090701038e2316020109120102070a0101c0201e010504060134c612640a230e10070260019807120f38060332d42501b22107050201c02018030403018e301d1f0204031608000180010131b81a1603071007080a720a016001010801020440020128010124010135ad7e0711312206011e010110010103e01637090401380802010402060301308601e01c157205023c0102380802020404150300,448) else (0x2d31df02022eef02f04303022eef03902303022eef01052eac03ad0204018005012ed702f4407f04012f8501b301c01709220579080133a5200e127105012ed701b3019f22371806022f8501b301c01709220e700801308a01c020180316060231b0180202021c18030c0a0a022f8501ba01b9170732016f080101b52eef02f210694806012eef03b33d43040101e0180703023c060101e0180711040201e01f020501f80703020c3006012ffa1001c0171803100f460902308a7c4420180a0f2b1b09022eea01ce7c442030012c1a290a0130a303a3170861050203903807030e1006013288010431db047c0302308601052fdb01fc156f040201c0201f0302040601329f035d200402028f31e1102e040531d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f0010201b201cf29071111600701200102080102024002011030020104a82802012d32cf01f8071110202108014331d9066104024040020278010338082003010180010340010308041c030104c0010201c03807019004020180010340010308100202040c1003012f8501eb01e01f0908032d08022e2ed7028b01c03f090810090901200103081808030130a102d82a281009600c050901400103200103020404170400,468))) else (if page<20 then (0x1ff030e13040220010308043c03010233cf019e01053b060101f8010612040301f807030f1e0502359901032d34ee020320010308010334ef01045b34ed020434c2060180030403931801100402020e0202040c30030134b80a087804030a0851271f28060132f9033047201b25070132ac01b0103f03020221080133ae06126f040203b2524103024001020820020133ae21060c026418070434b3770e19194107110e230a0201ff050d1e12050201f631b2018d02082623070802021e020134a21709200180101807013298710b0520571707015001a807120f0f20070201872d31bc03a6483818070210010230a402e07a41040335bc03072a071006010830481f07120f070133ac019f020232ef400202083802022f85048a02032eef03bb4f0303202002022018080301348859104e21200602318a018d330f080a17070202be2e32cb437a1606022f8502b308255b38082010070a016001980703152a0603348801b7072318050201804f26030705130702081801c0030340010320020603010a08781f2305060140010320040202358f022e200a1703070201c021180204050101bd120e0a1701050119090030a201a21001c0012e01910701338801b71811180301850701328a010231e10180180300,468) else (if page<21 then (0x3285432d020f05023c01031c0402027c01033c01031c020203012d01ca31dc610403018040201e0402018931bc206f1005024331dc020431df407d03030180403c0303018060020401c0201c02011b060004b1010101c0201c03040201c0201e030301c03c02010181050136dd0106039e0106039b010603920106038f0106038b1c02011130060136dd0106039f0106039a01060396010603920106038f0106038b3c02052f35830672031c061d020109180c012cd6067a06040101bd0a020601c007160a170105070102831e1e031b03031a0800018001012f2f2d33e10264070807510a012d32cf01f80711014e070101fb0411074805012e2d33e701870402028e2f32f5306f05025a3385014050050230f501ff061337232d070234f901032d34ce020334817a2003022f33f1027304032d32ab01f8035448060332f94d4503031808020235b2050199030332d451020434c6126e030333e7671f0303038c0718030334e8010433a56707030313370346060140070133ab01800d6b010e19070233d1010732f70d6b0f17023f070120010308023e190400,410) else (0x319c1b0180061e050103db30b8019d1b051a0a17070e03081f09080f0a0714130131b60401830303039d0106039801060394010603900106038d010603883c03030e10060131b7186806120c06011a0109090c0506012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080231f920087b040231d9401003033299080873040230a3039f1b0271050231d03f0505071a060a6809022eac03e0020302f0704d030202d22fdf01c0201807113202360a023e02b13c021f023e030914021c0c0003af01020102040e101b250702202002023c01031c0402023e01031e010302020180030120010201fe010908130502040102024002010180601f06030835070110300201338f6007050c0c0402060c290b0101fc03041e1a26060101f731b724015b25060101fc0309191f21060140010201fe0102071823060201fc03091821050240200202042002010818020103da31d511501b01242a16090131df403a202006060130fa01802503183f061b0509014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02040301018040201c030501403e02020180601f03060833070220200202600103201e021b0400,451)))))) else (if page<33 then (if page<27 then (if page<24 then (if page<23 then (0x30b201c31d28050a06022f8601a101f20710040b09080330c001cf111f05040169080102bb432eac02eb0180050202bb2eef02eb255b42060101e01e01050438060101e01f020501fe0105040830060101c03e01050418060101c03e01050c050201c03f020501fe0105040810060134ae010433a5018903100f1e0600018001012d33ad01fc0c0344060433af01fc0c0f384c0603028e339d0c130904181c09060603270d031c0440030103f0010220010304023e030134af01ff12160402200103040838030120010304100202020e020208083003014001020420020136d703221d031e0601018633ac28083820011a08012f85028b01c7182009081308011010020101cf102003060f060202a13e3a7a0e0c060102bc019e2f8701b101c10f210818010e081011280b1001202004030101f930b87c442018071127060502181c0e0234885828086c0403070104ac010201c03f1468040233c20180550b1f09083108026003031903061a031c0902038d02420418050236d7251d0e040301c03f0306081106024001032002021d04003286010231dd01022d31db0180030130861001a12f1c060604740901308601e01c06010d060231a24206081006060870090102a72ed801b20198070f09091028070905026d0f0101e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102bc339738072810192c080101f731b70180241c0500,532) else (0x32ac0180403f04043191552b400f300a070335aa08380180040501c10e300505050301c03f0604040332e15201ff050c313942040107100c010180403f0504090f0701019d319101804044040c0c080130851c02d85b5718060232d4018018071110200f080201c10e3005050e09070132ac0180403f0908090708011801b70a062003150306200a00018001013281080872040132c51c02cc01934c05015b33c5086d040335d81e384704031e0240030120010302043c03012001030208380301338c03cb0109080d050c31090120010302100202040c0202080830030135ad01930a20220501318a02880206010f5507033e022003012d31ab727e0f090731012f01090f290e0234e8437e0a080d060332e102c90188030535ad01850e0a231f060135f7661f1a0605020204020235b2024037031c23031c0901011a020b1a1b060101ff0608221805024001030208020234e8437e0f040635ab027c040b0a0623080335ad01840c171907060201ff021606260418070136da22020601091b1d02010913080132ee10317f050c11070140010302100202080810030120200203010180601f090906290702019d3191018040480810011f090032b20102328701021732850180030130b201c01d0a170604780801338201be054a73050130b201bd0624210870070130b201bd0624170613070230b201c3242604032f861902b1490710040b0a691e0b00,523)) else (if page<25 then (0x1b5328d01800f401107203909015f30700504030180601f030204380701018732f304180a08027c08020180601f03020c060201eb01e01f060b050203db30b201a01e221e060c0e1f0a0401f92f8501eb01e0031c0907030180601f030605030180601f05040401807f020601e01f0302040806020180601f0505073007010180601f060b01022d08011b01eb667a01021c09010e0a022d33e9601f030e06032d01f92fd6026a740c061633111f0c050729100132e90180630c10090809270901019e2f85028b5543283f070230a3028b5553180f30070231d702da063a191828172109010180400b34031e060135ec10102638051c070135f760031c060b12070401b55b33e7600324100b02011b0b0132ac01c708300302021a080135f7630c1009031403060902713191552b400f060432ac018047083505030180403f030204180701018040013e0505060202bf338b21101109050917350a0433b301ff2121361030050401170b0135f7630c10061d02010a110a0132e102c908018841050232e103ca030411071021080202bc30a502c9176a0f2120080231bc3702b7030732c4690282030e2a5030080330e701a52024291320401f09080b0402bc32ef03130207090f111807110206070807110302040f1117020180403f030401c7041c18030e06022f8601ac5e01a0070e0b1f04041d0b0332c46902850e2a5006050180470830050c060235aa01072d34e93f081801a0060430a1028b01c00305702f85028b556b05052ed7028b655b040535af3c403f0404018040033c04042f33ab3840152f3c07081917090c032d34e93f08380180060535b03b450a30050535af010734b07d0207359815019b20030606030180403f05040401807f020601c03f0302040503028a606045030806022f85028b01c03f0a0710200800,669) else (if page<26 then (0x3a4010603a00106039d0106039901060395010603900804032120060136d703110403101918080101b532c601801805190e2a03130a0136fe041904060e0601028f2d328b01e0100f030617350c03090d01338d03ca0711132c060202cd3e0503300a0e070234a908067211050501b70a020501c00130070705060101c030080703022407000180010101f83197053d027b06016a0101432eac03b3370402712dfe03bb0303328a082f030231e40718050c2d4007010180010320023e0301018001032001032f8501cd01ff140a04060202023c030101800103200802020206020204043803010180010320100202020e0202040c020208083003014331d9025b040232b206020332860104329c020457040232b20e0203328a084f0302404002022f850104432eac03ea03033280180817080a26070320202003010180010340021e0301018001034004020202021c03010180010340081803010180010340100202020e0202040c0202080810030130b858681709270a2620110f210c0001f831c010010608061103030b01a90c0102860180600f10063b200800,412) else (0x100102080102024002012020020101fe0118092017060140400202780103380810030104b401020180010340010308040c0301041ad00202041acf0202400102100102300802020208020143329235018d04023b1a9602043d1a95043c040201ff050d0f2f050230100202300e02023808020238010308060202019d329b7c0e0302270700432ce70180030136e1050a180623060136e1010603a20106039e0106039b010603970106038f08060121200601018040380305339301c11b011b0601050c09012f048530a03835542f070401c0032d0807032607000180010150010135af7c1546040108010204400201202002011801011401010e010132936e0c090401400102380102040802013c0102380802020404020140020225040037040c04080703020c640a0136de0d07030403941503180425060101892d32d901f0080741010a0c0b220c0235ba044045040434e04d0190030536e30804032120240700,354)))) else (if page<30 then (if page<28 then (0x1b430a302f5022c05027132a3020430a3039d020433b40c02040180050133bb010332cf40020332ff1020030231ac01c03f03021c0f690801339001c00f210f0366070133c61d020232a020020330c101f007080663060132ee070404063b2662080131c401c335030431ab01cf2911040532ec030c0c092004080a1e600b0131c401b70c240a30060231c401f1070c1c050330d002c42107170504339421070c04071107033288380401050203190c015f0b0132ff1046030233c60103339801030390133d03021d20430301329010043d04033290102021093f060101f0080703040602060103023c07015a33a026182f1029070101f0080721040201f00f020501f80703021c2006013291186818040132ec3f05050710010302134c130c0133ab070977040231fa10100265050233c6224c030232a93d3112040132d7350e72040233b80e6e040e050132cf3010018304022e6f30a901c01f083a07032e319601c01f19290603339701046f32aa20590605014531fa02042f31e030100185050232d201042f32a5047c04022f3290102065050232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f0302042807000180010103f05002013c1a9802023c1a9740270400,477) else (if page<29 then (0x21e0202041c020236d30c20030101e334d7060103021c1f080102e8308803ee08102006022d33a901f807051c17070231ff01f00f05021a0f18080130cb01f00f050418161108014001020810020133cb04080664061018200f0a0133a538065404022d33a901f80721050301f807120f21050201f80106210f12060234a5146a07070c25070334a5146a0721050434b96a07070812170a0802020e020101803d1229070509070133b55a020233cd010332d501047131e67a4004020838020233fd010332d501aa020301b532f2112a0180050333eb4002033010020233ae30500f040234a7112a0180040434a7112a2957060a070233fb010432ca37020302fa21300303019d3390020433de4f0709040230080803012f31bc02fc6b074906022fd30202830e2a410f0918200a0230a402a301af0f211906020230e001ef0830183806711305200c032f34b86b07211711070201852f34bd022d370742080336d70106038d01065001a8071230050336a03707142e05035001af1206200a070708014330e570503807051b1424120b024001031002060301400103100404290400018731fa100189040133c4010232d40102019d01032d32a90202329301023383010332d5010331e6430180280400,464) else (0x19d3290040183040232857502050e050134ab0104019d3390020432fa02080b040132857c040a04013592051a400402329118373709050601349001020187338d02027131e601bd03027131e030100183050201cb2ed803ad700402338f0818630402318001c03f0505170f5112090234b20103019d339702033381010333e351020332910180060c040271329b02043285018008022c05000180010135b20d018203025b34b377030334e57202032f34bd026b10050234dd0182020334e57a02032f34bd027304030808020233a75e020333d70671030401b63383224f0f050333fe070140040110010308023e03010233d70a027a050431d0172945040e01033d090110010308043c030101b432bb0718040301b432c20810040332ee1007295709060333ef070f0207050332d101f8071206073107012e237003022d5b34a2160a6821070234af0206066407070206120a0234b96a070708040e0702056b070916022f070131ff01f70810070a27070135e301032d35b8020302be32f4020431d9018f020334a8080187030334e501045b34b80182030310010308010301e334dd02043485010433d7018006012020290700,436))) else (if page<31 then (0xc010101fe0126020818060240010302080803013e010201fe01051c2d0502301002020e022f03003390010232d301024332d102024332cf0180030132bf0e28200a18060232d83107070907050d59090101f00e010938050101f00e0121040201f00f020401fe01091820050134ab040f0301338a010432c901044532c7087804023397022051040201c03e010504082e070033d401010180010131ba021e7404020c044003013e010132c2140202100103040838030101f0030c03061823070110010304200202081820030101891ac60202018b1ac50202400102300102041002010e010132c9018002022f976e01b60a460a660a0909012c1ad802052c1ad70e023e05023c0102301002022c1ad802052c1ad73e020e05020c0402015b01b531c43801800a2e080a0224030f3e0e0201f0030c031f0619030801022d02002fb30390018f030133ab040f0182040132d001022d32a5020245328f01800301030c0c0920020a0222025e0b0101f00c030938050101f00c0321040201f00f020401fc030918202c0600,394) else (if page<32 then (0x1f00f0302043806015b33b301866a0708060433b301866a0906031e070201f00f03021c050202bc30f31001ec03040f09060f10102c0f071a1002018932d502077131e60207029031d00185030702eb32c21303075b01e332c4116b03060531d001856b01020c06040192020b0305028e31a16201a10e113f0a02080b0a01090e0301f00f020501f106080306050301e332d76f043c55060401f00f05030401ff030204040330891b01db76101c4e0f080532f37c010e07050402bc31d6019c13091843060f020502180d02309f01b00602560188030406030e013b060206030c0a130301f00f050517050235af7c0f09031520070135ad7e0f0918011f07017131e66b0f0918060301f00f090315031d070101f00f06221905011b01db762b4f0f030621090231ff01f00f0702180306170901019e31cf1623087f060201811e213f04022f85028b01c00718021e070204872f8503d20810090710080202bc33856a03040821070301ff030607110f06025b018733c90721170a17071101160c0502e833f60810040401ff060a030401ff050407180811070102bd2f32fe050408010906121d0504181010100132f10e061c4e220e12080233856a010e130e01110e09012f86028a019f08191f29070230e201a404183f0504018041023c0404048931e1045c20030607021c028a01c12e1305040180403f03020408070132e15201ff212136103a0802018041023c04032d33ab0801f10608210f0a090201b50c1e250507300700018001010e024003013c0101100103020838030110010302200202081820030101f00c03211d05013001023e02102f0400,602) else (0x3cb040333040003ad041d03040236d703041e040536d70108038c030919040536da1e04030536d822021d0201090701452d99067a06050101804f20090601053208000180010133be02047704012fa002ba3505050e096f08012fa0018801a708380a0e07052ee902e73f110709071256090131de01f00708061a40070110023e03011004020202023c03011008020202060202040438030102d231da0c290505174827090110200202021e0202041c02020818020201d301fe0108100a0620080101ea01807f0603081f07012fa002ba0c29030205175f0902404002027131e67a03033392023b030333983702032f8a02c930080c33060301ca2fce01fb070d28060302e05b1f030332a9180a1504031030020231f201d429020c0c24070234ac0c2905051748070335aa1030030534a217294821171007010180010340010301e332bb0e161a020e070134b96b06030507012b0d0901018001034004020202020c03011001ec030a033406022f33a70196026502030902330a0201b532ee020406020c64080631050b0d01012e2d2d34a02020501917060a0c0135b208061032301e20080201f831ce184f040333fb0104019d32e0020433c637300709050101800103400808030103db2fa002ef0a0e092007111020070c0134a217092048380a063109002d2e31d902d10e340e285109012f861901f16040070e0b50300a00,514))))) else (if page<38 then (if page<35 then (if page<34 then (0x33b404080276050101b430bd02ca3b030271070101c0380601050c70070132f91b1e0a071063070101c0380601051c060231b601c3390212050301c0380711040301c03e020601f80601050c050302bb0e31030601c80f2c0707070310080231b601f51209040431b601f5150305318a01f8100206010f60080131b601c03828015f060101b12a070e03100603101a070707030d070408102b071105060198083b070e030607030e520b0101c0380601052b060201c03b03011c14060231d702e00310080720070401a33f070710050302b803152a040501cb38071704041e21070704053f070304090712070201b7182906012106037a01c0043b0a080f0f080201c038072808050201c038072e02050231a701ae0327180a090e08032e213e0801b6030702151906040401090107080805090151170101b52d31a402a4400a070721010e02410d0171329b4b35040133f501fe01050c1016061c280a0101f8060121040201f807020401fe011110200501010d1806130505070a10560b02070f02270302050707220a030a3503020505121908030a350307170b0e070332ee08080511191107090f0a470a0d01712fb203957c040201b430a302f520601c04360800018001014201014001010a010101a50102400102040802010601014040020201c1370721210502780103380802020404020103df010303da010303d6010303d3010303cf0403330400,524) else (0x1990707010712060334a217294804052d33a901f80711050433d801857a080905042f33ab01f8030734b96a070f0405019907070804052f33ab01ff08070210070334a5146a07130e060332e601e10707010710070401e332cf018078180e0217080234ad01807e1514050335ad01930a0a1605023485018006731e0c14070202bc32ee4050100810070334b96a070f120f060301ff081a0e080a0601612601a61a1905020201070c040759090f017132f24c0302400103083802023e0208030134e8437e06040501fe0105090a29060201fe010e0a09050335ab02116b040b0d0620090235aa2020500a0c1d070201fe011117081107070134a70a0e64070807020c1b050b0235aa1030481e1d0205080101ff020c0a2c05020401022f33a3020196026401020c090435901b027c0e050534b96b020b0135060301b55b34c80216062507032e35ab027c040635aa404107040536d701061e1f050336d703041e1d05045934d202116b0708161a030201040d01067e7b06110703041c04030b01400102080102780602030133ad02820b062a0a370711300a0201b533a9771030050434a20f01072969060334a2100729571220070233ab018d6b07210f11070201805f100c030137070004b1010133b601023388010232cb01024332c902024332c70202019d329b02023383010371010431e6350202019d329704018004017132c30408780501338a080276360500,528)) else (if page<36 then (0x40010308100202040c700301029c07050c310707056d09010f02a0080205181e05130b620b0140010308010302200202041c02021010600301348d402056040233a538020332fc5110030332fc5a070654050102a620202108060150080132f102040d234806022e2d34a220204149070101b633c906067b050201b72d33e810560503060240030134b306090840191633080132f102047818050235ad027c071131060108010302103003012d34b96b060807042f080135aa01062d34b1771030050435aa202048040335ad01062d34b17a027c07060301f902042104022d35a402052f34bd0265060819070234ab086521040334b3066a030533a73d0b070f12060201f801061110050201f80711010f05025b32cf01f807110e02210801080103022002021010020201f80711070a050201f8030421040301f807111001200601368036110b1f050134b201802202490b0c1c0803039803041f0404039807051a02041d07015b32cf01f80708171107022d33a901f803052f33a9019202640721070301ff050d0f0f1206012e028e32f1137208022e080235ad01850e2a0402018d1210301907112708022e121058111f06022d33a50601f9060813070301fe010e0a091d06022f85028b01c0031c041c07022d33a901ff03052f33ab018d720819060334a20f31480f12170a370900,497) else (if page<37 then (0x1807c03030301807e020401fc020121040201807f06081320060135af027a0212060a0219070a0133832b0180030233ac01043381067a030232fb4071060401019d329b096c02053a07000180010171329b0e2f4005013c010135aa08385632050108100202020e30030108200202021e20030140400202380802010180020603010439020035af7c07030e050201f80703020c30060132fe20044d07142d070134c907050c040433ef070f02070722070130d002b118394f21060201f80703021c050201f807061b040230fd02b11809060188060330fd02b1180f72070f07032f35a30703050706035b30fd02b11801910612070201f80705030401ff03020c040301ff060b030333ab018e6a070a07060302b11801880f0210060201f807050d040332fa01f807080a050301d201ff050c010f060234b96a070807040e070201ff030e030d050233846b07081705035b32cf7a027c071107042f5a34c9070f020e070334c90711010d0220070101f807050c111f060101f807030e131d0601018932d901f00708090e0208180a0101990707080120060234860188056b07051c070301f807140d0f11060134a20f0e03206917090801039a02060105080404080414080c01010605060709061a06090101b630871c03824803041127050103380d0003af01023808020206020180030140010308047c030102a3140d21070772370800,517) else (0x1fe0111150219060101fe01020f130c113e080031ae01c03e0101820501018001015a3291041040050104023e0301380101020e3003015b31d902c91771030c2d080132df02ce0183030e2b0601404002023c040201018001034002023d04002f33ff0184067203030e080201fc0303060830060101fc0303090c29060101fc0303011d050201fc03030618050201fc0309030401ff03060810050233a7018a08010564030506080e0b0201fc030c0c0920060101fc01020918011f070135af01910f0719050136d701020702191d023c0900348301012f850102432eac049003012eef02f001a003010180010132cf301076040132ff10086e040132ff102003022eef02ea40105605017132c650030131b001d9070907030c0a4c09017c0402027e0103020240030130010102bb2eef02eb01802505010401030220020231b2018d020826062007014c031110010b010209090a015b34bf6401020c070128090201fe011110031a0607016a02140504013c01023e0204030101fe0102071820060201fe011110031d03070102010132e102ca20081c0c1007110107071e0d0301fc03041d011f060201b331ab72027c0f103131021c0b045b32c90201fd0207152308035b30fd02c9170971171b02013b0b00338901022d338702022d338501800301019d329002080b1161070101d001fc0201413a0600,505)))) else (if page<41 then (if page<39 then (0x32ee03040e3b050301f103122a11050301c03f030e040302a4070f1019070a0703030603052b05052d3001c00f0504270908042f30ff01c044040501c03f05030501ff030204040402a4161019070208070306051c170a050426019a2619070201071009020301050a0e1b07070401fd16290502110960080134a2070e221917060233cb080202030306082b031e07080202a4161019070a150259090130f301f9261907050501991629050202180f080230fe01c03f1c080c060232ee152a18100851070132ec30140c0718034e08015d01c0112e090810164a090131ad01d00a0e040501d0030e030601c02619070307070306180a0231d20201be02201f060332ec490e101148060102e608080511190a0707090f0b0330a202d308030619030b0a470a0101ff030204083006013291552b030101ff03020418050201ff03020c040301ff0306030401ff05040810200601056502144005000180010132e15201f807141c1278080102043c030103f001020404380301040c0202080830030133ad01fe061329430603041c020208180202101020030130a103a20266040240400202023e023f0400592dd90180030101fe0105040830060101fe01090b2d050101fe01050418050201fe01050c040301fe0109030401ff05040810050201fe0114030335ad7d080e040335ad01880b0d2005010601f8010612050406080a09061a3e0700,518) else (if page<40 then (0x2ff602cf7c0c092a0601463e7b122a0901060b10160711270e0101ff03050c240501021e0202041c020208180202101020030101fc03030618050235af7c0d17040201fc03090810050202bc32f3126a0f0b06030389030b0602040a070201fc0311030401ff040d07091b060101ff0c0c0a040201ff110704061a0601019c2ee902fd09202048070235af7d0c1208050235aa2020410718060218090134a70c066a04042f31bc02e70f063b0721010707210c02318b2a1008112818070233ab018e6a07080217070201b533a97c018304045c32fc0185730705042d33a901f9030533d801857406040435ab027e05040401fb0411030301f807050c04032f33ab01f8070a071007020199070f02020e060234a7126a07070e0c17080101ff05030911050201a00f02070a16060103880c11030d13060134a2110f204107181010090102bc019e31e7422803040815010b0f0c0135af018912140c050134a2110f20411f060333d85101930418050233846e041f1105022f8502b301800e3205035c2d32cf019202640711100f0a02018932d9018f0840190f21080301f708061b0708060133ef070f02101106410800048a0101338301022d338102022f32ff0202019d3291020231fb010231e60103318c2b0180030131b7057b030133ac067a030101c03f020601df200302040870070131fb146c0301030306082b0306070301c03f030204050301fd0f0729050202180802030306082b03071760400a00,544) else (0x80102041002016020020270010310100202100802027c01031c01030c0408030101800206030110100202100c020218010308080202180103080103040404030101d127020301e0100804030501200103100103080202450400070708120f1907051d430a01018060100c030306070101d70a0f09040301d7091001080605070101e01008070302440700038a01800201019e31cf1623087f060140027e03014004020202027c030140080202020678030140100202020e0202040c0202080870030140200202021e0202041c0202081802021010600301140d021518101207022ee902cf2d1218180908070a460b012d018834a50477050233d410644004015b34b60864023e060135b2185f04040202023c030133af02910a441c08060202060202040438030131d2403302330501019e5b318b224018060234a50477100402020e0202040c0202080802025b2d33e0450183030507022d33ab02062d33a901ff03020330070135af7c070e040235af7c0c092a410600,376))) else (if page<42 then (0x1b02d10199030310100202100103080808030120010310020603012001031004020202020449040033d2010233a701022f33a50180030133a106122a6f050133950140030201b5339301053b050233a1063c1e51050132f91b213f040232f91b322e0402338c08402130050101f0080703040602060103021c070102bc30a402f338072810190801124026131805010b060140390612070101e0180703040612060103020c070131fe01e0030d5001261009090102bc32f621380712161011080a013386204039060501018a308d02d0072a10050a0306013b0c0233fc054039040301e0100f0302044807000180010110010208010202200201200102080102021002016020020270010310100202100802027e0208030101800103200103100404030110100202100e020231cf01e35d3d040318010308080202180103080103020602470400018060100e010504460800018001012d31f102bc0324293b24080134b9063107440502100102080102042002010b040c041105012010450300,384) else (if page<43 then (0x1e0100f09393f060130e21b018301dd03100f41013b0a0101ad100f04433a0601181b03d12e040101f00c03091805012ff133039220190708101509011802ec019a14040101e01c0303060806012d33ba100183040233fa010433cd027e030201cb2f8501bb01c00719100f090139024c0d0001800101181b02d1018d22050120010120010204010202100201602004030101f00c03030160200202700103101002020c0202030101f00e020201fc02014b0400018001012d35a8020334e501045b34b8720303432f1003022d35b0020334e57a02032f34bd027304030808020201e333d7060180040333f60f0203038c07080120050133c8160a08711f060110010308021e030110010308041c03011010020231d101fb073509570603180802022eea01ce7c73222c02070233d4130186030334d001045b34ce1f030334e801045b34e60204348e070110040102d32e901b02e05b28100f080101f80712060a050220010308020e03013680361c0d040120010308040c03011b02d10189030330891b5101f94050060331fa01e30d501d200602081808490400,411) else (0x39a010202fd0102101002021c01030c040180030110027e0301200103100103040878030101cb04111c03094707012001031001030440020208384003012e52020201ad4f032e04010c0420030110010304081803016001031010020233af01fc0f0c295b06031c041003015b34a70c76011d0f070120010304020e030120010304080803012d31cd01e010143c1d200802600103041c020210100202700103100103040c0403012001031002024d0400181b02d101ae040133fa010233d101022d33cf0180030130b71b02d12908050201e10f070503047d070102c50f080403057c07012d31cf01e0100c06060301e0100c03030678070101e00b060b0309294f080131fc01e10a44040331fa0201de100216270c0802121b033004084507012d31cf4001a01c0606181c440a0101e0100c03033e060231d101cf110b17013d070201e41b020502850808080403053c080231fa0201de10021606030201de10020d050401e0100c0309050301e0100f030501e01c020601f00c03030638060201e7090c03041c21070202af0c0a0c03091f1940090102c5080403053d3f4c0800,418))))))) else (if page<66 then (if page<55 then (if page<49 then (if page<46 then (if page<45 then (0x2004020202020c030101800103200802020206020204040851040001f00f030204050201f00f060318050130b739018040070e0b1f060b0a010180601f0302040850080003af0102101002021e01030e020180030120010310047c0301200103100103020878030120010310010302404003010e022003011001030208180301600103101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e0105047807010b0d06010701093048090101e0100e01053c060231cf01e30d18040331a902af100414050331f801e0100e0a050301e0100e0109050301ed060b010207060301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22400a0101cf0e10110144060202bf080601073d3d070133c9031c0908010204111807120c0201f00e01054102060233bc061103080e01050416100f0901390a0130b71b018301e0100f41010d2c0a0101f00e010918050101e01e010504084e070003b201804d0300,404) else (0x60101018219d60209018219d52002085806021e09021c010233c801890d120402180802020404020102550200349e01022d33f502022d33f3018003012d33e8086124050104030b0103120601039c0105039801050394010503910105038d01050388040311100501359c01022d34f102023499018502022f33ce180801830502349e010433f301042f33f1027e040232b101c020011707060432b101c0201801061132080232b101c020180711013108022f319702b10d0102070702070f43300d0201e134e40f0302329401e01f0908032d013f0a0a0235c6010334ef01035b34ed020303a6010403a30104039e0104039b010403970104039301041804026218050333e701800604025406000180010130b71b02d12e5b050230b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a30467030233f83e2f03026020020231d94e021a01e00c040f09090211021a20071811021b02d1018903035b31dd01e0100f0a060431d501e0100f410116070310101003010180010320020e0301181b03d11d04020180040c510400,413)) else (if page<47 then (0x349501042f3493067a065a06000180010108021e03010804020202021c030108100202020e0202040c10030101b52eef0383303705026020020234817a020301b52eef03b31f040308180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f04025b34ce020433f61807015905002d2ec5018003012f8602b2771039050133832e2357040202e833856a030403051908012d5b34a22068040b1208012e2360030201f807030e1005012f2ec1047c040232f3710b071d045807000180010106022003011c01d201f906051d06011c0101080103021010030135ad7e06010b0d0a07011801021e020803010401011e0102180802020602570300349c01022d33f302022d33f10180030135cd69020235c838020335e818361c040101e333cf01800e14050101f806011110050132f37c150a0b050134cc1c04070401028e328101fc03040830040304560b0001800101080102042002011e01011010020135aa0838560a0c06011801021c0408550400,381) else (if page<48 then (0x5a1313030132eb0e3249040301ff030204081006015a1b0b030135a90f0829490602060a090106045a1c040435c00a6e080402046008000180010102041c0301040418030102100202040c020208081003016020020201cd30b201e01e0a050a080803021e025f040001fe01050408105e07000180010104021e030104080202020618030104100202020e02020808100301602002022d01f9308601e01c0c06052d31ff01e01c0309031408032d01f931e1280305090b0803041c0403011c03eb02020180010320010301f92f8503ce1c02025d070032e102c9087f0618060135af7c06030301fc03030e10050135af7c150f5c05002d34ee02012f850102432eac03f00301018001012eef039060030130a302da40084e05012f33ce20403e05012f8602ae2a08121e0c020c070f022d0d012f8601b27c440f2907122c09017c04020202022003011801011c01021e020403011e01021c04020202025b0300022d5a34c70402349d01022d349b02022d34990180030101d001fc020401807c02012105012f35831e621e050102e0150261190501022d358918740c06012d43328f0629110709070f0307070f09075a1100,434) else (0x40c02020808700301023e0202043c02020838020210304003016c01d00b08090304020734330b012a01b607090f05061f090f260b012d018834a5047720060102021c030135ab027b08040202060202040418030102bc019f32b00728050230a402d11e1b050408101f100a02020e0202040c02020808100301048931e1043d0403028e33ac04402d150a070108650a17096106001c03ea020134c00102349701022d3495020233e901025b33e70202338f010234af010333d413018003012905110179050101e01f0302040870070133ef01045b33ed011069050101e01f03020438060201e01f020603010d0b03020c070301e01f0306040401e01f05030501ff030204083006020705050806052407021404060b07082140080131e901e01f09040430013f090102ad0c130903080c243d090101e01f06030835060246019a1f07020902131a050a0201e01f03060833023b08015b33ed014039050102a80e1109040430093709011503020401070a260a360a0101e01f0903082d0f31080101ff03063803020a02022d0a0131e920281001971009201803040e2b0d010703090804291807020505073106112807015b33ca2304120c180712090201a001901f090f19100f08035001901f090f1913020a0a270b0134c20103135a26030130fc02d30e0a6818060134c2010333e76d020234f0066713600500,507)))) else (if page<52 then (if page<50 then (0x2d34bb018003015b34b207012063060134ab0e6f060f05012d32ab01ff101117500407090103ac31d90e720e05022f35aa020434b971040b046606000180010101e333dd01403113060133da01fc06021c20470702080102041002010e01012d31ab01f00f0a0631331009020801020c040803010601016f19e802077119e7086806020e07020c010208080202040402010265020034e801022d34bf02022d34bd018003012d34b640310a0e060103860d01020b0501339e427d06040135e601022d35bd02022d35bb020234dd018d02023384018502022f34bd02042f34bb027e04022f34b00840430502318b075e20040231d901801203023485010333df010433d409018003035b34bf7a030334b90140310e050303a6010403a20104039f0104039b0104039701040393010434b9780204080402720805035d34b10c74060402640800018a01010386010202ea0180020120027e03012004020202027c03012008020202060202040478030120100202020e70610400,376) else (if page<51 then (0x2f34b0018803010180010133d010205e04017132a30241040132ff10083e040133e3010232c620020133e8010204b431f01b0301100101080101040101026b02005935b702012d34e702022d34e502022d34e30180030134b10107018934af0801403106080801358a010434e101042f34df02042f34dd02042d358b02067a05025d34b701202039060234a908067204035d31f102be0801403108080234b108012057050334b10801710602066a0800018001012e34b7112307070907120e100b0108020e03010804020202020c030101e532fa2b03030d235703022f34bd021c0e0c02043709022d35aa02032d35a8020334e57202032f34bd026b040308080803011002060301100402020202040301038c070107016906006f2ee50202592ee3018068040001b733d4018c03010180010106021003010c010133d90180020234a9080672080906010801020e020803010401010e01020808020206026703005935bb020101e333d4018d030134e601022d34bd0180660400,378) else (0x5b2fab067a0674060035db010135d9010135ad010134ff010134d6010101e301025b01022d34d4020133fc0101018001012f34b8780301018933e17303012e35a267030103dd2ed803914604010801010401010273020001e134d50201358d01022d358b02022d35890180030102983f0402142404081e09012f3583018003023585067a030232cd02b00e0a0707041e4009022d34ba40310402338101fc0608064f21070334fd0106050911033c021d0a0333e401990309093308070907080a0b04067210000180010102020c030132ad181b02ff4b080602020602020404020235b07a0602087106002d34e102022d34df02025b010334b301025b34b1020201e333d7018003015b34b9014039050131d70e2a0a171a16070132eb0e12204905020220203108050101b732eb404906027007000180010102040c0301040408030101e32d33ba02402e060201b333d40240160502020e026f04000180010104020e0301040802020206080301040c0403011001037131e66c0e02026d07003481010133d30101019d32e6020132d06b0200,402))) else (if page<53 then (0x35af01022d35ad018003012d33ad01fc0c092f060233af01fc0d261140060133af01fc0d024431060130a402d20e2a111024070133af01fc0d12251f210701338702a40d261f131f0701338f029c0d262d07030e0c090135d8010435ab027e027c05000384010202ec010202cf01020202018003010240400301018119d60205018319d504027c0406017c01030202027b040001fc020121600501181b02ff52040101fc020141040201fc03020401fe01212040050102ff330d103505011b6b01e01f05043813137a0a00018001011c03c908030102020479040035b00102358701022d3585020234ab0102018934a90180030101b633cf067a040101e3319702b00a02030732080233b2010632ab01f80d1b040332a601fd0c03071220070232822901f80a1c02021e40090134a3030a03181c040c34090134a301021211051e1b01230a01338701f80d124821060134a30e08120f12070721100a0101e3328601e70121180712080234ff0d12291807050d0f090134a30312110614041e20060a0132a702912a4504022d35be020634b8010633de2a0a3902047807000180010132c401b11e01c0171810120e09020206027704000180010134fe023e030234fe10304c04012f358306750805010402060301040102023e3c020402040701080202750400432fc90180740400,494) else (if page<54 then (0x1c10602062f8501bb01c303073801a8100b041906052eea1b516a018f1030110805018d0401a229040d100f0803141104080703090c080302ca4603071001030b0803308d02d70208319501cf0a201005050a01b60a20030d050a08031612170307071007080401d12804030904030808031001d010080a0706032e07090b020f05050f08071b08080806080c02319601f00807180207070211190e07030601110803051b06011106061a080612200601060b06035602eb0e0109100604029f1e170b180601020708060b0205170303010d040101870900359a010133e6010103ac318b65030101e0100807040201e0100e030301f008060141050101c0300807040201c038060121050103821502013f05050710010613080101c0201807040201c0201e030301c038020401e01806011105011c110803052d34da1207070906031e190703060f0b070102f9080703020c08070202df100e0109060a070101c020100f040201c0201e030301e0100e0109050131be010203a7010203a30102039f0102039b010203970102039304020101c020100f040201c02018030301c030020401e0100807030501020d23080709020302110201860c00018001012d35ab066d0a0181060030810180020131d302040539040e280180090001807f020035ad01022d35ab01807e04000180010101ff413b027d0500,504) else (0x4010102c9100f110807100f080207090f1907090f070302e2100f200907080703090102b30806015e05023e0102221ab60203221ab50203202002021e0102300103101002020e01022d1ac602042f1ac5040c040238010318010308080202060202012f01b1040c010e060301b7010901a70802040c040b07030401dc040c01060807032d2f2d31ff01e010060530e31b018301dd030e060601c1030b020807060301e010080106050331a701de021008030441080201b728080a04045001a807210f11010e08037501a8070708021007050106120f28050401910e0121160a06042d32fb01c0300405319601e704050807060301f107030421050201c0310e051c0502162a01a016080602020108040b07170e040a3505040107070901170a022202af11010f3f060302c9010802bd01081001b01020010e1007035b02a52ed701b3019f1f06052ed7019a01b807183a06045b32af01b7072317060430fe02cc0221041709081009043e0107060707090705030703021a040803020c0e021e1a070502840e1122040602d7021e0218050501b5338310110f02080703060502110d0201e11707050c050201e019060533050330e21b01833801a503100f29090430a201b101dc1d04040f061c030601af121f03052f8501bb019f2404062f8501bb01c0031d05051b2702b903081b018a01d6111119100f090101870b00,510))))) else (if page<60 then (if page<57 then (if page<56 then (0x3801a807090f05053801ab0d0b04191007030f05230305190f20030433ab04060e0404190f02061009061907090f070201c31a0a18040301c0200709010e0602028809100f19130603019f1034100403019f241d0305043401ac0c04040719100904018d01a63003070907030c09022d02e303180404038907030e0901030b08020c0804030c0a1507030a01b60d040f0a10050a0902510291100f30050301af121f17040302d9082003050f06130f19050508060a201110060402e120020601b2019b1311190b06070805308a01c0200804030907080302ca3f0502030710010609030185019f07180439060401d70a1a04040302ca460307110303070331e80e0209060f021d080401ae112a070904010208031a1f050108050202d307060b1719071107090202e02902030517030403050a0b0138010201c03806010523060220200202180102300103101002020801023e01031e01030e0208030101c0200717011106020b029d07050c140e0a04060c02080e0e020e230607040308120807032601060b09021e190713040302b62611070c040308080201af181910040401c02007090f05030c2808030507060431c604080304290304080903200b020702b63707040507030503070a0101c9040b18090f03010609013801a81b04050330070301c020020501af18191004041c140c0309040f07030c018f20310b05030c0803028908300708050501870800,527) else (0x1e01a2013707170603070806030e2a10070301b00718310404019801a618022f050402c931020502fe07180b070e06041809020802bf0611020f0811070502d0090f1108050502fa010602ee0106100f12030633941702080406380707070404121e0307020509070301b718240507050201b7182903040609060b1e050401c227200117010607020a07070507040602319802c611110826060302b81f020f08071f070302b81f020f0f1a05020802041724030112060130010220200202100102380103180802023e01031e010306021003010711010f1a07060401b718290601051c070201b001c33c03044902b304022d0e060301b001c03f0509050301f9070f02101a070707130a02029e152c070e040f070218070804111f06030199030b08020c040b040d0418070d031f0804111b05040804240804030f07010185019f07183a0504019f2237030407111335040407050a21040501b201bf1029040401c02018030401e10e090705050202a937040c0c0703020d090101e010090604031b01830401ca22040807040401ec0405030338070202aa0e3a080403029e18290e011e060232c503020c1005042d01e332be071f022f07032fd81b4f01fd020903090c20130b0301c0013707040301f10a0418040202ac03300f0915060202bc010838019f09100f19100f0a01870a00,497)) else (if page<58 then (0x2af050901211728070101f709190f0818060202bd1008071905032001c01807051406032d32fb01df03052d34ad08071e050501c31c1108040331c401b60a1f040508020e02080712070433f4070e11111101070709022601ca0f071008071b0509022d32f901b7390b0422070120010201e0100f051d05023010020238010308080202221ab60203221ab502033e01030e0103060220030102ba0503071e23060234a307070404060c0f12110a022d32f901df030508020e0208071907031f0a0101c0300807051d060102ba1509011127060201b001c33203040c12200a180502010c15270e0a060201c0350a050c07060201c00f1107170118070101c020020501c007191e01051307010708061b07050301e0100801063006025b319702bc0c0c02020f080401ff0a0e0a07052b0702019f180c1428050207080622081117070202d108061230050332a101be2119040401cd01db0703050e10019f3b06010707080301f107030410050201f10707050b050201c80718013905036001980711103806030185019f071804360603019f243503030403080210050530fe5a028006030e020f080430ff01b2019f0f120b0429080360019807111020060408030802100f060502be08020707020b041109041c0c110c040402b0030b08020705040b040d04180d03019f30020501b718020501cf1811030501c00f0205100801061217071201870900,522) else (if page<59 then (0x19001a6180220011707110901321404030a04100701050304030e1f060301a201b20e310e030d070301c0010507061b3804041807080429050434a3070708021021170804029c3f030e1007060301d72404030302e9600301030e060138060107070310010d090101c020180705050201c0201f030401e0180703020c060101e007090f040401b1040c040b03350702019101ac142803050f070231d527074d40018f21090f0702130c0a0e030283111e0f01090509080131b713172403010306080901019f2808210404019f1031030501c00106020b01091820060501c31d02050708120b040316100f090301c1022d030501c30429030c05030401ab02020829060602d40420030602ec01070291040c040b050301d6070d130a150a070302f40403090403080306090101c020100f04031907100502050305080201c0201f030401c030020501e0100f03042c0b05030c05040c141c0309030302040901210612060e050201c030020433c9070f09090f11180f06030b0101a701073011031c070202cb07111017110709160902318e0d1a0a0e0a0e070201880a00018419d40201018419d3020110100202180103080802021e01032419d202052419d1041c04030e010306024003015501d6010709090f070301e0100807053d060102a40b071e12050202aa110601210f30070101cf10190601052b070102b605090121172801870800,519) else (0x202002022001030818020230010310100202300103100808030102b30806011f2018070201c020100807050120020603014001032004020202020403010197101020260201890700328101de02100801020441090102b201060401d10b100f050301cf14100c04030198070812040501e0100807040301e70c08030401e010090204050301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e30070101f92f851b02b205050903100f11022e0d01018101d0140d2f0502061b0f031d050231f002d6020807110f070202a501075001a8071110050407140d2804030291010f0807190603019d30a901c0290502080703018801b60802310504019f082112070721070101a708120807031f1f080108062a030401b7280818040301c0010507060b380404060b10030503110d280404061b0f190404040309040b031607042d34a10721210707031e090101c030080705050201c0300f030401f0080703021c060102b0030b110909020403260a02182703020c07050418090101d9080106050913070132d801e00e0b06052b070201e1061206031d06035001af12062011071008020198019f05020a0e112908031b6b1801ce120703021303260b03028f432eac01b301c0050531f102c61102200504019801a60a0e02080711180903432eac01b301c0200117071101880a00,517)))) else (if page<63 then (if page<61 then (0x2018b020002bb0729070927060113029d0e0107021807052d01f00f0901170313080313029d0e01071d040f0a260a0102b329040f04022101fd020903070e200e240a0102ba2902080b050202c7010502c2010502bf010502ba010502b7010502b3300c0222050101e130f6028f210807020f080202bb010602ac07300908050202be1e190303028918070514050301e130be02e8110404080403210c08071f080107062a030502c91f1907040301cd022e02080205031c090102b82b0c091b050102c9300205090c0318090c0807051a0a011a02b118270405018b01c007111017110709160a0102bc1d3807040201e9201803040f060101051923040c020c0105040c0c0102d9010601e9010601c52018030402fa0e0907050a060102b329070920050202a0130f1a03020a0117090a022f8602d1302010050302d9081808100708070801070c02ab08010526040a0406180c0202ca0711101a011d010909032d02df041a01030608080202b329030d120207050304018a0b0010100202080840030108023e03012001031001030804020202023c030120200202380820030108021e03014001030804020202021c03011030020220100202380810030140020e03014004020202020c030108380801890400,468) else (if page<62 then (0x100103040c020202bf0409131112050504090101a11f3c030201c0201c030201c030020301e010020301e7090c030401400103200103100202018d04007e01e704060e03013d08017e01e0110b0309060201e0100c03030638070102c5010602c0010602bd010602b8010602b5010602b0300c030918060101c007191c03050201ae0201e01505020111080101c0201c03040d3807030603030e080101c020020501c11f1c0309050201c0201f030401e01c03030608060101c020010f010e05070101c007190718050301c020100f040301e0070907080302018c080033e10101019d32c6020132b0010101fc02017004016001014001010105041802011d330801300101240101220101019f1e2a030301bd0327180402019f1e301214050101bb05201f0402019f340205061d1e01021206011001010105041b2418060301be40020401dd0a020501e0071701060e060102bc23081601070d070101e01e01090b050101c0201f09090501019f10410303019f1031030401c020020401c7010501af1819100f050234c12a071001020c070201cf0828080706060104018b0200,417) else (0x20010302040c030120080202040408030120200202201e020230010310100202300103100e02030101c020100e01018f060001e015020701053c070101b001e01e030501b001f0020601e0100e01050438070102b20e33030502c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060101c007370105010b070101c02002050183019f0d1e161e010908022d02bf043a010306070201c0201f030401c03e020501e01e010504080601141d0b05030c03018e0800101002021b02d1092004031c01030c0440030120010310023e030120010310010304080202020638030170018c030c060a312308014001021001020420020101c00b10081c05010818020110300202201002023c0410030101c020100f040101bb0c2406040240010320010302b13c060510050304020e0301400802020206080301043c020220200202201c020230100202300c04018d0400,354))) else (if page<64 then (0x2060202040418030102b10d02082019170701062219070315060131ef400202103002022f85038a020320200202200103101010030101f92eea1b02d20e2206052eea1b02e003100f1907090f0a0140010320020e0301400103200402021c0308042905031c030809081c030c080101d70907110f0a10050a090101e71803022b050201c00f300302041f070201fb04030d040232af01034001032008020202060202040103019f302d03040301ae0201db120f0104070202ed060a0303050201c02019060208060104872f8603a909070501328302ec12020705060101b71811180705030191080001e0100f03023c060101e0100f0306050201e0100f05040301e01f020501f00f03020438060101c0300f03021c060101c0300f0306050201c0300f05040301c03f020501f00f03020418060102ea32f91b3711050101c0201f03020c060101c0201f09040201c03f020501e01f0302040806011c0103071101020408031c0407110303010306090102e0100c03030604019008001e01030e0240030120010310010302043c030120083803014001021001020220020101c01f110f051d06010818020140040c018f0400,435) else (if page<65 then (0x2c841020302dd010402d9010402d4010402d1010402cd010402c83804030202c83306030305014001030802020301524201bd030e3111100101950a0002b02503080435060102bc010602b9010602b4010602b1010602ad010602a81804031130060102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e1006016a4402019a1f0504081103021a0c0301bb14200d0309060101c020020501cf111c03030606010284010601c80e113a0705060101c02018070302019407001b02cc020c04031b02d10920040210010301f00f03020310060202b8050a100840060120010310023e03012001031004020202023c030102ee050a1008053b070120010310080202020602020404380301050407200302042708012020020232fd0103018731fa0203301020030101f0030c091b1d1f070140010310021e030101f00f03060734060201f0030c091f1c060240010310041c030107140d0f0818060240010310080202071101061805042f8502d307060b1719071801910a00,388) else (0x2b93807030e10060102ae37041408050201c0201f030204019807002001020801020240020110300201380820030140010308041c030140010308100202040c10030101910309021105040404141c090c012020020233b50103200103081802023e02080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806010197060002ba010602b7010602b2010602af010602aa010602a718020507030e0a06011107020b02a60417060402040e300a0101050418060111082809014201b607031e1a0711080201c0380601050c0602080708012b07050903100a0102b30428070e03010f080102a7050901070801112008080b0101c0201e010504060102b70318071105030f02ab041404060b032d09020711133507050202cb281703210503221a02010306120102040301960c0060010108010204400201103002012801012401011e01011001013801023c0408030140010304020603013c010238080202040401950300,377)))))) else (if page<77 then (if page<71 then (if page<68 then (if page<67 then (0x2b7010602b2010602ae010602aa010602a7010602a33c0205029e241d020109180701221d030608110203019a090001f807030213050202b7030401070948070131d101f807050c0e410701349101031808020233d01f020302b7071803035b33e6020402ab11070140050120010308023e030120010308043c030101f80703052805023499010320010308010334c6010433ef010401b53393020402be010502af1801100402020e0202040c30030132d801e00e0a07052b070101fb04031520050201ff030528082806014001020820020102b007070a0e23060201f807051d200502021e02010201f6020104180b150b1d0a0110010202ca0f0622190710070101c01f1907030d060131ef400202083802022f85038a0203202002022018020233ab1010080401319902b0031c0909020429070a01400103200206030131d902cd041820240602018b0201c03d0502040602110a02400103200404030101b90720030401c01907190602060101bb061f1f03010199070001e0180703023c060101e0180711040201e01f020501f80703020c3001980700,409) else (0x420020101ff1216191f050103901e020101f90309020c0c0429080201fc03181028050210100201202004030103120a0704021321080260019c03091f280d070201bb06200304018101c11d03160503070103ac01022001030202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a8010602a53c03030e1006012eae0103432eac03ad02019c05006d01fe0160040120010201fc031111040201fc030c0c0a05020401020240020133ec04033b040110010202af1c020930050101fe01091b040301fe01180c1d230601400102040102022002010818020101b90719071906060120200202201c020201fe01144a04033e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a5204033c01031c0402023c01031c0202030101b001c0201e040201b001e0020401c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c02011130019a0700,390)) else (if page<69 then (0xf06032704060306071808030204080902060e13170a07100701040708012805052d34a6042117030e070909011a02b1010b1f14050202140401a00c001e0240030102f0010220010302043c0301200103020838030102a20d130b0402029d01060e110635070120010302100202040c0202080830030101e0110806050429070101e00502170128060102ea2102023e0220030102041c030101fe01060e3405024001030208180301018b01c03f05040811070140010302100202080810030133ab02130d040120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe0105040830060101c5020c1418210601232001de01051a06040216200b0101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e070001fc0309080b050201fc03120a4405011c0440030101fc030c0c093f060102f0010220010304023e030133e8040739040101fc0303250402200103040838030101fc03121e040220010304100202020e0202080830030102b11c0308042c060103031e04031127070101ff120a202405014020019d0300,423) else (if page<70 then (0x40802010c1ad802020c1ad702023c0102380802020404020102b445020202cd010402c8010402c5010402c1010402bd010402b8380403040140010308020201a5040002bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c18080102cc010602bc0c041904060e070102b00c0305070c10190c0901010e09181908060301c0300107010605070101b70927090f050301c0300807030201a4070002be32f952030120023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c020208083003012f8502ea0203202020030140021e03014004020202021c030140100202020e0202040c020208081001a1040001e01f03020408300701029c030418050103081409020309080b03060b040d1c0a01018b01c31c2003060602018b01c03f0302040602018b01c03f060318060104111017030e06020703021c1703020c0802018b01c1023c040402cc020908101b090703018b01c33c03060503018b01c03f03051b02da060a20050501c0011f1f05050401c03f030204081001a00800,410) else (0x7d19d202037f19d1020340010310020603017d19d202037f19d102034001031004020201c0012f0107030401a9080001f0080703023c060101f0080721040201f00807031e050201f00f020501f80703021c20060101c0300f03020401a807001001020801020240020120200201380810030140010308040c0301400102100102300802020208020130100202300e02023801030808020231990103380103080602030101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a609050a1e0320070102ba0e0118061a09070102a3030e1028050302f506220304061b071904030711101b0d050302b30802022e0807070201b70a2f0b040301c0300803040301a6070034fb01015001010801020440020120010201f00c020301f8040320040101ff110709171c060118010114010101f8010611311206010e010102b00d23100c0501400102380801a50300,350)))) else (if page<74 then (if page<72 then (0x1f72eac039d03022f851a02c73c040202d90804020e0226070233b20103019d32970c0201ac050002b007030202084107012d34aa02032d34a81003022d34b00203080802025b34aa0f030334aa070803035b34b2020402be010502ab01070140050110010308023e03014519d202034719d1020310010308043c030101e5020809073006012d2f2d31cf01f80706032d32ab01f8010605032d32ab01f8030421060201ff03020c10050201f807140d2f050131d101f8070f12012e07012d34ba02032d34b8020310010308010334b1010502be010502b7010502ab0801200402021e0202041c020201f8070315040301ff03021318050202c007100c20050101f708062a0402040e11110805020c030507150c031808012e30c1028a02280f11070133b301024001020810020101fd070f040e200f070132ab01f807070812210702020e02016f31e0400302083802026f329002033010020233ab0104019d32900709040230080803012e308d02c91f04030c030c180419060201f10711010609171108025001a8070a07012f08080230bb02c91f120707060101f00f030207360601a90800,423) else (if page<73 then (0x1f00f0a1806050201f00f0c18041901b00700441a940202441a9302020e024003013c01011001030208380301100103022002020818200301300102551a820204571a814003033e021003010c010101ff050108040301fe010504053a060240010302080803013e0102301002020e0201af030001f00e010938050101f00e0121040201f00f020401fe010918200501019d3290040f04016f32c30c030101c03e0105040801ae07006f32d202010c044003013e010101fc0303150402100103040838030101fc030903152f060101f00f030618230601100103042002020818200301400102300102041002010e01013c010237199202053919910208360502301002020c04020101f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101f00c020401f9030321040201f00f020401fc03091820050102a1030a0334050202b30a17101010060133ab02080b0401339001026f32a30201ac0400,365) else (0x1fe0105012a1107070140010302040403014c0401fb030b0a26070309014001020802020102b007070a0e050402b007070a07070220080201f80705130a1f0101b7080003b1010101f806011130050101f8060121040201f807020401fe01111020050102b001070d2d0801b6070042010140010101fc03123804012501f8070315072707010a010140010204080201380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002c950020110023e03011004020202023c03011008020202060202040438030110200202021e0202041c02020818200301018731ca0203103010030140020e03014004020202020c030102060801b1040001f00f030204050201f00f060338050101f10608050537060101f00f03021c050201f00f061b04025b32b301f1020c09060301f00f0306040301f00f05030401ff030204040302aa010832b301f001020b01070218090201f00f050517050201060809010f0820080101ff05040118021d070101f00f062204027601f0060903061f070201f00f0302071c1901b00800,405))) else (if page<75 then (0x2f850102432eac03900301020240030130010102f001020401030220020201fc03110b0620060102f520080e04013c01023e02040301040201bb03006d01fc03030301fc0201212005014e0201fc01040d2b0701ba09003c0101020e300301021e02021010200301380802010401b902002501f807030202010732090101f80703020c30060101f80703021c050201f807061b04022d2f2d31cf01f80711070301f80705030401ff03020c040331d101f801060f0210070201f80711030d050203040e030c0406025b31cf01f801061106042d32fa01a907070a0e0220090101f90605130a1f060102b007070a0707041e080101f80711070c050201f807031e031d060101f80703022b050202b00703040809060301f10707080405060301f80714041805020b02a50703040810070302b70302020a0e11070231d101f807050a120f11080101ff0819030c080901b80800060240030101f80304030e31060108010302103003012d32ab01f80711050332ab01f80707080210070231d101f807110e0221070108010302200202101020030101ff140e0e12050101ff06020402040e2a04020106050913170a0701083802023e0208030101fe0105011b20060202040b10061a060201fe01051c07190701b70800,469) else (if page<76 then (0x1f0080403040120010310010308020201c504007e01e0100c030306070101e0100807030201c4070002023c0301020602020404380301020e0202040c0202080830030101ff040e030201fc0309092a0501021e0202041c020208180202101020030101fc030315091b060101fb04031e0402040e031017050101dd041e0504080d01c10800038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c0202081802021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a080101fe01141419050132a401fe01140a0d1601be080004023e0301380101020e300301021e2003013c04020140020201bd040001fc0303060830060101fc03030e0729060101fc0303011d050201fc03030618050201fc0309030401ff03060810050201ff040d030401ff0405080b0520070101fc031216040201fc0303190c1906011401eb0a0a0d03110c01bc0900,422) else (0x20010308020e030120010308040c030102ec092003020818020210100202100103080808030120010310020603012001031004020202020401c9040001f0080703021c060101d00d0502080514070101e0180703020c060101e0100f03020401c807001001020801020220020101ed12060a1805012001020801020210020110100202100802021e01030e02080301200103100404030110100202100e020218010308080202180103080103020602030101e01008060101c706001001020801020420020120010208010204100201181b02d129040201d31008080c050110100202100802021c01030c0408030101e00711030201e01008070401200103100206030110100202100c020218010308080202180103080103040404030101e0100c030201e018040301c50500,300))))) else (if page<83 then (if page<80 then (if page<78 then (0x1e0210030120010302040c03012001030208080301021e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c04200301100103040818030101fc03030e0b140601101002021c0410030120010304020e03012001030408080301041c020210100202100103040c04030101f00f05040118060220010310020201cd0400181b02d12e040101f00c030918050102a4030a070c14060101e01c0303060801cc070020010120010204010202100201101004030101f00c030301101002020c0103020202030101f00e020201fc020101cb040034d301032d34aa1003022d34b202032d34b002030808020234aa0708030302be010502ab01070120050110010308021e030110010308041c030101ff0305101805012d33ce200302101002021808020233d01f020302b70718030333e8010402af1107011001c90600,333) else (if page<79 then (0x20040202020204030133d018020302a40711070101d9060001f807030e1005015201ff050c010f01d8070006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d7030001f8060111100501040b040c0401d60600080102042002011e0101101002011801021c040803010601011c010218080202040402010201d5020002b4010502b0010502ac010502a504031110050102b118050604012d33f3020233ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c030110080202020602020404180301101010030103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f030204050201f00f06031801d006000e0220030110010302081801cf0400,322) else (0x601010c010208080202040402010201e5020034a40d01020b050134e601022d34bd02022d34bb02022d5c01b532fa0c05025b34b9020334b1010402be010402ba010402b7010402b3010402af010402ab08040201e4050002021c0301020602020404180301020e0202040c020208081001e104001c02ea020101ff030204081001e0070002041c030102080202040418030102100202040c0202080810030101f8060111070501021e0201df040001fe010504081001de070004021e0301020618030104100202020e100301041c04030120020201dd040001fc03030e1001dc060001e133ec020131a901022f85010203ab0103432eac02f0030102022003011801011c01021e020403011e01021c040202020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c100301081808030120020601d90400,341))) else (if page<81 then (0x404020108020201f5040035b5010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f302002d01b633d501f2040002020c03010206020204040801f1040002040c0301020802020404080301121ac60203121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed04003381010132d3010132960101019d31e6020131d0010104b630de02012d2ff602e003011001010801010401010201eb020034e901ea020008020e03010804020202020c0301080808030110020603011004020202020403015b34aa08030302b7010502a40701070101e9060006021003010c01010801020e020803010401010e010208080202060201e703005b34b6040301e60500080102041002010e01010801020c040801e50400,307) else (if page<82 then (0x1eb010101e7010101e302a1020035b8010101fa010101f6010101f1010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d020002900101028801010284010101ff010101fb0289020002020201fb040002020401f90400020404030102060201f7040004020601f50400,289) else (0x1c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d0010101cc010101c8010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001da010101d5010101d1010101cd010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef02a10200,278)))) else (if page<86 then (if page<84 then (0x1970101019302f1020001a9010101a5010101a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b9010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca02cb0200,280) else (if page<85 then (0x18f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c01010197010101940101018f038d020001a8010101a4010101a00101019c0101019701010193038902000197010101930101018f0101018b01010187010101830381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b02f10200,278) else (0x5e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a010101910101018e01010189010101860397020001a00101019c010101980101019303910200,258))) else (if page<87 then (0x5301015001014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015301014b03d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015e01015901015601015203cb02006701016401016001015c01015701015303c902006901016601016201015e01015901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501016103bf0200,214) else (if page<88 then (0x2d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501013101012e03ef02004301013f01013c01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005101014901014501014101013e03df0200,214) else (0x2b37ab02002b36ff02002b36fd02002b36d302002b36d102002b36cf0200018701015901012b36a3020002018702012b36a102002b35f702002b35f502005f35f202005901012b35c902005901012b35c702002b359d02002b359b020002bb0101029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd020003820101019b01012b33d1020001b301014301011533bb02001533a502002d33a302002b32f902002b32f702002d32c902002b2ff10200152df702001804e702002d2ff404cb03003504ca02002f01012701012301011f01011b048102003103ff0200,238)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676).symm
def seedValue (i : Nat) : Nat := bankIn (if i<5684 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<5684, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨273,0x6eaf4de0d8054028013208703881840a0048,40,0x12ae1b1448a87b90f2032143ff090d13d22ea45eb939b1c44410875d8e0f0b34506062515042a22587861909f921364ba46da8a751258044468f0a642c4a5884b0e801113a029a82c09633⟩,
⟨1434,0x34de2290b803a81b00cd06482a413208704001e40e2050,18,0x6588ccc19683b9c3ff1302106c369072a959a2ae058786da91df2c4a50e0b10961d⟩,
⟨273,0x3757a6f06c028013208703881840a0048,38,0xacd8da42ae24ccc76693e71c4a411c93b0ebb1c1e3904aa6059a23be044468f0a6415b0043c6da8011189451d4a8216332c4a50e0b10961d14ea27e42cc89d00b02426c9748a6a⟩,
⟨1434,0x3757a6fce889283320f907503a01b00a8050026410c0800388140050020,28,0xf564a382fd87bf0c36251040d86fe0de81c10a5496332c4a5884b0e89d02a825530af6954d1eae3d607ab0cb119723538aa4961e⟩,
⟨1434,0x1babd37e74449419907c83a81d00d8054028013208604001c40a0020,26,0x3f612b11a864a8c665061b0e721c883ae859a19723d60af695f61a9c57bcaa6954a2a925410b1996212c3a274084d92e9⟩,
⟨2660,0x4620c90580280122086,3,0x3d106a99543⟩,
⟨5684,0x35939d112506601f20ea06c03241500a004c82180e2031,26,0x44608fa27ce49cc97c12ef27644a909dd12941d8a57b8af40a64209c3acc75d8efa103620d84e8109b25d24d38b129438⟩,
⟨5685,0xce882a0116028,9,0x7b60d9a1efc3cb09440dfc3d587ac0f57⟩,
⟨4756,0xdd5e9bc3f010007c83601920b8038818408201d,23,0x31844b485ad1962323869f8a0027e850fc68412a225285478b19961e13f216849a71625189450e0b10961d⟩,
⟨3731,0x1a9dce889283801b00cc064028010007c83a81b00c905f02a0140099045822010007103680c005c020,23,0x1e183ce87b515b0251080886011d283a4c7ea914020943acc670962121364ba47ab8f581eac1cd8b1a89d0⟩,
⟨1434,0x6eaf4de0f906c02a014009903881840a0048,47,0x318434a06be04a409881580e930f8226643f907390b381cd83ae8cb12c6a32e46a9958a2af0550caf712940c3658d02cd148f29525410b19961e186427e42cc89d00b02426c9748a6a02224d3853a9625189450e0b10961d⟩,
⟨1849,0x1babd3789283320f906c03241700a904401c40c201d,19,0x49d89f38eda25de498494a15ed2ae05538aa6954c13a04ba49a71625189450e0b10961d⟩,
⟨3731,0x6eaf4de1a907c83601520a004c81c40c2048,33,0x88c11f44f9c93992f825de4ec89dd11e625283b14af615e32ae455c0ab689d0269c589462514382c42587475d904e1d661ce42c08f0514ea426c9748a6a⟩,
⟨5686,0x99c14e097,3,0x23d893b088c⟩,
⟨2026,0x6eaf4de24a0fe07b039c1cc0e407182000f907503601a80ca06482f016e0ac054829c132097047023010c08003881a80a0030,22,0x69f87fb0fd43dd064013f52736469083415042c6658189a7162528705884b0e8f05196258789f39636⟩,
⟨1434,0x3757a6f07c836014009903881840a0048,61,0x130b26663b9c77611ad27f635903f513e72c6c32e47ad0f401ef25668afb15d22b485630ad495911aa655b0a9b95ec2bd457a4af71294200446e09308836234c3b387668e932084411c8250eb31d761ce4782859a269c3128b1294382c4258746190a750b6216044fc89d021364ba45350111⟩,
⟨1849,0x1babd37e74449419906482a010c07903881840a001d,19,0x1fac69f93e713b416a83f9073b0e441d303b0963519723538aa48c4a2a0858cc4fc89d0⟩,
⟨1052,0xdebe9bf3a224a0cc03601920a8050026410c079038818406201d,33,0x32e05d03a7049290131934107065884502a7c255c7598d4e0d8a3be8b1a87b90f20206c3910836189451d4b0f16252c4258744fc859921364ba449609d0⟩,
⟨2026,0x6b273a219808e03601700a004c822010c06d02e016c0ac05402080b804001d,18,0x3da878612883d587ac0f571aa8582cb06053f0a800c9020902e808a02d9075985a1⟩,
⟨2027,0x6f5f53b9d112504001fa0d806482a0140099048021810005c02800e006002e014008003a008,25,0xb17211a18040e70ad80d8a0000189031103fe026410402c6074458346aa0d532c1e58d4381945b28ea52a4b1089d0⟩,
⟨1849,0x3757a6f06c02a014009903881840a0048,51,0x1af8626826204d01fac77d02b00fd41fbc2d50c9a17282de85d48cb11a7e1f044f48cb40c041f743ff061b08381ce46251475291e52a4a8215112c6633d8b0f0c3214ea27e42d085990b02426c9748111125834782cd16252c4258744e80a6a⟩,
⟨2027,0x1b23ce889283320f206c032415209904301e40e20680308170078031,42,0x9631205187e4ccc76c11ad114620089f38d640f5649d88be1186231a1e1884a0eda1d9c1ee43c8083619c227e44e8109b25d2477c6250f052a9c559cae915f62a9455c0aa60f571eac32e46a71549⟩,
⟨1559,0x3757a6f0cc836014009903881840a0048,53,0x44e082424a02ae89960c764f9c30b8d3f13d218083ee87fe0c361fac2d50b9616fe249464d0cb119723538aa49475295253aca8215112c66587861909f90b4216642c0909b25d204444960d1e0b34274053511df18945894a1c16212c3a3c1439c8a75⟩,
⟨1563,0xd37e7442380e805c02a414808804301e40e206102080c403a014,28,0x82416a82a00925128832683da8cb10f0c32e47ab0f581eae3538ab68ece0f721e4041b0c4a2c3c5894b10961d13f216842cc892c⟩,
⟨273,0x1babd37836014009903881840a0048,46,0x3f787ea0b5432685ca0b7a175232c43e089e9196818083ff061b208e114075986171e0a477c39c892c1a3c16680888c4a28ea52a4a8215112c665878b1294382c4258746190a7513f216842cc89d00b02426c9748a6a⟩,
⟨1434,0x69bc4940f907503601a00cd0648280132087,10,0xaa7159c1c9436906da934e2c4a50e0b10961d⟩,
⟨1559,0x3757a6fce889283320f906c03241700a804301c40c201d,10,0x30e8722252858d4af68d4e2a9a55242cc89d0⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨1434,0x3757a6f07c83601500a004c81c40c2048,47,0x7a00000c4d02481a28129026205601cd83ae8ef12c6a32e4acd02d21aa657b0af495ee25281874b1a06170b344d38625148f2c6633d8b1294382c4230c853a859913a0160484d92e914d42d5058b8b1d15b02b80088961d⟩,
⟨1559,0x1ac907803841b00cf06683241820a004c821c100079030814409c041,8,0x13d82c1c59e89db1894589484d8b54⟩,
⟨1563,0x6a7439017806c032411008704001e40ec07103501840a2038,16,0x125031e464713f4262c32887728b4518945894a1c162116a83a1858b8b1d⟩,
⟨1051,0x6f5f4df9d112503601920a8050026410e07903881840a201d,32,0x2a9c5670720861b132c1b6030105fb08361cec93b088c27ce185c06a0db5002252a4a888ce12c424ba44fc85a10b322c5c58e8ad815c0587449609d0⟩,
⟨1559,0x3757a6f0cc83601500a004c81c40c2048,33,0x108d13b634fc9f3861c0e761c883b096351a9c5538aa48ce125d227e42cc89d0162e2c7456c0ae0083634782cd16252c4258740888a6a0b0229d46191633⟩,
⟨1563,0x6b273759a30cc04701b00b8050026411006102d80f004001d,7,0x17185b20417172c2dfc2280eb3⟩,
⟨1849,0x69bf3a219808e03601a00cf06683241700a8050026411008604001e40c203c01c00a004001d,16,0xdb0255c492861b19445830778960b2b3835506a996350e063128b10961d⟩,
⟨1849,0x3757a6f06c02a014009904401c40c2048,55,0x3f547ab0f5722803a506a9958a2af041c8846936e13b634fc9f3861c0e761d8439c9042209441387598ebb28ea3384a1c109b25d22d5058b8b1d15b02b804cc86020838185c20d811114ea30c84960d1e0b345894b10961d0b3227e4a5496330b4227405350581⟩,
⟨2013,0x33a20a80480218050010,6,0x1d1160d1aa8583cb1a8703⟩,
⟨1051,0x1babd3783601500a004c81c40c2048,31,0x278859e869627ce094839d87610fba3be815807390838185c20d892c1a3c1668a4795112c665894b10961d186429d42c089f913a029a82010111⟩,
⟨273,0xdd5e9bc1b00a004c81c40c2048,50,0x5a40f581a3c4f9c6a992942c6c38949308ecd1d9c411c825104e1d663aecae415ed2bec57bcab9154e2b34566cacc15972b383bc478291df08362b6058b8ae0163a2d50088909b13f24ba44e80a6a0b0229d46250ce12c4a50e0b10961d⟩,
⟨1051,0xce882a00d6028,2,0x36c0957⟩,
⟨1052,0x34de0ea03881a80d2049,7,0x313454a8a9719ec5894b10961d⟩,
⟨1409,0xdd5e9bc3f010107c83a01b00c105c02000e206a0308124036005,33,0x43c01ac2e185c48b5e02d0293c0b90a8b0abc342c95214031910319c626817d1a7e350c97b92f829765494b198cf62c4a5884b0e8a7e1962587820e0c4a⟩,
⟨1434,0x3757a6f11603e41d00d806082e01600a004001c40d40610248100036005,6,0x96792a513701604af69589⟩,
⟨1559,0x6f5f4de07d03501a00ce06102d0140092005,12,0x87803585c30b8916bc05a05278172151652ecb10961d⟩,
⟨1849,0xdd5e9bf3a224b08083e41d20c105402000e206102480c4050005,24,0xd8a1ee82a9055d0abe185c3cf8c88031234fc6a192f725f05410a92963314fc14c48630cb12c3c107020d8c4a⟩,
⟨2026,0x1babd37892c3320f906c02a0140099044021c1000710308100062028,29,0x3cd07464f444b10d7b135c45244dc07390b34106c36e8703189430c8088909c0a62431800895492a9654ccaa515412a985624aa68836⟩,
⟨2027,0xdd5e9bc49610107c83a4182080038818409204001700b0052005,29,0x14a00b680afc4c3854c0aa415742af8617191005040c48d3f1a864bdc97c148f2a4a4318165053119622ce03a18a7e2a0858cc625161e⟩,
⟨2027,0x3757a6f12586641f20d806082c014009904001c40c204001700b0052005,25,0x1890c2e34fc5eb92cc135c45244dc07eb0b34427029890c62a965624aa68cb116701d0c53f01112a0858cc625161e⟩,
⟨2026,0xdd5e9bc49619907c83601500a004c822010e0800388184080031,23,0x5a013c0172151615483bc07eb16701c28386074300ae1fa841b14bb2a0858cc6190a7e022214c48630011⟩,
⟨2043,0x6eaf4de10107c830410007103501a00a0030,4,0xfd8350c97b92f8⟩,
⟨2522,0x3757b50d9187e02000f9074036017008003881a00a0030,5,0x7e818ce50fc95112a5⟩,
⟨2666,0x1babd37e7444961f807c83601700a804001c40c204902000c0050005,39,0x2af03ce92760d8a4a482a9055f25502a2ca018b1902e4350c6338b270f8c29746440c6918f827683fd86dd29765894b10961d0a624318658961e0fde1fc820e07e4189429f8a821633⟩,
⟨2026,0x6eaf4de24b0cc83e41b00a8050026411008704001c40c2040,34,0xcb07a00d621af83968194048c154813301240274015c53507f20fde10703f207ea1894523ca82163319ec30c853f011121384318165053100280044af6954d⟩,
⟨2823,0x92c33210007e83d01820b805b0290140094,7,0x40a093312cc22925528ac4954d⟩,
⟨2823,0x3757a6f12586641f20d805402801320810388184080005,56,0x1a54157c58c8a8b04d209e402b86dd160e31340bf816915b04dac5f7103320844e6c873118b262c31e093b140527ea4a48a0693b925504a8ca1f8d431a7e30c06178d48189452eca64163319ec5878b1296212c3a30c853f0111213814c4863154e2bec5528af6954d⟩,
⟨2888,0x3757a6fce8892c3320f906c02e01500a004802000e20610248100050005,19,0xe8c1e693d112c426f08a487390b3420d8535041b0dba1c0c62505312a9657b4ac4954d⟩,
⟨2027,0xdd5e9bc49619907c83601820a004c82000e206102000c4052005,4,0xfd61c283860836⟩,
⟨3658,0x6f5f4de24b04001c40c204901800a4010005,23,0x1e800cb06b10d7c1cb42a90194048c099809d07f20fde523c67b10c6059414c400a012416701d0c53f1504⟩,
⟨2026,0x1babd37892c3320f906c02a014009904381c40c2040,18,0x4b189cb07461de03f583d70e1439285a40dae05601fa858396331864044484e0011⟩,
⟨2027,0xda86bdb59217e07c83dc10007f03d018408e03e,9,0x13b6172232005cb8a5d131026286859625⟩,
⟨2823,0xbf02000fe07a038819c08e03e,3,0x262852f0c88⟩,
⟨2888,0x6bdb59221d07b036018c09904381fc0c205f,5,0x105d1c442e445cb8bf8⟩,
⟨2027,0x1bd7da86bdb59221d07c83801b009904382000fe07a03081680b0050024811c08203e01e00c8062024,13,0xb5e14b604803218988166c18c05a407eb29d654940088a5f⟩,
⟨373,0x3757a6f12586641f20d8054028013208804381c40c2031,44,0x2ea510c6a187eb00ac09e469f816802e605c85e40a8b12c415482aa884d0aa225284b086c50f721e40a5d96212c3a29f829890c6189055244fc87031962587820e041b02881fa8a479633002230c80888c4a⟩,
⟨2027,0x1babce884041f20a804001c40d006502800e8060028,10,0x3e48d430d8a510c3d007e80fde1fc8a821633⟩,
⟨2027,0x6eaf6479d108083e41d40a804001c80e206802800e8060028,14,0x69f87a428861b146a187c6191031343f5841b0fde1fc8a821633⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨2027,0x1babd37e74449610107c82a00e20610248104060005,38,0x3f38b1928862af069f87e2111805cc0b9089417902a2c3e789620aa415542a8894a0fd652a4a5d950419ec5894b10961d14fc14c486309f914481c0c20e041b0288523cb198c4a⟩,
⟨3731,0x37afb50d37e7441f20e905401f40e206f03680e8050005,4,0xd8a1f183d20189⟩,
⟨3731,0xdd5e9bf3a22300fe07e02000f907503a41b00a804d82640e206f03680e8050005,29,0x136b2066410856c139b0f3a4ee43628d430f8c322098b0c8027ea502095410e6287e34fc74996332c4a5884b0e909c1962106cb0f0cca⟩,
⟨2027,0x1babd37e7444962300fe07e01f20d805402640e20610248104060005,34,0xa040c80255029740bc817217902a2c4b105521d2627683f587f20fde52eca8216252c42587453f109c0a6243184fc87031962587820e041b0288523cb198c4a⟩,
⟨373,0xdd5e9bc49619907c83601500a004c821c0e2061,22,0x1d189631b5c1de00ba879007d41fac381814414481fa8af695f62a9c5534aa5148f2c6630c80888011⟩,
⟨1409,0x6eaf4df9d112584041f20d805e02e01500a004001c40c204902000c4050005,30,0x4c389990aba157c4db86171910562862695ee02fa160469f8d430e724bdc97c15252c6633d8b1296212c3a29f829886dd0838106c6250836⟩,
⟨1849,0x3757a6f0fe04001d80db04d81a80d00670308140092005,5,0xd3f0c2e43985eb9633⟩,
⟨1409,0x6eaf4de24b07c83601500a004c821c1000710308100062028,52,0x2d409dc5af0a8b0abc32201580d431d764ee47110b9f1c9c1ce464014052810342c9540e492bec57acac315872b0a26e02c0883629765494b19962528705884b0e8a7e0a624318008904e2094383c0ba909c0dba32c4b0f041c083630c80888c4a⟩,
⟨2026,0xdebe9bf3759a312588c439c19806c02e81700a004c824011008704001c40d4068030814007c030,25,0x7ed161a0ea493b05c621c8439c87083a31c42389c6eb0e20093a362c7618ebb189451f0b10961d218c33403f91504⟩,
⟨1409,0x3757a6f12583e41b00a8050026410e0800388184080028,53,0xd430f9244a836290c70aa42f5c545826c05601fa83d30f32029a48a44cc8f1b229445248a195a92b145550af495ee0ff61fc853505810838106c36e87031894516ca82163319ec5894b10961d186429f808885311e9e4318008904a2080383c0ba909c⟩,
⟨2026,0x1a6f12585201a809904b821c0d40680308140092008,14,0xb4017204f42a2c8738bd724ec4e6c7108e222c4258748630011⟩,
⟨2027,0x34de14803501a00c205a0280124010005,4,0x2d009e00b90a8b⟩,
⟨1409,0x1babd37892c1f20d8054028013208704001c40c2040,24,0xe3a2f602a907eb074636b875d87ea07ae2ce0725074300ae1604a5d95042c6629f80888531218c00447268175⟩,
⟨1849,0x1babd37870433010007f83e41b00a004d826410e06a03401840a0049,23,0x1ce49cd8c80280a4ee4a0412a81c9257d8af595862b0e5894b10961d002239348270e0f213832c4625161e⟩,
⟨2666,0xd37e5d849614808003f41e80d406082f01740b104c825c10e06a03401840a0049,16,0x2bea3c6c96383a321c6439c029139b0fd4388862516212c3a3d3c8630011⟩,
⟨2666,0x1babd37892c1f20d805402801320870388184080028,42,0x2e3054c029a1fac6d702b01d7629a8874912a106c45288a491430e72107020d86dd0e063128a2d94bb2c6630c853f01110a6243180088e4d209c41288200e0f02ea42706a40d3f185e350c6180581⟩,
⟨1849,0x3757a6f12586602000ff07c836014009904381a80d00610280124080008,32,0x13344524863913320ba5550af515e92bdc4aa09dc939b1b742e585bf8bd71d761ce43f587ea297658cca1c16212c3a43180088e4d209c4100707909c⟩,
⟨1409,0xdd5e9bc4960f906c02a014009904381c40c2040,44,0x21cc4e6ca0293b928104aa072495f62bd65618ac389b8106c1fb84cf8cb419661ce43a1805714d4350c69f8c30185e35202c095042c665878b1296212c3a30c853f0111218c0044726904e2094383c0ba909c⟩,
⟨1849,0x35939d1cdd092c3300d806a02a014009904381c4082031,11,0x3aec7110dae27360e8c4b109630ef01e401f50a24⟩,
⟨2026,0x37afa6fcdd092c1a809904b821c0e206a0308124082030,29,0xada16321f8859301720c6e1fb4545854e21ce2f5c93b139b1c423888a5d94eb2c42587429890c6189000443f909f914fc541020e0c4a⟩,
⟨373,0x6eaf4de24b07c83601500a004c821c0e2061,29,0x3a307862f6031d07eb1b5c0ac075d87ea0e72107020d8703028827e42c08e4d02ea0044625148f297653acb1996212c3a30c853f0111⟩,
⟨1409,0x69bf3a397712586602900d805c02a01400990388184092028,24,0x14682d7862681ee03de000013c027d0fd62a2c158041c17b03b0c20d8703189433d8b1296212c3a29f81650531⟩,
⟨1849,0x1babd37892c1f20d805402801320710350184080005,41,0x100d128826f08a482671a98272c38e856917b015302a905ac172c2dfc5eb87eb18945884b0e8aa514fc14c46a8152c2b0a0a9c3a185812c163550aa48d4e02ea3d3c863109c186452ecb198111⟩,
⟨2026,0x19d1cbb892c44817007c83a814007103581a00a0040,11,0x26f041b0d48257c4f443f7099f1670330065a0cb3⟩,
⟨2666,0x34de14803501a00c205a0280124010007,13,0xa3416bc31340f701ef04f009f45458c4a19ec5894b10961d⟩,
⟨615,0x6eaf4de24b07c83601500a004c81c40c2040,46,0x80689b6128845246a60267139615a438e8bd80a9815482d60b9616fe2f5c53500000e721fa862515042c4258745528a7e059414c46a8152c2b0a0a9c3a185812c163550aa48d4e02ea3d3c863109c186452ecb198111⟩,
⟨373,0x3757a6f12583e41b00a805002640e2061,22,0x13307d90e6c1c881338743054e1604b0595491aa835380ba8f4f218c523ca5d95042c6630c8088909c⟩,
⟨615,0x3757a6f12504041f2071030812407803b,17,0x89d111834fc6a193e725ee4be04ec0c4a19c233d8b1296212c3a4ba44fc89d0⟩,
⟨1385,0x3757af6d37892833210007c83601740b805802800e206a0308160092005,31,0x4b8495892c9228050149fa92cc281034fc95292a802e605e4b0f16252c42587497495ef2a9257d8aa515ed2b1255340b9041c189452ecb198a7e⟩,
⟨1385,0xdd5e9bc49419908003e41b00ba058028013208703881a80c205a,35,0x4f4095892c9259834fc30b8c80280a4fd4a0412a52550062c5e40569151658ccb1296212c3a29f884e12e9002232c4b0f041c02223128af795492bec5528af6954d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨1849,0xdd5ed4353a19908003f01f20d804c81c40c205b024810407c03c01d80c4040005,33,0x103302ec41089cd929e1a86254041d082e10a04c58951140317ba27e06338954179618780be8d3f2a3c5494b1996252c4229f884e09f92a9c57b4aa68bd7⟩,
⟨1385,0xdd5e9bc3320f906c02a014009904381c40c2031,46,0x97092b1259250149fa940822804a9497612cc287e1ce42b4826712c21b1440a864710221ee43c808362c4a5884b0e909c25d232c420d81440022523cb19811113a005d46190c4a2c3c57bcaa495f62a9457b4ac4954d⟩,
⟨1385,0x6eaf4de19907c83601500a004c821c0e2061,51,0x5d85d793e72066410893b139b25244ee45eb92a815164c58a0181721a86319c52e8c8818d231f04ed07fb0fb01f702b495ed2a9c5534a5d95042c4a5884b0e8a7e21384ba44fc8cb12c3c107020d81440022523cb1989d002ea30c80888c4a⟩,
⟨1849,0xdebe6e813c09c03f818407c02000d005802800c,7,0x17b422b05c60b1a0b7ca3a947c⟩,
⟨1849,0x1bd7d37e6e813c09c04001fc0e206a030816808e03e01e00ec07002000b0050018005,16,0x1310296852d8b5e02a0313458385500aaa1ce4625152519ec5894b10961d⟩,
⟨1559,0x1bd7d3781f40e206a0308168092005,10,0x626861702fa33d8b1296212c3a29f820e0c4a⟩,
⟨1849,0x3757a6fcffe6e849419807c83601600a004c821c0e206a030816807c03c01d80e005c020,52,0x108a11ac3d58d0b24624aa08a015eb2b1457dcafd12c727964f4069f86171a861ce49f39276273638847100e22093a3aec02782b002e41fac545949c297658ccb10961d14fc4ba44fc89d0002210706250e4d08a0413882510401c1e42701338111⟩,
⟨1849,0x6eaf4de0f906c02a014009904381c40c2031,40,0xb5410482a0058b074636b85b18b9616fe1ce43628815100a191c40887b90f200fa841b14752c4258749748704083630c8b07870302880044a479633022227400ba84502080383c2b4909c⟩,
⟨2011,0x3757a6f12506601f20d8050026410e07103501840b4030,46,0x63e0e492bd657dc961936d27ce4e6c93b0e2215b01f6c75d8a5d0fc434fc15801720c2e1fac54594bb2c4a5884b0e801119625878726904e2094383c84e07dc0ff64ba44fc8a7e19941f604e8041c02223128a821633⟩,
⟨2026,0x6c8f3a20ea05401fc0e407103781b4074028,6,0x3d00c4d0d8a32203e4841b⟩,
⟨3658,0x49410007f83e41e80d806b83181780b80590298140096,15,0x416050e127622824f9c9d9905d2b1455f8af495ee25504ee44e812e9⟩,
⟨1385,0x3757a6f07c83601500a004c821c0e2061,56,0x256257d8af795ea2bd24aa09db096119001fa864407ec1a8639286dd0db61c442d8c9cd8b9616fe2f5c3ed8cca0ff61f603ee0739209441388240e4d1c1e15a420e0cb1083605100088c4a291e5410b198cf62c3c5894b10961d186429f8088909c25d227e44e80175⟩,
⟨1849,0xdd5e9bf3499770fe07e033010007c83601820a004c81c40d406102d0104062005,30,0x9630bee280a0bb0a04058b254a410097612cc287e3acc69f804f00a60ac030b87eb28ea52ecb19961e2c4a5884b0e8a7e213810700888c4a⟩,
⟨1563,0x35939bacbb86602380d805c0280132088030816c078020,6,0x2c590400c363accb07960c⟩,
⟨3731,0x37afa6f0fc04001f20d805c01fc0e206a030816c09204101f00ec062005,18,0x684017c255031346858c88105c26204a80955179a3128a928cf62c4a5884b0e89f9⟩,
⟨374,0x3757a6f12508a03f010007f83e41e80ea06c026410007102d8140092005,20,0x2ec2fb881893e7262c410893b13f527364a48a0693b925505878b128bd725465884b0e909c⟩,
⟨1849,0x6eaf4df9a4cbb89284501fc0fc06601f20d805002640e206a03080ec062005,25,0x17d18ce34fca01943f02ec350c74987392c665894b10961d14fc42704fc8cb11894587840a8267102227409748111⟩,
⟨3731,0x2000f906c03041600a004c8228110086,22,0x89512731ac041e0a04107c22804a94954104a209c3acc75d909c2bd057b86a995492b0a3538aa28d4f⟩,
⟨4237,0x3757a6f0fc03e41b00c103f81c40d406102d810407c03b,19,0x34fc4f892ec189a342c644098812a025545e68c4a2a3c5494b198cf62c4a5884b0e89f9⟩,
⟨4756,0x1babcd265dc1820bd040016c07c03b,6,0x2d0058b1a7e43fc9661633⟩,
⟨1849,0x6eaf4de0f906c02a01400990388184062028,56,0x8ac07702f585480f561718918912a2506450094a0d43211a29a81580e9300001ce413382ce0d8a205432388110f721e4041b147c297658cc53f109c25d227e44e801750e08583c3818d510838106c0888c4a2bdc57e86a995492b0a3538b06160b1aa858d46190569⟩,
⟨374,0x1babd3789284501f808003fc1f20f406c02640e2068030812408c005,9,0xa8b02ec05c862514bb2c6629f84fc89d0⟩,
⟨3731,0x6b273a211c08003fc1f20ee06f03601ac0cf06082d81500a004c82180c204902080a0012004,33,0x7dd1f6e07107d4000021ce0b1c2cc92d60b164e6c50e1040208411406b00e931d663aec158109c2c1e1c0cb000d532a923538aae15451a9e582c6aa1635⟩,
⟨374,0x3757a6f07c83601500a004c81c40c2028,71,0x3edc6b00d4c161e40807598c3920842d9c5420a8704d83a4c0bb137f27ce49d86b3129227724aa0a018b171a86319c5938a5d191032386348c7c13b433403fd87d80fb81ce4aa295492a5857b8ad715962b2010706588d511a9e35386a9841b2c6a3128a3a95042c6633d8b0f16252c4258746190aa514fc044484e12e913f227400ba8569⟩,
⟨1849,0xdebe9bc1b00b805002640e206102c0124082029,28,0x58e16642c5904008a03accb05960f2a920ac016982d405a409b015c8c4a28ea33d8b1296212c3a1c8839b0b380e8629f84fc9504⟩,
⟨3129,0x3757b50d9186642000f906c030417008003881b40a004901c00c0052004,13,0x1e818f809884ed0284000057b4169154d2a92523cb198743⟩,
⟨3731,0x1babda86b243f019808003e41b40d8060828013208003881bc0da06802800e0060029,18,0x9cd904220f83acc75d92a80560500c1310c670d7c31a463e09da291e58ccb12909c⟩,
⟨373,0x1babd3783e41b00a805002640e2061,43,0x31340f4068a04c40968142000105a4354caf495ee1d2630e45eb8a8b0e7232c43fd87d80fb82ce00a207360e441d0c0bb056913f24ba44e8017521383128a4795042c6633d8b0f16252c42587453f0111⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨374,0x674449619907f03d81e40ec075033417e0bc05c02c01500a004c821c08003a01b00b0050010,11,0x44981ca88880f94251036287030e081b7486e10c6⟩,
⟨374,0xdd5eb273a224b0cc83f41ec0ec06e036019a0c605c02c01500a004c822010006e030816808003601600a0038010,22,0x5a40987179015544b101761332350c8a20d912b120e0caa6954918945494b1994380a621c0c96606dd⟩,
⟨374,0x6eaf4de24b06c02a01400990388184062005,68,0x1288258895d8934273638847110d542c163aec2c081760f2220b866505a7030c2e1c5f7017c16bc15646268d3f00a40ac052d8a5e02d0297c30b87eb02e452ec67b0c3211b833846250d0b174454447a790c60e061d304998935125824942ad8c480a6253ac5490b3814fc5410b198a9d022230b868f01752c4a5884b0e8836⟩,
⟨1385,0x34df9d112585201b00b805402801320710308124050004,8,0xb025524b058d62002400447a790c6⟩,
⟨1849,0x67443320f807b03c01dc0e706403181500a004c81e407203601600a0038010,16,0x2426251036687bf111224d03d58e711ce046608da95ce07065530aa48704⟩,
⟨374,0x1babd37892c1b00a805002640e2061,68,0x1288258895d8934273638847110d542c163aec2c087390b4e2e1c3d00cd016bc15646400c4d0fde1ff802902b014b629780b40a5f02ec1fac0b90569126a24cc38189250e98156c7a78c48218c14c4a5d94eb19ec30c855288dc19c232c459c0a7e2a083128b0f0d0b17442a48a889633153a04446170d1e02ea5894b10961d⟩,
⟨373,0xdd5e9bc1b00a805002640e2061,38,0x30d95492c16353800902b02c6a1c0c13e89250c8e204439100112136274449607da02b84ba44e8017616702a4854e8c2e1a3c05d4a3a94bb2a0858ccb1296212c3a30c853f0111⟩,
⟨374,0xdd5e9bc49619906c02801320710350184062005,70,0x2aa8d2812882220a2210dd21ce1e1896312c522f446188c68ecc0f2233285f70e6c02f815646400c4d1a7e24cc52d8a5e02d0185c49288661a1605c82ad88dc17442a486170cae1b3c36d0ab815f61ac457bcaa6154a2a9252eca7595112c66338467b162528705884b0e8c3214fc42580ba8cb12c3c10700888c4a106c14c48630c48⟩,
⟨1385,0x3757a6f0cc03601600a004d826410e07803881a80c2005,62,0x5868b1716522ce4665140b258a49cc6a18d3f2882185c6a411e621c643908738bd71ba24380afd15ee2bd056b871e95702adc55b47108e251bac38887138f261b3c3aec8201047209441388240e4d1b68383ca82163314fc4258658961e083804447a78d1e195c58940ba8c4a19ec50e0b10961d⟩,
⟨1409,0x1a80cc03a01b00b00548280132088,4,0x208e3b387599096⟩,
⟨1434,0x3757a6fcdd88b01f20e806c02e01600a004001c40d40610248100036005,2,0x2cd09cb⟩,
⟨1849,0x19bb0388104074031,3,0x1db83dc8790⟩,
⟨1385,0xdd5e9bc4960d805002640f00710350184062005,37,0xd481e4616684e587390aa42f603f582b00b02582cac2956d1aa835486b10569195c3478a5d963319ec5894a1c16212c3a29f884b01750838044462508360a623d3c8630176⟩,
⟨1434,0xd6483f41e80ec07383701a80bc05802a414809b04c825c110087,9,0x12c52bec439cab7139b1d9838887361096⟩,
⟨374,0x6eaf4de24b06c02801320710350184062005,56,0x235c3b302c0956d1ac41668823904a209c33285f70eb31d762e1c0be05591a7e0ac05af0c80189a24cc0b406170fd6296c52f091102e4156c5d10a92185c15a40bb1418297653aca88963319ec5894b10961d14fc42580ba8cb12c3c10700888c4a106c14c48630c48⟩,
⟨1385,0x6eaf4de24b06c028013207803881a80c2031,49,0x76e0f481ee85ee8d3f1a864bdc6a412f81e46272c39c85520ab815742af8bd814d40ac02c08cae1a3c52eca92963319ec5894a1c16212c3a29f80ba841c0222312841b0000059414c4b0580121e9e5524ab695851ac400440bb10c6⟩,
⟨374,0x3757a6f125836014009903881a80c2031,51,0x35908d411ae20e83b304db89cb208e41282c08ec31d663aec158092c14d424442ad8a92185c15a4ab415852ada5524b058d4f1ac40048000001102ec3d3c1650c48218c14c4a0c14bb29d658ccb1296212c3a29f884b0175083804446250836⟩,
⟨1385,0x3757a6f0cc83601820b005481e00e206a0308168092005,22,0x97b8ede1a7e0ac030b87eb297658cc53f041c1a3c32b8b128c4a19ec50e0b10961d2ae05530af6954d⟩,
⟨1385,0x1babd37e74449419906c02c015207803881a80c205a02480f005c02c,33,0x94404ce1ed476f078605603d587ac0f5714d4353800000110ad257b4ab802d22a9a5530aa494bb2c6629f820e12e91a3c32b8b128c4a19ec50e0b10961d⟩,
⟨1434,0xdd5e9bc1b00a004c81e00e206a0308168062005,34,0xaf611e72ae04bdc2c08d3f0560185c3f594bb2c6629f8658961e083834786571625189433d8a1c16212c3a15a440892e90f721e404e80176106c05d40888c32⟩,
⟨2888,0x3300e806c02c01520a004c804000c004,10,0x1d10ef92c1a1604b07956d05a80b480010000⟩,
⟨1385,0x6eaf4de0d805002640f007103501840b4031,45,0x9440f6a099c3c312a51eac3d607ab95ec1a9c55c0ab6904e0b023acc1580a6a169000442cd0569297658cc6190a7e212c1070088883607d41e403dc881125d227400bb0d1e195c58940ba8c4a19ec50e0b10961d⟩,
⟨1434,0xda86c8c3500e805802a4132087,3,0x36786da1096⟩,
⟨615,0xdd5e9bf3a224a0cc83e41d00d805802a413207103501840b604901f00f005c02c,26,0x6a192a3211a099c4a207b50f0c3d587ac0f571a9c1668af695702a9a5530aa496252c42587484b0cb1189458784e812e9⟩,
⟨2888,0x1ac90cc03601520a004c821c0ac054,3,0x2d8c6da1096⟩,
⟨3129,0x6d435921980b003e41d00d806082c01520a004c82200e206102d8124082020,14,0x32009d824ec4a7c5b2858119c25894a1c109613f22f5c5bf8b96⟩,
⟨2225,0x1babd378928202071030816c092031,15,0x22c4446082427ce2760a75963319c25894b10961d14fc4ba44fc89d0⟩,
⟨3473,0x35921f808003e41d40e806d03601700a9,4,0x27364eac8f212a5⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨615,0x3757a6f06c028013207803881a80c2031,71,0x44a82e30d4308ac12744aa8bce2040149c2280448082445002a0129412881ed4b0787860b543d747ab0f581eae12906a9958a2ab457b86c888b12c180e8c77c8c391690099c5cb0b7f17ae15a46570d1e0a3651d4a3e14eb2c6633d8b1294382c4258746190111212c05d46588c4a2c3c20d84fc83ea0f201ee440a88110c8e4ba44e80176⟩,
⟨1385,0x19908003fc1cc0c105e02e01600a90520280110086,12,0x250635908a00ecc1eae5624ab80d4e2ace5534aa61549⟩,
⟨348,0x1babd37836014009903881a80c2031,59,0x1e183d58f561eae3550b05861b0ed42d942b48d4322f80ac09660c8d191c2e585bf8c6704fa00444f60ba2122a24944850816116027440ae0a9204ce191c40888050f721e404fc92e913a005d841b147529765444b198ce12c4a5884b0e8c3214fc42580ba8cb12c3c10700888c4a⟩,
⟨374,0x3757a6f12586641b00b805481e00e206a0308168092030,60,0xb0653785c38b360a860afc9cd8bf40aaa439c55e0ada24ec4a3c9db07a01900313458c87c914ba1f9c6a187e20fe41fbca218d482548479ca1f8d3f02e4185c00895ed1ac45534aa494bb29d65410b198a7e1962587820e0d1e195c58946250cf628705884b0e90c618900b282988a8b⟩,
⟨615,0x1babd3786601b00a004d826410e07803881a80c205a,48,0xfde33286a412c51ba257d8ab8156e2ada438c8738ecd273638946eb0e2214be34fc75d9040208e4128827104802e4185c7268db41c1e0044a5d95042c6629f884b041c02b83478657162502ea312867b14382c4258745458111⟩,
⟨1385,0xfc06a034c19807c83a01b00a90500264110086,12,0x1ac846988d810751d9a4a90823904e0b023acc75d9096⟩,
⟨374,0x6eaf4de24b06c028013207803881a80c205a,32,0x29a83f582b00ad255a0af4956d1a9e35881338176297658cc53f1096083804440ae0d1e195c58940ba8c4a19ec50e0b10961d059414c47a790c6⟩,
⟨615,0x6eaf4de10107c83a80e206a034014006002f,14,0x3f41443189a350c3e307c919ec5894b10961d0fe43520a821633⟩,
⟨3129,0x1b50d91e7443500e806002e015208804381c40da05602a010007402e,9,0x117c18ce3b343d006d10ed824e04cd0769⟩,
⟨3731,0x19ba12588741620a9030816c082021,10,0x7990fff1ffc0e8c3288bd618943d3c86303c3⟩,
⟨615,0xdd5e9bf3a224b0cc836015209903c01c40d4068030816c0a0030,45,0xd431910510c6268d3f0f401e903b70e931872099c31d07f20fde1fec6a40d910b3436d0af695701ac45534aa6154929d65410b1990961962587868f0cae2c4a312867b14382c4258745eb8b7f172c15488630531⟩,
⟨374,0x3757a6f125836014009903c01c40d4061,49,0x5c72c1a43d01d10384078618e84e58ef90ff635205ec05691b22582cab415e92ada35506a78d621690099c2a605ac172c2dfc5eb81761e9e431829894eb2c6630c853f1096083804440ae0d1e195c58940ba8c4a19ec50e0b10961d⟩,
⟨615,0x3757a6f0fe04001e80ec05e01c40d406102d012407802000e8050012005,8,0x17dc4b181738d3f009e185ca3a9633⟩,
⟨615,0x3757a6f06c028013207803881a80c205a,63,0x319c8b70a43148e28940e4800004ce168425210472094413822803a31d661bd033682960560353813607db1516146ca5d8c320ed233283ec15042c6657b0aa715432ab457b816915e92bec57a84ed07fb25d21070658961e02b832b86250cf6287027e44e80176212c05d468f0a7e02225894b10961d⟩,
⟨2011,0x6eaf4de24a0fe07e81fc0f907602e810007103501a00a0030,4,0xfd84ac46a192e9⟩,
⟨2916,0x35921fe0d4066032c10007f83b81d00d806082a414009904401580a8041,11,0x4b5483e107b1ac028705b20b650b023aec84b0b48⟩,
⟨3129,0xda86c8c4941fe0fd04001fe0f907703681b00ba05b82c01520a0,7,0x349c69912d822764a4894192e9⟩,
⟨3731,0x33fe14005d02d815c08002080c005c020,4,0xbf625103d587b5⟩,
⟨2549,0x3757a6f0fe07382000ff07c83b01c20ca06082380e206f030817008202f,14,0x61f8b13258c4b30a1f937f13ea2c5c3e307c4189458744fc8cd0⟩,
⟨2549,0x6eaf4df9d112507f039c10007f83e41940ba05b02b815808e03881bc0da06102d8164060020,22,0x9b712c6259850fc56c0d3f0f3a1e903c30e9313ea2ebc3201276295253acb19961d25d227e44e80cca⟩,
⟨374,0x1babd37836014009903c01c40d4061,71,0x18ec6228bee258c50fc6938d3217f0286c96c12d518724a4894189f504d80ac05b207db0cda3d687a00f561eb03d5c6a70b48172c2dfc5eb82672bec57ecaf795a92a9055c8aa715ea2bd257b84ed0cca19a01fec3ec07dc13f24ba44e80176195c3478a7595042c6633d8b1294382c4258746190a7e212c05d4658961e08380444625015c⟩,
⟨394,0x6f5f4de24b07501fc0f207703881bc0d4005,2,0x667018a⟩,
⟨615,0x69bc4cc24b0b803e81d408003881bc0d4068028013008e030,4,0x1632296056d07ed⟩,
⟨348,0xdd5e9bc1b00a004c81c40d4061,48,0x26ec2af052c0d31035a099ca59150810b4350c0c5000014b607245128a430fca1fa01650c4d0a62223064489d004d823705d107ef0ffc1f685490c2e02ec057020e0c4a29765410a88963319c233d8b0f16252c42587453f0111⟩,
⟨374,0xdd5e9bc49610107c830410006b0308140092040,28,0x293c51a82da05320a8c235c31b898417de16b45cb8a87172c350c5ed8b8a1a7e4be097b94eb2a4a58cc4ab87c8196832d82988c48⟩,
⟨2011,0xdd5e9bf3a224b07c83601600a9050026410006b0308140092040,15,0x35886da15851d223c8c0bb099f197243188fa1625189450e0b10961d⟩,
⟨2029,0x1ac90d403a81d00b805802a4110087,7,0x4fd0736117c1daa3994b129438⟩,
⟨2549,0x353a24b07c83a81b00b005482801320870358140092010,23,0x5a41840ad8065c3a987b00dd607463aec9e8954d2a8438f4ab887ed1b68004484b0cc023e85894a1c1621⟩,
⟨2549,0x353a24b07c83a81b00b0054828013208a0358140092010,16,0x1df216041d1156d2a9235506b109f52c1a583c66010c623e85894a1c1621⟩,
⟨2011,0x3757a6f12583e41b00a004c81c40c2031,27,0x4a8caf70d431e4830c06a407db07d00fd44fa91f418945410b19962528705884b0e8a7e022242580ba8957197205706190836⟩,
⟨2549,0x2e007903881ac0c2049,4,0x16702a746170a7e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨2225,0x1babd3789282020710358184092031,20,0x116822305af13e725f022c45c109d82a4a338468f09f52a0858ccb1296212c3a4ba44fc89d0⟩,
⟨2916,0x6b2449421d08003e41d40d805802a413208a,10,0x6cc13f42ae03b746d08db41a9c47d0b129438⟩,
⟨2011,0xdd5e9bc1b00a004c81c40c2031,32,0x744355077c8e4f0b0257a4ab6954916c822c41f509d00fb620d865c8c322c1a583c66011f41a3c27d40ae01112a0858cc0ba9625189450e0b10961d⟩,
⟨273,0x6eaf4de0d805002640e2061,35,0x251036511491e485628af712a31a8630c06a4099f13a01f903ec87db23e834784fa8cb90f901e8c4ab815c212c1da40ba811118945410b19962528705884b0e8c32⟩,
⟨348,0x1bd7da869bf3a226612588741f40c905b825812208804381fc0f207703881840b4005,18,0x6ea937603602b687388e8a15c832005af0c8d173c061064d16252c4258745a38014⟩,
⟨373,0x3757b50d37892c43a10107d03241820b805b82c0140099048821c0e206102d010006c005,25,0x126c136e21ec43392d91a860570abc8c321e0c22306858ba219342ef4a889633185c347885401112c4a5884b0e8e21⟩,
⟨388,0x34859d1133092c4380fa06482e016e0b00540280132091044021c080028,15,0x3e0837f0dc4245840444db936220944dd86c48d7f2b0a5524a9f06dd⟩,
⟨348,0x6eaf6a1a6f125836c1920a805002640e206101c80d8062028,44,0x25064b5c6a1817502b857ec0c20e2112680e8c0090d5412880f34b05896227a21b743818c32106c3d3c7830bd72576439c87210c6111824d44960d0b174432685de95112c6630b868f10a802225894b10961d⟩,
⟨373,0x3757a6f12584041fc0fa07c03a81c00dc06483041740b805802a414009e04c822010e08003b81c40d4050,38,0x6c81115258a48d06650e7a167232008a212cc031432349f30d432a0858cc6708c9a1a3c342cafd16051e583d3c86300112afe55b4ac415701b3c477ca1c16252c425874658961e⟩,
⟨373,0xdd5e9bf3a224b08083e01d40e006d83241820b805802a414009904402000ee0710350140080036,43,0x25104b1076b0f941e143cf92141e74222466809b71c644b5069f92d925f205d4a8216332576439c87210e31934347868596001e583d3cab695882ae03678658961e1a92477cb1294382c4258748631138⟩,
⟨373,0x6eaf4df9d112584041f00ea070036c1920b805802a414009904402000ee0710350140080036,27,0x48009168e3210ca221c49c096213964b940ba8ce12c264aec6858d4923be5894a1c16212c3a44e0b028f2c196258787a790c6⟩,
⟨388,0x6eaf6a1b230ff04001f40ee06f03241700b0054821c0f2077,6,0x6468d4319004f7473d0d0b⟩,
⟨348,0x3757a6f12582801320710350184090031,63,0x219479908870f9424e03b609620f22272c59c89a819a006100ba95882ae055b4b000d9e1a923cb08ef815c1a162d1c4960935174422303a98925193423706170d1e21c8439c89c12bb17ae42a07830a7214ea5410a88963319c25894a1c16212c3a584c6190bbd022220d86240f4f218c32c4625161e⟩,
⟨373,0x3757a6fce8892c2020f905401c40d406102d0124080005,11,0x4bdc36e8d3f054e185c3f594bb2c6629f820e0c4a⟩,
⟨388,0x69bc49614806d82a00d40680308140092004,12,0xe064f44153960b14d4004800002ca0a623d3c8630bd7⟩,
⟨373,0x3757a6fce8892c1f40f906e02e01600a805001c40d406102d0124080005,17,0x15f62b0c4b1c8a192cc0dba05d415387eb0838312853f14bb287e34fc30b9633⟩,
⟨2011,0x3757a6fce8892c1f20db05c02a01400710350184092031,19,0x1de03c80a2402ea258838182a70fd60610a5d9633106c29f820e0c4a17ae439c87190c6⟩,
⟨2946,0xd37892c2900e806d82e01600a905002640d40680308140092004,11,0xac05350d490000004462510c6059414c45eb9138⟩,
⟨3129,0x10e83f81ec0c606002e816e0b0054828013c099048822010e006,7,0x375088b01b01c6439ac710957f⟩,
⟨3706,0x34819fd10e87f02e00fd07d03d01d40dc05d02b811408003881a00a0031,7,0x332859c92c50f7648583da0f32⟩,
⟨3706,0x33fa24b11208743f817007e83e41d40db054828013208804382000e20680280100062010,18,0x74e8dd4241639e849c03a312c44f444e589b3106c3d3c95d910f21ce438c863143f⟩,
⟨3731,0xdebe74737424b10e83f81ec0db05802a4140099044021c10007f03e01c40d406102c014008e04101700b0020006,30,0x58388aa035a24f83b58a5a164852d0a8a8c390c6e0b0415f8944074615384b113d129d6549462402ca0a622f5c95d913821ce431852f8a24⟩,
⟨3129,0x3757a6f12584041f20e805802a414009904402000f807103501a00c2050023810405c02c0120050020006,50,0x20a8c7111282ce43b50cd01872466073603a3190031342c58b070b8e15542a48541129a1db87498d4328864f1ca8215252c6633d86190bbd0a624aec8878d3f14be55b46cf1625196258786a48c4a218c44e085901112c42587484e0a24⟩,
⟨3129,0x6eaf4de24b050026410007803881a80c2031,75,0x503488b8c801f5429746680e251bac2ce47990eb11994363c90b104a21cc4b208fd0c390f721e405120e7a2a08584c7a792bb21ce438c00a0172177a01480298056287e34fc30b956f2ae455fcab695f62adc5534ab88d9e196258786a482b00fd62e0820e0bd714fc52ecb198cae19ec50e062507db02b830c886311382164044441b109c1a3c5894b10961d⟩,
⟨2011,0x3757a6f125828013207803881a80c2031,55,0x3a741d18dd627a23ac44e59216209426cc96409f91a9030e4aa695f62ade55c4ab7143f1b3c352469f80520560185c3f58b82195c1f6c87190e72270443c95d8bd72164427068f14bb2c6633d8b1294382c4258746190111106c4318658961e14fc10700ae0c4a⟩,
⟨3129,0x19d112586681fc0f607903b01d40da06682f01740b805802a014009904b022010e05a02000e806c02c0140084038010,11,0x3ad886383950be41f281ba06c50a36431838186dd⟩,
⟨3129,0x1bd7ce8892c3340fe07b03c81d80da06682f01740b805802a014009904b022010e08003f81b80c205e02c014008003601600a0038010,11,0x261c2aa8551187218dc62515250ab653ac2988c48⟩,
⟨3731,0x99849607f03b81840be04c,4,0x15782c645fb0b24⟩,
⟨4237,0xdebe74449621d07f03d81e40ec06d03341780b805802a014009904b022010e08003f81b80c205e02c014008003601600a0038010,8,0x11121b3443592131872553cabc90c6⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨3129,0x1babd37892c2020da054028013208703881a80c2031,87,0x445443c15832af637506e98dd92aa655447530c3907464370824058b22883ac475b15852a9254f88468e930f2233280c5107a0b4e06180be01821a8615645c88b5e189a4be49660a5b14bc34fc02c8052056005c830b87eb002252ec67b1438106c431844608dc19c2342c5d11511126624d436e892c1222589420e16212c3a50606250c322c1e1c0c3a615041790156c61707db177a0444a7596330a62312053f015c⟩,
⟨4237,0xdd5e9bc4961c00ce06681b40c105d02dc1600a004c82440f20710350184092005,33,0x10c7171044982ac914414b634fc02c81720c2e1faca5d90c61744544449989351222156ca7596330a62312053f162508385884b0e8c2e177a0444a0c0c4a⟩,
⟨5684,0x66eb2ee24b0e006d81ec0c105f02e016e0b00500264080036,6,0x83290e910f643fc93609b7⟩,
⟨3129,0xdd5e9bc49610106d02a014009903881a80c2031,67,0x3ad8158107a17222e788638d43224c4b64b1a0a6a0000423444407dd12880f344b192be2c165548abd15852aaa55246aa0d511a9e358861c94bb106c0b287a790c611b833846858ba22a2224d438187040dba24b0488962508385884b0e941818941d30a820c321790156c61707db177a0444a7596330a62312053f015c⟩,
⟨4237,0x6eaf5eda6f12584001820b005002640f20710350184092005,46,0x8270eb1258c57d8aa58cca2b0c561c5f7107a02f8450c2ac8b91189a4b3052d8a5e1a7e016415801720c2e1faca5d8cf61744544449989351222156ca7596330a62312053f162508385884b0e8c2e177a0444a0c0c4a⟩,
⟨3129,0x6eaf4de24b06d02a014009903881a80c2031,37,0x12be136c582c6a800120022423461c8bc8106c3d3c86309350e061b7449609112c4a1070b10961d283031283a6055b185c2ef408894eb0a62312053f015c0fb65410b198c32⟩,
⟨3129,0x3757a6f12582a014009903881a80c2031,61,0x104810f036247388e21190055f8aa708881aa8297815815b91288582c0b907eb265e25889e8818425764ec89d30c390e081c0ca5d8c321e9e4318658961e154a349046e0ce11a162e88a88874c2a0824d4488855b29d658cc2988c4814fc589420e015c2c42587461707db177a0444a0c0c4a⟩,
⟨5687,0x1a6fce8e6e849619a07f03d81e00ec06d03341820bc05d02e01600a9050026412c08704001e40d406102d01000740360160084038010,17,0x3951d6c482c86387860be42f001ba09441894146ca1c16212c3a3d3c8630db4⟩,
⟨5688,0x5f810007f037017807601b,3,0x261c2aa8551⟩,
⟨3008,0xd37e7444960fe07b03c01d80da06683041780ba05c02c01520a6050026412c08704001e40d406102d01000740360160084038010,13,0x156f1d9855448bd16370f0c58445e0094418943d3c8630db4⟩,
⟨3008,0x1babd37892c1b40c105802a414009904381e40e206e035018409202c,82,0x1d18dd50a6e06c0444958526ec38c88a20ada21b834c05e009870a8c0dd0b1c06371d26350c97c907a211a4e6c5e4051b2a4a30c8863088c11b833846858935125836d000a005214be06087360c80196258785c381860b4e2d782ac8a5b00b21fac665017c189a29780b914bb1744544467b09331222589420e16212c3a506062512cc1a7e185c008855b185c2ef408894eb0a62312053f1633⟩,
⟨3008,0xdd5e9bc4960c105802a414009904381e40e206e035018409202c,57,0x118d258a3b30afb15722b6a56e499790e727642f0096610c6154a349049a8db41a7e185c7360c80196258785c38b5e17dc156452d80590fd633280be0c4d14bc05c8a5d8ba22a2233d849989110ab653acb198531189029f8b12841c2c4258746170bbd022250606250011⟩,
⟨4237,0x69084960f605d82c01520a004c821c06c02c,5,0x8881c641e2486e10c6⟩,
⟨5687,0x34819d107b02c01520a004c821c06c02c,5,0x8650f0c221cb0b9613⟩,
⟨3008,0x3757a6f125828013208703881a80c2031,62,0x7530dd52a804dd871a8abc07461dac2aa89630f7e24e0b1b908d139e272c5e00791105c06180be018216bc313452d8a5e00a405c83f58db4002252ec67b0c32106c223046e0ce11a162e88a888933125824442ad94eb2c6614c46240a7e2c4a10700ae16212c3a30b85de8111283031283ed8c39⟩,
⟨5689,0x1babd37892c3b01c00cd06601820b005002640f20710350184092005,61,0x10c70be43ad81ba107a276458e031b932f1d2606282d38b87030443706a1855916bc31348a2114614b6297869f805900a40ac00b906170fd6146ca5d952519ec43185528d241744544444608dc19c224cc49a892c1222156ca7596330a62312053f162508385884b0e8c2e177a0444a0c0c4a⟩,
⟨5690,0x36a1af6d6486a033017806c82f41700b0054828013208804001e40c2049,11,0x2a245c88c8020f446b87588ece1d9841288c31625⟩,
⟨5691,0x1a6f07501fc0f20770350168092045,9,0xa34189a2d786468b9e19ec5894b10961d⟩,
⟨5690,0xda86b243b01a80cc05e01c00d905e82e01600a9050026411008003c81840b4049,9,0x132f274c41e85e40eb12c7441285528d24⟩,
⟨5689,0x3757a6f12587603801a80cd06601820b0054828013207903881a80c2049,36,0x25b226dc8a1963a1a8658ec51282b0039229a8000163929760b28658961e1744544449a892c1222156ca7596330a62312053f162508385884b0e8c2e177a0444a0c0c4a⟩,
⟨5692,0x3757a6fcd265dc49619c050026412208003c81a80d006102c0140092005,24,0xb16169c5c4055916bc296c02c81720fd652ec5d11511126624442ad94eb2c6614c462416252c425874a0c0c4a⟩,
⟨5693,0x337597712586d83300ff07b02e016e0a004c8258110036,6,0x89390e910f641008240eb1⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨348,0x1babd37892c14009903881a80c2031,85,0xa3115b031347c00a891ed6431c5c8932f21c4419483d163d1a8658ec51281c914d40000b1e163a1df2221c1d1093807d02f20b06896327a2583c4e409cb2c72582caa9157a2b685614ab695552a9235506a88d4f1ac42f0061c892c126a2444685855b174423706170d240fb6107053f0aa502b832c4a0c0c4a297653aca88963319c233d8b0f16252c425874b098c32177a044441b0c48059414c47a790c6⟩,
⟨1868,0x6f5f4de24b03d01e40e206102d0160062029,12,0x16bc2e14412891d0e981cdc3b095042a225884b0e8c2e⟩,
⟨2011,0xdd5e9bc4961c007503041700b005002000f407903b01c40dc058,9,0x98a1332350c8a211461a7e2e94a929633⟩,
⟨2981,0x6eaf4dfa42ce8892c4481c007f03e01820b0054828013208704001dc0d6061,22,0x79c0865228821745c508ee17323128b10161c287058b07a790c6196832d868f16252c42587484d8d0b⟩,
⟨2011,0xdd5e9bf48424b11207001f00c105802a414009904381c40d6061,24,0x1c644a0c42e88d3171434fc8a30ba51a161f6c84d8c4a2a2258cc6190bbd022232d065b0c2e1a3c5894b10961d⟩,
⟨1868,0x1babd37892c1400990388184090031,53,0x5a70ad42d782f30b200c6c18dc58e8b171afe0e8c2a703e8133e1f6cac415422ade55c0ab88e5508361d306aa0c2e2c16251068f13d125762f5c8540f0614e429d462514eb2c665894b10961d18642ef408888360a6231207a790c612ae32d8660015c⟩,
⟨374,0xdd5e9bc4960c1058028013208003881ac0c2049,48,0xba621742e312311714363c6168f3a259826644dc09bd2b1055c0ab687ed1b68106c3a18ca202ec2ce06250c32196832d853f109c2270251095d89571aa8582c9e890b21a3c27d4a8216332c4a0444b10961d19803d3c8630a24⟩,
⟨374,0x6eaf4de24b06082c014009903881ac0c2049,18,0x9660d3f186230bc0bb109c21ce438c8590d1e13ea5410b19962502225884b0e90c6⟩,
⟨2011,0x3757ac912583f81b606b030817c0ba041,7,0x169c5af056a172e178c6a18bd7⟩,
⟨2981,0x353a24b0c804701b60b0050024411006b030817c0ae041,17,0xad81d4c043c6ea856a162e17a45900d540024582c9e88f4f0a9c43186600531⟩,
⟨348,0xdd5e9bc4960a004c81c40c2031,63,0x4fd0a06937223f42b608731443287e06005c08b8a16bc2e943ed95422bec55c8ab8956e0fda18d831b83a31b6847d02a709f907d01de04cf817600243550b0593d117ae42c884e0d1e13ea29f83a60cc00f46255c0ae0f4f189043182988c4a28ea53aca8216332c4a50e0b10961d18642ef40888836⟩,
⟨1868,0x1a6f075036413208003881a8090038,14,0x4880915193434785eb90a814e429d4b1296212c3a2ef4658961e⟩,
⟨2011,0x6f5f4de06a03401840be05d02d01600a004901e00e0064005,9,0xb5e0240296802b01720fd652ecb10961d⟩,
⟨2011,0xdebe9bc1c006a03401840be05d02d01600a004901e00ec070037,17,0xb5e147e2e605128465039207200e28a6a00001f6c42682ce293852ecb10961d⟩,
⟨2981,0x1babd37828013208703881a80c2031,53,0x90422804a4497b8d3f2b0e57b86c786171c6a38d86da0011106c426c93b0d1e195c1b143ed888c27ce18d831b864710221c883dc87901864244441209d32a0829f8a7596332c4a10703a609f9177a0444a0c080513a04ba40ae0c4a19ec50e0b10961d⟩,
⟨3008,0x4ce1a80cc03a01700b00548280132088,5,0xeb1208e58d87670ed5⟩,
⟨3129,0xd483fc1f20f607903a81c00c105c02c01520a0,7,0x4b3c8a091fa2b1055c8ab812f8⟩,
⟨3129,0x375626707c83c81d00e006082c01520a004c81a00c205f02c015c0a0049,15,0x55385e00eda18724a481580d4304fa2e5c52d0c4a297658cc84d9276⟩,
⟨899,0xdd5e9bc14009903881a80c2031,61,0x904228047e8ac415722ae02f0015812cc25ee50fc1c182791a7e169c51f8b8916bc30e45d28cae0d8a1f6c68f091124ec223041213e70c6c18dc4e9841c14fc1d30a0c0c4a29d65410b198cf62c4a50e0b10961d18642ef4088883613f20fa83c807b9100a1c8884d88110c8e4ba44e8015c⟩,
⟨2981,0x1babd9189281d40d906482a414009904502000d6031,21,0xe351a9c561cac29141116e4b3093b088c102c28049f38d1e214e42a05de883613a0426c9748c87⟩,
⟨3129,0x8003e41e40ea06082dc1600a9050026410e037,10,0x8a009042b0e47e86c80d8f1c6a38d86da109b⟩,
⟨348,0x6eaf4de0a004c81c40c2031,43,0x3be476d03a22ada35506a98d4e187249d84460ca227ce347859c09d3116227d453f0a75174a5834b07841b197233001c1872207d427e497489d002b820d8a0c0c4a2a0858ccb1294382c4258746190111⟩,
⟨899,0x10007f83f41f40f607703b01bc0dc,4,0x2bf657d49ee93d6⟩,
⟨1868,0x3757a6fce883641320710350184090030,49,0x9620ed8272c97c83830f881f9c58c8ada0f401f943f40c4d1994322466807ef0ffc2d1c87190e421ce431868593e712582e88446074c193423706170d1e214e42a05390a752a085444b198ce119ec5894b10961d177a32c4625161e⟩,
⟨373,0x3757a6fce8892c2000f9076036c1820b805402800e206a0308168092009,23,0x57d478d93d6074634fc029061727a205d40c20703297658cc53f041c18943d3c51202a72576439c87190c6⟩,
⟨395,0xdd5e9bc4960c1058028013208003c01c40d4061,44,0x1a7e26cc30b818b17043524a5d8cb12c3c289015812bb2270439c87190c6195c05d43fd90b21a3c33283f795040838156ca759633189014c41360a7e177a426c3a6015c022230c8b128c4a19ec50e0b10961d⟩,
⟨373,0x6eaf4de24b060828013208003c01c40d4061,42,0x30b8d3f00224f586a815fa1e683cdc8de11b8031605d487190e725761fec8590d1e1e9e431884d826c19ec5894b10961d0ab62ef4a758c480a6233283f78a7e2a0858cc20e074c02b804446190c4a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨373,0x3757a6f125830414009904001c40d4061,42,0x52c137616322af06988d430314000013381c9144a290c3f287e8189a32244460ba211b805d43f907ef04d852eca8215112c66338467b16252c4258745de8a7e08381d300ae0111186431281650531⟩,
⟨373,0x1babd37892c1820a004c81c40d4061,41,0x13d10e060e8c09d00520fd63c6c0c215f5186226cc96410e321ce4aec5eb90b2259850fc68f0d3f185c30bc6a4017521362890a5d96332c4a5884b0e8a7e08381d300ae0111186431287a790c6⟩,
⟨388,0x37afa6fce8892c1b60c005402000e206a0308160092030,28,0xd8a1e803e08c4d0c2c29744b1054e02e41c0c0c206dd295252ec29890c60fde1fc8a82041c054e09b053f0cf618945894b10961d⟩,
⟨395,0x37afa6fca4092c1f40f907503a01520a004c82000e206a02c0140092030,25,0x119d1c7639b094792761900099c52e87e214be05c80090d5429765894b10961d196258787a790c619a01fc8a82041c⟩,
⟨388,0x3757a6f125828013208003c01c40d4061,58,0x949088807062250a2186041a7e1e603d20d430edc25104c787c10aa218dc30b09cb2c2219b89e8960b031632b80c210e321c8439c89c110f257642c868f14a929d633d8b1294382c4258745de8531218c31200ba8cca0fde33403f90a7e2a0858cc20e074c02b804446190c4a⟩,
⟨388,0x1babd37892c14009904001c40d4061,42,0x52c137616322af06988d430314000013381c9144a290c3f287e8189a32244460ba211b806103f907ef04d852eca8215112c66338467b16252c4258745de8a7e08381d300ae0111186431281650531⟩,
⟨394,0xdebe7fb3a21fc08003f41f40f906e00c004800c,7,0x1e1817c921612f8332896413d6⟩,
⟨373,0xdd5e9bc4960a004c81c40d4061,54,0x9000ffe1ffe1668ab915fa031432b81d187040274015802780520fd6585c0090d541270582c4b113d121c6439c95d8bd72164347869f89cb185c30bc4fc8d48030805d47a790c6297658cc67b162528705884b0e8cb12c3c29f820e074c02b804446190c4a⟩,
⟨388,0x19d1054022c092009,3,0xa10b1a82d1⟩,
⟨395,0x1babd3782a014009903881a80c2005,72,0x85a21344a507ea1a864a0c82c10481ce238846c48d532afc5538afd12c6251e31c49b68c80189a2b60966143f14ba1f8869f805600a605c830b8136291e52ec658961e0fb8426c66507d805601fec974841c24ec2f5c8590d1e0fb4225044613e713a65410b199418030809b04fc89d002ea29f85de8cf618945894b10961d0e9805700888c32⟩,
⟨615,0xdd5e9bc3fc0fc07c83a81b60c105b82000e206f03501a00a0030,16,0x26fc4b5458b928325242c9c6a18c4d0fd81fa067b16252c42587466807fb⟩,
⟨395,0xdd5e9bc1500a004c81c40d4061,43,0x4f3096512c6259850fc13395fc2bea353c6a70011031606103ee026c177a33d866507d821641fec68f07da2c4a4ba420e127627ce274c4fc8a7e0e9805700888c3213a05884b0e95042c6650606250175⟩,
⟨615,0x1babd3783f01f20ea074036c1820b805b82000e206f03501a00a0030,16,0x255257ac94914032bfa350c63382670fd81fa0b1296212c3a32c4b0f07fb⟩,
⟨1559,0xda869bc2e010007e83e41d80e806d82f016e0a904001c40de06a034014008e030,16,0x2bee4b188cd11a4251e4db46400ad814ba1f8852f96252c425874668143f⟩,
⟨373,0x6eaf4de0a004c81c40d4061,55,0x49fcafe128327a045b058b8d4322f82c9c6440c67189a290c5238a250c2e4b30a1f8267195c062c93b07fb21644f9c6650d1e13a6426c3ec07dc0fb427e497489d002ea107053f074c1962506062514bb2a0858cc67b161e2c4a50e0b10961d18642ef4088815c⟩,
⟨395,0x19ba13f092c1e40ea074036c19e0c906082a414009904401e809803a01700b0050010,11,0x3b646bf8d4924ec0e8c1c58abc22704f448631096⟩,
⟨615,0x6b244600ff07e83a81bc0dc06d83281820be,10,0x9fa10de25da4314b0015fa2c4a50e097c93d0⟩,
⟨395,0xd64e6e84fc0f007503a01c00db06783341920c1054828013208a04402000f4079033016009803a01700b0050010,16,0x1aa638ec133937e250622dc9b69276111827b09f389d003165894a1c1357⟩,
⟨395,0x6f5f4df9d106c82801320710358184090030,50,0x2e305d60c1a1858446054e12582af089c10c60a62267c974818b08362b6058b8b190ec232882010ae0163a1ffc3ff0c2e1a3c429c8540f0614e429d462514a92a083384b0f16252c4258745de89570f461f206438cb3196832d86600cb9⟩,
⟨273,0x3757a6f05002640e2061,28,0x12881b2895d817621641d0c4cf89d01a3c1fb83ec89f514fc062c65a0cb30f901e8c4ab817502b8044461916252c425874a821633⟩,
⟨348,0x6d436460f907903a01b40b00548280132087,2,0x2cd0e3d⟩,
⟨373,0xd3767444960f907403601520a004c82180e2031,18,0x3b783de07c20df84b185692c1655b8ab4154a2bdc35506a78d530a3658487a790c6⟩,
⟨374,0x1babda86c8f3a224b07c83c81b00c105002641000710348184090031,53,0xb0d162e29d05920dab130c502c9fd899924e6342c4db91e6209441387108dd61c4e3acc75d8d432b1057b0aa695e32b524be087210e127644e98ab815712ada3a440ae059a1b6805d4382961418945494b198111213620d85120f4f218c3288393882c⟩,
⟨395,0xd7b6b2432017e07f03e41d40e006d03601820ba05b82c014009b04c824410e08003f81b80b2040,29,0x111d20c437546ee128a1d302e447bf90c712fe3ce08930999136e35ecac495332a9e552caa6954a2a923aec7108f4f2b88362c6d7109b⟩,
⟨615,0xd7b6b244961900bf03e41d40da06c03581820b0050026412208704001fc0dc059,17,0xd7b136e54cc4cc954a2a923c784bf8e4d20842e449cd909b14483d3c8630dae⟩,
⟨1559,0x3757af6d64e9bb34424b0c803f81f20da06c03041740b0054028013209104001f40dc06c0308164074028,36,0x21121f282c686c60b441e646bd896c2b1254ccabf8b7c2a9a5528aa48b8916ec12dc5cf93a204ce062c6a18c4a0a365478a929633189028906d70d542c1658307a790c6⟩,
⟨1868,0x1ac90fc03fc1f20ea07403601820b8,2,0x97c12a3⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨615,0x1babd7b6b274dd9a212586401fc0f906d03601820ba05802a014009904882000dc06c0308164074028,20,0x13584bdc96604b71a7e099c30b8c4a0a365494b19909b144836b86aa160b2c183d3c8630d43⟩,
⟨1559,0x674049616006c030416e0b0050026412208003f81840b0050,37,0xbee166c3d9c82005ed1efe431c2e40f38224c26dc6bd95892aac54ccaa7954b2a9a5528aa48ebb1c42312884d8c4814484f4c2598dae257e3550b05960c2c1c3d3c863051b⟩,
⟨2026,0xdebeb244cc24b07d01fc0fa06102f81680b0005,7,0x2b680c00b8616322d785920b97⟩,
⟨2225,0x3757ac9ce809984961fa07f03f010006e03081600a0037,26,0x4c308d70a8c2e242ba0b360a861fa831c12b21a7e53aca9296330a62312095f93d317b20048b05960c2c1c3d3c8630d43⟩,
⟨348,0x1babd91eb244960f906c030414009904001c40d40690308140090031,47,0x4a9497b943f11621b5893b061704ce350c3a615f42bdc362c2598dae07460f9c0ae0d542c2e582c4a18bc82c1825905ec93d3257e58380bb0cb119d833e8a1c0c4a0a3653acb198111213620d87a790c619441c9c416082b⟩,
⟨374,0x1b2307c83c81d40e806d03241700b00548280132087,6,0x9fa0e6c1cf23b5471e8db4⟩,
⟨615,0x3f00f907983a01b00a9,3,0x4798a199432⟩,
⟨2225,0x6c8f539a6ece8892c1f20ea06c030414009903881a4090031,28,0x1daa36ac8d813fb24e64ec89d311e602ec393013392f82bdc57a07488dbe1c6836d00ba8a740e0a585084d88361e9e43186510727⟩,
⟨2515,0xdd588c03200f907903a01b40d806483041600a004c824410e080037018409e040,23,0x26644c309b71af62c90ac495331a865534aa515491a164be076292a4254a393062515252c66426c6d715ee⟩,
⟨2946,0xdd5eb233a024b07c83601820a805002641000710348184090031,35,0x4a90a19943213a657b858b04b31c5437846d70a742c360e8c38383e70a36426c41b0a2419441c9c416162127a6585c4a1896402224afc6aa160b2c1858387a790c6⟩,
⟨348,0xdd5ec8c4960f906c030414009904001c40d40690308140090031,29,0x13ee22f839b0aa48ece1daa38f071e82672bdc362c6da0b821aa8582cb0613d3257e5838458962102b83128088909b106c3d3c8630ca2⟩,
⟨2225,0x1bd7d64838010007f03e81b80c205e02c014007c037,6,0x46b8b89130c2cd8a759525⟩,
⟨2946,0xd64e6e849617c06d82000fe07d03601840be05a,10,0x4b60b860b442e245af0535172e17b429890c6⟩,
⟨842,0x6eaf53b9ba12586402020f906d83041600a004402000e206e03601840b0050,38,0x1a50dd51118296c75308b1130c0e8c1ac0546077a2b6029a8ae91712150c31b8b361704350c69f92f825ee533ca8f15250ab614c4a759633189058848738d542c164f447a790c6⟩,
⟨842,0xdd5ec8f3a224b07c830414009904001c40d40690308140090031,44,0x7460f786bd877f13700d28ac415422a6655c0ab8956e2ada16686da0d542c1632c44b113d119d842c867d1621193a29d0382961428303128b090111213620d85120f4f218c3288393882c10562ef4854015c⟩,
⟨2225,0x7c83c81d00da06c82e01600a90500264114087,9,0xeb11c4a411c76a8f262a9c38f48588db4⟩,
⟨2946,0x33a023007b030416e0a9050026410e031,4,0x1068363c41b0db4⟩,
⟨2981,0x1a6c0d403a01740b805802a4110087,5,0x11fc22f439a87670ed5⟩,
⟨3121,0xbf02000fe06e030815c07c037,3,0x261846b8b97⟩,
⟨3122,0x6f5f5edac8d4de8f84cc24b0d483e81b40d606a03041700b0050024411008704001fc0fa06e030816006e005,24,0x26ec405856d0ad703002e185b30c31133226dc6bd8d77189454948630a242c4055b4a99956e2a8455c4ac41570⟩,
⟨3401,0x1a6c03880e8062011,3,0x1dc01ef03e1⟩,
⟨348,0x6eaf64624b07c830414009904001c40d40690308140090031,53,0xc321a8634fc97c12f7074626d86a4888b24ec2e08ab9156f174a50d0a1988b11b68581c3838a7400243550b10960b179042c8b06096427a64afcb07034a14ec156c85710ac21502ef40ae082c0e4e328862514eb2c66426c41b0531189028907a790c6⟩,
⟨842,0x35edac9d4e88c02fc0f904c821c10007f03d01b80c203e,11,0x414c7458e22162e2e446858b24172e2fe04c50987⟩,
⟨5689,0x46019807c83c81b40d80500264110087,4,0x273238887268ebb⟩,
⟨395,0x3757b23d64e7444960f906c03041600a004c824410e08003881a80c203b,43,0x1fa84c3818b19103134441088c12de22746a192b21a7e4be097b89b62a82552caa6163919f450e0625151e2a4a58cc6240a24002225282a885551790154829895f41b1636b84b11612022243184b0909b⟩,
⟨2026,0xdd5ec8f591a9b11803e41e40da06c03241820b0050026412208704001b80c2040,10,0x4e98b162a823830aa6134e2c7231286d7159c⟩,
⟨2026,0x1babd91eb2353624b07c83601920c1058028013209104382000e206e03401840a003b,33,0xe93111826284c38aef113a350c69f92f825d84a9ca198cf50fd42ce462515042a4a58cc512094a0aa2155429895ee1b1636b84b11612022243184b0909b⟩,
⟨2515,0x3757b23d646a6c3f01c807c83c81d40d80648304140099048821c0e206f,9,0xd4316524be058b12a51c1839309a7109b⟩,
⟨2026,0x3757b23ce8892c1f20d8060828013208704001c40d40610280120062029,41,0x80d1a8634fc97c12ec254e50cca06140213a61fa853a1621031657b8ace0d8b1b5c0e8c4b1855512c425284b0876f07ae1c28386141818945478b1996120222426c41b0531218c0570b0d9614⟩,
⟨2061,0x6c8f5920f907503681700b00548280132087,5,0x7ed23e838f4a1c0db4⟩,
⟨374,0x3647a6d07c83a81b40d805c02c01520a004c822810e048,8,0x2bdc099c6df017623c229d0b10880d⟩,
⟨2515,0x34dd9d1cbb06a41fc0d806082e81520a004f02701320870388100074031,21,0x3a307bc35d03b7920b0f9444544db904a1c423acc75d95882a9a55fcab815712ada426c41b0db4⟩,
⟨2026,0x1babd91e7444960f906c030414009904382000e206a0308140090031,30,0x9f8917c1cd855307670ed50b02274c97c0e9123e8258889c110f25764f449e781761b681c143f50c4a2c24044484d883614483d3c8631614⟩,
⟨5690,0x34dd9d103880e8062029,3,0x1dbc385070c⟩,
⟨373,0xdd5ec8f3a224b07c83601820a004c82000e206a0308140090031,18,0xb108a74287047848fa01750e0a58e84b1960b1aa81fa8b0a0c4a2c2404447a790c6⟩,
⟨2026,0x1b50d91ea774dc22110e85c01780ba05802a012208a04001f40e206e0340140074028,15,0x3db47938f820f942b6063386ce0d8c2bbc6380cca0f3e2ce4b0b8943⟩,
⟨2026,0x1bd7da86c8f53ba6e11088743200ea05f82f01740a8050024411408804001fc0fa07203881a80d005001d00c4050005,13,0xad81d4c06047e20c4d0f6832203dd87ea2a0820d84a18706⟩,
⟨5692,0x67404960fa07c83c81d40e806c03301920bf05c0280132091,18,0x482127611184d8894a93761c9837846c58dae1aa8582cb06160e1e9e43189e992bf⟩,
⟨5692,0xd91e74049619007d03e41e40ea06c032417e0b80580280132091,16,0x269c58f06f7154f2a9258e46c58dae1aa8582cb06160e1e9e431895f93d3⟩,
⟨2026,0x37afb50d91e9b844221d0c803a81900bf05e02e81500a0048822811008003f81f40e407103501a00a004801d00c4050005,3,0x29d03f50707⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨842,0x6f5f6a1b23d64ea773a024b07c83a01b00c1058028013209104001fc0fa07103701a00c2050,44,0xbd0342c2de92a41f083608a018ad818ce2fa45778c7006942ce4a82152517902f64af70999136e35eca99954a2a9212cc28d8c4a14485624aa696392870362c6d70d542c165830b070f4f218c4afc84d93d3⟩,
⟨5693,0x37afb23d4e86401d40b0050024411008703f81f40e407103781a80d0005,8,0x15b03a980c08dd5189a2c5c6440b29⟩,
⟨842,0xdd5ec8f59224b07c83601820a004c82000e206a0308140090031,68,0x1e6837507b78f841d4c36088c58ad818ce2bbc6380cca06942ce4b1e8a740e3c1fa8b1e0d43256434fc4db92f825ee35ec4db15892a66552caa6954c2a945524afa16391b1612cc6d703a319620f9c676080d19f450e0625051b2a0858cc84d8836144805709e996171286259008892bf1aa80048b05960c2c1c05d47a790c6⟩,
⟨2026,0xd91ea734dd9d012583e41e40ea06c03041500a004c81c4090031,38,0x38f070714e858f095909b725f04bdc6bd89b62b1254ccaa5954d2a945524afa16391b1612cc6d703a307ce146c84d883614484f4cb0b894312c84afc6aa160b2c1858387a790c6⟩,
⟨2026,0x6c8f539a6ece8092c1f20f207503601820a004c81c4090031,16,0x174a38f48fa01761b681fa884d8836257e4f4c6aa160b2c1858387a790c6⟩,
⟨5692,0x3757ac8d3767404960f907983601820a805002641000710340140090031,46,0x59c8aef16522b5c58b0a7024ec4d889bb0d7e1afe350c69f91b225f04bdcae80d8d1b1c362c2598dae07460f9c28d95042c66338484d883627a6585c4a18964257e3550b05960c2c1c3d3c8631402281850c8a199434⟩,
⟨373,0x6eaf64624b06c030414009904001e00e206a0308140090031,46,0x5778b3915ae1eec7530a761a7e1b486ec83a323c24bdc5370d492c0e36346c704b302ec36d03b4963c286650c83f5162106943550b05960c12c84f4c95f960e02ea312828d95042c66044484d88361e9e43180ae0d1e⟩,
⟨842,0xdd5ec8f53ba6ece8892c1f20ea06d8304140099048821c10007103501a00a0031,47,0x3db47c1117a15b01e185778cca0f3e2ce4b1e8d4325f034fc4dc8e7a1af61020a82163314480044b0b161319f4585c4a192bb2ada55bca9995f62adc5508ab895882ae01fb48fa14382c4220d884d8db40e0a58e84b11612⟩,
⟨842,0x6eaf647a6ece8892c1f20ea06c830414009904382000e206a0340140090031,13,0x76f07bc0f841d1834a12c44f44859162114e85850b0910a8⟩,
⟨2026,0x1b2307c83c81d40da06c82e01600a90500264114087,2,0x8fa08b1⟩,
⟨2225,0x3757af6d646a6f4d99d012586a41f40f907b03581a80c1050026410e08003881840b0031,35,0x40589b10b1616322ca46190d431a7e222c93b12f825ee2e084db0d772ae455bc6251633213620d88630a2400224afc9e9960707463524b06160e1b681c1c38f0964⟩,
⟨348,0x6eaf64624b060828013208704001e00e206a0308140090031,68,0x1a7e4b285778cca16722ca46a193dd27264e2c58c8ad726c43a98aa115fb2b1256144d489b2137020c89e20ba51ae236744589434286650c83f50db407461c1c6a496070e3c29d0b108bc8216458304b213d3257e58381a50c4a2a08044484d883614483d3c863015c215842b82ad8bbd0a6253acb198c4814ec42a00ba8d1e⟩,
⟨348,0x3757b23125830414009904001e00e206a0308140090031,15,0x42c89e896212c1629d06aa0d6902b842a00ba8d1e2c2404447a790c6⟩,
⟨373,0x1b23d64e9bb3a224b0bc02000f20710350184062029,14,0x63c89260ea41548b1d07370a62431864d0cb119d833e8a1c0c4a⟩,
⟨842,0xd483c81b40d80548280132087,4,0x1c785534ab91571⟩,
⟨2225,0xdebedf7593a9dd3767fb3a224b11086a01fc0bc054824410e08003f81e40e206e03401840a0031,26,0x5af055e030c23b846a0f82110c3db4701917a0f0c1e446650b392a085444a9288360a62312069200112c40586cb0a1438⟩,
⟨2225,0x6eaf647ac9d4ee74449610106d03601820ba050026412208704001e40e206a0308140074031,41,0x853245823983da0c880f7622c46a192d9136e35ecac495412a665534aa6154a2a92585c71e09431b16426c41b10c6144858b0b098c9a196233b067d0c4a1b680d2838281752a2258cc0889438⟩,
⟨3706,0xe083c81b40d80548280132087,4,0x1c78552cac51587⟩,
⟨2225,0x3757b23d64ea773a224b06d03601820ba050026412208704001e40e206a0308140074031,17,0x154b135c38f04588d8b1894426c41b10c6144850e06da070502ea5444b198111⟩,
⟨5692,0x92c3800c105d82e01600a0,5,0x9b721b84ad08630a24⟩,
⟨5694,0x34dd9d103880e8062011,3,0x1dbc1ef03e1⟩,
⟨5695,0x6c8f59217807802000f206a03401840b4037,5,0xb5e16f4235046e0c4a⟩,
⟨2225,0xdd5ec8f593a9dce8892c1b40d8060828013208704001e40e206a0308140074031,33,0xe5412823670429888c2c7e2f601d1963e11623384b091613193432c46760cfa18940d2871e0d8b2c7839e841b10c61b68426ca1c070502ea5444b198111⟩,
⟨5696,0x1a6ece886641d40d806082e81600a9050026410e036,5,0x122c1ca838c4441088c⟩,
⟨2225,0x3757b23d64e7444960da06c030414009904382000e206a0308140090031,30,0x2a908b12c7e29d0b200e3c1b1658f073d0e550694338484d88360a624318b0a0c9a196233b067d1438189436d0382817502b85444b198111⟩,
⟨2225,0x1babd91eb273a224b06c030414009904382000e206a0308140090031,26,0x75d8e212c80214cb1f896225762f5c4588db40e0a05d464d0cb119d833e8a1c0c4a2a2258cc6709612022220d80ae1613⟩,
⟨5697,0xdd5eb2353624b0cc83681920c105d02e01600a0048822010e07a03c81c40c203e,29,0x98516482ca4476088c1a8634a896c8b1626ec26dc6bf8d7b1bdc26d8ac495412a66553caa5954d2a985528aa48c4a2a4a58cc8630a24⟩,
⟨5698,0xdd5eb233a224b06d03601920c1050026410e0790388184062029,26,0x3b9858d1c40410075d8e0f2c820e8c4b185410aaa15444b0963a07ae1c2838616120222426c41b0531218c586cb0a0db5⟩,
⟨5699,0xd9183c81d40da06c03241700b00548280132087,6,0x9fa0e6c1cf242501a511df⟩,
⟨5700,0x34dd9d1125872038819907d03a81b40d806a03241820ba05c02c01520a0048822010e03a,18,0x4a08d9c24ec26dc7058d7b1bdc5624ab815412a66553caa6954c2a9455248630a24⟩,
⟨5701,0xcc03681b00ba05c02c01520a004d8264110087,10,0xab795511d98431c7128e202080411c75d8e0f⟩,
⟨5700,0x6c8f4dd9d112585e01e00da06c03241820ba05802a414009904382000f206a0340184074010,25,0xbc816cc2f605bd03a311a82370b2216402c8a5670ac80d8b2c244318b10161b2c2836d49d513b82868590c84d8c4a⟩,
⟨5702,0xd91e9bb3a224b0bc03681b00c906082a414009904382000f20710350184074031,23,0x3aec6eb154b1d3e561c1d1963c257c43f490996442c7c3384b090db5192e5030a011643106c426ca0c0c4a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨5703,0x3757b23d6467444960da06c03241820a004c821c10007903881a80c2031,32,0x16cc2de846a08dc2c802f20b22855212c2591864b940c28044ee09d516430e0a5908a0c0c4a2a2258cc6708111213620d829890c62c40586cb0a0db5⟩,
⟨2225,0xdd5ec8f3a224b06c030414009904382000e206a0308140090031,34,0x73e9540202235f4705959c2b2049d86df0e3423be0e8c382963e2c74439c4b113d1279e4e98b238db514e85884458961418945848088909b106c3d3c863015c⟩,
⟨5704,0x1ac903c81840b4059,3,0x2d785ca0b7a⟩,
⟨1559,0x1babce8092c1b00c1054028013208704001c40c205802800d8062028,31,0x35ec4db95892a664a0caa6954a2a92350c75d86171c421b582598dae07460f9c625051b29d658cc84d883614485830b07161712864afc0888964⟩,
⟨5705,0xdd5ed43647af6d6488c043a1900c604041d40e006d03601820b0054828013209104381e40ee040,24,0x223a374c6ea9062036039b07468e2219002e446468b9e1a864b644db8d7b213600500088d0b1b6839e8a1c15c4⟩,
⟨1559,0x1babd91eb273a024b06c030414009904382000f207103501840a0031,51,0x482c3c387ac07bc0f841d19649136c54ccaa5954a2a92362c25988532c8a36d043306170e6e342c4868ba22c9058fc64d0cb119d833e8a1c14181894146ca8215112c66338484d8836218c3120512160c2c1c250c95f811112c82f205ec93d3⟩,
⟨5697,0x6eaf647ac8d4d892c33219006d03241820ba05c02c0140091044021c10007903881a80c8061,25,0xc8d130c31345948b2419e0350cb2092d9133226dc6bd89b62b1254ccaa5954d2a94552462515252c66289058b0d7f⟩,
⟨5705,0x19d012586601b00c10500264110087,9,0x5960b90163471004b5096c146c84d960e⟩,
⟨5697,0x1babd91eb234db9d012586643200c105c02c0140091044021c10007903881a80c2048,11,0x60856b96411afc29d0b0d963300224afc9e99621⟩,
⟨5706,0x3757b23d6467404960d806082a014009904382000f20710350184090031,18,0x383871e2c8259242598dae07460f9c28d909b106c5830b07161712864afc0888964⟩,
⟨5707,0x6eaf647ac8ce8092c1b00c105802a4140099048821c10007903881a80c2048,53,0x19e09045174453846b16b031e44280cee12502de846a08ec11b822544458d431c664b644cc8ca2136e2e946bd964129385444a92963319c214c400a001117b212cc28d95492a665528ab8154c2b1255344db154b2c8a36d08630a2427a64afc625109b⟩,
⟨5708,0xd9188342f00f004001e40e406a03401840b4037,5,0xb5916f4235046e0c4a⟩,
⟨1559,0x6eaf64624b06c030414009904382000e206a0308140090031,46,0x90587870f58214cb260b82192e50cca060cf51cf2590c53a02be1a920f781f083a32c9655c0aa60d8b2c8a36d0b2516210c2e250cb06096417b24f4c95f960e1162506062515112c66338416b0111213620d8863015c⟩,
⟨1559,0x3757b2312583601820a004c82000e206a0308140090031,29,0x106b21d226dc75d904020940df81be07052c7c58e8b0709632c18582caa515871aa8353c6a806170a365848088909b106c28907a790c6⟩,
⟨2225,0xd91e9bb3a224b0bc036413208003c81c40d406102d0120062029,22,0x5b310a1214029d05e40b85173458844b1091d122a2e880ba963a0e6e1d846251612177a5880b0d9614⟩,
⟨5706,0x6eaf6479d1125830414009904382000e206a0308140090031,37,0x8121744342c4328d431e704b644cc89b9136e561c71a8d8f1b681c144589616110c584ca888111213620d85120f4f218c156c29894eb2c66312046e0bbd0c2e33840ae0c4a⟩,
⟨2952,0x3757a9dce8092c3320c105b82c0140099048821c10007903b81840b0050,34,0x59b0b880bda2e7886385c81a86449896c89b71af626d8ac495412aac54ccaa7954b2a9a5530aa515491894426c8630a240ab614c4a75963318904afc9e98dae⟩,
⟨2952,0xdd5ec8f5939d012583641820b0054028013209104382000f207103501840a0048,42,0x43389b7224c17202cb058d2094378c6c48b8814e81b5838387371a1624345d10c9a196233b08528cfa28705060a8215110222426c512055b0a6253acb198c4811b82ef46708c4a2c1c4f4c4b20dae⟩,
⟨5697,0xdd5ec8f591a6dce8092c3320c105c02c0140091044021c10007903881a80c2048,3,0x5504b20954c⟩,
⟨5707,0x1babd91eb233a024b06082c01500a004c824410e08003c81c40d406102c0140090028,31,0x556cac28fa6136e374c8930bf80b90150c2cb058d2094378c6c496411c421b5838394eb2c66044484d85311890289046e0ce1189458384b20dae⟩,
⟨5709,0x1b230bc03a810007903881a80b405801d00c405200a,12,0x16b22e145cd02be123a24545d1091b0e141c3039b8761⟩,
⟨2952,0x6eaf64624b06082a014009904382000e206a0308140090031,25,0x164b17100e8c1f388362c185838b0b8943257e59344b2164a0ab614c4a758c48177a185c0ae02d602225444b198c4a⟩,
⟨5710,0x1babda86c8f59219907803a81c00da06c83041740b00548280136099048821c0f207702d0120080036,42,0x8638dd31fc806cc7360186264e41e86400b5e172232345cf13e61a864b6453a09b71af6222c4db16032b125504aab15332a9e21a4aa5954d2a985528aa496332136349000a0011179036d08528d0b⟩,
⟨5711,0x6eaf34424b0e003d81820be05802a414009904382000e807103080f0074036,17,0x7a412d816b43c3858d10a634fc90a10ff1c6445104db951e2c66044484d8a24⟩,
⟨5712,0x19d007b030416e0a9050026410e031,3,0x2e0871b0836⟩,
⟨5713,0x6f5f5edac9cd1099849619806c830413208804001fc0f207703a01840a0005,14,0x2a1858d1d263ad80c0107a16bc2e445cf055b177a14c4a758c48⟩,
⟨5714,0x1babcd1092c3800ff07b03041740b605802a414009904382000e807103080f0074036,9,0x121410fe26e091892d92c9e044484d8a24⟩,
⟨5715,0x19d012587042c00c105f02c01520a004e026412208704001840b0050,22,0x74f8f7d17f016f46fb8dd31c40150c2cb10c70b1a14c48630c482c1c4afc9e98db42a9e5614aa11589⟩,
⟨5715,0x67404961c10cc05801e40e906082f81600a9050026412208704001840b0050,19,0x45f078b8fea1d9838946eb0eb62ca6312884d8f4f218c4afc6da15852b105628ab79587⟩,
⟨2317,0x3757b50d91eb273a024b06c830416c0b0054828013209104382000f20710308140090036,47,0x38947f50eb61e64431c918912a2ca61fb4ab7954f2b0e5614b290d432ca25938670909b14483d3c863088c0022583895f896417904f4c6da14381a162e88a88892a1266243464d055b177a14c4a758c482a0858cca0c0c4a⟩,
⟨2317,0x6eaf647ac9125830414009904382000e206a0308140090031,33,0x120b0f0e1eb01ef03e10746243442996501a162e8864d0cb119d833e8a1c15112c6620d846e0bbd0c2e33840ae0c4a2c1858384a1896402224afcb250b88⟩,
⟨5697,0x1babd91eb233a024b0cc83a01820b805802a4140091044021c10007903881a80c2048,5,0xba52ae05904aa612bf⟩,
⟨5710,0x33a019807c03c81c00da06c830416e0a9050026410e031,10,0x99790422762428cadc8d89170438d841b0db4⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨5697,0xdd5ec8c4960c1050026412208704001c40d40690308140090031,37,0xb6621424280b100a742c36222cb27164119ea2e705c20c4d18d63214651109b106c349046e0ce102b831285e413d32c94156c5de86170a6253acb198c481b682e20b10890d⟩,
⟨5713,0x1b2307903a81b40d906482e01600a904c821c0e406a,5,0xe7b2ae432c48518cec⟩,
⟨5711,0x37579a212587001ec0c105f02c01520a004c821c1000790388184074036,8,0x2c9e340c4be0d3f136e451084d8a24⟩,
⟨5716,0x67404cc24b0c803e81920b00500244110087,4,0x26c44dd86bf0d7f⟩,
⟨5717,0x6eaf647af6d646a6f34424b0ce03581a80a004c824410007f03c81c40d406803081600a0005,29,0xfe41a7e163463805430d003a4c56b816f0d200600626891518f22d986468b9e29d614c4624088c11b833846250cef17445444b199620⟩,
⟨5697,0x6eaf64624b060828013209104382000e206a0308140090031,53,0xf3a137048c496c8d432caa593cac495562a8454fca9f16542868594485090a014e8586c44596501a1633bc5d116412a22426c41b0a241e9e431844608dc19c2057062500112c1c25905e413d32c94156c5de86170a6253acb198c481b682e20b10890d⟩,
⟨5717,0x358e0ea06d03641920b0054829813208a03c81c40d4069,6,0x8518c561e5231ac6428ca2⟩,
⟨2317,0x3757b23125830414009904382000e206a0308140090031,39,0x482c3c387ac10a659406858ba22caa588053a161b0f5235241ef03e107465904b10890d1710250cb06096427a64afcb07164a2a2258cc08888361e9e431846e0bbd0c2e33840ae0c4a⟩,
⟨2952,0x4481a80cc03a81b40c105f82e816e0a904d8264122088,8,0x20e83ad87f510c71e7044987a79551⟩,
⟨348,0x1babd91892c1820a004c82000e206a0308140090031,42,0x7f110e9244843fc4db8b8807440df838288862c7c58e8b07096327a25830b1e160b2adc5528ac38d541a9c353c6a8090d11b82ef430b815c1894146c670960d2c1e5848088909b106c28907a790c6⟩,
⟨395,0x1babd91e7444960f906c03041600a004c821c10007103501840a203b,20,0x2a8255305a30ebb031658506d703a312c6584808884021c4249d855e05550a622c6458e8ae0⟩,
⟨395,0x1babd91e7444960f906082c014009904382000e206a030814409003b,9,0x162114e842c8854018b12c458480889614⟩,
⟨1559,0xd91e9bb3a224b07c83601820a004c821c0e20610288120074031,29,0x9d31db44be093b0de81d222d1c1d191f421ce44e088792bb27a24f3c0bb0c4a2c24426c41b0a241e9e43185aa04022c2836d0382963a⟩,
⟨395,0x6eaf6479d112583e41820a004c821c1000710350184090031,29,0xdcb2a843754ab883a30fda4f448fa10b228702c5cb108a742150185c6da07052c74062c62516120222426c41b0b54163a10080ae1614⟩,
⟨373,0x6eaf6479d1125830414009904382000e206a0308120062029,17,0x164214e822c4b10855212c405d4b1d15112c6658480888531218c585068f018b⟩,
⟨1559,0x1b23d64e9bb3a224b0bc03681b00d006082a414009904382000f207103501a00c204e02400e8062010,23,0x3aa06ea83a317b058fcaa096402a98591458b963c14e839e8b230c4a19c2584884d8836218c58506da1438⟩,
⟨2225,0xd91eb2449617806d82000f207103501a00c2051,7,0x22305a3963f21ce2f5c67090c6⟩,
⟨1559,0xd91eb274dd9d112585e01b00c1054828013208704001e40e206a0308144090031,20,0x2c8058fcb2285522c78185c73d08b128703128670909b106c14c48630b54163a10084130db4⟩,
⟨1559,0x6eaf6479d112583601820a004c821c1000710350184090031,28,0x16080e8c87210e127a2591c7430a74162c588430b95112c66584841b10c616a82c74201015c2c36585068f018b1b681c140ba8111⟩,
⟨373,0x3757b23ce8892c1820a004c821c1000710350184090031,24,0x1e7038c84328e351a1622185d108dc177a185c38281751a3c062c62515112c66338408888361e9e4318413015c⟩,
⟨395,0x337597712587e835019808083e41820ba05802a414009904401c40c2051,10,0x9e20ec0178049d85a392b225f04bdc84d93d1⟩,
⟨1559,0x1a6e12583601520a004c823c10c010,14,0x8748fbc20803aec1be16122a94353cb05837e1aa83d3c863051b⟩,
⟨373,0x1babd91e7444960c105002641000710350184090031,49,0x16341710342c4430ba211b82ef430b8d1e03163aa01bf07052c7426d84b193d12c780e88b05956e2a9455e8ac395402be835506a78d501aa605d4625051b2a2258cc670960d2c1e5848088909b106c28907a790c616a81008413015c⟩,
⟨395,0x33a024b07503601a00c10580280132091,18,0x6bb0f322a9e3750aa48ea82c9212cc28d92bf27a636b86aa160b2c1858387a790c6⟩,
⟨1559,0x1a6c05401c4074031,2,0x383871e⟩,
⟨2225,0x34da0f906d0364132048,4,0x2c4229d085910a8⟩,
⟨2317,0xc883d81b40c105d02dc14009b04c824410e036,13,0x112610d8431c8240de31b12552caa795792a8054f884d8dae⟩,
⟨2515,0xd91e9bb3a024b0bc03a81a00c1054028013209104001c40d40680270130090031,30,0x6ea8ab51d50360848686d61a1659345d108dc1a3c22c4b0d861719c20b5895f93d317b225906d70d542c165830b070f4f218c2ef40c58836⟩,
⟨3729,0x67404960f306082a414009903881840a2031,11,0x49d85a39650286850cc6aa160b2c1858387a790c6⟩,
⟨348,0xdd5ec8c4960c105002641000710350184090031,60,0xd0005bc62b8b5e191a2e786a196522b1255084998690125436084888ad82c4229d044596501a162e8846e0d1e21461fa87488de813a62ef40c58dae002435501d1960b2c1825905ec93d3257e58380ba8826104e10085700b1d16a80570a0c0c4a2a2258cc6708111213620d87a790c6⟩,
⟨373,0x1babd646a6c1e40da06c03241820b70580280132091044021c100071030810007601b,20,0x2c702ca45920d4325062c584db8d7f1af65504a99954c2a9455247210e4118945494b19909b⟩,
⟨2515,0x133092c3320da06482e81600a0048822010e07a,9,0x13761a5435fc6f715412a9e5530aa490c6⟩,
⟨5696,0x1babd9167444960c906082801320800388184062029,32,0x273438888210ebb1c1e274c93b01751aa80e801d1960b2148258c2aa896212c258e81eb96120222426c41b053114483d3c8631625286c5880b0d9614⟩,
⟨5697,0x1b22d36892c1d40da06c03241820b00548280132087,14,0x9f98e6c1b163628b1e0e791cf40d2884d90c6286c5880b0d8f05⟩,
⟨5698,0x1e40ea06c032416e0b00548280132087,3,0x477871a0e36⟩,
⟨5702,0x99849619907d03c81d40d806a03241600a90500244110087,10,0x6ff0e0b1b545668aa0958c23b85530aa51549⟩,
⟨5698,0x3645a6ece8892c1d40d806483041520a004c821c0e2031,34,0x6ff0e0b1b56566caa1158c23b855c4ab7156d1d9838948238ebb1c1e591893b1642074658f8873896227a44e98b209612213620d886314362c40586cb0a0f05⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨5702,0x1babd646a6f4819fd07d03e01e40e006e03241820b70548280132091045021c1000710308140080031,46,0x8ce8a5f27dc342c1a4921d130c0d809628b2916481ed09f312271a863ce09161283133255b458b09b9136e42506bf958723bc5814afd15dc1db238d471b0e6b1b1e364062514cf2a4a58cc6708111213620d8b0b0f05⟩,
⟨5703,0x69bb3a219907503a01820ba05c02c01520a0048822010e040,11,0x26dc76d8d7b2b1255c0aa095332a9a5530aa51549⟩,
⟨5706,0x1a6ece8899849619007d03241740b00500244110087,9,0x11fb1f0437506e20ea620224d889bb0d7f⟩,
⟨5709,0x19107903a81920b805802a4114087,6,0x9f78e791e5c55bcaa0153f⟩,
⟨5698,0x1babd9167444960c9060828013208704001c40c2031,34,0x93b16462c942d18b2683a3128658f887190e712c44aec9e910a8214859086251612213620d86240a241e9e4318b129613286c5880b0d96141e0a1c14b200111⟩,
⟨5696,0xdd5ec8b3a224b06082801320800388184090031,26,0x85213d20b02582cab7154a23bc35506a78d532c843c143829640286c588053a161b2c28312808888361e9e4318b109625⟩,
⟨5698,0x3645af4d63e74043a1de0bf03f81ec0ea07003681b00ce064830417e0bc05b828013208704001fc0dc031,9,0x105d1d0e2e4088e897f224c20a87108999⟩,
⟨5702,0xef03f81c00df06d033817e09b,2,0x88e90d8⟩,
⟨5714,0x10e83d81bc0d806b8324132087,3,0x41747438e22⟩,
⟨3530,0xdd5ec884960c105402801320800388184090031,77,0x3721b940d24983902b14b640bc8210b9027345948b2313dc28804ac8b2a126624ec5908685898616522c906a192d9133226dc6bd89b62b1254cc58b154b2a9a5528aa48d7f168c57d0ae216490966362c852162007400e8c53a161b07ce185c625051b299e5494b19909b106c312051216212c4a2f1c5ec93d32c2e250c4b20111257e3550b05960c2c1c59007a790c6⟩,
⟨5698,0xd9167404960ea06c03241820b00548280132091,31,0x5950a1a127623bc38cc5d296411b164f4cab8154c136e35ec25992bf0a3654ccaa5154921362890ac4954d2c9236d06aa160b2c1858387a790c6⟩,
⟨5718,0x3ec10107f03dc1d20b6,3,0x502093a9417⟩,
⟨5719,0x43a0f907903a81d20a9,3,0x4fb88f811ec⟩,
⟨5720,0xbf02000fe076038818409e03e,3,0x26185948b24⟩,
⟨5721,0xda76c8747c21d0ef07382fc0fe070036819e0ca06082fc13208e044021c10007f03b01c40bc04e01b80c4050006,14,0x88f0e22161a06c08918e8c0da41edc63f87bb19a0229c4c30999⟩,
⟨5722,0xd7a6b1f3a021d07b036019e09904381fc0c205f,8,0x20ba3a2c7100b900b902e5c2f68bf8⟩,
⟨5723,0x3645ac70bc02000fe07903401840b4037,2,0x46d0baa⟩,
⟨5698,0xdd5ec8b3a024b06c03041600a9050026412208003881a80c2048,87,0x40bc5ba904717dc2e046840ecc060c1a009800e6c02dc2bb40950c7818fe31806580d1c2cb6229cb2d16572cac2b5c997032e1d4c3d806510d71111450d8b118e33174a581cb100a7414ec59086a192d9133226dc5aa0d7b03165320a8895252c66338462416212c4a2f1c5ec80120966146caa495902b6657a06c595332a9455c0aa615892a9a26d8aa596491b683550b05960c2c1c3d3c8630a2427a64afc625109b⟩,
⟨5722,0xdd5892c1b00c105002641000710350184090031,20,0x2c8229d06a483a32c84312841b16212c4a4f4c4b20d542c165830b0716401e9e43186e5015c⟩,
⟨5724,0x67401b40d9064830416e0a9050026410e031,5,0x143321462e0871b0836⟩,
⟨5725,0x34d9a3e07903a81b40d906482c0152099,6,0x8ee91c5272e428c85010a1⟩,
⟨5726,0x69b32ec19c0cd03f41b40d0066830417e0bc05d02c014009b04c8238110010,11,0xe7490c8dc8224238808638fe41aa8582c7a783a3⟩,
⟨3729,0x3757b22ce8092c1b20c906082a414009904001c40c2031,67,0x2da057208a4166c2ca45920b1926c42b64b2f13e61a864b644cc9143267026dc6b88d9d174a5810ac4956f2aac553caa095422a8054fca9f16541d2250d0b2e888b24ec59701d1939a1a92581c85410a12140429062514eb2a4a58cc670909b106c312051212bf12c82f1c5ec93d31b683550b05960c2c1c3d3c8630bbd⟩,
⟨5727,0x6c8b58fa6ccfe67401b40d906082dc1520a004c821c080031,17,0x6eb208449a4901139a136e4ec4ac38b821c6a38d86c78d90213620d83b48db4⟩,
⟨5728,0x21d0d486401d40c105f02e01600a0048822010e040,6,0x4db8d7b2b1054ccab8156e⟩,
⟨5715,0x1a6cce8092c3501900b003c81820be05802a414009904882000c2058,20,0x2ca6552c5aa15871b9626dc6b88d9d174a426c51212bf1b683550b05960c2c1c3d3c8631607⟩,
⟨5715,0xd3667404961900b003c81820be05802a414009904882000c2058,13,0x16602ada594c625109b144836d06aa160b2c1858387a790c6⟩,
⟨5715,0x69b33a024b0b003c81820be05802a414009904882000c2058,17,0x9b71b3a5624ab795422a80594c84d8a241b683550b05960c2c1c3d3c8631607⟩,
⟨5729,0x6f5f645ac707002000fe07103081680b0050027813407c037,8,0x16ba2b904520b3616522c90a759525⟩,
⟨5721,0x37afb4ed916b1f47c21d07f03801b40cf065030417e099047022010e08003f81c40c205e02d01600a004d01b80c4050006,12,0x16ba235c5721659166c53aca9296232b525700b308999⟩,
⟨5730,0x1bd7d916bd358f9d010e836416c099047022010e07f03d81840be05a02680f806e005,17,0x69b0d86214049981b0264e06007100b9016ba17205cb8bf60bda527000a0bbd⟩,
⟨5721,0xdd5ed3b645a9bd1f674049621d07f03641980c105f82d813208e04402000e206102800dc062028,28,0x2cb22c58b310d2a163259846a1963318902f1c5ec8d5400280048b05960c2c1c3d3c8630bbd2c4049d84cc8ad72c4a4d54ace93d3⟩,
⟨5731,0x1babd916a6f47d9d012588741d20d9066030417e0b6054826412208e04682000e206a030814006e031,29,0xf7f1e64431c918912a2cb232c068e16572a9e312895f93d30ed236d06aa160b2c1858387a790c6286c23606510bbd17b25444b199620⟩,
⟨5732,0x37afb4ed90e7404960cc05b02000fe07103401840bc058028013809a03e01b80c405000c,32,0x297c0670428093315581eec3400301167212000b70aed025415d063005430c6e229ca6414eb2a0854942988c4817b20050009160b2c1858387a790c6⟩,
⟨5731,0x3757b22d4de9b33a024b0d406401b20c1054828013208003881a80c2031,74,0x34d86ae10a024cc3db81801fc416c45ae85c80ae82e5c5fb05ed2cc834a858c96611a8632c096c8d1c22863650ac295492cc62b5c5aa032e11b03a986e58f60194435c46ce8ba518945270a88909b1890589495f8bd900241da46da162324ec222cb2f96162c0e3550b058f4f218c4f4c51209992ca60e8c6a489642c185838a1b1620177a20d8a759633⟩,
⟨5729,0x6eaf645a9bd1f674049621d0c803f81f00d906082fc16c0a004c824411c08804001c40d406102800dc062028,36,0x130c20b0b3108da1a5423b868e0b1919605984b2c8ad71d4c3128a8895252c6620d86241625178e2f649e98d540024582cb06160e1e9e43185de94362c4049d84cc8d43⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨5729,0x1babd916a6f4d99d012586401b20c1054828013208003881a80c2031,43,0x431c75b0dd31bac598496c8b54136c5534aa78d771c7a55bcab8956d2cc6312884d92bf0ed236d0445965f2c2c581c6aa160b1e9e43189e98a242ca60e8c6a489642c185838a1b1620177a20d8a759633⟩,
⟨5721,0x3757b4ed916a6f4d99d012588743380fe07e83641820bf05e02d814009904702201000710308140062028,27,0x2c9058b0543202c1634b2f0fe42cb253acb1988360a6243186241625257e4f4c5de9607074635244b2160c2c1c222caa78d43⟩,
⟨348,0x6eac4960c105002641000710350184090031,68,0x15ae59785700b542cb232c068e13e611b04b6465111431ae236745d290b12c085624ab795562a9e550caa095422a8054fca9f16612ca6222cb2f83a32c2c50d86a496072c4029d053b0e91177a59686da07691b943550b05960c12c82f649e992bf2c1c5900b10962502b83d3c5120c48218c3128a7595112c66338484d8836⟩,
⟨3530,0x1babd91e7444940e906c03241820be050026410e08003881a80c2031,51,0x311496b92c72598350c69f889912902f205b316002bf42de85d70e3711a822e040113e7110c49d871914182a225478b19909b106c204440396202c3658506510d1e23c24ea89e793b8286450cca1a11df18941b20391161a02221e403dc89d0⟩,
⟨3729,0x3a81b00c105f82e816e0b00548280132087,2,0x9160e31⟩,
⟨5696,0xdd5ec8f3a224a06c03241820a004c824410e08003881a80c2031,64,0x27ba489462292311c144b1c6a18d3c1a7e22644a40bc816cc5800afd15dc2b3856405bd0bae1c6e235045c13e7110c49d87488a2014443728a1a143328644ee09e793aa1a3c476c8ef91e1194436f0a0c0c4a2a225478b198ce1213620d84088f5e0d901c88b0d07900f72258440389d002225880b0d9614⟩,
⟨5721,0x74036018e0b00548280132087,7,0x55c0aa60ed51d7639cc7138db4⟩,
⟨3530,0xdd5ec8f3a224a06c03241820be050026410e08003881a80c2031,52,0xb1643fc0878eca15ae45f0b24130b17ae4e9899996431dce3bb0777965911b8200868f0e3927ce221893b159c2b2038d06df0dca189451d4b198ce12c1e584884d88360c8e3d78b0d9614002236d036407222c3404443c807b9074659001f509d0⟩,
⟨5722,0x6eaf647a9bcd265dc2000e106d03601920bc05c02c01520a004c821c10007903081700ac05402080f0076020,20,0x21e162c56b8d391a7825205e40b6628704ee09d51643189451d4a8f16332c400044afd0e37⟩,
⟨3530,0x6eaf6479d112503601920c1050026410e08003881a80c2031,57,0x58b021e410056b8e0f2666553477615712cb23b6c8ef9648279e2f5cb2d0baf16f42e5046e159c1a3c38dc71c93e7110c49d87488a20144437281d19640189451d4b198ce12c1e584884d883607d42044323961b2c28258440380111b681b20391161a02221e403dc89d0⟩,
⟨5696,0xd403e01e00e906402f816e0b00548280132087,7,0x4cc48be14082ba039447190e36⟩,
⟨5722,0x6eaf6a1b23d3767444940ea06d03601900c105f02c01520a004c821c10007102400f0076038,25,0x12cc228034fc477890627ce221893b16401934166868f0e7a069405d8670909b13a03d786760cfa2870588453a1614⟩,
⟨4601,0xda86c8c1e00d806402f816e0b00548280132087,8,0x2c8047e42cd15702a983aec7108db4⟩,
⟨3301,0x6c8f59217807803a415208003501840b4037,8,0x2c7e33946510cb119d833e8a1c0c4a⟩,
⟨4601,0x1babd91e7444940d8064030417c0b0054828013208704001c40d406102400f0076038,31,0x59204888c9a1a3c2d90ab687ed19ca23bc9f3888624ec47e45eb965a28305444b198ce121363d780888db4196233b067d14382c4229d0b0a0c4a⟩,
⟨5722,0x3757b23d64e7441b40d806082fc1600a9050026410e08003881a80c204801f00f0076038,34,0x4738c800d3639b03618ecc22f447ec9188d43113233942cd0d1e069405d8a4e15112c66338484d96141ebc36d06588cec19f450e042288861d2225846250111⟩,
⟨3530,0x3757b23ce883601820a004c821c1000710350184090031,38,0xb2408dc1a3c2d90ab68edb19ca2f5cb2d08861d2228888fc962114e8372862515112c66338484d8836100a205440896141ebc25844038db40d901c88b0d01110f201ee44e8015c⟩,
⟨4601,0x1b2312503c01d40d9064826410006a,7,0x23704460d1e27ce42a08538bbd⟩,
⟨5722,0x6d4b6460d906082f816e0b0054828013208704001c40d4038,12,0x1a3c4f1c48f91401a16561c7190e351b1e426c6da0bbd⟩,
⟨5729,0x6c8f4dd9d112503c01d40d905b026410006a,4,0x11d64f9c4431276⟩,
⟨5730,0x3647ac90db03c01d40da06c83501700b705902c01520a004c821c10006a,11,0x21e046e13b11a3c4e644068bbd287038847358e36⟩,
⟨5731,0x6c8c2000f207803a81b20d606a03201820b705802a414009904382000d4037,5,0x132f187223acadc8e36⟩,
⟨3530,0x1babd91e7441820a004c821c1000710350184090031,47,0x247c5368d0b27ce21e044616632764598882110481b125534abc95712ada367079c0a222cb438d47358e212cc250e0b108a7423f22ef46e50db428303128670909b106c2014b0a0f5e0d901c88b0d01110f201ee44e8015c⟩,
⟨5730,0x66eb3461a60c804701cc0d0058029c14009904b824411008601d808003a014,8,0xb8c41941720d64065c3f0474e0ea8⟩,
⟨5730,0xcdd65dc4941c00d4069833019008e03601820b005482801320910430184076020,22,0x6b211a820e84500620966227ce46b8b1b058b1d984100823904a08a016047598ebb2c1e426cb060ef9⟩,
⟨3530,0xdd5ec8f3a20c105002641000710350184090031,62,0x9630c42280a4f9c68412cc191c22304f109ec122a205846e0ca2195c33b076d0cfa2870588453a166123f22ef4b310ef90744582cab715682a94561caa015fa1aa8353c6a80d531b941b207af08072c283128a3a95112c663384b0d160d2c1e5848088883607d41e403dc88050e44191c4e8015c⟩,
⟨5730,0xdd5ec8f5921f808083e41e40ea06c03241820b803880f0076037,7,0x227469f8d4325ee1d309a70cfa⟩,
⟨5730,0x1babd91eb243f010107903601920c105c02000e206a03080f0076037,12,0x2c7e226864d0d1e2cc432c46760cfa18945444b198ce1⟩,
⟨5731,0x1babd91eb235379a2080833818209904b02201000760388184082031,20,0x13ec20ac5f20d03125234fc68f12f925f0350cb2c0b162a3c5494b198805102a0e8cb0603ea⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨5730,0x3757b23ce809281b00c906082f816e0a8050026410e08003881a80c2031,44,0x1252347865112ef25e037fc9f3888c2cc4598c68594332280208c84d880510222018088961b0e0e1c88aa7159a2bda5624aa68d7b2a9254ccaa50c4a1afe20d8aa0954c1d7638846d703a32c1858381f509d0⟩,
⟨5730,0x1babd91e7404940d8064830416e0a8050026410e08003881a80c2031,39,0x370c9f3832e11180b7c06a010d0a7416342e40ddd224c4a0c511166228ea58cc40286470022201808895f61af65504aa615492a66552875d8e211b5c0e8cb06160e07d427406250836⟩,
⟨5731,0x6eaf64610107c83a818207203880f0076037,5,0x89d1a7e350c97b92f8⟩,
⟨5731,0xdd5ec8f59210106082000e206a03080f0076037,8,0x2c90226846e0d1e2cc631286708cfa⟩,
⟨5732,0x1babd91ea773a024a11807003200c105f02f016e0a004c821c1000710350184076031,24,0x2cb0350c58b92f11bd84f9c44616631a1645004118c4a2a4a58cc84d8836102a20441d1960c2c1c0fa84e81621⟩,
⟨5730,0x6eaf6460d806082dc1500a004c821c1000710350184090031,47,0x3a981b90ad8066c043c2f6853a0b1a17206a18ddd224c4a0cb320a742cc435ecac495412a665538aa6954c2a94552475d8e21189451d4a3e1633106c205432380111b5c0e8cb06160e1b940fa840301110e0e1c884e8015c⟩,
⟨5732,0xd9184041d40e1060810406e031,3,0x347840112ef⟩,
⟨5733,0x6c8c3f010007503601920b8050026410e078,5,0xe4c254a4d3868c8d1e⟩,
⟨5734,0xd64e74023c0e106c03241700b0050026412208703c81840b203b,9,0x15411b9855304a98b632c9036b85ca0b7a⟩,
⟨5735,0x69b81740b605400d8058028,6,0x367120b11102204b0d0706⟩,
⟨5736,0x1ac8d37668832011c07083241740b0054028012208703080f0050020,8,0xdf8375008e8dcc1b860044b0d8707⟩,
⟨5734,0x37afb23d3767404cc24a08003c01b00c905c02c01500a004c824410e080035018407c03c01d80dc050020,28,0xa7411582e4058d093a38bc25a84ab2a965500b34166617622ebc46e16652bdc3c608098c4a0a3651d4a3e09d02c1c36fc4b093e7⟩,
⟨5737,0xe084d82000f907083601700b6050026411408801f00e006e032,10,0x2358d0b093a42dc75d904e2bd6552c78f1587⟩,
⟨5738,0x353ba6ecd104701b00c105e82e81600a805002641220870308104050020,15,0x3a9856c15411ba8043caa606fc0b1a383c90a10ff2094426c0088dae⟩,
⟨5737,0x6f5f647ac9ce807042000e106c02e016c0a004c822010e08003881a80c204101f00e006e032,19,0x58fc64d04aa1a3c552cb3495870a3651d4a4e151119c236fc93b0cb119d850e067d0c4a⟩,
⟨5739,0xdd5ec8f53b9a212506401f20e106082fc1600a8050026412208e04381c40c203c01d80dc050020,22,0x6a19231113a1bf069f8f7f211416340878ad81d4c3a6062514752c6604444e800111b5c258467d1621⟩,
⟨5739,0x1babd91ea773a024a0c803e41c20d806082fc1600a80500264122087038818407c03c01d80dc050020,27,0x3d9078e8f7f20801bf02c6853a0ace0cd82f305c81ba8374c1b9166b162e37b0a3e109b1b7e59a84b0960e13a00444a3a9633⟩,
⟨5739,0x3757b23d4ee74049410007c83601820bf05b02c01500a004c824410e07103080f807803b01c00dc050020,18,0x685846b216e12748270ebb1c1e57acaa595402cd65270b19909b1b5c4f9c93b0845⟩,
⟨5730,0x3757b2306c03041500a004c821c1000710350184090031,66,0x2c6810f1efe2b605e98ea61d3048c4aa08d432a98254c4628b632c902ec45bd0b9411b83478b3591402cd259a86588cec19f450e0b108a742ccc5990422966727ce49d8b3109610e0e2018625147528f85444a92963319c2044484d88360f20201440a87221022191c6df80111b5c0e8cb06160e1b940fa84e8015c⟩,
⟨5734,0x67401d40d806082dc1520a004c824410e031,17,0x140820ac3ce076a8e511c0655c0aa615491d76594071a8e6b1c4220d86df8dae⟩,
⟨3026,0x6f5f3a024a0e407101c20d806a03241600a9050026412208702f016c07c020,18,0x29d83360b1a17201b90df31bee3730aa0954c17a451d4a3e160e202647686de0dbf⟩,
⟨5737,0x19d00e4071032011c07203841a80c905802a4140099048821c076020,7,0x3fb09858ddc023837300088dae⟩,
⟨3026,0x1bd7d91e7404940e106c03241700a9050026410e08003881a80c203e01b80c404000a,47,0x389440e8ebb1bcc55bcaa595402cd25864b0d962016cc0af85e4164c17a42ec45bd13b8279e33d49d508d411b85670ac811da23bc328868f0e371b783c6462514752a22338441b07900f7236fc6d703a32c1858381f509d0⟩,
⟨3865,0x1b23d3689282f010007c83c01b00c805c02c01520a004c822010e0800350184090037,10,0x3f6956d19ca2d905eb962102ec29d06250dbf⟩,
⟨5738,0x1a6c125036017a0b80500264122087,4,0x1c1e36188250dae⟩,
⟨5739,0xd9186642000ea07083601820b00548264110078,11,0x4fbc68c8ec62bda55c0aa6954c2a94426c76e8d1e⟩,
⟨3865,0xdebec8f34424a06c03201820b6054828013208704001e00e206a030812006e031,34,0x8fd15721a1629b8766046b1c4a1274827117a1d76383c6f3166b108a202078c8d1e29385444670909b106c201440a8dae074658301f5166427ce49d84e80c4a⟩,
⟨5740,0xdd5ec8f5939d012504001b00c105802a4140099048821c0f207103501840bc05c02c80f006e020,42,0x29d841201a816347f18bd30b9048c489512b52280350c6bd88c52b125504aab15332a9e32c4aa6954c2a9455246761648169033e8a1c0c4a28ea5444a92963321362740b070dbf002236b85ca0b7a⟩,
⟨5741,0x1c106c02e01600a90500264110087,9,0xe251d983aec823956f2a963c78ac38dbf⟩,
⟨5742,0xdd5ec8c3f810007903a81d20e104e82000f20720350190070037,11,0x444c9ff0929280a319c4738c8e196231346760ca2⟩,
⟨5743,0x2f008003c81cc0d0038,3,0x24a06778cee⟩,
⟨5742,0x6eaf647ac8d4de9b33a019908003841900b805802a4140091044021c10007903881a80c204101d80e006e020,28,0x26625008647166e189a59bc2c68182021e328856b8ba502385738ab815412bec5530aa50c4a28ea5444b198ce12c1c00446920961⟩,
⟨3026,0x3757b2306c030414009904382000e206a030812006e031,47,0x14e82e404121c4011402c68ebb1c1e12d4b37062614e85884b360bb1175e237078c8a7617a4599028d9475295258cc67082d60222426c41b0805102a20443238dae27ce49d8b33166207465830b0703ea13a03728625015c⟩,
⟨3865,0x3591a42cd106402380e106482d81600a0048821c0c203c01b00b8058020,9,0x7aa0f0e375008e8dcc1b860044b0d888b⟩,
⟨5732,0x334422506c02e01600a90500264122087,7,0x38947f50ebb1bcc55bcaa58dae⟩,
⟨3865,0xd21668849411c06c03241700b605802a4140099048821c0c203c01b00b8058020,11,0x50e08ef0f191c6e36f06250dbf27ce49d8aa01664⟩,
⟨5740,0x1babda86c8f5921010708304100071030813c07c038,13,0x97e124c32685948d031a3c350c69f92ef25e24bc0a929633⟩,
⟨5742,0xd91eb2449410007503841b00c105802a4140099044021c0f006a,9,0x15e91c9e2d90657166b1a3c36fca1c0cfa⟩,
⟨5744,0x33a019008e0304160091044021c0c205b02080f004001d,6,0x2de832e082e0ba006a0011⟩,
⟨5745,0x34801a805b02a413209104380d805c02c,4,0xf0e3fa844387a9⟩,
⟨5746,0x34840bb05b00d805c02c,4,0xf0e1ea89099230⟩,
⟨2310,0x3757b50d91ea773a024a0fe066432018c08003201820b605802a4140099048821c100079038818407803801b00b8058020,35,0x4b189fe13fe2222319c2c68182021e34fc56c09060238250cb3887ed2ae035ecaa61549189451d4b19909b13a058380088dae27ce49d84459621193459c8b0d0111⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨2310,0x1babd9183601820a004c821c1000710350184090031,49,0x9112c9012a84830c9a2cdc59b06588cec19f450e058b962114e83c646f615f72a685500b32088b17a44f9c93b16662cc45060625051b28ea58ccb0d0111213620d83c807b9100a205440886471b5c0e8cb06160e1b940fa84e8015c⟩,
⟨3026,0xd9189282f00ea06c82d813208003881a8090038,20,0x16ce2e14b108918173429d048a891f1116347847590b3215a42ac9f3927628302ef48fc8ce1⟩,
⟨5730,0x6d4b6479d012503641820b7054828013208704001c40d4031,13,0x10b327ce3478419091f1444342cb2d1650106c20144e80bbd⟩,
⟨5734,0xd91eb274da0ea070836413208003881a8090038,13,0x91017ae326848a939b14da42b48558bbd196233b067d1438⟩,
⟨5740,0x37579d012506642000ea070036c1820b7058028013209104380ec070020,23,0x16340868ddd228245006bd85c12b125504afb15332ab65534aa6154a2a92426cb0700111b5c388444613e7⟩,
⟨2310,0xdd5ec8c1820a004c821c1000710350184090031,55,0x2d78090051e082401d429d05c805da16346f104501bc63624b360bd721643478b3188dc111821349f396662c4229d04b08707100c59885e911f9177a24186d7001128303128a3a947c2a2258cc6708111106c201439108110c8e0e8cb06160e1b940fa84e8015c⟩,
⟨5730,0x19d011806a034c19806c03041520a004c822010c031,17,0x1075106835908d70ecc208e41282c08eb31d76426c41b0f571aa8582cb06160e⟩,
⟨2051,0x6eaf6460c105002641000710350184090031,40,0x100632886570eda19f450e0b108a7417a447e45de96622ade552cab38ef92a865500a9f06f6106235506b489060746582cb06160e1b943128a88963319c2044441b03ea100a1c884e8015c⟩,
⟨2310,0x1a9cd21668849411c06c02e016c0b00548280132091043818409003c01b00b8058020,3,0x29d078c888b⟩,
⟨3530,0x6eaf645ac713309283340d806082fc13a09904382000f206102c80f0076037,15,0x4348714112a2222350c69f889912902f5c5d78baa2a3c58cc9f38961⟩,
⟨3865,0x1bd7d916b1c10007903401840b0050027813406e020,6,0x31a0ae616442360a759511⟩,
⟨3530,0x6eaf6459d013309281b00c806082c01520a004c824410e08003c81c40c204801f00f006e020,39,0x450044d0dca17543c646510ba52ae0553025a858d021e2b5c08e0961163a59a83130b162c4029d053b051b28ea52a4b1989d02c425894008966d1b6855446f615402cc8583884d93e7⟩,
⟨3865,0xd91674049411c07503841b00c905c02a414009904381c4062020,21,0x161b10105880b34943627545670ac811da23bc38dc6de0dbf2a8059901d1960c07d42740b070836⟩,
⟨5737,0x69b049419a0c803841b40d806082fc1740b005602a414009d04c824410e061,7,0x30fc7140dcb21a43f1089091fc⟩,
⟨5747,0x33a024a0ce06683200c105f82c015a09d04c8244110087,4,0xb7a17c87bf8fe3⟩,
⟨2060,0xd90e9b33a024a08003c81e00e106c03301820ba054828013a099048821c1000780390184062028,33,0x120521cc20303791084246246a0b3491fc2ce6450040889d02cda5500aa895572ba657dcb32166a2cae2e94ab8154c1b6820d8aa484b50a36583884d8c4a⟩,
⟨2060,0xdd5ec8b3a024a06c030416c0a9050026410e0800388184090031,54,0x4c38b29164825606a18d3f25e24bc0406058d021e2b5c08e096119f050d8b118808162c58806e50a7414ec3c644830dec2a8059901d1960c2c1c3128a3a95252c663384b0d0111213620d81f507900f72205439108110c8e2740b10962500224f9c93b0db4⟩,
⟨2060,0x6eaf64424a06c030416c0a9050026410e0800388184090031,47,0x55c076d954c2280383c87f90400b16043c56b930218823bb01d18ee72cb236f08ef159c286c38dcb10096114e8586c4039614101859b46da0c4a28ea58ccb0796120222426c41b03ea0c8e2740b1096251b7e00449f39276⟩,
⟨2060,0x3757b2212503601820b6050026410e0800388184090031,50,0x900b5d082401d428f053a05da1720228058d1c5e383c25a84aa2a965500b3403a3108a36d4b10160c2cce29d0b0d960e12c21c1c382880610184f9c93b051b28ea51f0b198111213620d81f50790100a1c88408864713a05884b128011⟩,
⟨2310,0xea06c030416e0b00548280132087,16,0x281038c882b0f381daa39446ce15702a98552475d8e351cd636d06df8e21⟩,
⟨3530,0x1babce809283f81c008003a81c00d806082f016e0b0050026412208804380ec070020,14,0x86858d0b9037748a08de51aea426c0088e2112c2583844613e7⟩,
⟨2060,0x1babd9109281b00c1050026410e0800388184090031,64,0x178e17045c805ef0c6618ec5f2061e1a7e4a2c97c8d432cb0342c4118a221b942c586bd8d7f168c59a0ac495412bec54ccaad954e2a9a5530aa51549074639046da96202c1829d0b0d960e12c21c1c3828806120c38844060c4a28ea53aca929633022220d81f50805102a1c88408864713a058a0b109625⟩,
⟨3530,0xd646a6f4d819008e03401740b005482801220880438184078020,8,0x23f8375008e8dcb1d380044b071614⟩,
⟨3865,0x1af6d4de7404941ce0ce066023c0e106f036c1ac0d00608274132088043818407c020,14,0x2f78fb208ac172087085671bac389c24e90cb21083ad887f9606⟩,
⟨269,0x6eaf4d824a0fe04001820bf05e02b007603801b808003a005,7,0x4342e41231224247f0b0a0961⟩,
⟨269,0x1babd646a6f4d824a08003e01e00d006403041780b00548280132091043818407803b01c00dc04001d,26,0x99893fc1cd8370808e8fea22f404348a000112c1c5850ae815fa1bd05624aa10ba52ade55006e514752c6636d04b0909b⟩,
⟨269,0x3757b2212503641820b605482801320870388184090031,52,0x23423b303c41186021a163478c956f2a965558aa0153f1b9456b86f403a32c1658304b0960e2160222c40416142c4029d053b10b3188642b461f0c44214e4f9c93b147528f858cc670909b106c0fa83c80805102a204432389d02c505884b128db4⟩,
⟨3530,0xd6404701c20d906082dc1600a905002641220870308120078020,15,0x49f46e5114014e829d861f0c44214e426cb108d8f1b685500ac38e35⟩,
⟨5710,0x6a733a00f807903c01c00d906b03201820be05b82a4140099043812006202e,13,0x15702c8055303d9164e20844e98b0c932f14e856e471b0836⟩,
⟨5736,0x35edac8d3686402c00e006b03381600a0048821c100071030816004001f,4,0xc6e17bc5a3161b⟩,
⟨5710,0xdebebdb5919d013383dc1b20c105b82a4140099048821c1000710308120082031,51,0x2b648088b661b88169c197051e08240b9029d08082cd0043c228058d1c1c378caa695711db417046bf91de2cb84280b2713c710645838625147c29d633843dc962100222ef46da0e362a80557471a9433276237283238811106c51d4482088c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨5710,0x3757b2212503041520a004c824410e0800388184090031,49,0xd3f25f22f906a185c616482c58b340df80c6c18dc6bf90a4168c29d0b0d961422805938482088c27ce3728a3a94eb2c665848088909b1022191cb1416212c4a3884aa0155d2b0e38d49d888181b1e36d041b09d0177a3128086880c⟩,
⟨5724,0xd916b1c2c00e004001c40c205a02c013c04001d,6,0x5ae85a7164018d831b8b1d⟩,
⟨269,0x1babd9109281820a9050026410e0800388184090031,65,0x5ed066c350c29d12900b8c4fb86ec0372260806c07730e8626642c58b2e0ad7021e162c75b154d2ae255b476d0bd723bc429cb1010a414e8586c40396142c1c58301d1964e2866567040c0e361cd6363c710810d1b683128a3a947c29d658ccb079612022220d81f508150c8e2740b109625002800445de880c⟩,
⟨5710,0xd7b6b234db9d012505802000e006b03241820be05e02e81600a004c824410e08003881840b0020,11,0x35fcb3415420b9056246f29140213636d493b13e7⟩,
⟨5737,0xdd5eb234db9a20c804041c00c906082c014009904b024410e08003881840b0020,14,0x97c8d3f1a862f905920b160c6c18dc6bf8b4629d658ccb0d8db5⟩,
⟨5710,0xdd5ec8b4db9d012503801b60d606483041780a004c821c1000710308160076031,42,0x5ae85a70a3c104829d04500b1a36246f185bf2a96556caa0153e2cd259384820818189451d4a3e14eb2c6620d840886472c5058944b096202c3636d45eb83a32c1858381f509d01118388493b13e7⟩,
⟨269,0xdd5ec884940c1050026410e0800388184090031,30,0xb360e1014424128b27127627ce0e8c85090a72c18429053a160e0e0e1c14403010d177a20306250111106c0fa840287220c8e2740b109625⟩,
⟨2060,0x12503c81d40d806482e01600a90500244110086,11,0x4f9c93b0eb0234846b46ad13f323bc3570ace0a64⟩,
⟨5710,0xd3702a010c028,6,0xb06160b2c1c355038286f6⟩,
⟨5740,0xd9165e012008603880c4058010,3,0x35501d10779⟩,
⟨269,0x37560c105002641000710350184090031,33,0x127623484f9c6ad10a727e620306ae0a642cd83c14b2714362c4029d0b0d8d69021a5884b1288030e441e401f509d002b83128b06960f2c24044484d8836⟩,
⟨348,0x6c8c46021d0fe07e03d010007f83f41e80f007503601a80c1050026c132078,16,0x25da438c9e811b22cae4e649dc940d254a4aa068c96651a3c426c6a70f4f⟩,
⟨2051,0xe083601700b00548280132087,2,0xb368db4⟩,
⟨3418,0x1a6c12582a00e2031,3,0x259030b9614⟩,
⟨5741,0x34dc24b08003fc1fa0ea06c030414009903c01c4090031,35,0x25889cd163a1c441c1475d96491b6a588053a161b1ab4200cb10962502b841088270f1e19c25848ac50d4e2b0a3d3c863154b2b9a57acac395f62b0c451884d8836⟩,
⟨5748,0x1b23d3686a01f20ea06c83201700b0054826410e048,7,0x47d03f693cf2c4222c453a0db4⟩,
⟨5749,0x1babd91892c44a22110e84001e00ea07003641900bc05c02d81600a904c81f00f0048,27,0x40a4820117a21da34f090212c0272c2e9493113d3257e5850b3a143f215c42b068f0d3f2ade5734add95f61b6835387a790c6⟩,
⟨5750,0x2250fe07b02000fd07803641aa0cc05e02e01640a9,7,0x48148bd117c258c45a49d193a5⟩,
⟨5751,0x375624b112888443a19008003641900bc05c02a414009903e01e00e206c0308140090031,44,0x60c05b05720b752cec2b5c1970ea61ec035c41d18d49178e4988b06096417b24f4c95f960e2c0e585053a16212c4a59d4b100a7618945320b198ce11a7e3120ab795d22bec00446da0e35106c35387a790c6⟩,
⟨5751,0x375624b118089444221d0c804001b20bc05c02a414009903e01e00e206c0308140090031,27,0x410081490ed22f44b1c69e120424de50d0a1913cf27e639e48500f2e2cee312867088361a7e31206a70f4f218c55bcadd95f6⟩,
⟨5752,0x6b244601fc08003fc1fa0d905e026c132078,9,0x12c727a04388858943f215c3478a1c1625⟩,
⟨269,0x1bab06082801320710350184090031,41,0x163a12c44f4c37f8a711a3c42a085090a014e85884b3c0d5a2cee59b4aa115f62b145624ac315872b0a451896610c61a8634fc4e8082f185c30c06178b4413f23520086883618945848088909b⟩,
⟨5741,0x1babd91ea773a010007083601820b0054828013209104382000f20710350184082030,48,0x57648c495a8fea023845001a50ad825982f5c73607a00fca1fa033116481900315c4f487c4164e1f703f787e7163a2c5c6f615402cc851d4a8215112c660b580888dbf002236d0401909b193432c46760cfa28705884625160e⟩,
⟨194,0x3757b23d4ee74049410006c03041600a9050026410e08003881a80c2030,52,0x18410183038999228043fcafb15562a9e1634aa7154a2a922f5c04c8b482c902ebc5bd0b9413d233283ee07ef078610081d1966d2c185838a3a95042a2258cc6df80111006426c49609d0193459b89f39276120c36d06588cec19f450e0b108c4a⟩,
⟨5741,0x37afb50d9188903500ff075030417e0b805802a411008704001e40d005902080dc060020,15,0x39b06400ecc11ce45e84940f340c2a48c495a8999295254446df892c⟩,
⟨194,0x1babd91ea7449410006c03041600a9050026410e08003881a80c2030,43,0x1e9069f877f25984500b36954b1a860d282fd8b480f981fbc5eb866216f42cf446a163f11b822180610c9a2cdc52a4a8215112c66338408889d01b68200c84d93e724ec24186588cec19f450e0b108c4a⟩,
⟨194,0xdd5ec8f53a24a06c03041600a9050026410e08003881a80c2030,22,0x4f6892613d832684960d031a3c34fc97792f0018432c46760cfa2870588467089d027ce49d84830c4a⟩,
⟨2541,0x1babd91eb1f4d824a08003c01b40d806082f01600a9050026410e08003c81a80c2030,48,0x125023b8651112a1a722e9429815702a9e57e886e05672a98552478f8e28222212d4820058d0b42350430106070c2a198846e0d240a3652a4a8896331b7e36d09f392762c585838b0a08941116241862509d013324500401909b⟩,
⟨5741,0x33a01980a003601700a004c822010e08002080f8070030,8,0xb901640710058d1d7612d428d960e⟩,
⟨2541,0x6eaf647ac7d3609282000f006c03041780b0054828013208704001a80c2030,37,0x11fc1f2843408730f66210841003e5058d0f5a168430106070cc427b446e15f62aac59acaa5166d13324500a5496331b68200c84d93e724ec5838b0a08941116241862509d0⟩,
⟨5738,0x3757a6c12503601820bd050026410e061,14,0x4d83a30b1a34fcb3510ff259851d4b19909b00225830b071614⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨194,0xdd5ec8c4940d806403041600a9050026410e08003881a80c2048,27,0x19882fe08e012e834786a18d3f25de4bc497809ed2cd4222c53a00c229525444b198ce1021a2740b100a7627ce49d84830c4a⟩,
⟨2541,0x1a6c125067033419006082fc160099044021c0c2021,12,0x2ce644841d185c80b1a0f0c2e5859913a05830b071614⟩,
⟨4134,0x6eaf4d824a08003601820b0054828013208704001c40c2030,52,0xf80d881d187dc16a859cc651102623f82e9486e0e28222241003e5058d0f5a1684301060713da571cab815412aac553caa5954c2a945524b3689992280516ca5495042c6600446da080321364f9c93b166a1128222c4830c4a13a05830b071614⟩,
⟨194,0x6eac4940d806403041600a9050026410e08003881a80c2048,30,0x1d186500786180845509741a8634fc62092f125e04098b0608942c1c222cb0a0a742c42589406113e724ec241862514a92c66426c08689d0⟩,
⟨4134,0x6eaf5920fc07502000f20710350140082030,14,0x62b8c890fd024a43ff0c9a12585410b199625196233b067d1438⟩,
⟨5742,0x3757ac9cd104001f80e106c02f01700ae05602a414009904382000e206a0308104060011,27,0x4340842129d23c832b868f10261e6457b8aa48f1d1e3e12d4820058d013634fc625051b28ea58cc6df80112c4a50e067d0402⟩,
⟨2888,0xdd5ed435939d012504001fa0d805702b01520a004c821c1000790388184060011,22,0x1f20bd3169059205bd0b9413d21ff862514752a085444b1989d01b7e36d0b128cec19f450e0b070402⟩,
⟨2888,0x1babd64e74049410007083601780b805702b01520a004c824010e08003881a80c2030,25,0xecd1c4a411c75d8f1f2ae45538af711e7195c34785a4166e07465830b0709d01b7e36d0b128cb119d833e8a1c0c4a⟩,
⟨3027,0x6eaf5920fc07082000f20710350184082030,6,0x59e902613d831286709625⟩,
⟨5742,0xcc84001f20f207503a01c20d806082e0152088,10,0x8d80ecd27e44eec8c391e52bda55c0aa6954c⟩,
⟨5751,0xd6484001d40e106c03041520a004c821c0f006a,16,0x2ae43b34af70e25208e392475d8e0f2cdc32b868f109b1b685894a1c0cfa⟩,
⟨996,0x3757b50d64e68849419908003f41760a004c824011408003c81c40c2030,15,0x27a43ff03e408040e8cb060c4a2a085444b1989d02c4a33b067d1438⟩,
⟨5753,0xd64e9081d40c105881fc0e206f03681a8050010,5,0x7a018ae0e3064407c9⟩,
⟨5753,0xdd5eb2748419908003f41c20c105f02ec16208003c81c40d406102800c0050010,23,0x311496b13d6257a350cb3c8cca19a01fbc3ff15042c6632686588cec19f450e062516252bf65524afb154a⟩,
⟨5754,0xd91e9bb3a22660db03a81760a904c821c10007903881a80b0038,9,0xe1b24d038846858886123e2370a0c0ce1⟩,
⟨5755,0x3757a9dd37674433210007e83841820be05e02c415209904382000f20710350184070030,38,0x963140426dc319c56c07a00f3a1dbc1b1007c199459e43f787fe0cc42cf4b3d15f62af25528aa4945b2a0858ccb0d0769002231244b091c7193432c46760cfa28703128b129621⟩,
⟨5755,0xdd5ea744940e106c03041620a9050026410e08003881a80c2030,35,0x58fc5eb88862736388471110421d76383cb3d8bd3193424b0b3b8b482a2258cc6708111213636d09308a1b143827408dc11bc200458946588cec19f450e0b108c4a⟩,
⟨5755,0x6eaf53a24a06c03041620a9050026410e08003881a80c2030,55,0x2f344628d4325162d9c821102822f8319c684163f11a824384fe8a031934342c68f1058239c49a0af68f322af25534aa515491d7639ac710889424ec22309f3967b196233b067d14382c4a588462515112a4a58cc670909b1b7e36d09308a1b143827408dc11bc⟩,
⟨5756,0x1babd2003f01820b1038818408203801800a0022005,11,0x1b2c1b080b612e8181c69f807c28b658cc20103c3⟩,
⟨5757,0x34d80d805f02ec1700a9050026410e036,9,0x154d2afa3aec43b92681cd638844458db4⟩,
⟨194,0x375624a06c03201820a9050026410e08003881a80c2048,37,0xfa12ab60b6c06a006c2a92163475d8fce1c4017201a8167d06e401f01e1840207465830b0711c82c2829d0b3d90021438286c0610db40022516ca3a94a92c66426c08689d0⟩,
⟨5755,0x6641600a90500264122086,7,0x3d807a00f3f2a823538aa61549⟩,
⟨5758,0x19a20a004001820bc05c02c014009c048822010c0800308104070030,12,0x22803a7c4cc8f401eac18086aa05990b42582c2c6960c⟩,
⟨5759,0x1a6e0a004001b00c105e02c01520a004c824410c0800308104070030,22,0x6b21074235046b87660581228055b8ab415871a9e35407af160e2cfc41008238ebb1d6659ec77c909b⟩,
⟨5760,0x69b833214008003041780b8058028010c08002080e0060018,14,0x2d08602094a2664b0711401ebc19b4ac495561a9c5534aa51549⟩,
⟨5761,0x37afa6ecd106601b00b8050026411608003c81c40d006102080f8060011,15,0xac0759820d20801db42c6879712940ee8301145b2952541049603c3⟩,
⟨5762,0xdebea774dd9d012503f41c20d806082c0140099048021810007903881a00c2030,58,0x9b18acc26dc2c5c56c01ce062408200e582b00000166004c84a52b485558ac3114012e62664b409648175e2de85ca0cca13d21fbc3ff0f5a1e7e0f0c2010d540746582cb06160e1894516ca3a95042a220b58b128cec19f450e0b108c492d004bc0966092c13a0426ca54851b⟩,
⟨5762,0x1babd4e89281c20d806082c01520a004c821810007903881a80c2030,45,0x2b01d660834820076f0b161e5c4a503ba0c0426648a003c32b0e0e88b058d501aa83d78b4116802cfe4bc09660bd30a36516ca5495042c665834b0796120222426c49609d0193432c46760cfa28703128b129621⟩,
⟨1564,0x6eaf59224a07e02000f207103501840b2030,12,0xc3819688130d3f13a032686588cec19f450e06251625⟩,
⟨5763,0x6f5f4dd9d00cc03601700a004f026412008604001e40e2068030810406e030,8,0x1aa85a041d1960b0bac58302e4160e⟩,
⟨2917,0x1bd7d64e9b849410007003601820bc05802a414009904302000f207103401840a8030,32,0x6481dbc30087ef03fe08341e18402074435507af168305602d946b096802cfe146ca2d94a92a085834b079612213624b04e8127611a822309f39511⟩,
⟨5759,0x37afb50d9181fc0f2071030816c082037,4,0x179a2314a889525⟩,
⟨2917,0xdd5ea744940d806082c01520a004c821810007903881a80c2030,25,0x12f916ca350c966167f0c382de8b1f88dc11184f9cb410c9a2a2258cc670811113a058946588cec19f450e0b108c4a⟩,
⟨5760,0xd91e9b833214008003e41e40ea06c03041780b805802a41400860400104060018,11,0x21fc8e70f561eb03d5c44a15ed1a9c5a00aa69549⟩,
⟨5762,0x6602000f907403601700b00548280132088,6,0xaf612a52ae041382c08eb3⟩,
⟨5763,0x6f5f593a6ece8092833010007c83841b00c806082f01600a004c824011208604001c40c2030,29,0x87f1ac217ec2e4076d03980734000006c0622161c7ab0f581eae07fc10403c3080435501d1960b2c185838625145b29520b584e802b0⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨5760,0x1bd7d64e9b849410007c83a01c20d806403041780b0054828013208604001c40c2030,23,0x46c09f911632776461c8f2956e2bdc35486a78d531ebc5a0c77c96822d0050e0b1289d02952146c625109b⟩,
⟨5763,0xd91e9b849414008003e41e40ea07003601520a004c8218100030,7,0x20007af0d532bdc473893b13e7⟩,
⟨5760,0x3757a9d12504001f20e806c03201820b0054828013208604001c40c2030,47,0x3ea089805c8162e07300e700000410100804d83a3094a5830b070ef905603d783368f402d0435886a9955a2ac05538af495ee1a7e4a9451012cc259e5a00b418c4a0a36516ca3a94a92c660b58088909b13a05894a1c1621⟩,
⟨2917,0xdd5ea744940d806403041600a9050026410c08003881a80c2030,27,0x3be42b4956e2ad055281d115ee1a9e35506a983c30cda1874b400cae1a3c2d94625160d2c1e584808889d02c4a50e067d1621⟩,
⟨779,0x6f5f53ba6e12506641b00c805882b81580a004c824010c08003c81c40c2030,51,0x3a542e4087f0560176c45682080eda1e1c18583110396000004c8b370c2859203e089e90ffc10081dd05a107461294b06160e1ebc19b47ac15561a9c556caa515491894146ca2d9475295253aca82151105ac58946760cfa2870588449609d0⟩,
⟨1432,0x6b273a019808e03601700a004c82200c205b02b0150078020,5,0x58d20801660759960e⟩,
⟨1556,0x37afa9dd3767403300fd07083601820ae056028013209004302000f20710340184082030,57,0xacc26dc4d8cad20ad8162e5570193836a1e9814b42e4087f129c15442ed88ad0eda1e1c19201ff04100ac02cc0bb1175c59205bd0b9419941f044f489730fde1ff87ad0f3f1eb05a041e184021aa80e8cb05960c2c1c3128a2d94752a08544484d962519d833e8a1c1621⟩,
⟨1563,0x35939bacbb86602380d805c0280132088030816c082020,6,0x2c585a12080186c759960f⟩,
⟨2871,0x6f5f593a6ece886601b00c105882a414009904302000f20710340184082030,32,0x6481dbc0ff820d0560186cb2409e90fde1ff81e184020744582c4b08d54238e3d78625145b28ea5410a88960d2c1e584884d962519d833e8a1c1002⟩,
⟨779,0xdd5ea744940d806403041520a004c821810007903881a80c2030,48,0x3fe0ac019205980eda59205bd0b940c0227a430a07c112e61fbc3ff10262d020f0c2010d540746582cb06160e166e0c2c64d092c28b651d4a5495042a2258cc088909b13a058946588cec19f450e0b108c4a237046f08010b65⟩,
⟨1432,0x1babda86c8f4dc19908003e41e40ea06c02b81580a904301c4082030,16,0x12e817f069f8d4310fe479c8f411ce0cda3d60af68d4e2a9a5524a549633⟩,
⟨1556,0xdd5ed43647a6e08003e41e40d805482401140860388184082030,22,0x2fe088612e8583869f8d43078658308f391e8239c0e88b0595ee1aa8354c62514a92c665834b079612⟩,
⟨2871,0x37afac9d37069833c0be057029c140099045821810007d03881a80c20410180074028011,26,0x1a087c60b9a1db40e6053a0b903d2c6b20c8e0622315c173841212d200002d6809b189451d4a8f02d60cda3d782d086c3⟩,
⟨5760,0xdd5e74033c0e1058822c10007102080f006e030,10,0x2e40f530bac350c30105fc112852a4b19866d⟩,
⟨2871,0x3757ac908003e41d00e106c02f81780b805882b81580a9050026411608804302000e206a0308104060011,43,0x332896187e9279632009cd91a420d021fcb400d3f166e3b34afb156c2ae455802d095ea2bdc163495290402084411c82704501d763acca8216330b3032c46760cfa287058946250f582c1c3d780888402⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<91 then (if page<45 then (if page<22 then (if page<11 then (if page<5 then (if page<2 then (if page<1 then 0x7e00f801e803c007600e801c8038006e00d801a8034006600c80188030005e00b8016802c005600a80148028004e00980128024004600880108020003e007800e801c0036006800c8018002e005800a8014002600480088010001e0038006800c001600280048008000e00180028004000600080008000 else 0xfc01f403e007b00f401e403c007700ec01d403a007300e401c4038006f00dc01b4036006b00d401a4034006700cc0194032006300c40184030005f00bc017402e005b00b4016402c005700ac015402a005300a40144028004f0fd60138026804c009601280248048008e01180228044008601080208040) else (if page<3 then 0x17a02f005d80ba017202e005b80b6016a02d005980b2016202c005780ae015a02b0b3e00ab015402a405400a7014c029405200a301440284050009f013c027404e009b0134026404c0097012c025404a009301240244048008f011c0234046008b011402240440087010c0214042008301040204040007f else (if page<4 then 0x1fc03f407e00fb01f403e407c00f701ec03d407a00f301e403c407800ef01dc03b407600eb01d403a407400e701cc039407200e301c4038407000df01bc037406e00db01b4036406c00d701ac035406a00d301a4034406800cf019c033406600cb0194032406400c7018c031406200c30182030005f80be else 0x28004fc09f013d027804ec09d0139027004dc09b0135026804cc0990131026004bc097012d025804ac09501290250049c09301250248048c09101210240047c08f011d0238046c08d01190230045c08b01150228044c0890110021e0438086010b021404240840107020c041408201030204040408000ff))) else (if page<8 then (if page<6 then 0x30406040c0017f02fc05f40be017b02f405e40bc017702e805cc0b9017102e005bc0b7016d02d805ac0b5016902d0059c0b3016502c8058c0b1016102c0057c0af015d02b605680ac815802ae05580aa81541864054c0a9015102a0053c0a7014d0298052c0a501490290051c0a301450288050c0a10141 else (if page<7 then 0x38607080e08a6a038006fc0df01bd037806ec0dd01b9037006dc0db01b5036806cc0d901b1036006bc0d701ad035806ac0d501a90350069c0d301a50348068c0d101a10340067c0cf019d0338066c0cd01990330065c0cb01950328064c0c901910320063c0c7018d031858f40c48188030e06180c28183 else 0x4060808100820003fe07f80fe81fc03f607e80fc81f803ee07d80fa81f403e607c80f881f003de07b80f681ec03d607a80f481e803ce07980f281e403c607880f081e003be07780ee81dc03b607680ec81d803ae07580ea81d403a607480e881d0039e07380e681cc039607280e481c8038e07180e281c4)) else (if page<9 then 0x48609081208240047e08f811e823c047608e811c8238046e08d811a8234046608c81188230045e08b8116822c045608a81148228044e08981128224044608881108220043e087810e821c0436086810c8218042e085810a8214042608481088210041e0838106820c041608281048208040e08181028204 else (if page<10 then 0x5080a0c1410281050009fc13f027d04f809ec13d027904f009dc13b027504e809cc139027104e009bc137026d04d809ac135026904d00998132826404c60988130826004be097812e825c04b6096812c825804ae095812a825404a609481288250049e0938126824c049609281248248048e09181228244 else 0x5860b0816082c0057e0af815e82bc05760ae815c82b8056e0ad815a82b405660ac815882b003080abc15702ad05580aac15502a905500a9c15302a505480a8c15102a105400a7c14f029d05380a6c14d029905300a5c14b029505280a4c149029105200a3c147028d05180a2c145028905100a1c1430285)))) else (if page<16 then (if page<13 then (if page<12 then 0x6040c0418002ff05fc0bf417e018a05f60be817c82f805ee0bd817a82f405e60bc817882f005de0bb817682ec05d60ba817482e805ce0b9817282e405c60b8817082e005be0b7816e82dc05b60b6816c82d805ae0b5816a82d405a60b4816882d0059e0b3816682cc05960b2816482c8058e0b1816282c4 else 0x6860d081a08340067e0cf819e833c06760ce819c8338066e0cd819a833406660cc81988330065e0cb8196832c06560ca81948328064e0c98192832406460c881908320063e0c7818e831c06360c6818c8318062e0c5818a831406260c481888310061e0c38186830c06140c241840307060c0c141820303) else (if page<14 then 0x70a0e101c1038107000dfc1bf037d06f80dec1bd037906f00ddc1bb037506e80dcc1b9037106e00dbc1b7036d06d80dac1b5036906d00d9c1b3036506c80d8c1b1036106c00d7c1af035d06b80d6c1ad035906b00d5c1ab035506a80d4c1a9035106a00d3c1a7034d06980d2c1a48348068e0d181a28344 else (if page<15 then 0x7800efc1df03bd07780eec1dd03b907700edc1db03b507680ecc1d903b107600ebc1d703ad07580eac1d503a907500e9c1d303a507480e8c1d103a107400e7c1cf039d2cbc0e701cd839a07320e60b220397072c0e54b36039407260e481c887dd07200e3c1c7038d2cf20e301c5838a07120e201c38386 else 0x7fc0ff41fe03fb07f40fe41fc03f707ec0fd41fa03f307e40fc41f803ef07dc0fb41f603eb07d40fa46a4963e07d00f9c1f303e507c62cdc1f103e107c00f7c1ef03dd07b80f6c1ed03d907b00f5c1eb03d507a80f4c1e903d107a00f3c1e703cd07980f2c1e503c907900f1c1e303c507880f0c1e103c1))) else (if page<19 then (if page<17 then 0x88010fc21f043d087810ec21d0439087010dc21b0435086810cc2190431086010bc217042d085810ac21504290850109c21304250848108c21104210840107c20f041d0834106420c0417082c105420a041308241044208040f081c1034206040b081410242040407080c101420204030804100420003ff else (if page<18 then 0x90011fc23f047d08f811ec23d047908f011dc23b047508e811cc239047108e011bc237046d08d811ac235046908d0119c233046508c8118c231046108c0117c22f045d08b8116c22d045908b0115c22b045508a8114c229045108a0113c227044d0898112c22504490890111c22304450888110c2210441 else 0x98012fc25f04bd097812ec25d04b9097012dc25b04b5096812cc25904b1096012bc25704ad095812ac25504a90950129c25304a50948128c25104a10940127c24f049d0938126c24d04990930125c24b04950928124c24904910920123c247048d0918122c24504890910121c24304850908120c2410481)) else (if page<20 then 0xa0013fc27f04fd09f813ec27d04f909f013dc27b04f509e813cc27904f109e013bc27704ed09d813ac27504e909d0139c27304e509c8138c27104e109c0137c26f04dd09b8136c26d04d909b0135c26b04d509a8134c26904d109a0133c26704cd0998132c26504c90990131c26304c50988130c26104c1 else (if page<21 then 0xa8014fc29f053d0a7814ec29d05390a7014dc29b05350a6814cc29905310a6014bc297052d0a5814ac29505290a50149c29305250a48148c29105210a40147c28f051d0a38146c28d05190a30145c28b05150a28144c28905110a20143c287050d0a18142c28505090a10141c28305050a08140c2810501 else 0xafe15f82be857c0af615e82bc85780aee15d82ba85740ae615c82b885700ade15b82b6856c0ad615a82b405670acc15942b205630ac415842b0055f0abc15742ae055b0ab415642ac05570aac15542aa16380aa615480ba85510aa0153c2a7054d0a98152c2a505490a90151c2a305450a88150c2a10541))))) else (if page<33 then (if page<27 then (if page<24 then (if page<23 then 0xb8016fc2df05bd0b7816ec2dd05b90b7016dc2db05b50b6816cc2d905b10b6016bc2d705ad0b5816ac2d505a90b50169c2d305a50b48168c2d105a10b40167c2cf059d0b38166c2cc965c2ce0165c2cb05950b28164c2c905910b20163c2c7058d0b18162c2c505890b10161c2c305850b08160c2c10580 else 0xbfe17f82fe85fc0bf617e82fc85f80bee17d82fa85f40be617c82f885f00bde17b82f685ec0bd617a82f485e80bce17982f285e40bc617882f085e00bbe17782ee85dc0bb617682ec85d80bae17582ea85d40ba617482e885d00b9e17382e685cc0b9659a02e505c90b90171c2e305c50b88170c2e105c1) else (if page<25 then 0xc7e59a431f063d0c7818ec31d06390c7018dc31b06350c6818cc31906310c6018bc317062d0c58186c3158f190c54372831486280c4e189831286240c46188831086200c3e187830e861a0c32186030b06150c26184830886100c1e1838306860c0c16182830486080c0e181830286040c0618083008600 else (if page<26 then 0xcfc19f433e067b0cf419e433c06770cec19d433a06730ce419c4338066f0cdc19b4336066b0cd419a44f686680cce199833286640cc6198833086600cbe197832e865c0cb6196832c86580cae195832a86540ca6194832886500c9e1938326864c0c96192832486480c8e191832286440c8619083208640 else 0xd7c1af435e06bb0d741ae435c06b70d6c1ad435a06b30d641ac435806af0d5c1ab435606ab0d541aa435406a70d4c1a9435206a30d441a84350069f0d3c1a7434e069b0d341a6434c06970d2c1a5434a06930d241a44348068f0d1c1a34346068b0d141a2434406870d0c1a1434206830d041a04340067f))) else (if page<30 then (if page<28 then 0xdf21be037b86f62c6a1bd437a06f30de41bc437806ef0ddc1bb437606eb2c9c1ba837486e808361b9c37306e50dc81b8c37106e10dc01b7c36f164b0dba1b7036d86da0db21b6036b86d60daa1b5036986d20da21b4036786ce0d9a1b30b3386cb0d941b2436406c70d8c1b1436206c30d841b0436006bf else (if page<29 then 0xe701cdc39b07350e681ccc39907310e601cbc397072d0e581cac39507290e501c9c39307250e481c8c39107210e401c7c38f163a0e3a1c7038d871a0e321c6038b87160e2a1c5038987120e221c40387870e0e1a1c30385870a0e121c2038387060e0a1c1038187020e021c0037f86fe0dfa1bf037d86fa else 0xef01ddc3bb07750ee81dcc3b907710ee01dbc3b7076d0ed81dac3b516722ce21da43b407670ecc1d943b207630ec41d843b0075f0ebc1d743ae075b0eb41d643ac07570eac1d543aa07530ea41d443a8074f0e9c1d343a5874a0e921d203a387460e8a1d103a187420e821d0039f873e0e7a1cf039d873a)) else (if page<31 then 0xf6c1ed43da07b30f641ec43d807af0f5c1eb43d607ab0f541ea43d407a70f4c1e943d207a30f441e843d0079f0f3c1e743ce079b0f341e643cc07970f2c1e543ca07930f241e443c8078f0f1c1e343c6078b0f141e243c407870f0c1e143c207830f041e043c0077f0efc1df43be077b2c6e42343bd0779 else (if page<32 then 0xfe61fc83f887f00fde1fb83fd87ec0fd21fa03f387e60fca1f903f187e20fc21f802cc061417a61f7c3ef10260fb81f683ec87d80fae1f583ea87d42cfc1f4cb3687d20fa21f403e787ce0f9a1f303e596800f941f243e407c70f8c1f143e207c30f841f043e007bf0f7c1ef43de07bb0f741ee43dc07b7 else 0x105820ac41508291050209c41308251048043441188221042208040f881e103a207040d881a1032206040b88162cbe205440a081310242044408080f101c202c30b880a101220204038739100c2014402080210022000b4187ff07c82d205b2830b0c381ff83fe87fc13b41fe83fc87f80fee1fd83fa87f4)))) else (if page<39 then (if page<36 then (if page<34 then 0x10ca2190431890d10c42184430085f10bc217442e085b10b42164b1a085810ae215842a885410a6593c429085110a0213c427084d1098212c42508491090211c42308451088210c4210841108020fc41f083d107820ec41d0839107020dc41b0835106820ccb280b82106459886ad0831106020bc417082d else (if page<35 then 0x11442284450089f113c2274b31889c1136226844c8898112e225844a8894112622484488890111e223844687db1118222c44508891110221c44308851108220c4410881110021fc43f087d10f821ec43d087910f021dc43b087510e821cc439087110e021bc437086d10d821ac435086910d0219cb3e8866 else 0x11c2238046f88de11ba237046d88da11b2236046b88d611aa235046988d211a2234046788ce119a233046588ca1192232046388c6118a2310461967f1184230446008bf117c22f445e08bb117422e445c08b7116c22d445a08b3116422c045788ae115a22b045588aa115222a045388a6114a30c445208a3)) else (if page<37 then 0x1238246c48d09191230245c48b09151228244c48909111220243c487090c12162428b330bd21212242048389051208240c4810901120023fc47f08fd11f823ec47d08f911f023dc47b08f511e823cc4790c3911e223c047788ee11da23b047588ea11d223a047388e619ca596cb1f964c11ca239047188e2 else (if page<38 then 0x12b0255c4ab095512a8254c4a9095112a0253c4a7094d12984a504a5894a129225204a38946128a25104a189421282250049f893e127a24f049d893a127224e049b8936126a24d04998932126224c0497892e125a24b0495892a2cb424a4494166f124e249849289241246248849089202cf4247c48f091d else 0x132c26544ca0993132426444c8098f131c26344c6098b131426244c40987130c26144c20983130426044c0097f2cb025f8583897d12f825ec4bd097912f025dc4bb097512e825cc4b9097112e025bc4b7096d12d825ac4b5096912d0259c4b3096512c8258c4b1096112c0257c4af095d12b8256c4ad0959))) else (if page<42 then (if page<40 then 0x13aa27504e909d113a0273c4e709cd1398272c4e509c91390271c4e309c51388270c4e109c1138026fc4df09bd137826ec4dd09b9137026dc4db09b5136826cc4d909b1136026bc4d709ad135826ac4d509a91350269c4d309a51348268c4d109a12cc0591c4d0099f133c26744ce099b133426644cc0997 else (if page<41 then 0x1430285c50b0a151428284c5090a111420283c5070a0d1418282c5050a091410281c5030a051408280c5010a01140027fc4ff09fd13f827ec4fd09f913f027dc4fb09f413e627c84f889f013de27b84f609eb13d427a44f409e713cc27944f209e313c427844f009df13bc27744ee09db13b227604eb89d6 else 0x14ae295852a8a5414a629485288a50149e29385268a4c149629285248a48148e29185228a44148629085208a40147e28f851e8a3c147628e851c8a38146e28d8b1d8a35146828cc5190a31146028bc5170a2d145828ac5150a291450289c5130a251448288c5110a211440287c50f0a1d1438286c50d0a19)) else (if page<43 then 0x15262a485488a90151e2a385468a8c15162a285448a88150e2a185428a8415062a085408a8014fe29f853e8a7c14f629e853c8a7814ee29d853a8a7414e629c84588a7114e059d00bb0a6f14dc29b4b3a8a6c14d659080610a6914d0299c5330a6514c629885308a6014be297852e8a5c14b6296852c8a58 else (if page<44 then 0x15a02b3c5670acd15982b2c5650ac915902b1c5630ac515882b0c5610ac115802afc55f0abd15782aec55d0ab91d262ae055b8ab6156a2ad05598ab215622ac05578aae155a2ab05558aaa15522aa05538aa6154a2a905518aa215422a8054f8a9e153a2a7054d8a9a08382a6454c0a97152c2a544fa8a94 else 0x16222c405878b0e161a2c305858b0a16122c205830b0516082c0c5810b0116002bfc57f0afd15f82bec57d0af915f02bdc57b0af515e82bcc5790af115e02bbc5770aed15d82bac5750ae915d02b9c5730ae515c82b8c5710ae115c02b7c56f0add15b82b6c56d0ad915b02b5c56b0ad515a82b4c5690ad1)))))) else (if page<68 then (if page<56 then (if page<50 then (if page<47 then (if page<46 then 0x16a62d485a88b50169e2d385a68b4c16962d285a48b47168c2d145a20b4316842d045a00b3f167c2cf459e0b3b16742ce459c0b36166a2cd05998b3216622cc05978b2e165a2cb05958b2a16522ca05938b26164a2c905918b2216422c8058f8b1e163a2c7058d8b1a16322c6058b8b16162a2c505898b12 else 0x172e2e585ca8b9417262e485c88b90171e2e385c68b8c17162e285c48b87170c2e145c20b8317022e005bf8b7e16fa2df05bd8b7a16f22de05bb8b7616ea2dd05b98b7216e22dc05b78b6e16da2db05b58b6a16d22da05b38b6616c62d885b08b6016be2d785ae8b5c16b62d685ac8b5816ae2d585aa8b54) else (if page<48 then 0x17b22f605eb8bd617aa2f505e88bd0179e2f385e68bcc17962f285e48bc8178e2f185e28bc417862f085e08bbf177c2ef45de0bbb17742ee45dc0bb7176c2ed45da0bb317642ec45d80baf175c2eb45d60bab2c902ea85d48ba8174e2e985d20ba31744594c5d08ba0173e2e785ce8b9c17362e685cc8b98 else (if page<49 then 0x1832306060b8c16182a30506098c12182230406078c0e181a30306058c0a181230206038c06180a30106018c02180230005ff8bfe17fa2ff05fd8bfa17f22fe05fb8bf617ea2fd05f98bf217e22fc05f78bee17da2fb05f58bea17d22fa05f38be617ca2f905f18be217c22f805ef8bde17ba2f705ed8bda else 0x18b4316462c0c5718ac315462a0c5318a431446280c4f189c31346260c4b189431246240c47188c31146220c43188431046200c3f187c30f461e0c3b187459a861c0c37186c30d461a0c33022230c06178c2e185a30b06158c2a185230a06138c26184a30906118c221842308060f8c1e183a307060d8c1a))) else (if page<53 then (if page<51 then 0x1932326064b8c96192a32506499655192432446480c8f191c32346460c8b191432246440c87190c32146420c83190432046400c7f18fc31f463e0c7b18f431e463c0c7718ec31d463a0c7318e431c46380c6f18dc31b46360c6b18d431a46340c6718cc31946320c6318c431846300c5f18bc317462e0c5b else (if page<52 then 0x19aa33506698cd219a233406678cce199a33306658cca199233206638cc6198a33106618cc21982330065f8cbe197a32f065d8cba197232e065b8cb6196a32d06598cb2196232c065791f92cc259dcb288cae195a32b06558caa195232a06538ca6194a32906518ca21942328064f8c9e193a327064d8c9a else 0x2b8344cb358d122cca34446880d0f1a1c34346860d0b1a1434246840d071a0c34146820d031a0434046800cff19fc33f467e0cfb19f433e467c0cf719ec33d467a0cf319e433c46780cef19dc33b46760ceb19d433a46740ce719cc33906718ce219c2338066f8cde19ba337066d8cda19b2336066b8cd6)) else (if page<54 then 0x1aa0353c6a70d4d1a98352c6a50569101835206a38d461a8a35106a18d421a82350069f8d3e1a7a34f069d8d3a1a7234e069b8d361a6a34d06998d321a6234c06978d2e1a5a34b06958d2a1a5234a06938d261a4a274c6920d231a4434846900d1f1a3c347468e0d1b1a34346468c0d171a2c345468a1678 else (if page<55 then 0x1b1659146c50d891b10361c6c30d851b08360c6c116541b0236006bf8d7e1afa35f06bd964a1af435e46bc0d771aec35d4b398d741ae635c86b88d701ade35b86b68d6c1ad635a86b48d681ace35986b28d641ac635886b08d601abe35786ae8a641ab8356cb3d8d591ab0355c6ab0d551aa8354c6a90d51 else 0x1b8c37146e20dc31b8437046e00dbf2c9a36f83f50dbd1b7836ec6dd0db91b7036dc6db0db51b6836cc6d90db11b6036bc6d70dad1b5836ac6d50da91b50369c6d30da51b48368c6d10da11b40367c6cf07ed1b3a2e946ce0d9b1b3436646cc0d971b2c36546ca0d932c7259246c90d901b1e36386c68d8c)))) else (if page<62 then (if page<59 then (if page<57 then 0x1c0c38147020e031c0438047000dff1bfc37f46fe0dfb1bf437e46fc0df71bec37d46fa0df31be437c46f80def1bdc37b46f60deb1bd437a46f416641bce37986f28de41bc637886f08de01bbe37786ee8ddc1bb637686ec8dd81bae37586ea8dd41ba637486e88dd01b9e37386e68dcc1b9637246e40dc7 else (if page<58 then 0x1cf40d2871e0e3b1c74596471c8e382c8220344018e372c8638d871a8e34120c38cc71916401d2238c47180e2f1c5c38b47160e2b1c5438a47140e271c4c38947120e231c4438847100e1f1c3c387470e0e1b1c34386470c0e171c2c385470a0e131c2438447080e0f1c1c38347060e0b1c1438247040e07 else 0x1cf839ec73c8e781cee39d873a8e741ce639c87388e701cde39b87368e6c1cd639a87348e681cce39987328e641cc639887308e601cbe397872e96521cb8396c72d0e591cb0395c72b059a1caa39507298e521ca239407278e4e1c9a39307258e491c90391c7230e451c88390c7210e411c8038fc71f0e3d)) else (if page<60 then 0x1d7a3af075d8eba1d723ae075b8eb61d6a3ad07598eb21d623ac07578eae17103ab47560eab1d543aa47540ea71d4c3a947520ea31d443a847500e9f1d3c3a7474e0e9b1d343a6474c0e971d2c3a5474a0e921d203a3c7470e8d1d183a2c7450e891d103a1c7430e851d083a0c7410e811d0039fc73f0e7d else (if page<61 then 0x1df43be477c0ef71dec3bd477a0ef31de43bc47780eef1ddc3bb47760eeb1dd43ba47740ee71dcc3b947720ee31dc43b84770166e1dbe3b7876e8edc1db63b6876c8ed81dae3b5876a8ed41da63b487688ed01d9e3b387668ecc1d963b287648ec81d8e3b187628ec41d863b087608ec01d7e16045e00ebe else 0x1e743ce479c0f371e6c3cd479a0f331e643cc47980f2f1e5c3cb47960f2b1e543ca47940f271e4c3c947920f2316c83c887908f201e3e3c7878e8f1c1e363c6878c0f171e2c3c5478a0f131e243c447880f0f1e1c3c347860f0b1e143c247840f071e0c3c147820f031e043c047800eff1dfc3bf477e0efb))) else (if page<65 then (if page<63 then 0x1ef43de47bc0f771eec3dd47ba0f731ee43dc47b80f6f1edc3db47b60f6b1ed43da47b40f671ecc3d947b20f631ec43d847b00f5f1ebc3d747ae0f5b1eb43d647ac0f571eac3d547aa0f531ea43d447a80f4f1e9c3d347a60f4b1e943d247a40f471e8c3d147a20f431e843d047a00f3f1e7c3cf479e0f3b else (if page<64 then 0x1f743ee47dc0fb71f6c3ed47da0fb31f643ec47d80faf1f5c3eb47d60fab1f543ea47d40fa71f4c3e947d20fa31f443e847d00f9f1f3c3e747ce0f9b1f343e647cc0f971f2c3e547ca0f931f243e447c80f8f1f1c3e347c60f8b1f143e247c40f871f0c3e147c20f831f043e047c00f7f1efc3df47be0f7b else 0x1ff23fe07fb8ff61fea3fd07f98ff21fe23fc07f78fee1fda3fb07f58fea1fd23fa07f3818b1fcc3f947f20fe31fc43f847f00fdf1fbc3f747ee0fdb1fb43f647ec0fd71fac3f547ea0fd31fa43f447e80fcf1f9c3f347e60fcb1f943f247e40fc71f8c3f147e20fc31f843f047e00fbf1f7c3ef47de0fbb)) else (if page<66 then 0x207440e481c1037206c40d481a1033206440c4818102f205c40b4816102b205440a48141027204a409081190222042408080f901e203a407080d901a2032406080b9016202a4050809901220224040807900e201a4030805900a201240208039006200a40108019002200240007ff8ffe1ffa3ff07fd8ffa else (if page<67 then 0x20f041dc83b163620ea41d0839907220e241c0837906e20da41b0835906a20d241a0833906620ca4190831906220c2418082f905e20ba417082d905a20b2416082b90561c94415482a105320a44144828104f209c4134826104b209441248241047208c4114822104320844104820103f207c40f481e103b else 0x217042dc85b10b5216842cc85910b1216042bc85710ad215842ac85510a92150429c85310a52148428c85110a12140427c84f109d2138426c84d10992130425c84b10952cba4250849909221224240847908e2118422c84510892110421c84310852108420c8411081210041fc83f107d20f841ec83d1079))))) else (if page<79 then (if page<73 then (if page<70 then (if page<69 then 0x21ee43d887a90f421e643c887890f021de43b887690ec21d643a887490e821ce439887290e421c6438887090e02c8c437c86f10dd21b8436c86d10d921b0435c86b10d521a8434c86910d121a0433c86710cd2198432c86510c92190431c86310c52188430c86110c1218042fc85f10bd217842ec85d10b9 else 0x226e44d889a9134226644c88989130225e44b8896912c225644a88949128224e44988929124224644888909120223e447888e911c2236446888c9118222e445888a9114222644488889110221e4438886910c221644288849108220e4418882910422064408880910021fe43f887e90fc21f643e887c90f8) else (if page<71 then 0x22ec45d48ba117322e445c48b8116f22dc45b48b6116b22d445a48b4116722cc45948b2116322c445848b0115f22bc45748ae115b22b445648ac115722ac45548aa115322a445448a8114f229c45348a6114b229445248a41147228c45148a21143228445048a0113f227c58f089e913c227644e889c9138 else (if page<72 then 0x236c46d48da11b3236446c48d811af235c46b48d611ab235446a48d411a7234c46948d211a3234446848d0119f233c46748ce119b233446648cc1197232c46548ca1193232446448c8118f231c46348c6118b231446248c41187230c46148c21183230446048c0117f22fc45f48be117b22f445e48bc1177 else 0x23e647c88f891f023de47b88f691ec23d647a88f491e823ce479813391e523c8478c8f111e123c0477c8ef11dd23b8476c8ed11d923b0475c8eb11d523a8474c8e911d123a0473c6c891ce239a59d88e611cb239447248e411c7238c47148e211c3238447048e011bf237c46f48de11bb237446e48dc11b7))) else (if page<76 then (if page<74 then 0x246648c89189230245e48b8916922c245648a89149228244e48989129224244648889109220243e487890e921c2436486890c9218242e485890a9214242648489089210241e4838906920c241648289049208240e4818902920424064808900920023fe47f88fe91fc23f647e88fc11f723ec47d48fa1657 else (if page<75 then 0x24e649c8938927024de49b8936926c24d649a8934926824ce4998932926424c64988930926024be497892e925c24b6496892c925824ae495892a925424a649489289250249e4938926924c249649289249248248e49189229244248649089209240247e48f891e923c247648e891c9238246e48d891a9234 else 0x25644ac495812af255c4ab495612ab25544aa495412a7254c4a9495212a325444a84950129f253c4a7494e129b25344a6494c1297252c4a543a6129325244a44948128f251c4a34946128b25144a249441287250c4a14942128325044a04940127f24fc49f493e127b24f449e493c127724ec595893a9274)) else (if page<77 then 0x25e44bc497812ef25dc4bb497612eb25d44ba497412e725cc4b9497212e325c44b8497012df25bc4b7496e12db25b44b6496c12d725ac4b5496a12d325a44b4496812cf259c4b3496612cb25944b2496412c7258c4b1496212c325844b0496012bf257c4af495e12bb25744ae495c12b7256c4ad495a12b3 else (if page<78 then 0x26644cc4998132f265c4cb4996132b26544ca49941327264c4c94992132326444c84990131f263c4c7498e131b26344c6498c1317262c4c5498a131326244c44988130f261c4c34986130b26144c249841307260c4c14982130326044c0498012ff25fc4bf497e12fb25f44be497c12f725ec4bd497a12f3 else 0x26e44dc49b8136f26dc4db49b6136b26d44da49b4136726cc4d949b2136326c44d849b0135f26bc4d749ae135b26b44d649ac135726ac4d549aa135326a44d449a8134f269c4d349a6134b26944d249a41347268c4d149a2134326844d049a0133f267c4cf499e133b26744ce499c1337266c4cd499a1333)))) else (if page<85 then (if page<82 then (if page<80 then 0x27644ec49d813af275c4eb49d613ab27544ea49d413a7274c4e949d213a327444e849d0139f273c4e749ce139b27344e649cc1397272c4e549ca139327244e449c8138f271c4e349c6138b27144e249c41387270c4e149c2138327044e049c0137f26fc4df49be137b26f44de49bc137726ec4dd49ba1373 else (if page<81 then 0x27e24fc09f793ee27da4fb09f593ea27d24fa09f393e627ca4f909f193e227c24f809ef93de27ba4f709ed93da27b24f609eb93d607064f549ea13d327a44f449e813cf279c4f349e613cb27944f249e413c7278c4f149e213c327844f049e013bf277c4ef49de13bb27744ee49dc13b7276c4ed49da13b3 else 0x286250c0a17942e285a50b0a15942a285250a0a139426284a5090a11942228425080a0f941e283a5070a0d941a28325060a0b9416282a5050a09941228225040a07940e281a5030a05940a28125020a039406280a5010a019402280250009ff93fe27fa4ff09fd93fa27f24fe09fb93f627ea4fd09f993f2)) else (if page<83 then 0x28e251c0a37946e28da51b0a35946a28d251a0a33946628ca5190a31946228c25180a2f945e28ba5170a2d945a28b25160a2b945628aa5150a29945228a25140a27944e289a5130a25944a28925120a239446288a5110a21944228825100a1f943e287a50f0a1d943a287250e0a1b9436286a50d0a199432 else (if page<84 then 0x296252c0a5794ae295a52b0a5594aa295252a0a5394a6294a5290a5194a229425280a4f949e293a5270a4d949a29325260a4b9496292a5250a49949229225240a47948e291a5230a45948a29125220a439486290a5210a41948229025200a3f947e28fa51f0a3d947a28f251e0a3b947628ea51d0a399472 else 0x29e253c0a7794ee29da53b0a7594ea29d253a0a7394e629ca5390a7194e229c25380a6f94de29ba5370a6d94da29b25360a6b94d629aa5350a6994d229a25340a6794ce299a5330a6594ca29925320a6394c6298a5310a6194c229825300a5f94be297a52f0a5d94ba297252e0a5b94b6296a52d0a5994b2))) else (if page<88 then (if page<86 then 0x2a6254c0a97952e2a5a54b0a95952a2a5254a0a9395262a4a5490a9195222a425480a8f951e2a3a5470a8d951a2a325460a8b95162a2a5450a8995122a225440a87950e2a1a5430a85950a2a125420a8395062a0a5410a8195022a025400a7f94fe29fa53f0a7d94fa29f253e0a7b94f629ea53d0a7994f2 else (if page<87 then 0x2ae255c0ab7956e2ada55b0ab5956a2ad255a0ab395662aca5590ab195622ac25580aaf955e2aba5570aad955a2ab25560aab95562aaa5550aa995522aa25540aa7954e2a9a5530aa5954a2a925520aa395462a8a5510aa195422a825500a9f953e2a7a54f0a9d953a2a7254e0a9b95362a6a54d0a999532 else 0x2b6256c0ad795ae2b5a56b0ad595aa2b5256a0ad395a62b4a5690ad195a22b425680acf959e2b3a5670acd959a2b325660acb95962b2a5650ac995922b225640ac7958e2b1a5630ac5958a2b125620ac395862b0a5610ac195822b025600abf957e2afa55f0abd957a2af255e0abb95762aea55d0ab99572)) else (if page<89 then 0x2be257c0af795ee2bda57b0af595ea2bd257a0af395e62bca5790af195e22bc25780aef95de2bba5770aed95da2bb25760aeb95d62baa5750ae995d22ba25740ae795ce2b9a5730ae595ca2b925720ae395c62b8a5710ae195c22b825700adf95be2b7a56f0add95ba2b7256e0adb95b62b6a56d0ad995b2 else (if page<90 then 0x2c6258c0b17962e2c5a58b0b15962a2c5258a0b1396262c4a5890b1196222c425880b0f961e2c3a5870b0d961a2c325860b0b96162c2a5850b0996122c225840b07960e2c1a5830b05960a2c125820b0396062c0a5810b0196022c025800aff95fe2bfa57f0afd95fa2bf257e0afb95f62bea57d0af995f2 else 0xb199632))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5696 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5760 : ∀ i : Fin 2, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1.u25Bank24326]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<5762) : wantedMask i=outRhs i := by
  by_cases hh45 : i<2880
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
      · by_cases hh39 : i<2496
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
          · by_cases hh37 : i<2368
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
  · by_cases hh68 : i<4352
    · by_cases hh56 : i<3584
      · by_cases hh50 : i<3200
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
            · by_cases hh49 : i<3136
              · have h := outPg3072 ⟨i-3072,by omega⟩
                rw [show 3072+(i-3072)=i by omega] at h
                exact h
              · have h := outPg3136 ⟨i-3136,by omega⟩
                rw [show 3136+(i-3136)=i by omega] at h
                exact h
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
      · by_cases hh62 : i<3968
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
    · by_cases hh79 : i<5056
      · by_cases hh73 : i<4672
        · by_cases hh70 : i<4480
          · by_cases hh69 : i<4416
            · have h := outPg4352 ⟨i-4352,by omega⟩
              rw [show 4352+(i-4352)=i by omega] at h
              exact h
            · have h := outPg4416 ⟨i-4416,by omega⟩
              rw [show 4416+(i-4416)=i by omega] at h
              exact h
          · by_cases hh71 : i<4544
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
          · by_cases hh77 : i<4928
            · have h := outPg4864 ⟨i-4864,by omega⟩
              rw [show 4864+(i-4864)=i by omega] at h
              exact h
            · by_cases hh78 : i<4992
              · have h := outPg4928 ⟨i-4928,by omega⟩
                rw [show 4928+(i-4928)=i by omega] at h
                exact h
              · have h := outPg4992 ⟨i-4992,by omega⟩
                rw [show 4992+(i-4992)=i by omega] at h
                exact h
      · by_cases hh85 : i<5440
        · by_cases hh82 : i<5248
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
        · by_cases hh88 : i<5632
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<5684, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank23676) j)) : ∀ i<5762, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  exact U25CarryPilot.exactCore
