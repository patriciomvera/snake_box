import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
    let pair : Nat × Nat := if page<90 then (if page<45 then (if page<22 then (if page<11 then (if page<5 then (if page<2 then (if page<1 then (0x19c2f8502bb018004062eea1b02bb166a402010180902070802022a0a09030909032eab028b30027e4f0908100904019d0c40030d0315070217318b3720206a1e070301c0201807040302b301c02019061106022f32ff55018b100807320f090201e01807030e050203c4041c190c050230e002cb20510f0729070302e933b40c022c300f0a07020e0f0c0332dc01c0160a10010e070303c520020518031d0704042a030612040602eb3487290c1001020c08031b02a201d920010f040b080332dc01cf0220040a0907025b33a10401a4040c030306090236ee04350321050336f22d0803041d06030403211403091807032f8d02b449082f29081014090330f948496f09010211080302bd33d2205b39050403b1010803ad04031130050407140d0f1124060401af260a0c1a05042d33cf01800e140d2507053793010603d5010603d1010603cd010603c9010603c5010603c0201008040306010205020034e8010131be018602010183010101e0100807040201f008040341050104b43284380c0228060103ad010503a9010503a038040321050133d001801a030102e9019e2e31e1180809372024190b010c0401d70a07070c041509012eef02ea40019104022eef03aa080f7a05021001d10f0c010209040c090101c020100f040201c0201c030905011001d70a0e10080706080101c02010080705060137a4010232c20102018501025b200183051305020402040300,531) else (0x80425110709030c08030425040c030309070133e5040801c8040201e01008073c0502380102202002021801023001031010020208010233d21c030c0d1c018f070333e5091728030185060333e50642030e7706033c01031c01030c0408030103db2fb103a310542018070230a403e121120e150807021b02bb1601b119100f070332dc507f071b050530fa01b608043607090106080a03260a09080405039b083208071506040c08070312030507080106010102a101a916320107100313090201b7180828040333fb42025a193018070410570a4f270a0e070433fb01b601073a050501c03807030401c03906100f050601061ad20202061ad102023c0102039d300c032405022ed903b308670403202002021c0102300103101002020c0102380103180103080802020404020101872f34bb0264071110080501cf140d0305018732ff01e0030701a708020e020806042d33d901e003071b028301ce12100107074109023286040834041739070236d7032404280503031c0c102505023484671040392f06033485120807110f060304872f8603b240280504049d2ebc03ee100f071a0719090433df01f80206348701d0081107050333a54f13291004210702318a018040200404318a0180411f181803050800,470)) else (if page<3 then (0x1a708020707020f070301e0100b030401e001100a0438060201d709100f0533060231863b0410018c050333d43003040c14060301a00f0918040433ef0f07120f083007022f8502b301804020050332b102b121780e0802100f11270b0231b837202069012607023192743b18040432c51b03cd0214100807191f0a0236da0c44030336da0c35030436e605300f1c050201af08093f040331c61b213807180818080301af1138030402a301af1237040401c03008030401c1300707040336f22d08030418060201f008070315050202e933b40c022c030c300a170a0301c304190304019d5b30e672020c2f11070f0a100c0333b62f091728034620080502e933b40c022c161a0f070a0a054601dd1801a61a16020807090f0b0220401f09080f11070432dc01af180f0a11060301af11200110050301c1061910010e060232d05c643e0d0502019f1c44030333af01fc0d375b200604019f300205601f090b0c24060337241b0a0e0c0603019f1c4103040332d001db1012040401e101061c0e1b010205033a03d61a02010c060204b52ebc1c03a90188050302eb308503bf6728050332c202e901bd022605032eef02b33d0183201f06032f8502bb01c0031d170603378a09200304180d04081d0b0603318a01e118060403338d03d8380319010408080231881f1c0445572907080201872d02a52d32a8045c350803378a042510030c0601071c0d0709031f0a080133a155081311033c07022f8502bb01af11201f060336ef0108349910102510080729080401c020100304019f2127090f0309050800,582) else (if page<4 then (0x2008781f040332d37128072105043384502047091728070201f92f8503ea0921050333d801d10f010d1112070301e302a42f8502d80192200a1e080233ac303817141406022f8502b301b7092f05032d33fb01b73018050333ac09760302021107032d33fb01b345040401c137020436a05f210707050332c401e70a08040401f1070106040301b22317030401c126140410050232d5504f1f01390603019f3029030301b501cb318a3e126e19070402d001072d02a5318a01cf0821060301b55b01f72f8502eb018821070401c00120030433b1018e30110405018e320f1217050336de24190a12050302ff30f9310197380504018e322f030432a601d702090d050432f004b7020504a80f0709040301e32d01f72f850494120507080201c021170106050204872f8503ea0c38050330a1028b3001804f050436f60c142404032d3488713e2e020a070c04140b012f9002f8041f14240f1a13090101b55b01f72f8502eb018146021209012eef02b35d234f08092208020601900a060107010612210a02328a5d030117010207080201db100e01020304070201c00f111f0311060101b11ac6020201b31ac50202328804018303024001023001020801020410020133cd0411076e08100202420a0201b434bd0265020c35010301230b0236da0107038c180206039b142904061e0602019c0b08042a05075b33ae1b027c0f10230204010902180e020f0385070f121c050509150a0204b531eb1f241c1c0401170c0a0230b5039533020820030f08010201f72f8502b320600187070233fe07020e020f380c050900,586) else (0x4872ee903a728084f060333c6280f06220811070204b52ebb03cf08103f050c2b0901028f021d11020a0229080130a502f16011013e060232f003e707181805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09030714040b0d050301e30d080720050232f003a641071424060331b87a064017050301b7280818040201c11e020401ef010801bd2001b608120807120e090201da071f030403050202021b060401d603050210080719080301c01f0811040302850804032d050403860d0102071206071108070b0231a93001873a0701062408012d33f901df120e050301af1138030401c01f19030430fc0190084f11050430fc01900858040501c03008070321060101b11ab6020201b31ab502024001022d33a901f807213306022d33d901f0080724060220010232a96e0c09040208010204200201038c090309031c2507020c038408020b02151e13090236da28020636fa081904060e1f0701319179261811082107022d01f931866f1c042c251c090230c0743b141d071809014c1b0b024330df7a064021060331850185241802021c0401170a0230a102bb01802f04052f853f02fc2609181907034331d9021c1f061a0a07100a02318a018040200f0503328a0e1808060c171108045c02fd31d9780f0910170a0707091b0d01318a0180370a16221a070133d1611638040201bb140c24040236da250335040332a55940241b091803180901039538040612030315080104872eea1c03a90188050231b8019f181804030189018734c8020606171108033001cf12120c30060201e0130c032d14050700,589)))) else (if page<8 then (if page<6 then (0x201de020e020d0504080210260201c60109060802010d0f0b1024020206120004872eea1c03a9019c0501018701e132f6106c0c0b610801048931e1042d2f0502318601800c131c0502019f2f8502cf026227105c080102ba33bd14532450060133a31812025a18040849090136da150318040236e313090308050207080306031506030180610f0c0305025b2d34a30185080220070333f20c0702071101024809012d2d2e2d3284141101f807031e17780d0235aa07010502041d070233a34c030c1018060202a730ae5710106910070301b52d33d0040194050401e12d33f25a1c090f070201b55b33e7600102250b04440a01018733f20c0709090f0242090101e0100807040301d709100b040341070101e1338440432105021010020218010308040c04090503080802021c01030c01030404020234851011020240060136e308040321050203a4180403113f06012ebb02a7287c0408100f30090231865b20081c1c20070231865b20083d1b060231865b200838061a070202a7318a0180082f07190702318a0180083817050232b20608380801020c080201f92f8502b301804f05032f8502b30180400f083c0701432d32900a1e37213b08012ebb02a728018008100f3005370a0131ef40412536050132d458062208381e35080131b87a060859050201f92f8503b3372a050201f92f8503b337092106025a3195202009180f30080331b87a0640170a060204872f8602e9406901320701038c0c090329050436f210020510038c1c09031904062d090101f730cf018010313706023192740c2f0404030c0903041806032d33a4028408384f010207180a04030c090315050407080a0f0807192b050900,624) else (if page<7 then (0x3e01031e01030e0208030130e60180402010140507010401013e01021e0102300103101002020e0102380103180103080802020602020133fb42027c30080721080236d1010703930107038b01070387010702ff40201008060107080002de062310050a060233e10e020f120707100b070a0202d21920070413060302e30f0e100b05041009020423050602eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f008060141050103ae100c0301090622080101b739020301bb350203082058680808060107120f0b0201c0300807040230030606040201c0300e030301c038020401f0080601210501038f040c0c0616060105040609190d0101c0201807040201c020020401cf111e030301c038020401e018060111050102d75028060105040612100a01338c048a020f07050407050e0a011001d0100e010504060a0901020828050418060301c020100f0402019f213e030301c0201e030301c030020401e0100e01090501042c040802051d04080101c02010080703060132d2027e700206020a3c090230b630024e304f0504081002120402060f00,446) else (0x1c020100f0306060130e60180402010050303d730dd2702601e0809340d140b0201b432d3320631070195070301b432d3380719070a0709300a262c0d0333fa290503110715070333f701c31d251005037f05040107141c030405080b0201b828100f3a08670704019f28082104045a31a401b828100f415808052d31fd018e11411e010925410a0501c020020501c11f10030432ac3050018404090f0f0803080e0a0711050401c10629010e050301c02011040a05060201c0201f030401c030020501e0100f030204060101e0100f0603050134850207070a073f07022d33f901b7280811071f0802018e322117070503018e3217220404018e32201801060f070201c0270a0e04042d33f901af11271107180702080b0010100202180802021e01030e0103060240030120010230100202380103080802023e01030e0103060220030101c0380705090a1807015b33e76001271d040e090102160c0102b201c30c111f05020180780705091006021001e10707090712070130010220200202100102380103180802023e01031e0103060210030101bd12020601c30c111e01090f070101c02018030401e10e0907050d060101e1170705030a0601380102180102300103101002020808070300,463))) else (if page<9 then (0x1c31c110f040401c038020501f0080703021c0601318a0180370c14210602318a7b083d201806025a31d0018c2f251c03030a400719100d0235ab021c29371807060b15040e0c04192603020c050502eb33b5373f0a050632db01913f030707070504180a01318a01800d3339050234880180570a180502348801804f20090117070131e628180f11030409030902328a183f0a07110603318a018060011701021508012ee91d02b2776226060234a6019d1a3a0e050334a6019d1a3a070710070201b501cb2fda01b0300e020827222d19210d0332f004aa0d070907060235f6562a2a18050302b301c020180106060201c0172404110501338d03944f1e120e13070201b22c040e050e060201c0201807030e060101c11e1907140d0601318a01804020180503329302ad48086007090c08022ed802b2018038280504318a01804020190503318a0180570a180b060231b8414010462806031e625f19070519070310570a4f270a0e050b090334a9780a021c172107042d33af01bb250405339e4906018022050501c020020501c11f18030402bf01c3290c07090604018a45181e0513060543380510030407070301b70a3803044601ed01a61129050502b301c0020602cf0408165a1006020e0220190c04517f050c1106060301d90719040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c060101e001180605050301d7190f030233060201b623182007180602019c2f8502bb01c00f210603019d5a2eac02bb01c0160a1008036001900f091f1a0f0f080201b7308503f50d290408070c0c0a02019d5a30e7754b160a10050a090b0101e019040205050707010a29060906051606080900,631) else (if page<10 then (0x300103610104100f020238010308070109040061480c0305073507420f0f0b02018a01b430e30401bd580f08403f0a0b032d33d901d9020510060401b430e301c101e00e02080741090101e010020501e30d0807040301bd01d60107120906033e090132d20180610f080c060233fe0712030501e010020501e10f0807040301e010090605050201e0100f030401e018020501f0080703023c060132d32603486705023488018037071939060131b80180370c1d30060136d7070f02020c020807122f0b0131c3113f78040233ef0f020735a30e010712050536d70f0a0f080719280801348701bf02080720060201e1170106051b060201af1435030330df039b2908110503019d31a9724e2e0a060330a402a301be0230050402a301c0012f0805032d3294038d07420707070232ff01b808030421060101c0300807031e0601329702a80402019720060232934030080c05022d33a95001a80711100f20090333ae29018827040401b70a2618040301b1102f030435ad7e12070920060f080301af12020501c001300e04030e724f29070509070333df01dd0206348301b90206348f01ad020601a7080623040501af30081104045b34ab0801b8040501c030020501c1010633c6404510052f0605348701b52c030534a83501aa110405180703020c0807070333d47a4a030401b93709030401e70a080605050201c0300f03021c080700,518) else (0x39b01050c0222203005040385012120040c0603300403050222060101c0011e020f0f060201b7091f080a0e060236ef1008070811060336ef1008071108060336ef1008071207071f08013192740c052a11071911150a0133ef0f071208071917080230a403e102380710060201c0330507040235af7229091724060336fb0417091b040f07012e2ed802b2770940440a080101f00807030213060236ef180f1107090f0702379c041701020c060236fb1b0a1a04080707012a060903020418060a09000180010132a91d42030210100202180103080840030120023e030120043c030134ef71370301048220020238082003011e1ab802031e1ab7020340010308021e030102021c030101cb2fa1018801b63a010701970802103002022020020204a2010320100202380810030140010308020e030136cc4d1f0203040d0701083802022020020204a201036201032018020230010310100202018d333f0303300103100808030140010320010304040220581e0206080120100f077d0502400103200402020202040301201f020231e847300f01090600,409))))) else (if page<16 then (if page<13 then (if page<12 then (0x3ad010603a8010603a5010603a00106039d01060398300c030918060133af02a0071504403b0908030904140d01348401bb0b152411060101c0201c03030e060133fa0920030533fa1a0807051b150702048931e1045c41050331b47e02611b0c06025b651b1014050335ea01072d358d5b045c41060401c13b020401c020020501cf1c02181c050401eb021804140403070334e04d01af2e040401e11b020532d07477110102060302fb5e020702ae01aa1c0218021a0201090a0201c0201f030401fc0303060402048731e304253741080408090101b430a201a101c8070426019f080201b430a26a01c738037e080f1108100c0301f72f8503b331300707090f090233ad32370722154e040106080b0202ae01817e03043a03d4021a0201090305090101c020100f040301e00709070803020c080036c6010134e3010133b0010132bd010104a6010104a20101049e0101049201010180010160010140010130010124010136b84423030122010110010101fc03040e040101e01e01090b050101fc0309090401040101020b020003860d0102020330300801032119040f24060103af010503aa010503a7010503a20105039f300c02220a0600,444) else (0x1c0201e030432ce01c01d150c010907022f864503c7041a010306080201c03e020501e01e01050408060130b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b06014001021001020420020102a432a3020208180201318a6120105e0913070110300202201010030132880c065d0c06060240010320010304020e03014008080301043c020220200202201c020230010310100202300103100c020201b4308504af080709010608040a0101c020100c030501400103019d3382152904032001031002020d0400018060100c03033e07012d32cf0180610f18060233d1611b0c0402027e6010020d0603018060100c03050302b301dd031d02050302bd60120306028e01801f020a02010908022d32cf7b08382522070332d16b10086d120603018060100f04040180601c0305018070020601e0100c03030638070134b024036410080102040517210c0103d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a070234b875018b0305038c0c41030436da113c030403982b020536e60c2411040436eb300c0309180c0700,430)) else (if page<14 then (0x1c03f020501e01f02051a061903020408070131e120018c051005000180010104a050020160200202101002027e01031e01030e024003010180010320043c03010180010320010310010302080202040438030140010210010202200201019e32a9280f051c160a041d0a0108180201103002022020020208180202201010030140010320010302040c0301200802020404080301202002022d31fd019f411e0109670803201e02021010020230010332ac01c03f0a07110603100103020e020f040030ff01f00f0504384c0614090233a16a060e060502018060100e01053c0701018060100e0109060202b770040a01030607020180600d120404018060100f04040180601e0305018070020601e0100e01050438070103940a2907070121070136e60a290f061b060136e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a190717120801423e601f060b0f0a18090235ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a18060b0e0700,389) else (if page<15 then (0x4001032008020201bd120e0a18050335e6030704030a0603020602020401030201914d030a12020408090101bd12111f09050601018d33201807050301b430a202b201be3b06050311090030a302da40080199050132af01032eef038a20080189050131e601022f31b9018003012f851a0380081f7a060131ad3f017904012f8501bb01af141d100603318a1c03110c03090418780a012eea1b01bb0196193128017709012eef03aa08137605012eef03aa083e4b05012c01b401f831a60304290713383e0b0101e0100f03023c060101e01f020501f00f0302043806012eef03aa085e2b0501500a2626040202f01b0f0869062a070104872f8603a90961050233a53e5427040132ae01801f081948082008012eef038a10086f0c060301c0300f03021c060130e901d501b7070929060908190a01019e2f85038a100189050230a3038a102069050232a9180a5e04023381107613040201c0300f030301c0350204020a02290a0906023381100183030401c03f020501f00f03020418060130a20390030710041559060a0e0b0131e1010431c32020018504020c0a6a030231f920018303032eef03aa087b040301c0201f03020c06011731c2202066200b07012eef02ea4009018005022eef038a201178050202a52dfe03a20304318020207104022eef03aa1b030330a302f32f090c0e6e070201c0201f09040220200185030331b11041030531b1210f051c156f070301c0201f050408100700,541) else (0x7032d63737040334ab070920040101f00f05051e1906024330b70180403f0a071f080140010310021e03011b01db767a0f05043b080240010310041c030101b430a204a103022f8502b36120105e0602018a01b430a14201c16f043c38380a0230861b02d8018230180602028a60601f2612060234e90103400103100103019d3397020408783e0908050233d701e52d07070502020602020404020233f8482a0186040433f801ee0307040318070132a93737090917060136f01802060f091801110e01091509012f850104432eac03ea03032eef03905a030331d9023b03032eef03b3374004021030020230b801c00197030320200202200103101010030132e002ca0709111f48180901370b0232e002ca0709111f48180903350b0233946d13601f03152908026e2f8502bb68582006035a32dc2f0208018e1910080233fe071a0f18050302e9019d5b31e61f0918160a070a0330b61801a83f0a0806090f09014001032002020231fe01807f050517010e080101b434cf020203db2f8502af5b045c44070201c00f30030533ae29018f2003061b070230a203b240101813060236eb300c030907060240010320040c030101b430a22d02b401884806022f8603a9043c1236060201d110061830050201e00718032d050201b430a22d02c303200611690903018d33170a1e05022f8504aa02032eef0390019a0808110600,513)))) else (if page<19 then (if page<17 then (0x2ed802b201803f102a0b0701038c0441060e07060236fc1d020633a40287018c1c0216030912030a0201bb061f1d040333af01fc020a14247e031b0102090c0136e339031409070601601f0302041724070301c0201c0303060601018d2a1830040213038c0502160204122b09022d31c2018d6001980708074a090301e32d34c70711480603019f222017070502402817050518060301c02117010605060101be1d021c010207070201c0201807030214070001b430a22e02bb0701c9060101b430a202e9070201c706010180010133fb02147a040131fe01b04f060a50060104892fd901c91f07020305070f1a19274f0e011b02d1018903031b03d1092004021b02d1019903032e30ff01f00f09384f0703101040030101b430a202e9070401863f070120010310023e03012001031004020202023c03015b01f730f00180600102250f09021b03d12903032001031008020202060202040438030102bd019d31d53c281f38070201ff060a20040232c51b02ce7c102010300801028f30a202d260180e0a100f11270b0101b430a202e9070401a5060233c401032e3380061277050233cd010333ae4f02033392023b030333980104329118370303019d2f8603ad022b40060201b430a201ab01f90e3e2907022020020233986702033010020233b2010533ae06126e040333fb0104019d32e0020432ca010432914f370920110600,516) else (if page<18 then (0x1c0380601050c10070136f02907050207050e080101a320020532e102c901881e040501c1021d1e040361241d031b050336fc010701be0107241d030912050301bd12110f0f01090701038e2316030912010207090101c0201e010504060134c612640a230e10070260019807120f38060332d42501b22107050201c02018030403018e301d1f0204031608000180010131d21603071007080a7209016001010801020440020128010124010135ad7e0711312206011e010110010103e01637090401380802010402060301308601e01c157205023c0102380802020404020140020215040001872d0187019e2d5b2fce01af490722730c0136da1c09030436e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c0424070132d93303d7280b0617070236e4010534d437020432fc7d0334040407061b1c0414060236e339030113050203953802020212060236e3010603a5010603a00106039c0106039901060395010603903804060e050234b10e7304030425090b090a0236960a3e050c270a0e0803070801101d0a090510090132ac245c5f081a070107100c140c00,441) else (0x28f31e1102e040531d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f0010201b201cf29071111600701200102080102024002011030020104a82802012d32cf01f8071110202108014331d9066104024040020278010338082003010180010340010308041c030104c0010201c03807019004020180010340010308100202040c1003012e2ed7028b01c03f090810090901200103081808030130a102d82a281009600c05090140010320010302040403012d31aa02d423180601500803201e02023808020201c03e01050c0187060338010318010302060217040036e1010603a20106039f0106039a01060397010603920106038f1806011130060136a136072101190707020180350b350406060236f00906011c030121080135901b7e070708120705019907120f1a07060301804d022f04044001883601051c1e060418600b05018040380601051c070132f11b03d21230070713080132b6018078030312060201804038030401804137030401a907030e2a0706030180403806040401c03b03011105020180403e03050180780601050c10160800,418))) else (if page<20 then (0x83802022f85048a02032eef03bb020402eb504f0303202002022018080301348859104e21200602318a018d330f080a17070202be2e32cb437a160707016001980703152a0603348801b7072318050201804f260a05130602028b01ff03020c110602081801c0030340010320020202028b01ff050c010f060331a702b301cf20090106070133ac30343e040208781f23050501358f022e200a1a06020180403f11040330cb042501b84711070702207e0a130d024001032004020233b101b704261703060201c021180204050133ce0e2f120e0a1d070201bd120e0a1805011908002f850104432eac038a2001890501338801b71811180301850701328a010231e101022d31df02022eef02f04303022eef03902303022eef01052eac03ad0204018005012ed702f4407f04012f8501b301c01709220579080101b4338b110106110117030f760b012f8501b301c01709220e700801308a01c02018031606022f8501ba01b91739016f070101b52eef02f210694806012eef03b33d43040102d81318303f41060101e0180703023c060101e0180711040201e01f020501f80703020c3006012eea01ce7c442030012c1a290a0133cd1051030232a7383128040130a303a31708611006013288010431db047c030201f7319f38060e700602308601052fdb01fc156f04022eac02eb48572005060201c0201f0302040601329f035d2003180600,520) else (if page<21 then (0x1fb0411074805012e2d33e701870402028e2f32f5306f05025a33864050040234f901032d34ce020334817a20030233c60e3248081806022f33f1027304032d32ab01f8035448060332f94d450303180802020233cf019e030335b2050199030332d451020434c6126e030333e7671f0303038c0718030335bf010434e8010433a567070140050120010308023e030101ff030e13040220010308043c03010233cf019e01053b060101f80106121e050235990103348101042f33d4019a030320010308010334ef01045b34ed020434c206018003040393180110040230a102d84318081f190f0802020e0202040c30030134c2087803030851271f2805013c0e69030232be0e03773927060132f9033047201b25070132ac01b0103f03020221080133ae06126f040203b2524103024001020820020101ff050d1e12050201f631b2018d02082623070802021e020134a2202001801018060102bd2f6f2f8502ca081801b108023298710b05205717070133ef070f103105025001a807120f0f20070201872d31bc03a6483818070210010235bc03072a071006010830481f07120f070133ac019f020232ef4008190400,434) else (0x1fc0309191f21060140010201fe01020718050301fe01111023050201fc03091821050240200202042002010818020131df403a202005021509071902050e0b06090130fa01802503183f061b0509014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02040301018040201c030501403e02020180601f03060833070220200202600103201e02023285432d020f05023c01031c0402027c01033c01031c020203012d01ca31dc610403018040201e0402018931bc206f1005024331dc020431df407d03030180403c0303018060020401c0201c030310200c020e02011b080004b1010101c0201c03040201c03c02010181050136dd0106039e0106039b010603920106038b1c02011130060136dd0105039f0105039a01050396010503920105038f0105038b3c020445038702221c03091808012cd6067a06040101bd0a160a18050201c007160a170105070102831e1e031b03031a08000180010133ac30077004012f31a602a10d0334103308022f33d40370076006012d32cf01f80711014e190800,401)))))) else (if page<33 then (if page<27 then (if page<24 then (if page<23 then (0x1010020101cf102003150c0601202004030134885828086c0403070104ac010201c03f146804020180601f060b050333c20180550b1f0908310802338f601f070a072a07026003031903061a031c090230e201ef5a02019c071107230204190c02038d02420418050236d7251d0e040334c2550b1f09080f030608110b024001032002020233c00180602802063001021d0a003286010231dd01022d31db01800301308601e01c06010d060231a24206081006060870090131ca2018070e036c070101e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060101f731b701802404013e02b13c021f023e0309160a01039d0105039801050394010503900105038d010503883c0311040231b60401830e10050131b7186806120c0601328804084f200506012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080230a3039f1b0271050231d03f0505071a060a6809022eac03e0020302f0704d021c050003af0102202002023c01031c0402023e01031e010302020180030120010201fe010908130502040102024002015b34ea04033b05010180601f06030835070110300201338f6007050c0c0402060c290b0101ff041e1a26050101f731b724015b251b0700,478) else (0x35ad01930a202205013e022003012d31ab727e0f090731012f01090f290e0234e8437e0a080d060335ad01850e0a231f060135f7661f1a0605020204020235b2024037031c23031c09014001030208020235ab027c040b0a0623080335ad01840c171907060201ff021606260418070136da22020501091b1d030913070132ee10317f050c060235af019b200a07110601400103021002021b01cd01ff0c270e0f07020808100301328c084f030320200203010180601f090906290702019d3191018040480810011f090032b201023287010217328501800301338201bd06241a7f06012fa8018a01c32004170a780801338201be054a73050130b201c3242604032f861902b1490710040b080330b201c31d28050a060230c001cf111f05040169080102bb432eac02eb0180050202bb2eef02eb255b42060101e01e01050438060101e01f020501fe0105040830060101c03e01050c050201c03f020501fe0105040810060134ae03100f0401039023084f20031e0700018001012d33ad01fc0c03444c070332fb02b1210311303907031c0440030103f0010220010304023e030134af01ff12160402200103040838030120010304100202020e020208083003014001020420020136d703221d031e06012f85028b01c718201113070131ce01bd0a460a4712111d0900,492)) else (if page<25 then (0x2d33e9601f030e0729080132ac01804708302106010180400b34031e060135ec10102638051c070135f760031c060b12070301b55b33e7600324100b031b0a0132ac01c708300302021a0801318a6f20022f20060232ac018047083505030180403f03020418070134881b023c5f200a070233b301ff21213610300505090202bf338b21101109050917350401170d0135f7630c10061d030a11090132e102c908018841050230e60180063d0419060235af3c47381105020180403f030401c7041c18030e060230a1028b018017026606040180470830050c060235aa01072d34e93f081801a0060430a1028b01c003052ed7028b655b040535af3c403f040432ee1031601f09060334b8757c3f040535b03b450a30050535af010734b07d0207359815019b20030606030180403f05040401807f020601c03f0302040503028a606045030806022d34e93f0838018006042f85028b01c00305019d31910180403f0a060335aa083801800505060301c03f0604040332e15201ff050c313942040107100c010180403f0504090f0701019d319101804044040c070230a2028a60631c2908040c090132d40180180711102f070230851c02d85b5718060201c10e3005050e09070132ac0180403f090809070801308501f601f1182711070504200a00018001013281080872040132c51c02cc01934c05015b33c5086d040335d81e384704031e0240030120010302043c0301200103020838030120010302100202040c02020808301f0400,556) else (if page<26 then (0x31e40718050c2d060231f0054a0a264006010180010320023e0301018001032001032f8501cd01ff140a04060202023c030101800103432ead01b201f807380603200802020206020204043803010180010320100202020e0202040c020208083003014331d9025b04022eef01052eac02f04303032eef039023030332b206020332860104329c020457040232b20e0203328a01042eef03b3084f040232b80908460402404002022f850104432eac03ea030330a3039a084804032eef03bb020432880c2f030320202003010180010340021e0301018001034004020202021c03010180010340081803010180010340100202020e0202040c0202080810030133ae220e560c020b21080002860180600f10063b070101b5328d01800f401107203909015f30700504030180601f030204380701018732f304180a08027c08020180601f03020c060201eb01e01f060b05020180601f030605030180601f05040401807f020601e01f0302040806020180601f05050706020180601f0309053007010180601f060b01022d080101b543319742021c1f110729200b00,412) else (0x19d329b7c0e03020601030b01212001270700432ce70180030136e1050a180623060136e1010603a20106039e0106039b010603970106038f08060121200601339301c11b011b070603018040380601050c070101c0032d0807032607000180010150010135af7c1546040108010204400201202002011801011401010e010132936e0c090401400102380102040802013c0102380802020404020140020225040037040c04080703020c640a0136de0d07030403941503180425060135ba044045040436da0c09030434e04d0190030536e3010603a4010603a00106039d010603990106039501060390080403210502039d0403101120060136d703110403101918080101b532c601801805190e2a03130a0136fe041904060e0601338d03ca0711132c06022d31ba5a038d0708092718090202cd3e0503300a0e070201af12020534a9087811040501b70a020501c00130070705060101c030080703022407000180010101f83197053d027b060132b801037131b1086f04016a010132b80103432eac03b3370402712dfe03bb0303328a082f40210500,409)))) else (if page<30 then (if page<28 then (0x1f0080703040602060103023c07015a33a026182f1029070101f0080721040201f00f020501f807020506080103021c2007013291186818040131fa1076030232ec3f05050710010302134c130c0131fa10100265050233c6224c030232a93d31030233b209710612050133ad0704057b050233b80e720e040132cf301001830402339701046f32aa20590605012f31e030100185050232d201042f32a5047c04022f3290102065050233b4040e720a050232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f0302042807000180010103f05002013c1a9802023c1a970202100102080102024002012020020101fe0118092017060140400202780103380810030104b401020180010340010308040c0301041ad00202041acf0202400102100102300802020208020132c601c027130505013b1a9602043d1a95043c040201ff050d0f2f050230100202300e0202380802023801030801030801f702051a081808070602270c00,384) else (if page<29 then (0x33fb010333cd010333ae4f0203019d2f8603bb1f4005020838020233eb4002033010020233ae30500f0402019d32e0020432914f37030302fa2130030333de4f07090402300808030130a402a301af0f2119060236d70106038d01065001a8071230050336a03707142e05035001af1206200a070708014330e570503807051b1424120b02400103100206030140010310040429040035b1102001a10401018731fa10030233ab0104019d329007090189050133c4010232d40102019d01032d32a902023293010201b430a302f5022c05027132a3020430a3039d020433b40c02040180050133bb010332cf40020332ff1020030231ac01c03f03021c0f690801339001c00f210f0366070133c6010332a91d020232a020020330c101f007080663060131c401c335030431ab01cf2911040532ec030c0c092004080a1e0a0201b430cb047501bf28050204220c600c0131c401b70c240a300602338407090f290f0a070231c401f1070c1c05033288380401050203190c015f0b0133c6225e030132ff10020333ad070946040233c601033398010332a901030390133d03021d20430301329010043d04033290102021093f280700,438) else (0x32910180060c040271329b02043285010433870501800303319801f20d10080a51080802019d3191018040490702022c09000180010135b2721d03025b34b377030334bd026b1004022d35b0020331d90187020334dd018202030808020233a75e020333f6010433d777020401b633a54f0f040334d8010433fe010435b20187020435b1010534a9018601070140060110010308023e030131d9018708033d050110010308043c030101b432bb0718040301b432c20810040332ee10305709050333ef070f0207050332d101f80712060731070134af020c640707020612090235a3070708040e2f070135e301032d35b8020302be32f4020431d9018f020334a80801870303338701a90f070217094f080310010308010301e334dd02043485010433d7018601200402021e0202041c020236d30c20030101e334d7060103021c1f080102e8308803ee08102006022d33a901f807051c171808014001020810020133cb04086a061018200f09012d33a901f80721050301f807120f21050201f80106210f12060234a57e07070c25060334a57e0721040435a307070812170a0702020e020101803d1229070509070133b55a08290400,439))) else (if page<31 then (0x32bf0e28200a18060232d83107070907050d59090101f00e010938050101f00e0121040201f00f020401fe01091820050132be02087d0c0501338a010432c901044532c70878040201c03e010504082e070033d4010131bc3e02019204010180010131ba021e7404020c044003013e010132c21402021001030408380301100103042002020818200301020604680402400102300102041002010e010132c9018002022f976e01b60a460a660a0909013c0102301002022c1ad802052c1ad73e020e05020c0402015b01b531c43801800a2e080a0224030f3e030f01022d02002fb30390018f030132d001022d32a5020245328f01800301030c0c0920020a0222025e0b0101f00c030938050101f00c0321040201f00f020401fc030918200501019d3290040183040232857502050e0501019d3390020432fa02080b040132857c040a0401329118373709050601349001020187338d02027131e030100183050201cb2ed803ad70040201b430a302f210306b060232cf4020630402038a20083e2d0502318001c03f0505170f5112090234b20103019d339702033381010333e3510c022c0500,424) else (if page<32 then (0x35ad7e0f030535ad01850809040432ee080188070218011f080135af7c0f09040435a3010d01070218070301f00f09031503060235aa08187022050301f0030c031f021d070101f00f0622040231ff01f00f031e050333b301f00e01051c07070201f00f090318041907011b01db762b4f0f030621090231ff01f00f070218030617090132a2100246040201811e213f04022f8501db3001cf060a20070201ff030607110f060202e833f60810040401ff060a030401ff050407180811070132f10e224e220e1207022f85028b01c01f20030e0701019e30b208565f0625160911063f050c0e012f86028a019f08191f29070235ad023c7f040430e201a404183f0504048931e1045c20030607021c028a01c12e1305040180403f0302040602019e3190680f290713064503080b0132e15201ff212136103a080235aa080801b0040335ad010634881b023c7f05034330b701a2021c3f0603018041023c04032f85028b01c01f200a060201b50c1e250507300700018001010e024003013c0101100103020838030110010302200202081820030101f00c03211d050101fe010509131d1207013001023e021003010c010101fe0126020818060240010302080803010801f60105021a081808070a013e010201fe01051c2d0502301002020e022f03003390010232d301024332d102024332cf01802e0400,505) else (0x19d018831b0030431fa1710101840060110023e03011004020202023c03011008020202060202040438030102bd019d31e94f2810300701019d2f8603bb1f162a060102d231da350505174827080110200202021e0202041c02020818020201d301fe0108100a0620080101ea01807f0603081f07012fa002ba35030205175f0802404002023392023b030333983702032f8a02c93014330503019d2f8603bb1f0403019d32b81018040332a9180a1504031030020231f201d429020c0c24070234ac3505051748060334a240020535aa1030482117100701018001034001030e161a020e050135a406030507012b0d0801018001034004020202020c03011001ec030a03340b070133c43737030235b2081632301e200702019d32a967030333c6184f030332ca010433c6010532911837300709060101800103400808030134a2202048380a0631080001f00f03020438060101ff0603073105015b33b301f00708050433b301f00906031e060201f00f03021c050201f00f061b04022d33b101f001020c06040192020b0109050301f00f0306040301f00f05030401ff030204040332f37c010e070218070201f00f0505040301f10608090117060235af7c0f090315060232c502e802027a0f09081020300b00,470))))) else (if page<39 then (if page<36 then (if page<34 then (0x1e21070704053f070304090712070201b718260a040401b718290601210f070201c0380728080502182006010512011107090201c038072e040301b706420826020602101a070e040531a501b13708101106032e2101fc030702151906040401090107080805090151150101b52d31a402a4400a070721010e02410d0171329b02033387054b35040133c806061b211110362a090133f501fe01050c1016061c280a0101f807020401fe011110200501338b120e11070a5f070202b13f03070406010d1806130505070a10560b0207112703020507072209030a35030205051219470a0a01712fb203957c04360600018001014201014001010a010101a50102400102040802010601014040020201c1370721210502780103380802020404020103df010303da010303d6010303d3010303cf010303cb040333040036d703041e040436d70107038c030919040403ad010536da1e04030436d822021d03090601452d99067a0605012d33eb01800d02200e3b07090201804f20090601053208000180010133be02047704012fa002ba3505050e096f08012ee902e73f18040531da350a0e090712560801019c32904f030233c4010330a103a3020333ae1837030230a302f04b030330a303902b1f04023592051a40310500,473) else (if page<35 then (0x83802023e0208030134e8437e06040501fe0105090a2906025c32c9018606730e0310080301fe010e0a0920060235aa2020500a0c1d070201fe01110d0a19060201fe011117081107070135aa1030481e1d020508012f33a3020196026401020c090335901b027c0e0136070201ff020c0a2c050235aa4048030436d701061e2005025c33c6211f51171e070204010235a4020b0135050336d703041e1f01040701400102080102780602030101b533a97710040534a20f013069050334a21030571220060201805f100c030137070004b1010133b601023388010232cb01024332c902024332c70202019d329b0202019d329704018004017132c30408780501338a010433b404080276050101c0380601050c70070132f91b1e0a071063070101c335060121050201c0380601051c060231b601c3390212050301b706380a040401c0380711040301c03e020601f80601050c050302bb0e31030601c83b0707070310070231b601f51209040431b601f51506010f060201941c01c0220111080305600a0131b601c03828015f060102e70601070703100703101a070707030d070408102b07110607030e520a0101c00f101f040501c0380601052b060201c03b03011c14060201a33f070710050331b601f80303120d060302b803152a040501cb380717040432f94302063c070709071251360800,503) else (0x34b30f0840040434b3171030191633070132f102047818050235ad027c07040335ad018104113105010801030210020201f807050c013006012d35a4060807042f070132f102041e01710829080135aa01062d34b1771030050435aa202048040335ad01062d34b17a027c07060301f902042104022d35a4060819050234ab086521040334ab087016040334b370020533a73d0b070f12060201f801061110050201f80711010f05025b33cf0f202029161008035b32cf01f807110e02210801080103022002021010020201f80711070a050201f8030421040301f807111001200601368036110b1f050134b201802202490b0c1c0803039803041f0404039807051a02041d07015b32cf01f80708171107022d33a901f803052f33a9019202640721070333d473071110050301ff050d0f0f12060135ad01850e2a04022d33a50601f9060813070301fe010e0a091d06022f85028b01c31c041c060201fe010e0a0c1a06022d33a901ff0819050334a20f31480f05040199070701071206035c2d33a901807818060434a2404803052d33a901f80711050433d801857a0809050435a3010733ab01f8070f04050199070708040533ab01ff08070210060334a57e07130e050301e332cf018078180e0217080234ad01807e15141606023485018006731e0c14070235a3070f120f050301ff081a0e080a06017132f24c0302403808370400,518))) else (if page<37 then (0x34c907050c04045a34c9020733ef070f02070722070130d002b118394f050334a20e032f4821060201f80703021c050201f807061b040230fd02b11809060188060330fd02b1180f790f060335a3010608040435a30703050705035b30fd02b11801910612070201f80705030401ff03020c040301ff060b030333ab01f8070a07050302b11801880f0210060201f807050d040332fa01f807080a050301d201ff050c010f060235a3070807040e060201ff030e030d05022c5b32cf01f804065b32cf7a027c071107045a34c9070f020e060334c90711010d0220070101f807050c111f060101f807030e13050201f80711070c1d06010199070f0304019907070801200602019d07030c12050301f807140d0f11060134a20f0e03206917090801010605060709061a06380a002e2d34a20304018733c82020018a050103af01023808020201e107110707021a07080206020180030140010308047c030102a3140d21070772070140010308100202040c700301029c07050c310707056d09013801c0071110170a0710690a013801c70513200505071007620b0140010308010302200202041c02021010600301348d402056040233a538020332fc5110030332fc5a070654050102a620202906015007012f33c60e02304842070101b633c906067b050201b72d33e810560503060240370400,501) else (if page<38 then (0x180010132cf301076040130a301042eac03ad026104012eef02ea40105605017132c650030131b001d9070907030c0a4c09017c0402027e0103020240030130010135d52020460b062f070102bb2eef02eb0180040231d702f240392505010401030220020232e102ca20081c0c1007110107071e0d0231b2018d02082606060201fc03041d012006014c031110010b010209090a015b34bf65020c070128080201fe011110031a0607016a02140504013c01023e0204030101b331ab72027c0f103131021c230c0201fe0102071820060204872d31b6043d25060301fe011110031d0307010201015b30fd02c92071171b02013b0a00338901022d338702022d338501800301019d329002080b1161070101d001fc020141050101807c03030301807e020401fc020121040201807f06081320060101b432ca02022013060101eb0201fa020109082b080235af027a0212060a0219070a0133ac01043381067a030232fb4071060401019d329b096c02053a07000180010171329b0e2f4005013c010135aa08385632050108100202020e30030108200202021e20030140400202380802010180020603010439020035af7c07030e050201f80703020c050201f807060b30050132fe20044d07142d07012c5b32cf01f80711070722380a00,480) else (0x56502144005000180010132e15201f807141c1278080102043c030103f001020404380301040c0202080830030133ad01fe061329430603041c0202081820030130a103a20266040240400202023e023f0400592dd90180030101fe01050408050201fe010c0530050135ca02401f15050201fe01090b2d0501018832b301f00e01091b0419360a0401fe01050418050201fe01050c040301fe0109030401ff0207030401ff05040810050201fe0114030335ad7d080e040335ad01880b0d20050101fe0109080d061d07010601f8010612050406080a09061a060101fe0111150219060101fe01090510050301fe01090f0612060201fe01020f130c113e080031ae01c03e0101820501018001015a3291041040050104023e0301380101020e3003015b31d902c90188030c2d070132df02ce0183030e2b0601404002023c010202ea32ee02018b022e040701018001034002023d04002f33ff0184067203030e080235af7c06030401fc0303060830060101fc0303090c29060101fc0303011d050201fc03030618050201fc0309030401ff03060810050201fc030c0c0920060101fc01020918011f070135af01910f0719050136d701020702191d023c0900348301012f850102432eac049003012eef02f001a03b0400,474)))) else (if page<42 then (if page<40 then (0x2f8502b301800e3205035c2d32cf019202640711100f0a0201f708061b0708060133ef070f02101106410800048a0101338301022d338102022f32ff0202019d3291020231fb0180020131b7057b030133ac067a030101c03f020601df200302040870070131fb146c03013c0e020232fd4008690401030306082b0306070301c03f030204050301fd0f3005020218070201c03f030e0403030603052b05052d3001c00f0504270908042f30ff01c044040501c03f05030501ff030204040402a42619070208060306051c170a050426019a261907030710080202ce041e1a18050301fd3f0502110960070101c03f060308155b070102d3328f100810050233cb01032f6f32af0303019d5a2fdd01f908050202a42619070a15060302a5251905020a100502590a0101f72fb70284040f0904055709012e338f0818040230f301f9261907050501993f050202180f5108011001b0102f06031018080233ae18100850050132ec30140c0718034e08015d01c0112e09081016080207029d071f19071a0f074a0a0131ad01d00a0e040501d0030e030601c02619070307070306090308261206040518070201b40101f62ecf019001cf290711090201e80306081007030e480901061220112a460601019d2fd502023801c003041f021e020711263a10013c0e3138040132a7102831040101ff030204083006013291552b030134873305071907020810300604260d0101ff03020418050201ff03020c040301ff03060810200601039a02060105080404080414400c00,567) else (if page<41 then (0x40100202020e0202040c0202080870030140200202021e0202041c0202081802021010600301140d021518101246080101b534a50477040233d410644004015b34b60864023e060135b2185f04040202023c030102060202040438030131d240330233050134a50477100402020e0202040c0202080802025b2d33e0450183030507022d35aa03020330060135b2047515040235af01830e03022ff602cf7c0c0905022fd9029010203710062a0801021e0202041c020208180202101020030101fc03030618050201fc0309081005020389030b0602040a070201ff040d0709050201ff030613051b060101ff0c0c0a040201ff110704061a060134d00f020707190601019c2ee90386202048060235af7d0c1208180601318a01800806320502318a6f20022f050234a70c700721050201fb04031e040233ab01f807080217060201b533a97c018304045c32fc0185730705042d33a901f9030533d801857406040435ab027e051105032d33a901f8070a071007020199070f02020e060234a77c07070e0c17070101ff05030911050201a00f02070a16060103880c11030d13060135af01891214040201fc030903150f0c070132f301831020040234a2110f2060050333d8510193041805022c5b32cf01ff1107071108410a00,476) else (0x1001020801020220020104a0180201200102080102021002016020020270010310100202100802027e0208030101800103200103100404030110100202100e020218010308080202180103080103020602470400018060100e010504460800018001012d31f102bc0324293b24080134b9063107440502100102080102042002010b040c04110501200102080102041002016020020270010310100202100802027c01031c01030c0408030101800206030133f006020d1011060210100202100c020218010308080202180103080103040404030101d127020301e010080403050120010310010308020245040007071a0f1907051d4309014401801c100f03061c100f090b01018060100c030306070101e01008070302440700038a0180020140027e03014004020202027c030140080202020678410400,313))) else (if page<43 then (0x1808020233d1010401e333cf019e030333d4130186030334d001045b34ce1f030335bf010434e801045b34e60204348e010435b2010533cf019707030333e76719060110060101f80712060a050220010308020e03013680361c0d040120010308040c03011b02d10189030330891b5101f94050200702081802021b02d10199030310100202100103080808030120010310020603012001031004020202020449040032f4180701019105015b3587020233d2010233a701022f33a50180030133a106122a6f050101b530bd02c7406105013395010401b53393020432f41f0140040201b5339301053b050233a1063c1e51050131a50401d10b10123e40080131f0018801b63b0e21013f080132f91b2103031b10113f040232f91b322e0402338c0802043393014021040202be32ec2820010e10051c090202be31c401b0410e21060302be3086038d220e10111030090101f0080703040602060103021c0701368b0728070919060101e0180703040612060103020c070131fe01e0030d500126100909013386204039060501018a308d02d0072a10050a0306013b0c0233fc054039040301e0100f0302044807000180470200,437) else (if page<44 then (0x201de10020d050401e0100c0309050301e0100f030501e01c020601f00c0303063806022d34a30f05100f030119240a0201e7090c03041c21070202af0c0a0c03091f1940090102c5080403053d060201e0100f09393f06013201ae0b070d031009160a02083b0d0101ad100f04433a0601181b03d10302180386662e040132c51b02ce018c02081b070101f00c03091805011802ec019a1404011b03cc08160213060101e01c0303060806012d33ba100183040233fa010433cd027e024c050001800101181b02d1018d22050120010120010204010202100201602004030101f00c03030160200202700103101002020c0202030101f00e020201fc02014b0400018001015a01b430e75d01e718400702019d31d9503f04025b01b333c6221d05022d35a8020331e1771003022d35b0020334dd0182020334bd0273030336823702030808020201e333d70186030333f60f0203038c0708030333fe010433cf010532f50187020435b101050393010534a906018001070120070110010308021e030110010308041c030101f708060a18050130fc02d813483f05021010020231d101fb073509570810490900,430) else (0x2a6100e06040705042810400b0101cf0e10110144060202bf080601073d3d070131cf01e01e06013806030f050119100f0a070201f00e01054102060233bc06110416100f0901390a01020c090a0f024738080101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e0301200103100103040878030101cb04111c030947070120010310010304400202083840030101e0100b04033e3b07012e52020201ad4f032e04010c04200301100103040818030135af7c0609101406016001031010020233af01fc0f0c295b06031c041003015b34a70c76011d0f070120010304020e03012001030408080301600103041c020210100202700103100103040c0403012001031002024d0400181b02cc0201b10501181b02d101ae040133fa010233d101022d33cf0180030130b71b02d129087d06012d31cf01e0100c06060301e0100c03030678070101e00b060b0309294f080131fa0201de100216270c4509012d31cf4001a01c0606181c440a0101e0100c03033e060231d101cf110b17013d070202850808080403053c080231fa0201de10021638404c0900,434))))))) else (if page<67 then (if page<56 then (if page<50 then (if page<47 then (if page<46 then (0x33f83e2f0302602002021b02d10189030331d501e0100f410116070310101003010180010320020e0301181b03d11d0402018001032004020202020c0301018001032008020202060202040408030101d7181003020351070001f00f030204050201f00f06031805010180601f0302040850080003af0102101002020e020180030120010310047c030120010310010302087803012001031001030240020201bd23100e0140060101d7190f413705010e022003011001030208180301101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e01050478070101e0100e01053c060231a902af100414050331f801e0100e0a050301e0100e0109050301ed060c0207050301e0100f030501e01e020601f00e0105043806020f03060a0e01051a08030e09071101091622080202ab0e0a080f050418200902010e091801051a1111404e0b00,374) else (0x35cd69020235c838020335e818361c040101e333cf01800e14050101f806011110050132f37c150a0b050134cc1c040756050001800101080102042002011e0101101002011801021c04080301060101018219d60209018219d52002085806021e09021c010233c801890d120402180802020404020102550200349e01022d33f502022d33f3018003012d33e8086124050104030b0103120601039c0105039801050394010503910105038d0105038804031110050134c6020f110f0907122d060a01359c01022d34f102022f33d4019d0302349901850202349e010433f301042f33f1027e04022f319702b10d0102070702070f43300d0201e134e40f0302329401e01f0908032d013f0a0a0235c6010334ef01035b34ed020303a6010403a30104039e0104039b010403970104039301041804026218050333e701800604025406000180010130b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a3046710510500,373)) else (if page<48 then (0x2eac03ad024104012f33ce20403e05017c040202020220030118010135af7c0f0c0a05011c01021e020403011e01021c04020202025b0300349d01022d349b02022d34990180030101d001fc020401807c02012105012f35831e621e0501349501042f3493067a065a06000180010108021e03010804020202021c030108100202020e0202040c10030101b52eef03833037050260200202348101042f33d47a030301b52eef03b31f040308180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f040234d001045b34ce020433f61807015905002d2ec5018003012f8602b277103905012d5b34a22068040b12080101f807030e1005012f2ec1047c040232f3710b071d045807000180010106022003011c01d201f906051d06011c0101080103021010030135ad7e06010b0d0a07011801021e020803010401011e0102180802020602570300349c01022d33f302022d33f10180560400,359) else (if page<49 then (0x5b33ed0140390501338c0818062238060102a80e1109040430093709011503020401070a260a360a0101e01f0903082d0f31080101a91f060b33112c070131e920281001971009201803040e2b0d011f050408181803040f2a0a010703090804291807021f0302043807030e2809011f0908010e0a181808025b33ca2304120c180712090201a001901f090f19100f08035001901f090f1913020a0a0a021f050c010e0a17011107270b0134c20103135a26030130fc02d3186804023395016118040134c2010333e76d020234f0066703025a1313030132eb0e3249040301ff030204081006015a1b0b030135a90f314908060a0701045a1c030435ca6e080402046007000180010102041c0301040418030102100202080810030160200202021e025f040001fe01050408105e07000180010104021e0301040802020206180301181b02d1018d040204100202020e02020808100301602002022d01f931e1280305090b0803041c0403011c03eb02020180010320010301f92f8503ce1c04032eea1b03cc051902025d080032e102c9087f0618060135af7c06030301fc03030e10050135af7c150f5c05002d34ee02012f850102432eac03f00301018001012eef039060030130a302da40084e05012eef03ad02415b0500,474) else (0x2ea0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c02020808700301023e0202043c02020838020210304003012d018834a5047720060102021c030135ab027b08040202060202040418030103b20103280102071216030203b2190f0302020e0202040c02020808100301048931e1043d0403028e33ac04402d150a070108650a17096106001c03ea020134c00102349701022d3495020233e901025b33e70202338f010234af010333d4130180030101e01f0302040870070133ef01045b33ed0110690501039159020101e01f03020438060201e01f03020c050301e01f0306040401e01f05030501ff030204040401e01f0603083006020705050806052407021404060b07082140080131e901e01f09040430013f09010201fd050705020529023e0a0102ad0c130903080c24080201e01f090b042903070231e901e01f09083001023d090101e01f060338050301ff0603083005030196019a0e1104050b07050196019a0e1107020803080546019a1f07020902131a050a0201e01f0306083306030603040a0707020404181b023b0d0133ef014039600500,434)))) else (if page<53 then (if page<51 then (0x33d90180020234a90878080905010801020e020803010401010e01020808020206026703005935bb020101e333d4018d030134e601022d34bd02022d34bb018003015b34b2082063050134ab7d060f04012d32ab01ff101117500407090103ac31d901800e040235aa040b046605000180010101e333de403113050133da01fc06021c20470702080102041002010e01012d31ab01f00f0a0631331009020801020c040803010601016f19e802077119e7086806020e07020c010208080202040402010265020034e801022d34bf02022d34bd018003012d34b640310a0e0601339e427d06040135e601022d35bd02022d35bb020234dd010333d4018d020234bd01042f34bb027e04022f34b0084043050231d9018012030234df01033485010333d4018902035b34bf7a030333ce1f01402f050334ba40310e040335b1010403a6010403a20104039f0104039b010403970104039301040c02720804035d34b10c7406040264080003860180610300,368) else (if page<52 then (0x4020e0301040802020206080301040c0403011002026d04003694010135e301013481010133d30101019d32e6020132d001010188010135aa200472040133d010205e04017132a30241040133e3010232c620020133e8010204b431f01b0301100101080101040101026b02002d35e702012d35e502012d35e302015935b7020131d101f80e1802200f310e090134b10106018934af09403106080701358a010334e101032f34df02032f34dd02032d358b0204018833d502018004023591400203358310053b0403359301055d34b8202039050234a9087803035d31f102be0940050434b720203108050234b1092057040334b109710602066a07000180010108020e03010804020202020c030133cf050182030232fa2b5703020808080301100206030110040202020204030133d70277030333a74f0f030201e333cf018707016906006f2ee50202592ee3018068040001b733d4018c03010180010106021003010c670200,360) else (0x34a30e1a0f12070721080234ff0d124107030e10080134ff0d12291807050d0f780a00018001010206027704000180010134fe10304c04012f358306750805010402060301040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135d9010135ad010134ff010134d6010101e301025b01022d34d4020133fc010101800101018933e17303012e35a2670301349e01032f33f10261040103dd2ed803914604010801010401010273020001e134d50201358d01022d358b018003012f3583020301b633cf018003023585067a030232cd02b00e0a0707041e400902338101fc0608064f210406720a000180010132f6204028040135ad01042d35ab027b10050102020c030132ad18039a4b080502020602020404087104002d34e102022d34df02025b010334b301025b34b1020201e333d7018003015b34ba40390401028e31c401e7180534060132eb0e12204908060101b732eb404906027007000180010102040c0301040408030101b333d40240160502020e026f040001806d0200,398))) else (if page<54 then (0x3970102039304020101c020100f040201c02018030301c030020401e010080703050102d81a0f110807090f090201860b00018001012d35ab066d0a0181060030810180020131d302040539040e2808012d34a6211b2808100180080001807f020035ad01022d35ab01807e040001800101181b02ff4d040201ff413b027d050035af01022d35ad0180030133af01fc0d261140060133af01fc0d024431060133af01fc0d1244210601338702a40d261f131f0701338f029c0d262d07030e0c090135d8010435ab027e03025b31cf01f807110e02203a027c0b000384010202ec010202cf0102020202022d35ab020101800501024040030101cb04021f0c03033e110901018119d60205018319d504027c0406017c01030202027b040001fc020121600501181b02ff52040101fc020141040201fc03020401fe01212040050102ff330d103505011b6b01e01f050438131309011b01b201bf110f0a100f0a0d7a0b00018001011c03c908030102020479040035b00102358701022d358502022f3583020234ab0102018934a90180030101b633cf067a040101e3319702b00a020339070233b2010632ab010631cf01f80d1b040332a601fd0c031920060232822901f80a1c02021e40090134a60a031817090c34780900,473) else (if page<55 then (0x2ac0718023805042f8501b301c01721050401cf0108019f1802201805045b32af01b707231706041001c0020701a618022804063e010701d80a02070607070907050301c0380205121709060106060301d70a1a0404030703021a040803020c0e021e1a070502d7021e0218050211080207070a100f121e070420010707050b060401e11707050c05022eea1b516a018f1030111f090301af121f03052f8501bb019f2404062f8501bb01c0031d0505018d0401cb040d100f070302ca4603071001030b0803308d02d70a201005050a01b60a20030d060502ca0a160a0709050a08032817030707100708080301a71a0906330504029f380705041808050909020f05050f08071b08080806080c0212200601060b060302b61e122104045602eb0e010910080608027901c02e0208071f020101870a0033e6010133b8010101d719020401e0100807040201e0100e030301f008060141050101c0300807040201c038060121050103821502013f05050710010613080101c0201807040201c0201e030301c038020401e0180603033506030111050102e8191003031c110803052d34da120707090f070201e9070907080b060102f9080703020c08070202df100e0109060a070101c020100f040201c0201e0109050131be010203a7010203a30102039f0102039b0401860300,494) else (0x1c020020501af18191004041c140c0309040f070302890830070805050701040101019f291108071f060202c9100f110807100f080207090f1907090f07080222070818090f030403090102b30806015e05023e0102221ab60203221ab50203202002021e0102300103101002020e01022d1ac602042f1ac5040c0402380103180103080802020602020101a004030a100f060301b4030a1004052f01b1040c010e060301b7010801a70a040c040b06030401dc040c010608070331de0198110e0a05042d2f2d31ff01e010060502be0a0e030601c1030b020807060301e010080106050331a701e0100803050401e0100206328101e702050209020441090231a701e0100b04033e07025f010a019907070a100f1130080231f3018801b61a0807110704018801b60a1f020f0f070301c0032e03045001a807210f1206045001af110709170a0e08030106120f280504319601e7040d040401910e0121160a06040f01a0073a04052d32fb020732a101c03003050199072120040531c401c02e020807060301f10703042105020804030d09020425080301c0310e051c05020a350505070709011709022202af11010f3f060302c9010702bd01071001b010210e050402d92107071005035b32af019f1f3a07110101870900,474))))) else (if page<61 then (if page<58 then (if page<57 then (0x32c503020c1005042d01e332be071f022f07032fd81b4f01fd020903090c20130b0301c0013707040301f10a0418040202ac03300f09050301b7093f0315050202bc010838019f09100f050501c10602052f8501bb01c303063801a81003073801ab0d0b04191007030f052303050007190f2003041009061907090f070201c31a020501bd0a160a18050301af1120070a050301c0200709010e0602028809100f19130603019f1034100403141104080703090703019f241d0305043401ac0c04040719100904018d01d603070907030c08022d02e303180404038907030e0a030b07020c0804030c0a1507030a01b60d040f0a10050a0902510291100f30050301af121f17040302d908200305018d0401cb040d10060402e120070305308a01c0200804030907080302ca3f0703071106070301d70a1a04040302ca46030711030307031a1f05010805021001d010080a0706032e070a02038902030517030403050a0a0138010201c03806010523060220200202180102300103101002020801023e010301c03f05042505031e0103319601f008071805030e0208030101bd031d0a18050301c0200717011106020b029d07050c140e0a04060c02080e0e020e2306070b05021e19071308050201af181910040401c02007090f0503200b05070305030708013801a81b04050330050501870a00,502) else (0x1c0c110c180503019f30020501b718020501cf1811030501c00f0205100801061205041e01a2013707050402b00106071a1a060117090301b0071831040401cf010701b70107019801a618022f050402c9010602bd310205110709170a0e060402c93802051001b030030601e92008030502fa010602ee010602e5010601ff030e0b2a0506300107100f1203063801073f0307070709060301b718240507050212061a10040301b7182903040609060b1e050401c227200117010607020a0707050704060202b81f020f08071f0212090130010220200202100102380103180802023e01031e010306021003010711010f1a07060401b718290601051c070201b001c33c03044902b7022d0e050301b001c03f0509130602029e41070e040f060218070804111f06031f0804111b05040804240804030f07010185019f07183a0504019f2237030407111335040407052b030501b201bf1029040401c02018030401e10e090705050202a937040c0c0703020d090101e010090604031b01830401ca22040807040401ec0405030338070201e019060533050202aa0e3a080403029e18290e011e0a01870800,428)) else (if page<59 then (0xe010306024003015a33951102023e06015501d60110090f060301e0100807053d060102a40b071e12050202aa110601210f30070101cf10190601052b070102b6010702af050901211728070101f709190f081806020804030d0b04110f080201b728080a040302b1070831040402b8081021090e060202bd10020601d60a0e0208071907032001c01807051406032d32fb01df0305338701d0020501c31c1108040331c401b60a1f12070707022601ca0f071008071b0509022d32f901b7390b0422070120010201e0100f051d050230100202380103080802023e01030e0103060220030102ba0503071e2306022d32f901df030501af300205061b0f03050a0e02080719060401be060b27090807031f090101c0300807051d060102ba150901112706020c12200a18050201c0350a050c07060201c00f1107170118070101c0201e010513060102a71806010e050301e0070909040402a7150a08060503110c07080430060201ff0a0e0a07052b0702019f180c142805022d32fb01c038040432a101df19030401cd01db02060e10019f3b040633d41322070405073011010707060301f107030410050201f10707050b050201c807180139050301c901076001980711103806030185019f071804360603019f243503036001980711102018071201870a00,488) else (if page<60 then (0x5001af120620110710080201e3028d432ec70830025e019f300a041b02d112070302132908032f850107028f432eac01b301c00505432eac23019001a61a200704019801a60a0e020807111809031001b01028070907110801321404030a041007011801a83f050507070504090f0b01050304030e1f060302c910200f040501a201b20e310e030d070301c0010507061b3804041807080429050434a307070a1021170704029c3f030e100706031f1a0303091504070302e9600301030e0601380707070310010d080101c020180705050201c0201f030401e0180703020c060101e007090f040401b1040c040b03350702019101ac142803050f070231d527074d40018f21090f0702130c0a0e030283111e0f0109050908010801d80808080a050336080a01019f2808210404019f1031030501c00106020b01091820060501c31d10030401e308050f040301c1022d030501c30429030c05030401ab0202082910070402d40420030602ec01070291040c040b050301d6070d130a150a070302f40403090403080306090101c020100f04031907100502050305080201c0201f030401c030020501e0100f03042c0b05030c05040c141c0309030302040901210612060e050201c0300f03035b59338d071129070806030a0101a7013711031c0602318e0d1a0a0e0a0e070201880a00018419d40201018419d3020110100202180103080802021e01032419d202052419d1041c024001870700,540) else (0x8021e03014001030804020202021c03011030020220100202380810030140020e03014004020202020c030108380202202002022001030818020230010310100202300103100808030102b30806011f2018070201c02010080705014001032004020202020403010197101020260201890700328101e0100801020441080102b201060401d10b100f050301cf14100c04030198071a030501e0100807040301e010090204050301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e300701061b0f030401b71a0807031d060231f002d6020807110f070202a5071110040407140d2804030291010f0807190603019d30a901c02905020807032d32f901c00305018801b60a310404019f2912070721060101a71a0807031f1f070101b7280818040301c0010507060b380404060b10030503110d280404061b0f190404040309040b031607031e0a0101c030080705050201c0300f030401f0080703021c060102ac3f0a07010609070202b13f030e0703060702182703020c07050418090101d9080106050913070101ff0a0e0a07032d070232d801e00e0b06052b1101880900,442)))) else (if page<64 then (if page<62 then (0x1be40020401dd0a020501e0071701060e060102bc23081601070d070101e01e01090b050101c0201f09090501019f10410303019f1031030401c020020401c7010501af1819100f050234c12a0711020c060201cf0828080706060104010102018b020002bb30070927050101a90e01090714060413029d0e01091806052d01f00f0901170313080313029d0e0124040f0a2609012101fd02090315200e24090102f7010402f2010402ef010402ea010402e7010402e30c0222040101e130f602b00807020f070202bb37020402e3070908040202be1e02040289100807190503028918070514050301e130be02e8110404080403210c08071f080107062a030502c91f1907040301cf2e02080205031c080102b82b0c091b050102b81138030402c9300205150318090c0807051a09011a02b1182711070916080102bc1d38030330d60a0e021e0a070907090202d9010601e9201803040f060101ab110722040502d9010601e9010601c52018030402fa0e0907050a06010804032103090f18080202d908180810070807080102ca0711101a011d010909032d02df041a0103060804018a0a0010100202080840030108023e03011001030804020202023c03012020020238082001890400,461) else (if page<63 then (0x1c020100f040101bb0c2406040240010320010302b13c060510050304020e0301400802020206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101c01b21030201c0201c030201c030020301e010020301e7090c030401400103200103100202018d04007e01e704060e03013d08017e01e0110b0309060201e0100c030306380701030c090c0c200321080102c5010602c0010602bd010602b8010602b5010602b0300c030918060101c007191c03050201ae0201e01505020111080101c0201c03030e060101c01b2103040d060101c020020501c11f1c0309050201c0201f030401e01c03030608060101c020010f010e05070101c007190718050301c020100f040301cf18020601e0070907080302018c0800019d32c6020132b0010101fc02017004014001010105041802011d330801300101240101220101019f1e2a030301bd0327180402019f1e301204020214020101bb05201f0402019f340205061d1e01021206011001010105041b2418060e018b0900,397) else (0x20010310010302043c030120083803014001021001020220020101c01f110f051d060108180201212010030101fe0105041b050240010320010302040c030120080202040408030120200202201e020230010310100202300103100e02030101c020100e01018f060001e015020701053c070101b001e01e030501b001f0020601e0100e01050438070102b20e33030502c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060101c007370105010b070130cf02c60e200310060201c02002050183019f0d1e161e0604019f1e2a17010906022d02bf043a04051902f3041a010306070201c0201f030401c03e020501e01e01050408060101920401a811071c041a05020301070d01141d0b05030c03018e0800101002021b02d1092004031c01030c0440030120023e03012001031001030408020202063803014001021001020420020101c00b10081c050108180201201002023c0410018d0400,369))) else (if page<65 then (0x19d3290070920050101f0030c091b1d1f070140010310021e030101f00f03060734060201f0030c091f1c060240010310041c030107140d0f08180602400103019d31f62a0303100103019d32970908040207110106181907070202060202040418030131ef400202103002022f85038a020320200202200103101010030140010320020e030102c0300c0309070602400103200402021c0308042905031c030809081c030c080101e007110f0a10050a080101c00f300302041f070201fb04030d040232af01034001032008020202060202040103019f302d03040301ae0201db120f0104070202ed060a0303050201c02019060208060104872f8603a909070501328302ec12020705060101bb14111c0309060201b71811180705030191080001e0100f03023c060101e0100f0306050201e0100f05040301e01f020501f00f03020438060101c0300f03021c060101c0300f09040201c03f020501f00f03020418060102ea32f91b3711050101c0201f03020c060101c0201f09040201c03f020501e01f0302040806011c0407110303010306090102e80b11030502e0100c03030604019008001e01030e0240018f0400,436) else (if page<66 then (0x2801012401011e01011001013801023c0408030140010304020603013c0102380802020404020102c841020302dd010402d9010402d4010402d1010402cd010402c838040304014001030802020301524201bd030e3111100101950a0002b02503080435060102bc010602b9010602b4010602b1010602ad010602a81804031130060102b937040c0414060131fb02bf01290406020703120a0102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e10060101bb14200d0309060101c020020501cf111c030306060101c02018070302019407001b02cc020c04031b02d1092004021b02d119030310010301f00f03020310060202b8050a100840060120010310023e03012001031004020202023c030102ee050a1008053b0701200103100802020206020204043803010504072003020427080132cd40020220200202018731fa020301f72eac038a03033010020233ab07092001910500,357) else (0x1bb061f1f03010199070001e0180703023c060101e01807030301e01d0211040201e01f020501f80703020c30060102b93807030e10060102ae37041408050201c0201f030204019807002001020801020240020110300201380820030140010308041c030103c0010240010308100202040c1003012020020233b501032001030818080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806010197060002ba010602b7010602b2010602af010602aa010602a718020507030e0a06011107020703040a0a05060b02a60417060402040e300a0106110a060111052b0801010504180601110828090105090106090108092009024201b607031e1a07070302c3040216060111070201c0380601050c10070102b728070e03010f070102ca0106051c01110a04060c060a0d01071101060a380602241d0201091201090801029f0816060201090828090202a7050901070801112008080b0101c0201e010504060102b70318071105030f02ab041404060b032d09020711133507050202cb2817032104030196080060010108010204400201103001950300,430)))))) else (if page<78 then (if page<72 then (if page<69 then (if page<68 then (0x2a7010602a33c0205029e241d020109180701221d030608110203019a090001f807030213050202b70304011048060131d101f807050c0e4107011808020233d001045b33ce1f030302b70718030334bf010433e801045b33e6020402a616020402ab11070140050120010308023e030120010308043c030101f80703052805023499010320010308010334c6010433ef010401b53393020402be010502af1801100402020e020204010302bc0f0904030c060202af010602a81d07030402ab2503080430060132d801e00e0a07052b070101fb04031520050201ff0305280828060130fe02cb0304110c212208014001020820020102b007070a0e23060201f807051d200502021e02010201f80104180b150b1d09011010020101c01f1907030d060102af28020602c4081904060e0b070131ef400202083802022f85038a0203202002022018020233ab1010080401400103200206030131d902cd041844050201bb061f011e0502018b0201c03d0502040602110a02400103200404030101b90720030401c0190719060201990700,401) else (0x60019c03091f280d070201bb06200304018101c11d03160503070103ac01022001030202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a83c03030915060102a8010602a53c03030e1006012eae0103432eac03ad02019c05006d01fe0160040120010201fc031111040201fc030c0c0a05020401020240020133ec04033b040110010202af1c020930050101e01e01050417060201e01e01050c0f24070101fe01091b040301fe01180c1d23060101fc03041e1f210601400102040102022002010818020102de0e0511040101b90719071906060120200202201c02023e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a5204033c01031c0402023c01031c0202030101b001c0201e040201b001e0020401c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c02011130060102b7010602b2010602ae010602aa3c02010918019a0700,393)) else (if page<70 then (0x18b01ff060308050201c11e20050507100701018b01c31c201105030407092804052d34a6042117030e070901a00a001e0240030102f0010220010302043c0301200103020838030102a20d130b35050120010302100202040c0202080830030101e0110806050429070101e00502170128060101ff0504152022060102ea2102023e0220030102041c03014001030208180301018b01c03f05040811070140010302100202080810030120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe01050408300601232001de01051a06040216200b0101e50218050c1719070101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440030101fc030c0c093f060102f0010220010304023e030133e8040739040101fc0303250402200103040838030120010304100202020e0202080830030102b11c0308042c060103031e0403112707014001020420020103901e020101f90309020c0c0429080201fc03181028050210100201202004030101e01f030609022d03019d0900,412) else (if page<71 then (0xc1ad702023c0102380802020404020102b445020202cd010402c8010402c5010402c1010402bd010402b8380403040140010308020201a5040002bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c1808011302a4020308040e1112130a0102cc010602bc0c041904060e070102b00c0305070c10190c0901010e09181908060301c03107010605060101b7092718040301c0300807030201a4070035b7010202be32f95203011c02eb020220023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c020208083003012f850104432eac02ea0303202020030140021e03014004020202021c030140100202020e0202040c020208081001a1040001e01f030204083007010309080b03060b040d1c0a01018b01c31c20030618070104111017030e06020703021c1703020c080202cb07070a07071905020a0a02018b01c1023c0404018b01c31c20090503018b01c33c03060503018b01c03f030501c0011f1f05050401c03f02060306071808030204081001a00b00,406) else (0x30bb02c91f120707060101f00f03020736060240010310020603014001031004020201c0013007030401a9070001f0080703023c060101f0080721040201f00807031e050201f00f020501f80703021c200601019907091604020c1010090101c0300f03020401a807001001020801020240020120200201380810030140010308040c0301400102100102300802020208020130100202300e020238010308080202380103080602030101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a7040406041e06020a05050401180207080202a609050a1e0320070102ba0e0118061a09070102a3030e102805030711101b0d050302b30a022e0807060201b70930030401b70a2f0b040301a6070034fb01015001010801020440020120010201f00c020301f8040320040101ff110709171c060118010114010101f8010611311206010e010102b00d23100c0501400102380102040802010c1ad80401a50400,370)))) else (if page<75 then (if page<73 then (0x33b20103019d32970c0201ac050002b0070302024906015b34aa02032d34a810030234aa010402b7010402a4070903025b34b202032d34b0020308010302be010402ab010840040110010308023e030110010308043c030101e5020809073006012d2f2d31cf01f80706032d32ab01f8010605032d32ab01f8030421060201ff03020c040301ff060b10040201f807140d2f050131d101f80721012e060134e301032d34ba02032d34b8020310010334b1010402be010402ba010402b7010402ab09020308200202021e0202041c020201f8070315040301ff030213182006010c030507150c031808012e30c1028a02280f11070133b301024001020810020101fd07130e040331d101f807110e0220070201ff060230090f060102b0010632ab01f807071a21060201ff050c10012006020201020199072120010e0601291001ec030d170409100406090c0132cd01036f31e04003020838020230100202019d31e0370303019d329007030302e30205090805015001a8070a07013707022e308d02c91f04030c030c180419060201f81101060917110701a90900,412) else (if page<74 then (0x441a940202441a9302020e0240030110010302083803011001030220020208182003013001023e021003010c0101010501050c01092609090101ff050108040301fe010504053a060240010302080803013e0102301002020e0201af030001f00e010938050101f00e0121040201f00f020401fe01091820050133ab040f03016f32c30c030101c03e0105040801ae07006f32d202010c0440030101fc03031504024e0201fc0104140602100103040838030101fc030903152f060101f00f030618230601100103042002020818200301400102300102041002010e01013c010237199202053919910208360502301002020c04020132b301f0010d010918070401f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101f00c020401f9030321040201f00f020401fc03091820050102a40a030f2015060102a1030a0334050202b30a171010100601339001026f32a3020201f72eac039d03022f851a0383030202d90c020e02260201ac0800,384) else (0x1fe01061c021d060202040b10061a060201fe01051c0719060201fe0105012a1107070140010302040403014c0401fb030b0a2d030801400102080201b7030003b1010101f503070e33050101f806011130050101f8060121040201f807020401fe0111102001b606004201014001012501f8070315072707010a010140080201380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002c950020110023e03011004020202023c03011008020202060202040438030110200202021e0202041c02020818200301018731ca0203103010030140020e03014004020202020c0301019d31e0300709050102060801b1040001f00f03020438060101f10608050537060101f00f03021c05025b32b301f1020c050402aa010732b301f001020b0109070301f00f0306040301f00f05030401ff03020418050201f00f050517050201f00f0309150502060809010f0820070101ff05040118021d07017601f0060903061f070201f00f0302071c060201f00f0a1806050201f00f0c18041906010503050410080f1101b00900,409))) else (if page<76 then (0x1fc03110b0620060102f520080e04013c01023e020403010402020101fc03040d111f0101bb08004e0201fc01040d3207016d01fc03030301fc020121040201f903031e032001ba07003c0101020e300301021e0202101020030103030903020418170801380802010401b902002501f8070302020139080101f80703020c30060101f107050c070722070101f80703021c050201f807061b04022d2f2d31cf01f807060431d101072501f8010611050301f80705030401ff03020c040301e10106070a10060201f80711030d0502042501f80704055b31cf01f801061106042d32fa01a907070a0e0703019907070a07070220080102b007070a0707041e080101f807031e031d060101f80703022b050202b007030411050301f107070c05050301f80714041805020b02a507030418060302b70302020a0e111101b80900060240030101f80304030e310601080103021030030102a4021303022501f8030411042d07012d32ab01f80711050332ab01f807070a10060201f906051309050231d101f80711040402b007070a0e050302b007070a070702210801080103022002021010020201f80705130a20060102130a061d050101ff140e0e12050101ff05011b1d050202b7070a070702170a0801083802023e0208030101fe0105011b200701b70800,487) else (if page<77 then (0x1e0100807030201c4070002023c0301020602020404380301020e0202040c02020808300301021e0202041c020208180202101020030101ff03011d040201fc030315091b060101fb04031e040201fb04111004025b31cf01f906110e0217080101ff0819030c0801c10700038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c0202081802021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a01be090004023e0301380101020e300301021e2003013c04020140020201bd040001fc0303060830060101fc03030e0729060101fc0303011d050201fc03030618050201fc0309030401ff03060810050201fc030c0c09050201ff040d0b0520060101ff0301180c1906011401eb0a0a0d03110c080130bf02b102031306071c0201bc0a00338301012f850102432eac03900301020240030102f0010204010302202001bb0400,418) else (0x1b02d119030310100202100103080808030120010310020603012001031004020202020401c9040001f0080703021c060101e0180703020c060101e0100f03020401c80700100102080102022002012001020801020210020101f80601210f050110100202100802021e01030e02080301200103100404030110100202100e020218010308080202180103080103020602030101e01002043201c607210208060101c709001001020801020420020120010208010204100201181b02d129040201d31008080c050110100202100802021c01030c0408030101e00711030201e01008070401200103100206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c504007e01e0100c03030601c40800,306))))) else (if page<84 then (if page<81 then (if page<79 then (0x1f00e010918050101e01e0105040801ce07000c042003011001030408180301101002021c0410030120010304020e03012001030408080301041c020210100202100103040c04030101f00f05040118060220010310020201cd0400181b02cc02310501181b02d12e040101f00c03041d050101f00c030918050101e01c0303060801cc070020010204010202100201101004030101f00c030301101002020c0103020202030101f00e020201fc020101cb040034d301032d34aa02032d34a8020301e333ce10030234aa010402b7070903022d34b202032d34b0020332fe010308010302be010402ab010820040110010308021e030110010308041c030101ff0305101805012d33ce200302101002021808020233d01f020302b70718030333e8010402af010502ab11070110050120010308020e030120010308040c030102ec0920030208180801c90400,333) else (if page<80 then (0x1e020803010401011e010218080202060201d7030001f8060111100501040f0c0401d60500080102042002011e0101101002011801021c040803010601011c010218080202040402010201d5020002b4010502b0010502ac010502a504031110050102b11805060401349c01022d33f3020234c6010333ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c0301100802020206020204041803011001031b02d1091010050103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f0302041801d007000e0220030110010302081803011e0210030120010302040c03012001030208080301021e020210100202100103020e0201cf040003b101ce0200,300) else (0x2ba010302b7010302b3010302af010302ab0c0201e4040002021c0301020602020404180301020e0202040c020208081001e104001c02ea020101ff030204081001e0070002041c030102080202040418030102100202040c0202080810030101f8060111070501021e0201df040001fe010504081001de070004021e0301020618030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090001e133ec020131a901022f85010201892eef0202432eac02f0030102022003011801011c01021e020403011e01021c040202020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c1003010818080301200206030120040202020204030133d018020302a40711070101d9060001f807030e1005015201ff050c010f01d8070006022003011c0101080103021010030101f8071101060a0601180801d70300,361))) else (if page<82 then (0x8020201f5040035b501013589010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f302002d01b633d501f2040002020c03010206020204040801f1040002040c0301020802020404080301121ac60203121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed040008020e03010804020202020c03015b34aa02030808020202b7010402a4070108040110020603011004020202020401e9040006021003010c01010801020e020803010e010208080202060201e703005b34b6040301e60500080102041002010e01010801020c040803010c010208080202040402010201e5020034a40d01020b050134e601025b01032d34bd02022d34bb02023389010234b101032d029132fa030302be0c0201e40400,308) else (if page<83 then (0x1ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101f1010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d0200029001010288010102840289020002020201fb040002020401f90400020404030102060201f704000402060301040401f50300,289) else (0x1cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d0010101cc010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001da010101d5010101d1010101cd010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f402a10200,278)))) else (if page<87 then (if page<85 then (0x1a00101019b010101970101019302f1020001a9010101a5010101a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b9010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd0200,278) else (if page<86 then (0x19c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c01010197010101940101018f038d020001a8010101a4010101a00101019c0101019701010193038902000197010101930101018f0101018b010101870381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a302f10200,278) else (0x6901016501016101015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a010101910101018e01010189010101860397020001a003910200,255))) else (if page<88 then (0x5101014901014501014101013e03df02005301015001014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015303d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015e01015901015601015203cb02006701016401016001015c01015701015303c902006901016201015e01015901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d03bf0200,216) else (if page<89 then (0x2f01012701012301011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501013101012e03ef02004301013f01013c01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e10200,214) else (0x2b37ab02002b36ff02002b36fd02002d36fb02002b36d102002b36cf02005b36cd0200018701015901012b36a30200018701012b36a102002b35f702002b35f50200018d35f202005901012b35c9020001e101012d01b602015901012b35c702002b359d02002b359b0200029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f902002b32f702002d32c902002b2ff10200152df702001804e702002d2ff404cb03003504ca0200,226)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389).symm
def seedValue (i : Nat) : Nat := bankIn (if i<5744 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<5744, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨739,0x1b20d3609281c20da06b02c002200c,62,0xae3963522fc4c346b88d6c146028bc209892f1a9459b0a250cd21a103a64171943b03f833e06cd8d2f23a0451890b072307ec45049971408019809ec033850e09be59bca53815617d8005c4fd90f0085645382d703cf2c90593c9f893de08344ad8630841908442a789c3042c085a51e8b2c965c⟩,
⟨739,0xd9069b04940e106d035802200c,63,0x11d0611059005c412642fb10032c0417988d50c31255428fc39282e306f607ac6cd91d0228c485839183f622824cb8343027b00ce143826f94b52942525ca52015617d8005c4fd90f00856453883d93de0b5c0f3cb24164f17102d3c20c08a5256c318420c8422153c4e18216042d28f45964b2e0412⟩,
⟨739,0x6c834d824a07083681ac011,52,0x230224f03928d4a122a4aa868415c6235456b0acb15941f3a0ce417192b6114a318420d0419084445389ef11d0228c485839183f622824cb82d703cf2810143826f966f294e05585f6001713f643c021596482c9e2a789c3042c085a51e8b2c965c⟩,
⟨1042,0x4001b80c105c02dc1660b00500274118037,7,0x5718acb11811f32245483e9146⟩,
⟨1042,0x6c834d824a08003841b40b7058018002200d,56,0x18a658049d71593169e3e6c04f11170bcc423c74b0412114a318490b15b62b181a18a4b94a4153c4e18b2c90b427f60ce48a60b0c00e45970750872307ec366c41216682cde529c0ab001721e010b4a3d042b27fa0b8c8a30bec0858450499705ae079e5920b2789fb⟩,
⟨1042,0x3641a6c12504001c20da05b82c002200d,50,0x6708ac91edc4aa86a5007c1eae394805c8419078e31d4640041219f037ec6cd8d2f23a0485839183f62b6c502026f94a12cde529ca7b14a402ac2fb04fd90f008565920b278a9e270c10b4a3d165921684ff4171842c161801c800b965c⟩,
⟨1042,0x1b20d3609282000e106d02c002200d,67,0x44387cd8f6f0bcc564c6708ac9077a56ac6a5007c03023a6405c8419078e318445212b6082433e000c0dfb1b3634bc8e81146242c1c8c1fb1141265c502013d84df00ce59bca5394b529da5284a7b14a402ac2fb04fd90f008562a789c3042c085a51e8b2c8bcf05c60ce403d914c161801c800b965c0b5c0f3cb24164f⟩,
⟨1043,0x1a6c10285200e407102c0124088011,4,0x159202f067c0017⟩,
⟨1058,0x364024a08c84041c20d906401c00d4038,10,0x612893c18f651e8b2c965c265c2fb0b3794a7⟩,
⟨1042,0x6c834d824a070836802200d,44,0x7864ad84528c6101723528670920708241088209807b19f034bc39183f622824cb82d703cf2810528428704df2cde529ca7b14a402ac2fb000b89fb21e010acb24164f153c4e18216042d28f45964b2e02e3⟩,
⟨738,0x6c834d824a07083680c0011,68,0x24e049b08c0917e0e1a571cad78b492c0a0dec5c4143b05c407ac0f901fe03f820901e192b6114a31846cd9646228c485839183f622824cb82d703cf2bca584806616682cde529c9fd93fd26dc0b8c21101f60824525ca520a9e2cb2597013d80670d0c4e1828704df02ac2fb000b89fb21e010b4a3d042b2c90593c2160cf8⟩,
⟨738,0x3641a6c12503841b4011,55,0x57c58602701ede32d44bf81fc19c2342067303fe109635280f980b908320f1c171042203ec104854f1386292e53d8b37850e04f60330a5214a70d0c137c0ab10f028102fb0216042d085633e0b24164f00ce005c6fd8d9b28f44740b2c965c13f64cb839183f6⟩,
⟨739,0xd9069b049421d08c84001c2061024805002200c,67,0x4ac893b1270247e496c91e91ae28a035286708f6f1618057c53402702302320cae28cad2b5a56aca1d897f1eae3a640fe03fe109607cc6fd8d9b2cb851e88e81146242c1c8c1fb1141265c16b81e796482c9e4ff813e006707ba106405c89fb2cde529ca7b14972948334856480bf002e2ae460182e2294233e0697961e⟩,
⟨1042,0x1baad3604001e40e807203841b60cd06402f01600a9052028013a08c03c01c00c204c,25,0xd4a25cc338463a8f6f15f6445089410831f363e609a315932c525790ae695ab1eae3a6467c0dfb1b3648589f91152⟩,
⟨1042,0x6c834d824a0e704642000e1030812402200d,53,0xb47169e0dec1ae80810dce212c2090cad1500320c586026c04e001c803d80710672594cb2e147a23a0451839183f622824cb82d703cf2c90593c56d827c00ce0f7420c80b913f659bca5394f6292e52906690ac9017e005c55c8c0305c4528467c0d2f⟩,
⟨411,0x3641a6c12508742321000708184092011,40,0x1148066c7300b9309be09b006780cc019c20481ff03fa10960b8c0f984122bca366c00c11d00b5c0f3cb24164f265c1c8c1fb027c00ce005c1ee89fb08322ae460182e2294253d8a4b94a4⟩,
⟨411,0x1b20d3609282321000708184092011,37,0x111404741c944258e992b5456480cd8cd2292e02fca52042b19f0366cb2e0d2f23a0451890b072307ec450499705ae079e5920b27827c00ce005c1ee89fb08322ae460182e2⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨739,0x3641a6c12503841620990440184092011,48,0x29ea09dca4b149519a4028078385e61cb83a507740c7a2b585620acc0f4d2b28400888a10c512fe47e851f0725109610ac6fd8d9b23a027ec8a312160e460fd88a0932e04f8019c00b84191572300c17110750b5c0f3cb24164f⟩,
⟨1042,0x3641a6c12507382221000708184092011,57,0xb4f07703f982f30e5e1c1c12ec63a912b2250443c77404d4217e5628ac989be2b5c56ac7818e9919a409dca7a94b5292c5254a4a165c23a059008a3121622824cb813e041900ca019c83a85ae079e0b8c50a0d9b0e460fd80ab019b002e27ec55c8c0305c410acb24164f⟩,
⟨1058,0x1b20d3609281c20b004c822002200d,22,0xad60f062b2839707cd00730672005c6cd965c23a0485839183f622824cb88a902e20b5c0f3cb24164f⟩,
⟨1068,0xd9069b04941ce0d48384132088030806002200f,32,0x169e0d6c7f305e61cbc31d48959128221e3ba026a10bf2b14564cad715ab1b365970b201146242c1c8c1fb1141265c0b8883a85ae079e5920b27837b⟩,
⟨1042,0x1b20d36092843a1000708184092011,43,0x3ba0ac38e5c0e1c3c1874c842c12fe0ff80f981ec082457948a31216228209f01ee841900ca019c83a8e600b5c0f3c99711d008440b8c50a0d9b0e460fd80ab019b002e27ec55c8c0305c410acb24164f⟩,
⟨411,0xd9069b04941000708184092011,28,0x1cb83c1877415aa2b0c10481719075142805580cd8ab90856005c6cd91d013f6485839183f622824cb82d703cf2c90593c60182e2⟩,
⟨739,0x1a6c070836c1820b70520274132028,11,0x564c86295870e4a391c73010751b3645183919141⟩,
⟨1042,0xd9069b0494221074838416009804a012406e011,44,0x160e2c305c4135b289402f8027143c29ec146c0fe14a429420538894110f067241647cc15e02b2610ac67c165c1a5e51e88a3072307ec45049970c0322a40b882d703cf04f8019c06604df2c90593c00b8cd2⟩,
⟨1042,0x3641a6c12506a01c20b004a0180092011,46,0x5a38b4f1618106005f004e29ec146ca5214a10442178caf31599082433486fa8de81d321c2c67c0d9b2cb834bc90b0723180609f003388ab114a27ec06604df05c64ad863082e207ec4cb82d703cf23a05920b278017⟩,
⟨1042,0x1b20d3609283501000708250092011,44,0x1710314c019141a0bc6580487f15982b26400882c92aa222825fc8fd0a3e0e4a212c20911460e4645048a9027c00ce045400b8c0313f634bc34302e3256c31840cd82e207ec4cb82d703cf2c904740b27842b⟩,
⟨1058,0x6c834d822008804001c20db05b82800c004901d00c0040011,18,0x62993c717102d3c019009e0bc65804acc965c22a416b81e796482c9e09f00338017⟩,
⟨570,0x1b20d3609282000e105902c4092011,60,0x24d83b105a58b472c2457941bd960003d62d3c629833908302e20a0d130127503e6c11d10ff2b261088586111412fe18c08fe1207147c1c944258dfb1b365918b2e11460e4645048a9027c00ce045400b8c0313f634bc34302e3256c31840cd82e207ec4cb82d703cf2c904740b27842b⟩,
⟨1058,0xd6304001c20dc06d82801120870300144092011,11,0x580caf40c5316744e889e38b0c169e105c20c0b88⟩,
⟨1068,0x1a6c08c81c80d005a0280124032008,5,0x51b009c528467c0017⟩,
⟨1069,0x35e9a6c08c036c09203801b8080032008,9,0xb9a0a30085c0f380671bf6366c0660017⟩,
⟨5744,0x1b20d3604401b606002b014009204101b8080032011,41,0x8106ba0fe806309930b4e01c40ae008c003832840900c8304e006040b00b9a19f00060b2c965c079e2b6c06614a629da146ca50951a294453d8a52042c085a22acb31027c00ce005c6018d2f⟩,
⟨1033,0xd9069b049414807082dc0b0057028013c092011,28,0x812178c0f981ef00f609b0535827c00ce3a843918d9b022a005c60189fb1a5e1a1817182e207ec4cb82d703cf2c904740b27842b⟩,
⟨5745,0x6c882000e806082f01700b7054829014008702c010406e031,7,0x57148c095ad12323a64412084b⟩,
⟨1033,0xd9069b04941000708140092011,57,0x23a20fa3a642090c3a275c0ce458601fe0c6059c45a784092ce033482160dfb1b365918b2e1146242c1c8c8a081150a3652846018d2f29ec5290b34166f294e10b4343042b09be0b8c95b03f6265c16b81e791d02c90593c45589fb114a31840cd827c00ce005c1711662⟩,
⟨411,0x6c834d824a0800384092011,28,0x47441f438584122b5e581462993c7169e108820c0b8808124ad8630819b1b3659708e803f622824cb88a902e20b5c0f3cb24164f⟩,
⟨570,0x6c804941a808003841b60bb05c02dc1620a904e824010e048,37,0x134d23184d009bc124d1f5e5830b0015df28344ea09800f9b2436487888195742b2e3c1c549947a23a045188a091521be42a78b2c965c1d4228f84fd920723f44cb888a12aa⟩,
⟨570,0xd9069b049410007082dc162011,62,0x7f30ebe06f62dfc0f5803218a6525c9bc14a41f5e0ce41db0f9b28344ea02f196042b2655c087f15e52b3056b8ad595aa04744aa888a097f147c1c944258d9b2c8027ec8a312160e4645046019152153c066cb2c965c0d0c10ac066027b09be0b8c17103f6265c16b81e791d02c90593c0338017⟩,
⟨1033,0xd7a099849421808f036c0e805802200f804001f00d006402800e,6,0x22c8b9a181e12681a0833b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨1033,0x3641a6c12504001c20de068033416e011,81,0xb4f16880d6c1bd8409195601ec6418ec203f8330889711280b2051007cd8af91f822ccc67c16621a5e1a18215827b00ce56bcaf295932bc058c4ad589be247e49c095d11810e203a84a3d1146242c529ca5314b529420ed82f195982b54033000b8c800a5a314c26f82e318064e2c8c616042b5c1c2c11d11d01be4366c39183f622824cb88a902e20b5c0f3cb24164f153c066cb2c965c⟩,
⟨1033,0x1b20d3609282000e106f034016e011,61,0x82427f407f80fe041e00e42c30204938b0a5a4630629964613f64ff88a90686085609ec033917e0e203a84a3d121622824518b0f16042b5c525ca5216682cde529c1db05e32b3056a8385823a1be42a780cd96592cb8366c3918c030198137c17182e207ec4cb82d703cf23a05920b278017⟩,
⟨1042,0x358c19c08803841be0db05e02b414009d010007c022008,11,0x107458601ec1f820ce41ad8f9b169e44ac9e39152⟩,
⟨570,0x6c834d824a080038416e011,60,0x2aa14b45a78b0c18a84de89bc137c17101024209149729480ed891f85e322d049c095d16042b2656608c095ae2b5656a8388070b047409ec066068609be0b8c750842b00ce005ca3d11d013f6451890b1141265c300c8a902e20b5c0f3cb24164f1be42a780cd96592cb8366c39183f6⟩,
⟨739,0x1b20d3609282000e106f0330032011,77,0xd61221015389cf855c16d8443c0c405e609e8320c65695ae2880577874c8f5710b633640fe082107fc0fe8203084b03d807f820f0072161810ac67c00181bf6366cb2311d02c804cb890b072307ec45482d703cf2c90593c54f019b2cb2597045203dd01985294a6a948e29505284a4b94a41a3a59bca53826a0a8809ec033801713f6318495b023a18060b88a3d0d2f⟩,
⟨1033,0x69b02000f206f037019a0c906082c01520a4050027c13a09a,14,0x74c95ac243c5650ac90f9b1f8248fc8b2916a21f8366c8a31216⟩,
⟨1042,0x3641a6c12504001c20de04f8140032011,42,0xac98f9b2b320ce474a01f3147c212c204910f1b3651e88e811460e460fd88a0932e22a416b81e796482c9e2a780cd96592cb80f74a4b94a404d4151013d8067002e27ec63092b60474300c17102e3⟩,
⟨1058,0x1a6c09b04982200b60308140082030014007c032011,15,0x65027a048710b6027c019001811560f7413d8067002e17d824c88a4⟩,
⟨1042,0x1b20d3609282000e106f0140032011,32,0x32813d0243885b07fc0fe821104990bec1798209164f00300fd845588a429845354a509497294809a82a2027b00ce005c4fd8c61256c08e860182e2⟩,
⟨1058,0x69b028011e04001780a204101b807c032011,3,0xd681af8340⟩,
⟨739,0xd9069b04941000708378032011,50,0xace8e942bd428f85a384091c20443c2f304221d7c10805bf0b7a16fe1048171842b1b3651e88e8072307ec450499711520b5c0f3cb24164f153c066cb2c965c114852d4a5094e6294a09a82a2027b00ce005c4fd8c61256c08e860182e2⟩,
⟨570,0x6c834d824a0800384032011,22,0x1de8b4f0bcc4f1c8bb82e3296a5284135027b0a88593c03380172cb827ec60182e21148318495b023a⟩,
⟨411,0x3641a6c12504001c2011,26,0x86287251e9a3ab0874107509c0137c11d0a9e033637ec6cd96592cb8451890b072307ec450499705ae079e5920b2782e2⟩,
⟨570,0x1b20d3609282020e106d8274050018,28,0xe1c3728ad690c52b12561cac30f4d09a831ec63092b61cc041d46f784df2c90593c6fd8d9b23a0451890b0723228228fc99709fb⟩,
⟨739,0xd9069b049411907483840c2011,29,0x122619cc2a786a500bf125e334867c00171a5e5964b2e0723266c4cb828709fb2cde529c296823a03360fd82d703cf2c90593c60182e2⟩,
⟨501,0x1b22d9069b049411007b03a01ca0e106c03401920ba04a016002200c,35,0x4170952135d10483aec0fa8df22cb845188a0827b00ce005c1df023a05c416b81e796482c9e57607ab8dfb2b5456ac74c8a3f03364cb84fd91d0242c1c8c1fb0d9b⟩,
⟨501,0x6c834d824a08c83841b00ba04a018402200c,50,0x6708d4a03ec24f054f01f527f45100b118f5705c614b463c0cf81bf6366ca3d11d02cb2597090b0c0327fc4cd499b13380a1c0ef80fe00cc04f608e817105ae079e5920b278067002e28fc0cd932e13f61c8c1fb1497294859a0b3794a7⟩,
⟨501,0x1b20d3609283380e106c02e8128011,51,0x23c4297166c184a3384203035a067612642fb08a518c207d4aa694e6296a59bca5294a1294e0ed82f30339221e16407cc105919f034bca3d11462282300c8a90d78266a4ce099b932e0198005c1df023a03360b881fb05ae079e5920b2789fb⟩,
⟨950,0x4641fc0fc07802000f20720350160082037,7,0x59b067088f111a0529caa694a5⟩,
⟨1033,0xd36092823210107f03f01f00f203c0180032011,19,0x264c30e80901ad810186a68c2519f0005c9970d780a1c0ef84fd8c612cde529ca7314a5⟩,
⟨1033,0x6c834d824a08c83840c0011,25,0x3b60a5c1024a508cf81a5e51e84fd8c031af04cd499b1338266e4cb811d019b05c40fd82d703cf2c90593c4528c61⟩,
⟨1033,0x3641a6c12503840c0011,38,0x90f91d31ec2566cacd0a9e0bc610b404584091d424ad84528c611bf6366cb31147a2cb2597090b0723147e4cb813d8067002e14381df023a03360b881fb05ae079e5920b2789fb⟩,
⟨950,0x2320fe07e03e01e008003901a80b004101c00dc040011,14,0x30e8406132622f86708d6c1ae235286a683b62cde529ca7314a5⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨501,0xd9069b049419c0708360174011,70,0x57d912816183e6c0390339268c37906f701fc289222489fd088720fa07d4b2e147a228c45049f913fe22a429100660c782b9a5790b118f571bf656d8ad50e9905c628fc8e812161d4222901db026a04f6019c00b85440a5a102460183be0a1c08e817105ae079e5920b27933726704cd899a932e1af0066c4fd8d2f19f01c8c1fb0d9b⟩,
⟨411,0x1b20d3609281c2011,71,0x2d30a2b936d27f410805bf93a8110e00c81ff10fe255444504bf81f52b2631ec2f188a4076c56d8acc15ab2b54588caf514971d323d5ca5202e304d414b463f0c7808120ef8287027b0a8808e899b9338266c291099a8a3f1af0066c9ff0c0305c410ac67c0067002e37ec6cd965c1a5e47404fd9146265c16b81e796482c9e485839183f6⟩,
⟨501,0x1a907903a01c80d806a0324152087,2,0x6f20df2⟩,
⟨570,0xd9069b049411907f03e01d00e706d82c0022008,56,0x3022f1c5ad8647144635c46a681610172106454f01f5217c14b4afa04df1d323d5c7300018002e37ec6cd947a23a05964b2e05ae079e5920b27932e242c1c8c1fb03dd18c027ec95b14340336529ca7694f629485494a5193f218064ff8a248c83198433e0a508d2f⟩,
⟨738,0x1b20d3609282320f80780168092011,15,0x33845648d4a017e02e455c8cf8002e34bc4fd8c6003365284b3794a7⟩,
⟨570,0x6c834d824a08c83f81f00e8073836c022008,33,0x10be1b6657ccac50de42b5c3c1c6f90a9e05c4481c11d144928f44740b2c965c0b5c0f3cb24164f265c485875092b62868066c39183f61b364fc860193fe⟩,
⟨739,0x6c834d824a08c83f81f00e8073036c162011,63,0x3b885a30e5e09c842f826f8e13211e3a586d9941a27504fe893615f32bda575cac510fe2c3c5848af295b62b5c56a87838df2153c158017112aa222825fc8fe1207147c1c9421591d02cb259704fd9146265c16b81e796482c9e485863008a51d424ad8a1a019b0e460fd86cd94a829424fc860193fe⟩,
⟨950,0xd6369b0390119074036019208803201840b40500270104022008,25,0x795080c2c703d081f306140c400390a6816183c786ed8ebe15c42d3c00b8d9b07ba53e8a5095012a625288a4b94a4⟩,
⟨1033,0x67818e0be050027c134087,3,0x3f4870a0e5e⟩,
⟨950,0xd9069b049423011686782320f607403941b60d80648064022008,42,0xd2837b21541024887916c0102179842483bd078c0ed85428df215b6006000b965c228c4cb82d703cf2c90593c1ee8c6013f6229475092b62868066c39183f61b3652d4a5094972948300caec0cad⟩,
⟨570,0x3641a6c12504641fc0f8074036c022008,63,0x22e05118b93012035c40b00cb81a9a09c005f80b908322a781db0c83195a4fe885f052d2b3456b8a2016232be8137c8e98e991eae3980171823a19f0005c6fd8d2f28f44740b2c965c0b5c0f3cb24164f13f64cb890b0c60114a3a8495b143403361c8c1fb0d9b294e5574a5094f629484fc860193fe⟩,
⟨739,0xd9069b02320680308168092011,5,0xbf157233e000b8d2f⟩,
⟨570,0x1b20d3609282320fe07c036c022008,39,0x35c416306172cd2201c4030423144010189130cd9153c0b8c669023a180633e003380172cb2597039183f607ba31804fd88a52868066ca50953f29485398a528d1d2cde529ca3d0d2f⟩,
⟨950,0x6f5b6f9a6c10285c02800fe0748324152072030810406e011,16,0x1ae20b1830b9669100e20182118a20080c489866c8cd219f0019c00b83dd⟩,
⟨1042,0x69b023208003781400820370180080022008,15,0x1e0c038836d0c2e07f8040842b002e5918b24164f292e5290a7314a5⟩,
⟨1058,0x23208003c81c80d4068030810406e019,2,0x4648534⟩,
⟨1069,0x3753ac6ce808c03e011907883b01d00c906082f016e0a904001fc0de04101f00ec06200f,16,0x12ca34f01bc0d6c10922d3c99d0a3b26f64a4494494a72aba5284682884b⟩,
⟨1248,0x8741fc0f807b832416e0b0054823810e037,6,0x70213fa121a24106f9161e⟩,
⟨1069,0x1ba9d9069b02320fe07c03c41d00c906082f016e0a904001bc08203e01d80dc06200f,28,0x247e49807ef143b14743a7c42484e0085a0decb27965c28f456a8ad7961a2b583c1c6f90ea11b36474090b0d71294e3414425897f⟩,
⟨1069,0x3753b7ad9069b049411907f03e01920800378140022008,71,0x327406413bb1ad84a2499d13791ed82c3003901ec085a3384431897f07fc2074203084b082434146fd965c228c0f7445594a2292e56a8ad7961a2b5803306730cf80120137c6d9958a2b5c3c1c1db0d1d2cde51e8a7314a52a7e5290a5094a7114a31806978ea123a0485899712b61be41c8c1fb0d9b0b5c0f3cb24164f002e50d00cd89fb⟩,
⟨1252,0x1ba9ce808c023210107883041780b705482000fe06e02080f8076031,10,0x4d809761a7835b0424933a1476529caae94a1⟩,
⟨1252,0x3753b7ad9069b049411907f03e019208002800c4022008,67,0x15f023a06080932179889d084909c00dec0f6007216183db0272097f19c20ff8203084b19f037ecb2e114607ba5574a5a94972b5456bc6b8809009be36ccac515ae1e0e0ed868e966f28f45398a52953f29485284a5388a518c034bc75091d0242c4cb895b0df20e460fd86cd85ae079e5920b2780172868066c4fd842d⟩,
⟨1307,0x1ba9d9069b049411907f03e01920800340140022008,60,0x1e064ce88b612071ad81798670899300680d68403861d0c2e0204272042d0120005c8a303dd1156528ca4b8d4a0844137c6d9958a2b5c3c1c1db0d1d28f45398a52953f2948528475091d0242c4cb895b0df20e460fd86cd85ae079e5920b2788a5286831800cd89fb1a5e33e0b3794a7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨1058,0xd9069b049411907f03e01920800340140022008,38,0x6a6851b084433e026f8db32b1456b878383b61a3a59bca3d14e6294a54fca5214a1294e229463009fb1a5e3a848e81216265c4ad8a1a019b1be41c8c1fb0d9b0b5c0f3cb24164f⟩,
⟨1307,0x37ac0fe07c02040c2041,4,0x1ae235345118a21⟩,
⟨1069,0xdd4ec834d824a08c83f81f00c903c0140022008,59,0x1e4c4c9807200e2327c30e81fe1016139021686fc1a9410acb2303dd115654c4a5114972a5a2b6c211051b0120137c6d9958a2b5c3c1c1db0d1d2cde51e8a7314a52a7e5290a5094a7114a31806978ea123a0485899712b61be41c8c1fb0d9b0b5c0f3cb24164f002e50d00cd89fb⟩,
⟨1069,0x6ea7641a6c12504641fc0f80648140022008,51,0x2e4c5e38bf8176624e83238646120014d02168d7107ba22acaa695252946146c26f8db32b1456b878383b61a3a59bca3d14e6294a54fca5214a1294e229463009fb1a5e3a848e81216265c4ad8a1a019b1be41c8c1fb0d9b0b5c0f3cb24164f⟩,
⟨1252,0x6c802f008003f81e40c205f02d0160070037,5,0xbb6172624e85e38900⟩,
⟨1326,0xda607f02320fe078837018209d04001f80f20760348160082038,10,0x8aa933a193a35986508a121274529caa694a5⟩,
⟨1058,0x3641a6c12504641fc0f80648140022008,75,0xdec0408e04103a39740638bc2196a320c47288f90a5c13905f9120717ea306867086470c8c234042f05341a9a59a4b36042d084433e01ee88ab292e5534a9294a30474146cb1895ab0198137c6d9958a2b5c3c1c1db0d1d2cde51e8a7314a52a7e5290a5094a7114a31804fd8d2f1d42474090b132e256c50d00cd8df20e460fd86cd85ae079e5920b278017⟩,
⟨1058,0x1b20d3609282320fe07c0324022008,71,0x123442f04990bec3528b3605e619c238409e50d9e23be39749fe944027cc4d249ac0f1d17d82c3075f0f18083c2dfc2118b880844137c6d995d72b1456bcad715aa1e0e0ed86f9042b19f059708e805ae079e5920b27932e242c229475092b628681c8c1fb0d9b294254fca5214e62a9a529468e966f28f434bc11d051b294e31800cd89fb⟩,
⟨1069,0x6c802320e006402000fe0580280080010005,19,0x5800c08b93178e2d6c5fa86470c8c006063014ed294253d8a52152529462a78b2c965c⟩,
⟨570,0xd9069b049411907f03e0022008,38,0x6840e7518d4056026f8ab50a3e2fb02168d711a94353405c8419153c108828d823a19f0005c6cd96482c9e51e88e816592cb84cb839183f607ba31800cd89fb2cde529ca5794a2⟩,
⟨1058,0x1f20f206082e016e0a90520274132087,11,0x56b47839589247236cc7a610c220ea37bc6fd8ea1⟩,
⟨1252,0x3753b200fc04641f20e8070030410007f02c8140040019,11,0x2fd83248d6c17f04cc42968bec18c0529ca9294a3⟩,
⟨1252,0x6ea7641a6c12506a42320f904001fc0a0011,37,0x113a1d2a45b05a785e616b61820611064709c8589c1e395982b5a56a8b2e03dd18c027eca9294a309be108895b14340336485839183f6265c16b81e791d028f4366cb24164f⟩,
⟨1326,0x6c802320e006402000fe0500100064010005,6,0x28f842d153c5964b2e0c60⟩,
⟨1252,0x3753b20d3609282320fe0400140022008,37,0xdc7076c37c829704e41ae2005c1ee8c6013f62294a50953f29485398a528d1d2cde529c69784df084408e895b14340336485839183f6265c16b81e791d028f4366cb24164f⟩,
⟨2741,0x1b7ad9069b049423008c83e410007f02c8140022008,37,0x412135410185fb8ce10c924ce45fc12100a5a2fb067c03dd18c05574a5095252946137c21112b6242c1c8c1fb132e0b5c0f3c8e8147a1b365920b2788be13f62294a1a019b⟩,
⟨950,0x3641a6c12504641fc08003f8140022008,55,0x3840703916c22742d3c2f30b5b0c1030883238ab52b3056bcad50f07076c37c829700172cb80f7463009fb114a3a84a50953f29485398a52952529463474b3794a71a5e137c211023a256c50d00cd92160e460fd899705ae079e4740a3d0d9b2c90593cb3604e4⟩,
⟨1326,0x12506781c00de067828013e087,5,0xe101c0e45b095b1434⟩,
⟨2741,0xdd46c834d824a118072033c0f9074038019e0c905002200be05d,17,0xb0c1bb62c5c9c48b93177e18102f3052e2c9e366cb2e0d2f28f431806110bf5⟩,
⟨3243,0x6f5b751b2011807e01fc0f9074032418207e03081740b4056,8,0x1acc4cc45d9138917262efc697947a⟩,
⟨2741,0x6f5b751b20d3609284601f80e406781fc0f9074038019209d04401f80be05d,12,0x22742ad42f30b4f0c082d5c655964f2cb84cb86300bf5⟩,
⟨3243,0x12506781c00de067827c13a087,6,0x7080e0722d844e895b1434⟩,
⟨3243,0x3641a6c12506782320e006402740be05a02c014009c008,20,0x2c006045c986040bcc32ac5a7964f1b36006000b8c6029da5284a7b14a418442a78b2c965c⟩,
⟨2741,0x6ea3641a6c12506a42320fe04401f80be05d02c0140022008,51,0x45b02f30f03077a0f186559339240e338456482e3153c2ad467c0d2f2cb259704fd9146114a529ca5a94a12cd856bcacc03c72b54137c211023a256c50d090b072307ec4cb82d703cf23a051e86cd96482c9e31800cd95d72b5c589cad68bf5⟩,
⟨2741,0x6c834d824a0d484641fc08002c0140022008,42,0x703916c0bcc0ef41e30cab1be437a055a8bf51844191c32303dd18c027ec45294b529425494a5184df084408e895b14340336485839183f6265c16b81e791d028f4366cb24164f09c80ed8acc15aa⟩,
⟨871,0x3641a6c12506a42320fe0400140022008,60,0x3102d643e483670102192430e840617ec264c6708d6626724cc4908052d17d82ad4b1383c72b5e56b4ad50cf80030005c1ee8c60115622944fd94a7291c5284a4b94a429cc5294a9294a309be108811d12b62868066c90b072307ec4cb82d703cf23a051e86cd96482c9e59b027203b6⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨871,0x1b20d3609282320fe0400140022008,37,0x793193e184c405880700e401c420901fe080c34201b3966c09c810ac00b96462c90593c8e8132e0e460fd81ee8c6011562294a1a019b13f654c4a51153f292e5290a7314a5⟩,
⟨186,0xd9069b049411907f0200022008,69,0x8b8012035c45c9966c0174338464193ca1a0a33088ec944025a44d246018f1d2712575c78c95af2b5c56a86e38df216183af837e0cd5153c10785bf842308322e201b3842b19f0005c69796592cb827ec63008a51d42529caae94a12a5a52906a804df084408e895b14340336485839183f6265c16b81e791d028f4366cb24164f⟩,
⟨186,0x6c834d824a08c83f8022008,48,0x20f4460482e115512322458968923d2b8a589cb1892072b5e56b4ad595aa19b6338468414802cd835986b88a22144628806bc00ba047433e0a3d11d013f6451899705ae079e5920b2792160e460fd863008a5256c50d00cd94a7⟩,
⟨570,0x36f5b20d36092835211007f8204022008,44,0xe42c300ff13af17104a2c9e60b4f078c137c7301182240e336c670842b19f0005c6cd96462cb847408a305ae079e5920b2792160e460fd81ee92b6286835e0416932e144031800cd89fb2b8a56b4b0d15ac⟩,
⟨570,0xd9069b04941a908c8204022008,26,0x96a923825ac35b06a5166c0474589cad695aa28f41c8c1fb12b6286859bca539497294802e86bc0a21144427ec630019b⟩,
⟨871,0x34d81b60d403d81d00c105f02dc148028,10,0x955108f0e4a37b874c8f07242c3a843918d9b⟩,
⟨570,0x6c834d824a08c8204022008,33,0xcda24600d9cadd923d29004b586b60d4a2cd8342011d0a22144228806bc0cf823a027ec39183f618c03474b3794a728f434bc96080ba256c50d00cd932e⟩,
⟨871,0xd9069b049411907c83a4022008,39,0x1f00fb051f0832336854f04df2460488c2110cf8002e366c8e816592cb816b81e796482c9e4cb890b072307ec0f7463009fb256c50d00cd94f6292e529068e966f294e51e86978cd2⟩,
⟨950,0x34d811904001c40d006102080dc022008,7,0x10484038423080c0f74a9f94a4⟩,
⟨871,0xd9069b04941a808c83a4022008,27,0x2e454f0d4a19b234201db036719a433e000b91d02cb259704fd932e0e460fd863008a52868066c68e966f294e51e8697823a⟩,
⟨871,0x6c834d824a0d40464022008,53,0xa7a033e0d7413602730f0601ec038864703fc020428f84190c2e137c54f084b1bde37c874c8f0706ce10ac00c00172c8c5920b2791d02cb2597090b03dd18c027ec4528ea1256c50d00cd872307ec366ca7694a129ec525ca5214e6294a5494a51823a⟩,
⟨950,0xd9069b049411902480c0022008,48,0x1f3a45287ec10aa0bcc0ce41bd8b0c014000d00ff00810c60185c21580171bf6366cb23165c28f445182d703cf2c90593c1ee89fb114a528ca4b94a429cc529496080ba256c50d0997023a2b3056a8ac995ab06ce1064630019b⟩,
⟨738,0xd9069b04941190740320022008,47,0xb8899d92d62ce221241e30cab105e191c28f84df1cc0212c1db0419153c366c8e816592cb8451899705ae079e5920b2792160e460fd81ee8c6013f6229495b143403365494a5196682cde529c05d023a2b5e5660ad50367⟩,
⟨950,0xd3608c038011907f83801820bc05b82a41400700308104062019,20,0x142414d06b60d4a2cd8338499d933e25ac34f08c108492c9e33e090b166f294e5534a52884b⟩,
⟨1042,0x1b20d3609282320500188064022008,55,0x7b01968364088a15245d98bb21726181032386460a5a11e024c85e622740ed8431882107fc207420316452c8c451899705ae079e5920b27872307ec0f7463012b611562294a1a019b13f65284a51149729485494a518d73017408e8ad795c52b5a0d9c0660017⟩,
⟨570,0xd9069b04941190280064022008,40,0x169e45cc1ae8e070f061798038837b006400d00ff00810c2e104821580171b365918b24164f2cb80f7463009fb114a528ca4b94a429cc529496080ba256c50d00cd932e04745660ad50367⟩,
⟨186,0x6c834d824a08c83a0022008,38,0x9e591df25a851009a48f1d16183af820f0b7f171008e826f8db31be40b88215965c28f416b81e796482c9e4cb86300ea1256c50d00cd872307ec366c05d15af2b14575cad70367⟩,
⟨186,0x3641a6c1250464022008,21,0xdb31bde137c1e380ba2b1456b8ad503671b3616b81e796482c9e4cb839183f618c04ad8a1a019b⟩,
⟨570,0x1b20d360928022009,26,0xad69589152636cc7a610c220ea137c13e027b0554019c00b8dfb1b3651e82d703cf2c90593c997072307ec4ad8a1a019b⟩,
⟨738,0x1a6c079030416e0a404e8264082028,27,0x5100a2a944c1b8e423c82f95ad2b6c4aa8ac515892b0c28f83928db31e98396073010c220ea37bc6fd9146242c3a843918d9b⟩,
⟨871,0x364019905b82a410e048,9,0xa932b5a562cac4947a1be42a78b2c965c⟩,
⟨1042,0x3641a6c0d4030417c0b704f8274090028,30,0xa1614301d28440c847910e25545884add959d0e4a4870911921f15261c2c6e3947a23a0451890b0ea1227442a86f90a9e2cb259706cd8723⟩,
⟨963,0x1b20d360928162011,37,0x107b20064f9888703c30e4a4518601826a227456a8ad6041222d8019426f806718c0053817109fb23a051e845280ba0474005c21592b62868066c1fb132e0b5c0f3cb24164f⟩,
⟨1058,0xef06782020f7070036817c0a004f826812c087,6,0x70813be286250007e90e94⟩,
⟨1252,0x11403941aa0bc05c02c814809d,3,0x41789fa907b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨1555,0x35e9a6c0d484041ee0f207403801b40d806a03441920be05e02e016e0b2058029013e09d04802200ac054,26,0x7cf8fb827b648fc82e0ee21c1e37989b80e951c0e2e649f495ab2b5a575caf695ae221c1088afd95982b5442a889d0d9b⟩,
⟨1555,0x1af4d3606a42020f707903a01c00da06c03441920be05e02e016e0b0052027c13a09004401580a8037,14,0x78f0ec226b4510082f04e420f6184c48b0d9b2b5a56bcaeb95ae⟩,
⟨2741,0x6ea758c26711687f03f419c0c604041e80da06c03541920c105d028013a094030814008203e0180044010005,16,0x1f8c3eb89860f9925f041a88a7933e0c4007cc03a842b228c0f7445588a5⟩,
⟨186,0xd9069b0494011,86,0x310133a01023b881bd91701fb4427475f8b99156a353491512aa25603bac4248e960c2646041e18b881e305714b1395ed2bae58c4ac99570078e58a8adb15af2b5a56b8ad595aa082437c825a0a9e215445b089d053417d8300c01b006504780538020015604d4137c17100ba04743a8445592b6114a0f74a1a0c600336485839183f6228c4cb84fd842b1b36019c00b966228f44740b2c965c0b5c0f3cb24164f⟩,
⟨411,0x34d824b070024010006102c01540a0030010007c032008,12,0x942190810595262946525ca4b003f2c9e15600678017⟩,
⟨570,0xd9069b04cc1fa0ce04041fc0e005e02b414009804a0154060011,26,0x7cc8fc125ec2c30212841e033614b4630165c0b5c507c9828c050b3002e81e78686085609ec26f96482c9e019c00b8d78⟩,
⟨570,0x3641a6c0fd06a41ec0d706082dc1660a905002500aa011,61,0x2b317d8528c00d109d292c525476193c503d64f000b1007227582c3097b905a230a08e81ac88a50f8648fc48a9270263c279842489e52cb85904a0f8598148a451895b8e5d019e1a18215827b09be39803928779260a02e82d703cf23a0366cb24164f00ce005cad615af2b2656acae295ad⟩,
⟨411,0x1b20d36087435210107b03d01c00d705e02e01600a905302581180550180080032011,48,0x24ba50cc7cf93ca279648fc8ec94401c244d2478e92d71fb448786f90b0c1d862a7820f0b7f08322e200cd8d780856366ca3d11d02cb25970a0f93050b300f3c13d8067002e56acad795d72b5c58f8ad6852d18c0301405d164f⟩,
⟨963,0xd9069b046021d07f03d81da0d406682b414c06101f00d806002f0140080022008,41,0x11d919a4341434a034602ca04800ca8c8329845254a4a003f1d8a3308212944025ee496c92e842b19f0366c00c00171a5e4c14b1513de28f42ea45f9141f180a22941ac85980174593c1e78d00⟩,
⟨963,0x3641a6c10e86a41ec0e006a030416e0b30548230060011,57,0x1496004807ac0b10b1700e42c301e183591f3e1f0c91f8915258249c04df09f303365970b208598148a451895b8e5d27bc51e80678ba917e4507c7508686085609ec03380172b5656bcae295ad256014b463004df1cc01c943bc93050b5c0f3c8e80d9b2c90301405d164f⟩,
⟨967,0x3800c205802a813404001f00d8044010005,11,0xd900f60645292a54900118162162e107803900cf⟩,
⟨1014,0x1b20d3602600b0044018805002200f,19,0x82c010836006b20c6067c05581304166005d03cf0d0c10ac13d84df2c90593c0338017⟩,
⟨1042,0x6c834d821d0d483d81c00d7066830416e0b305482300a2011,55,0x245445289f3084a50cc97b925d27944f2c7cf91d9288048fc9a48e121e3a4b5c7ed121e1be43b0c54f0b7f08322e20215947a23a05964b2e141f148a45182d703cf2c904adcb150e5d1d42366c3928779260a02e8b2795ab2b5e575cad715c52c7c56b49580c60⟩,
⟨1555,0x69b04fe22110e83bc1c80dc06b835019a0a9053025811804c,10,0x9a30fda15f62d905b493dd2b9257805a813c0⟩,
⟨2741,0x1b7bd9069b043a1a907d03d81c80d406082fc16e0b3054828402200e,58,0xb378bef0106040c1718a9e243c33488ec8613161a229491e89152326596472e8ea12b564ac0888841216180f1c2968c6004f6137c03386861cc01c943bc930523a010ac5d48bf2180a16602ac00172cb83ee888505ae079e59208cb0ec5288056bc6cd93de28f4507c05d164f⟩,
⟨1069,0x1b20d3608743520fe07e03d81e00e406a030416e0b3054828402200e,65,0x42d1ae24b5c91c14a7286635e00a709f311282ad497b913c148a451895b95b62c54397475095af2b8a58f8ad692b008242c301e3852d18c009ec26f80670d0c39803928779260a47406cd842b17522fc860285980ab0005cb2e13de28f4507cb360ce108060f0c7dd110a0b5c0f3cb241196130402e8b278cf8⟩,
⟨1042,0x3641a6c10e86a42200f606a030416e0b3054828402200e,80,0x12b630205d915572aa035b06bc14a22942529c89789f3029c2468960887d1ae610b4b36144019c2496c92e925c1a003e7c3cc807103d833e089e16502c8229148a312b72b6c58a872e95ab2b5e5714ad68403078626082090b0c078e14b4630027b09be019c3430e600e4a1de498291d01b3610ac5d48bf2180a16602ac00172cb83ee888505ae079e59208cb13de28f4507c05d164f⟩,
⟨1069,0x1b20d3608741ae0a9053026012c05802a80c402200f,9,0xa9e02c03f681fb037b2cb259700678017⟩,
⟨570,0xd9069b043a1a907b03501820b705982a4128011,64,0x24b833847cf8d4a247e48f493811931128143c27a80b7294659bca4b149a082410b458603c708060f0c2968c601f74465811d12b019f059702ac110a130416608a315b62c542ea45f90c051cba4f78a3d141f1d421a18215827b09be39803928779260a02e82d703cf23a0366cb24164f00ce005cad595af⟩,
⟨963,0x1bd6d9069b044217c0bd03f81f40c105802b414205f02a8080032011,36,0x18102ec86330d6619c2497492e166c1618256c6b883c71a0018202968f9f18c03ee88cb0cf82cb847402ac110a130430142cc00ba228c16b81e796482c9e09ec0338017⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨570,0x6c834d821d0d483d81a80c105b82a4128011,75,0x14b46300455229830685860f9900e401ec19c81eb10920f0c19f94972aae5540a5a835929485288a5094a70f8648fc97c014e1a744b0493809be09363948449905e211e08e8ac995af2b5a56acb2e16410b3044f08a312b72b6c58a872e93de28f4033c5d48bf2283e30147508686085609ec26f8e600e4a1de498280ba0b5c0f3c8e80d9b2c90593c0338017⟩,
⟨963,0x6c834d80f807b030416e0a003401840b00490220080032011,20,0x21e20d4a7a8d4904e2040c1718419085633e060280ba228c16b81e796482c9e09ec0338017⟩,
⟨963,0x1b20d3608742300f606a030416e0a9050025002200e,68,0x29ea5258137809e16a02c3497b925d1f42565482d0fc1247e20d458612c124e0352403f0894114a03b4159808b0b304518adb162a1cba4f780678ea104f6019c63003c302c02ea45f900170a603014a0f8a9e1be41c2cb2c965c247051e86690e9904744adc343042b09be39803928779260a02e82d703cf23a0366cb24164f⟩,
⟨1042,0x3641a6c0d404641f00c105481a00b005602a8124032011,27,0x4045f7819f1a10040020c041a2a9a53d8a76966f009c5294a5214a1294e33e000c0d2f23a0507c60280ba2c9e09ec0338017⟩,
⟨570,0x3641a6c10e83d81a80c105b82a4128011,57,0x4031a10043c6a514f52cde09c4041841918c046581e1836001da082c20901600a602a7891c0cd21be43a64385823a04f61a1826f8e600e4a1de42158cf81b36019c8e816592cb816b8b240558260a26082cc03cf256e2f3c9ef147a019e2ea45f9141f180a02e8b278017⟩,
⟨963,0xd9069b01820a102a80c0052011,34,0x225859e07d02ec803894cb08aa0068a5214a217680594114852d0a0614101110c6009c446584ef06880856260860285982c9e0f3c52280ba019e046802a0017⟩,
⟨2741,0x6c834d821d06082500b005501800a4032011,55,0x31249c30c2518c02ec8b0085a0153c564c22587640ea03e6458603e804c2018460d007200e20ce4a658455003459bc5da0165294a5290a5114a7048c043428203c10a8833e0033947a2cb25970a0f8982148a02e88a305ae079e5920b2780cf0234015000b83c3⟩,
⟨3243,0x1b20070836818209904b004401a005,3,0x43d003a165c⟩,
⟨3666,0x3641a6c10e83d81ae0b805002640b005502280c0022008,35,0x1914a9303e4292e31800f7137817103c70aec0c221b603a4c8738ebf1be02a785860a6002c0058803d8a68002e366cb2c965c0ab04428a0f93050b3002e8b2783cf⟩,
⟨5744,0xd9069b036c0f606b830416e0a004c811006002900a004401e00c,26,0x5582f60e842a7844a0e0524e03a8c3e1835906f634bcb2c965c2c82166005d164f079e39746cd94c90034015008d0017⟩,
⟨5746,0xd9069b03c00d806b830414006002c0124088030014805002200c,33,0xc2522804f140568b0c169e0bd820b8418082633e0b2e0d2f28f416b8b24001929e85324b37801f03dc525400d011a0ab0166005d164f079e015000b8c60⟩,
⟨5744,0x1b20d3608741ec0d406082dc13205801800a402200c,60,0x184a3110056842126a04d6c6690b4f1e383c887488ebf1be02a78b3916052bb057347a910f418c00f900f59670171007b8b3794952992007c00d0cf81bf6366cb2c965c0b5c59202ac110a260a16601e795b62b18033c08d0e520786015000b8ba917e430149ef147a283e02e8b2792b7⟩,
⟨5746,0x7203320f207403601a80cd0648318110087,3,0x4d2478f0de3⟩,
⟨5747,0x49621d0cc83f01e40e9070037c1b40d806a032418a0c105e02e816e0ae052028013c09904a024010e04c,30,0x48a88a513da2c34a1992f716a04f185b18fe920b838149f68f1026b64d2c52295752c543afc9ef0e7c2b0e58fc9c993991b6037c088512b7⟩,
⟨1237,0x6c834d821d07b03501920c105b82500b0011,61,0x15282932191404f8b881e3859ccb39114d18343e64aec0c221e9a36c026a8e9321ce3afc6f8042b1bf647408850598227845182d703cf256e0f0c19c8b0c00e459703ec078300e20f906300cab2ce0137c55a8405260a2608391823a17522fc860296481cba4f78a3d0d9b283e005c05d164f⟩,
⟨1237,0x3641a6c10e83d81a80c105b82500b0011,40,0x190a04d813994f5021e106454f04d507c8318065596701ca4137c55a842b19f0592069796592cb84adc72e93de28f4366c02a00170786101498289820e4608e85d48bf2283e301405d164f⟩,
⟨3666,0x6c834d82300cd030414009904b01640aa0490180090022008,33,0xc51188a2c30612841708342e200f7166f292a007c00d0cab18c02ab855c8cf82cb851e82ac110a283e4c1460285980174593c1e780cf002e2fb052f9605⟩,
⟨5744,0x6c804961c8070836818c0c104c8258110059024011006002900f8050022005,20,0x19a43c880568b88099c07b8a8a1495299200686558c7f0ab0046802a0bec0a882a78b2c965c⟩,
⟨5746,0x6c834d821d070037c1b00d4064830416e0a004c82500a2011,38,0x7cc914d1f8259cc91f8e121c0a2c3078e0f221e2010785bf8b88085659708e81305227845187a68e482bb03d4895b85ae079e59206fd8df01d7e366c9ef147a283e02e8b278c60⟩,
⟨3666,0x3641a6c10e83d81a80c105b8264128011,72,0x137c27b419f83591af006403c1864907d001c4a9314ca0034526ca5a9497292c5254a4a003f2ce40f90630167018443a4c75f8df0153c3948aec0f521ea2151021580181bf65964b2e0598148a45182d703cf2c904adcac60bcf1cba4f78a3d0d9b019e046802a00170786101498289820e4608e85f60a5f175613545d48bf2283e301405d164f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨5744,0x3641a6c06701780ac05002401100600290100064028011,26,0xcc02af07d003d003894ca003453b4a8394c2292c5254a4a003f0856006003389820174593c08d0054002e14105a7965c⟩,
⟨5746,0x3641a6c13f08741fc0d806803041400940300130060029010006402200d,26,0x99b8c4425ee565c5868f9906380ce4a3d110a283e4c142cc00ba228c5630b15050422982c30b2e05ae079e5920b278c60⟩,
⟨570,0x1b20d3608741ec0d406082dc128011,51,0x525800d82dc2ce410745c4167006b62d3c9e013ff278a308884c0ebf18c0148c298052d0d0c137c7290a5f17d813541e1805402341014391823a019e39745e78ba927bc10ac00b8d9b2c905970a3d1305130416601e78bf2283e301405d164f⟩,
⟨1029,0x1b20d3602600bc05702880c0052011,30,0x19f86c9063401c403582af193c532ca5a94c2048c5290a5080400a08046867c0d2f0d0c10ac13d8067002e126826f96480b3002e8b2783cf⟩,
⟨1237,0x6c834d821d06082dc13005902b8144060011,19,0x3a6c90f0ea10e4a1c8c2028b881b3651e89828bec178614c0602941f0174137cb24164f⟩,
⟨1237,0x6c834d821d070830416e09802c815c060011,44,0x25ee4dfc8c2917e1d361c4090f0df21d421c943918504114a082804594a3292c00fc26a853017d8366ca3d141f260a30148a305ae256e58a8343042b019809ec03380170934137cb240598079e4658b2780ba⟩,
⟨3666,0x43a0f206d03601a00c905802a414c087,2,0x74d921e⟩,
⟨5744,0xd3606a41c20cd06082e816e0b00500274128040,10,0x938123f13cc4168ae295932b5a56ac8a312b7⟩,
⟨5746,0x24b0e003e01e00e106d03041780b805802800e006a03401680b003800f8064028008,5,0x2101af046144f38a45⟩,
⟨5747,0x6eab641a6c10e84401c20d806082dc13009402c00c0050011,53,0x210266e35e062215c72ce4143c5f79238246633486840e992ce02c3020d00a6153c394867c147a23a05964b2e110a283e30142cc0a45228c16b81e792b72b18033063f9196171000fc13d84df2c90019c00b868608561c9498280ba2c9e3a843918d9b⟩,
⟨5747,0x1b20d3608741c20dc06082dc13009402b80c0050011,63,0x12445378bca06c807ec0f583391f32564cae196720a1e2fbc9198cd21a103a64b380b0c0834029854f1386281059cc392872319f0366ca3d11d02cb259702ac141f260a301452291460b5c4adc8cb14a12cde529c01f94972948082c26a80cc093416601e7827b09be5920033801701741a18b27842b⟩,
⟨1237,0x6c834d821d07083541820b704c0250060011,41,0xa8100e41d403b2006b0c00091803080f4080a141008d1673007e5444a4b94cb2948082c26a914e18fe33e069785ae0d0c10ac066027b00ce005c24d04df2c902e4c5dc0c050b3002e8b2783cf⟩,
⟨1237,0x3641a6c10e83541820b704c0250060011,48,0x2bb03c747ab921e1be44d20392872316183af8202841e16fe2e2054f003f021e525ca5194a40426181063004d519f037ec6cd947a23a05964b2e13050b300f3c95b8b931770301405d06860856033013d84df2c90593c0338017⟩,
⟨5747,0x1b20d3608741aa0b70308144062011,21,0x15d72b5c3c749a40eaa243c37c85860ebe153c10785bf8419171010ac6cd947a2cb259704258411⟩,
⟨5747,0x3641a6c10e83801aa0c105b8260062011,55,0x1c406f909f3153c49c00af87c307ec0d640f600720b4a30406bc06470c8a59cca9294972a34528ca5214a2042618102968c6028f459042cc0a45228c16b81e792b717262ee060280ba0d0c10ac066027b09be5920b278067002e212c1f896592cb83a842088d9b⟩,
⟨5748,0x1b20d3608741ec0c105b8260128011,30,0x41a85301a1248787ab8849232c59cc20184111096135426f8dfb1b36474068f0d2f28f4507c4c10c05017445182d703cf2c90593c95b823a⟩,
⟨5749,0xd3603d81820b70500264062011,4,0x108e1044b278d9b⟩,
⟨5750,0x22406082e816e0a90520274132087,3,0x3d887300dfb⟩,
⟨3663,0xd36092c43a0f607903841b00d506082dc1620a804e8264128090,48,0x22bc3b1062811d928763f209aa11f720d2393c99b133825604210847926f1d46447491f8faf1f8825488851305130444f0adb15fb27dc396063f8f991ea0507cb27914e228c5814b058f521bf655c0ac38e4813bc291495b8d9b⟩,
⟨1879,0x1b200cc83c01c20da06c030417004d02480c005201f00d8044018005,12,0x15611a0a65001a292c52540f7075702be105c08d0054⟩,
⟨5751,0xd9069b04cc24b0f003e81c20dc06c03301920b805b828013a018,8,0x16c6135862813c016a04dfc9d60c7f⟩,
⟨1879,0x1b20d3608741ec0e106082dc128011,72,0x1e382e2076101ee287652609ad13f52998417c1f40915114a59dc6f80a9e0eae2c307e087b2247e4bdc9381335230a45f84f309e71c9e015039196762c0a5760ac4158a1ea439207a88f99229c32ac87a0f500856005c6fd947a23a05964b2e0558283e4c144c10598228c16b81e796482c9e4adcb15023a0a8839606cd967513bc291405d1674⟩,
⟨3663,0x69b046021d08883c81d20c903800c0052011,12,0x1a94338405693992726334867c00172cde5268a651496⟩,
⟨3840,0x3755b2011804a01ec0f007403801b40d506883301920b804c824011006a02d00c0052008,17,0xbef04c24b5c64e935a26983c0066f101219c231a863015d82bdc3474a3d0d2f⟩,
⟨3840,0x3641a6c10e87001ec0e006a83301920c105c0264060011,58,0x25b0647077026f86bc0b4f13cc279c9bd89521e00377c7279526299452d4b379497292c5250a4d01ee083c01c8586042b19f05970a3d0558130445182d7164807c831a83020c60172616601e78db01be0442898280540e462e785dc0c0513bc2914873941f0174593c6cd8017⟩,
⟨3840,0x1b20d3608741ec0c906082dc128011,34,0x84792701d4a48fca1d8fc127ea4ac07cd0e5022943c007a690e71cf837eca3d05ae079e5920a0f93052c9e4adcadb023a1cb0366cb3a89de148a02e8b3a0757⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨570,0xd9069b043a0f606082dc128011,49,0xe600e4a1c8c3ad0e4b1af0334832382772a4c59bca7a9497292a5268087811008322ae413e0a9e1e0018101f20c600eae59d44ef167417262ee011d042b19f0366c033801723a05964b2e05ae2c904c1460285982c9e0f3c52280ba⟩,
⟨1879,0x3641a6c0db03d81c00b805b82c813009602480c0028011,21,0xea111261c8c04582222946043c6300cf81b36166005d03cf0d0c10ac13d84df2c90593c0338017⟩,
⟨3840,0x1baa12588143520f807903841b40cd06082f01740b805802b41480a004601c80e006a02d016009203800f8064028008,12,0x159c3094b39125c13ca57147cf95ac2b5a56ac5228c7f⟩,
⟨1043,0x3641a6c10e83d81900c105b80c0050011,78,0x66904121d323c00a040c3c1d862e205860b4f03fe029804f03d608260d64a4b94f62cde1f0c91f94a42942529c938050b029c423c4498ea10e4a1c8c67c0d2f23a0590498285982278451883c10791f704428343042b04f6019c5e7853009be05805d48bf2180a005c63f8757153c5964b2e0e5d27bc41eca3d141f1b3641d42d703cf2c90593c83e846e047456d895b80ba⟩,
⟨1043,0x1b20d3608741ec0c806082dc060011,26,0x30875029960918a5202330a080468209859801741a18215827b09be41d411d05ae079e5920b278067002e2a78b2c965c⟩,
⟨1043,0xd9069b043a0f6064030416e011,30,0x7ab8d09109220d420184111096104c2980dfb1b36474068f0d2f28f4507c4c10c05228c4adc83c110a0174137c83a823a0b5c0f3cb24164f⟩,
⟨1879,0xd9069b043a0f606082dc062011,20,0x1eae48784248411109637ec6cd947a23a0451895b90780474442805d05ae079e5920b278413⟩,
⟨411,0xd9069b043a0f606082dc152011,54,0x61e138618fe4de89e2819b1fd2278c9380f060e20423c3928fda1be43a843bc91d0260a44f05229146256e56d8aba958c20fa420c83c10791f70442826f868620ea10ac5d48bf2180a397475f84131b364f7883d823a0b5c0f3cb24147a283e02e8b278757⟩,
⟨3840,0xd9069b043a0f605c02dc15c09502780c0052011,41,0x7d1068c3220a6694c8195a02a0a1d86df137c2220449888c07781ec83e1923f19f0005c6979641260a2608adb107d1cba4f7883d947a283e366c28204df20ea16b8b24035b0b3002e8b2783cf⟩,
⟨5748,0xdb03d81820b705902bc12c087,4,0x211e49c075192b7⟩,
⟨411,0x6c834d821d07b030416e011,62,0x5a413c51a0a31805c403460a0600b4a640cad015050ec70886df137c2220449888c114a0ef05a783590f643c003e1923f2ce81410391819b0eae3afc2098e5d04f64f7834304df20f641d483e823a0856366c03380172cb851e82d716482c82507c9828982180a166005d164f079e4adcadb15e5⟩,
⟨570,0x3b01820be05e02e01600ad0520280118040,3,0x57147d089e6⟩,
⟨1043,0x55028013406002900f806c022005,8,0x292c006c0f7016200e4046802a00cf⟩,
⟨1879,0x1a6c10e83dc1e40e506d03541820ba05c02c815a0a404e826c132040,22,0x7e209da1f324fe89f78e4d09a8561caca105c20ba4fd4a248d9b2c90593c8a3161e27dc41ec2a209de⟩,
⟨130,0xd9069b043a0f406a830416e0b205700c0052011,50,0xb37875a2934020820c83e401403e646300a9e27de43c05f60df009a836ccac3959420b8417400b8d9b2cb259704c1114606b21f0cb2085980a882778969075709aa41ec91f92b7148a4c14a0f910a017416b81e796482c9e4740a3d019b⟩,
⟨130,0x6c834d821d06a830416e0b205700c0052011,74,0x4d487d31ae2353413094ca19065574a4b1494293407b820e860016a04eb04528d78123226f84f189e616183f107e083391f323d347a892f727e24fd09fc008225a83308969143b0eae27785c984d520f62ee067c0dfb1b365970697947a23a01560885141f180a166052291460b5c0f3cb2412b72b1858a869e019b00a8005c91f93052c9e1f0cb2080ba⟩,
⟨1879,0x36401e00ce03781b80d805e02b414009d04a015406002900f806c022005,9,0xc5018c010785c4041316183f047cc965c⟩,
⟨3840,0xd9007203380e806d031015a0a004e82640a2011,11,0x41686300b0c0832105c54f10dc17105964b2e1075⟩,
⟨1043,0xd9069b01fc0f807283781b00c105c02c815a09904b01d80ac05501800bc052011,58,0x4d407d5190655743048d6c1ae226f8a4a149a2108027ca198bbe18c0416858604131e0025487cf8fbd0eae4d74a27145128984170b1f96052bb0561c7a90e481e9a41d467c00171bf6366cb2e0d2f23a01560885141f1304166052280ba228c16b81e796482c9e1de41e18cad⟩,
⟨1879,0x8803001480800320140088038018005,5,0x149600360b7008d0054⟩,
⟨130,0x6c834d821d06082dc1640ae04b00c0052011,63,0x580caf10c5016004de09a4914c24b62c3003903390eae297c54f00e30466318012305030a081a1826f8413195a50ec1e180cf2592500096512c827fa2f3c5d493de01040d643e1923f085637ec6cd947a2cb259702d716482c824c142cc03cf17e4507c60280ba2c9e4adcaec8d3c0336046802a0017⟩,
⟨563,0xd9069b013c09804800e806e03001700a4018008,16,0xc2298ca658021048c5290066014e09be33e0b24164f00ce046800b8742⟩,
⟨1043,0xd796b1b4d821d07b83c81a00b804c82580ca045,14,0x77a8df026e62a785860ba9287605840b20165195a005c6cd9659⟩,
⟨1879,0x8100c8054028813008a03801800a4048008,5,0xa53149a0924a7494c8⟩,
⟨1012,0x1b20d3608742900bc05c02c813206402a014409804501c00c0052011,35,0x31801fa10f020d24180b3793f529925338a1d82481984320c3ab914a161833e0b2e0d2f28f4474008d0054002e41d42d703cf2c9029a05d48bf2283e301405d164f⟩,
⟨1238,0x3641a6c05c02dc15e0a00288134030011,16,0x9ac384854f0b4f18c0105c20e841e1b365964b2e05ae079e5920b278b88⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨1004,0xd9069b043a0c105b82c812c05102280c0052011,46,0x7fc89e61c0a39f054f13de02c02ee01fa03ec082651e8b2c965c17e4507c602914603361d085c404d613bc29142a2023300e21e0c44912701d46366cadb07d800a8005c89e05ae079e59204c100ba2c9e10ac04112b7⟩,
⟨104,0x6c834d821d06082dc16409601800a4028011,54,0x6ef8db021ce37c054f075019a4320c12486c4299201a000c801a07d82e200f7149600d233e0697947a2cb259702ac110a283e4c142cc011a0e84277811980710f06224893812b71d46366cadb07d80104015000b913c0b5c0f3cb2409822c9e10ac52280ba⟩,
⟨1004,0xd506803341920c605c026412c087,2,0x77a8df0⟩,
⟨1012,0x3641a6c06a834018c0c105b82bc13209603b01d00ca05101c00c0052011,39,0x250c6128d782a9830e087a14cb18c002ac20d04190ea02a781f6114a1618135867c0dfb1b3651e8b2c965c0b5c0f3cb24141f256e15104ef0a452cde02a400b87830fb0260805d164f⟩,
⟨1043,0x22206501e00e006002d0148090018008,6,0x1248c9f29940beca4b1495⟩,
⟨1012,0x6c834d821d06082dc16409603280c0052011,43,0xfd05c401ee08264dcca1d8cad28f415602cc0d3c033604683a1023300e21e0c4491270256e3a8c6cd95b60fb0020802a113c0b5c0f3cb240982085611a42360ba9019e01a000b8bf2283e301405d164f⟩,
⟨1879,0xd9069b01ee0e706a83341820b704c82580c805101c00c0052011,34,0x61c10f4266a31803ac041904922a78a6403ec19064b4c9b98cc219f037ec6cd8d2f2cb25970a0f92b70234015000b89de148a02e85c4114a0b5c0f3cb24164f⟩,
⟨104,0x6c834d821d06082dc16409602880c0052011,53,0xc60083243c054f10691ca041809aa13f528761d5c8a50b0c09ac51e88e816592cb845180cd87420a8827785229075046601c43c1889224e04adc7518d9b2b6c1f6004100542278260821585ae079e59205d480cf00d0005c5f9141f180a02e8b2783f4⟩,
⟨104,0x3641a6c10e830416e0b204b00c0052011,30,0x12414ca19065258a4a01ee00d00fd03a1007111241e0c9380ea30fb0020867c0d9b1a5e15604c105980174593c1e792b72b6c046802a0017⟩,
⟨130,0x11103901a80c803801800a4048008,5,0x2482994320ca4b1494⟩,
⟨563,0x1b20d36044018209602800c0022008,14,0x6300cab07c81a1801f81ee0856005c2ac141f0b3002e8b2783cf⟩,
⟨1012,0x1b20d3604a01e80e505b828013206701800a402200d,29,0x11b02b124d2473d90e7153c1d44669023e24b61b0858607990f0601c80388d9b23a05964b2e141f1304593cb2816410174046802a0017⟩,
⟨1879,0x6c833f812807a03941b40c406082f81780ba05b8280136099043819c08003001780a4048008,19,0x49588d909e61b60439c73e0df0153c1d44669023e0f321b083cd947a23a05964b2e12b7⟩,
⟨3128,0x1b20d3608742220ec06483101820b7059828013206702800c0052011,38,0x36d0807047c393c6690d78236427b46d810e71cf837c06cd91d02214507c9828a45017445182d703cf2c90593c95b811a00a8005c95812ab03365328a4b1540293050ec661147a⟩,
⟨1012,0x6c834d821d06082dc12c06402800c0052011,65,0x10691ea42fb08a5027716182ea43a8815f02c02a7861c0d0005f61e0c3ab8a6800340fd0a1d84e209be3308282094508d053d4a650c8301045258a4a9494046633e06fd8d9b1a5e51e8b2c965c22144c144c116502c822fc8a0f8c05148a02e88a305ae079e5920b2792b70234015000b907d25604aac034019b⟩,
⟨1879,0x364026612587e81b40c105f02e813a09904b0144092011,11,0x4bdc99b9338210843d05778c6016a0106420c0417⟩,
⟨3128,0xd9007803bc0da064831c14009e04e824010e051,9,0x114e189631809f30b7f1d7e3af8b2e0b88⟩,
⟨1879,0x1b20d36099843a0f706082f81700a804c82580a2011,35,0x4d6c78e11f828aa30e09cc93932c165814aec0ddf1b60439c6f80a9e0eae27782158d9b28f45964b2e110a283e4c1489e05ae079e5920b278a45017457ecb150b88⟩,
⟨1012,0x3641a6c10e830416e09603200c0052011,61,0x15e215fc56548a6134920b4496c586079900e401c419c82dc0a6050ec1008ab507864b206300082048c2ea49ef05030a08033026a868609be1d5c5c403f4085633e0b2e0d2f28f416b8b2405580b300f3cb28164117e4507c60280ba2c9e4adc3bc811a00a8005c83e92ab114a2458034019b⟩,
⟨2741,0x1b7ad9069b043a0e806d032418c0c105f02f01740b7053027813609904b024008003a,22,0x6350c6019c24de84a90fe91ff2377c4f301a11b60439c73e0df019f0366c00c001728f44adcaba89de⟩,
⟨104,0x1b20d3608741820b704b00c0052011,55,0x29e4136813602c21d4054f0ab51a940984a7a94ca2cde5258a4d02330eae13549f30bc225904dcca2a92d2287632b41fa08a5255624588f6107d00d010aca3d16592cb84428982898222782fc8a0f8c05148a02e88a305ae079e5920b2792b703361de402a0017⟩,
⟨1012,0xd9069b043a0c105b825c060011,12,0x9aa41ec9f30e5d1cb0366c2d703cf2c90507c05d164f⟩,
⟨1237,0xd9069b043a0d506082dc060011,15,0x135483d8e600e4a4c1405d072300d00fd02d703cf2c90593c8e80d9b⟩,
⟨1879,0xd9069b049620c06f03601820be05c02c013a09002480c0040008,23,0x581062815c6229827c88cb0b0c17103180318003f021e525867c00171bf6366cb2316482c9e59705229146⟩,
⟨1879,0xd9069b01ca0de06c030417c0b805801600920440180080032011,36,0x474496c8cb079918c02c3003883390832105c00d827005663214a7a94a30eae10ac67c165c1a5e4740b281641148a02e88a305ae079e5920b2780cc04f6019c00b8cad⟩,
⟨2741,0x6c8044820d07282f01600ad02c012408802000c804401c005,13,0x125b1f402c3019c807e00360acca51965c23a0033013d8067⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨3243,0xd9069b01ee0e607283781b00c806082dc1600a904a0154060011,44,0x20b446585860c600c60043ca4b0ab52b280d6483107c3247e4aac938075702c014c054f0cf8002e37ecb2316592cb85904a0f9305180a166005d1146256e3a8426f86861cc016b81e7964823a0366cb27842b⟩,
⟨3243,0xd9069b043a0c105b8250060011,59,0x14b41e38c60161827c89a392ab1e3c4170aec0de62b563d5c3880eab1ca448786f90cab1bf659702ac0598148a451895b8ea10d0c10ac13d84df1cc01c94982872300d00fd02d703cf23a0366cb240067002e2ea45f90c0527fa4dc0a00143b25904f7826a941f0174593c0cd947a⟩,
⟨3840,0xd3608741e40e606c032418c0c105e02e816e0a40500230080028,19,0x3e809ae123f1e3c49c0aec09e61eae474c388121e1be437ec95b87251d421c8c6cd943b⟩,
⟨4316,0xd9069b04480e505e02c015a08c02c0124088030010006402200e,15,0x2c30318125b292c3e8055a842b002e37ec6cd96462c90593cb2e11d0⟩,
⟨104,0x6c834d821d06082dc060011,69,0xb0000fc578c1598fa208244d6ca250cd223a656b086e03590f8648fc938075702c014c054f0f001f7041e483c0cab28764b24a00137025904ff45e78ba927bc1354066068609be398075087250e4601a01fa042b1b36019c00b947a23a05964b2e110a2c824c142cc0bf2283e301452280ba228c16b81e796482c9e4adcaec819b⟩,
⟨1012,0xd9069b03940f807603701900c406082c015a0a904601a00ac055010006402200e,24,0x56601f82090b002b58578c7d00fa200ce47408a305ae079e59200660017153c5964b2e0530180a507c05d164f⟩,
⟨1042,0x3641a6c10e830416e0b20560258088011,34,0xa70021112401c493807d80f3248fc2158cf8260a260889e16502c8202e895b95b61d42033013d84df1cc0212c20880680b5c0f3c8e80d9b2c90593c0338017⟩,
⟨1012,0x3641a6c0e503e01d80e607283701900c105c02c015a0a905302300ac055010006402200e,12,0x7e84d6c66911d31f4051e88e811460b5c0f3cb24164f⟩,
⟨1012,0x1b20d3608741cc0c806082dc12a011,54,0xf61496082e01c855a8b0c23a6496ca2503f4082410b40b012c91cba2f3c5d493de1f7041e483d907d22142fc88a312b72bb2066c7508686085609ec0338017153c5964b2e0530180a507c05d04df1cc0212c20880680b5c0f3c8e80d9b2c90593ca1d947a⟩,
⟨1042,0x1b2007683981ca0bc05c02c015a0a9053016009202000c804401c005,14,0xa4b0ab503d8057c20b80721618474c92d944a2cb851e813d8067⟩,
⟨1069,0xd9008901d80e505e02c015a09d02c012408802000c804401c005,12,0x82e07b058614961f820ce455a8fa02cb8474013d8067⟩,
⟨1237,0xd9069b0190098034013402200e,22,0x159804e00fc105c67c0d2f0d0c10ac066027b00ce005c54f16592cb814c0602941f0174137cb24164f⟩,
⟨570,0x3641a6c11288741cc0c806082dc15a011,50,0x58015e322223e8811d0fc116181354955935b19a441888e9910a148a57640cd83f408240d643c187b213041660a1d947a0a603014a0f80ba153c5964b2e06860856137c73011d01d42366c208884b00d04adc8a305ae079e5920b278017⟩,
⟨570,0x1b20d3608741cc0c806082dc15a011,38,0x586015f1f8210b47d0023a08240d643c187b2002e26082cc1146256e3a84343042b153c5964b2e0530180a507c05d04df1cc0212c20880680b5c0f3c8e80d9b2c90593ca1d947a⟩,
⟨1069,0x6c834d821d076039819a0c806082dc08a011,71,0x314c6111338171012589fd004e2c0829bc91c0cd22b8c2710a530f5d13e4465863f820b22944fd4b39849a179e2ea45c9816014d033e06fd8d2f0b302fc85229146256e587869e019b08062608343042b019809ec0338017153c5964b2e0530180a507c26f8e601096104403405ae079e47406cd9648287651e8938123f04744c1405d164f⟩,
⟨1879,0x3641a6c10e839819a0c806082dc088011,70,0x4360c44232c4ff46128c60178410645c4049a097609c010580ed011659bc64394f40042007c00e801a19f034bc885059817e42914ac6019b0806260875086860856033013d8067153c5964b2e0530180a507c26f8e601096104403405ae079e47406cd9648195a50eca3d07d824e048fc982964f023601c43cc823a2ca0590405d0017⟩,
⟨1012,0x1b20d3608741cc0cd064030416e011,33,0x1670232c3a64b39944a175210b40b00757002e4c145f9141f180a291405d12b71cc0212c20880680b5c0f3cb24164f23a0366c54f16592cb850eca3d03f4⟩,
⟨570,0xd9069b043a0e6064030416e011,32,0x7ec057c03f0b0c07e8046c3cc823a2ca05904343042b0198005c54f16592cb814c0602941f0174137c730084b082201a02d703cf23a0366cb24164f⟩,
⟨508,0x6c834d821d064030416e011,42,0x19c81fc1f3a45388cb020b2b2659cc24d15ab27cc2f0874c92c828aa08e8298059817e4507c60280ba228c4adc0cd86860856033013d84df1cc0212c20880680b5c0f3c8e80d9b2c90593c0338017⟩,
⟨570,0x6c834d821d073830416e011,39,0x22949bf891925ee39484f91185270c4658b3993e625904b50a0f9305148a02e88a3162a033639802d703cf2c90593c8e807101be40fc4b2c965c10963a8420880681b3651e895b81fc⟩,
⟨1012,0x1a6c10e87003520f707903a01cc0da06483041740b7058029014009d04d8220080028,16,0x1f7041707800de626e04ff49ef04e4255627986cd9146256e56acad6943b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨104,0x3641a6c10e830416e011,55,0x4d1c5860f1e1ca40f1c9b813fd17524f78296967318c046581fa023a2bb03d5c3880f06243c37c80fe027b0d0c137c7508e6008220fc44258068033610ac03380171bf6366ca3d11d02cb259702d716480ab044289828598079e2fc8a0f8c052c9e291405d12b7⟩,
⟨411,0x6c834d81a806482dc062011,9,0xdf20e1610441f8884b1b364740b2c965c⟩,
⟨508,0xd403241700b705802a4148087,3,0x37c87830ea1⟩,
⟨570,0xd9069b01820a104c00c0052011,21,0x405007e1810a4b0b93044431801e19196180a166005d03cf00a81a1821580cc09be5920b278017⟩,
⟨963,0x3641a6c08083f81cc0e005e02c015a09801800a402200e,35,0x519c97b8fa32c5a0ce42129440287c0b7001f8cad292c140c1110c6028f44740a0f9305180a0150343042b0198005c45283bc0f6426082cc00ba079e137cb24164f⟩,
⟨1012,0x364021c07f03e01cc0e106d03401780b805b82c015a0a6050027412c06001b004401a005,22,0x62813fd2858224c9f316212b7241ec83e943e2298416892d8b0c1f3c01c819c965c28f44740ac91600⟩,
⟨732,0x1a6c03900c005202000c804401c00c,7,0x525803482dc19f0033000b8504⟩,
⟨1012,0x1b20d3603981920c105b82c0112011,48,0x26f02c301fa007205b84cd863f83c307780d643d907c3247e4b0493809e713cc08e834304df1be037c46f7042b002e59706979641283e4c144c10598148a02e88a305ae079e5920b2795c203361c8c0fe15aa00d04adc8e80d9b⟩,
⟨963,0xd9069b01cc0c906082dc160011,57,0xf2227083afc9f3107b23f04de082d125b16183e780390339266c4cd416e03c306b21f0c91f92c124e0279c4f3023a0d0c137c6d983f40e4607f021580171b36597069791d02c82507c9828598148a02e88a305ae079e5920b2792b72b0c5648ae115d32c0c066cad50068⟩,
⟨1012,0x36419fc10e03981c20da06482c414009d030004401a005,24,0x278a4e9062815dd270850fc9f30b0315f241ec8a6137820b44958586079900e401c419c965c28f45648aef9600⟩,
⟨513,0xd9069b01300300148044018008,29,0x165172600841230405007e08041b20359292c0b700348cf81a5e15604c10c050b3002e81e7811a0d0c10ac06600170a08137cb24164f⟩,
⟨732,0x36419fc12588701cc0e106d03241620a004e804401a005,2,0x1fa0c7f⟩,
⟨732,0x1b20d3608701e00e606482c414009801800a4022008,35,0x347466f166f0846529ca23803f01c632b4a4b052d0a06088863002dc0402033034304df085633e000b8dfb1b3634bca3d05ae079e5920a0f8c052c9e5940b2080ba⟩,
⟨1012,0x6601920c105b8274132087,2,0x6f80db3⟩,
⟨675,0x6c834d80e6064830416e011,20,0x5b808e815189520e4a0f0c9828982148a02e80cd95aa07e8561803405ae079e5920b278d9b⟩,
⟨732,0x1b20d3603801920c105b82c4140011,71,0x27b499e92c11abe35c02d0044517de3284b360af204c201846708b5029962154b37842308401094a5294a429445284a53803f01c6525829685030444318067c0dfb283e30148a312b72b8403304a90a45023401c818e0686085614101de0071040209ec03380171304166039293050174066cad504df07e8561803405ae079e366cb24164f⟩,
⟨732,0xd9069b01920c105b82c4140011,54,0x9e28c3c270839749d215da2b6e222096413e6160641ec83e914c26f0416863f82dc24ac2c301de079900e401c419c82010e4a5970a0f930513041660b28164101744adcac915df033656a813d84df07e8561803405ae079e5920b278067002e3b081518d9b⟩,
⟨963,0x6c804cc24b0ce03f81f80e707083681920ba05c02dc15a0a004e821c098036,21,0xaef25ee4f00b1593c52b6e30f09c20888259039749f3107b20fa45309bc105a18fe3b08586165c⟩,
⟨675,0x6c834d80c906082dc140011,67,0x357cb360af219c22d402118420084a529c01f80e3292c14b41110c600786497092e8b0c07783e7818e007200e20ce491f82010a084b04938072313cc07f016e0cf81bf659708e8141f260a26086028598148a02e88a312b72b2457080cd95aa0d0c10ac15180cc04f6137c1fa158600d016b81e78d9b2c90593c0338017⟩,
⟨411,0x3641a6c064830416e011,19,0x37c838587250e4608e815183f40336366c8e805ae079e592098280ba2c9e5618ad50068⟩,
⟨570,0x3641a6c0d403041700a102c0124060011,30,0x66902771d3253d4a4a87250e46043c050023a085633e06cd91d0260a26086028598079e09f003380170d102778522841918c04658b2780ba⟩,
⟨570,0xd9069b03500c806082e0142011,43,0x33689180bef1a3a59bc0418360041603b40270cd21a103a642018411109608e820c85300198318027111960d1033e06cd8d2f28f447402ac141f130430142cc00ba2c9e0f3c13e0a9e2cb259700338017⟩,
⟨675,0x3641a6c06082dc062011,57,0x137624b810487cf0fc11618518ca2a84d5106a0d6429807c3247e1a1826f8d0919a449c07300e991d42279c4f304030822212c21580171b36474068f0d2f28f45904a0f9305130430142cc0a45017445182d703cf2c90593cae11606153c5964b2e023a033656a803412b7⟩,
⟨732,0x35e5a6c125880033810107f03f01f00f2078039019a0c1056828013a07203801b00d0058024807c032008,22,0x64e815d02c03378b378ba91a34309483d850f129c416863f8210286633e0a0f8c052c9e35e00660017⟩,
⟨131,0x6c834d82000ce04041fc0fc07803a41c80cd06082b41520a003801b00b0049010006402200e,24,0x10659bc20c8d1d18c0336899b02dc19f034bca3d05ae2c9016601e78bf2283e301405d164f04f8019c00b8cd2⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨131,0x6c834d80c105b82c0152011,61,0x154129322018119841a0106512892e125d1a003e787e08b0c0a60135434304df1bdc33487300f061d323a842158d9b23a0507c60295922c7809f054f16592cb8019c00b82a3258235e04f3923f260a0d643e1927013cc29148a305ae2c9008e80cd95aa256e570803416410b3002e8b2783cf⟩,
⟨563,0x1b20d3604041900c101800a4032011,32,0x184a1068130810f299659bc131824629465290a5384ee0a0814c01e0842b19f051e82cc03cf17e4507c60280ba2c9e09f054f16592cb8019c08d0017⟩,
⟨131,0x3641a6c06082dc160011,43,0x191ca930609292e5268050041907c8318087a0bec09a8137c1198723010635e096089e713cc005c6cd941f1304166052280ba228c16b81e796482c9e5618ae10a9e2cb2597011d019b2b5401a095b82a3⟩,
⟨563,0x3641a6c0cc02e014004901800a4030011,31,0x32143a8813604ee53d4a4a810f014010641f20c6021e82fb026a04df085633e06cd8d2f0b5c5920a0f8982180a166005d164f079e09f00338017⟩,
⟨104,0x1b20d36030416e011,33,0x610ea0532c12314a409dc14101e0823302341c9404182a3047409f054f019b2b54561803412b700ce005cb2c965c260a16601e78bf2283e301405d164f⟩,
⟨131,0xd9069b01900c00588280032011,74,0xb1a130d2b2c4fe07ce8ba908aa35b02d3966c132626606bc114c19c249588a1120a0c3c01ec19c862e18c02c3020d07990e465398a8d006c00580280318020601f2010ca5294a2294e045429800eb0a1c03302a2042b19f037ec6cd96461a5e16b8b2405582ca059045f9141f180a0ff81e8895413044c142cc00ba2c9e0f3c13e0a9e2cb259700338017⟩,
⟨411,0xd9069b046021d0d806702200f807803601800b1053028012c0940440180092011,49,0x143b26a83b1083493f803424cb49f30ff927920f588068c50188641688a60b4f16182e2004f0630040c10ac00c0dfb1b365918b2e147a0b5c5920885141f07fc0f444aa0982260a166005d164f079e09f003380172c0a58fcac60c60⟩,
⟨675,0xd9069b046021d0d8067029c14a08003c01800b105302801320960440180098011,35,0x2a000d0834f06b630887fc0b88169e30d86220c4320b4453056e8b0c1b36006000b965c28f444289828c050b3041d42d703cf2c905814ac610f418c0507c05d164f⟩,
⟨732,0xd9069b046021d0d806701f00f006002c414c0a004c82581100680300124070011,56,0x14e62b881850c4317563fa47fc8b93034229e4540026d017c057c20b8072054635e031414e629ea5404a7d150729305258a4a9494033643d0630042b1b360060885141f180a44f01ff03d112a826089828598017409f0033801720ea16b81e796482c9e5814aba958c⟩,
⟨961,0x6c834d80680308124082011,20,0x4ee53d4a4a810f01402ae420c842b19f030141ff098207a2166005d164f079e09f00338017⟩,
⟨1042,0x83409a0490120050022005,5,0x1b02be01c813e0067⟩,
⟨411,0x1b20d3602dc1620a90500264092011,72,0x287435c46b605fe060801c431707991af041681518b0c0824336c5f794e629f4541cb379498292c5254a4a149a1a9a066c4a386ab08d043d016e0c60078248e06690dc72b6656b4ac995892b0e56187238f4c1bde48287508cf8002e37ecb2e147a23a0507c60296502c820ff81e8895400d026089828598017441d42d703cf2c90593c72c0d9b⟩,
⟨131,0x6c834d80c805b82c4140011,49,0xc4421e82c305c40c600c6008186bc158c021e5258314158b2b0c098002202330e941c8c0cd90d409be020c2158cf81bf6366cb2316481a5e51e8885141f07fc0f444aa006813044c142cc00ba2c9e0f3c13e0a9e2cb259700338017⟩,
⟨411,0xd9069b01900b705002640c0011,51,0x31105860b880c6008186bc14960c500980022074a0e463a18ad6958c2b1256187a90e4821e8435083a842b1bf6366cb230d2f28f447402d716482214507c1ff03d112a801a04c113050b3002e8b2783cf04f82a78b2c965c00ce005c0418c60⟩,
⟨67,0x6c834d80c805b82800c0011,63,0x11545d485a71f3a564c4c98998228456ac277914c0f321e0c38594e62a3401ec19c8b0c01f2010ca5294a200d818c029800eb0a86033008a84df033631802158dfb1b36591869791d00b5c5920b28164117e4507c60283fe07a225500340982260a166005d164f079e09f054f16592cb8019c00b8083⟩,
⟨67,0x3641a6c06402dc140011,36,0x2b1456b87238e860e4641d41300115021e0280021808304f82a782158cf81b36019c00b8d2f23a05964b2e05ae2c9030141ff03d112a801a04c113050b3002e8b2783cf⟩,
⟨131,0xd9069b02220b705002640c2011,57,0x145619c23ae45f7851b210a3b086bc0de3287618a01308cad29cc5328b378e4f049a5260a4b149a19f051e860283fe07a2166072c0c6a1b60439c885141f21a85618ac4811a00a8005c3a5072306ce36b46f810750b5c0f3cb240adb0086366c4aa006813044c1405d164f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨131,0x6c834d80b705002640c2011,80,0x1f3e4030680069422840ce4641923f03d63308a6494c81c240deca1d8ba9015606849ad8a6807d84e4c6690f101e382c306ef8c3816fe10785c4020601061d2802a011a0e4656ccb0295ff2bb00d9cac495872b0c36c06d690e71be0435072c1075085633e06cd8018002e5970697947a23a0442889e05ae2c902fc8a0f8c0507fc0f444aa006813044c142cc00ba2c9e0f3c56d8043⟩,
⟨131,0x3641a6c05b82800c2011,46,0x4528af2068025645a80b791444288c20f04200c5008181ac94e6292e5540a5a8783294a5290a5080f903cc14b4287027b09be020c63f842b2c90019c00b8dfb1b3630141ff03d112a801a04c113050b3002e8b2783cf⟩,
⟨411,0x2000e106a83341920bc0500274118060,6,0xb00959318923e749c1114c⟩,
⟨411,0xd9069b022010005b8280032011,62,0x44983bc28aa3a94391943b243c41f883e8af91e444168af015d52b2e56ecb0096022c00581462493841d7e39749f3019b1b3651e8a0f83fe0086150c2158b88040c09ec03383d1067245083cc80712ca059048a60b0c00e401b02cc095400d04c144c100ba002e59702d703cf2c90593c6300083⟩,
⟨563,0x6c8049622106d03601ae0d006482e816e0ad050027412c08c0438180098036,22,0x92e8b0307864e909ff93c518784b20a1e107e15f24168af015da2b2651e88a60b0c2cb831804528ebf⟩,
⟨411,0x6c834d811005b8280130011,69,0xea103441c8c7f48060278a33486280f222c025750abb02331d7e2f0825d8bec008000d80ab008b29465328a7206281af0066c8a607d816181e643c1807200e20ce45c4006c040c366c00c165c227816b8b28164117e4507c60283fe07a216601e7804318c0020c13d8067002e150c215850e09be59204aa006813044c1405d164f⟩,
⟨411,0x3641a6c05b8280130011,58,0xb00823318924de058600720672006852f8d7817842e4c25d8bec0f3218a0020003602ac022c3d286ac29cc528c1079498292c52540cd850e04f6033026f842b1b36019c00b965c0b5c5920b28164117e4507c60283fe07a225500340982260a166005d164f079e010c6300083⟩,
⟨563,0x1b20d3608c03c00d806683241400880300104052011,24,0x29965394055862819a435e06ef8c4926f0005c6cd947a0b5c5920a0f83fe13040f442cc00ba2c9e0f3c630074a⟩,
⟨675,0x3641a6c08802dc140011,39,0x1f0c1ac84d603d60818b2083fe07a216601e7854421a801500390b0c04661c8c1b38adb2c045620ac58e7d18c0439ca0f8df00336366c041804312a801a04c113050174593cb2e0017⟩,
⟨67,0x1b20d3602dc140011,49,0x5ed060c187864f84690492539803494ca049a5260a4b1495054601c858602330e94015008d07232c040d9cac5958821ce37c073e819b18c0020c56d804319f0005c6cd965c1a5e507c1ff03d112a801a04c113050b3002e8b2783cf⟩,
⟨131,0x1b20d36092c222098048010406002f010007c018008,18,0xd8a5f0d582e4c27782170a1c03300ab04df002e5920602964f29465258a731498⟩,
⟨411,0x1b20d36044416e09902680f8070011,42,0x8738a8d153c1c8c20900690d5811a430f0cf81a5e5964b2e141f20f044282d7164800e4005ca4b166f293435e086a0a2118c04338021862e07fc5398a4c03d10b300f3c4aa006813044c1405d164f⟩,
⟨411,0xd9069b02220b702680bc022008,46,0x5458a8d1be42a784528723082422ac3a506ab08d0066c5108c60219c43500418d780c5c17b42158d9b2cb259701ff03d112a801a04c113050b3041e0021910a017416b81e796482c9e01c800b94962cde5268a731498⟩,
⟨563,0x1b20d36044416e09902680e4022008,43,0x3ba454583670824251c2341078008644282d71648292c59bca4d08a507a059041e894e60b300f3c90b0e581bde366c391824d0f520bf8a4c00720f4a046c3c1819b002e0ff84aa0068260a260805d164f⟩,
⟨675,0x3755a6c133040016e0a904c82500f0048,5,0xa8d151648586f78d9b⟩,
⟨563,0xd9069b02220b704c8134022008,49,0x2701572057c1518a211af018a0119841e18c043386029078008644282d716482cde5268a7a88a507a059041e894e60b300f3c6428cf8292c34bc391824d0f520bf8a4c00720f4a046c3c1819b002e0ff84aa0068260a260805d164f⟩,
⟨411,0x6c834d811105b8134022008,25,0x4f3041c143806604df04661e943c1819b002e59202ac0598079e0ff84aa0068260a260805d164f29465258a731498⟩,
⟨563,0x1b20d3602dc022009,26,0x774836721ce435072c0723153c137c02a027c04f60aa86cd8067002e5964b2e141f20f0010c88500ba0b5c0f3cb24164f⟩,
⟨411,0x1b20d3602dc09a011,21,0x10ce18c0137c20f006c040c066c03900172c900f444aa006813044c142cc00ba2c9e0f3c0218233⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨675,0x3641a6c08802dc132011,78,0x34a0c831a0033087d094c9299050f091f900c01564d6c5340e120e9404689c98cd21e3806843918ddf2bac56cc78803672b165624ac3958617523ba41f610e71be03af854f0b7f17100280103042b19f0006000b8d2f28f44740b2c8bf2283e30141ff03d112a801a04c113050b3044407dd1078221402e82d703cf2c9008cc586019b2cb839606cd90d418c04338b278043⟩,
⟨732,0x3641a6c05b82640a2011,36,0x1c9e1c8c6ef83672b16561877490e71be02a7820c8b8828f45964b2e141f07fc25500341305130441e088500ba0b5c0f3cb240e581b3643506350c60219c593c02182a3⟩,
⟨772,0x6c834d824b088837019a0b704c82500c204101800a4040008,36,0x27f039406b60de31a9a3ba46d790e71be028886bc0cd204c232b454f062804920934130074a0234005c697947a2cb25970a0f964f1cb0366c86a149a29945258a731498⟩,
⟨963,0xd90036816e0a904c825010e048,9,0xee921ce0d9c54f16592cb8396086a0def⟩,
⟨675,0x1b20d3602dc132011,69,0x134627f02c00985930d277a33846b60bef1a9a4358b1895e02b925764ad795ab2b54371c5110d78159c334805083c115722b6c1e18def0e460c1016e166f292852681518c6a18c0433867c00171b3634bca3d11d0283e30141ff03d112a801a04c113050b3044407dd10782222010c2d703cf2c90593c88500ba04662c300cd965c⟩,
⟨732,0x1b20d3602dc092011,57,0xace184e09b83028a7a067e12685c984550b4e264c4cc04f30c50559ca7314f62a3452d418d007b08345294a5214a2294201b001600a0040c148c075811519f034bc2ac0bf2283e30141ff03d10b300f3c119819b0198005c28704df054659204aa006813044c1405d164f⟩,
⟨772,0x1b200d483841b40d006482e0152088,5,0xf18270c56bcad5147a⟩,
⟨963,0x1b20d36092c1b80d005b82b415208c044018009804802080e0060020,46,0x4920a8c2a9659bca7214e80c5035e069e0c5821384f1472e8ba927cc4d0c9a6934827482bf858195dd2c00577c9119220243c334892b0dc70e160c106300d9b28f447405f9141f180a593c5860a9e2cb259703bc9216⟩,
⟨976,0x6c803420b7054822010e048,5,0xa932b58568cad0147a⟩,
⟨1069,0x1b20d3602dc05a011,19,0x1b010780710f4a16601e783fe12a801a09828982017408cc06604df05465920b278017⟩,
⟨1237,0x6c834d824b06e03401800b705682601180880260120078030017808003e008,17,0x26a0786528c39194e401ec13bc00b8c050a1c137cb2405ed12a82608982964f⟩,
⟨963,0x1b20d36092c1b80d006002dc15a0a9050826012008c0260120060020,13,0xc7f200e0f0c1e80d9b0a86143826f964812a82608982964f⟩,
⟨546,0x3641a6c08802dc0c2011,50,0x51189590c502bccaa914e416a008882100c7f180a03304c984d50f06150c18e072307862e2010302330f3210b4b28164105b8066c8888fba221416b8021842b07fc0f44287006c09be0a8cb240598079e25500341305002e260805d164f⟩,
⟨976,0xd3605381e40da06c034019c0c906302b814c09e04b024011006e03301780ac04f0250120070030014809001c008,13,0xfe9034c55e86ef8cd204925334a79019e06a2366c00c0017⟩,
⟨976,0xd9069b041811005b82040fe011,80,0x28762be496415e021305804b000c58278a0f409c20ebf0d841b7c5e104bb068e101419f07d30c062a045160d9b28f444f05f9141f1618150c2870a9e2cb259703ec03590bda1e0c03c806c09be005c39183c3171008181198799085a5940b2082dc054644447dd110a0b5c592002183d10b300f3c1ff0954260a2608034042b18c008886bc1509296e544056e94fc180a02e8b27819b⟩,
⟨796,0x6c834d820c08802dc102011,63,0x1d9434c94a50218055829d8c270f2810984ac83d02aca5548a990cf81bf6366c6978bf2283e301403c807b1330264c26a87830a860c7039183c3171008181198799085a5940b2082dc033644447dd110a0b5c010c21583fe07a2143803604df054659202cc03cf12a801a09828017130402e8b278222⟩,
⟨796,0x3641a6c08802dc102011,73,0xc582c064f14aeb0fe91e440698abd0ebf1bbe2f085f606df19a40fd410b833101500924a5194ca063835e06cd801828f444f05f9141f180a03302a1850e153c5964b2e07d80f0601e403604df002e1c8c1e18b88040c08cc3cc842d2ca0590416e02a3033644447dd110a0b5c592002183d10b300f3c1ff0954260a2608b278068017410ac6300222⟩,
⟨546,0x1b20d36044016e011,98,0x84c15d325943c885b181a61ae20d4475f8a811bbe26a40cf0bbd178412845f606df0ec8334843703f5042e00d819882420150092456e8261193c5444a5194ca2a8653e8a7695072aba093ca7294e429c453a0314031c04440ef039183c300f22e2003602061b360060697947a0ab02fc8a0f8c0507fc0f447dd1111008616b888502330336033000b85430856143826f82a32c902a7816e16592cb81e64b28164106b217b43c1842d0b300f3c4aa006813044c1405d164f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨67,0xd9069b016e011,93,0x13b02c3850ec7f4900c2bae574c0d315b52af43e8c7910ddf24ba1b7c6690cad1ad802a0124824d177a1c8c1e18ebf26f035e05e104bb18c02fb03140217006c09a8198899300f25398a5194ca041e020ca4c1496293408883ec07990f0610b454f02dc0a1c150c06604df05462c300cd823322223ee8888004307a20ff84aa00680856366c00c00171a5e51e88e816592cb8442898289820b3044f02d703cf2c905940b208bf2283e301405d164f⟩,
⟨104,0x3641a6c04c0104060011,63,0x2a042918603145811545dd84351726169c5e40b7909e80cf84c9899810c8123c18d007200f601c4279862800d80818a731511292e5468aa194b529aa5298a5294a42944528424c827b0198053826f842b00ce005c6978982227816b8b240bf2283e301452283d1115617d82cc00ba2c9e0f3c4520043⟩,
⟨131,0x1b20d3604401c20da06802b415209d04c8240060020,20,0xc602a785860f1820b43d487a80def242c37ec6cd96462c9051e8b2c965c20ea4338b2790f4⟩,
⟨131,0xd9069b02801100300104060011,44,0x2c02564c628905a22982c3003901eb00a81c8c0418b88010210ac00b965c20ea16b8b2410ce21e83180a0f80681af018a03cc96502c820d643c187a50c3c22ac52283d10bec229002189820b3002e8b2783cf⟩,
⟨131,0x6c834d81400300104060011,63,0x4d7478f0dd51bc62ee09108b9e153c417020912a416185760ac3958620b43d487240f501cea37bc90b072307d05328a4b00830f321e944cd86ac08d2187800b8dfb1b3651e88e816592cb84c144c10c052ca0590452283d1115617d82cc08a4008641d42d703cf2c90433887a0c60283e02e8b278068⟩,
⟨411,0xd9069b019206002080c0050011,33,0x3590ddc02047838b8824423c607a90e75242c1c8c00b8dfb28f447402d716482c820f442cc03cf219c43d0630141f0174593ca4b94e5010637c00340d9b⟩,
⟨546,0x6c834d80600268104060011,34,0x64f82fd0f4a093c0f203e800a804680cd8a9e0c6001c82158067002e37ec6cd96462c905964b2e09821148010c1e885980174593c1e794ca29c8525ca728083⟩,
⟨563,0x1b200a0810407403701800a4022005,13,0xc9f05fa01c43d2824f03c80fa002a011a00ce5394a6514e4⟩,
⟨131,0x3641a6c0300104060011,60,0x21a0451c9f312f707ac50c86280c4315de2e20952158c169e2d40103162f2c0a5628ac3009e04f83d487240a9e242c066c391823322982c30111149729ca020c87a10ce18c0019c00b8dfb1b364740b2c965c2214507c9828982256c229002183d10b3002e883a80680b5c0f3cb24164f⟩,
⟨411,0x23107403601700a90520264128087,6,0x72e0f071dd256bcac58def⟩,
⟨546,0x6c834d814102080c0050011,69,0x1451193a35b082f07ab0f5259b088812a4161833786708e752b5a56a89bb937b1e0e2d3c18306ee0f060d6c0290059013e02041030b881e30066c66c90e7153c028068e94972cde5394a7194e819f0005c697947a23a05964b2e110a2c82507c982898200860f442cc00ba20ea16b81e796482c9e31a804192161bde1c8c6cd8068⟩,
⟨411,0x6c834d80c902080c0050011,60,0x19c248286a50eac24503ba46f10e5917840d14a5a966f292852680408b881e3058a4aec15cd033633548738cf8002e4740b20913c17e4507c60290750b5c592063512161bde1c8c6cd80681af02884314008306b21e0c3d2861e044422ac52283d10bec229002189820b3002e8b2783cf⟩,
⟨126,0x3641a6c02080c0050011,94,0x9fe8ee923b2562830995ae2b5656a878386df195a0d246428ec314f03068138026c27802d4072c845602c02ee05798bc2172625641a29550296a3f046691498292853d458603c115721064050010f00fc09f054f019b06b21e643c187a513301ab02348a221446187831402221bde4858391842b19f0366c03380171a5e51e88e816592cb8260889e16502c822fc8a0f8c05256c29141e888ab0bec166005d08a4008641d403405ae079e5920b278083⟩,
⟨104,0x1b20d360104060011,37,0xcbd166e1ad0210153629aa0d1801694c80d820d641f407830f4a2190511861e0c5008cc02a007e18d4020c03405f611560f4452280171304166005d164f079e4ad84520043⟩,
⟨126,0xd9069b013206102880c0052011,63,0xce47cd001a019e4534a648ba927da02ac9ad934814d041709cc8cd21e384a906ef95d82b0e56187a68db01b7c439c6f80ebe153c2c305bf8419083c2e202158dfb1b3651e88e816592cb844285f9141f180a451808d0054002e1d08452004313bc435c4aa006813044c1405d10750b5c0f3cb24164f⟩,
⟨126,0x6c834d809903080c0052011,24,0x8d2104c034807107d25328041149607ae01f81f20c7f2c9e33e0697964101741de408d0054002e1d084520043⟩,
⟨131,0x6c834d805001800b4052011,20,0x8d2104c0348082292c07b80388cf81a5e15602cc00ba2c9e0f3c08d0054002e1d084520043⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨131,0x6c834d809902800c0052011,38,0xf6807229302c30a66105a06b20fa03cc8783010659702cc16502c8222900218054002e3d40630007e283e435c4aa0982260a02e883a85ae079e5920b2789de00d051e86fd8d9b⟩,
⟨411,0x1b20d3604a413203001600a402200c,54,0x6818b371aae32f45a80483083e107424f8b0c068c07ac82d06c10bd60d643cc87832cb815602cc16502c824ad802a00170e8422900218f5018c001f8a0f90d712a8260898280ba20ea16b81e796482c9e2778034147a1bf6366c04194d52a6c5320a4c14cc⟩,
⟨546,0x1b200e406641ea0da06c02bc140099043814409a011,16,0x27cc4d687028f1c1e2037c07090ebe153c2d3c20b841d28f45964b2e0b88⟩,
⟨411,0xd9069b025209901800a402200c,77,0x8b71ae22f082b7166c278a2d580f90ce127802d402138b0d25ee4cd499b93381af03140622114c161808883e1879b033633e0b2e147a0ab04428b20859817e4301495b08a400a8005caec16052c5e3d486fd958c20b84a90ac300432b0e392087a0c6000fc507c83a89de21ae366c8e8114612a801a04c11305017416b81e796482c9e2e2004194ce2aba5320a4c14cc⟩,
⟨563,0x358c19c070830414009d04c804401a005,5,0x114c16183e680390339⟩,
⟨126,0x3641a6c04c80c0052011,64,0x1d244f0054f0b0d0eb04bdc99a9336266e4ce06220b0c04441f0c669079b04920fa00cd82331710020c82e12a42b1858bcaec15872b0c3d487240f5021e8318003f107521ae27786fd8d9b28f44740b2c965c22145904a0f92b6228c25500340982260a02e82d703cf2c90593c08d0054002e1d084520043⟩,
⟨126,0x1b20d3600c0052011,15,0x1c41de020109be01f802a00172c9026082cc00ba2c9e0f3c4520043⟩,
⟨131,0x9fc0be051,3,0x2d4c9e00b50⟩,
⟨411,0x2020fb07083681820bc05d02e016c0b0057028013c040,8,0x13cc4560ae395c12c5e4bdc99b9338⟩,
⟨411,0x67404fc24b07083781a00cd06082e016c0b00570274098040,14,0xb0215c618a6279c0cd8aef2298465863f941f260a44f095b1146⟩,
⟨411,0x3641a6c04c00c002200d,59,0x2edc22a8959172618205ba83450a5a31800cd8af30106308819f85eb0fb02c303c1831a00e401ec038965c180a4ad8392895400d0260898292160e4601f806604990b305288a5a955029422e2001f9497294805384520043227816b81e7827b09be5920033801701741a18b27842b⟩,
⟨513,0x3641a6c04c0184060011,57,0x15d81e3a3d5c75f0cd91be42a7808784231bf6366c8e816590e4a25500341305242c1c8c03f14a31a3a59bca53947a1a5e2e2001f8b4f03e45970534002106b207ac34314972948166067c00cc029c2290021913c0b5c0f3c215819b130402e813d84df2c90593c0338017⟩,
⟨546,0x36400e507083681a00c905c02c0152087,3,0xc107558df2⟩,
⟨546,0x1b20d36086040a14807283841b40b005481780b405102280dc032016,19,0x12585c980fb149405805298530153c08886418cad19f0005c6cd8d2f2cb2597090b0b88⟩,
⟨411,0x1b20d360260060011,68,0x26ec37c899a93361e0c2794b030f572b5e50f4a1d944004444658630020105c0046c01086ee0f060d901ac81eb033600fca4b94f6294c5290a50849904f603300a7068609be10ac67c0067002e37ec6cd965c1a5e51e88e805582c82507c6028598227816b81e796481148010c392895400d0260898280ba2c9e4858391807e⟩,
⟨513,0x6c834d81a806082f01740b60500264128028,13,0x70e2b0e56187740e5c1e0c3a648e80725242c37bc6cd8723⟩,
⟨104,0xd9069b0060011,35,0x13609f30ee827e24178ac512a41cea56b4ad715aa040237bc83a89de0a88066c90b072300fc45184aa00681b3651e88e805ae079e5920a0f9305130402e8b278043⟩,
⟨126,0x1b20d36092c16c0a904e8264080028,27,0x13609f30ee827e24178ac512a41cea56b4ad715aa040237bc83a89de0a88366cb24147a23a0507c90b114612a82608982964f⟩,
⟨411,0x3641a6c0d48280110011,71,0x42d078f0ebf1fb4488454f016017524f982720a6828760068170007102361e0c7fd0ea00fb0456098f09e613ca366c697947a23a016605f9141f180a212c90b114612a81a18066027b09be019ca51014e00fc0ff84c1041107e201a0b2c965c114844f02d703cf2c90005c21595ac2b5e56f095215aa260a02e8b2780432bae56b8ae295ad⟩,
⟨385,0x6c834d80e006b83200e8011,60,0x138c17dc5d903b80bd01154567018102c00b8c20c8a9e19f0006069784030d0c033013d806709321660a5114b529da5284a7b14a42ace5294a9294a3029c229089e0017085614b463004df00fc0ff84c1041107e201a0b2c965c008616b81e79648179e2ea49f70bf2283e301405d164f⟩,
⟨546,0x3641a6c0d4825c110011,38,0x6f31221030242d084f0d9b28f444f003f03f12cb25970ad79581232c34e882f10780336442895215aa008656b490b0411228c25501ff006813044c1405d05ae079e5920b2791d0⟩,
⟨563,0xd9069b046022806b02c80c2011,50,0x3e203450f060c6003882e00240320c661144009c84f985e10cf81b3634bca3d11d00b302fc8a0f8c05109648588a30954260a137c34314b52942053803f03fe130410441f880682cb259704520043227802e82d703cf2c90593c00b842b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨589,0x6b1b4d9a3e10e87002c00e006b83241820bc054825812006102c010007e031014008003e01b,14,0x5bf8e120c8e3f686bc06ee0f8627cc2b907c4137c366c4259216⟩,
⟨411,0x1b20d3606a4110011,83,0x25643040bb2067e11541fb0a681e3a4ddc5790b4f16a00ee01268b0c078e3afc9108ba903024fb811982221a7414b482f0c6020f046580cd95c52bae4a90ad795ad2b5c56a86cd947a23a01560885164117e4507c60292b6242c45184aa13050d0c033013d80670932137c2cc14a2296a5540a5095252946053803f03fe130410441f880682cb259704520043227802e82d703cf2c90593c00b842b⟩,
⟨411,0xd9069b0110011,59,0x271007d8c6009060b8c3e2023a153c1bb875106df19b233487830e99033633e06cd91d02c82507c602884b080648584aa13050a16126426f859829aa5284a7b14a41a3a59bca53814e00fc0ff84c1041107e201a0b2c965c1148010c89e00ba0b5c0f3cb24164f002e10aca3d0d2f⟩,
⟨546,0x36f80f907482a40e006a,2,0x66d1230⟩,
⟨251,0xd9069b0350011,72,0xae412442448a6f10cc2e4c46c010117de088807d81fb0644318021602e319a408e86840e9919f047402ac084b080648584aa1305019809ec033850b09321660a6a94a129ec5290aa694a51a3a59bca53814e114844f000b842b28f434bc54f05301be4066c6cd8c05283e137c03f03fe130410441f880682cb2597002180ba0b5c0f3cb24164f⟩,
⟨507,0x1baad36092c4482050e003e01e40e105e02e0160072038016009204001c007c032008,16,0x2ce42b3899a8c2513ca465863f8cf8283e30144aa0982260a593c0660017⟩,
⟨385,0xd9069b01c0011,46,0x641848b194221980c082e30466318067c0d2f180a142c24c84df0b305354a50814e00fc0ff84c103f1114844f02d703cf2c90005c2158a9e1be4066c6cd841100d05964b2e15ad2b5e4a90ad500fb260a02e8b278043⟩,
⟨67,0x6c834d8011,51,0x4cd84f281fb232c0604ae295ac2b5a03ec2980a9e1be4066cb3794a1294e142c13d814e09be01f88a30954242c100c1ff041107e2212c03408a4008644f02cc0c0513044c14a0f80ba0b5c0f3cb2c947a1a5e59702158d9b2c90593c0338017⟩,
⟨104,0x3755b2107903c00e006a,2,0x66e8d0b⟩,
⟨186,0x23208003901c40d40490178080022008,6,0x1020ac9294254fca4b94a4⟩,
⟨251,0xce8092840a03e01d00dc05e02000f8070032011,3,0xcf424c8359⟩,
⟨385,0x69b02300f304f0260082037,7,0x11c424c866909be59202f3164f⟩,
⟨411,0x1a6c06002a4112019,3,0x150c6f50d9b⟩,
⟨507,0x1a6c12582d808203e01e8098032011,13,0x14d52942120004584990b30170c43200172c90593c28588a4⟩,
⟨507,0x69b01800b604c024007c026,37,0xb781a442d4017681f2175601c02768598007e01000a7821f292e528ca7294e40c3c07ec13d83fe0764019cb2300cc002e4ad828588a40a02137cb240954260a2608997164f⟩,
⟨563,0x4d816c07301f00e006e026,3,0x1ad04328d21⟩,
⟨570,0x69b023a0e906002a414e05902a80f005e019,26,0xa220a9f0a6048c09118d4a19b61f1431614e62cde52c8a5a0cf80a02507c6028954260a2608997164f1d44366c2938518⟩,
⟨589,0x6442000f907483601700a9,5,0x12ea247055ecb13157d⟩,
⟨675,0xdbf6c881e60e905481c00d4048,5,0xa9e2cb23360a3b147a⟩,
⟨732,0xd36092c3220f807482c01520780380164090019,14,0x2980dfa19ac0a8c6a48d4c19f037ec6cd941f180a593c90b1580⟩,
⟨732,0x69b049619107482c01520780380164090019,9,0x165928ec343054f1238246a488c16e157b⟩,
⟨739,0x37540f907483981b40a902d0164090019,5,0x1444153e14c09181223⟩,
⟨732,0xd3608342300e906002c014e09804882200e405901b80bc03c008,45,0xdfa0a6014c86a402e30c660b70767833905dc08e88178c3e0a302eac2938269171a01006fd80cc0a02507c602850e1c1217982e185981cb84858751072301e4137cb2414ca002e25509828982265c593c6cd8bec⟩,
⟨570,0x69b041a118074830016c0b0053826012208802c80dc05e01e,30,0x177023a17562e345e28483052a014816e00cc0a0230142e185980e4603c8a65001704661f2436f94d70a1c25509828982265c137cb24164f⟩,
⟨732,0xd3608341d20c0054829c0e405c02c0154090044017807403200c,29,0xcda246034746a502a319b61f1431614e62cd059b8a59166f176c0bb8158845619f0019c06600170a0214382e18954260a2608997164f⟩,
⟨772,0x34d80f907483001520a702400f005e020,20,0x28ec337068607c50c5853a0b378a9f24765970b2c8a9e246a488c67c0954260a2608997164f⟩,
⟨796,0x7c03a415207803901c00d4048,11,0x48d866b965c2cb22a7866c8ce71a340a8c6a60d49⟩,
⟨570,0x69b041a1a808c030016c0b0053829013009104400dc05e01e,55,0x2a78913165919cc2ef05f7966f29d018783e2831c060824c8256844617660b705c6805d01d00acc217033102a608a011d023319a43a6490b072301e41f2467c0d9b00ce033000b8501283e301428704df2c90170c2cc0954260a2608997164f2994552ca6b86df⟩,
⟨732,0x34d8128060029c05c019,17,0x23d04fa1ca008d86ee0f06366c03380172c8214384aa130513044cb8b2786df⟩,
⟨570,0x1a6c10686a02300c0058029c148098048822006e01e,14,0x385823a01e4005c6cd8954260a260899702dc2994137cb24164f⟩,
⟨226,0x34d81a808c03001600a404400f006c019,13,0xe201ec1c2c45200171b361404b208954260a2608997164f⟩,
⟨772,0xd3608342300c004c00dc05201d,30,0x22304a614c408f400d872801de01dc020020a0f0609f4079011a19f0019c06600170a02301428704df2c90170c4aa130513044cb8b2794ca⟩,
⟨226,0x69b041a1a808c03001600a404c024411001e,15,0x3c1890b0723060808e807104df2c90170c2cc0954260a2608997164f⟩,
⟨570,0xd3608342300c004c024411201e,22,0x18201910e4601001050dea0554366c00c00cc002e14042870954260a260826f96480b30593c997149d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨772,0x69b041a118060026005201e,20,0x3220100105030404fa006003380cc002e14042870954260a260826f96480b30593c997149d⟩,
⟨956,0x1a6c10686a02300c004c024406c01e,67,0x504085f0d6b187c172008402b1296812d8b37819127582c348d1047128e850109fb143c2052514c76b95f31b3a3f80b1915b62b7456e4adb888b112442a88b208a4114a006003380170a0214384aa098209be59202cc113c1c121798a4e91c5239046f88da0dca242c366c91f91bc01c41c6811d072306084c14997164f⟩,
⟨961,0x3643a6c10684601d20e406002c01580a904f826012208802b80dc04800c,39,0x321418087a019840c70a1d92381dae59bc8178ce2187c11c42948bec0534127421900e8042e2f3067c00cc002e14042870954260a260826f96482c9e44f07048d9b0f325940b20932e⟩,
⟨963,0xdeb88340b405902b00f0070024010007402800c,5,0xbab171a0bb822814b4⟩,
⟨967,0x3643a6c10683a41c80c005481e40b2056012007403200c,24,0x1902324431f0cc019500bb05c6852719d059b8b3783c30b8614384aa130513043014997164f0a02033000b8cf8⟩,
⟨739,0x3643a6c10684601d20e406002a40ac02400e806402c00c,21,0x2e3246435201e3966f07860a6801b04700198005c280941f180a14382e18954260a2608997164f⟩,
⟨967,0x3643a6c10683a41c80c005481640ac02400e806402e00c,25,0x14411a50339c5c6923b2464297c6a4166f00360f1c1e1829519f0033000b8501180a14382e18954260a2608997164f⟩,
⟨975,0x3755b210d403e41d20b0054829810e048,3,0x2a7c91d8e9d⟩,
⟨976,0x20d03c81a00b405802b00f0070037012006402e014,7,0x12b42230528176c2e34498954b⟩,
⟨975,0x3755b210d403a41600a9053021c0f0048,2,0x6a403cf⟩,
⟨226,0xd360834350118060026012201e,61,0x14761a3c596466f8d0c153c48ec91a8e9d0638211830f04ac022c2e34158845029d059bc1e783d002a60f1c17183c1077801dc3cc8cd2236846f08df11d00d6437280710cf81b36019c06600170a023014b2816410a1c137cb2405e60b8616604aa130513044cb8b27823a0e3448583918304⟩,
⟨739,0x37afa6c10e88342300e906002a40ba05802400f006e019,32,0x28ec59646860a9e247048d4911831c108c18782560116171a0f400740cf8180a10b866914e808a00330159850100ce005c2870954260a2608997164f⟩,
⟨956,0xd3608342800f8074830015207803a81c80c805d02a0120070020,11,0x18a060c084617420c7067c0954260a2608997164f⟩,
⟨739,0x1bd7d3608c043a20d0c804601d20c005802a412208802c012003c019,61,0xdab205e2fb45108d0d17a418f81de165b2cb232b454f137626be4dc490f12331a3c48e40d084b8179e04582230e541d42064442b88a4114a0b8c158845029d00060a0f8c051c1217986cd85c30b30552ca4e95b62b9c582c1598067097610b806600170a0214384aa130513044cb8b278cd2⟩,
⟨956,0x3755a6c10e85e02300e906002c015207902c015c090019,22,0xb2c8d0a153c28a890f123317a413dc25c00e82c8210b806600170a0214384aa130513044cb8b278cd2⟩,
⟨956,0x3755a6c10e88342300e906002c015207902c012003c019,22,0x1e801910778006060285c30b30552ca4e842e019814384aa130513044cb8b2782b30a02019c00b8cd2⟩,
⟨961,0x1baa10e83c81d20a903c01c80d4048,5,0x1659153c597090f0ce2⟩,
⟨967,0x37540f307482a40f0048,5,0x12231a902a7ca3d147c⟩,
⟨739,0xd3608c043a20d0c804601d20c005802a412208802c012003c019,9,0xd31153e0f0490f03c7077859bc1718cf8⟩,
⟨956,0x41a07301e00e0048014,3,0x11184328d20⟩,
⟨975,0x1a6c10e87e02800f907a03a01ae0c0054825811c08801e00e0060020,15,0x4bb49b80d78034218a03160d9b0030005c4aa130513044cb8b279216⟩,
⟨975,0x37adac7d36087441a1f807c83c81d00c0054825811c08803a81c80ac038010007402800c,31,0x4ff497312ee28dc01a042303cf29cc52c86b602ee176e2ecc5e00b8d19f0170c4aa1305130448585f996682cde507c602932e2c9e34e8b2e165e⟩,
⟨976,0x22110e87e032010007c83d01e20e806b03541900c705c02dc1600a904e024411c088,15,0x3efc76893bb24c041408d7135f237c4d6096992d225cc4bb4ae71570⟩,
⟨976,0x1bd6d63888443a1f80c803e41e80f107403581aa0c806382e016e0b0054827012208e04401780b003c010007402800c,14,0xa9414b30c960bb82e78d6c18b851b8a1a8d7807a059a0b37965e⟩,
⟨982,0x3645af3d3609984961fa0c802c011007d03a817403a010,11,0xeb06aa0bed182e173c6b80d9b283e4c14602964f⟩,
⟨982,0x1bd6dd4ebcf4d82660fd06402020f906002c011007803a81c40a802400e806402000c,30,0x3eb8d71060c203ca420ca6194235b05d203d605dc54fca5794e729ca538c2750d780198005c28085c312a84c144c1132e2cd059bc423164f⟩,
⟨975,0x6f5b4d8230110887441a1f80c804601e40c806002c015209104401e00ea058024007803200c,63,0x52bc17714e30b9e13a85d08a20195a317096912de25da0f584230d0a07a0068475088a4114a2e9c25b80e8179e2ea81e78d482cbc5970b2d9659153c0060215913c1c1217986cd92162c5412ec21702e307780acc28080670b8616602870954260a2608066001717e659a0b37941f180a4cb8b278d3a⟩,
⟨976,0x6eab69db21d1f08c04000fc07a03c81d00da06483001700a9048822010e078,9,0x132b20944124a410ddf1c7c4b5c9c48d48⟩,
⟨982,0x11808003f00fc07c83d01e40e807283681920c005c0244110087,8,0x2656412882494821bbe4b8c96b9389⟩,
⟨1000,0x68f83200ed05f82dc16009f04d824411c088,5,0xfc624883b3c8b21118⟩,
⟨1001,0x1900c603b41600a004e024411c088,4,0x1f7e3f1876e8ecf⟩,
⟨976,0xdd56d3b47c23011088344001f80c803c81d00e506d03241800b805802a413e091044021c0f007502c015c08202000e805c02800c,27,0x54a0a59864b05dc173c5190c6020520fa41eb03d0235c4d306b813df174212dc5e78baa22784cb870485c32ae034e865691be⟩,
⟨975,0xdeb69b041a118079030013009103c016006401e,76,0x1a9a35b096b925a1a78417035a1244254826d07500ea10dbe3f689ef106f176e2ee05c6819107a046f8a1d8e04079e339c68e8cf800305904a0f8c05227838242f30d9b29ae527490b15ab2c4e58f8ad68331097610b817181532afe56b8ad795aa01c41c68391830404740ef0b378d3a088c0acc28080670b86166006600170a1c25509828982265c137cb24164f⟩,
⟨976,0xdd569b044219007982c015209c04c024411c088,9,0x10b81f8a46f07df8edd1d9e468890b1570⟩,
⟨982,0x6f5b58e0f503e01e00d4056,5,0x14801ad82ef0b2f166f⟩,
⟨1014,0x1ac60c802c015a0910470220098048,6,0x76890471f6a2a785861659⟩,
⟨1029,0x37ac2210c802e01640b0056829012809104702200f80780350158098048,6,0x92d105c1ad80f58b2f03f6⟩,
⟨1069,0x3755a6c10e83c81ae0b0054829812c08e04401e00ac048,14,0x5de16591e1650ec54f136e1d8a4dc07ed01a119f0366c00c0017⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨975,0x37ada6c106846018009804881e00b001e,61,0x4051eb24910a1d8ea01d4410b42e505c527bc41bc22b0bb8171a03a042b886610ce0f3c1e8166f19f037ecb20941f180a44f070485e61b3608e838d12160e460c10ad515ab2afe56b8071015300ba08a025d842e07780acc28080670b8616602870954260a260899700cc09be5920b278017⟩,
⟨1029,0x1baad36092c44221d0c804001a80b0054827c13009604882200f00720300158098048,21,0x14081c7c31705de165c07ec4910750042d19ce4f7868e83d02cd033e0b20941f2c9e44f07048d9b⟩,
⟨1237,0xd1f088443a0fd07902e81700b2054829c128087,9,0x105c24b451447ac924428763a807510dfb⟩,
⟨1237,0x69b044221d0f004001fa0f206e03501800b2054826012c0940488238110060,17,0xc54205e30f89b7136f034213549ef0d9b0030005cb20941f260a4cb8b279216⟩,
⟨1029,0x37afa6c110887441a1f80f006401d00c005802a413009104401e00b0056024009003c017,54,0x5f68d4907584bb4a3c947428e651c826a8d6d080a35e095b0636095c12b0433906f0b8a045808380dd17702e340c880180a02507c602842b227838242f30d9b293a485825d83bc0b860330a740c1a056214382cc0067002e25509828982265c137cb24164f⟩,
⟨1238,0x1babd1f088441a1b60c805001e40dc06383001700b7058029813e096048823811007c03c01d40a804101e00e006c020,17,0xd78261a18d81f409be255a22504499373287832b46b68ba122144cb8b188d3a⟩,
⟨1262,0xd1f099843a14006383001600a604701f40ea05d02080e004001d,14,0x5b38fde27802d403e189be15e6185431b0c171830172099705c3⟩,
⟨975,0x1a6c106846018009804881e00b001e,70,0x9768d481af0597031b1659137c2a7844a0e0426e650f065684d6174213b869d01a1088c39507508857114822940740baa080a306815894e8079e0060b208e090bcc366c2e18598242c56acadb16042c4e56b41598067097610b806605010a1c0b8c0a98954260a260899700172afe56b8ad795aa01c41c6839183040474137cb24164f⟩,
⟨1029,0x6f5c0ec068033811806202f,3,0x1aec3e386ca⟩,
⟨1238,0x1bd7d1f087424c0b7058029813e08e03b01a00ce04601b00b8050006,6,0x6828fde0d7645900c987c3⟩,
⟨1238,0x1bd7d1f087424c0c005b82c014c09f04701d80d0067023010407803801b00a0040006,7,0x1aec36607ce0c3c101426b14e8⟩,
⟨1262,0xdebedf34d821d0c804981ac0c0058027c12c08e04401e40ec0750338118070036014008003a010,39,0x4205868c602780342c1d6127a24fa51ac9b68fde11281f0c4df06150c6c334026b063e29d052d0b2085c312a84c144c1132e2c9e56d8b0f0d50114a068475088a40e46006000b8d9b⟩,
⟨1315,0x6f5b4d824b10e83e01d00e6072835818e0b005782a413e09604701f00e0036,26,0x7ab0d6c26924eb0b36135f2780338493d127d28d64db47ef089422c833e06fd92162b6c5738b0f08a51d4222906cd91be⟩,
⟨1330,0x1ba80c804701c00b0056824411c088024010403a005,5,0x10818c00fd8b32965e⟩,
⟨1330,0x6f5b4d82660fe06402380fa07a03941b80c005e02c015a09104401f009001e,16,0x24c24c306b605320758005c4aa1305130410ac2cc132e1c121798b278d9b⟩,
⟨1330,0xdeb69b03f81fa0fb06d832017a08e03e01e80e506e035818e0c005f02e01600ad053025812208803e012006c01e,19,0x498498694831aa814c84ac8d7326da4ab444a0892283e4c144c10c05265c593c45288a4⟩,
⟨1000,0x37ada6c10e87f032017807a03a01ca0d606002c0152096048822010007c03c81d80ce05e02c0120070036010007802800c,50,0x6aa930c1f8a25646b30ecf13440fa08b49118137c14c860d02ee295e5540aae94e329c4185492207c30a4632e45e9110a2c82507c60285c30b3025509828982265c4858adb161e2c54354066101a11d42229000c00171c121798b278d9b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<90 then (if page<45 then (if page<22 then (if page<11 then (if page<5 then (if page<2 then (if page<1 then 0x7e00f801e803c007600e801c8038006e00d801a8034006600c80188030005e00b8016802c005600a80148028004e00980128024004600880108020003e007800e801c0036006800c8018002e005800a8014002600480088010001e0038006800c001600280048008000e00180028004000600080008000 else 0x1080204040007f00fa01f003d807a00f201e003b807600ea01d0039807200e201c0037806e00da01b0035806a00d2019c033006500c8018c031006100c0017c02f005d00b8016c02d005900b0015c02b005500a8014c029005100a0013c027004d0098012c02500490090011c0230045008801080208040) else (if page<3 then 0x188030c06100c1018002fc05f00bd017802ec05c80b8016e02d805a80b4016602c805880b0015e02b805680ac015602a805480a8014e029805280a40146028805080a0013e027804e809c0136026804c8098012e025804a8094012602480488090011e0238046808c011602280448088010e10480430085 else (if page<4 then 0x20c041408201030204040408000ff01fc03f407e00fa01f203e007b80f601ea03d007980f201e203c007780ee01da03b007580ea01d203a007380e601ca039007180e101c0037c06f00dd01b8036c06d00d901b0035c06b00d501a8034c06900d101a0033c06700cd0198032c06500c90190031c06300c5 else 0x28c05140a20143028405040a0013f027c04f409e013b027404e409c0137026c04d409a0133026404c4098012f025c04b4096012b025404a40940127024c0494092012302440484090011f023c047408e011b0234046408c0117022c045408a011302240444088010f021c0434086010b021404240840107))) else (if page<8 then (if page<6 then 0x30e06180c28184030606080c0017f02fc05f40be017b02f405e40bc017702ec05d40ba017302e405c40b8016f02dc05b40b6016b02d405a40b4016702cc05940b2016302c405840b0015f02bc05740ae015b02b405640ac015702ac05540aa015302a405440a8014f029c05340a6014b029405240a40147 else (if page<7 then 0x38e07180e281c4038607080e081c0037e06f80de81bc037606e80dc81b8036e06d80da81b4036606c80d881b0035e06b80d681ac035606a80d481a8034e06980d281a4034606880d081a0033e06780ce819c033406640cc0197032c06540ca019309ac06480c88190031e06380c6818c031606280c48188 else 0x41208201038206040a02e81020203040408000ff841303fc07f40fd01f903f007dc0fb01f403e607c80f881f003de07b80f681ec03d607a80f481e803ce07980f281e403c607880f081e003be07780ee81dc03b607680ec81d803ae07580ea81d403a607480e881d0039e07380e681cc039607280e481c8)) else (if page<9 then 0x49409241240247048c02081228244048609081208240047e08f811e823c047608e411c0237046c08d411a0232046208c0216022f045c08b4116022b045408a41140227044c089411202230442088010f821e043a087010d821a0432086010b8216042a0850109821204220840107820e041a0830105820a else (if page<10 then 0x5160a281448288050e0a18142828405060a08140828004fe09f813e827c04f609e813c827804ee09d813a827404e609c8138827004de09b8136826c04d609a8134826804ce0998132826404c60988130826004be097812e825c04b6096812c825804ae095812a825404a609481288250049e0938126024b else 0x5980b2c16502c905900b1c16302c505880b0c16102c105800afc15f02bd05780aec15d02b905700adc15b02b505680acc15902b105600abc15702ad05580aac15502a905500a9c15302a505480a8815082a0053e0a7814e829c05360a6814c8298052e0a5814a829405260a481488290051e0a38146828c)))) else (if page<16 then (if page<13 then (if page<12 then 0x61c0c34186030b06140c241840307060c0c14181830206020c0017f82fe05fa0bf017d82fa05f20be017b82f605ea0bd017983e805e40bc417802ef05dc0bb41e182ec05d60ba817482e805ce0b9817282e405c20b8016f82de05ba0b6c16d02d905b00b5c16b02d505a80b4c16902d105a00b3c16702cd else 0x69e0d381a6834c06960d281a48348068e0d181a2834406860d081a08340067e0cf819e833c06760ce819c8338066e0cd819a833406660cc81988330065e0cb8196832c06560ca81948328064e0c98192832406460c881908320063e0c7818e831b06340c6418c0317062c0c5418a031306240c44188030f) else (if page<14 then 0x7200e3c1c7038d07180e2c1c5038907100e1c1c3038507080e0c1c1038107000dfc1bf037d06f80dec1bd037906f00ddc1bb037506e80dcc1b9037106e00dbc1b7036d06d80dac1b5036906d00d981b2836406c60d881b0836006be0d781ae835c06b60d681ac835806ae0d581aa835406a60d481a88350 else (if page<15 then 0x7aa0f501e983d207a20f381e683cc07960f281e483c8078c0f141e203c207800efc1df03bd07760ee81dc80fb07700edc1da83b407660ec81d883b0075e0eb81d683ac07560ea81d483a8074e0e981d283a407460e881d083a0073e0e781ce839c07360e681cc8398072e0e581ca839407260e482770391 else 0x83e107820e841c0836106820c8418082e105820a841408221040207840e081a1030205840a0810101c203040408061008200840007fe0ff81fe83fc07f60fe81fc83f807ee0fd41f983f207e20fc01f783ee07da0fac1f503e707cc0f941f203e307c40f841f003df07bc0f741ee03db07b40f641ec03d7))) else (if page<19 then (if page<17 then 0x8c0117c22f045d08b8116c22d045908b0115c22b045508a8114c229045108a0113c1de044e089a1130225844a089211202238446088a111022184420882110021f843e087a10f021d843a087210e021b8436086a10d02198432086210c0217842e008610ac21504290850109c21304250848108c2108420 else (if page<18 then 0x940127c24f049d0938126c24d04990930125c24b04950928124c24904910920123c247048d0918122c24504890910121c24304850908120c2410481090011fc23f047d08f811ec23d047908f011dc23b047508e811cc239047108e011bc237046d08d811ac235046908d0119c233046508c8118c2310461 else 0x9c6138827084df09bc137426e04db09b4136426c04d709a8134c26904d109a0133c26704cd0998132c26504c90990131c26304c50988130c26104c1098012fc25f04bd097812ec25d04b9097012dc25b04b5096812cc25904b1096012bc25704ad095812ac25504a90950129c25304a50948128c25104a1)) else (if page<20 then 0xa48148829085200a3e147828e851c0a34146428c05170a2c145428a05130a241444288050f0a1c1434286050b0a140ed8284850805b8141c28305050a08140c28105010a0013fc27f04fd09f813ec27d04f909f013dc27b04f509e813cc27904f109e013bc27682e309d813ac27504e909d0139c27304e5 else (if page<21 then 0xacc15942b205630ac415842b0055f0abc15742ae055b0ab415642ac05570aac15542aa05530aa415442a8054f0a9c15342a6054b0a9415242a405470a8c15142a2019b0a8615082a085400a7e14f829e853c0a7414e429c05370a6c14d429a05330a6214c0297852d0a5814ac29505290a50149c2930525 else 0xb4c16942d205a30b4416842d0059f0b3c16742ce059b0b3416642cc05970b2c16542ca05930b2416442c8058f0b1c16342c6058b0b1416242c405870b0c16142c205830b0416042c0057f0afc15f42be057b0af415e42bc05770aec15d42ba05730ae415c42b8056f0adc15b42b6056b0ad415a42b40567))))) else (if page<33 then (if page<27 then (if page<24 then (if page<23 then 0xbc41784071023a0bc0177c2ef05dd0bb8176c1e785da0bb217602eb85d60baa175018205d30ba417442e805cf0b9c17342e605cb0b9417242e405c70b8c17142e205c30b8417042e005bf0b7c16f42de05bb0b7416e42dc05b70b6c16d42da05b30b6416c42d805af0b5c16b42d605ab0b5416a42d405a7 else 0xc46188831086200c3e187830e861c0c36186830c86180c2e185830a86140c241844308060f0c1c1834306060b0c14182430406070c0c181430206030c04180430005ff0bfc17f42fe05fb0bf417e42fc05f70bec17d42fa05f30be417c42f805ef0bdc17b42f605eb0bd417a42f405e70bcc17942f205e3) else (if page<25 then 0xcc6198833086600cbe197832e865c0cb6196832c86580cae195832a86540ca6194832886500c9e1938326864c0c96192832486480c8e191832286440c86190832086400c7e18f831e863c0c7618e831c86380c6e18d831a86340c6618c831886300c5e18b8316862c0c5618a831486280c4e18983128624 else (if page<26 then 0xd461a8835086a00d3e1a7834e869c0d361a6834c86980d2e1a5834a86940d261a4834886900d1e1a38346868c0d161a2834486880d0e1a1834286840d061a0834086800cfe19f833e867c0cf619e833c86780cee19d833a86740ce619c833886700cde19b8336866c0cd619a833486680cce19983328664 else 0xdc21b8036f86de0dba1b7036d86da0db21b6036b86d60daa1b5036986d20da21b4036786ce0d9a1b3036586ca0d921b2036386c60d8a1b1036186c20d821b0035f86be0d7a1af035d86ba0d721ae035b86b603f608cc35a86b40d661ac835886b00d5e1ab835686ac0d561aa835486a80d4e1a9835286a4))) else (if page<30 then (if page<28 then 0xe3e1c7838e871c0e36080438d07190e301c5c38b07150e281c4c38907110e201c3c386870c0e161c2838487080e0e1c1838287040e061c0838087000dfe1bf837e86fc0df61be837c82e20df001f837b86f60dea1bd037986f20de21bc037786ee0dda1bb037586ea0dd21ba037386e60dca1b9037186e2 else (if page<29 then 0xec01d7c3af075d0eb81d6c3ad07590eb01d583aa87540ea61d483a887500e9e1d383a6874c0e961d283a487480e8e1d183a287440e861d083a087400e7e1cf839e873c0e761ce839c87380e6e1cd839a87340e661cc839887300e5e1cb8396872c0e561ca839487280e4e1c9839287240e461c883908720 else 0xf401e7c3cf079d0f381e6c3cd07990f301e5c3cb07950f281e4c3c907910f201e3c3c7078d0f181e2c3c507890f101e1c3c307850f081e0c3c107810f001dfc3bf077d0ef81dec3bd07790ef01ddc3bb07750ee81dcc3b907710ee01dbc3b7076d0ed81dac3b507690ed01d9c3b307650ec81d8c3b10761)) else (if page<31 then 0xfbe1f783ee87dc0fb61f683ec87d80fae1f583ea87d40fa61f483e887d00f9e1f383e687cc0f961f283e487c80f8e1f1820287c50f881f0c3e107c10f801efc3df07bd0f781eec3dd07b90f701edc3db07b50f681ecc3d907b10f601ebc3d707ad0f581eac3d507a90f501e9c3d307a50f481e8c3d107a1 else (if page<32 then 0x103c207440e081b1034206440c0817102c205440a0813102420444081671101e2038406880c101620284048808100e201840288041006200840088000ffe1ff83fe87fc0ff61fe83fc87f80fee1fd83fa87f40fe61fc83f887f00fde1fb83f687ec0fd61fa83f487e80fce1f983f287e40fc61f883f087e0 else 0x10bc217442e085b10b4216442c085710ac215442a085310a42144428084f109c2134426084b109421244240847108c2114422084310842104420083f107c20f441e083b107420e441c0837106c20d441a0833106420c4418082f105c20b4416082b105420a44140827104c2094412082310442084410081f)))) else (if page<39 then (if page<36 then (if page<34 then 0x113c227444e089b1134226444c0897112c225444a089311242244448088f111c2234446088b111422244438886110a221044188821102220043f887e10fa21f043d887a10f221e043b887610ea21d0291887310e421c4438086f10dc21b4436086b10d421a4434086710cc2194432086310c42184430085f else (if page<35 then 0x11ba237046d88da11b223600c088d711ac235446a08d311a4234446808cf119c233446608cb1194232446408c7118c231446208c31184230446008bf117c22f445e08bb117422e445c08b7116c22d445a08b3116422c445808af115c22b445608ab115422a445408a7114c229445208a311442284450089f else 0x1238246c48d09191230245c48b09151228244c48909111220243c487090d1218242c48509091210241c483090509c0241048189021202240047f88fe11fa23f047d88fa11f223e047b88f611ea23d047988f211e223c047788ee11da23b047588ea11d223a047388e611ca239047188e211c2238046f88de)) else (if page<37 then 0x12b8256c4ad095912b0255c4ab095512a8254c4a9095112a0253c4a7094d1298252c4a509491290251c4a309451288250c4a10941128024fc49f093d127824ec49d0939127024dc49b0935126824cc4990931126024bc497092d125824ac49509291250249c49309251248248c49109211240247c48f091d else (if page<38 then 0x1338266c4cd09991330265c4cb09951328264c4c909911320263c4c7098d1318262c4c509891310261c4c309851308260c4c10981130025fc4bf097d12f825ec4bd097912f025dc4bb097512e825cc4b9097112e025bc4b7096d12d825ac4b5096912d0259c4b3096512c8258c4b1096112c0257c4af095d else 0x13ba27704ed89da13b227604eb89d613aa27504e989d213a227404e789ce139a27304e589ca139227204e389c6138a270c4e109c1138026fc4df09bd137826ec4dd09b9137026dc4db09b5136826cc4d909b1136026bc4d709ad135826ac4d509a91350269c4d309a51348268c4d109a11340267c4cf099d))) else (if page<42 then (if page<40 then 0x143a287050d8a1a1432286050b8a16142a28505098a12142228405078a0e141a28305058a0a141228205038a06140a28105018a02140228004ff89fe13fa27f04fd89fa13f227e04fb89f613ea27d04f989f213e227c04f789ee13da27b04f589ea13d227a04f389e613ca27904f189e213c227804ef89de else (if page<41 then 0x14b8296c52d0a5914b0295c52b0a5514a8294c5290a5114a0293c5270a4d1498292c5250a491490291c5230a451488290c5210a41148028fc51f0a3d147828ec51d0a39147028dc51b0a35146828cc5190a31146028bc5170a2d145828ac5150a291450289c5130a251448146c5118a221442288050f8a1e else 0x15322a6054b8a96152a2a501b38a9215220f1c5480a8f151c0f04151831c15142a24544042d150e2a185428a8407ec2a0c5410a81150029fc53f0a7d14f829ec53d0a7914f029dc53b0a7514e829cc5390a7114e029bc5370a6d14d829ac5350a6914d0299c5330a6514c8298c5310a6114c0297c52f0a5d)) else (if page<43 then 0x15b42b6456c0ad715ac2b5456a0ad315a42b445680acf159c2b345660acb15942b245640ac7158c2b145620ac315842b045600abf157c2af455e0abb15742ae455c0ab7156c2ad05598ab215622ac05578aae155a2ab05558aaa15522aa05538aa6154a2a905518aa215422a8054f8a9e153a2a7054d8a9a else (if page<44 then 0x16362c6858c8b18162e2c5858a8b1416262c485888b10161e2c385868b0c16162c285848b08160e2c185828b0416062c085808b0015fe2bf857e8afc15f62be857c0af715ec2bd457a0af315e42bc45780aef15dc2bb45760aeb15d42ba45740ae715cc2b945720ae315c42b845700adf15bc2b7456e0adb else 0x16b62d685ac8b5816ae2d585aa8b5416a62d485a88b50169e2d385a68b4c16962d285a48b48168e2d185a28b4416862d085a08b40167e2cf859e8b3c16762ce859c8b38166e2cd859a8b3416662cc85988b30165e2cb85968b2c16562ca85948b28164e2c985928b2416462c885908b20163e2c7858e8b1c)))))) else (if page<67 then (if page<56 then (if page<50 then (if page<47 then (if page<46 then 0x17362e685cc8b98172e2e585ca8b9417262e485c88b90171e2e385c68b8c17162e285c48b88170e2e185c28b8417062e085c08b8016fe2df85be8b7c16f6020c5bd0b7916f02ddc5bb0b7516e82dcc5b90b7116e02dbc5b70b6d16d82dac5b50b6916d02d9c5b30b6516c82d885b08b6016be2d785ae8b5c else 0x17b62f685ec8bd817ae2f585ea8bd417a62f485e88bd0179e2f385e68bcc17962f285e48bc8178e2f185e28bc417862f085e08bc0177e2ef85de8bbc07ac2eec5dd0bb917702edc5db0bb517682ecc5d90bb117602ebc5d70bad17582eac5d50ba917502e9c5d30ba517482e8c5d10ba117402e7c5ce8b9c) else (if page<48 then 0x1836306860c8c18182e305860a8c14182630486088c10181e30386068c0c181630286048c08180e30186028c04180630086008c0017fe2ff85fe8bfc17f62fe85fc8bf817ee2fd85fa8bf417e62fc85f88bf017de2fb85f68bec17d62fa85f48be817ce2f985f28be417c62f885f08be017be2f785ee8bdc else (if page<49 then 0x18b6316862c8c5818ae315862a8c5418a631486288c50189e31386268c4c189631286248c48188e31186228c44188631086208c40187e30f861e8c3c187630e861c8c37186c135461a8c34186630c86188c30185e30b86168c2c185630a86148c28184e30986128c24184630886108c20183e307860e8c1c else 0x1938326c64d0c991930325c64b0c951928324c6490c90191e32386468c8c191632286448c88190e32186428c84190632086408c8018fe31f863e8c7c18f631e863c8c7818ee31d863a8c7418e631c86388c7018de31b86368c6c18d631a86348c6818ce31986328c6418c631886308c6018be317862e8c5c))) else (if page<53 then (if page<51 then 0x19b8336c1110cda19b2336066b8cd619aa33506698cd219a233406678cce199a33306658cca199233206638cc6198a33106618cc21982330065f8cbe197a32f065d8cba197232e065b8cb6196a32d06598cb2196232c06578cae195a32b06550ca91950329c6530ca51948328c6510ca11940327c64f0c9d else (if page<52 then 0x1a36346868c8d181a2e345868a8d141a2634486888d101a1e34386868d0c1a1634286848d081a0e34186828d041a0634086808d0019fe33f867e8cfc19f633e867c8cf819ee33d867a8cf419e633c86788cf019de33b86768cec19d633a86748ce819ce33986728ce419c633886708ce019be337866e8068 else 0x1ab635686ac8d581aae35586aa8d541aa635486a88d501a9e35386a68d4c1a9635286a48d481a8e35186a28d441a8635086a08d401a7e34f869e8d3c1a7634e869c8d381a6e34d869a8d341a6634c86988d301a5e34b86968d2c1a5634a86948d281a4e34986928d241a4634886908d201a3e347868e8d1c)) else (if page<54 then 0x1b3636686cc8d981b2e36586ca8d941b2636486c88d901b1e36386c68d8c1b1636286c48d881b0e36186c28d841b0636086c08d801afe35f86be8d7c1af635e86bc8d781aee35d86ba8d741ae635c86b88d701ade35b86b68d6c1ad635a86b48d681ace35986b28d641ac635886b08d601abe35786ae8d5c else (if page<55 then 0x1bb8376c6ed0dd91bb0375c6eb0dd51ba8374c6e90dd11ba0373c6e70dcd1b98372c6e50dc91b9037186e28dc41b8637086e08dc01b7e36f86de8dbc1b7636e86dc8db81b6e36d86da8db41b6636c86d88db01b5e36b86d68dac1b5636a86d48da81b4e36986d28da41b4636886d08da01b3e36786ce8d9c else 0x1c38386c70d0e191c30385c70b0e151c28384c7090e111c20383c7070e0d1c18382c7050e091c10381c7030e051c08380c7010e011c0037fc6ff0dfd1bf837ec6fd0df91bf037dc6fb0df51be837cc6f90df11be037bc6f70ded1bd837ac6f50de91bd0379c6f30de51bc8378c6f10de11bc0377c6ef0ddd)))) else (if page<61 then (if page<58 then (if page<57 then 0x1cb8396c72d0e591cb0395c72b0e551ca8394c72884221ca00fb07270e4d1c98392c7250e491c90391c7230e451c88390c7210e411c8038fc71f0e3d1c7838ec71d0e391c7038dc71b0e351c6838cc7190e311c6038bc7170e2d1c5838ac7150e291c50389c7130e251c48388c7110e211c40387c70f0e1d else 0x3f83a6074b8e960a5c3a5474a04091d263a487488e901d1e3a387468e8c1d163a287448e881d0e3a187428e841d063a087408e801cfe39f873e8e7c1cf639e873c8e781cee39d873a8e741ce639c87388e701cde39b87368e6c1cd639a87348e681cce39987328e641cc6398873083f41cc0397c72f0e5d) else (if page<59 then 0x1daa3b501e80ed31da43b447680ecf1d9c3b347660ecb1d943b247640ec71d8c3b147620ec31d843b047600ebf1d7c3af475e0ebb1d743ae475c0eb71d6c07d475a8eb41d663ac87588eb01d5e3ab87568eac1d563aa87548ea81d4e3a987528ea41d463a887508ea01d3e3a7874e8e9c1ca43a6c74d0e99 else (if page<60 then 0x1e2a3c507898f121e223c407878f0e1e1a3c307858f0a1e123c207838f061e0a3c107818f021e023bfc77f0efd1df83bec77d0ef91df03bdc77b0ef51de83bcc7790ef11de03bbc7770eed1dd83bac7750ee91dd03b9c7730ee51dc83b8c7710ee11dc03b7c76f0edd1db83b6c76d0ed907d23b6076b8ed6 else 0x1eaa3d507a98f521ea23d407a78f4e1e9a3d307a58f4a1e923d207a38f461e8a3d107a18f421e823d0079f8f3e1e7a3cf079d8f3a1e723ce079b8f361e6a3cd07998f321e623cc07978f2e1e5a3cb07958f2a1e523ca07938f261e4a3c907918f221e423c8078f8f1e1e3a3c7078d8f1a1e323c6078b8f16))) else (if page<64 then (if page<62 then 0x1f2a3e507c98f921f223e407c78f8e1f1a3e307c58f8a1f123e207c38f861f0a3e107c18f821f023e007bf8f7e1efa3df07bd8f7a1ef23de07bb8f761eea3dd07b98f721ee23dc07b78f6e1eda3db07b58f6a1ed23da07b38f661eca3d907b18f621ec23d807af8f5e1eba3d707ad8f5a1eb23d607ab8f56 else (if page<63 then 0x1faa3f507e98fd21fa23f407e78fce1f9a3f307e58fca1f923f207e38fc61f8a3f107e18fc21f823f007df8fbe1f7a3ef07dd8fba1f723ee07db8fb61f6a3ed07d98fb21f623ec07d78fae1f5a3eb07d58faa1f523ea07d38fa61f4a3e907d18fa21f423e807cf8f9e1f3a3e707cd8f9a1f323e607cb8f96 else 0x202a4050809901220224040807900e201a4030805900a201240208039006200a40108019002200240007ff8ffe1ffa3ff07fd8ffa1ff23fe07fb8ff61fea3fd07f98ff21fe23fc07f78fee1fda3fb07f58fea1fd23fa07f38fe61fca3f907f18fe21fc23f807ef8fde1fba3f707ed8fda1fb23f607eb8fd6)) else (if page<65 then 0x20aa4150829905220a24140827904e209a4130825904a209241208239046208a411082190422082410081f903e207a40f081d903a207240e081b9036206a40d08199032206240c0817902e205a40b0815902a205240a08139026204a409081190222042408080f901e203a407080d901a2032406080b9016 else (if page<66 then 0x212c425484a109321244244848108f211c4234846108b211442248441087210c4214842108321044204840107f20fc41f483e107b20f441e483c107720ec41d483a107320e441c4838106f20dc41b4836106b20d441a4834106720cc4194832106320c2418082f905e20ba417082d905a20b2416082b9056 else 0x21ac435486a10d321a4434486810cf219c433486610cb2194432486410c7218c431486210c32184430486010bf217c42f485e10bb217442e485c10b7216c42d485a10b3216442c485810af215c42b485610ab215442a485410a7214c429485210a321444284850109f213c427484e109b2134426484c1097))))) else (if page<78 then (if page<72 then (if page<69 then (if page<68 then 0x222e445888a9114222644488889110221e4438886910c221644288849108220e4418882910422064408880910021fe43f887e90fc21f643e887c90f821ee43d887a90f421e643c887890f021de43b887690ec21d643a887490e821ce439887290e421c6438887090e021be437886e90db21b4436486c10d7 else 0x22ac45548aa115322a445448a8114f229c45348a6114b229445248a41147228c45148a21143228413908a09140227e44f889e913c227644e889c9138226e44d889a9134226644c88989130225e44b8896912c225644a88949128224e44988929124224644888909120223e447888e911c2236446888c9118) else (if page<70 then 0x232c46548ca1193232446448c8118f231c46348c6118b231446248c41187230c46148c21183230446048c0117f22fc45f48be117b22f445e48bc117722ec45d48ba117322e445c48b8116f22dc45b48b6116b22d445a48b4116722cc45948b2116322c445848b0115f22bc45748ae115b22b445648ac1157 else (if page<71 then 0x23ae47588ea91d423a647488e891d0239e47388e691cc239647288e491c8238e47188e291c4238647088e091c0237e46f88de91bc237646e88dc91b8236e46d88da91b4236646c88d891b0235e46b88d691ac235646a88d491a8234e46988d291a4234646848d0119f233c46748ce119b233446648cc1197 else 0x242c485490a024d242648489089210241e4838906920c241648289049208240e4818902920424064808900920023fe47f88fe91fc23f647e88fc91f823ee47d88fa91f423e647c88f891f023de47b88f691ec23d647a88f491e823ce47988f291e423c647888f091e023be47788ee91dc23b647688ec91d8))) else (if page<75 then (if page<73 then 0x24ac495492a125324a44944928124f249c4934926124b249449249241247248c4914922124324844904920123f247c48f491e123b247448e491c1237246c48d491a1233246448c4918122f245c48b4916122b245448a49141227244c4894912122324444884910121f243c487490e121b2434486490c1217 else (if page<74 then 0x252c4a5494a129325244a44948128f251c4a34946128b25144a249441287250c4a14942128325044a04940127f24fc49f493e127b24f449e493c127724ec49d493a127324e449c4938126f24dc49b4936126b24d449a4934126724cc4994932126324c44984930125f24bc497492e125b24b4496492c1257 else 0x25ac4b5496a12d325a44b4496812cf259c4b3496612cb25944b2496412c7258c4b1496212c325844b0496012bf257c4af495e12bb25744ae495c12b7256c4ad495a12b325644ac495812af255c4ab495612ab25544aa495412a7254c4a9495212a325444a84950129f253c4a7494e129b25344a6494c1297)) else (if page<76 then 0x262c4c5498a131326244c44988130f261c4c34986130b26144c249841307260c4c14982130326044c0498012ff25fc4bf497e12fb25f44be497c12f725ec4bd497a12f325e44bc497812ef25dc4bb497612eb25d44ba497412e725cc4b9497212e325c44b8497012df25bc4b7496e12db25b44b6496c12d7 else (if page<77 then 0x26ac4d549aa135326a44d449a8134f269c4d349a6134b26944d249a41347268c4d149a2134326844d049a0133f267c4cf499e133b26744ce499c1337266c4cd499a133326644cc4998132f265c4cb4996132b26544ca49941327264c4c94992132326444c84990131f263c4c7498e131b26344c6498c1317 else 0x272c4e549ca139327244e449c8138f271c4e349c6138b27144e249c41387270c4e149c2138327044e049c0137f26fc4df49be137b26f44de49bc137726ec4dd49ba137326e44dc49b8136f26dc4db49b6136b26d44da49b4136726cc4d949b2136326c44d849b0135f26bc4d749ae135b26b44d649ac1357)))) else (if page<84 then (if page<81 then (if page<79 then 0x27ac4f549ea13d327a44f449e813cf279c4f349e613cb27944f249e413c7278c4f149e213c327844f049e013bf277c4ef49de13bb27744ee49dc13b7276c4ed49da13b327644ec49d813af275c4eb49d613ab27544ea49d413a7274c4e949d213a327444e849d0139f273c4e749ce139b27344e649cc1397 else (if page<80 then 0x282e5058a0a941428265048a089410281e5038a06940c28165028a049408280e5018a02940428065008a00940027fe4ff89fe93fc27f64fe89fc93f827ee4fd89fa93f427e64fc89f893f027de4fb89f613eb27d44fa49f413e727cc4f949f213e327c44f849f013df27bc4f749ee13db27b44f649ec13d7 else 0x28ae5158a2a945428a65148a289450289e5138a26944c28965128a249448288e5118a22944428865108a209440287e50f8a1e943c287650e8a1c9438286e50d8a1a9434286650c8a189430285e50b8a16942c285650a8a149428284e5098a12942428465088a109420283e5078a0e941c28365068a0c9418)) else (if page<82 then 0x292e5258a4a949429265248a489490291e5238a46948c29165228a449488290e5218a42948429065208a40948028fe51f8a3e947c28f651e8a3c947828ee51d8a3a947428e651c8a38947028de51b8a36946c28d651a8a34946828ce5198a32946428c65188a30946028be5178a2e945c28b65168a2c9458 else (if page<83 then 0x29ae5358a6a94d429a65348a6894d0299e5338a6694cc29965328a6494c8298e5318a6294c429865308a6094c0297e52f8a5e94bc297652e8a5c94b8296e52d8a5a94b4296652c8a5894b0295e52b8a5694ac295652a8a5494a8294e5298a5294a429465288a5094a0293e5278a4e949c29365268a4c9498 else 0x2a2e5458a8a95142a265448a8895102a1e5438a86950c2a165428a8495082a0e5418a8295042a065408a80950029fe53f8a7e94fc29f653e8a7c94f829ee53d8a7a94f429e653c8a7894f029de53b8a7694ec29d653a8a7494e829ce5398a7294e429c65388a7094e029be5378a6e94dc29b65368a6c94d8))) else (if page<87 then (if page<85 then 0x2aae5558aaa95542aa65548aa895502a9e5538aa6954c2a965528aa495482a8e5518aa295442a865508aa095402a7e54f8a9e953c2a7654e8a9c95382a6e54d8a9a95342a6654c8a9895302a5e54b8a96952c2a5654a8a9495282a4e5498a9295242a465488a9095202a3e5478a8e951c2a365468a8c9518 else (if page<86 then 0x2b2e5658aca95942b265648ac895902b1e5638ac6958c2b165628ac495882b0e5618ac295842b065608ac095802afe55f8abe957c2af655e8abc95782aee55d8aba95742ae655c8ab895702ade55b8ab6956c2ad655a8ab495682ace5598ab295642ac65588ab095602abe5578aae955c2ab65568aac9558 else 0x2bae5758aea95d42ba65748ae895d02b9e5738ae695cc2b965728ae495c82b8e5718ae295c42b865708ae095c02b7e56f8ade95bc2b7656e8adc95b82b6e56d8ada95b42b6656c8ad895b02b5e56b8ad695ac2b5656a8ad495a82b4e5698ad295a42b465688ad095a02b3e5678ace959c2b365668acc9598)) else (if page<88 then 0x2c2e5858b0a96142c265848b0896102c1e5838b06960c2c165828b0496082c0e5818b0296042c065808b0096002bfe57f8afe95fc2bf657e8afc95f82bee57d8afa95f42be657c8af895f02bde57b8af695ec2bd657a8af495e82bce5798af295e42bc65788af095e02bbe5778aee95dc2bb65768aec95d8 else (if page<89 then 0x2cae5958b2a96542ca65948b2896502c9e5938b26964c2c965928b2496482c8e5918b2296442c865908b2096402c7e58f8b1e963c2c7658e8b1c96382c6e58d8b1a96342c6658c8b1896302c5e58b8b16962c2c5658a8b1496282c4e5898b1296242c465888b1096202c3e5878b0e961c2c365868b0c9618 else 0x2cde59b8b36966c2cd659a8b3496682cce5998b3296642cc65988b3096602cbe5978b2e965c2cb65968b2c9658))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5696 : ∀ i : Fin 24, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<5720) : wantedMask i=outRhs i := by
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
  · by_cases hh67 : i<4288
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
      · by_cases hh61 : i<3904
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
        · by_cases hh64 : i<4096
          · by_cases hh62 : i<3968
            · have h := outPg3904 ⟨i-3904,by omega⟩
              rw [show 3904+(i-3904)=i by omega] at h
              exact h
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
            · by_cases hh66 : i<4224
              · have h := outPg4160 ⟨i-4160,by omega⟩
                rw [show 4160+(i-4160)=i by omega] at h
                exact h
              · have h := outPg4224 ⟨i-4224,by omega⟩
                rw [show 4224+(i-4224)=i by omega] at h
                exact h
    · by_cases hh78 : i<4992
      · by_cases hh72 : i<4608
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
        · by_cases hh75 : i<4800
          · by_cases hh73 : i<4672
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
      · by_cases hh84 : i<5376
        · by_cases hh81 : i<5184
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
        · by_cases hh87 : i<5568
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<5744, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank33389) j)) : ∀ i<5720, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  exact U25CarryPilot.exactCore
