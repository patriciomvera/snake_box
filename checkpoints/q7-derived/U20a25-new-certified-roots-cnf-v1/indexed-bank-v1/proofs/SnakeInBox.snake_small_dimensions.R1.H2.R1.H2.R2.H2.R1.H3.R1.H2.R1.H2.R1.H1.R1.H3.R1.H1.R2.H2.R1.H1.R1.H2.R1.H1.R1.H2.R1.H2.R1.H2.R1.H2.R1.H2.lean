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
    let pair : Nat × Nat := if page<90 then (if page<45 then (if page<22 then (if page<11 then (if page<5 then (if page<2 then (if page<1 then (0x19c2f8502bb018004062eea1b02bb166a402010180902070802022a0a09030909032eab028b30027e4f0908100904019d0c40030d0315070217318b3720206a1e070301c0201807040302b301c02019061106022f32ff55018b100807320f090201e01807030e050203c4041c190c050230e002cb20510f0729070302e933b40c022c300f0a07020e0f0c0332dc01c0160a10010e070303c520020518031d0704042a030612040602eb3487290c1001020c08031b02a201d920010f040b080332dc01cf0220040a0907025b33a10401a4040c030306090236ee04350321050336f22d0803041d06030403211403091807032f8d02b449082f29081014090330f948496f09010211080302bd33d2205b39050403b1010803ad04031130050407140d0f1124060401af260a0c1a05042d33cf01800e140d2507053793010603d5010603d1010603cd010603c9010603c5010603c0201008040306010205020034e8010131be018602010183010101e0100807040201f008040341050104b43284380c0228060103ad010503a9010503a038040321050133d001801a030102e9019e2e31e1180809372024190b010c0401d70a07070c041509012eef02ea40019104022eef03aa080f7a05021001d10f0c010209040c090101c020100f040201c0201c030905011001d70a0e10080706080101c02010080705060137a4010232c20102018501025b200183051305020402040300,531) else (0x2f8502bb01af11201f060301c020100304019f2127090f0503080425110709030c03090a0133e5040801c8040201e01008073c0502380102202002021801023001031010020208010233d21c030c0d1c018f070333e5091728030185060333e50642030e7706033c01031c01030c0408030103db2fb103a310542018070230a403e121120e150807021b02bb1601b119100f070332dc507f071b050530fa01b608043607090106080a03260a09080405039b0832080715030507090106010102a101a916320107100313090201b7180828040333fb42025a193018070410570a4f270a0e070433fb01b601073a050501c03807030401c03906100f050601061ad20202061ad102023c0102039d300c032405022ed903b308670403202002021c0102300103101002020c0102380103180103080802020404020101872f34bb0264071110080501cf140d0305018732ff01e0030701a708020e020806042d33d901e003071b028301ce12100107074109023286040834041739070236d7032404280503031c0c102505023484671040392f06033485120807110f060304872f8603b240280504049d2ebc03ee100f071a0719090433df01f8081107050333a54f13291004210702318a018040200404318a0180411f181803050800,475)) else (if page<3 then (0xf0385070f121c050509150a0204b531eb1f241c1c0401170c0a0230b5039533020820030f08010201f72f8502b320600187070233fe07020e040501a708020707020f070301e0100b030401e001100a0438060201d709100f0533060231863b0410018c050301a00f0918040433ef0f07120f083007022f8502b301804020050332b102b121780e0802100f11270b0231b837202069012607023192743b18040432c51b03cd0214100807191f0a0236da0c44030336da0c35030436e605300f1c050201af08093f040331c61b213807180818080301af1138030402a301af1237040401c03008030401c1300707040336f22d08030418060201f008070315050202e933b40c022c030c300a170a0301c304190304019d5b30e672020c2f11070f0a100c0333b62f091728034620080502e933b40c022c161a0f070a0a054601dd1801a61a16020807090f0b0220401f09080f11070432dc01af180f0a11060301af11200110050301c1061910010e060232d05c643e0d0502019f1c44030333af01fc0d375b200604019f300205601f090b0c24060337241b0a0e0c0603019f1c4103040332d001db1012040401e101061c0e1b010205033a03d61a02010c060204b52ebc1c03a90188050302eb308503bf6728050332c202e901bd022605032eef02b33d0183201f06032f8502bb01c0031d170603378a09200304180d04081d0b0603318a01e118060403338d03d8380319010408080231881f1c0445572907080201872d02a52d32a8045c350803378a010603c0042510030c0601071c0d0709031f0a080133a155081311033c09050900,595) else (if page<4 then (0x32a55940241b091803180901039538040612030315080104872eea1c03a90188050231b8019f181804030189018734c8020606171108033001cf12120c30060201e0130c032d05022008781f040332d37128072105043384502047091728070201f92f8503ea0921050301e302a42f8502d80192200a1e080233ac303817141406022f8502b301b7092f05032d33fb01b73018050333ac09760302021107032d33fb01b345040401c137020436a05f210707050332c401e70a08040401f1070106040301b22317030401c126140410050232d5504f1f01390603019f3029030301b501cb318a3e126e19070402d001072d02a5318a01cf0821060301b55b01f72f8502eb018821070401c00120030433b1018e30110405018e320f1217050336de24190a12050302ff30f9310197380504018e322f030432f004b7020504a80f0709040301e32d01f72f850494120507080201c021170106050204872f8503ea0c38050330a1028b3001804f050436f60c142404032d3488713e2e020a070c04140b012f9002f8041f14240f1a13090101b55b01f72f8502eb018146021209012eef02b35d234f08092208020601900a060107010612210a02328a5d030117010207080201db100e01020304070201c00f111f0311060101b11ac6020201b31ac50202328804018303024001023001020801020410020133cd0411076e08100202420a0201b434bd0265020c35010301230b0236da0107038c180206039b142904061e0602019c0b08042a05075b33ae1b027c0f10230204010902180f051000,576) else (0x10038c1c09031904062d090101f730cf018010313706023192740c2f0404030c0903041806032d33a4028408384f010207180a04030c090315050407080a0f080719070204872ee903a728084f060333c6280f06220811070204b52ebb03cf08103f050c2b0901028f021d11020a0229080130a502f16011013e060232f003e707181805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09030714040b0d050301e30d080720050232f003a641071424060331b87a064017050301b7280818040201c11e020401ef010801bd2001b608120807120e090201da071f030403050202021b060401d603050210080719080301c01f0811040302850804032d050403860d0102071206071108070b0231a93001873a0701062408012d33f901df120e050301af1138030401c01f19030430fc0190084f11050430fc01900858040501c03008070321060101b11ab6020201b31ab502024001022d33a901f807213306022d33d901f0080724060220010232a96e0c09040208010204200201038c090309031c2507020c038408020b02151e13090236da28020636fa081904060e1f0701319179261811082107022d01f931866f1c042c251c090230c0743b141d071809014c1b0b024330df7a064021060331850185241802021c0401170a0230a102bb01802f04052f853f02fc2609181907034331d9021c1f061a0a07100a02318a018040200f0503328a0e1808060c171108045c02fd31d9780f0910170a0707091b0d01318a0180370a16221a070133d1611638040201bb140c24040236da2503350318050700,586)))) else (if page<8 then (if page<6 then (0x19f213e030301c0201e030301c030020401e0100e01090501042c040802051d04080101c02010080703060130b630024e304f0504081002120c030201de020e020d0504080210260201c60109060802010d0f0b1024020206120004872eea1c03a9019c0501018701e132f6106c0c0b610801048931e1042d2f0502318601800c131c0502019f2f8502cf026227105c080102ba33bd14532450060133a31812025a18040849090136da150318040236e313090308050207080306031506030180610f0c0305025b2d34a30185080220070333f20c0702071101024809012d2d2e2d3284141101f807031e17780d0235aa07010502041d070233a34c030c1018060202a730ae5710106910070301b52d33d0040194050401e12d33f25a1c090f070201b55b33e7600102250b04440a01018733f20c0709090f0242090101e0100807040301d709100b040341070101e1338440432105021010020218010308040c04090503080802021c01030c01030404020234851011020240060136e308040321050203a4180403113f06012ebb02a7287c0408100f30090231865b20081c1c20070231865b20083d1b060231865b200838061a070202a7318a0180082f07190702318a0180083817050232b20608380801020c080201f92f8502b301804f05032f8502b30180400f083c0701432d32900a1e37213b08012ebb02a728018008100f3005370a0131ef40412536050132d458062208381e35080131b87a060859050201f92f8503b3372a050201f92f8503b337092106025a3195202009180f30080331b87a0640170a060204872f8602e9406901320701038c0c090329050436f2101904062d050700,618) else (if page<7 then (0x1c02018030401e10e0907050d060101e1170705030a0601380102180102300103101002020801023e01031e01030e0208030130e60180402010140507010401013e01021e0102300103101002020e0102380103180103080802020602020133fb42027c30080721080236d1010703930107038b01070387010702ff40201008060107080002de062310050a060233e10e020f120707100b070a0202d21920070413060302e30f0e100b05041009020423050602eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f008060141050101b739020301bb350203082058680808060107120f0b0201c0300807040230030606040201c0300e030301c038020401f0080601210501039930a101f76609070a0711180e0121050504020e081a1401038f040c0c0616060105040609190d0101c0201807040201c020020401cf111e030301c038020401e018060111050102d75028060105040612100a01338c048a020f07050407050e0a011001d0100e010504060a0901020828050418060301c020100f09060600,428) else (0x1e001180605050301d7190f030233060201b623182007180602019c2f8502bb01c00f210603019d5a2eac02bb01c0160a10080301990e01072105056001900f091f1a0f0f080201b7308503f50d290408070c0c0a02019d5a30e7754b160a10050a090b010a290609060516070201c020100f0306060101ac29040803040518080230e60180402010050303d730dd2702601e0809340d140b0233fa290503110715070333f701c31d251005037f05040107141c030405080b0201b828100f3a08670704019f28082104042d31fd018e11411e010925410a0501c020020501c11f10030432ac3050018404090f0f0803080e0a0711050401c10629010e050301c02011040a05060201c0201f030401c030020501e0100f030204060101e0100f0603050134850207070a073f07022d33f901b7280811071f0802018e322117070503018e3217220404018e32201801060f070201c0270a0e04042d33f901af11271107180702080b0010100202180802021e01030e0103060240030120010230100202380103080802023e01030e0103060220030101c0380705090a1807015b33e76001271d040e090102160c0102b201c30c111f05020180780705091006021001e10707090712070130010220200202100102380103180802023e01031e0103060210030101bd12020601c30c111e01090f070800,502))) else (if page<9 then (0x5b34ab0801b8040501c030020501c1010633c6404510052f0605348701b50206019f08062c040534a83501aa110405180703020c0807070333d47a4a030401b93709030401e70a080605050201c030020501c31c110f040401c038020501f0080703021c0601318a0180370c14210602318a7b083d2018060235ab021c29371807060b15040e0c04192603020c050502eb33b5373f0a050632db01913f030707070504180a01318a01800d3339050234880180570a1817060131e628180f11030409030902328a183f0a07110603318a0180600117010215080132d301a70a0e0a073007022ee91d02b2776226060234a6019d1a3a0e050334a6019d1a3a070710070201b501cb2fda01b0300e020827222d19210d0332f004aa0d070907060235f6562a2a18050302b301c020180106060201c0172404110501338d03944f1e120e13070201b22c040e050e060201c0201807030e060101c11e1907140d0601318a01804020180c06022ed802b2018038280504318a01804020190503318a0180570a180b060231b8414010462806031e625f19070519070310570a4f270a0e050b090334a9780a021c172107042d33af01bb250405339e4906018022050501c020020501c11f18030402bf01c3290c07090604018a45181e0513060543380510030407070301b70a3803044601ed01a61129050502b301c0020602cf0408165a1006020e0220190c04517f050c1106060301d90719040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c080700,572) else (if page<10 then (0x18d333f0303300103100808030140010320010304040220581e0206080120100f077d0502400103200402020202040301201f020231e8470204300103610104100f020238010308070109040061480c0305073507420f0f0b02018a01b430e30401bd580f08403f0a0b032d33d901d9020510060401b430e301c101e00e02080741090101e010020501e30d0807040301bd01d60107120906033e090132d20180610f080c060233fe0712030501e010020501e10f0807040301e010090605050201e0100f030401e018020501f0080703023c060132d32603486705023488018037071939060131b80180370c1d30060136d7070f02020c020807122f0b0131c3113f78040233ef0f020735a30e010712050536d70f0a0f080719280801348701bf02080720060201e1170106051b060201af1435030330df039b2908110503019d31a9724e2e0a060330a402a301be0230050402a301c0012f0805032d3294038d07420707070232ff01b808030421060101c0300807031e0601329702a80402019720060232934030080c05022d33a95001a80711100f20090333ae29018827040401b70a2618040301b1102f030435ad7e12070920060f080301af12020501c001300e04030e724f29070509070333df01dd0206348301b9020601a7080623040501af30081107051c080800,494) else (0x10010101fc03040e040101e01e01090b050101fc0309090401040101020b020003860d0102020330300801032119040f24060103af010503aa010503a7010503a20105039f0105039b01050c0222203005040385012120040c0603300403050222060101c0011e020f0f060201b7091f080a0e060236ef1008070811060336ef1008071108060336ef1008071207071f08013192740c052a11071911150a0133ef0f071208071917080230a403e102380710060201c0330507040235af7229091724060336fb0417091b040f07012e2ed802b2770940440a080101f00807030213060236ef180f1107090f0702379c041701020c060236fb1b0a1a04080707012a060903020418060a09000180010132a91d42030210100202180103080840030120023e030120043c0301048220020238082003011e1ab802031e1ab7020340010308021e030102021c030101cb2fa1018801b63a010701970802103002022020020204a2010320100202380810030140010308020e030136cc4d1f0203040d0701083802022020020204a2010362010320180202300103101008090400,414))))) else (if page<16 then (if page<13 then (if page<12 then (0x2d32cf7b08382522070332d16b10086d120603018060100f04040180601c0305018070020601e0100c03030638070134b024036410080102040517210c0103d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a070234b875018b41040436da113c030403982b020536e60c2411040436eb010603ad010603a8010603a5010603a00106039d01060398300c030918060133af02a0071504403b0908030904140d01348401bb0b152411060101c0201c03030e060133fa0920030533fa1a0807051b150702048931e1045c41050331b47e02611b0c060202ea30cf216c1801840c030f161007130509080403030f090610100216020a1c025b651b1014050335ea01072d358d5b045c41060401c13b020401c020020501cf1c02181c050433ca03b301031a050701eb021804140403070334e04d01af2e040401e11b020532d07477110102060302fb5e020702ae01aa1c0218021a0201090a0201c0201f030401fc0303060402048731e304253741080408090101f72f8503b331300707090f090233ad32370722154e040106080b0202ae01817e03043a03d4021a0201090305090101c020100f03020c070036c6010134e3010133b0010132bd010104a6010104a20101049e0101049201010180010160010140010130010124010136b844230301220b0200,490) else (0x18070020601e0100e01050438070103940a2907070121070136e60a290f061b060136e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a190717120801423e601f060b0f0a18090235ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a18060b060101c0201e030432ce01c01d150c010907022f864503c7041a010306080201c03e020501e01e01050408060130b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b06014001021001020420020102a432a3020208180201318a6120105e0913070110300202201010030132880c065d0c06060240010320010304020e03014008080301043c020220200202201c020230010310100202300103100c04030101c020100c030501400103019d3382152904032001031002020d0400018060100c03033e07012d32cf0180610f18060233d1611b0c0402027e6010020d0603018060100c03050302b301dd031d02050302bd60120306028e01801f020a020109380c0a00,411)) else (if page<14 then (0x31c32020018504020c0a6a030231f920018303032eef03aa087b040301c0201f03020c06011731c2202066200b07012eef02ea4009018005022eef038a201178050202a52dfe03a20304318020207104022eef03aa1b030330a302f32f090c0e6e070201c0201f09040220200185030331b11041030531b1210f051c156f070301c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010104a050020160200202101002027e01031e01030e024003010180010320043c03010180010320010310010302080202040438030140010210010202200201019e32a9280f051c160a041d0a01081802011030020208180202201010030140010320010302040c0301200802020404080301202002022d31fd019f411e0109670803201e02021010020230010332ac01c03f0a07110603100103020e020f040030ff01f00f0504384c0614090233a16a060e060502018060100e01053c0701018060100e0109060202b770040a01030607020180600d120404018060100f04040180601e010504380e0800,401) else (if page<15 then (0x33fe071a0f18050302e9019d5b31e61f0918160a070a0330b61801a83f0a0806090f090140010320020e030103db2f8502af5b045c44070201c00f30030533ae29018f2003061b070230a203b240101813060236eb300c030907060240010320040c03012f8603a9043c1236060201d110061830050201e00718032d0502018d33170a1e05022eef0390019a03034001032008020201bd120e0a180503020602020401030201914d030a12020408022f864503c70403080f010303080b0101bd12111f09050601018d33201807050311080030a302da40080199050132af01032eef038a20080189050131e601022f31b9018003012f851a0380081f7a060131ad3f017904012f8501bb01af141d100603318a1c03110c03090418780a012eea1b01bb0196193128017709012eef03aa08137605012eef03aa083e4b05012c01b401f831a60304290713383e0b0101e0100f03023c060101e01f020501f00f0302043806012eef03aa085e2b0501500a2626040202f01b0f0869062a070104872f8603a90961050233a53e5427040132ae01801f081948082008012eef038a10086f0c060301c0300f03021c060130e901d501b7070929060908190a01019e2f85038a100189050230a3038a102069050232a9180a5e04023381107613040201c0300f030301c0350204020a02290a0906023381100183030401c03f020501f00f03020418060130a20390030710041559060a0e0b015b029030cf018d6a501610110908060f03010e210e020e08030d170131e12001850c100500,571) else (0x2001031004020202023c03015b01f730f00180600102250f09021b03d12903032001031008020202060202040438030102bd019d31d53c281f38070201ff060a20040232c51b02ce7c10201030080133c401032e3380061277050233cd010333ae4f02033392023b030333980104329118370303019d2f8603ad022b4006022020020233986702033010020233ae06126e040333fb0104019d32e0020432ca010432914f02047032d63737040334ab070920040101f00f05051e1906024330b70180403f0a071f080140010310021e03011b01db767a0f05043b080240010310041c03012f8502b36120105e060230861b02d8018230180602028a60601f2612060234e90103400103100103019d3397020408783e0908050202060202040418030132a93737090917060136f01802060f091801110e01091509012f850104432eac03ea03032eef03905a030331d9023b03032eef03b3374004021030020230b801c00197030320200202200103101010030132e002ca0709111f48180901370b0232e002ca0709111f48180903350b0233946d13601f03152908026e2f8502bb685820100f110900,425)))) else (if page<19 then (if page<17 then (0x3c0102380802020404020140020215040001872d0187019e2d5b2fce01af490722730c0136da1c09030436e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c0424070132d93303d7280b0617070236e4010534d40105039a37020432fc7d0334040407061b1c0414060236e339030113050203953802020212060236e3010603a5010603a00106039c0106039901060395010603903804060e050234b10e7304030425090b090a0236960a3e050c270a0e0803070801101d0a090510090132ac245c5f081a070107100c0b012ed802b201803f102a0b0701038c0441060e07060236fc1d020633a40287018c1c0216030912030a0201bb061f1d040333af01fc020a14247e031b0102090c0136e339031409070601601f0302041724070301c0201c0303060601018d2a1830040213038c0502160204122b09022d31c2018d6001980708074a090301e32d34c70711480603019f222017070502402817050518060301c02117010605060101be1d021c010207070201c0201807030214070001b434db02010180010133fb02147a040131fe01b04f060a50060104892fd901c91f07020305070f1a19274f0e011b02d1018903031b03d1092004021b02d1019903032e30ff01f00f09384f0703101040030120010310023e110400,502) else (if page<18 then (0x20010302040403012d31aa02d423180601500803201e02023808020201c03e01050c0187060338010318010302060217040036e1010603a20106039f0106039a01060397010603920106038f1806011130060136a136072101190707020180350b350406060236f00906011c030121080135901b7e070708120705019907120f1a07060301804d022f04044001883601051c1e060418600b05018040380601051c070132f11b03d21230070713080132b6018078030312060201804038030401804137030401a907030e2a0706030180403806040401c03b03011105020180403e0305018078020601c0380601050c10070136f02907050207050e080101a320020532e102c901881e040501c1021d1e040361241d031b050336fc010701be0107241d030912050301bd12110f0f01090701038e2316030912010207090101c0201e010504060134c612640a230e10070260019807120f38060332d42501b22107050201c02018030403018e301d1f0204031608000180010131d21603071007080a7209016001010801020440020128010124010135ad7e0711312206011e010110010103e01637090401380802010402060301308601e01c157204150700,447) else (0x1bd120e0a1805011908002f850104432eac038a2001890501328a010231e101022d31df02022eef02f04303022eef03902303022eef01052eac03ad0204018005012ed702f4407f04012f8501b301c017092205790801308a01c02018031606022f8501ba01b91739016f070101b52eef02f210694806012eef03b33d43040102d81318303f41060101e0180703023c060101e0180711040201e01f020501f80703020c3006012eea01ce7c442030012c1a290a0133cd1051030232a7383128040130a303a31708611006013288010431db047c030201f7319f38060e700602308601052fdb01fc156f04022eac02eb48572005060201c0201f0302040601329f035d200402028f31e1102e040531d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f0010201b201cf29071111600701200102080102024002011030020104a82802012d32cf01f8071110202108014331d9066104024040020278010338082003010180010340010308041c030104c0010201c03807019004020180010340010308100202040c1003012e2ed7028b01c03f090810090901200103081808030130a102d82a281009600c050901400404170400,445))) else (if page<20 then (0x1f80106121e0502348101042f33d4019a030320010308010334ef01045b34ed020434c20601800110050230a102d84318081f190f0802020e0202040c30030134c2087803030851271f2805013c0e69030232be0e03773927060132f9033047201b25070132ac01b0103f03020221080133ae06126f040203b2524103024001020820020101ff050d1e12050201f631b2018d02082623070802021e020134a220200180040330bc7001a71a1f1f05050e09300f2010180f0102bd2f6f2f8502ca081801b108023298710b05205717070132c468197915050133ef070f103105025001a807120f0f20070201872d31bc03a6483818070210010235bc03072a071006010830481f07120f070133ac019f020232ef400202083802022f85048a02032eef03bb020402eb504f0303202002022018080301348859104e21200602318a018d330f080a17070202be2e32cb437a160707016001980703152a0603348801b7072318050201804f260a05130602028b01ff03020c110602081801c0030340010320020202028b01ff050c010f0106080133ac30343e040230bc13107d782f291007180930102a0e0208781f23050501358f022e200a1a06020180403f11040330cb042501b84711070702207e0a130d024001032004020233b101b704261703060201c021180204190600,493) else (if page<21 then (0x3c01031c0402027c01033c01031c020203012d01ca31dc610403018040201e0402018931bc206f1005024331dc020431df407d03030180403c0303018060020401c0201c030310200c020e02011b080004b1010101c0201c03040201c03c02010181050136dd0106039e0106039b010603920106038b1c02011130060136dd0105039f0105039a01050396010503920105038f0105038b3c020445038702221c03091808012cd6067a06040101bd0a160a18050201c007160a170105070102831e1e031b03031a08000180010133ac1720030233ac30077004012f31a602a10d0334103308022f33d40370076006012d32cf01f80711014e070101fb0411074805012e2d33e701870402028e2f32f5306f05025a3386405004022d34ce020334817a20030233c60e3248081806022f33f1027304032d32ab01f8035448060332f94d450303180802020233cf019e030332d451020434c6126e030333e7671f030335bf010434e8010433a567070140050120010308023e030101ff030e13040220010308043c03010233cf019e01053b190700,403) else (0x1e01c0309040301e01f020501fc0303060830060101f731b701802404013e02b13c021f023e0309160a01039d0105039801050394010503900105038d010503883c0311040231b60401830e10050131b7186806120c0601328804084f200506012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080230a3039f1b0271050231d03f0505071a060a6809022eac03e0020302f0704d021c050003af0102202002023c01031c0402023e01031e010302020180030120010201fe010908130502040102024002015b34ea04033b05010180601f06030835070110300201338f6007050c0c0402060c290b0101ff041e1a26050101f731b724015b25060101fc0309191f21060140010201fe01020718050301fe01111023050201fc03091821050240200202042002010818020131df403a202005021509071902050e0b06090130fa01802503183f061b0509014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02040301018040201c030501403e02020180601f03060833070220200202600103201e02023285432d020f021b0700,424)))))) else (if page<33 then (if page<27 then (if page<24 then (if page<23 then (0x2fa8018a01c32004170a780801338201be054a040230df65019058280773070130df01f5582807086b070130b201c3242604032f861902b1490710040b080330b201c31d28050a060230c001cf111f05040169080102bb432eac02eb0180050202bb2eef02eb255b42060130df01f558280719203a080101e01e01050438060101e01f020501fe0105040830060101c03e01050c050201c03f020501fe0105040810060134ae03100f040130df01f558286f0b0601039023084f20031e0700018001012d33ad01fc0c03444c070332fb02b1210311303907031c0440030103f0010220010304023e030134af01ff12160402200103040838030120010304100202020e020208083003014001020420020136d703221d031e06012f85028b01c718201113070131ce01bd0a460a47121108011010020101cf102003150c0601202004030134885828086c0403070104ac010201c03f146804020180601f060b050333c20180550b1f0908310802338f601f070a072a07026003031903061a031c090230e201ef5a02019c071107230204190c02038d02420418050236d7251d0e040334c2550b1f09080f030608110b024001032002020233c00180602802063001021d0a003286010231dd01022d31db01800301308601e01c06010d060231a24206081006060870090131ca2018070e036c070101e01c03030638060101e01c03030e301c0700,519) else (0x35b03b450a30050535af010734b07d0207359815019b20030606030180403f05040401807f020601c03f0302040503028a606045030806022d34e93f0838018006042f85028b01c00305019d31910180403f0a060335aa083801800505060301c03f0604040332e15201ff050c313942040107100c010180403f0504090f0701019d319101804044040c0c080132d40180180711102f070230851c02d85b5718060201c10e3005050e09070132ac0180403f090809070801308501f601f1182711070504200a00018001013281080872040132c51c02cc01934c05015b33c5086d040335d81e384704031e0240030120010302043c0301200103020838030120010302100202040c0202080830030135ad01930a202205013e022003012d31ab727e0f090731012f01090f290e0234e8437e0a080d060335ad01850e0a231f060135f7661f1a0605020204020235b2024037031c23031c09014001030208020235ab027c040b0a0623080335ad01840c171907060201ff021606260418070136da22020501091b1d030913070132ee10317f050c060235af019b200a07110601400103021002021b01cd01ff0c270e0f07020808100301328c084f030320200203010180601f090906290702019d3191018040480810011f090032b201023287010217328501800301338201bd06241a7f1e0700,500)) else (if page<25 then (0x32b80908460402404002022f850104432eac03ea030330a3039a084804032eef03bb020432880c2f030320202003010180010340021e0301018001034004020202021c03010180010340081803010180010340100202020e0202040c0202080810030133ae220e560c020b21080002860180600f10063b070101b5328d01800f401107203909015f30700504030180601f030204380701018732f304180a08027c08020180601f03020c060201eb01e01f060b05020180601f030605030180601f05040401807f020601e01f0302040806020180601f05050706020180601f0309053007010180601f060b01022d080101b543319742021c1f1108032d33e9601f030e0729080132ac01804708302106010180400b34031e060135ec10102638051c070135f760031c060b12070301b55b33e7600324100b031b0a0132ac01c708300302021a0801318a6f20022f20060232ac018047083505030180403f03020418070134881b023c5f200a070233b301ff21213610300505090202bf338b21101109050917350401170d0135f7630c10061d030a11090132e102c908018841050230e60180063d0419060235af3c47381105020180403f030401c7041c18030e060230a1028b018017026606040180470830050c060235aa01072d34e93f081801a0060430a1028b01c003052ed7028b655b040535af3c403f040432ee1031601f09060334b8757c3f03060810200900,529) else (if page<26 then (0x404020140020225040037040c04080703020c640a0136de0d07030403941503180425060135ba044045040436da0c09030434e04d0190030536e3010603a4010603a00106039d010603990106039501060390080403210502039d0403101120060136d703110403101918080101b532c601801805190e2a03130a0136fe041904060e0601338d03ca0711132c06022d31ba5a038d0708092718090202cd3e0503300a0e070201af12020534a9087811040501b70a020501c00130070705060101c030080703022407000180010101f83197053d027b060132b801037131b1086f04016a010132b80103432eac03b3370402712dfe03bb0303328a082f030231e40718050c2d060231f0054a0a264006010180010320023e0301018001032001032f8501cd01ff140a04060202023c030101800103432ead01b201f807380603200802020206020204043803010180010320100202020e0202040c020208083003014331d9025b04022eef01052eac02f04303032eef039023030332b206020332860104329c020457040232b20e0203328a01042eef03b3084f20210600,414) else (0x32a96e0c030301c0300f0302042807000180010103f05002013c1a9802023c1a970202100102080102024002012020020101fe0118092017060140400202780103380810030104b401020180010340010308040c0301041ad00202041acf0202400102100102300802020208020132c601c027130505013b1a9602043d1a95043c040201ff050d0f2f050230100202300e0202380802023801030801030801f702051a08180807060a02019d329b7c0e03020601030b01212001270700432ce70180030136e1050a180623060136e1010603a20106039e0106039b010603970106038f0806012120060133ac0a1e0852180601018043350601110601339301c11b011b070603018040380601050c070101c0032d0807032607000180010150010135af7c1546040108010204400201202002011801011401010e010132936e0c090401400102380102040802013c0102380804250400,342)))) else (if page<30 then (if page<28 then (0x3293010201b430a302f5022c05027132a3020430a3039d020433b40c02040180050101b431c401e70502041607056c0a0133bb010332cf40020332ff1020030231ac01c03f03021c0f690801339001c00f210f0366070133c6010332a91d020232a020020330c101f007080663060131c401c335030431ab01cf2911040532ec030c0c092004080a1e600b0131c401b70c240a300602338407090f290f0a070231c401f1070c1c05033288380401050203190c015f0b0133c6225e030132ff10020333ad070946040233c601033398010332a901030390133d03021d20430301329010043d04033290102021093f060101f0080703040602060103023c07015a33a026182f1029070101f0080721040201f00f020501f807020506080103021c20070132fa310a1307045819080132911868030201b430a103950d0c045918080131fa1076030232ec3f05050710010302134c130c0131fa10100265050233c6224c030232a93d31030233b209710612050133ad0704057b050233b80e720e040132cf301001830402339701046f32aa20590605012f31e030100185050232d201042f32a5047c04022f3290102065050233b4040e720a050232ff0105713290020532d13010018304037132a97a03033381102063040333c66e0c0204280600,480) else (if page<29 then (0x33ef070f0207050332d101f80712060731070134af020c640707020612090235a3070708040e2f070135e301032d35b8020302be32f4020431d9018f020334a8080187030310010308010301e334dd02043485010433d7018601200402021e0202041c020236d30c20030101e334d7060103021c1f080102e8308803ee08102006022d33a901f807051c171808014001020810020133cb04086a061018200f09012d33a901f80721050301f807120f21050201f80106210f12060234a57e07070c25060334a57e0721040435a307070812170a0702020e020101803d1229070509070133b55a020233fb010333cd010333ae4f0203019d2f8603bb1f4005020838020233eb4002033010020233ae30500f0402019d32e0020432914f37030302fa2130030333de4f07090402300808030130a402a301af0f2119060236d70106038d01065001a8071230050336a03707142e05035001af1206200a070708014330e570503807051b1424120b02400103100206030140010310040429040035b1102001a10401018731fa10030233ab0104019d329007090189050133c4010232d40102019d01032d32a90180280400,431) else (0x301002022c1ad802052c1ad73e020e05020c0402015b01b531c43801800a2e080a0224030f3e030f01022d02002fb30390018f030132d001022d32a5020245328f01800301030c0c0920020a0222025e0b0101f00c030938050101f00c0321040201f00f020401fc030918200501019d3290040183040232857502050e0501019d3390020432fa02080b040132857c040a0401329118373709050601349001020187338d02027131e030100183050201cb2ed803ad70040201b430a302f210306b060232cf4020630402038a20083e2d0502318001c03f0505170f5112090234b20103019d339702033381010333e351020332910180060c040271329b02043285010433870501800303319801f20d10080a51080802019d3191018040490702022c09000180010135b2721d03025b34b377030334bd026b1004022d35b0020331d90187020334dd018202030808020233a75e020333f6010433d777020401b633a54f0f040334d8010433fe010435b20187020435b1010534a9018601070140060110010308023e030131d9018708033d050110010308043c030101b432bb0718040301b432c20810040332ee103057090731290800,438))) else (if page<31 then (0x35aa080801b0040335ad010634881b023c7f05034330b701a2021c3f0603018041023c04032f85028b01c01f200a060201b50c1e250507300700018001010e024003013c0101100103020838030110010302200202081820030101f00c03211d050101fe010509131d1207013001023e021003010c010101fe0126020818060240010302080803010801f60105021a081808070a013e010201fe01051c2d050236e10e0121150502301002020e022f03003390010232d301024332d102024332cf0180030132bf0e28200a18060232d83107070907050d59090101f00e010938050101f00e0121040201f00f020401fe01091820050132be02087d0c0501338a010432c901044532c70878040201c03e010504082e070033d4010131bc3e02019204010180010131ba021e7404020c044003013e010132c21402021001030408380301100103042002020818200301020604680402400102300102041002010e010132c9018002022f976e01b60a460a660a0909013c042d0300,378) else (if page<32 then (0x35a406030507012b0d0801018001034004020202020c03011001ec030a03340b070133c43737030235b2081632301e200702019d32a967030333c6184f030332ca010433c6010532911837300709060101800103400808030134a220204838050334a218270504010e0504192f170a06310f0001f00f03020438060101ff0603073105015b33b301f00708050433b301f00906031e060201f00f03021c050201f00f061b04022d33b101f001020c06040192020b0109050301f00f0306040301f00f05030401ff030204040332f37c010e070218070201f00f0505040301f10608090117060235af7c0f090315060232c502e802027a0f090810200a0135ad7e0f030535ad01850809040432ee080188070218011f080135af7c0f09040435a3010d01070218070301f00f09031503060235aa08187022050301f0030c031f021d070101f00f0622040231ff01f00f031e050333b301f00e01051c07070201f00f090318041907011b01db762b4f0f030621090231ff01f00f070218030617090132a2100246040201811e213f04022f8501db3001cf060a20070201ff030607110f060202e833f60810040401ff060a030401ff050407180811070132f10e224e220e1207022f85028b01c01f20030e0701019e30b208565f0625160911063f050c0e012f86028a019f08191f29070235ad023c7f040430e201a404183f0504048931e1045c20030607021c028a01c12e1305040180403f0302040602019e3190680f290713064503080b0132e15201ff212136103a07300a00,570) else (0x1c1370721210502780103380802020404020103df010303da010303d6010303d3010303cf010303cb040333040036d703041e040436d70107038c030919040403ad010536da1e04030436d822021d03090601452d99067a0605012d33eb01800d02200e3b07090201804f20090601053208000180010133be02047704012fa002ba3505050e096f08012ee902e73f18040531da350a0e090712560801019c32904f030233c4010330a103a3020333ae1837030230a302f04b030330a303902b1f04023592051a0302019d018831b0030431fa1710101840060110023e03011004020202023c03011008020202060202040438030102bd019d31e94f2810300701019d2f8603bb1f162a060102d231da350505174827080110200202021e0202041c02020818020201d301fe0108100a0620080101ea01807f0603081f07012fa002ba35030205175f0802404002023392023b030333983702032f8a02c93014330503019d2f8603bb1f0403019d32b81018040332a9180a1504031030020231f201d429020c0c24070234ac3505051748060334a240020535aa1030482117100701018001034001030e161a020e310600,433))))) else (if page<39 then (if page<36 then (if page<34 then (0x19d329704018004017132c30408780501338a010433b404080276050101c0380601050c70070132f91b1e0a071063070101c335060121050201c0380601051c060231b601c3390212050301b706380a040401c0380711040301c03e020601f80601050c050302bb0e31030601c83b0707070310070231b601f51209040431b601f51506010f060201941c01c0220111080305600a0131b601c03828015f060102e70601070703100703101a070707030d070408102b07110607030e520a0101c0380601052b060201c03b03011c14060201a33f070710050331b601f80303120d060302b803152a040501cb380717040432f94302063c01071e21070704053f070304090712070201b718260a040401b718290601210f070201c0380728080502182006010512011107090201c038072e040301b706420826020602101a070e040531a501b13708101106032e2101fc030702151906040401090107080805090151150101b52d31a402a4400a070721010e02410d0102ea30a12e02a51002010f0f1701060a0908120c3a120171329b02033387054b35040133c806061b211110362a090133f501fe01050c1016061c280a0101f807020401fe011110200501338b120e11070a5f070202b13f03070406010d1806130505070a10560b0207112703020507072209030a35030205051219470a0a01712fb203957c04360600018001014201014001010a010101a5010240010204080201060101404004330400,544) else (if page<35 then (0x39807051a02041d07015b32cf01f80708171107022d33a901f803052f33a9019202640721070333d473071110050301ff050d0f0f12060132d425550657050235ad01850e2a04022d33a50601f9060813070301fe010e0a091d06022f85028b01c31c041c060201fe010e0a0c1a06022d33a901ff0819050334a20f31480f05040199070701071206035c2d33a901807818060434a2404803052d33a901f80711050433d801857a0809050435a3010733ab01f8070f04050199070708040533ab01ff08070210060334a57e07130e050301e332cf018078180e0217080234ad01807e15141606023485018006731e0c14070235a3070f120f050301ff081a0e080a06017132f24c0302400103083802023e0208030134e8437e06040501fe0105090a2906025c32c9018606730e0310080301fe010e0a0920060235aa2020500a0c1d070201fe01110d0a19060201fe011117081107070135aa1030481e1d020508012f33a3020196026401020c090335901b027c0e0136070201ff020c0a2c050235aa4048030436d701061e2005025c33c6211f51171e070204010235a4020b0135050336d703041e1f01040701400102080102780602030101b533a97710040534a20f013069050334a21030571220060201805f100c030137070004b1010133b601023388010232cb01024332c902024332c70202019d329b0180360400,512) else (0x2e2d34a20304018733c82020018a050103af01023808020201e107110707021a07080206020180030140010308047c030102a3140d21070772070140010308100202040c700301029c07050c310707056d09013801c0071110170a0710690a013801c70513200505071007620b0140010308010302200202041c02021010600301348d402056040233a538020332fc5110030332fc5a0706540501029f06012e1207071b07090202a620202906015007012f33c60e02304842070101b633c906067b050201b72d33e810560503060240030134b30f0840040434b3171030191633070132f102047818050235ad027c07040335ad018104113105010801030210020201f807050c013006012d35a4060807042f070132f102041e01710829080135aa01062d34b1771030050435aa202048040335ad01062d34b17a027c07060301f902042104022d35a4060819050234ab086521040334ab087016040334b370020533a73d0b070f12060201f801061110050201f80711010f05025b33cf0f202029161008035b32cf01f807110e02210801080103022002021010020201f80711070a050201f8030421040301f807111001200601368036110b1f050134b201802202490b0c1c0803039803041f02041d370800,468))) else (if page<37 then (0x1d001fc020141050101807c03030301807e020401fc020121040201807f06081320060101b432ca02022013060101eb0201fa020109082b080235af027a0212060a0219070a0133ac01043381067a030232fb4071060401019d329b096c02053a07000180010171329b0e2f4005013c010135aa08385632050108100202020e30030108200202021e20030140400202380802010180020603010439020035af7c07030e050201f80703020c050201f807060b30050132fe20044d07142d07012c5b32cf01f80711060434c907050c04045a34c9020733ef070f02070722070130d002b118394f050334a20e032f4821060201f80703021c050201f807061b040230fd02b11809060188060330fd02b1180f790f060335a3010608040435a30703050705035b30fd02b11801910612070201f80705030401ff03020c040301ff060b030333ab01f8070a07050302b11801880f0210060201f807050d040332fa01f807080a050301d201ff050c010f060235a3070807040e060201ff030e030d05022c5b32cf01f804065b32cf7a027c071107045a34c9070f020e060334c90711010d0220070101f807050c111f060101f807030e13050201f80711070c1d06010199070f0304019907070801200602019d07030c12050301f807140d0f11060134a20f0e03206917090801010605060709061a06380a00,504) else (if page<38 then (0x31ae01c03e0101820501018001015a3291041040050104023e0301380101020e3003015b31d902c90188030c2d070132df02ce0183030e2b0601404002023c010202ea32ee02018b022e040701018001034002023d04002f33ff0184067203030e080235af7c06030401fc0303060830060101fc0303090c29060101fc0303011d050201fc03030618050201fc0309030401ff03060810050201fc030c0c0920060101fc01020918011f070135af01910f0719050136d701020702191d023c0900348301012f850102432eac049003012eef02f001a003010180010132cf301076040130a301042eac03ad026104012eef02ea40105605017132c650030131b001d9070907030c0a4c09017c0402027e0103020240030130010135d52020460b062f070102bb2eef02eb0180040231d702f240392505010401030220020232e102ca20081c0c1007110107071e0d0231b2018d02082606060201fc03041d012006014c031110010b010209090a015b34bf65020c070128080201fe011110031a0607016a02140504013c01023e0204030101b331ab72027c0f103131021c230c0201fe0102071820060204872d31b6043d25060301fe011110031d0307010201015b30fd02c92071171b02013b0a00338901022d338702022d338501800301019d329002080b11613a0800,491) else (0x2f6f32af0303019d5a2fdd01f908050202a42619070a15060302a5251905020a100502590a0101f72fb70284040f0904055709012e338f0818040230f301f9261907050501993f050202180f5108011001b0102f06031018080233ae18100850050132ec30140c0718034e08015d01c0112e09081016080207029d071f19071a0f074a0a0131ad01d00a0e040501d0030e030601c02619070307070306090308261206040518070201b40101f62ecf019001cf290711090201e80306081007030e480901061220112a460601019d2fd502023801c003041f021e020711263a10013c0e3138040132a7102831040101ff030204083006013291552b030101ff03020418050201ff03020c040301ff03060810200601039a0206010508040408040a02056502144005000180010132e15201f807141c1278080102043c030103f001020404380301040c0202080830030133ad01fe061329430603041c0202081820030130a103a20266040240400202023e023f0400592dd90180030101fe01050408050201fe010c0530050135ca02401f15050201fe01090b2d0501018832b301f00e01091b0419360a0401fe01050418050201fe01050c040301fe0109030401ff0207030401ff05040810050201fe0114030335ad7d080e040335ad01880b0d20050101fe0109080d061d07010601f8010612050406080a09061a060101fe0111150219060101fe01090510050301fe01090f0612060201fe01020f130c113e0800,547)))) else (if page<42 then (if page<40 then (0x389030b0602040a070201ff040d0709050201ff030613051b060101ff0c0c0a040201ff110704061a060134d00f020707190601019c2ee90386202048060235af7d0c1208180601318a01800806320502318a6f20022f050234a70c700721050201fb04031e040233ab01f807080217060201b533a97c018304045c32fc0185730705042d33a901f9030533d801857406040435ab027e051105032d33a901f8070a071007020199070f02020e060234a77c07070e0c17070101ff05030911050201a00f02070a16060103880c11030d13060135af01891214040201fc030903150f0c070132f301831020040234a2110f2060050333d8510193041805022c5b32cf01ff1107071108022f8502b301800e3205035c2d32cf019202640711100f0a0201f708061b0708060133ef070f02101106410800048a0101338301022d338102022f32ff0202019d3291020231fb0180020131b7057b030133ac067a030101c03f020601df200302040870070131fb146c03013c0e020232fd4008690401030306082b0306070301c03f030204050301fd0f3005020218070201c03f030e0403030603052b05052d3001c00f0504270908042f30ff01c044040501c03f05030501ff030204040402a42619070208060306051c170a050426019a261907030710080202ce041e1a18050301fd3f0502110960070101c03f060308155b070102d3328f100810050233cb0859400400,528) else (if page<41 then (0x10100202100802027c01031c01030c0408030101800206030133f006020d1011060210100202100c020218010308080202180103080103040404030101d127020301e010080403050120010310010308020245040007071a0f1907051d4309014401801c100f03061c100f090b01018060100c030306070101e01008070302440700038a0180020140027e03014004020202027c030140080202020678030140100202020e0202040c0202080870030140200202021e0202041c0202081802021010600301140d021518101246080101b534a50477040233d410644004015b34b60864023e060135b2185f04040202023c030102060202040438030131d240330233050134a50477100402020e0202040c0202080802025b2d33e0450183030507022d35aa03020330060135b2047515040235af01830e03022ff602cf7c0c0905022fd9029010203710062a080135d80677200402021e0202041c020208180202101020030101fc03030618050201fc030908101b410700,376) else (0x3395010401b53393020432f41f0140040201b5339301053b050233a1063c1e51050131a50401d10b10123e400801338701e20e223f050132f91b2103031b10113f040235b70a4031040232f91b322e0402338c0802043393014021300501338d02ab094031060807025c34af0a403905030f403106020622070101f0080703040602060103021c0701368b0728070919060102be30cf02ab1b27070310080610220e0d0101e0180703040612060103020c070131fe01e0030d50012610090901338620403906050132b601e0031c03063c0702018a308d02d0072a10050a0306013b0c0233fc054039040301e0100f030204480700018001011001020801020220020104a0180201200102080102021002016020020270010310100202100802027e0208030101800103200103100404030110100202100e020218010308080202180103080103020602470400018060100e010504460800018001012d31f102bc0324293b24080134b9063107440502100102080102042002010b040c041105012001020801020410020160200202701008450400,405))) else (if page<43 then (0x5a01b430e75d01e718400702019d31d9503f04025b01b333c6221d05022d35a8020331e1771003022d35b0020334dd0182020334bd0273030336823702030808020201e333d70186030333f60f0203038c0708030333fe010433cf010532f50187020435b101050393010534a906018001070120070110010308021e030110010308041c030101f708060a18050130fc02d813483f05021010020231d101fb0735095706031808020233d1010401e333cf019e030333d4130186030334d001045b34ce1f030335bf010434e801045b34e60204348e010433cf019707030333e76719060110060101f80712060a050220010308020e03013680361c0d040120010308040c03011b02d10189030330891b5101f94050200702081802021b02d10199030310100202100103080808030120010310020603012001031004020202020449040032f4180701019105015b3587020233d2010233a701022f33a50180030133a106122a6f050101b530bd02c74061480600,372) else (if page<44 then (0x5b34a70c76011d0f070120010304020e03012001030408080301600103041c020210100202700103100103040c0403012001031002024d0400181b02cc0201b10501181b02d101ae040133fa010233d101022d33cf0180030130b71b02d129087d06012d31cf01e0100c06060301e0100c03030678070101e00b060b0309294f080131fa0201de100216270c4509012d31cf4001a01c0606181c440a0101e0100c03033e060231d101cf110b17013d070202850808080403053c080231fa0201de10021606030201de10020d050401e0100c0309050301e0100f030501e01c020601f00c0303063806022d34a30f05100f030119240a0202af0c0a0c03091f1940090102c5080403053d060201e0100f09393f06013201ae0b070d031009160a02083b0d0101ad100f04433a0601181b03d10302180386662e040132c51b02ce018c02081b070101f00c03091805011802ec019a1404011b03cc08160213060101e01c0303060806012d33ba100183040233fa010433cd027e024c050001800101181b02d1018d22050120010120010204010202100201602004030101f00c03030160200202700103101002020c0202030101f00e020201fc02014b04000180490200,451) else (0x1e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e01050478070101e0100e01053c060231a902af100414050331f801e0100e0a050301e0100e0109050301ed060c0207050301e0100f030501e01e020601f00e0105043806020f03060a0e01051a08030e09071101091622080202ab0e0a080f050418200902010e091801051a1111090202a6100e06040705042810400b0101cf0e10110144060202bf080601073d3d070131cf01e01e06013806030f050119100f0a070201f00e01054102060233bc06110416100f0901390a01020c090a0f024738080101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e0301200103100103040878030101cb04111c030947070120010310010304400202083840030101e0100b04033e3b07012e52020201ad4f032e04010c04200301100103040818030135af7c0609101406016001031010020233af01fc0f0c295b06031c04104d0400,413))))))) else (if page<67 then (if page<56 then (if page<50 then (if page<47 then (if page<46 then (0x2f33d4019d0302349901850202349e010433f301042f33f1027e04022f319702b10d0102070702070f43300d0201e134e40f0302329401e01f0908032d013f0a0a0235c6010334ef01035b34ed020303a6010403a30104039e0104039b010403970104039301041804026218050333e701800604025406000180010130b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a30467030233f83e2f0302602002021b02d10189030331d501e0100f4101160703101010030104a001020180010320020e0301181b03d11d0402018001032004020202020c0301018001032008020202060202040408030101d7181003020351070001f00f030204050201f00f06031805010180601f0302040850080003af0102101002020e020180030120010310047c030120010310010302087803012001030240020201bd23100e0140060101d7190f413705010e0220030110010302081803011010104f0400,363) else (0x2004020202020403015b33e7671f040234d001045b34ce020433f61807015905002d2ec5018003012f8602b277103905012d5b34a22068040b12080101f807030e1005012f2ec1047c040232f3710b071d045807000180010106022003011c01d201f906051d06011c0101080103021010030135ad7e06010b0d0a07011801021e020803010401011e0102180802020602570300349c01022d33f302022d33f10180030135cd69020235c838020335e818361c040101e333cf01800303028f33d279040e14060101f806011110050132f37c150a0b050134cc1c040756050001800101080102042002011e0101101002011801021c04080301060101018219d60209018219d52002085806021e09021c010233c801890d120402180802020404020102550200349e01022d33f502022d33f3018003012d33e8086124050104030b0103120601039c0105039801050394010503910105038d01050388040311100501359c01022d34f102540400,365)) else (if page<48 then (0x1fe01050408105e07000180010104021e0301040802020206180301181b02d1018d040204100202020e02020808100301602002022d01f931e1280305090b0803041c0403011c03eb02020180010320010301f92f8503ce1c04032eea1b03cc051902025d080032e102c9087f0618060135af7c06030301fc03030e10050135af7c150f5c05002d34ee02012f850102432eac03f00301018001012eef039060030130a302da40084e05012eef01042eac03ad024104012f33ce20403e05017c040202020220030118010135af7c0f0c0a05011c01021e020403011e01021c04020202025b0300349d01022d349b02022d34990180030101d001fc020401807c02012105012f35831e621e0501349501042f3493067a065a06000180010108021e03010804020202021c030108100202020e0202040c10030101b52eef03833037050260200202348101042f33d47a030301b52eef03b31f040308180803010180010320020603011c03ed020201800404590400,372) else (if page<49 then (0x338f010234af010333d4130180030101e01f0302040870070133ef01045b33ed0110690501039159020101e01f03020438060201e01f03020c050301e01f0306040401e01f05030501ff030204040401e01f0603083006020705050806052407021404060b07082140080131e901e01f09040430013f09010201fd050705020529023e0a0102ad0c130903080c24080201e01f090b042903070231e901e01f09083001023d090101e01f060338050301ff0603083005030196019a0e1104050b07050196019a0e1107020803080546019a1f07020902131a050a0201e01f0306083306030603040a0707020404181b023b0d0133ef01045b33ed0140390501338c0818062238060102a80e1109040430093709011503020401070a260a360a0101e01f0903082d0f31080101a91f060b33112c070131e920281001971009201803040e2b0d010703090804291807021f0302043807030e080230cb043d01e0030b1608140e091102020303062812011f0908010e0a181808025b33ca2304120c180712090201a001901f090f19100f08035001901f090f1913020a0a0a021f050c010e0a17011107270b0134c20103135a26030130fc02d3186804023395016118040134c2010333e76d020234f0066703025a1313030132eb0e3249040301ff030204081006015a1b0b030135a90f314908060a0701045a1c030435ca6e080402046007000180010102041c0301040418030102100202080810030160200202021e025f0400,550) else (0x2d34bf02022d34bd018003012d34b640310a0e0601339e427d06040135e601022d35bd02022d35bb020234dd010333d4018d020234bd01042f34bb027e040231d9018012030234df01033485010333d4018902035b34bf7a030333ce1f01402f050334ba40310e040335b1010403a6010403a20104039f0104039b010403970104039301040c02720804035d34b10c740604026408000386010202ea0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c02020808700301023e0202043c02020838020210304003012d018834a5047720060102021c030135ab027b08040202060202040418030103b20103280102071216030203b2190f0302020e0202040c02020808100301048931e1043d0403028e33ac04402d150a070108650a17096106001c03ea020134c00102349701022d3495020233e901025b33e70180600400,340)))) else (if page<53 then (if page<51 then (0x18833d5020180040235910104358310400303358310053b0403359301055d34b8202039050234a9087803035d31f102be0940050434b720203108050234b1092057040334b109710602066a07000180010108020e03010804020202020c030133cf050182030232fa2b5703020808080301100206030110040202020204030133d70277030333a74f0f030201e333cf018707016906006f2ee50202592ee3018068040001b733d4018c03010180010106021003010c010133d90180020234a90878080905010801020e020803010401010e01020808020206026703005935bb020101e333d4018d030134e601022d34bd02022d34bb018003015b34b2082063050134ab7d060f04012d32ab01ff101117500407090103ac31d901800e040235aa040b046605000180010101e333de4031130501080102041002010e01012d31ab01f00f0a0631331009020801020c040803010601016f19e802077119e7086806020e07020c010208080202040402010265020034e80180640300,379) else (if page<52 then (0x1b633cf018003023585067a030232cd02b00e0a0707041e400902338101fc0608064f210406720a000180010132f6204028040135ad01042d35ab027b10050102020c030132ad18039a4b080502020602020404087104002d34e102022d34df02025b010334b301025b34b1020201e333d7018003015b34ba40390401028e31c401e7180534060132eb0e12204908060101b732eb404906027007000180010102040c0301040408030101b333d40240160502020e026f04000180010104020e0301040802020206080301040c0403011002026d04003694010135e301013481010133d30101019d32e6020132d001010188010135aa200472040133d010205e04017132a30241040133e3010232c620020133e8010204b431f01b0301100101080101040101026b02002d35e702012d35e502012d35e302015935b7020131d101f80e1802200f310e090134b10106018934af09403106080701358a010334e101032f34df02032f34dd02032d358b0204018934af020180066a0600,380) else (0x18319d504027c0406017c01030202027b040001fc020121600501181b02ff52040101fc020141040201fc03020401fe01212040050102ff330d103505011b6b01e01f050438131309011b01b201bf110f0a100f0a0d7a0b00018001011c03c908030102020479040035b00102358701022d358502022f3583020234ab0102018934a90180030101b633cf067a040101e3319702b00a020339070233b2010632ab010631cf01f80d1b040332a601fd0c031920060232822901f80a1c02021e40090134a60a031817090c34080134a30e1a0f12070721080234ff0d124107030e10080134ff0d12291807050d0f780a00018001010206027704000180010134fe10304c04012f358306750805010402060301040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135d9010135ad010134ff010134d6010101e301025b01022d34d4020133fc010101800101018933e17303012e35a2670301349e01032f33f10261040103dd2ed803914604010801010401010273020001e134d50201358d01022d358b018003012f3583018006720500,417))) else (if page<54 then (0x33e6010133b8010101d719020401e0100807040201e0100e030301f008060141050101c0300807040201c038060121050103821502013f05050710010613080101c0201807040201c0201e030301c038020401e0180603033506030111050102e8191003031c110803052d34da120707090f070201e9070907080b060102f9080703020c08070202df100e0109060a070101c020100f040201c0201e0109050131be010203a7010203a30102039f0102039b010203970102039304020101c020100f040201c02018030301c030020401e010080703050102d81a0f110807090f090201860b00018001012d35ab066d0a0181060030810180020131d302040539040e2808012d34a6211b2808100180080001807f020035ad01022d35ab01807e040001800101181b02ff4d040201ff413b027d050035af01022d35ad0180030133af01fc0d261140060133af01fc0d024431060133af01fc0d1244210601338702a40d261f131f0701338f029c0d262d07030e0c090135d8010435ab027e03025b31cf01f807110e02203a027c0b000384010202ec010202cf0102020202022d35ab020101800501024040030101cb04021f0c03033e110901018119d604027c047b0700,452) else (if page<55 then (0x31a701e0100803050401e0100206328101e702050209020441090231a701e0100b04033e07025f010a019907070a100f1130080231f3018801b61a0807110704018801b60a1f020f0f070301c0032e03045001a807210f1206045001af110709170a0e08030106120f280504319601e7040d040401910e0121160a06040f01a0073a04052d32fb020732a101c03003050199072120040531c401c02e020807060301f10703042105020804030d090204251c09020a350505070709011709022202af11010f3f060302c9010702bd01071001b010210e050402d92107071005035b32af019f1f3a050402ac0718023805042f8501b301c01721050401cf0108019f1802201805045b32af01b707231706041001c0020701a618022804063e010701d80a02070607070907050301c0380205121709060106060301d70a1a0404030703021a040803020c0e021e1a070502d7021e0218050211080207070a100f121e070420010707050b060401e11707050c05022eea1b516a018f1030111f090301af121f03052f8501bb019f2404062f8501bb01c0031d0505018d0401cb040d100f070302ca4603071001030b0803308d02d70a201005050a01b60a20030d060502ca0a160a0709050a08032817030707100708080301a71a0906330504029f380705041808050909020f05050f08071b08080806080c0212200601060b060302b61e122104045602eb0e010910080608027901c02e0208071f020101870a00,544) else (0x2e120070305308a01c0200804030907080302ca3f0703071106070301d70a1a04040302ca46030711030307031a1f05010805021001d010080a0706032e070a02038902030517030403050a0a0138010201c03806010523060220200202180102300103101002020801023e010301c03f05042505031e0103319601f008071805030e0208030101bd031d0a18050301c0200717011106020b029d07050c140e0a04060c02080e0e020e2306070b05021e19071308050201af181910040401c02007090f0503200b05070305030708013801a81b04050330070301c020020501af18191004041c140c0309040f070302890830070805050701040101019f291108071f060202c9100f110807100f080207090f1907090f07080222070818090f030403090102b30806015e05023e0102221ab60203221ab50203202002021e0102300103101002020e01022d1ac602042f1ac5040c0402380103180103080802020602020101a004030a100f060301b4030a1004052f01b1040c010e060301b7010801a70a040c040b06030401dc040c010608070331de0198110e0a05042d2f2d31ff01e010060502be0a0e030601c1030b020807060301e010080106410101870800,451))))) else (if page<61 then (if page<58 then (if page<57 then (0x100102380103180802023e01031e010306021003010711010f1a07060401b718290601051c070201b001c33c03044902b7022d0e130602029e41070e040f060240019d0a17061c1e0105040a0218070804110504050304030e1f06030804240804030f07010185019f07183a0504019f2237030407111335040407052b030501b201bf1029040401c02018030401e10e090705050202a937040c0c0703020d090101e010090604031b01830401ca22040807040401ec0405030338070201e019060533050202aa0e3a080403029e18290e011e060232c503020c1005042d01e332be071f022f07032fd81b4f01fd020903090c20130b0301c0013707040301f10a0418040202ac03300f09050301b7093f0315050202bc010838019f09100f050501c10602052f8501bb01c303063801a81003073801ab0d0b04191007030f052303050007190f2003041009061907090f070201c31a020501bd0a160a18050301af1120070a050301c0200709010e0602028809100f19130603019f1034100403141104080703090703019f241d0305043401ac0c04040719100904018d01d603070907030c08022d02e303180404038907030e0a030b07020c0804030c0a1507030a01b60d040f0a10050a0902510291100f30050301af121f17040302d908200305018d0401cb040d1007080a01870a00,498) else (0x1df11010707051d070102ba150901112706020c12200a18050201c0350a050c07060201ac01be020f2f050301c00f1107170118070101c020020501d7091e010513060102a71806010e050301e0070909040402a7150a08060503110c07080430060201ff0a0e0a07052b0702019f180c142805022d32fb01c038040432a101df19030401cd01db02060e10019f3b040633d41322070405073011010707060301f107030410050201f10707050b050201c807180139050301c901076001980711103806030185019f071804360603019f243503036001980711102006041c0c110c180503019f30020501b718020501cf1811030501c00f0205100801061205041e01a2013707050402b00106071a1a060117090301b0071831040401cf010701b70107019801a618022f050402c9010602bd310205110709170a0e060402c93802051001b030030601e92008030502fa010602ee010602e5010601ff030e0b2a0506300107100f1203063801073f0307070709060301b718240507050212061a10040301b7182903040609060b1e050401c2272001170106070201cf080a1a04030a0707050704060202b81f020f08071f0212090130010220201001870400,448)) else (if page<59 then (0x1d6070d130a150a070302f4040309040308070302be30cb0191019d43070d040703060b0101c020100f04031907100502050305080201c0201f030401c030020501e0100f03042c0b05030c05040c141c0309030302040901210612060e050201c0300f03035b59338d071129070806030a0101a7013711031c0602318e0d1a0a0e0a0e070201880a00018419d40201018419d3020110100202180103080802021e01032419d202052419d1041c04030e010306024003015a33951102023e06015501d60110090f060301e0100807053d060102a40b071e12050202aa110601210f30070101cf10190601052b070102b6010702af050901211728070101b70a040c040b20070201f709190f081806020804030d0b04110f080201b728080a040302b1070831040402b8081021090e060202bd10020601d60a0e0208071907032001c01807051406032d32fb01df0305338701d0020501c31c1108040331c401b60a1f12070707022601ca0f071008071b0509022d32f901b7390b0422070120010201e0100f051d050230100202380103080802023e01030e0103060220030102ba0503071e2306022d32f901df030501af300205061b0f030502ab1802080a0e02080719060401be060b27090807031f090101c0300807051d01870700,478) else (if page<60 then (0x291010f0807190603019d30a901c02905020807032d32f901c00305018801b60a310404019f2912070721060101a71a0807031f1f070101b7280818040301c0010507060b380404060b10030503110d280404061b0f190404040309040b031607031e0a0101c030080705050201c0300f030401f0080703021c060102ac3f0a07010609070202b13f030e0703060702182703020c07050418090101d9080106050913070101ff0a0e0a07032d07025001af120620110710080201e3028d432ec70830025e019f300a041b02d112070302132908032f850107028f432eac01b301c00505432eac23019001a61a200704019801a60a0e020807111809031001b01028070907110801321404030a041007011801a83f050507070504090f0b01050304030e1f060302c910200f040501a201b20e310e030d070301c0010507061b3804041807080429050434a307070a1021170704029c3f030e100706031f1a0303091504070302e9600301030e0601380707070310010d080101c020180705050201c0201f030401e0180703020c060101e007090f040401b1040c040b03350702019101ac142803050f070231d527074d40018f21090f0702130c0a0e030283111e0f0109050908010801d80808080a050336080a01019f2808210404019f1031030501c00106020b01091820060501c31d10030401e308050f040301c1022d030501c30429030c05030401ab0202082910070404019f3d10040502d40420030602ec01070291040c040b030601880800,561) else (0x1a02b1182711070916080102bc1d38030330d60a0e021e0a070907090202d9010601e9201803040f060101ab110722040502d9010601e9010601c52018030402fa0e0907050a06010804032103090f18080202d908180810070807080102ca0711101a011d010909032d02df041a0103060804018a0a0010100202080840030108023e03011001030804020202023c030120200202380820030108021e03014001030804020202021c03011030020220100202380810030140020e03014004020202020c030108380202202002022001030818020230010310100202300103100808030102b30806011f2018070201c02010080705014001032004020202020403010197101020260201890700328101e0100801020441080102b201060401d10b100f050301cf14100c04030198071a030501e0100807040301e010090204050301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e300701061b0f030401b71a0807031d060231f002d6020807110f070202a5071110040407140d28072101880700,411)))) else (if page<64 then (if page<62 then (0x1c020010f010e05070101c007190718050301c020100f040301cf18020601e0070907080302018c0800019d32c6020132b0010101fc02017004014001010105041802011d330801300101240101220101019f1e2a030301bd0327180402019f1e301204020214020101bb05201f0402019f340205061d1e01021206011001010105041b2418060301be40020401dd0a020501e0071701060e060102bc23081601070d070101e01e01090b050101c0201f09090501019f10410303019f1031030401c020020401c7010501af1819100f050234c12a0711020c060201cf0828080706060104010102018b020002bb30070927050101a90e01090714060413029d0e01091806052d01f00f0901170313080313029d0e0124040f0a2609012101fd02090315200e24090102f7010402f2010402ef010402ea010402e7010402e30c0222040101e130f602b00807020f070202bb37020402e3070908040202be1e02040289100807190503028918070514050301e130be02e8110404080403210c08071f080107062a030502c91f1907040301cf2e02080205031c080102b82b0c091b050102b81138030402c9300205150318090c0807051a018a0a00,443) else (if page<63 then (0x1902f3041a010306070201c0201f030401c03e020501e01e01050408060101920401a811071c041a05020301070d01141d0b05030c03018e0800101002021b02d1092004031c01030c0440030120023e03012001031001030408020202063803014001021001020420020101c00b10081c050108180201201002023c0410030101c020100f040101bb0c2406040240010320010302b13c060510050304020e0301400802020206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101c01b21030201c0201c030201c030020301e010020301e7090c030401400103200103100202018d04007e01e704060e03013d08017e01e0110b0309060201e0100c030306380701030c090c0c200321080102c5010602c0010602bd010602b8010602b5010602b0300c030918060101c007191c03050201ae0201e01505020111080101c0201c03030e060101c01b2103040d060101c020020501c11f1c0309050201c0201f030401e01c03030608018c0700,387) else (0x328302ec12020705060101bb14111c0309060201b71811180705030191080001e0100f03023c060101e0100f0306050201e0100f05040301e01f020501f00f03020438060101c0300f03021c060101c0300f09040201c03f020501f00f03020418060102ea32f91b3711050101c0201f03020c060101c0201f09040201c03f020501e01f0302040806011c0407110303010306090102e80b11030502e0100c03030604019008001e01030e0240030120010310010302043c030120083803014001021001020220020101c01f110f051d060108180201212010030101fe0105041b050240010320010302040c030120080202040408030120200202201e020230010310100202300103100e02030101c020100e01018f060001e015020701053c070101b001e01e030501b001f0020601e0100e01050438070102b20e33030502c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060101c007370105010b070130cf02c60e200310060201c02002050183019f0d1e161e0604019f1e2a17010906022d02bf043a01030608018e0900,420))) else (if page<65 then (0x1b02d1092004021b02d119030310010301f00f03020310060202b8050a100840060120010310023e03012001031004020202023c030102ee050a1008053b0701200103100802020206020204043803010504072003020427080132cd40020220200202018731fa020301f72eac038a03033010020233ab0104019d3290070920050101f0030c091b1d1f070140010310021e030101f00f03060734060201f0030c091f1c060240010310041c030107140d0f08180602400103019d31f62a0303100103019d32970908040207110106181907070202060202040418030131ef400202103002022f85038a020320200202200103101010030140010320020e030102c0300c0309070602400103200402021c0308042905031c030809081c030c080101e007110f0a10050a080101c00f300302041f070201fb04030d040232af01034001032008020202060202040103019f302d03040301ae0201db120f0104070202ed060a0303050201c02019060208060104872f8603a9090701910600,382) else (if page<66 then (0x703040a0a05060b02a60417060402040e300a0106110a060111052b0801010504180601110828090105090106090108092009024201b607031e1a07070302c3040216060111070201c0380601050c10070102b728070e03010f070102ca0106051c01110a04060c060a0d01071101060a380602241d0201091201090801029f0816060201090828090202a7050901070801112008080b0101c0201e010504060102b70318071105030f02ab041404060b032d09020711133507050202cb2817032104030196080060010108010204400201103002012801012401011e01011001013801023c0408030140010304020603013c0102380802020404020102c841020302dd010402d9010402d4010402d1010402cd010402c838040304014001030802020301524201bd030e3111100101950a0002b02503080435060102bc010602b9010602b4010602b1010602ad010602a81804031130060102b937040c0414060102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e10060101bb14200d0309060101c020020501cf111c030306060101c02018070302019407001b02cc020c204001910700,435) else (0x2b007070a0e23060201f807051d200502021e02010201f80104180b150b1d09011010020101c01f1907030d060102af28020602c4081904060e0b070131ef400202083802022f85038a0203202002022018020233ab1010080401400103200206030131d902cd041844050201bb061f011e0502018b0201c03d0502040602110a02400103200404030101b90720030401c01907190602060101bb061f1f03010199070001e0180703023c060101e01807030301e01d0211040201e01f020501f80703020c30060102b93807030e10060102ae37041408050201c0201f030204019807002001020801020240020110300201380820030140010308041c030103c0010240010308100202040c1003012020020233b501032001030818080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806010197060002ba010602b7010602b2010602af010602aa010602a718020507030e0a0601113001960900,370)))))) else (if page<78 then (if page<72 then (if page<69 then (if page<68 then (0x1b001c01b21040201b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a5204033c01031c0402023c01031c0202030101b001c0201e040201b001e0020401c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c02011130060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d020109180701221d030608110203019a090001f807030213050202b70304011048060131d101f807050c0e4107011808020233d001045b33ce1f030302b70718030334bf010433e801045b33e6020402a616020402ab11070140050120010308023e030120010308043c030101f80703052805023499010320010308010334c6010433ef010401b53393020402be010502af1801100402020e020204010302bc0f0904030c060202af010602a81d07030402ab2503080430060101fb04031520050201ff0305280828060130fe02cb0304110c21220801400102082001990300,369) else (0x1c0440030101fc030c0c093f060102f0010220010304023e030133e8040739040101fc0303250402200103040838030120010304100202020e0202080830030102b11c0308042c060103031e0403112707014001020420020103901e020101f90309020c0c0429080201fc0318102805021010020102c3101904060e070701202004030101e01f030609022d070260019c03091f280d070201bb06200304018101c11d03160503070103ac01022001030202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a83c03030915060102a8010602a53c03030e1006012eae0103432eac03ad02019c05006d01fe0160040120010201fc031111040201fc030c0c0a05020401020240020133ec04033b040110010202af1c020930050101e01e01050417060201e01e01050c0f24070101fe01091b040301fe01180c1d23060101fc03041e1f210601400102040102022002010818020102de0e0511040101b90719071906060120200202201c02023e01031e0204019b0400,398)) else (if page<70 then (0x2f850104432eac02ea0303202020030140021e03014004020202021c030140100202020e0202040c020208081001a1040001e01f030204083007010309080b03060b040d1c0a01018b01c31c20030618070104111017030e06020703021c1703020c080202cb07070a07071905020a0a02018b01c1023c0404018b01c31c20090503018b01c33c03060503018b01c03f030501c0011f1f05050401c03f020603060718080302040803018b01ff060308050201c11e20050507100701018b01c31c201105030407092804052d34a6042117030e070901a00a001e0240030102f0010220010302043c0301200103020838030102a20d130b35050120010302100202040c0202080830030101e0110806050429070101e00502170128060101ff0504152022060102ea2102023e0220030102041c03014001030208180301018b01c03f05040811070140010302100202080810030120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe01050408300601232001de01051a06040216200b0101e50218050c1719070101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e0700,446) else (if page<71 then (0x2a609050a1e0320070102ba0e0118061a09070102a3030e102805030711101b0d050302b30a022e0807060201b70930030401b70a2f0b040301a6070034fb01015001010801020440020120010201f00c020301f8040320040101ff110709171c060118010114010101f8010611311206010e010102b00d23100c0501400102380102040802010c1ad802020c1ad702023c0102380802020404020102b445020202cd010402c8010402c5010402c1010402bd010402b8380403040140010308020201a5040002bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c1808011302a4020308040e1112130a0102cc010602bc0c041904060e070102b00c0305070c10190c0901010e09181908060301c03107010605060101b7092718040301c0300807030201a4070035b75202011c02eb020220023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c020208083001a10400,369) else (0x33b30102400102081002010191071011040301fd07130e040331d101f807110e0220070201ff060230090f060102b0010632ab01f807071a21060201ff050c10012006020201020199072120010e0601291001ec030d170409100406090c0132cd01036f31e04003020838020230100202019d31e0370303019d329007030302e30205090805015001a8070a07013707022e308d02c91f04030c030c180419060201f8110106091711070230bb02c91f120707060101f00f03020736060240010310020603014001031004020201c0013007030401a9070001f0080703023c060101f0080721040201f00807031e050201f00f020501f80703021c200601019907091604020c1010090101c0300f03020401a807001001020801020240020120200201380810030140010308040c0301400102100102300802020208020130100202300e020238010308080202380103080602030101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a7040406041e06020a050504011802072001a60a00,401)))) else (if page<75 then (if page<73 then (0x3c010237199202053919910208360502301002020c04020132b301f0010d010918070401f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101f00c020401f9030321040201f00f020401fc03091820050102a40a030f2015060102a1030a0334050202b30a171010100601339001026f32a3020201f72eac039d03022f851a0383030202d90c020e0226060233b20103019d32970c0201ac050002b0070302024906015b34aa02032d34a810030234aa010402b7010402a4070903025b34b202032d34b0020308010302be010402ab010840040110010308023e030110010308043c030101e5020809073006012d2f2d31cf01f80706032d32ab01f8010605032d32ab01f8030421060201ff03020c040301ff060b10040201f807140d2f050131d101f80721012e060134e301032d34ba02032d34b8020310010334b1010402be010402ba010402b7010402ab09020308200202021e0202041c020201f8070315040301ff030213182006010c030507150c031808012e30c1028a02280f1101a90800,406) else (if page<74 then (0x40020e03014004020202020c0301019d31e0300709050102060801b1040001f00f03020438060101f10608050537060101f00f03021c05025b32b301f1020c050402aa010732b301f001020b0109070301f00f0306040301f00f05030401ff03020418050201f00f050517050201f00f0309150502060809010f0820070101ff05040118021d07017601f0060903061f070201f00f0302071c060201f00f0a1806050201f00f0c18041906010503050410080f1101b00900441a940202441a9302020e0240030110010302083803011001030220020208182003013001023e021003010c0101010501050c01092609090101ff050108040301fe010504053a060240010302080803013e0102301002020e0201af030001f00e010938050101f00e0121040201f00f020401fe01091820050133ab040f03016f32c30c030101c03e0105040801ae07006f32d202010c0440030101fc03031504024e0201fc0104140602100103040838030101fc030903152f060101f00f030618230601100103042002020818200301400102300102041002010e01ad0200,408) else (0x60240030101f80304030e310601080103021030030102a4021303022501f8030411042d07012d32ab01f80711050332ab01f807070a10060201f906051309050231d101f80711040402b007070a0e050302b007070a070702210801080103022002021010020201f80705130a20060102130a061d050101ff140e0e12050101ff05011b1d050202b7070a070702170a0801083802023e0208030101fe0105011b20060201fe01061c021d060202040b10061a060201fe01051c0719060201fe0105012a1107070140010302040403014c0401fb030b0a2d030801400102080201b7030003b1010101f503070e33050101f806011130050101f8060121040201f807020401fe0111102001b606004201014001012501f8070315072707010a010140080201380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002c950020110023e03011004020202023c03011008020202060202040438030110200202021e0202041c02020818200301018731ca020310301001b10400,391))) else (if page<76 then (0x380101020e300301021e2003013c04020140020201bd040001fc0303060830060101fc03030e0729060101fc0303011d050201fc03030618050201fc0309030401ff03060810050201fc030c0c09050201ff040d0b0520060101ff0301180c1906011401eb0a0a0d03110c080130bf02b102031306071c0201bc0a00338301012f850102432eac03900301020240030102f001020401030220020201fc03110b0620060102f520080e04013c01023e020403010402020101fc03040d111f0101bb08004e0201fc01040d3207016d01fc03030301fc020121040201f903031e032001ba07003c0101020e300301021e0202101020030103030903020418170801380802010401b902002501f8070302020139080101f80703020c30060101f107050c070722070101f80703021c050201f807061b04022d2f2d31cf01f807060431d101072501f8010611050301f80705030401ff03020c040301e10106070a10060201f80711030d0502042501f80704055b31cf01f801061106042d32fa01a907070a0e0703019907070a07070220080102b007070a0707041e080101f807031e031d060101f80703022b050202b007030411050301f107070c05050301f80714041805020b02a507030418060302b70302020a0e111101b80900,475) else (if page<77 then (0x1d31008080c050110100202100802021c01030c0408030101e00711030201e01008070401200103100206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c504007e01e0100c030306070101e0100807030201c4070002023c0301020602020404380301020e0202040c02020808300301021e0202041c020208180202101020030101ff03011d040201fc030315091b060101fb04031e040201fb04111004025b31cf01f906110e0217080101ff0819030c0801c10700038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c0202081802021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a01be090004023e01bd0400,374) else (0x32fe010308010302be010402ab010820040110010308021e030110010308041c030101ff0305101805012d33ce200302101002021808020233d01f020302b70718030333e8010402af010502ab11070110050120010308020e030120010308040c030102ec09200302081802021b02d119030310100202100103080808030120010310020603012001031004020202020401c9040001f0080703021c060101e0180703020c060101e0100f03020401c80700100102080102022002012001020801020210020101f80601210f050110100202100802021e01030e02080301200103100404030110100202100e020218010308080202180103080103020602030101e01002043201c607210208060101c709001001020801020420020120010208010204100201181b02d1290c01c50600,304))))) else (if page<84 then (if page<81 then (if page<79 then (0x1001031b02d1091010050103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f0302041801d007000e0220030110010302081803011e0210030120010302040c03012001030208080301021e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c042003011001030408180301101002021c0410030120010304020e03012001030408080301041c020210100202100103040c04030101f00f05040118060220010310020201cd0400181b02cc02310501181b02d12e040101f00c03041d050101f00c030918050101e01c0303060801cc070020010204010202100201101004030101f00c030301101002020c0103020202030101f00e020201fc020101cb040034d301032d34aa02032d34a8020301e333ce10030234aa010402b7070903022d34b202032d34b0082001c90500,336) else (if page<80 then (0x1c040202020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c1003010818080301200206030120040202020204030133d018020302a40711070101d9060001f807030e1005015201ff050c010f01d8070006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d7030001f8060111100501040f0c0401d60500080102042002011e0101101002011801021c040803010601011c010218080202040402010201d5020002b0010502ac010502a504031110050102b11805060401349c01022d33f3020234c6010333ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c0301100802020206020204041801d10400,324) else (0x801020e020803010e010208080202060201e703005b34b6040301e60500080102041002010e01010801020c040803010c010208080202040402010201e5020034a40d01020b050134e601025b01032d34bd02022d34bb02023389010234b101032d029132fa030302be010302ba010302b7010302b3010302af010302ab0c0201e4040002021c0301020602020404180301020e0202040c020208081001e104001c02ea020101ff030204081001e0070002041c030102080202040418030102100202040c0202080810030101f8060111070501021e0201df040001fe010504081001de070004021e0301020618030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090001e133ec020131a901022f85010201892eef0202432eac02f0030102022003011801011c01021e020403011e0201db0300,330))) else (if page<82 then (0x280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d0200029001010288010102840289020002020201fb040002020401f90400020404030102060201f7040004020603010404020108020201f5040035b501013589010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f302002d01b633d501f2040002020c03010206020204040801f1040002040c0301020802020404080301121ac60203121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed040008020e03010804020202020c03015b34aa02030808020202b7010402a4070108040110020603011004020202020401e9040006021003010c01e70200,313) else (if page<83 then (0x1d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101f1010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028402910200,278) else (0x1bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b9010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d0010101cc010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001da010101d5010101d1010101cd010101c9010101c602bf020035a0010101e2010101dd010101d902b70200,278)))) else (if page<87 then (if page<85 then (0x18c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a9010101a5010101a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf02d90200,280) else (if page<86 then (0x194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a010101910101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c01010197010101940101018f038d020001a8010101a4010101a00101019c0101019701010193038902000197010101930101018f0101018b010101870381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f02fd0200,277) else (0x6401016001015c01015701015303c902006901016201015e01015901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501016101015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f0200,230))) else (if page<88 then (0x4101013d01013a01013501013101012e03ef02004301013f01013c01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005101014901014501014101013e03df02005301015001014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015303d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015e01015901015601015203cb02006703c90200,216) else (if page<89 then (0x2d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f902002b32f702002d32c902002b2ff10200152df702001804e702002d2ff404cb03003504ca02002f01012701012301011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f10200,249) else (0x2b37ab02002b36ff02002b36fd02002d36fb02002b36d102002b36cf02005b36cd0200018701015901012b36a30200018701012b36a102002b35f702002b35f50200018d35f202005901012b35c9020001e101012d01b602015901012b35c702002b359d02002b359b0200029034ef0200,113)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872).symm
def seedValue (i : Nat) : Nat := bankIn (if i<5720 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<5720, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨5720,0x1a908003f41e80e8072835415a0a4,8,0x2684466897b124a2486565cb0c9593⟩,
⟨740,0x36f9a6c10686a42300f2060024411007c03c81d40b0048014007803200c,70,0x7659019198a3110b2a09f21aa059609168855196428345018d5c05c80e040cc91a61d12508c44293c71948125024b049701c42ecc6348b7119182e6468f0cdc003058a4a038be9081437b02e18d7f295854ccb0c95930934103026415672b2c565cac906f90e0610b415304dc00cc16702b884eb126e4bb84b293172c6e031c00b8d34⟩,
⟨897,0x3755ac7ce8064016009104702200e0060,5,0xecb203231006771650⟩,
⟨897,0x6eab4d822110e883432011807903001600a904882200f207402c012003c019,44,0x1d103f109140a8414ce59041c093c80b3c10d45cd8a03195c2dc448e891501c4123041c0424280e2fa46f605c31afe54cc02e021d0934103021682a609b801982ce057109d624dc9770965262e58dc0638017⟩,
⟨740,0x1baad3608342300c004c02440b001e,37,0x2e41a340e046808ebd224837b02e18d7f0b781c0c37c85ad2b24564cab395960b7a0530190842d054c1370033059c0ae213ac49b92ee12ca4c5c06384bc2c6058dc00b85b5⟩,
⟨395,0x3757a6c10e88343f811806e030016009f04702200f207502c00f0050019,55,0x4bdca2a145326ac4a587e4087510e61e884d085f10c2432c80c581991d12221424a049701c42ecc6a88c6916e234686460b991a3c33706bf80182c522fa4a5611ff0e065678b03049a081810b415304dc00cc13ac49b92ee12ca4c5cb1b80c7002e34d0a681657⟩,
⟨395,0xd3608342300c004c02440b001e,65,0xf8214e0e70a2e13ec183441605cd8d51140635705b8929f13e82474071048d091820e0424042403162ff8152165705c834d02da842d09340a982060066018e005c26e0be909d612f0b18040a224837b02e18d7f0b3815c449b92ee12ca4c5cb1b95330b781c0c37c85ad2b245864ac995672bd8576cacb05bd⟩,
⟨740,0xd36083432011806002c013009104702200f2059,31,0x1868a680cbf2cae59045428a841d9634546860de620322dc461105050a1a14080738cdc002e35fc26e04bc2c602fa449b92ee12ca4c5cb1b8bd0⟩,
⟨897,0x1babd3608342300c004c02440e601e,63,0x47e065c86901d961aa030790190bf430883d48bbf1ab8062424d05f104001d8816f805802280c742168d13108c34146860bb019b80060b16962e018e005c26e04eb097858c02ce0571126e4bb84b29317297e5214381959717a00b900c595672b2c16f437c85ad0b7837b02e196371afe5270a681657⟩,
⟨1224,0x69b032011c06002c013009104401640aa01e,23,0x3ae0194901905be30885c70501018e005c26e04bc2c6037b02e18d7f0b3815c449b92ee12ca4c5cb1b8bd0⟩,
⟨897,0xdd5e9b041a118060026012201e,72,0x27c04bd86a885a115dc33206ae05f10ec43ebc3c88fa915083b0c7640eb817fc379880c93c705be308822800510a0813d824a820d17662dc4264038129a05270b2b8cdc018e005c26e140717d213ac25e1630224816702b8893725dc259498b91ff0e065648aac16192b26583caca8bd005c8062cab395960b7a1be42d685bc1bd8170cb1b8d7f⟩,
⟨1220,0x1baad36088443a1f80c803001600a904c024411007803901640ae01e,51,0x1f60a938d50299a53403d914201ab813103b112cb104e1e445770b311a5859346600fa9150814286c78ecb1d903ae06f31019184429c828204f619b812f0b18140725dc25945f4857123fe55605e80ebd1bd835fc89205c32c6e4c5cb241650⟩,
⟨1220,0x1baad36088443a20d0fc06401800b0054826012208803c01c80b201e,38,0x4138cc00c10142876594ce1bcc40645360e3e293430889e404c809ea14045cd8b710988337026e04bc2c60501c5f4859c0ae224dc977096517a03af46f60d7f2248170cb1b9317⟩,
⟨1224,0x37adba9d63674032010107c838416009104702200ba01d,6,0x2d08af01aa03b20a101019⟩,
⟨395,0x69b041a118060026012201e,65,0xa67020213e060804c805be525ca6594d00be235703bc07622596488408a031d1a585944688042d1a2634502620ebd2ca00e041720bd00316583cab395952b2c564cac905bd23fe1be438185ad0b7858b4b1700c7002e1370a038be92c7058a427584bc2c6044906f605c31afe16702b8893725dc259498b9637⟩,
⟨740,0x2f00790398184082019,4,0x1238280c28684eb⟩,
⟨897,0x6c8819806102e81680ac01d,4,0x16ea2bc02d105a0⟩,
⟨1220,0x92c1e20e106082f01700b0050024411c088,5,0x15ad2acc45b0765931e⟩,
⟨1224,0x1a6c06002e807a01e,6,0x2ce0571126e4c5c4a29637⟩,
⟨1453,0x6f5c09a0490120074010005,4,0x3e01d80ac00c8⟩,
⟨1461,0xd3767442800c004000ec070020,3,0x17c04a28783⟩,
⟨1468,0x1b7dce883e00f006a,7,0x32946488d2b1a605904b1e9637⟩,
⟨1469,0x358e0f906d0364132060,9,0xb8d17482e285e90be21886435486b90e0⟩,
⟨1544,0xd7a6b1c1ac0d4,3,0x2e345d20b8a⟩,
⟨1551,0x19a412584a013009003400c0052010,10,0x30001609740e841d102bf0a623dac879162f⟩,
⟨2133,0x1e80f1074039419a0c406082e015208a,3,0x3d1c9d211ef⟩,
⟨2668,0x11803fc1f20f4079030416e0a9,3,0x489899312bf⟩,
⟨2674,0x34dd9d10388104074031,3,0x1d843d2077f⟩,
⟨3042,0x1f80e004001f20f407403041780b805b82c0140037,3,0x23f08b512d6⟩,
⟨3098,0xd9181f40e40710350194092005,6,0x33c815a155e595cb280119⟩,
⟨3773,0xd3767444960c105c02c015c0ac050024411c088,4,0x1d8045a08971227⟩,
⟨190,0x35939a205b826010007f03e81c40ce06102080dc040005,16,0x173402f85bb0507175622d044d888c2a96595cb28164812ec227c06384bc⟩,
⟨2203,0x1ac90bf03f81f80800358184082037,6,0x5ce0beb114c3544b281648⟩,
⟨5721,0xdebeeac4ce0fe07e02000d60610208080032014,12,0x81812645df09901312227c5f58d5611182218a47954b⟩,
⟨5722,0x4600c205701b8080032005,2,0x710504⟩,
⟨395,0x34d820d060026012201e,2,0xc5948b⟩,
⟨5723,0x6403180f107683941920b004e024411c088,5,0xeba1f5240d092493a4⟩,
⟨5724,0x67441e60c905802a411008702b80dc040019,17,0xe8f1de83c102de0bd00820038866c148f2cae5914b20963d2c6e51940638015⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨5725,0x6a6c1e60c906002c015209102a810406e02000e8064018005,37,0x16192c02502c81413a6240c33c06ae08070c2417e8245842815dc354420602a6172c16780800b8e17fc0b7c2ce006628b85180a2f148f29385340b2b96452c82519406384e8⟩,
⟨3828,0x33a20f306482c015208804381840b2019,8,0x1d1e3c1077a05bc0a1a2f4066c1465⟩,
⟨5726,0xd37674449616007002840f206102d816003c010,10,0x50189d90c4e0df42b0055f0b4e58d02988664⟩,
⟨5727,0x67444960f307002c015c0a905082440f205802b011003c014,39,0x586c7c592f5248c3e7c92191a4244e15c057705a217fc10c821c8d51173210e85bd8bd82cbc10289ef140327d85168a2e14602c6850aca1b94402a22595cb229465187a5904b1e9637⟩,
⟨5728,0xfd07403341700b005682a4122087,7,0x56507c50e80248c3e7c92191a4⟩,
⟨5728,0xce883e41e60c906002e81600a9048821c0c205d02a80dc040019,44,0xc24122c6ae04281e8c1e107440777244e5980b1c894208542bb85cb0afb28c0534015311fe241810302740d51087401700ef948f2cae01986ef0ef41b9a031c00a96452c8258f4b1b946513b250aca1b9440⟩,
⟨5729,0x375610107e83e418004101e00e006e020,7,0x227c6ab061228d83570a681657⟩,
⟨5728,0x67444960f907983241600a9050824410e06102a80dc038019,41,0xd802b2e5834b0892c52cc225ec21c966013b215c01be840a28b4516cb1a142b286e51008ff120c09d010386a8843a00b8077c332148f2cae01986ef0ef41b9a031c00a96452c8258f4b1b9465⟩,
⟨5728,0x35ed9d112583e41e60c905802a4142091043818406e019,27,0x25ec21c82df0b44598002e005116f6077cb2e0dde00cc4f789f6148f2938595cb2296412c7a58dca328664018e005477a0dcd⟩,
⟨5730,0x67441f20f306482c015208702c00d8040019,22,0x24d0e36081856482758e8513a43a244400886285650dca20148f2cae5914b20963d2c6e51940638015⟩,
⟨3828,0xce8892c1f20f307003241600a9050824410e019,35,0x3600acb960d2c224b146ae06270ac0157c5f30bd82cc0598890611fe1bbc500ca2d145b2c6850aca1b94400a625444b2b964528ca199077a0c3d2c8258f4b1b8dcd⟩,
⟨5726,0x33a224b07982c01520a104881e40c205802b0110070037012007802e014,37,0x48e0c2424743c20a0313b20df43b085a2085410e45cc8b7b0f702f60b2f965e18c64f78a0193ec285650dca20163528be5340a8895372cae5914a3296412c7a58dc332040a⟩,
⟨5727,0xce883cc1600a905082440f206102b00dc032005,31,0x2dfc5ec00d605c00df498b89dd2cbc0170028840e041c1030153050d280658d4167145f291e5270b2b964528ca5904b1e963709d8199020500c7⟩,
⟨5727,0x67441e60c905802a414209104381e406e019,38,0x2c3965d0b820144207020e0a042dec5ec0be413b24c5c8099016202030f4b2f80c72cb800549ef140327d850aca1b94402c6a517ca4796572c8a5194b20963d2c6e13b03320f1d⟩,
⟨5728,0x19bacbb8384142091,5,0x1118262e404c80b1010⟩,
⟨5731,0x19bacbb85002300c004f02000b004101c00dc040019,8,0xc2411202e9840c0b82124428e962e⟩,
⟨5726,0xce8892c1f00f306483001600a9050824406e019,52,0x2cbc1040227843d0a6e17a8b318a4b1e12481881a08cf1406276466c145e29a013b078e95bb214e14749ef13ec2bae3588153050d187a5980b168d682cbe3de8a159437288058d467f8d0c291e595cb229465059c517cb20963d2c6e199029890f2⟩,
⟨5726,0x67444960f807983241600a9050824406e019,19,0x446080790122cbc58d4a2f962d1ad0597c67f8d0c2c8258f4b1b94651ef450aca1b9440⟩,
⟨5726,0x33a20f807983241600a9050824406e019,32,0x89e1614248900f20244c5cb2f050d187a5980b168d682cbe3de8a159437288058c4b1a945f291e595cb22851d09d833fc68616412c7a58dca328664⟩,
⟨5731,0xd63847823811807981e4082037010007c03a019,13,0x41508b414f05ec0b7f0a0414142ce043d098011e0a0185d3⟩,
⟨5732,0x66eb2ee11804f024011405801b808003200a,8,0x7420058137810b03be58bcb18851d⟩,
⟨5731,0x66932ee0f306082840f205902080dc03e019,16,0x225230f42c2850d2cc61990b20963d2c6e58c0b17148f2938528cb2b918b⟩,
⟨5733,0xd36872038810007c83cc1b00c905802a4114087,6,0x53d0e8f1baa3d189060ac0⟩,
⟨5731,0x3349977079830414205902080dc03e019,39,0x59943808a8200ac015c01b00152b7c56c46b3960f2c1a584469385bc2cc6286850d8a1e0cc85904b1e963709d011e066c14652c8451807bd142b286e5100b18162e291e595c8c58bd0⟩,
⟨5731,0x19bacbb83cc1820a102c80dc03e019,16,0xa2030f45ec117e17d02774b3196312c8258f4b1b96302c5c4f78a0193ec⟩,
⟨5731,0xcdd65dc1e60c1050827806e019,24,0x201e1614b32044f2cc6523c7bd1657059c50ac8c5945f288050dc33216312c8258f4b1b963009d011e02e0962e⟩,
⟨5732,0x66eb2ee118079030414209e045016006e019,39,0x3bf094f8a1a241250704ee8a830d7e14c416682c205800afc161827e04fa5658b3203a11ace3598894900f053a005800a85850434042c26006642c5e58c4b18051d09d011e02e0962e⟩,
⟨5733,0x40a08603380ec07003700b0038010007,5,0xa6208c206900ea14bd⟩,
⟨5734,0x61024810406002000c804401c005,6,0xa3f807e29180fe40320066⟩,
⟨5735,0x3645ac711803a01b40c9048822010e060,5,0xdc2206630e8620145e⟩,
⟨5736,0x43a0ba05602a414e08a,3,0x3a207a78d62⟩,
⟨5737,0x4a00d004101b80a4022005,3,0x7700298066⟩,
⟨5738,0x1a6f12503f01d20e5028013406e021,19,0x236c6390927141234b4a198cf00fb818f8318131719685940b2416422c7e22304ee8c8f⟩,
⟨5739,0x69bc1f80790340190082037,12,0x11b431c868d0a12141254dcb2b8d512ca05920b21163f⟩,
⟨5740,0xd37e6902000f907b03d01980c105f02f016008003e81c40d004d0248118020005,20,0xb420dfc181917100a22f4061f826102c2059c0ac14e129dc595cb2816482c8458fc5448b07⟩,
⟨906,0xa80480218050010,4,0x2c6058b81c503a2⟩,
⟨5741,0x6b241f80e0038814009a04101f00dc04c020,18,0x3488bdd108e18883128a0016082c0062094c32a225510b2b8a0e160e3544b281648⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨5738,0xd37899c4940fc074839417804d,62,0xad7962322d44c0c80b13b22cda0e2800a966c257e4aa89930b322c6235585a086ff14c2327835c0ce918e41c641f4880210582d485a8966a0fb82c1c5448b182a54595c950129f262e50d09118a83270651805070cf0286633fcb358c8f110c32d0b20963e1a1a593c4ee8d512ca05920b21163f⟩,
⟨5740,0x15003a01700b0050004,11,0x1e8036489431ee63dd47ba00162c5a58b8b1806bf⟩,
⟨145,0x69b023810007003601820a90300104062020,16,0x122170c1f1058721600e908558829283812f051400f8002e35fcb181637⟩,
⟨5741,0x14c06601c40b8050026811005a005,3,0xc0c03c0789⟩,
⟨5742,0x6f5c0e206c02080b404800c,3,0xbc83c2077f⟩,
⟨5743,0x46022d07903981b80da06c0358188094,4,0x20a44f74a1413cb⟩,
⟨5744,0x6eab643a6c07903c41d20a9,6,0xa148ccb2434486090f8cdc⟩,
⟨5745,0x4420c105f82dc15808a,3,0x3d4092c92a3⟩,
⟨5746,0x11283c41b00c90620280132087,8,0x26d23c207830e411dba55c0ade8dd3⟩,
⟨5747,0x1a6c10680f0070030014805002200c,5,0x42d00ce33700898017⟩,
⟨5748,0x3c41d00d806482e01600a004c8244110087,10,0xab80edd2aca390470d0f0c2b803cd06ef1034⟩,
⟨5749,0xd3604a008203a01b80a403a00d,6,0x3b1023500ea01440898017⟩,
⟨5750,0x49421d0f0072032018c07403841b00c905b8280138096048822010e060,17,0xec420f230d461b0c33204428885108de61bee3aa07478ed2206627749501317⟩,
⟨5750,0x9281d00e106482dc14009c04c824410e060,13,0x16762bd456f8ab315582ae055c4ab7956e1cc2434071d8dcc⟩,
⟨1849,0x6eab4d80f807803200d2029,6,0xb208cee15081d2839c8cdc⟩,
⟨5751,0x1b4ed90899c250079034016007803801800a4028005,11,0x54d8213890d19181ac435e0c79023819980898886⟩,
⟨5752,0x44210007e83c81e20e607083581a80bc,5,0x12f427fe50909e41619⟩,
⟨5753,0x13f07381dc0de068033c1940c6,2,0x5980b4f⟩,
⟨5754,0x43a0fd06d82ec13e087,14,0x73c914c22c0507094f929321cc454c97e131725d244088b11580⟩,
⟨5755,0x1a6c0600260120089,4,0x97858c028d9637⟩,
⟨5756,0xf604101e80b803c01b,6,0x29907840b3833402b10557⟩,
⟨5757,0xd64e90b3a20fe07c83c41d00e106d03601ae0c906002e816009604380d805c02c,20,0x24c0450842d92741e18580cadf115e2c1e4200ad495a3256c4ac895a075d28c03aa09b3941d⟩,
⟨5757,0x66e81fc0c004c024008203801880b8058029,71,0x56f4b010ea424d44cc8577942a00ec41d429b849108f059f400f941d26ce29085418c4128902dd85d2849a09f4141c2860bd0041a00d806e948f2cae33c0b2814602c905908b20163f02262f6038a0271018e250cb1800161ad050144b204ba17d04bb4b1703a107440f5438c82bf0a623dac879082c2c8258f4b14876a0c804c5cb179631⟩,
⟨5758,0x1ac908003e41b40d806482c0152087,9,0x15972c2236bc8fd0dd523fc4e0ca301648⟩,
⟨5759,0x1a6f0e403a01b40d80680324110087,5,0xea61d483c30b21163f⟩,
⟨5757,0x1a6fce8e6eb2ec10007f03e41b40c906002600c003a01c00c405c02c,47,0x30f088f13e827ac50d4935129b285450fc60b1377256c49d093995eb2c205810aef16062b7c56fcade15bb2cfe371081e839f19e059f41ea876b0d7e59f84160d682c5a3dac87913170ebc4e0ca30164826e83104b21163f⟩,
⟨5760,0x1ac908003e41c20c905802a4122088,7,0x50a8780101c27065180b241374⟩,
⟨5761,0xd91e74439210007c83a01c20c9060824410e031,42,0x35f877f0f481c64678096224e84504a1f92bb284637b86f60d2725a04fbc96609c922d43798b0216101b1856bcaae15a92ad056fcadd95c01a6840cc6e716412c7a58dc96c8ddb26e840586ef082c⟩,
⟨5761,0x6c8f3a210007c83a01c20c9060824410e031,21,0x14231a4e4b30b0715652ac637986fb8eab1e185a0469a13742066373841616412c7a58dc96c9016⟩,
⟨5761,0x36479d108003e41c20c9060824410e031,24,0x13921c646c615af2ab855a0380960c2c2250ac6940cf024184de49c1937e26f65a0480b12d91a684dd06e7082c⟩,
⟨5762,0xd9184001f20f307403841920b80580280122087,9,0x15681bcc58446fb8d281e0a34d09ba0dce⟩,
⟨5763,0x39210007c83a01c20d806802e0140060,8,0x18664b2caf596102b7c56fcade15bb⟩,
⟨5762,0xd9184001f20e807083241700b0050024410e060,13,0x160e2aca4b086f3142a1bee3aac78616832d044dd08198dce⟩,
⟨5764,0x1f907403841b00c9058028012208a,10,0x6fb8f0c1b9c3798adf0d672ad0583cb089033⟩,
⟨5765,0x26612583c81c20d606a03301920c70580280122087,9,0x1116278e4e54ab193a91bcc3a9c6fb90f2⟩,
⟨5765,0x4cc24b08003c81ca0e106c03581920c706282c0140091,9,0xc33279857b46b8168526644cd48198c63⟩,
⟨5765,0x364626612584001ee0e807083601920c70580280122088,14,0x6fb8de61ace55a0ae00f092d0a50a89ae135920663dac879145b⟩,
⟨3094,0xd91899849610007c83a01c20c90580280122088,26,0x7d4939e27a4362460b0c35186c30ccaf58d672ab855e475e15be2b803c3476916852066318ca2d93ef2d083dac8791374⟩,
⟨3094,0x6c8c49610007c83a01c20c905b02c0140091,27,0x4ec894d8d7c26b84ca09a113e827a430d461b0c332c1657b4ae015ba1aca35c06e70c16253e40cc63193ef2d083dac8791374⟩,
⟨3094,0x364624b08003e41d00e106482c0140091,8,0x25703058a2d93ef2d084dd07b590f2⟩,
⟨2196,0x6c8f3a20fe07e03c01800a803200dc06202c,11,0x31c844a09582a9620903b58d511aac595c6781650⟩,
⟨2196,0xce883f81f80f006002a013c09c03200dc06202c,8,0xff025804ec963f2c84592044a1317⟩,
⟨3711,0x19d107f03f01e80f006a03241800b805b82c815a0a404f027013008d043819006e031,8,0x208c4160ac98e7f11283ebc3c8882c⟩,
⟨3711,0x33a20fe07e03d01e00ee06a03301920c005f02e81700b7059029814809e04e026011c08d043819006e031,7,0x3d3c7e415571f5239fc4160dde⟩,
⟨2196,0x23007c83dc1c20c905b824410e031,54,0x3c88f4f11283f2077d95631d7439fc47c88fc110c40207138c2a222c501c89e92eb22c4318c87913172750508098f941d23684cc86fb8e8f2870323c9ed12cc1b803c2478614281b844e08b0895ff2bda5700ada90331058516c9ba12a1257e4af06ef0dce⟩,
⟨3711,0x4c02180d6018,8,0x1ad0334cb169630097412f0b188cd9⟩,
⟨5765,0x4cc06b0208084032004,8,0xad658b4622801609ac132c2610660⟩,
⟨5766,0x34df9bacbb892c3c00fd0788324082021,14,0x618111827b644fc61a941e26ce30ec61f94050c781990b21163f⟩,
⟨5767,0xf107403601920c10500264122087,4,0x2ce840ac6e990c0⟩,
⟨5768,0x1e40e806d03601a00c9050026412c087,4,0x2ae63b746e10dd3⟩,
⟨5769,0x1a6f0e403a01b40d80680324132087,2,0xb3f8dd3⟩,
⟨5770,0x1ac9133092c1fe0e106f83741b407a,6,0x9cf0d3b279c4ea49f393b2⟩,
⟨5771,0x1e40e806d03601a00c905c0280132087,11,0x4f1cadd90601e183ce471e0e411b845a206ef0dd3⟩,
⟨5772,0x4a00d004101800a4022005,2,0x53872a⟩,
⟨5773,0x4001e60f007483981b00a8050026412c088,6,0x8f00edc286e57c4ab88edd⟩,
⟨5774,0x92845819c07a036c1780bb05c029013a099,6,0x94f929328384124857105e⟩,
⟨5775,0x10e84001f00f0073036c1920c705f02f01760b805b82b812c087,15,0x444c872930425d44f8892910781d4e3a3c9f312932b3c57e8b03161e⟩,
⟨5776,0x4a41fc0f2078038015006002080f006e020,16,0xe0617b4b1e8d5519de5904b268d011880311060814cc29645940b2b94b6⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨5777,0x49412907f03c81e00e005402640820300100074014005,17,0xd552ca82814662806519b858f4b208cee189c5a402ce088c110c5070b2b94b6⟩,
⟨5777,0x49412907f03c81e00e005402781320410180074014005,11,0x58f4b1b96410b8631002c485962d225940b2b94b6⟩,
⟨5778,0x69b02500a80340104060026,4,0x2381ca83818017⟩,
⟨5779,0x34da0e00458180090010,9,0xa822c840e446208c3f110c50708790f6b⟩,
⟨5780,0x3539a6d045812006e010,3,0xe44541163f⟩,
⟨5781,0xdeb822c07c03b00f807402c009,2,0x29d8287⟩,
⟨5782,0x148044014009,3,0x2981ac⟩,
⟨5783,0xcdd65dc49623011406601e40c905c0280132088,3,0x43307729405⟩,
⟨5784,0xdeb83840c203e01e008003e01d00b005001c00c,5,0xbf2065e0b7ca51949c⟩,
⟨5785,0x9401a009204101b80c005200a,6,0xe80000049c04944460275⟩,
⟨5786,0x34dd9d10780364150099024810406e030,25,0xd2e141a22c08700c40189c332c67716452ca054d0b2b94b3296c5a643990cc90e02336816696442c8258f4b1b8bd0⟩,
⟨5786,0x19d10780364150099024810406e030,21,0x7d71152283455d8cff2a6e54a867d165719e05940b2796482c843434b1f969a2c8258f4b1b8bd0⟩,
⟨5787,0x69bc49410006482e014007103581a0082030,34,0x9e413db27ce30d46198c362c1a4b3495f12bf19ac4dd06a88d2d1aac4a7c5070a0d141e2db06228c3f0fde1f943f714602a54595cb2816482c8458fc6668cce⟩,
⟨5788,0x4420ff07903841be0d4,3,0x4f20a0093e7⟩,
⟨5789,0x4fc26607f83f4198060,2,0x9cb0c45⟩,
⟨163,0x6eaf4dc0fc04581c408203700c805002200a,11,0xde80a3141c523c6a896571ee83dd47b98660⟩,
⟨5790,0x1a6e0b883f01c2098048022c10006102080dc060005,21,0x75f00de22403d480270c0054a033016462c8258f46bf8dde09d609bc1d1162e059a12f0b180f7a⟩,
⟨5791,0x369db210b802000fa07203881b00d405c028010406e0300100064028008,16,0x916109010005f92a805228a65896a191a1a284ff8c790fcc1f8c4bb04eb⟩,
⟨5792,0x6c8b4dd9a212503f01d80e104582000e206101f00dc022005,69,0x12d024444b6444a86fb11601d7c0550ab500c813ec1a68a8215a24d8462e0c5915ce5728b07157f2afa55f0abd0f6e225e44d42c38aee00dc01c00378ccb03d607d4b2285fd0bf817f867d8f741eea3dcc7ad8f770cc05910b2304eb19a80fa413782c609781008687945e2c8258f46bf8dde2c8459200a2131713ba58b87bd0c4e⟩,
⟨5793,0x1ac80ce84001fa0ec07082f011604c,20,0x265e4d849a313e015ce2b6c97b13a215dc3d6c7bb963d1afe3778ad9157c2b9455f4b0e157e⟩,
⟨5794,0xd64668833a10007e83b01c20bc04c022c10006a030814008203e01b80c0022005,30,0x97b0b9f0a1a44fc10683b00f8a522ca67147e2904009c0f980702d425870abf06602c8258f46bf8dde2c5c13ac205026f058c031c25e0d54⟩,
⟨5795,0x3380fd07082f013a08b,2,0x7b7113f⟩,
⟨5792,0x3645a6ecd109281d80e104582000e206101f00dc022005,23,0x9c03714ce0b0e1f14b5196a225f84c80b5013170cc013ac66a040a07d2277413782c6097831382011648⟩,
⟨5794,0x1e008b030810407c03700e8064022007,9,0x1bd077010f433016412c7a35fc6ef04eb⟩,
⟨5796,0x1b2212503f41c209d04581c40da06a03080dc032011,32,0x7601434a448cff18ce332c6520c7e284650e497b12f3160a5870b50957e2af45a8c89f92fc2640277498b96442c90343ca2f16412c7a35fc6ef0ce4⟩,
⟨5796,0x1b22d3766884940e104582000e206d03080f806e011,37,0x14bf2998117c2f9883c0ebe0c800db01bb03d607d42fe16a40b0e5a880e180002d4033ec33016462c8258f46bf8dde09d6335047e8c6407d2277413782c6097831382010ce4⟩,
⟨5796,0xd9169bb34424a070822c100071036818406e011,60,0x259e2e7c6961320198c47f4282050d17a03540b2b86fb0760520811d01f203e6583034203200f161e3c7b30f6f0ebe170c44805d30f522684b52131719f63dd07ba8f730cc05918b2616442c5c13ac7bd0cd411fa319020503e913ba09bc16304bc189c1008687945e2c8258f46bf8dde⟩,
⟨5797,0x1a6ecd109281fa0e105b026011605001f80dc060011,27,0x51fc16801f3061a161c22016a32af43d987b7875f0b8625d044805d30f5226844ee86602c5c102813782c609783de897e1317⟩,
⟨445,0x32ec08b04001c80e206c035014008203e01b806402200c,24,0x680de8a4618ce1a2022407e60fc617e4a9414ce29165200a3f147d28f807cc33004eb08140fa413782c6⟩,
⟨5798,0x19a212504441fa0e104581c40d806a03080f806e011,30,0xb07131a2af832a065a16a317a01f983e283b02a505338a459657290051f8a4116412c7a35fc6ef0a0209d612f062703e913ba100897e1317⟩,
⟨5794,0x1e008b030810407c03700e806402200d,4,0x1b8b5102c6⟩,
⟨5799,0x6b234dc1f80f0073833c19607e83841b80c105b028011608003881b00c203000c804401e007,35,0x5374a9303b115621fac5410ce926c62ca898d91752138427c84e8d741f7a456c2e18b31036a06f00db8f6b1eb83ddcb20963d1afe377862704021ef43350b211320⟩,
⟨5800,0xd6407381ce0e104f822c09c04c,11,0x4d6c5940b2f22b62b445988f5c1eee58f46bf8dde⟩,
⟨5801,0x6b234dc24a10e839c1c20a004f822c0e206c030813006e02c008803c010005,30,0xa9387eb299a2d0c2f98d550ebe00cc1a696a822a83d9898b8f741eea3dcc33016462c8258f46bf8dde189c28081f489dd080423f463215cd⟩,
⟨445,0x6c8b4dd9a212503f41c208b038818406e011,59,0x17cca67075f291a026c0a385c32d52508c9d28aee00e001bcb5000002d4e57a4b0715cd2ad25600abd957c2af45a8c89f91290b0e5a880fa96a6037a5a9497e131719f61980b17040a07d209bc16304bc189c100847e8c641ef43350b240d0f28bc5904b1e8d7f1bbc5a9050109dd⟩,
⟨5734,0x6b201d80e1045818406001f00c804401a005,30,0xb33034b15042b449980ae715b63d6c7bb866013ba5728abe8f6e226a2bb8038163d1afe3778897931721e43dac2c3806e2c603de8b1f9642⟩,
⟨5792,0x1a6e0fc04441ce08b03e01c40d806100a0044010005,32,0x27dc32a065a0b9f0a1a2f403f30040074c54a0a459657290051f8a4106602c8258f46bf8dde19a80fa4501040209d612f062716301ef427748790f6b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨5792,0x6b201ce0e4070822c0e206100f804401a005,61,0x13ee195032d05cf850d17a01f9802003a62a4e522cb2b94cd299853402fc85d6128a1d7c04d96a01aa848d8672166609d612f02010a02189c3dcc330164119a8014403780742c1c55f0afb957d1edc44d457700702c7a35fc6ef112f262e161c03716301ef458fcb210cfb07d227748790f6b⟩,
⟨5794,0x19d01338874230090045806401a005,19,0x35ac8a88f6f0934051c1000dde1ee8198098b929f111822184ee90f21ed6014403a051d⟩,
⟨5797,0x5c022008003881b00a00300178080022008,3,0x7d41ae07eb⟩,
⟨5798,0x1ac907801e40d806a0330194088005,7,0x5586480caa28c0595cb281648⟩,
⟨310,0xdebe9bb34408b03e81c40d80610160044010005,26,0x5f6094b17801d7ca0e05f9029e5a9409b15442a545340a4794820cc010281f48a02080413ac25e0c4e12ec27748790f6b⟩,
⟨5799,0x37ad9d008c039c13a098048022c0f806a0308034010005,40,0x28385a8cb51157f2c1858449f713851a5c2a085cf850d17a01050106814f0cc03324b2204eb13ba031c25e1630225e4c5c8790f6b1aa0591866596452c8258f46bf8dde2c845920b281657⟩,
⟨5801,0xdeb69bb3a00ed04e822c0f8071030804401a005,51,0x210821185f9128a1d7c64216a50fcc5338a3f9527291a5230a4516a7285831f89d28ce40cc0591020503e91404100827589dd21e43dac13782c6018e12f062716301aa0591866596452c82335003b806f15dc01c0b1e8d7f1bbc5920b281657⟩,
⟨5802,0x6b201fa0ec070827411604c,7,0x5a84b519320225e4c5c8790f6b⟩,
⟨506,0x37559d013386741d80dc04581c40d4061017804401a005,32,0x26602a085738adb03f45728b51157d2af43d6c7bb8660081428084ee90f21ed609bc25e0c4e2c600b1868816412c842bb8038163d1afe3778b241650⟩,
⟨506,0x3755a6ece8099c1d80dc04e822c0e206101d004401a005,28,0x75052242e1814708123e140fd075f1eb619802050cd409783138b1805ab225e4c5c8790f6b2c845920b2808a2110c1de00378f73⟩,
⟨506,0x6f5b4dd9d004e822c0f8071030804401a005,58,0x697131a24085830a160a820a1a2f4037d96a22d4e10500a78222291652c8a6605f303f42218a0e16aa2d5244d857700701ee83dd47b98660262e10281f48cc92c8828084ee90f21ed609bc16300c709783138b180d502c8c332cb2296412c7a35fc6ef0cd42c845920b281657⟩,
⟨506,0x37ada6ece8027411607c0388184022005,58,0x6b591511ede051c94f888628385a8cabf960c2c224c686630d2e093414345e806fb0400053c033948b28fc07cc0fd145e1a2059406a816571ee83dd47b986602c8c58b820503e919923350b2216412c7a35fc6ef040209d6277413782c6018e12f06271630225e4c5c8790f6b⟩,
⟨546,0x69bb3a01700a004601fa0e004e822c0e2061008803c01a005,41,0x16481a5a2bb898d113619683e143f38f6f06b85830abd01470ebe5a8844305f828383d6c330163d1afe37781f48a02080413ac897931700de01c05e8050d029e27748790f6b081412f06271630⟩,
⟨445,0x37afa6ecd107f01fa0e106e02f011607103080dc022005,26,0x67212f32d4a34b401981bd1ee83dd47b9866007d22808201026f058c5208a95050d029e523c4ee90f21ed6102825e0c4e⟩,
⟨936,0x8743f81f807e83e41c20dc06c03041780b7,8,0x257650c897992d4263451a099012a0⟩,
⟨445,0x37afa6ece803f413a08b0388184022005,64,0x1ad645442e196a028584e94b508aee199659206958d2d0750349c950087c037a5870b07157e2af855e8b519320227e44a41110f741eea3dccb2216412c7a35fc6ef0cd4225e4c5ca68152a03ea01c00f5948207d210085e8050d029e102824d0200291e13ac4ee90f21ed6031c330026f09783138b1802c6⟩,
⟨546,0x69bb3a019d08c03f01f20e105b8274116071030804401a005,59,0x1f9867207542ccc332cb2416452ca018002ff09a122d415b07fa86f423f04b4cad7159b2c1c55fcabf157d2af83dd07b996442c8c5904b1e8d7f1bbc33ec1f48cd4140410082d5912f22522f400a7840a0934080027589dd018e198013784bc189c58c016312a0263e4c5c8790f6b⟩,
⟨546,0x34dd9d008c03f01f20e104e822c0e206101b004401a005,47,0x21e0ad189a1258817f89591650150444e8a30164815de2bb883311351f003db8111131f1eb658f46bf8dde07d244bc03811290828126810004eb13ba031c330026f09783138b1802c6254021f07ba0f731eea4c5c8790f6b⟩,
⟨310,0x1a6ecd104601f80f80708274116071030804401a005,40,0x2b9455f45738f8526c2339089a8a82026c2bb8b210d512cae59206960d2d1eb63ddcb2216412c7a35fc6ef026f058c44bc037807022524c5c20a00c70a1a053c4ee90f21ed6102825e0c4e⟩,
⟨310,0xd3767402300fc0708274116071030804401a005,44,0x3f400ccb4f96a519965a902fe0d102c8a594045100a32d3c088809b0bc0029e3dd07ba86602c885918b20963d1afe377820503e919a8280820104eb13ba43c87b5826f058c031c25e0c4e2c601de00378f73⟩,
⟨310,0x69bb3a00fc0708274116071030804401a005,55,0x56007b9157a1aaa170c7c2894a0bac21f089a875f11442bb81ad85f92c9007d44bb1650299c51fc6a81657291a5230a47813622523dd07ba8f5b0cc05918b20963d1afe37781f48a02080413ac4ee826f09783138b1802c6225e4c5c8790f6b00e01de00378f73⟩,
⟨546,0x4641f808b04000f8070030,15,0x17e44bb14ce1aa05234a47866013ba43c87b596462c8258f46bf8dde⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨163,0x34dd9d007e0274116071030804401a005,68,0x25644b009e4106c20d65614ac08f801f0a4e145f38f651a5c45447b7957a15042dd424d050d028e5a8820a020d0400053c11802222c84332ca2f16482c8a594095008a201464a7c443141c026c3d6c330040a07d2332466a16442c8258f46bf8dde140413ac4ee826f058c031c25e0c4e2c6044bc98b90f21ed61de00378f73⟩,
⟨310,0x1a6ece803f413a08b0388184022005,3,0x7e80de8d54⟩,
⟨163,0xd37674013a08b0388184022005,75,0x4cc85771196160e3390b0687e3234c50e09610c7918fc4c7c91211fd150425a869706fb2c8450705e0850d00ce332cb24014a0828053c68816452ca025d0a9414ce291654fc6a816570bf85200a3f147d290407cc05181361ee83dd47b98660262e5918b17040a07d2332466a16442c8258f46bf8dde1404100827589dd21e43dac13782c6018e12f06271630⟩,
⟨163,0x69bb3a008b0388184022005,36,0xabc083410e82d505be5940a4594972cae51f8a3e948203e601b82ce05870146031c13784eb0978100862702c60cc05904b1e8d7f1bbc58b8b18040a07d227748790f6b⟩,
⟨310,0xd91047011605902b007402800c,12,0xabc0b5416f86602c8258f46bf8dde0b3827748790f6b⟩,
⟨445,0x23409a02d00fc06e01b,5,0x5461120174c4ee90f2⟩,
⟨506,0x8003841b00cd0648274116060,11,0x55fcaf68f85185a44a489a912f1eb64c5c8790f6b⟩,
⟨1033,0x50011607d03880f8070030,7,0x17e450709760cc027748790f6b⟩,
⟨5734,0x22008b038812402200c,7,0x7b413802c60cc027748790f6b⟩,
⟨5790,0x7803841b209904581a8090037,9,0x16482c84234054110e021a035fc6ef0bd0⟩,
⟨5791,0x6eac1f808b03880f8070030,4,0x81253406a89657⟩,
⟨5792,0xe403a01ce0d806b83401920c4,2,0x9a71328⟩,
⟨5793,0x6a741f80cc03281840b8041,11,0x28005830c8d140855106a896572ca059205779642⟩,
⟨5794,0x6eac1f8065030817009a041,7,0x28005830c8d140855106a89657⟩,
⟨5796,0x1e40e806d03601a00c90608280132087,2,0x860168b⟩,
⟨729,0x69b049417904000e806e029010007402800c,17,0x2d90bf215180de856905c00b543ac072a0b382774a481531292e54c8a679536⟩,
⟨3497,0x12503e41ce0c904c8244110087,14,0x99c933027be3c2078613ee2b7c56cc7018da926f643447559431⟩,
⟨5797,0x5f00fa074032818409a041,4,0x14002c185800a04⟩,
⟨5799,0xcd108c42380d805c028013209604501f40c2005,8,0x1b9805cc76e8f3c2ae635a0b16962e⟩,
⟨5801,0xf084001f20e806c028013208a,6,0x733960e1ace55ccaf515ed⟩,
⟨5803,0xdd583f81f80bb05b0260100079034018405c02c,11,0x58c03bb84bc0f2c145c46f125e24803544a9b9657⟩,
⟨129,0x1babce802fc17607d038810406e031,48,0xa72260016f8bc129282d0c02880c702860ad80408453006c0058165833008f058b42f285e8097858b82e1963012c43dd44d0880e0ffc1fcc3181153189c311494f92a30f481dfc6ab12e5262e43c8884148f2938528caa59657⟩,
⟨5804,0xcd1046013008a030815c06e020,5,0x162cb458b425e162e⟩,
⟨5805,0x3757ac9cdd03f017609e04d02000e206a032818408203c01b80b8058020,19,0x525015b0539057e14802e096ac0b502e705ef096a12c43dd46270d51291e528caa21657⟩,
⟨5805,0x37560fc07402fc176078038810406e031,47,0x4f90967929b2c22582c9130f4128704698a188c7f2d5a3330696889b28c05920b2116402c7e1afc3b080811eea20b040707fe0c60454c9728a23144e5070622929f25464c5c87911080fec258838c87a40efe3544aa59657⟩,
⟨5805,0x1bab07e03a017e0bb03c01c4082031,41,0x1680150637340320d68002c0b2c69683a22c5a592025e162e2c8458c0b1f86c90eee58f03cb075b2d5a49789200f751058289ca0e0c4e188a4a7c951931721e444201f487190f481dfca479657⟩,
⟨5803,0xdd583f01d00bf05d81c4082031,27,0xad01668c6918e426486418c9b10345aac50496ad2a963558b2b8962134220389728c4e188a4a7c951931721e444203d2077f⟩,
⟨5803,0x3f01d00bf05d81c4082031,54,0x6ed8a8217a0107420700c0018e35a000903a22c5a12f0b1705c32c601e5453907f52c7858fcb2116481a205940b5589621eea20b04d0880e0ffc1fcc3180a1d22a64b94a0e0c4e188a4a7c951931721e444201f487a40ef01dfcb20963d2c762034920125e⟩,
⟨5805,0xdd503f017e0bb0388184082031,43,0x4e106960a820a1a01900a180c00f2a4b9495191532d56201c3bc1644058258f027588020ffc4c5c97700c7002458b868816412c7a58ec406924024bc1e903bf84bc2c6029c8b1f96422c9059404b10c4e⟩,
⟨5806,0x3755a6dce804601d20e105c02c01520a004c024411406102080dc014005,21,0x1430a1a383869610331bba4e1054100642c885178b20963d2c845920b2804bc1ad058b4b171630⟩,
⟨5806,0xdd569b73a00fc07482ec16c0b00548244100071030810405c02c,41,0xb5a17d82d446680ccd2a4e54fc1590d5029185228a44948f2d5c32d07ba9646058247f40a2079524bc58f0b1f96422c9059403bc1240262e507094f92ee189c0048b1716301a205904b1e8962⟩,
⟨5807,0x1b22d6384641f80b6040018407c03c01d00dc05c02c0140064014006,20,0x8f82dd42320b9617b425c05f6018d19a0333464e953f056452f4a550d5029145224a479646⟩,
⟨5806,0x3755a6dce803f01760b605802a4122080038818408203e01e00b8058028,40,0x28638385e810331bba376c54100642d5e5ab80a2141c0f2a4a7c92f077824800b04a2f163c2c7e5908b241650097831388fe931725dc35a0b168f7500300048b1716301a205904b1e8962⟩,
⟨5807,0x3755ac711804041f80f707803a01920be05b82c01580a9050025812208703081640ac019,22,0x8c9907717ce519c95e123416ea34b070b85010a1a2f40b220efb28bc5940ac90ef81d123734ae015f9⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨5807,0x6ea82300fc07402ec140071030810406e031,71,0x43d87d490311c6816e07070e1101b2050cb5788f022d420a867d92e423fa5ab463208fd2d58197c77d945e2bce3d1454100640582004868816412c7a12f062715802b245560ac995ad2b2a3be074496ae0ffc200898b92ee2c762034920125e100e1dfc3d20719105837346b4162d1eea1fd41d1162e2c6029c8b1f96422c9059404b103e9⟩,
⟨5807,0x375411807e03a0176071030810406e031,48,0x1a5847e02868bd017702878b578f452c88517874496ae0ffc200898b92ee07440fa4403871910581fd46b4162d1eea2a0803202c1002458b868816412c7a1e903bf84bc2c6029c8b1f8962189c58ec406924024bc5908b241650⟩,
⟨5807,0x1baa08c03f0176071030810406e031,35,0x31d464e8c871996481090692052d5e2a0803216440582594cb2287f509783138009162e2c6029c8b1f96422c90594068816412c7a58ec406924024bc1e904b1077f⟩,
⟨5807,0xdd503f0176071030810406e031,67,0x3bb81c00a6c264c16a068f097217d8326449c8cd0199a32746ab953f056454e06a800c029145224a4796af11fa5910b2302c128bc13ac06380121a205904b1e84bc189c3734b568e892d5c1ff8401131725dc0e881f4963b101a490092f08070efe1e9038c882c0fea35a0b16962e2c6029c8b1f96422c9059404b10f75⟩,
⟨5808,0x6b235379a208c83f01c20bc05c02c01520a6048821c10006101d00b805800a,16,0x1c16161c57705a816002fb06680ccd2a7e0ac86a8148a2912523cb231641⟩,
⟨5805,0x6ea81f80bb0388184082031,58,0x77e12082b2a568cad088731be2379877d8a8200c85ac080c941c110c5abc9498e892d5c5ab46e68d6823fa4b903ff080200240e88b169317097858b8977163014e41fd4b1f964228bc59201608d102ca025887ba882c07d21c643d2077f100e5904b1e963b101a490092f0c4e⟩,
⟨4616,0x6dc1e40c905b82c0152088,5,0xefc24105654ad195a1⟩,
⟨5806,0x4941b60c8032417c0b805b82c81600a6050024410e036,5,0xde61be250704398886⟩,
⟨5807,0xdebec8b53619007002c0140097048822010e08003081580a004f01c0080032014,12,0xc3a2dd457705011d9010306f8849a2c82523ca889648⟩,
⟨5808,0x3645ac70be05801c008003e81c40c20560278134082020,6,0x5cd0b7513cc18745800b38⟩,
⟨5808,0xd9103f01820bb05b82a414c071030810406200a,57,0x5df0660170c1b50e0e1d9040c457716b018c85ab047e96ae24102cc470c8efb1504373403210001ad000581d1162d097858b8b180a722c7e5908a2f164812c43dd441603e9100e5904b1e963b101a490092f0c4e1aa2523ca5195112a88595cb5691f5252628a031812a3⟩,
⟨5809,0x33a011e07903401920c105b82c01520a0048822810e061027810406e019,8,0xbbe0cc02e1836a1c1c376877d8dcd⟩,
⟨5810,0x67401ec0cd06082f81780b805b82c8140091044021c082031,6,0x6fb0ec82b4655a0407882c⟩,
⟨5811,0x1ac8d4de74023c0cd064830417c0bc05b82c81520a0048822810e06102080dc062019,10,0x5988e192d623beca2d96b2206220b08fa8dcd⟩,
⟨5812,0x37560fc07002000e206102b013408203a01700b004000a,15,0x2dd05ee82b7173418945f589e615f02c1058009e71aa25444aa21657⟩,
⟨5813,0xd91e6881f80cc06082ec16e0a905301c40c204c024010406e031,61,0x50d1a5a18a0b5892bf22d42b3c6ab15ad1c3202f84151595072431b47a28ef814e425a85f5920b1df62a08b1f8b9c1a2251805778aee12c420b0403963d2c762034920125e29465444aa209761aa247d451412e4254612f0b56148f2cae5ab46270630002c37346b4162d1eea0e88b1703e9⟩,
⟨5814,0xd9183e01e0080035018406e019,3,0x14344678d2d⟩,
⟨5815,0x6eaf647ac9cd103f01820b705802a414c08804001c40c205602080dc040005,25,0xa6c28705ad8acb8ef01aac469805f0c7f18da33304b50beb1a042e70688946019f65510b2b89761aa247d425e0c4e⟩,
⟨5811,0x19a207e03041760b705482980e206102080dc06200a,43,0xe48b598a72150458fcb2116b72d6a5ad06e680641ad000581d1162d2d5812f0b1709621eea20b01f487a40efe201cb1e963b101a490092f0c4e291e528cb2b96ad252628a031812e425465ac063208fd⟩,
⟨5813,0xdd5e9bc1f80c105d82dc1600a905302000e206102b010406e02e016008003200a,47,0x17021a8b9a03be2dd0283844d002a22d08230d621aac564cac90a6c1e844630a1c11a618da31fc912896a19985ad815b82b417382e744b10f7519f6523caa2154b2cae25d86a891f525264b9068696402c905180b21163f⟩,
⟨5813,0xdd5eb1f4de0fc06082ec16e0b00548298100071030810406e02e016008003200a,22,0xac90ef8244a358814e8cff002a077c4fa965a0a085ad47ba8cfb291e595c68696402c9e5920b21163f⟩,
⟨5815,0x358fa6f11806a02300fc07802dc1600a904502000b004101b808003200a,13,0xefc244a0a7467f81df13ea3434b2014602c9e5920b21163f⟩,
⟨5813,0x6eaf58fa6f07e03041760b705802a4100071030810406e02e016008003200a,21,0xcff11ee14345e816b72b2450ac6b10d67239a3a24b5a8f7519f6523cb2b8d0d2c9e5920b21163f⟩,
⟨5815,0x3757a6f07e02000f20710308104070037,9,0xbde2cd624806550a0919f65180b21163f⟩,
⟨5816,0xd91e9bc43a17e0be05e81f20b704382000fa07103501940c204101f00e806e005,17,0xce911323a8c5418939173850ac60d0c8812d43234647897611fa3434b21163f⟩,
⟨5816,0x1babd91e6eb34623010e83e41820b7054824410e08003e81c40d406102080f807403701700b0014005,31,0x39ec8090b320b822cfc2f28c06116c3558536143818fe31b4b5c153b19980ad4aa2154b2cae28a063208fd1a1a5900a3016422c7e1d84b181580⟩,
⟨2203,0x7e03041760b705481c40c204101b80c403000a,49,0xa6c1414226cb5c15972b243be09128cff2d6e593ca3016b02c843a24b200d0d2c7e37346b400160ec20e88b169630097412f07ba882c07d21e903bf88072c621fd84b116412c7a58ec406924024bc31386a8954b2cae5ab440107f3⟩,
⟨2203,0x3f01820bb05b82a40e206102080dc06200a,23,0x35a0744962d2d6658b8b180a722d6a226c4b10f7510581e903bf88072c8258f4b1d880d24804978b568630⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨5808,0x1a6e07e0304176071030810406c031,49,0x135f287a48848d316ae1df03bc0ab395942b3c516cad715ac2b5420a8af9916a1ddc139cb580e89203237346b403a22c5a12f0b1712a3252658c08fe875b14e41fd4166963c12c43dd44160cfb07d21e903bf8c4e25c850705140886⟩,
⟨5811,0x69bf34811c08c030417c0bc05b82c81520870308104078036018806402000a,32,0x5be0dfc5e0805122d4103001b15ad093456544398ef82410482c6ea8a8300c8031c273882c0fe618c0a0e0a28110c5920a3016422c7e47f400a8e89⟩,
⟨5813,0xd3783f01e00e905482000c2041,11,0x2a904fa8a831a5a482c91296402c905180b21163f⟩,
⟨5816,0xdd5eb241f808003881980b803c,6,0x639896a17d63544aa21657⟩,
⟨2532,0x1b23cd204601f20f207803a01c20d606082f81760b80580294140098030812408201c,15,0x1902530015224c55ec6b102c7258e56bcad595aa22d427907ba92e4⟩,
⟨2305,0x3757ac7d37e6904cc0fc06082f81760b005482941000710308104070010,35,0x3d2cad60a8322d424044f20cff13ea0dfc5d98bc10b502e70b5c0ca4285646987ba8c4e291e595c4bb0d5125c850705140d0d28c0593cb2416422c7e47f4b5a8cfb⟩,
⟨2305,0x1a6f13304001f80c105d82e01520a00388184082031,26,0x74015941ac456b0ad5116a12025aacb5a8f75105833ec1f488072c621fd84b116412c7a58ec406924024bc5ab43f992e4⟩,
⟨2532,0x1ac9d3789981f80e106082ec0e206102e8160082031,65,0x156811283788b5912a325262a0c6b40f9d053a40dc3cb00642c5a161c020814f2d5812f0b17163000cc1b20364966c12022bbcb1f8f7510581c643bf87a10f483138a4796570fe618c09720b0006fe58c43fb09620b500fa45ce0d512d5a4c7c96c8cff13ea201c67d96412c7a58ec406924024bc3444b279648⟩,
⟨2532,0xd6489981f80e106082ec0e206102e8160082031,14,0xb5616302d6029c84f20b9c12c43dd46270d51291e595cb568630⟩,
⟨2532,0x26612503f01760710308174082031,57,0x13741bb6483067f8a8213ea593c217027300aa35a000b0b75054c077cb1689f72d5812f0b1716302d6029c83fa82cd2c7e59084f2037f178250707ba882c19f60fa440396310fec2588b20963d2c762034920125e189c523cb2b89760fe618c098b8bda0b502e546a896ad⟩,
⟨5817,0x1a6e13383f01820bb0388184082031,6,0x44d87f5059a2588443129f⟩,
⟨2203,0x26707e03041760a90388184082031,44,0x14ba2e70311862204d413ec5590a8e15063c7414e84ba1df80e84b16959205940b2c16382c511365ad44160cfb07d2201cb1796310fec25886270d5129c25444b2b96ad0c60221894f8c6428c05908b1f96b9⟩,
⟨190,0x13389281f80bb0388184082031,56,0x257e3558b5900be073e5ae05778a831ad02e70b5a00642c5a0528b5604bc2c5c0e48b1800660d9059b044d8d2d2c905908b5b963f2d724a8c950129318c84a7c443096224803dd41f487190efe201c3d087a424bc3138a4794d02cae25d86a896ad0fe618c09721317⟩,
⟨2203,0x34de24a07e02ec150071030810406e031,55,0x4b08b070a832b5801908b504bc01020e48b1800660d9059b04b1082c07d21c643bf87a10f483138a4792e418fe23f8666141c25b234acb5b87f3194a31c85f5896a13c802f84bb15442cae201c6a896ad2c80593cb2416422c7e5904b1e963b101a490092f1317⟩,
⟨2203,0x1a6f12503f0176071030810406e031,43,0x4844b0891871e8224048d316b511364b6469588fe2d6e3dd44160cfb0fe64c5ca0e0ca518e45904b1e963b101a490092f0c7f199859005f5896a13c802f84bb15442cae201c6a896ad2c9e5920b21163f⟩,
⟨2305,0x34de24a07e03e41760a90388184082031,30,0x8c392cc12024c7ca0e16111e82469863f8ccc2c802facb2416422c7e25a84f200be12ec5510b2b8d512d5a5ad44038cfb105847f498b8f75⟩,
⟨2305,0x1a6f12503f01760a90388184082031,46,0x784933226c20e7c25d0a8315de14345520bd013cc27d468d0d2d120257007a091a62d6a47f47ba882c19f60fa4b1887f612c4313898b941c18fe3330b200beb2c905908b1f896a13c802f84bb15442cae201c6a896ad⟩,
⟨2203,0xd3789281f80bb0388184082031,49,0xdf42d5c3798ab3959e2b5c56a8541916a1ad0019027383a22c5a12f0b1712a325404a4c0bb16300f2c019836406c92cd8240444d96482c8458fc4b112401eea20b01f487190efe1e843d2125e189c523cb2b96ad25c84c5ca0e00be⟩,
⟨2305,0x35920e1064830415209104401c40d406102080dc062019,7,0x5a00b5b04e72c9020b067d8807⟩,
⟨5810,0xd9183841920c105f02f01520a004401c40d406102080dc062019,11,0x3c04ad6120c26e845a8b5b04e7105833ec40391fd⟩,
⟨2305,0x1a9bce804781c20c906082f81780a905002280e206a030810406e031,25,0x3300bbe170c598836a1c1e38646ed0ddd28bc5ac84809033105859048fe84bc189c37346b4162d074458b8b1803e9⟩,
⟨129,0x9281f80bb0388184082031,53,0x11a61dda50a89118ca42d6c139cb5c14602c90590854109011b9a01906b40016074458b425e162e01020e48b1816b014e41fd4166889b17d62790a0e00be25c84c5c4b10f75105833ec1f488072c7a58ec406924024bc3138a4794a32cae25d86a896ad⟩,
⟨129,0x1f80bb0388184082031,35,0x11fc2b8040c054a141cb2100c72c7e005830907612c5a13ac15f8be60c8c4bb851412ed097014c4040897629a0523c6a896572d5a3dd43fb09620f481dfc4038c4e⟩,
⟨190,0x1ac9cdd092c176080038818408203f,29,0xb76092c0358311857016c211fc249853118c6442487915110818523cb2b96502c90141c5f300c7002c58b49768f7509d612e03230c4e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨190,0x19ba12582ec100071030810405c02c,37,0xb610c46221824004780ae0167030900be08185444a68148f2cae594028396482c84031cb1f80160ec258b4275910917cc318c32312ee14504bb425c10f20a6225887ba8c4e⟩,
⟨2203,0x49411a02d00e803801b,2,0x29c8569⟩,
⟨2305,0x2000fd07d03e41b80c105f02f01600a0,5,0x15af2c3a45a898e92d9⟩,
⟨2532,0xdebec8f53a24a07e83e81760b005002000d605802a8140078038010007c032005,30,0x428152c123a20dc5cc80df1a5a24049d112e51aae0c142f40c9d12c44b90a9b965000a2017010704790818031c990141c110c0364a479317⟩,
⟨2532,0x6f5f593ac7d4e89281fa0fa05d82c014008003081680b005001e00e005c02c010007c032005,40,0x5f62bbc9d1090125ca2b1c6ab05df0bca34ac31000df021e539815782b613c8258897214ee2a225180b2796502c900a98033005100b80838990141c110c036498b8b7608f21030a4780c7⟩,
⟨5805,0xcffe6eb2ee24a0e003f41760b8058024406c02e,10,0x8b5166026404a8ca0e0796110c49789721317⟩,
⟨1295,0xdebeb2737410007f03f41820bb05802a4140098030810407c03801b8080032004,32,0x3ba06a82878000065e333015e85e50bb812442e0915322d44b90a4794a31a043444a300d562ca059208fe96111ace56a86b100152c5c58b400b0f75⟩,
⟨5808,0x1b2307f03e01e0080030810406e019,4,0x11705ad86969650⟩,
⟨1295,0x37afac9cdd09281fc0fd07802ec160098040018408203e01c00b80580280100064020004,31,0x2f40b3210122634143c91193252d605ab43bb96302c5c56a8b0891fd074258b46b10d672cd8005800a896224803dd4b179631262e523cb241460⟩,
⟨1295,0x66eb2ee24a0e004001fc0fd07802ec16009804882000c204101f00e006e02e01600a0040010,34,0xb32101217a045a869192a3253e5070b400f1d150601900330d340a1e5ac07ba92e4097458c48fe86bf262e5180a4796572ca05920b21163f0ec258c0b170962⟩,
⟨5805,0x6b27375977060828412208a03080f006e019,16,0x83210f428385850b82599080790122c6258b8a30148f2938595cb281648⟩,
⟨1295,0x66eb2ee24a0e004001fa0f005d82c014009804882000c204101f00e006e02e01600a0040010,10,0x972916a0a1e4b908fe86bf2c6058b84b11317⟩,
⟨5810,0x34de1c105c02c01520910450184082019,18,0x541920b00c836bc6e680152b28358816395ac2b545180a4796572ca05920b21163f⟩,
⟨5812,0x364610107e83c0182080030810406e019,3,0x5ac09929327⟩,
⟨1295,0x19bacbb89281fa0f005d82c0130091040018408203e01e00e006e02e01600a0040010,17,0x50f2d645ab47ba91fd0d7e5ad0b2416422c7e1d84b18162e12c412e8b189317⟩,
⟨5805,0x1b23cdd65dc3f00fd07803a01820bf05d826010006102080dc040005,11,0x4c685e816b002164b948a984ba2c62523cb2b9650⟩,
⟨5813,0x6b2737597710e87e01fa0f907403241820bb050821c06e019,11,0x59e8b32137317a04c687ba9460291e595cb281648⟩,
⟨1295,0xcdd65dc4940fd07802ec160098040018408203e01e00e006e02e01600a0040010,47,0x130416f837d00a20364107050d1a5a5ad48b516ad2b5a583caca95921b5e37549058a8300c8031c6b4001605960e8428796b42938523cb2b965028c05920b2111fd2c7e1afc3b09630097458b84b10f752c5e58c49721317⟩,
⟨5805,0xd64e6e84940b705082000f206101e00e80700370100064020005,18,0x16b837d00a2037c06c820e107e143498b80c71a225270a9b965a291e595cb281648⟩,
⟨5813,0x3593ac7cdd09282000fd05d82c0142098048821c100061024010407803801b80b80580280100064020005,36,0x208c41608d3136c257451a06918d2b2d5a5844ac995921e8a3be09058e8925263734541929f0d7e1d84a0e100f2000286c80b09621eea4b9098b94602c9e595cb281648⟩,
⟨5817,0x359210007e83e41c20c1054827813009104381c409004101d00dc062005,18,0x5e8131a0286583c5391595150636bcb4012231b9a20b0a30148f2cae5940b2412d9⟩,
⟨5817,0xd6487002000f905d82800e2061024010406e031,39,0x4c68b42137427062a0c36016b928384a7c951915322d44b6497203a2002c35a0b16850f0c601fcc3ff0802262e02f80408c4e100e1dfc3d2071907d21fd84b10cfb10583dd4b241460⟩,
⟨5817,0x35921c008002ec0e206102080dc062019,65,0x15802ac63f0c76509911bd840cca0e014315064a7c36406c0254047f424d029d22d4103010712e50a1a5ac0b5b0d2d2d725ad4032148f2cae5940b2407a12c8258f4b1d880d2480497897203a2059635a006380162c5a143c31807f30ffc200898b80be01023138403877f0f481c641f487f612c433ec4160f75⟩,
⟨5818,0x3647a9cd36e7404941c008003c01760b00548260122087040018408203700c8040014005,21,0xddb241850705e816b0253e050c97292a322a62a088b500640724523cb2b96501eea4b908fe9317⟩,
⟨5819,0xf907083241820b00548244114087,4,0x26e8376c80b120c⟩,
⟨5819,0x6a734db9d0125070023010007c83c81760b0054824410e0610208064014005,17,0xbd023f02ee07a2916a1d124a8c94f941c2d76483054100641eea4b908fe9317⟩,
⟨5820,0x10007e83e41e40c905f02f01760b705802a4134087,11,0x4ba49b910e623f056487a28e8524183dd49498e89⟩,
⟨5820,0x1a9cd36e7404ce24a0e004642000fd07c83c81760b0054824410e08003901c40c203e01e00dc05c02000c8050020006,32,0x16e816882f086220c462a382858a822d7815a40c104780832170c1c0101222d44a8c632129f25c847f498b9630291c5274a3b1489292e5228a86948b⟩,
⟨5819,0x6a734db9d012507002000fd07c82ec1600a9048821c100071030810407c03c01b80b805802000c8040014005,29,0x5e5131235542e192e522a645a880b141c2d780ac8aa29489291e5aec4b1164625c8006006391fd262e517868796ba189c33ecb20963d⟩,
⟨5820,0xdd4ec842320fe07c020007c03a01b80b805800a,9,0x99011c434b015915451aaa595ca44948f⟩,
⟨5821,0x1a9cd36e74038010007c03c81c20c105d82c0152098048821c10006102080f806e02e0160064014005,25,0xccb0bb848346958d2c1bb614345e80a8202860190b5e05c325ca454c8b5101612c43dd4b2216462c8258f497211fd⟩,
⟨5817,0x1c008002ec0e206102080dc062019,78,0x8dd8f4b150432d08740aa80ad2232497615352a4e033c20696bc291a5230458840c0a1a34b023c16570b860e00800101222d43a249519293253e5070b5e96bb1a1e5178b5d163023fa29c83fa963f2c845ae406396442c8c5904b1e963b101a490092f12e407440b2c00b0d682c5a143c31807f30ffc200898b80be01023138403877f0f481c641f487f612c433ec4160f75⟩,
⟨5818,0xd37e6e84940a104882000f207103080f80780380188080030005,29,0xb760b44178431106231774204820c858e019612982e0941c201e404880b1631262e12f0627149c29465444a9b96572ca05920b21163f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨5818,0x1c008002ec0f2071030810406e031,47,0x22dc2f28ccc1aac22e02e092e522a645a8b5d12e407440058b16850f0c601fcc3ff080201020fa467d882c1eea59008fe86bf0e324c5c05f08070fec54dcaa596572ca05920b21163f0ec258c025e16b9189c1e903bf8962⟩,
⟨5819,0x24a0fe04001fa0f906c82fc176061,8,0x2838317494f92f825464b989721317⟩,
⟨5817,0xe00400176071030810406e031,63,0x41608241191234c4ae8949929f230e403c8b516bb2634583cb0c95952b2656486d7922328d034acb5d164f28c05920b210dcd23fa58fc35f87612c6012f0b5c96412c7a58ec406924024bc4b901d10d682c5a143c31807f30ffc200898b80be01023138403877f0f481c641f487f612c433ec4160f75⟩,
⟨5818,0x24a11286402000fd07c83c81d00bb05b82c012208704001c40c204101f00dc05c02c0140040014005,32,0x1c322a0c599006413040e48aa5948f1aac595cb28164809785908b18163f0d901b008dd92bc257e23d869012be12c449003d0925e189c583896c9317⟩,
⟨5821,0x194811808741f20f207482ec13006102080b8058028,21,0x1657291e5940032164809785908b180a832c7e1b2036012212704258892007a124bc0b2c00b0f75⟩,
⟨2305,0xca4092846022510e87f032010007e83e41e40bb0580244100071030810407c03701700b0050010,19,0x5aec48092e918ba4fc08c3941c253e5ae898d16bd189c4b9098b82cb002c35a07ba960e⟩,
⟨5818,0x3820fd07083741600ac050024410e061,9,0xfa91bc444fc9d10c5a2ab056acab395ae⟩,
⟨5819,0xdd4ec844421e00e406a032010007e83e81f00f007403841b80d806082ec160098048821c10006102080f806e02e01600a0014005,28,0xc85af025e169c2c602a0c8ba86c80d80385c81b8e8024624f808db92de2638502c97b89620f424978afa9619245e49009721016⟩,
⟨5821,0x1a6d08c03f81f00f006402000c204101b8064014005,5,0x16422c902a08b580064⟩,
⟨5822,0x67443500e805c02c012208701d00b8058028,6,0xb210daf1b9a58fc35f8761⟩,
⟨5823,0x32ec23007903a01c20da06c0324114010,6,0x6e11033073e0e886b4162d⟩,
⟨5824,0x67443500e806082c012208701d00b8058028,3,0x47f4b5f06bf⟩,
⟨5825,0x1fc08003f41f00f006e03041760b9040018408203701700b0050019,11,0x5920b2116b02c7e4bb036012f723fa4b784b112e4⟩,
⟨5819,0xdd4ec874de22110e87803901a80c804001fa0f807803a01c20dc06082ec160098048821c10006102080f806e02e01600a0014005,20,0x15064dc4b3d00642d76050ca4792ec0a1a595cb580d2d2ca05920b21163f097858c0b600962⟩,
⟨5818,0x1000740384176071030810406e031,59,0x508c8d30e1f1de437343fa96bb2d825ae880b16442c8c5904b1e963b101a497816580162b7a57b048095672b5c48bc92012e42c3256acad795aa097858c0b6015942b585ae46b4162d1eea0e8828786300fe61ff8401008119f60fa498b80be100e1fd83bf87a40e3220b04b10c4e⟩,
⟨5819,0x2300d403c81d00b705802a4122087,2,0x77e0dcd⟩,
⟨5805,0x8003a0176071030810406e031,65,0xec021ec0a746f610e60430050ca4792ec2d5a1434b2b96b01a5a5940b2416422c7e1b00b5d92a325264a7ca0e16ba018e12f0b1816c0002c35a07ba95941202559cad7122f24804b90b0c95ab2b5e56b0ad516b9074458b428786300fe61ff86270cfb10044c5c05f07f612c40204403877f0f481c641f4882c⟩,
⟨5808,0x358f9ba0f406402000fd07c03a41760b0054024410e080038818408203c01c00dc05c02c0140080020005,26,0x5a8952a1670595c59916b62ca03864b2416b50978590856016302c7e477c36406c012c4490067d87a124bc313805f0cb4⟩,
⟨5818,0x1b23ce806401f00b0054828012208704001c40d006102080dc032005,13,0xb6c1c1c2d440a1952a291e1434b2b96b61a5a594067d8c4e⟩,
⟨5825,0xd9083e00e2061024810407402e0160064014005,9,0xaa81a58549c159165729185224a478064⟩,
⟨5813,0x8002ec0e206102080dc062019,56,0x2d6a5ae8b210a8015045b0453916b22c880b2c65a11fd24145ac048096192b54559cad715f02b5835a000b162d1eea0e882878802189c18c03f987fe2c8258f4b1d880d24bc1c641f4882c2b5e48bcad596b9248002049721317017c201c3bf87a40fec258867d96ad⟩,
⟨2305,0x400176071030810406e031,60,0x155054a84560aa42cae34b4b2816482c842a0cb1f87612c6012f0b5a920a2d6032d0b5689012ace48bcb0c95f02b5e56b8ad595ac2b545ae4b20963d2c762034920125e25c80e8800b0d682c5a143c31807f30ffc200898b80be01023138403877f0f481c641f487f612c433ec4160f75⟩,
⟨4618,0x1a6f08083e01d20c10548184082031,9,0xaa410082a0c696920b28c05920b21163f⟩,
⟨5805,0x6c873a011807c026012208f043818409e04101f00dc040005,13,0x1657294634b0197850d0bbe11e00a185c31bd80da825e1630⟩,
⟨4618,0x7482ec152071030810406e031,69,0xd2c0a1a595c20616af093406749a68de52d5a2ce059892091c323774a2f16482d7a5ad006396ac097858c0539120a0030005850f0a242d784c9c99282cb2c8c5910b20963d2c762034920125e1b9a0e887448d682c5a143c31807f30ffc2008627071907d233ec4160f75253e5070990090101024c5c05f08070efe1e903fb0962⟩,
⟨5805,0x69b73a0230116887423010107e83c01820bc05b82a413009104382000c204101b80c4014005,23,0x5ab459888e72c90068cb5e96b411e012f0407963010585910b20963d100418c000c1327144e4c9450f0e89⟩,
⟨5807,0x34de10107f03e0182071030810406e031,16,0x116e2f706660bba2a9654dc45c08041aac595c69696502c905908b20163f⟩,
⟨1295,0x176071030810406e031,51,0x5ab4acb95962b243be09050e891b9a29c83fa96af253e5af0a0e1325264e4c804808d68002c0b2c1d1162d0a1e3dd44160cfb07d21c64b2216462c8258f4b1d880d24804978627008110041ff83f9863025c84c5c05f08070efe1e903fb0962⟩,
⟨2305,0x34dc0bb0388184082031,45,0x1423234c50f47780ef8245e565040795ab2b5856a8777116a1d12373480b0d68074458b4b1712a32c6047f43ad8a720fea58f09200f75105833ec1f492e426405070443050f01024c5c05f08070efe1e903fb0962⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨2532,0xd63e9bf3a024a07e83841760b00548244100071030816008203c01c00b8058020,38,0x4f20b3817ce4b9859905c326e245a86f80dec1bb65ac86ed120b23fa4b9099014601ad0405898b90331506019016584bc189c0058b16962e2c603dd4a4796572ca05920b21163f⟩,
⟨2532,0xd63e9bf3a024a07e82ec16008003c81c40c204101e00e006c02e01600a0040010,41,0xdf41bcc5ab8ab395a02b5c56b08b512a325404a4c3cb06c913c82a0c03210161ad00058165850d074458b425e162e2c6049789200f75189c4b90990141c110c4c5ca4796572ca05920b21163f⟩,
⟨4618,0x1a6f08003841820be05e02dc1640b00548244114036,20,0x28564698a1e8ef01d12373443496bb2b283588acf15af2b5856a88b5101628c05908b1f91fd⟩,
⟨4618,0x33a20bb0388184082031,43,0x5acc6b402cb09740e841d1120a25464a4c3cb07770d7e49789200f7510580fa438c962f2c6231383ff12e426405070443050f01024c5c05f08070efe1e903fb0962291e5270b2b96502c905908b1f8901⟩,
⟨129,0xbb0388184082031,51,0x4c68b42137427062a0c0321016002c0b2c1d1162d1a5612f0b1709e42c604828a4796572ca0593ca3016482c8458fc480941c110c143c31807f30ffc4c5c05f0081189c3dd441607f612c40fa438c87a40efe201cb20963d2c762034920125e⟩,
⟨190,0x6b2443a0fd07c83dc1760b704001c408203e01b80b805800a,19,0x24f46a1153b113a22d015a8c731320323c6ab12bb257e2588aa596572ca059206aa0d20⟩,
⟨1295,0xd64892843a1fc07e83e81e80e105d82dc122087,16,0x1c204f38297913f27b644482b492f721cc4b9094992a326404c5cac01574⟩,
⟨2305,0x1ac912508743f80fd07283841760b7048821c100079038810407c037,13,0xc73113a22e06ab0d4225d8143ca1c8c8f2a96595cb281648⟩,
⟨190,0x69bf3a00fd05d81c4082031,50,0x66608d91170355871c0ca42846240469680be11e0203cb0c959e2b5e56acad5116a264020b03d2077f100e5900a3016502c905908b1f8c3910044b9044302cb1ad058b47ba9016074458b8b1803e9187e4a4c951929f188a020498b92ee⟩,
⟨2532,0x34de21d07e03dc1e00e405f02e016e0b20438200082037,14,0x65508b811be34b471c12bb28465180b2816482c8458fcacf08f0⟩,
⟨4618,0x69bc1f80f003c8190082037,8,0x195459ac50494602ca05920b21163f⟩,
⟨2532,0x1ac7d37e7403820fc070830417c0bc05c02dc16408a038810406e031,43,0x361c4708dcc0978038445a0c7313202a0c6ab0894257e4c7c695920a191e2790690080f2b5e56a84160cfb100e5180b27948f2a96595cb2816482c8458fc4010630002c35a0b169016074458b8b1803e9⟩,
⟨190,0x34df9d005d81c4082031,33,0xd2d0fe24c7c8b509e4017c4a8c9499016253e221897203a21872311498b962e25dc58c07ba882c07d25904b1e963b101a490092f0c3f01025920b21163f⟩,
⟨2532,0x69bf374100070830416e0b0054828411407801c00dc040010,26,0x6918a8317a009cc14e844f006c005816584ba09220e841d1037f229842d080b162f2c625180a4796572ca05920b21163f⟩,
⟨2532,0x34de0c105f02ec16e078038810406e031,45,0x11eb238e4af06ec11bb1df83a24b0715941ac456bcad615aa22d4279098f92e40c603dd441607f607d230fc040888c23fc488c695964f2c8258f4b1d880d2480497835f80be12c41c643bf87a428c05920b21163f⟩,
⟨2532,0x34de0be05d82dc0f007102080f006e031,53,0xe590c861990309089f1aac50848fc15972d7c35a01d1162d27e2159889712ed25d643c8298931713c83dd441607f607d2201c61f808129a0595cb28088c23fc488c695964f2c8258f4b1d880d2480497835f80be12c41c643bf87a428c05920b21163f⟩,
⟨5803,0xd3783f0176078038810406e031,61,0xe590c861990309089f1aac5084965960f2b2a564cac916be1ad00e88b1693f10acc44b851412ed25d643c82988c45253e2790b55922323fc34ac7ba882c0fec0fa440396412c7a58ec406924024bc30fc04094602c9e5340b2b86bf017c258838c877f0f4825d86a896502c905908b1f888c⟩,
⟨4618,0x69bc1f80bb038810406e031,23,0x2e385bb0bde12d427a8655120a13ea346850496ab19f6201ca3015372a88595c4bb0d512ca05920b21163f⟩,
⟨5803,0x1a6f07e03c01b40d005802a414c08704001e40b4041,10,0x741120b15062a805e809f52c905180b21163f⟩,
⟨4618,0x34de0fc05d81c4082031,61,0x3909f409cc2758a830c8c12e074108592446304469596ab1d1237346b40016207c0e88b16910822120afc5f312ed25d643c82988c450f2c22189050f75105833ec3fb03e9100e5904b1e963b101a497861f808128c0593ca4796572ca05920b21163f0d7e258838c87a40eee02f83bf9240⟩,
⟨5803,0x34df9d1cdd092c2000f905d82c00f006001700b0050010,19,0x565cb0896be1ad047e81d1162d18224bb49758f7523fc488c35f896228c05920b21163f⟩,
⟨2532,0x34de0bb03c01c4082031,32,0x2546279094f88860ffc311498b96ab284034ac41607f612c40fa438c87a40efe5904b1e963b101a490092f0c3f01025180b2796482c8458fc05f120a⟩,
⟨5805,0x67442000e8070830417c0bc05c02c012208701d00b8058028,5,0x15ad2b2a45a8b601016⟩,
⟨58,0xd64eb1f37597707c03841820a101b8080020005,18,0x2882e00074143025d010b01960dfc894914c216858c4a47949c2cae5940b24162e⟩,
⟨5805,0x358fa6fce8e6e84ce10007403841820bb058021c0f202e01600a0040010,30,0x5418f4b01ce46ec25d15ac1c9445a801d03a22d5a3dd4b189460291e595cb2816482c8458fc69a088623ea4b9095180151d121afc4b1129f⟩,
⟨58,0xd64eb1f37597713384001f00e106082f81600a90438080030010,7,0x392825d003a2c62221894f8015⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨58,0x358fa6fce8e6e84ce24a08003f41c20bb058021c100079038810407c02e01600a0040010,49,0x1043227e3b008848df60a1e50f483291b728463bc0480957b2b285678b0e95ab2b5856a8777116a1b9a40581d1003a01ce2a0c90596ad1d1200549201460291e595cb2816482c8458fc69a0886252647d435f896225c84a8c98b929f⟩,
⟨58,0x69bc4ce24a05d81c4082031,43,0x59808b503a12c5a56a86b40d6200744a8c3f892e40c60200898b8f7510580fa4403962f2c621fd8b20963d2c762034920125e187e0204b2416422c7e48284f2088623ea4a7c35f80be12c41c643bf87a4⟩,
⟨5805,0x35920e106d03241600a9053024410e060,6,0x7410c3b241640ccb241460⟩,
⟨58,0x34de26705d81c4082031,40,0x17322dd848b0aa011462aec54196ad1d1235a01d1162d17cc4bb4975803a253e22187ba882c19f61fd81f48807187e0204a9b96572ca05920b21163f0d7e02f84b107190efe1e9049509e4⟩,
⟨5807,0x6b273a226612583e81000790388168092038,10,0x4850b5115402aec5490cfb2a54595cb281648⟩,
⟨58,0x1a6f05d81c4082031,56,0x25ea4e949d10fa925bc3ae8a1596be1be83a28b0d155c2b2e55a0b568e981b8430ec9058a832d5e37346b4103e074458b4883910917cc44b897692eb21e4311401d092a13c8482835f80be28c05920b210c3f2c7e49007ba882c0fec25881f487190f481dfc4038081⟩,
⟨190,0x35939d00d483841820be05e02e016e0a0040010406e031,20,0x199826406ab08fe1a40459c8b5080f2b5a565caca882c1004340868894602a96595cb281648⟩,
⟨190,0xd64e7401820be05e02e016e0a90530244110080030010406e031,18,0x4150eee287a1fc4a150d2d234c48947780ef8017c40586810c411a225180b24082c⟩,
⟨2532,0x67404600e9072030417c0bc05b8280082031,4,0x285050f4a2d880f⟩,
⟨4618,0xc803f81f80f807b83c81e00e907203841600a0048822010e060,23,0x3ecc88f0f061c1230d09ac93e527cc4f586f0941427c440f09af96092bdc57a0aee95bb2b605098a11943d⟩,
⟨4618,0x34db9d012503c01d20e407082f81780b2054824410e080030010407403101700b0014005,39,0x107454105c31bcc39f06fb08052414517806384e72d784c7c99004bc22ce3bb872895af2b4655a04f2082c2c885918b20963d2c602008b2100be1d12373494f8886188a30e480b1317⟩,
⟨4618,0x1a6dce809281e00e907082f81780b2054824410e080030010407403101700b0014005,48,0x83a050c2e18d9d27ca38409f313e22d78459c226880f2b5a55c882316062b00565caca95962b2656485410ef0240850d08d31219286e50c4905082c2c885918b20963d2c602008b2100be1d12373494f8886188a30e480b1317⟩,
⟨5808,0x3539a6dce804601ee0e8070835c1820b705802a412208a01c00dc04000a,25,0x3604e62a0823c04bc1bb6170c6ce93e51c204f9800b10162b005648ab915961df03a246e68d682c5a58b8b18145b⟩,
⟨1053,0x19d0125046013c098024810406e005,6,0x20e80c7028612f0b1805c3⟩,
⟨1053,0x1a9cd36e74043a1cc0e2066032018c08c04041e40ec07203841900bb05b82c013c0960488220082037,30,0x873139115d44ca458b8fa91bc44cbc9f993b921b0418076e8d911bf81074541124025c800586b4162d2c5c58c07ba92932546405898b92ee⟩,
⟨1053,0xe105d81c4082031,80,0x2862f407308ddb083a48d86f61431033a4f889ab16b02d784c7c99008f028b6459c8b5080f2b5a55c8ab395f52b9056c4aac16062b2e5654acb15932b243be09051016105833ec3d2077f2c885918b20963d2c762034920125e059a20083f986302526006000b1642017c4a8c7448dcd1ad058b47ba929f110c311497203a22c5c58c01f48c39262e4bb853907f5007425880408807⟩,
⟨2047,0x6b1c1fc0f807001c40c004101f00e006e031,24,0x16da2e9c45a08b711b2241c4678ccc0ffe22e06ab08e419f6201cb278d02181e30f4a9b954b2cae59406968c40⟩,
⟨4618,0x67401c00d806082dc1600a90438180082010,10,0x76e8d9b1c760e9025e04f31b9a0e88b171630⟩,
⟨2047,0x1ac7ce8099c1f00e006082f81780b8054828010e0710300104062005,33,0x13661df0429870715672b2857700a195ae2b583bb8414916b10081ffc69688020fe622186e683a22c5c58c0744948f2cae59406200bd024144a7c1f4882c⟩,
⟨58,0x5d81c4082031,47,0x4fec8b5080f2b5a565caca8ef824461ffc5dc0bd02414523cb2b9650187a310020e92a31d1237346b40016253e4b901d1162d1872311498b962e25dc58c053907f500740204b20963d2c760fa4406896224bc49007ba882c⟩,
⟨129,0x3e41e20c105f02f01700b00548298140088,6,0xad6959522d43be0991121e⟩,
⟨1053,0xce803e41c00d906082f81780b7054829814008803801800b0031,12,0x2b5846ec8b513f725784fec40b0c3e19e0020441612a0⟩,
⟨2047,0x1a6c0e083e01e40e006c82e016e0b00548280110087,7,0x429872815d90dde56b03ac0e89⟩,
⟨5808,0x36fdb2111283e01c00d905b82c01520a0044021c0e006a,7,0x32e88530ef81ca05764aca0e89⟩,
⟨5810,0x6dfb6439d007c03c81c00d906b032417c0bc05c02dc1640b0054826012c091045022010e0700350160082037,24,0x2cae3300a47903402863c1c6f60eab1bce41dc823134127b241a885395932b245770ae00ef81e8a32e800a8e89⟩,
⟨2335,0xdbf6c875359d012504041f00f207003641ac0be05e02e01640b0054826012c091045022010e07002c0104070020,15,0x34b0b2b891f291e038054216b20978221894f941c002a58c066e163d⟩,
⟨5811,0x364211908083c81820700350160070037,6,0x4450cc02a6a595ca46948f⟩,
⟨5812,0x1f60f8072032018c08083e01ee0f107403581920c606082c01580a004e0244110087,9,0xfb424e43ea4a1f8f071bc44f8881a1324⟩,
⟨2047,0x36459d007003641820bb05482801100870300160082031,72,0x17322df448e83322a6e528cb2b8cc019725ad065d0b330b864d786f80dec1bee0da8aee15c02c0c418075f0d971ca236447278d9b123e5808aac95652d601bd83ff83a207c43370b1e93e511e03480b208d02102c31086200c10187c25889200f751058203840107f30c60221894992a0188858b8b180758083a3a24951929f283828a0972003a⟩,
⟨1053,0x19d007003641820bb05482801100870300160082031,31,0x3b3085315671bd857700a795ae02863bb8414916a291e2010b2b8d2d19e059403ff841d105800e8972088625464a8000a96301d124a7ca0e0a28⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨1053,0xce803801820bb05482801100870300160082031,11,0x3b746cd8e3b097813cc20e882c253e50705141630⟩,
⟨2047,0x33440e0054822410e06002c0104074031,11,0x5904620163d2ca00f88b2b83a2291e37344fb162e⟩,
⟨2335,0x6dfb6439d00ec03e01e40e006c835817c0bc05c02dc1640b0054826012c091045022010e0700350160082037,2,0xb5910a6⟩,
⟨2335,0x1b7ed90e74045022110e87601e40e006c82f81780b805b82c81600a904e026012c091045022010e0700350160082037,11,0x41688c89046234c4fe495d891f27ca41e0744959e⟩,
⟨5808,0x43a1f80f807603901900c604001f20f607903c41d00e006c835818c0b805802b015209c04c024411c088,11,0x3ed07d48f0724e23df881a1423214650e09ef92d7⟩,
⟨5808,0x21d0fc07c03b01c80c806302000f607903c41d00e006c835818c0b805802b015209c04c024411c088,6,0x78393412068429c85316b0⟩,
⟨2335,0x6c8b3a00e006082ec1520870300160082031,55,0x5ac04780e401c8237c448f96022c1e576cadf95672ab05650aca95962b26564877e96701996330068096572000403c1d2120a07440f8866e163d2c8234086200c10187c49007ba882c00744b90443129325464a8094f941c14503110b170a1e083a1ffcb180962⟩,
⟨5810,0xdbf6c8c3f810007d83c41b80bc05d82000f207602c0104070037,13,0xccc18fe22e097a12ec1908354448e89f4176c54dcb2b9650⟩,
⟨5813,0x4420f907b83641780b80590290142099,3,0x41189fc905f⟩,
⟨1053,0x33a00e006082ec1520870300160082031,61,0x11f82d6a469895d8d2b2d64348083c161921cc5678acb95932b243be06768d0205a2303c61e80c800dc59045ff05872c7a05488558e3b07c427dc1d10bb82938523cb2b8cf02ca0593c48f8a1e083a1ffc74489621eea20b001d080e0fe64b90443129325464a8094f941c14500054b171630⟩,
⟨2047,0x1ac8d4de74038217e07c83c81ac0b705802b0140099048822010e08003f81d80ce03e,14,0x4c60b420bc02cc46f805bb1d80399882f0d912b0056a8ab815ac⟩,
⟨2047,0x3591a6dce807042fc11807c83c81e20d606082ec16e0b0048822010e08003f81d80ce05802080f806e020,17,0xecc150437b0070014309781ffc9200f752c840054b18163d177028a0ab395ae⟩,
⟨2335,0xcd104601220890438160070020,4,0x82373014e8015⟩,
⟨2047,0x6c8f591a6dce807041f20f707903c41820bb05b82c012208804382000e405802080f806e020,14,0x63687ff1320355864792b2257e4aeca47954b2cae5940ad50d20⟩,
⟨5810,0x36461f607f03e01ee0d60400160082037,4,0x19484f884540d2d⟩,
⟨5817,0x6c8c3f810007f83f41ee0f207882f01760b7,5,0x143525f250a897612bd⟩,
⟨1053,0x19d007003041760870300160082031,58,0x70d8a8227ca2290b5908b82d72354465a09f4176c34b43ff891f1a40203cb0c96062b5e56b8ad595aa22d42ee0a9b948f2cae22246781650181e30f462016412c7a1fdc415841d2c60258892f1240105800e840708020fe618c0972088625464a8094f941c145030fcb210c41⟩,
⟨2047,0x36a1ac70db03801ae0be05c02dc1640a604382000f2069030016007c038,20,0x17ba2db44c609931732355864d09112566348064b10781d4239005d995372a96595cb280c40⟩,
⟨5810,0xd9187f03ec10007c03dc1e40f106b02f01760b70400160082037,9,0xd512d7227d0b590d202a6e595cb280d2d⟩,
⟨5818,0xd9182000f207603501a40b003e01c00dc064016,8,0xd6e324022f091d298654dcb2b9650⟩,
⟨2047,0x34da10007c03c41d00e005f02f01760b805b82c015208704001a80c005802080f8070037,37,0x8e4287c471c64b0c9c2d74390424d10782d641ffcb0e960b1e8a48206ea8a82114822b041f8d2d1eea4a4cb210c411d12593c6660d02187a303ca9b96572ca03100b20963d⟩,
⟨5821,0x34dd9d102080e8062011,3,0x1d841ef03db⟩,
⟨5825,0x334997707b030417c0b705802a410e015,7,0x42ac72585850974031c0640015⟩,
⟨5826,0x10007c83d81e40f107403801820be05e02dc1640b005602a4122087,26,0xb580e401c8241e06fb11f82c04583caed95bf2ace5560acf1007201e565caca15952b2c564cac900811c3837349500e89⟩,
⟨5827,0xda86c8c1ec0e805f02e016e0b205802a4132087,6,0xacf159220f039c471d8e89⟩,
⟨5828,0x1b50d91ea733a39bacbb83d81e40e806082f816e0b205802a411408702c00dc04000a,16,0x51e5654ad195a103be39f025d010b2d864a80b1880151d12523cb2b9650⟩,
⟨5828,0x6d43647a9cce8e6eb2ee10007c83c81d00c105f02f016e0b205802a411408702c00dc04000a,25,0x112220b4042c82316b523225654ac991f822d43a007a095ac287046988dd942a25785b1095000151d12523cb2b9650⟩,
⟨1053,0x7003041760870300160082031,59,0x41608231191287047e083b92bb200e403c95e08f02b2e564cac900812d8438706e683a22d885af43ff8ccc19da34084448cf0181e30f462016411d1258f43fc0cda2c6e10744b112401eea20b001d080e10041fcc31812e4110c4a4c95192a0253e50705141634059a30fcb210c41⟩,
⟨1053,0x3801820bb0300160082031,36,0x2cc812e8809100b07285af4a4796302cae58b88b5088919e05940b1695aa182630506b40d62083a58c4b1a0c3f12c43dd4416003a0fe64b9044312a325404a7ca0e0a28⟩,
⟨2047,0x1b23cdd65dc3800c105f02f01700b004882280e006a02c00e006e019,9,0x16642cc640488b5148f1110595c6781650⟩,
⟨2047,0x19d1cdd65dc4942300e006a01c00c105f02f01600a9048822810007003501840b003e01c008003200a,47,0x263046e05e5192a35549d993b5166233a42e2927415043c6c78e8efc0b8248746659012198034048b5150d2a8a595c48b948b2912523c0ef828f2c84343ca2f16480ffe2218950129f28385910b2316412c7a58dcb02962e⟩,
⟨5731,0x6a03300f705c02dc1600a90500264110037,5,0x10651da63bc047808f6⟩,
⟨2047,0x19d1cdd03801820be05e02a411408603801a80c205802080c402000a,29,0x88819e02014b31916a1e30401c25d07ff074258b4ad515922adc35a06b10d671058203840107f30c602218950129f283828a0b179631⟩,
⟨5731,0x1b230d403c81e20b705802a4132087,7,0x50a890d11a61df039a87448dd2⟩,
⟨3217,0x36479d107b839c16e0800350160082037,6,0x64888a8257a4af0652164f⟩,
⟨5732,0xf805f82c010007883a01c00b004001fc0ec06102c00f804001f,6,0x93a0ce916d8263031185e5⟩,
⟨5828,0xd91e6e81e40e006082ec1600a904c821c10007003501840b004101f00e0040010,38,0xb5912b3257e3558b320d2020f05808b0c921c2c0c5678aca15932b24598c2e0962e074442c08038e4a2a965444444165719e05940972088625264a8c9500e891c764a7ca0e0a28⟩,
⟨5829,0x37afac8d3687c02000f107403941c00b004001840b0041010007c03a005,13,0xb31273017149398a82274849a857701012a225270b1e9642⟩,
⟨5830,0x6c8b58e16007002000c2058028008003e01d,6,0x5ba85a20bc218883118592⟩,
⟨5831,0x6b235361f008003fc1e20e807282c00c2051,8,0x15e62bb859893a4276a49cc93a0b6c⟩,
⟨5832,0x6c8b4db9ba10e83fc1f00f107283801820be05e02c015209904382000d406102c0104040010,47,0x49a85410aee117a0404a9994972a1a5430b6316c7199634b068096572d8a17042c2962e074442c08058e4a24384c9044312a02c8858c400a8e6d1a1e5904b1e96422c90390cad695952c0456507350e351c764a7ca0e0a28⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨5832,0xd9169b737421d07f83e01cc0e006082ec1600a904c821c10007603801a80c205802080e0040010,38,0x889111d2746418097c92f721cc411897613271a3c354448e89f42a6e595c6600cb92d905864aef15931c8639a8a118e3525c84a4c95016441c7639b4951929f283828a0b20963d⟩,
⟨5832,0x1b22d36e6e81fe0f707003041760b0054826410e08003801a80c205802080e0040010,27,0x54dc5db16571a563404665942c1968469877c0e6a2b245b2095e92bf2c883a246e90e6d25464a7ca0e0a281a1e5904b1e8d20⟩,
⟨5833,0x4380fe07b83c81700b705802a4132087,16,0x27c458249fb93e5284c3b50a1e91a620ca3be073515922adc3a2471d8dd2⟩,
⟨5834,0xd9169b446021d07903a415208003801a80b0037,13,0x15372cae22f46618cc019702a0090e16441a04343cb20963d⟩,
⟨5835,0x37afb22d3687c02000fe07c03c81d00e507002c010007003501840b005602080f006e02000f8074028005,13,0x8a51aac2dd46600cef08325b14a9b949c2c885904b1e9648⟩,
⟨5835,0x6c8b4db9ba10e87f03e01dc0cc03f81f00f707903a01cc0e006082ec16009c04c822010e08003801a80c205802080f0040010,49,0x139824e64474a1a92f41980595cb658d3c1a8a43982c985c10b0a58b87e983a2089a42c08038a1e1da83b7447313e517664f989eb13e224bc4b90443129325464a80b2216412c7a58c400a8e3b253e5070514155d2ae85818b091423⟩,
⟨3690,0x3645a6dcdd03f81ee0e607003041760b0054826410e08003801a80c205802080f0040010,34,0x72516b527f6286495916cb2d945808ab916192bbc565caca15962b26390c735107728464b9044312931d1238ec6e916c91cda4a8cb20963d25404a7ca0e0a28⟩,
⟨5835,0x1b2111087c03b010007c03c81ce0e006c835819e0bc05c02c81600a4050826410007603801a80b0038,11,0x54dcb2b891d198032e4935935e27b23478823105f⟩,
⟨5836,0x37afb22d4d89283e01ec0e604001dc0e807203801b60cf06202c015808c04001840b0041010007c03a005,13,0x12351f202b7c93a138b16d82bb8b6301012a225270b209648⟩,
⟨5836,0x3645a6d12504001f00f207703a01c80e006c035819e0b805802b0152099046021c10007003501980c2058020808003e01d,44,0xce854d00ad01191918339045e8c79157849e86658d2c19803404b2b96cc265e2a0874f13cd20c03b504431644002a38ec68796412c7a5908b2415b12b9057d4ac995722b2c5808aca0ef81ba43a2494f941c⟩,
⟨5837,0xdd56a734da1f008003e01e40ee074039c19e0b004001c80e006a02c00e0048005,19,0x19d0a9a015a155432304810a8219c831e4935927a199634b06600d012c885904b1e8ca4⟩,
⟨5835,0x69b737410007b83801820bb054826410e06a02c0104062010,87,0x2dcc2d104832a44189c19784190f321e9c2f29511294652701998d562cae5b3434716cb2d9803202e08b4f0b0a58b87e98f96074442c08038e4a24bc49009721628110c4a4cb2216311a1e5908b240d202aba50c465212bc256250fc1b5019926b838ecb6492a000300054aac15932bb65808aca0d972ae4565877c143d1cd45b20b620e6d25465904b1e87f31004107431807fe101c00e84160e891ba44a7ca0e0a28⟩,
⟨5836,0x8741be0db05f02f01760b2,3,0x43988899402⟩,
⟨5837,0x1bd7d916a6f37427e0e706401dc0e006f036c19e0c906302c014009e04e021c10006102c0104040010,17,0x167927162db057716c6020217042c2962e07443864b209631002a5920a4e1511⟩,
⟨5838,0x1b7ed9085e01f00f007202000ec07003501980b0038,4,0x191824746328cb9⟩,
⟨5839,0xcf03781b60be05d828013e087,2,0x8810e79⟩,
⟨5837,0x3645a9bcdd09f83e01ce0e407103200f207703a01c80e006f036c1a80cf06483181600a004f027011008704001c00d406102c0104040010,11,0x4ce099c967924e43c1c9b20cc02cae5b34b221641⟩,
⟨3690,0x34db9ba07b83801820bb054826410e06a02c0104062010,74,0xa9b96572d9c3300b5a0fd32d9a5b3cb66135e279a418076e8d91143c5b2c6cb96022bb656fcab915672b625560aca15962b26066477c135c287e4ac4a1e92bc194850c473516062b9a5574ac016c92d90348092f12400ffc4b90b141293254059107448018002a38ec6e90d021a1e5b1020e86300fe62008407003a1cda4a8c94f941c14505904b1e882c⟩,
⟨3690,0x1a6dcdd03801820bb054826410e06a02c0104062010,41,0x1537117a595c6618cc01970487477c0a822b2a4820ad195a120f039a868116421a1e5920b620e6d1ba438ec416003a101c20083f98630110c4a4c95192a0083a5910b20963d1d124a7ca0e0a28⟩,
⟨5828,0x6f5f645ac712503a417c0bc05d82c81600a9048823811008003801a80c205a02c014407c03c01b808003a014,29,0x8c8131c35589760d4516ea35448758b580b4416a02b482df05aa0ca475d1568197033184648cb42c883408687945e293854dcaa58b6c⟩,
⟨2252,0x1babce887e03e017808003ec1ec0e806682ec16e0b004882000f80700350160092037,12,0x11982aec65c8d5620504bb095f0d512c885904b1e9637⟩,
⟨2252,0x1bd7d9167473740f607003041760b0054828413008704001c00d406102c012408203e01e008002000a,64,0x276650b093a16c51996330068088cc21cc16a02b482df05aa0ca475d16022c1e559caca15952b2c564877c16c41be02bb85988b6c02021714b630419019612982e0900f202437341d104bc09740190972088625264a8cb221631002a3a2494f941c14505920a2f0d0f2c8258f4b1b8a1e291e5270a889537⟩,
⟨2252,0x1bd7d9167473740f607003041760b0054828413008704001c00d406102c010407c03c01c008002000a,71,0x35442d412ba05be429c660032926644cc4b580f7e1e0e3c305b60aee2d8c04042e084a609781030065900f074455600858e401c821268ac995922c225814aee15c01cf837d883c0ef81e8a48206ee8dd519742a0846615112938523c9200f75110c4a4c95192a02c8858c400a8e89253e507051416422c903408687945e2c8258f4b1b8a1e⟩,
⟨3966,0xd9169b44601f00e4064031810007883a01b00c605802b013809104702200c2051,17,0x13b3166250a054513a41f522a0893a12731d743c305b6145e2c8258f4b211648⟩,
⟨5828,0x1b4ed916b1f3740e004f026010007903501840b00500248104070037010007402c014,11,0x170425e16c60818543c4551535157822f4b220d0f⟩,
⟨5832,0xe403c41d00d80648318122088,2,0x7861034⟩,
⟨3966,0x3755b22d36e6e81ec0f1070030417c0bc05902c01580a9050826012208804382000d406102c0104070020,52,0x818129845516c415782a08b640f7e1a585ac006596c2201e2218b1880152c84592050f15972ab0564cab395bf2bb65658b0795952c0456506fb0e7c0934390472010782b3c564877c121f19963404687945e2c885904b1e8e8925404a7ca0e0a28⟩,
⟨5828,0xdd56d3b539a6d11807e03b017808003d81e20e807003581900b804c02000b0037,10,0x85193ef27be34b069508bd15045910b20963d⟩,
⟨5833,0xd916a6c4942300fc07c023c11a08003e41ec0f107403641920b8058018408203a01b807c038019,12,0x97e2cc444d926b17ce50a09b9143825ac5920a2f1641⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨5835,0x2320b704001e40e406a02c00f807803801b8058028005,7,0x31a0061046b107e5228a9a948d⟩,
⟨3966,0x1baad9169b73740f607883801820bb05802a4142098044021c10006a030816008203e01e00e0040010,58,0xb6493ef1a585b2cb62153529205274a4694890b8216ac08584ba2d8258b87f803a21efc390024d0e7c20f05808b0795db2b145678acb95942b2a5658ac90ef812c44900972088625264a8c9501631002a3a2494f941c14505908b240a1e243e332c6808d0f28bc5910b20963d⟩,
⟨2252,0x3645a6ece883d81c00c105d8160082031,62,0x69508bd236e54d4740148d2b2a0190ad195a1097441e054103a21ba237546e68f7e243e332c6600d012cae233050f08051058203840107fe0fe618c0443129325405910b1880151d1239a83ff82cd083a4a8c94f941c14504b9001d0f752d7a1fe04b10cda2c68517868796412c7a58dcb211648⟩,
⟨3966,0xda76c8b58f9bacbb83e41ee0f106082ec16e0a904c021c0c205802080dc062010,45,0x98e0bca55146aa9489291e3514085837d21cc44882d5906120b441188c895952b2647e047987f01d003d04a1c11a628584c8895f92bc1eea20b0514080e100418c0972129325464a80b23001528bc348090f9644⟩,
⟨2327,0x1baad916a6f37411907a03941920c105e02dc15208703c81c00d4067030816008203701900c4032010,27,0x4041be8aee08f01fc08f4949708d6245ca45082c1450203840107f325400054b24121f199634046878cc028bc5910b2091a6⟩,
⟨5825,0xd916a6f3741fc08003d01e20e807283241820bc05b82a413e09804a821c0f806102c010406e03100f006402000a,20,0x25e8354083582a420b016801be912215dc1fc08f4882c0fe64a80b2316412c90564c74d91a6⟩,
⟨2327,0x1baad9169b73759770bc03dc1820bb05b82a413008703501840b004101b80c402000a,59,0x2618aa58d492646222899216c116ea1344b2d010b122e411864d11a62b26587463c8c7e1d363d145cc8c841a3c2a084fa091d117a20fc4580d2c1efc12e87ba882c101c20083f9863025c84a4c95016462c62005474496422c90348090f8ccb1a02343c660003a28bc5910b20963d⟩,
⟨5825,0xfb04041f00f707883981920c1054824410e041,5,0x13e527c4384c9920a1e⟩,
⟨2032,0x1b4ed9169b42f00f707883041780b7054824410e07902c010406e031,41,0xdf71e0e596c9a2900f24e61fc0b6091a6286231f881a0c841504247445e8bb61a6820b040707f325405908b240d201b9a5818ac915582b26559cadf95962c04565070e0e89243e5910b20963d⟩,
⟨2032,0xdd56c8b4db9ba0bc03dc1820bb05b82a413008703501840b004101b80c402000a,36,0x20b046448231438201e3c0083b92bb01024c8895e0d2c0fe0564cac90e1c1b9a0e8848b882c25c84a4c95192a01d1223c090f8ccb1a02343c660003a28bc5910b20963d⟩,
⟨2327,0x22110e83e41ee0f106082f81780b705902c01520a604c0258122088,12,0x20b046448231438201e3c0083b92bb01024c8895e12a0⟩,
⟨5825,0x11087601f00f707283801b20bc05c02c8148098,3,0x464485393e5⟩,
⟨5828,0x37adac8d4d88843ec1f00b004001f00f707883a01ca0e006a83041780b805902c015208a04001840b0020,18,0x5800d5015dc4bd042a862220d641a4b63904627c44f749eb16462c825864a1891a6⟩,
⟨5828,0x1bd6d646a6c4502210fb07c02c010007c03dc1e20e807283801820bc05c02c81600a904e026012208a04001840b0020,15,0x2c00577062220702db09398d50286c50e4823105a2d884698b231641⟩,
⟨5828,0xdeb6b2353616008003e01ee0f207883a01c00c105f02f01700b205802a414c09804b024411408704001840b0020,21,0xfd7033249d09ae143f28505b10807916a003000546e695932b2e5818ac915ad2b2a5808aca0e1c⟩,
⟨5833,0x369dac8d3688c043a1f00e4064031817c0b004041f00f707903c41d00e407003041600ac053024411008704001fc0fa0740308160082020,28,0x1514188c5410b3f2d682cc47050df015dc0664b52935c256231f8a1416442c8258f400c00152c8423c0443129f283828a0b030a1e⟩,
⟨5828,0x1bd6dd56d3b591a6d0bf05f02c00f707903c41c00c105d82c0152098048821c10006102c010407c020,47,0x37c059888e613024f8863c9431191e5b2468d0d501aaa4c8c99216c41a58245cb0115bf2ace5560b0315972b285658ac995921c3837349200f7525c84a4c95192a02c8c3a2469008f0110c4a7ca0e0a28243e5910b20963d⟩,
⟨2032,0xdd56c8b4db9ba07b83801820bb054821c0d405802080c402000a,68,0x22d40df499195ad05ae3540aca8b991a383be02118051053a123469602a601b259680ef840c018e3df825d03a22d885234a87953f292e5514a9a95322a6254dc3f8121f1996330068089621eea20b001d080e10041ff83f9863025c8221895192a0083a5918b188cc92c880054744929f283828a0735164828bc343cb20963d⟩,
⟨3966,0x37ae24a03901840ac04101e00e804001e00e8064018005,4,0x5ae0358a4e00c7⟩,
⟨3636,0x1bd7dbf6a734db9bacbb83dc1e20e006082ec1600a904c021c0e407003501840b004101e008002000a,43,0x50088730e341cf243d88b5058506fa3df8ad695802b2a5648af38e9b1e8a32e8541005100c80364b2d01df021612e84b10f7525c84a4c95192a02c885904b1e9631002a3a244780886253e5070514148f⟩,
⟨5828,0xdbf6c841f00f707903c41c00c906082e01600a90530280130091045021c0e006a,14,0x78393411bee429c9f295dc2b803b3070990341e8a377465d0dcd⟩,
⟨5833,0x6a41f00f706082f81780b7058029814009f047022010e037,15,0x50648b513561f8656b40cc88e62c0c5600aca95922540006000a88f0⟩,
⟨5837,0x6b1c2f00f807903c41d20a904001d80d4058,6,0x6958ccb176c487c65a1644⟩,
⟨5828,0x6eaf645a6dcd203e01ee0f1070030417c0bc05802a4140098048822810e08003801a80c205802080f004000a,44,0x5be16a019484a601963788705103815dc058c6a88d5626464c908b5006415045b109501644002a5908b240d021a1e523ca4e15672b2c56b4aca8ef82d9a54dcb2b8d2028bc5904b1e8dcd1d124a7ca0e0a28⟩,
⟨5840,0x37af9ba06082ec14209e04c01c80c205802080f00700370100078020005,11,0x1447bf16ac008212f01be85c112c43dd4514148f⟩,
⟨5828,0x3757b22d36e6e81f00f707883801820bb05802a413008704001c00d406102c010407c03c01c008002000a,43,0x50a095e96c51aac1298b3200d92da0403c8090a1e2d885808acb95941df05b347ba92e4110c4a8cb1880151d124a7ca0e0a281a40523ca8895372a9637341d10e342cae3408a2f16422c90343cb20963d⟩,
⟨3636,0x1babd9169b73740f707883801820bb05802a413008704001c00d406102c010407c03c01c008002000a,35,0x5b40b321602202435588dd808126444afc95e121e2d8837341d10e3425c8221895192a0002a3a2494f941c14505908b240d021a1e5178b20963d1a405444aa59657⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨5828,0xcdd08b44502210fc07602300f907283801ac0cf06082f01640a9050826012c08702c0104040010,20,0x2160e8889101a320b4428c8c89211143c22187448018002a4118a1c12a0253e507051411a6⟩,
⟨5837,0x3539a6dcdd65dc43a1180678298130096045021c0c205802080dc04000a,12,0x1d4e0664541029d1be601900ef810b097458c400c0015⟩,
⟨5828,0xdd5ed3b645a6dcdd03e41ee0e006082f01640b0054826011408704001840b004101f008002000a,54,0xb18aee15043b200d18df01b9a0e88b668d51264a2f88b6215952b2c564cac916112bb82cc47400f41130250e08d315ac2aca355864a942c2376489095912bf25784a80b220e8900300054a2f16412c7a5908b240d2011e0221894f941c1450523caa59657⟩,
⟨5837,0x6eaf591a9b11688743fc1ee0ef07001fa0f707803981c00c906082ec16e0b00530258122087040019c0c203e,24,0x228c444c809130421cc45a89761327256635584c092521662068c92f12e425264a8c9500018002a3480aa59657⟩,
⟨2032,0x1b22d3767441c00c105d8160082031,84,0x16d820407410b752cf4596808584ba07445b34ad696c12b2a5658ac995922c4657fcaf395dc234c50c47430f4518f231f86a88a82196832305cc89f4123a22f45db0cb92d88330c71a15372a22523cb2b87f011e034804660d022c84343ca2f16481058203840107fe0fe618c0443129325405910b20963d2c6200547448e6a0ffe0b3420e92a3253e507051412e400743dd4b5e87f812c43368b1a1637⟩,
⟨2252,0x1bd7d63e6e81820bb05081840b004101e00e006e02000c8040014005,13,0xf7e085c0df402882a601b259680ef80c712c43dd4514148f⟩,
⟨3636,0x6c8f3a39ba07b83c41c00c105d82c015209804382000d406102c010407c03c01c008002000a,49,0xd5625665990b5905c1122e40486e683a2097812e8466116a2b58564cac9161d2c1658148dd8e801e8248608d3142a192223c0690145b1eea4b9094992a325405904b1e96372c620054744929f11102218a0e0a282a22552cb2b9650⟩,
⟨3966,0x6c8f4da1a907b03c41ca0e006082f81780b205802b015209104382000d406102d016008203e01c008003e01d,28,0x2d7420fc46d89091a5a31ccb6116c5243050dc647801511102218a9b96572ca05808aca049a20f05678ac90e8925404a7ca0e0a28⟩,
⟨5828,0x21d07982f81780bb059021c03e01d,5,0x10e60b265170a019574⟩,
⟨3966,0x6c8f4da1a907b03c41c00c105d82c015209104382000d406102d016008203e01c008003e01d,25,0x8a8286034b465211c12d8450a890e16c41efc390483c159e2b244900972129325464a80744929f11102218a0e0a28⟩,
⟨5829,0x1b2307482a41000700350160082037,6,0x69808ac243c33b465a0cf0⟩,
⟨5837,0xcd206a02300f107402c01520a604c022810e05801b808002000a,6,0x25d01df07440a7470e0ef8⟩,
⟨2032,0xd3767441c00c105d8160082031,57,0xf7e0832129806585c1201e12f01d108cc021645a873e15ad2b3c5654ac916cd2d8a38d0a4e148f1110595c67816500fe039a874480150ffe58c4b5e87f819b40b34b1a09621eea20b001d080e10041ff83f9863025c8221894992a325404a7ca0e0a28083a5904b1e9637⟩,
⟨2047,0x8c02280b0037010006402200a,2,0xef826f⟩,
⟨2252,0x19bb02080e8062011,3,0x1d801ef03db⟩,
⟨3636,0x36461a908003fc1ee0f207882f01760b70400160082037,7,0x5ac895992bf2c0c5648b0c9593⟩,
⟨3690,0xdd587f02000f107282f00c203c0100074018005,8,0x1aa24bd02d40bfe05be0320a4e1657⟩,
⟨3966,0xf804001e20e8072833c19a0b0,3,0x49cc9d21398⟩,
⟨5837,0x1a6fce886a42000f707883a01c00bc05d82dc1600a904001a80c205802080f806e020,38,0x78393451d4e37549398b6416d818885808aef1efc2cc84c08d56192c50ac71a0c911a405180a88954b2cae5940b2416422c7e3330b200d622b243dd4b0c95932b7e5658b011594⟩,
⟨5841,0x34de1fc0f807202000f107403941c00cc06302f016008804001840b0020,14,0x9a28f0724e62d905b6062216022bbca8896572ca05920b21163f⟩,
⟨5842,0xd3788c03f81f00f707202000f107403941c00c606082f01600ae054822010006a0308160082020,20,0x287029b06969253114849e85418f7e274849a8b689431110c4a7ca0e0a282c905180b21163f⟩,
⟨5837,0x34df9d10d484001e20e807003041760b005482000d406102c010407c020,57,0x131d11c82ff86a88d4517382630313898d11302cfc5990d56276650c067491c128565b487208dd120f05b3474496022b7e58646b115fa2b3c565caca15962b26564892f0f7525c8221894992a325404a7ca0e0a282c8258f4b1b94602c9e5444aa596572ca05920b21163f⟩,
⟨5842,0x69bc35010007b03d01e20c105f02dc1640a9053022410e0800350160082037,13,0x12261a5a568c45210781506374474d92a02c905180b21163f⟩,
⟨5842,0x69bf3a21a808003c41d00e406082f816e0b205802a41140800350160082037,25,0x12742c0a3cbc8e19430195222a04560d2d244c358c6b396d2236e463077c0c91239a3290a1592a02c905180b21163f⟩,
⟨5843,0xd3788b03e010007883a01ca0b005202241000790350160082037,13,0xf2d24e64664a1c9435195227ac4560d0d2c905908b1f8c8f⟩,
⟨5837,0xd37e7442000e006082ec1600a904001c00d406102c010407c020,26,0x47994381a5a5b4c6b30d622c0a3bc87400f41234c5b48b6696c51eea221894992a325404a7ca0e0a2819e05920b21163f⟩,
⟨5842,0x22c07682b01500a5,2,0x8d091b6⟩,
⟨5843,0x1a9d11607f03e010007883a01c00bc05802b01500a504001840b0020,19,0x354497a0b9c17fc2cec59906220c464eb45b6127a24e65b488d095112cae5940b241642⟩,
⟨5844,0x353a23008003d01e20e807282f01700b705802b810007203081740b0041,21,0x12bf25ac494c93d0d2d1efc4e904f58aef25e82c045ff16502c905908aff96052c2258746479431⟩,
⟨5845,0xd4e88c02000f407883a01ca0e005e02e016e0b005702000e406102c0104078020,26,0x5bb0b9a17562f804b60d5617da35449da943519c82cc893a1273166a2db031106272da85444aa216572ca05920b211605⟩,
⟨5846,0x1a6fce888c045810007a03c41d00e005e02e016e0b205802b814808003501840b004101e00e006e020,23,0x10a03450c8c107e22b069692d6192231fca1596d5089a412468695372cae5940b2416422c7e3330b201611⟩,
⟨2340,0xd3787f83e01ec08003d81ea0f1074039017c0b005602000f206502c0104070037,14,0x919144e12484c1893d1274286022a0b2414602c8458fc652142b⟩,
⟨5847,0xd6487c02000f107683a01c80cd05802000fa07403080f8078037,15,0x355844c943019d22e7093a096c273a3390a3015442a96595cb281648⟩,
⟨2340,0x1a6fce887f83e01ec08003d41e20e8072038017c0b705802b010006a030816008203e01e00e006e020,28,0x167e188c6ab0b6c166449e493893992dae2bbcb528d5128d034b44920c9118fe50aca8895442cae5940b2416422c7e3330b200d1e⟩,
⟨2340,0xd37e7442000f1074038017c0bc05d82e016e0b0054021810006a030816008203e01e00e006e020,22,0x4f58d2d287250e064789242dac5b4cb11961d2c0a57e46b30d6724bc49007ba92931a1a5920b21163f⟩,
⟨5843,0x6c8c1ea0e5040019c0b0038,7,0x34b448894381a3c54dcb2b9650⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨5818,0x6b243e00f107403941c00c103c81c80d40670308160082031,31,0x2dd824b08100c462db093996ba173250d446d891113d620fc456082c101c2008318129f11122218a0e0a2828c01fcca8895372cae5940b240c8f⟩,
⟨5846,0x1a9d12507c02000f107603a01c008003a81840b003c01c00c4040005,19,0x2dd80878b3b166420403110623275a2db093d127310585444b2b96502c905908423868d⟩,
⟨5848,0x353a24a0f804001e20e80728380100075030816007c03c01c00c4040005,32,0x1aac22649da8ce916ec2cc893a0bdd166a2db05f686220c4e04405800d5115de50d49d20ce42dac1a34423882c110c5070a88954b2cae5940b241642⟩,
⟨5849,0x1a9d07883b41ca08003e81d00c203c,10,0x5800aef12d84e9067215442cae5940b241642⟩,
⟨5850,0x6a743e010007883a01ca0e005802000fa0740308160078020,15,0x2cec5ce0b320c44188c9d68b6c24f449ccb6c95112cae5940b241642⟩,
⟨5818,0xd3787c01d00e5070030417606a02c0104062005,49,0x161e260a4afc97616181aac4bd059f8bfe180c2cc83110623275a2db093d1273286a3544b6d16d81a5a5ae8416080e10041ff831812e425464a7c20e8d0d111233c001d0886283828a0a3007f32a22595cb2816482c8458fc6390c8f⟩,
⟨5851,0x6b243f810007e83e41e20e506c83581780bb,5,0x13ce27ae4b8c97a1435⟩,
⟨5852,0x359224a11883741b20d605f02f01760b204001f40e803c,9,0xd4521d625b48888bfe2a88595cb281648⟩,
⟨5853,0x353a24a11888841d80e006e035817c0bc05d82000fe07d03a01840b805a02c00f0040005,27,0x4ca45258aef221e10e80b700ca173643ac5bb0d4516d82eac4b686220c4e4a4c94f941c28c05444aa216572ca05920b2115c8⟩,
⟨2781,0x1a6fce8892846222511088742000f107403941c00be05e02ec1700a8050821c10007403381840b003e01e00e0062020,65,0xfa41f2c38945418add2368098882380550192113421410eb091a351408a939808ec26385308c9a0f4e2bbc5d5889916002e70b6e96dc12ce5b646a896db166426046ab12b2257e348095c12d71a5a24444b11240110c4a4c94f941c28c05384a9b954b2cae594000a94312da65920b21163f2ab856f4b071619⟩,
⟨5852,0x1ac904001fc0fa07603a81840ba03e,8,0x131c2eac5fd8b9c2a96595cb281648⟩,
⟨5852,0x6b2443a1f808003f01e80f107002e016e08003a81c80c806102c010407c020,18,0x5bb0bab17b8189cb6e0d56257e348096b8b9a1a5a35444f594602a22595cb281648⟩,
⟨2781,0x33a20e807283801820bb0350160082031,62,0x96b92b2114a2e945bb0bd817562f706ab062725d850005ff12f925e850d4b6e0add2c325838b0096022c005ae88b515af2daa5b4c6390c8f24bc3434b2795112a6e595cb28001512485b34444946019e05920b21163f00741fc020e92a025464a7c443141c14504b9031807f30ffc2008407082c⟩,
⟨5818,0x6a7449410007e83d81e20e807383901c00be05c02c810e08003a81a80c205801e00e0062020,33,0x623167e2bcc5990d56276650c057791c2274c3904b6b10782c06568cb07960c2c224b586968c901a3c5180a8896572ca05920b21001519483a3494f941c⟩,
⟨5846,0x353a23108003f81fa0f607883a01ce0c605e02e016e0b20530290100074030816008203e01e00e006e024,22,0x59f898c166421009d98ce908504708226960c20944b58a340d2d11503558aa596572ca05920b210ca4⟩,
⟨5846,0x353a23108003f41ec0f1074039c1c80be05e02ec1700b7054021c100074030816008203e01e00e006e024,16,0x2c424c188e292ec28605b5872090782344568c92012932c905180b210e8d⟩,
⟨5818,0x34de0fd07b03a01c80e006082ec1500870350160082031,39,0x3a1ca180ca9115022b069692be2c225b58b5d080e10041ff831812e425264a8c950041d111233c001d088628c01fcc6520e8d28564a7ca0e0a28023231fcb2416422c7e3330b200015⟩,
⟨5846,0xd6487c02000f107703a01c80cd05802000fa07403080f8078037,2,0x93d16d7⟩,
⟨5846,0x359210007b03c41dc0e8073839019a0be05c02dc1640b004382000fa07403080f8078037,8,0x1c8241e08e115a32c005814b6b0e8d⟩,
⟨2340,0x19d107403801820bb0350160082031,51,0x189c5ce0b3f11322cc86ab13b3286033a4b6b0aef2d4a32346a896ba192231fca158add12481ff8972129325464a8094f95112a88552cb2b965019985900b66888919e05920443141c14505180b21163f0fe61fc020e86301004203801d082c⟩,
⟨2340,0xce883801820bb0350160082031,15,0x22b065a8cb4124800e84070886283828a0686964828c05908b1f87f0⟩,
⟨2781,0x34df9d107482dc1000700358160070037,23,0x8d034686b4122c2ed813a8d2d15061b90a24137f19da32d0b200cf0296c54dcb2b96502c905908b1f82c5⟩,
⟨3217,0xd3784001fe0fa07883a01c80be05c02dc16408a,15,0x390471c0ea21ace568cb109623260c4af4a18142b2c905180b21163f⟩,
⟨5837,0x19d1070030417607903a8160082031,43,0x5b6000a8d672daa347892f082c10041ff8318041d2c06586c97c943525c8324497608a8193a2b7495012a325264a7c7ba888919e000e8443141c145051803f989eb2c905908b1f8d0d0fe020386438924⟩,
⟨5837,0xce883801820bb03c8160082031,48,0x260a30186900623123a2db0b6692762c3c586cb0c12f9286a324497608a813d63dd4416063025c84a4c95192a0083a34344448cf028c05444a9b96572ca05920b21163f190e327456e89240fe04a7c443141c14501fcc407003a⟩,
⟨5846,0x8003fc1fa0f907a03b01d00e505e02ec1700b7,6,0xb07161a25ac4be495f92ec⟩,
⟨2214,0x1a9d08003e41e20e807282f01760b805b82c010007403581840b004101f00f006e005,26,0x7bf0aef2c0605b8b078b3216ec4b5859f8bdc1a4026244c808a61aac5b58a1a89712a96595c6668cd014145940b241642⟩,
⟨2214,0xce883941c00c105d8160082031,46,0xb6d92b22db84ae096b96192c1c5804b0116002db0229800a8d672daa49787ba882c10041ff831812e425401074686888919e051806438add253e2218a0e0a280fe600e85050d2d2d9a2038b2816482c8458fc3f80924⟩,
⟨2032,0x67441c00c105d8160082031,57,0x16d00bb80f54a1806e4238a3be071d8e411ba241e073e0e8d002a45a86b395af2b2e568cb07961125ac4af0a1588a6141434b4b668add19b22490444965719e05940a3016482c843434b1f87f01eea20b001d080e0ffc1fcc31812e4110c4a4c95192a0253e5070514041d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨2214,0x33a01b608c03d81820be05b82c814c08702c010406e005,5,0xe3b028641e073e12a0⟩,
⟨2340,0x69bc2000ff07e83c41d00e405f02ec1700b7,4,0x25d832447ba9293⟩,
⟨2340,0x1b2308003d81e40f107403901c00c105d8160082031,40,0xbb85ae84920d510b861fdc0a990b02cc627dc5dc080f2b2a568cad088a612c420b0972088625264a8c950041d002c523ca4e16572ca03a34a150d682c5a58b8b1807f01eea4a7ca0e0a28⟩,
⟨2340,0xd9184001e40f107403901c00c105d8160082031,12,0x1a5a22a095e12bd12483290a15080e110c4a7ca0e0a28⟩,
⟨2781,0x34dd9d011884602000f606082f81780b7059021c0b004101d00dc062005,10,0x3fb8bb81d1245a845315af2b4620b051412a0⟩,
⟨2340,0x6c8c2000f107403901c00c105d8160082031,32,0xb0e42ac04b89f707442ee0407961d15ba50aca2d94401248523cb2b965012c44b90443129325464a7ca0e0a28083a00586b4162d2c5c58c03f80f75⟩,
⟨5818,0x1b22ce809281e60a102c0104074031,11,0xe881f10bb82c7a523cb20965728bc462cb171630⟩,
⟨5837,0x67402300f6074030417c0b705902c015208702c010406e005,7,0x5654ad08ef8114c27d8b180e89⟩,
⟨5840,0x1ba9d9086dc23210007b03c81e20e807382dc1600a9043820007c03a01b80b805800a,10,0xb5e11eb287c376477e160c2b2a568cacf15a1⟩,
⟨5840,0x1b22ce804001ec0f207883a01c80c105f02dc16409004381840b004101d00dc062005,46,0x8e093b32b242cc477c03a71c82374424d05c320f039f0b680c752ca632746438d0105645274b2b9489291e5b3468796462c885904b1e8e8907bc0f6c1f107f7074420b0407080225400b2cb16962e2c6058fcb211648⟩,
⟨5846,0x6c8b58e11907f03e016e08002c00f807803801b8058028005,12,0x13205b2c4710d551a58343cb2316442cae523caa29489⟩,
⟨5847,0x1b2208c84001ec0f207883a01c80e006082f81780b705902c01580a904e026012208704001840b003e01e00e006e02000f8058028005,34,0x2e28a8416665904b6b16c8276650f8b5811c11c8241e06fb0ea12c04583caed95bf2ace5560a11959e2b285654acb15932b2438706e696c21d124a80a86948b⟩,
⟨5851,0x6f5b645ac70bf05801e20ef073838015008003081680b003e01b808003e01d,9,0xb750b4422643138d550bcc50f86749646⟩,
⟨5851,0xdeb6c8b58e17e0b004001ec0f1074039c1c00d005f02e016e0b205802a010e08003081680b003e01b808003e01d,9,0xe4120f04708ad196002c0a49d0b6d8e8d⟩,
⟨5840,0x4001ec0f107403901c00c105d8160082031,65,0xc75193a321c665942c2db6594c81c16452c882bb8b20963d10565b5c20c810108f05434a4b95452cae170c25e148b29145224a47836b0700403c809100717701028b6816ba100a258892f12401058203840107fe0fe618c0972088625264a8c950129f283828a020e80161ad058b4b1716300fe03dd4b240924⟩,
⟨5847,0xdbe6c841cc0e4,6,0x63a8c9d190e332ca161653⟩,
⟨5851,0x3645ac708c83dc1c80b7040016007c038,21,0xc8c18ce24744c80d2c1aaa4af095e8ca42dae591468796462c883480b2b948f2a8a5224a9a948d⟩,
⟨5852,0x10007b83c41d00e406082f81780b705902c01520a604b024410e006,21,0xfd7033249d08b5143f26ac38e075096022b5a508c95d96062b3c5650aca95921c383734950145b⟩,
⟨5852,0x4001e20e807203801820bb0488160082031,59,0x4d788300edd1b22050c6f61034033649d0a1f93561c703a84b0195d92ae0508c95d96062b3c56b4ad615aa22d4247c5dc16db2c8258f441596dc24bc4900416080e10041fcc31812e425264a8c9500d6800300058b16962e2c601fc07ba892428b623d847816d0110c4a7ca0e0a28⟩,
⟨2340,0x2000f107403901c00c105d8160082031,48,0x273a49e893a143f15dc5808a1180952b2856482c38ef8215639284fb09f72db65904b1e83e20fee0e88b6e08f628b65b40b1f96422c9024904b1082c101c20083f9888625464a7ca0e0a28083a00586b4162d2c5c58c03f80f75⟩,
⟨5840,0x1a9b0fe04001e20e50700330178080030816008203c0100074022005,6,0xb24165015dc39a804a806e⟩,
⟨5852,0x1a9bce8092845021d0fe04001e20ed07283801a20be05e02ec1700a405082000c205802080f0040011,34,0x5770b002c902fb0b28153f1aa0595c6a2948a291e4398151906120bc161cb68044d20904e74a1a943619c84a4c94f941c05960058b16962e2c603dd4b231641⟩,
⟨5853,0x19d0125030416e0b0054829014209d043818409e011,4,0x9780ecc7219630⟩,
⟨3636,0x1a9bce804001ee0f107403941c00d106082ec1600a905082000c205802080f0040011,54,0x4fa15331aa034b0a4c149c1cd40b44064006e0b0e5b7459892f921ce5920a298e34257e494c9d6927a2db8497897212932546005869016442c8c5904afe16022c3446eca1b88f6110c50c4ac915932b2a3a008d30d682c5a58b8b180f7525404a7ca0e0a28⟩,
⟨3636,0x1a9bce804001ee0f107403941c00c105d82c01520a104802000c205802080f8078020,48,0x1aaa264caa294531a8a5224a4790e6029e418472185872da041209d2143619d249cc93a0e342b2a5648b0d16021d0046ec8d312e425264a8c95000161ad058b47ba9431286e348047b129f110c507051403a22c5c58c0b231641⟩,
⟨149,0x8003dc1e20e807003041760a10480160082031,61,0x125324f44bb07bf16032bf443ac577961b2c305b541688095019001b897a1439286a161c6a88bfe2156054c0a909f72938523cb2b96502c905908686963f0fee38d092f082c101c20083ff063025c84a4c95192a0253e5070514041d002c58b47ba9431124858f41f103a22c5c58c03f80962⟩,
⟨149,0x4001ee0f107403801820bb0480160082031,44,0x1aa25940a1c96da2c905b54b6c16421a1a58fc3fb9603237656bcad695ac22d402544b1125e1058203840107fe0fe618c097212a32540107400b162d2c5c58c03f80f75286250dc49208f6253e2218a0e0a28⟩,
⟨3636,0x1a9bce809284602210fb07c03dc1d80cf06602000f707a83c41d00e507002f81780bb05c02c014009104001840b0041,44,0xb40105806585870bce2bb82b48e2b21f816ecb24164b21ce4d789e616b228a64acc929903820684eb4939927a27ba50d8a1c106c24bc2218949929f283858c4b1900161ad058b4b1716301eea50c4a1b9619⟩,
⟨5848,0x1ac8d4d83c41c00d104882000c2058020808003a005,8,0x2a181888a4b85a002022bb881c0b6c⟩,
⟨5850,0x6b235379a20f8064031810007883a01ca0e005802b014009c048821c10006102c0104040005,6,0x9d20fa924e63788b6c0587⟩,
⟨5852,0x24a10e87c032010007e03dc1e20e8073034017c0bc05d82c81600a004e8254122087,18,0x7650b1e1be02d3c9c896cc24a64ff4a2990e61f4449d06f1125e2c505734afd1612⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨5852,0x1ba9d4e092844221d0f806402000f707a03c41da0e8072838017c0bc05d82e01600a8050027412208704001840b004d0208080032005,17,0x622160054346a8148b291e03d881a0b6c2db841188db143525264a7ca0e1431⟩,
⟨5850,0xd6469b734410007b83d01e20e807283801820bb05802801220800308160082020,61,0xd2c1a343540b2b92f90422523c1399453257e03d8541125320684eb4939927a2db8031c57704bc1c1437f0b6d164224bc490016580161ad058b4b170f751a4057e8ad51570237656b0a1b88f6110c50c4aac16192b56559cad716032b5a45a895192a0253e507051412e42c885918b20963d⟩,
⟨5852,0x1a9cce806402300f106082a0140098048822010e06102c010406e005,6,0x7660dec01ec050c25e1630⟩,
⟨3636,0x4001ee0f107403801820bb0500160082031,70,0x6ab1664257e170cb590dec27ca3b0076e8dfc2db8247caa59511291e595cb6a96501a225920b6d0e342c7a20acb0195672c3246ecaec95702c0c57e8ac015af2b5a56b8ad595ac2b5445a892f12401058203840107fe0fe618c097212a32540107400b0d682c5a58b8b1807f01eea50c4a1b89241a4023d84780886253e50705140095⟩,
⟨5732,0x3591a9b0f804001e20e8072838016009104001840b004c020808003a005,4,0x24e64e90b6c0aee⟩,
⟨2327,0x1a6c08c83dc1e80f107403941820bb05b827013009104382000b004c01f00f00700370188058028005,29,0x16cb1a583440b220af010aa41a482c1046122e564cac90e1c1b9a46984158cdc24bc49007ba882c25c84a4c95192a011ec23c0b2b948f⟩,
⟨5810,0x358e11907c02dc15008003b01680b004101f00f00700370188058028005,19,0x1a84373045e2d9620fc69608a7297a5224a9a948d2c7e5908b2416502c883440b2b948f⟩,
⟨5810,0xd4d84642000f707883a01ca0e006082440c205802080e806201f00e8058028005,42,0x49e8d450b50263831385e61aaa4afcb5911bb2c045918b3216411058203840107f30c604a80a1894371a4023d894f8886283828a0aa2953829125434a4584190ffc0404a4b948a2c905940b2b948f⟩,
⟨149,0x2000f707883a01c00c105d8160082031,60,0x15e0591081c0d2c24e62474b011436287034788dd8917105658f4b59010108f054d4a4b96570b8612f0a46948a291e0dac1c0100f2024401c5dc0e340814025447b0d2012c44978920082c101c20083ff07f3110c4a8094f941c1450107400b0d682c5a58b8b1807f01eea50c4a1b8924⟩,
⟨2327,0x1ac60f804001e20e807282c009c04c,3,0x3df85998af0⟩,
⟨2327,0x1a9a08c84001ec0f107403941c00c105d82dc138098048821c10006102c013007c03c01c00dc06202000f8058028005,45,0x16cb1a583440b2209170b8a2a10b6416b01c80390483c0df62b3c5844aee15c02c045564ab295921e8246ec70e0dcd2d844698744882b19b858f492f12401eea20b0972129325464a80a1894372cae523ca86948b⟩,
⟨3636,0x6a01e20e805b82a4122087,2,0x70e0e89⟩,
⟨5808,0x37adba90fe04001e20e505e01840ba01d,4,0x1aa04bd02d40bfe⟩,
⟨2327,0x4001e20e807003041760a10488160082031,61,0xb31166a4ed498185e6180c189cb580e342c325878acb96012c005814b6316462cc8590448b96480202594023c150d292e595c2e184bc29165228a47836b0700403c8091007177020b040708020ffc1fcc31812e4110c4a8c94f941c1450107400b0d682c5a58b8b1807f01eea249004a840a⟩,
⟨5732,0x33a010007b030417c0bc05b8280082031,5,0x15af22d4203c41612a0⟩,
⟨5810,0x358e11907d82ec10007c03081680a803e01b80b805800a,14,0x44c8d5516ea33389761650056455146a816572912523c4b11646⟩,
⟨5810,0x11884702000f6070030417609002c010406201d,53,0x34f0c460cd4a8894a32cae1784b280b762c90170cb2110b02c7e27dc56e96b221d6168816882e005be026040708020ffc18c04431293083a0b2c6b4166425464a7ca0e0a2825c80f6c1ef16412c7a0f884b1006e0744032000b162d2c5c58c03f80f75⟩,
⟨2781,0x19d011884742000f606082f81780b7059021c0b004101d00dc062005,9,0x16422c7e592056e96502916595ca4c149c⟩,
⟨2781,0x11884001ec0e807283801820bb0480160082031,32,0x1e8246983fb963f2c845920b281657291e053c85585872d642b744b1082c110c4a4c95000161ad058b4b1716301eea59903f812a3253e507051412e4⟩,
⟨5810,0x19d00ff04001ec0f1070030417c0a104801840b004101d00c4038005,37,0x1303276a355459885e5180c59203119650069e5434b2b832d29165224a4784780766170c0a784bc224442ac2c3880e100418c0443141c14505918b20963d07c40e88b171630⟩,
⟨149,0x10007883a01c00c105d8160082031,51,0x1888a8696b02916523cb6687f72c7e59085b6164824e659409d20e6a2da001b8b5916232c3a581456e96462c8258f41f103a2122e599004a892412c420b040707fe0c604b90443129325464a7ca0e0a28083a00586b4162d2c5c58c03f80f75⟩,
⟨2327,0x33a011908083c41d00c105d82980c205802080dc06201d,42,0x175033506520da86f10e0e1d90559cacb10381c3837341d1082b07c458f457816412c8822280809535292e5274a46948a2912523c4b1125e248020b040107f30c6000586b4162d2c5c58c07ba8a1e⟩,
⟨2340,0x67403ec1f00ec072023010107b83c41d00e006683041600ac05482701220880438160082005,26,0xb5a135e27ca41806ff0d91028637dc7070ec820704a80b180a1e26445560ac995672ae4565870e08f6253e2218a0e0a28⟩,
⟨2781,0x10106881840b004d020808003a005,5,0x150c0c50525c2d00101⟩,
⟨2340,0x33a01f60f8076039011808083dc1e20e807003041600ac05482701220880438160082005,27,0x4d789f290601bfc36440a18dec20683ae06f10fa9124855c8ab395582b2c564c70e12a02c60287899108f6253e2218a0e0a28⟩,
⟨3690,0xdeb6b1c4941010788380182080030816007803a01c008003a014,27,0x17942a305690c4e25a420a950f2a7e525ca4805a82a6a54c8a988d1a1aa035544450d2c2c8c5910443141c26484c889919657⟩,
⟨2340,0x69b04600f107403801820bb02c010406201d,33,0x9241b9a0e8841583e212c44978920082c002c35a0b16962e2c603dd4ae015dc2c0a582c2d5891711ec203c95192e4143c4a7c04a87f0083a2218a0e0a28⟩,
⟨5808,0x3591a9b0fb05802380fe07c03dc1c00d005b82c0140091044021c10006102e01600780370100074028006,15,0x4d58473019b1be05594ab18b311bc42cd419486220c4e0b7c47b08f0⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨5810,0x6c8b58e17e0bc03f81f80f804001d80c205d02c00f807001d,17,0xc791918261448e8ccb175634b0b22899016ea35446a485a20b4a16a0b221646⟩,
⟨2327,0x4600f107403801820bb02c010406201d,51,0x5ac048f83a200dc0b7c31416b22a9654dca88949c1cd45904b1e8924122e03204b1082c101c20083ff0630083a35a000c00162c5a58b8b180f7526484c88991960b1a4023d8b24088928b6203c95187f025c8287894f8886283828a004a87f3⟩,
⟨2340,0x3591a9b0fb05802020fe07c03dc1c00b0053028012c091044021c10006102e0160040006,9,0x13561d5806606f80b31166a18883138628⟩,
⟨4950,0x1f607f03e01ee0c7,2,0x9ac9356⟩,
⟨5812,0x3645a9bce805801fc0f807883801820bc058028013a091047821c10006102e816008203e01e00e0040005,27,0x5b5823c044d028612f07c18f842af655907ce8e0a15dc2bd431185df1662170c6f80dec110c4a7ca0e0a282c605920b208bfe⟩,
⟨2340,0x1a9bce807d82c010107b83c41c00c105f02f016009d048822010e080030816008203e01e00e0040005,27,0x170c6f505df180c2cc4311958220742db00cd81982d68249000c0a1e11ec23c094f96481112516c443141c14504d589921322⟩,
⟨5812,0xd9085842020f10608160070037,4,0x2a662228a869511⟩,
⟨5826,0xd9084642020f10608160070037,4,0x2a6a2228a46948f⟩,
⟨2340,0x6a6f3a01f608083dc1e20e006082f81780b004e824410e080030816008203e01e00e0040005,10,0x48f89242c605ad0b6116442c822218a0e0a28⟩,
⟨2340,0xd4d87d82020f707883801820bb04e8160082031,37,0x105e1c54366c4fb09f70fee2490b6116442c822588416080e10041ff831812e425464a7c20e80161ad058b4b1716300fe03dd450f163f2c845920444945b110c507051407f3⟩,
⟨2327,0x23007883a01c00c105d8160082031,50,0x196948908f0050c25e05c31bf837b01b5157203325658ac90e1c1b9a0e8841583e22c7a24909ab0587122e23c047b080f2c16258892f1240100418c0972088625464a7ca0e0a281ad0006000b162d2c5c58c03f80f75143c4c909910095⟩,
⟨2340,0x6a6f3a01980c804041ee0f107003041600a8048821c10006102c010407c03c01d00e0040005,32,0x5be5ac8194954b2a6e52706f10e6a2db011342c38d911bf85b70b21164811123480a2d929f143c4c909911323123e5b08b221641110c50705141630⟩,
⟨3690,0x6c8c2020f80608160082031,2,0x6968804⟩,
⟨2340,0xf107403801820bb0488160082031,34,0xb1e8924105638d04b1125e248020b040708020ffc1fcc318041d002c35a0b16962e2c601fc07ba95732ad0565c48b88051cd44c889720a1e012a4a7ca0e0a28⟩,
⟨149,0x7883a01c00c105d8160082031,33,0x16c213ec46e077c0f410fee2490b1f88f62c842014b240e6a2b2e245c9910a1e012a258841607f325c82218950129f283828a06b4162d2c5c58c03f80f75⟩,
⟨2327,0x19a207803a01820bb05b828012c0900308160082031,48,0x21cc4ba41688d5100dc4f209f281730b0e564c830044d1dba365c7298e2a1b36393c4fb09f72938523cb2b8cee2c8258f41f107f7074425884160a2825264a8c95000161ad058b4b170f752c7e5908b24145b100a4b90678003a⟩,
⟨2340,0x6c8b5379d00c8058023c11c07002c0140091044021c10006102c010407c03c01b808003a005,17,0x5a20c4e2dd42ef84191662170c19a8df01bd80da87640aee02020320b241641⟩,
⟨5810,0x19d00d484601820bb05b828013a0960488160082037,16,0x1f7843d86f601431bf84a8c00b0d682c5a58b8b180f752b005648ab91596⟩,
⟨5840,0x1900c602c01580a004e024411c088,3,0x3ea475c0ec8⟩,
⟨2781,0xd484041e00e006602c01580a004e024410e08003801840b0041010007c03a005,14,0xa8896572d8c33b85780add16d837887d48cf02ab0564cab39596⟩,
⟨2781,0x33a011808083dc1e00e807003041760b005482441000700308160082020,57,0x12f525d2506c95e94281f684cc87d98f071bc440c456e935e27984f949fd90601bfc367071501430b8637b06fb96d00b0e5ac892012e42540005850f145b11e0565caac16192b26559cab915bf2bb65658b1315951df037346b4162d2c5c58c07ba88f6253e2218a0e0a28⟩,
⟨1416,0x36419d00c806302c011e08e03801600ac050027012208804382000c205802080f806e020,12,0x1bc42db0194858805d4170c19a8dec06d45b402c39630⟩,
⟨1254,0x10107403801820bb0548160082031,70,0x6a80b00264a2bc031413561d9037940cc84e609d212f06fe05882ca833006628cdc2c7a5904677150d292e5274b2b948b29145224a478add2b5a55c8ab395582c0c565caca95962b26564877c0dcd248020b040708020c6035a000c00162c5a58b87ba945b11ec245c478080525c833c001d0886143c0254b1807f0083a4a7ca0e0a28⟩,
⟨2781,0x3757b22d63840418206102f81740b404d,7,0x35585d5932716ea354457d8b00⟩,
⟨5845,0x6eaf645a9bce80928320101070034418209d048822010e0800308160062020,16,0xbbe2cc42dc10361f3a2bb856e8623102018a05b6082c2c905904a889657⟩,
⟨5845,0x6eaf645a9bce80928320101070030414009d048822010e0800308160062020,16,0xc462bcc2ef8aee1662170c7ce8df01bd8378876516d510585920a889657⟩,
⟨5845,0xdd5ec8b536101070030417609d0488160082031,33,0xfbc21ec37b00a18dfc2ae05600ab295632daa2038951841d002c23c04028a1e25c8221894f941c1450247ca4796571ad058b4b1716300fe03dd431807f3⟩,
⟨5846,0xcd1092843a19808e04602020f707303581820be05b828013e096048823810e05801c008003a005,14,0x2080511ccc0b54a0a14190ad23f0c7de0e1128b60320ac01606⟩,
⟨5846,0x1babdbeeb1f3a021d0cc04041ee0c105f02dc12208e043816008203801b808003a005,26,0x6a8932713e84d5869593fb1dba050cb6b135c11cc06645140018143c516c69008f611e05270a9b891f291e595cb181606⟩,
⟨1254,0x8083a01c00c105d8160082031,62,0x2d1062716ea177c20c8b310b860cd46f80dec06d45b58ab815652ac6249006405872daa247ca8894a32938523cb2b8cef19dc5910b20963d1056139848b88f0100a287892f12401058203840107fe0fe618c0972088625464a7ca0e0a28083a00586b4162d2c5c58c03f80f752c9033c004a803a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨2327,0xe807003041760a00488160082031,57,0xfbc21ec37b00a18dfc0b0e249048f951129465270a47965719dc5904b1e882b2d76559caca15702b0023c0a2d95af2b5c56b0ad5166422d44978920082c101c20083ff07f30c604b9044312a325404a7ca0e0a28083a00586b4162d2c5c58c03f80f7519e0025401d04e6⟩,
⟨5846,0x11088741f20f706c82f01700b70590290138098,5,0x1058208c46449fc92bb⟩,
⟨2327,0x7403801820bb0488160082031,88,0x6523ae816f90310b50428c6a813df1c804af896b10782dac47e0ab3959e2c22577069715962b2656487a096cb0dd646e068996541b9a3a243ac0cc0198a20ac66e163d15e013a4b20810119dc11e0a4b949d2cae170c25e148a2912523c1b58380201e40488038bb82d74245c205096224bc4900416080e10041ff83f9863025c8221894992a325404a7ca0e0a28083a00586b4162d2c5c58c03f80f7519e0025401d04e6⟩,
⟨149,0x3a01c00c105d8160082031,50,0x19a834f16ea5b182d105c30b0e05440a910b0215639284fb951129465270a47965719dc5904b1e83e20fee0e8848b84e62c7e5908b240cf0012a2588416003a101c2008318088625464a7ca0e0a28083a00586b4162d2c5c58c03f80f75⟩,
⟨1254,0x3645ac7ce8058023c0e004f02000c205a02c015007c037018808003a011,5,0x34f066a5b185ba85c3⟩,
⟨2327,0xd9183a41520800380160082037,3,0x3378b628ced⟩,
⟨1254,0x37ae0e006082ec14209002c010406201d,48,0x1a561638a2414632c845900b1f87f7122e33c0b2784e60b86168885802df02a227dca9b951129465270a47803a101c20083ff07f30c602218a0e0a28083a32d004a96412c7a0f884b100c800dc0058b168f75074458b8b1807f0⟩,
⟨5818,0xdd56b1c1d20900380104074031,11,0x5b5c90d12180fee58fcb2116482c8a33b8b281644⟩,
⟨1254,0x7003041760a10480160082031,18,0x855858709cc27dca4796572d745904b1e83e2074458b804a803a12c458c03f80f75⟩,
⟨1254,0x8003801820bb0480160082031,38,0xa240d2d19e05920b2116402c7e2ed83fb8d201052599027309f72a6e523cb2b96ba2c8258f41f103a212c400e840712e425464a7ca0e0a281ad058b4b1716300fe03dd465a0095⟩,
⟨2340,0xd4de7403301900b0047823810007b83a41c00c105f02c0140099048822010e08003c01840b004101f00f0040005,11,0x2490696858727ee37f06c38886253e50705141630⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<92 then (if page<46 then (if page<23 then (if page<11 then (if page<5 then (if page<2 then (if page<1 then 0x7a16b401e003b007200e001b8036006a00d00198032006200c0017802e005a00b0015802a005200a00138026004a009001180220042008000f801e003a007000d801a0032006000b8016002a005000980122cd80044008000f001c0034b42800c001600280048008000e00180028004000600080008000 else 0xf601e803c807800ee01d803a807400e601c8038807000de01b8036965d00d801ac035006900d0019c033169100ca0190031806200c2018002f805e00ba017002d805a00b2016002b805600aa0150029805200a20140027804e009a0130025804a009201200238046008a011002180420082010001f803e) else (if page<3 then 0x178028c05d80ba017202e005b80b6016a02d005980b2016202c005780ae015a02b005580aa2cd202a4054168c014e029805280a401440284050009f013c027404e009b0134026404c0097012c025004980920120023c047008d0118022c04500890110021c04300850108020c041008000fe01f803e807c else (if page<4 then 0x1f403e407c00f701ec03d407a00f301e403c407800ef01dc03b407600eb01d403a407400e701cc039407200e32cb4038807080e001be037806e80dc01b6036806c80d801ae035806a80d401a6034806880d0019e033806680cc0196032806480c8018e031806280c40186030806080c0017e59dc05e96cb else 0x27204e009b81352cda04d00998132026204c0097812e025a04b0095812a025204a00938126024a049009181220242048008f811e023a047008d811a0232046008b8116022a0450089811202220440087810e021a2490086010b021404240840107020c041408201030204040408000ff01fc03f407e00fb))) else (if page<8 then (if page<6 then 0x2e805ccb53817202e205c00b7816e02da05b00b5816a02d205a060d016702cc05940b2016302c405840b0015f02bc05740ae015b02b405640ac015702ac5a980aa815402a605480a88150029e05380a6814c029605280a48148028e05180a2814402865b3445301420282050009f813e027a04f009d813a else (if page<7 then 0x36606c80d881b0035e06b80d681ac035606a80d496650350069c0d301a50348068c0d101a10340067c0cf019d0338066c0cd01990330065c0cb01950328064c0c901910320063c0c7018d031806280c48188030e06180c281842d60060c0c10181030005fc0bf017d02f805ec0bd017902f005dc0bb0175 else 0x3e807cc0f901f103e007bc0f701ed03d807ac0f501e903d0079c0f301e503c8078c0f101e103c0077c0ef01dd03b8076c0ed01d903b0075c0eb01d503a8074c0e901d103a0073c0e701cd0398072c0e501c90390071c0e301c50388070c0e101c1038006fc0df01bc037606e80dc81b8036e06d80da81b4)) else (if page<9 then 0x46c08d411a0233046408c4118022f045c08b4116022b045408a41140227044c089411202230442088010f821e043a087010d821a0432086010b8216042a0850109821204220840107820e041a0830105820a041208201038206040a08101018202040208000ff81fe03fa07f00fd81f903f007dc0fb01f5 else (if page<10 then 0x4ea09d0139827204e209c0b4b026f04dc09b4136026b04d409a4134026704cc0994132026304c40984130025f04bc097412e025b04b4096412c025704ac095412a025304a40944128024f049c0934126024b049409241240247048c0914122024304840904120023f047c08f411e023b047408e411c0237 else 0x5620ac0b5e02af055c0ab415602ab05545a6415482a8054e0a9815282a405460a8815082a00ffe0a7c14f029d05380a6c14d029905300a5c14b029505280a4c149029105200a3c147028d05180a2c145028905105a541438286050a0a10141828205020a0013f827e04fa09f013d827a04f209e013b8276)))) else (if page<17 then (if page<14 then (if page<12 then 0x5dc0bb417602eb05d40ba417402e705cc0b9409b02e305c40b8417002df05bc0b6416e82dc05b60b6816c02d705ac0b5416a166605a60b48b3982d105a05a6016782ce059a0b3016582ca05920b2016382c6058a0b1016182c205820b0015f82be057a0af015d82ba05720ae015b82b6056a0ad015982b2 else (if page<13 then 0x6580cac195032906500c9c193032506480c8c191032106400c7c18f031d06380c6c18d03192cea0c6018b8316062a0c50189831206220c40187830e061a0c30185830a06120c201838306060a0c10181830206020c0017f82fe05fa0bf017d82fa05f20be017b966e05ec0bd417a02f305e40bc417802ef else 0x6d80dac1b5036906d00d9c1b3036506c80d8c1b1036106c00d7c1af035d06b80d6c1ad035906b00d5c1ab035506a80d4c1a9035106a00d3c1a7034d06980d2c1a5034906900d1c1a3034506880d0c1a1034106800cfc19f033d06780cec19d033906700cdc19b033506680ccc199033106600cbc197032d)) else (if page<15 then 0x74e0e981d283a407460e881d096bf07400e7c1cf039d07380e6c1cd039907305a4c1cb839624140e541ca039307240e44b4a0390071e0e381c6860f07180e2c1c5038907100e1c1c303852d560e101c1838207000dfc1bf037d06f80dec1bd037906f00ddc1bb037506e80dcc1b9037106e00dbc1b7036d else (if page<16 then 0x7cc0f941f203e307c45af446603e107c00f7c1ef03dd07b80f6c1ed03d907b00f5c1eb03d507a80f4c1e903d107a00f3c1e703cd07980f2c1e503c907900f1c1e303c507880f0c1e103c107800efc1df03bd07780eec1dd03b907700edc1db03b507680ecc1d903b107600ebc1d703ad07580eac1d503a9 else 0x84e10982128424084610882108420083e107820e041b0834106420c0417082c105420a041308241044b2c8410081e1038206840c081610282040407080c101420204030804100420003ff07fc0ff41fe03fb07f40fe41fc03f707ec0fd41fa03f307e40fc41f803ef07dc0fb41f603eb07d40fa41f403e7))) else (if page<20 then (if page<18 then 0x8ce1198232846408c61188230846008be117822e845c08b6116822c845808ae115822a845408a611482288450089e1138226844c089611282248448088e11182228444088611082208440087e10f821e843c087610e821c8438086e10d821a8434086610c82188430085e10b8216842c085610a82148428 else (if page<19 then 0x94e129825284a40946128825084a0093e127824e849c0936126824c8498092e125824a8494092612482488490091e1238246848c091612282448488090e1218242848409061208240848008fe11f823e847c08f611e823c847808ee11d823a847408e611c8238847008de11b8236846c08d611a82348468 else 0x9ce139427204e309c4138427004df09bc137426e04db09b4136426c04d709ac135426a165c09a61348b3104d109a0133c26704cd0998132c26504c9098e131826284c30984130426004bf097c12f425e04bb097412e425c04b7096c12d425a04b3096439fc25884b0095e12b825684ac095612a825484a8)) else (if page<21 then 0xa441484290051f0a3c147428e051b1de8146828c85180a2e145828a85140a26144828885100a1c1434286050b0a14142428405070a0c141428205030a04140428004ff09fc13f427e04fb09f413e427c04f709ec13d417204f409e613c827884f009de13b827684ec09d65978b2f96b609d45ac427484e8 else (if page<22 then 0xabe15782ae855c0ab615682ac85580aae15582aa85540aa615480de85510aa0153c2a7054d0a98152c2a505490a90151c2a3167c0a8a15102a185420a82150029f853e0a7a14f029d853a113614e429c05370a6c14d429a05330a6414c4298052f0a5c14b4296052b0a5414a429405270a4c14942920523 else 0xb3e16782ce859c0b3616682cc85980b2e16582ca85942d88164c2c905910b20163c2c7058d0b18162c2c505890b0e16182c285840b0616082c085800afe15f82be857c0af615e82bc85780aee15d82ba85740ae615c82b885700ade15b82b6856c0ad615a82b485680ace15982b285640ac615882b08560))))) else (if page<34 then (if page<28 then (if page<25 then (if page<24 then 0xbc0177c2ef05dd0bb8176c2ed05d90bb0175c2eb05d50ba8174c2e905d10ba0173c2e705cd0b98172c2e505c90b90171c2e305c50b88170c2e105c10b8016fc2df018b0b7616e82dc85b80b6e16d82da05b30b6413202d885b00b5e16b82d605ab0b5416a42d405a70b4c16941c085a40b4616882d085a0 else 0xc36186830c86180c2e185830a8614123e184c30905b52d5818442c406102d205984048860e0c1a1830305860a0c12181c30306050c08180c30106010c0017fc2ff05fd0bf817ec2fd05f90bf017dc2fb05f50be817cc2f905f10be017bc2f705ed0bd817ac2f505e90bd0179c2f305e50bc8178c2f105e1) else (if page<26 then 0xcb2196032b86560caa195032986520ca21940327864e0c9a1930325864a2d0c192432406470c8c191432206430c841904320063f0c7c18f431e063b0c7418e431c06370c6c18d431a06330c6418c4318062f0c5c18b4316062b0c5418a4b6886280c4e189831286240c46188831086200c3e187830e861c else (if page<27 then 0xd301a5c34b06950d281a4c34906910d205a48347868e0d1a1a30345868a0d121a2034386860d0a1a1034186820d021a0033f867e0cfa19f033d867a0cf219e033b86760cea19d033986720ce219c0337866e0cda19b0335866a0cd219a033386660cca199033186620cc2198032f865e0cba197032d865a else 0xdac1b5436a06d30da41b4436806cf0d9c1b3436606cb0d941b2436406c70d8c1b1436206c30d841b0436006bf2d805af835f06bd0d781aec35d06b90d701adc35b06b50d681acc35906b10d601abc35706ad0d581aac35506a90d501a9c35306a50d481a8c35106a10d401a7c34f069d0d381a6c34d0699))) else (if page<31 then (if page<29 then 0xe2c1c5438a07130e241c44388070f0e1c1c34386070b0e141c2438407070e0c1c1438207030e041c0438006ff0dfc1bf437e06fb0df41be437c06f70dec1bd437a06f30de41bc437806ef0ddc1bb437606eb0dd41ba437406e70dcc1b9437206e30dc41b8437006df0dbc1b7436e06db0db41b6436c06d7 else (if page<30 then 0xeae1d583aa87540ea61d483a887500e9e1d383a6874c0e961d283a487480e8e1d183a287440e861d083a087400e7e1cf839e873c0e761ce839c07370e6c1cd439a07330e641cc4398072f0e5c1cb4396072b0e541ca439407270e4c1c9439207230e441c84390071f0e3c1c7438e071b0e341c6438c0717 else 0xf2a1e503c987920f221e403c7878e0f1a1e303c5878a0f121e203c387860f0a1e103c187820f021e003bf877e0efa1df03bd877a0ef21de03bb87760eea1dd03b987720ee21dc03b7876e0eda1db03b5876a0ed21da03b387660eca1d903b187620ec21d803af875e0eba1d703ad875a2cfa1d643ac0739)) else (if page<32 then 0xfa05a6c3e787ce0f9a1f303e587ca0f921f203e382222d3e10243e307c50f881f0c3e107c10f801efc3df07bd0f781eec3dd169a0f721ee03db87b60f6a1ed03d987b20f621ec03d787ae0f5a1eb03d587aa0f521ea03d387a60f4a1e903d187a20f421e803cf879e0f3a1e703cd879a0f321e603cb8796 else (if page<33 then 0x1012202040388061cd41fc004a88052daa13984020803083a200840088000ffc1ff43fe07fb0ff41fe43fc07f714e41fd83fa87f42d741fcc3f907f1017c1fbc3f707ed0fd81fac3f507e90fd01f9c3f307e50fc81f8c3f107e10fc01f7c3ef07dd0fb81f6c3ed07d90fb01f5c3eb07d50fa81f4c3e907d1 else 0x1088210c4210841108020fc41f083d107820ec41d0839107020dc41b0835106820cc4190831106020bc417082d105820ac415082910505a0444a0827104c2094412082310442084410081f103c207440e081b1034206440c0817102c205440a081310242044408080f2cc82790407003a101a2030405880a)))) else (if page<40 then (if page<37 then (if page<35 then 0x1108220c4410881110021fc43f087d10f821ec43d087910f021dc43b087510e821cc439087110e021bc437086d10d821ac435086910d0219c433086510c8218c431086110c0217c42f16ae10ba217042d885a10b2216042b885610a8214c429085110a0213c427084d1098212c42508491090211c4230845 else (if page<36 then 0x117c22f445e08bb11745a7845c88b82cd622dc45b08b511685ac84598917116422c445808af115c22b445608ab115422a445408a7114a229045188a21142228044f889e113a227044d08991130240444b8896112a224c44908911120223c447088d1118222c44516b42d84222444416b32d6e221c4430885 else 0x11f823ec47d08f911f023dc47b08f511e823cc4790be211e223c047788ee11da23b047588ea11d223a047388e62d92239447208e311c4238447008df11bc237446e08db11b4236446c08d711ac235446a08d311a4234446808cf119c2334b6508cb1194232446408c7118c231446208c31184230446008bf)) else (if page<38 then 0x127824ec49d0939127024dc49b0935126824cc4990931126024bc497092d125824ac49509291250249c4930925124624884908920123c247448e091b1234246448c0916122a245048989122da62444488090f121c5b38486890c121624284848908120e241848289042d5e240c48116db120023fc47f08fd else (if page<39 then 0x12f425e44bc097712ec25d44ba097312e425c44b8096f2db225b84b6896c12d65ae04b5096912d0259c4b3096512c8258c4b1096112c0257c4af095d12b8256c4ad095912b0255c4ab095512a8254c4a9095112a0253c4a7094d1298252c4a509491290251c4a309451288250c4a10941128024fc49f093d else 0x137426e44dc09b7136c26d44da09b3136426c44d809af135c26b44d609ab135426a44d409a7134c26944d209a3134426844d0099f133c26744ce099b133426644cc0997132c26544ca0993132426444c8098f131c26344c6098b131426244c40987130c26144c20983130426044c0097f12fc25f44be097b))) else (if page<43 then (if page<41 then 0x13f027dc4fb09f513e827cc4f909f113e027bc4f709ed13d827acb6a09ea13d227a04f396a513cc5a884f289e313c427844f009df13bc27744ee09db13b427644ec09d713ac27544ea09d313a427444e809cf139c27344e609cb139427244e409c7138c27144e209c3138427044e009bf137c26f44de09bb else (if page<42 then 0x146e28d851a8a34146628c85188a30145e28b85168a2c145628a85148a28144e28985128a24144628885108a20143e287850e8a1c1436286850c8a18142e285850a8a14142628485088a10141e28385068a0c141628285048a08140e28185028a04140628085008a0013fe27f84fe96a113f827ec4fd09f9 else 0x14f229e053b8a7614ea29d05398a7114e029bc5370a6d14d629a85348a6814ce29985328a6414c629885308a6014be297852e8a5c14b6296852c8a5814ae295852a8a5414a629485288a50149e29385268a4c149629285248a48148e29185228a44148629085208a40147e28f851e8a3c147628e851c8a38)) else (if page<44 then 0x15722ae055b8ab6156a2ad05598ab215622ac05578aae155a2ab05558aaa15522aa05538aa6154a2a905518aa215422a8054f8a9e153a2a7054d8a9a15322a6054b8a96152a2a505498a9215222a405478a8e151a2a305458a8a15122a205438a86150a2a105418a8215022a0053f8a7e14fa29f053d8a7a else (if page<45 then 0x15f02bdc57b0af515e82bcc5790af115e02bbc5770aed15d82bac5750ae915d02b9c5730ae515c82b8c5710ae115c02b7c56f0adc15b65aa856d0ad915b02b5c56b0ad515a82b4c5690ad115a02b3cb540ace159a2b305658aca15922b205638ac6158a2b105618ac215822b0055f8abe157a2af055d8aba else 0x166c2cd459a0b3316642cc45980b2f165c2cb45960b2b16542ca45940b27164c2c945920b2316442c845900b1f163c2c7458e0b1b16342c6458c0b17162c2c5458a0b1316242c44588166a161e2c385868b0c16162c285848b08160e2c185828b0416062c085808b0015fe2bf857e8add15f82bec57d0af9)))))) else (if page<69 then (if page<57 then (if page<51 then (if page<48 then (if page<47 then 0x16ea2dd05b98b7216e22dc05b78b6e16da2db05b58b6a16d22da05b38b6616ca2d90b638b6316c42d845b00b5f16bc2d745ae0b5b16b42d645ac0b5716ac2d545aa0b5316a42d445a80b4f169c2d345a60b4b16942d245a40b47168c2d145a20b4316842d045a00b3f167c2cf459e0b3b16742ce459c0b37 else 0x176a2ed05d98bb217622ec05d78bae175a2eb05d58baa17522ea05d38ba6174a2e905d18ba217422e805cf8b9e173a2e705cd8b9a17322e605cb8b96172a2e505c98b9217222e405c78b8e171a2e305c58b8a17122e205c38b86170a2e105c18b8217022e005bf8b7e16fa2df05bd8b7a16f22de05bb8b76) else (if page<49 then 0x17ec2fd45fa0bf317e42fc45f80bef17dc2fb45f60beb17d42fa45f40be717cc2f945f20be317c22f805ef8bde17ba2f705ed8bda17b22f605eb8bd617aa2f505e98bd217a22f405e78bce179a2f305e58bca17922f205e38bc6178a2f105e18bc217822f005df8bbe177a2ef05dd8bba17722ee05db8bb6 else (if page<50 then 0x18625a0c6180c2f185c30b46160c2b185430a46140c27184c30946120c230b7a30886108c20183e30780fd0c1d1838306c60c8c182d5a305cb411676182a599c60a0c13182430446080c0f181c30346060c0b181430246040c07180c30146020c03180430046000bff17fc2ff45fe0bfb17f42fe45fc0bf7 else 0x18e031bc6370c6d18d831ac6350c6918d0319c6330c6518c8318c6310c6118c0317c62f0c5d18b8316c62d0c5918b0315c62b0c5518a8314c6290c5118a0313c6270c4d1898312c6250c491890311c6230c451888310c6210c41188030fc61f0c3d18785a7461d8c3a187230e061b8c36186a30d06198c32))) else (if page<54 then (if page<52 then 0x196232c06578cae195a32b06558caa195232a06538ca6194a32906518ca21942328064f8c9e193a327064d8c9a1932326064b8c96192a32506498c921920323c6470c8d1918322c6450c891910321c6430c851908320c6410c81190031fc63f0c7d18f831ec63d0c7918f031dc63b0c7518e831cc6390c71 else (if page<53 then 0x19e033bc6770ced19d833ac6750ce919d0339c6730ce519c8338c6710ce119c0337c66f0cdd19b8336c66d0cd919b0335c66b0cd519a8334c6690cd119a0333c6670ccd1998332c6650cc90b7833206638cc6198a33106618cc21982330065f8cbe197a32f065d8cba197232e065b8cb6196a32d06598cb2 else 0x1a6034bc6970d2d1a5834ac6950d291a50349c6930d251a48348c6910d211a40347c68f0d1d1a38346c68d0d191a30345c68b0d151a28344c6890d111a20343c6870d0d1a18342c6850d091a10341c6830d051a08340c6810d011a0033fc67f0cfd19f833ec67d0cf919f033dc67b0cf519e833cc6790cf1)) else (if page<55 then 0x1ade35b86b68d6c1ad635a86b48d681ace35986b28d641ac635886b08d601abe35786ae8d5c1ab635686ac8d581aae35586aa8d541aa635486a88d501a9e35386a68d4c1a9635286a48d481a8e35186a28d441a8635086a08d401a7e34f869e8d3c2d1434ec69d0d391a7034dc69b0d351a6834cc6990d31 else (if page<56 then 0x1b5c36b46d60dab1b5436a06d38da61b4a36906d18da21b4236806cf8d9e1b3a36706cd8d9a1b3236606cb8d961b2a36506c98d921b2236406c78d8e1b1a36306c58d8a1b1236206d496741b0e36186c28d841b0636086c08d801afe35f86be8d7c1af635e86bc8d781aee35d86ba8d741ae635c86b88d70 else 0x1bda37b06f58dea1bd237a06f38de61bca37906f18de21bc237806ef8dde1bba37706ed8dda1bb237606eb8dd61baa37506e98dd21ba237406e78dce1b9a37306e58dca1b9237206e38dc61b8a37106e1967f1b8437046e00dbf1b7c36f46de0dbb1b7436e46dc0db71b6c36d46da0db31b6436c46d80daf)))) else (if page<63 then (if page<60 then (if page<58 then 0x1c5238a07138e261c4a143c7120e231c4438847100e341c3e5aec70f0e1d1c38386c70d0e191c30385c70b0e151c28384c7090e111c20383c7070e0d1c18382c7050e091c10381c7030e051c08380c70116871c0238006ff8dfe1bfa37f06fd8dfa1bf237e06fb8df61bea37d06f98df21be237c06f78dee else (if page<59 then 0x1cca59c8b520e642d16398c7310e611cc0397c72f0e5d1cb8396c72d0e591cb0395c72b0e551ca8394c7290e511ca0393c7270e4d1c98392c7250e491c90391c7230e451c88390c7210e411c8038fc71f0e3d1c7838ec71d0e391c705a3c71b8e361c6a38cc71916881c6238c07178e2e1c5a38b07158e2a else 0x1d423a8074f8e9e1d3a3a7074d8e9a1d3259f874c0e971d2c3a5474a0e931d243a447480e8f1d1c3a347460e8b1d143a247440e871d0c3a147420e831d043a047400e7e2cf439f473e0e7b2d9e39e873c8e781cee5a2473b0e751ce839cc7390e711ce0598c7378e6e1cda39b0b618e6b1cd239a07338e66)) else (if page<61 then 0x1db63b6876c968d1db03b5c76b0ed51da83b4cb640ed21da25a007680ecf1d9c3b347660ecb1d943b2476404c41d7a3b1c7630ec52cb63b107618ec21d823b00b680ebf1d7c3af075d8eba1d723ae075b8eb61d6a3ad07598eb21d623ac07578eae1d5a3ab07558eaa1d523aa07538ea61d4a3a907518ea2 else (if page<62 then 0x1e303c5cb3d8f161e2a3c507898f121e223c407878f0e1e1a3c307858f0a1e123c207838f061e0a3c107818f021e023c0077f8efe1dfa3bf09040efb1df43be477c0ef71dec3bd47798ef21de23bc07778eee01023bb47760eeb1dd43ba47740ee71dcc3b94b4b8ee41dc63b887708ee01dbe3b7876e8edc else 0x1ea83d4c7a90f511ea03d3c42a8f4e1e9a3d307a58f4a1e923d207a396681e8c3d147a20f431e843d047a00f3f1e7c5aa479e8f3c1e763ce879c8f381e6e3cd879a96841e683ccc7990f311e603cbc7970f2d1e583cac7950f291e503c9c7930f251e483c8c7910f211e403c7c78f0f1d1e383c6c78d0f19))) else (if page<66 then (if page<64 then 0x1f243e447c80f8f1f1c3e347c60f8b1f143e247c40f871f0c3e147c20f831f043e047c00f7f1efa3df07bd8f7a1ef23de07bb8f761eea3dd07b98f721ee23dc07b796a31edc3db47b60f6b1ed43da47b40f671ecc3d947b20f631ec43d847b00f5f1ebc3d747ae0f5b19223d687ac8f581eae3d587aa9671 else (if page<65 then 0x1fa43f447e80fcf1f9c3f347e60fcb1f943f247e40fc71f8c3f147e20fc31f843f047e00fbf1f7c3ef47de0fbb1f743ee47dc0fb71f6c3ed47da0fb31f643ec47d80faf1f5c3eb47d60fab1f543ea47d40fa71f4c3e947d20fa31f443e847d00f9f1f3c3e747ce0f9b1f343e647cc0f971f2c3e547ca0f93 else 0x20244044808100f201c4034806100b201440248041007200c40148021003200440048000fff1ffc3ff47fe0ffb1ff43fe47fc0ff71fec3fd47fa0ff31fe43fc47f80fef1fdc3fb47f60feb1fd43fa47f40fe71fcc3f947f20fe31fc43f847f00fdf1fbc3f747ee0fdb1fb43f647ec0fd71fac3f547ea0fd3)) else (if page<67 then 0x20a0413c827104d2098412c82510492090411c82310452088410c8211041208040fc81f103d207840ec81d1039207040dc81b1035206840cc8191031206040bc817102d205840ac81510292050409c81310252048408c81110212040407c80f101d2038406c80d10192cc0406080b9016202a405060b1013 else (if page<68 then 0x211e4238846908c211642288449088210e4218842908421064208840908020fe41f883e907c20f641e883c907820ee41d883a907420e641c8838907020de41b8836906c20d641a8834906820ce4198832906420c64188830906020be417882e905c20b6416882c905820ae415882a905420a659bc8291051 else 0x2196432886490c8218e431886290c42186430886090c0217e42f885e90bc217642e885c90b8216e42d885a90b4216642c8b5a90b1216042bc85710ad2d1c42b085590aa215242a085390a6214a429085190a22d824284b6b10a0213e427884e909c2136426884c9098212e425884a9094212642488489090))))) else (if page<80 then (if page<74 then (if page<71 then (if page<70 then 0x221644288849108220e4418882910422064408880910021fe43f887e90fc21f643e887c90f821ee43d887a90f421e643c887890f021de43b887690ec21d643a887490e821ce439887290e421c6438887090e021be437886e90dc21b6436886c90d821ae435886a90d421a6434886890d0219e433886690cc else 0x229645288a49148228e45188a29144228645088a09140227e44f889e913c227644e889c9138226e44d889a9134226644c88989130225e44b8896912c225644a88949128224e44988929124224644888909120223e447888e911c2236446888c9118222e445888a9114222644488889110221e4438886910c) else (if page<72 then 0x231646288c49188230e46188c29184230646088c0918022fe45f88be917c22f645e88bc917822ee45d88ba917422e645c88b8917022de45b88b6916c22d645a88b4916822ce45988b2916422c645888b0916022be45788ae915c22b645688ac915822ae45588aa915422a645488a89150229e45388a6914c else (if page<73 then 0x239247208e391c6238a47108e191c2238247008df91be237a46f08dd91ba237246e08db91b6236a46d08d991b2236246c08d791ae235a46b08d591aa235246a08d391a6234a46908d196d2234446848d0119f233c46748ce119b233446648cc1197232c46548ca1193232446448c81658231e46388c6918c else 0x2412481c90312052408480c9011201240047fc8ff11fd23f847ec8fd11f923f047dc8fb0a6c23ea47d08f991f223e247c08f791ee23da47b08f591ea23d247a08f391e623ca47908f191e223c247808ef91de23ba47708ed91da23b247608eb91d623aa47508e991d223a247408e791ce239a47308e591ca))) else (if page<77 then (if page<75 then 0x249249209239246248a491092192422482490091f923e247a48f091d923a247248e091b9236246a48d09199232246248c0917922e245a48b0915922a245248a09139226244a489091192222442488090f921e2ce0487490e121b2434486490c1217242c485490a121324244844908120f241c4834906120b else (if page<76 then 0x25104a1c943128525084a0c9411281250049fc93f127d24f849ec93d127924f049dc93b127524e849cc939127124e049bc9370f7e24da49b0935926a24d249a0933926624ca4990931926224c2498092f925e24ba497092d925a24b2496092b925624aa4950929925224a24940927924e249a4930925924a else 0x258a4b1096192c225824b0095f92be257a4af095d92ba25724ae095b92b6256a4ad095992b225624ac095792ae255a4ab095592aa25524aa095392a6254a0ea095212a32d724a8895092a0253e4a7894e929c25364a6894c9298252e4a5894a929425264a489489290251e4a3894696cc25184a2c9451289)) else (if page<78 then 0x26084c0c981130126004bfc97f12fd25f84bec97d12f925f04bdc97b12f525e84bcc979167825e24bc097792ee25da4bb097592ea25d24ba097392e625ca4b9097192e225c24b8096f92de25ba4b7096d92da25b24b6096b92d625aa4b5096992d225a24b4096792ce259a4b3096592ca25924b2096392c6 else (if page<79 then 0x26864d089a09340267e4cf899e933c26764ce899c9338266e4cd899a933426664cc89989330265e4cb8996932c26564ca899496a026504c9c993132526484c8c991132126404c7c98f131d26384c6c98d131926304c5c98b131526284c4c989131126204c3c987130d26184c2c985130926104c1c9831305 else 0x27044e049c0137f26fc4df49be137b26f44de49bc137726ec4dd49ba137326e44dc49b8136f26dc4db49b6136b26d44da49b4136726cc4d949b2136326c44d849b0135f26bc4d749ab135c26b64d689ac935826ae4d549aa135326a44d449a8134f269c4d349a6134b26944d249a413472cf24d189a29344)))) else (if page<86 then (if page<83 then (if page<81 then 0x27844f049e013bf277c4ef49de13bb27744ee49dc13b7276c4ed49da13b327644ec49d813af275c4eb49d613ab27544ea49d413a7274c4e949d213a327444e849d0139f273c4e749ce139b27344e649cc1397272c4e549ca139327244e449c8138f271c4e349c6138b27144e249c41387270c4e149c21383 else (if page<82 then 0x28004ffc9ff13fd27f84fec9fd13f927f04fdc9fb13f527e84fcc9f913f127e04fbc9f713ed27d84fac9f513e927d04f9c9f313e527c84f8c9f113e127c04f7c9ef13dd27b84f6c9ed13d927b04f5c9eb13d527a84f4cb4e13d227a24f4030413cf279c4f349e613cb27944f249e413c7278c4f149e213c3 else 0x287e50f8a1e943c287650e8a1c9438286e50d8a1a9434286650c8a189430285e50b8a1696d7285850aca1514292850509ca1314252848508ca1114212840507ca0f141d2838506ca0d14192830505ca0b14152828504ca0914112820503ca07140d2818502ca0514092810501ca0314052808500ca011401)) else (if page<84 then 0x28fe51f8a3e947c28f651e8a3c947828ee51d8a3a947428e651c8a38947028de51b8a36946c28d651a8a34946828ce5198a32946428c65188a30946028be5178a2e945c28b65168a2c945828ae5158a2a945428a65148a289450289e5138a26944c28965128a249448288e5118a22944428865108a209440 else (if page<85 then 0x297e52f8a5e94bc297652e8a5c94b8296e52d8a5a94b4296652c8a5894b0295e52b8a5694ac295652a8a5494a8294e5298a5294a429465288a5094a0293e5278a4e949c29365268a4c9498292e5258a4a949429265248a489490291e5238a46948c29165228a449488290e5218a42948429065208a409480 else 0x29fe53f8a7e94fc29f653e8a7c94f829ee53d8a7a94f429e653c8a7894f029de53b8a7694ec29d653a8a7494e829ce5398a7294e429c65388a7094e029be5378a6e94dc29b65368a6c94d829ae5358a6a94d429a65348a6894d0299e5338a6694cc29965328a6494c8298e5318a6294c429865308a6094c0))) else (if page<89 then (if page<87 then 0x2a7e54f8a9e953c2a7654e8a9c95382a6e54d8a9a95342a6654c8a9895302a5e54b8a96952c2a5654a8a9495282a4e5498a9295242a465488a9095202a3e5478a8e951c2a365468a8c95182a2e5458a8a95142a265448a8895102a1e5438a86950c2a165428a8495082a0e5418a8295042a065408a809500 else (if page<88 then 0x2afe55f8abe957c2af655e8abc95782aee55d8aba95742ae655c8ab895702ade55b8ab6956c2ad655a8ab495682ace5598ab295642ac65588ab095602abe5578aae955c2ab65568aac95582aae5558aaa95542aa65548aa895502a9e5538aa6954c2a965528aa495482a8e5518aa295442a865508aa09540 else 0x2b7e56f8ade95bc2b7656e8adc95b82b6e56d8ada95b42b6656c8ad895b02b5e56b8ad695ac2b5656a8ad495a82b4e5698ad295a42b465688ad095a02b3e5678ace959c2b365668acc95982b2e5658aca95942b265648ac895902b1e5638ac6958c2b165628ac495882b0e5618ac295842b065608ac09580)) else (if page<90 then 0x2bfe57f8afe95fc2bf657e8afc95f82bee57d8afa95f42be657c8af895f02bde57b8af695ec2bd657a8af495e82bce5798af295e42bc65788af095e02bbe5778aee95dc2bb65768aec95d82bae5758aea95d42ba65748ae895d02b9e5738ae695cc2b965728ae495c82b8e5718ae295c42b865708ae095c0 else (if page<91 then 0x2c7e58f8b1e963c2c7658e8b1c96382c6e58d8b1a96342c6658c8b1896302c5e58b8b16962c2c5658a8b1496282c4e5898b1296242c465888b1096202c3e5878b0e961c2c365868b0c96182c2e5858b0a96142c265848b0896102c1e5838b06960c2c165828b0496082c0e5818b0296042c065808b009600 else 0x2cae5958b2a96542ca65948b2896502c9e5938b26964c2c965928b2496482c8e5918b2296442c865908b209640))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5696 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5760 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5824 : ∀ i : Fin 24, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1.u25Bank34530]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<5848) : wantedMask i=outRhs i := by
  by_cases hh46 : i<2944
  · by_cases hh23 : i<1472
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
      · by_cases hh17 : i<1088
        · by_cases hh14 : i<896
          · by_cases hh12 : i<768
            · have h := outPg704 ⟨i-704,by omega⟩
              rw [show 704+(i-704)=i by omega] at h
              exact h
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
        · by_cases hh20 : i<1280
          · by_cases hh18 : i<1152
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
    · by_cases hh34 : i<2176
      · by_cases hh28 : i<1792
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
            · by_cases hh27 : i<1728
              · have h := outPg1664 ⟨i-1664,by omega⟩
                rw [show 1664+(i-1664)=i by omega] at h
                exact h
              · have h := outPg1728 ⟨i-1728,by omega⟩
                rw [show 1728+(i-1728)=i by omega] at h
                exact h
        · by_cases hh31 : i<1984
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
      · by_cases hh40 : i<2560
        · by_cases hh37 : i<2368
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
  · by_cases hh69 : i<4416
    · by_cases hh57 : i<3648
      · by_cases hh51 : i<3264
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
            · by_cases hh50 : i<3200
              · have h := outPg3136 ⟨i-3136,by omega⟩
                rw [show 3136+(i-3136)=i by omega] at h
                exact h
              · have h := outPg3200 ⟨i-3200,by omega⟩
                rw [show 3200+(i-3200)=i by omega] at h
                exact h
        · by_cases hh54 : i<3456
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
      · by_cases hh63 : i<4032
        · by_cases hh60 : i<3840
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
        · by_cases hh66 : i<4224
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
    · by_cases hh80 : i<5120
      · by_cases hh74 : i<4736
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
          · by_cases hh90 : i<5760
            · have h := outPg5696 ⟨i-5696,by omega⟩
              rw [show 5696+(i-5696)=i by omega] at h
              exact h
            · by_cases hh91 : i<5824
              · have h := outPg5760 ⟨i-5760,by omega⟩
                rw [show 5760+(i-5760)=i by omega] at h
                exact h
              · have h := outPg5824 ⟨i-5824,by omega⟩
                rw [show 5824+(i-5824)=i by omega] at h
                exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<5720, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank33872) j)) : ∀ i<5848, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  exact U25CarryPilot.exactCore
