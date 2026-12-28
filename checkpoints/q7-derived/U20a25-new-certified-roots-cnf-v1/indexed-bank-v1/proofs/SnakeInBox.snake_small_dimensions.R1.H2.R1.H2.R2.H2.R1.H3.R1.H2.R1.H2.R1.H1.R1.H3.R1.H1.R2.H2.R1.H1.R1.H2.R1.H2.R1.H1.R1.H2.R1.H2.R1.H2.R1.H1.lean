import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
    let pair : Nat × Nat := if page<98 then (if page<49 then (if page<24 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then (0x2b301c02019061106022eef02bb780840110f1008100a022f32ff55018b100807320f090201e01807030e050203c4041c190c050230e002cb20510f0729070302e933b40c022c300f0a07020e0f0c0332dc01c0160a10010e070303c520020518031d0704042a030612040602eb3487290c1001020c08031b02a201d920010f040b080332dc01cf0220040a060302a531c304073e54031d0c07090b025b33a10401a4040c030306090236ee04350321050336f22d0803041d06030403211403091807032f8d02b449082f29081014090330f948496f09010211080302bd33d2205b39050403b1010803ad04031130050407140d0f1124060401af260a0c1a05042d33cf01800e140d2507053793010603d5010603d1010603cd010603c9010603c5010603c020020501d70821120e0510070401b55b34ed1111011307060802100f050c010e050b050804030e010205020034e8010131be018602010183010101e0100807040201f008040341050104b43284380c022806016e0c020424050103ad010503a9010503a038040321050133d001801a030102e9019e2e31e1180809372024190b0103fb2a200804020c0401d70a07070c041509012eef02ea40019104022eef03aa080f7a05021001d10f0c010209040c090101c020100f040201c0201c030905011001d70a0e10080706080101c02010080705060137a4010232c20102018501025b200183051305020402040300,532) else (if page<2 then (0x33e50642030e7706033c01031c01030c010301f92ef702b025030c3101800704080b0103db2fb103a310542018070236eb3c031011050230a403e121120e150807021b02bb1601b119100f070332dc507f071b050530fa01b608043607090106080a03260a09080405039b0832080715030507090106010102a531ac60082602110a043f0a0231b8374009411f2e0702318a018008391f1816070202a101a916320107100313090234df0211070730060301b7180828040333fb42025a193018070410570a4f270a0e070433fb01b601073a050501c03807030401c03906100f050201c020180708070507013c0102039d300c032405022ed903b308670403202002021c0102300103101002020c0102380103180103080802020404020132a75710106702110e080301872f34bb0264071110080501cf140d0305018732ff01e0030732a701de020801a708020e020806042d33d901e003071b028301ce12100107074109023286040834041739070236d7032404280503031c0c102505023484671040392f060304872f8603b240280504049d2ebc03ee100f071a0719090433df01f8081107050333a54f1329100421070201c0300f031e0502318a018040200404318a0180411f180503019c2f8502bb018004062eea1b02bb166a402010180902070802022a0a0903090903378a04250704032eab028b30027e4f0908100904019d0c40030d0315070201c02018071103050700,534) else (0x36da0c44030336da0c35030436e605300f1c050201af08093f040331c61b213807180818080301c0270a0e040332c701af0f3a040401af1138030402a301af1237040401c02711030401c03008030401c1300707040336f22d08030418060201f008070315050203f131f9041f0e2f40100802049d2ed41b02d16218031c0901370b0301c304190304019d5b30e672020c2f180f0a100b0301ef381801a807211718080433b62f091728034620080502bb01c0031d040502e933b40c022c161a0f070a0a054601dd1801a61a160208070904338c03fe15080106090f080220401f09080f11070432dc01af180f0a11060301af11200110050301c1061910010e060232d05c643e0d0502019f1c44030333af01fc0d375b200604019f300c24040337241b0a0e0c0603019f1c4103040332d001db101204041c0e1b010205033a03d61a02010c060204b52ebc1c03a90188050302eb308503bf6728050332c202e901bd022605032eef02b33d0183201f06032f8502bb01c0031d170603378a09200304180d04081d0b0603318a01e118060403338d03d8380319010408080231881f1c0445572907080201872d02a52d32a8045c350803378a010603c0042510030c06012f8502bb01af11201f060301c020100304019f2127090f0503080425110709030c03090a0133e5040801c8040201e01008073c0502380102202002021801023001031010020208010233d21c030c0d1c018f070333e50917280301850408050900,549))) else (if page<4 then (0x2d02a5318a01cf0821060301b55b01f72f8502eb0188210704019f22020501b70a020501c00120030433b1018e30110405018e320f1217050336de24190a12050302ff30f9310197380504018e322f030432f004b7020504a80f0709040301e32d01f72f850494120507080201c021170106050204872f8503ea0c38050330a1028b3001804f050436f60c142404032d3488713e2e020a070c040a0236ff20180303011407012f9002f8041f14240f1a080230a302a3473907091f1138180a02318801800408131c41070302bb5018100840030d20080a0203f12eef018b01c03f09081837043d0206130e0101b55b01f72f8502eb018146021209012eef02b35d234f08092208020601900a060107010612210a02328a5d030117010207080201db100e01020304070201c00f111f0311060101b11ac6020201b31ac50202328804018303024001023001020801020410020133cd0411076e08100202420a0201b434bd0265020c35010301230b0236da0107038c180206039b142904061e0602019c0b08042a05075b33ae1b027c0f10230204010902180e020f0385070f121c050509150a02049d2eef02f00183010a042907050a0230b50395330208200307026237070708121a02040121020f0d010201f72f8502b3206001870702019e32c51a1050050233d16122030333fe07020e040501a708020707020f070301e0100b030401e001100a0438060201d709100f0533060231863b0410018c050301a00f0918040433ef0f07120f083007022f8502b301804020050332b102b121780e0802100f11270b0231b837202069012607023192743b18040432c51b03cd0214100807191f0c050c00,618) else (if page<5 then (0x1b11ab6020201b31ab502024001022d33a901f807213306022d33d901f0080724060220010232a96e0c0904020801020420020136e303090318290602038c090309031c2507020c038408020b02151e13090236da28020636fa081904060e1f070101b52eef02a36008060c02041037310f1c0e012eef02b33d43081722370802319179261811082107022d01f931866f1c042c251c090230c0743b141d071809014c1b0b024330df7a064021060331850185241802021c0401170a0204875a2eab03b3082f0a0720090330a102bb01802f04052f853f02fc2609181907034331d9021c1f061a0a07100a022eef02b33d43412e0603318a018040200f0503328a0e1808060c171108045c02fd31d9780f0910170a0707091b0d01318a01801f220404318a0180370a16221a070133d1611638040201bb140c24040236da250335040332a55940241b09180318090133e9600711070d04072e160a01039538040612030315080104872eea1c03a901880502049d2eef02eb055b1f090107370a0231b8019f181804030189018734c8020606171108033001cf12120c30060201e0130c032d05022008781f040332d37128072105043384502047091728070201f92f8503ea0921050301e302a42f8502d80192200a070333c6112f0a0707031e08100609081b0204011e120233ac303817141406022f8502b301b7092f05032d33fb01b73018050333ac097603020211070301c137020436a05f210707050332c401e70a08040401f1070106040301b22317030401c12614041005022d5a33d118630b0809073a0a0332d5504f1f01390603019f3029030301b501cb318a3e126e19070402d0318a01cf08210714050800,625) else (0x2eef02b35d2308382033080131b87a060859050201f92f8503b3372a050201f92f8503b3370921060201b43293441b1205025a3195202009180f30080331b87a0640040431b8220e270307050207222f170a0d0204872f8602e9406901320701038c0c090329050436f210020510038c1c09031904062d090101f730cf01801031370602028f2eef038b180c040810031c0a270c023192740c2f0404030c0903041806032d33a4028408384f010207180a04030c090315050407080a0f080719070204872f8503b318072216070333c6280f06220811070231f320700303049d2eef02f0431828011609082b0b01028f021d11020a0229080101805b150c030917070236da301d032805012d01b430f301fc030c1640220f410b0230a502f16011013e060232f003e707181805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09030714040b0d050301e30d08072005021f01402830050332f003a641071424060331b87a06401705032eef01082eac02b33d434116060301b7280818040201f85b2eab1a02b80831060108195806110e023485120807110f060201c11e02042e33e776060417060401ef010801bd2001b608120807120e090230a402a3018a020408170f3a090302a301af11030501da071f030403050202021b060401d603050210080719080332c7605e29040432fd28580827050433f8300801a7040501c01f0811040302850804032d050403860d0102071206071108070b0231a93001873a0701062408010230fc02d307300709091070230b012d33f901df120e050301af1138030401c01f19030430fc0190084f11050430fc01900858040501c03008070321050700,619)))) else (if page<9 then (if page<7 then (0x42c040802051d04080101c02010080703060130b630024e304f0504081002120c030201de020e020d0504080210260201c60109060802010d0f0b1024020206120004872eea1c03a9019c050133d903284c0d02650701018701e132f6106c0c0b610801048931e1042d2f0502318601800c1304032ef1029544201807030c0d1c5c0b015b018631ad01f0030c090810201f1701180755100102ba33bd14532450060132d16b04086a1b4b070133a31812025a1804084909012d34b60470111b060236da150318040236e313090308050207080306031506030180610f0c0305025b2d34a30185080220024809012d2d2e2d3284141101f807031e17780d0230fe02da370908112d2208022d34b2042054111f070235a60b0107051c060233a34c030c1018060202ba01e32eef02ff3408170e13090302a730ae5710106910070301b52d33d0040194050401e12d33f25a1c0906032d01f92f8503b31801021c03060f0b0201b55b33e7600102250b04440a015a32f72c720a050401e0100807040301d709100b040341070101e1338440432105021010020218010308040c04090503080802021c01030c01030404020234851011020240060136e3080403040333d9770d02040121070203a418040311050233af01fc0c181b4d0c0318093f0b012ebb02a7287c0408100f30090231865b20081c1c20070231865b20083d1b060231865b200838061a070202a7318a0180082f07190702318a0180083817050232b20608380801020c080201f92f8502b301804f050331bc02ec20204901072108032f8502b30180400f083c0701432d32900a1e372107025a019e2f8603830818280102260a0302b33d1b1810370a173b09012ebb02a728018008100f3005370a0131ef40412536050132d458062208381e35050900,663) else (if page<8 then (0x380102180102300103101002020801023e01031e01030e0208030130e60180402010140507010401013e01021e0102300103101002020e0102380103180103080802020602020133fb42027c30080721080202ff1f2c030121060436d1010703930107038b01070387010702ff40201008060107080002de062310050a060202d219200704130603334001be1129070519080502e30f0e100b05041009020423050602eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f008060141050101b739020301bb350203082058680808060107120f0b0201c0300807040230030606040201c0300e030301c038020401f0080601210501038f040c0c0616060105040609190d0101c0201807040201c020020401cf111e030301c038020401e018060111050102d75028060105040612100a01338c048a020f07050407050e0a011001d0100e010504060a090101c020100f0402019f213e030301c0201e030301c030020401e0100e0109060600,402) else (0x19d5a2eac02bb01c0160a1008036001900f091f1a0f0f080201b7308503f50d290408070c0c0a02019d5a30e7754b160a10050a090b010a290609060516070201c020100f0306060101ac29040803040518080230e60180402010050303d730dd2702601e0809340d140b0233f701c31d251005037f05040107141c030405080b02019f28082104042d31fd018e11411e010925410a0501c020020501c11f10030432ac3050018404090f0f0803080e0a0711050401c10629010e050301c02011040a05060201c0201f030401c030020501e0100f030204060101e0100f0603050134850207070a073f070201b5019d31e17e3802010e08032d33f901b7280811060434b37e0832040601c0300107071f060201c0011f180404018e322117070503018e3217220404018e32201801060f070201c0270a0e04042d33f901af11271107180702080b0010100202180802021e01030e0103060240030102a301c0011e190722070120010230100202380103080802023e01030e0103060220030101c0380705090a1807015b33e76001271d040e090102160c0102b201c30c111f05020180780705091006021001e10707090712070130010220200202100102380103180802023e01031e0103060210030101bd12020601c30c111e01090f070101c02018030401e10e0907050d070700,496))) else (if page<10 then (0x34a83501aa03060301800621110505180703020c0807070333d47a4a030401b93709030401e70a080605050201c030020501c31c110f040401c038020501f0080703021c0601318a0180370c14210602318a7b083d2018060235ab021c29371807060b15040e0c04192603020c050502eb33b5373f0a050632db01913f030707070504180a01318a01800d3339050234880180570a1817060101f82eac03b3180f0709182b160a0131e628180f11030409030902328a183f0a07110603318a0180600117010215080132d301a70a0e0a073007022ee91d02b2776226060234a6019d1a3a0e10060201b501cb2fda01b0300e020827222d19210d0332f004aa0d070907060235f6562a2a18050302b301c020180106060201c0172404110501338d03944f1e120e13070201b22c040e050e060201c0201807030e060101c11e1907140d060131bc03ee0f022c040f05100902318a01804020180c06022ed802b2018038280504318a01804020190503318a0180570a180b060231b8414010462806031e625f19070519070310570a4f270a0e050b090334a9780a021c172107042d33af01bb250405339e4906018022050501c020020501c11f18030402bf01c3290c07090604018a45181e0513060543380510030407070301b70a3803044601ed01a61129050502b301c0020602cf0408165a1006020e0220190c04517f050c1106060301d90719040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c060101d7190f030233060201b623182007180602019c2f8502bb01c00f210603049c442eac03912218012f0f050c100f09080f00,607) else (if page<11 then (0x40010320040202020204030131b108473f0402201f020231e8470204300103610104100f020238010318010308070109040061480c0305073507420f0f0b022d33d901d9020510060401b430e301c101e00e0208074109015a32f7305e100a0a070201e010020501e30d0807040301bd01d60107120906033e090132d20180610f080c060233fe0712030501e010020501e10f0807040301e010090604032c318002ac0202082b3020120b04050d0201e0100f030401e018020501f0080703023c060132d32603486705023488018037071939060131b80180370c1d30060136d7070f02020c020807122f0b0131c3113f78040233ef0f020735a30e010712050536d70f0a0f080719280801348701bf02080720060201e1170106051b060201af1435030330df039b2908110503019d31a9724e2e0a060330a402a301be0230050402a301c0012f0805032d3294038d0742070721080101c0300807031e060132934030080c05022d33a95001a80711100f20090333ae29018827040401b70a2618040301b1102f030435ad7e12070920060f080301af12020501c001300e04030e724f29070509070333df01dd0206348301b9020601a7080623040501af30081104045b34ab0801b8040501c030020501c1010633c6404510052f0605348701b50206019f08062c0807051c080900,496) else (0x339f38018621040501c01f020536ef10080712050430bf02b71001a8040501b728020601c01f080a07071f070130bd02b81e01402841070401af30081107051a07015a2d30df70104001371609013192740c052a11071911150a015b32f5107e3b050333ef0f071208071917080230a403e102380710060234f20e0821040334f20e1118040301c0012e09040301c0330507040235af7229091724060336fb0417091b040f07012e2ed802b277094044070201c12e0907050a060101f00807030213060236ef180f1107090f0702379c041701020c060236fb1b0a1a04080707012a060903020418060a09000180010103ad02040847050232a91d42030210100202180103080840030120023e030120043c030104822002023808200301400103041c0240203e060308021e030102021c030101cb2fa1018801b63a010701970802103002022020020204a2010320100202380810030140010308020e030136cc4d031c0207060236cc4d1f0203040d0701083802022020020204a201036201032018020230010310100202018d333f0303300103100808030140010320010304040220581e0206080120100f077d04090700,435))))) else (if page<18 then (if page<15 then (if page<13 then (0x3486019132033905035b651b1014050335ea01072d358d5b045c0505019f1c41030401c13b020401c020020501cf1c02181c050401eb021804140403070334e04d01af2e040401e11b0102040302fb5e020702ae01aa1c0218021a0201090a0201c0201f030401fc0303060402048731e304253741080408090101851a2838040201f72f8503b331300707090f090233ad32370722154e040106080b0230df03d10408071506033a03d4021a0201090305090135f6018023021c01020702060a0201c020100f03020c070036c6010134e3010133b0010132bd010104a6010104a20101049e0101049201010180010160010140010130010124010136b84423030122010101801d020110010101fc03040e040101e01e01090b050101fc0309090401040101020b020003860d010202033030080131f3120e3e3a260601032119040f24060103af010503aa010503a7010503a20105039f0105039b01050c0222203005040385012120040c0603018834881b0678420403090903300403050222060101c0011e020f0f060201b7091f080a0e06020187339f38018621050536ef1008070811060336ef1008071108060333a75e3307071f0a0700,442) else (if page<14 then (0x180010320023e03012f8502b3018040202b06014001021001020420020102a432a3020208180201318a6120105e0913070110300202201010030140010320010304020e03014008080301043c020220200202201c020230010310100202300103100c04030101c020100c030501400103019d3382152904032001031002020d0400018060100c03033e07012d32cf0180610f18060233d1611b0c0402027e6010020d0603018060100c03050302b301dd031d02050302bd60120306028e01801f020a02010908022d32cf7b08382522070332d16b10086d120603018060100f04040180601c0305018070020601e0100c03030638070134b024036410080102040517210c0103d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a070236e6052b14040334b875018b030536da0c41030436da113c030403982b020536e60c2411040436eb010603ad010603a8010603a5010603a00106039d01060398300c030918060133af02a0071504403b0908030904140d01348401bb0b152411060101c0201c03030e060133fa0920030533fa1a0807051b150702048931e1045c41050331b47e02611b0c080c0800,432) else (0x20043c03010180010320010310010302080202040438030140010210010202200201019e32a9280f051c160a041d0a01081802011030020208180202201010030140010320010302040c0301329c06084137090601200802020404080301202002022d31fd019f411e0109670803201e02021010020230010332ac01c03f0a07110603100103020e020f040030ff01f00f0504384c0614090233a16a060e060502018060100e01053c0701018060100e0109060202b770040a01030607020180600d120404018060100f04040180601e0305018070020601e0100e01050438070103940a2907070121070136e60a290f061b060136e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a190717120801423e601f060b0f0a18090235ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a18060b060101c0201e030432ce01c01d150c010907022f864503c7041a010306080201c03e020501e01e01050408060130b801c020100906030e080001800101700103101002027c01031c01030c04400d0400,411))) else (if page<16 then (0x1f92e901b01830401ca1210040407420c022eea1b01bb0196193128017709012eef03aa08137605012eef03aa083e4b05012c01b401f831a60304290713383e0b0101e0100f03023c0601338d552b18040201e01f020501f00f03020438060131f008170a070722271f310a012eef03aa085e2b0501500a2626040202f01b0f0869062a070104872f8603a90961050233a53e5403022f33e2431127050132ae01801f081948082008012eef038a10086f0c060301c0300f03021c060130e901d501b707092906090809022ed902a30190082838060332f43865540707190701019e2f85038a100189050230a3038a1020690502180a5e03023381107613040201c0300f030301c0350204020a02290a0906023381100183030401c03f020501f00f03020418060134e7030840301f11070130a20390030710041559060a0e0b0131e1010431c32020018504020c0a6a030231f920018303032eef03aa087b040301c0201f03020c06011731c2202066200b07012eef02ea4009018005022eef038a201178050202a52dfe03a20304318020207104022eef03aa1b030330a302f32f090c0e6e070201c0201f09040220200185030331b11041030531b1210f051c156f070301c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010104a050020160200202101002027e01031e01030e024003010180043c0f0400,523) else (if page<17 then (0x34e90103400103100103019d339702043381010408783e030432910180060908050202060202040418030132a93737090917060136f01802060f091801110e01091509012f850104432eac03ea03032eef03905a030332a2374003021030020230b801c00197030320200202200103101010030101e230fe02ca0709111f48180702380c0233946d13601f03152908022e5b5b02a52ebb02e640290e0a1f081b06180f026e2f8502bb68582010070233fe071a0f18050302e9019d5b31e61f0918160a070a0330b61801a83f0a0806090f090140010320020e030103db2f8502af5b045c44070201c00f30030533ae29018f2003061b070230a203b240101813060236eb300c030907060240010320040c030102bc01b54330f6050b31180d2238071f0a0e012f8603a9043c1236060201d110061830050201e00718032d0502018d33170a1e050233af01034001032008020201bd120e0a180503020602020401030201914d030a1202040809012eac03b337400907060101bd12111f09050601018d33201807050311080030a302da40080199050131ef400191030132af01032eef02ea4003032eef038a20080189050131e601022f31b9018003012f851a0380081f7a060131ad3f017904012eea1b01bb0191021c3107042f8501bb01af141d100603318a1c03110c0309041878100b00,499) else (0x18d2a1830040213038c0502160204122b090201e32d34c70711480603019f22200304328f201030061d020517070a02402817050518060301c02117010605060101be1d021c010207070201c0201807030214070001b434db02010180010131fe01b04f060a50060104892fd901c91f07020305070f1a19274f0e011b02d1018903031b03d1092004021b02d10199030333ab226d03032e30ff01f00f09384f0703101040030120010310023e03012001031004020202023c03015b01f730f00180600102250f09022001031008020202060202040438030102bd019d31d53c281f38070201ff060a20040232c51b02ce7c10201030080133c401032e3380061277050233cd010333ae4f02033392023b030333980104329118370303019d2f8603ad022b40060220200202339867020330100202038b061237310f060233ae06126e040333fb0104019d32e0020432ca010432914f02047032d63737040334ab0104019d3390020432fa010432a967070920050101f00f05051e1906024330b70180403f0a071f080140010310021e03011b01db767a0f05043b080240010310041c03012f8502b36120105e060230861b02d8018230180602028a60601f261218110800,453)))) else (if page<21 then (if page<19 then (0x1bd12110f0f01090701038e2316030912010207090101c0201e010504060134c612640a230e10070232d42501b22107050201c02018030403018e301d1f0204031608000180010131d21603071007080a7209016001010801020440020128010124010135ad7e0711312206011e010110010103e01637090401380802010402060301308601e01c157205023c0102380802020404020140020215040001872d0187019e2d5b2fce01af490722730c0136da1c020534e04d01881309050436e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c0424070136e4010534d40105039a37020432fc7d0334040407061b1c0414060236e339030113050203953802020212060236e3010603a5010603a00106039c0106039901060395010603903804060e050234b10e7304030425090b090a0236960a3e050c270a0e0803070801101d0a090510090132ac245c5f081a070107100c0b01038c0441060e07060236fc1d020633a40287018c1c0216030912030a0201bb061f1d040333af01fc020a14247e031b0102090c01028f432eac03b3370a1f1804080a0136e339031409070601601f0302041724070301c0201c030306140700,463) else (if page<20 then (0x1030020104a82802012d32cf01f8071110202108014331d9066104024040020278010338082003010180010340010308041c030104c0010201c03807019004020c0605020302040603090d081053250f020180010340010308100202040c1003012e2ed7028b01c03f090810090901201808030130a102d82a281009600c05090140010320010302040403012d31aa02d423180601500803201e02023808020201c03e01050c0187060338010318010302060217040036e1010603a20106039f0106039a01060397010603920106038f1806011130060136a136072101190707020180350b350406060236f00906011c03012108014331c7018040380606070235901b7e070708120705019907120f1a07060301804d022f04044001883601051c1e060418600b05018040380601051c070132f11b03d21230070713080132b6018078030312060201804038030401804137030401a907030e2a0706030180403806040401c03b03011105020180403e0305018078020601c0380601050c10070136f02907050207050e080101a320020532e102c901881e040501c1021d1e040361241d031b050336fc010701be0107241d0309120109160800,442) else (0x328a010231e101022d31df02022eef02f04303022eef03902303022eef01052eac03ad0204018005012ed702f4407f04012eef038a20090705022f8501b301c01709220579080131fb1807017105012f8501b301c01739700601308a01c02018031606023394170a0e1805032eef02d90110070208071918070a0c022f8501ba01b917390503019d2f8601b10a01b60a2010080709016f0d01121b53030101f92f850204028f432eac02f279050201b52eef02f210690502028f2eef02cb070815020406081818070a274810012eef03b3020303ad02043d43050102d81318303f41060101e0180703023c060101e0180711040201e01f020501f80703020c3006012eea01ce7c4450012c1a29090133cd1051030230a302cb260a0f05040818070901470d0232a73831030202ea40092d2b2806012eef029501801e170b1f1604061f0b01019d2f8603a3077005022eac03a31003042eef02ea211f0927060303a310081f40050230a303a211081f310f19080130a3028b01a8181f200907032f85028b43250b370e083f030608180d0130a303a3170861100601018042020418031c090107300b0202e801b52eef018301e00e0203050709181011071f20210813013288010431db047c030201f7319f38060e700602308601052fdb01fc156f04022eac02eb48572005060240090773040301c0201f0302040601329f035d200402028f31e1102e040531d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f0010201b201cf290711116007012001020801020240170300,578))) else (if page<22 then (0x20010308010334ef0110030230a102d84318081f190f0802020e0202040c30030101ff061220040234c2087803030851271f2805013c0e69030232be0e03773927060132f9033047201b25070132ac01b0103f03020221080133ae06126f040203b2524103024001020820020134ab087016092a060201ff050d1e12050201f631b2018d02082623070802021e020134a2202001801018060102bd2f6f2f8502ca081801b117090132c468197915050133ef070f103105025001a807120f0f20070201872d31bc03a6483818070210010235bc03072a071006010830481f07120f070133ac019f020232ef01032eef03905a030331d9023b400402083802022f85048a02032eef03bb020402eb504f0303202002022018080301348859104e2105035a30a402d21f0a07091810113017200d02318a018d330f080a17070202be2e32cb437a160707016001980703152a0603348801b7072318050201804f260a05130602028b01ff03020c110602081801c0030340010320020202028b01ff050c010f0106080133ac30343e040208781f23050501358f022e200a1a06020180403f111305024001032004020233b101b704261703060201c021180204050131df403a400602060101bd120e0a1805011908002f850104432eac038a200189180600,482) else (if page<23 then (0x1c020203012d01ca31dc61040302b001c00204018040201e0402018931bc206f1005024331dc020431df407d03030180403c0303018060020401c0201c030310200c020e02011b080004b1010101c0201c03040201c03c02010181050136dd0106039e0106039b010603920106038b1c02011130060136dd0105039f0105039a01050396010503920105038f0105038b3c020445038702221c03091808012cd6067a06040101bd0a160a18050201c007160a170105070102831e1e031b03031a08000180010133ac1720030233ac30077004012f31a602a10d0334103308022f33d40370076006012d32cf01f80711014e070101fb0411074805015a33d779080709074108012e2d33e701870402028e2f32f5306f05025a3386405004022d34ce20030233c60e3248081806022f33f10273040332f94d450303180802021337490704020233cf019e030332d451020434c6126e030335bf010434e8010433a567070140050133d970070f13050220010308023e030101ff030e13040220010308043c03010233cf019e01053b060101f80106121e0502348101042f33d4019a1030190600,421) else (0x38d010503883c0311040231b60401830e10050131b7186806120c06012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080230a3039f1b0271050231d03f0505071a060a68021c0b0003af0102202002023c01031c0402023e01031e010302020180030120010201fe010908130502040102024002015b34ea04033b05010180601f06030835070110300201338f6007050c0c0402060c290b0101ff041e1a26050101f731b724015b05022d018601e31731af03091f0503071a0f070201070102041206090117251a0101fc0309191f21060140010201fe01090833050201fe01020718050301fe01111023050201fc03091821050240200202042002010180401b081c05010818020131df403a202006060103f031bf3c18286006020180601f060338060230fa01802503183f061b08020180403f060318060201807f060308100507014001032ed801ae01cf111c0c393c080236d70106100209060138090220200202600103201c02023e01031e02040301018040201c04023a040f10030501403e02020180601f03060833070220200202600103201e02023285432d020f05023c01031c0402027c01033c02021b0400,449)))))) else (if page<36 then (if page<30 then (if page<27 then (if page<25 then (0x2bb2eef02eb255b42060101e01e01050438060101e01f020501fe0105040830060133ac067d1f040101c03e01050c050201c03f020501fe0105040810060134ae03100f0401039023084f20031e0700018001012d33ad01fc0c03444c070332fb02b1210311303907031c0440030103f0010220010304023e030134d66b04030439060134af01ff12160402200103040838030120010304100202020e020208083003014001020420020136d703221d031e06012f85028b01c718201113070131ce01bd0a460a47121108011010020101cf102003150c0601202004030134885828086c0403070104ac010201c03f146804020180601f060b050333c20180550b1f0908310802338f601f070a072a07026003031903061a031c090230e201ef5a02019c071107230204190c02038d02420418050236d7251d0e040334c2550b1f09080f0306080a0301c03f0a071105024001032002021d04003286010231dd01022d31db01800301308601e01c06010d060231a24206081006060870090131ca2018070e036c070101e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060101f731b701802404013e02b13c021f023e0309160a01039d0105039801050394010503903c0311101c0600,474) else (if page<26 then (0x1c03f0604040332e15201ff050c313942040107100c010180403f0504090f0701019d319101804044040c0c080132d40180180711102f070230851c02d85b57180602019e5b2eab018301b8280e02030507093926210611110201c10e3005050e09070101872ff702ca0405100c020a0304051c1011200609010b0b1908170132ac0180403f090809070801308501f601f1182711070504200a00018001013281080872040132c51c02cc01934c05015b33c5086d040335d81e384704031e0240030120010302043c0301200103020838030120010302100202040c0202080830030135ad01930a202205013e022003012d31ab727e0f090731012f01090f290e0234e8437e0a080d060335ad01850e0a231f060135f7661f1a0605020204020235b2024037031c23031c09014001030208020235ab027c040b0a0623080335ad01840c171907060201ff021606260418070136da22020501091b1d030913070132f10e224e30120e070232ee10317f050c060201c11e20050408060235af019b200a07110601400103021002021b01cd01ff0c270e0f07020808100301328c084f030320200203010180601f090906290702019d3191018040480810011f090032b201023287010217328501800301338201bd06241a7f06012fa8018a01c32004170a780801338201be054a040230df02cd280773050130b201c3242604032f861902b1490710040b080330b201c31d28050a060230c001cf111f05040169080102bb432eac02eb0180421e0700,559) else (0x230fc02d31d33102d1408025a01b52eef02cf2309070829040d0701060f131002028e30b71b02eb0f084907052c339d0304080908061142071f090d03028e30b71b018301e010030c03461f030601370f01018732f304180a08027c08020180601f03020c060201eb01e01f060b05020180601f030605030180601f05040401807f020601e01f0302040806020180601f0505050335aa08191f6005052eea1b01eb01806006190901070a020180601f0309053007010180601f03060b06020180601f060b01022d080101b543319742021c1f1108032d33e9601f030e0729080132ac0180470830050232f003a740030421172108010180400b34031e060135f760031c060b12070301b55b33e7600324100b031b0a0132ac01c708300302021a0801318a6f200305318a018708022f20060232ac018047083505030180403f0302040602019d31910180404503180701318a01800e290a20060234881b023c5f200a0702018040013e040433b301ff212136103005080301b5019d31d00f30030205071f0a26081b020517110135f7630c10061d030a11090103f031bf3c4749050232e102c908018841050230e60180063d0419060235af3c47381105020180403f030401c7041c18030e06020180470830050c0602019d2e30e30180221e48070335aa01072d34e93f081801a0060430a1028b01c003052ed7028b655b040535af3c403f09050334b8757c3f040535b03b450a30050535af010734b07d0207359815019b20030606030180403f05040401807f020601c03f0302040503028a60604503080602018831d902c90801c205032d34e93f0838018006042f85028b01c00305019d31910180403f0a060335aa0838018005050710200900,637))) else (if page<28 then (0x4331d9025b04022f8503b302032eef01052eac02f04303032eef039023030331ba20180703070718080332b2060203328601042d31db0204329c01052eac03ad020457050232b20e020332860104329c020c0303328a01042eef03b30204328804084f0402028f2eef02da10070a06072eef02d901100702080719180a0430aa019f10340f0611070332b809084604024040020202da40192d2a05022f850104432eac03ea03032eef03905a030330a3039a0848040331d9023b03032eef03b302042eac02eb4803040390230204329c0602043288010531db010502043703032eef03bb020432880c2f030320200202028f2eef02cb07081502040608181811271f20100134e70b0769040233862d0b0721481f07010180010340021e0301018001034004020202021c030101800103400818030101b5019d1731ba0e2a070307071107570a160f0134b1370203018a01020180010340100202020e0202040c0202080810030133ae220e560c020b0701133810700721060002860180600f10063b070101b5328d01800f4011072039090132e95f210f52022507022c339d07190803050742071f03060d025f30700504030180601f03020438200800,445) else (if page<29 then (0x34e04d0190030536e3010603a4010603a00106039d010603990106039501060390080403210502039d0403101120060136d703110403101918080101b532c601801805190e2a03130a0136fe041904060e0601338d03ca0711132c06022d31ba5a038d0708092718090202cd3e0503300a0e070201af12020501b70a020501c00130070705060101c030080703022407003f030106040301c03f03060107018f07010180010101f83197053d027b060101f82fdd01ba261c02017a080135c848020231ba2513070307071877090132b801037131b102032eef03902303032eef02f03f03042eef02f03d0204086f07016a01012704140304018b01c01827110718096709013f0406070711080a65090132b80103432eac03b303032eef039023370402712dfe03bb03032eef03902b0303328a01042eef03b3020430a402f03d0204082f070231e40718050c2d06025a30a402d208170a070928110a0331f0054a0a0403400315180307264008010180010320023e0301018001032001032f8501cd01ff140a04060202023c030101800103200802020206020204043803010180010320100202020e0202040c0202080830030101b5432eac6b01e30c280188080231d702f21e7a20210600,460) else (0x100102080102024002012020020101fe0118092017060140400202780103380810030104b401020180010340010308040c0301041ad00202041acf0202400102100102300802020208020132c601c027130505013b1a9602043d1a95043c040201ff050d0f2f050230100202300e0202380802023801030801030801f702051a08180807060a02019d329b7c0e03020601030b01212001270700432ce70180030136e1050a180623060136e1010603a20106039e0106039b010603970106038f0806012120060133ac0a1e0852180601018043350601110601339301c11b011b070603018040380601050c070132c401804027110a060101c0032d0807032607000180010150010135af7c1546040108010204400201202002011801011401010e010132936e0c090401400102380102040802013c0102380802020404020140020225040003941503180425060135ba044045040436da0c09032120240700,351)))) else (if page<33 then (if page<31 then (0x33ad070920040231e0370205329007090917050231ac01c03f03021c0f0702101808690401339001c00f210f0366070133c6010332a91d020232a020020330c101f007080663060131c401c335030431ab01cf2911040532ec030c0c092004080a1e600b0131c401b70c240a300602338407090f290f0a070231c401f1070c1c05033288380401050203190c015f0b0133c6225e030132ff10020333ad070946040233c601033398010332a901030390133d030230a3018b01c31c20213507021d20430301329010043d093f060101f0080703040602060103023c07015a33a026182f1029070101f0080721040201f00f020501f807020506080103021c20070132fa310a1307045819080132911868030201b430a103950d0c045918080131fa1076030232a302046d040232ec3f05050710010302134c130c0131fa10100265050233c6224c030232a93d31030233b209710612050133ad0704057b050233b80e720e040132cf301001830402339701046f32aa20590605012f31e030100185050232d201042f32a5047c04022f3290102065050233b4040e720a050232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f0302042807000180010103f050270300,474) else (if page<32 then (0x30fe03e1021001070720080101e334d7060103021c1f080102e830a402fd0671070c1b080133d41f18030302e8308803ee08102006022d33a901f807051c171808014001020810020133cb04086a061018200f09012d33a901f80721050301f807120f040334d231780e08060c21080201f80106210f12060234a57e07070c25060334a57e0721040435a307070812170a070202010234af02700709061220010e0a0101803d1229070509070133b55a020233fb010333cd010333ae4f0203019d2f8603bb1f4005020838020233eb4002033010020233ae30500f0402019d32e0020432914f37030302fa2130030333de4f07090402300808030130a402a301af0f211906022d34a30711101a070529024f080c0236d70106038d01065001a8071230050336a03707142e05035001af1206200a070708014330e570503807051b1424120b02400103100206030140010310040429040035b1102001a10401018731fa10030233ab0104019d3290020431fa07090189040133c4010232d40102019d01032d32a902023293010201b430a302f5022c05027132a3020430a3039d020433b4010532970c02040180050101b431c401e70502041607056c0a0133bb010332cf40020332ff102069280500,463) else (0x7131e030100183050201cb2ed803ad70040201b430a302f210306b060232cf40200303338f0818630402038a20083e2d0502318001c03f0505170f5112090234b20103019d339702033381010333e351020332910180060c040271329b020433870501800303319801f20d10080a5107032e2ff503957c04080602019d3191018040490702022c09000180010102be32f408285f050235b2721d030235d301035b34b377030334bd026b1004022d35b0020331d90187020334dd018202030808020233a75e020333f6010433d777020401b633a54f0f040333cf087e08040334d8010433fe010435b20187020435b1010534a9018601070140060110010308023e030131d9018708033d050110010308043c030130a1028b018047183806012f2c33aa018008652a070301b432bb0718040301b432c20810040332ee10305709050333ef070f0207050332d101f80712060731070134af020c640707020612090235a3070708040e2f07015a32f106781f09012e08012d35b8020331d9018f020310010308010301e334dd02043485010433d7018601200402021e0202041c020201b432ee1010771011070236d30c020230a403e10207070a0720290900,446))) else (if page<34 then (0xc010101fe0126020818060240010302080803010801f60105021a081808070a013e010201fe01051c2d050236e10e0121150502301002020e022f03003390010232d301024332d102024332cf0180030132bf0e28200a18060232d83107070907050d59090101f00e010938050101f00e0121040201f00f020401fe01091820050132be02087d0c0501338a010432c901044532c70878040201c03e010504082e070031bc3e02019204010180010131ba021e7404020c044003013e010132c21402021001030408380301100103042002020818200301020604680402400102300102041002010e010132c9018002022f976e01b60a460a660a0909013c01023010020204020a024030043a020e0a020c040201022d02002fb30390018f030132d001022d32a5020245328f01800301030c0c0920020a0222025e0b0101f00c030938050101f00c0321040201f00f020401fc030918200501019d3290040183040232857502050e0501019d3390020432fa02080b0401329118373709050601349001020187338d022c0400,396) else (if page<35 then (0x32ee080188070218011f080135af7c0f09040435a3010d01070218070301f00f09031503060235aa08187022050301f0030c031f021d070101f00f0622040232f31b1040111621070231ff01f00f031e050333b301f00e01051c060331ff01f30c03061807070201f00f090318041907011b01db762b4f0f030621090231ff01f00f070218030617090132a2100246040201811e21030332ae5807091817080812073f0b022f8501db3001cf060a20070201ff030607110f060201f7080622040302e833f60810040401ff060a030401ff0504071808110701019e2f8602a368182f300910090132f10e224e220e1207022f85028b01c01f20030e07012eef028b654304052eef028b018523180504432eac028b01a808100604019e30b208565f0625160911063f050c0e0131c211102f22070f0202050216160a0e012f86028a019f08191f2907021d710b42040335af711a030401b50e0c33040335ad023c7f040430e201a404183f0504048931e1045c20030607021c028a01c12e1305040180403f0302040602019e3190680f290713064503080b0130b75901820717070e0b49090232e15201ff212136103a080235aa080801b0040335ad010634881b023c7f05034330b701a2021c3f0603018041023c04032f85028b01c01f200a060201b50c1e2505050201b5019d31d930110f2848080334a77c0708070218180107300b00018001010e024003013c0101100103020838030110010302200202081820030101f00c03211d050101fe010509131d1207013001023e02102f0400,575) else (0x1f72eac03da03032eac02f06a03034a01033392023b0303339801042eac03a33703032f8a02c93014330503019d2f8603ad022b0503019d2f8603bb030402f04b1f0303019d32b81018040332a9180a1504031030020231f201d429020c0c24070234a2093769040334ac3505051748060334a2404821171006012eac038b18370403038b18181f310f0601018001034001030e161a020e0501018001034004020202020c03011001ec030a03340b070131fb186e030233c4010432933737030235b2081632301e200702019d32a90204329367020333c6184f0303019d32e0020432ca010433c60105329118373007050232911837310609060101800103400808030134a220204838050301f9328f030204010e03150908201f0a0631100001f00f030204380601019c319001804718050201ff06030731050132e102ca070711090404301f1011300d0130fe02cf3c051310181f0a270a015b33b301f00708050433b301f00906031e060201f00f03021c050201f00f020401f708061b04022d33b101f001020c06040192020b0109050301f00f0306040301f00f05030401ff030204040332f37c010e070218070201f00f0505040301f10608090117060235af7c0f090315060232c502e802027a0f090810200a0135ad7e0f030535ad0185080918011f300800,490))))) else (if page<42 then (if page<39 then (if page<37 then (0x18001014201014001010a010101a50102400102040802010601014040020201c1370721210502780103380802020404020103df010303da010303d6010303d3010303cf010303cb040333040036d703041e040436d70107038c030919040403ad010536da1e04030436d822021d03090601452d99067a0605012d33eb01800d02200e3b07090201804f20090601053208000180010133be02047704012fa002ba3505050e096f080131d70390130f6805012ee902e73f18040531da350a0e090712070202b702161812260a560801019c32904f030233c4010330a103a3020333ae183703022dfe02ea202004032f8602ea20190730060230a302f04b030330a303902b1f04023592051a0302019d018831b0030431fa1710101840060110023e03011004020202023c030110080202020602020404380301019d2f8603bb1f162a060102d231da350505174827080110200202021e0202041c0202081820030101ea01807f0603081f0701039073170301039001031f067a03022fa002ba35030205175f0802404010310400,397) else (if page<38 then (0x32850102019d329704018004017132c30408780501338a010433b404080276050101c0380601050c70070132f91b1e0a071063070101c335060121050201c0380601051c060231b601c3390212050301b706380a040401c03807030402b11804031106060111090301c03e020601f80601050c050302bb0e31030601c83b0707070310070231b601f51209040431b601f51506010f060201941c01c0220111080305600a0131b601c03828015f060102e70601070703100703101a070707030d070408102b07110607030e520a0101c0380601052b060201c03b03011c14060201a33f070710050331b601f80303120d060302b803152a040501cb380717040432f94302063c01071e21070704053f070304090712070201b718260a040401b718290601210f070201942601c70b060105020a060f0b03019d31df01330c0910080803019d31e0092a0c0913050a090201c0380728080502182006010512011107090201c038072e040301b706420826020602319802b8112a06010e07040e2a07050207210703019d31e9101a150505101a070e040531a501b13708101106032e2101fc030702151906040401090107080805090151150101b52d31a402a4400a070721010e02410d0171329b02033387054b350401018733d0050c310707220610102b0c0133c806061b211110362a090133f501fe01050c1016061c280a0101f807020401fe01111020050133019501b709172828083b160a01338b120e11070a5f070202b13f03070406010d1806130505070a10560b02071127030205070722470a0b01712fb203957c0402712fb2019501f5030c0c105c04360b00,606) else (0x1fe010e0a0c1a060202e832932807071a06032d33a901ff0819050334ba40291018050301b4339501401916060434a20f3148040534ed3601060f05040199070701071206035c2d33a901807818060434a2404803052d33a901f80711050433d801857a0809050435a3010733ab01f8070f04050199070708040533ab01ff08070210060334a57e07130e05035a33cd01831809050301e332cf018078180e0217080235ad7e15141605023485018006731e0c14070232f102047837050335a3070f0918050333e760070f0a0611070335a307020635a4060f120f050301ff081a0e080a06017132f24c0302400103083802023e010335aa400a3e1127020808015c32c9018606730e031020090235aa2020500a0c1d070201fe01110d0a19060201fe011117081107070135aa1030481e1d020508012f33a3020196026401020c090335901b027c0e0136070235aa4048030436d701061e2005025c33c6211f51171e070204010235a4020b0135050336d703041e1f0104070130a303a317085005024001020802020135a303040f040535a307050a02042c070233c060020634881810030534a20f013069050334a21030571220060202bc32f37c07081020090802420180360710020f1a06090201805f100c030137070004b1010133b601023388010232cb01024332c902024332c70202019d329b0180360400,508))) else (if page<40 then (0x8200202041c02021010600301348d402056040233a538020332fc5110030332fc5a0706540501029f06012e1207071b07090202a620202906015007012f33c60e02304842070101b633c906067b050201b72d33e810560503060240030134b30f0840040434b3171030191633070132f102047818050235ad027c030435aa10304107050335ad018104113105010801030210020201f807050c013006012d35a4060807042f070101b633c60906013069070235aa01062d34b1771030050435aa202048040335ad01062d34b17a027c050435b020203b07050301f902042104022d35a4060819050234ab086521040334ab087016040334b370020533a73d0b070f050301b530bd1302ab0940291006120a0201f80711010f050208105a06200806025b33cf0f202029161008035b32cf01f807110e02210801080103022002021010020201f80711070a050201f8030421040301f807111001200601368036110b1f050134b201802202490b0c1c0803039803041f0404039807051a02041d07012d33a901f807181806025b32cf01f80708171107022d33a901f803052f33a9019202640721070333d473071110050301ff050d0f0f1206010f08400e212211070132d425550657050235ad01850e2a0402339640191602081f07022d33a50601f9060813070301fe010e0a091d06022f85028b01c31c041c0a370800,510) else (if page<41 then (0x5a34c9020733ef070f02070722070134a20e032f4821060201f80703021c050230fd02b11809060188060330fd02b1180f790f060335a3010608040435a30703050712060201f80705030401ff03020c040333ab01f8070a07050302b1180188030535a301060f0210060234ae106519040301f807050d040332fa01f807080a050301d201ff050c010f060235a3070807040e060201ff030e030d050235a4060f020709060233d970070f1005032c5b32cf01f804065b32cf7a027c071107045a34c9070f020e060334c90711010d0220070135aa20204811050301f807050c040301fb040809040333c81010680f0211070233c81010680f12060333d401f8071110011f070101f807030e13050201f80711070c1d06010199070f03040199070708012006025a32fa01f807111f060201f82eeb1b02d17a070817080333ef070f10110502019d07030c12050301f807140d0f050233d401f8071110010e11080134d00f0210010e020f080101ff03020c0720060201fb04111116050233cd7c07071811080908015b33ae22132d37280703010605060709061a06380a002e2d34a20304018733c82020018a050103af01023808020201e107110707021a07080206020180030140010308047c030102a3140d21070772070140010308100202040c700301029c07050c310707056d09013801c0071110170a07043801c007050c270504010710690c013801c70513200505071007620b01402060370400,543) else (0x30a301042eac03ad026104012eef02ea40105605017132c650030131b001d9070907030c0a4c09017c040202020240030130010135d52020460b062f070102bb2eef02eb0180040231d702f240392505010401030220020232e102ca20081c0c1007110107071e0d0231b2018d02082606060201fc03041d012006014c031110010b010209090a015b34bf65020c070128080201fe011110031a0607016a02140504013c01023e0204030101b331ab72027c0f103131021c230c0201fe0102071820060204872d31b6043d25060301fe011110031d0307010201015b30fd02c92071171b02013b0a00338901022d338702022d338501800301019d329002080b1161070101d001fc020141050101807c03030301807e020401fc020121040201807f06081320060101b432ca02022013060101eb0201fa020109082b07090133ac01043381067a030232fb4071060401019d329b096c02053a07000180010171329b0e2f040202f033101f4005013c010135aa08385632050108100202020e30030108200202021e20030102f033105704024040020238080201018002060301040101019d31de7a39060139070031bf0450280a3e060135af7c07030e050201f80703020c050201f807060b3005012c5b32cf01f80711060434c907050c070722380800,484)))) else (if page<45 then (if page<43 then (0x80830030133ad01fe061329430603041c0202081820030130a103a20266040240400202023e023f0400592dd90180030101fe01050408050201fe010c0530050135ca02401f15050201fe01090b2d0501018832b301f00e01091b0419360a0401fe01050418050201fe01050c040301fe0109030401ff0207030401ff05040810050201fe0114030335ad7d080e040335ad01880b0d20050132e15201f70811101718291f0a0335aa0838410a15060301fe0109080d061d07010601f8010612050406080a09061a060101fe01060e14050201fe0111150219060101fe01090510050301fe01090f0612060201fe01020f130c113e080031ae01c03e0101820501018001015a3291041040050104023e0301380101020e3003015b31d902c90188030c2d070132df02ce0183030e2b0601404002023c010202ea32ee02018b022e040701018001034002023d04002f33ff0184067203030e080235af7c06030401fc0303060830060133ac04086503091325080101fc0303011d050201fc03030618050201fc0309030401ff03060810050201e233cd7c0f0b0a060201fc030c0c0920060101fc01020918011f070135af01910f07040201fc0311130419060136d701020702191d023c0900348301012f850102432eac049003012eef02f001a003010180010132cf3010763b0500,495) else (if page<44 then (0x1c03f05030501ff030204040402a42619070208060306051c170a050426019a261907030710080202ce041e1a1805034e01fd3f0513050301fd3f0502110960070130a302ce401f5e050101c03f06030815060233d018070415110708060902030903050d030c0f070a10050c026c26019a0f120519071a04015b0c0133b50e020302d3328f100810050233cb01032f6f32af0303019d5a2fdd01f908050202a42619070a15060302a5251905020a100502590a0101f72fb70284040f0904055709012e338f0818040230f301f9261907050501993f050202180f070207050c0e0217071f0a510a011001b0102f06031018080233ae18100850050132ec30140c0718034e08015d01c0112e09081016080207029d071f19050607050c0e0217071a0f074a0b0131ad01d00a0e040501d0030e030601c02619070307070306090308261206040518070201b40101f62ecf019001cf290711090201e80306081007030e48090130fe02cb0106050c0e19070a0709190d025b2e32d80e0a16020f09050a0a470d01061220112a460601019d2fd502023801c003041f021e020711263a10013c0e3138040132a7102831040101ff030204083006013291552b03012ed44302b34804042ffb01c106083a0e282021090133d01107060317071a02033b0b020110071104091f090f08030e100f0a270a0201ff03020418050201ff03020c040301ff0306081020060101f83291182807130e070201f83291182807180702180901039a0206010508040408040a02056502144005000180010132e15201f807141c12780801172ed9018a01c03f05040831400a0102043c030103f001020404380301040c303f0400,620) else (0x19c2ee90386202048060235af7d0c1208180601318a01800806320502318a6f20022f050234a70c700721050201fb04031e040233ab01f807080217060201b533a97c018304045c32fc0185730705042d33a901f9030533d801857406040435ab027e051105032d33a901f8070a071007020199070f02020e060234a2101068040534a77c07070e0c17070101ff05030911050201a00f02070a050231e901ef19030530270f0208090b0235ad0184010b100716070132f301910a0b15050103880c11030d13060135af018912030301ff090f0414050201fc030408040401fc03090315050335af019704050f0c060132f301831020040233d851019304180502019e32a929061f050333cd7c070718050333ef070f1004032c5b01f630d90188771807042c5b32cf01ff1107071108022f8502b301800e320503018834a70183071a05035c2d32cf0192026407111009032d028f2eef038b281801021c03060f0c02028f2eef02f043410e060201f708061b0708060133ef070f02101106410800048a0101338301022d338102022f32ff0202019d3291020231fb0180020131b7057b030133ac067a03010411100306110707021703020c08024302a40304053309070301c03f020601df20030204087007012ed44202a50f4805023c0e020232fd40086904012ed402e70f41070465070101c03f030204050301fd0f3005020218070202d205020a0707020215110a0301c03f030e04032d3001c00f0504270908042f30ff01c04404081060400900,561))) else (if page<47 then (if page<46 then (0x18010308080202180103080103040404030101d127020301e010080403050120010310010308020245040007071a0f1907051d4309014401801c100f03061c100f090b01018060100c030306070101e01008070302440700038a0180020140027e03014004020202027c030140080202020678030140100202020e0202040c0202080870030140200202021e0202041c0202081802021010600301140d021518101246080101b534a50477040201e333cf086f040233d410644004015b34b60864023e060135b2185f04040202023c030102060202040438030131d240330233050134a50477100402020e0202040c0202080802025b2d33e0450183030507022d35aa03020330060135b2047515040235af01830e03022ff602cf7c0c0905022fd9029010203710062a080135d80677030331ad029c030c090e050c48200a02021e0202041c020208180202101020030101fc03030618050201fc0309081005020389030b0602040a070201ff040d0709050201ff030613040333a1306704051b060101ff0c0c0a040201ff110704061a060134d00f02070719410700,413) else (0x32f91b2103031b10113f040235b70a4031040232f91b322e0402338c08020433930140213005015c34af0a403905030f403106020622070101f0080703040602060103021c0701368b0728070919060101e0180703040612060103020c070131fe01e0030d50012610090901338620403906050132b601e0031c03063c0702018a308d02d0072a10050a0306013b0c0233fc054039040301e0100f030204480700018001011001020801020220020104a0180201200102080102021002016020020270010310100202100802027e0208030101800103200103100404030110100202100e020218010308080202180103080103020602470400018060100e010504460800018001012d31f102bc0324293b24080134b9063107440502100102080102042002010b040c04110501200102080102041002016020020270010310100202100802027c01031c01030c0408030101800206030133f006020d1011060210100202100c04450400,362)) else (if page<48 then (0x808020201e333d70186030333f60f020333fe010433cf010532f50187020435b101050393010534a906018001070120070110010308021e030110010308041c030101f708060a18050130fc02d813483f050234f901032f33d47a030302eb25422004021010020231d101fb0735095706031808020233d1010401e333cf019e030333d413018603035b34ce1f030335bf010434e801045b34e60204348e010433cf019707030333e7671906011006015a32ee040c0190050301f80712060a050220010308020e03013680361c0d040120010308040c03011b02d10189200402081802021b02d1019903031b03cc021c040310100202100103080808030120010310020603012001031004020202020449040032f4180701019105015b3587020233d2010233a701022f33a50180030133a106122a6f050101b530bd02c7406105013395010401b53393020432f41f0140040201b5339301053b050233a1063c1e51050131a50401d10b10123e400801338701e20e223f480600,378) else (0x181b02d101ae040133fa010233d101022d33cf0180030102bd010802b8010802b510020a02010907022d31cf01e0100c06060301e0100c030306780701028605040c020a03091401630b0101e00b060b0309294f080101e7090c0309171c070231fa0201de100216270c4509012d31cf4001a01c0606181c440a0101e0100c03033e060231d101cf110b17013d070202850808080403053c080231fa0201de10021606030201de10020d050401e0100c0309050301e0100f030501e01c020601f00c0303063806022d34a30f05100f03011924400b0102c5080403053d060201e0100f0939050233cb110b44123f060102c4040c020a030405330a0a023201ae0b070d031009160a02083b0d0101ad100f04433a0601181b03d10302180386662e040132c51b02ce018c02081b070101f00c03091805011802ec019a1404011b03cc08160213060101e01c0303060806012d33ba100183040233fa010433cd027e030231fa01e70642143d024c080001800101181b02d1018d22050120010120010204010202100201602004030101f00c03030160200202700103101002020c0202030101f00e020201fc02014b0400018001015a01b430e75d01e718400702019d31d9503f04025b01b333c6221d050231e1771003022d35b0020334dd0182020334bd027303033682370820490500,496))))))) else (if page<73 then (if page<61 then (if page<55 then (if page<52 then (if page<50 then (0x1e0100e01053c060231a902af100414050331f801e0100e0a050301e0100e0109050301ed060c0207050301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22090202ab0e0a080f050418200902010e091801051a1111090202a6100e06040705042810400b0101cf0e10110144060202bf080601073d3d070131cf01e01e060138060333bf1402070f050119100f0a070201f00e01054102060233bc06110416100f0901390a01020c090a0f024738080101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e0301200103100103040878030101cb04111c030947070120010310010304400202083840030101e0100b04033e3b07012e52020201ad4f032e04012d34a30c0309180c140c27100b020c04200301100103040818030135af7c0609101406016001031010020233af01fc0f0c295b06031c041003015b34a70c76011d0f070120010304020e030101895b33c640600202030d09012001030408080301600103041c020210100202700103100103040c0403012001031002024d0400181b02cc0201b14c0600,429) else (if page<51 then (0x1804026218050333e701800604025406000180010130b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a30467030233f83e2f0302602002021b02d10189030331d501e0100f4101160703100103038666091010050104a001020180010320020e0301181b03d11d0402018001032004020202020c0301018001032008020202060202040408030101d7181003020351070001f00f030204050201f00f06031805010180601f0302040850080003af0102101002020e020180030120010310047c030120010310010302087803012001030240020201bd23100e0140060101d7190f413705010e022003011001030208180301101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e010504784e0800,338) else (0x5a30a402cf081a02080709060909101107220711010401011e010218080202060202015a30a402cf042807050418101107280d0201f80106030401f9020411040343318501bf2020050c1001570a00349c01022d33f302022d33f10180030135cd69020235c838020335e818361c040101e333cf01800303028f33d279040e14060101f806011110050132f37c150a0b050134cc1c040756050001800101080102042002011e0101101002011801021c04080301060101018219d60209018219d52002085806021e09021c010233c801890d120402180802020404020102550200349e01022d33f502022d33f3018003012d33e8086124050104030b0103120601039801050394010503910105038d01050388040311100501359c01022d34f102022f33d4019d0302349901850202349e010433f301042f33f1027e04022f319702b10d0102070702070f43300d0201e134e40f0302329401e01f0908032d013f0a0a0235c6010334ef01035b34ed020303a6010403a30104039e0104039b0104039701040393180402540500,397))) else (if page<53 then (0x1e01021c04020202025b0300349d01022d349b02022d34990180030101d001fc020401807c02012105012f35831e621e050101b43293280718070601349501042f3493067a065a060001800101028f2eef02d33d233f060108021e03010804020202021c030108100202020e0202040c10030101b52eef03833037050260200202348101042f33d47a030302d83842030301b52eef03b31f040308180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f04022eac03902337040334d001045b34ce020433f6010433d47a1807015906002d2ec50180030132e02e029d0f090d0b04031904032c04210f012d5b34a22068040b12080101f807030e10050101ff030509070906012f2ec1047c040232f3710b071d04580700018001015a30a402ca59104106015a30a402ce231109181011300a015a30a402ce231109181018290a015a30a402cf3c1810120607220a0106022003011c01d201f906051d06011c010130fe03da1a03010230fc02cb081e19190808121b0b0235aa2020480e140601028f2eef02ea070a072011111d130b01080103021010030135ad7e06010b0d0a07015a30a403eb0904011801021e0208570400,450) else (if page<54 then (0x1f92f8502da090e050c191f090333e8071119070315070332ef18070502020f29080401a001901f090f050630fe02da090e050c19070533d0081704061808100f09030c0309070504030d18100c030a0d021f050c010e0a170111070a02019e01c90215100305074109035b319702c80e1138090127090134c20103135a26030130fc02d3186804023395016118040134c2010333e76d020234f0066703025a1313030132eb0e3249040301ff0302040810060130fe02cb090609100201051a0e081a1c0e0235a90f314908060a0701045a1c030435ca6e080402046007000180010102041c0301040418030102100202080810030160200202021e025f040001fe01050408105e07000180010104021e0301040802020206180301181b02d1018d040204100202020e02020808100301602002022d01f931e1280305090b0803041c0403011c03eb02020180010320010301f92f8503ce1c04032eea1b03cc051902025d080035af7c06030301fc03030e10050135af7c150f5c05002d34ee02012f850102432eac03f003010180010130a302da40084e05012eef01042eac03ad024104017c040202020220030118010135af7c0f0c0a05011c01021e02045b0400,451) else (0x1c03ea020134c00102349701022d3495020233e901025b33e70202338f010234af010333d4130180030101e01f030204087007011802e702316c050133ef01045b33ed0110040202e7021c1008690601039159020101e01f03020438060201e01f03020c050301e01f0306040401e01f05030501ff030204040401e01f060308050331e901e0011e09040430080203110b0903050c070307050508060524070201e31c0903050f06031404060b070821070206070a070504081818090233cc0408170406201040090131e901e01f09040430013f09010201fd050705020529023e0a0102ad0c130903080c24080201e01f090b042903070231e901e01f09083001023d090101e01f060338050301ff06030830050331e946019a01250202061609040196019a0e1104050b07050196019a0e1107020803080546019a1f07020902131a090332af019a010e090e020206160a10050d0231e901e0030c19030516110a040b0201e01f0306083306030603040a0707020404181b023b0d0133ef01045b33ed020433ce1f0140040234c8011030040231e94602019826040616021d02390c01338c0818062238060102a80e1109040430093709011503020401070a260a360a0131eb01de03030909040a020206080c17070a34110101e007180c040501e01f0903082d0f3108011f03020c121e0109082e0a0101a91f060b33112c07011f090b042c12060231e920281001971009201803040e0c020e11090f11180708062b0a0133c9030c190305161109162a0b010703090804291807021f0302043807030e2809011f0908010e0a181808025b33ca2304120c18071227600b00,608)))) else (if page<58 then (if page<56 then (0x7119e7086806020e07020c010208080202040402010265020034e801022d34bf02022d34bd018003012d34b640310a0e0601339e427d06040135e601022d35bd02022d35bb020234dd010333d4018d020234bd01042f34bb027e040231d9018012030234df01033485010333d4018902035b34bf7a030333ce1f01402f050334ba40310e040335b1010403a6010403a20104039f0104039b010403970104039301040c02720804035d34b10c740604026408000386010202ea0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c02020808700301023e0202043c02020838020210304003012d018834a5047720060102021c030135ab027b08040202060202040418030103b20103280102071216030203b2190f0302020e0202040c02020808100301048931e1043d0403028e33ac04402d150a070108650a1709610600,339) else (if page<57 then (0x34e101032f34df02032f34dd02032d358b0204018934af0204018833d502018004023591010435b10709400403358310053b0403359301055d34b8202039050234a9087803035d31f102be0940050434b720203108050234b1092057040334b109710602066a07000180010132fa2b4f10040108020e03010804020202020c030133cf050182030232fa2b57030208080803011002060301100402020202040301019d31d930203e050233d70277030333a74f0f030201e333cf018707016906006f2ee50202592ee3018068040001b733d4018c03010180010106021003010c010133d90180020234a90878080905010801020e020803010401010e01020808020206026703005935bb020101e333d4018d030134e601022d34bd02022d34bb018003015b34b2082063050134ab7d060f04012d32ab01ff101117500407090135aa040b046605000180010101e333de4031130501080102041002010e01012d31ab01f00f0a0631331009020801020c040803010601016f19e8086806020e04650900,387) else (0x1b633cf018003023585067a030232cd02b00e0a0707041e400902338101fc0608064f210406720a000180010132f620402804012e01b401f931de110927180e03170b0135ad01042d35ab027b10050102020c030132ad18039a4b080502020602020404087104002d34e102022d34df02025b010334b301025b34b1020201e333d701800301028e31c401e7180534060132eb0e12204908060101b732eb404906027007000180010102040c0301040408030101b333d40240160502020e026f04000180010104020e0301040802020206080301040c0403011002026d04003694010135e301013481010133d30101019d32e6020132d001010188010135aa200472040133d010205e04017132a3020333b40c024104017131e0402026050133e3010232c620020133e8010204b431f01b0301100101080101040101026b02002d35e702012d35e502012d35e302015935b7020133d917400e21050103ac31d90180030231d101f80e1802200f31080230fe02cb260217180928080230fe02cb031c07042d0808210e0b0134b109403106080601358a0180066a0400,412))) else (if page<59 then (0x30e31b02cc1e020203600801181b02ff52040101fc020141040201fc03020401fe01212040050102ff330d103505011b6b01e01f050438131309011b01b201bf110f0a100f0a0d7a0b00018001011c03c908030102020479040035b00102358701022d358502022f3583020234ab0102018934a90180030101b633cf067a040101e3319702b00a020339070233b2010632ab010631cf01f80d1b040332a601fd0c031920060232822901f80a1c02021e40090134a60a031817090c3408012d34ba0203018934af09400402319902b0180707042d31080130f701f80f0b0c4121070134a30e1a0f12070721080234ff0d124107030e10080134ff0d12291807050d0f780a00018001010206027704000180010134fe10304c04012f358306750805010402060301040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135d9010135ad010134ff010134d6010101e301025b01022d34d4020133fc0101018001012e35a2670301349e01032f33f10261040103dd2ed803914604010801010401010273020001e134d50201358d01022d358b018003012f3583018006720500,431) else (if page<60 then (0x1f008060141050101c0300807040201c038060121050103821502013f05050710010613080101c0201807040201c0201e030301c038020401e018060111050102e8191003031c110803052d34da120707090f070201e9070907080b060102f9080703020c08070202df100e0109060a070101c020100f040201c0201e0109050131be010203a7010203a30102039f0102039b010203970102039304020101c020100f040201c02018030301c030020401e010080703050101880201b40307380721080202d81a0f110807090f090201860b00018001012d35ab066d0a0181060030810180020131d302040539040e2808012d34a6211b2808100180080001807f020035ad01022d35ab01807e040001800101181b02ff4d040201ff413b027d050035af01022d35ad0180030133af01fc0d2611050233af028306260c0540070133af01fc0d024431060133af01fc0d1244210601338f029c0d262d07030e0c090135d8010435ab027e03025b31cf01f807110e02203a027c0b000384010202ec010202cf0102020202022d35ab02010180050135aa060218660501024040030101cb04021f0c03033e110901018119d60205018319d504027c0406017c01030202027b040001fc020121607a0600,463) else (0x5001a807210f1206045001af110709170a0e08030106120f280504319601e7040d040401910e0121160a06040f01a0073a04052d32fb020732a101c03003050199072120040531c401c02e020807060301f10703042105020804030d090204251c09020a3505050707090117090202c9010702bd01071001b010210e050402d92107071005035b32af019f1f3a050402ac0718023805042f8501b301c01721050401cf0108019f1802201805045b32af01b707231706041001c0020701a618022804063e010701d80a02070607070907050301c0380205121709060106060301d70a1a0404030703021a040803020c0e021e1a070502d7021e0218050211080207070a100f121e070420010707050b060401e11707050c05022d2f2d31ff01d709100f3809032eea1b516a018f1030111f090301af121f03052f8501bb019f2404062f8501bb01c0031d0505018d0401cb040d100f070302ca4603071001030b0803308d02d70a20040633ca020c090e0a160a1009050a01b60a20030d060502ca0a160a0709050a080302d1121e3004042817030707100708080301a71a0906330504029f380705041808050909020f05050f08071b08080806080c0212200601060b060302b61e122104045602eb0e010910080608027901c02e0208071f0703018d0401bc04120a04100b07020101870d0033e6010133b801012eef02f055030101d719020401e0100807040201e0100e014101860600,536))))) else (if page<67 then (if page<64 then (if page<62 then (0x319601f008071805030e0208030101bd031d0a18050301c0200717011106020b029d07050c140e0a04060c02080e0e0201af1819100f0503200b050703050307080101c020020501af18191004041e120e01090606041c140c0309040f07030289083007080505070104010133c8060a090e02030503040f0a260d0233d817020305070f11080331e801e1020831a00c2d4801a80f21160805319c102d04281c01a80c0310090309040e020f1103030b0109070c0503130a0a0401cf0107019f291108071f060202c9100f110807100f08020117020f0f0920070307090f1907090f07080222070818090f030403090102b30806015e05023e0102221ab60203221ab50203202002021e010201c0201e01160502300103101002020e01022d1ac602042f1ac5040c0402380103180103080802020602020101a004030a100f060301b4030a1004052f01b1040c010e060301b7010801a70a040c040b06030401dc040c010608070331de0198110e0a05042d2f2d31ff01e010060531a701e0020702be0a0e030601c1030b02080504328101e010030507060301e010080106050331a701e0100803050401e0100206328101e702050209020441090231a701e0100b04033e07025f010a019907070a100f1130080231f3018801b61a0807110704018801b60a1f020f0f07037501af020f31050401c0032e0e210101870700,511) else (if page<63 then (0x32c503020c1005042d01e332be071f022f070331c401b60a081720060332a101c0271804032fd81b4f01fd020903090c20130b0301b709310e040301c0013707040301f10a0418040202ac03300f09050301b7093f0315050201f0080703021306025538019e0119050602bc010838019f09100f050501c10602052f8501bb01c303063801a81003073801ab0d0b04190604018d0401c308040d1007030f05230305190f20030410090619040504060707090f060201c31a020501bd0a160a18050301af1120070a0e0602028809100f19130603019f1034100403141104080703090703019f241d0305043401ac0c04040719100904018d01d603070907030c08022d02e303180404038907030e0a030b07020c0804030c0a1507030a01b60d040f0a1007040e01090e0a161109050a0a02510291100f30050301af121f030431d02817030707170703328801cf11071921060402d908200305018d0401cb040d10060402e120070305308a01c0200804030907080302ca3f0703071106070301d70a1a04040302ca460307110505019401c0042c01030307031a1f05010805021001d010080a0706032e090301875a30a402cb030c1605060403190711070f0230e31b2e2101fc030c161212210b03038902030517030403050a0a0138010201c03806010523060220200202180102300103101002020801023e010301c03f05042505031e020801870400,524) else (0x1e01a2013707050402b00106071a1a060117090301b0071831040401cf010701b70107019801a618022f050402c9010602bd310205110709170a0e060402c93802051001b030030601e92008030502fa010602ee010602e5010601ff030e0b2a0506300107100f1203063801073f0307070709060301b718240507050212061a10040301b7182903040609060b1e050401c2272001170106070201cf080a1a04030a0707050704060202b81f020f08071f0212090130010220200202100102380103180802023e01031e010306021003014201b607120f1a0721080201b718260a04040711010f1a07060401b718290601051c0702029d08080a0b1202090201030109180e0201b001c33c03044902b7022d0e050301c03806010509130702029e41070e040f060201c0200f0f0109060218070804110504050304030e1f06030804240804030f07010185019f07183a0504019f2237030407111335040407052b030501b201bf1029040401c02018030401e10e0907040333d81007021e110e0205090202a937040c0c0703020d090102be0117020f050301e010090604030401ec0405030338070201e019060533050202aa0e3a080403029e18290e011e0a01870800,452))) else (if page<65 then (0x338701d0020501c31c02050a0e0208071108070331c401b60a1f120504070402a507073a01070709022601ca0f071008071b0509022d32f901b7390b0422070120010201e0100f051d050230100202380103080802023e01030e0103060220030102ba0503071e2306022d32f901df030501af300205061b0f030502ab1802080a0e0208071907031f090101c0300807051d060131f202b10e013003150919090102ba1509011127060202a022201c04020c12200a18050201c0350a050c07060201ac01be020f2f050301c0031d031b050301c00f110717011807010c10030503042c16080133c9030408160b160a080401875a32ef030c160b070f0208070e140e0101c020020501d7091e010513060102a71806010e050331a701e00e020807060301e0070909040402a7150a08060503110c07080430060201ff0a0e0a07052b0702019f180c142805022d32fb01c038040432a101df19030401cd01db02060e10019f3b070505073011010707060301f107030410050201c0380601050c0d070201c807180139050301c901076001980711103806030185019f071804360603019f2435030302b4190f052405030a0e020807082107036001980711102006040a0e0208071106041c0c110c180503019f30020501b718020501cf1811030501c00f0205100801061217071201870900,498) else (if page<66 then (0x801d80808080a050336080a01019f2808210404019f1031030501c00106020b01091820060501c31d10030401e308050f040301c1022d030501c30429030c050304019b04081c191407040401ab0202082910070404019f3d10040502d40420030602ec0107029101070401dc040c040b060301d6070d130a150a070302f40403090403080306090101c020100f04031907100502050305080201c0201f030401c030020501e0100f03042c0b05030c05040c141c0309030302040901210612060e050201c0300f03035b59338d071129070806030a0101a7013711031c0602318e0d1a0a0e0a0e070201880a00018419d40201018419d302015a31a701c80106081705080431a402a501061110030507420a0110100202180103080802021e01030e010306024003015a33951102023e06015501d60110090f060301e0100807053d060133c90721030503041131090102a40b071e12050202aa110601210f30070101cf10190601052b0701105901d403091003050708050406012a0f010f0c0d0b041929070102b6010702af050901211728070101b70a040c040b20070201f709190f0818060232ae01c3080704040804030d0b04110f080201b728080a040302b1070831040402b8081021090e060232a101a804030a02051c1c090302bd100206110e0208071906032001c018070514060331a402a50106050c3007042d32fb01df1108072201870800,525) else (0x1b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e300701061b0f030401b71a0807031d060231f002d6020807110f070202a50711102805033a4e01aa07050a122608030291010f0807190603019d30a901c02905020807032d32f901c00305018801b60a31040401c50106019f2912070721060101a71a0807031f1f070101b7280818040301c0010507060b380404060b10030503110d280404040309040b031607031e0a0101c030080705050201c0300f030401f0080703021c060102ac3f0a07010609070202b13f030e04050830030204080703060902182703020c07050418090101d9080106050913070101ff0a0e0a07032d07025001af120620110710080201e3028d432ec70830025e019f300a041b02d112070302132908032f850107028f432eac01b301c00505432eac23019001a61a200704432eac1b08019001a6290705019801a60a0e020807111809031001b01028070907110801321404030a041007011801a83f050507070504090f0b01050304030e1f060302c910200f040501a201b20e310e030d070301c03802041807080429050434a307070a1021170704029c3f030e100706031f1a0303091504070302e9600301030e0601380707070310010d080101c020180705050201c0201f030401e0180703020c060101d70910030501e007090f040401b1040c040b0335070233c90718181907180702019101ac142803050f070231d527074d40018f21090f0702130c0a0e030283111e0f0109050901880900,580)))) else (if page<70 then (if page<68 then (0x1cf2e02080205031c080102b82b0c091b050102b811380304150318090c0807051a09011a02b1182711070916080102bc1d020401e107111038050301e1030c1504030d28080302d90f1217040330d60a0e021e0a070907090202d9010601e9201803040f060101ab110722040502d9010601e9010601c52018030402fa0e0907050a060102c03709200402080403210309060401e130be02e80f020f180702029107090f19100f070202d908180810070807080102ca0711101a011d010909032d02df041a0103060804018a0a0010100202080840030108023e03011001030804020202023c030120200202380820030108021e03010804020202021c03011030020220100202380810030140020e03014004020202020c030108380202202002022001030818020230010310100202300103100808030102b30806011f2018070233ac28020301c02010080705014001032004020202020403010197101020260201890700328101d10f100305070702328101e0100801020441080102b201060401d10b100f050301cf14100c04030198071a030501e0100807040301e010090204033e01880800,426) else (if page<69 then (0x19d32c6020132b0010101fc0201700401400101010207150605030105041802011d330801300101240101220101019f1e2a030301bd0327180402019f1e3012040202140201019f1c25030301bb05201f0402019f340205061d1e01021206011001010105041b2418060301be40020401dd0a020501e0071701060e060102bc23081601070d070101e01e01090b050101c0201f09090501019f10410303019f1031030401c020020401c7010501af1819100f050234c12a0711020c06021808020201cf0828080706060104010102018b020031a502a50e02023330070102bb30070927050101a90e01090714060413029d0e01091806052d01f00f0901170313080313029d0e0124040f0a2609012101fd02090315200e24090102e002080b040202f7010402f2010402ef010402ea010402e7010402e30c0222040103090318090309070301e130f602b00807020f070202bb37020402e3070908040202be1e0204028910080719050302891807051405034801a8070809011703130a0a03328801cb0806012f060401e130be02e8030501cf29110304080403210c08071f080102e30e03021d050107062a030502c91f1907031c018a0700,442) else (0x141d0b05030c03018e0800101002021b02d1092004031c01030c0440030120023e03012001031001030408020202063803014001021001020420020101c00b10081c050108180201201002023c0410030101c020100f040101bb0c2406040240010320010302b13c060510050304020e0301400802020206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101c01b21030201c0201c030201c030020301e010020301e7090c030401400103200103100202018d04007e01e704060e03013d08017e01e0110b0309060201e0100c030306380701030c090c0c200321080102c5010602c0010602bd010602b8010602b5010602b0300c030918060101c007191c03050201ae0201e01505020111080101c0201c03030e060101c01b2103040d0601019f1c25030501c020020501c11f1c0309050201c0201f030401e01c03030608060101c020010f010e05070101c020100f040301cf18020601e0070907080302018c0800,378))) else (if page<71 then (0x1e0100f0306050201e0100f05040301e01f020501f00f03020438060101c0300f03021c060101c0300f09040201c03f020501f00f03020418060102ea32f91b3711050101c0201f03020c060101c0201f09040201c03f020501e01f0302040806011c0407110303010306090102e80b11030502e0100c03030604019008001e0240030120010310010302043c030120083803014001021001020220020101c01f110f051d060108180201212010030101fe0105041b050240010320010302040c030120080202040408030120200202201e020230010310100202300103100e02030101c020100e01018f060001e015020701053c070101b001e01e030501b001f0020601e0100e01050438070102b20e33030502c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060101c007370105010b070130cf02c60e200310060201c02002050183019f0d1e161e0604019f1e2a17010906022d02bf043a04051902f3041a010306070201c0201f030401c03e020501e01e01050408060101920401a811071c041a0502030107018e0e00,420) else (if page<72 then (0x206020204043803010504072003020427080132cd40020220200202018731fa020301f72eac038a03033010020233ab0104019d3290020431fa070920040101f0030c091b050301f30c0907141d1f070140010310021e030101f00f03060734060201f0030c091f0503030903090c131c070240010310041c0301400103019d31f62a0303100103019d32970908040207110106181907070202060202040418030131ef0103433196400302103002022f85038a020320200202200103101010030131d802cb0711071819100f090140010320020e030102c0300c0309070602400103200402021c03080429030c0701030c090d121c12070201b90720030401c019071906050201e007110f0a10050a080101c00f300302041f0702329001041018020201fb04030d040232af01034001032008020202060202040103019f302d03040301ae0201db120f0104070202ed060a0303050201c02019060208060104872f8603a909070501328302ec12020705060101bb14111c0309060201b7181118070503019108003698010101e0100f03023c01900700,408) else (0x8010204400201103002012801012401011e01011001013801023c0408030140010304020603013c0102380802020404020102c841020302dd010402d9010402d4010402d1010402cd010402c838040304014001030802020301524201bd030e3111100101950a0002ad0f0409030839070102b025020502ad13090308043507010302bb0c0a02020212080202bc010602b9010602b4010602b1010602ad010602a81804031130060102a10303152905040402c70904031904061e090102b937040c040301ed1804031904060604140a0102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e10060101bb14200d0309060101c020020501cf111c030306060101c02018070302019407001b02cc020c04031b02d1092004021b02d119030310010301f00f03020310060202b8050a100840060120010310023e03012001031004020202023c030102ee050a1008053b07011b02d129030320010310083801910400,366)))))) else (if page<85 then (if page<79 then (if page<76 then (if page<74 then (0x1bb061f1f03010199070001e0180703023c060101e01807030301e01d0211040201e01f020501f80703020c30060101d71018110729060102b93807030e10060102ae37041404030402a4021e1d0401050e080a0201c0201f030204019807002001020801020240020110300201380820030140010308041c030103c0010240010308100202040c1003012020020233b501032001030818080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806010197060002ba010602b7010602b2010602af010602aa010602a718020507030e0a06011107020703040a0a05060b02a60417060402040e300a0106110a060111052b0801010504180601110828090105090106090108092009024201b607031e1a07070302aa191c030502c3040216060111070201c0380601050c10070102ca0106051c01110a04060c060a0d01071101060a380602241d0201091201090801029f0816060201090828090202a7050901070801112008080b0101c0201e010504060102b70318071105030f02ab041404060b032d090207111335040301b70c1d1807050202cb281703210403019608006001950200,443) else (if page<75 then (0x221d030608110203019a090001f807030213050202b70304011048060131d101f807050c0e4107011808020233d001045b33ce1f030302b70718030333ce0916030334bf010433e801045b33e6020402a616020402ab11070140050120010308023e030120010308043c030101f807030528050220010308010334c6010433ef010401b53393020402be010502af1801100402020e020204010302bc0f0904030c060202af010602a81d07030402ab2503080430060101fb04031520050201ff0305280828060130fe02cb0304110c212208014001020820020101a907070a0e221f070102b007070a0e23060201f807051d200502021e02010201f80104180b150b1d090110010232812001c0071107190710090101c01f1907030d060102af28020602c4081904060e0b070131ef400202083802022f85038a0203202002022018020233ab1010030202a8021e1d04060e03080901400103200206030131d902cd041844050201bb061f011e0502018b0201c03d0502040602110a02400103200404030133d0081007020216180d090201b90720030401c0190719060201990700,418) else (0x1e01c03030e050201e01c0309040301e01f020501fc0303060830060102a83c03030915060102a8010602a53c03030e1006012eae0103432eac03ad02019c05006d01fe0160040120010201fc031111040201fc030c0c0a05020401020240020131e801e103041e033d070133ec04033b040110010202af1c020930050101e01e01050417060201e01e01050c0f24070101fe01091b040301fe01180c1d23060101b001c0190422050101fc03041e1f21060140010201fc030918210502040102022002010818020102de0e0511040132a001a9030408160b20070e0a0101b90719071906060120200202201c02023e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a5204033c01031c0402023c01031c0202030101b001c0201e040201b001e0020401c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c02011130060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d02010918019a0800,400))) else (if page<77 then (0x200103020838030102a20d130b35050120010302100202040c0202080830030101e00502170128060101ff0504152022060102ea2102023e0220030102041c03014001030208180301018b01c03f05040811070140010302100202080810030120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe01050408300601232001de01051a06040216200b0101e50218050c1719070101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440030101fc030c0c093f060102f0010220010304023e030133e8040739040101fc0303250402200103040838030120010304100202020e0202080830030102b11c0308042c060103031e040311060202b41c0308092706014001020420020103901e020101f90309020c0c0429080201fc0318102805021010020102c3101904060e060202a4111f1d0309070701202004030101e01f030609022d070260019c03091f280d070201bb06200304018101c11d03160503070103ac01022001030202019d030001e01c03030638019c0700,412) else (if page<78 then (0x2bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c1808011302a4020308040e1112130a0102cc010602bc0c041904060e070102b00c0305070c10190c090101a903090c031028090801010e09181908060301c03107010605060101b7092718040301c0300807030201a4070035b75202011c02eb020220023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c020208083003012f850104432eac02ea0303202020030140021e03014004020202021c030140100202020e0202040c020208081001a1040001e01f0302040830070102d2050201090707020215210b010309080b03060b040d1c0a01018b01c31c2003060602018b01c03f06031806014f3c01c0030319051b08036a01e41c0903110311080204111017030e06020703021c1703020c080202cb07070a07071905020a0a02018b01c1023c0404018b01c31c20090503018b01c33c03060503018b01c03f030501c0011f1f05050401c03f020603060718080302040803018b01ff060308050201c11e20050507100701018b01c31c201105030407092804052d34a6042117030e070901a00a001e0240030102f0010220010302043c019f0400,461) else (0x240020120200201380810030140010308040c03014001021001023008020202080201300e020238010308080202380103080602030101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a7040406041e06020a05050401180207080202a609050a1e0320070102ba0e0118061a09070102a3030e102805030711101b0d05030b02ac070c040531a402b807030502b30a022e0807060201b70930030401b70a2f0b040301a6070034fb01015001010801020440020120010201f00c020301f8040320040101ff110709171c060118010114010101f8010611311206010e010102b00d23100c0501400102380102040802010c1ad802020c1ad702023c0102380802020404020102b445020202bf41020302cd010402c8010402c5010402c1010402bd010402b8380403040140010308020201a50400029f0c0903100c2501a40800,340)))) else (if page<82 then (if page<80 then (0x8043c030101e5020809073006012d32ab01f8010605032d32ab01f8030421060201ff03020c040301ff060b10040201f807140d040231f302b007070a0e022f080131d101f80721012e060134e3010333e0010310010302ba010402ab09020308200202021e0202041c020201f8070315040301ff030213182006010c030507150c0318080102d90110180803021308012e30c1028a02280f11070133b30102400102081002010191071011040301fd07130e040331d101f807110e0220070201ff060230090f060102b0010632ab01f807071a21060201ff050c100120060202b106050231050302b70819170a05020201020199072120010e0601291001ec030d170409100406090c0132cd01036f31e04003020838020230100202019d31e0020402ac370203019d329007030302e30205090805015001a8070a07013707022e308d02c91f04030f0c180419050201f811010609171107080101f00f03020736060240010310020603014001031004020201c0013007030401a9070001f0080703023c060101f0080721040201f00807031e050201f00f020501f80703021c200601019907091604020c1010090101c0300f03020401a80700100102084001a70300,452) else (if page<81 then (0x3e0102301002020e0201af030001f00e010938050101f00e0121040201f00f020401fe01091820050133ab040f03016f32c30c030101c03e0105040801ae07006f32d202010c0440030101fc03031504024e0201fc0104140602100103040838030101fc030903152f060101f00f030618230601100103042002020818200301400102300102041002010e01013c01023719920205391991020836050201ff0418052b0502301002020c04020132b301f0010d010918070401f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101f00c020401f9030321040201f00f020401fc03091820050102a40a030f2015060102a1030a033405021001ec03030109072d080202b30a171010100601339001026f32a3020201f72eac039d03022f851a0383030202d90c020e0226060233b20103019d32970c0201ac050002b0070302024906015b34aa10030234aa010402b7010402a40709030208010334b10104018901b532fa030402be010840040110010308023e030110043c01a90400,399) else (0xa010140080201380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002be041d02010901b2070002c950020110023e03011004020202023c03011008020202060202040438030110200202021e0202041c02020818200301018731ca0203103010030140020e03014004020202020c0301019d31e0300709050102060801b1040001f00f03020438060101f10608050537060101f00f03021c05025b32b301f1020c050402aa010732b301f001020b0109070301f00f0306040301f00f020501f10e05030401ff03020418050201f00f050517050201f00f0309150502060809010f080602328001c9020508090e020206200b0101ff05040118050301f00f090316021d07017601f0060903061f070201f00f0302071c060201f00f0a1806050201f00f0c18041906010503050410080f1101b009000e0240030110010302083803011001030220020208182003013001023e021003010c0101010501050c01092609090101ff050108040301fe010504053a060240010302080801af0400,398))) else (if page<83 then (0x31d101072501f8010611050301f80705030401ff03020c040301e10106070a10060201f80711030d0502042501f80704055b31cf01f801061106042d32fa01a907070a0e0703019907070a07070220080102b007070a0707041e080101f807031e031d060101f80703022b050202b007030411050301f107070c05050301f80714041805020b02a507030418060302b70302020a0e111101b80900060240030101f80304030e310601080103021030030102a4021303022501f8030411042d07012d32ab01f80711050332ab01f807070a10060201f906051309050231d101f80711040402b007070a0e050302b007070a070702210801080103022002021010020201f80705130a20060102130a061d050101ff140e0e12050101ff05011b1d050202b7070a070702170a0801083802023e0208030101fe0105011b20060201fe01061c021d060202040b10061a060201fe01051c0719060201fe0105012a11070701210401fb041805041705050a014001030204020232a701fc01020605013501040a014c0401fb030b0a2d030801400102080202010501050c070320060101b70a0003b1010101f503070e33050101f806011130050101f8060121040201f807020401fe011110040201ff0810092005010801f60105020a080d1b0801b60b004201014001012501f8070315072701b30800,500) else (if page<84 then (0x2200202041c0202081802021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a01be090004023e0301380101020e300301021e2003013c04020140020201bd040001fc0303060830060101fc0303090c050201fc03030e0729060101fc0303011d050201fc03030618050201fc0309030401ff03060810050201fc030c0c09050201ff040d0b0520060101fc030319040301ff0301180c050201ff030e130419060102a1030b010b050b021809011401eb0a0a0d03110c080130bf02b102031306071c0201bc0a00338301012f850102432eac03900301020240030102f001020401030220020201fc03110b0620060102f520080e04013c01023e020403010402020101fc03040d111f0101bb08004e0201fc01040d3207016d01fc03030301fc020121040201f903031e0320060101ce02110e02170701ba08003c0101020e300301021e0202101020030103030903020418170801380802010401b902002501f8070302020139080101f80703020c30060101f107050c040401a907070a070722070101f80703021c050201f807061b04022d2f2d31cf01f80711102001b80a00,457) else (0x1b001e0100e01050401c608001001020801020420020120010208010204100201181b02d129040201d31008080c050110100202100802021c01030c0408030101e00711030201e01008070401200103100206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c5040001c80403091903080908017e01e0100c030306070101e0010f01070705070101e0100807030201c4070002023c0301020602020404380301020e0202040c02020808300301021e0202041c020208180202101020030101ff03011d040201fc03090810050201fc030315091b060101fb04031e040201fb04111004025b31cf01f906110504042501ff08090e0217080101ff0819030c0801c10700038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c020208083001bf0400,371))))) else (if page<91 then (if page<88 then (if page<86 then (0x2d34a8020301e333ce10030234aa010402b7070903022d34b202032d34b0020332fe010308010302be010402ab010820040110010308021e030110010308041c030101ff0305101805012d33ce200302101002021808020233d01f020302b70718030333e8010402af010502ab11070110050120010308020e030120010308040c030102ec09200302081802021b02d119030310100202100103080808030120010310020603012001031004020202020401c9040001f0080703021c060101e018050211050101e0180703020c060101e0100f03020401c8070001f80601300401100102080102022002012001020801020210020110100202100802021e01030e02080301200103100404030110100202100e020218010308080202180103080103020602030101e01002043201c607210208060101c70900,313) else (if page<87 then (0x1004020202021c0301100802020206020204041803011001031b02d1091010050103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f0302041801d007000e0220030110010302081803011e0210030120010302040c03012001030208080301021e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c042003011001030408180301101002021c0410030101fc030309150f060120010304020e03012001030408080301041c020210100202100103040c04030101f00f05040118060220010310020201cd0400181b02cc02310501181b02d12e040101f00c03041d050101f00c030918050101e01c0303060801cc070020010204010202100201101004030101f00c030301101002020c0103020202030101f00e020201fc020101cb040034d301032d34aa102001c90500,335) else (0x1c01021e020403011e01021c040202020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c1003010818080301200206030120040202020204030133d018020302a40711070101d9060001f807030e1005015201ff050c010f060101e1030301110c0401d8080006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d7030001f8060111100501040f0c0401d60500080102042002011e0101101002011801021c040803010601011c010218080202040402010201d5020002b0010502a504031110050102a20d11020b050102b11805060401349c01022d33f302022d33f1020234c6010333ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e01d10400,332))) else (if page<89 then (0x6021003010c01010801020e020803010e010208080202060201e703005b34b6040301e60500080102041002010e01010801020c040803010c010208080202040402010201e5020034a40d01020b050134e601025b01032d34bd02025b01032d34bb02023389010234b101032d029132fa030302be010302ba010302b7010302b3010302af010302ab0c0201e4040002021c0301020602020404180301020e0202040c020208081001e104001c02ea020101ff030204081001e0070002041c030102080202040418030102100202040c0202080810030101f8060111070501021e0201df040001fe010504081001de070004021e0301020618030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090001e133ec020131a901022f85010201892eef0202432eac02f0030102022003011801db0200,329) else (if page<90 then (0x2880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d0200029001010288010102840289020002020201fb040002020401f90400020404030102060201f7040004020603010404020108020201f5040035b501013589010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f302002d01b633d501f2040002020c03010206020204040801f1040002040c0301020802020404080301121ac60203121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed040008020e03010804020202020c03015b34aa02030808020202b7010402a4070108040110020603011004020202020401e90400,311) else (0x1dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101f1010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c602910200,278)))) else (if page<94 then (if page<92 then (0x1a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b9010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d0010101cc010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001da010101d5010101d1010101cd010101c9010101c602bf020035a0010101e202b70200,280) else (if page<93 then (0x1930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a9010101a5010101a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac02dd0200,278) else (0x18101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a010101910101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c01010197010101940101018f038d020001a8010101a4010101a00101019c0101019701010193038902000197010101930101018f0101018b010101870381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b0101019702fd0200,278))) else (if page<96 then (if page<95 then (0x5601015203cb02006701016401016001015c01015701015303c902006901016201015e01015901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e0101018901010185039f0200,231) else (0x3801013301012f01012b03f102004101013d01013a01013501013101012e03ef02004301013f01013c01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005101014901014501014101013e03df02005301015001014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015303d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015903cb0200,216)) else (if page<97 then (0x2b35c702002b359d02002b359b0200029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f902002b32f702002d32c902002b2ff10200152df702001804e702002d2ff404cb03003504ca02002f01012701012301011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b03f10200,256) else (0x2b37ab02002b36ff02002b36fd02002d36fb02002b36d102002b36cf02005b36cd0200018701015901012b36a30200018701012b36a102002b35f702002b35f50200018d35f202005901012b35c902002d01b602015935c70200,90)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855).symm
def seedValue (i : Nat) : Nat := bankIn (if i<6227 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<6227, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨2893,0x3593a6f12583f41b40c906002a0130057,31,0x1c6c178058b0a7a60b43ce0b11169a60b0c1518291ddc3bf06878d0e2d1a6148c258cfe063016d089712cd1a043440abc8e6f1a12610cae48d11⟩,
⟨3342,0x6b274de24b07f03f41b40d006482a013008704001e40ae020,47,0x4c380a3115b22e63f08a2d8c2c18765ffcbe317ba2eb4605cc0b181929d25684a948c3d1abe1abc3600d0010183b6cb879852309660ecc1e983a1bba3440abc8e6f1a12610caee15c91a2253c05a680171d6e34706810cfe⟩,
⟨3343,0xdebea7449610007f83f41e20e806a83401920bc04382000f206102c015c040019,28,0x2f7442f0c0b105829d25690ad09529188030f46af86af0d8014041728477130c088c06d80fc0ae05a34b8783180b683774aee0017⟩,
⟨6227,0x6b2737424b07f83f41e20e806d03401920c104c024410e018,6,0x789053723f03d68966853b⟩,
⟨6228,0x36a1ac911288743f81c008003fc1fa0f407883a01b80c906082c011408704001e40b0040,20,0x14783a7c52a0e06275a40d482d0b0b1bf2589ca23144d29ce4458b2f173530a4612cc2194f0⟩,
⟨6228,0x3593ac7ce8892c2000ff07e83c41d00d606a83401920c105d02a013008704001e40b0028,24,0x20aa54e897798542f745ea8c0b97fe2ff83928a2f145f0f520518c218e821d20597889712cd2bb82dc400b8eb7⟩,
⟨6229,0x6b242000ff07e83c41d00d906b03541a00c906082c0136087,26,0x7ab9192217840d482d1627288c5134a7391162a724bbc89715dc29e06004bfe181728bc5ee8bff145f1d043a40b2f1843⟩,
⟨3342,0x3593a6f12583f41b40d006482a013008704001e40ae020,54,0x2348c3d06c454a45ca007b20aa6154bdd18002ffc517c41f888910c420344079854080c614c531982c0a7a14ec285053f1a1e3438c168d361a383a08748165e2e6a6148c258cfe0b684b34c1d983d3074340868815791cde3424c2195c91a2253c05a68017⟩,
⟨3342,0x1ac9d37892c1fa0da068032415009804382000ae020,32,0x28b8512ca1f11142c4e4b94a17952d2a744154bff97bb30166034754950f299055b47580d0e2cbc44b89668d102af239bc68498432bb857246888b4d⟩,
⟨3342,0xd64e9bc4960fd06d032415009804382000ae020,52,0x243048e0a3d92ce20a64cc4adf146b2710589cbd6177725ca50bca890c5030106034754950f29903ac067e0d330d6e322c6af8c82187a1accaaf155c197a3438b2f170f30a4612c966983b1bba340868815791cde3424c2195dc2b923444a780b4d⟩,
⟨3343,0x1ac9d63892c1f00f106082c415009802c00e0050005,8,0x2fe05188fc168d30a4612cc2187c9⟩,
⟨3343,0x3593a6f12583f41b40d006482a013008703c815c040019,38,0xbdd0f4e2ffc6154a2f8d0f05ca088c2b800f61d043a40b2f168d30a40c602da112e259a60f4c1d0d102af239bc68495c91a222d3400b8eb71a3833f876d8dcb1a043438c259843⟩,
⟨6227,0xd64e9bf37424b07883041620a804c01e4030005,24,0x1723954203014614c614f429d850a305a5ad0c29184b308616d0966983d30743adcc16053f124650888fc143e⟩,
⟨6228,0xcdd82b815803b,4,0x10e8213043f8857⟩,
⟨6227,0x6b274de24b07883041620a804c01e4030005,19,0x5482f9130e14c66150a3487c91cb2614ca1f11f82844248cb5a18523096610c2da12cd⟩,
⟨3343,0x1ac9d37892c1fa0da068032415009804381e40ae020,39,0x51188c991162a743d5c7b090551e9c5ee8c0b97fe2ff86004c2a945e28be614c6878edb1b96612c7410e902cbc44b89668d021a2055e47378d0930865770ae48d1129e02d3400b8d0e⟩,
⟨3343,0xd64e9bc4960fd06d03401920a804c021c0ae020,32,0x28b8512ca1f11142c4e4b94a17952d2a744154bff97bb30166034754950f299055b47580d0f2cbc44b89668d102af239bc68498432bb857246888b4d⟩,
⟨6230,0x1ac9d3789f84960fd06603241820a804c021c10207902f015c0a0020,38,0x829105a2c5c589c62818152f545ea058598532930523007e148a130c564076d86b51b963470b2f168d2e1e6148c258cfe1bba340868815791cde3424c218b7129e0005c61e983b⟩,
⟨6231,0x24b0fe04001fa0f907883a01b40d806a83041600a8,24,0x28f6485088a9388285e4c7c96a1238259c2bfc9988af6161c44b896695dc16e253c0a6418092eee5eb0c06950f⟩,
⟨3342,0x6b274de24b07e83681920a804c021c0ae020,36,0x25cc53b888a146b287c5088c2b980d1d52543ca64156d1d6061586458c822b485578aae0cbd1a1e343889712cd3076340868815791cde3424c2195dc2b923444a780b4d⟩,
⟨3343,0xd64e7442000fd07883a01b20d606a83401920c105d02a014009b048822010e028,18,0x82d16272178539cbdd18152ec65d8883f0f800f8847b8a9c92ef30865978aee14f0⟩,
⟨3343,0x1ac9d37892c1fa0da068032415009804382000f2057,39,0x3e0483e0b0215f65ddcbb317ab2f4a3f147d98d0f10183c488fc04030e2c1c68218071b1a6c597889712cd1a2055e47378d09308657246888b71169a1ca838e0d0e1d6e34706810cfe⟩,
⟨4590,0xd6484001fe0fd07883a01ac0d506803241820b0050026c10e040,20,0x222c54e8a23105516045ee8bd518172ffc5ff0c2a945e28be610c7410e902cbc44b8aee14f0⟩,
⟨6229,0xd64e9bc4960f106082c415009803c8184042005,14,0x3408230f92396438b185323f0248cb5a18523096610c18c05b4⟩,
⟨3343,0xd64e9bc4960fd06d03401920a804c021c0f2057,20,0x1db6372c8f70d0f30964b3468815792b9234445b8872a30aa343800b8b4d1a0439bc6849843⟩,
⟨3343,0x6b274de24b07e83681920a804c021c0f2057,51,0x39a4a28875f2ffe58cc3b40ba12f5437e4705134b145a28d8a4609d529142618ac80edb1b96208c3fc8d360f9260c472c8c822b481c58aaf155c2402343cc2a8d1c2e6a6148c258cfe1cde3424c21983b1bba340868814f0169a005c3950d0e⟩,
⟨3342,0x3593a6f12583f41b40c9054026010e057,27,0x4b8458294222f58615cc04180d1d52543ca64156d1d60343c3950d0e259a3440abc8e6f1a12610caee15c91a222dc4a780b4d⟩,
⟨3343,0x3593a9d0f804001fa0f107403801a00b003c81840ae020,17,0x6af187a372c68015a11db6516ca2f8e821d205978b8798523096610c68e0cfe⟩,
⟨6232,0x197712584601760a804c01600ae020,9,0x2f00f9214e4a6e85f2261c4b3418c05b4⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨6233,0x6b274de24b07e83681920a804c01e40ae020,52,0x16165230a23148a22225640a178edb1abe372c35a86b719163208ad2155e2ab832f4687911b30b05a34b879852309660ec6ee8d102af239bc68498432bb857246888b7129e02d347750eec2f4e5ff0c0a0efc30523bb8687112e259a34706810cfe⟩,
⟨6234,0x69bf2ee24b11603c41820b104c01a80d0029,10,0x29c85f2261c0bcc88d8923063016d089712cd⟩,
⟨3336,0x3593a6f12583f41b40c905402600f2057,44,0x2b205690a45155e2ab85230a2f934b30b43b6c6e588231a6c1f24684071b0e54616475b984b1d043a40b2f0cfe307a60e86ee8d021a2055e47378d09308653c05a68eec2f4e5ff077e18291ddc343889712cd⟩,
⟨2893,0x1ac9d37892c1fa0da06482a0130057,13,0x150f2ada3ac068418081df834385a692cd2af239bc6849843⟩,
⟨3336,0x6b274de24b07e832415009804381e40ae041,42,0x7c598150a0a5ff4bfe0982130c11dc68780fc01be1f2890089232c0614f0c168126026005a469b06dd16945a34c29184b3076377468815791cde3424c219342263c581000b8d1c1a0433f85290b4d⟩,
⟨3342,0x3e210007e83e01e20e8070036c1ac0d0064826c130087,14,0xa9890552b384bcc93f18152faa5ee8bd797fd2ffc575897a92f1⟩,
⟨326,0xd64e9bc4960f106d83041620a804c01e40d4005,14,0xa9014623f0248cb5a18523096610cc1e983a2684536c98f0eb7⟩,
⟨338,0x3593a6f12584001fa0db068032416009804381e40ae020,12,0x1a1e343868892cd3076377468115791cde3424c218eb7⟩,
⟨326,0x6b274de24b07e832415009804381e40ae020,30,0xc2b0c8b1a6c3208ad201302abc55709008cbd02a4051835f8cfe1cde3424c1d983d3074344075b81831a10005c5a68d022d1a6148c259843⟩,
⟨326,0x3593a6f12583f41920a804c021c0f2057,47,0x1f1ca25880c14c6589c6e585e22c663b6c0da145b28b8517c68711d62402615438a81460306342068e0eb71d043a40b2f168d30a4612c67f0d110b684b34c1d8ddd1a043440abc8e6f1a12610c9a114db263c58105a68017⟩,
⟨436,0x1ac9d4e87c02000fd07c83c41d00e006802e816008a04001840bc020,19,0x6020af6110f1a6658f4a2586af2c4e30f4a1a16332b42516ca2e165e2e1e6148c259843⟩,
⟨436,0x6b2753a10007e83e41e20e8070036c1a00c905d02c013608704001840bc020,21,0xd330d5e415461e95312b384bccc0a97ba2f5e5ff4bff01b42e1e6148c259843225c575897a92f1⟩,
⟨1727,0x3593a9d07e83c41d00de06803281920b004381840be057,15,0x5f24bfe0c802b604160a2f8c821db6322c680184b30863a08748165e⟩,
⟨3336,0x3593a6f12584001fa0f906d83401920b0043815c082020,26,0xb07963f2c5c589c979981d302e517876d8b4c03681afcb2f184b3076377468115791cde3424c2194db25ea4bc897712cd⟩,
⟨3342,0x668c13c07f02080fc07402c,4,0x106c19244400665⟩,
⟨3979,0xd64892c2000fd07c836c18009804001840ae04101c00c0040005,27,0x162c0b4853c108a525c76d8d0e303460509738858153e2b1834786880d2c33f89a112f525e44b342ea05b42d9c6148c259843⟩,
⟨6230,0x19ba12584601e20db05882a013005802b8104040005,11,0x10183df006602b6580829e03180b68536cb020a4b⟩,
⟨6233,0x37afa9dd0066ec3f810007e83e41e20db04d80c0048005,13,0x34d010c213061e8a9f1cc850bcace12e725e84bd49789666⟩,
⟨346,0x3647a9dd0066ec49610007f83f41f20f106d83241620a804c021c0ae041,27,0x4ea0b1f905a1c1e1e0414180b20596101887718163032616409b815a0f9260c4b4696b430a4612c89712cd29b6005c5258923⟩,
⟨346,0xd64e9bc4960fd06483001620a804c021c0ae020,30,0x2c598560a78056876d8b4c1f1660d853185d412465b3867f05b41cde3424c1d8d1029b63ac00a30a4b0306005c681168d30a4612cc218b4d⟩,
⟨346,0x6b274de24b07e83241800a804c021c0ae020,38,0x206865d09da101832505390a2403f008f8986190430f4ab2155e2ab84804684015a03065a34b4d16a130a4612c7378d09307634086881342263c4bd45a692cd002e3ac00a31843⟩,
⟨3979,0x12584001fa0f907883a01c00db0648304130087,26,0x78311f423ac48048fc0f5a23685ffcbc4975a2ecc2c10c0b981430325320a8994f016e244b89a114db263c4bd497892cd⟩,
⟨326,0x1ac9d37892c1fa0c9054026010e057,20,0xdba05680c18f8b1d60051800b968d30a4612c6ee8d021a2055e47378d0930864d0898f0b4d⟩,
⟨326,0xd64e9bc4960fd06482a0130057,23,0xbc02c585390e521f24c148f031ddc051898f1342169a5a34c29184b308633f818c05b4225c4b346ee8d02⟩,
⟨346,0x6b2753a0fc07003541920c503c81840ae020,26,0x5468a4718aa28f06f68d011a9a1abc6278e1d187a589ca94952d2cbc5c3cb9a974230a4347067f0e991b943b58c259843⟩,
⟨1726,0x6b274de24b07f03541a00c905d02c015009804381e40ae020,55,0x600088c17bc2f70415470786be1c941ea491c05d130581448283853f0ae030f43190a3c0d5e1b0067c0d0c1a00203076d8e821d205978b87973530a416d089712cd1a2055e47378d091d3260b469b0cfa02b43774c1d8eb71a3833f86e50d021dac0518c259843⟩,
⟨2893,0x35921f008003fc1e20e806803341920b0,5,0x162e289e5170c21965e⟩,
⟨3979,0x1bd704001e40e805802b8080032005,7,0x140823b8a3c01b615c0b469735⟩,
⟨6230,0x334823108e04001fe0da06082e816e0b004d82600fa0610200080030005,9,0xea261e47505858afb29305230bbb97ac⟩,
⟨6233,0x3593a42ce882d815008003c81d00b0036,11,0x20343e50a31129a26085298e902e6a6148c259843⟩,
⟨1726,0x1ac9d37892c1b40d006482c015009804381e40ae020,48,0x19161abc6410c3d2b602d34a2e180130ac1af8b4d170f1a2055e47378d09305a2dc467d015a2b9234446ee983b1d6e6164531850a0b684b3429d8d36305814fc7c5801713a45cd4c290dca1d323b580a3184b308634706810cfe⟩,
⟨1726,0xd64e9bc4960da068032415009804381e40ae020,23,0x614c35f0f8b19f405686e50e991a383adcc290cfe1cde3424c1d8ddd1a043b580a3184b308657246888017⟩,
⟨3322,0x6b2753a10007c83c41d00d806a83401920b004381840be057,10,0xa2e17fe2b6041786410edb19163400c259843⟩,
⟨1299,0x6f5f4df9ba12587201d00da06c03541a00c906002a01300870400184040018,11,0x19e43ce05132d0014282da12cd0a7a60b4c16053f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨1299,0x3593a6f12583681a00c906002c015009804382000ae020,33,0x111c28b65170c0014552f745ef0289853b0b161b082ec1852309633f82da112e259a37740a30cfa2ada3ac035f15c91a2255e46880d02307639bc6849843⟩,
⟨1299,0x1ac9d37892c1b40d006483001600a804c021c0ae020,28,0x2238516ca2e17fe20bc14ec76d8556162237345a58513225c4b346810d102af239bc6848ed6028c612cae48d112ada3ac035f1843⟩,
⟨1299,0xd64e9bc4960da06803241600a804c021c0ae020,38,0x6410c4128a01accb138dcd2a5a3b6c82a905f189e5ffcbdd8c3d30164150a8614c80a265978b879852307637746810d102af239bc6848ed6028c612cae48d112ada3ac035f1843⟩,
⟨370,0x1ac9d37892c1b40d0064830015009804382000ae020,35,0x62c2ab06490a0e4c0c31a81720cd63da467f88d10bb05978b46985219fc16d089712cd1cde34246810ed6028c612c00b95db2b923444ab68eb00d7c610c4918513⟩,
⟨344,0xd64e9bc4960da06803241800a804c021c0ae020,39,0x52e40ac180c0f385ef0bdc97b82f7a60b082f853d0a76142829f982d1db615585888dcd169605c82da12cd1a043440abc8e6f1a123b580a3184b2b92344400b956d1d601af8c218513⟩,
⟨344,0x6b274de24b06d03401920a804c021c0ae020,27,0x414097112e32f76443cc05980930106034a1f14222a1853200ac05132ada576c75806be225c4b34abc8e6f1a12610cae48d11⟩,
⟨370,0x24b11888843e010007f83f01e80f107403801b40d806a83301920c105d02e016009c,17,0x146228305134a969114243e50a091e1331259c4bfc89712cd2eee5eb0bed17f1⟩,
⟨370,0xd64892c2000ff07e03e41e20e807003681aa0cc0648304160040,32,0x27244850a30910f28f6589ca2314982a5a2c2c90f92d4261e48e00b90afd15ec610cb2f112e259a576ca64180830126028bd6180d2ffe602ca86156d⟩,
⟨233,0x3593a6f12583681920a804c021c0ae020,54,0x8da13550be44c38887943e284405c8bd6178930106034a8614c801d23b6c2c58dcd16961ad4359956d1916313c35d0c82187a5578aae1201197a0560b40170f30a416d089712cd307637746810d102af239bc6848ed6028c612cc2195c91a2234f067f0017⟩,
⟨344,0x6b274de24b07883681a00c906002a013008703e81840b4021,12,0xdc634d85648dca1a3839f8389965e1d206128c21871c⟩,
⟨370,0x1ac9d37892c1fc0f806d03401920b0054026010e057,55,0x416870790bc0bc854e4aea8f4e2f7414fc57e857014a8392851e07a91a18203076d8e822e6a61482da183b1a2055e4ae48d110e541c705b881581cde342468e0e990e341c582018430225c4b3438d8d361b943b580a3184b1cfc6128c21965e1d2033f80748d02⟩,
⟨395,0xd64e74449610007f83681920c105d02c01500a004382000f207402c015c06c019,33,0xafd2750523081b105a30b2383c5318e4a09041ea403082d4048c140874f8a311478036c2b80e821d205978b46973530a4612c2da0e6f1a12610c00b8b71⟩,
⟨370,0xd64e9bc4960f806d03401920b0054026010e057,48,0x221e3c447e097652ee45ea8bd597a716045260c2c8a630a14062c0b904030e2c1c68218071b13a434d86e50e991a3839f8b2f0e9030945cd4c2905b4225c4b34688072a0e382dc40ac00e91dac0518c258d021cde3424c218cfe⟩,
⟨370,0x6b274de24b06d03401920b0054026010e057,24,0x26902bf4bd6180a301a5430a64156d02e43440ae48d110e542dc40ac00e91dac0518c258d021cde3424c218cfe⟩,
⟨344,0x3593a6f12583681a00c9054026010e057,31,0x5eb0c0693552a18298ca64156d30a851a47580716287c5088c2a91f802e4056067f0e6f1a1234086880ed6028c612cc2195c91a22005c39500e9⟩,
⟨370,0x4960980480184082021,4,0x80c10b43710ddd⟩,
⟨395,0x69bf3760a803e81e40c205a,2,0x69b0dca⟩,
⟨724,0x4962240e004001b40c105c02c0140040,2,0x9a40afd⟩,
⟨233,0x1ac9d37892c1b40c9054026010e057,33,0x1114287c50889aa82d42f586028c06950c299055b4758018b162205c838b120102b01ca80748cfe225c4b347378d091a04344076b01463096610cae48d11⟩,
⟨344,0x3593a6f12583f01800a804c02180f2057,6,0x6e50d0d1a043b58c259843⟩,
⟨1299,0x197712584601760a804c01840ae020,3,0x3474c2c0cfe⟩,
⟨1366,0x35922240fb07c02000f707883a01ac0d005d02d816008a,5,0x1486223858f4a2d945c⟩,
⟨1508,0x35921f80f8072031010007c83c41d00da06b03401920ba0540260114086,15,0x44448f911ed0aac3b9086395ec294655b4b2f15c91dd43bb4c018ee9⟩,
⟨344,0x3593a6f12583681a00c905d02a0130057,45,0xd0c1db628f088e057028b6517029e911b305a05600c58dca1d32347073f05e42cbc3a40c25173530a433f86888d021a2055e47378d091dac0518c2598431dd43bb0ba797b82ff8602077e18291ddc03a489712cd⟩,
⟨344,0x1ac9d37892c1b40c905402600ae020,42,0xc16853d1622162c5a5950c0d6a1accab68c8b189e1ae86410c3d2abc557065e81580a265a34b8798521cde3424c1d8ddd1a043b580a3184b308657246888d3c19fc602077e18291ddc03a489712cd⟩,
⟨233,0xd64e9bc4960da06482a0130057,26,0xab6950c1d602c440c5871b0dc40560c1498081ddc3bf007495c919fc344489712cd1cde34246ee8d021dac0518c259843⟩,
⟨344,0x3593a6f125832415009803c815c040005,14,0x29e0f8b0316372874c8d1c30a433f86810ed6028c612cc2180e9⟩,
⟨1299,0x6b244960fc06d8300150098030815c040005,23,0x13902dc847705dc162c06f853c305a17605a58a4b03065a34c290cfe063016d089712cd1dac612cc21931e⟩,
⟨1508,0xd64e6e84cc24b07e036c15008003f81840ae0510140080032014,39,0x21805490ded0f0629445238ac11a0a194c23b84e1071613901e18ba00b7256906420632187e1b003578d002d1a5a84b8798520b68377476b184b30864bd49668a820b1633f83d49604⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨1508,0x35939ba12584001f80f9074036c1a00c905802a013008704001840ae020,42,0x88a14201f825ffcc0e981f29363b6c2f2040601600464b2f112e1cde34246ee8ed629b64bd497912cd0a26580806f982d263c162c67f098613041f28093160401f814f000b968d30a4612cc219603⟩,
⟨1508,0x1ac9cdd092c2000fc07c83a01b60d006482c015009804381840ae020,31,0x5208a62896730145e84c0e181f293052b4a4d8edb1b9a17904c107ca01f80498b01853c2d1a614876b184b3086581097a92f2259a53202898017⟩,
⟨1657,0x6b240c2057014808003200a,7,0xbc02c5968d30a4612cc218cfe⟩,
⟨1726,0xd6488c43e010007883a01a00cd06482e816008a,9,0x144b2228589ca16144f28b65170c21965e⟩,
⟨1730,0xdebe6ec4960fa05b01fc0bc05802b814409801f,9,0xba009c2569064204ed13ac30fc4bf948a⟩,
⟨1811,0x1cc07883941b80d0066832819204c,3,0x30dca95159f⟩,
⟨2257,0xd6488c43f010007c83c41d00e006e034019a0ca06483041740b70580278138098045021c098040,25,0x116423684548a161114273c53cc571904d298c414c82d14a92c4e1c4cbff17c42ffa5ff035f17ac2f12610cb2f14c8⟩,
⟨2976,0x3593a42cdd88c02000f107403701a00cd065032416004c,15,0x214042608732858512cb13945b28b81c4cc0097c830865978c179836⟩,
⟨1730,0x1ac9d37e6ec49610007d03e41b80d006503241820ba058027813809804382000fe07d02c015c040018,30,0xc0517fe11a21af85d006c214c6173c32505120c6430f436006af1a0016d089712cd307655e47378d0916e214506ee8d022e1e6148c259843⟩,
⟨2257,0xd64ea743e010007f83c41d00d006482c00c2051,6,0x6208c82187a56c05a6945c⟩,
⟨3322,0x1ac9d4e89984961ce0e603fc1f40f106f03701a00ca064824410e04c,10,0x8ca0f8220b058b8ad20713187e30f4c21965e⟩,
⟨1300,0x1ac9d37e6ec49610007d03e41bc0dc06803281920c105d02c013c09c04c021c10007d02c015c040018,29,0x15b018e232086208cfa080c11c0a45149b2f886068be497fd2ff8234476d86c20a285c3cc29184b3076377468115791cde3424c218539⟩,
⟨1730,0xd64ea774859bb0f804001e20e806e03401940c905d02c011404c,3,0x1af85d00c3d⟩,
⟨2976,0x1ac9d37e90b37797612587c02000de06e03601a00ca06482e816008704001f40ae020,25,0x17c918f05ee07c10fc420b032082030c4108dc1acc62786c22e1e6148c25912e259a60ec6ee8d022af239bc6849843⟩,
⟨3327,0xd64e9bf2ec24b0f884001f40f907403801b00d406803241820b004f0270130087,19,0x46d023a8aff07fe53cca4514bd294c6028bdd17af2f585e24bff1801308659785b894c8⟩,
⟨3341,0x24b06d8260076018,8,0xc9414482e785c60b684b349a1131e⟩,
⟨1300,0x3593a6fd2166ec49610007d03e41bc0dc06a03401940c906082e816009e04e026010e08003e815c040018,11,0x2e8067f8d330a28377468115791cde3424c218539⟩,
⟨2976,0xd64ea743e010007f83c41d00e0068032416006102e01600ae020,10,0x6458c820d6a56c0468945c2e1e6148c259843⟩,
⟨3327,0x1ac90ff04001fe0fa07c83c41c80de,6,0xb07963f2c5c589cc21965e⟩,
⟨4176,0x1a9d0e603c41ca0dc068032819204c,2,0x3898c3d⟩,
⟨4180,0x10e87002000ff07283041740b80580294114040,4,0x288c2c2c87f1397⟩,
⟨4190,0x3593a00cdd87c42000ff07d03e41e20de06a03041740b004e0260114040,20,0x29f051344331114109850a090b10542c6c33fca3c149b303448c0bd617ff2ffc5ff0c0094c8⟩,
⟨344,0x6b274de24b06803241600a804c021c0ae020,50,0x82a97ba1a6654f4b17111c1740516ca2e105e1db635546e68514306c298c68686790f921790b2f03180b6844b8c1d8ddd1a2055e47378d091dac612caeb134229b64c7897a92f225e24bb89668eb002b0610c5b88513002e03a40a30d02⟩,
⟨1300,0x92c2300f106d83041620a804c015c040005,9,0xa6330a851a409307c4287c5088a6d9604⟩,
⟨344,0x1ac9d37892c1920a804c021c0ae020,33,0xab087610183e48d0d0a7214f007e0986187a5590aae1201197a056028a05132d005a34c29184b1cde3424c21983b1a0405189a1131e25ea03a49668017⟩,
⟨1299,0x337424b06d82600c2021,4,0xa8614f02da12cd⟩,
⟨1347,0x16007002000fa06102f016009e04d,3,0x32806208c4f⟩,
⟨1508,0x6b274df9bb12587c02000dc06803281920ba05802000fa05702780a4032005,31,0x178076d8a63169a1b0861e85430a04091806d82b70ac8162cb46970f2e926148c258cfe063016d089712cd30763774abc8e6f1a12610c6458d02⟩,
⟨4190,0x92c2000f907883a01b00c90608280122087,8,0x29e64d30a5e97ab30183ecc8fc14c8⟩,
⟨1508,0x3593a6fcdd892c3e010006d83401920b004c02000fa0570278130052005,14,0x5318d0d0d841790897183b2af239bc684984329b64bc497712cd⟩,
⟨5205,0x4961f108003041700b00500244110087,7,0x4d3078a97ac2eb45d98bfe1801⟩,
⟨1508,0x3593a6fcdd892c3e010006d83401920b004c02000fa05802b813c052005,9,0x5e40a865c3cc29184b308637746458d02⟩,
⟨326,0xd64e9bc4960c9054026010e057,57,0x14ad291452ccac796362b486028b1715b022382d3476d8dcd0bc8516ca2e14551a664178a640eb003161f242898c7023f0060c9008f5a0dba1c543950158002e5978b46985219fc44b8c1d8d021a2055e47378d091dac0518c2598432684536c98f12f525e44bb807492cd⟩,
⟨233,0x6b274de24b06482a0130057,20,0xcf214e439407c930525dd07818eee1dd4051898f14db268403a418c05b4225c4b346ee8d02⟩,
⟨326,0xd64e9bc4960fd06002a013008003c815c040005,27,0x31006420bcf17a204700b188090f523b6c5900b22159260b029f81022d1a6148c25984319fc33742da0ddd17ba2f280748d02⟩,
⟨344,0x6b274de1f008003f41e20e807003401900b004001840ae020,16,0xd6e32d468015a11db6516ca2f8e821d205978b8798523096610c5ee8bca⟩,
⟨1508,0x1ac9d37892c44a22110e83f41b40c005d02a013008002b8080032005,50,0x9cb937c29d252a0ad08185196a295ca9c92ef0d6e2a10a5c85010f381f3052a024501b60bc017882b900d85a34b87985230964b3418c05b41bba34405ee8bca01d23408aee15c91a22591875801461d043a40b2f0e6f1a12610cc051815⟩,
⟨4190,0x1ac9d2167fc44a22110e84001fa0f907883681aa0cd0600200082020,27,0x1a7876d89822c7e52a0b13937c2a725318a5c9397298e2a7ca7495a12b325b38c29184b2bb859187410e902cbc610cc051815⟩,
⟨1508,0x3593a6fcdd092c44a22110e83f41b40c005d02a013008002b80a0040005,34,0x283866b023e1ab061e8cb520bc1f283ce169a30a4612c7378d09307637746810d10179403a4ae48d111a7833f87580146308660b029f8a630a1417902da12cd⟩,
⟨4190,0x6b2753b9a4112888443a10007e83e41e20da06a82e813004c0248090010005,36,0x1c9c37b475e01972c7e38740121627070a4df0616953901be5318a5c9310272e531ca74959c2b42566461e985230965770b230e821d205978c2197be301c6028be21815⟩,
⟨1508,0x1ac9d37e6e849622511088741fa0da06002e8150098040015c040005,28,0x174c0a903578195179e417809b82dd0bc85b7cb879852309639bc684983b1bba34405ee8bca01d23408ae48d11305a3ac00a31843⟩,
⟨6229,0x69bc2c00fd07003741aa0c804001840ae020,4,0x196a1accacc8d5f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨326,0x6b274df9ba12583f41b40d006002c0150098040015c040005,28,0x25ca1790c0a97fd2ffc5ff00ac16461d6005187410e902cbc4b347378d091a205770c2a95c91a2203a46ee8d022e1e6148c259843⟩,
⟨1508,0x359224b07e82000f2068030815c092005,17,0xc4019083b6c5e78bd1130c33e408e09d32e6a6148c25984319ba16d06ee8bdd⟩,
⟨6234,0x6b274de24b07e82a013008003c815c040005,14,0x3d4880917fa1790c16053f02045a34c29184b308634085e500e9⟩,
⟨326,0x3593a6fcdd092c1fa0da06802c0150098040015c040005,43,0x4ddca3b138a222a5448a178af616165434c0a980a2f585ff4bff17fc30020560a6416461d606168a780b71028c6154aee0e821d205978b879852309644b89668e6f1a12610c6ee8d021a2003a4ae48d11⟩,
⟨6235,0x1ac9d3783200f207403601a80cc005,8,0x32e064c6f68e2230a4612cc218bca⟩,
⟨6236,0x1ac9d37e7444960c805402000fa079034015c040005,29,0xd5930b630843d486c019081fe46808bcf17a2290068a811c2e1e33f866e85b41bba2f7c74c898613a45cd4c29184b30862f745e50d02⟩,
⟨6237,0x6b274de24b054026010007d03c815c040005,13,0x7a910122ff4c2e182c0a7e0408b4698523096610c5e500e9⟩,
⟨6238,0x1ac9ce883c41de0ed06682e8150028,7,0x512c3e216272858567cc21965e⟩,
⟨6239,0x34de160070033019008003e81840b0020,5,0xc4f0d6c30f465a983b⟩,
⟨6240,0x6b2753a1f008003c41d00e00680334160080030815c092020,17,0x6b717a234006410edb2b5c58b8b13959f28b65170b2f170f30a4612cc218bdd⟩,
⟨6241,0x1bd7125830015008003e81840ae0490140080032005,16,0xd8018c828085fb049a09143ce00db057201b0b46970f063016d06ee8bdd⟩,
⟨6242,0x1af6d64e6e84961cc07c83c41d80d506803341800b004c024410007d03081780b004c0248104040018,22,0xb1394562a6a54e461611620a243b6c3190d5f16341b00b87985230963774c1696461d043a40b2f1843⟩,
⟨6242,0x1ac9d37e6e84961ce0e606401f20ec06d034019a0c0058026010e08003e815c0a204c0248104040018,36,0x20d63d941c28c7c06760370ad805071db619ac6800d6730c43e082030c8208ca2f44b4d1852309616d09668e6f1a12610cc1d8bdd1a0457246888d3c19fc005c29e982d⟩,
⟨6243,0x1af6d64e6e849609804001f40c20570280124040018,13,0x5070c6419ac35b06ac2e1e6148c2598430b684b346ee8bdd⟩,
⟨6244,0x1ac9ce888c443a0f907883b41c00da06b034019e0cd05d02c015009b047021c09c028,20,0x25d858fc63e13aa2324417081a91142c4e6178a16159f225c59187410e902cbc610cbe497df⟩,
⟨6244,0xd64e9bf37424b06d03401800ba05802a0130087040015c050020,49,0x1862179e61907c10406190411945e898630f3860b029e853f30c234449668d3c19fc60b4bb318012f925ff0be217fd30c0617c5ee970f30a45918758185d1dac0518c2580171d043a40b2f0bca01d234406ee8d02307639bc6849843⟩,
⟨6245,0xdd5e6e84961c008003dc1820b004001f40c20570248080032005,27,0x2c08a8183da1db618c85eb8bd608ca1b0035b8501130c093412280db01f20ae4b46970f30a40c602da112e259a37745ee8b71⟩,
⟨6245,0x35edac9cdd092c3f01c00c804001f20f406803341820b004c021c10007d030815c092020,25,0x3850660037c7bc0aff1f4414dc203046530c614f4c3294c529902dc4c258017305a59187410e902cbc39bc6849843⟩,
⟨6241,0x3593a6fcdd092c1b40d005802a0130087040015c050020,38,0x29d986430c26194c0517fe2f585d98c0098602c8c3a08748165e307639bc684985f17ba3774b8798522bb657246888eb030ba3b580a300173096610c69e0cfe179403a46880d02⟩,
⟨6242,0x3593a6fcdd092c4621ce0e603e41b40d0066830016009804382000fa0570248104052020,39,0x464881a95ae2228589c563142c2b3e1a88c3107f8152e5978b671852309644b89668e6f1a12610cbb3053b179e3e0820304650a7a60b46410bd130c619e418c05b41a7833f8681183b⟩,
⟨6244,0x1ac907f83e41e20d5068033418a0b0,9,0x162728ac54d4a9c96461d043a40b2f1843⟩,
⟨6246,0x33481cc0e503b01b40cd062026012207d0308174098018,5,0x11620a2430b43190d5f⟩,
⟨6247,0x37af9ba12582600fa068030817c0ae0490100060010005,12,0x10e0cec06e02a60a0e2e98335969a2dbe16d09668bdd⟩,
⟨326,0x1ac9d37e6e84960da06802c015009804382000ae020,70,0x39f0e07032e37e4acf8e6430cc1b00c3398641db62090725018415a661882030bcf08ca60b0c31853d0a7e04dc33c82dd30c26194be2180a2f925ef8bd617662ffa5ff8bfe180130c0617caed96461d60617476b01461d043a40b2f170f30a4612c18c05b41cde3424c21983b1bba34405ee8bca01d23408ae48d111a7833f800b982d⟩,
⟨6237,0x6d43647a9d0f804001fe0f10760340160068030815c092005,12,0x17a206786410b9b2b60383ca3014582dbe6148c258bdd⟩,
⟨432,0x36a1ac9d4e87c02000ff07e83c41c00d005801e40d006102b8124040005,6,0x61e95a1036061746879843⟩,
⟨6241,0x7f02000fd078835419a0c1,4,0x2a245684acc95dc⟩,
⟨113,0x1ac9d37e6e84960ff07e83e01aa0d005802a013008702b8100050020,44,0x28aa295029b82e5142c01c4114019f187a32d4c3098152ffa06c07110e4a0f521e707410cfe063016d07378d09307637746880bdd1a0460b4c16053f020439f8c25165e1d20005cb4698523096610c5e500e9⟩,
⟨6242,0x6b2753a1f008003fc1fa0f107483681aa0d0066830416006802c0124010005,18,0xca82a818763208a9e15b02c4e605ca30145830c25684acc965e2dbe6148c259843⟩,
⟨6245,0x1a6f0a403301900680308160010005,6,0xca82aa187a32d4c1d8bca⟩,
⟨6247,0x3593a9dce887c02000ff07e83c41c00da068033416007903401840ae0490200080010005,11,0x2b4c72518620360343c7410e902cbc2f74ae48d11⟩,
⟨113,0x3593a6fcdd092c1fa0f806d03401600a804c021c0ae020,64,0x26604b387db944d080c4c4088a043929d250bcc3098152eee5ff4bfe180130ce5684acc98650f0201240a887f905ba2024038982c1db614f429d850a0a7e372c0810b4a1cfc5978748184a2d1a5ad0b6f9852309616d089712cd1cde3424c21983b1bba34405ee8bca01d2340800b982d028c5770ae48d11⟩,
⟨6247,0x3593a6fcdd092c3e00fd07403401600a804c015c050005,34,0x3e2182c0a7614fc15c82a4172e3208a2595ae032a589c61e8cb5286858ccad0945b28b85978b6f985230960c602da0e6f1a12610cc1d8d1017ba2f280748d02⟩,
⟨6248,0x6b2444a22110e84001fa0f907883681aa0cd054026c13008103080a0036005,33,0x18514ae1e702f10b4c1d783b6cb1f94a82c4e4df0a9c94c629724e5ca6394e925ca5670c3095a12b32612caee16461d043a40b2f18430f986038c051815⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨6249,0x37ae05802b81400920440100064014005,7,0x13fc152024501b60ae4b4696df⟩,
⟨6250,0x6b2734824b10e87f03f010007e83e41e20d5066026010e0810308134082018,32,0x20b856909d50ebe291440d4b1f8ec92c5c52a0b13911626344c7c98813190a243b6c08f8b4c2d346148c25912e259a005caee16461d043a40b2f1843⟩,
⟨6247,0x3593a6fcdd092c1fa0da06802c0150098043815c050020,56,0x243051d89c511152a2450bc91f12ef1616543ca6414f00f3861a8c16053b0a7e61a40ca8c3d196a61a0c0a980a2f585ff4bff17fc3002619cc29184b063016d089712cd307634405ee8bca01d2340800b982d028c5770ae48d112c8c01c47410e902cbc39bc6849843⟩,
⟨6250,0x6b2753b9a408003f41f20f106d03541a00cd05d02c01300490120060010005,20,0x26201448a748043302a4178bfe97fe2ff8516cad0959930a4612caee16461d043a40b2f1843⟩,
⟨113,0x1ac9d37e6e84960fd06d03401600a804c021c0ae020,61,0xc792b065f24bdf17fc28b8512472a91531f040e142031319172e2eb01b100cd0a240a903fe882400860654c328c3d196a61a8531982c0a7a14ec285053f026e19e416e98672c8c01c47410e902cbc5b7cc29184b259a0c602da0e6f1a12610cc1d8d1017ba2f280748d022b92344400b982d⟩,
⟨6247,0x1ac90f804001fe0f1074034019a0b0,6,0xacf962e28b65170c21965e⟩,
⟨6251,0xd64e74049622110e87e02000ff07c83681a00cd06202600fa06102b8124040005,38,0xacf8c2c2c4e0e14b1f92ef00860ceca6314b90bf6295012680db05de0bc415c853f30585a34b4d185230964b3418c05b417ba59187410e902cbc39bc68498432bb6572468897c4⟩,
⟨6251,0x6b2449610007f83e41b40d006682c015009803e81840ae04902000a0040005,30,0x9be10542b3e589cb1f94c615ec53203ce186b30145eb0bfe97fe2ff86004c339864225c4b34b230e821d2059787378d093086576cae48d11⟩,
⟨6252,0x1bd7d37e6e84960cc06402600fa06102e015c040005,19,0x21019d80dc0a0e61a433581950d6a30f465a969a2e1e4b3418c05b4307637745ee8bca⟩,
⟨6253,0x66902380cd04c024411a07d0308080030005,5,0x33b0a24037c8b10385⟩,
⟨6253,0x6a773481ce0e6066832011c07f83c41d80da06a834019a0c405d02c013609804381f40c20510260124040018,16,0x267831f09670f65262841ac616186d1f0456c02030c8208ca2f4400b853d⟩,
⟨6254,0x37af9ba12582600fa06102e015c0a00490100060010005,16,0x672021c06e06260548141c5d3066b0d6a5a68b6f970f0b684b346ee8bdd⟩,
⟨6255,0xd6488c444a0ff07c83c41da0cf06682e8114087,12,0x209a4170b1f91142c4e50b0acf96461d043a40b2f1843⟩,
⟨113,0xd64e9bf37424b06d03401600a804c021c0ae020,53,0x186d179e61bc6410bd130dc14ecbe217c92eee5d9833c82dd2ffa5ff8bfe180130d6619cc32186c2c8c3b6c7580d551b9a37285a58ed600e205187410e902cbc5a68c29184b063016d089712cd1cde3424c21983b1a0434405e500e92b92344400b982d⟩,
⟨326,0x6b274de24b07e82c415009803c815c040005,18,0x454182c1694614c29f985a02045a34b5a1852309639bc68498431a042f280748923⟩,
⟨6227,0x3c41740b10488100074028,3,0x295c3e091f8⟩,
⟨6234,0xdeb892c1e20b105402000c20570248080032005,33,0x7c4287c50883ce182c30541018c2985e218404b986420bd708ca2f4435786b70a02261812280db05e003e415c806c2d1a5c3c18c05b4225c4b346ee8bdd⟩,
⟨6251,0xd7b6b241c0080030815c0920300100044014005,13,0x2a4174c021c3560232056c1194b4016df30a4612cc218bdd⟩,
⟨6234,0xd7b6b274df9ba12582c4150098040015c040005,32,0x29a295ca088e530f7c47e08f911ed080c61ac531982c0a7a14ec285053f30b45ad0c29184b259a0c602da0e6f1a12610c6ee8d02179403a4c168923⟩,
⟨6253,0x66e84cc24b08e03c41620a804081840a204c02481000780280100078028005,22,0x3c700830f380ce4c1605ba30541018c1b185314c6178861012e619082f5c2328bd1195216d09668ddd⟩,
⟨298,0x1bd7ce8092c1e20b104c01840ae05002000a0040005,7,0x4a8c29982a15085378c160923⟩,
⟨298,0x1bd712583c41620a804c01840ae0500248080032005,20,0x30b01f10203143e284447e03ce012a0464021cc349680124601b015c82f017ba0c602da168d⟩,
⟨6253,0x1ac9cdd092c1620a804c02040c20570248080032005,24,0x30da2f3c0950986148e093406d82f001f20bc415c806c2d1a5a68c29184b063016d089712cd1cde3424c218bdd⟩,
⟨6254,0x66e82200f105d02c415009b04c0184092028010006c030005,17,0xa50f06141c03e807c04640ad823284060f7c0c60491850a0a7a60b4c16053f⟩,
⟨6256,0x69bf3a212807883201740b104880e8052005,9,0x14d14ae504472991f823e447b44918a63⟩,
⟨326,0x6b274de24b07e83b81aa0d006682c415009d04c015c040005,18,0xbff95b1302e53a498815a12b32591875801462bb83a08748165e1cde3424c218d10⟩,
⟨62,0x6b274df9ba12583681a00a804c021c0ae020,60,0xd161fe00a30ad32b6020fc55580a5174c2e9c41205070a240a903fe808800fa01f0043803e187a08c82328698080c61c016e986e14c660b029e853b0a1414fcc36985a124601c4b4016b42dbe6148c2585b4225c4b347378d09308660ec5ee8bca01d23408ae48d111a7833f800b982d⟩,
⟨113,0x11003981ac0ce06402a014c09804b024011c087,7,0x770aa090cc2f685d4000d0017⟩,
⟨326,0x4420ec06e036819a0c4056027012004c,5,0xc2d22b65f10bdf9756⟩,
⟨113,0x22008003f81e20ec07403981ac0ce06402c015009804b024011c087,6,0xa1d13ba28c401c4bfe97f7⟩,
⟨113,0xd64e9bc4960da06882c0150098043815c040019,75,0x50bc0a3181500e218d42db16932dca0f1c6050e1d07402e546f68e680bc4393876d8c2018803b5864115a41aaa357c90315922b2e1ad435b8c3d2bb6591827f85010a0a065c0ca8b941d602618126824530d2036c08100f905723a08748165e2d1a5bccb879852309633f818c05b4225c4b347378d09308660ec6ee8d1017ba2f280748d022b92344400b8cbd⟩,
⟨6135,0xd7b6b274df9ba125834413008002b8124040018,22,0x61e86292b24141c641066b19161ad8356170f30a4612c2da12cd1cde3424c21983b1bba2f746810cbd⟩,
⟨232,0x1ac9d37e6e849610007e83c41aa0cd06402c015009803081740b4050023010005002000f0060010005,12,0x2f586064074186129900ac03ce07a93096610cc16053f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨232,0x6b274df9ba12583541a20cd05802a013008102b8080030005,47,0x2e5460a0e4c104803a02250232045c3b580438d550548067835a82b6172e322c2030c82240c5648b4016df2de65c3cc29184b19fc0c607378d09308660ec6ee8d1017ba2f280748d02197a14282da12cd0a7a60b4c16053f⟩,
⟨6234,0x6eaf4859ff12584001fa0f907883a01a209104382040c2057027810404001f,15,0x3f04c058873295812fca56865d09da52284c3120e1db62d30b509852⟩,
⟨6253,0x1ac9d37e6e84960da05802a0130091043815c050020,67,0x51d890a94a8270c539ca1797aa2f4e60285820aff15fa14dca64079c30b44c4091c05070a243b58aed8e2f0c5235546af819f033c1ad45cb8c8b19044820b6f970f30a4612c7378d09308637746880bdd1a0460b465e8a630a1416d0966853b187a03a0bfb8d3c19fc2f2807480172b923444c1d87ca305814fc038803e⟩,
⟨6253,0xd64e9bf37424b06d02c0150098043815c050020,97,0x13ad295431d04c10edc09902b500e783b026063058ba516a9096412c02838512206a0d641af008f0c52355443995ae1bf804f435a8c82076e0f1c7580e0f1bda13fc5d30b97174e2eb01158e221c5e0aa4152007e01940ad822504060d3061b472507a90f943a08748165e2d005b04b6f96ec2e1e6148c258318225c39bc68498431bba2f74681001a197a14f4c16982c0a7e298c28505b4259a14ec0ca8c3d01d05fdc69e0cfe00e200f8ae48d1130762f280748017⟩,
⟨113,0x6b274df9ba12583681600a804c021c0ae020,33,0xcd080c209090418650ffa0b74c368195187a03a0bfb853d00e25b7cc29184b1cde3424c21983b17ba2f280748d022b92344469e0cfe002e60b465e803e⟩,
⟨62,0x3593a6fcdd092c1b40a804c021c0ae020,32,0xffa021cac90232187a0b74203069830dc14f429d812a23f6248c0388cbd007c60b4b401852309616d089712cd1cde3424c21983b1a042f280748017⟩,
⟨113,0x37afa6fcdd892c1900a80400104040005,10,0x47285d5029a1fe05b896b42d9c16d072c87c9⟩,
⟨232,0x92c3e210007883681a00cf06683041700b0048821c09c040,19,0x31f096f0f65259c2b8c58114551f4447507c1112e2ecc5ddcbe497fc15ec4b34bd61801⟩,
⟨298,0xdeb838010007d03401840ae0490100074010005,11,0xa985d300870d800cec06e06322d345b7cb878bdd⟩,
⟨298,0x6b274de24b06d02c015009804382000ae020,70,0x7038193032e37e4acf8e64185845a49a6130f0a2204a820300e82a724bbc76b150d299061845888071302a5f10c0517ac2ffa5ff8bfe180130c038c07580d362cbc3a4067f12cd1cde34246ee8d102b923444c188679063016d0c3282dd002e5b7cc29184b308632f42328bcf19042f443ff88241cb21f2401f0bdd1a042f28074983b⟩,
⟨6135,0x359227e12584001a00b004081c00d40680308168098041,18,0xa5614ad30165228a2f0c401db638c07580ed616982d005a5965e1d20612c7379843⟩,
⟨6237,0x36a1ac9d4e84001fa0d506803341820b004081c00d4068030815c092005,14,0x6e58edb1c606174a2d97ff302e6184ad0965e1d20612c7379843⟩,
⟨298,0x3593a6f12583681600a804c021c0ae020,63,0x4df082a16272c7e61bca62985830145eb020317fe2ff86004074186730c85320aed8edb1c603ac06e68dca1dac617458897f702545978748168d19fc44b89668e6f1a123440ae48d113062619416e80172dbe6148c259843197a11945e78c8419042f443ff88241cb21f2401f0bdd1a042f28074983b⟩,
⟨62,0x1ac9d37892c1b40a804c021c0ae020,32,0x14c64b98c2a0bd728d250f8a11098616220c000a6892302541ffc41207c91cb200f800b96b430a4612c96683180b6839bc684984317ba2f280748d02⟩,
⟨298,0xd64e6e849610006d02a0130086030815c092020,43,0x1f01f3833d266200008ea05ba0c92081816a111b049a09143ce0a5409640bc017902f1057214f4c1683180b6839bc6848eec2f4e3bf0bba0eea30b02f74b4698523096610cc16182a30523bb889712cd⟩,
⟨6244,0xd64e9bf3761f008003801a00cd05802a0100070030815c092020,10,0x71818601a6c59787480cfe1cde610cc1d8e59⟩,
⟨6135,0x1ac9d37892c1b40b005402600ae020,52,0x1d6053206e50afd1dac4750c308b112fee619067f0e6f1a123774ae48d112ff8605077e17741dd46160c14968d30a4612cc218cbd179e32d46420bd1080a11943ff88241cb22f7429f06790f9204a85e500e91a20340818c05b41ddc00f889712cd⟩,
⟨62,0xd64e9bc4960da05402600ae020,33,0x111323e447b4bfb840508ca14f83ff867910481f2472c812a30b060a47760eee007c5a34c29184b063016d089712cd1cde3424c218d1017ba2f280748d02⟩,
⟨210,0xd64e9bf37424b05402600ae020,59,0x5ffcc0b945325e63b586fc8d552b480ab835a811909fe140461e8c3f17ae3928718024501a4261828a07a90ae012c81110183002e0bc017882b916323c0c29e0e821d205978b4696df2e1e6148c2583180b6844b87378d09308660ec6ee8d1017ba2f280748d022c084bd401f12cd⟩,
⟨62,0x6b274de24b05402600ae020,59,0x38c063b8a162b5c0a9870781970fde05580bd98701f0400607770986080c3208c148bd708ca2f4465e85391a1a1ffc33c82dd10481f24c188e5901a44bb897912f52c084c78a6d9342007c597874816b42dbe6148c2583180b6844b89668e6f1a12610cc1d8d1017ba2f280748d02⟩,
⟨210,0x6b274df9d112584001e20da06803341900ba05802a01220870348138080028,13,0x185e28b8516c07414c81d60388871798430f521e70641183b⟩,
⟨298,0x69bc1000790350168092019,2,0x50d0570⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨387,0x35939d112584001b40d006783341740b0054024410e0780380138080028,13,0x185e28b8516c07414c81c603ac0b2f0e901cde610c3d4879c⟩,
⟨1300,0x6b274df9ba12583401600a804c015c0a2028,43,0x3a0a2c0a541c1e06a050d0bdf030603486410cb517a21c14b9a9852309633f87378d09308660ec6880bca01d21c6838b05131ddc0060c14871b225c4b343ce06e31c941ea438e003e1a043a08748165e⟩,
⟨109,0x1ac9d37e6e84960d006682c0150098040015c050019,57,0x17ac15fe60049cb945b26f8567c6fc82ae2a722bf45cb8ae72990576c0690e301d6001b409502b92dbe6148c258cfe063016d07378d09308634405ee8bca01d21ca838d07162b92144c6888eee003060a438d912e259a1e703718e4a0f521c7001f0d021d043a40b2f0514⟩,
⟨2841,0xd64e9bc1c008003c81a80c20540280124036005,2,0x5fe811c⟩,
⟨6135,0x6f5c1c008003b01840ae050027812408003a010806c030010,9,0x4e9079213842e40b9719165c3c67f0bdd⟩,
⟨109,0xd64e9bf37424b06803341600a804c02000ae028,47,0x60c64117f70a1401b4c29184b307610c038b0eee1d3e5314c050afd0e541c68a64079c0dc638c0748165e1a12576c7580b190a281ea438e001830521c6c89712cd179403a46ee85b419ba610cae48513007c34086888d10⟩,
⟨387,0x6d436479ff07c83dc1980ba02c015c0a0049022006c032005,19,0x298c2f109820ae215aca5500e21908383c27f8b9705520a9015c968d2dbe6148c258318⟩,
⟨6232,0x49610007883a01a00c105c02c0140091047022010e040,9,0x17ab15c65d94bb0945c20f8515489712cd⟩,
⟨109,0x6b274df9ba12583401600a804c02000ae028,75,0x5eb057f980126203b58a2e0512189e56b82e40ca01c1e2e9815482a405ca61607c10c822fee14280c18195187a01b474f94c530142bf4a6415db1c603ac058c96df2e1e6148c258cdd0b6839bc6849843307637746880bdd179403a4395182d08601c6838b15c90a263444777001830521c6c89712cd0f941e703718e4a0f521c7001f0d021d043a40b2f0514⟩,
⟨6237,0xd64e9bc2000d506803341820b004081e40e006a030815c092005,11,0x617476b0bfd1b94612cc21983b1c943a08748165e⟩,
⟨6244,0x44a10007a03c41d00e506803341880c105c02c0140040,7,0x5eb057f9801272e516c9be159f⟩,
⟨6237,0x6b274df9ba125834019a0b005402600ae028,49,0xed630d03734bfe97fc1db65170b1f963d2c4e6190a62980a2a722bf457394c82bb638c0758185d2cbc3a40c2585b41cde3424c218d10179403a4395071a0e2c57242898d11003060a438d912e259a1ea43ce071c0dc6340801f006d⟩,
⟨6248,0x6b274de24b06602040f206a02b8140092005,18,0x4c315901322321050b0b971db63b580cf8bfd1b96372875b984b308633f85ee8d02⟩,
⟨6253,0x6f5f3759a312584001e20e806803041700b0048821c0ec05e02c015c0a00490230110080021,10,0x7bf18580c920b9427482a409c25b7c2da072a⟩,
⟨109,0x3593a6fcdd092c1a00b005402600ae028,65,0xc792b065f24bdf17fc28b856b87c10e0f19042e6c5cb8bac30da14fc0c18e9f298a602857e94c82bb638c07581868032a30f4c2e870f00da1450c29184b0b6839bc6849843307634405ee8bca01d21ca838d07162b92144c6888eee003060a438d912e259a1f283ce06e31c941ea438e003e1a043a08748165e⟩,
⟨109,0x1ac9d37e6e84960b005402600ae028,82,0x8388aff27224e5c9be0df91efc18d46fe0e640c92141c1b004e90e1a1384bfb8e9f298a6028285053f2a722bf402d02b905ca2b9ca6415db2c8c0a900cf019f172e322c0ca8c82187a48209030cbd00da39283ce07a91d043a40b2f16df2dd86148c258cfe063016d07378d09308660ec6ee8d1017ba2f28074872a0e381b8c218071a0e2c57242898d111ddc0060c14871b007c340889712cd⟩,
⟨387,0x1b50d91e7f44fc10007883a01c00da06783341800ba058028013609104381a00b0057026012408002900d8064010005,32,0x259c3e8899717772ecc3edca2497fc300221c84c0945314ae37e42f1019718400a9827a878109ce13fc02480e200ce1590b4696b42dbe6148c258318⟩,
⟨1300,0xd6484001fe0f107403681a00cf06682e81600a004d824410e04e,14,0x99e0c7c259c3d947d1107c2f925ddcbb317fc300256c0c338f82⟩,
⟨387,0x6b274df9ba12583401800b005402600d4057,56,0x1dac61a80c201830b683774c19071c305a1b8cae48d11026e39287410bcf19083ac076d85141c6020403828cfe1d205978641183b17a21ffcc32882405ba01b400c0bdd179403a4b6f98521ddc60a438d912e0a261c5838d0d020e5400f86880e6f1a124b34c259843⟩,
⟨232,0x3593a6fcdd092c1a00b005402600d4057,51,0x58f4b1394c528b8514cc0500e815fa53200c195db1c603ac0641081017a21c14c3287ff1048597874816df30a4612c67f0e6f1a12610cc1d8d1017ba1ca8371871a0e2c57242898d111ddc0060c14871b007c340889712cd05ba01b45e500e9⟩,
⟨387,0x6eac496100078835419a0c105d02000d60610288124080021,13,0xb0429186184a78148a1a9a30846420703179e2f443950e4e⟩,
⟨6237,0x6b241c008003c81840a805002480a4036005,2,0x8e0809⟩,
⟨387,0x6b2449610006d034019a0c105d02c012208003581840ae04902000a4042005,36,0x1ac0340076d963f1d3e589ca629864301454e457e8ae72990576cb230eb030ba060c7410e902cbc5d24c29184b19ba16d09668e6f1a12610c6ee872a2b9234447260e4e⟩,
⟨387,0x6b274df9d112584001b40d006402e816009104382000d605702000a4042005,36,0x2f545d909a78edb1ef03b586b00385174e5320627870b06c40a9040501ac032a619461e8cb503065b7cb76174930a4612cc21983b17ba340839502dd179439307270ad3⟩,
⟨6250,0x6eac496100078835419a0c105d028010207a03c81840ae0500248100052005,13,0x148c16085228c3094f000a43b584048dca2dbe61485ee82dd⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨6250,0x1ac912584001b40d006683041740b0050024410206b03081780ae0500248100052005,35,0x4d3476b17ac158c3734c008aab1db65170b1f963d1d3e589ca629864301454e457e8ae72990576cb230eb030d4612c7410e902cbc4b347378d09308657246888e4e⟩,
⟨232,0x1ac9d37e6e84960d005802a0130057,32,0x35830f4c35070d0e1e1c140c18ad301d05bb0c29184b308660ec6880bca01d21ca838e06e30e341c582898eee003060a438d803e1a0444b8966806d⟩,
⟨109,0xd64e9bf37424b05802a0130057,24,0x32a1ff461e9208240c32f4074006d30a4612c7378d09308660ec5e500e90e2c0060c14871b007c340889712cd⟩,
⟨109,0x6b274df9ba12582a0130057,22,0x9891f223da47e0491806d003060a438b071a0e365ad0c29184b225c4b347378d0930863408074803e⟩,
⟨232,0x3593a6fcdd892c2000f107403681a00cd06403001600a804c02000c205e0270130042005,35,0x2ac83c00edb184014502f10eee0d9423940249829029a1fe00b906e20dc22c44b5a174930a4612cc2185b4225c4b346ee872a1048396416e87c917943210641183b⟩,
⟨305,0x3593a6f125832017606a0308144052021,11,0x26181800bd70d9c4b98c21965e259a0c602da0bca⟩,
⟨232,0x3593a6fcdd892c2000f907883a01b40d606402c01500980308144042005,37,0x18611dac60545eb17fd1db65228a2e163f295458f4b1398642a7252f4a62980a15fa53205b895db01d05724b2f184b30861ca865e870517a22f3c5e50704196a04c43e48e59⟩,
⟨232,0x1ac9d37e6ec49610007c83c41d00d606402c01500980308144042005,31,0x56b863b8e0f1f040558777098630522f5c38a872925dc4bc897a931e268403a0b5a18523096610c89712cd1bba60c43e48cbd19042f445e5183b⟩,
⟨232,0xd64e9bf37624b08003e41e20e806b03201600a804c01840a2021,17,0x15ae2c4e5170a2997fc1df8005c07418432cbc4b3465e8cb519042f445e5183b⟩,
⟨62,0x3593a6f12582a0130057,43,0x298ca3485e2162230843fc0986052c0c0049180e8026238c07580c841a6c2f3c5e887050ffe0b7441207c91cb201b401f0bdd179403a4688165e1d205ad0c29184b19fc344418c05b41cde3424c218d02⟩,
⟨109,0x7403681b00d006683241880ba058026c132091,9,0x11c61f383bb4bbb97662f7a42f8868112e⟩,
⟨232,0x1ac9d3784041e20e006d03601aa0d006683241800ba058026411408704001e40b0041,28,0x22264138a16105a28b4589c74f95091c122ce8c110b301dac5eecbde1521202e406c7b9165e1d205cd4c29184b308655e4a948eb7⟩,
⟨232,0x1ac9d37e6e82020f107003681b00d506803341920c005d02c015009b04c82000f205802080a004001b,17,0x41a254060a41f38eeb1ddc03a02ea8a492d9c6148c259843225c01b4a949579⟩,
⟨232,0x6b274df9ba12584041b40d806683241800ba05802a010007902b8144050020,34,0x4e909861dac11c0a90901b1ee43bb82031829305460b03ce00e81a385cd4c29184b19fc16d08970ddd1a0401b4a9495c91a2232f4abc8e6f1a12610c01f12cd⟩,
⟨233,0x3d01e40e807003681b00d506803341920c005c0264120087,10,0x7ee1088236c5e24bb89021200c3d347af9234⟩,
⟨305,0x6b274df9ba12584041b40d806683241800ba05802a010005702880a0040005,33,0x60e013c4c44c1483e71dd63bb80748ed62bb64a70b2a0eb001d001b4b2f169a30a4612c89712cd1bba340801f182d2af239bc6849843197a54a4ae48d11⟩,
⟨305,0x1ac9d37e6e849610106d03341800b005402000ae05102400a0040005,45,0x88010d23b6c7ee965521103ac04c80a540d2e1a38bb895211e9a406c7af8eee30521a583ce07ca29ba241097314de288a04c4a949234178c5724b2f16ce30a4612c688912e259a00f8abc8bca1cde3424c218cbd⟩,
⟨387,0xd64ea742020fd07d03c41d00de06803281920c0058021c10007903501840ae04101d0080030006,29,0x16862e76072052e84e11ac02ea470986650d3c38283548a9c1478343076d86bf2cac3b64b6717352e926148c2598431a382d0067f0a49⟩,
⟨387,0x6b274dfa42cff892c2020fa06f03401940c906002c010e08003c81a80ae04101d0080030006,42,0x7c39193206056b876d95a410e62b1881b16271a183a7c61f867d0d4426085940e0916741aa854b8e99135c2cc076b018314923470b2f0e902d9c5cd4ba11852309633f8c1d8d022af239bc6849843⟩,
⟨387,0x1ac9d37e6e849610106683001600a804001a80ae05102400a0040005,51,0x4deca95159f295252f091c924021103f744c1180c2ee21a78bde17b92f705ef454b8f491db63b5894e12ac2caa595075801831ebe1e703e50a822c063c0c97712f225ea581009896ce30a4612c96685a0007c55e45e50e6f1a12610c65e801a⟩,
⟨1050,0xd64e6e849610107883a01b40d8068032418209904381840b4020,19,0x4b982151280080e5ddc8030f4d1ebe612c9668ddd2536347073f15183094610cb2f0e90⟩,
⟨1050,0x3593a6fcdd092c2020da06803341820a802b8120050020,37,0x42a07ce534086814dd217c60a4c0817b81ddc3ba877e041a2a522f18ae4984b1a2244b89668ddd007c55e45e5151a2a32347073f15181cde3424c2518432cbc3a406810cfe⟩,
⟨387,0xd64e9bf37424b08083341600a804001a80ae05102400a0040005,60,0x3ba5d8c81b0f8220b03ec47078fdd2b48101820385d113043d7c61f842a0f9416e4b018f032c044bd4b02041a0c64261836006af19f027846800d1c1dac3b6c73f15192a3454600c1984a2e1e5cd4c29184b19fc16d09668e6f1a12610c6ee8d02007c2f287250e821d20597865e801a⟩,
⟨1300,0x359224b080830015008003c81840b805702680a0040005,27,0x21019c85fb148e12c83ce0a3c16743a6476b16561db634043358d000d5e3470b4d170f2e6a6148c258cfe1cde3424c218ddd⟩,
⟨1742,0x3c81d00da06c03401920b805b8264128087,5,0x10882ee23f747a68f5f⟩,
⟨3344,0x35939ba13f092c2020f907883a01b40d806803301920a804c8250050010,22,0x84c90d030525db01fe83e71dd63bb877e06ce29143b6076d8ed625385954b2a165e3096610c89712cd⟩,
⟨1300,0x1ac9125840415008003c81840b805702680a0040005,14,0x76d8d002a341abc28a0d1c2e1e6148c258cfe1cde3424c218ddd⟩,
⟨3344,0x1ac9cdd09f849610107c83c41d00da06b03401980c90540264050010,4,0x24683440ae492ac⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨387,0x6b274df9ba12584041600a804001a80ae05102400a0040005,33,0x69e152e1e70b020d10130c3b6076d8ed62a305954b2a0eb00a2832102348c41188630f40c196ce30a4612c688983b1a0400f8abc8bca1cde3424c218cbd⟩,
⟨232,0x3593a6fcdd092c2020da06c03341740b005402000f20570288120050020,4,0x1d010685e50cbd⟩,
⟨232,0x6b274df9ba12584041600a804001e40ae05102400a0040004,38,0x8cd107c0c92434033583e7001432083578469188230f40740d1c2e1e6148c25984319fc60ec6ee8d02197a5d8477e12a71dda597801f0bca1e06005cc1514dd3052006089712cd⟩,
⟨232,0x3593a6fcdd092c2020b005402000d40570288120050020,49,0x47007ce2618868069e218e2a5ca57079c1db6534076b15db25385460b2a96541d6003a0c1614dd3054572495398102f7060a47818eed1dd43bf000c001703065978b6718523096344489712cd1a0400f8abc8bca1cde3424c218cbd⟩,
⟨387,0x1ac9d37892c2000da06c034019a0c906002c015008704001e40ae020,34,0x59d0d0c1594537876b0edb1c3a1af868798672c4e405c7a6904f1ebe5978b9a9852309644b8966983b1bba00f8abc8e6f1a12610c68e0d0219fc54a4ae48d11⟩,
⟨1050,0x34de10007883601920c405802a013609904301840a2028,10,0x1f390d008dc42f8bfe17b81df860ecabc8cbd⟩,
⟨387,0x1ac9d37e6e849610006d036019a0c905802a010007902b8144050020,19,0x4020203846e0306405c20d15292cbc4b34c1d8d02007c55e47378d09308632f4ae48d11⟩,
⟨387,0x6b274df9ba12584001b40b005402000f20570288120050020,30,0x80d97ba1dda5ff8c008ba01db634003578c43187a060c5e3170f30a4612c89712cd3076377401f1579179439bc6849843197a34706810cfe⟩,
⟨1050,0x10007e83e81e20e806e0334160091,4,0x302a5ff4ace11f4⟩,
⟨1300,0x1ac9d2167fc49610007d03c41d00dc06683241800b0048821c1000790308160082020,34,0x7c0118f275a56b882d15a410e62b1881b1627187e19f43510e9f1650260870486aa152e2ce874c89ae16603b5820d165e1d205b38b9a974230a4612cc218a49⟩,
⟨1300,0x6b2737424b08003c41d00db06683241800b005402000f206102c0144050020,25,0x6490cba1a3c34b0986089411c0203051414921e70b6718523096610c9a112f525e24b34b010f032c062a083e51604⟩,
⟨1706,0xd64e7443e010007883a01a00cd05d02c0150028,3,0x6178a2e145b⟩,
⟨1300,0x35939ba12584001d00db06683241600a804c82000f206102b8144050020,30,0xa2a8407080c11c04c309d21dac5670c0a97fd0d544a6c28a173530a4612c7378d09308632f468e0cfe29b6581097a92f1259a58087af8f03⟩,
⟨387,0x3593a6fcdd092c2000b005402000f20570288120050020,33,0x15b018ee3b6c7c10d00080c32083578469188230f428a0f032c044bb897901831a385c3cc29184b19fc4b34c1d8ddd1a0400f8abc8bca1cde3424c218cbd⟩,
⟨1300,0x6b274de10007c83a01b40d6068032413208a,9,0x101b2f763bb4c05980d2578576cae492ac⟩,
⟨2762,0x6b274df9d108003c41b00d006683241740b0054022010e028,5,0x17ba2ffc3d243551579⟩,
⟨232,0x1ac9d37e6e84960b005402000d40570288120050020,37,0x17c92f7046547a50f8220b010186410c8408d2310461e8aca1ebe3c0cb0112ee25e45810a6d851425583ac00c180e81a2244b8966983b1a0400f8abc8bca1cde3424c218cbd⟩,
⟨2976,0x6b274de24b06d0340160099040815c090020,27,0x406cbdd0eed2ffc60046878ed61b9439f828a0bc62cbc3a40c25184b1a2244b8966983b1bba3408abc8bca1cde3424c218ee1⟩,
⟨3344,0x1ac9d4ee74737424b07d03c41d00dc05802a013208103c81840a2028,21,0x469187a101cace134c2f54605ca78129b28bc1e7076d8ed61694372c6e5165e3096610c65e8ee1⟩,
⟨232,0xd64e9bf37424b05802a00d40570288120050020,38,0xbe497b8232a3d287c11058080c32086420469188230f456512ac1d6034407af8f032c044bb897892f225ea5810a6d8ba01dc203a065e92cd3076340801f1579179439bc6849843⟩,
⟨3344,0x6b2449610105402000f206102b8140050020,21,0x79c1aa22ce876b151a2cac3b6c6808d000d6e3470b9a8cfe1cde34243598ddd2e1e6148c259843⟩,
⟨3954,0xd64e9bc49610106a832415008002b8140050020,24,0x1dd640609510c3d189e3b58b2a0eb01a2044b8966983b007c55e47378d091abe1acc6ee8d022e1e6148c259843⟩,
⟨4119,0x1babd3784001e20da06c032416009904501840be057,14,0x80d97ba1dda5ff8c00945c2abc56c06410edb19163400c1d9579⟩,
⟨3954,0x1ac9d37892c1b40d806482c015008002b8140050020,59,0x4c908c9159028963f707f08f8329144448b1390881e3a50bcc2b929d2a5a3d7c76b121f1dda5e98bb88c4f30166024c0695a4187a3aa495e155e2ab8576c28a129c1d6033f035b90171ee4357c359965e2e1e6148c25912e259a60ec6ee8d022af239bc684984324685724688803e⟩,
⟨4175,0x1ac9d3783fc1e80f106e03681b00d506482dc132087,17,0x10522c5c589c82b92a3243e5dc4bb7976d21103f747af98432cbc55e491a1297⟩,
⟨1532,0xd64e9bf37424b06d03601a20c905402040f205e02b8140050020,46,0x2fe054021342a0c8719829243c5db07770efc209e4a5ca4515900c52357caee0edb0d6a1ae85a50dcb1a383adcb879852309644b89668ddd1a04168069e0cfe24685724688803e187a5570c1d95a42abc39bc6849843⟩,
⟨1532,0xd64e9bf37424b06d02c01500570280120050020,56,0x29a05184a74938a24304b4cb13953a28ee4b3886190bd2ac8535c7ee0fe32914422078e8f5f2ffe5eecc0710f21dda5ddcbb8980b30126020c0692bc1d52576c94e0eb00bf8405c5d00ee11ee448d05e315c92cbc612c688912e259a340801f1579179439bc6849843⟩,
⟨3954,0x3593a6fcdd092c1b60c9058017c0ba057,20,0x1dac1afc319155e0b7232083358c8b309616d0c1d8d022af239bc684984325e44bb89668f03⟩,
⟨5409,0xdd5e6e849610107c83c41b60a804001840bc05d02c815c050020,28,0x78a56906420c3f07162a904c306650d3c16e454b8c4f0c641e7076d8ed62a305954b2a16a12d9c5d24c2905b42c084bd49668500⟩,
⟨2762,0x6b274df9d108003e41e20e006d83601a00c905d02c015009b044021c10006102f0174050020,9,0xc4f1dac30f40da0aca3096610cc1d9579⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨2762,0x1ac9d37e6e84960db06482c015008002b8140050020,38,0x9738ea92478490076b0f1d189e522861e95642ab82b28a90929c1d6033f069986b71ee41accb2f170f30a4612cc1d8ddd1a0455e47378d093086536cb0212f5259a3d7c781803e⟩,
⟨5409,0x33a222808003fc1fa0f106d82e81700b0054026c080028,9,0x7c4288c50d058592f42f54605ca78079c⟩,
⟨5409,0x6b273a20f1074036c1920ba05802a013609904081e40c2028,26,0xb1392f325d26054c0d17a82f4e2c2ca4c148a2ac85178a9094f025361e7076d8ed61694372c6e5165e3096610c97a8ee1⟩,
⟨3336,0x6b274de24b08003f41b60d006482c015008703c015c050020,16,0x2a263aa43ce16661a1039bc684960425ea4bc496692ac25383ac0c21803e⟩,
⟨3336,0x1ac9d37892c1b60d006482c0150087040815c050020,31,0x51348889457283e5ffcb13980a30165158a5f8edb1b9a3b58684165e309644b877092ac25383ac0a90960429b655e46810e6f1a124b34c21803e⟩,
⟨232,0x6b274df9ba12582c015006a02b8120050020,51,0x373476d8ed629364b9c8db181530345e2491e1809301060348008f1d294e5228ab212011a103d1094e12ac1d6054847708aca1ebe3c0c97912f52c084c78a6d93420bf803a0725184b1d043a40b2f12cd1bba340801f1579179439bc6849843⟩,
⟨387,0x6b274df9ba12582c015007902b8120050020,37,0x16561a062d440c1984b1a0439307270ba014ae14d0bb897bd203632f42fe15791cde3424c218f5f1ddc60a4c15182c225c4b345e50bc62c081ea42d0003e0f5429e03d400e8⟩,
⟨232,0x3593a6fcdd092c1600a802b8120050020,44,0x8d230f420481311f9c145075801830a685dc4bdc17bd1ebe406c5d00eee197a48d0c1485fc178c5724c1516043058004c3d4888910c429e0074165e1a2244b8966983b1a04168001f1579179439bc6849843⟩,
⟨109,0x3593a6f12584041fe0b005402000f206b02b8144090020,40,0x80c01b4235815a19082f18ae4982a18425810a6f182c187a26185648c4313a42d446a68ed62a345958b9a985230963444966983b1bba00f8abc8bca1cde3424c218cbd1a38340867f0e4e⟩,
⟨305,0xd3787201d00da068026410e048,3,0x406c5e30bca⟩,
⟨387,0x1ac9d4e87f02000fd07d03c41d00e006f03701a00ca06482c010e08003081600ae020,8,0x187a1abcace06bf2e1e6148c259843⟩,
⟨109,0xd64e9bf37424b05802a010007902b8144090020,49,0x40608e033e84c30c4313a4353476b01832c044bb897892f225ea04c4c0a97c42f745f2477697fd2ffc5ff0c0088d100da2034406080f1a383adc748173530a4612c67f112e259a60ec6ee8d02007c55e45e50e6f1a12610c0740cbd⟩,
⟨387,0x11406401f20f207683a01c00da06a834019a0c906002c0132087,13,0x106b22fc03a495115db1f064220bb88f4d25383d7c9561234⟩,
⟨387,0x34de24b07f03e41e40f107003681ac0d506803241800b004c821c0fe07d,35,0x56908ca0ed82b06060ca2c963d265652187ee0f831fc652f0844180030186008bef97c92f7c5dc4bdd97bc2f7052287a80f4d20361b387af957925584a7091a15db⟩,
⟨1532,0x1ac9d37e6e84960f907883681ac0c905802640c2051,57,0xc2a22b455289bd14592b3e589ca8f1314295454a4951148a187a3208238046908d6101486814d0218e5374a57182930205ff0be197b82eaa3bb47758eee1dd43bf00c18edb1dac5460b2a96542bb61450ae4965e3096610c89712cd30763774c15982d2af232f4956129c⟩,
⟨2257,0x32ec26612587381f40f107383781940c604381840a204c,8,0x2b5c46507c115a4080c30fc2380cbd⟩,
⟨2762,0x3593a9dcbb092c3920fa07c83c41d00de06e032819209904381840a204c,24,0x248052f084414a91fba5228468905a2c4e4140c21965e197a4ab094e0f5f2ee25ef4be497b82f885ee4c0617bc⟩,
⟨2762,0x1ac9d4ee5d84961c907d03e41e20e806f03701940c904c821c0c2051,11,0x3e0863c1058080c32082348c4115945f24bdc0cbd⟩,
⟨1532,0xd64e9bf37424b07c83c41ac0c905802640c2051,19,0x310461e8c821e923d285650f5f1e06580897712f125e44bd42fe12ac259a60ecabc8cbd⟩,
⟨109,0x3593a6fcdd092c1600a802b8144090020,42,0x85e105a2a62589cace12f32f745ebcc0b97fe28bc343c7af8edb1dac3c0c97892f52bac372c6e50ba01dc201b473f05fc197a5978748184a30963444966983b1bba340801f1579179439bc6849843⟩,
⟨3322,0x3593a6f12583681b00c9058026410007902b8140052020,23,0x3b5874c96561478405c680880c0d6e1fe468e0eb72e1e5cd4c29184b19fc44b89668e6f1a12610c6ee8d02⟩,
⟨387,0x1ac9d37892c1f20f106d03581a00c905802640c205d,21,0x12a21dd630f40c18c4f1db63b58a8c16552ca81450b2f184b308644b8966983b1bba55e4ae48d5f⟩,
⟨387,0x1ac9d37892c1b40d806482c015008002b8140052020,57,0x1324231856407ee0fe11f06589ca4510882a5a3c747af9111243e3bb4bd31771285e615cc05180b3012603475494bd253a595076b0c4f2b4830f4aaf155c0306576c94e0eb019f4357c359965e2e1e6148c25912e259a60ec6ee8d022af239bc684984324685724688803e⟩,
⟨1722,0x3593a6f12583681b00d1064826410207902f015c0a0020,47,0x4ec0a5593b8222658b8b139522285e4b94951921e30283bb47760efc209e5228ac80d5f2bb83b6c35a86ba1b96347075b965e2e1e6148c25912e259a377468115791a7833f891a15c91a223b84aae15a42abc39bc6849843⟩,
⟨2976,0x6b274de24b06d02c01500570280120052020,56,0x29a05184a74938a24284b4c96714772c4e54e8ab214d7218642f4a450fdc1fc63c748440f5f2ffe5eecc0710f21dda5ddcbb8980b30126020c068ea9297a576c94e0eb00d74405c5d00ee1030648d05e315c92cbc612c688912e259a340801f1579179439bc6849843⟩,
⟨3322,0x8b039c0f1074039c1bc0d006783341940c605d02c0114087,7,0x444c7c3942c23285150ad71800⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨3322,0x3593a6fcdd092c2020db068032416008804001740b2057,48,0x1cd22a90829865e2914261861f95a419f44168b1390502f885f24bde17b92f703d242dc8c3d0c64313c76d8ed62caa5950b2f174930a4612c2da112e307655e47378d0929b64bd497912f125dc4b347818d331d6033f06811843⟩,
⟨436,0x3593a6fcdd092c1b60d006482c011008002e81640ae020,26,0xc0006be2f785ef47a48c3d189e3b580da0cfa309644b8966983b1bba55e47378d0929b63c0c7b90d331d6033f06811843⟩,
⟨3322,0x1ac9d37e6e84960db06482c011008002b8140052020,31,0xe9c2dc822b0c5201f81658c82187a1018aaf155c240206d035b8f720d665a00b879852309616d09668e6f1a12610cc1d8ddd1a04580800b8f03⟩,
⟨3336,0x1ac9d37892c1b60d006482c011008704081e40ae020,30,0x85e105a2a62589cace12f32f745ebcc0b97fe28bc343c76d8ed61b963728b2f184b3076377468115791cde3424c2195d625ea4bc49668ee1⟩,
⟨1726,0x1ac9d3784001e20d806803341920ba0580228110087,6,0xc0006be2f785ef47a49579⟩,
⟨3954,0x364610007e83c41d00db06c03401980c905c026c10e078,12,0x20aa54c4bdd97ae3016602497994bd1d525998aeb0eb0⟩,
⟨4119,0xd64e9bc4960db068032416009904382040ae020,31,0x51348889457283e5ffcb13980a30165158a5f8edb1b9a3b587b906be25384ab07580d082cbc612c89712cd1a0455e47378d093086536c7af8ee1⟩,
⟨109,0x1ac9d37e6e84960b0054015c090020,57,0x181530124b9ca878eb01a4a34cc76b06b5036e027831486490b720e9c1158439087a322c03f00ab0596320861e84062abc557090090171dc233e87af801715043c0cb01160426842e8003680e82d005a68b879852309616d0966983b1bba340801f1579179439bc6849843⟩,
⟨232,0x6b2737424b07403681b00d006482c015009904382000f206102d0160042010,11,0x60b0564982a0db810187cb0f4d20103d7cb2f072a⟩,
⟨232,0x3593a6fcdd092c1d00da06802c015009904001e40c205a02c0120042010,20,0x25362b2484d182c21a01b9cc15040530525db07770efc01d02f1889712cd305660b45e5072a⟩,
⟨3322,0x6b2753ba42cff892c1f40f106e03401940c90580280132091044021c098036,15,0x4140b1397c41e125d88bb08f821f6256907ee8c3f13042618c21965e⟩,
⟨4119,0x6b2758e0fa07c03c41d00dc066830416009104001600ae037,12,0x8343b584f409d22e6a6148c258e7e3094610cb2f0e90⟩,
⟨4119,0x1ac9d37e6e84960b0054015c0a2048,53,0x18582a343e0840615a40f9430fc67d0986202e30f46208c70253610182018ac90bb2580c781960225dc4bc497912f52c0803a073f05fc0e0410bc3828cbd2cbc3a40c250cfe1a2216d089712cd307660f4c1d0d02007c55e45e50e6f1a12610c395006d⟩,
⟨232,0xd64e9bf37424b07403681a00b0054026410e0800308168090021,19,0x10cc0740ac91a381b7073f0f9625383d3480410061ebe5978748184a30862f283950bc6⟩,
⟨232,0x6b274df9ba12583681a00b005402000ae048,30,0x77d119f252e424083e109a21a01c64c1497682ed85d847770ee91df803a067f0d11225c4b346811579179439bc68498430e5401b45e3003e⟩,
⟨4442,0x19d012582400c2021,4,0x80c60a8219982c⟩,
⟨5048,0x35939d112583c41b00b0054028013209404001e40c205e02d013c09a040,16,0x269843c4a8c94f025362b2476b05431a385c3cc29184b308644b89668ddd⟩,
⟨232,0x3593a6fcdd092c1b40b005402000ae048,71,0x3e24861918f10e452a45038a0d10fc52284c30a571db017802a18edb1dac3a7cbde95c02a305954b2a176c1e3e3c787e6100a1e5a576c94e0eb0277060c88ad0f5f19163bb864115a4187a1c6036e07192abc557090080e82cbc5c3cba49852309633f82da112e259a60ec6ee8d022af22f287378d0930861ca80368bc624685724688803e⟩,
⟨5048,0x1ac9d3783c41b40d806b03401920b004c8228102061,20,0x20365ee877697fe3002517c76d8ed61b96372873f05143094612cc218e821d205978abc8ee1⟩,
⟨232,0x1ac9d37e6e84960da05802a00ae048,75,0x39a4a28875f2c6613d4707962709c2208c82d0bac0f3842f49a798012f7a54e880110f7209e4a5c4ea948a130c5640aee0edb1dac372c6e50e7e1c943f307af81ac00303bb8ad20c3d22b41c64aaf155c24024ee036d070d0e121c3c77080e824682f18ae4984a1d043a40b2f16ec30a4612c688912e259a60ec681003e2af22f287378d0930861ca80369017⟩,
⟨3322,0xd64e9bf37424b08083401600a804001e40ae048,45,0x406084633e82dc8c4f0b9032803e50d0010183b6c76b151a13ce5464b879852309639bc684984330763774395101725ea4bc497716022c063d7c781803e17943adc56485d90b684b34036960401d034706810cfe⟩,
⟨5201,0x3593a6fcdd092c2000fd06d83401920c105c02c011008002c015c0a0021,40,0x1e0c1018a1a17652eac108cace12f42f565ea0bd385b916084d302e414f00d7e5c3cc29184b225c60ec6ee95791cde3424c21872a29b64c7897a92f225e24bb8b010f030bb216d09668d02⟩,
⟨1706,0x1ac9d37e7443e010007c03c41a00cd06482e81600a804001840b0057,4,0x10182d343551579⟩,
⟨177,0x37579bacbb092c3e210006082e016009e044021c0c2021,8,0x1624d3020317ac28aa60043950017⟩,
⟨177,0x6b274df9ba12583401600a804001e40ae048,43,0x322c6500c84189e563c61e86aa016226184e90ed628a233e894d8ac91a383adcb87973530a4612c67f0e6f1a12610cc1d8ddd202e4d08a6d960425ea58082ec85b4259a34080368f5f1e0603a001f0bca⟩,
⟨1706,0x337597608e027813809003e8184042005,4,0xc92108c0db0406⟩,
⟨1023,0x34df97612583e81f20f106a03401920b00500264122087,12,0x20085db8a45176307fe3ec8bde97b21f2c11d4abc92ac⟩,
⟨3322,0x337424b06d8184042011,5,0x5b9084610702da12cd⟩,
⟨109,0xd64e9bf37424b05802a00ae048,40,0x22283e00c00907b28be475876d8ed61b96372877080b11cfc0ffc900840619f43d7c781960225ea536caeb00e80e5401b4abc8bca3094612c7410e902cbc44b89668e6f1a12610c681003e⟩,
⟨177,0x6b241500a104c824410007903081680b0040,3,0x2b248e711cc⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨232,0x1ac9d3789981e20e807003341600a0048822010e07903301840a2049,21,0x1454300006a0707976517fa392883d0e4e1f0430806410c84179e2f44c218e821d205978c1d8017⟩,
⟨4119,0xd64892c2020a804001e40c20570280124040005,5,0xd1030ba33742da0ddd⟩,
⟨4119,0x6b274de24b08082a010007902b8124040005,29,0xd011a2a1b005fe8d5930b639386100c84179e2f4480b89861d32274876b0be02e1e39bc6848ddd18102f745ef973530a4612cc218d02⟩,
⟨5201,0x3593a6f12583f41b40d005802a012208704001e40ae049,22,0x78904091a061ea43d40e4e1c9838884048e2f0bc8612c9668e6f1a12610c6810c08002e11d47ac003e⟩,
⟨210,0x6b274de24b06d03401600a8048821c10007902b8140092020,29,0x7a801a435446458b190238617435b86b619ba16d07378d09202e005c5908cfe1d20617c76b145117ba30206ee8d022e1e6148c259843⟩,
⟨177,0x3593a6f12583681a00b0054024410e08003c815c092020,38,0x6ac86c030b634047270d15184038bc64200e8179e2f44069098601623a644e9185f16423b58a288f581d205c3c67f0e6f1a12377401f0c0817ba005c5ef973530a4612cc218d02⟩,
⟨210,0xd64e9bc4960fd07403541a00b0054028410e08003c815c092020,44,0x23263e1c81a14411904522864586b10d6e443c232942f0812340cc0a87a90f50393872617fd2ff86004711080902b01790c2a95dc2e1e6148c25912e259a39bc68498433076377401f0c0817ba340880b8017⟩,
⟨232,0x1ac9cdd092c1500a104c82000f206102d0160080010,3,0x2b242048407⟩,
⟨210,0x6b274df9ba12583a01aa0d005802a014208704001e40ae020,25,0x7a91aa22c64c2e86b70d6c11940740b211dac0348748170f30a4612cc218cfe19ba16d06ee803e17ba01b46810017⟩,
⟨5409,0x3593a6f12583f41d00d005802a0140094048022010e08003c815c092020,28,0x8ca1ac4203148a30543c6cc1617710f523938c008e22101205602f2170f30a4612c7378d093086377401f0c0817ba340880b8017⟩,
⟨6238,0x6b274de24b0fd03f01b40a804802000f20570288124040005,21,0x185c17fa60b0727182a1d764b982030bd708ca4b34604098613a43b58b9a98523096610c5ee8d02⟩,
⟨6238,0xd64e9bc4960fc07403681a00b0054024010007902b8124040005,26,0x3d48d511632617435b86b630bc6038bfe186030be3b58b879852309633742da0e6f1a12610cc1d8ddd18102f746811017⟩,
⟨210,0x3593a6fcdd092c1d00da06802c015008704001e40ae020,50,0xa4506b1288211948c6944d080c443cc15142f3058340cc0a87a90f5039387260f571ec25ff4bfe0e22101254840ac05e430aa5770c2f00d22e1e6148c25912e259a39bc68498431bba30205ee8d0224685724688803e202e005c058806d⟩,
⟨177,0x1ac9d37e6e84960da06802c015008704001e40ae020,20,0x305860a8c2e04061dac11942f2011c1c5e0348058984b308633742da0ddd1a0430200368017⟩,
⟨210,0x6b274de0fd07c83c41c00da068032016009904001840ae020,13,0x180a2ffc4af00ac16542c8c3a08748165e3086576cae48d11⟩,
⟨4119,0x3593a6fce8892c1800a804001fc0fa0570288124040005,11,0x1a784c30a9717ac0610b6718523096610c6810c08⟩,
⟨5409,0x1ac907f83e41e20d806803341700b0,10,0xbff980b30ce52fcb2a96461d043a40b2f1843⟩,
⟨6236,0x67401a00cd05b82c013609904a021c038010,8,0x20d83d608b104060c2060a8204982c⟩,
⟨6236,0xd64e9bf37424b07c83541a00b0054021c10007f03e815c0a2020,31,0x3f302039518202e6170a450bd608ca4b3491a003e002e59187410e902cbc39bc684985f181018c83600d002e1e6148c25984317ba01b46ee8d02⟩,
⟨177,0xd64e9bf37424b06d03401600a804382000ae020,26,0x35b985c1a003b6ca90985f1dac034895d129c1d6002c4b879852309639bc68498431bba00f86040bdd00da3408ae48d11⟩,
⟨6236,0x1a6f12584001fe0fd07883541a00b004381840a2049,27,0x464c81a14411f0e443c972942f302a5ff4bfe180129145180ad80c402b4256646410c84196a2f3c5e8912e259a60ec60415dc⟩,
⟨6238,0x11888743fc1fc0fb06682000ff07e83e01e20da06b035419a0ba0580284136087,18,0xa429034206a53dc8c992db23424b70967144d2620443ca74942f2b42566489715dc⟩,
⟨6250,0xd64e9bf3a024b11888743fc1fc0fb06681f00da0580284132087040815c0a0049,24,0x19a61a0c2f040929bc4b347378d093076572468880171dc23b586e50edb1b9639f8c25165e1d203408c259843⟩,
⟨6238,0x8c443a1fe0fe07d833410007f83f41f00f106d03581aa0cd0580284136087,4,0x25ca6178acc95dc⟩,
⟨6250,0xd64e9bf37424b11888743fc1fc0fb06681f00da0580284132087040815c0a0049,26,0x20380cd15a661a0c2f186a259a39bc684983b2b92344400b8ee116943b586e50edb1b9639f8c25165e1d203408c259843⟩,
⟨6253,0x46221d0fe066833010007f83f41e20da06a83341740b0050026c132087,17,0xf612326421c9980f841fb84b3898814c7221e53a4a1795a12b3244b891a15dc⟩,
⟨6254,0x6b274df9d012588c443a1fc0cd06601b40d0058028013208704081e40ae049,29,0xf78070a10181b100cd032a61a061e986d30545378c1612cd3076005cc2e0edb1b963b586e5184b1dc257246888d021cde3424c219766⟩,
⟨6253,0x23110e87f033419808003fc1fa0f106d035419a0b0050026c132087,4,0x25ca61b4acc95dc⟩,
⟨6254,0x6b274df9ba12583e01d00da06802c0132087040815c092020,39,0x4d3c94d8ad330d061b4c37186a300a5ea8c0e9775302e5dbcbfe180128bc343c966983b1bba005c5a5185c1db6372c76b0dca1cfc6128b2f0e9030963b84ae48d111a0439bc6849843⟩,
⟨6250,0x6b274df9ba12587c41f00da0580284132087040815c0a0049,8,0x30d46054c0d18022eee5ff4bfe1801⟩,
⟨432,0x3593a9d0f804001fe0fd07883801a00b003c81a00c20570280124040005,20,0x32a0d8861e8e4a2b4206c0a300e821d20597804415b019042e5c0cf16df30a4612cc218bdd⟩,
⟨432,0x3593a6fcdd092c1f00da06802c0132087040815c092020,40,0x6c40654c340c3d30da6054bbb977130d45ff4bfe180103600220717986e30b83b6c76b0dcb1b9439f8b2f0e9030945b7cc29184b259a39bc6849843307637745ee8d022b92344400b8ee1⟩,
⟨6250,0x1ac9d37892c1fa0f906d03401600a8040815c092005,44,0xf8e503c3fe8b15289656b80ca8b4c2c4e30f465a8edb286858ccad0945e30ae6148c25983b1a04302075492ba1d6e4a70c06945b28b85ffcc0592bc007c576cae48d111dc259187410e902cbc39bc6849843⟩,
⟨177,0x6b274df9ba12583681a00b0054021c0ae020,39,0x322c35a8c82196a56c0c338edb1aaa373476b186a28b85ffcc0592bc2bb659180d80ee10162005c7410e902cbc5c3cc29184b1cde3424c21983b1bba00f86040bdd00da3408ae48d11⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨6254,0xd64e9bc49622c0fe07c01fa0d506802e816008003c815c092020,30,0xad08cb528c01adca268d011db6345467c91131c5e50bc68798552bb82f80b87973530a4612c89712cd1cde3424c21983b1bba30205ee8d02⟩,
⟨3344,0x3593a6fce8892c4582240fe07c01f00da06802e81600a8040015c092020,29,0xd1017ac203076d951a15da261856489d216423b58c370e7e2cbc3a40c25173530a4612c67f12cd1cde3424c21803e17ba3408ae48d11⟩,
⟨210,0x6b274df9ba12583681a00b005402000ae020,54,0x500120f291426181fe8bd708ca1adc68014d01db65954a5e12bc01a44ae8aed929c2c8c34407410e902cbc5c3cc29184b1cde3424c218ddd18102f740368d0224685724688803e1dd85db0bfe180830283bf0c080eea29ba60b0c1518291ddc02c489712cd⟩,
⟨3344,0x3757a6fce8892c4481f007883681a00ba05802a013208103c81840b4049,20,0x28c056c0ad08c82196a2f444000bfd0f382b4c76d8ed615da372c6e50b4a259a60ec6040ee1⟩,
⟨177,0x3593a6fcdd092c1b40d005802a00ae020,32,0x2578576cb230eb01a203b84069182c29ba60a8c1498082ff83bb87750efc0162612c7410e902cbc33f889712cd1cde3424c218d02007c01b4ae48d11⟩,
⟨210,0x3593a6f12584041f80f106802c015009904a021c10007903301840b4058028812406c021,38,0x8b2106c0f1a3d604c0983522b4295c56488600f985468c2d8ded10202ff49730edb0bbc35345eb8bd6196a1c0cba118520b684b34604072a002e2c847480e991dac612cc218986⟩,
⟨210,0x3593a6f12584041a00b0054025010e08003c815c092021,31,0x54686818a570f5039387260a780f542c64c2e80d213a42c8476b0be01d2033f866e85b41cde34246ee803e17ba005c5ef973530a4612cc218d02⟩,
⟨5201,0x3593a6f12583f41b40d005802a010e08003c815c092021,9,0x7a91c4420248ad05e428a234086040017⟩,
⟨6255,0x6b274de24b07e03401600a804a021c10007902b8144092021,60,0x22b441f0c2c8f831e36421c17297662ee20a98c008ba728c0065c52a0d150350298c6f68a1a17fa3928ad812e61db617786a68c8217ae2f5865a870317a23a08748165e2dbe5d0867f05b4259a39bc684983b007c3020395001717be034874c898613a43b58b9a98523096610c5ee8d02⟩,
⟨210,0x1ac9d37892c1b40d005802a010e08003c815c092021,42,0xc3394551eb030f494d915a189e340c52b87a80f5235347270e4c14f038bc3d50b1902386174c378b211dac51440690e90309633f866e85b41cde3424c21983b1bba340891a15c91a2200f83950017⟩,
⟨5201,0xd64e9bc49621d0f803f01f20f706802c010007f02b8144092021,33,0x4fe133a13847348b9b28b2383cacf94aa29523928a4509861a9a2f5865a87032e9261486040bdd2c8c3a08748165e1cde342476b184b308634006810e9f⟩,
⟨210,0x6b274df9ba12583681a00b0054021c100057,60,0x308456836e0f7822f25164b1e96272a6a30f49118c4f1abe3280a288d0029783b6c76b1764301a6004a8c16552ca85dbcbb610f21f98402895d15db2538591875800d2002e3a08748165e2e1e6148c25912e259a39bc6849843307637746040bdd00da340891a15c91a2200f839500b1⟩,
⟨5201,0x3593a6fce8892c4480f806d02e81600a8040015c092040,26,0x71107a919f03b584060edb17c054685768ac91cfc5978748184a2e6a6148c258cfe259a39bc6849843007c30205ee8d02⟩,
⟨210,0x3593a6fcdd092c1b40d005802a0100057,53,0x21a000013840c20d001dac3b6c28295182ca859a074f920f257852f095d15db25385918a28982c0dce5374c15182930105db07770eea1df803487410e902cbc6148c2583180b6844b89668e6f1a12610c6040bdd00da340891a15c91a2200f839500b1⟩,
⟨6255,0x6b274de24b06602040f205c02b8140092005,8,0x35861a061e96ec30a4612cc21983b⟩,
⟨6257,0x353a1f00a404001fe0f1076034016005802b8140092005,7,0x2e5c641019e2b6038bca30145b⟩,
⟨6253,0x6b274de24b06d03401600a004c821c10207902e015c0a0049,28,0x302a61b4bbb97712ffa5ff0c0098712b4261bc76d8ed61b963728b6f985230964b347378d09308660ec5ee8d022b9234447708017⟩,
⟨6253,0x3593a6f12583681a00b0050026410e08102e015c0a0049,14,0x7e616461d6061b47410e902cbc39bc6849843246857246888ee1⟩,
⟨177,0x1ac9d37e6e84960da06802c0150057,36,0x2578576cb230eb01a2060b0a6e982a30526020bfe0eee1dd43bf0c36870d0e0a3b84069072a0162612c7410e902cbc33f889712cd1cde3424c218d02007c01b4ae48d11⟩,
⟨210,0x37afa9dcdd03c41c00d104d82000c20570248080036005,20,0x80c0ad82dd02a40c52065461e92082b2432085d3066b19161adc35b16df2e1e0c605ee8cbd⟩,
⟨284,0x6b274de24b08082a010007902b8140092005,21,0x151a14ae340c3d507a81c9c393053c0b2416320470c2e984b19ba16d06ee8be01a0439bc6849843⟩,
⟨284,0xd64e9bf37424b08083681a20a8040015c092005,45,0x79c22b41b703fe9592240c2e5061e9223189e357c6500d001db643c8a8c16552574576c94e0eb002383b585f0170f225c30205ee92342b92344401f0cbd0e5403486ee8d02307639bc68492cd0b686148c259843⟩,
⟨2852,0x6b274de24b07c034415008002b8124042005,23,0x2e5c641019f241048188ad07a91632617473f165e1d20612867f0cdd0b6839bc6849843307637746810cbd⟩,
⟨284,0x6b274df9ba12583681a20a804382000ae049,24,0x1f985918592011c0e54034800b8e821d205978c29184b0b684b347378d09308660ec6ee8d0224685724688803e⟩,
⟨3344,0x353b9bacbb85801e20e0068826c10006102c015c04001b,10,0x61e86292b2416e8641066b19161adc35b0cbd⟩,
⟨1074,0x1ac9d37e6e84960da05802a0100057,47,0x3a7cbfb94bc2574576c94e16461904514490404320dce1c64688182c15065374c15182930103bb87750efc02383a08748165e2e1e6148c2585b4225c4b347378d09308660ec6ee85a0007c2f740368d022b92344465e80b1⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨5201,0x1bd7d3783380f206102b8140092005,13,0xb9518283930711019e172e322c64116df2de660ec6040bdd⟩,
⟨6257,0x3593a6f125834415008103c815c092005,24,0xf522024c16008830540d882030195019a61a061e92082b245144b6f9852309639bc684984330762f746810cbd⟩,
⟨6258,0x3593a6f12588904421fc0f803e41b00d5068833416009904081600ae020,35,0x512c8889627285e4a74a9a8ed6243e35546af86b519163208a3115922b2e5c3cc29184b225c4b34c1d8ddd1a0448d065e8ee12c8c3a08748165e1cde3424c2195db⟩,
⟨6259,0x1ac912587f02000fd07c83c41c00dc06d03541a20cc06402c0142099,29,0x1462289246f0b199111238c5498a17929d243e44b8966923425746028bbb980d2f5c6024be817ff30164af0b230e821d205978c2195db⟩,
⟨3425,0x1ac912587f01fa0f906d03441980b004c821c10206102b8124088020,40,0x1fba4220a4502e52b200a906420edb174c322c6b086b51abe61ccb6f970f30a4612c6ee8c0817ba32f494e12ba1f9848d0bb8980d25783b84b230e821d2059787378d093086576cae48d11⟩,
⟨3425,0x6b274df9ba12587f01f20da06882c0132087040815c092020,47,0xcec1ec805e00b40ad81520ba60cd61ad46aa8ed61ac2065461e98722d345b7cb87985230960c602da183b1bba2f746810cbd002e4ae87e6123430126028bff980b25783b84b230e821d2059787378d093086576cae48d11⟩,
⟨6258,0x1ac9d37e6e84960da05802a010e057,25,0x72a1ac23aa47e612ba2bb64a70b230eb030e2005c7410e902cbc39bc684984300da48d0ae48d11007c02c47708432⟩,
⟨6260,0x69bf3a224b11203681740b0054026410207903081680a0049,8,0x10002024569879c15da2d289668ee1⟩,
⟨177,0xd64e9bf37424b06d02c0150057,32,0x2578576cb230eb030e860b0a6e982a305260207770eea1df861c87708432197a02c4ae48e821d20597867f0d11225c4b347378d093086340801f006d⟩,
⟨1074,0x6f5f4df9d113382a01000790308168092005,5,0xa1a0f5226440b18986⟩,
⟨6258,0x6b274df9d112583e815008003c815c092005,13,0x7a9163261745eb843230a4612cc218cfe19ba16d06ee8d02⟩,
⟨6260,0x1ac9d37e74449610107c82a01000570288124040005,11,0x405c76d8ed62a3059545f0184b1cde3424c218d02⟩,
⟨6261,0xd64e9bf3a224b07c83781a00ca05d02c015009104702201000570288124040005,25,0x116420d64450bb31449300231dcc301874225c4b346ee96461d043a40b2f0e6f1a12610c65a8c0819042f44681183b⟩,
⟨6261,0x3593a6fce8e5d84960fa06f03401940ba05802a013c087040015c0a2049,51,0x403c99195f82474512481c15182caa424078d8c7f232a4464bb717c92f445e70bb317632ec241e839518751fba3d607c1148a080c32086420bd7196a11945e8912e259a60ec6810c082c8c3a08748165e1cde342494e0eb030e4005cc21803e⟩,
⟨6262,0x3757a9dcdd03e41e20e8070036c1a00b004d82000c205802b814004001b,22,0xc0a959c2ffa30f476b145c0c5218c8ad816550b72320876d866b1916340035b86b62e1e614897a92f1⟩,
⟨388,0xd64e9bf3a224b08083e415008002b8124080005,12,0x3083b6c76b15182caa2f80c258e6f1a12610c6810c08⟩,
⟨6263,0x34df9d1125830015006102d0140092040,5,0x80010482b4c3ce0c08⟩,
⟨6264,0x1ac9d37e6e84960d005802a0100057,51,0xe805cb8c8b190439a47c103c728b86160a2a987703083d602030cfa0bb21ca8c3b18752538591875818721d043a40b2f16f330a4612c67f05b41cde3424c21983b1bba00f85ee806d1a044d08a6d960425ea4bc897712cd2c04005c78180b1⟩,
⟨6265,0xd3784001fe0fd07d03c41b80d005801840a2049,11,0x5ffcc0b94602b605670ad08c82196a2f44c1d8c08⟩,
⟨6266,0x10007e83e81e20ee06e034019a0b0,5,0x17ff302e5180ace15a1⟩,
⟨6267,0x3593a6fce8892c1f40dc06802c015008103c815c092005,25,0x8810120d883d4819530d030f4c3d15b028a261e476d8ed61b963728b6f9852309639bc684984330762f746810ee1⟩,
⟨6268,0xdd5e9bf2ec0fa07883a01bc0dc068032816008704081840a2049,15,0x3b6cad80dcd18ee3b587c1041a080c320865a846517a260ec6040ee1⟩,
⟨6269,0x10007e83e81e20e806e034019a0b0,5,0x17ff302e516cace15a1⟩,
⟨6270,0x3593a9dcdd03e81e20e807003781b80d0066832816009e04e021c10206102c015c0a0020,24,0x1f0431fc0db15b02f92192464117fc0cd6322cc3386b51db635546e68ed630fa5a68b8798523096610c00b8ee1⟩,
⟨679,0x1ac9d37e74737424b07f03f41f40f907883701a00cc05d02c015009e04c82040c205a02c0140092005,41,0x14a92644511c153945b28b8531858580cd056c5ffcc0517ac2f4c101cc0b981630286064582151329e061dc5a60edb30960c602da112e259a3b84b230e821d205978c21929c032a30f4c1d9666⟩,
⟨679,0x3593a6fcdd092c1fa0f9078836c1a00cc05802a013208103081680b0049,25,0xcff25e66074c0b945e054e4d08a6d9604002e3b84c3e16461d043a40b2f0f032c044bb897892f225ea4b34c259843⟩,
⟨679,0x1ac9d37e6e84960d005802a00ae020,46,0x42033b01b816e433586b51aaa3b581538c3d30fc5a68b87985219fc16d0c1d8ddd007c2f749a1131e30f85918758187b002e58107410e902cbc61e0781960225dc4bc497912f501624b340368d021cde3424c259843⟩,
⟨679,0xd64e9bf37424b06802c0150057,48,0x7402e5c6410e691f040f1ca2e185828aa3d60203187719f41b68387872a054e61f094e16461d6061ec77098781d043a40b2f16f330a4612c67f0e6f1a12610cc1d8d02007c01b4b0212f525e44bc497712cd2c04005c78180b1⟩,
⟨1807,0xd64e9bf37424b05802a0100057,52,0x30142c30b3314ac1dac3a7c2a197f7191652286410c3d241a4820903040630ee061094e164619f4176459200d21d043a40b2f170f30a4612c67f05b41cde3424c21983b1bba168001f0bdd00da3408b0212f5259a580854100171e0602c465e82a7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨558,0x1ac9d37e6e84960cd05802a00ae020,68,0x141a5318585980a2f580cf4c3b9816302860642dc844a29142618ace1666045c08e061f8ed6010e03740ca8d5505481ad45cb8c8b056c3208ad204062b244818b2f16802dbe5c3cc29184b19fc0c602da0e6f1a1260ec6ee8bdd1a04581097a92f1259a58085410cbd1dc24a7075818710e1e005c78180b1054e01b4c21803e⟩,
⟨2045,0xdd5e9bf37424b07e83e41e20e806d834419c0cc05c02c0150081030815c092020,45,0x14ac30143a7c586187709c2616827684060b720ad831482a40d6a52284c307ca172e322cac787fd19045690b6f970f30a433f818c05b41bba30205ee960425ea4b34b011603197a3b840ca8c3d3076005c7819666⟩,
⟨2045,0x6eaf4df9ba12583f41f20f1074036c1a20cc05c02c0150081030815c092020,40,0x2f98605c63d1513078e2e5c5d6187704560a90225007e056c1a6020315a824101ff4b4016df30a433f818c05b4225c2f74b0212f525e44bc497712cd2c042a0865e8195187a60ec00b8f03⟩,
⟨558,0xd64e9bf37424b05802a00ae020,39,0x21019d80dc0b7219ac35a8d551dac1ff461e822e2d345c3cc29184b0b684b34c1d8ddd17ba340865e96461d043a40b2f0e6f1a124a7075818710e1e005c78180b1054e01b4c21803e⟩,
⟨2045,0x4001fa0fa07c83c41b80c105d02e0140040,3,0x2c10a8994f0⟩,
⟨109,0x6b274df9ba12582c0150057,43,0x4234c0d149829363b6c6e68ed60ffa3f74a45120d1eb01018c3b8cfa0db41ca8117129c1d6061c4770870f197a0a9c00b8f032c044bc497912f52c08536c058806d309633f89668e6f1a12610c681003e⟩,
⟨177,0x1babd3783f41e20e006d03541a009904382000c205802b8144090020,24,0x2b603b6ca9f90581a00359c6410c840d5e3104ac18c3d25405f24bdf17bb2f70406cb87985230762f18abc8bca⟩,
⟨177,0x6b274df9ba12583f41b40d005402000f20570288120040005,37,0x5ba023e19ac56486af223660b061e94dd30544a80c148eeb1dd83bb8058969a2e1e6148c2585b4225c4b347378d09308660ec6ee806d2b9234445e50bc6007c34706810cfe⟩,
⟨558,0x1ac9d37e7404960fc07883681aa0d006682c415009904381e40c205102400d8040005,41,0x7cc130202e43670e4e299a3080642102108d211ac52b81b6080c1a5c7b4982a0a682a10a6f182c2d345ad0c29112e259a37742d0092324683b58c259843130c5dc47a68f5f2af22f28b2f0bc6⟩,
⟨679,0x6b273a20fc06002a01000790308168060020,5,0xac90d2e612cc218d1c⟩,
⟨232,0x1ac9cdd099849622c07883a01b40d806803241820b1054026410e08003c81840b4051,10,0x23800e825cc402088d8b712cbc44b89668d1c⟩,
⟨232,0x3593a6fcdd092c1f80f106d03541a00b1054026410e08003c81840b405102400d8040005,21,0x469080c30f47b4982a045c5378c1602a701d05ef080d965e225c4b34c1d8923178c55e45e50986⟩,
⟨177,0x3593a6fcdd092c1b40d005402000f20570288120040005,28,0x54e446cc1614dd305460a47760eee01d0274876b00b12e6a6148c25912e259a39bc6849843007c248c03695c91a2234706810cfe⟩,
⟨232,0xd37892c1fa0f207403681b00d606a83401920a004c821c0c2051,28,0x26564654ac80c82190831047c18fe32b0630f4a450f2321204a80bef97c92f7c43dcbb897bb2f703d3480d8f5f225c4b34c1d8ddd⟩,
⟨232,0x3593a6fcdd092c1fa0da06802a010007902b8144090021,28,0x159260b08e8070130541c64c1497e41ddc3bf0074165e225c4b3403695c91a222f1801f1579179439bc68498431a38340867f072a⟩,
⟨558,0x6d43593a6f07883681a00a004c821c10007903a01600ae048,26,0x9d7963c1db6383c6860e9f1fc23f8c5188a3c21202950bb897bc200c3d3480d8f5f2cbc5cd4c29184b30862f18abc8bca⟩,
⟨232,0x1ac9d37e6e84960da06802a010007902b8144090021,30,0x564982c23a01b9cc15071930523bb81170e4a1d32353476b00e80e061ca8c258e821d20597889712cd1cde3424c21803e00da34706810cfe⟩,
⟨177,0xd64e9bf37424b06d034015008003c815c0a2048,43,0x34043578a3c187a2a70950068814920a9c564911b30585374c1518291dd63bb000c0017016203a068e16ce2e1e5cd4c29184b19fc44b89668e6f1a12610cc1d8ddd1a04248c03695c91a222f285e3003e⟩,
⟨232,0x11083d01e40f107403901c00da06c03541a00cd06483001700b1054026c132087,15,0x48509c412e225c647b496700e920425ddc7ee10882ee23d3491a0f5f⟩,
⟨232,0x1a6f12583f81f20f207883b81b40d606a83401800b1054026410e07f03e81840a2048,37,0x15a41900310476c1583187a03a0b17932b290c3f707f194bc21106030c0117df2f925ef8a4517712f785ee4bdc06ce1e9a406c7af92cd3076377491a0bc62af22f2894e15db⟩,
⟨177,0x6b274df9ba12583681a00a8040015c0a2048,74,0x6fa02831c121d4c72507ef2c4e484c569879c25f652a85050894262254a4a450986187a11c0234840521a00b94a68182c218e5374c1514ae30526040bdc0eed1dd63bb87750efc01d03b5876d94732a305950b2a85142bb64a7075800b11d043a40b2f16b430a4612c89712cd30763408c15982d124601b491a15c91a222f1801f1579179439bc6849843⟩,
⟨232,0x67404960f207883681b00c9058821c0c2021,5,0xf6922b4537889712cd⟩,
⟨233,0x35939ba12583c41d00da06c03401920b1054026410e08003c81840b4021,11,0x3da436e06e6159203a0804072a2cbc44b89668d1c⟩,
⟨233,0xd64e9bf37424b06d034015008704001e40ae048,47,0xa9c94d92a00c96424cac18f851f0654fc63e15b020b032086420edb0cd6322c6800d670d6e03a4be497be2f765ee080d8f5f2e1e6148c25983b1bba248c03695c91a222f1801f1579179439bc6849843016234706810cfe⟩,
⟨233,0x6b274df9ba12583681a00a804001e40ae048,33,0xa3c1a022a7035b868814921b9c564911b30585374c1518291dd83bb80748d1c2d9c5c3cb9a9852309633f889712cd1cde3424c218ddd1a04248c03680b1⟩,
⟨558,0xd64e9bc1f20e807003681b00d0064826410e08003e81840ae050,18,0x61e92a1189e357c359872a2f72401880d965e2e1e6148c25984330765724688929c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨177,0x3593a6fcdd092c1b40d005402000ae048,41,0xc3d2544313c6af86b30e32434086394ae2f703bb47758eee1df808b876b16540a28576c94e0eb001d202c4b2f170f30a4612c89712cd3076377468115c91a222f1801f1579179439bc6849843⟩,
⟨233,0x1ac9cdd092c1e20d806482c415009904a024010007903081780b4050,21,0x17702112446c94d8f5f15923bb88ad07180db81c6439506b71a385c3cc29184b308644b89668ddd⟩,
⟨177,0x1ac9d37e6e84960da05402000ae048,56,0x29d24c4076b12ce189e357ca6b8fdc0d665228844072a1e3a3d7c8790eed2eee5dc4c068ea9297a576c94e0eb001d2322c6410c3d28d651b4aaf155c240232f40589579178c2f28b2f170f30a4612c67f112e259a39bc684984330763774681006d24685724688803e⟩,
⟨233,0xd37892c2800f105882a010007903481840a2049,21,0x88f130c295c610078714c61ea83d407a91c9c22244310a781c4420246ee892318102f3c6420bd1⟩,
⟨558,0x1ac9d37892c1740b105402000f6079034015c092005,37,0x78e1592456836008601ab2614cc2d8e9916423b580a885e41d205ad0b878cfe1cde34246ee89231810340468a8bdd1bda39385ef973530a4612cc218d02306c298c2f105b4⟩,
⟨233,0x3593a6f12582c415008003c815c0a2049,32,0x7ce614c00b87de164008b82f10e4e25cc30805eb898613a603a4b5a16ce2e6a6148c258cfe0b684b347378d09308637744918465179e32105e88d02⟩,
⟨558,0x6b274de24b07e83601aa0d0066832016209904001e00ae020,30,0xa1f95b122225ffca17980a30163aa4a5e929d2b426154b2a170f30a4612c89712cd1bba3408b230e821d2059787378d092538576c7581843⟩,
⟨679,0x33a00f907883541740b104c822810e010,9,0x111123e447b4bb70406201460a8204982c⟩,
⟨558,0x6b274df9ba12583601aa0d005d02a010e08002b8144092020,47,0x4eb882e163f276e589c888959f285c56c4ad80edb202e5ffc203980a30163f30a5e9874054e44b8966923408ca32085e8983b2c8c3a08748165e1cde342494e15db1d60005c76b022e01d232d46810c0800da00f8c259843⟩,
⟨558,0x3593a6fcdd092c1b00d506802a010e08002b8144092020,32,0x21105dc47ee980d1eb05228a5e840617ae61d0a6e92e629bc08b8966923408ca3408b230e821d2059787378d09253800f8aed8eb001d201b4c218017⟩,
⟨558,0x1ac9d37e6e84960d806a8340150087040015c0a2049,32,0x54e53780c20894130c2f5876d8ed62caa2f807e6072a045c005cc25912e259a248c91a003e08ca3408b230eb001d201b47410e902cbc39bc6849843⟩,
⟨233,0x3593a6fcdd092c1b40d005402000ae051,26,0x88891f223da537420298291ddc3ba811712ba1d6003a4232912e259a39bc68498431a0400f8c15982d00da572468880b1⟩,
⟨558,0x6b274de24b05882a010007902b8140092005,29,0x9860d62223c3740a570f0e298c3d507a80f523938444886214f02c64c2e96ce2e1e6148c258cdd0b6839bc68498431bba248c5ee8d02⟩,
⟨558,0x3593a6fcdd092c15008003c815c0a0049,33,0x2f80e9a1ea43440a490dce2c80564911b30585374c1518291dd8006000b822e2d685b38c29184b19fc0c602da112e259a39bc6849843124601b45ee8d02⟩,
⟨1793,0x6b274df9ba12583e41b40d004c821c1000570280124060020,45,0x15a1187a3b58ad886290c645ffc1ec980b1f9856c0a5f965519043b6c3358c8b1a0061ac35986b72e1e6148c2583180b6860ec6ee8d3c19fc48d0ae48d1117ba3408b230e821d2059787378d0930864a7095d0017⟩,
⟨1807,0x37af9ba133092c3f40fe07e03c41b40ba05882a00ec05e02c015c0a004c024811004201c,17,0x4060f7c16e82fd82b605ba13a415204e1172e321061f94d02dbe4b3418c05b4⟩,
⟨1793,0x3593a6fcdd092c1b40d0054021c100057,63,0x48509c312e225c6509c387948a295254d45ca0c3d2446313c6af8ca00b903a7c68014bc1db63b58c09980d2caa2f80bb7976d2ed843c87e6100a0e541c04b879852309616d089712cd30763774491806d24682f7468116461d043a40b2f0e6f1a124a70aed95c91a224ae8758022e01d202c4c21803e⟩,
⟨233,0x1ac9d37e6e84960da06802a0100057,40,0xd581b9c68018771db660b0a8c1668305452f4a5e182930103bb877e07012574576c94e16461d6008b8074984b1d043a40b2f112e259a39bc68498431bba340801f15c91a2234f067f00b1⟩,
⟨177,0xd64e9bf37424b06d02a0100057,25,0x14bd2bb64a7095c18081d603bb477e022e28d40470a368cbd01d202c4b2f112e259a39bc6849843007c01b4ae48d11⟩,
⟨233,0x34de24b07f83f41e40e806d03601aa0c904c821c0c2051,13,0x6ce252e5228ac80c84188230f495017bb203660ec91a0cbd⟩,
⟨233,0x1ac9d37e6e84960f106d035816209904081840a2048,35,0x44448f911ed080a11a461e94dd254060a47758eee1dd403a476d8ed61b96372873f0514197a5978748184a3096610c89712cd307660acc1695c91dc22f18abc8bca⟩,
⟨284,0x19d012583fc1fa0f207403681b00d0066032417009904a021c02200f,11,0xe9c642064b2b203f70a4510880d9c5dc47a68f5f⟩,
⟨284,0x1ac9ce8092c1fe0fd07403681b00d00660324132094048021c0c20580280134060020,22,0x31485fb0d6a0e9c1e30c842b20522894b811c011a1018c15182c2cbc5a00b8798523096610c6ee8017⟩,
⟨558,0x6b274819fd12583a01b40d8068032417009904381e40d406802c015c060029,21,0xa2d1bda275426885051302522884406ce2e6a6148c2598432468572468897711e9a3d7cb2f07f9⟩,
⟨284,0x1ac9d37e6e84960da06802e815008703c815c090020,55,0x1cc0705098119ee4a5c1170a571506101841180ab026e2b4c3ce18320238446c7b4965e2d005ad0b9a9852225c4b34491923401d201b400b8d1c19fc2d2876d8dcb2f7830f495017bb203655e47378d092b9234445e50bc6007c3b586e50d020162612cc21983b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨284,0xd64e9bf37424b06d034015008703c815c090020,42,0x6b394f80d6a51c46af94ee25ca4b9897192e402385c3cc2912cd1bba3b84074806d1a3833f876d8dcb2bb83b586e50d020162612cae48d1130345ee0c0a97b9203655e47378d0930862f185e5003e⟩,
⟨284,0x6b274df9ba12583681a00a804381e40ae048,60,0x1cc856c41b015b000b40194ad202962b20208ca45079c14a806b0800900821e403a0386872a023830f495018002ee25eecbde0f4d20365978b5a16ec30a444b8966983b124648d0ae48ee1178c55e4074806d1cde342468880171ebe00f85e50b4a1dac372876d8dcb1a0402c4c259843⟩,
⟨232,0x3593a6fcdd092c1b40a804381e40ae048,66,0x3980e0f026e41683ce10bd22363928bde9770035843c8a9d10880e3003a0386872a209e3f7494b86ba2914261864595901904569061e955e2ab8480408e15dc1db63b586e58dca16943a08748165e2d685bb0c29184b225c4b34c1d8923246857245e3157901d202c40368d021cde3424c218d11002e3d7c01f0bca⟩,
⟨232,0x1ac9d37e6e84960da054021c0ae048,51,0x5340a74963f25a64b509d51627259c430cbdd980e2eee5590a6b8fdc1fc23f8cc059808301a5228844146c28d63aa4a5e8f1d1e883f3028a15db25383ac00740f5f2cbc44b8966806d246857246888ee101622f1801f1579179439bc6849843⟩,
⟨233,0x4480f105d02c412208a,3,0x44448f911ed⟩,
⟨284,0x69bf3a224b094030015008103c8184060011,7,0xa5816588230ff22b4c3ce0b4a⟩,
⟨232,0xd64e9bf37424b06d02a00ae048,39,0x52f4aed929c1d60047020280e9223660b0a6e982a305260207760eee1dd43bf00741579178c2f28b5a1852309644b89668e6f1a12610c681003e305660b4491806d2b92344477080b1⟩,
⟨558,0xd37892c3e212808003f41e20d506682e81620a803c8124080010,12,0x305822a0c151861080c605487717fd300244b89668923⟩,
⟨1722,0xce8092c1e20ba0588100050010,5,0x40630a660a8542182c⟩,
⟨558,0x34de24b09404001fa0f107703541a00cd05d02c41500790248100020005,11,0x1f10a1f142211501ae80a88e2f2b6208b849195a1⟩,
⟨558,0x34df9ba12584a02000ff07e83c41aa0d005882a00f20610288124080005,14,0x8fc040611505374a6f022e2b60320865a846517a260ec4918c08⟩,
⟨1742,0x92c25007902480c0052005,2,0xa88809⟩,
⟨1722,0x6f5f53b9d012584001fa0f107703541a00ba05881840b00500248100050005,26,0xbff98172b6238bca7495a101104c4098a0c3d0470030405782b60866614cc1506ba150860b0b4016df063016d049195dc⟩,
⟨1793,0x6f5f4de24b08003f41e20ee06a83401740b105401e40c20580280124080005,9,0x7c4287c508845406ba30761b3849196b4⟩,
⟨558,0x6eaf4df9ba12583c41aa0d005882a0102079030815c092005,28,0x80c0ad88fc005511502ff4a6e94de0f501c0436715b028a208b876d8ed61b9637285a516b42dbe614867f03180b68248c7708bdd⟩,
⟨1793,0x43a1fc0f804001fa0f407883a01aa0d006682e816208a,6,0x887943f285e56c4acc95a1⟩,
⟨1807,0x6eaf4df9ba12588743f81f00db03e41e20e806a83401800ba05882a013208704081840a2049,40,0x12e84b84a568fdd0f0250b84c081432b600c004120edb14ae2b4c3ce0dcd16963b58380983207ea10246410cb508ca2f44b5a1852063016d089712cd3076248c60400172bb63f3091a0ee1⟩,
⟨2216,0x3757a9dce8092c43a1fc0f803e41e20e806a83401740b104c824010e081030815c0a0049,26,0x6aa86b51dac19ac38085fb187a18d40578171054e60b0b40170f30a444b89668ddd12462f7400b95db0e543f3091a0ee1⟩,
⟨1807,0x1babd37e6e84961fc07c83c41d00da06c03541a00ba05882a013208704081840ae049,42,0xa93121f263e4b50307011f0d3030f43808ed6169661dc454070f25004718b40169a30a433f889712cd307660b44918c08002e1ca87e6123430105e84bbb980d2f5c6024bff980b297a4a70aed8ee1⟩,
⟨558,0x1ac9d37e6e84960da06802a010e057,54,0x35a8bd119163208ad80edb1aaa373476b15b129dc4e2890c12e625c44b8c38797ff30166024c06872a1d5252f47e612ba2bb64a70b230eb0045c3a08748165e2e1e6148c2592cd1cde3424c21983b1bba01b491a15c91a2200f877080b117ba03a06810017⟩,
⟨1807,0xfe04001fa0f4076028413a09b,3,0x53a496992d4⟩,
⟨2216,0x11083f41e80e506c035419a094,3,0x487ca9a9599⟩,
⟨2852,0xd64e9bf34824b11087f83f819a07e83e41dc0ec06d03601aa0c005d02a014209404802040c205a0280124060005,29,0x60e023e1a6061e88a82c4e58fca7b8edb169861dcc1612db25b805c4967070f2cbc5a00b4d18523096610c89712cd30763b84aed872a⟩,
⟨2852,0x1ac9d37e6e84960da05d02a010e057,55,0x17ec051066b054e1ad4c3b8d5516963b5859212802d345c3cc29184b19fc44b89668ddd305a248c5ee8d02197a47eca35946c1d521ca87e6123430125ddcc06981a301052f494e15db2b923444a35006d1cde342495d003e1d6061c4117001701d0610c77080b1⟩,
⟨232,0xd64e9bf37424b06d02a010e057,47,0x1ad46aa866b1dac1924a77017125cc17c898712e316481ca87548fcc2574576c94e0eb030e251aca3511fb197a08b800b96802e1e6148c2585b4259a39bc68498431bba248c03692342b92344401f0ee101622f740740d02⟩,
⟨177,0x6b274df9ba1258368150057,41,0x14bd2574576c94e16461d600470202911b01d260b0a6e982a305260207760eee1dd43bf00740ee1016257247410e902cbc5ad0c29184b1a2244b89668e6f1a12610c681003e305660b4491806d⟩,
⟨232,0x1ac9cdd092c2020fd078836c1620a804001e40c205a,20,0xcca192434b068f1492176476d8ac92cac51a0b6718523096610c2da12cd12464d08b020d1c⟩,
⟨558,0xd64e90b3a20f105d02c415009104001e40c205a,10,0x406880f1ca61ef8748173530a4612cc218d1c⟩,
⟨232,0x6b2737424b07e83c41b60d006682c415008003c81840b404c,19,0x456c8b98c312f8c5d68c0b98192b385684074131e25ea4bc497712cd045c580cb0214db⟩,
⟨2761,0x1ac9d37e6e84960a804001e40ae051,28,0x1dac27480740986187a11c02348cbd2e6a6148c25983b25ea4b3468e0406045c580cb0214db00da34087378d09308633f8b0100b1⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨232,0xd64e9bf37424b05402000f2057,40,0x1d030f476b06290c6455782dc8c820cd6322c35986b719f42b24203022e179461c8b879852309616d07378d09308660ec6ee806d29b6581097a92cd2c04580c00b8f03016234706810cfe⟩,
⟨2761,0xce883c41740b104c824408003a,5,0x141114ae47c88f691d0⟩,
⟨232,0x6b274df9ba12582a00f2057,28,0x1721f1072a943e284404702030ac9169403a0b5a1852309639bc68498431a0400f8491806d29b65810b0116031504005c78180b1⟩,
⟨284,0xdd5e7473740f9078836c1740b1054026c132091040018407401b,18,0xa759654153e1a3834405d90ff0606456487be21dc4740b671852225c248c97a92f1⟩,
⟨2762,0x6b274df97612583e81f20f106f037019409904381840a2011,15,0x3d2856512ac1ebe32085e5046b08ca32f4c1d96461d043a40b2f1843⟩,
⟨2852,0x6c8c1fa0f1074036c1a00c904d826410e078,10,0xace0ea91ee44ab097a92f125385950b330eb0⟩,
⟨3319,0x37af9ba070027813809004001840ae05002480c0040005,7,0x19ac32486b702e22f74b40170f⟩,
⟨3945,0x6c8c1fa0f1074036c1920b104d826410e078,9,0x12f428d63aa459216662ca84a709560eb0⟩,
⟨284,0x6b274df9ba12582a0100057,60,0x18f04160be48c822f700e9c7a4955c0b7230f40510c4f1dac3da49560f5f179433dc1e3808c0d662b2867d040602385a00b4d170f30a4612c2da183b1bba340801f092300da4d08a6d931e2c084bd497912f125dc4b34b010a82002e3c0c05896461d6003a07410e902cbc39bc6849843⟩,
⟨3954,0x1b23d37e7441e20e806d82e81620a804d826412208704081e00c203a,11,0x3b585920b4b30e02b243df11fb2d686148c258017⟩,
⟨4104,0x3647a6fcdd65d82000fd07883a01b60d0058827813809b04c824010e078030814004001b,26,0xbe30c31302e0e14ace15a1045a30f432482b60d3005c45e50f692d006148c258318225c60ec49192f525e24bb800b8406⟩,
⟨4104,0xd64e9bf37424b06d834016209904802040f0057,52,0x2f98602c63f94bf2b6034cc64106b5074e19ac2dc8edb014435546e68ed620105a68b8785b4307637749a1131e2c8c3a08748165e25383b841e3808c15943ac097712f125e44bd49668e6f1a125a00c29184b3086248c67d04062c04340800b8f03⟩,
⟨4119,0xd4ee6eb2ec110078834413c09c04802280c2049018008001e005,8,0x190456481d38c3d0c921a600b88406⟩,
⟨109,0x3593a6fcdd092c150057,50,0x2dc83a70144320876b155e1ed22f2880b900801182b2867d04061ee40470b230eb001d0005c5410f032c044bb897892f225ea581098f14db268402c4491806d1d043a40b2f16802d346148c2585b4225c4b347378d09308660ec681003e⟩,
⟨177,0x69bc4961980a404001fa0f106d03541820ba050026410e0680308160080029,11,0xb74c3292a4178c61847e48b0424684a6ca780017⟩,
⟨177,0x6c8f4df9bb12584001fe0fd07883681aa0ba05802640f206102c015c080029,38,0x6fc8a2d272227548a8143412fe444ca4c144622b82c2cc3097ab30305d60bbb17752506473094000b11dd45db857696df2e6a6148c25912e259a60c43fc88231cb24a6ca780b11⟩,
⟨177,0x3647a6fcdd892c1e20da06a82c015009903c81840b0057,26,0x9c2121d242a5ea0bd48af625cc4b88a1380b1259a1f2491a0ee12bb83b6c6e5929b29e02c445a50d361dac062c67f184b⟩,
⟨232,0xd3784001fa0fa07a03c81d00da06c03401920bc05c02c81580a804c8250110087,7,0x4e1c90e92182f785ee47a6901b⟩,
⟨177,0x6b274de24b06d02a00f2057,64,0x1bda28b43980780130c55900740144026e0060777040525f04b982f9130e25c455e453182cb05ca2f185e51854052c1f78a1f142223f051a449180b129e04a6c58895dc16943b8476b08230ff234d80c58d1c2cbc5ad0b9a9852309633f82da112e259a39bc68498431a0439643e4806d24685724688803e⟩,
⟨113,0x1ac9d37892c1fa0da05802a0100057,36,0x197a14500c180710e54005c58890f21dda615cc068ea925785950c29184b225c4b3473787c9246838c0748165e1cb201b4684929c2bb6572468892ba1d6002c4c21803e⟩,
⟨232,0x1ac9d37e6ec1f80f907883a01b40d60680324150099045021c10001b,10,0x2ec072a2a30401828a165e3096610c94e12ba⟩,
⟨284,0x3593a6f12583681a00b0054021c100057,53,0x144e1cc8239439f0e07032e17800bd830013ac26185eb0d001db65484c32880005ba2f744120bca01d05b7cba4985219fc0c602da112e259a39bc6810e301d20597872c8d092538576cae48d1125743ac0058803e1dac01c4c259843026e005c3e4806d⟩,
⟨387,0x6b274de24b06d02e81600a804382000ae048,50,0x448098611ca3b602f00b111db63a7ca8c165519163c7c7e58c822b481ca8aaf155c1ebe2e805e516ce2e9261482da12cd1cde60ec68107c9246838c0748165e1cb201b468495db2b92344495d0eb0016200f876b00713096610c65e811c⟩,
⟨387,0x3593a6f12583681740b0054021c100057,10,0x3ff880617ba060c65e811c1a0439643e4806d⟩,
⟨2762,0x1ac9cdd892c4380fc07c83a01b40a804c82000c2057,44,0x506383c3a514aa110025fc44c089005ca239484485e00e541fe054b8d000bb02c4476d8e9f2a305954a5e12bc30105db0b5a16ce2e9261482da0e6f1a1260c43e492342538576cae48d1125743b58c259843⟩,
⟨387,0x1ac9d37892c1b40b005402000ae048,36,0x1622546044a0fcb130c1ca8a6b8ba012082f28c258e6f0f9248d0aed95c91a22060c65e811c1dd02b280388e301d20597872c8d091d6002c4c21806d007c340889712cd⟩,
⟨113,0xd64e9bc4960da05802a0100057,23,0x1ffc4030bdd030632f408e0ee8159401c489712cd1a0400f83e48eb01c6002c4748165e308639640368d09⟩,
⟨284,0xd64e9bc4960da06802c0150057,42,0x76d95211b9a619476b02dd17ba2090c35013127705b7cc29184b1cde34083e4929c25745eecc0580171dda603495e0ee100e238c0748165e1cb201b4684803e2bb63ac005898432b92344489712cd⟩,
⟨387,0xd37892c0d406102d0140092029,2,0x4030800⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨113,0x6b274de24b06d02c0150057,31,0x60c5d00cbd02381ca8879180d25783b840388cfe225c4b3468107c9246838c0748165e1cb201b4684929c2bb6572468892ba1d6002c4c21803e⟩,
⟨232,0xd64e9bf3760f907883a01b40d60680324150099045021c10001b,3,0x595028a00e8⟩,
⟨232,0x1ac9d37892c1b40c9054021c100057,51,0x1c3c76b12ce189e535c7ee06b32eee5228844072a301a30f478e8f441f983aa495e155c28d651b465e80e81ebe5c3cc29184b0b6844b89668e6f3076377468112341c603a40b2f0e5900da342494e15db2b92344495d0eb00162610c01f0071⟩,
⟨232,0xd64e9bc4960da054021c100057,41,0x12e622282f5ca1f1422294626180c20b1103060c44180014d179403a000b96b430a4612c67f03180b6844b89668e6f1a0460b83e48e301d20597872c806d1a124ae875800b1308600f84918071⟩,
⟨232,0x6b274de24b06d02a0100057,22,0xb2a12bc1594602077e00e8259a39bc681003e1c603a40b2f0e5900da3424aed8eb00162610cae48d11⟩,
⟨284,0x3593a6fcdd87f02000f907883a01b40d5058826c132048,40,0x112658fc588870f2754589c94012ce2186535c7ee0fe11fc625fca45108828d851ac78e8f5f02622f28b2f184b3086248cc0417712eee3bb4879180d225c4ae894e12342f76602c95e15db⟩,
⟨113,0x3593a6f1258368150057,49,0x12e625002f5c5888986029a0bf80c188061810047000b90f21dda5ddcc068ea925783b84074092300e24ae8aed929c1c603ac005892342b92597874816b430a4612c67f0d11063016d089712cd1cde3424c218d02007c39643e4806d⟩,
⟨177,0xdd5e9bf37624b07e03e81f20f106a03401920c005802a013c09c04c821c100061,8,0x7fe101839506e4085a176058885b4⟩,
⟨232,0x3593a9d12584001f40f907403601a00cc064822010e04e,10,0xc0614a62f7852287a5158f19043210c21965e⟩,
⟨177,0x3593a6f12583401920b0054021c100057,45,0xfe321824240806872a0d6631040740c4f187a1af87a2151801623b58592170f30a4612c8970e6f30763774aeb134229b64c7897a8071259a38c0748165e1cb2342494e0f5f255800f87580d3600da340867f1843⟩,
⟨232,0x6eaf37610107c83c415008002f015c06e01b,12,0x11ca22502f009d616223b5876d95182ca85954ba49852⟩,
⟨177,0x1ac9d37892c1920b0054021c100057,48,0x189e3b5835994ea1d521ca891e1240211c3c740740fdd191652284c30c82187a5590aaf155c197a02c49560f5f2e1e6148c2585b41cde60ec6ee92f525e201c49668e301d20597872c8d0925383ac069b006d1a0433f8c21803e⟩,
⟨177,0xd64e9bc4960b0054021c100057,60,0x27564170ad714a90f025ff07078e0904f26180c3a015602f61fbc394948a130c3208c3a8bd717a232f4c32818305ba2f744120bca01625ad0b6f9852309639bcc1d8ddd305c60c49a114db263c4bd497912ee00e24b347580e301a6c340867f0e902cbc610c72c8d09026e005c3e4806d⟩,
⟨232,0x37579bb08083f01f20f105d02c415009e04e02000c201b,18,0x4398a6323e422002ee040611381b903fc042d0bb02c4476d95182caa60bc3e48923⟩,
⟨284,0xdd5e6ec3300fc07c83c41d00d806002e81620a804f027013208a04382000c201b,11,0x60280749007080c1ca8372042d0bb02c4494e00e8⟩,
⟨388,0x19bb07883041740b1,5,0x185414c650f8a111469⟩,
⟨177,0x6b274de24b054021c100057,37,0xf44023803a07b492ac116205345888184124602c400b96b430a4612c2da112e259a39bc3e4934229b64c780388e301d20597872c8d0925383ac069b006d1a0433f8c21803e⟩,
⟨232,0x1babcdd84041f20f1054020004001b,3,0x1760a8c1654⟩,
⟨284,0xcdd87f028010007e83e81f20dc0540200074020,8,0xd101fe04728b11153e544ca7587c9⟩,
⟨1023,0x35921f80fb07c02000fa07c83c41d00d60648304160099,11,0x5148b1e948a290c5298a5f929e2558610cb2f129c⟩,
⟨1300,0x6b274de24b05802a0100057,51,0x618065e985f03062f745e503ff2e1e3444c1d803e0f9238c0748165e1cb25ff0c0418031dd23b582ec011c01d039bc6848a7e30283bf07580d3619fc4bc497a96ce30a401b439498291ddc02c489712cd26844c780388ddd1a0416d0c259843⟩,
⟨177,0x3593a6f12582a0100057,34,0xa3485140bb004700740a6314fc1ca4c1498141ddc3bf00588eb01a6c5b38c29184b19fc16d08970e6f1a12610c6ee8d0200da4d08a6d931e25ea4bc403892cd⟩,
⟨232,0x36479bb07f830417e07903401600ae029,14,0x3f68e0a127c28d84ea897f29302b18b60973530a4612c72c87f9⟩,
⟨232,0x3593a6f12582a00f2057,36,0x2ca005cc0a8ee82f505e9c58580e829e0061094d8edb16223b586e58b4a1046062c68e184b19fc44b89668e6f1a12610c681003e1cb260c43e4806d29b601c477080b1⟩,
⟨284,0x6b242000ff07e83c41d00db06c02e0136078,11,0x33fcc0d12f330103aa4a5e92f525e459987581843⟩,
⟨357,0xd64e9bc49610007f83f41e20e806d82c013207803501840b4029,12,0x30f232f40c18bca2558047097a92f1259a4a707581843⟩,
⟨1300,0xd64e9bf37624b07e83c41d00db05802641020780308168052005,27,0x61f465e986503060b744120bca255834cc754951316222d3076d81652ccc5b7cc29184b1cb24bd497892cd1dc24a707581843⟩,
⟨1726,0x359210007f83e81f20f107403781920c105d02c013208a,14,0xa2d911c2ac85148a45149b2ffe6068c05180b301052fc956129c⟩,
⟨1300,0x6b274de24b05802a00ae005,45,0x181a29365ff0a45186717ae32f4c32818305ba2f744120bca0d7c3b6c5888dcd16963b5828a16df30a4612c67f112e1cde340801f07c929b64bd49790071259a3b840588eb01c6003a0748165e308639640368d09⟩,
⟨357,0xd64e9bf37624b0fe03f41e20e806d82c013208103c01840b4029,13,0xb4c16223b6ca8981653096396497a92f1259a3b847581843⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨357,0x3593a6f12582c0150057,44,0x17ae060ca450bca29360ffc76d8b111b9a2d2c76b01653036600cc0a18082ff83ba477e00170a28612c67f0d11225c39bc681003e0f924bd49790071259a3b840588eb01c6003a0748165e308639640368d09⟩,
⟨62,0x1ac9d37892c150057,37,0x29605ba20905e512ac02383b6c76b07f816982d2c58881841246059494e0e301d6003a077080b129b601c43e48e5900da00f8b2f0e902d686148c2592cd1cde3424c218d02⟩,
⟨109,0x6b243900f407883b01b40d506803241740b805802a4114087,10,0x82d16272178440ca9c8f71280a5978c218f62⟩,
⟨113,0x36a1ac9d37e6e84960fe07d83d01d80da06482e016009804382000b0057,21,0x7160d7a480403694d130265ef4882984b225c39bc684984330763774681003e2b92344497312cd⟩,
⟨177,0x36a1b23d4ee6e84960f407883b01d00d506482e41600a904c021c10007903b01840b0057,19,0x1c5835e920120845ee4bc8937b2a5a37e4703148a14784f749cb0a542e6a6148c258ddd⟩,
⟨232,0xd6487f03900fd07d03c41d80da06a83401920b805802a4136087,9,0x12e329c601b481e912e280a5978c2195dc⟩,
⟨357,0x66e8496160078834419209804001840bc058,5,0x7160d6e480465e8ddd⟩,
⟨113,0xda86b274df9ba12583f81fa0ec06d032416009804382000f2057,28,0x1d06064bde8071220a02c489712cd3076501401f165e2bb857246888d0c02ca340076d8d1c19fc34087378d092e1e6148c259843⟩,
⟨177,0x6b274df9ba12583b01a00b004c02180f2057,32,0x5ca088c2b80ee30a7a1c6ca2c98292f165ff0bc80eed1ddc3ba477e168d30a4612c18c05b4225c4b34a02803e2cbc39bc68498431a38340867f182d⟩,
⟨177,0xd64e9bf37424b08083f41b40b004c02000f2057,27,0x35807270e4c1c9401c405881651a18340076d8bca2c9659585f00e821d205978b87974930a4612c7378d09308634706810cfe⟩,
⟨232,0x6d43593a6fcdd092c1b40c9058026010e08003f81f40f2057,38,0xb13905a152042f003695392baa5ef429d903d220a15c052a0a47147805946860d002e1e5cd4c29184b225c4b34c1d94052cbc39bc68498431a38340867f15c91a223a647b1003e⟩,
⟨387,0x36a1ac9d37892c1b40d006482e016008704001f40b0057,33,0x10500a86322cac38c822c4e416082d10bc2a724bbcbe417c22f7a40f4882970f30a4612c89712cd3076377468114052cbc39bc68498432b9234447b1003e⟩,
⟨733,0x6d436460f107703a01920b0054822810e08003c81d00b0038,10,0x81811002066383c74f8a3114785cd4c29184b⟩,
⟨1300,0x1babd4ee6e84cc24b078834419209804001840b0057,4,0xe2c1af49008ddd⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<98 then (if page<49 then (if page<24 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then 0x8000fc01e803c007600e801c8038006e00d801a8034006600c80188030005e00b8016802c005600a80148028004e00980128024004600880108020003e007800e801c0036006800c8018002e005800a8014002600480088010001e0038006800c001600280048008000e00180028004000600080008000 else (if page<2 then 0xfa01f003d807a00f201e003b807600ea01d0039807200e001bc037006c00d601a8034806800ce61a4c35806600ca0190031806200c2018002f805e00ba017002d805a30ca618802c805800ae015802a805400a601480288050009e0138026804c00960128024905e0090011c02300450088010c0210041 else 0x17c02f405e00bb017402e405c00b7016c02d405a00b3016402c005780ae015a02b005580aa015202a005380a6014a029005180a20142028004f809e013a027004d809a0132026004b8096012a0250049809201220240047808e011a0230045808a011202200438086010a021004180820102020003f807e)) else (if page<4 then 0x20003fc07f00fd01f803ec07d00f901f003dc07b00f501e803cc07900f101e003bc07700ed01d803ac075185601ce039807280e401c6038807080e001be037806e80dc01b6036806c80d801ae035806a80d401a6034406800cf019c033406600cb0194032406400c7018c031406200c30184030406000bf else (if page<5 then 0x27a04f009d813a027204e009b8136026a04d009981320d5404c0c36012f025c04b4096012b025204a067b8127024c0494092012302440484090011f023c047458c80d20236046808c8118022e045808a8114022604480888110021e0438086810c021604280848108020e0418082810402063e2c0810101 else 0x30206000bf817e02fa05f00bd817a02f205e00bb817602ea05d00b9817102e005bc0b7016d02d805ac0b5016902d0059c0b3016402c605880b0816002be05780ae815c02b605640ab815602aa05500a986ce02a205400a7814e029a05300a5814a029205200a386ba028a05100a181420282050009f813e))) else (if page<9 then (if page<7 then 0x38006fc0df01bd037806ec0dd01b90370616c0db81b6036a06cc0d901b1035e06b80d681ac035606a80d481a8034e069821901a50348068c0d101a10bc861a0a28986f0340067c0cf019d0338066c0cd01990330065c0cb01950328064c0c901910320063c0c7018d031806280c48188030e06180c28182 else (if page<8 then 0x40007fc0ff01fd03f807ec0fd01f903f007dc0fb01f503e807cc0f901f103e007bc0f701ed03d807ac0f501e903d0079c0f301e503c8078c0f101e103c0077c0ef01dd03b8076c0ed01d903b0075c0eb01d503a8074c0e901d103a0073c0e701cd0398072c0e501c90390071c0e301c50388070c0e101c1 else 0x482090011f823e047a08f011d823a047208e011b8236046a08d01198232046208c0117822d045808ac11502290450089c11302250448088c11102210440087c10f021d0438086c10d02190430085c10b02150428084c10902110420083c107020d0418082c10502090410081c10302050408080c1010201)) else (if page<10 then 0x5020a0013f827e04fa09f013d827a04f209e013b827604ea09d0139827204e209c0137826e04da09b0135826a04d209a0133826604ca0990131826204c2098012f825e04ba097012d825a04b2096012b825604aa0950129825204a20940127824e049a0930125824a049209201238246048a09101218242 else (if page<11 then 0x5840b0416002bf057c0af415e02bb05740ae415c02b7056c0ad415a02b305640ac415802af055c0ab415602ab05540aa415402a6054a0a9015182a205420a8014f829e053a0a7014d829a05320a6014b8296052a0a50149829205220a40147828e051a0a30145828a05120a201438286050a0a101418282 else 0x6060c08180830005fe0bf817e82fc05f60be817c82f805ee0bd817a82f405e60bc8178867905e00bbc17702ed05d80bac17502e905d00b9c17302e505c80b8c17102e105c00b7c16f02dc05b60b6816c82d805ae0b5816a82d305a40b4416802cf059c0b3416602cb05940b2416402c7058c0b1416202c3)))) else (if page<18 then (if page<15 then (if page<13 then 0x6860d081a08340067e0cf819e833c06760ce819c8338066e0cd819a833406660cc81988330065e0cb8196832c06560ca81948328064e0c98192832406460c881908320063e0c7818e831c06360c6818c8318062e0c5818a831406260c481888310061e0c38186830c06160c281848308060e0c181828304 else (if page<14 then 0x7060e081c0838006fe0df81be837c06f60de81bc837806ee0dd81ba837406e60dc81b8837006de0db81b6836c06d60da81b4836806ce0d981b2836406c60d881b0836006be0d781ae835c06b60d681ac835806ae0d581aa835406a60d481a88350069e0d381a6834c06960d281a48348068e0d181a28344 else 0x7860f081e083c0077e0ef81de83bc07760ee81dc83b8076e0ed81da83b407660ec81d883b0075e0eb81d683ac07560ea81d483a8074e0e981d283a407460e881d083a0073e0e781ce839c07360e681cc8398072e0e581ca839407260e481c88390071e0e381c6838c07160e281c48388070e0e181c28384)) else (if page<16 then 0x804100420002a707fc0ff41fe03fb07f40fe41fc03f707ec0fd41fa03f307e40fc41f803ef07dc0fb41f603eb07d40fa41f403e707cc0f941f203e307c40f841f003df07bc0f741ee03db07b40f641ec03d707ac0f541ea03d307a40f441e803cf079c0f341e603cb07940f24bfb83c8078e0f181e283c4 else (if page<17 then 0x88611082208440087e10f821e843c087610e821c8438086e10d821a8434086633e82188430085e10b8216842c085610a82148428084e10982128424084610882108420083e107820e841c0836106420c0417082c105420a041308241044208040f081c1034206040b081410242040407080c10142020403 else 0x9061208240848008fe11f823e847c08f611e823c847808ee11d823a847408e611c8238847008de11b8236846c08d611a8234846808ce1198232846408c61188230846008be117822e845c08b6116822c845808ae115822a845408a611482288450089e1138226844c089611282248448088e11182228444))) else (if page<21 then (if page<19 then 0x986130826084c0097e12f825e84bc097612e825c84b8096e12d825a84b4096612c825884b0095e12b825684ac095612a825484a8094e129825284a40946128825084a0093e127824e849c0936126824c8498092e125824a8494092612482488490091e1238246848c091612282448488090e12182428484 else (if page<20 then 0xa061408280850009fe13f827e84fc09f613e827c84f809ee13d827a84f409e613c827884f009de13b827684ec09d613a827484e809ce139827284e409c6138827084e009be137826e84dc09b6136826c84d809ae135826a84d409a6134826884d0099e133826684cc0996132826484c8098e131826284c4 else 0xa8415042a0053f0a7c14f429e053b0a7414e429c05370a6c14d429a05330a6414c4298052f0a5c14b4296052b0a5414a429405270a4c619829285240a46148829085200a3e1478686851d0a38146c28d05190a30145c28b051530c6144828885100a1e1438286850c0a16142828485080a0e14182828504)) else (if page<22 then 0xb06160809505810b0015fc2bf057d0af815ec2bd05790af015dc2bb05750ae815cc2b905710ae015bc2b7056d0ad815ac2b505690ad0159c2b305650ac8158c2b105610ac0157c2af055d0ab8156c2ad05590ab0155c2aa85540aa615482a885500a9e15382a6854c0a9615282a485480a8e15182a28544 else (if page<23 then 0xb8617082e085c00b7e16f82de85bc0b7616e82dc85b80b6e16d82da85b40b6616c82d885b00b5e16b82d685ac0b5616a82d485a80b4e16982d285a40b4616882d085a00b3e16782ce859c0b3616682cc85980b2e16582ca85940b2616482c885900b1e16382c6858c0b1616282c485880b0e16182c28584 else 0xc06180830086000bfe17f82fe85fb0bf417e42fc05f70bec17d42fa05f30be417c42f805ef0bdc17b42f605eb0bd417a42f405e70bcc17942f185e20bc217802ef85de0bba17702ed85da0bb217602eb8d1030ec17582ea85d40ba617482e885d00b9e17382e685cc0b9617282e485c80b8e17182e285c4))))) else (if page<36 then (if page<30 then (if page<27 then (if page<25 then 0xc86190832086400c7e18f831e863c0c7618e831c86380c6e18d831a86340c6618c831886300c5e18b8316862c0c5618a831486280c4e189831286240c46188831086200c3e187830e861c0c36186830c86180c2e185830a86140c26184830886100c1e1838306860c0c16182830486080c0e18183028604 else (if page<26 then 0xd081a0c34106810d0019fc33f067d0cf819ec33d06780cee19d833a86740ce619c833886700cde19b8336866c0cd619a833486680cce199833286640cc6198833086600cbe197832e865c0cb6196832c86580cae195832a86540ca6194832886500c9e1938326864c0c96192832486480c8e19183228644 else 0x30aa05600ad0d0f03681af435e06bb0d721ae035b86b60d6a1ad035986b20d621ac035786ae1ac206c0c3718600d5a1ab035586a90d501a9c35306a50d481a8c35106a10d401a7c34f069d0d381a6c34d06990d301a5c34b06950d281a4c34906910d201a3c347068d0d181a2c34506890d101a1c3430685)) else (if page<28 then 0xdfa1bf037d86fa0df21be037b86f60dea1bd037986f20de21bc037786ee0dda1bb037586ea0dd21ba037386e60dca1b9037186e20dc21b8036f86de0dba1b7036d81720db41b6436c06d70dac1b5436a06d30da41b4436806cf0d9a1b3036586ca0d921b2036386c60d8a1b10361985f0d821b000a90d08 else (if page<29 then 0xe7c1cf439e073b0e741ce439c07370e6c1cd439a07330e641cc4398072f0e5c1cb4396072b0e541ca439407270e4c1c9439207230e441c84390071f0e3c1c7438e071b0a261c688ad07190e301c5c38b07150e281c4838887100e1c1c34386070b0e141c2438407070e0c1c1438207030e041c0037f86fe else 0xefc1df43be077b0ef41de43bc07770eec1dd43ba07730ee41dc43b8076f0edc1db43b6076b0ed41da43b407670ecc1d943b207630ec41d843b0075f0ebc1d743ae075b0eb41d643ac07570eac1d543aa07530ea41d443a8074f0e9c1d343a6074b0e941d243a407470e8c1d143a207430e841d043a0073f))) else (if page<33 then (if page<31 then 0xf7a1ef03dd87ba0f721ee03db87b60f6a1ed03d987b20f621ec03d787ae0f5a1eb03d587aa0f521ea03d387a60f4a1e903d187a20f421e803cf879e0f3a1e703cd879a0f321e603cb87960f2a1e50c2987930f241e443c8078f0f1c1e343c6078b0f141e243c407870f0c1e143c207830f041e043c0077f else (if page<32 then 0xffc1ff03fd87fa0ff21fe03fb87f60fea1fd03f987f20fe21fc03f787ee0fda1fb03f587ea0fd21fa03f387e60fca1f903f187e20fc21f803ef87de0fba1f703ed87da0fb21f603eb87d60faa1f503e987d20fa21f403e787ce0f9a1f303e587ca0f921f203e387c60f8a1f103e187c20f821f003df87be else 0x107e20f841e883c107620e841c8838106e20d841a8834106620c84188830105e20b8416882c105620a84148828104e20984128824104620884108820103e207840e881c1036206840c8818102e205840a8814102620484088810101e2038406880c101620284048808100e201840288041006200840087ff)) else (if page<34 then 0x10fc21f443e087b10f421e443c087710ec21d443a087310e421c4438086f10dc21b4436086b10d421a4434086710cc2194432086310c42184430085f10bc217442e085b10b4216442c085710ac215442a085310a42144428084f109c2134426084b109421244240847108c21146870844108621084208840 else (if page<35 then 0x117e22f845e88bc117622e845c88b8116e22d845a88b4116622c845888b0115e22b845688ac115622a845488a7114c229445208a311442284450089f113c227444e089b1134226444c0897112c225444a089311242244448088f111c2234446088b111422244440887110c2214442088311042204440087f else 0x120023fc47f08fd11f823ec47d08f911f023dc47b08f511e823cc47908f111e023bc47708ed11d823ac47508e911d0239c47308e511c8238c47108e111c0237c46f08dd11b8236c46d08d911b0235c46b08d511a8234c46908d0119e233846688cc1196232846488c8118e231846288c41186230846088c0)))) else (if page<42 then (if page<39 then (if page<37 then 0x128024fc49f093d127824ec49d0939127024dc49b0935126824cc4990931126024bc497092d125824ac49509291250249c49309251248248c49109211240247c48f091d1238246c48d09191230245c48b09151228244c48909111220243c487090d1218242c48509091210241c48309051208240c4810901 else (if page<38 then 0x12fe25f84be897c12f625e84bc897812ee25d84ba897412e625c84b8897012de25b84b6896c12d625a84b4896812ce25984b2896412c625884b0896012be25784ae895c12b625684ac895812ae25584aa895412a625484a88950129e25384a6894c129625284a498591290251c4a309451288250c4a10941 else 0x137e26f84de89bc137626e84dc89b8136e26d84da89b4136626c84d889b0135e26b84d689ac135626a84d489a8134e26984d289a4134626884d089a0133e26784ce899c133626684cc8998132e26584ca8994132626484c88990131e26384c6898c131626284c48988130e26184c28984130626084c08980)) else (if page<40 then 0x13fe27f84fe89fc13f627e84fc89f813ee27d84fa89f413e627c84f889f013de27b84f689ec13d627a84f489e813ce27984f289e413c627884f089e013be27784ee89dc13b627684ec89d813ae27584ea89d413a627484e889d0139e27384e689cc139627284e489c8138e27184e289c4138627084e089c0 else (if page<41 then 0x147c28f416e8a3c147628e851c8a38146e28d851a8a34146628c85188a30145e28b85168a2c145628a85148a28144e28985128a24144628885108a20143e287850e8a1c1436286850c8a18142e285850a8a14142628485088a10141e28385068a0c141628285048a08140e28185028a04140628085008a00 else 0x14fa29f053d8a7a14f229e053b8a7614ea29d05398a7214e229c05378a6e14da29b05358a6a14d229a05338a6614ca29905318a6214c2298052f8a5e14ba297052d8a5a14b2296052b8a561592295452a0a5314a429445280a4f149c29345260a4b149429245240a47148c29145220a43148429045200a3f))) else (if page<45 then (if page<43 then 0x15782aec55d0ab915702adc55b0ab515682acc5590ab115602abc5570aad15582aac5550aa915502a9c5530aa515482a8c5510aa115402a7c54f0a9d15382a6c54d0a9915302a5c54b0a9515282a4c5490a9115202a3c5470a8d15182a2c5450a8915102a1c5430a8515082a0c5410a811500615053f8a7e else (if page<44 then 0x15f62be857c8af815ee2bd857a8af415e62bc85788af015de2bb85768aec15d62ba85748ae815ce2b985728ae420a82b8c5710ae115c02b7c56f0add15b82b6c56d11ee15b2616056c0ad715ac2b5456a0ad315a42b445680acf159c2b345660acb15902b1c5630ac515882b0c5610ac115802afc55f0abd else 0x16742ce459c0b37166c2cd459a0b3316642cc45980b2f165c2cb45960b2b16542ca45940b27164c2c945918b2216422c8058f8b1e163a2c7058d8b1a16302c5c58b0b1516282c4c5890b1116202c3c5870b0d16182c2c5850b0916102c1c5830b050ffa2c105818b0216020b50c320b0015fe2bf857e8afc)) else (if page<47 then (if page<46 then 0x16f62de85bc8b7816ee2dd85ba8b7416e62dc85b88b7016de2db85b68b6c16d62da85b48b6816ce2d985b28b6416c62d885b08b6016be2d785ae8b5c16b62d685ac8b5816ae2d585aa8b5416a62d485a88b50169e2d385a60b4b16942d245a40b47168c2d145a20b4316842d045a00b3f167c2cf459e0b3b else 0x17782eec5dd0bb917702edc5db0bb517682ecc5d90bb117602ebc5d70bad17582eac5d50ba917502e9c5d30ba517482e8c5d10ba1173e2e785ce8b9c17362e685cc8b98172e2e585ca8b9417262e485c88b90171e2e385c68b8c17162e285c48b88170e2e185c28b8417062e085c08b8016fe2df85be8b7c) else (if page<48 then 0x17f02fdc5fb0bf517e82fcc5f90bf117e02fbc5f70bed17d82fac5f50be917d02f9c5f30be517c82f8c5f10be117c02f7c5ef0bdd17b82f6c5ed0bd917b02f5cc3c985c17ac2f545ea0bd330da2f485e88bd0179e2f385e68bcc17962f285e48bc8178e2f185e28bc417862f085e08bc002622efc5df0bbd else 0x186a30d06198c32028c30c46180c2f185c30b46160c2b185430a46140c27184c30943610c24184630886108c20183e307860e8c1c1836234460d0c191830305c60b0c151828304c6090c111820303c6070c0d1818302c6050c091810301c6030c051808300c6010c0118002ffc5ff0bfd17f82fec5fd0bf9)))))) else (if page<73 then (if page<61 then (if page<55 then (if page<52 then (if page<50 then 0x18e431c46380c6f18dc31b46360c6b18d431a46340c6718cc31946320c6318c431846300c5f18bc317462e0c5b18b4316462c0c5718ac315462a0c5318a431446280c4f189c31346260c4b189431246240c47188c31146220c430a8631086208c40187e30f861e8c3c20a01c4c61d8c3a187230e061b8c36 else (if page<51 then 0x196432c46580caf195c32b46560cab195432a46540ca7194c32946520ca3194432846500c9f193c327464e0c9b1934326464c0c97192c325464a0c93192432446480c8f191c32346460c8b191432246440c87190c32146420c83190432046400c7f18fc31f463e0c7b18f431e463c0c7718ec31d463a0c73 else 0x19e233c06778cee19da33b06758cea19d233a06738ce619ca33906718ce219c2338066f8cde19ba337066d8cda19b2336066b8cd619aa33506698cd219a233406678cce199a33306658cca199233206638cc6198a33106618cc21982330065f8cbe197a32f065d8cba197232e065b8cb6196a17f065a0cb3)) else (if page<53 then 0x1a6234c06978d2e1a5a34b06958d2a1a5234a06938d261a4a34906918d221a42348068f8d1e1a3a347068d8d1a1a32346068b8d161a2a34500b28d131a24344401f00b100e203a06860d0b1a1434246838d061a0a34106818d021a021afc6800cfe19fa33f067d818319f233e028a0cf619ea33d06798cf2 else (if page<54 then 0x1ae035bc6b70d6d1ad835ac6b50d691ad0359c6b30d651ac8358c6b10d601abe35786ae8d5c1ab635686ac8d581aae35586aa8d541aa635486a88d501a9e35386a68d4c1a9635286a48d481a8e35186a28d441a8635086a08d401a7e34f869e8d3c1a7634e869c8d381a6e34d8117018b1a6a34d06998d32 else 0x1b6036bc6d70dad1b5836ac6d50da91b50369c6d30da51b48368c6d10da11b40367c6cf0d9d1b38366c6cd0d991b30365c6cb0d951b28364c6c90d911b20363c6c70d8d1b18362c6c50d891b10361c6c30d851b08360c6c10d811b0035fc6bf0d7d1af835ec6bd0d791af035dc6bb0d751ae835cc6b90d71))) else (if page<58 then (if page<56 then 0x1be037bc6f70ded1bd837ac6f50de91bd0379c6f30de51bc8378c6f10de11bc0377c6ef0ddd1bb8376c6ed0dd91bb0375c6eb0dd51ba8374c6e90dd11ba0373c6e70dcd1b98372c6e50dc91b90371c6e30dc51b88370c6e10dc11b8036fc6df0dbd1b7836ec6dd0db91b7036dc6db0db51b6836cc6d90db1 else (if page<57 then 0x1c6038bc7170e2d1c5838ac7150e291c50389c7130e251c48388c7110e211c40387c70f0e1d1c38386c70d0e191c30385c70b0e151c28384c7090e111c20383c7070e0d1c18382c7050e091c10381c7030e051c08380c7010e011c0037fc6ff0dfd1bf837ec6fd0df91bf037dc6fb0df51be837cc6f90df1 else 0x1ce039bc7370e6d1cd839ac7350e691cd0399c7330e651cc8398c7310e611cc0397c72f0e5d1cb8396c72d0e591cb0395c72b0e551ca8394c7290e511ca0393c7270e4d1c98392c7250e491c90391c7230e451c88390c7210e411c8038fc71f0e3d1c7838ec71d0e391c7038dc71b0e351c6838cc7190e31)) else (if page<59 then 0x1d5e3ab87568eac1d563aa87548ea81d4e3a987528ea402383a8c7510ea11d403a7c74f0e9d1d383a6c74d0e991d303a5c74b0e951d283a4c7490e911d203a3c7470e8d1d183a2c7450e891d103a1c7430e851d083a0c7410e811d0039fc73f0e7d1cf839ec73d0e791cf039dc73b0e751ce839cc7390e71 else (if page<60 then 0x1dde3bb87768eec1dd63ba87748ee81dce3b987728ee41dc63b887708ee01dbe3b7876e8edc1db63b6876c8ed81dae3b5876a8ed41da63b487688ed01d9e3b387668ecc1d963b287648ec81d8e3b187628ec41d863b087608ec01d7e3af875e8ebc1d763ae875c8eb81d6e3ad875a8eb41d663ac87588eb0 else 0x1e5c3cb47960f2b1e543ca47940f271e4c3c947920f231e443c847900f1f1e3c3c7478e0f1b1e343c6478c0f171e2c3c54a2a8f141e263c487888f101e1e3c387868f0c1e163c287848f081e0e3c187828f041e063c087808f001dfe3bf877e8efc1df63be877c8ef81dee3bd877a8ef41de63bc87788ef0)))) else (if page<67 then (if page<64 then (if page<62 then 0x1edc3db47b60f6b00da3da87b40f671ecc3d947b20f631ec43d847b00f5f1ebc3d747ae0f5b1eb43d647ac0f571eac3d547aa0f531ea43d447a80f4f1e9c3d347a60f4b1e943d247a40f471e8c3d147a20f431e843d047a00f3f1e7c3cf479e0f3b1e743ce479c0f371e6c3cd479a0f331e643cc47980f2f else (if page<63 then 0x1f603ebc7d70fad1f583eac7d50fa91f503e9c7d30fa51f483e8c7d10fa11f403e7c7cf0f9d1f383e6c7cd0f991f303e5c7cb0f951f283e4c7c90f911f203e3c7c70f8d1f183e287c48f881f0e3e187c28f841f063e087c08f801efe3df87be8f7c1ef63de87bc8f781eee3dd87ba8f741ee63dc47b80f6f else 0x1fe03fbc7f70fed1fd83fac7f50fe91fd03f9c7f30fe51fc83f8c7f10fe11fc03f7c7ef0fdd1fb83f6c7ed0fd91fb03f5c7eb0fd51fa83f4c7e90fd11fa03f3c7e70fcd1f983f2c7e50fc91f903f1c7e30fc51f883f0c7e10fc11f803efc7df0fbd1f783eec7dd0fb91f703edc7db0fb51f683ecc7d90fb1)) else (if page<65 then 0x206240c0817902e205a40b0815902a205240a08139026204a409081190222042408080f985e203c407480e101b2034406480c1016202a4050809901220224040807900e201a4030805900a2012401c80310052008400c801100120003ffc7ff0ffd1ff83fec7fd0ff91ff03fdc7fb0ff51fe83fcc7f90ff1 else (if page<66 then 0x20ea41d0839907220e241c0837906e20da41b0835906a20d241a0833906620ca4190831906220c2418082f905d20b8416c82d105920b0415c82b105520a64148828904e209a4130825904a209241208239046208a411082190422082410081f903e207a40f081d903a207240e081b9036206a40d08199032 else 0x216a42d085990b2216242c085790ae215a42b085590aa215242a085390a6214a429085190a22142428084f909e213a427084d909a2132426084b9096212a4250849909221224240847908e211a4230845908a211242208439086210a421084190822102420083f907e20fa41f083d907a20f241e083b9076))) else (if page<70 then (if page<68 then 0x21e843cc87910f121e043bc87700e921da43b087590ea21d243a087390e621ca439087190e221c2438086f90de21ba437086d90da21b2436086b90d621aa435086990d221a2434086790ce219a433086590ca2192432086390c6218a431086190c22182430085f90be217a42f085d90ba217242e085b90b6 else (if page<69 then 0x226444c4898112f225c44b4896112b225444a48941127224c4494892112322444484890111f223c447488e07012236446888c9118222e155888b11152228444c88911112220443c887110d2218442c88511092210441c88311052208440c8811101220043fc87f10fd21f843ec87d10f921f043dc87b10f5 else 0x22e645c88b8917022de45b88b6916c22d645a88b4916822ce45988b2916422c645888b0916022be45788ae915c22b645648ac115722ac45548aa115322a445448a8114f229c45348a6114b229445248a41147228c45148a21143228445048a0113f227c44f489e113b227444e489c1137226c44d489a1133)) else (if page<71 then 0x236646c88d891b0235e46b88d691ac235646a88d491a8234e46988d291a4234646888d091a0233e46788ce919c233646688cc9198232e46588ca9194232646488c89190231e46388c6918c231646288c49188230e46188c29184230646088c0918022fe45f88be917c22f645e88bc917822ee45d88ba9174 else (if page<72 then 0x23e610688f911f123e047bc8f691ec23d647a88f491e823ce47988f291e423c647888f091e023be47788ee91dc23b647688ec91d823ae47588ea91d423a647488e891d0239e47388e691cc239647288e491c8238e47188e291c4238647088e091c0237e46f88de91bc237646e88dc91b8236e46d88da91b4 else 0x246448c4918122f245c48b4916122b245448a491408a8244e48989129224244648889109220243e487890e921c2436486890c9218242e485890a9214242648489089210241e4838906920c241648289049208240e4818902920424064808900920023fe47f88fe91fc23f647e88fc91f823ee47d88fa91f4))))) else (if page<85 then (if page<79 then (if page<76 then (if page<74 then 0x24e449c4938126f24dc49b4936126b24d449a4934126724cc4994932126324c44984930125f24bc497492e125b24b4496492c125724ac495492a125324a44944928124f249c4934926124b249449249241247248c4914922124324844904920123f247c48f491e123b247448e491c1237246c48d491a1233 else (if page<75 then 0x25604abc95712ad25584aac95512a925504a9c95312a525484a8c95112a125404a7c94f129d25384a6c94d129925304a5c94b03ff252a4a50949929225224a40947928e251a4a30945987325144a249441287250c4a14942128325044a04940127f24fc49f493e127b24f449e493c127724ec49d493a1273 else 0x25de4bb897692ec25d64ba897492e825ce4b9897292e425c64b8897092e025be4b7896e92dc25b64b6896c92d825ae4b5896a870f25a84b4c96912d125a04b3c96712cd25984b2c96512c925904b1c96312c525884b0c96112c125804afc95f12bd25784aec95d12b925704adc95b12b525684acc95912b1)) else (if page<77 then 0x26604cbc997132d26584cac995132926504c9c993132526484c8c991132126404c7c98f131d26384c6c98d131926304c5c98b131526284c4c989131126204c3c987130d26184c2c985130926104c1c983130526084c0c981130126004bfc97f12fd25f84bec97d12f925ee4bd897a92f425e64bc897892f0 else (if page<78 then 0x26e04dbc9b7136d26d84dac9b5136926d04d9c9b3136526c84d8c9b1136126c04d7c9af135d26b84d6c9ad135926b04d5c9ab135526a84d4c9a9135126a04d3c9a7134d26984d2c9a5134926904d1c9a3134526884d0c9a1134126804cfc99f133d26784cec99d133926704cdc99b133526684ccc9991331 else 0x27604ebc9d713ad27584eac9d513a927504e9c9d313a527484e8c9d113a127404e7c9cf139d27384e6c9cd139927304e5c9cb139527284e4c9c9139127204e3c9c7138d27184e2c9c5138927104e1c9c3138527084e0c9c1138127004dfc9bf137d26f84dec9bd137926f04ddc9bb137526e84dcc9b91371))) else (if page<82 then (if page<80 then 0x27e04fbc9f713ed27d84fac9f513e927d04f9c9f313e527c84f8c9f113e127c04f7c9ef13dd27b84f6c9ed13d927b04f5c9eb13d527a84f4c9e913d127a04f3c9e713cd27984f2c9e513c927904f1c9e313c527884f0cc2b93c227824f009df93be277a4ef09dd93ba27724edc9db13b527684ecc9d913b1 else (if page<81 then 0x286050bca17142d285850aca1514292850509ca1314252848508ca1114212840507ca0f141d2838506ca0d14192830505ca0b14152828504ca0914112820503ca07140d2818502ca0514092810501ca0314052808500ca01140128004ffc9ff13fd27f84fec9fd13f927f04fdc9fb13f527e84fcc9f913f1 else 0x28d851aca35146928d0519ca33146528c80610a31946228c25180a2f945e28ba5170a2d945a28b25160a2b945630ce61e8c3e945428a65148a28144f169a5138a90944d2898512ca2514492890511ca2314452888510ca211441288050fca1f143d287850eca1d1439287050dca1b1435286850cca191431)) else (if page<83 then 0x295852aca5514a92950529ca5314a52948528ca5114a12940527ca4f149d2938526ca4d14992930525ca4b14952928524ca4914912920523ca47148d2918522ca4514892910521ca4314852908520ca411481290051fca3f147d28f851eca3d147928f051dca3b147528e851cca39147128e051bca37146d else (if page<84 then 0x29d853aca7514e929d0539ca7314e529c8538ca7114e129c0537ca6f14dd29b8536ca6d14d929b0535ca6b14d529a8534ca6914d129a0533ca6714cd2998532ca6514c92990531ca6314c52988530ca6114c1298052fca5f14bd297852eca5d14b9297052dca5b14b5296852cca5914b1296052bca5714ad else 0x2a5854aca9515292a50549ca9315252a48548ca9115202a3e5478a8e951c2a365468a8c95182a2e5458a8a95142a265448a8895102a1e5438a8698612a18542ca8515092a10541ca8315052a08540ca8115012a0053fca7f14fd29f853eca7d14f929f053dca7b14f529e853cca7914f129e053bca7714ed)))) else (if page<91 then (if page<88 then (if page<86 then 0x2ad855acab515692ad0559cab315652ac8558cab115612ac0557caaf155d2ab8556caad15592ab0555caab15552aa8554caa915512aa0553caa7154d2a98552caa515492a90551caa315452a88550caa115412a8054fca9f153d2a7854eca9d15392a7054dca9b15352a6854cca9915312a6054bca97152d else (if page<87 then 0x2b5856acad515a92b50569cad315a52b48568cad115a12b40567cacf159d2b38566cacd15992b30565cacb15952b28564cac915912b20563cac7158d2b18562cac515892b10561cac315852b08560cac115812b0055fcabf157d2af855ecabd15792af055dcabb15752ae855ccab915712ae055bcab7156d else 0x2bd857acaf515e92bd0579caf315e52bc8578caf115e12bc0577caef15dd2bb8576caed15d92bb0575caeb15d52ba8574cae915d12ba0573cae715cd2b98572cae515c92b90571cae315c52b88570cae115c12b8056fcadf15bd2b7856ecadd15b92b7056dcadb15b52b6856ccad915b12b6056bcad715ad)) else (if page<89 then 0x2c5658a8b1496282c4e5898b1296242c465888b1096202c3e5878b0e961c2c365868b0c96182c2e5858b0a96142c265848b0896102c1e33fcb07160d2c18582cb0516092c10581cb0316052c08580cb0116012c0057fcaff15fd2bf857ecafd15f92bf057dcafb15f52be857ccaf915f12be057bcaf715ed else (if page<90 then 0x2cd659a8b3496682cce5998b3296642cc65988b3096602cbe5978b2e965c2cb65968b2c96582cae5958b2a96542ca65948b2896502c9e5938b26964c2c965928b2496482c8e5918b2296442c865908b2096402c7e58f8b1e963c2c7658e8b1c96382c6e58d8b1a96342c6658c8b1896302c5e58b8b16962c else 0x2d565aa8b5496a82d4e5a98b5296a42d465a88b5096a02d3e5a78b4e969c2d365a68b4c96982d2e5a58b4a96942d265a48b4896902d1e5a38b46968c2d165a28b4496882d0e5a18b4296842d065a08b4096802cfe59f8b3e967c2cf659e8b3c96782cee59d8b3a96742ce659c8b3896702cde59b8b36966c))) else (if page<94 then (if page<92 then 0x2dd65ba8b7496e82dce5b98b7296e42dc65b88b7096e02dbe5b78b6e96dc2db65b68b6c96d82dae5b58b6a96d42da65b48b6896d02d9e5b38b6696cc2d965b28b6496c82d8e5b18b6296c42d865b08b6096c02d7e5af8b5e96bc2d765ae8b5c96b82d6e5ad8b5a96b42d665ac8b5896b02d5e5ab8b5696ac else (if page<93 then 0x2e565ca8b9497282e4e5c98b9297242e465c88b9097202e3e5c78b8e971c2e365c68b8c97182e2e5c58b8a97142e265c48b8897102e1e5c38b86970c2e165c28b8497082e0e5c18b8297042e065c08b8097002dfe5bf8b7e96fc2df65be8b7c96f82dee5bd8b7a96f42de65bc8b7896f02dde5bb8b7696ec else 0x2ed65da8bb497682ece5d98bb297642ec65d88bb097602ebe5d78bae975c2eb65d68bac97582eae5d58baa97542ea65d48ba897502e9e5d38ba6974c2e965d28ba497482e8e5d18ba297442e865d08ba097402e7e5cf8b9e973c2e765ce8b9c97382e6e5cd8b9a97342e665cc8b9897302e5e5cb8b96972c)) else (if page<96 then (if page<95 then 0x2f565ea8bd497a82f4e5e98bd297a42f465e88bd097a02f3e5e78bce979c2f365e68bcc97982f2e5e58bca97942f265e48bc897902f1e5e38bc6978c2f165e28bc497882f0e5e18bc297842f065e08bc097802efe5df8bbe977c2ef65de8bbc97782eee5dd8bba97742ee65dc8bb897702ede5db8bb6976c else 0x2fd65fa8bf497e82fce5f98bf297e42fc65f88bf097e02fbe5f78bee97dc2fb65f68bec97d82fae5f58bea97d42fa65f48be897d02f9e5f38be697cc2f965f28be497c82f8e5f18be297c42f865f08be097c02f7e5ef8bde97bc2f765ee8bdc97b82f6e5ed8bda97b42f665ec8bd897b02f5e5eb8bd697ac) else (if page<97 then 0x305860acc1518293050609cc1318253048608cc1118213040607cc0f181d3038606cc0d18193030605cc0b18153028604cc0918113020603cc07180d3018602cc0518093010601cc0318053008600cc01180130005ffcbff17fd2ff85fecbfd17f92ff05fd8bfa97f42fe65fc8bf897f02fde5fb8bf697ec else 0xc29185130a0613cc27184d3098612cc2518493090611cc2318453088610cc211841308060fcc1f183d307860ecc1d1839307060dcc1b1835306860ccc191831306060bcc17182d))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5696 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5760 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5824 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5888 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5952 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6016 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6080 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6144 : ∀ i : Fin 64, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6208 : ∀ i : Fin 38, wantedMask (6208+i.val)=outRhs (6208+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<6246) : wantedMask i=outRhs i := by
  by_cases hh49 : i<3136
  · by_cases hh24 : i<1536
    · by_cases hh12 : i<768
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
          · by_cases hh10 : i<640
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
      · by_cases hh18 : i<1152
        · by_cases hh15 : i<960
          · by_cases hh13 : i<832
            · have h := outPg768 ⟨i-768,by omega⟩
              rw [show 768+(i-768)=i by omega] at h
              exact h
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
        · by_cases hh21 : i<1344
          · by_cases hh19 : i<1216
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
          · by_cases hh22 : i<1408
            · have h := outPg1344 ⟨i-1344,by omega⟩
              rw [show 1344+(i-1344)=i by omega] at h
              exact h
            · by_cases hh23 : i<1472
              · have h := outPg1408 ⟨i-1408,by omega⟩
                rw [show 1408+(i-1408)=i by omega] at h
                exact h
              · have h := outPg1472 ⟨i-1472,by omega⟩
                rw [show 1472+(i-1472)=i by omega] at h
                exact h
    · by_cases hh36 : i<2304
      · by_cases hh30 : i<1920
        · by_cases hh27 : i<1728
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
        · by_cases hh33 : i<2112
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
      · by_cases hh42 : i<2688
        · by_cases hh39 : i<2496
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
        · by_cases hh45 : i<2880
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
  · by_cases hh73 : i<4672
    · by_cases hh61 : i<3904
      · by_cases hh55 : i<3520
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
        · by_cases hh58 : i<3712
          · by_cases hh56 : i<3584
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
      · by_cases hh67 : i<4288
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
    · by_cases hh85 : i<5440
      · by_cases hh79 : i<5056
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
      · by_cases hh91 : i<5824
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
        · by_cases hh94 : i<6016
          · by_cases hh92 : i<5888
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
          · by_cases hh96 : i<6144
            · by_cases hh95 : i<6080
              · have h := outPg6016 ⟨i-6016,by omega⟩
                rw [show 6016+(i-6016)=i by omega] at h
                exact h
              · have h := outPg6080 ⟨i-6080,by omega⟩
                rw [show 6080+(i-6080)=i by omega] at h
                exact h
            · by_cases hh97 : i<6208
              · have h := outPg6144 ⟨i-6144,by omega⟩
                rw [show 6144+(i-6144)=i by omega] at h
                exact h
              · have h := outPg6208 ⟨i-6208,by omega⟩
                rw [show 6208+(i-6208)=i by omega] at h
                exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<6227, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank38855) j)) : ∀ i<6246, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  exact U25CarryPilot.exactCore
