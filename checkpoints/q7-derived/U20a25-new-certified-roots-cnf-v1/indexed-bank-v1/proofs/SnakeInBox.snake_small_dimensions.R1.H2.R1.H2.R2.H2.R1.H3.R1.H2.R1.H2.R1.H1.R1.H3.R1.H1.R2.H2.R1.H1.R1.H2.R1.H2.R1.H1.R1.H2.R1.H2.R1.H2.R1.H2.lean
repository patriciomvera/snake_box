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
    let pair : Nat × Nat := if page<98 then (if page<49 then (if page<24 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then (0x1c0201807040302b301c02019061106022f32ff55018b100807320f090201e01807030e050203c4041c190c050230e002cb20510f0729070302e933b40c022c300f0a07020e0f0c0332dc01c0160a10010e070303c520020518031d0704042a030612040602eb3487290c1001020c08031b02a201d920010f040b080332dc01cf0220040a060302a531c304073e54031d0c07090b025b33a10401a4040c030306090236ee04350321050336f22d0803041d06030403211403091807032f8d02b449082f29081014090330f948496f09010211080302bd33d2205b39050403b1010803ad04031130050407140d0f1124060401af260a0c1a05042d33cf01800e140d2507053793010603d5010603d1010603cd010603c9010603c5010603c020020501d70821120e0510070401b55b34ed1111011307060802100f050c010e050b050804030e010205020034e8010131be018602010183010101e0100807040201f008040341050104b43284380c022806016e0c020424050103ad010503a9010503a038040321050133d001801a030102e9019e2e31e1180809372024190b0103fb2a200804020c0401d70a07070c041509012eef02ea40019104022eef03aa080f7a05021001d10f0c010209040c090101c020100f040201c0201c030905011001d70a0e10080706080101c02010080705060137a4010232c20102018501025b200183051305020402040300,525) else (if page<2 then (0x1c01030c010301f92ef702b025030c3101800704080b0103db2fb103a310542018070236eb3c031011050230a403e121120e150807021b02bb1601b119100f070332dc507f071b050530fa01b608043607090106080a03260a09080405039b0832080715030507090106010131b8374009411f2e0702318a018008391f1816070202a101a916320107100313090201b7180828040333fb42025a193018070410570a4f270a0e070433fb01b601073a050501c03807030401c0390610040336ff0107070524070f08022d33e9601f0a0e19100f090301c020180708070507013c0102039d300c032405022ed903b308670403202002021c0102300103101002020c0102380103180103080802020404020132a77c046007095007022c31ad01f001020c080f0505030c1148100f100332a75710106702110e080301872f34bb0264071110080501cf140d0305018732ff01e0030732a701de020801a708020e020806042d33d901e003071b028301ce12100107074109023286040834041739070236d7032404280503031c0c102505023484671040392f060304872f8603b240280504049d2ebc03ee100f071a0719090433df01f8081107050333a54f1329100421070201c0300f031e05022c01f92eff0404029d03040817051b224c03251c1102318a018040200404318a0180411f180503019c2f8502bb018004062eea1b02bb166a402010180902070802022a0a0903090903378a04250704032eab028b30027e4f0908100904019d0c40030d031503050900,565) else (0x36da0c35030436e605300f1c050201af08093f040331c61b213807180818080301c0270a0e040332c701af0f3a040401af1138030402a301af1237040401c02711030401c03008030401c1300707040336f22d08030418060201f0080703150502049d2ed41b02d16218031c0901370b0301c304190304019d5b30e672020c2f180f0a100b0301ef381801a807211718080433b62f091728034620080502bb01c0031d040502e933b40c022c161a0f070a0a054601dd1801a61a160208070904338c03fe15080106090f080220401f09080f11070432dc01af180f0a11060301af11200110050301c1061910010e060232d05c643e0d0502019f1c44030333af01fc0d375b200604019f300c24040337241b0a0e0c0603019f1c4103040332d001db101204041c0e1b010205033a03d61a02010c060204b52ebc1c03a90188050302eb308503bf6728050332c202e901bd022605032eef02b33d0183201f06032f8502bb01c0031d170603378a09200304180d04081d0b0603318a01e118060403338d03d8380319010408080231881f1c0445572907080201872d02a52d32a8045c350803378a010603c0042510030c06012f8502bb01af11201f060301c020100304019f2127090f0503080425110709030c03090a0133e5040801c8040201e01008073c0502380102202002021801023001031010020208010233d21c030c0d1c018f070333e5091728030185060333e50642030e7706033c0408050400,543))) else (if page<4 then (0x2d001072d02a5318a01cf0821060301b55b01f72f8502eb0188210704019f22020501b70a020501c00120030433b1018e30110405018e320f1217050336de24190a12050302ff30f9310197380504018e322f030432f004b7020504a80f0709040301e32d01f72f850494120507080201c021170106050204872f8503ea0c38050330a1028b3001804f050436f60c142404032d3488713e2e020a070c040a0236ff20180303011407012f9002f8041f14240f1a080230a302a3473907091f1138180a02318801800408131c4107032ef302951c01251907030715031b1c21200813110101b55b01f72f8502eb018146021209012eef02b35d234f08092208020601900a060107010612210a02328a5d030117010207080201db100e01020304070201c00f111f0311060101b11ac6020201b31ac50202328804018303024001023001020801020410020133cd0411076e08100202420a0201b434bd0265020c35010301230b0236da0107038c180206039b142904061e0602019c0b08042a05075b33ae1b027c0f10230204010902180e020f0385070f121c050509150a0230b50395330208200307026237070708121a02040121020f0d010201f72f8502b3206001870702019e32c51a1050050233d16122030333fe07020e040501a708020707020f070301e0100b030401e001100a0438060201d709100f0533060231863b0410018c050301a00f0918040433ef0f07120f083007022f8502b301804020050332b102b121780e0802100f11270b0231b837202069012607023192743b18040432c51b03cd0214100807191f0a0236da0c441c0c050600,601) else (if page<5 then (0x4001022d33a901f807213306022d33d901f0080724060220010232a96e0c0904020801020420020136e303090318290602038c090309031c2507020c038408020b02151e13090236da28020636fa081904060e1f07014430da7e020c131c401c09012eef02b33d43081722070302e801b52eef02ff04301b1c0505370b02319179261811082107022d01f931866f1c042c251c090230c0743b141d071809014c1b0b024330df7a064021060331850185241802021c0401170a0230a102bb01802f04052f853f02fc2609180604049d31da42020c101f0a0707190b034331d9021c1f061a0a07100a022eef02b33d43412e0603318a018040200f0503328a0e1808060c171108045c02fd31d9780f0910170a0707091b0d01318a01801f220404318a0180370a16221a070133d1611638040201bb140c24040236da250335040332a55940241b0918031809015a338f60070f090d04072e0a0202ba01e331c9110f361b1f0a0e2905160d01039538040612030315080104872eea1c03a901880502049d2eef02eb055b1f090107370a0231b8019f181804030189018734c8020606171108033001cf12120c30060201e0130c032d05022008781f040332d37128072105043384502047091728070201f92f8503ea0921050301e302a42f8502d80192200a070333c6112f0a0707031e08100609081b0204011e120233ac303817141406022f8502b301b7092f05032d33fb01b73018050333ac097603020211070301c137020436a05f210707050332c401e70a08040401f1070106040301b22317030401c12614041005022d5a33d118630b0809073a0a0332d5504f1f0139060336d707051c01370603019f3029030301b501cb318a3e126e19210714050b00,640) else (0x31ef40412536050132d458062208381e3508012eef02b35d2308382033080131b87a060859050201f92f8503b3372a050201f92f8503b3370921060201b43293441b1205025a3195202009180f30080331b87a0640040431b8220e270307050207222f170a0d0204872f8602e9406901320701038c0c090329050436f210020510038c1c09031904062d090101f730cf018010313706023192740c2f0404030c0903041806032d33a4028408384f010207180a04030c090315050407080a0f080719070204872f8503b318072216070333c6280f06220811070231f320700303049d2eef02f0431828011609082b0b01028f021d11020a0229080101805b150c030917070236da301d0328050130a502f16011013e060232f003e707181805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09030714040b0d050301e30d08072005021f01402830050332f003a641071424060331b87a06401705032eef02b33d434116060301b728081804023485120807110f060201c11e02042e33e776060417060401ef010801bd2001b608120807120e090202a301af30030402a301af11030501da071f030403050202021b060401d603050210080719080332c7605e29040432fd28580827050433f8300801a7040501c01f0811040302850804032d050403860d0102071206071108070b0231a93001873a07010624080102ba01cd2f8502cb030c03190516095009080709182312012d33f901df120e050301af1138030401c01f19030430fc0190084f11050430fc01900858040501c03008070321060101b11ab6020201b31ab520050400,597)))) else (if page<9 then (if page<7 then (0x1e0100e01090501042c040802051d04080101c02010080703060130b630024e304f0504081002120c030201de020e020d0504080210260201c60109060802010d0f0b1024020206120004872eea1c03a9019c050133d903284c0d02650701018701e132f6106c0c0b07025a33a74f05080204610801048931e1042d2f0502318601800c1304032ef1029544201807030c0d1c5c0b0102ba33bd14532450060132d16b04086a1b4b070133a31812025a18040849090136da150318040236e313090308050207080306031506030180610f0c0305025b2d34a30185080220024809012d2d2e2d3284141101f807031e17780d0230fe02da370908112d2208022d34b2042054111f070235a60b0107051c060233a34c030c1018060202e8019e2eea03bf2807180711090202ba01e32eef02ff3408170e13090302a730ae5710106910070301b52d33d0040194050401e12d33f25a1c0906032d01f92f8503b31801021c03060f0b0230fe02ce7d0711070a0e08025a30a402ff4b080f13070402e833a155180a05045a30a402ff4b081d050707090201b55b33e7600102250b04440a015a32f72c720a050401e0100807040301d709100b040341070101e1338440432105021010020218010308040c04090503080802021c01030c01030404020234851011020240060136e3080403040333d9770d02040121070203a418040311050233af01fc0c181b4d0c0318093f0b012ebb02a7287c0408100f30090231865b20081c1c20070231865b20083d1b060231865b200838061a0702318a0180083817050232b20608380801020c080201f92f8502b301804f050331bc02ec20204901072108032f8502b30180400f083c0701432d32900a1e37213b08012ebb02a728018008100f300537050b00,654) else (if page<8 then (0x1e10e0907050d0601380102180102300103101002020801023e01031e01030e0208030130e60180402010140507010401013e01021e0102300103101002020e0102380103180103080802020602020133fb42027c30080721080202ff1f2c030121060436d1010703930107038b01070387010702ff40201008060107080002de062310050a060202d219200704130603334001be1129070519080502e30f0e100b05041009020423050602eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f008060141050101b739020301bb350203082058680808060107120f0b0201c0300807040230030606040201c0300e030301c038020401f0080601210501038f040c0c0616060105040609190d0101c0201807040201c020020401cf111e030301c038020401e018060111050102d75028060105040612100a01338c048a020f07050407050e0a011001d0100e010504060a090101c020100f0402019f213e030301c0201e030301c0300e0109060600,406) else (0x19c2f8502bb01c00f210603049c442eac03912218012f0f050c0b04019d5a2eac02bb01c0160a1008036001900f091f1a0f0f080201b7308503f50d290408070c0c0a02019d5a30e7754b160a10050a090b010a290609060516070201c020100f0306060101ac29040803040518080230e60180402010050303d730dd2702601e0809340d140b0233f701c31d251005037f05040107141c030405080b02019f28082104042d31fd018e11411e010925410a0501c020020501c11f10030432ac3050018404090f0f0803080e0a07110e060301c02011040a05060201c0201f030401c030020501e0100f030204060101e0100f0603050134850207070a073f070201b5019d31e17e3802010e08032d33f901b7280811060434b37e0832040601c0300107071f060201c0011f180404018e322117070503018e3217220404018e32201801060f070201c0270a0e04042d33f901af11271107180702080b0010100202180802021e01030e0103060240030102a301c0011e190722070120010230100202380103080802023e01030e0103060220030101c0380705090a1807015b33e76001271d040e090102160c0102b201c30c111f05020180780705091006021001e10707090712070130010220200202100102380103180802023e01031e0103060210030101bd12020601c30c111e01090f070101c0201807050d070700,511))) else (if page<10 then (0x348701b50206019f08062c040534a83501aa03060301800621110505180703020c0807070333d47a4a030401b93709030401e70a080605050201c030020501c31c110f040401c038020501f0080703021c0601318a0180370c14210602318a7b083d2018060235ab021c29371807060b15040e0c04192603020c050502eb33b5373f0a050632db01913f030707070504180a01318a01800d3339050234880180570a1817060101f82eac03b3180f0709182b160a0131e628180f11030409030902328a183f0a07110603318a0180600117010215080132d301a70a0e0a073007022ee91d02b2776226060234a6019d1a3a0e10060201b501cb2fda01b0300e020827222d19210d0332f004aa0d070907060235f6562a2a18050302b301c020180106060201c0172404110501338d03944f1e120e13070201b22c040e050e060201c0201807030e060101c11e1907140d060131bc03ee0f022c040f05100902318a01804020180c06022ed802b2018038280504318a01804020190503318a0180570a180b060231b8414010462806031e625f19070519070310570a4f270a0e050b090334a9780a021c172107042d33af01bb250405339e4906018022050501c020020501c11f18030402bf01c3290c07090604018a45181e0513060543380510030407070301b70a3803044601ed01a61129050502b301c0020602cf0408165a1006020e0220190c04517f050c1106060301d90719040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c060101d7190f030233060201b6231820071809080800,590) else (if page<11 then (0x20010304040220581e0206080120100f077d050240010320040202020204030131b108473f0402201f020231e8470204300103610104100f020238010318010308070109040061480c0305073507420f0f0b022d33d901d9020510060401b430e301c101e00e0208074109015a32f7305e100a0a070201e010020501e30d0807040301bd01d60107120906033e090132d20180610f080c060233fe0712030501e010020501e10f0807040301e010090605050201e0100f030401e018020501f0080703023c060132d32603486705023488018037071939060131b80180370c1d30060136d7070f02020c020807122f0b0131c3113f78040233ef0f020735a30e010712050536d70f0a0f080719280801348701bf02080720060201e1170106051b060201af1435030330df039b2908110503019d31a9724e2e0a060330a402a301be0230050402a301c0012f0805032d3294038d0742070721080101c0300807031e060132934030080c05022d33a95001a80711100f20090333ae29018827040401b70a2618040301b1102f030435ad7e12070920060f080301af12020501c001300e04030e724f29070509070333df01dd0206348301b9020601a7080623040501af30081104045b34ab0801b8040501c030020501c1010633c6404510052f0807051c080b00,487) else (0x187339f38018621050536ef1008070811060336ef1008071108060333a75e330304339f38018621040501c01f020536ef10080712050430bf02b71001a8040501b728020601c01f080a07071f070130bd02b81e01402841070401af30081107051a07015a2d30df70104001371609013192740c052a11071911150a015b32f5107e3b050333ef0f071208071917080230a403e102380710060234f20e0821040334f20e1118040334e80a020501c0012e09040301c0330507040235af7229091724060336fb0417091b040f07012e2ed802b277094044070201c12e0907050a060101f00807030213060236ef180f1107090f0702379c041701020c060236fb1b0a1a04080707012a060903020418060a09000180010103ad02040847050232a91d42030210100202180103080840030120023e030120043c03013808200301400103041c0240203e060308021e030102021c030101cb2fa1018801b63a010701970802103002022020020220100202380810030140010308020e030136cc4d031c0207060236cc4d1f0203040d0701083802022020020204a201036201032018020230010310100202018d333f03033001031008080301400206090400,446))))) else (if page<18 then (if page<15 then (if page<13 then (0x33fa0920030533fa1a0807051b150702048931e1045c41050331b47e02611b0c06023486019132033905035b651b1014050335ea01072d358d5b045c0505019f1c41030401c13b020401c020020501cf1c02181c050401eb021804140403070334e04d01af2e040401e11b0102040302fb5e020702ae01aa1c0218021a0201090a0201c0201f030401fc0303060402048731e304253741080408090101851a2838040201f72f8503b331300707090f090233ad32370722154e040106080b0230df03d10408071506033a03d4021a0201090305090135f6018023021c01020702060a0201c020100f03020c070036c6010134e3010133b0010132bd010104a6010104a20101049e0101049201010180010160010140010130010124010136b84423030122010101801d020110010101fc03040e040101e01e01090b050101fc0309090401040101020b020003860d010202033030080131f3120e3e3a260601032119040f24060103af010503aa010503a7010503a20105039f0105039b01050c0222203005040385012120040c0603018834881b0678420403090903300403050222060101c0011e020f0f060201b7091f080a0e1f0a0800,440) else (if page<14 then (0x101002027c01031c01030c044003010180010320023e03012f8502b3018040202b06014001021001020420020102a432a3020208180201318a6120105e0913070110300202201010030140010320010304020e03014008080301043c020220200202201c020230010310100202300103100c04030101c020100c030501400103019d3382152904032001031002020d0400018060100c03033e07012d32cf0180610f18060233d1611b0c0402027e6010020d0603018060100c03050302b301dd031d02050302bd60120306028e01801f020a02010908022d32cf7b08382522070332d16b10086d120603018060100f04040180601c0305018070020601e0100c03030638070134b024036410080102040517210c0103d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a070236e6052b14040334b875018b030536da0c41030436da113c030403982b020536e60c2411040436eb010603ad010603a8010603a5010603a00106039d01060398300c030918060133af02a0071504403b0908030904140d01348401bb0b152411060101c0201c03030e0c0700,412) else (0x7e01031e01030e024003010180010320043c03010180010320010310010302080202040438030140010210010202200201019e32a9280f051c160a041d0a01081802011030020208180202201010030140010320010302040c0301329c06084137090601200802020404080301202002022d31fd019f411e0109670803201e02021010020230010332ac01c03f0a07110603100103020e020f040030ff01f00f0504384c0614090233a16a060e060502018060100e01053c0701018060100e0109060202b770040a01030607020180600d120404018060100f04040180601e0305018070020601e0100e01050438070103940a2907070121070136e60a290f061b060136e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a190717120801423e601f060b0f0a18090235ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a18060b060101c0201e030432ce01c01d150c010907022f864503c7041a010306080201c03e020501e01e01050408060130b801c020100906030e0800018001017010400d0400,413))) else (if page<16 then (0x2eea1b01bb0191021c3107042f8501bb01af141d100603318a1c03110c03090418780a0131d7081c1b09180f0308022eea1b01bb0196193128017709012eef03aa08137605012eef03aa083e4b05012c01b401f831a60304290713383e0b0101e0100f03023c0601338d552b18040201e01f020501f00f03020438060131f008170a070722271f310a012eef03aa085e2b0501500a2626040202f01b0f0869062a070104872f8603a90961050233a53e5403022f33e2431127050132ae01801f081948082008012eef038a10086f0c060301c0300f03021c060130e901d501b707092906090809022ed902a30190082838060332f43865540707190701019e2f85038a100189050230a3038a1020690502180a5e03023381107613040201c0300f030301c0350204020a02290a0906023381100183030401c03f020501f00f03020418060134e7030840301f11070130a20390030710041559060a0e0b0131e1010431c32020018504020c0a6a030231f920018303032eef03aa087b040301c0201f03020c06011731c2202066200b07012eef02ea4009018005022eef038a201178050202a52dfe03a20304318020207104022eef03aa1b030330a302f32f090c0e6e070201c0201f09040220200185030331b11041030531b1210f051c156f070301c0201f05040301c03f020501e01f02051a0619030204060235f7600a150a0701060906190603080e0131e120018c051005000180010104a0500201602002021010400f0400,552) else (if page<17 then (0x10041c03012f8502b36120105e060230861b02d8018230180602028a60601f2612060234e90103400103100103019d339702043381010408783e030432910180060908050202060202040418030132a93737090917060136f01802060f091801110e01091509012f8503ea02032eef02f07a03032eef03905a030332a2374003021030020230b801c00197030320200202200103101010030101e230fe02ca0709111f48180702380c0233946d13601f03152908022e5b5b02a52ebb02e640290e0a1f081b06180f026e2f8502bb68582010070233fe071a0f18050302e9019d5b31e61f0918160a070a0330b61801a83f0a0806090f090140010320020e030103db2f8502af5b045c44070201c00f30030533ae29018f2003061b070230a203b240101813060236eb300c030907060240010320040c03012f8603a9043c1236060201d110061830050201e00718032d0502018d33170a1e050233af01034001032008020201bd120e0a180503020602020401030201914d030a1202040809012eac03b337400907060101bd12111f09050601018d33201807050311080030a302da40080199050131ef400191030132af01032eef02ea4003032eef038a20080189050131e601022f31b9018003012f851a0380081f7a060131ad3f0179100500,481) else (0x28f432eac03b3370a1f1804080a0136e339031409070601601f0302041724070301c0201c0303060601018d2a1830040213038c0502160204122b090201e32d34c70711480603019f22200304328f201030061d020517070a02402817050518060301c02117010605060101be1d021c010207070201c0201807030214070001b434db02010180010131fe01b04f060a50060104892fd901c91f07020305070f1a19274f0e011b02d1018903031b03d1092004021b02d10199030333ab226d03032e30ff01f00f09384f0703101040030120010310023e03012001031004020202023c03015b01f730f00180600102250f09022001031008020202060202040438030102bd019d31d53c281f38070201ff060a20040232c51b02ce7c10201030080133c401032e3380061277050233cd010333ae4f02033392023b030333980104329118370303019d2f8603ad022b40060220200202339867020330100202038b061237310f060233ae06126e040333fb0104019d32e0020432ca010432914f02047032d63737040334ab0104019d3390020432fa010432a967070920050101f00f05051e1906024330b70180403f0a071f080140010310021e03011b01db767a0f05043b080240041c110400,461)))) else (if page<21 then (if page<19 then (0x61241d031b050336fc010701be0107241d030912050301bd12110f0f01090701038e2316030912010207090101c0201e010504060134c612640a230e10070232d42501b22107050201c02018030403018e301d1f0204031608000180010131d21603071007080a7209016001010801020440020128010124010135ad7e0711312206011e010110010103e01637090401380802010402060301308601e01c157205023c0102380802020404020140020215040001872d0187019e2d5b2fce01af490722730c0136da1c020534e04d01881309050436e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c0424070136e4010534d40105039a37020432fc7d0334040407061b1c0414060236e339030113050203953802020212060236e3010603a5010603a00106039c0106039901060395010603903804060e050234b10e7304030425090b090a0236960a3e050c270a0e0803070801101d0a090510090132ac245c5f081a070107100c0b01038c0441060e07060236fc1d020633a40287018c1c0216030912030a0201bb061f1d040333af01fc020a14247e031b010209140d00,443) else (if page<20 then (0x1b201cf29071111600701200102080102024002011030020104a82802012d32cf01f8071110202108014331d9066104024040020278010338082003010180010340010308041c030104c0010201c03807019004020c0605020302040603090d081053250f020180010340010308100202040c1003012e2ed7028b01c03f090810090901201808030130a102d82a281009600c05090140010320010302040403012d31aa02d423180601500803201e02023808020201c03e01050c0187060338010318010302060217040036e1010603a20106039f0106039a01060397010603920106038f1806011130060136a136072101190707020180350b350406060236f00906011c03012108014331c7018040380606070235901b7e070708120705019907120f1a07060301804d022f04044001883601051c1e060418600b05018040380601051c070132f11b03d21230070713080132b6018078030312060201804038030401804137030401a907030e2a0706030180403806040401c03b03011105020180403e0305018078020601c0380601050c10070136f02907050207050e080101a320020532e102c901881e040501c1021d1e0109160700,441) else (0x1bd120e0a1805011908002f850104432eac038a2001890501328a010231e101022d31df02022eef02f04303022eef03902303022eef01052eac03ad0204018005012ed702f4407f04012eef038a20090705022f8501b301c01709220579080131fb1807017105012f8501b301c01739700601308a01c02018031606023394170a0e1805032eef02d90110070208071918070a0c022f8501ba01b917390503019d2f8601b10a01b60a2010080709016f0d01121b53030101f92f850204028f432eac02f279050201b52eef02f210690502028f2eef02cb070815020406081818070a274810012eef03b3020303ad02043d43050102d81318303f41060101e0180703023c06012fd80201de120d092c07141c0411340d0101e0180711040201e01f020501f80703020c3006012eea01ce7c4450012c1a29090133cd1051030230a302cb260a0f05040818070901470d0232a73831030202ea40092d2b28060102f0435d2304012eef029501801e170b1f1604061f0b01019d2f8603a3077005022eac03a31003042eef02ea211f0927060303a310081f40050230a303a211081f310f19080130a3028b01a8181f200907032f85028b43250b370e083f030608180d0130a303a31708611006012d028f2eef03b318031c0a070729080c013288010431db047c030201f7319f38060e700602308601052fdb01fc156f04022eac02eb48572005060240090773040301c0201f0302040601329f035d200402028f31e1102e040531d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f060170300,584))) else (if page<22 then (0x233cf019e01053b060101f80106121e050233ef070f10110502348101042f33d4019a030320010308010334ef0110030230a102d84318081f190f0802020e0202040c30030101ff061220040234c2087803030851271f2805013c0e69030232be0e03773927060132f9033047201b25070132ac01b0103f03020221080133ae06126f040203b2524103024001020820020134ab087016092a060201ff050d1e12050201f631b2018d02082623070802021e020134a2202001801018060102bd2f6f2f8502ca081801b117090132c468197915050133ef070f103105025001a807120f0f20070201872d31bc03a6483818070210010235bc03072a071006010830481f07120f070133ac019f020232ef01032eef03905a030331d9023b400402083802022f85048a02032eef03bb020402eb504f0303202002022018080301348859104e21200602318a018d330f080a17070202be2e32cb437a160707016001980703152a0603348801b7072318050201804f260a05130602028b01ff03020c110602081801c0030340010320020202028b01ff050c010f0106080133ac30343e040208781f23050501358f022e200a1a06020180403f111305024001032004020233b101b704261703060201c021180204190600,469) else (if page<23 then (0x3c01031c0402027c01033c01031c020203012d01ca31dc61040302b001c00204018040201e0402018931bc206f1005024331dc020431df407d03030180403c0303018060020401c0201c030310200c020e02011b080004b1010101c0201c03040201c03c02010181050136dd0106039e0106039b010603920106038b1c02011130060136dd0105039f0105039a01050396010503920105038f0105038b3c020445038702221c03091808012cd6067a06040101bd0a160a18050201c007160a170105070102831e1e031b03031a08000180010133ac1720030233ac30077004012f31a602a10d0334103308022f33d40370076006012d32cf01f80711014e070101fb0411074805015a33d779080709074108012e2d33e701870402028e2f32f5306f05025a3386405004022d34ce20030233c60e3248081806022f33f10273040332f94d450303180802021337490704020233cf019e030332d451020434c6126e030335bf010434e8010433a567070140050133d970070f13050220010308023e030101ff030e13040220010308043c190400,403) else (0x39d0105039801050394010503900105038d010503883c0311040231b60401830e1005012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080230a3039f1b0271050231d03f0505071a060a68021c0b0003af0102202002023c01031c0402023e01031e010302020180030120010201fe010908130502040102024002015b34ea04033b05010180601f06030835070110300201338f6007050c0c0402060c290b0101ff041e1a26050101f731b724015b25060101fc0309191f21060140010201fe01090833050201fe01020718050301fe01111023050201fc03091821050240200202042002010180401b081c05010818020131df403a202006060103f031bf3c18286006020180601f060338060201e34330976f110f361b1f0901370c02028e01e331c1080908050b20151b1f09010730100230fa01802503183f061b08020180403f060318060201807f060308100507014001032ed801ae01cf111c0c393c080236d70106100209060138090220200202600103201c02023e01031e02040301018040201c04023a040f10030501403e02020180601f03060833070220200202600103201e02023285432d020f021b0700,449)))))) else (if page<36 then (if page<30 then (if page<27 then (if page<25 then (0x2f861902b1490710040b080330b201c31d28050a060230c001cf111f05040169080102bb432eac02eb0180050202bb2eef02eb255b42060101e01e01050438060101e01f020501fe0105040830060133ac067d1f040101c03e01050c050201c03f020501fe0105040810060134ae03100f0401039023084f20031e0700018001012d33ad01fc0c03444c070332fb02b1210311303907031c0440030103f0010220010304023e030134d66b04030439060134af01ff12160402200103040838030120010304100202020e020208083003014001020420020136d703221d031e06012f85028b01c718201113070131ce01bd0a460a47121108011010020101cf102003150c0601202004030134885828086c0403070104ac010201c03f146804020180601f060b050333c20180550b1f0908310802338f601f070a072a07026003031903061a031c090230e201ef5a02019c071107230204190c02038d02420418050236d7251d0e040334c2550b1f09080f0306080a0301c03f0a071105024001032002021d04003286010231dd01022d31db01800301308601e01c06010d060231a24206081006060870090131ca2018070e036c070101e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060101f731b701802404013e02b13c021f023e0309161c0b00,499) else (if page<26 then (0x18831d902c90801c205032d34e93f0838018006042f85028b01c00305019d31910180403f0a060335aa083801800505060301c03f0604040332e15201ff050c313942040107100c010180403f0504090f0701019d319101804044040c0c080132d40180180711102f070230851c02d85b5718060201c10e3005050e09070101872ff702ca0405100c020a0304051c1011200609010b0b1908170132ac0180403f090809070801308501f601f1182711070504200a00018001013281080872040132c51c02cc01934c05015b33c5086d040335d81e384704031e0240030120010302043c0301200103020838030120010302100202040c0202080830030135ad01930a202205013e022003012d31ab727e0f090731012f01090f290e0234e8437e0a080d060335ad01850e0a231f060135f7661f1a0605020204020235b2024037031c23031c09014001030208020235ab027c040b0a0623080335ad01840c171907060201ff021606260418070136da22020501091b1d030913070132f10e224e30120e070232ee10317f050c060201c11e20050408060235af019b200a07110601400103021002021b01cd01ff0c270e0f07020808100301328c084f030320200203010180601f090906290702019d3191018040480810011f090032b201023287010217328501800301338201bd06241a7f06012fa8018a01c32004170a780801338201be054a040230df02cd280773050130b201c324260a691e0700,542) else (0x328f631d03080d4807045a30ff01f0030c0908100818301f0c032c33a11c0b0c044c07042c31ad01f0030c0908102037180a0c025a01b52eef02f00b071928082304020c02028e30b71b02eb0f084907052c339d0304080908061142071f090d03028e30b71b018301e010030c03461f030601370f010180601f03020c060201eb01e01f060b05020180601f030605030180601f05040401807f020601e01f0302040806020180601f0505050335aa08191f6005052eea1b01eb01806006190901070a020180601f0309053007010180601f03060b06020180601f060b01022d08015a01b52eef4f02831f092108075a01b52eef02d31e0a201712062a0b035a30a41f300c01f32805160a3007220d032c31ad01f00f090810031d301f0a0e0d0201b543319742021c1f1108032d33e9601f030e0729080132ac01804708302106010180400b34031e060135f760031c060b12070301b55b33e7600324100b031b0a0132ac01c708300302021a0801318a6f200305318a018708022f20060232ac018047083505030180403f0302040602019d31910180404503180701318a01800e290a20060234881b023c5f200a0702018040013e040433b301ff212136103005080301b5019d31d00f30030205071f0a26081b020517110135f7630c10061d030a11090103f031bf3c4749050232e102c908018841050230e60180063d0419060235af3c47381105020180403f030401c7041c18030e06020180470830050c0602019d2e30e30180221e48070335aa01072d34e93f081801a0060430a1028b01c003052ed7028b655b040535af3c403f09050334b8757c3f040535b03b450a30050535af010734b07d0207359815019b20030606030180403f05040401807f020601c03f0302040503028a606045030810200800,662))) else (if page<28 then (0x2eef01052eac02f04303032eef039023030331ba20180703070718080332b2060203328601042d31db0204329c01052eac03ad020457050232b20e020332860104329c020c0303328a01042eef03b30204328804084f0402028f2eef02da10070a06072eef02d901100702080719180a0430aa019f10340f0611070332b809084604024040020202da40192d2a05022f850104432eac03ea03032eef03905a030330a3039a0848040331d9023b03032eef03b302042eac02eb4803040390230204329c0602043288010531db010502043703032eef03bb020432880c020403b3082f030320200202028f2eef02cb07081502040608181811271f20100134e70b0769040233862d0b0721481f07010180010340021e0301018001034004020202021c030101800103400818030101b5019d1731ba0e2a070307071107570a160f01018a01020180010340100202020e0202040c0202080810030133ae220e560c020b0701133810700721060002860180600f10063b070101b5328d01800f4011072039090132e95f210f5202250702328f0180140448031c0908025f30700504030180601f0302043807015a30a402cb03220b071918110e0b035a30a402f00b0719280106082237200d00,459) else (if page<29 then (0x36e3010603a4010603a00106039d010603990106039501060390080403210502039d0403101120060136d703110403101918080101b532c601801805190e2a03130a0136fe041904060e0601338d03ca0711132c06022d31ba5a038d0708092718090202cd3e0503300a0e070201af12020501b70a020501c00130070705060101c030080703022407003f030106040301c03f03060107018f07010180010101f83197053d027b060101f82fdd01ba261c02017a080135c848020231ba2513070307071877090132b801037131b102032eef03902303032eef02f03f03042eef02f03d0204086f07016a01012704140304018b01c01827110718096709013f0406070711080a65090132b80103432eac03b303032eef02f04303032eef0390233704022f850104712dfe03bb03032eef03902b0303328a01042eef03b3020430a402f03d0204082f070231e40718050c2d060231f0054a0a0403400315180307264008010180023e0301018001032001032f8501cd01ff140a04060202023c030101800103200802020206020204043803010180010320100202020e0202040c0202080830030131d702f21e7a04024331d9025b04022f8503b35720210500,447) else (0x80102024002012020020101fe0118092017060140400202780103380810030104b401020180010340010308040c0301041ad00202041acf0202400102100102300802020208020132c601c027130505013b1a9602043d1a95043c040201ff050d0f2f050230100202300e0202380802023801030801030801f702051a08180807060a02019d329b7c0e03020601030b01212001270700432ce70180030136e1050a180623060136e1010603a20106039e0106039b010603970106038f0806012120060133ac0a1e0852180601018043350601110601339301c11b011b070603018040380601050c070132c401804027110a060101c0032d0807032607000180010150010135af7c1546040108010204400201202002011801011401010e010132936e0c090401400102380102040802013c0102380802020404020140020225040003941503180425060135ba044045040436da0c09030434e04d019004032120240800,356)))) else (if page<33 then (if page<31 then (0x329007090917050231ac01c03f03021c0f0702101808690401339001c00f210f0366070133c6010332a91d020232a020020330c101f007080663060131c401c335030431ab01cf2911040532ec030c0c092004080a1e600b0131c401b70c240a300602338407090f290f0a070231c401f1070c1c05033288380401050203190c015f0b0133c6225e030132ff10020333ad070946040233c601033398010332a901030390133d030230a3018b01c31c20213507021d20430301329010043d093f060101f0080703040602060103023c07015a33a026182f1029070101f0080721040201f00f020501f807020506080103021c20070132fa310a1307045819080132911868030201b430a103950d0c045918080131fa1076030232a302046d040232ec3f05050710010302134c130c0131fa10100265050233c6224c030232a93d31030233b209710303370920510612060133ad0704057b050233b80e720e040132cf301001830402339701046f32aa20590605012f31e030100185050232d201042f32a5047c04022f3290102065050233b4040e720a050232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f0302042807000180010103f05002011040270300,472) else (if page<32 then (0x1e334d7060103021c1f080133d41f18030302e8308803ee08102006022d33a901f807051c171808014001020810020133cb04086a061018200f09012d33a901f80721050301f807120f040334d231780e08060c21080201f80106210f12060234a57e07070c25060334a57e0721040435a307070812170a070202010234af02700709061220010e0a0101803d1229070509070133b55a020233fb010333cd010333ae4f0203019d2f8603bb1f4005020838020233eb4002033010020233ae30500f0402019d32e0020432914f37030302fa2130030333de4f07090402300808030130a402a301af0f211906022d34a30711101a070529024f080c0236d70106038d01065001a8071230050336a03707142e05035001af1206200a070708014330e570503807051b1424120b02400103100206030140010310040429040035b1102001a10401018731fa10030233ab0104019d3290020431fa07090189040133c4010232d40102019d01032d32a902023293010201b430a302f5022c05027132a3020430a3039d020433b4010532970c02040180050101b431c401e70502041607056c0a0133bb010332cf40020332ff10020333ad070920040231e03709091769280700,452) else (0x7131e030100183050201cb2ed803ad70040201b430a302f210306b060232cf40200303338f0818630402038a20083e2d0502318001c03f0505170f5112090234b20103019d339702033381010333e351020332910180060c040271329b020433870501800303319801f20d10080a5107032e2ff503957c04080602019d3191018040490702022c09000180010102be32f408285f050235b2721d030235d301035b34b377030334bd026b1004022d35b0020331d90187020334dd018202030808020233a75e020333f6010433d777020401b633a54f0f040333cf087e08040334d8010433fe010435b20187020435b1010534a9018601070140060110010308023e030131d9018708033d050110010308043c030130a1028b018047183806012f2c33aa018008652a070301b432bb0718040301b432c20810040332ee10305709050333ef070f0207050332d101f80712060731070134af020c640707020612090235a3070708040e2f07015a32f106781f09012e08012d35b8020331d9018f020310010308010301e334dd02043485010433d7018601200402021e0202041c020201b432ee1010771011070236d30c020230fe03e1021001070720290900,446))) else (if page<34 then (0x1fe0126020818060240010302080803010801f60105021a081808070a013e010201fe01051c2d050236e10e0121150502301002020e022f03003390010232d301024332d102024332cf0180030132bf0e28200a18060232d83107070907050d59090101f00e010938050101f00e0121040201f00f020401fe01091820050132be02087d0c0501338a010432c901044532c70878040201c03e010504082e070031bc3e02019204010180010131ba021e7404020c044003013e010132c21402021001030408380301100103042002020818200301020604680402400102300102041002010e010132c9018002022f976e01b60a460a660a0909013c01023010020204020a024030043a020e0a020c040201022d02002fb30390018f030132d001022d32a5020245328f01800301030c0c0920020a0222025e0b0101f00c030938050101f00c0321040201f00f020401fc030918200501019d32900401830402328575020432851f3e02050e0601019d3390020432fa02080b0401329118373709050601349001020187338d022c0400,399) else (if page<35 then (0x32ee080188070218011f080135af7c0f09040435a3010d01070218070301f00f09031503060235aa08187022050301f0030c031f021d070101f00f0622040232f31b1040111621070231ff01f00f031e050333b301f00e01051c060331ff01f30c03061807070201f00f090318041907011b01db762b4f0f030621090231ff01f00f070218030617090132a2100246040201811e21030332ae5807091817080812073f0b022f8501db3001cf060a20070201ff030607110f060201f7080622040302e833f60810040401ff060a030401ff050407180811070132f10e224e220e1207022f85028b01c01f20030e07012eef028b654304052eef028b018523180504432eac028b01a808100604019e30b208565f0625160911063f050c0e0131c211102f22070f0202050216160a0e012f86028a019f08191f2907021d710b42040335af711a030401b50e0c33040335ad023c7f040430e201a404183f0504048931e1045c20030607021c028a01c12e1305040180403f0302040602019e3190680f290713064503080b0130b75901820717070e0b49090232e15201ff212136103a080235aa080801b0040335ad010634881b023c7f05034330b701a2021c3f0603018041023c04032f85028b01c01f200a060201b50c1e2505050201b5019d31d930110f2848080334a77c0708070218180107300b00018001010e024003013c0101100103020838030110010302200202081820030101f00c03211d050101fe010509131d1207013001023e021003010c2f0200,564) else (0x4040020201f72eac03da03032eac02f06a03034a01033392023b0303339801042eac03a33703032f8a02c93014330503019d2f8603ad022b0503019d2f8603bb030402f04b1f0303019d32b81018040332a9180a1504031030020231f201d429020c0c24070234a2093769040334ac3505051748060334a2404821171006012eac038b18370403038b18181f310f0601018001034001030e161a020e0501018001034004020202020c03011001ec030a03340b070131fb186e030233c4010432933737030235b2081632301e200702019d32a90204329367020333c6184f0303019d32e0020432ca010433c60105329118373007050232911837310609060101800103400808030134a220204838050301f9328f030204010e03150908201f0a0631100001f00f030204380601019c319001804718050201ff06030731050132e102ca070711090404301f1011300d015b33b301f00708050433b301f00906031e060201f00f03021c050201f00f020401f708061b04022d33b101f001020c06040192020b0109050301f00f0306040301f00f05030401ff030204040332f37c010e070218070201f00f0505040301f10608090117060235af7c0f090315060232c502e802027a0f090810200a0135ad7e0f030535ad0185080918011f300800,480))))) else (if page<42 then (if page<39 then (if page<37 then (0x712fb2019501f5030c0c105c04360b00018001014201014001010a010101a50102400102040802010601014040020201c1370721210502780103380802020404020103df010303da010303d6010303d3010303cf010303cb040333040036d703041e040436d70107038c030919040403ad010536da1e04030436d822021d03090601452d99067a0605012d33eb01800d02200e3b07090201804f20090601053208000180010133be02047704012fa002ba3505050e096f080131d70390130f6805012ee902e73f18040531da350a0e090712070202b702161812260a560801019c32904f030233c4010330a103a3020333ae183703022dfe02ea202004032f8602ea20190730060230a302f04b030330a303902b1f04023592051a0302019d018831b0030431fa1710101840060110023e03011004020202023c030110080202020602020404380301019d2f8603bb1f162a060102d231da350505174827080110200202021e0202041c0202081820030101ea01807f0603081f0701039073170301039001031f067a03022fa002ba35030205175f10310a00,409) else (if page<38 then (0x32850102019d329704018004017132c30408780501338a010433b404080276050101c0380601050c70070132f91b1e0a071063070101c335060121050201c0380601051c060231b601c3390212050301b706380a040401c03807030402b11804031106060111090301c03e020601f80601050c050302bb0e31030601c83b0707070310070231b601f51209040431b601f51506010f060201941c01c0220111080305600a0131b601c03828015f060102e70601070703100703101a070707030d070408102b07110607030e520a0101c0380601052b060201c03b03011c14060201a33f070710050331b601f80303120d060302b803152a040501cb380717040432f94302063c01071e21070704053f070304090712070201b718260a040401b718290601210f070201942601c70b060105020a060f0b03019d31df01330c0910080803019d31e0092a0c0913050a090201c0380728080502182006010512011107090201c038072e040301b706420826020602319802b8112a06010e07040e2a07050207210703019d31e9101a150505101a070e040531a501b13708101106032e2101fc030702151906040401090107080805090151150101b52d31a402a4400a070721010e02410d0171329b02033387054b350401018733d0050c310707220610102b0c0133c806061b211110362a090133f501fe01050c1016061c280a01018771329b0e2807051c22090101f807020401fe01111020050133019501b709172828083b160a01338b120e11070a5f070202b13f03070406010d1806130505070a10560b02071127030205070722470a0b01712fb203957c04360600,605) else (0x1fe010e0a0c1a060202e832932807071a06032d33a901ff0819050334ba40291018050301b4339501401916060434a20f3148040534ed3601060f05040199070701071206035c2d33a901807818060434a2404803052d33a901f80711050433d801857a0809050435a3010733ab01f8070f04050199070708040533ab01ff08070210060334a57e07130e05035a33cd01831809050301e332cf018078180e0217080235ad7e15141605023485018006731e0c14070232f102047837050335a3070f0918050333e760070f0a0611070335a307020635a4060f120f050301ff081a0e080a06017132f24c0302400103083802023e010335aa400a3e1127020808015c32c9018606730e031020090235aa2020500a0c1d070201fe01110d0a19060201fe011117081107070135aa1030481e1d020508012f33a3020196026401020c090335901b027c0e0136070235aa4048030436d701061e2005025c33c6211f51171e070204010235a4020b0135050336d703041e1f0104070130a303a317085005024001020802020135a303040f040535a307050a02042c070233c060020634881810030534a20f013069050334a21030571220060202bc32f37c07081020090802420180360710020f1a06090201805f100c030137070004b1010133b601023388010232cb01024332c902024332c70202019d329b0180360400,508))) else (if page<40 then (0x8200202041c02021010600301348d402056040233a538020332fc5110030332fc5a0706540501029f06012e1207071b07090202a620202906015007012f33c60e02304842070101b633c906067b050201b72d33e810560503060240030134b30f0840040434b3171030191633070132f102047818050235ad027c030435aa10304107050335ad018104113105010801030210020201f807050c013006012d35a4060807042f070101b633c60906013069070235aa01062d34b1771030050435aa202048040335ad01062d34b17a027c050435b020203b07050301f902042104022d35a4060819050234ab086521040334ab087016040334b370020533a73d0b070f050301b530bd1302ab0940291006120a0201f80711010f050208105a06200806025b33cf0f202029161008035b32cf01f807110e02210801080103022002021010020201f80711070a050201f8030421040301f807111001200601368036110b1f050134b201802202490b0c1c0803039803041f0404039807051a02041d07012d33a901f807181806025b32cf01f80708171107022d33a901f803052f33a9019202640721070333d473071110050301ff050d0f0f1206010f08400e212211070132d425550657050235ad01850e2a0402339640191602081f07022d33a50601f9060813070301fe010e0a091d06022f85028b01c31c041c0a370800,510) else (if page<41 then (0x33ef070f02070722070134a20e032f482106022d34b203061f19071f030707050c0301f80703021c050230fd02b11809060188060330fd02b1180f790f060335a3010608040435a30703050712060201f80705030401ff03020c040333ab01f8070a07050302b1180188030535a301060f0210060234ae106519040301f807050d040332fa01f807080a050301d201ff050c010f060235a3070807040e060201ff030e030d050235a4060f020709060233d970070f1005032c5b32cf01f804065b32cf7a027c071107045a34c9070f020e060334c90711010d0220070135aa20204811050301f807050c040301fb040809040333c81010680f0211070233c81010680f12060333d401f8071110011f070101f807030e13050201f80711070c1d06010199070f03040199070708012006025a32fa01f807111f060201f82eeb1b02d17a070817080333ef070f10110502019d07030c12050301f807140d0f050233d401f8071110010e11080134d00f0210010e020f080101ff03020c0720060201fb04111116050233cd7c07071811080908015b33ae22132d37280703010605060709061a06380a002e2d34a20304018733c82020018a050103af01023808020201e107110707021a07080206020180030140010308047c030102a3140d21070772070140010308100202040c700301029c07050c310707056d09013801c0071110170a07043801c007050c270504010710690c013801c70513200505071007620b01402060370400,553) else (0x2eef02ea40105605017132c650030131b001d9070907030c0a4c09017c040202020240030130010135d52020460b062f070102bb2eef02eb0180040231d702f240392505010401030220020232e102ca20081c0c1007110107071e0d0231b2018d02082606060201fc03041d012006014c031110010b010209090a015b34bf65020c070128080201fe011110031a0607016a02140504013c01023e0204030101b331ab72027c0f103131021c230c0201fe0102071820060204872d31b6043d25060301fe011110031d0307010201015b30fd02c92071171b02013b0a00338901022d338702022d338501800301019d329002080b1161070101d001fc020141050101807c03030301807e020401fc020121040201807f06081320060101b432ca02022013060101eb0201fa020109082b07090133ac01043381067a030232fb4071030231e03709180851060701019d329b096c02053a07000180010171329b0e2f040202f033101f4005013c010135aa08385632050108100202020e30030108200202021e20030102f033105704024040020238080201018002060301040101019d31de7a39060139070031bf0450280a3e060135af7c07030e050201f80703020c050201f807060b3005012c5b32cf01f80711060434c907050c04045a34c9070f02070722380900,489)))) else (if page<45 then (if page<43 then (0x81820030130a103a20266040240400202023e023f0400592dd90180030101fe01050408050201fe010c0530050135ca02401f15050201fe01090b2d0501018832b301f00e01091b0419360a0401fe01050418050201fe01050c040301fe0109030401ff0207030401ff05040810050201fe0114030335ad7d080e040335ad01880b0d20050132e15201f70811101718291f0a0335aa0838410a15060301fe0109080d061d07010601f8010612050406080a09061a060101fe01060e14050201fe0111150219060101fe01090510050301fe01090f0612060201fe01020f130c113e080031ae01c03e0101820501018001015a3291041040050104023e0301380101020e3003015b31d902c90188030c2d070132df02ce0183030e2b0601404002023c010202ea32ee02018b022e040701018001034002023d04002f33ff0184067203030e080235af7c06030401fc0303060830060133ac04086503091325080101fc0303011d050201fc03030618050201fc0309030401ff03060810050201e233cd7c0f0b0a060201fc030c0c0920060101fc01020918011f070135af01910f07040201fc0311130419060136d701020702191d023c0900348301012f850102432eac049003012eef02f001a003010180010132cf3010760401328d0271030130a301042eac03ad02613b0500,494) else (if page<44 then (0x26019a261907030710080202ce041e1a1805034e01fd3f0513050301fd3f0502110960070130a302ce401f5e050101c03f06030815060233d018070415110708060902030903050d030c0f070a10050c026c26019a0f120519071a04015b0c0133b50e020302d3328f100810050233cb01032f6f32af0303019d5a2fdd01f908050202a42619070a15060302a5251905020a100502590a0101f72fb70284040f0904055709012e338f0818040230f301f9261907050501993f050202180f070207050c0e0217071f0a510a011001b0102f06031018080233ae18100850050132ec30140c0718034e08015d01c0011a240702080b1b0a025d01c0112e09081016080207029d071f19050607050c0e0217071a0f074a0b0131ad01d00a0e040501d0030e030601c02619070307070306090308261206040518070201b40101f62ecf019001cf290711090201e80306081007030e48090130fe02cb0106050c0e19070a0709190d0233c901020c091201050708111005140e025b2e32d80e0a16020f09050a0a0c0202cb0f09180f0908100f030601470d01061220112a460601019d2fd502023801c003041f021e020711263a10013c0e3138040132a7102831040101ff030204083006013291552b03012ed44302b34804042ffb01c106083a0e282021090133d01107060317071a02033b0b020110071104091f090f08030e100f0a270a0201ff03020418050201ff03020c040301ff03060810200601039a0206010508040408040a02056502144005000180010132e15201f807141c12780801172ed9018a01c03f05040831400a0102043c030103f001020404380301040c0202080830030133ad01fe061329430603041c203f0400,631) else (0x1fb04031e040233ab01f807080217060201b533a97c018304045c32fc0185730705042d33a901f9030533d801857406040435ab027e051105032d33a901f8070a071007020199070f02020e060234a2101068040534a77c07070e0c17070101ff05030911050201a00f02070a050231e901ef19030530270f0208090b0235ad0184010b100716070132f301910a0b15050103880c11030d13060135af018912030301ff090f0414050201fc030408040401fc03090315050335af019704050f0c060133d851019304180502019e32a929061f050333cd7c070718050333ef070f1004032c5b01f630d90188771807042c5b32cf01ff1107071108022f8502b301800e320503018834a70183071a05035c2d32cf0192026407111009032d028f2eef038b281801021c03060f0c0201f708061b0708060133ef070f02101106410800048a0101338301022d338102022f32ff0202019d3291020231fb0180020131b7057b030133ac067a03010411100306110707021703020c08024302a40304053309070301c03f020601df20030204087007012ed44202a50f4805023c0e020232fd40086904012ed402e70f41070465070101c03f030204050303030108151b07070401fd0f3005020218070202d205020a0707020215110a0301c03f030e04032d3001c00f0504270705276401c02619050502a50c03090315030903090a042f30ff01c044040501c03f05030501ff030204040402a42619070208060306051c170a071060400900,554))) else (if page<47 then (if page<46 then (0x40404030101d127020301e010080403050120010310010308020245040007071a0f1907051d4309014401801c100f03061c100f090b01018060100c030306070101e01008070302440700038a0180020140027e03014004020202027c030140080202020678030140100202020e0202040c0202080870030140200202021e0202041c0202081802021010600301140d021518101246080101b534a50477040201e333cf086f040233d410644004015b34b60864023e060135b2185f04040202023c030102060202040438030131d240330233050134a50477100402020e0202040c0202080802025b2d33e0450183030507022d35aa03020330060135b2047515040235af01830e03022ff602cf7c0c0905022fd9029010203710062a080135d80677200402021e0202041c020208180202101020030101fc03030618050201fc0309081005020389030b0602040a070201ff040d0709050201ff030613040333a1306704051b060101ff0c0c0a040201ff110704061a060134d00f020707190601019c2ee90386202048060235af7d0c1208180601318a01800806320502318a6f20022f050234a70c70072117410700,433) else (0x32f91b322e0402338c08020433930140213005015c34af0a403905030f403106020622070101f0080703040602060103021c0701368b0728070919060101e0180703040612060103020c070131fe01e0030d50012610090901338620403906050132b601e0031c03063c0702018a308d02d0072a10050a0306013b0c0233fc054039040301e0100f030204480700018001011001020801020220020104a0180201200102080102021002016020020270010310100202100808030101800103200103100404030110100202100e020218010308080202180103080103020602470400018060100e010504460800018001012d31f102bc0324293b24080134b9063107440502100102080102042002010b040c04110501200102080102041002016020020270010310100202100802027c01031c01030c0408030101800206030133f006020d1011060210100202100c020218010308080202180103080404450400,353)) else (if page<48 then (0x393010534a906018001070120070110010308021e030110010308041c030101f708060a18050130fc02d813483f050234f901032f33d47a030302eb25422004021010020231d101fb0735095706031808020233d1010401e333cf019e030333d413018603035b34ce1f030335bf010434e801045b34e60204348e010433cf019707030333e7671906011006015a32ee040c0190050301f80712060a050220010308020e03013680361c0d040120010308040c03011b02d10189200402081802021b02d10199030332ef01020309150c204f090330a402cb01020c1c052029260a031b03cc021c04031010020210010308080803015a30a402f10a2010071206250507070d0120010310020603012001031004020202020449040032f4180701019105015b3587020233d2010233a701022f33a50180030133a106122a6f050101b530bd02c7406105013395010401b53393020432f41f0140040201b5339301053b050233a1063c1e51050131a50401d10b10123e400801338701e20e22040231a701e00e0a37123f070132f91b2103031b10113f040235b70a403130480600,416) else (0x1e00b060b0309294f080101e7090c0309171c070231fa0201de100216270c4509012d31cf4001a01c0606181c090202b510020d0918100c44090101e0100c03033e060231d101cf110b17013d070202850808080403053c080231fa0201de10021606030201de10020d050401e0100c0309050301e0100f030501e01c020601f00c0303063806022d34a30f05100f03011924400b0102c5080403053d060201e0100f0939050233cb110b44123f06012c5b01872fcb01f00f090c0c06010f0a263e0f0102c4040c020a030405330a0a023201ae0b070d031009160a02083b0d0101ad100f04433a0601181b03d10302180386662e040132c51b02ce018c02081b070101f00c03091805011802ec019a1404011b03cc08160213060101e01c0303060806012e901b7d01d4090a0914043f2610050d012d33ba100183040233fa010433cd027e030231fa01e70642143d024c080001800101181b02d1018d22050120010120010204010202100201602004030101f00c03030160200202700103101002020c0202030101f00e020201fc02014b0400018001015a01b430e75d01e718400702019d31d9503f04025b01b333c6221d050231e1771003022d35b0020334dd0182020334bd0273030336823702030808020201e333d70186030333f60f020333fe010433cf010532f50187020435b101070120490600,506))))))) else (if page<73 then (if page<61 then (if page<55 then (if page<52 then (if page<50 then (0x2bf080601073d3d070131cf01e01e060138060333bf1402070f050119100f0a070201f00e01054102060233bc06110416100f0901390a01020c090a0f024738080101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e0301200103100103040878030101cb04111c030947070120010310010304400202083840030101e0100b04033e3b07012e52020201ad4f032e04012d34a30c0309180c140c27100b020c04200301100103040818030135af7c0609101406016001031010020233af01fc0f0c295b06031c041003015b34a70c76011d0f070120010304020e030101895b33c640600202030d09012001030408080301600103041c020210100202700103100103040c040301018060031c03060907022001031002024d0400181b02cc0201b10501181b02d101ae040133fa010233d101022d33cf0180030131d101db0c090c06060301db0c090c0303017d080102bd010802b8010802b510020a02010907022d31cf01e0100c06060301e0100c030306780701028605040c020a03091401634c0c00,415) else (if page<51 then (0x1b02d10189030331d501e0100f4101160703100103038666091010050104a001020180010320020e0301181b03d11d0402018001032004020202020c0301018001032008020202060202040408030101d7181003020351070001f00f030204050201f00f06031805010180601f0302040850080003af0102101002020e020180030120010310047c030120010310010302087803012001030240020201bd23100e0140060101d7190f413705010e022003011001030208180301101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e01050478070101e0100e01053c060231a902af100414050331f801e0100e0a050301e0100e0109050301ed060c0207050301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22090202ab0e0a080f050418200902010e091801051a1111090202a6100e06040705042810400b0101cf0e101101443d4e0800,385) else (0x35e818361c040101e333cf01800303028f33d279040e14060101f806011110050132f37c150a0b050134cc1c040756050001800101080102042002011e0101101002011801021c04080301060101018219d60209018219d52002085806021e09021c010233c801890d120402180802020404020102550200349e01022d33f502022d33f3018003012d33e8086124050104030b0103120601039801050394010503910105038d01050388040311100501359c01022d34f102022f33d4019d0302349901850202349e010433f301042f33f1027e04022f319702b10d0102070702070f43300d0201e134e40f0302329401e01f0908032d013f0a0a0235c6010334ef01035b34ed020303a6010403a30104039e0104039b010403970104039301041804026218050333e701800604025406000180010130b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a3046703025a01b52eef02d2081b0d1917380a0233f83e2f0302602010510400,379))) else (if page<53 then (0x8021e03010804020202021c030108100202020e0202040c10030101b52eef03833037050260200202348101042f33d47a030302d83842030301b52eef03b31f040308180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f04022eac03902337040334d001045b34ce020433f6010433d47a1807015906002d2ec50180030132e02e029d0f090d0b04031904032c04210f012d5b34a22068040b12080101f807030e10050101ff030509070906012eef01eb6f200831181f03060a012f2ec1047c040232f3710b071d04580700018001015a30a403a35104015a01b52eef02ca04232a1818090301875a01b52eef02cd0111121119181107070e0201875a01b52eef02f11119181107010204220e0106022003011c01d201f906051d06011c010130fe03da1a030135aa2020480e140601028f2eef02ea070a072011111d130b01080103021010030135ad7e06010b0d0a07015a30a403eb0904011801022c33a00c090a0e06011929260b031e020803010401011e0102180802020602020101875a30a402f10a071108290703250c0201f80106030401f9020411100502028e01e32ed41b02da200831181f0901570d00349c01022d33f302022d33f10180030135cd69020235c838361c560500,477) else (if page<54 then (0x33e76d020234f0066703025a1313030132eb0e3249040301ff0302040810060130fe02cb090609100201051a0e081a1c0e0235a90f314908060a0701045a1c030435ca6e080402046007000180010102041c030104041803010210020208081003016020025f040001fe01050408105e07000180010104021e0301040802020206180301181b02d1018d040204100202020e02020808100301602002022d01f931e1280305090b0803041c0403011c03eb02020180010320010301f92f8503ce1c04032eea1b03cc051902025d080035af7c06030301fc03030e10050135af7c150f5c05002d34ee02012f850102432eac03f003010180010130a302da40084e05012eef01042eac03ad024104017c040202020220030118010135af7c0f0c0a05011c01021e020403011e01021c04020202025b0300349d01022d349b02022d34990180030101d001fc020401807c02012105012f35831e621e050101b4329328030401877131e0370909171107090301b432932b0418070601349501042f3493067a065a060001800101028f2eef02d33d233f590700,407) else (0x1e01f03020438060201e01f03020c050301e01f0306040401e01f05030501ff030204040401e01f060308050331e901e0011e09040430080203110b0903050c070307050508060524070201e31c0903050f06031404060b070821070206070a070504081818090233cc0408170406201040090131e901e01f09040430013f09010201fd050705020529023e0a0102ad0c130903080c24080201e01f090b042903070231e901e01f09083001023d090101e01f060338050301ff06030830050331e946019a01250202061609040196019a0e1104050b07050196019a0e1107020803080546019a1f07020902131a090332af019a010e090e020206160a10050d0231e901e0030c19030516110a040b0201e01f0306083306030603040a0707020404181b023b0d0133ef01045b33ed020433ce1f0140040234c8011030040231e94602019826040616021d02390c01338c0818062238060102a80e1109040430093709011503020401070a260a360a0131eb01de03030909040a020206080c17070a34110101e007180c040501e01f0903082d0f3108011f03020c121e0109082e0a0101a91f060b33112c07011f090b042c12060231e920281001971009201803040e0c020e11090f11180708062b0a0133c9030c190305161109162a0b010703090804291807021f0302043807030e2809011f0908010e0a181808025b33ca2304120c180712090201f92f8502da090e050c191f090333e8071119070315070332ef18070502020f29080401a001901f090f050630fe02da090e050c19070533d0081704061808100f09030c0309070504030d18100c030a0d021f050c010e0a170111070a02019e01c90215100305074109035b319702c80e1138090127090134c20103135a26030130fc02d3186804023395016118040134c26d13600400,672)))) else (if page<58 then (if page<56 then (0x34bd01042f34bb027e040231d9018012030234df01033485010333d4018902035b34bf7a030333ce1f01402f050334ba40310e040335b1010403a6010403a20104039f0104039b010403970104039301040c02720804035d34b10c740604026408000386010202ea0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c02020808700301023e0202043c02020838020210304003012d018834a5047720060102021c030135ab027b08040202060202040418030103b20103280102071216030203b2190f0302020e0202040c02020808100301048931e1043d0403028e33ac04402d150a070108650a17096106001c03ea020134c00102349701022d3495020233e901025b33e70202338f010234af010333d4130180030101e01f030204087007011802e702316c050133ef01045b33ed0110040202e7021c1008690601039159600300,344) else (if page<57 then (0x34b109710602066a07000180010132fa2b4f10040108020e03010804020202020c030133cf050182030232fa2b57030208080803011002060301100402020202040301019d31d930203e050233d70277030333a74f0f030201e333cf018707016906006f2ee50202592ee3018068040001b733d4018c03010180010106021003010c010133d90180020234a90878080905010801020e020803010401010e01020808020206026703005935bb020101e333d4018d030134e601022d34bd02022d34bb018003015b34b2082063050134ab7d060f04012d32ab01ff101117500407090135aa040b046605000180010101e333de4031130501080102041002010e01012d31ab01f00f0a0631331009020801020c040803010601016f19e802077119e7086806020e07020c010208080202040402010265020034e801022d34bf02022d34bd018003012d34b640310a0e0601339e427d06040135e601022d35bd02022d35bb020234dd010333d4018d02640400,369) else (0x5b010334b301025b34b1020201e333d701800301028e31c401e7180534060132eb0e12204908060101b732eb404906027007000180010102040c0301040408030101b333d40240160502020e026f04000180010104020e0301040802020206080301040c0403011002026d04003694010135e301013481010133d30101019d32e6020132d001010188010135aa200472040133d010205e04017132a3020333b40c024104017131e0402026050133e3010232c620020133e8010204b431f01b0301100101080101040101026b02002d35e702012d35e502012d35e302015935b7020133d917400e21050103ac31d90180030231d101f80e1802200f31080230fe02cb260217180928080230fe02cb031c07042d0808210e0b0134b109403106080601358a010334e101032f34df02032f34dd02032d358b0204018934af0204018833d502018004023591010435b10709400403358310053b0403359301055d34b8202039050234a9087803035d31f102be0940050434b720203108050234b109205702066a0700,391))) else (if page<59 then (0x18934a90180030101b633cf067a040101e3319702b00a020339070233b2010632ab010631cf01f80d1b040332a601fd0c031920060232822901f80a1c02021e40090134a60a031817090c3408012d34ba0203018934af09400402319902b0180707042d31080133c901020c090d03201d230a0130f701f80f0b0c4121070134a30e1a0f12070721080234ff0d124107030e10080134ff0d12291807050d0f780a00018001010206027704000180010134fe10304c04012f358306750805010402060301040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135d9010135ad010134ff010134d6010101e301025b01022d34d4020133fc0101018001012e35a2670301349e01032f33f10261040103dd2ed803914604010801010401010273020001e134d50201358d01022d358b018003012f3583020301b633cf018003023585067a030232cd02b00e0a0707041e400902338101fc0608064f210406720a000180010132f620402804012e01b401f931de110927180e03170b0135ad01042d35ab027b10050102020c030132ad18039a4b080502020602020404087104002d34e102022d34df0180700400,445) else (if page<60 then (0x1c0201e0109050131be010203a7010203a30102039f0102039b010203970102039304020101c020100f040201c02018030301c030020401e010080703050101880201b40307380721080202d81a0f110807090f090201860b00018001012d35ab066d0a0181060030810180020131d302040539040e2808012d34a6211b2808100180080001807f020035ad01022d35ab01807e040001800101181b02ff4d040201ff413b027d050035af01022d35ad0180030133af01fc0d2611050233af028306260c0540070133af01fc0d024431060133af01fc0d1244210601338f029c0d262d07030e0c090135d8010435ab027e03025b31cf01f807110e02203a027c0b000384010202ec010202cf0102020202022d35ab02010180050135aa060218660501024040030101cb04021f0c03033e110901018119d60205018319d504027c0406017c01030202027b040001fc020121040230e31b02cc1e020203600801181b02ff52040101fc020141040201fc03020401fe01212040050102ff330d103505011b6b01e01f050438131309011b01b201bf110f0a100f0a0d7a0b00018001011c03c908030102020479040035b00102358701022d358502022f3583020234ab0180780300,455) else (0x5b32af019f1f3a050402ac0718023805042f8501b301c01721050401cf0108019f1802201805045b32af01b707231706041001c0020701a618022804063e010701d80a02070607070907050301c0380205121709060106060301d70a1a0404030703021a040803020c0e021e1a070502d7021e0218050211080207070a100f121e070420010707050b060401e11707050c05022d2f2d31ff01d709100f3809032eea1b516a018f1030111f090301af121f03052f8501bb019f2404062f8501bb01c0031d0505018d0401cb040d05055a01f13f0908100f070302ca4603071001030b0803308d02d70a20040633ca020c090e0a160a1009050a01b60a20030d060502ca0a160a0709050a080302d1121e3004042817030707100708080301a71a0906330504029f380705041808050909020f05050f08071b08080806080c0212200601060b060302b61e122104045602eb0e010910080608027901c02e0208071f0703018d0401bc04120a04100b07020101870d0033e6010133b801012eef02f055030101d719020401e0100807040201e0100e030301f008060141050101c0300807040201c038060121050103821502013f05050710010613080101c0201807040201c0201e030301c038020401e018060111050102e8191003031c110803052d34da120707090f070201e9070907080b060102f9080703020c08070202df100e0109060a070101c020100f0901860600,530))))) else (if page<67 then (if page<64 then (if page<62 then (0x319c102d04281c01a80c0310090309040e020f1103030b0109070c0503130a0a0401cf0107019f29110305328101d40305120505070f0208071f0d0202c9100f110807100f080207090f1907090f07080222070818090f030403090102b30806015e05023e0102221ab60203221ab50203202002021e010201c0201e01160502300103101002020e01022d1ac602042f1ac5040c0402380103180103080802020602020101a004030a100f060301b4030a1004052f01b1040c010e060301b7010801a70a040c040b06030401dc040c010608070331de0198110e0a05042d2f2d31ff01e010060531a701e0020702be0a0e030601c1030b02080504328101e010030507060301e010080106050331a701e0100803050401e0100206328101e702050209020441090231a701e0100b04033e07025f010a019907070a100f1130080231f3018801b61a0807110704018801b60a1f020f0f07037501af020f31050401c0032e03045001a807210f1206045001af110709170a0e08030106120f280504319601e7040d040401910e0121160a06040f01a0073a04052d32fb020732a101c03003050199072120040531c401c02e020807060301f10703042105020804030d090204251c09020a3505050707090117090202c9010702bd01071001b010210e050402d921070710110101870800,496) else (if page<63 then (0x2f8501bb01c303063801a81003073801ab0d0b04190604018d0401c308040d1007030f05230305190f20030410090619040504060707090f060201c31a020501bd0a160a18050301af1120070a0e0602028809100f19130603019f1034100403141104080703090703019f241d0305043401ac0c04040719100904018d01d603070907030c08022d02e303180404038907030e0a030b07020c0804030c0a1507030a01b60d040f0a1007040e01090e0a161109050a0a02510291100f30050301af121f030431d02817030707170703328801cf11071921060402d908200305018d0401cb040d10060402e120070305308a01c0200804030907080302ca3f0703071106070301d70a1a04040302ca460307110505019401c0042c01030307031a1f05010805021001d010080a0706032e090301875a30a402cb030c1605060403190711070f02038902030517030403050a0a0138010201c03806010523060220200202180102300103101002020801023e010301c03f05042505031e0103319601f008071805030e0208030101bd031d0a18050301c0200717011106020b029d07050c140e0a04060c02080e0e0201af1819100f0503200b050703050307080101c020020501af18191004041e120e01090606041c140c0309040f07030289083007080505070104010133d817020305070f11080331e801e1020831a00c2d4801a80f2116020f1f0301870d00,525) else (0x1ff030e0b2a0506300107100f1203063801073f0307070709060301b718240507050212061a10040301b7182903040609060b1e050401c2272001170106070201cf080a1a04030a0707050704060202b81f020f08071f0212090130010220200202100102380103180802023e01031e010306021003014201b607120f1a0721080201b718260a04040711010f1a07060401b718290601051c0702029d08080a0b1202090201030109180e0201b001c33c03044902b7022d0e050301c03806010509130702029e41070e040f060201c0200f0f0109060218070804110504050304030e1f06030804240804030f07010185019f07183a0504019f2237030407111335040407052b030501b201bf1029040401c02018030401e10e0907040333d81007021e110e0205090202a937040c0c0703020d090102be0117020f050301e010090604030401ec0405030338070201e019060533050202aa0e3a080403029e18290e011e060232c503020c1005042d01e332be071f022f070331c401b60a081720060332a101c0271804032fd81b4f01fd020903090c20130b0301b709310e040301c0013707040301f10a0418040202ac03300f09050301b7093f0315050201f0080703021306025538019e0119050602bc010838019f09100f050501c10619100f0a01870700,488))) else (if page<65 then (0x60220030102ba0503071e2306022d32f901df030501af300205061b0f030502ab1802080a0e0208071907031f090101c0300807051d060131f202b10e013003150919090102ba1509011127060202a022201c04020c12200a18050201c0350a050c07060201ac01be020f2f050301c0031d031b050301c00f110717011807010c10030503042c16080133c9030408160b160a080401875a32ef030c160b070f0208070e0d02141f02065c019a01020507170401081d0f0614120101c020020501d7091e010513060102a71806010e050331a701e00e020807060301e0070909040402a7150a08060503110c070804300602019f180c142805022d32fb01c038040432a101df19030401cd01db02060e10019f3b070505073011010707060301f107030410050201c0380601050c0d070201c807180139050301c901076001980711103806030185019f071804360603019f2435030302b4190f052405036001980711102006040a0e0208071106041c0c110c180503019f30020501b718020501cf1811030501c00f0205100801061205041e01a2013707050402b00106071a1a060117090301b0071831040401cf010701b70107019801a618022f050402c9010602bd310205110709170a0e060402c93802051001b030030601e92008030502fa010602ee010602e5070709071201870700,499) else (if page<66 then (0x401ab0202082910070404019f3d10040502d40420030602ec0107029101070401dc040c040b060301d6070d130a150a070302f40403090403080306090101c020100f04031907100502050305080201c0201f030401c030020501e0100f03042c0b05030c05040c141c0309030302040901210612060e050201c0300f03035b59338d071129070806030a0101a7013711031c0602318e0d1a0a0e0a0e070201880a00018419d40201018419d302015a31a701c801060817050507420b0110100202180103080802021e01030e010306024003015a33951102023e06015501d60110090f060301e0100807053d060102a40b071e12050202aa110601210f30070101cf10190601052b070102b6010702af050901211728070101b70a040c040b20070201f709190f0818060232ae01c3080704040804030d0b04110f080201b728080a040302b1070831040402b8081021090e060232a101a804030a02051c1c090302bd100206110e0208071906032001c018070514060331a402a50106050c3007042d32fb01df0305338701d0020501c31c02050a0e0208071108070331c401b60a1f120504070402a507073a01070709022601ca0f071008071b0509022d32f901b7390b0422070120010201e0100f051d050230100202380103080802023e01030e022001870400,490) else (0x3a4e01aa07050a122608030291010f0807190603019d30a901c02905020807032d32f901c00305018801b60a31040401c50106019f2912070721060101a71a0807031f1f070101b7280818040301c0010507060b380404060b10030503110d280404040309040b031607031e0a0101c030080705050201c0300f030401f0080703021c060102ac3f0a07010609070202b13f030e04050830030204080703060902182703020c07050418090101d9080106050913070101ff0a0e0a07032d07025001af120620110710080201e3028d432ec70830025e019f300a041b02d112070302132908032f850107028f432eac01b301c00505432eac23019001a61a200704432eac1b08019001a6290705019801a60a0e020807111809031001b01028070907110801321404030a041007011801a83f050507070504090f0b01050304030e1f060302c910200f040501a201b20e310e030d070301c03802041807080429050434a307070a1021170704029c3f030e100706031f1a0303091504070302e9600301030e0601380707070310010d080101c020180705050201c0201f030401e0180703020c060101d70910030501e007090f040401b1040c040b0335070233c90718181907180702019101ac142803050f070231d527074d40018f21090f0702130c0a0e030283111e0f0109050908010801d80808080a050336080a01019f2808210404019f1031030501c00106020b01091820060501c31d10030401e308050f040301c1022d030501c30429030c050304019b04081c19140b030601880b00,577)))) else (if page<70 then (if page<68 then (0x1e9201803040f060101ab110722040502d9010601e9010601c52018030402fa0e0907050a060102c0010502b33709200402080403210309060401e130be02e80f020f180702029107090f19100f070202d908180810070807080102ca0711101a011d010909032d02df041a0103060804018a0a0010100202080840030108023e03011001030804020202023c030120200202380820030108021e03010804020202021c03011030020220100202380810030140020e03014004020202020c030108380202202002022001030818020230010310100202300103100808030102b30806011f2018070233ac28020301c02010080705014001032004020202020403010197101020260201890700328101d10f100305070702328101e0100801020441080102b201060401d10b100f050301cf14100c04030198071a030501e0100807040301e010090204050301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e300701061b0f030401b71a0807031d060231f002d6020807110f070202a507111028072101880800,417) else (if page<69 then (0x19f1c25030301bb05201f0402019f340205061d1e01021206011001010105041b2418060301be40020401dd0a020501e0071701060e060102bc23081601070d070101e01e01090b050101c0201f09090501019f10410303019f1031030401c020020401c7010501af1819100f050234c12a0711020c06021808020201cf0828080706060104010102018b020031a502a50e020233300701210c01f003090309130503130b0302bb30070927050101a90e01090714060413029d0e01091806052d01f00f0901170313080313029d0e0124040f0a080231a52e0601f00906091206160406260d012101fd02090315200e24090102e002080b040202f7010402f2010402ef010402ea010402e7010402e30c0222040103090318090309070301e130f602b00807020f070202bb37020402e3070908040202be1e0204028910080719050302891807051405034801a8070809011703130a0a03328801cb0806012f060401e130be02e8030501cf29110304080403210c08071f080102e30e03021d050107062a030502c91f1907040301cf2e02080205031c080102b82b0c091b050102b811380304150318090c0807051a09011a02b1182711070916080102bc1d020401e107111038050301e1030c1504030d28080302d90f1217040330d60a0e021e0a070907090202d9201803040f018a0700,499) else (0x420020101c00b10081c050108180201201002023c0410030101c020100f040101bb0c2406040240010320010302b13c060510050304020e0301400802020206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101c01b21030201c0201c030201c030020301e0100c030401400103200103100202018d04007e01e704060e03013d08017e01e0110b0309060201e0100c030306380701030c090c0c200321080102c5010602c0010602bd010602b8010602b5010602b0300c030918060101c007191c03050201ae0201e01505020111080101c0201c03030e060101c01b2103040d0601019f1c25030501c020020501c11f1c0309050201c0201f030401e01c03030608060101c020010f010e05070101c020100f040301cf18020601e0070907080302018c0800019d32c6020132b0010101fc0201700401400101010207150605030105041802011d330801300101240101220101019f1e2a030301bd0327180402019f1e301204020214018b0300,389))) else (if page<71 then (0x1e01f0302040806011c0407110303010306090102e80b11030502e0100c03030604019008001e0240030120010310010302043c030120083803014001021001020220020101c01f110f051d060108180201212010030101fe0105041b050240010320010302040c030120080202040408030120200202201e020230010310100202300103100e02030101c020100e01018f060001e015020701053c070101b001e01e030501b001f0020601e0100e01050438070102b20e33030502c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060101c007370105010b070130cf02c60e200310060201c02002050183019f0d1e161e0604019f1e2a17010906022d02bf043a04051902f3041a010306070201c0201f030401c03e020501e01e01050408060101920401a811071c041a05020301070d01141d0b05030c03018e0800101002021b02d1092004031c01030c0440030120023e03012001031001030408020202063803014001021020018d0300,388) else (if page<72 then (0x1f30c0907140503030309090c0f1d1f080140010310021e030101f00f03060734060201f0030c091f1c060240010310041c0301400103019d31f62a0303100103019d32970908040207110106181907070202060202040418030131ef0103433196400302103002022f85038a020320200202200103101010030131d802cb0711071819100f090140010320020e030102c0300c0309070602400103200402021c03080429030c0701030c090d121c12070201b90720030401c019071906050201e007110f0a10050a080101c00f300302041f0702329001041018020201fb04030d040232af01034001032008020202060202040103019f302d03040301ae0201db120f0104070202ed060a0303050201c02019060208060104872f8603a909070501328302ec12020705060101bb14111c0309060201b7181118070503019108003698010101e0100f03023c060101e0100f0306050201e0100f05040301e01f020501f00f03020438060101c0300f03021c060101c0300f09040201c03f020501f00f03020418060102ea32f91b3711050101c0201f03020c060101c0201f09040201c03f0302040801900700,430) else (0x404020102c841020302dd010402d9010402d4010402d1010402cd010402c838040304014001030802020301524201bd030e3111100101950a0002a4090f0d040402ad0f0409030839070102b025020502ad13090308043507010302bb0c0a02020212080202bc010602b9010602b4010602b1010602ad010602a81804031130060102a10303152905040402c70904031904061e090102b937040c040301ed1804031904060604140a0102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e10060101bb14200d0309060101c020020501cf111c030306060101c02018070302019407001b02cc020c04031b02d1092004021b02d119030310010301f00f03020310060202b8050a100840060120010310023e03012001031004020202023c030102ee050a1008053b07011b02d1290303200103100802020206020204043803010504072003020427080132cd40020220200202018731fa020301f72eac038a03033010020233ab0104019d3290020431fa070920040101f0030c091b1d1f01910800,399)))))) else (if page<85 then (if page<79 then (if page<76 then (if page<74 then (0x240020110300201380820030140010308041c030103c0010240010308100202040c1003012020020233b501032001030818080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806010197060002ba010602b7010602b2010602af010602aa010602a718020507030e0a06011107020703040a0a05060b02a60417060402040e300a0106110a060111052b0801010504180601110828090105090106090108092009024201b607031e1a07070302aa191c030502c3040216060111070201c0380601050c10070102ca0106051c01110a04060c060a0d01071101060a380602241d0201091201090801029f0816060201090828090202a7050901070801112008080b0101c0201e010504060102b70318071105030f02ab041404060b032d090207111335040301b70c1d1807050202cb2817032104030196080060010108010204400201103002012801012401011e01011001013801023c0408030140010304020603013c010238080401950400,388) else (if page<75 then (0x8023e030120010308043c030101f807030528050220010308010334c6010433ef010401b53393020402be010502af1801100402020e020204010302bc0f0904030c060202af010602a81d07030402ab2503080430060101fb04031520050201ff0305280828060130fe02cb0304110c212208014001020820020101a907070a0e221f070102b007070a0e23060201f807051d200502021e02010201f80104180b150b1d090131d1020601f006010809120d0811170d0110010232812001c0071107190710090101c01f1907030d060102af28020602c4081904060e0b070131ef400202083802022f85038a0203202002022018020233ab1010030230fe4f01fc03040811040205040504180f0f0202a8021e1d04060e03080901400103200206030131d902cd041844050201bb061f011e0502018b0201c03d0502040602110a02400103200404030133d0081007020216180d090201b90720030401c01907190602060101bb061f1f03010199070001e0180703023c060101e01807030301e01d0211040201e01f020501f80703020c30060101d71018110729060102b93807030e10060102ae37041404030402a4021e1d0401050e080a0201c0201f03020401980700200102084001970300,462) else (0x33ec04033b040110010202af1c020930050101e01e01050417060201e01e01050c0f24070101fe01091b040301fe01180c1d23060101b001c0190422050101fc03041e1f21060140010201fc030918210502040102022002010818020102de0e0511040132a001a9030408160b20070e0a0101b90719071906060120200202201c02023e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a52040301fc0309084b05033c01031c0402023c01031c0202030101b001c0201e040201b001e0020401c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c02011130060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d020109180701221d030608110203019a090001f807030213050202b70304011048060131d101f807050c0e4107011808020233d001045b33ce1f030302b70718030333ce0916030334bf010433e801045b33e6020402a616020402ab11070140050120023e01990400,397))) else (if page<77 then (0x40010302100202080810030120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe01050408300601232001de01051a06040216200b0101e50218050c1719070101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440030101fc030c0c093f060102f0010220010304023e030133e8040739040101fc0303250402200103040838030120010304100202020e0202080830030102b11c0308042c060103031e040311060202b41c0308092706014001020420020103901e020101f90309020c0c0429080201fc0318102805021010020102c3101904060e060202a4111f1d0309070701202004030101e01f030609022d070260019c03091f280d070201bb06200304018101c11d03160503070103ac01022001030202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a83c03030915060102a8010602a53c03030e100601432eac03ad02019c05006d01fe0160040120010201fc031111040201fc030c0c0a05020401020240020131e801e103041e033d019b0800,432) else (if page<78 then (0x1c0300807030201a4070035b75202011c02eb020220023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c020208083003012f850104432eac02ea0303202020030140021e03014004020202021c030140100202020e0202040c020208081001a1040001e01f0302040830070102d2050201090707020215210b010309080b03060b040d1c0a01018b01c31c2003060602018b01c03f06031806014f3c01c0030319051b08036a01e41c0903110311080204111017030e06020703021c1703020c080202cb07070a07071905020a0a02018b01c1023c0404018b01c31c20090503018b01c33c03060503018b01c03f030501c0011f1f05050401c03f020603060718080302040803018b01ff060308050201c11e20050507100701018b01c31c201105030407092804052d34a6042117030e070901a00a001e0240030102f0010220010302043c0301200103020838030102a20d130b35050120010302100202040c0202080830030101e00502170128060101ff0504152022060102ea2102023e0220030102041c03014001030208180301018b01c03f05040811019f0800,431) else (0x2ba010602b6010602b3010602af010602aa010602a708060121050202a7040406041e06020a05050401180207080202a609050a1e0320070102ba0e0118061a09070102a3030e102805030711101b0d05030b02ac070c040531a402b807030502b30a022e0807060201b70930030401b70a2f0b040301a6070034fb01015001010801020440020120010201f00c020301f8040320040101ff110709171c060118010114010101f8010611311206010e010102b00d23100c0501400102380102040802010c1ad802020c1ad702023c0102380802020404020102b445020202bf41020302cd010402c8010402c5010402c1010402bd010402b8380403040140010308020201a50400029f0c0903100c25070102bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c1808011302a4020308040e1112130a0102cc010602bc0c041904060e070102b00c0305070c10190c090101a903090c031028090801010e09181908060301c03107010605060101b7092718030201a40700,392)))) else (if page<82 then (if page<80 then (0x21e0202041c020201f8070315040301ff030213182006010c030507150c0318080102d90110180803021308012e30c1028a02280f11070133b30102400102081002010191071011040301fd07130e040331d101f807110e0220070201ff060230090f060102b0010632ab01f807071a21060201ff050c100120060202b106050231050302b70819170a05020201020199072120010e0601291001ec030d170409100406090c0132cd01036f31e04003020838020230100202019d31e0020402ac370203019d329007030302e30205090805015001a8070a07013707022e308d02c91f04030f0c180419050201f811010609171107080101f00f03020736060240010310020603014001031004020201c0013007030401a9070001f0080703023c060101f0080721040201f00807031e050201f00f020501f80703021c200601019907091604020c101009014f01fc030408090e02031411080c0101c0300f03020401a807001001020801020240020120200201380810030140010308040c030140010210010202080201300e020238010308080202380103080602030101c03008060101a70600,424) else (if page<81 then (0x40838030101fc030903152f060101f00f030618230601100103042002020818200301400102300102041002010e01013c01023719920205391991020836050201ff0418052b0502301002020c04020132b301f0010d010918070401f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101f00c020401f9030321040201f00f020401fc03091820050102a40a030f2015060102a1030a033405021001ec03030109072d080202b30a171010100601339001026f32a3020201f72eac039d03022f851a0383030202d90c020e0226060233b20103019d32970c0201ac050002b0070302024906015b34aa10030234aa010402b7010402a40709030208010334b10104018901b532fa030402be010840040110010308023e030110010308043c030101e5020809073006012d32ab01f8010605032d32ab01f8030421060201ff03020c040301ff060b10040201f807140d040231f302b007070a0e022f080131d101f80721012e060134e3010333e0010310010302ba010402ab09020308202001a90400,405) else (0x21e0202041c02020818200301018731ca0203103010030140020e03014004020202020c0301019d31e0020431ca300709040102060801b1040001f00f03020438060101f10608050537060101f00f03021c05025b32b301f1020c050402aa010732b301f001020b0109070301f00f0306040301f00f020501f10e05030401ff03020418050201f00f050517050201f00f0309150502060809010f0820070131d901f0010e0918060303030903120504030309090c0c03070201ff05040118050301f00f090316021d07017601f0060903061f070201f00f0a1806050201f00f0c18040331d901f0010e091803041909010503050410080f11080133ca0608190803150801b009000e0240030110010302083803011001030220020208182003013001023e021003010c0101010501050c01092609090101ff050108040301fe010504053a060240010302080803013e0102301002020e0201af030001f00e010938050101f00e0121040201f00f020401fe01091820050133ab040f03016f32c30c030101c03e0105040801ae07006f32d202010c0440030101fc03031504024e0201fc010414060210083801ad0400,432))) else (if page<83 then (0x1f80304030e310601080103021030030102a4021303022501f8030411042d07012d32ab01f80711050332ab01f807070a10060201f906051309050231d101f80711040402b007070a0e050302b007070a070702210801080103022002021010020201f80705130a20060102130a061d050101ff140e0e12050101ff05011b1d050202b7070a070702170a0801083802023e0208030101fe0105011b20060201fe01061c021d060202040b10061a060201fe01051c0719060201fe0105012a11070701210401fb041805041705050a014001030204020232a701fc01020605013501040a014c0401fb030b0a2d030801400102080202010501050c070320060101b70a0003b1010101f503070e33050101f806011130050101f8060121040201f807020401fe011110040201ff0810092005010801f60105020a080d1b0801b60b004201014001012501f8070315072707010a010140080201380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002be041d02010901b2070002c950020110023e03011004020202023c03011008020202060202040438030110202001b10400,431) else (if page<84 then (0x1fc03030e0729060101fc0303011d050201fc03030618050201fc0309030401ff03060810050201fc030c0c09050201ff040d0b0520060101fc030319040301ff0301180c050201ff030e130419060102a1030b010b050b021809011401eb0a0a0d03110c080130bf02b102031306071c0201bc0a00338301012f850102432eac03900301020240030102f001020401030220020201fc03110b0620060102f520080e04013c01023e020403010402020101fc03040d111f0101bb08004e0201fc01040d3207016d01fc03030301fc020121040201f903031e0320060101ce02110e02170701ba08003c0101020e300301021e0202101020030103030903020418170801380802010401b902002501f8070302020139080101f80703020c30060101f107050c040401a907070a070722070101f80703021c050201f807061b04022d2f2d31cf01f807060431d101072501f8010611050301f80705030401ff03020c040301e10106070a10060201f80711030d0502042501f80704055b31cf01f801061106042d32fa01a907070a0e0703019907070a07070220080102b007070a0707041e080101f807031e031d060101f80703022b050202b007030411050301f107070c05050301f80714041805020b02a507030418060302b70302020a0e111101b8090006024001b70400,493) else (0x18010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c504007e01e0100c030306070101e0010f01070705070101e0100807030201c4070002023c0301020602020404380301020e0202040c02020808300301021e0202041c020208180202101020030101ff03011d040201fc03090810050201fc030315091b060101fb04031e040201fb04111004025b31cf01f906110504042501ff08090e0217080101fc030c1c080c060101ff0819030c0801c10700038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c0202081802021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a01be090004023e0301380101020e300301021e2003013c04020140020201bd040001fc0303060830060101fc0303090c2901bc0700,398))))) else (if page<91 then (if page<88 then (if page<86 then (0x2b70718030333e8010402af010502ab11070110050120010308020e030120010308040c030102ec09200302081802021b02d119030310100202100103080808030120010310020603012001031004020202020401c9040001f0080703021c060101e018050211050101e0180703020c060101e0100f03020401c8070001f80601300401100102080102022002012001020801020210020110100202100802021e01030e02080301200103100404030110100202100e020218010308080202180103080103020602030101e01002043201c607210208060101c7090001b001e0100e01050401c608001001020801020420020120010208010204100201181b02d129040201d31008080c050110100202100802021c01030c0408030101e00711030201e01008070401200103100206030110100202100c0401c50400,316) else (if page<87 then (0x20010302040c03012001030208080301021e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c042003011001030408180301101002021c0410030101fc030309150f060120010304020e03012001030408080301041c020210100202100103040c04030101f00f05040118060220010310020201cd0400181b02cc02310501181b02d12e040101f00c03041d050101f00c030918050101e01c0303060801cc070020010204010202100201101004030101f00c030301101002020c0103020202030101f00e020201fc020101cb040034d301032d34aa02032d34a8020301e333ce10030234aa010402b7070903022d34b202032d34b0020332fe010308010302be010402ab010820040110010308021e030110010308041c030101ff0305101805012d33ce200302101002021808020233d01f011001c90500,333) else (0x1f807030e1005015201ff050c010f060101e1030301110c0401d8080006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d7030001f8060111100501040f0c0401d60500080102042002011e0101101002011801021c040803010601011c010218080202040402010201d5020002b0010502a504031110050102a20d11020b050102b11805060401349c01022d33f302022d33f1020234c6010333ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c0301100802020206020204041803011001031b02d1091010050103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f0302041801d007000e0220030110010302081803011e021001cf0400,324))) else (if page<89 then (0x2d34bd02025b01032d34bb02023389010234b101032d029132fa030302be010302ba010302b7010302b3010302af010302ab0c0201e4040002021c0301020602020404180301020e0202040c020208081001e104001c02ea020101ff030204081001e0070002041c030102080202040418030102100202040c0202080810030101f8060111070501021e0201df040001fe0105040810060131cb01fe010501080d0601de090004021e0301020618030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090001e133ec020131a901022f85010201892eef0202432eac02f0030102022003011801011c01021e020403011e01021c040202020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c1003010818080301200206030120040202020204030133d018020302a40711070101d90600,355) else (if page<90 then (0x2020201fb040002020401f90400020404030102060201f7040004020603010404020108020201f5040035b501013589010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f302002d01b633d501f2040002020c03010206020204040801f1040002040c0301020802020404080301121ac60203121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed040008020e03010804020202020c03015b34aa02030808020202b7010402a4070108040110020603011004020202020401e9040006021003010c01010801020e020803010e010208080202060201e703005b34b6040301e60500080102041002010e01010801020c040803010c010208080202040402010201e5020034a40d01020b050134e601025b34bd0201e40400,315) else (0x1ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101f1010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d02000290010102880101028402890200,278)))) else (if page<94 then (if page<92 then (0x1cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d0010101cc010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001da010101d5010101d1010101cd010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed02a70200,278) else (if page<93 then (0x196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a9010101a5010101a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b9010101b602cf0200358a02cd0200,280) else (0x19a010101910101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c01010197010101940101018f038d020001a8010101a4010101a00101019c0101019701010193038902000197010101930101018f0101018b010101870381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019902f70200,278))) else (if page<96 then (if page<95 then (0x6b01016701016301015f01015b03c102007201016d01016901016501015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200,247) else (0x3701013303e902004f01014c01014701014301013f01013b03e102005101014901014501014101013e03df02005301015001014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015303d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015901015601015203cb02006701016401016001015c01015701015303c902006901016201015e01015901015603c702006b01016801016401016001015c01015703c502007003c10200,218)) else (if page<97 then (0x2d33a302002b32f902002b32f702002d32c902002b2ff10200152df702001804e702002d2ff404cb03003504ca02002f01012701012301011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501012e03ef02004301013f01013c01013701013401012f03ed02004701014301014001013c03e90200,232) else (0x2b37ab02002b36ff02002b36fd02002d36fb02002b36d102002b36cf02005b36cd0200018701015901012b36a30200018701012b36a102002b35f702002b35f50200018d35f202005901012b35c902002d01b602015901012b35c702002b359d02002b359b0200029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d102000396010101b301014301011533bb02001533a50200,175)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460).symm
def seedValue (i : Nat) : Nat := bankIn (if i<6246 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<6246, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨6246,0x36a1ac9d37e6e849610106d032416009804382000f2057,27,0x28f4b310a551dd6342068d113b25b8505068e96721d5034144c309d21dcc3470ba498651a543430688184e1cfc3458c2f1856⟩,
⟨6246,0x1ac9d37e6e849610106d032416009804382000f2057,30,0x81053c0e3a60fc41a152e1a222d5472e8e5b1114218c53d0e5930cc005c7488e9f2ce4619473f0d161a5434406860ea81dcc3470c2f1856⟩,
⟨1725,0xd64e9bf37424b08083681920b004c02000f2057,56,0x1c3c39649e6094d218c42d885d82e0146208882b586bd14ca60fc543053a0e3853c0c1e983c2f985e9077e8efe1e1861986828e911d3e5a8418a05b022764b70c270dec28283474b390e7e1a2c6100aee0d1e1d5026184e90ee61a385d24c32985e30ac34a86880d0c⟩,
⟨3333,0x1ac9d37e6904960c8058026010e08003c81d00d4057,38,0xbd498141f8a51b02018eeb208211846658d071ce614e870f011d1c6206d82be8e591d223a7c67585b01bd8505068e96721cfc34586950d0c17cc2f38ba4986530bc61586880017⟩,
⟨6246,0x375624b08083f01e209804001e40d606102c015c092040,23,0x19242fc071d192220d0614152e0c5c31706888d5d1cba396c445086314f45c8c6f6098613a43b98ba49865⟩,
⟨1405,0x6b274df9ba12584041b40b004c02000f2057,23,0x60f077f053a1a0a15f4c330b27179c1af47540ee61a383a7cc2f113b25b839f868b18561a5434406861840⟩,
⟨1725,0x3593a9d07883801b40c905802a413208704001840b0057,17,0xc98191e1ad439595711996402882590222e466194c2f14142ce4615895192b8⟩,
⟨3356,0x6b274df9ba12583681920b004c82000b0057,32,0x1e1449c084910bb214460f0bbe17a42f003bf477d8efe1df23c3035e92b821ca44ec96e184e1bd83440a0a16721cfc3458c2b12a31a3a4904aee0d1e⟩,
⟨6246,0xd64e9bc4961f006402c010007903a01a80ae005,25,0x146c1dd6332c7398d07023a06d87188ceb0b6037b0a0a0d1d2ce439f868b0d2a1a182f985e7174930ca6178c2b0d10⟩,
⟨6247,0x359224b08083f010007903581840ae049,43,0xeac324839617aa2ea86b085f8192228f041a0c28149054b83170c5c152a34446ae8c1b1cba396c72d088a10c629e8b8397230b6039f868b0dec164e3a7c754098613a43b98ba4986530bc61586950d0c⟩,
⟨6246,0xd64e9bc4960c8058026410e08003c81d00d4057,13,0x18112f4c61987a48f6f002e5050b390e7e1a2c61589518d1d⟩,
⟨1405,0x3593a6fcdd092c2020da05802000f2057,56,0x12f44e8ca28137f28404f149ec0981308a2964c1f8a8629e060f4c1e17b12f483bf877c8f0c30cc54b87570eeb1a46341c70f0e311cb2619c75409d21dcc2c9c5f38be6179c3470951857d1d223a7cba4986530bc44ec96e14141a3a59c873f0d1630ac34a86880d0c⟩,
⟨6248,0xda86c8f37424b07e83c41d00d506482c415209803c81d40b0005,11,0x4e3c9ce13e41c1005f470a8a522d426194c2f11f7⟩,
⟨6249,0x6f5f37424b07882c415209804001e40ec07402c015c040005,13,0x13e814b260fc52505380a0c14f051e01022e9216c096e13e6⟩,
⟨6250,0xd64e6e849610107e83541920b1054826010007902c015c040005,28,0x15a860fc72c80720d0661a05290a9f30d23464775966a1d223a7cb5096e230ca617818a05b0282859c849113e623ee39f868b1856⟩,
⟨6250,0xd64e9bf37424b080836819209804001e40ae005,29,0x13e814b260fc29c05060a78040875406921dcc61a838a986530bc16c096e0d2a1a203430aee0d1e12444f988fb857d1cfc3458c2b0d1d⟩,
⟨6250,0x6b274df9ba12584041b40c904382000f2057,29,0x11c22f3a17bc98e8f5e202a3e0895c12a330d43dcc00b85b022764b706f60d10282859c8aee0d1e27cc47dc68e94800afa39f868b1856⟩,
⟨6251,0x19ba12582b8158086,7,0x53c0c1e111c1dfc3be889d92dc⟩,
⟨1405,0x1ac9d37e6e849610106d02000f2057,48,0x277e447c83392f6191e3ab88208bde17aa348c70f0986023a38c472c89d230ce3b985f38be6179c61a800b986b290c4f709ed057d1d223a7cba4986530bc33ac2d8113b25b861386f614141a3a59c873f0d1630ac34a86880d0c⟩,
⟨6250,0x3593a6fcdd092c2020c904c02000f2057,58,0xbed938d2a7a31189ce0e081cb239746888c972b6e32446258c492cbe59a83568ee609fa3aa070a8eac130c332c239810201f604642b580df0e3614e47488e9f2d425c8cc32985e309c37b0a0a0d1d2ce439f868b18561a5434406861840265a4c1498092fe25b8005c789857d⟩,
⟨6252,0xda86c8f53b9ba12583b01d00db06482e01600a904001fc0f207503501840b0057,30,0x6488c4d2b4431242e204fa2a7a16d426e910e0b9a2eb05550e081c32385475617232eba16c089d8dec260a4b706868d191a0e5d24c32985e⟩,
⟨6253,0x33fa1f60f806d82fc0fe07d03e01e20ec07403581920c005d02c015209904382000fe07903b0178074039,15,0x5944af8897415922acc73c0fec208051ac4c0957714b226185250991⟩,
⟨6252,0x6b274df9ba12583b01b60c905c02c010007f03c81d40d4057,14,0xc360e591d223a7cc2714141a3a59c873f0d1630ac34a86880d0c⟩,
⟨6252,0x6b274df9ba12584041fa0f806482c0100057,45,0xd111cba396cc360a3c30da34646868eeb2cbe54b4b3517492eba6194c2f0d1e282839f868b0d2a1a203430a77130525b82a14c22961725465ec0c0a97a430225e98811186a1a3a3c4c2be8e8d30ba6158b390e9f⟩,
⟨6253,0x6b2737424b08083c41b60c103c81840b4011,8,0x84c10b8c2f18561bd834a898292dc⟩,
⟨6254,0x6b274df9ba12584041fc0f806482c0100057,46,0x62595b7189e3f0063e8404080661b4686951c1dd65c8c73f0d16309c37b0982930225fc58547be12a322764b70c1a97a7204461a868e8f130afa26184e90ee630d85d24c32985e1a543a34c2e98562ce43a7c6880d0c⟩,
⟨6255,0xd64ea773fa21d07f83c41dc0ed06483001740a904382000fa07903080e8072036,14,0xa5f13ba208241944c0963b14b22a4c5250a48282859c8c2b0ea8⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨6250,0x3593a6fcdd092c2020f806482c0100057,46,0x56a0b551cb228f4c37946c2a5c5988c371577130c3aa04e90ee630d86044bd317a420443a44ba4986530bc44ecc2714141a3a39f868b0d2a1a203430a77130525b83c4c54298452c2e15f4c350e8d30ba6158b390e9f⟩,
⟨6252,0x337424b0a003c41b60b105482000f2061,28,0xc9c0c1432288590d141a0c3488a4a085c2964732040327d04f708fb93da27cc248818a05b022764b709a894ee2c2e5854b0b0a85⟩,
⟨3333,0xd64e9bf34824b06402c010e08003c81d00d4057,2,0xc330d05⟩,
⟨1405,0xd64e9bf37424b08083e0100057,23,0x341475418671dcc2f9c5e7186a30d83c4c2be96e230ca617873f0d161a203474746985d30ac59c874f9840⟩,
⟨3047,0x6d43593a6fcdd092c2000fe07e83681920b004382000f2057,27,0x3ea838a871a0e561ab46248d212b68343468d8eeb2e466194c2f12dc309c37b0a0a0d1d2ce439f868b18561a3834a86880d0c⟩,
⟨3355,0xd4ee6e8496160078834419209804001840b0057,4,0x1930323c6909571⟩,
⟨3361,0xf883a01aa0d006482c015208a,3,0x55308899114⟩,
⟨3047,0x1ac9d37e6e849610007e83681920b004382000f2057,29,0xe5d1cb234445f3946f1d223a7c73c146e1a42577068f113b25b8505068e96721a3634706950d0c1a206138b91986530bc39f868b1856⟩,
⟨3354,0x36a1ac9d37e6e84960ef06d032416008704001f40f2057,21,0xe1e1462594052a8eeb1a103468ba48d1b1a3834a86860d10309c39f868b172330ca6178c2b0ea8⟩,
⟨3047,0xd64e9bf37424b08003681920b004382000f2057,34,0x624945f18b834446ae8e5d1cb234687730be71d223a7c73c146e1a42577068f113b25b8505068e96721a3634706950d0c1a206138b91986530bc39f868b1856⟩,
⟨3047,0x6b274df9ba12584001b40c905802000f2057,39,0x8882b582e00e3814e8779983c2f3e5e9077e8efe1df23c305f3946e1a42346c68e15dc2d425c8cc32985e1a3c0c502d8113b25b86138a0a0d1d2ce439f868b18561a5434406861840⟩,
⟨1729,0xd64e9bf37424b08003f41920b004c02000f2057,15,0x1b0468d871b2e466194c2f0e7e1a2c6158c270d2a1a2034307898be7⟩,
⟨1729,0x6b274df9ba12584001fa0c905802000f2057,47,0x10b835a8403193048346658c8f218c518483295442c764c0cc0897d030505f0889197a92f4c5ea0bd297a420441b04b91986530bc44ec96e184e1bd85050b390e7e1a2c61586950d101a1857a4a7716151ee63c4c5f38d1d⟩,
⟨3354,0x6f5f37424b06d826010007903a01840b0057,5,0x1020e3614e400b8f13⟩,
⟨1729,0x3593a6fcdd092c2000c905802000f2057,35,0x313c64c0c912b44312489197a92f48408868d09861d50274877306c11e264c14a770be72ce45c8cba4986530bc44ec96e0e7e1a2c6158c270dec1a3a34a86880d0c⟩,
⟨3047,0x1b50d91e6e84960fd07883a01aa0c905882a413008003c81600ae020,22,0x9df904120ca594088f8e1e1dd614e06890d191d5c0408c34986830ca617889d92dc002e61ac9ee13da⟩,
⟨3355,0x37afa41cdd092c18009804802000ea05801d00c0040005,7,0x29640be868314a42a7cb5096e2⟩,
⟨3047,0x6b274df9ba12583f41920b104c02000f2057,39,0x3990532983f0a7014f00810d1b10e6213c445086314f439645f387151d223a7ca0a16721a54343049113e623ee5770c360d102dc46194c2f0d1e002e61ac9ee13da1a3a39f868b1856⟩,
⟨3355,0x2000fd07883a01ca0d506482c415209b,11,0x540097b12f330544f909c6138f2c8e55009ce15ef⟩,
⟨3356,0x359210007e83c41c00da06a83241740b1054826c132087,28,0x1fd647089721092201251f8c13979820da3e0888f93e422764f989ed11f727b83dccaf792a324824ae0820963b1a365050b391856⟩,
⟨5007,0x3c81d00e006d03601a00c906002e013c09c04c8240110087,4,0x2f3a47087af1015⟩,
⟨3047,0x3593a6fcdd092c2000fd06482000f2057,40,0x1930323c35a957119964e3c38b85ef263a347095c12a317ce5c8c2d812dc309c37b0a0a16721a5434309f311f72bb861b068816e230ca617868f0f7330d64f709ed06c11cfc3458c2b0d1d⟩,
⟨3356,0x1babcdd092c1f80f105882a413008003c81840b0057,21,0x13e814b260fc29c05060a780408349071530ca16c096e092227cc47dc00b986b27b84f687540ee6⟩,
⟨1722,0x1ac9d3789984960da06482e816209904382000b0057,23,0x1cac80486ba2f003e0888f93e42ce4617889d92dc309c37b068813da27b839f868b18561a3a577068f12b8⟩,
⟨1722,0x1ac9d37e6e849610006482000f2057,36,0x271e53a82f7931d0d744ae09518d1c130c27487730be71ee661acc3613dc23ee4f689f306c12dc45d24c32985e0b604b706f614141a3a59c873f0d1630ac34a86880d0c⟩,
⟨1729,0xd64e9bf37424b08003f41b40d005d02c013008704001e40ae020,47,0x467899f8f95221a447c322943e0cce14f035f86a602025a84b91913b25b837b06a60d0c2bde6050c07946f305451c0a0a0d1d2ce4570c0ce8bdc2bb83478c328e7e1a2c344472e8e5b1c62067c00b8bce1a201ae8c2f1856⟩,
⟨1729,0x6b274df9ba12584001fa0da06802e816009804382000f2057,12,0x1f541c5439586c125b83440a0a0d1d2ce439f868b1856⟩,
⟨3047,0x1bd7d37e6e84960f10688260100079030815c092005,9,0x12140e2a067408e0ccb0b604b70c270dec⟩,
⟨1729,0x1ac9d37e6e849610007e836816009804382000f2057,15,0x40429c071a0d822f9c00b96a130ca617873f0d1630ac34405e706ba⟩,
⟨3047,0x1ac9cdd65dc49609803c81840ae049,7,0x15ac176871c0a740c502d81840⟩,
⟨1729,0x6b274df9ba12584001fa0b004c02000f2057,15,0x15ac176871b0a721b0477f183c17ce0c502d8113b25b834405e706ba⟩,
⟨3356,0x6b274df9ba12584001fa0b004382000f2057,39,0x2b5038c86de26bc4850395819d0238332ca378d1130225ef872e8e5b2f4c5e9c7188f49033e3dbc00b986530bc16c096e184e1bd83440a0a16721cfc3458c2b0bce0d744a8c3608d1d⟩,
⟨1705,0xd64e9bf37597712588b03f81f007e835416008003c815c092020,16,0xba81aa4b91986530bc16c096e0e7e1a2c6158c270dec1a54344068614f0⟩,
⟨1705,0x3593a6fcdd092c2000fd05802000f2057,46,0x4e989811c6242ec56a0a5921b22c0437487180e561aa4c22983f150c53c0c1e95dc3078609cc0797a41e263bf477e0efe1df43c3068e12a30d825d24c32985e1a3c44ec96e0d1028283474b390e7e1a2c61585e706ba⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨1729,0x3593a6fcdd092c2000b004382000f2057,58,0x80298140a061caca3383ab0d6a0388ad2839617aa2ea868784fe2b6e324451e0c28189229203170c5c152a34446ae8c1b1cba396c72d0d05002e5a84b8397230b604b70c270dec28283474b390e7e1a2c61005e706ba1d5026184e90ee60d525d24c32985e30ac34a86880d0c⟩,
⟨1705,0x1ac9d37e6e849610005802000f2057,57,0x13a312f45140c35937f1d5c3bac9ec13c51a46341c70f09811c62396452c8ad4308a4a8c578983f17ce2a18a78183d30785ec4bd20f131dfc3be877c8f0c0d8227485938ee60d523a4474f913b25b8505068e96721cfc34586950d0c17cc2f3835d174930ca6178c2b0d10⟩,
⟨1729,0x337597712582b815806b,6,0x7320a65307e53c0c1e8a7a⟩,
⟨3333,0x35edac9cdd092c1800ae056024010006b030815c092030,11,0x2b5038c842900d2100c36083140b6037b000b986b⟩,
⟨285,0x6b274df9ba12583e0100057,51,0x4ee08338c8f1d5c41045ea8cc31ce6348c70f011d036c38647188e591a0a005c6a6186b30d84f708fb93da27cc24883548be6179c1ae82be8e912dc45d24c32985e19d616c0c270dec2828347473f0d161a543a34c2e98562ce43a7c6880d0c⟩,
⟨438,0x3593a6f12584041fa0f806482c0100057,64,0x1e083ff036e86df0e561918356932d26a23124aee15f12a7a5500c0d110e22204fb04bf89a1159217345550e2c1c10386470a8eac147829286838d191a1a2c60775965f2a5a59a8b9197492eba6194c2f0d1e0b6044ec96e184e1bd8505068e8e7e1a2c34a8746985d30ac59c874f8d101a1839a0c22011d⟩,
⟨1405,0x6a742c00f1070034419208003e81840b0057,6,0x6278c98191e3124ab8956f⟩,
⟨1705,0x69bc4cc24b0e403e81d00d80680324110087,4,0x2b6e56887ad8f5a⟩,
⟨1722,0x6a744cc24b0b003e819c08003e81840b0057,6,0x6278c981896323cadb8dec⟩,
⟨2621,0x36479bb10004041f80f807883a01c00c906002c015208a04382000f2058,9,0xa3d2cc42928a8e0b1830883aa0773185e⟩,
⟨3333,0x3593a9d0f807301e20e806e034019e0ca06482c015a04c,7,0x5190b1d943b188c3124c2b1672⟩,
⟨2621,0x3593a6f12584041f00c9058021c100057,71,0x100c232872a195a1ab462e0d051a1a3baca970a3d22383e5c0ef01e420c61ae87f6128b0d524bf89809305265a53b89a895e91a105e98bd4001a208041387b980171a3c50504c317d12fb85fb0c0a183622204fb04bf89d22e92347489d92dc308804742be8ee6036c34a8746985d2ce43a7c6860dec1a20613873f0d162e466194c2f1856⟩,
⟨3356,0x1ac9cdd83f018008003c816004001b,14,0x41b067810c4174454d0b3514942c6074f96e230ca3b98c2f1856⟩,
⟨6246,0x1ac9d37e5244961fa08083f01f00c904482000ae020,36,0x1dce4c74213050d07a015ac3170a3c0d8434646868eeb2a5c3470b91974930ca16c073f0d161bd834a86880d0c023a3aa0773185e1d1a6174c2b16721d3e60f08728d1d⟩,
⟨438,0x1ac9d37892c2020f806482c0100057,45,0x40b07a015ac51e0d191dd654b858c06dc30cc437887290bb30785e9077f0f0c147a609888813ec12fe3aa04e90ee6036c5d24c32985e22764b70a0a0d1d1cfc34586950e8d30ba6158b390e9f1a203430c22011d⟩,
⟨2621,0x3757a6fcdd84041e20c804001e40b0057,11,0x54b87758b181a0e2c987188bce2e9261946860e68⟩,
⟨6246,0xd91e9bf3fe10107e83c41800ae04d82000f206a03481840b005702080e806001b,27,0x297c97b174e14ca5a9843a0d110b64220430d8e220ca422643418e19153e28f068c8eeb2cd43ba4b71174930ca61786860a4a⟩,
⟨438,0x6b274de24b08083e0100057,49,0x12f614c02994ba718492d4c2a5442685b21a32382c431064a0c362a6859f8ea8166a1a547731866168a2a0858c13dc27b44f9849101b6147a5d24c32985e0b604b7073f0d161a3a34a8746985d30ac59c874f8d101a186108734011d⟩,
⟨2621,0x6a742c00f1070034419208003081600ae020,5,0xc98191e1ad4ab88ccb⟩,
⟨6246,0x6b274de24b07e83e01920b004382000ae020,31,0x408894597e92f52348488a181130281af051e972330ca617868f113b25b861386f614141a3a39f868b0d2a1d1a6174c2b16721d3e344068601b6⟩,
⟨3995,0xda86b274de24b08003f41e20d606482c01520980438184082021,12,0x1f3656d07d50fbb241a1b8c36e12dc282859c8c2b072b⟩,
⟨6247,0x24b08003f41e40c906082c01520a0,6,0x9ad910f2a064fd889d92dc⟩,
⟨1725,0x3593a6f12583f41f00c9058021c100057,33,0x403241a1ca8816932d29dc4d4435e92a31f3610a458c18670e56619868f12dc1cfc3458c270dec1a3a34a8746985d30ac59c874f8d101a18611008e81b6⟩,
⟨3995,0x6b2753a1f008003f41e20e8070032416008003c81840ae020,8,0xd7828f4b91986530bc61586950d0c⟩,
⟨1725,0x1ac9d37892c1fa0f806482c0100057,37,0x72a265a4d445e510a007a01b9021485541630619c3958f9b3078603cbd217801dfc3c3035e913b25b861386f60d102828347473f0d161d1a6174c2b16721d3e04740db0c0f⟩,
⟨4141,0x3593a6f12586a41f00c905802000ae020,46,0x68686ad1dd6312489491232f4c5e90a36946e30284440c2214140afa37b0c2717231cfc345857d110f22764fb04bf89d21dcc5d24c32985e1a3a2dd468e06bd023a34a86880d0c1d1a6174c2b16721d3e16c096e01b6⟩,
⟨4141,0x1ac9d37892c1f00c905802000ae020,53,0x3d00ad611a851e06b51a32343477591291dfc3be885d904e205a2be85ba8d1c0b603aa0887946d28dc605088813ec12fe2748ba4913b25b8611008e94141a3a15f477306bd1a543a34c2e96721d3e34306f60d10309c5c8cc32985e1cfc3458c2b01b6⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨3365,0x1ac9d37892c1f00c9058021c100057,43,0x58eca1714611a4a1ae8891930529dc5e90684104e282806d82be8dec309c39f868b1723130c605088813ec12fe274877306bd2e926194c2f0d2a1d1a6174c2b16721d3e34406860d1d22764b70c22011d⟩,
⟨1725,0xd64e9bc4960f806482c0100057,39,0x2c0c38f0b180db8439485d97a41e083c30692872b205a444088793ec12fe274877306bd2e926194c2f113b25b8505068e8e7e1a2c34a8746985d30ac59c874f8d101a18611008e81b6⟩,
⟨438,0x6b274de24b07c02c0100057,53,0x110a270425e866593a629241ad457d0b120e584444b2814ab278a343c757097f1dd6295458c0e1e1a46274c6838a1a164c2f987188bce0d7a5c8cba4986530bc44ec96e0dec2828347473f0d161a543a34c2e98562ce43a7c6880d0c1cd0611008e81b6⟩,
⟨1725,0x37af9bb070030010007c03c81840b005701d00c004001b,22,0xb8c16a70c0616c835686c20c9c343c41b0a3c0c42216454f86830d225b88b9197491a1833ac5250b18⟩,
⟨1822,0xd2166ec15c0ac,5,0x851109a21d0c249842⟩,
⟨1766,0x13c09c0480184082021,3,0x1b982018429⟩,
⟨285,0x3593a6f12583e0100057,33,0xee90d7a347037305ef263a299438f0a8216304f708fb93da27cc24880db011d1a543a34b390e9f30ba6194c2f0d0c0b604b7073f0d1630ac37b06880d1d⟩,
⟨438,0x6b274de24b07e832416008704001600ae020,21,0x12f00d723d247b992dc282859c89fb8d1d2cd0047451e8dec1a20613873f0d162e466194c2f1856⟩,
⟨1721,0x1ac9cdd092c2000f90740324152086,8,0x2afe501c7898efd30ac59c889d92dc⟩,
⟨1725,0x1ac9d37e6e84960fd06482c0100057,22,0x38d81b62b004aec6a094d0303c5e9c7a48f730d723440a0a167227ee3474b340e7e1a2c6158b3d011d⟩,
⟨72,0x3593a6fcdd092c1fa0b004382000ae020,51,0x12035692f5250e343497f92f71ede0b8077594d00ea84e987a49828209e6074bf491082f526040c08980f30281af808e00172e466194c2f0d1e0b6044ec96e184e1bd85050b3913f71a3a6100b340e7e1a2c6158b3d011d17c82f3835e8d10⟩,
⟨72,0x1ac9d37e6e84960fd05802000ae020,27,0x175035f183c301e3bf878600482e466194c2f05b022764b70c270dec28283474b3916681cfc3458c2b011d17c82f3835e8d10⟩,
⟨3356,0x19ba12583e41e40e806d03541740b005482400c2021,7,0x4af888087150e3044ec96e072b⟩,
⟨1725,0x6b274df9ba12583f41b40ba058021c100057,50,0x28182b609ca0a8826e85c41d5c2e6c64c01902834323c624900c2f5248509090ccb1e923ea87b50d1c2bb85bccb91986530bc347896e03140b6061386f614142ce44fdc68e96681cfc3458c2b167a023a2f905e706bd1a201cac0240017⟩,
⟨1725,0x3593a6fcdd092c1fa0ba058021c100057,30,0xa5d949d26065e9090c982c30403d2420190051ede10b838d902e2c2a4c1435e92dc1a205050b3913f71a3a59a073f0d1630ac04743958048⟩,
⟨1725,0x1ac9d37e6e84960fd058021c100057,18,0x7ed92412bb81c68a7706bd1a3c3440a0a0d1d2ce459a073f0d1630ac04743958048⟩,
⟨72,0xd64e9bf37424b07e82c0100057,21,0x71c259660f0c0d8f131dfc3c3035e80482cf459a089d92dc1a20505068e96721cfc3458c2b011d⟩,
⟨1725,0x6b274df9ba12583e41e20dc06b03401920b0054821c0c2058028813004001c,38,0x6111065130c58ec23a8c4601be14e42da961525fc4c08982932d2b003d68be817d82fba5ea0bd297a41e9233087b996a130ca61782d812dc282859c8c2b13f73080005c624984e⟩,
⟨3106,0x33480f1074034019e0cd05b82c01520980438070030010,10,0xbbc97a820ea3f247c90f6a22dc100c287053a⟩,
⟨3365,0x1ac90cc03e41b40d605c026412c088,4,0x2124490496495dc⟩,
⟨1725,0x6b274df9ba125840416008704001600ae020,63,0x39e06460ab21f24196820185b52c2a4bf89810d252fba5e10bd417a41e923fb07b78c2213ac03e0a4e8986191e2f6c5ea8461179c1af4624862e1ade1ab435a86c20d8a5a84b91975d30ca34782d8113b25b861386f614142ce44fdc68e98401dcc01206868eeb2cd2047473f0d1630bc61586880017⟩,
⟨3106,0x6a742c00f1070034419208003e81840ae020,5,0xc5c18921ac4ab78ccb⟩,
⟨1725,0x3593a6fcdd092c2020b004382000ae020,30,0x66106b10a721aec8258c221ee62f382c38be41a821af4b9198651a183478c270dec1a205050b390e7e1a2c4fdc08e8d1d1dcc0120c2f1856⟩,
⟨4141,0x1ac910e03e41b80da06a8334192094,4,0x245454f0ac015ee⟩,
⟨4141,0xd64e9bf34994912588c04380f907403681aa0b005482000fe07d03081780b0020,34,0x110853205c042eca4e898608042f6c2308bce205a49143050c490c5c35bc35686b50d8459c8b50972330ca6178c2b03140b6044ec96e184e1bd860f8bd2183c⟩,
⟨1725,0x1ac9d37e6e849610105802000ae020,41,0x10e5217e14e85e714cf0b0e2f906a0902d2bdc5770c1e181630365e907898efd1dfc3be478606bd1a18347889d92dc282859c89fb8d1d30803b980240d0d1dd659a408e8e7e1a2c6178c2b0d10⟩,
⟨4141,0x1ac9d4ee6e84960f106d02e01600a904c021c10007d03081780b0021,20,0x18b83124656921219963c80bd30f491ed41c6838a972330ca617896e0dec282859c8c2b072b⟩,
⟨4141,0xd64ea7737424b07c83c41b40b0054821c10007d03081780b0021,9,0xf4920183dbc81694142ce461589fb872b⟩,
⟨6246,0x1a9d12586f836c1980b004041fc0fa07c83001740b80500278132091047822010e08003e81840b0057,12,0x24b25274b05924726641ae884d10911f203e487cb0f93⟩,
⟨6248,0x3593a6fcdd092c2020b004382000b0057,48,0x18b832b46248ccb21084218c3317842ef25ed8bd817a82f483d247b781330e365854982932d29dc4d4481696ae2e46619496e184e1bd85050b3913f71a3a3b98024152c1a1a3bacb34811d1cfc3458c2f18561a201cac35e8017⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨6248,0x1ac9d37e6e8496101058021c100057,30,0x999615265a4d4480507151e923ee87b98bce17c83504c3400172d5c619468814142ce439f868b13f7023a3474773004830bc615839586bd⟩,
⟨1725,0xd64e9bf37424b08082c0100057,19,0x429096490d90e381c60c1e17801e263bf878618680e561af489d92dc1a204fdc08e8d1d⟩,
⟨6248,0xd64e9bf37424b0d4836816008002c015c040005,27,0x1aa008e06c4179c5600a0398112f525e98b9198650b604b70c270dec1a20505068e96721cfc345808e8ee600906178c2b06bd⟩,
⟨6248,0x6b274df9ba125836816008704001600ae020,43,0x5274a5e0bdb0d6a343477594d9209e6074c08980f0d5004703620bce27383dcc81c0f4930d057b8aee172330ca34782d812dc309c37b068814142ce439f868b13f7023a3474773004830bc615835e8017⟩,
⟨6249,0x1ac9d37e6e84961a906d82c010005802b8080032005,29,0x6ad19763124ad11125130c332c07d81192d425c8cc32985e227661386f60d1028283474b390e7e1a2c615835e94ee260a4b70bd217a9⟩,
⟨1491,0xd64e9bf37424b06d832416009904001600ae020,21,0x5d3198415f4b9198651a3c16c096e184e1bd83440a0a0d1d2ce439f868b011d1dcc0120c2f1856⟩,
⟨284,0xd64e9bf37424b0d4836c16008002c015c040005,26,0x354011c0d882f382e9853930d26044bd3172330ca16c096e184e1bd83440a0a0d1d2ce439f868b0ee600906178c2b06bd⟩,
⟨284,0x3593a6fcdd092c16008704001600ae020,25,0x4610232100c5e705391ed43dcc7b78f4902385854c34186530bc37b068814142ce439f868b185627ee047468e8017⟩,
⟨284,0x1ac9d37e6e84960b004382000ae020,30,0x66106b10a721aec8258c221ee62f382c38be41a820470b9198651a183478c270dec1a205050b390e7e1a2c4fdc08e8d1d1dcc0120c2f1856⟩,
⟨284,0xd64e9bf37424b05802000ae020,33,0x6a80ba81b106a08bce280e60f0c0786b91e263bf477f0f0c02385c8cc3285b022764b70c270dec1a20505068e96721cfc345808e8ee600906178c2b06bd⟩,
⟨1491,0x3593a6fcdd092c1b40b004382000b0057,30,0x68e0717242851b8c0895c3209e323c7758c981a1a57b881695dc1a3c613868814142ce439f868b13f7023a3474773004830bc615835e811c⟩,
⟨1492,0x23010e864031810007903c41d00d005d02c014009c0488228110087,6,0x8c08f161f1051b48929814⟩,
⟨1491,0x1ac9d37e6e84960b004382000b0057,45,0xc4f19303124647921224281750bbc976a2f505e94bd20f49200a3dbc099871b2c2a4cb4a7713510ba65ab8b91986522764b70c270dec1a205050b390e7e1a2c4fdc08e8d1d1dcc0120c2f18560d7a1cac08e0017⟩,
⟨72,0xd64e9bf37424b058021c100057,32,0x3040405888807151cb23ee87aa8f731aba2f383840be41a82174cc2f0e911d3e44ec96e0d10282859c873f0d1630ac4fdc08e8d1d00901af4395811c⟩,
⟨72,0x6b274df9ba12582c0100057,20,0x25921c70a03983c1e263bf477f004802381af489d92dc1a20505068e96721cfc3458c2b011d⟩,
⟨284,0x6b274de24b080836816008704001600ae020,29,0xbce17b6342035a86c52e4637b09fb8d1d3088343468809860d322a6877316681dd659a458c00482a58047473f0d162dc46194c2f1856⟩,
⟨284,0x3593a6f12584041b40b004382000ae020,22,0x8258c22179c2f906a0811c2e466194c270dec1a205050b3913f71a3a3b98b340e7e1a2c0474c2f1856⟩,
⟨1491,0x3593a6f125840416008704001600ae020,57,0x145a277e4470b1d960b1a0a311c86117a630285f70831904e22203dcc5e70bdb0d741ab435a86c52e4644ecc270dec282859c89fb98441a1a34404c3104012fe1a6454d0ee62cd03bacb348b182a58047473f0d162dc46194c2f185600903474a77130526024bf808e12dc⟩,
⟨284,0x1ac9d37892c2020b004382000ae020,39,0x5f44354911018443dcc5e70be41a82174c982811c130c1a6454d0b181dcc3baca9616682cd25b88b91986530bc44ec96e184e1bd83440a0a16721cfc3458c2b13f7023a3474c220048⟩,
⟨1491,0x1ac9d37892c3e20fd07a037016008704001600ae020,30,0x62486ad2b683434a7e0eeb274c60a0827910830206044c0a172330ca617889d92dc309c37b068814142ce439f868b185627ee047468e811c⟩,
⟨438,0x6b274de24b07e835416008704001600ae020,42,0xa28119b1f2e410088e149d25ea50f8ad198292b4a570c8278c8f19223bac64c0d0d0d6a332c35f05d30d7e06d8b91986530bc44ec96e184e1bd83440a0a16721cfc3458c2b13f71a3a0470af7011d⟩,
⟨1491,0x6b274de24b06d034016008704001600ae020,42,0x5ed86b5293a3434a5e0eeb29b24e70827981d22106044c0798140d501b105e70d082e46619489d92dc309c37b068814142ce439f868b13f71a3a6110024011c2bdc047477301b62bb83478c2f1856⟩,
⟨438,0x3593a6f125836816008704001600ae020,21,0xc8f2b4a326036206b50afa332c2e98ee6036c5770b91986530bc347873f0d1630ac61386f60d10⟩,
⟨1491,0x3593a6f12583f416008704001600ae020,30,0xb111303305e60a48278eeb1a1a1ad4665902e2cf45c8cc32985e1bd83440a0a16721cfc3458c2b13f7023a347408e14ee260a4c080db12dc⟩,
⟨1722,0x6b274de24b068032416008704001600ae020,34,0x68686ad1dd63124894912528da51b8bd317a430284138888172330ca617889d92dc309c37b068814142ce439f868b185627ee047468e984400900470a7701b6⟩,
⟨438,0x3593a6f125834016008704001600ae020,38,0xa681287275a408cc0e97e922105ea4c0898140d501b105e706ba2e46619468f113b25b861386f60d10282859c873f0d1627ee047468e984400900470af481b61dcc174cc2f1856⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨438,0x1ac9d37892c16008704001600ae020,19,0x323cad28c980d881ad42be8ccb036c3b982e9972330ca617873f0d1630ac61386f60d10⟩,
⟨284,0xd64e9bc4960b004382000ae020,26,0x7b215e9299a501cc10104e22203dcc5e70be41a8206d808e113b25b83440a0a16721cfc3458c2b13f7023a3474c220048⟩,
⟨438,0x3593a6f12584041b40b004001600ae020,48,0x221c56c8b1d9567299e54f035c15ee2b00577068f113b282859c89fb8d1d2f98606c786011c25b83124356984e179c2f6c4c3069915342c60024152c2dc43b98b3406b51a1a37b0b9198651dd659a408e8e7e1a2c6178c2b0d10⟩,
⟨438,0x1ac9d37892c2020b004001600ae020,43,0x11b01ec1305265a06d886f0bce21762f6c4bf89860c5c1a6435a86c21534343458c0ee61dd654b0b3416692dc45c8cc32985e1bd83440a0a0d1d2ce439f868b1856023a012077e913b2f483c3008e12dc⟩,
⟨1491,0x3593a6f12583f41b40b004001600ae020,39,0x5274ad194c018f2323c6488eeb193034346bb06b519961af8b91986530bc61386f60d10301e3c30ac01407282839f868b1856283457b8aee0d1e1a3a3bf408e113b25b806d8b39011d⟩,
⟨1491,0x1ac9d37892c1b40b004001600ae020,37,0xef328e83bd4ad512120d501b1077305d3179c4b24ac014072e466194c2f184e1bd83440a0a0d1d2ce439f868b1856023a3bf4bb197a4301e3c30bcf8ef9023844ec96e01b6⟩,
⟨1720,0x1ac9d37892c1920b004001600ae020,38,0x6868eeb0d5a44a4616946d28dc28f4b91986530bc61386f60d1028283474b390e7e1a2c61580240efa301e3c300db130125fc2994540135130783bf808e113b25b84cb4a7705d3⟩,
⟨1704,0x6b274de1f008003c41d00e0068032016008003081600ae020,10,0x3620ee60d501af8b91986530bc6158c270bce⟩,
⟨438,0xd64e9bc4960b004001600ae020,36,0xc4a312430515a50c8c323c3338c980d621ad466586a80d704cb49a885d3036c5c8cc32985e309c37b068814141a3a59c873f0d1630ac603c786183c1dfc047089d92dc⟩,
⟨574,0xd64e6ef29224b11807e835010107c83c41920b005482000ec06102f01680b2020,30,0x236023e1dce111c69583d021ca0b8085d897f130c1a6454d05de16303b98775952c2cd059a4b71175d30ca61782d814142ce46158c1e0587⟩,
⟨284,0x6b274de24b05802000ae020,39,0x55dc891149d260a53b8aff93f1280e08f85e70d091a162f906a081b630466058c0d980f2f483bf477f0efa1df23c3008e0d0c1a3c44ec96e0d1028283474b390e7e1a2c615808e8048⟩,
⟨438,0xda86b244961a807402e01600a90438184082021,5,0x6dc1ed4408c7a49856⟩,
⟨574,0x12586a41f20f206d03401600a90438184082021,8,0x1e403da836e06e320184b7039597a6⟩,
⟨1491,0x3593a6f12584041a00b004382000b0057,40,0x30cc42187b506df0dcc4c1499694ee26a208f8b91986525b8613839596691dcc59a0c2f17b02f6c5e90bbc97842f5006d858c152c0238611002413f7023a5050b390e7e1a2c615868e8d10⟩,
⟨1491,0x1ac9d37892c2020b004382000b0057,39,0x1ca899693512018100c36e1212189231706568ccb0ba606d8b919865309c37b0a0a167227ee3474c22072b1dcc59a06868eeb2cd261782148b182a58047473f0d1630ac0120688011c⟩,
⟨1704,0x4960900430078038010,8,0xc8c60f8989040207b03bf889d92dc⟩,
⟨1491,0xd64e9bc49610105802000b0057,47,0x14042641091134226404eb12460f0425fc85890b62176436435406e430785e90bc00efd1dfc3c302e984290c94186c58c0eeb2a5859a4b6a986530bc44ec96e0dec1a205050b390e7e1a2c61589fb811d1a3a0120395811c⟩,
⟨1720,0x1ac9cdd892c35010007c83c41a00b0054821c0c2021,18,0x9f0946e30406050883163b16304e700db103822764b70a0a167230ac4fdcc22072b⟩,
⟨574,0x19bb12586a42000f907903681a00b0054821c0c2021,8,0x160c2c6011f13f70e565e98bdf17a7⟩,
⟨1722,0x1ac9d37892c1a00b004382000b0057,54,0x20185d4085631ec6568c8f18b8313c6868c491dd61ca489291291dcc4bf8981132d29dc4d44a36946e25e008f8c0897792ed45f74bc317a92f4c5ea0bd297a40d705c8cc32985e22764b70c270dec1a20505068e96721cfc3458c2b011d00901cac08e05d3⟩,
⟨438,0x1ac9d37e6ec4961a808003e41a20b004381600ae021,66,0x8cc911a25f84bd464394272b2c57a4ad29474250e4bfc647965327c253405cd97bb28346080c0a18092fee5fb0bf117d605562bf458191061c1058ec58c0bce27384e689d313ad1eec3da07b902e0036c408c82710381e925bccc32985e1a3c44ec96e184e1bd83440a0a16721cfc3458c2b13f71a3a61103958ccb⟩,
⟨1723,0xd64ea7443a1fc0c806302000fd07b83c41b80d105802bc1580a6050024411008703081600ae049,19,0x768ab385012c7613749970b9b193041e86478f90242859c8c32985e30ac006800b8eae⟩,
⟨1725,0x19bb12586a42000da05c02c0140040,5,0xb0616305e98bdf17a7⟩,
⟨1723,0x1ac9d37892c44821d0fe064031810007e83dc1e80dc06882c014009104381600ae049,14,0x35d911c221a4bd4a1f113b25b839f868b1856309c34407b50d1d⟩,
⟨1726,0x1ac9d37892c1b40b004382000b0057,48,0x189e32606248ee6191e484835d92140db81af45e7141a2b004bfcaf712a9280e5770b91986530bc347896e184e1bd83440a0a16721cfc3458c2b13f71a3a1cacbd217a62f525da8c1417a52ef25ea00db06ba0ba60470024011d⟩,
⟨1763,0x3757a9d10e87f03f010007c83c41d00e006d834419209b04001840b0057,9,0x14bb2606527477315770afa5c8cc329305⟩,
⟨3117,0x3593a6fcdd892c2000fd07d03e41b80d1058027813808702c015c092021,19,0x1b9835d8b182834549cb3d16721a20347439597a42f4c5ea4bb518282f4a5de4bd401b6⟩,
⟨3266,0x6a742c00f1070034412208003e81840b0057,6,0x6278c981892323c9091214⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨1722,0xd64e9bc4960b004382000b0057,56,0x6b802000c80c5c189256a87398b071630100c3730cc21dcc30b45e706e30e524c04982932d29dc4d4435f18112f7c6078c1417862f4c5e9cbd297a4036c332c35d00172e005c8cc32985e25b861386f60d10282859c873f0d1630ac4fdc08e8d1d00901cac08e05d3⟩,
⟨1726,0x6b2737797712588c04481c008003e41d00da05802a40c2021,10,0x5830b180dc84b24a0398562ce437b09fb872b⟩,
⟨1491,0x6b274de24b05802000b0057,25,0x72a265a4d4435f183c2f763bf477f0efa1e181ae82e9913b25b837b068814141a3a59c873f0d1630ac0474024011c⟩,
⟨1722,0x36a1ac9d37892c1f20f106c03241600a90438184082021,17,0x72a265a3cd080617840db8100cbd40fba209c3dccc2b16721bd84fdc3958429⟩,
⟨1722,0x36a1ac9d37892c1f20f106c03241600a90308104042018,17,0x6e421400f40c1e17a42f003bf878606ba085244ec96e0dec282859c8c2b072b⟩,
⟨72,0x3593a6f12582c0100057,30,0xa8314d0160654b058c06ba304044408878bce0b0e2f906a085d30e560470c2200481a1844ec96e0d10282859c873f0d1630ac4fdc08e8d1d⟩,
⟨284,0x6b274de0f907603a01b80da06a83401920ac054824010e04c,10,0xbe68c3b1ebe54f08178f732b003124c2715ee⟩,
⟨1491,0xdd5892c2020f907882c4152080030815c0a2049,23,0x29642ef0b17112a4fa0c1f983d13ac100c4c3046117b65d74c3285b012444f988fb8ee62cd034347759669⟩,
⟨284,0x6b274de0f907603a01b80da06b03401920ac054824010e04c,2,0x8e15dc⟩,
⟨1722,0x24b08083c41b80db06682c415204c,13,0xc3a22ce5f5cbb493e425fc4cb4a7712dc27b447dca429480⟩,
⟨284,0xd64e9bc49610104001600ae020,44,0x186a459cbeb976926403bec786153c2bdc0470ac015dc0d742f382e98c491ade1ab435a86c22e46619468f113b25b861386f614142ce44f688fb8d1d290a52000240d0d1dd659a408e8e7e1a2c6178c2b0d10⟩,
⟨1491,0x6b274de24b07c83c41c00da06c03581a00c906002a412008703f81f4060018,29,0x89112fe2c607a90538299e4e3cc0f85ef263a5ea4be817cc1f0457b87af0f5f2bb85b88c32985e0b6044ec96e14142ce461589fb8f73⟩,
⟨1491,0x3593a6f12584041f20f107003601ac0c905882a410e018,23,0x3d50bd2111f27c853b82e98f732ce444ec96e13f712444f989ed11f727b8520077596691dcc59a0c2f1856⟩,
⟨1491,0x6b274de24b08082000b2057,41,0x10a121ca470829b05ef263a53b8c1e111c2f305e0077e8efe1df43c302e98bce0b0e2f906a08d0c1a3c16c089d92dc1bd83440a0a167227ee04749f313da23ee4f7068e9480009039f868b1856⟩,
⟨1722,0x4960c005d82400c2021,7,0x2c6037307170bde4c742d812dc⟩,
⟨1756,0x4960c004c02400c2021,3,0x2c6036e0715⟩,
⟨307,0xd64e9bc49619807c835818009004381f40c2021,16,0x163004cc373072a265a4d44aee1018002e5ab8c32985e30ac37b039586dc⟩,
⟨284,0x3593a6f1258404100057,23,0x3bf00999780222e4f9035d011c0ba63b98b34185e1a3c44ec96e0d10023a4f988fb80481cfc3458c2b0d1d⟩,
⟨1491,0x6b2753a10007c83c41c00da06482a410e08003081600ae020,16,0x303e5f409f98f5c2b003dcc51e972330ca6178a0a167230ac4fdcaee0d1e⟩,
⟨1763,0x359397712584001f20e806d03541800bb048021c0c2049,21,0x11c22f3a3f6cc101241259614d80380b170bde4c74b50986530bc615896e03140b6037b000b95ee⟩,
⟨1764,0x6f5f2ee0c005d02b815809804001840920410180080036005,10,0x38f184014ca14e82ed00700d225a84b710314⟩,
⟨1491,0x1ac9d37892c1b408704001600ae020,42,0x5430a5916301b90965981b27c81b8c9f4183f307a100c0348bce0ba657b86a615dc30ca61786860d1e062816c0c270dec1a205050b39011d12444f989ed11f727b8012073f0d1630ac347408e0017⟩,
⟨360,0x37ae24b06d830015c0ac04c02000b005702080c0040005,10,0x52408a602d01c7853285da0d225b882d814ee⟩,
⟨1764,0x1a41125836c180040,4,0x150a296458c14ee⟩,
⟨297,0xd64e9bc49608704001600ae020,50,0x5ef0129179c1c7895d949d14ca405880385da02d01a4437211c230365e60bc013e822384f909829617265a53b89a885d32dc46194c2f05b022764b706f60d10282859c89fb811d12444f989ed11f727b8012073f0d1630ac347408e0017⟩,
⟨297,0x6b274de24b04382000b0057,24,0xdcc1b9099693512bb84060bc013e427d01b7035d07190e5604a468f0d10023a4f988fb80481cfc3458c2b0d1d⟩,
⟨360,0x3593a6f1258218100057,38,0x1770bce0a6c56009648e530d7417bc98e94ee163039a0c1e111c303661ac77f0efa1e1859c818a05b022764b706880ec727ee04749f313da23ee4f700240e7e1a2c615868e811c⟩,
⟨1491,0x3593a6f12584001f20f106d03601920c005702b0152087,17,0x6a929d45f3c97b149d303c447c82a93f3280e44ec96e14142ce461589fb8f73⟩,
⟨72,0x1ac9d37892c100057,31,0x55dca4e8f5427e25e9088f93e4260a53b82e98f73179c2f906a0812902d004709ee13da27cc01209fb811d2ce444ec96e0e7e1a2c61586880d1d⟩,
⟨284,0x3593a6f12583541a00c905801e40ae020,18,0x69086bc22764b70c270dec28283474b390e7e1a2c3bc47730dd91a200120c2f1856⟩,
⟨285,0x359222410e87c02000ff07e83c41d00b705802bc14c087,11,0x52f8b1d93b92c8e3e64a3a119b28a05170c2b1672⟩,
⟨284,0x6b274de24b06a832416008703c81600ae020,45,0x111a25ea0474a1f182c30285e98bd2110b1e9235bc82013ec0d66527464c15a3191e56dcab8956f199604707b9972330ca44ec96e184e1bd8505068e96721cfc34587788eeb1bb457bc7730dd91a200120c2f1856⟩,
⟨297,0x6b274de24b10e83e01b40d006002e8160091043815c092020,44,0x15a80678c1f902c0a7860a8c0a0f220d542f70a3806bc25b861386f614141cfc34587788ee61bb23bac6ed15dc1a3c040400b96a130ca617858c0b4f1d1a6174c2b16721d3e01206881786302a60b47b50d1d⟩,
⟨297,0x3593a6f12588741f00da06002e8160091043815c092020,15,0x67490a0ccb02526194c2f0e7e1a2c344000b8e8d30ba6158b390e9f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨360,0x1ac9d37892c1f00da06803201800b0048021c0ae020,37,0xe31044e2b50159983f080614f05f386aa17b8343018a05b01cfc34587788ee61bb23bac6ed15dc1a3c04045e700172d426194c2f0b18169e3a34c2e98562ce43a7c0240d10⟩,
⟨360,0xd64e9bc4960f806d03201800b0048021c0ae020,25,0x183d080660fc0670ad4033c56940ce8ccb02d06194c2f0e7e1a2c613800b8b4f1d1a6174c2b16721d3e01206880bce⟩,
⟨1705,0x3593a6f125887016009104381e40ae020,22,0x90d149d0d783f24c0797a4309c37b0a0a0d1d2ce439f868b0ef11dcc37647758dda1a200120c2f1856⟩,
⟨297,0x6b274de24b07c03681900c0058021c0ae020,25,0x19d2428332c355053802521aa40b40b181cfc34585a780481a2004045e70e8d30ba59c874f80172d426194c2f1856⟩,
⟨360,0x1ac90cd04001d00da06082e81600a904d824410e040,5,0xb012f4c47807e593f6⟩,
⟨1706,0x1ac9d37892c43a0f806d03401740b004381600ae020,44,0x34839a00cf128d20584418c15181417b851c035e1865227661386f600171dcc37647758dda30bc2f38c0a982d02d05e18094811c2bb834785a78e8d30ba3a7c6880ef100905050b390e7e1a2c615868e92dc⟩,
⟨2214,0xd6484001d00da06082e81600a904d826410e040,5,0x17a61e922bc47b793f6⟩,
⟨1705,0xd64e9bc4960da06082e816009104381e40ae020,14,0xbc301680d524b70a0a0d1d2ce439f868b18561de22d3c0240d10⟩,
⟨420,0x6b274de24b068826012007902c015c092005,14,0xd20e68033c56940ce8ccb30ca617873f0d1630ac61386880048⟩,
⟨1705,0x6b274de24b07c03681740b004381600ae020,31,0x603c35506bc03481aa445312dc309c37b0a0a0d1d1cfc34587788017169e3b986ec8d10009061785e701290238577068f0e8d30ba6158b390e9f⟩,
⟨284,0x3593a6f12583e01b40b004381600ae020,36,0x1ede06907a48fcb28e05e98bdf17bd15f41aa49fb0129179c047096e14141a3a39f868b0ef1002e2d3c7730dd91dd63768746985d2ce43a7c688004830bc6158aee0d1e⟩,
⟨297,0x35920ff07e83c41d00da06482e81600a004d8244110087,2,0x791120d⟩,
⟨420,0xd64e9bf37424b07f83f41e20da06483001740b0054821c0c2021,13,0x110117941c6036e01291ee6303c89d92dc282859c8c2b072b⟩,
⟨420,0x6b274de24b06d03001740b004381e40ae021,30,0x36e0bd71f5456940ce819c179c069058c186525b8505068e96721cfc34587788017169e3b986ec8eeb1bb46178c2b072b0e1c1c186880048⟩,
⟨1705,0xd64e9bc4960d506082c014007902e015c0a0005,18,0xa90019c15fa2f38a8198672ce439f868b0d1d1de22d3c7730dd91a200120c2f1856⟩,
⟨284,0x1ac9d37892c1f00da058021c0b0057,37,0x12ff25ea4028c160f49200a3dbc951871a03482c6035487060e1c1cac08e15ef2bb8347896e14141a3a39f868b0ef1002e2d3c7730dd91d1a6174b390e9f1a200120c2f1856⟩,
⟨420,0x6b274de24b06d83241800b004381e40ae020,47,0x510c88e161b023a60b0c0a17a62f4844408201023254652740991577241a1b007b996a130ca44eca0a0d1d1cfc345877880171dcc37647758dda30bc6158a77130526024b7058c0e5915a82d3c0240d102c2e3a4474f9672⟩,
⟨420,0x3593a6f125836c1800b004381e40ae020,35,0x330c0cf15af30505e94811853902022f380d20e5915a82c607488e9f2d426194a0a0d1d2ce439f868b0ef1002e2d3c7730dd91a200120c2f18562c2e4c1498092dc⟩,
⟨1705,0x3593a6f125836c1920b004381e40ae020,27,0x5274a55957716241b008878f732ce444ec73f0d161de22d3c7758dda260a4b709fb0d1d2a0606907730dd91a200120c2f1856⟩,
⟨1706,0x3593a6f08003f41f40f107003701900c105802a412208703c81840ae020,16,0x24281af00ce981119865e988ff0fcb30ca6178c2714142ce4615800b8bce⟩,
⟨257,0x3593a6f12583e81b80d006082c012007902b8124040005,30,0x1e900ce1cd044180cf181417ba519435e113b25b861386f614141a3a59c873f0d161de23b986ec8eeb1bb4344002401012d426194c2f1856⟩,
⟨257,0x1ac9d37892c1b60b004381e40ae020,30,0x2019615019c39a00cf15a5033a332c08086aa179c1aa40d218651cfc3458c270dec1a3a3bc400b8ee61bb23440024185e30ac4c1498092dc⟩,
⟨420,0x1ac9d37e6e84960db058021c0f2057,38,0x5e7120d033851c48ff181408064014217071b1d223a7ca0a0d1d2ce439f868b0ef1002e3b986ec8eeb1bb46178c2b130526024b70395870e0e0c0120395010126a24cb46f60d10⟩,
⟨257,0xd64e9bc4960f8058021c0b0057,32,0x33856bc5e70afd30ce540c58c01a40e0c1c38395810126024c1408e12dc1cfc345868e8ef1002e2d3c7730dd91d1a6174b390e9f1a200120c2f1856⟩,
⟨284,0xd6483c41b40d5068032418c0ba05882a4114087,9,0x10c62a985f307c113e4282859c8c2b0f73⟩,
⟨412,0x19ba125846017609804801e40b0005,3,0x15ac0be8538⟩,
⟨284,0x6b2737424b07883801b40d5068032418c0b1054821c0f2058,20,0x271e4ae0951819c0bde4c7408e16a130ca61782d8113b25b85050b391856002e4f988fb8f73⟩,
⟨284,0x3593a6f12583e01b40c904381600ae020,54,0x97a911b30544eec6b7905e297c1acca4e8c982b46323cadb95712ade332c08e106520825908b1d8d1b2e46619489d92dc309c37b0a0a0ef11dd637689ed13dc16304f980808d1d1cfc34585a795ef2bb834787730dd91d1a6174b390e9f1a200120c2f1856⟩,
⟨420,0x69bc3e010007f83f41e20e806803200c2051,8,0x2b86571064795b417aa330cc270bce⟩,
⟨328,0xd64e9bc4960d506803201740b103c81600ae005,30,0xcf0ad42b680520ae215c3033a0690c0793e430ca613841714142ce43bc45a78ee61bb23bac6ed0d10009061789f30d1d1cfc3458c2b0bce⟩,
⟨420,0x34de24b064030017609003c81840b4040,11,0x89c15984611c62100c56a0b1729e20c502d80bce⟩,
⟨284,0x1ac9d37892c1f00da04381600ae020,39,0x1b04349819e189256940ce8ccb029006905e7011c2d286194c2f0d0c22764b70c27001712444f688fb93dc16304f980808d1d1cfc34585a78e8d30ba6158b390e9f00903440aee0d1e⟩,
⟨328,0x92c1e20b10548184080021,13,0x874109c220042c0a5927d01ae838c93da23ee4f7058e13e6⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨257,0x6b274de24b07c021c0b0057,18,0x9f406e42c2e04700a413e602022d3c74696721d3e617473f0d1630ac344068e8048⟩,
⟨284,0x1ac908003e41d00da06482c0152087,8,0x2f52501c7a495801ee66158b3913f7⟩,
⟨328,0x6b241f20f407883401600a904382040c2041,13,0x1811209e51bc7758ee616a22d40c2f14142ce4615877893f7⟩,
⟨414,0x1ac90d483e41e80f106b03401740b00548228102061,20,0x1bb83b987759647225252f0891146d28dc5068c0898152f525e98bd2185e282859c8c2b0ef1⟩,
⟨420,0x6a02000fd07c83c41d00e706a834019a0bc05d02c015208a,7,0x60a0c0814fc222456b0ada15ee⟩,
⟨1705,0x37afa6f08003e41e20e807383401980c806002e81600a904d826012008703081600ae0400120080036008,38,0x82a84d330280eb0a3704ae095808a8ae0809101006114647840314b260fc27d8b9b175414e8283053c0a060a8803500420320330c62496942daa5bcc18a184e002e2f38c200b18⟩,
⟨1705,0xd64e9bc4960da06803001740b004381600ae020,39,0x3bac6ee104f1dcc60440d211120d5258ec9ce0754274c3da87b782e020703d240cf014830ca61782d8113b25b834409fb95ee2bb8347808e01011de20120a0a16721cfc3458c2b0d1d⟩,
⟨1706,0x1ac912584001fe0fd07c83d01e20d105802a4122087,11,0x5068a6017a9293a3d2490d0f6a282859c8c2b13f7⟩,
⟨1724,0x22408003fc1fa0f407883a01aa0d106682e816008a,8,0x22385170a1f14742b5856a8c089829⟩,
⟨1728,0x359224b07c83c41aa0d106402e81600a904382040c2041,32,0x303c4ef4a6c165320ce40fcb1d911c2c8e510ca3a15bb23901af035518112fc6413c7758ee616a22d40c2f113b25b837b0a0a167230ac3bc49fb95ee⟩,
⟨3036,0x1ac9d37892c1fa0da06002e816009104381600ae020,65,0x98129766114274932e14b260fc26e850e0a06141829e06251d5c4bfc03506b32834501cc0f182803202e6c64c12a92f525e9cbd297a41892323c7a4921224283da8b91986530bc4b7018a05b0309c37b000b93f72bdc2f38665984016301b00354811c1de25050b3915dc1a3c04040240d1d1a2039f868b1856⟩,
⟨3117,0xda86b2435210007e83e41e20ec07403681aa0cd05c027012004c,10,0x61d943e2a9860a0a6517a530ac59c8af715ac⟩,
⟨3117,0x6b242000fd07c83c41d80da06682c015209004381740b0057028012c092046,29,0xe0805564e7017010381e9230b431886032e265bd072c8c111828306c7488e9f2de66194c2f0d0c19d65050b39185627ee577068f0ee9⟩,
⟨3117,0x1ac9d37892c1fa0da068833416009004381600ae020,41,0x14fc274c60a08841810302851d073c0b99185a1acc5cd8c98191e56b0ad295aa2e0e5c8cc32985e22764b70c270dec1a2057b8aee0d1e179c04700808ef100905050b390e7e1a2c615868e8ccb⟩,
⟨3333,0xd6484001fa0f907883801b40d606883301800ba05802a4136090044021c0b00490220100036018,62,0x93893332ca60778a5d8e1e175e591c15302a223323e5c72c910d28e80acca100ad4287c56ec2018a59307e4bfc8e4053a0a0c14f0a0d140730226078bf298282f6c4aa4bd497a62f4e5ea0bd297a41e923a4474f96f330ca617818a113b0034005c9fb95ee2bb80470a0a167230ac332cc200b18⟩,
⟨3036,0xd64e9bc4960fd06d03001740b004381600ae020,72,0x304052fca5e905509a612b82560024075804fc70f0503045437f072c862501002b50c2286b308062964c1f84fb17522ea829d05060a780a981510f6f05c034140350190189230b45ee0e911d3e5a50b6a96f32e466194c2f12dc062816c0c270dec002e2f38665984016301b00354811c1de25050b3915dc1a3c04040240d1d1a2039f868b1856⟩,
⟨1705,0x6b274de24b06d03001740b004381600ae020,39,0x4c4ad286ab191e60a464c104f0d663bac6b28ddc1dcc2f7058c06c019961aa4b91986530bc61386f60d10002e4fdcaf715dc1a3c2f3808e01011de20120a0a16721cfc3458c2b0d1d⟩,
⟨1707,0xda86b2435210007e83e41d00da06b02ec17009b,9,0x12f525fe60a0a6517a530ac59c8af715dc⟩,
⟨3036,0x36a1ac9d37e6eb2ec24b0d402ec16008702c015c092020,30,0x27d82ab08c2090c704040301be14e09ce0f6a05c0408c81c0f492d425bccc32985e1a205050b390e7e1a2c615800b93f70202347498e9840⟩,
⟨3333,0x6b274de24b06d03401800b004381600ae020,41,0x163b27385944910146e24965068c0894ca2f525e98bd28bdc1cb22b5058b8b1802903a4474f8d1027ee57b8aee0d1e179c04700808ef100905050b390e7e1a2c615868e92f329e24bc835492dc⟩,
⟨1706,0xd64e9bc4960fd06d030016008702c015c082020,31,0x31243498c2d0dc61aa8775890216a25a50c32985e22764b70c270d102bdc577068f0bce023804047788048282859c873f0d1630ac34743548d05⟩,
⟨1706,0x6b274de24b07e83681800b004381600ae020,25,0x6ab17b8396456a0b1716301aa87488e9f1a3c4b709fb8bce023804047788048282859c873f0d1630ac3474a7886a9⟩,
⟨1705,0x3593a6f12583681800b004381600ae020,38,0xadd8c8f2a1660bc64c0d76209e1acc7758d651bb83b983550ccb1a0a4bd897a06a92e466194c2f12dc309c37b068814142ce439f868b18561de201209fb8d1d2bdc577068f0101⟩,
⟨420,0xd64e9bc4960fd06d03401780ba058021c0b0057,46,0x8d115962fba5f48c07946e2b82323c6488b9b054406406618c49034858ec9ce0f761ed00b8081c0f49033c5bccc32985e22764b70c270d10002e4fdcaf715dc1a3c2f3808e01011de20120a0a16721cfc3458c2b0d1d⟩,
⟨360,0xd6484001d00da06082e81600a904d824410e040,4,0x2f0e5e940b40fcb⟩,
⟨224,0x1ab40a9052822410e015,5,0x139d1eea03808350017⟩,
⟨224,0xa9052822410e015,6,0x9cf0f7401c241ac0700017⟩,
⟨145,0x359224b0d403a01740b805802a41300900438134092018,25,0x184914ca21342e598400a0414e8044040300480244070004227341d5017010381e926194c2f18560b604b700c80017⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨145,0x6b274de24b07e83681740b004381600ae020,75,0x32b06438f971db84ce8833911a1d985458b1d944326524cb8add92ff25c847009a00b1223905658a0d140716025ef8bf2979c30506084bf997dd2fa45ea4bd317a72f505e94bd2009100d406406248c2d19960690a81986530bc0c502d8113b309c37b0688001727ee57b8aee0d1e179c047008088a602d02dd43548ef100905050b390e7e1a2c615868e92dc⟩,
⟨225,0x35920fc07c83d01e20d606802e81600a9045021c102061,16,0x20a6519ca36946e033c60448278eeb1bb83b98c2f0ef1282859c8c2b13f7⟩,
⟨145,0x3593a6f12583681740b004381600ae020,48,0xb80d701510e73032051d062495bb2b4a323c5d48c980d66332c0709811209e3bac6b28ddc1dcc0244b7997002e466194c2f113b25b861386f60d10002e4fdcaf715dc1a3c2f3808e01011de20120a0a16721cfc3458c2b0d1d⟩,
⟨145,0x1ac9d37892c1b40b004381600ae020,31,0x3b9897a8ddc25fe3baca039828209e5f00bde17bd15f402445ba86a930bc4b7068814142ce439f868b18561de201209fb8d1d2bdc577068f0101⟩,
⟨414,0x6b274de24b07e83681a00ba058021c0b0057,19,0x4e9881c01a4033c44ec96e0d10282859c873f0d1630ac01209fb8d1d2bdc577068f0101⟩,
⟨420,0x6b274de24b07e83681a20b0048821c0b0057,32,0x25fe1aeca0d14072ef260a0bb517a92f4c5ea0bd297a41e923da896e13f72bdc577068f0bce023804047788048282859c873f0d1630ac34743958091⟩,
⟨414,0x3593a6f12583f41b40ba058021c0b0057,21,0x6bd036c34700d2019e282859c873f0d1630ac3bc49fb81011a3a577068f072b0db602446880048⟩,
⟨414,0x1ac9d37892c1b40ba058021c0b0057,56,0x1ce644381ae163b00b8594caa602a22834501c0c80b9b2f5231246478f49242448507b50d1c16302b747758ddc01c23b980cf16f32e006194c2f113b25b8613800b93f72bdc577068f0bce0238040477894142ce439f868b18561a3a1cac38706db0e0c02446880048⟩,
⟨420,0x6b274de24b07c83681a00bb058021c0ae021,18,0x11f06b80e342f5c5e7011c1de25050b390e7e1a2c615868e872b0e1c1c186880048⟩,
⟨420,0x1ac9d37e6ec4960da058021c0b0057,13,0x6bd036c3bc49fb8d1d0e561b6c6880048034806780488101⟩,
⟨145,0xd64e9bc4960da058021c0b0057,19,0x3f6c920871a0348067839580912bb8347868814141a3a59c873f0d1630ac3bc40240101⟩,
⟨225,0x1ac907c83c41b60d606802e81600a904d821c102061,18,0xc19162222103bacb2513ad1bb80384773102e30bc44eca0a167230ac3bc49829302⟩,
⟨414,0x1ac90d404001fa0f907883801b60d605802a4136087,17,0x12872fd23ae4c1492f7274c3dcc7b790381e925050b3918561d8e4fdcaf4967a⟩,
⟨414,0x1ac912584001fa0f907883801b60d606882c0152087,42,0x6518c9123904664ad1146224324ccca4e911a221a5888ae894bb287c56bca93930326086044c0f17e5305060b4bdb17a62f4e5ea0bd297a4033c59e889d94142ce461589a894ee260a4c0898092dc⟩,
⟨420,0x6a7449611c07d03c41a20a904f027010207d030817c0ae005,13,0xad3162019140da15a2242856946478c910cce32607788b50⟩,
⟨438,0xd64e9bc4961a8058021c0b0057,36,0xe363dbc0db0f49282859c89fb86b303484c149969351002e6138b57172330ca3594773019e1de237b0c2f0ccb01c253b80488101009034746880e7e1a2c615896e0d1e⟩,
⟨145,0x6b274de24b058021c0b0057,57,0x111a286e51545818b0802664864a4e94c028345928b1117be2f0860b4bd497a72f505e900db072b0d6606907758d651bb82d40773019e199603849811305265a53b89a880912ce45ab8b91986530bc347889d92dc1cfc3458c2b184e1bd834407788048002e4fdc0808d1d⟩,
⟨307,0x11283f41e80f107403941880a9,3,0x591c9c5939c⟩,
⟨420,0xda86b274de24b11287c01fa0f707a03401900c404c021c0b0057,42,0x29d006a0d2661006618c49163056d05a895c41dd60648b2896531c1058ec099969430ca617818a05b022764b70c2714142ce43bc402400170202248836e13e623ee024473f0d1630ac34746880bce⟩,
⟨305,0x6b274de24b11283e41ee0f4064031018009803e815c040005,21,0x15b227164e70b1d965302623bac58c0d651bb82d40c32985e1a20505068e96721cfc3458c2b0048⟩,
⟨106,0xd64e9bc4960da05d021c0b0057,65,0xa5927d01780c1f8b511d9814f0775961b00d40648b29947e19963820b1d81a402663b980988e5903522f3836e154c2b004bfc965941a280e6090c13981b301e447c88e111d27c83a4474f986530bc0c502d8113b25b83440a0a16721de2012000b93e627b447dc9ee00911cfc3458c2b0d1d2bdc577068f0101⟩,
⟨305,0x19ba12584601760980480160082005,7,0x15a80be8537263a17bc2d812dc⟩,
⟨381,0x1ac9d37892c2000f907883681920c005702b0152087,2,0x2e99580⟩,
⟨420,0x1b2308003f41f40f407883681aa0cd05c02300f004c,10,0x61b154c2fb45f4875c982a304e56bcad615b4⟩,
⟨106,0x6b274de24b06d021c0b0057,53,0xd651dcc1acc0d20ba9054402241c0823618920acc230869308061b8c5e7017d0d744bd803515ee2bb85a50b79972330ca617868f03140b6044ec96e184e1bd83440a0a16721de2012000b8ec727ee040449113e627b447dc9ee00911cfc3458c2b0d1d⟩,
⟨106,0x3593a6f125821c0b0057,32,0x2c444c0c7758ee616a22d403721830304e4fa088e93e426044c14b0b94ee00d44f709ed13e601220404c2f113b25b839f868b18561a2034747788048⟩,
⟨145,0xd64e9bc4960b004882180f2057,33,0x10d921762f9c569949d179c48689068efa1dfa5e90c1e0efe22762d3ca3794141a3a59c873f0d161dcc37647788eeb1bb43440024185e30ac603c78612dc⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨257,0xd64e6932ee24b11806a01fe0fd07883441980c905802a40b0020,20,0xa74088487282e0217652744c315a32b6e55c4b50986530bc0c502d8113b25b85050b391856⟩,
⟨257,0x1ac9d37e5244962300d403fc1fa0f106883301800b005482400f206102d0160080020,16,0x44e0acc7188bce02021008c1f184015a82c6018a05b0307e60f4c1e0ccb⟩,
⟨420,0x92c2000ff07e83c41c00da06a83041740b0054824010c040,19,0x50f888e132828aa4700589134015e2540c58093f61df444ecbcc17bb304e3c3096e15ef⟩,
⟨257,0x6b274de24b08003fc1fa0f106d03541740b0054824010c07903081680b0040,19,0x1c600808b1803481af06f60efa1dfc3bf489d97a42bde51bca0a167230ac603c78612dc⟩,
⟨145,0xd64e9bc4960da05801e40b0057,30,0x9fb0b12162e4bcc97a01010122343073f0d161a3a3bc4bdd8f0c30783bf8035113b25b8577068f0b4f1dcc37647758dda1a200120c2f1856⟩,
⟨145,0x6b274de24b06d01e40b0057,17,0xb17222e4f980488b4f1cfc3458c2b0d101a3a012077e183c1dfc01a889d92dc⟩,
⟨257,0x6b243e010007f83f41f20f707883a01600af,7,0x591ca3a163b28b8594cc2b1672⟩,
⟨420,0x6b274df9ba125836811205e02c015c0a004d,41,0x24b0b6c12b831282ed0d6614c838e18402d425c8cc32985e062816c06f60d1030783bf85e702e01dea5d8c78615802592501c778804828283474b390e7e1a2c3bf489d92dc1d800244c2b006a⟩,
⟨257,0x1ac9d37892c1fa0da05d02c00b0057,52,0x23c02c0458c01a4198631249000ef51a1a2d4485f8eeb02024478a1f185e309c344077e17632f48603cc1398161df25e2077d14d827ee606c78615ee2bb84bfc68f12c92b00501c778804828283474b390e7e1a2c3bf4035113b25b83b000489856⟩,
⟨257,0xd64e9bc4960da05d02c00b0057,57,0x1a4163032605808c8f21b848506248ef52b5442c4887139c199658ec891165329803bac6ee0b501dcc0404c2f184e1a203be8bb197a4301e605877c94d827ee606c78615ee25925600aa614071d800244778804828283474b390e7e1a2c615877e806a22764b70aee0d1e⟩,
⟨257,0x6b274de24b06d02c00b0057,39,0x2be858e02ee0d7c1c7829b14f00bde4c74a1b145402020c502d80d101df45eec786183c1dfc4fdc9648bce2b00501c778804828283474b390e7e1a2c3bf4035113b25b83b000489856⟩,
⟨145,0x3593a6f12583680b0057,34,0x29b02ee0bde4c7435d0b17222e47dc9f30101179c560096494071d80024418a05b01a20505068e96721cfc3458c2b0ef100903bf077e983c1dfc01a889d92dc⟩,
⟨257,0xdd5e90449622c0fe07001e20db05482040f2061,18,0x88f145528862c48982150327ec3bac77306e41bb437645a78ef1222e53b889d92dc⟩,
⟨420,0x35921fe0fe03e41e20db04d82040c2041,11,0x58889818eeb1dcc2d445a8185e30ac3bc49829302⟩,
⟨106,0x1ac9d37892c0b0057,48,0x2a164f1ca2e0f0e26fe4e70b21962215a43bac6ee0ee62a4e1b900d213f71d800404c241842222e3c4c9809302260a53b8048982e2f3e609cbdd97a41df83be4786006a30bc44ec96e0d1028283474b390e7e1a2c61587788048⟩,
⟨145,0x3593a6f12584001f20f106d03601920a9,12,0x2fa4f709ed13e602383bf4a03913b25b85050b391856⟩,
⟨225,0x35920f106d83601ac0c905d02c015209b04382040f0061,10,0xa4e95771d6203847b996721de23b00c2b1305⟩,
⟨225,0x1ac912583c41b60d806b03241600a904081e00c2018,26,0x87290bf0a6c5030aff984430786058c0d97a40d723bf477f0ef91e18038489d92dc282859c87788ec030ac4d44a77132d⟩,
⟨72,0xd64e9bc496057,32,0x34860c83721827223e4fa09f213dc27b44f98070961729dc02445e70ec00b0e2f906998d4100d43bc40240d1d1a20343068f113b25b839f868b1856⟩,
⟨106,0x6b2449623108083f41f00e806d03241740b005782a012208703081600ae041,55,0x386433987ad024c60fc470153c2b581ab434185d222f445d48e9072b20ea42187c8142c2d425b88b9185b025b8612cc2180482bb834786f6001716ea343454f8a3c1a323bacb35174930ca61787788a4a1d1a6174b390e9f2ef45e2cbb7120d1cfc3458c2b0f6b⟩,
⟨106,0x359224b11884041fa0f807403681920ba05802a012208703081600ae041,42,0x93183f0f0a19dc33c05d223a41cac7908866223e01a87b5920d2d425b882d8113b25b8610c024001716ea2a7c51e0d191dd659a873f0d162e926194c2f0ef114943a34c2e98562ce43a7cbbd178b⟩,
⟨225,0x34dc24b0a002a01200800308104078038,7,0x237834185d10dbc16c0c218b75⟩,
⟨106,0xd64892c2020fd07c03a01b40c905d02c015008703081600ae041,62,0x42987851896203c4c314491c3619e034c86ad0d064194adb8ab31662174837290c61fa239e095b154c28d63d78c0a180e2fa201a87b5920d2e465d7468605b025b8610caee0d1e1bd82dd4b2f8d0d01c22a7c51e0d191dd659a873f0d162e922928746985d2ce43a7c77880482dc46194c2f1856⟩,
⟨257,0x6b274dc23107f03e01e20ec07403801b40d506403001740b0054026c12208704001d40c205e02c010404001b,57,0xc402ad055204ba01df1c1041084398e5918921e4c3e707ad0224049829e127023a442187c7069f0c8e60fc3308ac9199623805320d6f0cf01a6435206ad0d6a1a0c2e886c21d225a84b71172330ca006800b8a4a1dd6617854f8e151d1a6174c2b16721d3e5de8bda978b⟩,
⟨381,0x34dd9d107c0320150069,2,0x7198e69⟩,
⟨106,0x6b2449610107e83e01d00da05d02c015008703081600ae041,58,0xadb8c4b28b0214c43987850f9c203c70d8b311cf051acc0a09861996040433c06990d481ab435a868314c81ba8543817d00d4038454f8a3c1a0e34646868eeb2cbe59a8b7117232e926194c2f0d0c0b604b7073f0d160090577068f0ef11bd82dd45250e8d30ba6158b390e9f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨257,0x1ac912583f01aa0ba054021c10007903081600ae041,49,0x17831e583f40922866f0a7821cc30605f8020419e034f8a640c5c1ba8c1f8eeb0bc02d303c987ce0f9a34640708a951c16205c59f8a1415343aa059a89ae1dcc3a7cb5096e22e925d58c32985e0b6039f868b18560090005c5ba8a4a⟩,
⟨106,0x1ac912584041f00da05d02c015008703081600ae041,19,0x341c71f0eeb00d459a8080974930ca617873f0d161d1a6174c2b16721d3e577068f0ef1⟩,
⟨425,0xd64e8f815008003c81840b4058,10,0x406880f0f9c611c7350e9f2e926194c2f1856⟩,
⟨438,0x6b244cc0fe07e03c41d00da06482e81700a004c8250114087,7,0x538cabb9826202a43f495c1672⟩,
⟨574,0xd64e740496101078830412007903081780b4058,23,0x32e06488ed208ce109835a86c208061c64b9198651de237b0775952e130c279c773152d30bc6158c1e983f⟩,
⟨574,0xd64892c2020d506082c015008703c81840b0057,35,0x3ca8bbc18212f065e007960510047c490429e053e307e1e4c3e687fb0ad628f07540d191a1a3b984c30eeb2a5a279ca97174930ca61786860e7e1a2c61580240ef1⟩,
⟨749,0x3593a6e12582ec15008003c81840b4058,13,0x80d101e1f2073214f1286c515074f974930ca6178c2b184b⟩,
⟨106,0x6b2449610107c03681600a804381840b0057,15,0x2c68035023e2bb834780d482ed1de23a34c2e98562ce43a7c0240d0c⟩,
⟨106,0x359224b08083e01b40b005401840b0057,16,0x101a203c3d80e5f00d45d24c32985e1a180120746985d30ac59c874f8ef1⟩,
⟨574,0x1babd3704041e20e105401e40b0057,16,0xf9c611c3fd8b1a14782cfc68c8ea81dd63b98b18162f2a505d24c328ef1⟩,
⟨1491,0x3593a6e12583c41800ba05882a0100079030816808203c,11,0x1ba86a2868301c25b88c32985e30ac612c4910a4a⟩,
⟨106,0xd64892c2020f806d02a00b0057,29,0xeeb2cd434647730a3c15342a7c2e98a4a163451ec03502ed0352372811f0ef12e926194c2f0d0c1cfc34580240e8d30ba6158b390e9f⟩,
⟨574,0x1ac9d3766882000fe07e83e01e20e806802f81740b005602a013008e044021c0c805801c00d804001d,28,0x2ad025d0c0a81df2f6a603cc0a146d2c8e38208210e590a021f1c3c987ad096c049829e0e911d3e59c8b50986530bc615800d0017⟩,
⟨574,0x3593a6ecd104001fc0fd07c03c41d00d005f02e81600a804c0238110087032016007403801b00b804001d,9,0x8660f0a08f809316a130ca6178c2b0017⟩,
⟨1491,0x6b274dc24b08003f81fa0f807883a01b40d605d02c015008704001900c205e02c0104078020,54,0xa2c111a2b6a51b8a1f1194302660a0bf997922ef25dd8bba90861fd6475c11f0f8e0d3e191c2fc183f199635bc3308ac911c01a6435a86c20cf01a7434185d12d425c8c2d8113b25b837b05ba95ef2bb83bac0708a4a1d1a6174b390e9f2dc46194c2f1856⟩,
⟨1491,0x1ac912583f81f00da05802a010e08003081600ae041,32,0x101e38643e68e690dd4174c70a8a9f1c7c28f06838d191a1a3bacba4986530bc39f868b006a1494040417680481a18577068f0e8d30ba6158b390e9f⟩,
⟨1651,0xd64e9033a024b07f83f41d00be05802a013009104381e40c205802b810405c020,27,0x6050a38919f20843e3890d08730c8e26183c987ce024605e80930e911d3e59c8b50986530bc39f868b18560090292800b983f⟩,
⟨1705,0x37afa9bce8092c1e20d104882000c205802b8104040005,12,0x24017e060f866719301ad4909121419965ab8b918dec⟩,
⟨1651,0x1ac9ce8092c1fe0e806d02c015009104382000f206102c015c082020,40,0xce619e09a10a9f0c8e1e4c081012302f4049829e04061e441aa434f983f2d424b7073f0d16309860e00d480170202577068f0a640ba22dd452505b02dc46194c2f185605da01206860471⟩,
⟨1706,0x1ac9d37674415008003c81840b4058,9,0x80d101e1f347348e9f2e926194c2f1856⟩,
⟨1720,0x1bd7d3767404960a804802000fc07903081600ae041,35,0x324465c04670d840c300548d0f130c19382fc0a3c11201a443108a9f0806237807096e22e465d2468603140b6037b05438018307860f4c1f913b25b82dd452506ea⟩,
⟨257,0x6b244960f806d02c015008003081600ae041,70,0xbbc178321083e488488c4923b44904adb8fec254c2f340930cb810601ab435a86c21c381eb472e888a10c6343c4c30a27033e2d1469189d31c7c1a7c33986b81dd8174c08086ea14943a44b5097232e926194c2f0e7e1a2c577068f0dec307006a45320a8705da3bf800c183c307a60fc3550e8d30ba6158b390e9f0090343089d92dc⟩,
⟨1491,0x35939d012584001d00d006082c015009804881840b005702000e0040014,26,0x7c70ada0c8e527c270079308e605e8093053c1cfc3458024001823da1a7c77f183c307a60fc89d92dc2d426194c2f1856⟩,
⟨1651,0x1ac912584001aa0bc05802a012208003f81e40c205802b8100070020,38,0x7c9909115b42bb095512410ba612c834f8a3c2d4239f868b02ed1dfc60f0c1e983f22764b7068c8e3e1a0e5d2466586b51bd83434b91986530bc61588f68b1a03521aa80240d0c⟩,
⟨1651,0xd64892c2000d505e02c015009104001fc0f206102c015c080020,24,0x1e5849043c9853c0a202bb03fd89910ad6295433991ed05da3bf8c1e183d307e1aa889d92dc163401200d48d0c⟩,
⟨1651,0x1ac912583f41f00da05802a010007f03081600ae020,58,0xa2c146e183e4474c091520287c5ef85850b0325384aa823380d0080619cc6658d6f0d5a1ad436116a12e4639f868b006a1bd80bb4c28184c30700060c1e183d307e1aa889d92dc1a1a38f8683974930ca6178af795dc1a3c540c58d0101009006a4746985d30ac59c874f8d0c⟩,
⟨1651,0xd64892c1fa0f806d02c015008003f81840b0057,44,0x27324884a93148b25fe5ef07960f3c16142bb05818f6915e24aa8920871d0e321cac33995032bde39f868b15dc1a3c01a81768efe307860f4c1f86aa22764b7058d0101009006a4746985d30ac59c874f8d0c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨1651,0x6b244960fe07c03681600a804001840b0057,56,0x19703b48648846c08ce1ad436104030e323da484897821fd82bc492087930a7c14f03fd856b14aa28f04c30ea813c83b983398d191a1a3bacb91974930ca6178aee0d1e00d437b01768efe307860f4c1f86aa22764b7058d0101009006a4746985d30ac59c874f8d0c⟩,
⟨1491,0x35939d012584001fe0fd07403041600a804c02440f206102c015c080020,16,0x2434174c4c300db0ad605e829e0e7e1a2c615800c183c307a60fc89d92dc⟩,
⟨1491,0x6b273a024b08003fc1fa0e806d03041740b005402440f206102c015c080020,22,0xa4e921a1e583c885760f69255449042e98e7e1a2c6158aee0d1e1dfc60f0c1e983f22764b708f69503⟩,
⟨415,0xd64892c2000ff07e83681600a804882000f206102c015c080020,47,0x6048a39182a2b8656d0a9015b7189231305e686ad1c3848686878d12130c067c69189d31c7c174c7488e9f2ce45c8cba4986530bc39f868b18562bb834786f602ed30700060c1e183d307e1aa889d92dc163401200d48d0c⟩,
⟨415,0x6b2449610007f83681600a804882000f206102c015c080020,40,0x10602228431880d101e1e4c79617821ed22bc4920853c02043aa04e90ee6033e47b474f974930ca6178c2b15dc1a3c299054382ed1dfc0060c1e183d307e1aa889d92dc163401200d48d0c⟩,
⟨1723,0x359221d0fe067031810007f83f41e80f106e03681aa0c105e02e81600a004d8264120087,20,0x1fc246bc8d5919925ba410c8ab163b28aa51708b4943e29f44484a9018562ce444ecbc91786⟩,
⟨415,0x6b244960f806d02c015008003081600ae020,81,0xf97190c461888d15652c9851c88be14672b8631246478bcd08ce118466586ad0d6a199c2fc1156014806d077306bb2bd04bfc95b18122f1a5da8bee90fc2f805ef8bde17bb16144d6894e12aa248203400da8403033e3a44b5096ae2e466194c2f0e7e1a2c577068f006a1bd80bb4c28184c30703bf800c183c307a60fc355113b25b82c68080804803523a34c2e98562ce43a7c6860673⟩,
⟨257,0x359224b07c03681600a804001840b0057,60,0x109e218c8b6880d20e4203c91089400f264c7826b060c0b90186432395e825fe522c7f58f930a0214c479610912f043da457892aa2482156c38e87190e56067c58d01011dfc60f0c1e8a87307e1aa817681a92e926194c2f0d0c0b6044ec96e00481d1a6174c2b16721d3e577068f006a⟩,
⟨297,0x1ac9d36e8f84960ff07e83a01b40b0050026412208803c81600ae029,38,0x43c88760e622e907e80dfc191e5e0c5168bcd1e582754400149d130c208490a121a199604a479116c82e926194c2f12dc1cfc3458c2b0e6a29e41fec09c80171e284904aee0d1e⟩,
⟨415,0x1a3e12583fc1fa0f106d02c014009904a0244110036,13,0x14211e423f40bbc17862f065e00796121a1308261896e0f14⟩,
⟨425,0x37afa9d07f83c41de076034019c0ae026,5,0xba4191e1d80ae18e78⟩,
⟨749,0xd1f04001e20ee07603681a00b0050026c122088,4,0x302851c87918f14⟩,
⟨1651,0x3593a6dd1f668849610007f83f41b40b004881e40b005702000a4040018,50,0x43b0fd010f25e0c5d20f2c191e527490a121a05da06a45e696440e621da40ac0e081bf828b44ea819f1c8038f8094869f0a3a5a84b64174930ca617896e0e7e1a2c61580240e591cd43a4474f96720ff604e400b8f14248214f0aee0d1e⟩,
⟨1725,0xd64e9b84960c004801e4080029,17,0xdfc052e02e016407e608065b20c32985e30ac39a800b8f14163460f4c1f8b19⟩,
⟨297,0xd64892c2000da06002c015008103c81840b0057,71,0x210442a887906b82e906248c8f24244850176805c00ce06a4b22028a0e621da47040dfc179a28b440009d51c8038f8383070e033e04a43398f690a3a1af4920853c021a04e43fd801714b41f3872c983f29e43c5054418471cd42c6458d0e911d3e59c8b5096c82e005d24c3292dc1cfc345802415dc1a3c2d3c7730dd91dd63768c2f1856⟩,
⟨415,0x1ac9ce8092c2000fd07483541820a805002600f206102c015c080020,50,0x62e8c49066a2a7c70415200bf028d85168b0a179a138027f149f1c80396423983790f261f3c3d680db023015ac175817a0a783a4474f96722d425ab8ba4986530bc0c502d80e7e1a2c6158024150329e238f800c183c307a60fc89d92dc⟩,
⟨415,0x1ac9ce8092c2000ff07e83681820b005402440f206102c015c080020,29,0x121a210c52747c997791e584244bdf8aec26bc3da49551241033e3bf8c1e183d0ba647b4a78983f22764b7073f0d1630ac577068f1503⟩,
⟨749,0x69bb3a224b08003fc1fa0f207883a01820b00500244080036,7,0x5ef85841470295648684c00986⟩,
⟨1491,0xd64e9bb3a210007f83f41f00f107403681ac0d006082e81600a8050026c12208703b0160080037,22,0x6fe0289145a0b800be8f2215b85b20ba4986530bc577073487fb1d1a6174c2b16721d3e04e400b87cd⟩,
⟨749,0x6b273a224b07c03a01b40ba05802a014009104381840b0057,48,0x28e806a4c0916470ed25ef85e68e081bf82c204000a2d295605f4a4e920d2434332c2e989d505da5d24c328d1e25b839f868b0b4f1dcc37647758dda30bc04a4080806a308c39647348e910ff61f340240e8d30ba6158b390e9f⟩,
⟨1308,0x1a6ed20674449612808003fc1fa0f106d0304160098048821c0d004001c00d8052018,19,0x21cc3b78fd004ee0a08bdf02e016101470a4f94ab243426004c31503308a147409c8017⟩,
⟨1491,0xd37674449610007883b81d80da06802c0140098048822010e018,5,0x52c2f165de8c0a1472⟩,
⟨1651,0x1ac9ce8892c2000ff07e83a41b40c105d02c013009104381e40c205802b8100052020,55,0x31743598b0a1930527c6248c8f293a484890a121a1996174c17001a9179a5910145076902b038206fe0a2d13aa147053205062d905c8cba4986530bc4b7073f18431bd8540cc230e591d221fec28e82ec062816c009c80171c7c390074f98561cd20120b390d16⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨1651,0x1ac912583e01b40ba05802a012208703081600ae020,41,0x121a210c52747c997791e584244bdf8aec26bc3da495512410ce60bb473f0d162bb83478a81851d05d81f340cf81291dd637687730dd930bc01a818a05b0169e0404746985d30ac59c874f8048⟩,
⟨1651,0xd64892c1f00da05d02c015009103081600ae020,30,0x29d183c15e23bf877d067322764b70c20184305d81f340cf81291dd637687730dd930bc2d3c080806a1d1a6174c2b16721d3e012018a05b0⟩,
⟨415,0x6b244960f806d02c015009103081600ae020,46,0x9cc94f63050488479e17bc2f7a3da49551241161061ac29c12f625e44bd0a1b14540ce6147417607cd033e4b7018a05b0308601205a78eeb1bb457bcaee0d1e2a0604a40350ee61bb20404746985d2ce43a7cc2f1856⟩,
⟨1651,0x19d012584601820a104801e40ae020,12,0xad601c829f129c062816c000c183c307a60fc89d92dc⟩,
⟨1726,0x19a208c026012007902b8080014005,3,0x15ac29e0072⟩,
⟨1763,0x35939d012584001fe0fd06d030416009003c815c080020,33,0x6bb25fe5e34bb510fc2f785eec585135e2554490435f067300303bf8c1e183d29e260fcb50986530bc0c502d8113b25b839f868b18562bde577068f1503⟩,
⟨2131,0x3593a6ece8892c13009003c80a4030005,19,0x37f014082970870100c03285060a745b20c32985e30ac16c096e1840308639a43fd8139⟩,
⟨2532,0x6b274dd9d112583041500a104c81e4048018,14,0x6fe0281052e0b2028b84042d906194c2f1856308639a43fd87cd⟩,
⟨1723,0x6b2443a19c0c604001fe0fd07883681ac0c105d02c014009b04c824010e040,11,0x1aec97f8fd816145e0857895ef2a064904aee12aa⟩,
⟨1723,0x3593a6ece8892c2000ff07e83c41b40d606082c015009004381e4080018,21,0x12f525fe60a087e06bb2f1a5da8bde17bb26bc2790955124110a604e400b913b25b857bcaee07cd⟩,
⟨415,0x359224b07c03681600a803081600ae020,35,0x2bc429d14f030783bf877d06bb05d81f34371819f1a3c0c502d8113b25b839f868b1840308601205a78ee61bb23bac6ed185e025204040350e8d30ba6158b390e9f⟩,
⟨748,0x6b273a024b08003fc1fa0f106d03581820b00488184080021,25,0xfc628aa51707f8112121224bfc7b497bb1fb03be8585135b15d82bc495512410e3a53c489d92dc2bde5770a81872b⟩,
⟨1763,0xda86c8f4dd9d112584001fe0fd07a03c41d20da06082e81600a004881e40b005702000a4032005,36,0x2cca13c0a3917b2302854045850b0112865910a4f94ab1c1048684c00a2d09e2138c27f05010f04091013b80db05685a84b64174930ca617818a05b02a061fec09c8e3e⟩,
⟨425,0xd64892c1f00da05802a013009104381840b0057,72,0x106e215443c835c1748312464792122428174c02e006705c006a4b22028a0e621da47040dfc145a275428e0a640a0c1b8c5e688001c8038f8176871a2d905c00ba498650b604b70c2195ef2bb81cac3870706308c39647348e910ff604e400b87cd05d8067c0948eeb1bb43b986ec985e169e0404746985d2ce43a7c0350e7e1a2c615868f0048⟩,
⟨425,0x6b244960f806d02c015009104381840b0057,41,0xff01f8c5154a2e1091224260a0bc112ff2f785ef4bdd8f3c26b63da49551241035244ec96e0e7e1a2c3bac6ed15ef2bb83478a81812900d43b986ec81011d1a6174b390e9f30bc6158395819f⟩,
⟨748,0x19ba12583fc1fa0c105802180c2021,10,0x955071c26bc60f0bdd8efe1e1844ec96e072b⟩,
⟨257,0x1ac912583e01b40b005401840b0057,26,0x2ce06bb0e2a1c640d482ec033e04a47758ee61bb437645a7810130bc347873f0d1630860120746985d30ac59c874f806a⟩,
⟨297,0x1ac912584001fc0fd07c03401800b0054026012208702c015c082020,40,0x47c1a7c7c7183f0c8e17e047009020cc22b2434c86780d061a9070a8a9f1c7c174851e0d0714942d7cb5096e22e9261942d812dc1cfc3458c2180481a323bacc2f0e8d30ba6158b390e9f⟩,
⟨297,0xd64892c2000fe07e83e01a00c005802a013009104381600ae020,16,0x1ea14f03e7183f308e2c6458d01292d426194c2f185622764b700240017⟩,
⟨297,0x359224b07f03f41f00da06002c015009104381600ae020,16,0x2ffa36f07d291d91b4604a4af515dc1a3c01a890b8dca020239f868b1856⟩,
⟨415,0x1a6e0bc030015007f03e81e40ec058,8,0xf9c611c3fd8b1a14782cfc7540ec5⟩,
⟨297,0xd64892c1fc0f806d03001600a804881600ae020,43,0x36f029491e125ea0bacc1e1788304e5fe03d80efe1df43c3009495ef2bd43b980cf8d191dd65a84ba4986530bc0c502d8113b25b8610c0240e8d30ba59c874f95dc1a3c01a890b8dca020239f868b1856⟩,
⟨415,0x34dd9d008c04001fe0e106e0340150098048821c0f206002c015c082020,18,0x6cc135226843e3828087930c8e11cc06d80fc024c048c29e0407307e11c400b8a4a⟩,
⟨425,0xd6482000f206a02d0160070029,5,0x81a14502034c2b0e9f⟩,
⟨574,0xd64e9bb3a224b07f83f41f00f107403681aa0ba05802a01400910438180070030,15,0xa080be82e01b143c88b64186530bc615896e12171b9404e43e68017⟩,
⟨748,0xd64e9bb3a224b08003fc1e20e906d03401600a004c024411008703200a404e018,20,0x28b8174c43996440ece38206fe1856308a39647348e911d3e59c853205380a0c610c2d812dc⟩,
⟨415,0x6b244960ff07e83e01b40b0054026012208702c015c082020,47,0x39cc2e9873f2c84385470c02ec00ce0b800a302821c7c08f847005380a0c0f4c09c82eb0f9a067c52516a12d906194c2f12dc062816c0c2180481d1a6174b390e9f00d411c490b8e7e1a2c615800b95ea1b940404aee0d1e⟩,
⟨415,0x359224b07e83e01b40c005802a013009104381600ae020,16,0x5d614f03e7183f308e2c6458d019f2d426194c2f1856062816c00240129⟩,
⟨415,0x1ac912583f41f00da06002c015009104381600ae020,20,0x220636f07ea0fa523b2368c0cf95ea2ce444ec96e15dc1a3c01a890b8dca020239f868b1856⟩,
⟨749,0x3757a6e07e030015009b04c01e40b00570208080036005,12,0x307e14f047001020ba41a485af16e230ca610c7540ee6⟩,
⟨749,0x1babd3703f01800a804d82600f205802b8080036005,11,0xbac29e07ce307e611c58c8b1a05da5a84c328314⟩,
⟨1723,0x6b241f807902e01600ae041,14,0x7058b4c14282cd45250b5e1d3e5d24bab18651d503b98c2f1856⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨415,0xd64892c1f00da06002c015009104381600ae020,35,0x18643060647307e2c6435d9352265435bc6de8dbc2ffa3e948ec8da305da067c00b985e1a3c16c096e00481d1a6174b390e9f00d4485c6e501011cfc3458c2b0129⟩,
⟨297,0x6b244960f806d03001600a804881600ae020,31,0x36ac8f7852929e00bacc1e17882ff01ec077f0efa1e18067c09496a130ca617868f03140b6044ec96e1843009001a890b8dca020239f868b1856⟩,
⟨415,0x6b274dc24b08003f41f00f106d03541600a804c024410e06002d0160082021,40,0xba639ccb21018e1c2a3860176006705c00518141023e00d83bac3668b5f027206a471987cd1cd21bc038006fd2d906194c2f03140b60610c90b8dca0e56005c5250e8d30ba6158b390e9f⟩,
⟨574,0x1ac908003f41e20da06a82c0140099048822810e060,9,0x11031b783f507d28da32ce4485caf50dca⟩,
⟨748,0x37afa6d07c03b01cc0e106f83701b40d606803341900b7057827c0dc05e023011404e02400e805c010005,10,0x6478b99179a2e1c0210b8a09de5c1c5cc134a⟩,
⟨748,0x1ac9d36e8f84cc24b08003f41f00f106d03581900b7058028013e09104382040fe07603001780b004602280a403a019,55,0x45e87c4176e2ef460b0a7d0ea72b443b3817615b726943660b23877f1c584cf44330e081bf821d84208a36145a09dc03588212d905d2490b95ea1b94577072c8e6a1d2204e43188f8e0a02091006d80170ff63a34c2e96721d3e5a84c32985e30ac0ad018a05b0⟩,
⟨749,0xda86b273a024b07883681aa0c9058024410e060,3,0x3638ac71856⟩,
⟨415,0xd64892c1fa0f806d03001600a8048821c0b0057,64,0x1b304d089a90eeb05d80bb44c2098609c613f827d84fd0a023e3801202440c8e17e01bc80db007c0ad009c81a90ff614f058b07ce1cb260fca7918471cd42c6458d019f047c57a874896a130ca617868603140b6044ec96e00481d1a6174b390e9f2bb8347803512171b94040473f0d1630ac1cac0948017⟩,
⟨748,0x359224b08003f01600a8048821c0f206002c015c082021,36,0x30283e94295146e0e00155cb280eeb0f9a387871f0d19035239645188a14167e2d785aa8a4a1d223a7cb39174930ca343002412171b9439f868b072b1d503b98c2f1856⟩,
⟨1263,0x8c016007002900c8058014005,3,0x91006d82b4⟩,
⟨415,0x6b244960f806d03001600a8048821c0b0057,58,0x550849020ec5adc2598f6924820f3429e04ef1308275427f0a36104204e43fd82ed162c1f3872c983f29e42a20c238e6a16322c681760ea81dcc067c00b8e912d425d24c32985e25b80c502d800481d1a6174b390e9f2bb834780350471242e37280808e7e1a2c61583958129⟩,
⟨297,0x359224b07c03681800b005402440b0057,59,0x42182fa054204400ad077b943e0a5255f86d195ef2bd436ac7730eeb16bc2d7ca7801a90ff660f0bc418272ff05d8cbba8b1a0f60397c77f0efa1e183c500cf872b02525a84c32985e1a180c502d8113b25b8610c0240e8d30ba59c874f95dc1a3c01a890b8dca020239f868b1856⟩,
⟨415,0x69bb3a024b08c04001fa0f107083541820b0054026012208703c81600ae020,35,0x3c58bbc976a0c6250f8a9017bf2f785eec2fc0b0a26ba1380a4f84730d3e1e4c06d80fc0ad60bac29e14f1307e0c502d8113b25b8485c5ba91ec002e57a8af79503⟩,
⟨748,0x6b274da24b07883681aa0b0050024410e07903501a40c0029,4,0x1b14208471f1856⟩,
⟨749,0x4001fa0f407883941c20dc06803041740b0050026c0c0040,7,0x5ff06df182b15f053e8b239503⟩,
⟨415,0x6b2449610007e83681820b0054024410e07903001600ae020,44,0xa383bac4ea8d19145a382017682ec14c814e028302eb0ff639643e68e69308c067c7488e9f2ce45a84b64174930ca617818a05b03086012090b8b752bd457bc11f11ec1b94577068f0e7e1a2c615889d92dc⟩,
⟨1308,0x92c2000fd07a03c41d00e106e03041740b80580244110087,13,0x111a1f2050f8bdd8ada16144d7489d92dc242e2dd48f61503⟩,
⟨1491,0x33a024b08003c41c20dc06d0304160091044021c0c001e,18,0x6df0af72ff65efcbc317782ef25dd48438f8e0c62191c2fc12dc242e2dd48f614f1⟩,
⟨1763,0x1e20e106b031816c0b0053028013c0980488238110087,8,0x2ef649a4bba81d9210e485c00d0017⟩,
⟨1308,0xdebe9b849610007e83d01e20e106e03681820b0054026012208703f81e40ca06002c015c050021,44,0x22da45803e40f900dc61e085d784c809ba18302e406680c3219c02e98940293e147016682e000482e4c71f0a361a325b54ba48d1e0b60485c8f607ce29e22a1c06d83790ad614f0c1f87cd2d42385409f8017⟩,
⟨1763,0xd6483fc1fa0f106d03401740b0050026c122087034819402800c,10,0x17000241e442e4c71f186530bc615809f8017⟩,
⟨1023,0x6b2449610007e83681820b0054024410e07903001600ae028,53,0x17be2ef04d581ff82e01280261812209d509fc28b43718eeb0a380de470400db0ad60bb429e0e59150e53c4c1f87ce0f5a1f347488e9f2ce45a84ba4986530bc0120238921716ea005caf515ef047c47b06e515dc1a3c39f868b185622764b70a81819f⟩,
⟨1308,0x6b241fc07903b01a40cc05e02000f0074036014809003c014,17,0x4902dae38ec31a0d70155c397472d888a1bf8205cbae98650ff63bacc2f1856⟩,
⟨1763,0x359207903b01c00d006602c010006c02900c8040014005,19,0x5b241f516bc10c6074c6fe027700d628b403616c82e926194c2f185600341fec09c82b4⟩,
⟨1308,0x35939d012584001fa0f406e0304160098048821c0f206002c015c052021,42,0x6cc1352268814703718f8e0b7c191c2fc0e2c09c613f827e850104b058ec27780db05680bb429e0a8729e260fcb3916a130ca617896e03140b6011c490b8e7e1a2c61585ba91ec1b941fec09c8017⟩,
⟨1763,0xda86c8c2000fd07a03c41c20dc06803041600a004d81e40d006002c015c0800290108064014005,13,0xe0805da28b436784fe00d813bcb5096c82e926194c2f07fb⟩,
⟨415,0x359224b08003f41b40c105802a012208703c81800b0057,47,0x34645668a2d2ec23820b5d02ed079a14e037182ec0352396473498460a381fec1ff819f047c57bcaf50ee91d223a7cb39174930ca617868603140b6044ec96e18430090577068f0471242e39f868b185616ea47b06e50017⟩,
⟨1023,0x37af9d012584001e20e106d0304160098048821c0fa07903001600ae020,16,0x1ade0cd431105d30bf0138023983790d3e036c2b5853c2d425ab800b983f⟩,
⟨1308,0x1ac908003681aa0c105d02c014009b04c821c0c0040,6,0xbc10fd815e2368c9551241⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨717,0x36a1b23ce8092c2000ff07883841b80da06082c012208703b01a40c005802b8084032009,28,0x22343e407d990862ef4603cc0a146e2ca038785d604dd0c18172430c85d3059a0b80c32985e0b6044ec96e121723d860fca788e3e⟩,
⟨717,0x1b50d91e9bb3a024b08003c41c20dc06d03041600a8048821c0fa07903b01a40c005802b80a0042019,24,0x1b304d489a08f8e0f26191c2718501049209101668eeb1d8a28f0b50974930ca617890b91ec1d5015ac06d8017⟩,
⟨717,0xda86c8f4dd9d012584001e20e106e03681820b0054024410e07d03c81a40c005802b80a0042019,23,0x3c94a37149f2ca00b803c98e1e04883bac4ea8d1209fc34641668e3e2d426194c2f121723d815ac06d8017⟩,
⟨1491,0x1ac912584001a00c105802a014009104381e40e806802c015c050019,32,0x28d439cc792873f293e018c03382e00f2637f070f024413aa344827f0a362d425d24c32985e1cfc3458c2b056b01b6005c72c87ad00903a4474f9672⟩,
⟨1776,0x1ac908003fc1e20e806d03601ac0d006082e81600a004f826c0c0040,5,0x17bf16105e289a20da7⟩,
⟨2048,0x5e00fe07d03c81600ae038,4,0x14783b1468c8ea8⟩,
⟨717,0x6b273a024b08003681820b0054024410e07903001600ae028,40,0xb7a191c30606f026544bfc1668e3e1cb2174c3d68e911d3e59c82d80048242e3aa01ff8e7e1a2c3bac400056b0a781470a7891ec1b942dd4aee0d1e25b860fc773019f2e926194c2f1856⟩,
⟨717,0x35939d012584001b40c105802a012208703c81800b0057,43,0x4bfc3780d981c7c4d489a20f8e146c191c27f0501049213bc15a02cd1dd6200006d856b0a781470a78983f2d425d24c3292dc062816c0aee0d1e242e39f868b0b7523d8372800b8ea81dcc067cc2f1856⟩,
⟨415,0x1ac912584001b40c105802a012208703c81800b0057,45,0x52c12ac5de4bc317b01f4c5efcbdd8b082956260027789d509fc3ab87758a361a0c1fec17607cd1cd261181668ea81dcc067c00b96722d425d24c32985e062816c002415dc1a3c485c73f0d1630ac2dd48f60dca⟩,
⟨297,0x1ac912583e01b40b005402440b0057,49,0x4ac0488134c27189d5056861144c0053a14c860fca4f92aa15922a18a78183d160c2c203fd983c2f761ec077f0efa1e18067c8f60b7502525a84b6a986530bc0c502d8113b25b86100c2180481d1a6174c2b16721d3e01a86e50101⟩,
⟨415,0x19d008c038414209003c815c014005,4,0xd7c4a78395983f⟩,
⟨717,0x1a6ecd104601800a804c02400b0005,2,0x5748186⟩,
⟨748,0x1b50d6484001fa0f106c03541a00a004c822810e060,10,0x7ae0f702b1c5f3888197fa1b786158af50dca⟩,
⟨1023,0x1bd706002000f207602c0104060020,6,0x54f868314785b88ba48a4a⟩,
⟨1324,0xd3767404fc14007f83f41c20df066030015006002080e8070030014008002200f,9,0x8590f0a1a081d086590c8e26189a90dc4⟩,
⟨1491,0x6b273a024b08003601aa0c0054028013208703c81800b005702080a0040011,37,0x3ff16be3464775852c1b7e56dc881808e2b7455d0ad48ccb05d857a834916942dc46194c2f113b25b839f868b18561b94005c22794f1150e292872c87ad00903a4474f9672⟩,
⟨1776,0x19d01258104042011,3,0x17e020f0417⟩,
⟨2532,0x1ac908003f41e20e806c03541a00a004c822810e060,8,0x1eb83dc0be711032ff436f0af50dca⟩,
⟨340,0x1ac9ce8092c2000d806a83001500a004c821c0f206002c015c082011,33,0xc49179a02b4aba15a9199627907358dfc1c7c0a5c0aa00b801720b202e986920de05a50b64186530bc44ec96e0e7e1a2c61586e50017089e53c40240a87⟩,
⟨1491,0xd64e9b84960c005402400f2040,4,0xf9c611c35e8b1a⟩,
⟨340,0x1ac9ce8092c2000da06002a012008703c81800b0057,19,0x5506d18403059a60f40cf983f2d426194c2f1856062816c0aee0d1e1b94005c2e98048⟩,
⟨1725,0x6b273a224b07082a014209003c81600ae005,20,0x1bf8205c05c00b9080a145c42982eb0e565a84b64186530bc615818a05b0308639a43e68048⟩,
⟨2770,0x6b273a224b04c02400f205802b8104052005,11,0xbac42986f22d426194c2f1856062816c0c218048⟩,
⟨425,0x359224b07c03681800b0054021c0b0057,62,0x997182c260e382087e8403145a4a9805d89d5293a26189a90dc41b7e56dc881817d2b7455d0ad482ec1b46490456906bd2bd43b987758b5e16be06a472c87cd1cd2055052505d31d225b20ba4986530bc343089d92dc1cfc3458c2180481d1a6174c2b16721d3e577068f006a1b9404040948017⟩,
⟨415,0xd64e74049610006d030416009004381e40c0057,18,0x39306be0a38067ca78983f2d426194c2f185625b80c502d815dc1a3c372800b8b75⟩,
⟨1763,0xd64892c1f00da06802c015009d04381600ae019,50,0x7540ee6146c1b8c0be95e82afc36f0ba492dc1cfc3458aee0b751cb239a474882eb09fc4ca868f17fc2f7e4d6c98f149f1300138c27787fb0f9a0c502d816a130ca617802406bd033e06a400b81291b940404746985d30ac59c874f806a⟩,
⟨1763,0x6b2734424b07c03681600a804381600ae019,41,0x5e008703b3803615b702fa56e8aba15a90dc618302068403307a5b2073f0d161b940bac4c304e309de1fec3e6819f035204a4080806a1d1a6174b390e9f0090005c18a05b02d426194c2f1856⟩,
⟨2770,0x1ac903c81a80d2029,3,0x37f040d0817⟩,
⟨1763,0x359224b07c03681600a804c021c0b0057,55,0x53e8af50ee61c103aa05168a3616141cb49a086450dc6527c4c004e309fc13bc175803e10a601940ce16a12e926194c2f03140b6039f868b18403086577068f0b750d7a005c6e50e591d221fec56907cd1cd2067c0d48129020201a80240e8d30ba6158b390e9f⟩,
⟨257,0x1ac912583e01b40b0054021c0b0057,25,0xafa21f814706d192aa24821b8c35e819f16ea06a400b913b25b83a34c2e98562ce43a7caee0d1e00d437280808129⟩,
⟨257,0xd64892c1f00da05802a00b0057,31,0x37f014b8293087060fc1640a86307a2b483fd840230781ec072f8efe020204a4b64186530bc44ec96e183e3080610c0240e8d30ba6158b390e9f⟩,
⟨297,0x35939d012584001aa0d005702b012207902b8104060029,34,0x17611f00a7814a87730dca00d828505a28ad21cb2398ca78983f1d223a7cb3916c82e926194c2f0d0c062816c089d92dc1cfc3458c2b0a4a002e61acc218048⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨297,0x1ac912584001b40b105402440f2057,46,0x17611d91b463b986e5053700d828505a285ef263a2b4872c941b1cd204a400b8a4a30d61f2058d120723fa47e490212081d223a7cb3916c82e926194c2f0d0c062816c089d92dc1cfc3458c2b18430090577068f0922⟩,
⟨340,0x1ac9ce8092c2000da06002a012008703c81600ae030,17,0x6610d701a442fc0b4f0c3e1bc00aa05d32dc46194c2f18560090100cc1e983f⟩,
⟨340,0x6b273a024b08003681620a804381e40b0057,22,0x56900b60ff6398c3e4144d28620550201983d29e260fcb64186530bc39f868b1856009024880948017⟩,
⟨340,0x359224b08003681620a804381e40b0057,56,0x1bf828b43988781130c3710adb95ba2b520bb035e8eeb1dcc368c6e50b5f14282d142e9947729e0100c42980b900d81cb851401390ff62b4872c87cd1cd2055000b8e911d3e59c8b64174930ca617868603140b6044ec96e0e7e1a2c6158c2180482bb834784910129⟩,
⟨106,0x6b244960f806d02a00b0057,29,0xdfc052e0a4c16407fb15a410083d80e5f1dfc05500948922020201a8b64186530bc44ec96e183e3080610c0240e8d30ba6158b390e9f⟩,
⟨257,0x359224b080036c16009103c815c082029,40,0x288645e8ad7961b20ee60a0bb7177a2ff25ff46df121723b23da47730dca02b628505a296a12e926194c2f0d0c1cfc3458c2b132d260a4c0898092dc002e3c4cc218ad21cd2585c02407fb⟩,
⟨340,0xcdd092c2300db04c01840ae029,4,0xe36049c00b8f13⟩,
⟨425,0x6c8f4dc24b078836c16009104081e40d006102c015c080029,37,0xf90283641f8a2197792ed4586cbdf97bc16144d788ec12aa1ed20550a818ee61dd6376451616a130ca6178a77132d260a4c0496e0f13308639a43fd8ef11634611cc229617⟩,
⟨425,0x1ac9125836c16009103c81600ae029,41,0x980295627547758a3610003aa07731363161060a0be017f92ffa36f88f612171b9406a458d01012e926194c2f0e7e1a2c4c14981130125b8611cc228ef114502b4868618560ff639a4b0b8048⟩,
⟨425,0xd64892c1b609103c81600ae029,10,0xa0d91fd23f206a473f0d1630ac0120a771617⟩,
⟨106,0x359224b07c02a00b0057,24,0x16c10e020181a90ff62b4800b87cd1cd22a14b0a8f132c2e01a8b64186530bc610c0240e8d30ba6158b390e9f⟩,
⟨425,0xf807a03b01d00e507003641aa0d005802a4130087,8,0x25144140bf417cd2f4a4e28aa6139c⟩,
⟨1720,0xf107403981ac0c805f02bc152096048823810e006,9,0x155428b007687e317c72f483f1481f8f6a⟩,
⟨1725,0x69001e20e805d02b81580a9048822810e036,4,0x1f925e984be111c⟩,
⟨425,0x3593a4007c03b01c00da06b034017c0ba054826012c091047022810e07503801a807403601880b8014006,26,0xb65030707bc219835e86b81f0406a47160e081c323964748882e2828577023891f71cfc3ab070a8e8d30ba6158b390e9f⟩,
⟨1725,0x1ac9ce8092c2020f806d030013009103081600ae041,57,0xb311cba396c0d48ccb0d6a597cb3504fd0a022b2433c0f8e05d211cc3520a9f0c8e17e006d810202f4048c29e016b2d425b88b91986530bc347818a05b01cfc34580350a64150e0120a788efe00340060c1e183d307e44ec96e0ef11bd82928746985d30ac59c874f86ea⟩,
⟨1725,0xd64e74049610107c036818009103081600ae041,39,0x199c32386b51fd6332c8488f202f085e98bd40f49080c490495186bd0dd45c8cc32985e282859c8aee0d1e08e247dc73f0d1630ac53c47b50efe307860f4c1f913b25b801a87788dec⟩,
⟨1763,0x1ac9d36e8fb3a024b08083e01aa0b004c01840b0057,48,0x18922f34aa41540221c1ab4b2f84fd1c104fb077304731c2a3ab04c2010401b6040808c056b02f414f038e96a12e466194c2f0d0c1d1a6174a0a006a1cfc3458c2b0018307860f4c1f913b25b83bc46f60e591cd43a4474f9672⟩,
⟨1725,0x6b273a024b08083e01b40c004881840b0057,54,0xb3e949a24324efc7f80ff2293a58ec8488fd7221c5e10ae995d22a9857a0c0d17a815b644048029023080c490495186e31cb239a858b0b1a0d7a3a4474f94142ce4577068f047123ee39f868b185614c82a1c02414f11ed43bf8c1e183d307e44ec96e006a⟩,
⟨1763,0x35939d012584041f00e106d02440b0057,32,0x1e922954bd308001e403bac77311f02c605734b17974930ca6178746985d1d3e5050b3911f71cfc3458c2b14f11ed43bf8c1e183d307e44ec96e006a⟩,
⟨1725,0x1ac9ce8092c2020f806d02440b0057,37,0xee82b6e484890a0ee6130c3bac56d91ed2a5a279ca9713f616ea1af46e506e330bc3a34c2e8e9f282801a8b390e7e1a2c61585320a87009053c477f183c307a60fc89d92dc⟩,
⟨1763,0x3593a4007e83e01c00da06b034017c0ba054826012c091047022810e07503801a807403601880b8014006,12,0x2c8e38200d48e591d2239f870a8e8d30ba6158b390e9f⟩,
⟨363,0xd64e7404960f806d030013009103081600ae041,64,0x2e4c5b2c3d083de1c4a218c3718ccb1a461ad427f04fd0a022b2433c0f8e05d211cc3520e15153e191c2fc00db020405e8091853c02d60610b5096e22e465d24c32985e1a3c0c502d80d16105c01a82388a64150e0120a788efe00340060c1e183d307e44ec96e0dec14942d3c746985d30ac59c874f86ea⟩,
⟨363,0x6b273a024b07c036818009103081600ae041,45,0x984135260e07358fd7179e6130bc206a92f504ae07d50f492202101892092a302d61ba85a7986530bc3a34c2e8e9f282859c8aee0d1e08e247dc73f0d1630ac53c400c0f6a1dfc60f0c1e983f22764b7003506bd⟩,
⟨1705,0x10e87c032018c08003f41e20e806802e816009c0488228110087,4,0x28863c58a369200⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨1763,0x6b2747d9d012584001f009804881840b0057,56,0x1bb43bac35a921a19961aa431898112ef25da82fc17a62f505e94bd204e009fa3f2477304731308261808200db0ad605e829e071d2d425c8cc32985e1a183a34c2e941423ee39f868b185629e200607b50efe307860f4c1f913b25b801a86f60e591cd43a4474f9672⟩,
⟨1763,0x3593a3ece8092c1f00da04881840b0057,62,0xa8b149a23364ee8a2d163b27384468910116d22ee4b748a692191fd63fc07c98ff2291252748488fd72f085de4bc317a62f505e94bd215e830343ea88119101200a101892092a30dc639647350e911d3e5050b3915dc1a3c11c48fb8e7e1a2c6158a788f6a1dfc60f0c1e983f22764b7003506bd⟩,
⟨363,0x35939d012583e01b40c004881840b0057,4,0x163405ac02406e3⟩,
⟨1763,0x6b2449610007403681820ba05802a4122087,3,0x5a05ba92dc⟩,
⟨363,0xd64e7404960f806d02440b0057,21,0xfaa23e0485c6e5016b0dc61af477f183c307a53c4c1f913b25b85050b3911f71cfc3458c2b006a⟩,
⟨425,0x6b2449610107e83e01b40d006002e813009104381840b0057,52,0x35214047c804dd10e62eb056486990cf038643520a9f14780ffc68c8d0d1dd6597cb3517491a3c0c5089d8e7e1a2c01a8c228dec0034005c5250b451a1839a453205d225b816c037298432dc46194c2f0b4f163205ac746985d30ac59c874f8048⟩,
⟨425,0x359224b08083e01b40d006002e813009104381840b0057,43,0x3f3cbd20873159258ec7e48eeb0cf01a7470c098010002a6859a89ae1dcc06a453205d20dca5b88ba4986530bc16c096e1843282847dc73f0d1600d461145250b4f163205ac0240e8d30ba6158b390e9f⟩,
⟨425,0x1ac912584041f00da068030017409104381840b0057,22,0x8e90f202f0c5e98bd2102303524b70a0a11f71cfc3458c2b0e591cd205ac0240e911d3e59c87b5006a⟩,
⟨1725,0x1bab08083c40f206102f81600ae041,8,0x1dcc59a859f8eeb1a1e3434ba49865⟩,
⟨425,0xd64892c2020f806d030017409104381840b0057,52,0x1478275470a89801c103f5c88717842a9857a0bd4110120464904951983c0dca1ba439586b52ba4332c0d497232e92619489d92dc30865050aee0d1e23ee01a872c8e691d2237b05250b4f0d7a2c640b580481d1a6174b390e9f1cfc3458c2f1856⟩,
⟨2780,0x1a6ece8892c2800c005d82000c2038,8,0xbee188432406830dd02408c218b19⟩,
⟨2781,0xd37674435219008003f41e20e806802e81600a104d8244110087,13,0xf9020ea506c8ba94430d5251b4c08976a2f4c5e94bd2113b⟩,
⟨2807,0xda86c8f4dda40ce886a01e20e8054824410e08003c81a40b0041,15,0x262043e89801c3c1e407e48fc81f8a5b54ba4986530bc20b88fb8a4a⟩,
⟨2781,0x359224b08003e01b40d006002e812208704001a40b0057,40,0x1dd6590870c080028dc2cd4773181115ba5e9857b8a640ba21cac7a60faa2dc45d24c32985e0b604b70a0a11f71cfc345872c8e691d223da80350a4a163205ac0240e8d30ba6158b390e9f⟩,
⟨2808,0xd91e9b419c0c804001e40d406102f81600ae038,10,0x5f30e19179a28f06478d0f19305d24c32985e⟩,
⟨425,0x359224b07c036818009104381840b0057,50,0x775921a137226b84c0149d1fae5e10bd4102324821b9439586b515f048509068ccb15ba06a456e0b45169e292858c96e22e466194c2f0d0c30863a34c2e94142bb834788fb8e7e1a2c615803518461cb239a40b580481d223a7cb390dec⟩,
⟨2781,0xdd5e9b84962240fd07002020f106d030415209104381e40b0057,20,0x24323c80a7193570a3a15ac4000ee6130c3baca9689e72a5c5d24c3292dc23ee3da85ba93f6⟩,
⟨425,0x1ac912583e01b409104381840b0057,25,0xafa0dc62b74bdf18212f4c5e9cbd20fcb27ec2dd40d4985e25b80120746985d1d3e5050b3911f71cfc3458c2b006a⟩,
⟨2781,0x69bb29224b08c02a411205802b80e0040010,5,0x22207a20b8018a05b0⟩,
⟨2951,0x6eac3e010107e83c41dc0e807002c00f206102c015c082020,8,0x2cbe51ac66586b50d7a5c8cc328b4f⟩,
⟨2489,0x35939d112583e012208603081600ae041,42,0x775921a28dc2e1c4dc89ae1300527477990bb15ba1ba45a78a4a2d426194c2f18431d1a617474f94142ce411c48fb8e7e1a2c61580350e69009037b077e97a4301e3c30bcf8ef930783bf889d92dc⟩,
⟨425,0xd64892c1f00da04881840b0057,45,0x56b07a2200085d8ee613003baca9689e72a5c2c048f013f6163426e4a78183c2f105e9077e8efe1df43c300d4974930ca617889d92dc30860120746985d1d3e5050b39047123ee39f868b185600d4611cc22816b⟩,
⟨2489,0xd64e74449610007083681740a9048821c0f2057,24,0x1f922600bd300fc2f100f4c8f091d90e563ea8b50986530bc4b70c218048282859c823892171cfc3458c2b0017⟩,
⟨3031,0x10007e83e81e20e807083541780ac0548270122087,14,0x83a8f9622f43f14bb717a92ef460b08ff14f82bd447dc90b8f6a⟩,
⟨3031,0x1ac912583e01b40c0048821c0b0057,39,0x256837e89d216bc1a487730bd712044bd898e92f225e64bd0a1b09b92e926194c2f12dc3086505003515dc1a3c28885250b191cd205ac0240e8d30ba59c874f8dca035239f868b1856⟩,
⟨3031,0xd64892c1f00da06002440b0057,44,0xb6c088013003d105c03bcca37183c2f3e603cbd20efd1dfc3be47860bd71444292858c96a130ca617818a05b022764b70c218e8d30ba3a7ca0a167208e247dc0350e6902d6012090b8dca035239f868b1856⟩,
⟨3036,0x6b273a224b07083681820a9048821c0f2057,15,0x5ef8bd38afa1f9626e496e14142ce447dc5ba95281cfc3458c2b13f6⟩,
⟨363,0x6b244960f806d02440b0057,24,0x160c5eec77d0f0c17b847b09fb152816ea2f5c6e501a902d647dc89d92dc1cfc3458746985d30ac59c874f806a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨425,0x1ac912587c02020fd07c03541800b805801840b00570208080022005,43,0x2e6088700241c1039641b582c91c2a1d4c2590e5d07fe28f06b80d191cf03bacb2f8b872bde59a874897492eba44ec96e141400d4292835a86bd1cfc34586f60b4f1d1a6174b390e9f2e466194c2f1856⟩,
⟨425,0x3593a4012584041f00d506002e016008804381840b005702080e8040011,45,0x13ba17684100b1d88301d5c3860b310449088410fc59f8b352a381a484d70ee603526044c1a97a62f4e5e907a4974900905050035001708c2119c35a86bd1cfc34586f60b4f1d1a6174b390e9f2e466194c2f1856⟩,
⟨425,0x1ac9d20092c2020f806a830017008804381840b005702080e8040011,17,0xeeb1a3259a81ff8692124406a4c32985e1cfc34585a78e8d30ba6158b390e9f⟩,
⟨713,0x6b2443a1f008003f41e20e806802e816008a,9,0x145a2c764468b23944328da51b8c2b1672⟩,
⟨3031,0x35939d0125889043a1fc08003f41f00d506002c010e06102c015c082020,41,0x119b28b83e50564910d22341a90a1f0a3c0c8e3bac6b78d0f0cce343435886b519960b24af796e22e465d24c32985e22764b70a0a006a1cfc345852514f11bd82d3c746985d30ac59c874f9811⟩,
⟨425,0x35939d012583e01aa0c005c02c010e06102c015c082011,54,0x9dd0bb42080119cb21163b10601ad47758eae1c301124221043f1ac2200059f8b350d241aec59109ae1dcc2f5cc1417a62f4a5e907a497232e92505073f0d16149437b05a78e8d30ba59c874f81a90de0299002414f1168260fcb50986530bc61580350a87⟩,
⟨425,0x1ac9ce8092c1f00d5060026410e06102c015c082011,35,0x25d07f610402f663ab8564897c223a0ffc348867d27b84f6849101a9169e5b88c32985e22764b7073f0d161d1a6174c2b16721d3e2990543804829e24a8c03506f0⟩,
⟨425,0x35939d012583e01b40c004381600ae041,22,0x7eb0da31b9406a49208403030c60f4a78983f2d426194c2f12dc1cfc3458c2b006a2bb834780b58017⟩,
⟨3031,0x1b50d91e9bb4819d10d403a01800b005482000fe07902c015c082020,17,0x1381273826004398e080d3219e070a8a9f14783464b71174930ca61785251845⟩,
⟨3036,0x1ac9ce8892c35010107c030012008703081600ae041,38,0x29d040302081178773166a1dd62f5c8118d0c3080505000b8e591cd23a446f613e51cfc34580350a640ba21b78c2185b015b82d3c5250e8d30ba59c874f80482dc46194c2f1856⟩,
⟨1023,0xd91e9bb4819d10fb07c036c10107e83e01e20e8070030016008703c81a40c205802b8104050020,29,0x50112e81374af8879013002eb0716087713422b2470d83ff14782acc6888d191cf03bac5c3966a2e925d74c328d1e14942d3c35e985e⟩,
⟨2951,0xd64e74449610107c030012008703081600ae041,55,0x3fc84ae0ac9277258ec82013ec0d3a3ab870c166213002a6859f8b352a3826b877303ff302260d4c0a97b02f4c5e9cbd20bdc2e9220b8a0a0dec168a343073493e51cfc34580350a640ba21b78c2185b015b82d3c5250e8d30ba59c874f80482dc46194c2f1856⟩,
⟨3036,0xda86c8f4dd9d10d403a01600a904381e40b005701c008003200a,10,0x9f60f4a13000b8007e02222d426194c2f0017⟩,
⟨3047,0x1b50d91e9bb3a224b0d403a01600a9048021c0f206102c015c08203a,16,0x806112029d051217b8408cb71186530bc0c502d8184014942d3c36f1843⟩,
⟨3117,0x1ac9ce8892c44821d0fe04001fa0d505d02a410e08003081600ae020,31,0x527408e95a3221a506c35e143e19223bac6b78c981a1a1ac435a8ccb059257bcb91986530bc44ec96e14142ce437b09f28e7e1a2c61580241811⟩,
⟨2951,0x359224b07c036818008703081600ae041,56,0x1fe4257056493b92c8458ec82013ec1dd61a747570e181300200054d0b3f166a26b87730c2d30505ec0bd317a52f482f9c5c393e50ba22b7036f0b4f2dc45d24c32985e0b60610ca0a006a1cfc3458aee0d1e02d62928746985d30ac396473481a900903a4474f9672⟩,
⟨3047,0x1a6ece8850018009b04c02000820380180080036018,5,0x5030c4219203419843⟩,
⟨3136,0x6b274dd9d10d403fc1e20ba05b82c0152087,19,0x5ecc7f3919c28a05908b1d941b27384e8c7b40f6e276040e07a4904027d85050b391856⟩,
⟨1304,0x35939d112586a02000f806002c012008702c015c082020,60,0x28e86050739919f28b83e501a4807f027421cc3c80645108821f432c8ac90d0414604ea898018803bac5af8be70890299020185060a7406700c30bdc20465a84b6a96e230ca617896e03140b606100c21882e282801a873f0d16002e2928746985d30ac611472c8e6900903a4474f9672⟩,
⟨3333,0x1ac9ce8892c43a1fc0f803f41f00e106d03301800ba058026010005802b8104040005,57,0x15f112e838b028095a31c3211cc4c009860204036c07e053a0806112056486830d3a2164adb910d109c56e8a1f02c92bde57a8b50913b25b86100c21941400d4577068f016b144439a473f0d162f606054c240a64009017445250e8d30ba59c874f85b02dc46194c2f1856⟩,
⟨3333,0xd64e74449621d0fe07c01f00e106d03301800ba058026010005802b8104040005,18,0x29d010208063aa022f0ee61a0a6194c2f184030860120746985d30ac59c874f816b⟩,
⟨3333,0x1ac912583e01b40c005d02c010e08002c015c082020,33,0xfd61b464904682912622764b70a0a006a2bb8347800b97a430505e94c0897a60a3028886e50b871cd201205250e8d30ba59c874f8e7e1a2c61580d4816b⟩,
⟨3336,0x6eac4961fc08003841aa0c005d81e4082020,6,0x34914f812044bd897992dc⟩,
⟨3333,0x6b244960f806d030016008702c015c082020,46,0xa4e95a3023a56dc886941b2b7450f816495ef2bd43b987758b5e16be34148930d08302260a0bd317a52f481460c2f113b25b8505003515dc1a3c05ac5110dca170e39a40d4804814943a34c2e96721d3e39f868b1856⟩,
⟨3333,0x359224b07c03681800b004381600ae041,21,0x100a1b46408c379072b1a0a610ca0a006a1cfc3458c2b016b1cb239a40d480481d223a7cb390b87⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨425,0x1ac912583e01b40c004381600ae041,61,0xd9b1b0c5730775949d27382d7cbe717f31e86489033e1829304e60b0af789521a101a486d192411ede4a8c37a019c25ec17bc98e92f225e64bd09f289221a0a28886e50b871cd206a452516a12dc46194c2f05b025b8610c0240e8d30ba3a7ca0a006a2ce439f868b18562bb834780b58017⟩,
⟨2951,0x1ac912584041fa0f806d030010e08003081600ae038,60,0x2a9044386248e08179a3dec70a8461199628f035686b51a323434775965f2bde59a8b91974922764b70746985d2bb8347895197d02f50408c0680403307a60fc00b985030982c58a7916a130ca6178a0a0b0e1cfc34580350e591cd42c687488e9f2ce461586f6071902d62c640d48048⟩,
⟨2951,0xd64892c2020f806d030010e08003081600ae038,56,0x2a3011b04ae06b51fd838786878984130c28c451e09d21d5054707730b872e465d24746985d25465ec0bd218352f4e408c0680403307a60fc00b985030982c58a7916a130ca6178a0a0b0e1cfc34580350e591cd42c687488e9f2ce461586f6071902d62c640d48048⟩,
⟨3333,0x6d43593a6d12587c02020fd07c03d01900c405c02c010006102c015c040011,32,0x2b82323ca358bcd08ce332c5fd86b51c1058ec6838d0d221c3bacb2f966a2e465d24c32985e22764b70746985d1d3e505003516721cfc3458c2b0dec⟩,
⟨2951,0x6b2449610107c036818008704001840b0057,69,0x9742a3059f423606b50cce17e0052151c1dcc341495c154c2bd042487f61040130826184c88b872d5c5c8c746985d25463dbc92095dc1a3c5ec0bd217842f5060d4bd398112f4c408c0680403307a60fc00b985030982c58a7916a130ca6178a0a0b0e1cfc34580350e591cd42c687488e9f2ce461586f6071902d62c640d48048⟩,
⟨3333,0x1ac9125889043a1fc08003f41aa0ba05802a410e08003081600ae020,29,0x149d023a568c886911a0d7850f86488eeb1ade326068686b10d6a332c16495ef2e466194c2f113b25b85050b390e7e1a2c6158c088dec⟩,
⟨2951,0x359224b07c036818008704001840b0057,68,0x18922f34892846119964ae035686b52124199c7f605f8130802904e90ee61a0a2e1cb5717232e9244ec96e0e8d30ba4a8c7b792412bb83478bd217a62f5260a0bd297842f50408c0680403307a60fc00b985030982c58a7916a130ca6178a0a0b0e1cfc34580350e591cd42c687488e9f2ce461586f6071902d62c640d48048⟩,
⟨3344,0xce809fc45a21d0f804782000ff07e83c41d00d105d02c015208a044021c0c2011,18,0x323840a0a024cfc56481de2332443488d144328e8329465195d42b6e324400d0017⟩,
⟨2951,0x1ac912583e01b40c004381840b0057,65,0x143e25fe5084849011d1fd84100a4e95a31a201af016495ef1dd63b986ed0dd91de22e1cb5a913b25b83a34c2e92a31ede4904aee0d1e2f4860a0bd297842f506044bd3102301a0100cc1e983f02d6005cc28184c162c53c858c96a130ca6178a0a0b0e1cfc34580350e591cd42c680d480481d223a7cb391856⟩,
⟨425,0xd64892c1f00da060021c0b0057,29,0xfd61b4637285c3924101a06140201984c307a2c58c1f94f216322c680d496a130ca617896e0e7e1a2c6158024006a2bb834780b58017⟩,
⟨1651,0x1ac9ce8092c1f00da04381840b0057,36,0x29c654b4a971826084c229880284030d7c19ccc1e871929e260fcb50986530bc343096e03140b603a34c2e8e9f282859c80b5801716ea4f980d4806a1cfc3458c2b0dec⟩,
⟨1485,0xd64892c2020c104c02400f206a03081600ae020,36,0x152a382c7690dfc084c173420185030a7434302d812dc3080610c0240d071d5029202b588002e9218b8361172330ca3434775952e1bd83bc4773152d1cfc3458c2f1856⟩,
⟨1726,0xda86b241e20da06a83041740b7054826c132087,14,0x94697861fae5e90836902324823dbc89d94142ce461589f31040⟩,
⟨1485,0x6b24496101060826012007903501840b0057,4,0xb9a1c54c218048⟩,
⟨1485,0x1ac912584041f00da04381840b0057,45,0x93f2f604bc897a17a40d7c3fb081185cd2080177868c8d0d1dcc2600775952d13ce54b8778975d30ca61782d812dc1d1a6174a0a15dc1a3c05ac9f301a900d439f868b1856308a3964734867300903a4474f9672⟩,
⟨1726,0xd64892c3500fd07c036817408704001840b0057,68,0x12e060b04c00eae2a40274c6918c49032a2e4c5e68024012401fcc240403106e299029d0506020438544460e08283603809ce139a0ea83dc87b702e0209c40e07a4974930ca61782d818401d1a6174aee0d1e002e4fd8c230e591cd219cc7488e9f0e2a2298a0a167227cc39f868b185616ea17340d4806a25b8610c024016b⟩,
⟨1726,0x6b244960fd07c036817408704001840b0057,25,0xc2d30505e98bd297a40d7c577068f06730e2a2298a0a167227cc39f868b185616ea17340d4806a25b8610c024016b⟩,
⟨1726,0x359224b07c036817408704001840b0057,60,0x2f7c2c48bd394ab18803bac7690c281922119c35686b50cce140c059131e0c62100c074853a1300261808209d21dcc1af8b5717232e926194c2f0d0c0b606100746985d002e4fd86f60e591cd219cc7488e9f0e2a2298a0a167227cc39f868b185616ea17340d4806a25b8610c024016b⟩,
⟨2951,0x1ac9d37674435010007f83c41820bc05d02a410e040,17,0x17be23302c48a2a963b28364e709cd0f681ee440e07a494142ce461589fb13e6⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨1726,0x1ac912583e01b40ba04381840b0057,47,0x4484a2a92e323802c489a00b012f7c5e70c1417a62f4e5ea0bd297a4170e540caf78eeb1dcc37686ec86be114c617889d92dc00903a34c2e8e9f282859c8aee0d1e02d62dd49fb13e6035201a873f0d1630ac37b033985cd⟩,
⟨1485,0xd64892c1f00da04381840b0057,32,0x2f4c5ef48118afa03381af82e68e591cd219cc74896a130ca617896e184300903a34c2e8e9f282859c80b5801716ea4fd89f301a900d439f868b1856⟩,
⟨1651,0x6b273a224b0d404001f00c105e02e813009004382000b0057,48,0xfe100c41b853a0a0c00902b58b93147838544460d071a323820a0d8eeb01c04e709cd075405c02e1c81c0f492e926194c2f05b025b86100c218e8d30ba505000b8b7527ec4f980350e7e1a2c615872c8e6900903a4474f9672⟩,
⟨1726,0x35210007083681820ba05c02c0136040,5,0x12ef16025e18bd317a4⟩,
⟨3136,0x8c01e40b00570100064014008,2,0x111056b⟩,
⟨3344,0x10007e83c81e20e8070835419a0ba05802a4114087,2,0x7bf15a9⟩,
⟨3355,0x1b50d91e9bb3a20cc06402e81520a504d826012001b00c0050010005,23,0x6546248024179a01fc0491848080620dc532053a0a0c6194c2f1840308661183aa0e0827382230a0d939a⟩,
⟨415,0xd64892c1f00da05d021c0b0057,65,0xc4901102f340120bfb172620dc516847e0ad6346c6880ee61d8a346470a888c1dd63820a0d8b870ce603809ce139a274c1d50170104e20703d2435f08a62e926194c2f05b022764b70a0a15dc1a3c005c5ba93f6308c3964734819f2a5037282e6816b27cc01a873f0d1603523a34c2e985600903a4474f9672⟩,
⟨412,0x6b244960f806d021c0b0057,29,0x100b1b464a6c57d019c033e54a06e505cd27cc4fd85ba81a9002e5a84c32985e25b839f868b184300903a34c2e98562ce43a7c035016b⟩,
⟨415,0xd64892c2020f806d03000b0057,44,0x2cd43bac3490bd70dbc37285110ef130bc5050bd20f0c1cb2397c74893e51cfc34580350a6429e02928746985d30ac59c874f844816343c50543183f307a60f02010efe033844ec96e183e3080610c024016b⟩,
⟨425,0x34dd977125850018009003c8184082030,12,0xc4216d834186480dbc2d3c2d812dc308660fcc1e8a4a⟩,
⟨1485,0x66eb2ee24b08c026012007902c015c082008,6,0x620053a0de40c502d81840⟩,
⟨415,0xd64892c1f00da06002dc0b0057,58,0x20f0645047449ac665924f1b3e4a382e682e021764fb0b4a16a10b605050aee0d1e1dfa5e00bd217f81e185e2077d13e529e039f868b006a033e37280d48448150c60fcc1e8402307c6100c218b1a1e2860f077f019c22764b700b58e8d30ba59c874f80482dc46194c2f1856⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<98 then (if page<49 then (if page<24 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then 0x7c00f401e003b1a3600e801c8038006e00d801a8034006600c80188030005e00b8016802c005600a80148028004e00980128024004600880108020003e007800e801c0036006800c8018002e005800a8014002600480088010001e0038006800c001600280048008000e00180028004000600080008000 else (if page<2 then 0xfe01f803e807c00f601e803c807800ee01d803a807400e601c8038807000de01b8036806c00d613bc034806800ce0198032806400c60188030806000be017802e805c00b6016802c805800ae015802a805400a601480288050009e0138026804c009601280248047008c0114022004300840104020003f else 0x18002fc05f00bd017802ec05d00b9017002dc05b00b5016802cc05900b1016002bc05700ad015802ac05500a90150029c05300a50148028c05100a10140027c04f009d0138026c04d00990130025c04b00950128024c0490090011e0238046808c011602280448088010e02180428084010602080408080)) else (if page<4 then 0x204040007f80fe01fa03f007d80fa01f203e007b80f601ea03d007980f201e203c007780ee01da03b007580ea10a603a407400e701cc039407200e301c4037c06f00dd01b8036c06d00d901b0035c06b00d501a8034c06900d101a0033c06700cd0198032c06500c90190031c06300c50188030c06100c1 else (if page<5 then 0x28e05180a28144028605080a08140027e04f809e813c027604e809c8138026e04d809a8134026404c0097812e025a04b0095812a0250049c09301250248048c09101210240047c08f011b0234046408c0117022c045408a011302240444088010f021c0434086010b021404240840107020c04140820103 else 0x31606280c48188030e061809881850308060c0c10181030005fc0bf017c02f605e80bc817802ee05d80ba817402e605c80b8817002de05b80b6816c02d405a40b3816602ca05900b1816202c205800af815e02ba05700ad815a02b205600ab815602aa054c0a9015102a0053c0a7014d0298052c0a50149))) else (if page<9 then (if page<7 then 0x3a0073c0e701cd0398072c0e501c90390071c0e301c50388070c0e101c1038006fc0df01bd037806ec0dd01b9037006dc0da81b403660b340d901b1036006bc0d701ad035806ac0d501a8034e06980d281a3034406840d0019d033606680cc8198032e06580ca8194032606480c88190031e06380c6818c else (if page<8 then 0x41e0838106820c041608281048208040e0818102820404060808100820003fe07f80fe81fc03f607e80fc81f803ee07d80fa81f403e607c80f881f003de07b80f681ec03d607a80f481e803ce07980f281e40d70078c0f101e103c0077c0ef01dd03b8076c0ed01d903b0075c0eb01d503a8074c0e901d1 else 0x49e0938126824c049609281248248048e09181228244048609081208240047e08f411e023b047408e411c0237046c08d411a0233046408c4118022f045c08b4116022b045408a41140227044c08941120223188008881108220043e087810e821c0436086810c8218042e085810a8214042608481088210)) else (if page<10 then 0x51e0a38146828c05160a281448288050e0a18142828405060a08140828004fe09f813e827c04f609e813c827804ee09d813a827404e609c8138827004de09b8136826c04d609a8134826804ce0998132826404c60988130826004be097812e825c04b6096812c825804ae095812a825404a609481288250 else (if page<11 then 0x5a20b4016782ce05980b2c16502c8058e0b1816282c405860b0816082c0057e0af815e82bc05760ae815c82b8056e0ad815a82b405660ac815882b0055e0ab815682ac05560aa815482a8054e0a9815282a405460a8815082a0053e0a7814e829c05360a6814c8298052e0a5814a829405260a481488290 else 0x6240c44188030f061c0c34186030b06140c241840307060c0c14182030306040c0418002ff05fc0bf417e02fb05f40be417c02f705ec0bd417a02f305e40bc417802ef05dc2f7017582ea05d20ba017382e605ca0b9017182e205c20b8016f82de05ba0b7016d82da05b20b6016b82d605aa0b5016982d2)))) else (if page<18 then (if page<15 then (if page<13 then 0x6a40d441a8034f069c0d341a6034b06940d241a40347068c0d141a2034306840d041a0033f067c0cf419e033b06740ce419c0337066c0cd419a033306640cc4198032f065c0cb4196032b06540ca41940327064c0c94192032306440c84190031f063c0c7418e031b06340c6418c0317062c0c5418a0313 else (if page<14 then 0x7240e441c8038f071c0e341c6038b07140e241c40387070c0e141c2038307040e041c0037f06fc0df41be037b06f40de41bc037706ec0dd41ba037306e40dc41b8036f06dc0db41b6036b06d40da41b4036706cc0d941b2036306c40d841b0035f06bc0d741ae035b06b40d641ac035706ac0d541aa0353 else 0x7a20f401e783ce079a0f301e583ca07920f201e383c6078a0f101e183c207820f001df83be077a0ef01dd83ba07720ee01db83b6076a0ed01d983b207620ec01d783ae075a0eb01d583aa07520ea01d383a6074a0e9029603a307440e841d0039f073c0e741ce039b07340e641cc0397072c0e541ca0393)) else (if page<16 then 0x820103c207040d0818102c20504090810101c20304050808100c201040108000ff81fe83fc07f60fe81fc83f807ee0fd81fa83f407e60fc81f883f007de0fb81f683ec07d60fa81f483e807ce0f981f283e407c60f881f083e007be0f781ee83dc15ba0f6c1ed03d907b00f5c1eb06a807aa0f501e983d2 else (if page<17 then 0x89e1138226844c089611282248448088e11182228444088611082208440087e10f821e843c087610e821c8438086e10d821a8434086610c82188430085e10b8216842c08561bc021504290850109c21304250848108c21104210840107c20f041d0838106c20d04190830105c20b04150828104c2090411 else 0x91c1234246048b091412242440487090c1214242048309041204240047f08fc11f423e047b08f411e423c047708ec11d423a047308e411c4238046f30da11b8236846c08d611a8234846808ce1198232846408c61188230846008be117822e845c08b6116822c845808ae115822a845408a611482288450))) else (if page<21 then (if page<19 then 0x99a133026584ca0992132026384c6098a131026184c20982130025f84be097a12f025d84ba097212e025b84b6096a12d025980e0096412c425804af095c12b425604ab095412a425404a7094c129425204a309441284250049f093c127424e049b0934126424c0497092c125424a049309241244248048f else (if page<20 then 0xa1a1430285850a0a121420283850617ce141428205030a04140428004ff09fc13f427e04fb09f413e427c04f709ec13d427a04f309e413c427804ee09da13b027584ea09d213a027384e609ca139027184e209c2138026f84de09ba137026d84da09b2136026b84d609aa135026984d209a2134026784ce else 0xaa0153c2a7054d0a98152c2a505490a90151c2a305450a88150c2a105410a8014fc29f053d0a7814ec29d05390a7014dc29b05350a6814cc29905310a6014bc297052d0a5614a829485280a4e149829285240a46148829085200a3e147828e851b0a34146428b85160a2a145028985120a221440287850e)) else (if page<22 then 0xb2216402c7858e0b1a16302c5858a0b1216202c385860b0a16102c185820b0216002bf857e0af815ec2bd05790af015dc2bb05750ae815cc2b905710ae015bc2b7056d0ad815ac2b505690ad0159c2b305650ac8158c2b105610ac0157c2af055d0ab8156c2ad05590ab0155c2ab05550aa8154c2a90551 else (if page<23 then 0xba417442e805cf0b9c17302e585ca0b9217202e385c60b8a17102e185c20b8217002df85be0b7a16f02dd85ba0b7216e02db85b60b6a16d02d985b20b6216c02d785ae0b5a16b02d585aa0b5216a02d385a60b4a16902d185a20b4216802cf859e0b3a16702cd859a0b3216602cb85960b2a16502c98592 else 0xc28184c30906110c20183c307060d0c18182c30506090c10181c30306050c08180c30106010c0017fc2ff05fd0bf817ec2fd05f90bf017dc2fb05f50be817cc2f905f10be017bc2f705ed0bd817ac2f505e90bd0179c2f305e50bc8178c2f105e10bc0177c2ef05dd0bb8176c2ed05d90bb0175c2eb05d5))))) else (if page<36 then (if page<30 then (if page<27 then (if page<25 then 0xca8194c32906510ca0193c327064d0c98192c32506490c90191c32306450c88190c32106410c8018fc31f063d0c7818ec31d06390c7018dc31b06350c6818cc31906310c6018bc317062d0c5818ac31506290c50189c31306250c48188c31106210c40187c30f061d0c38186c30d06190c30185c30b0615 else (if page<26 then 0xd281a4c34906910d201a3c347068d0d181a2c34506890d101a1c34306850d081a0c34106810d0019fc33f067d0cf819ec33d06790cf019dc33b06750ce80ffc33906710ce019bc337066d0cd819ac33506690cd0199c33306650cc8198c33106610cc0197c32f065d0cb8196c32d06590cb0195c32b0655 else 0xdb41b6436c06d70dac1b5436a06d30da41b4436806cf0d9c1b3436606cb0d941b2436406c70d8c1b1436206c30d841afc6110f9b147a30b468286b70d6c1ad435a06b30d641ac435806af0d5c1ab435606a70d4c342035285180d481a8c35106a10d401a7c34f069d0d381a6c34d06990d301a5c34b0695)) else (if page<28 then 0xe361c6838c87180e2e1ae868e07160e2a1b7038a07130e241c44388070f0e1c1c34386070b0e141c2438407070e0c1c1438207030e041c0438006ff0dfc1bf437e06fb0df41be437c06f70dec1bd437a06f30de41bc437786ee0dda1bb037586ea0dd21ba037386e50dc41b8437006df0dbc1b7437306db else (if page<29 then 0xeb81d6c3ad07590eb01d5c3ab07550ea81d4c3a907510ea01d3c3a7074d0e981d2c3a507490e901d1c3a307450e881d0c3a107410e801cfc39f073d0e781cec39d07390e701cdc39b07350e681ccc39907310e601cbc397072d0e581cac39507290e501c9c39307250e481c8c39107210e401c7c38e871c else 0xf381e6c3cd07990f301e5c3cb07950f281e4c3c907910f201e3c3c7078d0f181e2c3c507890f101e1c3c307850f081e0c3c107810f001dfc3bf077d0ef81dec3bd07790ef01ddc3bb07750ee81dcc3b907710ee01dbc3b7076d0ed81dac3b507690ed01d9c3b307650ec81d8c3b107610ec01d7c3af075d))) else (if page<33 then (if page<31 then 0xfb81f6c3ed07d90fb01f5c3eb07d50fa81f4c3e907d10fa01f3c3e707cd0f981f2c3e507c90f901f1c3e307c50f881f0c3e107c10f801efc3df07bd0f781eec3dd07b90f701edc3db07b50f681ecc3d907b10f601ebc3d707ad0f581eac3d507a90f501e9c3d307a50f481e8c3d107a10f401e7c3cf079d else (if page<32 then 0x1036206840c8818102e205840a8814102620484088810101e203840681541018202c40508091010201c40308051008200c40108010ffe1ff83fe87fc02021fec3fd07f90ff01fdc3fb07f50fe81fcc3f907f10fe01fbc3f707ed0fd81fac3f507e90fd01f9c3f307e50fc81f8c3f107e10fc01f7c3ef07dd else 0x10b6216842c885810ae215842a885410a42144428084f109c2134426084b109421244240847108c2114422084310842104420083f107c20f441e083b107420e441c0837106c20d441a0833106420c4418082f105c20b4416082b105420a44140827104c20944120ad2104620884108820103e207840e881c)) else (if page<34 then 0x1136226844c8898112e225844a8894112622484488890111e2238446888c111622284448888110e2218442888411062208440888010fe21f843e887c10f621e843c887810ee21d843a887410e621c8438887010de21b8436886c10d621a8434886810ce2198432886410c62188430886010be217842e885c else (if page<35 then 0x11b6236846c88d811ae235846a88d411a6234846888d0119e233846688cc1196232846488c8118e231846288c41186230846088c0117e22f845e88bc117622e845c88b8116e22d845a88b4116622c845888b0115e06a445708ad115822ac45508a91150229c45288a41146228845088a0113e227844e889c else 0x1236246848c8918122e245848a8914122624484888910121e2438486890c121624284848908120e2418482890412062408480890011fe23f847e88fc11f623e847c88f811ee23d847a88f411e623c847888f011de23b847688ec11d623a847488e811ce239847288e411c6238847088e011be237846e88dc)))) else (if page<42 then (if page<39 then (if page<37 then 0x12b625684ac895812ae25584aa895412a625484a88950129e25384a6894c129625284a48948128e25184a28944128625084a08940127e24f849e893c127624e849c8938126e24d849a8934126624c84988930125e24b8496892c125624a84948928124e24984928924124624884908920123e247848e891c else (if page<38 then 0x133626684cc8998132e26584ca8994132626484c88990131e26384c6898c131626284c48988130e26184c28984130626084c0898012fe25f84be897c12f625e84bc897812ee25d84ba897412e625c84b8897012de25b84b6896c12d625a84b4896812ce25984b2896412c625884b0896012be25784ae895c else 0x13b8276c4ed09d913b0275c4eb09d513a8274c4e909d113a0273c4e709cd1398272c4e509c91390271c4e309c51388270c4e109c1138026fc4df09bd137826ec4dd09b8136e26d84da89b4136626c84d889b0135e26b84d689ac135626a84d489a8134e26984d289a4134626884d089a0133e26784ce899c)) else (if page<40 then 0x1438286c50d0a191430285c50b0a151428284c5090a1101c228405078a0e141a28305058a0a141228205038a06140a28105018a02140228004ff89fe13fa27f04fd89fa13f227e04fb89f613ea27d04f989f213e227c04f789ee13da27b04f589ea13d227a04f389e613ca278c4f109e113c0277c4ef09dd else (if page<41 then 0x14b4296452c0a5714ac295452a0a5314a429445280a4f149c29345260a4b149429245240a47148c29145220a4315b829085208a40147e28f851e0a3b147428e451c0a37146c28d451a0a33146428c45180a2f145c28b45160a2b145428a45140a27144c28945120a23100028885108af81440287c50f0a1d else 0x15342a6454c0a97152c2a5454a0a9315242a445480a8f151c2a345460a8b15142a245440a87150c2a145420a8315042a045400a7f14fc29f453e0a7b14f429e453c0a7714ec29d453a0a7314e429c45380a6f14dc29b45360a6b14d429a45340a6714cc29945320a6314c429845300a5f14bc297452e0a5b))) else (if page<45 then (if page<43 then 0x15b0174c56b8ad615aa2b5056982ed15a214705680acf159c2b345660acb15942b245640ac7158c2b145620ac315842b045600abf157c2af455e0abb15742ae455c0ab7156c2ad455a0ab315642ac45580aaf155c2ab45560aab15542aa45540aa7154c2a945520aa315442a845500a9f153c2a7454e0a9b else (if page<44 then 0x16322c603720b17162c2c5458a0b1316242c445880b0f161c2c345860b0b16142c245840b07160c2c145820b0316042c045800aff15fc2bf457e0afb15f41af857c8af615ea2bd05798af215e22bc05778aee15da2bb05758aea15d22ba05738ae615ca2b905718ae215c22b8056f8ade02d02b6c56d0ad9 else 0x16a62d480d201480d802d445a80b4f169c2d345a60b4b16942d245a40b47168c2d145a20b4316842d045a00b3f167c2bdc59e8b3c16762ce859c8b38166e2cd859a8b3416662cc859886bd0d762cc05978b2e165a2cb05958b2a16522ca05938b26164a2c905918b2216422c8058f8b1e163a2c7058d8b1a)) else (if page<47 then (if page<46 then 0x17282e4c5c90b9117202e3c5c70b8d17182e2c5c50b8917102e185c28b8417062e085c08b8016fe2df85be8b7c16f62de85bc8b7816ee2dd85ba8b7416e62dc85b88b7016de2db85b68b6c16d62da85b48b6816ce2d985b28b6416c62d885b08b6016be2d785ae8b5c16b62d685ac8b5816ae2d585aa8b54 else 0x17a82f4c5e90bd117a02f3c5e70bcd17982f2c5e50bc917902f1c5e30bc517882f0c5e10bc117802efc5df0bbd17782eec5dd0bb917702edc5db0bb517682ecc5d90bb117602ebc5d70bad17582eac5d50ba917502e9c5d30ba517482e8c5d10ba117402e7c5cf0b9d17382e6c5cd0b9917302e5c5cb0b95) else (if page<48 then 0x182e305860a8c14182630486088c10181e30386068c0c181630286048c08180e30186028c04180630086008c0017fe2ff85fe8bfc17f62fe85fc8bf817ee2fd85fa8bf417e62fc85f88bf017de2fb85f68bec17d62fa85f48be817cc2f945f20be317c42f845f00bdf17bc2f745ed8bda17b22f605eb0bd5 else 0x18b4316462c0c5718ac315462a0c5318a431446280c4f189c31346260c4b189431246240c47188c31146220c431884310461f8c3e187a30f061d8c3a187230e061b8c36186a30d06198c32186230c06178c2e185830ac6150c291850309c6130c251848308c6108c20183e307860e8c1c1836306860c8c18)))))) else (if page<73 then (if page<61 then (if page<55 then (if page<52 then (if page<50 then 0x1934326464c0c97192c325464a0c93192432446480c8f191c32346460c8b191432246440c87190c32146420c83190432046400c7f18fc31f463e0c7b18f431e463c0c7718ec31d463a0c7318e431c46380c6f18dc31b46360c6b18d431a46340c6718cc31946320c6318c431846300c5f18bc317462e0c5b else (if page<51 then 0x19b6336866c8cd819ae335866a8cd419a633486688cd0199e33386668ccc199633286648cc8198e33186628cc4198633046600cbf197c32f465e0cbb197432e465c0cb7196c32d465a0cb3196432c46580caf195c32b46560cab195432a46540ca7194c32946520ca3194432846500c9f193c327464e0c9b else 0x1a2e345868a8d141a2634486888d0f1a1c34346860d0b1a1434240cf806a02d606706838d060afa330868d0d041a0634086808d0019fe33f867e8cfc19f633e867c8cf819ee33d867a8cf419e633c86788cf019de33b86768cec19d633a86748ce819ce33986728ce419c633886708ce019be337866e8cdc)) else (if page<53 then 0x1ab635686ac8d581aae35586aa8d541aa635486a88d501a9e35386a68d4c1a9635286a48d481a8e35186a20d431a8435046a00d3f1a7c34f469e0d3b1a7434e469c0d371a6c34d469a0d331a6434c46980d2f1a5c34b46960d2a1a5234a06938d261a48348c6910d201a3e1aa80240d1e025226e468c8d18 else (if page<54 then 0x1b3636686cc8d981b2e36586ca8d941b2636486c88d901b1e36346c60d8b1b1236206c382ec13c808f86c30d851b08360c6c10d811b0035fc6bf0d7d1af835ec6bd0d791af035dc6bb0d751ae835cc6b90d711ae035bc6b70d6d1ad835ac6b50d691ad0359c6b30d651ac8358c6b10d601abe35786ae8d5c else 0x1bb637686ec8dd81bae37586ea8dd41ba637486e88dd01b9e37386e68dcc1b9637286e48dc81b8e37186e28dc41b8637086e08dc01b7e36f86de8dbc1b7636e86dc8db81b6e36d86da8db41b6636c86d88db01b5e36b86d68dac1b5636a86d48da81b4e36986d28da41b4636886d08da01b3e36786ce8d9c))) else (if page<58 then (if page<56 then 0x1c36386870c8e181c2e385870a8e141c2638487088e101c1e38387068e0c1c1638287048e081c0e38187028e041c0638087008e001bfe37f86fe8dfc1bf637e86fc8df81bee37d86fa8df41be637c86f88df01bde37b86f68dec1bd637a86f48de81bce37986f28de41bc637886f08de01bbe37786ee8ddc else (if page<57 then 0x1cb4396472c0e571cac395472a0e531ca439447280e4f1c9c39347260e4b1c9439247240e471c8c39147220e431c8439047200e3f1c7c05f471e8e3c1c7638e871c8e381c6e38d871a8e341c6638c87188e301c5e38b87168e2c1c5638a87148e281c4e38987128e241c4638887108e201c3e387870e8e1c else 0x1d323a6074b8e961d2a3a507498e921d223a407478e8e1d1a3a307458e8a1d123a207438e861d0a3a107418e821d023a0073f8e7e1cfa39f073d8e7a1cf239e073b8e761cea39d07398e721ce239c07378e6e1cda39b07358e6a1cd239a07338e661cca39903608e631cc439847300e5f1cbc397472e0e5b)) else (if page<59 then 0x1db23b6076b8ed61daa3b507698ed21da23b407678ece1d9a3b307658eca1d923b207638ec61d8a3b107618ec21d823b0075f8ebe1d7a3af075d8eba1d723ae075b8eb61d6a3ad07598eb21d623ac07578eae1d5a3ab07558eaa1d523aa07538ea61d4a3a907518ea21d423a8074f8e9e1d3a3a7074d8e9a else (if page<60 then 0xd523c582ea0f151e283c4c7890f111e203c3cc3586b91e1c3c347860f0b1e143c247840f071e0c3c147820f031e043c047800eff1dfc3bf477e0efb1df43be477c0ef71dec3bd477a0ef21de23bc07778eee1dda3bb07758eea1dd23ba07738ee61dca3b907718ee21dc23b8076f8ede1dba3b7076d8eda else 0x1eaa3d507a98f521ea23d407a78f4e1e9a3d307a58f4a1e923d207a38f461e8a3d107a18f421e823d0079f8f3e1e7a3cf079d8f3a1e723ce079b8f361e6a3cd07998f321e623cc07978f2e1e5a3cb07958f2a1e523ca07938f261e4a3c907918f221e423c8078f8f1e1e3a3c709c78f1b1e343c6478c0f17)))) else (if page<67 then (if page<64 then (if page<62 then 0x1f303e5c7cb0f951f283e4c7c90f911f203e3c7c70f8d1f183e2c7c50f891f103e1c7c30f851f083e0c7c08f801efe34407be8f7c1ef406d87bc8f781eee3dd87b98f721ee23dc07b78f6e1eda3db07b58f6a1ed23da07b38f661eca3d907b18f621ec23d807af8f5e1eba3d707ad8f5a1eb23d607ab8f56 else (if page<63 then 0x1fb23f607eb8fd61faa3f507e98fd21fa23f407e78fce1f9a3f307e58fca1f923f203718fc71f8c3f147e20fc31f843f047e00fbf1f7c3ef47de0fbb1f743ee47dc0fb71f6c3ed47da0fb31f643ec47d80faf1f5c3eb47d60fab1f543ea47d40fa71f4a3e907d18fa21f423e807cf8f9e1f3a3e707cd0f99 else 0x2032406080b9016202a4050809901220224040807900e201a4030805900a201240208039006200a40108019002200240007ff8ffe1ffa3ff07fd8ffa1ff23fe07fb8ff61fea3fd07f98ff21fe23fc07f78fee1fda3fb07f58fea1fd23fa07f38fe61fca3f907f18fe21fc23f807ef8fde1fba3f707ed8fda)) else (if page<65 then 0x20b2416082b905620aa41500cf011c20a44144828104f209c4134826104b209441248241047208c4114822104320844104820103f207c047481e903c207640e881c9038206e40d881a9034206640c88189030205e40b8815902a205240a08139026204a409081190222042408080f901e203a407080d901a else (if page<66 then 0x2132426084b9096212a4250849909221224240847908e211a4230845908a211242208439086210a421084190822102420083f907e20fa41f083d907a20f241e083b907620ea41d0839907220e241c0837906e20da41b0835906a20d241a0833906620ca4190831906220c2418082f905e20ba417082d905a else 0x21b0435c86b10d521a8434c86910d121a0433c86710cd2198432c86510c92190431c86310c52188430c86110c1218042fc85f10bd217842ec85d10b9217042dc85b10b5216842cc85910b1216042bc85710ad215842ac85510a92150429c85310a52148428c85110a12140427c84f0d25213a427084d909a))) else (if page<70 then (if page<68 then 0x2232446088b9116222a445088991112220443c887110d2218442c88511092210441c88311052208440c8811101220043fc87f10fd21f843ec87d10f921f043dc87b10f521e843cc87910f121e043bc87710ed21d843ac87510e921d0439c87310e521c8438c87110e121c0437c86f10dd21b8436c86d10d9 else (if page<69 then 0x22b0455c8ab115522a8454c8a9115122a0453c8a7114d2298452c8a511492290451c8a311452288450c8a11141228044fc89f113d227844ec89d1139227044dc89b1135226844cc8991131226044bc897112d225844ac89511292250449c16491260d78449489211232242448088f911e223a447088d911a else 0x2330465c8cb11952328464c8c911912320463c8c7118d2318462c8c511892310461c8c311852308460c8c11181230045fc8bf117d22f845ec8bd117922f045dc8bb117522e845cc8b9117122e045bc8b7116d22d845ac8b5116922d0459c8b3116522c8458c8b1116122c0457c8af115d22b8456c8ad1159)) else (if page<71 then 0x23b0475c8eb11d523a8474c8e911d123a0473c8e711cd2398472c8e511c92390471c8e311c52388470c8e111c1238046fc8df11bd237846ec8dd11b9237046dc8db11b5236846cc8d911b1236046bc8d711ad235846ac8d511a92350469c8d311a52348468c8d111a12340467c8cf119d2338466c8cd1199 else (if page<72 then 0x2430485c90b12152428484c90912112420483c907120d2418482c90512092410481c90312052408480c9011201240047fc8ff11fd23f847ec8fd11f923f047dc8fb11f523e847cc8f911f123e047bc8f711ed23d847ac8f511e923d0479c8f311e523c8478c8f111e123c0477c8ef11dd23b8476c8ed11d9 else 0x24b0495c92b125524a8494c929125124a0493c927124d2498492c92512492490491c92312452488490c9211241248048fc91f123d247848ec91d1239247048dc91b1235246848cc9191231246048bc917122d245848ac91512292450489c91312252448488c91112212440487c90f121d2438486c90d1219))))) else (if page<85 then (if page<79 then (if page<76 then (if page<74 then 0x25304a5c94b129525284a4c949129125204a3c947128d25184a2c945128925104a1c943128525084a0c9411281250049fc93f127d24f849ec93d127924f049dc93b127524e849cc939127124e049bc937126d24d849ac935126924d0499c933126524c8498c931126124c0497c92f125d24b8496c92d1259 else (if page<75 then 0x25b04b5c96b12d525a84b4c96912d125a04b3c96712cd25984b2c96512c925904b1c96312c525884b0c96112c125804afc95f12bd25784aec95d12b925704adc95b12b525684acc95912b125604abc95712ad25584aac95512a925504a9c95312a525484a8c95112a125404a7c94f129d25384a6c94d1299 else 0x26304c5c98b131526284c4c989131126204c3c987130d26184c2c985130926104c1c983130526084c0c981130126004bfc97f12fd25f84bec97d12f925f04bdc97b12f525e84bcc35592f225e24bbc97712ed25d84bac97512e925d04b9c97312e525c84b8c97112e125c04b7c96f12dd25b84b6c96d12d9)) else (if page<77 then 0x26b04d5c9ab135526a84d4c9a9135126a04d3c9a7134d26984d2c9a5134926904d1c9a3134526884d0c9a1134126804cfc99f133d26784cec99d133926704cdc99b133526684ccc999133126604cbc997132d26584cac995132926504c9c993132526484c8c991132126404c7c98f131d26384c6c98d1319 else (if page<78 then 0x27324e609cb9396272a4e509c9939227224e409c7138d27184e2c9c5138927104e1c9c3138527084e0c9c1138127004dfc9bf137d26f84dec9bd137926f04ddc9bb137526e84dcc9b9137126e04dbc9b7136d26d84dac9b5136926d04d9c9b3136526c84d8c9b1136126c04d7c9af135d26b84d6c9ad1359 else 0x27b64f689ec93d827ae4f589ea93d427a64f489e893d0279e4f389e693cc27964f289e493c8278e4f189e293c427864f089e093c0277e4ef89de93bc27764ee89dc93b8276e4ed89da93b427664ec89d893b0275e4eb89d693ac27564ea89d493a8274e4e989d293a427464e889d093a0273e4e709cd939a))) else (if page<82 then (if page<80 then 0x28325060a0b9416282a5050a09941228225040a07940e281a5030a05940a28125020a039406280a5010a019402280250009ff93fe27fa4ff0048813327f64fe89fc93f827ee4fd89fa93f427e64fc89f893f027de4fb89f693ec27d64fa89f493e827ce4f989f293e427c64f889f093e027be4f789ee93dc else (if page<81 then 0x28b0515ca2b145528a8514ca29145128a0513ca27144d2898512ca2514492890511ca2314452888510ca211441288050fca1f143d287850eca1d1439287050dca1b1435286850cca191431286050bca17142d285850aca1514292850509ca1314252848508ca11142128401c78a0f941e283a5070a0d941a else 0x2930525ca4b14952928524ca4914912920523ca47148d2918522ca4514892910521ca4314852908520ca411481290051fca3f147d28f851eca3d147928f051dca3b147528e851cca39147128e051bca37146d28d851aca35146928d0519ca33146528c8518ca31146128c0517ca2f145d28b8516ca2d1459)) else (if page<83 then 0x29b0535ca6b14d529a8534ca6914d129a0533ca6714cd2998532ca6514c92990531ca6314c52988530ca6114c1298052fca5f14bd297852eca5d14b9297052dca5b14b5296852cca5914b1296052bca5714ad295852aca5514a92950529ca5314a52948528ca5114a12940527ca4f149d2938526ca4d1499 else (if page<84 then 0x2a30545ca8b15152a28544ca8915112a20543ca87150d2a18542ca8515092a10541ca8315052a08540ca8115012a0053fca7f14fd29f853eca7d14f929f053dca7b14f529e853cca7914f129e053bca7714ed29d853aca7514e929d0539ca7314e529c8538ca7114e129c0537ca6f14dd29b8536ca6d14d9 else 0x2ab0555caab15552aa8554caa915512aa0553caa7154d2a98552caa515492a90551caa315452a88550caa115412a8054fca9f153d2a7854eca9d15392a7054dca9b15352a6854cca9915312a6054bca97152d2a5854aca9515292a50549ca9315252a48548ca9115212a40547ca8f151d2a38546ca8d1519)))) else (if page<91 then (if page<88 then (if page<86 then 0x2b325660acb95962b2a5650ac995922b225640ac7958d2b18562cac515892b10561cac315852b08560cac115812b0055fcabf157d2af855ecabd15792af055dcabb15752ae855ccab915712ae055bcab7156d2ad855acab515692ad0559cab315652ac8558cab115612ac0557caaf155d2ab8556caad1559 else (if page<87 then 0x2bb25760aeb95d62baa5750ae995d22ba25740ae795ce2b9a5730ae595ca2b925720ae395c62b8a5710ae195c22b825700adf95be2b7a56f0add95ba2b7256e0adb95b62b6a56d0ad995b22b6256c0ad795ae2b5a56b0ad595aa2b5256a0ad395a62b4a5690ad195a22b425680acf959e2b3a5670acd959a else 0x2c325860b0b96162c2a5850b0996122c225840b07960e2c1a5830b05960a2c125820b0396062c0a5810b0196022c025800aff95fe2bfa57f0afd95fa2bf257e0afb95f62bea57d0af995f22be257c0af795ee2bda57b0af595ea2bd257a0af395e62bca5790af195e22bc25780aef95de2bba5770aed95da)) else (if page<89 then 0x2cb25960b2b96562caa5950b2996522ca25940b27964e2c9a5930b25964a2c925920b2396462c8a5910b2196422c825900b1f963e2c7a58f0b1d963a2c7258e0b1b96362c6a58d0b1996322c6258c0b17962e2c5a58b0b15962a2c5258a0b1396262c4a5890b1196222c425880b0f961e2c3a5870b0d961a else (if page<90 then 0x2d325a60b4b96962d2a5a50b4996922d225a40b47968e2d1a5a30b45968a2d125a20b4396862d0a5a10b4196822d025a00b3f967e2cfa59f0b3d967a2cf259e0b3b96762cea59d0b3996722ce259c0b37966e2cda59b0b35966a2cd259a0b3396662cca5990b3196622cc25980b2f965e2cba5970b2d965a else 0x2db25b60b6b96d62daa5b50b6996d22da25b40b6796ce2d9a5b30b6596ca2d925b20b6396c62d8a5b10b6196c22d825b00b5f96be2d7a5af0b5d96ba2d725ae0b5b96b62d6a5ad0b5996b22d625ac0b5796ae2d5a5ab0b5596aa2d525aa0b5396a62d4a5a90b5196a22d425a80b4f969e2d3a5a70b4d969a))) else (if page<94 then (if page<92 then 0x2e325c60b8b97162e2a5c50b8997122e225c40b87970e2e1a5c30b85970a2e125c20b8397062e0a5c10b8197022e025c00b7f96fe2dfa5bf0b7d96fa2df25be0b7b96f62dea5bd0b7996f22de25bc0b7796ee2dda5bb0b7596ea2dd25ba0b7396e62dca5b90b7196e22dc25b80b6f96de2dba5b70b6d96da else (if page<93 then 0x2eb25d60bab97562eaa5d50ba997522ea25d40ba7974e2e9a5d30ba5974a2e925d20ba397462e8a5d10ba197422e825d00b9f973e2e7a5cf0b9d973a2e725ce0b9b97362e6a5cd0b9997322e625cc0b97972e2e5a5cb0b95972a2e525ca0b9397262e4a5c90b9197222e425c80b8f971e2e3a5c70b8d971a else 0x2f325e60bcb97962f2a5e50bc997922f225e40bc7978e2f1a5e30bc5978a2f125e20bc397862f0a5e10bc197822f025e00bbf977e2efa5df0bbd977a2ef25de0bbb97762eea5dd0bb997722ee25dc0bb7976e2eda5db0bb5976a2ed25da0bb397662eca5d90bb197622ec25d80baf975e2eba5d70bad975a)) else (if page<96 then (if page<95 then 0x2fb25f60beb97d62faa5f50be997d22fa25f40be797ce2f9a5f30be597ca2f925f20be397c62f8a5f10be197c22f825f00bdf97be2f7a5ef0bdd97ba2f725ee0bdb97b62f6a5ed0bd997b22f625ec0bd797ae2f5a5eb0bd597aa2f525ea0bd397a62f4a5e90bd197a22f425e80bcf979e2f3a5e70bcd979a else 0x30326060c0b9816302a6050c09981230226040c07980e301a6030c05980a30126020c039806300a6010c01980230026000bff97fe2ffa5ff0bfd97fa2ff25fe0bfb97f62fea5fd0bf997f22fe25fc0bf797ee2fda5fb0bf597ea2fd25fa0bf397e62fca5f90bf197e22fc25f80bef97de2fba5f70bed97da) else (if page<97 then 0x30b26160c2b985630aa6150c29985230a26140c27984e309a6130c25984a30926120c239846308a6110c21984230826100c1f983e307a60f0c1d983a307260e0c1b9836306a60d0c199832306260c0c17982e305a60b0c15982a305260a0c139826304a6090c11982230426080c0f981e303a6070c0d981a else 0x30ca6190c31986230c26180c2f985e30ba6170c2d985a))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5696 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5760 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5824 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5888 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5952 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6016 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6080 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6144 : ∀ i : Fin 64, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6208 : ∀ i : Fin 12, wantedMask (6208+i.val)=outRhs (6208+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank40033]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<6220) : wantedMask i=outRhs i := by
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
theorem exactCore (f : Nat → Bool) (h : ∀ j<6246, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank39460) j)) : ∀ i<6220, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  exact U25CarryPilot.exactCore
