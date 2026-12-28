import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
    let pair : Nat × Nat := if page<100 then (if page<50 then (if page<25 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then (0x2f8502bb01c10619050532dc0201cd0205030710080402e933b40c022c300f0a07020e0b041c0f11030d0f060332dc01c0160a10010e070303c520020518031d0704042a030612040602eb3487290c1001020c08031b02a201d920010f040b080332dc01cf0220040a0603378a010703bc042510030906025b33a10401a4040c030306090236ee04350321050336f22d0803041d06030403211403091807032f8d02b449082f29081014090330f948496f090102110803110e050c140b0d070302bd33d2205b39050403b1010803ad04031130050407140d0f1124060401af260a0c1a05042d33cf01800e140d2507053793010603d5010603d1010603cd010603c9010603c5010603c020020501d70821120e0510070401b55b34ed1111011307060802100f050c010e050b050804030e010205020034e801012eef02cb261909081f018d080131be018602010183010101e0100807040201f008040341050131ba1f200908703c070104b43284380c022806016e0c020424050103ad010503a938040321050130a303b357201d050133d001801a030102e9019e2e31e1180809372024190b010c0401d70a07070c041509012eef02ea40019104022eef03aa080f7a05021001d10f0c010209040c090101c020100f040201c0201c030905011001d70a0e10080706080101c02010080705060137a4010232c20102018501025b200183051305020402040300,525) else (if page<2 then (0x5b019d329b7c11180603019f2138030501c0201807080705070133c618474004023c0102039d300c03240502328c08670303202002021c0102300103101002020c010233d42001970303380103180103080802020404020132a77c0460070950070232d357204039050532d3774029040601bd01cf020d0210010e080301872f34bb0264071110080501cf140d0305018732ff01e0030732a701de020801a708020e020806042d33d901e003071b028301ce12040735b90210010707060301e007090b040401bd01d70713040501d709110a0441060201d7190b04033e060203d92fcc018d305001840c1108052d329c018d3001cf050a12010e11300c0236d7032404282506023484671040392f060301c11e11010e050304872f8603b240280504049d2ebc03ee100f071a0719090433df01f808110721060201c030020501af30110f031e060230a102bb01801f10410603318a018040200404318a0180411f180503019c2f8502bb018004062eea1b02bb166a40201018090201a50a2608020208070c0903070802022a0a0903090903378a04250704032eab028b30027e4f0908100904019d0c40030d03150702019f182028040301c0201807040302b3019f2139040402b301c0201906050336e31c03112702021108022f32ff55018b100807320f090204872f8503b3231d1430070303c4041c190c050230e002cb20510f07290703018732ff38019f09110e082109042f8501eb04400c307f0901030420100f0903051100,553) else (0x33af01fc0d375b200604019f300c24040337241b0a0e0c0603019f1c41030401c01b21030401c0201c03040301e11c020432d001db101204041c0e1b010205033a03d61a02010c060204b52ebc1c03a90188050302eb308503bf6728050332c202e901bd022605032eef02b33d0183201f0603028f2d33c60c0401a10604378a09200304180d04081d0b060301c11621030401c11f1807040301e118060303338d03d8380319010408080231881f1c0445572907080201872d02a52d32a8045c35080303c0042510040331863b040801991c0c070301c01b210309030c070101c020100304019f2127090f0503080425110709030c03090a0101e02f32a5570801910843080201e01008073c0502380102202002021801023001031010020208010233e5091728030185060331c604170918070f79080333e50642030e7706033c01031c01030c01032f8502b301e11e080408070103db2fb103a310542018070236eb3c031011050230a403e121120e150807021b02bb1601b119100f070330fa01b608043607090106080a03260a09080405039b08320807150305070901060101318a018008391f1816070202a101a916320107100313090201b7180828040332c4018040270721060333fb42025a19050633f9300186013018060410570a4f270a0e070433fb01b601073a050501c03807030401c0390610040301c12e09070f050201c0200f10030c05050800,527))) else (if page<4 then (0x3001022f85028b01ff090107100b08020801020410020133cd0411076e08100202420a0201b434bd0265020c35010301230b0236da0107038c182904061e0602019c0b08042a05075b33ae1b027c0f10230204010902180e020f0385070f121c050509150a026237070708121a02040121020f0d010201f72f8502b3206001870702019e32c51a1050050230871b028301804e12100146090233fe07020e040501a708020707020f070334b30186020635b20712010e050301e0100b0404032d32cf018060220138070201d709100f0533060231863b0410018c050301a00f0918040433ef0f07120f083007025b01f72f8502b301801f192808032f8502b301804020050332b102b121780e0802100f11270b0232ac245b2008193f0a080331b837202069012607023192743b18040432c51b03cd0214100807191f0a0236da0c35030436e605300f1c050233fb300801c7040301af08093f040301e333c620205009112e080301cf210b042005032d33f901b73018050303a201300a0e050332c701af0f030534ab0186020635aa07083a040401af1138030402a301af1237040401c02711030401c03008030401c1300707040336f22d08030418060236ff010806190504019d5b30e672020c2f180f0a100b0333b62f091728034620080502bb01af14030602bb01c0031d040502e933b40c022c161a0f070a0a054601dd1801a61a16020807090f0b02318a0180610304318a7b085e18050320401f09080f11070432dc01af180f0a11060301af11200110050301c1061910010e060232d05c643e0d0502019f1c440c0c050600,592) else (if page<5 then (0x5c02fd31d9780f0910170a0707091b0d01318a01801f220404318a0180370a16221a070136de1809030c2c060201bb140c240402038c0441060e07060236da250335040336e3130903140504601f03060b0c2103180901039538040612030315080104872eea1c03a90188050231b8019f181804030189018734c8020606171108033001cf12120c30060201e0130c032d05022008781f2805022e2d33af01803e061427080201f92f8503ea0921050301c10e12030333c6112f0a0707031e08100609081b0204011e120236d7071110012e06032d33fb01b73018050301c0011f010e05032d35ae45030436a05f210707050332c401e70a08040401f1070106040301b22317030401c12614041005022d5a33d118630b0809073a0a0336ef1001070729060301b501cb318a3e126e1921080301b55b01f72f8502eb0188210704019f22020501b70a200304018e1130030533b1018e30110405018e320f1217050336de24190a12050302ff30f9310197380504018e322f030432f003f63018040432f004b7020504a80f070304020f010609050301e32d01f72f850494120507080201c00116220403019901020b370418070301c0011f18040436e3380505120106070204872f8503ea0c38050336f60c142404032d3488713e2e020a070c040a0237820c2c0202050236ff20180303011407012f9002f8041f14240f1a13090101b55b01f72f8502eb018146021209012eef02b35d234f08092208020601900a060107010612210a02328a5d030117010207080201db100e01020304070201c00f111f03110601328804018303024010050300,597) else (0x2d33a4028408384f010207180a04030c0903150706032d33b12801c80f09100b04190a02319360206711050231f32070082b050101805b150c030917070236da301d0328050103ad30ce3017100801a0070230a502f16011013e060232f003e707181805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09030714040b0d05032f8502a20191430c2006021f01402830050332f003a64107142406032f8502b30180030531b87a064017050301b72808180402348512080711050331b80180400116090f07022e33e77606041706042d33f901af05080410010e090401ef010801bd2001b608120807120e090230a402f1017930050302a301af30030401da071f030403050202021b060401d603050210080719080332c7605e29040432fd28580827050401c01f0811040302850804032d050403860d0102071206071108070b0231a93001873a0701062408012d33f901df120e050301c01f19030430fc0190085808070321080101b11ab6020201b31ab502024001022d33a901f807213306022d33d901f0080724060220010232a96e0c0904020801020420020136e303090318290602038c0c09030536da1104031c2506020c038408020b02151e13090236da28020636fa081904060e060230e0038c01020c091b130a0c1f0b012d01f931866f1c042c251c090230c0743b141d071809014c1b0b024330df7a064021060331850185241802021c0401170a0230a102bb01802f181906034331d9021c1f061a0a07100a02318a0180402004042f9502f520180a020c100f0903328a0e1808060c171107091b050c00,592)))) else (if page<9 then (if page<7 then (0x708030603150307025b2d34a30185080220024809012d2d2e2d3284141101f807031e17780d022d34aa04018301072107022d34b2042054111f070235a60b010705050336da0c09031c050235a9083860040331924f10150338060333a34c030c10180602028e33d1019c0211050201b52d33d004019405042d31d101f807113057070401e12d33f25a1c09060333d1220278040f060236de010603941d020536e31804030c050201d70910010806060201b55b33e7600102250b04440a0101e0100807040301d709100b040341070101e1338440432105021010020218010308040c04090503080802021c01030c01030404020234851011020240060136e3080403040333d9770d02040121070203a418040311050233af01fc0c181b4d0c0318093f0b012ebb02a7287c0408100f30090231865b20083d1b060231865b200838061a0702318a0180083817050232b20608380801020c080201f92f8502b301804f050331bc02ec20204901072108032f8502b30180400f083c0701432d32900a1e37213b08012ebb02a728018008100f3005370a0131ef40412536050104872f8602e9404128060232a4200180410f0f050c08022fac6401a8183f18110e321808330c0131b87a060859050201f92f8503b3372a050201b43293441b1205022f33e21a10191106025a3195202009180f30080331b87a0640040431b8220e270307050207222f170a0d0204872f8602e9406901320701038c0c090329050436f210020510038c1c09031904062d090101f730cf018010313706023192740c2f04042f853f02fc26090504030c09030418192b050900,599) else (if page<8 then (0x2eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f0080601410501060c040c020a03040506071110050306013b1630140101b7390203082058680808060107120f0b0201c0300807040230030606040201c0300e030301c038020401f0080601210501038f040c0c06160601050406090c0201c02502180819060101c0201807040201b7291b04040201c020020401cf111e030301c038020401e018060111050102d75028060105040612100a01338c048a020f07050407050e0a011001d0100e010504060a090101bd4101180402019d020849040301c020100f0402019f213e030301c0201e030301c030020401e0100e01090501042c040802051d04080101c02010080703060101b1020e020d053c07020291022e020805051c080230b630024e304f0504081002120c030201de020e020d0504080210260201c60109060802010d0f0b1024020206120004872eea1c03a9019c05012d30fc02b3423e0193060133d903284c0d02650701018701e132f6106c0c0b610801048931e1042d0403048931a6600c2f0502318601800c1304032ef1029544201807030c0d1c0a0235a90838510f5c060102b343020402db1b3d41040232df02db1642260219070201b632fc2040180f13070202f63d380952050101b42d5a2f338c08403d06510a0102ba33bd1453245006012e2d30fc03b33806064f080133a31812025a18040849090136da150318040236e31309030848050700,572) else (0x1c0011f18040401c02117070403018e3217220404018e32201801060f070201c0270a0e04042d33f901af11271107180702080b00180802021e01030e0103060240030102a301c0011e190722070120010230100202380103080802023e01030e010306022003015b33e76001271d040e090102160c0102b201c30c111f05021001e10707090712070130010220200202100102380103180802021e0103060210030101bd12020601c30c111e01090f070101c02018030401e10e0907050d06010180311106080a0601380102180102300103101002020801023e01031e01030e0208030130e60180402010140507010401013e01021e0102300103101002020e0102380103180103080802020602020133fb42027c30080721080202ff1f2c030121060436d1010703930107038b01070387010702ff40201008060107080002de062310050a060202d219200704130603334001be1129070519080502e30f0e100b05041009020423100806010181060b00,371))) else (if page<10 then (0x32d301a70a0e0a073007022ee91d02b2776226060234a6019d1a3a0404019f111001200e10070204872f8503cb3f1110060332f004aa0d070907060235f6562a2a18050302b301c020180106060201c0172404110501338d03944f1e120e13070201b22c040e050e060201c0201807030e060131bc03ee0f022c040f05100902318a01804020180c06022ed802b2018038280504318a01804020190503318a0180570a180b060231b84140104628060310570a4f270a0e050b090334a9780a021c172107042d33af01bb250405339e4906018022050501c020020501c11f18030402bf01c3290c07090604018a45181e051306055a03d50807050407070301b70a38030402b301c0020602cf0408165a1006020e0220190c04517f050c1106060301b90739030501c01920040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c060101d7190f030233060201b623182007180602019c2f8502bb01c00f210603019d5a2eac02bb01c0160a1008036001900f091f1a0f0f080201b7308503f50d290408070c0c0a02019d5a30e7754b160a10050a090b010a290609060516070201c020100f0306060101ac29040803040518080230e60180402010050303d730dd2702601e0809340d140b02019f28082104042d31fd018e11411e010925410a055b32dd4f0a1109041226310a0501c020020501c11f10030432ac3050018404090f0f080301c02011040a05060201c0201f030401c030020501e0100f030204060101e0100f0603050134850207070a073f070201b5019d31e17e3802010e08032d33f901b7280811060434b37e08320107071f02080a00,614) else (if page<11 then (0x32d32603486705023488018037071939060131b80180370c1d30060136d7070f02020c020807122f0b0131c3113f78040233ef0f020735a30e010712050536d70f0a0f080719280801348701bf02080720060201e1170106051b060232d301a70821080711070230fe03d20f3a040330df039b2908110503019d31a9724e2e0a060330fe03d20f3204042d31d602a301c0040530a402a301be0230050402a301c0012f0805032d3294038d0742050401c03001070721060101c0300807031e060132934030080c05022d33a95001a80711100f20090333ae297738040433ae29018827040401b70a2618040335ad7e12070920060f080301af12020501c0013003042d33a95001af111001200e09035b34ab0801c0040401a7080623040501af30081104044e2b0190030501c030020501c1010633c6404510052f0605348701b50206019f08062c040534a83501aa03060301800621110505180703020c0807070333d47a4a030401b93709030401e70a080605050201c030020501c31c110f040401c038020501f0080703021c0601318a0180370c142106022eea1b02bb166a1f41070332dc110209031020090813030a0f203110100235ab021c29371807060b15040e0c04192603020c050502eb33b5373f0a050632db01913f030707070504180a01318a01800d3339050234880180570a1817060101f82eac03b3180f0709182b160a0131e628180f11030409030902328a183f0a07110603318a01806001170102150801019d5a30df58683f060232d301a8100a0e3011080800,574) else (0x2e2ed802b277094044070201c12e0907050a060133ef0f07120f191f070201f00807030213060235901d04387f070218080336ef180f1107090f0702379c041701020c060236fb1b0a1a04080707012a060903020418060a09000180010103ad02040847050232a91d42030210100202180103080840030120023e030138082003012d31f11302ab09110f12170106080a5e0e03400103041c0240203e060308021e030102021c030101cb2fa1018801b63a010701970802103002022020020220100202380810030140020e030136cc4d031c0207060236cc4d1f0203040d07010838020262010320180202300103101002023001031008080301400103200206030120100f077d050240010320040202020204030131b108473f0402201f0202300103100f020238010318010308070109040061480c0305073507420f0f0b022d33d901d9020510060433bf01f9020601b430e301c101e00e02080741090101e010020501e30d0807040301bd01d60107120906033e090133fe0712030501e010020501e10f0807040301e010090605050201e0100f030401e018020501f0080703023c080700,424))))) else (if page<18 then (if page<15 then (if page<13 then (0x1f72f8503b331300707090f090233ad32370722154e040106080b0230df03d10408071506033a03d4021a0201090305090135f6018023021c01020702060a0201c020100f03020c070036c6010134e3010133b0010132bd010104a6010104a20101049201010180010130010124010136b84423030122010101801d020110010101fc03040e040101e01e01090b050101fc030909040120100f060401040101020b020032dc50301f283f060103860d010202033030080131f3120e3e3a05023289201d5407260601039f290204032119040f24060103af010503aa010503a7010503a20105039f0105039b01050c0222203005040385012120040c0603300403050222060101c0011e020f0f060201b7091f080a0e0602039b2907090805020187339f380186210811070336ef1008071108060333a75e33030435b1290205339f38018621040501c01f020536ef10080712050401c01f080a07071f070130bd02b81e01402841070401af30081107051a07013192740c052a11071911150a0101e0130507052b060233ef0f071208071917080230a403e102380710060201c0012e030432f004b7020536ef380709040301c0330507040235af7229091724060336fb0417091b040f0a0800,461) else (if page<14 then (0x30010310100202300103100c04030101c020100c030501400103019d3382152904032001031002020d0400018060100c03033e0701027e6010020d0603018060100c03050302bd60120306028e01801f020a020109080232d16b10086d120603018060100f04040180601c0305018070020601e0100c03030638070134b024036410080102040517210c0103d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a070236e6052b030436e6240c14040334b875018b030536da0106038f0c41030436da113c030403982b020536e60c2411040436eb010603ad010603a8010603a5010603a00106039d01060398300c0309050202fd31d37e03040809111d110203180d01542b030608030904140901348401bb0b152411060101c0201c03030e060133fa0920030533fa1a0807051b150702048931e1020604872d31b6045c41060304872d31b604702d060331b47e02611b0c06023486019132033905035b651b1014050335ea01072d358d5b045c0505019f1c41030401c13b020401c020020501cf1c02181c050401eb021804140403070334e04d01af2e040401e11b0102040302fb5e020702ae01aa1c0218021a0201090a0201c0201f030401fc0303060402048731e304253741080408090101851a2838050c0600,475) else (0x202002022d31fd019f411e0109670803201e020230010332ac01c03f0a07110603100103020e020f04002d30b51b01fd0180540c10014f0a0130ff01f00f0504384c0614090233a16a060e060502018060100e01053c0701018060100e0109060202b770040a01030607020180600d120404018060100f04040180601e0305018070020601e0100e01050438070103940a2907070121070136e60a290f061b060136e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a190717120801423e601f060b0f0a18090201c502191e040335ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a18060b060101c0201e030432ce01c01d150c010907022f864503c7041a010306080201c03e020501e01e01050408060130b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b06014001021001020420020102a432a3020208180201318a6120105e0913070110300202201010030140010320010304020e0301400808030131c6011a03061906030f760a02043c020220200202201c040d0400,436))) else (if page<16 then (0x19e2f85038a100189050202be32f31807023f71070230a3038a1020690502180a5e0302019e329f09681805023381107613040201c0300f030301c0350204020a02290a0906023381100183030401c03f03020418060134e7030840301f11070130a20390030710041559060a0e0b0131e1010431c32020018504020c0a6a030231f920018303032eef03aa087b040303bb0a68030301c0201f03020c06011731c2202066200b07012eef02ea40018904022eef038a201178050202a52dfe03a20304318020207104022eef03aa1b030330a302f32f090c0e6e070201c0201f09040220200185030331b11041030531b1210f051c156f070301c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010104a050020160200202101002027e01031e01030e0240030120043c03010180010320010310010302080202040438030140010210010202200201019e32a9280f051c160a041d0a01081802011030020208180202201010030140010320010302040c0301329c060841370906012008020204040803012f8502cc023133020186020f0900,420) else (if page<17 then (0x2e5b5b02a52ebb02e640290e0a1f081b06180f026e2f8502bb6858050402a13220071701153a20100a0233fe070920040433fe071a0f18050302e9019d5b31e61f0918160a070a0330b61801a83f0a0806090f090140010320020e030101c00f30030533ae29018f2003061b070230df03d10408070c060236eb300c030907060240010320040c03012f8603a9043c1236060201d110061830050201e00718032d05022eef02b33d018317280602018d33170a1e05022f8502bb019f241d17060233af010340010320080202020602020401030201914d030a1202040809012eac03b337400907060102bd30a202b128541d1032030a03060801060206110101bd12111f09050601018d33201807050311080030a302da40080199050131ef400191030132af010331d94002032eef038a20080189050131e601022f31b9018003012f851a0380081f050231d3250b151b04050a7a090131ad3f017904012f8501bb01af141d100603318a1c03110c03090418780a0130c001c00f280d0506022eea1b01bb0196193128017709012eef03aa08137605012eef02ea404604022eef03aa083e4b05012c01b401f831a60304290713383e0b0101e0100f03023c0601338d552b18040201e01f020501f00f03020438060131f008170a070722271f310a012eef03aa085e2b0501500a2626040202f01b0f0869062a070104872f8603a90961050233a53e5403022f33e2431127050132ae01801f081948082008012eef038a10086f0c060301c0300f03021c060132f4386554070719100800,574) else (0x5b01f730f00180600102250f09021b03d12903032001031008020202060202040438030132c51b02ce7c10201030080133c401032e3380061277050233cd010333ae4f020333980104329118370303019d2f8603ad022b400602339867020330100202038b061237310f060233ae06126e040333fb0104019d32e0020432ca010432914f02047032d63737040334ab0104019d3390020432fa010432a967070920050101f00f05051e1906024330b70180403f0a071f080140010310021e03011b01db767a0f05043b080240010310041c03012f8502b36120105e06025b30a302d2081603176038090234e90103400103100103019d339702043381010408783e030432910180060908050202060202040418030132a93737090917060136f01802060f091801110e01091509012f8503ea02032eef02f07a03032eef03905a030332a237400302103002022f850104432eac048a030330b801c00197030320200202200103101010030132bd61020c09085a061f0504380c0232bb7010124e1f09013709022f8501eb0180601f0903062f090233946d13601f0315070301806007180513290f110900,426)))) else (if page<21 then (if page<19 then (0x34e04d01881309050436e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c0424070136e4010534d40105039a37020432fc7d0334040407061b1c0414060236e33903011305020395380202021206020390281409040436e3010603a5010603a00106039c0106039901060395010603903804060e050234b10e7304030425090b090a0236960a3e050c270a0e0803070801101d0a090510090132ac245c5f081a070107100c0b0133ef0140410311270702038c0441060e07060236fc1d020633a40287018c1c0216030912030a0201bb061f1d040333af01fc020a14247e031b0102090c0136e339031409070601601f0302041724070301c0201c0303060601018d2a1830040213038c0502160204122b09022f8502a26977110f10070201e32d34c7071148060360019b042216210603328f201030061d020517070a024028170505180605080101be1d021c010207070201c02018070302140700368f01010180010104892fd901c91f07020305070f1a19274f0e011b02d1018903031b03d1092004021b02d10199030333ab226d030302046703032e30ff01f00f09384f070310100202339d01020c09100f0d2313250d03400e0120010310023e03012001031004020202023c03011b03cc021c10053b110800,497) else (if page<20 then (0x1c03e01050c0187060338010318010302060217040036e1010603a20106039f01060397010603920106038f1806011130060134a57e070301171d0a08020180350b35040606022d328901a042018036071809011f01210d014331c7018040380606070235901b7e070708120705019907120f1a07060301804d022f04044001883601051c1e060418600b05018040380601051c0701754b0d280901050108090232f11b03d21230070713080132b6018078030312060201804038030401804137030401a907030e2a07060301c03b03011105020180403e0305018078020601c0380601050c10070136f02907050207050e080101a320020532e102c901881e040501c1021d1e040361241d0304042e028f30bc1302841a0d01030603240a0707294202011b140336fc010701be0107241d030912050334842d110f3907490712090401bd12110f0f01090701038e2316030912010207090101c0201e010504060132d42501b221070502018e301d1f0204031608000180010131d21603071007080a0802041c027204016001010801020440020128010124010135ad7e0711312206011e0101100101380802010402060301308601e01c157205023c0102380802020404020140020215040001872d0187019e2d5b2fce01af490722730c0136da1c09031130140700,490) else (0x1e0180703023c0601019d31a9681810301f31080101e0180711040201e01f020501f80703020c3006012eea01ce7c4450012c1a29090133cd1051030232a738312804012eef03b3020302f0435d230401019d2f8603a307700502019d329118106705022eac03a31027040303a310081f40050210081f3010050230a303a211081f310f1908012f85028b43250b370e083f0306080c0230fa5f202009050630b765202003183f0a07180a01018a31d502d2380199050230a303a31708611006013288010431db047c030201f7319f38060e700602308601052fdb01fc156f04022eac02eb48572005060231df40037a040340090773040301c0201f0302040601329f035d20040231d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f0010201b201cf29071111600701200102080102024002011030020104a82802012d32cf01f8071110202108014331d9066104024040020278010338082003010180010340010308041c030104c0010201c038070190040202b30836060309107708020180010340010308100202040c1003012e2ed7028b01c03f09081009090120180803014001032001030204040301201e0202380802170400,449))) else (if page<23 then (if page<22 then (0x1b709011618050210010235bc03072a071006010830481f07120f070132ef01032eef03905a030331d9023b400402083802022f850104432eac048a03032eef03bb4f030320200202201808030101c0010e08210502338c03f301160404318a018d330f080a17070202be2e32cb437a160602019d5a2eac028b01c03f06042f85028b01c0013e111007022f8602a3101c018b1d2b090709016001980703152a0603348801b7072318050201804f260a05130602028b01ff03020c11060232ac2701894f11040d0702081801c0030340010320020202028b01ff050c010f0106080108781f23050501358f022e200a1a06020180403f111305024001032004020233b101b704261703060201c021180204050101b90720190602060101bd120e0a1805011908002f850104432eac038a2001890501328a010231e101022d31df02022eef02f043030230a3038a02022505022eef03902303022eef02ea20200905022eef01052eac03ad0204018005012ed702f4407f04012eef038a20090705022f8501b301c01709220579080131fb1807017105012f8501b301c01739700601308a01c02018031606023394170a0e180a06022f8501ba01b91739016f070133d6126e030101f92f850204028f432eac02f279050201b52eef02f210694806012eef03b3020303ad02043d43050102d81318303f41180700,505) else (0x34d43503091805012cd6067a030231b2018d0208291d0a1706090101bd0a160a18050201c007160a170105070102831e1e031b03031a080033ac01a70201018001012f31a602a10d0334103308022f33d40370076006012d32cf01f80711014e070101fb0411074805015a33d7790807090741080134af1301870302028e2f32f5306f05025a33864050040233c60e3248081806022f33f10273040332f94d450303180802021337490704020233cf019e030334d8010432d4516e030333e767020432f5304f1f040335bf010434e8010433cf0197020433a567070140050120010308023e030101ff030e13040220010308043c030101f80106121e0502348101042f33d4019a03032001030810020230a102d84318081f190f0802020e0202040c30030101ff061220040234c2087803030851271f040234b3770f131628060132be0e03773927060132ac01b0103f03020221080133ae06126f0402400102082002010232cf01807807110e2208022f8602b2018040010e111f080134ab087016092a060201ff050d1e12050201f631b2018d02082623070802021e020134a2202001801018060102bd2f6f2f8502ca081801b117090133ef070f103105025001a807120f0f20070201872d31bc03a64838060301b70a161810190600,478)) else (if page<24 then (0x338f6007050c0c0402060c290b0101ff041e1a26050101f731b724015b25060101fc0309191f21060140010201fe01090833050201fe01020718050301fe01111023050201fc03091821050240200202042002010180401b081c05010818020131df403a202006060103f031bf3c18286006020180601f030501806f10060338060230fa01802503183f061b08020180403f060318060201807f060308100507014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02040301018040201c030501403e02020180601f03060833070220200202600103201e02023285432d020f05023c01031c0402027c01033c01031c020203012d01ca31dc61040302b001c00204018040201e0402018931bc206f1005024331dc020431df407d03030180403c0303018060020401c0201c030310200c020e02011b080004b1010101c0201c03040201c03c02010181050136dd0106039e0106039b010603920106038b1c02011130060136dd0105039f0105039a01050396010503920105038f0105038b3c0309181a0600,401) else (0x4001020420020136d703221d031e060131ce01bd0a460a47121108011010020101cf102003150c06012020040301018061021c03063803080104ac010201c03f146804020180601f060b050333c20180550b1f0908310802338f601f070a072a07026003031903061a031c0902038d02420418050236d7251d0e040334c2550b1f09080f0306080a0301c03f0a071105024001032002021d04003286010231dd01022d31db018003012ef102d92018077d06012ef102d50438070503308601e0220304308601e01c06010d060231a24206081006060870090131ca2018070e036c070101e01c03030638060101e01c03030e050201e01f020501fc0303060830060101f731b701802404013e02b13c021f023e0309160a0130a403a9085f09150601039d0105039801050394010503900105038d010503883c0311040231b60401830e1005012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080230a3039f1b0271050231d03f0505071a060a68021c0b0003af0102202002023c01031c0402023e01031e010302020180030120010201fe0109081305020401020240020134ec043e03015b34ea04033b05010180601f06030835070110301b0300,458)))))) else (if page<37 then (if page<31 then (if page<28 then (if page<26 then (0x40c020208083003013e022003012d31ab727e0f090731012f01090f290e0234e8437e0a080d231f080135f7661f1a0605020204020235b2024037031c23031c09014001030208020235ab027c040b0a0623080335ad01840c171907060201ff021606260418070136da22020501091b1d030913070132f10e224e30120e070232ee10317f050c060201c11e020635ab0201801b20050408080235af019b200a07110601400103021002021b01cd01ff0c270e0f07020808100301328c084f0303202002030132bd6f110f044d1f093809020180601f090906290702019d3191018040480810011f090032b201023287010217328501800301338201bd06241a7f06012fa8018a01c32004170a780801338201be054a7305012f861902b1490710040b080330b201c31d28050a060230c001cf111f0504016908012f86029e1e2a3168060102bb432eac02eb0180050202bb2eef02eb255b42060101e01e01050438060101e01f020501fe0105040830060133ac067d1f040101c03f020501fe0105040810060134ae03100f0401039023084f2003060102f302050f08100a4c021008021e0d00018001012d33ad01fc0c03444c070332fb02b1210311303907031c0440030103f0010220010304023e030134d66b040304390601200103040838030120010304100202020e02020808301d0400,500) else (if page<27 then (0x180403f0302040602019d3191018040450318070134eb3f0808317f0603018041023c0a0502018040013e040433b301ff21213610300505170a0135f7630c10061d030a11090103f031bf3c4749050232e102c908018841050230e60180063d0419060235af3c4738040301ef3801c00711101711080230ff02ce1c01a20403019d31910180404205030180403f030401c7041c18030e06020180470830050c0602028a3f0201c40b050235aa01072d34e93f081801a0060430a1028b01c003052ed7028b655b040535af010735901d3c403f050435af3c4f3009050334b8757c3f040535b03b450a30050535af010734b07d0207359815019b030601c31c20030605030180403f05040401807f020601c03f0302040503028a60604503080602018831d902c90801c205032d34e93f0838018006042d33b13801804711081f09010e090f0a460f0402ed30c0020282040203313f400a042f85028b01c00305019d31910180403f050401c1023c030433cd450f0a131238070433c9020c5738200a070335aa083801800505060301c03f0604040332e15201ff050c313942040107100c0101804304381205020180403f0504090f0701019d319101804044040c0c080132d40180180711102f070201c10e3005050e09070132f003e70721171109070801308501f601f1182711070504200a00018001015b33c5086d040335d81e384704031e0240030120010302043c030120010302083803012001030210301f0400,548) else (0x329c060204328804084f040232b80908460402404002022f850104432eac03ea030330a3039a08480403020437030332880105020c0204328c082f0303202020030102b1261909080503019d309101c03f07030770080234e70b0769040233862d0b0721481f07010180010340021e0301018001034004020202021c0301018008180301018a01020180010340100202020e0202040c020208081003011338107004023384084007090801461907210b0002860180600f10063b070101b5328d01800f401107203909015f30700504030180601f03020438070132e601800f0838111f0901370a010180601f03020c060201eb01e01f060b050203d92f8502b21b021c601f0909030180601f03050180631c030605030180601f05040401807f020601e01f0302040806020180601f0505050335ad021c7f09010707020180601f0309053007010180601f03060b06022f8501eb0180601f090907030180601f060b01022d080101b543319742021c1f1108032d33e9601f030e07290801018901b532ac4808304e31080232ac0180470830050233ac47060209270602018831d802da1017691f2108010180400b34031e0601019d319101801828441c070135f760031c060b12070301b55b33e7600324100b031b0a0132ac01c708300302021a0801318a6f200305318a018708022f200602318a01800806331f0602432fe001dd4f0a271a150a073f050418200f00,528))) else (if page<29 then (0x1c0300807030224070002ca4302043f030106040301c03f03060107018f07010180010101f83197053d027b060101f82fdd01ba261c02017a080102d0182a067805012ef01902b12821071709080232b801037131b102032eef03902303032eef02f03f04086f060102f310020d0207086d08016a01012704140304018b01c018271107180967090132b80103432eac03b303032eef02f043030333ae2802032eef0390230303028f31c1180b2d113707022f850104712dfe03bb03032eef03900204038b052b0303328a01042eef03b30204038b28020430a402f03d0204082f070231e40718050c2d060231f0054a0a04034003151803072640080101b55b30a402d11806052d1111273f0c010180023e03010180010320043c030101800103200802020206020204043803010180010320100202020e0202040c0202080830030131d702f21e7a04024331d9025b04022f8503b302032eef01052eac02f04303032eef039023030332b2060203328601042d31db0204329c01052eac03ad0204570502712dfe03bb030332b20e020332860104329c020c0303328a01042eef03b3084f20210600,425) else (if page<30 then (0x4001020180700e0109170602100102300802020208020132c601c027130505013b1a9602043d1a95043c040201ff050d0f2f05027032a0043803040807490403110c0230100202300e0202380802023801030801030801f702051a0818080706020b01030b01212001270700432ce70180030136e1050a180623060136e1010603a20106039e0106039b010603970106038f08060121200601018043350601110601373e02493e0504018040380601050c070132c401804027110a060101c0032d0807032607000180010150010108010204400201202002011801011401010e010132936e0c090401400102380802013c010238080202040402014002022504002d34aa0401840924060235ba044045040436da0c09030434e04d0190030536e3010603a4010603a00106039d010603990106039501060390080403210502039d0403101120060136d703110403101918080136fe041904060e0601338d03ca0711132c060202cd3e0503300a0e070201af12020501b70a300707050235aa1237010605240700,391) else (0x33840e0a161a050a0960090131c401b70c240a300602338407090f290f0a070231c401f1070c1c05033288380401050203190c015f0b0133c6225e0301329010043d093f060101f0080703040602060103023c07015a33a026182f1029070101f0080721040201f00f020501f807020506080103021c20070132fa310a1307045819080130a302da4071040232911868030201b430a103950d0c045907022e70329f205118060131fa1076030232a302046d040232ec3f05050710010302134c130c0131fa10100265050233b209710303370920510612060107051c170a1707080a500f0b0133ad0704057b050230c702b30130070a7a070233b80104329b0e7203023384101a2512510e070130a202cb0e3007110c6705090a0131fe01c828010e090315160a080b0132cf301001830402339701046f32aa20590605012f31e030100185050232d201042f32a5047c040232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f0302042807000180010103f05002011001020801020240020106020601051c2107012020020101fe0118092017060140400202780103380810030104b401020180010340010308040c0301041ad00202041acf08270400,469)))) else (if page<34 then (if page<32 then (0x33b55a020233fb010333cd010333ae4f0203019d2f8603bb1f4005020838020230a303bb4f030333eb4002033010020233ae30500f0402019d32e0020432914f37030302fa2130030334ab010433de4f070908050130e203e7070841050230a402a301af0f211906022d34a30711101a070529024f080c02349237070f33050336d70106038d071230040336a03707142e05035001af1206200a070708014330e570503807051b1424120b02400103100206030133d9018a2e0b040240010310040429040035b1102001a1040130a102da400302018731fa10030233ab0104019d3290020431fa070901890401018901b530bc018801a90d01300703070701810d0133c4010232d40102019d01032d32a902023293010230a302da30100905027132a3020430a3039d020433b4010532970c02040180050130bb02b81f02380771070101b431c401e705020416070430873602c91020080c0407056c0b0133bb010332cf40020333ad070920040231e0370205329007090917050231ac01c03f03021c0f690801339001c00f210f0366070133c6010332a91d020232a020020330c101f007080663060131c401c335030431ab01cf2911040532ec030c0c092004080a1e0a022e32cc011007200a150a0960280c00,469) else (if page<33 then (0x2e3584080186040333a75e020334d001045c018734ce030433f601045d34b1020533d701050377020401b633a54f0f040334b3010533cf087e030435aa0708030334d8010433fe010435b20187020435b1010534a901860107040301e334ce09030433a10291305602060140080110010308023e030110010308043c030130a1028b018047183806012f2c33aa018008652a070301b432bb0718040301b432c20810040332ee10305709050333ef070f0207073107012d31d701d201f90621060234af020c640707020612090235a3070708040e2f070135a3070f12012e060135e301032d35b8020310010308010301e334dd020434850104358c010533d70186020435b1010503970801200402021e0202041c020201b432ee1010771011070236d30c20030101e334d7060103021c1f080130e203ee080729050233d41f182004022d33a901f807051c171808014001020810020133cb04086a061018200f090130ce018f100216093107022d33a901f80721050301f807120f040334d231780e08060c21080201f80106210f12060234a57e0721040435a307070812170a070202010234af02700709061220010e0a0101803d1229070509290800,445) else (0x31bc3e02019204010180010132bf212e1001030605095b0a0131ba021e7404020c0440030132c21402021001030408380301100103042002020818020231d50478081205142008011b01d12c047c5010010f040a0109190e01400102300102041002010e010132c9018002022f976e01b60a460a660a0909013c0102301002020c040201022d02002fb30390018f030132d001022d32a5020245328f0180030101f00c030938050101f00c0321040201f00f020401fc030918200501019d32900401830402328575020432851f3e02050e0601019d3390020432fa02080b0401349001020187338d02027131e030100183050201cb2ed803ad70040201b430a302f210306b060232cf40200303338f081863040234b20103019d339702033381010333e351020332910180060c040271329b020433870501800303319801f20d10080a5107032e2ff503957c0408022c0800018001015c2d34a9018f04022e2d34b103035c018733d70187040202be32f408285f050235b2721d030235d3010334b3771003022d35b0020331d90187020334dd01820203080840290400,413))) else (if page<35 then (0x32f10e224e220e120e08012eef028b018523180504019e30b208565f0625160911063f050c0e0101f730e1019f0838110f092e090231c211102f22070f0202050216160a0e012f86028a019f08191f2907021d710b42040335af711a030401b50e0c33040335ad023c7f040430e201a404183f05040180430c300404048931e1045c20030607021c028a01c12e1305040180403f0302040602019e3190680f290713064503080b0130b75901820717070e0b49090232e15201ff212136103a080235aa080801b0040335ad023c7f04034330b701a2021c050431907f20081905042f9f01f1651d071e080a080530b85868170a1e1101073f0a03018041023c04032f85028b01c01f200a060201b50c1e2505050234a77c0708070218180107300b00018001010e02400301100103020838030110010302200202081820030101f00c03211d050101fe010509131d1207013001023e021003010c010101fe0126020818060240010302080803010801f60105021a081808070a013e010201fe01051c2d050236e10106038f0e0121150502301002020e010201fe011e0a2006022f08003390010232d301024332d102024332cf0180030132d83107070907050d59090101f00e010938050101f00e0121040201f00f020401fe01091820050132be02087d0c0501338a010432c901044532c70878082e0600,504) else (if page<36 then (0x38b18181f310f0601018001030e161a020e0501018001034004020202020c03011001ec030a03340b0701018901b530853702b10e102005050e6e0a0d0131fb186e030232933737030235b2081632301e200702019d32a90204329367020333c6184f0303019d32e0020432ca010433c60105329118373007050232911837310609060101800103400808030134a220204838050301f9328f030204010e03150908201f0a0631100031f3120e78040101f00f030204380601019c31900180471831060132e102ca070711090404301f1011300d015b33b301f00708050433b301f00906031e060201f00f03021c05025b2d33f82b027c0f07042d33b101f001020c06040192020b0109050301f00f0306040301f00f05030401ff030204040332f37c010e070218070201f00f0505040301f10608090117060235af7c0f090315060232c502e802027a0f090810200a0135ad7e0f090712060234ba019060030b01020708110a0235ad7e0f030535ad01850809040432ee080188070218011f080135af7c0f030535ab027c020d09060435a3010d01070218070301f00f09031503060235aa08187022050301f0030c031f021d07012ef102a138080f0918070f0326180c0231ff01f00f031e050333b301f00e01051c060331ff01f30c03061807070201f00f090318041907011b01db762b4f0f030621090231ff01f00f070218030617090132a2100246040201811e213f040234a5021b682117060201ff030607110f060202e833f60810180811300800,563) else (0x3d3010303cf010303cb040333040036d703041e040436d70107038c030919040403ad010536da1e04030436d822021d03090601452d99067a0605012d33eb01800d02200e3b07090201804f20090601053208000180010133be02047704012fa002ba350306018901b530bc02b10e111f05050e096f0c0131d70390130f6805012ee902e73f18090712070202b702161812260a560801019c32904f030233c4010333ae01042eac038b183704022dfe02ea202004032f8602ea20190730060230a302f04b030330a303902b1f04023592051a0302019d018831b0030431fa17101018050233c6221540040110023e03011004020202023c030110080202020602020404380301019d2f8603bb1f162a060102d231da350505174827080110200202021e0202041c0202081820030101ea01807f0603081f0701039073170301039001031f067a03022fa002ba35030205175f080230a303a3224504024040020201f72eac03da03032eac02f06a03034a01033392023b03032eac03a3370303019d2f8603ad022b0503019d2f8603bb030402f04b1f0303019d32b810180403180a1503031030020231f201d429020c0c24070234a2093769040334ac35050517481710310900,455))))) else (if page<43 then (if page<40 then (if page<38 then (0x31b601c03828015f060102b2232005110603070a560a016b01f50a0e03010f0c54090102e70601070703100703101a070707030d070408102b07110607030e520a0101c0380601052b06022f5801a60f08200a07070901180c0201c03b03011c050301c03f1105020414070201a33f070710050331b601f80303120d060302b803152a040501cb380717040432f94302063c01071e21070704053f070304090712070201b7182603057a01b71b230a050401b718290601210f070201942601c70b060105020a060f0b03019d31df01330c0910080803019d31e0092a0c0913050a090201c0380728080502182006010512011107090201c038072e040301b706420826020602319802b8112a06010e07040e2a07050207210703670e01af11300106080e130a03019d31e9101a150505101a070e040531a501b1370810110151080101b52d31a402a4400a070721010e02410d01018733d0050c310707220610102b0c0133f501fe01050c1016061c280a01018771329b0e2807051c22090101f807020401fe01111020050133019501b709172828083b160a0133d0110718080a0e1f490b0a01338b120e11070a5f070202b13f03070406010d1806130505070a10560b02071127030205070722470a0b0132c304082f3e02090701712fb2019501f5030c0c105c04360b00018001014201014001010a010101a50102400102040802010601014040020201c1370721210502780103380802020404020103df010303da010303d60403330400,557) else (if page<39 then (0x32f102047837050335a3070f0918050333e760070f0a0611070335a307020635a4060f120f050301ff081a0e080a06017132f24c0302400103083802023e010335aa400a3e1127020808015c32c9018606730e031020090236d802041e040335aa2020500a0c1d070201fe01110d0a19060201fe011117081107070135aa1030481e1d020508012f33a3020196026401020c090335901b027c0e0136070235aa4048030436d701061e2005025c33c6211f51171e070204010235a4020b0135050336d703041e1f0104070130a303a317085005024001020802020135a303040f040535a307050a02042c070233c060020634881810030534a20f013069050334a21030571220060202bc32f37c07081020090802420180360710020f1a0601370b0004b1010133b601023388010232cb01024332c902024332c70202019d329b02023285018002017132c30408780501338a010433b404080276050101c0380601050c7007016701c03e01060b010a65090132f91b1e0a071063070101c335060121050201c0380601051c060231b601c3390212050301b706380a040401c03807030402b11804031106060111090301c03e020601f80601050c050302bb0e3107070310070231b601f51209040431b601f51506010f060231b601f509060c070907020801d50208170603090808080b0201941c01c022011108030560360b00,512) else (0x34b3171030191633070132f102047818050235ad020183030335aa10304107050335ad018104113105010801030210020201f807050c013006012d35a4060807042f070102bd48070b2629060135aa01062d34b1771030050435aa20204804032d34b17a027c050435b020203b072106022d35a4060819050234ab086521040334ab087016040334b370020533a73d0b070f050301b530bd1302ab0940291006120a0208105a06200806025b33cf0f202029161008035b32cf01f807110e02210801080103022002021010020201f80711070a050201f803042101200601368036110b1f050134b201802202490b0c1c0803039803041f0404039807051a02041d070101b42f8a02b81103356707022d33a901f807181806025b32cf01f80708171107022d33a901f803052f33a9019202640721070333d473071110050301ff050d0f0f1206010f08400e212211070132d4255506570502339640191602081f07022d33a50601f9060813070301fe010e0a091d060201fe010e0a0c1a06022d33a901ff0819050334ba40291018050301b4339501401916060434a20f31480f05040199070701071206035c2d33a901807818060434a2404803052d33a901f80711050433d801857a0809050435a3010733ab01f8070f04050199070708040533ab01ff08070210060334a57e07130e05035a33cd01831809050301e332cf018078180e0217080234a50185180a1605023485018006731e0c140a370900,542))) else (if page<41 then (0x1ff030e030d050235a4060f020709060233d970070f1005032c5b32cf01f804065b32cf7a027c071107045a34c9070f020e0220080131b80180080633050201e332cf01807b04080713080235aa20204811050301f807050c040335802d0183030501fb04080911050201f9020421040334a240480f12050318202048040533d401f8071110011f070101f807030e13050201f80711070c1d06010199070f03040199070708012006025a32fa01f807111f060233ef070f10040301885b32cf7a02047807110e110b02019d07030c12050301ff03110d0f05022e348401800870100612010e110b0101ff03020c072006022c5b32cf01ff11070719080201fb04111116050201b632cf0186010840390f070415090c015b33ae22132d37280703010605060709061a06380a002e2d34a20304018733c82020018a050103af01023808020201e107110707021a07080206020180030140010308047c030102a3140d21070772070140010308100202040c700301029c07050c310707056d09013801c0071110170a07043801c007050c270504010710690c013801c70513200505071007620b0140010308200202041c0202101060030102b11c1c0401130407055d0a01348d402056040233a538020332fc5110030332fc5a0706540501029f06012e1207071b07090202a620202906015007012f33c60e02304842070101b633c906067b050201b72d33e810560503060240030134b30f0840191633370800,544) else (if page<42 then (0x1fc03041d012006014c031110010b010209090a0101fe011110031a0607016a02140504013c01023e0204030101fe0102071820060204872d31b6043d25060301fe011110031d0307010201015b30fd02c92071171b02013b0a00338901022d338702022d338501800301019d329002080b1161070101d001fc020141050101807c03030301807e020401fc02012120050101b432ca0202201306013381067a030232fb40710302019d309101c0490710055b080231e03709180851063a080001800101028f019d31d9420402019d32910a7d040171329b0e2f040202f033101f4005013c010108100202020e30030108200202021e20030101fc030c1014140601329b0e67030202f033105704024040020238080201018002060301040101019d31de7a39060139070031bf0450280a3e060101f80703020c050201f807060b3005012c5b32cf01f80711060434c907050c04045a34c9020733ef070f02070722070134a20e032f4821060201f80703021c050235a3010608040435a30703050712060201f80705030401ff03020c040333ab01f8070a07050302b1180188030535a301060f0404018831bd1b02ce2c083818080702100c0234ae106519040301f807050d040332fa01f807080a050301d201ff050c010f060235a3070807040e20380800,486) else (0x18832b301f00e01091b0419360a0401fe01050418050201fe01050c040301fe0109030401ff0207030401ff05040810050201fe0105130920060132e15201f70811101718291f0a0335aa0838410a15060301fe0109080d061d070106080a09061a060101fe0111150219060101fe01090510050301fe01090f0612060201fe010905130f060201fe01020f130c113e080031ae01c03e0101820501018001015a32910410400501380101020e3003015b31d902c90188030c2d070132df02ce0183030e2b0601404002023c010202ea32ee02018b022e040701018001034002023d04002f33ff0184067203030e080235af7c06030401fc0303060830060101e230ff02ce030503090e0a0f1130011e0322100101fc0303011d050201fc03030618050201e233cd7c0113050301fc0309030401ff03060810050201e233cd7c0f0b0a060201fc030c0c0920060101fc01020918011f070101fc0311130419060136d701020702191d023c0900348301012f850102432eac049003012eef02f001a003010180010132cf3010760401328d0271030130a301042eac03ad026104012eef02ea40105605017132c650030131b001d9070907030c0a4c09017c040202020240030135d52020460b062f070101b331ab7202018b103131021c260b0102bb2eef02eb0180040231d702f240392505010401030220020232e102ca20081c0c1007110107071e0d0231b2018d02082606203b0800,535)))) else (if page<46 then (if page<44 then (0x2ce041e1a1805034e01fd3f0513050301fd3f0502110960070130a302ce401f5e050101c03f060308155b070133b50e020302d3328f100810050233cb01032f6f32af0303019d5a2fdd01f908050202a42619070a15060302a5251905020a100502590a0101f72fb70284040f0904055709012f851a02b13f09270602019d3091180e01b20e110807110a032e338f0818040230f301f9261907050501993f050202180f070207050c0e0217071f0a510a011001b0102f06031018080233ae1810085005015d01c0011a240702080b1b0a025d01c0112e09081016080207029d071f19071a0f074a0a01019d30911801c02e1109070331ad01d00a0e040501d0030e030601c02619070307070306180a0231d401c03f030301b40101f62ecf019001cf290711090201e80306081007030e4809012f30a25d3004018c3f090817080a0c021f031d0a07100111070902019d31d1180e200a07091809031f05020a0f070a10010e090b0302cb0f09180f0908100f030601470d01061220112a460601019d2fd502023801c003041f021e020711263a100132a7102831040101ff030204083006012ed44302b348282021070133d01107060317071a02033b0b0233c93f111003043907020110071104091f090f08030e100f0a270a0201ff03020418050201ff03020c10200601039a0206010508040408040a02056502144005000180010132e15201f807141c1278080102043c030103f001020404380301040c02020808300301041c20030130a103a20266040240400202023e023f0400592dd90180030101fe01050408050201fe010c0530050135aa0838470418203e0800,608) else (if page<45 then (0x2d33a901f8070a071007020199070f02020e060234a77c07070e0c17070101ff05030911050201a00f02070a050234b3010601e332cf018602770f120116090103880c11030d050201a0070a07070613070135af018912030301ff090f0414050201fc030408040401fc03090315050335af019704050f0c06012d32ab335301ff0513095710250b0c0133d851019304180502019e32a929061f050333cd7c070718050333ef070f1004032c5b32cf01ff1107071108022f8502b301800e320503018834a70183071a050301ff0503190f050203d930d90180030531a831080199040301f90611110e08060134b2104838040334c20f3907310503104828101807060133ef070f02101106410800048a0101338301022d338102022f32ff0202019d3291020231fb01022ff602f01b0180040131b7057b030133ac067a03010411101703020c07024302a40304053306042f852702b3102009060301020b0109180f0306090301c03f020601df20030204087007012ed44202a50f4805023c0e020232fd40086904012ed402e70f41070465070101c03f030204050303030108150506030c0c091b07060401fd0f3005020218070201c03f030e04032d3001c00f0504270705276401c026190906042f30ff01c044040501c03f05030501ff030204040402a42619070208060331ac01c03f030502b12619030506051c170a050426019a26190703071060400a00,526) else (0x40100202020e0202040c0202080870030140200202021e0202041c020208180202101060030131a937290707092749080101b534a50477040201e333cf086f0402018934a905135f050203060a0937284007015b34b60864023e060103105f04040202023c030132e1038b3e08040202060202040438030131d240330233050134a50477030333d0180605150a36070335b2050c101d030c110713100b02020e0202040c0202080802025b2d33e0450183030507022d35aa0302033006012f33ff018a7503010d2b080135d80677200402021e0202041c020208180202101020030134b2101769040201b630a102db180f3039070201b630a102db275005032d33c901ff090305301f08191f0b0101fc03030618050201fc0309081005020389030b0602040a070201ff040d0709050201ff030613040333a1306704051b060101ff0c0c0a040201ff110704061a06012e33fb08100659110610090234d00f020707190601019c2ee90386202048060235af7d0c1208180601318a01800806320502318a6f20022f05023384500828122e060234a70c70030431cd01fc0f0c04441d0721090234a7040182030301fb04031e040233ab01f807080217060201b533a97c018304045c32fc0185730705042d33a901f9030533d801857406040435ab027e05111017410800,490))) else (if page<48 then (if page<47 then (0x801020220020104a0180201200102080102021002016020020210100202100808030101800103200103100404030110100202100e0202180103080802022d328402a7080642570703180103080103020602470400018060100e010504460800018001012d31f102bc0324293b24080134b9063107440502100102080102042002010b040c0411050131a701cf0809110a46320802200102080102041002016020020270010310100202100802027c01031c01030c0408030133f006020d1011060210100202100c020218010308080202180103080103040404030101d127020301e010080403050120010310010308020245040007071a0f1907051d4309014401801c100f03061c100f090b01018060100c030306070132d36710402910010e05090101e233c8280c1c07051d0f2c04040c0101e01008070302440700038a0180020140027e03014004020202027c030140080202020678410400,348) else (0x33cf019707030333e76719060110060101f801061111050201f80712060a050220010308020e03013680361c0d040120010308040c03011b02cc02018c04031b02d1018903031b03cc020c200502081802021b02d1019903031b03cc021c0403101002021001030808080301200103100206030120010310040202020204030132cd0180600d0a070601490900018934a8080801a1050132f4180701019105015b3587020233d2010233a701022f33a50180030133a106122a6f050101b530bd02c74061050134c601043395010401b53393020432f41f020409160140040233a1063c1e51050131a50401d10b10123e400801338701e20e22040231a701e00e0a37123f070132f91b2103031b10113f040235b70a4031040232f91b3203031b10222e0402338c080204339301402130050102db16014021062a0701403106022805015c34af0a40390622070101f0080703040602060103021c0701368b072807091906013393014039090f060101e0180703040612060103020c070131fe01e0030d50012610090901338620403906050132b601e0031c03063c0702018a308d02d0072a10050a0306013b0c0201e0100f030204480700018001011020470300,449)) else (if page<49 then (0x1f00c03091805011802ec019a14040101e01c0303060806012d33ba100183040233fa010433cd027e030231fa01e70642143d024c080001800101181b02d1018d22050120010204010202100201602004030101f00c030301701002020c0202030101f00e020201fc02014b04000180010103d931e101870302019d31d9503f04025b01b333c6221d050235d301032d35a8020331e17710030235db01032d35b0020334dd0182020334bd02730303368237020308010301e33398360108050201e333d70186030333f60f020333cf06027e040435aa010533d50277030532fd284f0708050333fe010433cf010532f50187020435b101050393010534a906018001070120070110010308021e030110010308041c030134a220018018040130fc02d813483f050234f901032f33d47a030302eb25422004021010020231d101fb0735095706031808020233d1010401e333cf019e030333d413018603035b34ce1f030335bf010434e801045b34e60204348e070110490500,377) else (0x100103040818030135af7c0609101406016001031010020234e8010333af01fc0f0c295b06031c041003015b34a70c76011d0f070120010304020e030101895b33c640600202030d09015b34e60407090501200103040808030131d501e0100f410116200802600103041c020210100202700103100c040301018060031c03060907022001031002024d0400181b02cc0201b10501181b02d101ae040133fa010233d101022d33cf018003012d31cf01db0c090c06070301db0c090c0303017d080102bd010802b510020a02010907022d31cf01e0100c06060301e0100c03030678070101e00b060b0309294f080101e7090c0309171c070231fa0201de100216270c4509012d31cf4001a01c0606181c090202b510020d0918100c44090101e0100c03033e060231d101cf110b17013d070202850808080403053c080231fa0201de10021606030201de10020d050401e0100c0309050301e0100f030501e01c020601f00c03030638060201f1030c15080403050c300a022d34a30f05100f03011909035b33c7030c090c0606030c1124400d0102c5080403053d060201e0100f0939050233cb110b44123f060102c4040c020a030405330903090c0309020a0304051407180a0d023201ae0b070d031009160a02083b0d0101ad100f04433a060132ad181b03cd02300601181b03d1030218038666030230b71b02ea10572e060132c51b02ce018c02081b4c0800,528))))))) else (if page<75 then (if page<62 then (if page<56 then (if page<53 then (if page<51 then (0x1bd23100e0140060101c801f90e01090601090807380b0101d7190f413705010e022003011001030208180301101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e0105047807016301e007090e0141070201e0100e01053c060231a902af100414050331f801072d31cd01e0100e0a060301e0100e0109050301ed060c0207050301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22090202ab0e0a080f050418200902010e091801051a1111090202a6100e060407050428100a0202af10040b09350340080101cf0e10110144060202bf080601073d3d070131cf01e01e060138060333bf140119100f0a070201f00e01054102060233bc06110416100f0901390a01020c090a0f024738080101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e0301200103100103040878030120010310010304400202083840030101e0100b04033e3b070101ad4f032e04010c04204d0400,426) else (if page<52 then (0x38804031110050134ef01022e2d30fc03a3103e060701359c01022d34f102022f33d4019d0302349901850202349e010433f301042f33f1027e04022f319702b10d0102070702070f43300d0201e134e40f0302329401e01f0908032d013f0a0a0235c601035b34ed020303a6010403a30104039e0104039b01040397010403930104180402621805030804020a040333e701800604025406000180010130b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a30467030233f83e2f0302602002021b02d10189030333cd025b03030204570303100103038666091010050104a001020180010320020e0301181b03d11d0402018001032004020202020c0301018001032008020202060202040408030101d7181003020351070001f00f0302041806010180601f0302040850080003af0102101002020e020180030120010310047c030120010310010302087803012001030240404f0400,362) else (0x32f3710b071d0458070034f2010101800101039a5a020101892e3483100641060230fc02db1006063b42070102ea0c3d03025b30fc02f10110310602180731030302f62d10410401411f02022eef02b33d43081722070106022003011c0101411f0f130401080103021010030118074137040201fe0105010b0d0a07011801021e020803010401011e0102180802020602020101f80106030401f9020411040333c906087010081001570900349c01022d33f302022d33f1018003010235ce1a1852050135cd69020235c838020335e818361c040101e333cf01800303028f33d279040e14060101f806011110050134cc1c040756050001800101080102042002011e01011010020118010233cb0c573804031c04080301060101018219d60209018219d52002085806021e09021c0102180802020404020102550200349e01022d33f502022d33f3020233f30201800301038d04030c15050104030b0103120601039801050394010503910105038d04031110540600,375))) else (if page<54 then (0x1c03eb0202018001032001032eea1b03cc051902025d080035af7c06030301fc03030e105c06002d34ee02012f850102432eac03f003010180010130a302da40084e05012eef01042eac03ad024104012eef02ea40103605017c040202020220030118010135af7c0f0c0a05011c01021e020403011e01021c04020202025b0300349d01022d349b02022d34990180030101d001fc020401807c020121050101b432932807040301b432932b0418070601349501042f3493067a065a060001800101028f2eef02d33d233f060108021e03010804020202021c030108100202020e0202040c10030101b52eef03833037050260200202348101042f33d47a030302d83842030308180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f040234d001045b34ce020433f6010433d47a1807015906002d2ec50180030132e102c910782105012d5b34a22068040b12080101f807030e10050101ff03050907090601442eab01eb01804808100f1003060b012f2ec1047c04580600,392) else (if page<55 then (0x603040a0707020404181b023b0d0133ef01045b33ed020433ce1f0140040234c8011030390501338c0818062238060102a80e1109040430093709011503020401070a260a360a0101e007180c040501e01f0903082d0f070208090706033d02083109011f03020c121e0109082e0a0101a91f060b33112c07011f090b042c12060231e920281001971009201803040e0c020e11090f11180708062b0a011f0302043807030e280901071107090305071118190a021f0908010e0a181808021a02b10612070302040f20100b035b33ca2304120c180712090201a001901f090f19100f0803011e0901073007080a09021f050c010e0a170111070a0201020b1111071217080531d01f0504082709070f030a025b319702c80e11380604011e05020b150a10050a0901270d0134c20103135a26030135ab0d12090803111c241c0a0130fc02d31868040233950161030201885b33ed01035e060235c109373118050134c2010333e76d020234f0066703025a1313030101e50a090730390602319902be1811380a17070232eb0e3249040301ff0302040810060135a90f314908050333de09680602060a070135ca67070108090601045a1c030435ca6e080402046007000180010104041803010210020208081003016020025f040001fe01050408105e07000180010104021e0301040802020206180301181b02d1018d040204100202020e100301602002022d01f931e1280305090b0803041c045d0400,543) else (0x40478030120100202020e0202040c02020808700301023e0202043c02020838020210304003012201bd2302040811142a09011f2003020408110203090306270d012d018834a5047720060102021c030135ab027b080402020602020404180301280102020e0202040c0202080810030108650a17096106001c03ea020134c00102349701022d3495020233e901025b33e70202338f010234af010333d41302025b34dd120180040101e01f030204087007011802e702316c050133ef01045b33ed0110040202e7021c1008690601039159020101e01f03020438060201e01f03020c0503019901020b1109060401e01f0306040401e01f05030501ff030204040401e01f06030805031801e0071107090107080331e901e0011e090404300802018601ff06030f29060203110b0903050c24080201e31c0903050f06031404060b0708210702030319090305141c080206070a070504081818090202cb030c100903050807070a10400d0131e901e01f09040430013f09010201fd050705020529023e0a0102ad0c130903080c24080201e01f090b042903070231e901e01f09083001023d090101e01f060338050301ff0603083005030196019a0e1104050b07050196019a0e1107020803080546019a1f07020902131a050a0201e01f03060833023b600900,488)))) else (if page<59 then (if page<57 then (0xc010133d90180020234a90878080905010801020e020803010e010208080202060267030001e333d4018d030134e601022d34bd02022d34bb018003015b34b2082063050134ab7d060f04012d32ab01ff101117500407660a000180010101e333de4031130501080102041002010e01012d31ab01f00f0a0631331009020801020c040803016f19e802077119e7086806020e07020c010208080202040402010265020034e801022d34bf02022d34bd018003012d34b640310a0e0601339e427d06040135e601022d35bd02022d35bb020234dd018d020234bd01042f34bb027e04022f34b0082063050231d9018012030234df01033485010333d4018902035b34bf7a030333ce1f01402f050334ba40310e040335b1010403a6010403a20104039f0104039b010403970104039301040c02720804035d34b10c740604026408000386010202ea0180020120027e03012004020202027c030120080202020678610400,356) else (if page<58 then (0x1b333d40240160502020e026f04000180010104020e0301040802020206080301040c0403012d32ab01ff100809170a4609031002026d04006b01002d35e702012d35e502012d35e302015935b7020133d917400e21050103ac31d90180030231e82020030331d101f80e1802200f310e090134b109403106080601358a010334e101032f34df02032f34dd0203018934b102032d358b0204018934af0204018833d502018004023591010435b110400303359301055d34b8202039050234a9087803035d31f102be0940050434b720203108050234b1092057040334b109710602066a07000180010101e32b33a408285f0601019d31d93003032e01e033ac28203f06012e01e033bb10291728070132fa2b4f0302019e32a91d1210050108020e03010804020202020c030133cf050182030232fa2b57030201e32b33a4304f05030808020203940701080401100402020202040301019d31d930203e050233d70277030333a74f0f030201e333cf0187030334ab0186020435aa070107016906006f2ee50202592ee3018068040001b733d4018c030101800101060210670400,418) else (0x206027704000180010134fe10304c04012f358306750805010402060301040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135d9010135ad010134ff010134d6010101e301025b01022d34d4020133fc0101018001012e35a2670301349e01032f33f1026104012ed803914603010801010401010273020001e134d50201358d01022d358b0180030101b633cf018003023585067a030232cd02b00e0a0707041e400902338101fc0608064f210406720a000180010132f620402804012e01b401f931de110927180e03170b0135ad01042d35ab027b10050102020c030135ab027b030332ad18039a4b080502020602020404087104005b34df020234b301025b34b1020201e333d7018003015b34aa020301e333ce1079040134b1094039040135ba602003015b34ba71030232eb0e122049050235c14031080401018934b17e030233d70a0272040233ce09074037050231ff01d808100305074101150a0233cf0878030301b732eb404906027007000180010102040c03010404086f0400,402))) else (if page<60 then (0x2d35ad0180030133af01fc0d2611050233af028306260c0540070133af01fc0d1244210601338f029c0d262d07030e0c090135d8010435ab027e030235a820204304025b31cf01f807110e02203a027c0b000384010202ec010202cf0102020202022d35ab02010180050135aa06020876050135aa060218040235aa060a1066050135aa060238040235aa061a20460501024040030101cb04021f0c03033e110901018119d60205018319d504027c0406017c01030202027b040001fc0201216005011b02da1010570501181b02ff52040101fc020141040201fc03020401fe01212040050103852d133f040102ff330d103505011b01b201bf110f0a100f0a0d7a0b00018001011c03c908030102020479040035b00102358701022d358502022f3583020234ab0102018934a90180030101b633cf067a040101e333ce18070161060101e333e60701035e060130fc02ea07011051060101e3319702b00a020339070233b2010632ab010631cf01f80d1b040332a601fd0c0319200602319702b0260202021c070234a3030309190b110440090134a60a031817090c3408012d34ba0203018934af094031050133c901020c090d03201d230a0130f701f80f0b0c41060233e607014021050134a30e1a0f12070721080234ff0d124107030e10080134ff0d12291807050d0f780a000180770200,501) else (if page<61 then (0x580801d8080305080304082c0d0c030a080602080709081a0203090c030f05050f08071b08080806080c0212200601060b060302b61e1221080606020b0c2a050703041d040902028901087901c02e030707050c0e021e0208071f0a0302c9102f09070f0603018d0401bc04120a04100b07020101870d0033e6010133b801012eef02f055030101d719020401e0100807040201e0100e030301f00806014105012eef039d0226040101c0300807040201c038060121050102cb26190908101a070102b41c251f170501038215020101c1071110380706023f05050710010613080101c0201807040201c0201e030301c038020401e018060111050102d811090f2018060202e8191003031c110803052d34da120707090f070201e9070907080b060102f9080703020c08070202df100e0109060a070101c020100f040201c0201e0109050131be010203a7010203a30102039f0102039b010203970102039304020101c020100f040201c02018030301c030020401e010080703050102d81a0f110807090f090201860b00018001012d35ab066d0a0181060030810180020131d302040539040e280180090001807f020035ad01022d35ab01807e040001800101181b02ff4d040201ff413b03021b02ea10401205021b01bb01b6110f0a100f0a08027d0c0035af01807c0300,494) else (0x5001a807210f1206045001af110709170a0e08030106120f280504319601e7040d040401910e0121160a06040f01a0073a04052d32fb020732a101c00206018801b60a3004050199072120040531c40108019d30a901c02e020807070301f10703042105020804030d090204251c09020a3505050707090117090202c910111e040402c9010702bd01071001b010210e050402d92107071005035b32af019f1f3a050402ac07180238050401c0013703042f8501b301c01721050401cf0108019f1802201805045b32af01b707231706041001c0020701a618022804063e010701d80a02070607070907050301c0380205121709060106060301d70a1a0404030703021a040803020c0e021e060633ca0418070202021a1a090502d7021e0218050211080220010707050b050c08022d2f2d31ff01d709100f080430891b1b02b6120709040b090401e01009063805032eea1b516a018f1030111f09035102bc1d03042f851a02e120040501af121f03052f8501bb01c0031d0505018d0401cb040d05055a01f13f090810060401c00f120f0f050301b101e2020802ca4603071001030b0803308d02d70a2004060287010901ff010901e70109018d01b60a160a1006050a01b60a20030d060502ca0a160a0709050a080302d1121e3004042817030707100708080301a71a0906330504029f38070504180805090101870b00,512))))) else (if page<68 then (if page<65 then (if page<63 then (0xb029d07050c140e0a04060c02080e0e0201af1819100f050332fa29080a07070907080903200b0507030503070801019f1031030501c020020501af18191004041c140c0309040f070302d90830070805030c140c100309030505090104010131e801e10f2116020f0703019f29110804042d31f202b8030e2a060107071f0b0232f002070509110703130a13130c0202c9100f11080710070333c907210f110117070f09027901e702080e050401b60a2e02080718070307090f1907090f07080222070818090f030403090102b30806015e05023e0102202002021e010201c0201e01160502300103101002020e01022d1ac602042f1ac5040c0402380103180103080802020602020101a004030a100f060301b4030a1004052f01b1040c010e060301b7010801a70a020702be0505040c040b07030401dc040c010608070331de0198110e0a05042d2f2d31ff01e010060502b70718030631a701e0020702be0a0e030601c1030b020807060331a701e007090b050431a701e0100803050401e0100206328101e70205020902040803550401d20a0410040403410a0231a701e010030602be0a0e020b04033e08025f010a019907070a100f11300802010e09010f08071908035b34a1030903090c0c07050a0a280d02319902be1802080720070331f3018801b61a0807110704018801b60a1f020f0f07037501af020f31050401c0032e0e210101870700,526) else (if page<64 then (0x1913f0a030604060707090f060201c31a020501bd0a160a180503019f1031030501af1120070a050301c0200717010e0602028809100f19130603019f1034100403141104080703090703019f241d0305043401ac0c0404071908051507080c11100604018d01d6030709070307031902b1201f2101020c08022d02e303180404038907030e0a030b070201b60d040f0a1006040e0a07050a0a0709050a0a0201b709013e0403510291100f30050301af121f030431d0281703070717070330bc02be12030832fa0a0806020f2010080302ac210137040402b7071107020f29070402d9082003051802170305018d0401cb040d10060402e120070305308a01c0200804030907080302ca201f22040402ca3f070307110604100f3803051220060106050301d70a1a030408019f102021050502ca3f0a170304060302d90804200c04060402ca460307110505019401c0042c010303070302b423020b131a060532fa1206020f0f110905020a031a1f05010805021001d010080a0706032e070a0230cf02c60e0f0e0313070303890203051703040305090201ac102908100705030a090102b0010e0901072207070a16090c0138010201c03806010523060220200202180102300103101002020801023e010301c03f05042505031e0103319601f008071805030e0208030101bd031d0a18050301c020071701110701870800,513) else (0xa0707050704060202b81f020f08071f070307180208070f1a0502120a0130010220200202100102380103180802023e01031e01030602100301029e091e01083906024201b607120f1a0721080201b718260a04040711010f1a07060401b718290601051c0702029d08080a0b1202090201030109180e0201b001c33c03044902b7022d0e050301c03806010509130702029e41070e040f060201c0200f0f01090602060204110404050304030e1f030f080107070a1f121e06030185019f07183a0504019f2237030407111335040401b201bf1029040401c02018030401e10e0907040301d007021e021d0205080202a937040c0c0703020d090102be0117020f050302be010a03031506040401ec0405030338070201e019060533050207050309010f020d191f0a0202aa0e3a080403029e18290e011e060232c503020c102f060330bf02b1090e19020420080332a101c0271804032fd81b4f01fd020903090c20130b0301b709310e040301c0013703042f8502d911180405081c0c1907050301f10a0418040202ac03300f09050301b7093f0315050201f0080703021306025538019e0119050602bc010838019f09100f050501c1010610090603052f8501bb01c303063801a81003073801ab0d0b04190604018d0401c308040d1007030f05230305190f20030407073103070e090f0a01870a00,505))) else (if page<66 then (0x1d7091e010513060101a31d020504030a10040502a71806010e050331a701e00e020807060301e0070909040402a7150a08060503110c070804300602019f180c142805022d32fb01c038040402c9070829040432a101df19030432a101c03008040401c031020501cd01db02060e10019f3b070505073011010707060301f107030410050201c0380601050c0d070201c807180139050301c901076001980711103806030185019f071804360603019f2435030330b8019f1917040401c0010e29040302b4190f052405030a0e0208071106041c0c110c180503019f30020501b718020501cf1811030501c00f0205100801061205041e01a2013707050402b00106071a1a060117090301b0071831040401cf010701b70107019801a618022f050402c9010602bd3102050f3003070e050402c938020502b3013903061001b030030601e92002061001db0508040502fa010602ee010602e5010601ff030e0b2a0506300107100f1203063801073f0307070709060301b718240507050212061a10040302ca0f111f180a060301b7182903040609060b1e05042101fd02090313021e02050a0501c2272001170106070201cf080a1a041201870700,445) else (if page<67 then (0x2aa110601210f30070101cf10190601052b070102b6010702af050901211728070101b70a040c040b060302c81003050720060201b531d101ff110718060401f709190f0818060232ae01c3080704040804030d0b04110f08024f01b0220e12050301b728080a040302b1070831040402b8081021090e060202bd100206110e0208071906032001c018070514060301c02b0d030331a402a50106050c30070401c0032d030401a80705020a020e2008042d32fb01df0305338701d002052e2d32f901c01f050501c31c110304030c09030920040808032d32f901df030531c401b60a1f04050a0e020807120604070402a5030801c107073a040501c201087501a9172a0601070708022601ca0f071008071b0509022d32f901b7390b0422070120010230100202380103080802023e01030e0103060220030102ba0503071e23060208030a100f110f07032d32f901df030501af300205061b0f030502ab1802080a0e020807190707035b31f8087901b7092a0402080106031f0e0101c0300807051d0601070731030205070709190a0102ba1509011127060202a022201c04020c12200a18050201c0350a050c050302af2d11010907060201ac019f1f11040401ac01be020f2f050301c0031d031b050301c00f11070404241d02010417011808010c10030503042c16080101c0201e01051301870700,505) else (0x1f1a0303091504070302e9600301030e0601380707070310010d08012e309902b133070a070510090201c020180705050201c0201f030401e018020537040c04080703020c090101d70910030501e007090f040401b1040c040b0335070233c90718181907180702019d2eeb1b02cb0f090d1a09180a03019101ac142803050f070232fb1106110f0a0709050a0a0231d527074d40018f21090f0702130c0a0e030283111e0f0109050908010801d80808080a050336080a01019f28082104040f2808030204180704019f1031030501c00106020b01091820060501c31d10030401e308050f040301c1021d13040401c1022d030501c30429030c050304019b04081c191407040401ab0202082910070404019f3d10040502d40420030602ec0107029101070401dc040c040b060301d6070d130a150a070302f40403090403080306090101c020100f04031907100502050305080201c001060f050418201f060401c030020501e0100f03042c0b05030c05040c141c0309030302040901210612060e050201c0300f03035b59338d071129070806030a0101a7013711031c0602318e0d1a0a0e0a0e07080201980401980c03101904060207090f03040201881100018419d40201018419d3020101e0070903080442070110100202180103080802021e01030e010306024003015a33951102023e060101e0100807053d060107110709010818070202a40b071e123001870700,533)))) else (if page<71 then (if page<69 then (0x2004020202020403010197101020260201890700328101d10f10040508040309040305070802328101e0100801020441080102b201060401d10b100f050301cf14100c04030198071a030501e0100807040301e010090204050301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e30070130a101a301b7093f0502061b0f030401b71a0807031d060202a50711102805033a4e01aa07050a122608030291010f0807190603018901b530bc018801b601390704019d30a901c02905020807032d32f901c00305018801b60a31040401c50106019f2912070721060101a71a0807031f1f070101b7280818040301c0010507060b380404060b10030503110d2807031e070101c030080705050201c0300f030401f0080703021c060102ac3f0a07010609070202b13f030e04050830030204080703060902182703020c07050418090101d9080106050913070101ff0a0e0a07032d070201e3028d432ec70830025e019f300a041b02d1120703021329080331d501b3019f4104042f8501a201b007182206042f850107028f432eac01b301c00505432eac23019001a61a200704432eac1b08019001a6290705019801a60a0e0208071118090301bf1001b010200f06041001b01028070907110801321404030a041007011801a83f050507070504090f0b0102c910200f040501a201b20e310e030d070301c03802041807080429050434a307070a1021170704029c3f030e1007030e01880900,563) else (if page<70 then (0x150318090c08071f080102e30e03021d050107062a030502c91f1907040301cf2e02080205031c080102b82b0c091b050102b8113807051a06011a02b1182711070916080102cf031d031b011507010711200a0e10060202bc1d020401e107111038050301e1030c1504030d28080302d90f1217040302d9210e030430d60a0e021e0a070907090202d9010601e9201803040f060102d90f121e040301ab110722040502d9010601e9010601c52018030402fa0e0907050a060102c0010502b3370920040213029d0e01091b130a1f0902319802c927180403080403210309060401e130be02e80f020f1807025101f9030408111f210803029107090f191006030e29080302040f090f090202d908180810070807080102ca0711101a011d010909032d02df041a01030608040901030c0c0920020a022202018a0b000201f72f8502d32f0502080840030108023e03011001030804020202023c030120200202380820030108021e03010804020202021c03011030020220100202380810030140020e03014004020202020c0301083802022001030818020230010310100202300103100808030102b30806011f2018070201c020100807050140040401890400,450) else (0x1e0070907080302018c0800019d32c6020132b0010101fc0201700401400101010207150605030105041802011d33080130010124010122010102021b030201030830150a01019f1e2a030301bd0327180402019f1e301204020214020132ad01bb0b15240502019f1c25030301bb0520030332ad01bb0b1a1f0502019f340205061d1e01021206011001010105041b24050401dd0a18030301be40020401e0071701060e060102bc23081601070d070101e01e01090b0501019f1041030301c719100f040234c12a0711020c06021808020201cf0828080706060104010102018b020031a502a50e0202333007012701ff07031502190205032d0b0102bb30070927050101a90e01090714060413029d0e01091806052d01f00f0901170313080313029d0e0124040f0a2609012101fd02090315200e24090102e002080b040202f7010402f2010402ef010402ea010402e7010402e30c0222040103090318090309070301e130f602b00807020f070202b1070831090e060202bb37020402e3070908040202be1e020407240c03040289100807040401fc031503090f041908030289180705140503328801cb0806012f060401e130be02e8030501cf29110304080403210c08071f018a0900,462))) else (if page<73 then (if page<72 then (0x101002021b02d1092004031c01030c0440030120023e03012001031001030408020202063803014001021001020420020101c00b10081c050108180201201002023c0410030101c020100f040101bb0c2406040240010320010302b13c060510050304020e0301400802020206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101c01b21030201c0201c030201c030020301e0100c030401400103200103100202018d04007e01e704060e03013d08017e01e0110b0309060201e0100c030306380701030c090c0c200321080102c5010602c0010602bd010602b8010602b5010602b0300c030918060101e103111020050401c007191c040332ad01bb0b1a011b03070201ae0201e01505020111080101c0201c03030e060101bb0c1424040301c01b2103040d0601019f1c41030401c020020501c11f1c0309050201c0201f030401e01c03030608060101c020010f010e05070101c020100f040301cf180907080302018c0800,382) else (0x2a4030c10250b03020c030d0b0101c0201f03020c060130873602c910100b05081007090b0101c0201f09040201c03f020501e01f0302040806011c0407110303010306090102e80b11030502e0100c03030604019008001e0240030120010310010302043c030120083803014001021001020220020101c01f110f051d060108180201212010030101fe0105041b050240010320010302040c030120080202040408030102e23e020220200202201e020230010310100202300103100e020202c30a030b1c0d050208020a0101c020100e01018f060001e015020701053c070101b001cf0e21040501b001e01e030501b001f0020601e0100e01050438070102c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060101c007370105010b070130cf02c60e2003100602019f1e2003050183019f0d1e1321060401c02002050183019f0d1e161e0604019f1e2a17010906022d02bf043a04051902f3041a010306070201c0201f030401c03e020501e01e01050408060101920401a811071c041a05020301070d0101c0031d030d0f0602141d0b05030c0602019d30b30201be021b210102030903018e0d00,450)) else (if page<74 then (0x1f30c0907141d1f070140010310021e030101f00f03060734060240010310041c0301400103019d31f62a0303100103019d329709080402071101061819060331c401c02e02080706020206020204010302a4301d030418060131ef0103433196400302103002022f85038a02032020020220010310101003012f8502e3100305071910080201c03f0505080f0f070140010320020e0301030c091b1d0310070202c0300c0309070602400103200402021c03080429050301c708111c030c0601030c090d121c12070201b90720030401c019071906050201e007110f0a10050a080101c00f300302041f0702101802022f8502f3270810050201fb04030d040240010320010301c0201908040202060202040103019f302d03040301ae0201db120f0104070202ed060a0303050202b81f021e1f0208070104872f8603a909070501328302ec12020705060101bb14111c0309060201b7181118070503019108003698010101e0100f03023c060101e0100f05040301e01f020501f00f03020438060101c030050a21050101c0300f03021c060101c0300f09040201c03f020501f00f03020418060102ea32f91b371101900600,437) else (0x2d9010402d4010402d1010402cd010402c838040304014001030802020195040002a4090f0d040402ad0f0409030839070102b025020502ad130903080435070102bc010602b9010602b4010602b1010602ad18040311300601030903190308040d28090102a10303152905040402c70904031904061e090102b937040c0414060102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e1006012501fc030903190309042b0a0201bb14200d0309060101c020020501cf111c030306060102d70217071f050302d007021e021d0205080101c02018070302019407001b02cc020c04031b02d1092004021b02d119030310010301f00f03020310060202b8050a100840060120010310023e03012001031004020202023c030102ee050a1008053b07011b02cc022c04031b02d1290303200103100802020206020204043803010504072003020427080132cd40020220200202018731fa020301f72eac038a03032f851a02f0030330100202019d31e037030333ab0104019d3290020431fa070920040101f0030c091b1d1f01910800,412)))))) else (if page<87 then (if page<81 then (if page<78 then (if page<76 then (0x380820030140010308041c030103c0010240010308101003012020020233b501032018080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806040201c020150603010197070002ba010602b7010602b2010602af010602aa010602a71806011105020703040a0a05060b02a60417060402040e300a0106110a060111052b0801010504180601110828090105090106090108092009024201b607031e1a07070302aa191c030502c3040216060111070201c0380601050c100701018901b530863502b10f300502030707090d0202ca0106051c01110a04060c060a0d01071101060a380602241d0201091201090801029f0816060201090828090202a7050901070801112008080b0101c0201e010504060102b70318071105030f02ab041404060b032d090207111335040301b70c1d1807050202cb2817032104030196080060010108010204400201103002012801012401011e01011001013801023c0408030140010304020603013c0102380802020404020102c841020302dd38040301950500,409) else (if page<77 then (0x8043c030120010308010333ef010401b53393020402af180110040202b00304071a0f0602020e020204010302b00721030402bc0f0904030c060202af010602a81d07030402ab2503080430060101fb0403152005022f8502cb07111314060201ff0305280828060130fe02cb0304110c212208014001020820020101a907070a0e221f070102b007070a0e23060201f807051d200502021e020110010232812001c007110719070301a701c106110709171107100a0101c03f0302040f060101c01f1907030d060102af28020602c4081904060e0b070131ef400202083802022f85038a0203202002022018020202a8021e1d04060e03080901400103200206030131d902cd041844050201bb061f011e0502018b0201c03d0502040602110a02400103200404030131d708100702031b1f080201b90720030401c019071906050202d7021e11040430d60117021e0a070905020a0101bb061f1f03010199070001e0180703023c060101e01807030301e01d0211040202bf020407030e060201e01f020501f80703020c30060101d71018110729060102ae37041404030402a4021e1d0401050e080a0201c0201f0302040198070020010208010202400201103001970300,455) else (0x1e01e01050417060201e01e01050c0f24070101fe01091b040301020f0211050301fe01180c1d23060101b001c0190422050101fc03041e1f21060140010201fc030918210502040102022002010818020102de0e0511040101b90719071906060120200202201c02023e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a52040301fc0309084b05033c01031c0402023c01031c0202030101b001c0201e040201b001e0020401c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c02011130060102b2023f0201041d070102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d020109180701221d030608110203019a090001f807030213050202b70304011048060131d101f807050c0e4107011808020233d001045b33ce1f030302b70718030333ce0916030334bf010433e801045b33e6020402a616020402ab11070140050120010308023e030120043c01990400,390))) else (if page<79 then (0x19d329002130d050120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe01050408300601232001de01051a06040216200b0101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440030101fc030c0c093f060102f0010220010304023e030133e8040739040101fc0303250402200103040838030101fc030c0c18050220010304100202020e0202080830030102b11c0308042c060103031e040311060202b41c0308092706014001020420020101f90309020c0c04290802100102030c0918031d0310080102c3101904060e060202a4111f1d0309070701202004030101e01f030609022d070260019c03091f280d070201bb06200304018101c11d03160503070102b23c0201041806020202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a83c03030915060102a8010602a53c03030e100601432eac03ad02019c05006d01fe0160040120010201fc031111040201fc030c0c0a05020401020240020131e801e103041e033d070133ec01045b33ea04033b050110010202af1c020930019b0600,448) else (if page<80 then (0x35b75202011c02eb020220023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c020208083003012f850104432eac02ea0303202020030140021e03014004020202021c030140100202020e0202040c1001a1040001e01f030204083007010309080b03060b040d1c0a01018b01c31c2003060602018b01c03f06031806014f3c01c0030319051b11090204111017030e06020703021c1703020c080202cb07070a07071905020a0a02018b01c1023c0404018b01c31c20090503018b01c33c030501020b0109180f03060903018b01c03f030501c0011f1f05050401c03f020603060718080302040803018b01ff060308050201c11e20050507100701018b01c31c201105030407092804052d34a6042117030e070901a00a001e0240030102f0010220010302043c0301200103020838030102a20d130b35050120010302100202040c0202080830030101e00502170128060101ff0504152022060102ea2102023e0220030102041c03014001030208180301018b01c03f05040811070140010302100202080810019f0400,413) else (0x2ba010602b6010602b3010602af010602aa010602a708060121050202a7040406041e06020a05050401180207200901070302020406041e0e120a0102b1170118090f11070102ba0e0118061a09070102a3030e102805030711101b0d050302b30a022e0807060201b70930030401b70a2f0b040301a6070034fb01015001010801020440020102ad0f09040330060120010201f00c020301f8040320040101ff110709171c060118010114010101f8010611311206010e010102b00d23100c0501400102380102040802013c0102380802020404020102b445020202bf41020302c03d020302cd010402c8010402c1010402bd010402b8380403040140010308020201a5040002ad0309030502ad080403180425070102bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c1808011302a4020308040e1112130a0102bc0c041904060e070102b00c0305070c10190c090101a903090c03102809080101c0012f0107070602010e09181908060301c03107010605060101b7092718040301c0300807030201a40700,409)))) else (if page<84 then (if page<82 then (0x41c020201ff03021318050231c401b7111704025a30a402cb070817020f20090102a8090309040402bc080403211b06012e30c1028a02280f11070133b30102400102081002010191071011040301fd07130e04030f04029d071f050431d101f807110e0220070201ff060230090f060102b0010632ab01f807071a21060202b106050231050302b70819170a05020201020199072120010e0601291001ec030d170409100406090c0132cd01036f31e04003020838020230100202019d31e0020402ac370203019d329007090805015001a8070a07013707022e308d02c91f04032e32cc1804020b06030f0c180419050201f81101060917110702018901b530bc0b02a60d01330707070b0101f00f03020736060240010310020603014001031004020201c0013007030401a9070001f0080703023c060101f0080721040201f00807031e050201f00f020501f80703021c200601019907091604020c1010090101c0300f03020401a807001001020801020240020120200201380810030140010308040c030140010210010202080201300e020238010308080202380103080602030101c03008060101a70600,431) else (if page<83 then (0x300102041002010e01013c01023719920205391991020836050201ff0418052b0502301002020c04020132b301f0010d010918070401f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101f00c020401f9030321040201f00f020401fc03091820050102a40a030f2015060102a1030a033405021001ec03030109072d080202b30a171010100601339001026f32a302020187328d020201f72eac039d03022f851a0383030202d90c020e0226060233b20103019d32970c0201ac050002b0070302024906015b34aa10030234aa010402b7010402a4070903025b34b0020308010334b10104018901b532fa030402be010840040110010308023e030110010308043c030101e5020809073006012d32ab01f8010605032d32ab01f8030421060201ff03020c040301ff060b10040201f807140d040231f302b007070a0e022f080131d101f80721012e060102b007071107042d070134e301032d34b8020333e0010310010334b1010402be010402ba010402ab09020308200202021e2001a90400,405) else (0x31ca300709040102060801b1040001f00f03020438060101f10608050537060101f00f03021c05025b32b301f1020c050402aa010732b301f1020b0109060301f00f0306040301f00f020501f10e05030401ff03020418050201f00f050517050201f00f03091505020105040503060a0e0802060809010f0820070101f00f03061b0502030309090c0c03070232b301f00e010919060301ff05040118050301f00f090316021d07017601f0060903061f070201f00f0a1806050201f00f0c18041906010309030903090c0c1409010503050410080f07020c09070c080503030c091305030c110801030c0903090c140c01b009000e0240030110010302083803011001030220020208182003013001023e021003010c0101010501050c01092609090101ff050108040301fe010504053a060240010302080803013e0102301002020e0201af030001f00e010938050101f00e0121040201f00f020401fe01091820050133ab040f03016f32c30c030101c03e0105040801ae07006f32d202010c0440030101fc03031504024e0201fc0104140602100103040838030101f00f030618230601100103042002020818200301401001ad0300,441))) else (if page<85 then (0x1010020201f80705130a20060102130a061d050101fb04030e27050201ff05011b1d050202041805011a060232ab01ff070a0709060301e404180504050302b7070a070702170a0801083802023e0208030101fe0105011b20060201fe01061c021d060201fe01051c0719060201fe0105012a110602010204110d1a0307080101c1030408090c200702210401fb041805041705050a014001030204020232a701fc01020605013501040a014c0401fb030b0a2d030801400102080202012501f801060502013908020501050c070320060101b70a0003b1010101f503070e33050101f806011130050101ff081029040101f8060121040201f807020401fe0111102005010801f60105020a080d1b0801b60b004201014001012501f8070315072707010a010140080201380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002be041d02010901b2070002c950020110023e030102023c03011008020202060202040438030110200202021e0202041c02020818200301018731ca0203103010030140020e030102020c03010201fc01020403053302010a0b01019d31e030070901b10600,437) else (if page<86 then (0x1fc03040d111f060201fc01022107190101bb08004e0201fc01040d3207016d01fc03030301fc020121040201f903031e032006015101f905030216070306080f0b0101f9060a1719050201ce02110e02170707014f02b5070810021e0201ba09003c0101020e300301021e0202101020030103030903020418170801380802010401b902002501f8070302020139080101f80703020c050201f807060b30050101f107050c040401a907020601ac04070a070722070101f80703021c05022d2f2d31cf01f807060431d101072501f8010611050301f80705030401ff03020c040301e10106070a050331d101f8070a07100602042501f8030601e1010601c1010601a90702055b31cf01f80106110e0703019907070a07070220080101f807050c11050202b007070a10011f070102b007110707041e070101f807031e031d060102b0071f0202021c070101f80703022b050202b007030411050301f107070c05050301f80714041805020b02a507030418060302b70302020a0e11070202b00705021a0f060201e331cf01f807180a0e070202a5071f04020b110701328801c10106030513200601b80a000602400301080103021030030102a4021303022501f8030411042d070132ab01f80711040332ab01f807070a10060201f906051309050202b0010631d101f807110e0221070108010302202001b70400,509) else (0x1fc030315091b060101fb04031e040201fb04111004025b31cf01f906110504042501ff08090e0217080131cd01ff040d0b0b15070101ff0301180c14060101ff04081014050201fc030c1c080c060101ff0819030c0801c10700038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c02021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a080102070505041107011101be0a0004023e0301380101020e300301021e2003013c010201ff09180b04050140020201bd040001fc0303060830060101fc0303090c050201fc03030e0729060101fc03030618050201fc0309030401ff03060810050201fc030c0c09050201ff040d0b0520060101fc030319040301ff0301180c19060102a1030b010b050b0218090101fc0318090f1106011401eb0a0a0d03110c080130bf02b102031306071c0201bc0a00338301012f850390020102024003010401030220020201fc03110b0620060102f520080e04013c01023e02040301040201bb0300,461))))) else (if page<93 then (if page<90 then (if page<88 then (0x80102022002012001020801020210020110100202100802021e01030e02080301100404030110100202100e020218010308080202180103080602030101e01002043201c607210208060101c7090001b001e0100e01050401c608001001020801020420020120010208010204100201181b02d129040201d31008080c050110100202100802021c01030c0408030101e00711030201e01008070401200103100206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c504007e01e0100c030306070101e0010f01070705070101e0100807030201c4070002023c0301020602020404380301020e0202040c02020808300301021e0202041c020208180202101020030101ff03011d040201ff040d030301fc030908101b01c10700,320) else (if page<89 then (0x41c020210100202100103040c04030101f00f05040118060220010310020201cd0400181b02cc02310501181b02d12e040101f00c03041d050101f00c030918050101e01c0303060801cc070020010204010202100201101004030101f00c030301101002020c0103020202030101f00e020201fc020101cb04002d34a8020301e333ce10030234aa010402b7070903025b01042d34b0020332fe010308010302be010820040110010308021e030110010308041c030101ff030510180501101002021808020233d001045b33ce1f030302b70718030333e8070110040120010308020e030120010308040c03011b02cc020c200502081802021b02d119030310100202100103080808030120010310020603012001031004020202020401c9040001f008020506020703021c060101e018050211050101e0180703020c060101e0100f03020401c8070001f80601300401102001c70300,344) else (0x1c010218080202040402010201d5020002b0010502a504031110050133ca1e020302a20d11020b050102b11805060401349c01022d33f1020234c6010333ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c0301100802020206020204041803011b02d1091010050103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f0302041801d007000e0220030110010302081803011e0210030120010302040c03012001030208080301021e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c04200301100103040818030101fc03030910140601101002021c0410030101fc030309150f060120010304020e030133e804070904012001030408020202a103180904030801cd0800,331))) else (if page<91 then (0x40c0202080810030101f8060111070501021e0201df040001fe0105040810060131cb01fe010501080d0601de090004021e030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090001e133ec020131a901022f85010201892eef0202432eac02f0030102022003011801011c01021e020403011e01021c040202020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c1003010818080301200206030120040202020204030133d018020302a40711070101d9060001f807030e1005015201ff050c010f060101e1030301110c0401d8080006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d7030001f806010e13050101f806011110050133cc1c04070401040f0c0404015b33ca1c04040301d60700080102042002011e0101101002011c040803010601d50200,373) else (if page<92 then (0x404080301121ac60203121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed040008020e03010804020202020c03015b34aa02032d34a8020301e333ce02030808020202b7070108040110020603011004020202020401e9040006021003010c01010801020e020803010e010208080202060201e70300080102041002010e01010801020c040803010c010208080202040402010201e5020034a40d01020b050134e601025b01032d34bd02025b01032d34bb020201e333e102023389010234b101032d029132fa030302be010302ba010302b7010302b3010302af010302ab0c0201e4040002021c0301020602020404180301020e0202040c020208081001e104001c02ea020101ff030204081001e0070002041c03010208020204041803010390010202101001df0400,312) else (0x1fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d0200029001010288010102840289020002020401f90400020404030102060201f7040004020603010404020108020201f5040035b501013589010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f302002d01b633d501f2040002020c03010206020204040801f1040002040c030102080801ef0400,294)))) else (if page<96 then (if page<94 then (0x1c6010101c1010101be02c7020001d0010101cc010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001d5010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101f1010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe029b0200,280) else (if page<95 then (0x19702ed020001af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca02c70200,280) else (0x1a4010101a00101019c01010197010101940101018f038d020001a8010101a4010101a00101019c01010197010101930389020001930101018f010101870381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c02ed0200,278))) else (if page<98 then (if page<97 then (0x7b01017801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a010101910101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f0200,263) else (0x4701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015303d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015901015601015203cb02006701016401016001015c01015701015303c902006901015e01015901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501015e03bf02007a01017501017101016e01016901016603b70200018003b10200,219)) else (if page<99 then (0x2901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501012e03ef02004301013f01013c01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005101014901014501014101013e03df02005301014b03dd0200,216) else (0x2b37ab02002b36ff02002b36fd02002d36fb02002b36cf02005b36cd0200018701015901012b36a30200018701012b36a102002b35f702002b35f50200018d35f202005901012b35c902002d01b602015901012b35c702002b359d02002b359b0200029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f902002b32f702002d32c902002b2ff10200152df702001804e702003504ca02002f01012701012301011b048102003101012d03ff0200,232)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851).symm
def seedValue (i : Nat) : Nat := bankIn (if i<6387 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<6387, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨1245,0xd36099c46011907f82dc13a09004001c00b403e01e00ec062028010007c032016,69,0x59d19d61b5c36a0c781bca23e46560c3b1dfe0ef0ac8824619ce47c48f8039829ec4740a6294a22cb6538826e941e2da43f38c1b18350fb852609ff893011f062ecc5197342fc85f00b9a972a2e6e5ed0b9b18e431d84928167008c003439c8248093315224e80ae48e8c31e45ce884b84780836632cc6698d41e6854d42dc8e76⟩,
⟨1245,0x34d811907f82dc13a09004001c007c03c01d80dc062028010007c032016,33,0x121729c452887ce9431223e52609ff93dc30a260e826e9535212e287479a0490126651e023c041b31966334c6a0a91274057242dc8e8c31e45ce826d8943⟩,
⟨1245,0xd3604641fe09002080c403e019,38,0xf7056909c813744a187a000361630baa97682e6823f023c0a91084618ac05c17422e6a006874618f22e741184234045911fc243823807010b70106cc6598cd31a849285c285b9⟩,
⟨1952,0x69b040a0b602080f807602e014007c032016,10,0x2b481ee128613a84cd001b00341630baa9768⟩,
⟨2012,0x6eab64210007e83e81e40f107403981780b805802a414c072,5,0x159631705b60a190ea2⟩,
⟨2296,0xd36099c2320bc05802a414c09004001fc0e006702d00f807603801b807c032016,44,0x17ca45f4b8807dc179c3b540988a2f19d63bd43418ac22b901e243c6078a0f1a3bfc273011013f4390471f801a1f6a3cd02dc97ea2ed05cd0bc317372fb45ce092504900836632cc6698d41d1863c8b9d1478⟩,
⟨2296,0x1a6c08c82f016e0b0054824010007f03800f807803b01c00dc05c028010007c032016,23,0x12a068a015619d638244f38ea609cc07b847c04db143a250c00d80fc00345cd4baa97682e68425c79a0e76⟩,
⟨1059,0x69b023209002080c403e019,46,0x4420ab90bf017ec26b0686084437a84cd88f80f403c1826e8423274018ac7460461017011a022c847811fc23f04870470126600682c60b850b7263c8b9d17ea2e905f14b9a17422e6a492820d98cb0e0216e0c6698d4⟩,
⟨1245,0x42807301e00e0048014,3,0x12ac4a68ea5⟩,
⟨2296,0x69b049414008c81f40ea06d026011408203a018007c02200f,13,0xdea0188266c5c783bb1a2e39ec00d177a2e6a5ca8b9b8ba6⟩,
⟨2352,0x14008c82dc0fa070037019c0a204e026011408203801b80cc060020,11,0x1dac5c60b9517841a844a38784128a5ce4bd01737⟩,
⟨2182,0x1a6c1250500232070036814409c04502080f007403801800b804802000f805002200f,21,0xdea2a4a2d7c49808860d2c0eec25784ab11f030fcbe297c02e6a2e6870484dd2e705cd05d30e76⟩,
⟨2182,0xd360928280119036814409c04502080f007403801800b804802000f805002200f,6,0x4cd83bb1bd433902438886⟩,
⟨1059,0x69b0280119048010403e019,29,0x886048a0928011003b06ba0258438015110d221bc2b3842301f816305c285b92e6c5ca8b9b87010b700b3820d98cb319a6350046001a⟩,
⟨1383,0x280119036814408a04101e00e006002000f0044010005,17,0xce40d3c21841e6886903aa09145cd0ba60140006cb9097342f805cd4b951737⟩,
⟨2182,0xd36050023209003881b40a204101e00e8060019,21,0x3e1336163c6f50ce4090e2e142dc97212e685ca8b9b87010b700b3820d98cb319a6350046001a⟩,
⟨1383,0xd360500232090036814408203c01d00c0048019,57,0x10a02a4a3a2430893c71bd42db07860f060d421a78a3314780d2c00f804404af1c4838a844e08611d18221842a1394012e025831580200074159c79a00fc0b182e142dc98f22e745c84b9a17c02e6a5d78b95173724941c042dc02ce0836632cc66808c0034198821198d4⟩,
⟨2182,0x4001f20f106082f81780b805b82a4140087,6,0xa38908c315861389ee1466⟩,
⟨2296,0x3753a6c08c83c413e081030011008203a01b8090032011,40,0x21122dcca2e8f0616da3b544431851309c4f70a3307db024c21509ca13a0012c18ac010003a1e686334c6a00fc2e6a63c8b9d175e2e6e1240167008c00343c306ed93c42a4a37a85c285b9⟩,
⟨2352,0x6f5b753b21d3603c41820bc05c02dc1520a004f8238102041,18,0x5b9920d28ba3c18c118b6d30a26138c260ed527b82218c790f0c20703cd09e21466⟩,
⟨2296,0xdd4e9b02320f104081b00c004101d00dc0600240100078032011,37,0x5e40c1c0d2c1a1062b272824c03ed94cd024c228c1ed836a048a028047c15251bd4376cc6680fc170a16e4b9d173b2e685d08b9a975e2e545cdc24802ce0118006833118d4⟩,
⟨4046,0x1a6c0a004641e209004081840a204101e00c0048019,47,0x99c15007db110c4e50ab815250c56566876a93c82d8c029877f8b5e19ba33483508f34170a63c8b9d17422e6a5d78b9b924a0e0216e024802ce0836632cc66808c0cc4108cc6a04dd2e70163007e001a1e182b142dc8e76⟩,
⟨1383,0x1a6c0a004641e2090040814408203c01d00c0048019,15,0x266c47c0dea1f9c2e142dc924a0836632c38085b8319a63502118567⟩,
⟨2296,0x69b02320a803a81c808203a0180090032008,9,0xe26054002203ed808c00345d78b9b8e76⟩,
⟨1383,0xd3605002320f1048014408203c01d00c0048019,57,0x108d12f025f4c1b98a43082608cc26984e30984f70443109728cc23e09d0062b014c4ef866995c3207054a06f516c6095e26684cd803e159c163c2b38fb51e682e142dc97212e685d08b9a972a2e6e1c042dc02ce0836632cc66808c0cc4108cc6a04dd2e70163007e001a⟩,
⟨62,0x69b0280119048014408203c01d00c0048019,61,0x137826b054983ef946e1d8e423084493d52b345c507830eff1daa2d9c5b30f0c0fb61b1034f13c401b000f89df152513362c946f50ddb08fa121c73405671e682e142dc97212e685ca8b9b98ec31e45ce892507010b701240167041b3196633404606620846635026e97380b1803f000d0e76⟩,
⟨216,0x4401fe0f907a03841820b7054828013e08702800c0040011,6,0xa37043d21124f547da93c7⟩,
⟨216,0x1a6c0a0046415209003901c40a004101e00e8060019,51,0x3a86af8c150b242c9406c15252e283c1877f8dea1daa2d9c5b30b5d0d883a7479a0b852e685e18c7618f22e7449282480662084601082dc973601401a781e68854012c0940129172a2e6e0b38046001a0836632c38085b8319a63502c60e76⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨652,0x69b028011907083041520a004802040e006102080f80700300100078038008,32,0x2ab05a30c28936427ca184414613c72e283c187448ed51dfe2d805af06a12e545cdc92504900836632c331062b319a6350786147828cc3a30c79173a⟩,
⟨62,0x34d814008c824008203c01d00c0048019,48,0x1bd40a30b63152512603a3006c14780fb60a3c34f13a007940f343158854012a02581ed825004a4010801f0b850b725cd8c79173a2ebc5ca8b9b924a0e0216e024802ce0836632cc66808c0cc4108cc6a04dd2e70163007e001a⟩,
⟨216,0xd36099828011906082a412008103801040700300100078038008,10,0x1460ac5272818acc66866231a85b186f50b85⟩,
⟨652,0xd36099828011906082a412007002080f0076038018008003c008,42,0xa4c10a021123c189ee099a14f42b38349069e01b0570c7460f3431e45ce8925049027404e50315809503aa006cb9097342e545cdc20d98cb0034633433118d428f01e6042598d8113021bcb630b85⟩,
⟨652,0x69b04cc14008c830415209002080f0076038018008003c008,46,0x4bc18a430464280c27184c21184f6435710891e0c266853d0ace0d241a785ae828c1bd45b1879a0b852e7449289d013940c5602540ea801b2e425cd0b9517370836632c00d18cd0cc46350a3c07981096636044c086f⟩,
⟨1383,0x1b2108c83041700b705802a413e09d04382040e204101f00ec06401c,19,0x423096f8ed50c3a2d945b38b66170a5cd8c79173a2070425cc2613dc1e184e809e21394⟩,
⟨652,0x34d814008c830415209002080f0076038018008003c008,46,0xa510f731f903e744980e8c0ace60dcc2713dc1e184f104a189a90d2454944cd828c0f3051e042598d81e6863c8b9d124a092021bc54893a0272818ac04a81d51130006cb9097342e545cdc20d98cb0034633433118d4⟩,
⟨62,0x1a6c0a0046412004101e00c0048019,33,0x943095607c4713028f0538020c15007db0518226001f001b0b725d54b9a175e2e6e1c042dc02ce0836632cc6698d40118108c26e97380b1803f000d0e76⟩,
⟨1383,0x6eab643a6c0e083c41740b005482200e0048,11,0x2f348938f751e6863c4c76147830a260dcc270e76⟩,
⟨1383,0xdd4ec874d811907883841820be05e02e81600a904f8258100070033812007c027,18,0x3c48f061b1e48347d30f9d0ace608cc2613dc1e6863c8b9d17ea2e6851e09df15c3⟩,
⟨1565,0xdd4ec874d826612504641e20bc05802a413e09604001d40e4070033815809003e01d809c032008,36,0x3172565c8e90398299200a45d10eff1aa235fc6758a881de8507055e0ab61584528878313c1278e159c07e001a2e745cd4bf5173415223af83c6878e1bd4570cb6305b9⟩,
⟨1565,0x34d826608c82c015209f04802000ea072038019c08203e01d80dc04e019,36,0x1dfe0734acd13a00c3a140428e84ed085c28746f5058c170a16e4bb417342e845cd4bc3173724941240167041b31966334c6a008c00343a30c79173a12861e283c6078e⟩,
⟨4046,0x6ea74d811906082f41740b705802a413e07002080e0064024,23,0x42b874498350274457077f8fc80c565668a668b7927400068c6698d41f6a2e14b9a98f22e7440e079a13c4⟩,
⟨5213,0xd3604641cc0c105e02dc15209f04801f40ea0720380104048008,35,0x46346328baa1bca02f801d16d8039a18ac7511394277c4ffc44315c71d123b5475d001a1f6a3cd0ba1173531d8124020d98cb319a635074618f22e7451e075f13c4⟩,
⟨6387,0x11905b82000f8075032010407c03c01b809004001d00c8058022005,19,0x3d02d08d0319d62e841a5803a014c0254b9a17422e6a0b3804604dd2e70163007e0e76⟩,
⟨1383,0x34d811905802a413e09004001c008203e01e00ec06e02e014009c048019,52,0xb24159c2d605991abe03d076a8886272818acc7995c81dfe51747e713c420701434a92861d1c82388c0f70f34003616e4baa973424941c042dc0490059c106cc6598cd31a8023026e97381d1863c8b9d1478152212a04a180fc00341630b9a8e76⟩,
⟨1565,0xd90e9b0232100078830417c0bc05b82a41400750390104062028,22,0xb668e412e0e1ef87048910306e38b4c28984e30983b549ee088631a83cd0b9a18f22e7424cca3c0e76⟩,
⟨1982,0x69b02320fd07882f016e09f03a81c80820310120080032011,33,0xe20214c2e9c6c4803a014c39d031594981d444e509ff861d2b903cd0c6698d401f863c8b9d17422e6a1240167008c003424cc22c947808f04f102dc8e76⟩,
⟨1982,0xd3604641780b704f824008203c01b80c4048019,32,0x1c82517407b8eff0f7c16e492507010b700b3804604dd2e7011e0230845e1d1811c0c79173a0950250c234041b31966334c6a00fc00341630b9a8e76⟩,
⟨188,0x3753a6c08c84001600a905001f40ee07503901c00c203c01c00dc05c02c0100078032011,24,0x30a21844c578f062ada27e87448ed5017803dc75d18d401f800682dc98f22e745d08b9a849028f03af87600e76⟩,
⟨5213,0xdeb6ea764210007a03041780b805802a414009f03b81c00ce037,12,0x30a24f70c5793c72ada3c187448ed513f427e4c790ec0⟩,
⟨188,0x69b02320bc0480104078037018809003c019,73,0x11ca0c1c60882e018af27642a0cab683980c5633ac68d0e891daa008001d0d141c5a2e9c704945d1dfe02f0ae193be1d8014046f516c60ec813a8a9287be170a5da0be8173424941c042dc0490059c023026e973808bc3a30c79173a28f03af8254094301f800682c617350ace1184234045908f023f848705b908e0106cc6598cd12661988c6a0e76⟩,
⟨188,0x34d81190480104078037018809003c019,27,0x37a80e695251dfe3f38acd13a00178250c00d058c170a16e4b9d17422e6a4928331093308e011e054884680836632cc6698d4⟩,
⟨1258,0x6ea7643a6c08c84001e20ba05b82a414009f038010407803201880a0048019,12,0xc3a3f38254173509ba5ce02c600fc003424cc9e205b9⟩,
⟨62,0xd36050023209002080f0048019,45,0xeff039a56689d013dc309861044c1094f09d4570c9df1097278840e06f516c61334266c05e0a9128f03a30234045908f011c0499803e00343cd05c285b931e45ce8ba117352494124020d98cb319a198821198d4⟩,
⟨188,0x1ba9cd104641820bd030808002800c,6,0x315834d27405ce8ba11735⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨188,0x3753b21d3604641e20ba05b827c0820360188094040019,28,0xf485c1cc27091025b84f7005e15c3277c37a8b63099b319a635007e0b8531e45ce804f14780fb6054000d093320703cd09e205b9⟩,
⟨1258,0x1baad36040017c0bc05b828012006102080c404a019,29,0x26c1d8016b04880ed530a222189ee0f3401f81c042dc0490059c02303b014780fb6054000d0933121c16e474604700836632cc6698d4⟩,
⟨1383,0x1b2108c84041e20c103080e006e019,6,0x76a85ac2b8e2680c79173a⟩,
⟨1258,0x69b02320bc05b827c12006102080c404a019,53,0x5941d443b5473a15471c404298c568d89307060d477f80a6211a0734315949827284ffc27505671e6803f02c617422e6a5f68b9c076102ac51e03ed8150003424cc9e205b901782a442340e8c08e063c8b9d04900836632c38085b8319a63509250e76⟩,
⟨1565,0x6c874d811907882f016e0b0050827c10006002080dc04a019,32,0x260a2864a5016e41daa0554c1d1836306a38806af908d1bc21648a4c139416f64ef89ff8f340b7016e4c79173a2fb45ce03b0815628f01f6c0a8001a⟩,
⟨1982,0x1baad90e9b03820f106082f81780b70500104062025,16,0x29305c1ca000910306e6144c2718d40ec251e049990970fb6054000d0f34⟩,
⟨188,0x34d811905e02dc13e09002080c404a019,33,0x5921abe570c4d013dc0f7c18742750f340b1851e03ed8150003424cc48713c40b7202f054884681d1811c0c79173a0920106cc6587010b706334c6a124a⟩,
⟨1258,0x6ea74d811906082f40e806402080f007003201880b0040011,20,0x154221842fd80be026c3bfc315959a27400068c6698d42e745d08bf217c02e6a11c04870468⟩,
⟨1565,0x1a6c13304641780b004e024010007002080dc04a019,51,0x63886328e742b703880c5d90a622f23a2476a89df0c88353c6c48eff069604ec05301cd0c563ed479a00fc2e725d08b9a924a0e0216e0248041b31966334c6a07600ec2055804f14780fb6054000d0dea2b865b185c28e8c31e45ce82dc8e76⟩,
⟨1982,0x1baad90e9b02000fd07883a01b80c105e02e81600a004f8274098025,22,0x9cd94c3294431949e098e227b839d0c278e20307060d8853108d1e681d840ab14780fb6054000d0e76⟩,
⟨2182,0x11907482a41000740380184070019,8,0xb5829287448e5b31e45ce8bed1738⟩,
⟨1982,0x69b04cc24a08c83f41e20e806082f01740b004e82000fe07001f00dc05c0250100078022008,40,0x1c1227e85608abc07a835fc0ef8374048c0dbc2410c8e0f7c21909d90f05003663c8b9d17ea2e425cd0bc897c02e6a5ca8b9b849002ac054404f0153003437a89df066231a8570cb630e76⟩,
⟨188,0x1a6c08c824008203c018809403c019,59,0x174830705c0151024e877f87be1e0c1844c279838211a2218326861d2b864ef86f516c61334549405e04ea15223a30230846811fc243823809331e6816305c285b92e6c63c8b9d173b2e68492838085b8059c106cc6598cd01181988c6a07600ec21d680ab015128f01f6c0a8001a⟩,
⟨216,0x1a6c0a004641820bc054827412008e04081c0082038018008003c008,16,0x2a4a24c006c13940c9a4928248041b3196633433118d428f03a30c79173a⟩,
⟨1258,0x24a08c81d007803a01c00c804001e00e8050018005,8,0xbc818381a581362e765cd0ba11735⟩,
⟨62,0x69b02801190480104078019,62,0x6da103827aa4f1c9d915251e0c3bfc6f50b25049c2d9c5b304871d3a03609ca062b09d43c3034f14cd079a228c67383db05180754125824501781f6c0a8009e0eb41d8001f0f34003603f02c60b850b725c84b9a172a2e6e63b0c79173a24941c042dc02ce0836632cc66808c0034198821198d4⟩,
⟨188,0x2320fd06082e015209f04e826011c087038814409c0410100044018008,39,0x420484a14882ce4377473a13d027a42f90b82970a1b6830ec6550cac212e4f1081c0da82a4a4ec8ae28dea164a093824184871d3a2e14b95173731c863b0c79173a09204e506738e76⟩,
⟨216,0x1baad90e9b02000f106082f016e0ae054827c13a08e,20,0x28ae50c8a4c14a225be4d8c9b21204306e608cc27184c27b8425c9e210381e684e50a3c1466⟩,
⟨652,0x1a6c08003a01820be05e02c015c0a904f827412c08e,13,0x14a228384d8c8469204306e608cc27184c27b83cd09ca1478⟩,
⟨188,0x1a6c08c83f41780a904f827412008003a010407c03201800bc03200c,48,0x314060dca7b108d29925070a5113c60518221828e8dea09c82668a9280d82b90519874600bc19ce0f281ed824b048a092879a058c170a16e4c79173a2ed05cd0b9517370e0216e024802ce0836632cc6698d4011800684519478⟩,
⟨1258,0x6c874d811907e83c41780a904f827411808003a01c008203e01900bc03200f,29,0x183723a24234a64941c29444f1814608860a3a37a8272099a2a4a03601e503db1e6816305c298f22e745da0b9a08a328f05198ae405b9⟩,
⟨1565,0x1a6c13304641fa0f106802f015c0a904f827411808003a01c0082019,19,0x6078c2691ca27b84d8c9e314a223aa22189d90dea2d8c16305c2939428f05198ae405b9⟩,
⟨216,0x1a6c08c83f41780a904f827412008003a01c008203e01900c005e019,37,0x11272e0e60dc7b89851309c3e749ee00d82788549430e8ce7014a13a8ae414661d18006879a05b931e45ce8b9517370e0216e0248041b31966334c6a08a3272851e01cc00bc⟩,
⟨1258,0x36441c108003f417c0bc05c02dc14c09f04e826012c08c0388144082011,18,0x9e812de26c837648e691ca27642c9423e848719ce4e5074e984c303c6134c459850⟩,
⟨1258,0xd3604642000fd05f02f016e0b0054827c13a08c04001c40820300178080032011,25,0xe5b11bc0a301e703db04a413a884b90381e6816e0be6172a2e6e63b0c79173a059c023000d08a327b84e50a3c05b9⟩,
⟨1258,0x69b023210007e82f81780b0054827c13a08c04001c40820300178080032011,28,0x11bc396c1e7108d04a44b2424391c71bd45b18a9284ea303c60dcc26984e27b83cd05c285b92f985ca8b9b82ce011800689ca1478⟩,
⟨1565,0x8c82000f8071028013006002f0160080022008,11,0x389043108e211bc0f3812917c02e6a5f30b951737⟩,
⟨1258,0x1ba9d3604642000fd06e02f81780b7054827c13a08c04001c40820300178080032011,22,0x783089b1b1e561c77a108026a4608cc0e91ca2a2e4d8c3ef84ea1e682e142dc973a2fd45cd09ca084b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨188,0x1a6c08c82f015209f04e824010007c03a010407c03201800bc058019,31,0x13a8ae293c4276454945928dea08fa121c30e8e9d01b0025c1cc00bc170a16e4c7618f20e0216e0167041b31966334c6a008c00343bfc925173a⟩,
⟨62,0x34d814008c8240082019,71,0x2608c219517247e5288a5c13dc2a5e3a3076a8487101c4ec8ae293c4207054a06f516c6014a26684cd83ca0f20396c21c828f01101f6c05e1394114618ac77f832111f82aa0552863e10e02a9c5570aac0eb8253053b003e0cc4108c16704900e02106c9250f3401180068c6598cd31a816e02c60b850b725cd4c79173a2ebc5ca8b9b8e76⟩,
⟨188,0x1a6c07e83c41d00e106082f81700ae04f827412c091,14,0x902136330465288c2614c927b84a2c942926227403f0879a15c5⟩,
⟨188,0x69b02320fd054027c13a091038010407a019,56,0x3fe4318aa796db2c343e80b8a0e301cd2396076b829a1cce39b015f8e6801782038ae293c4207054a06f516c61334266c3c80e5b024c228c1478088064223f053b001b0b7016305c285b92e6a5d78b9b98df31c863b0c79173a02a00b443ed808c00343f0879a0e76⟩,
⟨216,0x69b02320a802080f005e019,17,0x4af11f004983f308982e6a5d78b9b82d1011813740a807db2e70163007e001a⟩,
⟨1059,0x1a6c08c84001e00e106e03041500a004f82440fc07803801a4082008,20,0x27d455889ea961a2ae03c1872c0e571dae63bc7338e6c057e637cc7218ec31e45ce872d8e76⟩,
⟨1059,0x69b028011907e82a013e09d0380104060019,73,0xee226c84f18308959423944f70c2818b7303c62c096812cb3014601cc030fb61f764a68942842314e02d8034f072e276457146f516c607301e083c28943004012ac4150ba51c4c07c4150028f0538020cc6a0f34003616e05c297352eaa5f74b9a175e2e6e193493113a00b720b4404606891e0a13740a807db2e70163007e001a01b002f001f0e76⟩,
⟨1258,0x34d821410484001e20e105c02c013e09d04881a40ca03c01d80e0052019,21,0x185027b860289e20fbb13340e604a1802009562e947130f3401f849889d005b902a00b44046001a⟩,
⟨1258,0x1baad36085041220508003f41e20e105c02c013e09d04881e00d203c01d80e0052019,28,0x2ac84580b0d0be431bc5c50b6b0ed71c8239cc7048e2209d43ed479a1262102a13740a800fc0034538c72d929a274016e49d90e76⟩,
⟨1258,0x3755a6c10a084441220508003f41e20e104f827412207803480f807803b01c00c4052019,31,0x2e9c70e8e3a09500088739876412860e6076b899a1f6c55c0a9412cb09d41dcc79a00fc2ed049889d005b902a00b44046001a12664ec894d0e76⟩,
⟨1982,0x1a6c108882440a0dc06802e416009d04881c80d003c01d80e0052019,22,0x5d384a81c1200884a182a3073026687db152825963cd007e175e24c44e802dc815005a2023000d0e76⟩,
⟨2182,0xd36082424c10007e83c41c20b8058027c13a091032810407803b01700a404e019,39,0x3b8877a13640c2256508e51850316e6078c58180a300e60187dd839800402e9c75f04a8128607c471198d41e68006c07e058c170a193493113a00b720540168808c00341a2454893b2⟩,
⟨1258,0x6eab4d826610a084441220508003f41e209f04e824408203c01880b8052019,49,0x16892a9056449048ffc122062dcc52182330a26134c2613dc278840e04cd02a31c82382444307be00ac13a894d18d42eaa5d7893113a005a202307e10f3409ba05402c600fc003424cc47f07f227645b184070dea170a16e42dc0e76⟩,
⟨1982,0x8003f41f20f2070830416e0b004f8274122087,15,0x5a64a970ffd316e62b0c11984d309c61309ee13c424c44e809d91570⟩,
⟨2182,0x24a11088301fa0f906e030414009d04600f8076032,8,0xb843bd030715c2239462dcc0f13a0⟩,
⟨2296,0xda66a6b4d824a10605201fa0f907082c013a09104702300c203e01d80c8052019,14,0x2cc005b17c847047df1807110c3cd093105b905a2023000d13b2⟩,
⟨188,0x1a6c13304642000fd054027c13a0910380104062019,48,0x1a062e9c5d10022073023e0254094313341ef87348ed731bc399c7360e90057e13a84070dea2d8c16e007e058c170a5cd0b9a97382e6c63c8b9d17862e6e0540168808c00343f0879a0f0501b002f049988fe0b721fc83ed8e76⟩,
⟨188,0xd3604642000fd054027c13a0910380104062019,39,0x3bd49d605c225bc1838b480a8a24083f007fe8910301462dcc11985130a06134c2613dc278840e0a9409432a4a266c05e18d831a82e14b9b126227403f0879a093311fc16e43f907db⟩,
⟨188,0x34d814008c83f415009f04e81c0082019,17,0x80e1dae37a47360e682b8a5728ae400bc084616e02dc98f22e7400f83ed8e76⟩,
⟨1059,0xd3604641c007902080c4052019,19,0x16486af880e01ea3cd02dc00fc00345cd0b9c090e11f8252c3f9099b2d8c2e142dc8e76⟩,
⟨1258,0x6ea82020e006081e00e0060,4,0x1b28378cc760e76⟩,
⟨1059,0x34d811908083f01c007002080c4052019,40,0x15102b0871c0e3a05463c1807b95c91dfe39b076d0ed7039613a8211899b2d8c2e14c79173a2fd45cd0baf173705a2023048708fe0fc61f983f904dd11f816e40a817380b1803f000d0e76⟩,
⟨1059,0x1a6c08c84041f80a80380104062019,32,0xf1e29506f50eba101c3bfc02b0ed731de20fc7338e6c057e570cae204230b7016305c298f22e745d78b9b97da2e700b443ed808c003424382dc8e76⟩,
⟨1258,0x69b023207902080c4052019,26,0x7168e0909500a904a1899b1bd420382dc0b852e685cd4baf173705a202303f904dd11f816e40a817380b1803f000d0e76⟩,
⟨1982,0xdd569b041210007082a013e09d04881e00e40700300104062019,50,0x94596f31daa39a0a0d942f254e39d09640ea225bc2864b838a8a1ff83ff4488180a30466144c28184d309c613075f13dc09504f1081c09432a4a266c6f50ddb31b0635079a00fc0b182e1493113a002a0006849988fc0b721fc83ed8e76⟩,
⟨2296,0x2320b603380f807003701900a4048008,8,0xec838e83ba02a32ed05cd0baf1737⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨4046,0xd3604642000fc07082c015009103c01d40e006101f00f007003701700b0038019,50,0x77d0f862c34016cb738eda1cd83e804f38be400c413b41bd98de0b40140401016db1d482788c7698ef174e38987180eff1c1203dc47c0a1d1e685ce8bb417342e3a5cd4bc31737091e0b4404604dd02a01f6cb9c00fc003438184a70e76⟩,
⟨4391,0x1a6c08c84001f80e105802a013e09d04881e00ea07003080f807803b01c00b8058019,41,0x2007302ea88e692b12590380870012de15143ff07e00ffd30146078c119850309a6138c2613dc278840e0a94099a1f9c3af8c6c00fc2e6a193493113a00b72054016887db011800687e10f34⟩,
⟨4828,0x1a6c080030416009f04e8244076033,17,0xa8a130c6028c20985030984f709e210382a5026684a1894f31b03cd093113a0⟩,
⟨4391,0xd3609982320fc054027c13a0910380104062019,21,0x11271bd45b185c288fe0fc61f9827504a825b8108c3f9093311f816e407e058c2e6a05403ed801a⟩,
⟨4391,0x69b02320fc054027c13a0910380104062019,57,0xf0614f2549c77f8ed51cd063a4a1792a7259059b0b480d8f14323b00b838fc01ffa2440c56182330a26138c2613dc278854a0a92899b224e3af825412dc09d4108c3f908fe11f8243849998d401f81630b9a98f22e745fa8b9a1262274016e40a807db00343f0879a0e76⟩,
⟨4828,0x8c81d40d204101800a4048008,4,0x54038987528e76⟩,
⟨5213,0x1a6c0a004641f80b005402800e407002080dc060019,63,0x50f8c050bc12dd85ba47dd04fa1c6c39b077d005b1db42788c7698ef16c0362c6ab0eff0d3c1a843970dea2d8c1e0c28387820f0a12ac190812631a83cd02dc0b850b725ce8b9c17392f0c00f814e0e5b0f200a3c2c612dc10540e600100ba50540020cbaf173702a00b443ed808c01f80068b9a8e76⟩,
⟨5422,0xd36050023210005802a013e09d03901c0082019,48,0x13125520c208eda30983bfc9ee06a10e5c1df49e210382a5037a80f8899a13365174c6a0f34003616e05c2973a2eaa5cd093113a00b720a703c8028f0b1838c041502a005a205400419127017800f83ed975e2e6e023000d0e76⟩,
⟨6387,0x1a6c0a004641f80b103a01c00ca041018009c048019,25,0x6a10e5c37a83c10785095e03e05538eff31de39b05489285250663502dc00fc003416305c285b92e745cd401f0e76⟩,
⟨4391,0x34d814008c82a013e09d03901c0082019,31,0x20fc76c15c32b885b184cd952e28ba63cc41502a0170a63c8b9d12620b720a3c2c612dc01065d78b9b9127017800f8168808c02a000683ed8e76⟩,
⟨188,0x1a6c0a0046415009f04e81c0082019,14,0x77f8aa731da137475a1127017803f02c6173a2e7005403ed801a⟩,
⟨4391,0x4641f807302080e0048014,7,0x3bfc55398ed09ba3ad0b9d1738⟩,
⟨693,0x6ea34d814008c83f015009d038010407a019,40,0x1ff05868b0e16c62a923b684cd099b1c6c2f904228e5b28ba0a7015a808811f829d879a0b852ebc5cdc93102d1011863b4c6f0ea4224e05403ed858c01f800689428e6c31de00f82dc8e76⟩,
⟨5213,0xd3605002320fc05802a014007002080c005c019,17,0x1f128ba0a3c14e001b2eaa5cd0baf173705a2023089381500fb6163007e001a⟩,
⟨5422,0xda66c8b535a6c10284a01f20f10608274122072033010407003601880b8052008,24,0x1ff058706af8be412000a44aa496e703e238d87048f3400365d5493113a002a00068942899a2d8c266c5c28e76⟩,
⟨6388,0x4001f20f107283841920b80580274122087,4,0x1ff05868aa916df⟩,
⟨6388,0xdd46c8b4d8218104881425010007c83c415009d04881c808203601880b803e019,35,0x13e8760068209fc0c5848c8bf9102a16605f218f41c44388ca970dea2d8c26684cd98d41e6816305c2926227400b443ed808c003463b4c6f0ea4250a55c02dc8e76⟩,
⟨4046,0x34d811908003f01f20f207883901c20a804e824411807803a81c008203e01e00dc058019,19,0x62b0ab715482a4a6020c030dea1f763f3879a058c170a1934931128501b055c02dc8ebe⟩,
⟨693,0x3751a6c0a004641f80a804e81c0082019,61,0x9192a921694a928de92d8c3f381cc00201c602e9c71b0e09095009d426d894309fa63d076d04ea08461fc83f188fe28ba036015a92851cd863b4c7798e92e242e14b9a17352e725d78b9b98ec31e45ce8931003e274016e4168808c0e1416e033100bc31a8449c0a807db0b1803f000d0e76⟩,
⟨4046,0x11903e81c807803b01c00dc05c02c014807c032005,8,0x4ea03dc27e80fc02a00b440460e76⟩,
⟨6388,0x4182050be02000fa07202e015007c03c01d80b804001f00d0064020006,9,0x94e153c17085410ceb09fc0788ba41721⟩,
⟨6389,0x4cc24a10608142f808003e81c80b203e01e00ec05c02000f8064020006,7,0x179c67585a031e816746a78dea⟩,
⟨6388,0x20c10285f010007d03901840b603e01e00ec05c02000f8064020006,4,0x31e835a82f38d10⟩,
⟨6390,0x11903e81840aa04101d80e0048014,9,0x94a16a812ac6888d172e705f90b9a8aa7⟩,
⟨4046,0x1a6c08c82f014009e03e81c808203101700a4032010,47,0x38245db80f803ba17cc27d039d03c41a0827f0ceb31ec63d0760091931ea37a84cd099b1f9c1fc83f188fe121c006c07e058c170a16e4b9b17392e905c84b9a17e42e6a63b0c79173a02a0006838505b80cc463505538e76⟩,
⟨693,0x1a6c0a004641f80a804e81c0082019,29,0x18f325b85174150028f01063f3806c0aa71dfe0ad489380fc0b185ce8baf1737091e498801f13a00b72054016887db0118006805e0e76⟩,
⟨4046,0x1a6c0a004641500720380104078030010007c038019,56,0x175607dc66486001a54221c0ee85d719ba19b86c5839c03c4250c6f516c60a0e07c4133869e09560360c6a00fc318c2e142dc97382f2e5d20b90973b2efa5f14247803e25b807ac14797552e680a702c6001b05400b440a808152e6a020c3ed975e2e6e023000d0e76⟩,
⟨5213,0x375224a08c83901b80c105b829814009d04b023010e08003b01b80b603e01b008003e00e,17,0x1843303e25b08e5097e0c1c3c181d00ab60d085ce8bf517482e684e806f5099b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨5213,0x6ea74d814008c82a013a0720380104060019,64,0x97231c42ce8ceb28ba25609d904fe0a3a37a8b63039c1334266c1e50294024c0dec1908aa810e029d87e7039800402e944150e3005403cd007e0b852fa05c74b9a848f0c9a498801f05b90e1416e015a92dc01061e400f5828f2eaa5cd014e058c2ebc5cdc168808c02a01f6c00d801a0cc402f0c6a0e76⟩,
⟨5213,0x3753a6c0a0046415009d0380104060019,52,0x27be54d494d0f062d8c2b044cd099b05280498ae4128506422aa073404dd1d503acc756145d319a03f05c297352e7063c8b9d17ea24c400f82dc82b51cb6020c0f5828f2eaa5cd014e058c2ebc5cdc168808c02a01f6c00d801a0cc402f0c6a0e76⟩,
⟨4046,0x1a6c0a0046415009d0380104060019,56,0x203a5b18c058c8e13363ee81bd8398024c4a3c010032110e02f909428ba51c603f38c6f081e1c6c39b014d0eb331c263b4c7798e92e24517414e00831e6803f02c60b852e3a5cd4baf1737091e1934931003e0b72054016887db0118006838505b80cc402f0c6a0e76⟩,
⟨5213,0x36f5b22d3608142500fd07c83c418209d04881c808203801b00c4052008,19,0x538cb6f8e221c4654b89d009330fcc57149d9129a2d8c266c5c28e7331bc63847390e76⟩,
⟨5422,0x6deb4d82050a404a02000fd07883701a00b005402741220720320184070019,23,0x31940d101900b303fd45f2180b2c3a62eca7193b11c44382400d0f3424c44e802dc8e7331bc63847390e76⟩,
⟨5213,0x3755b7ad36082440a14809403f41e20a804e82440e407002080d8062019,46,0x80e980b191c3eec1bd839800402e94416805603e25b6c7118e302a5c5174b880e7331dc3cd000d80fc0b185d54b8e98ec091e1934931015005a2023000d09330fc61f983ed8dea2b8a4ec894d16c613362e142dc8e76⟩,
⟨5422,0x9284180fd07c83c41c20c1058027813a091046021c07c03b,16,0x26f217342f991ca110c62dcc0f1817300e60187dd926227402a44ae293b2⟩,
⟨5213,0xdd569b041820910285202500fd07882a013c09d04881e00e407002080d8062019,25,0x16f0295254bcc289268126447888f1952e1dae517479a1262274024cc47f07f20fb62668ae293b22d8c266c5c285b9⟩,
⟨5422,0x358da6c10884001f20f207082dc15009d0488234062019,24,0x2aa824b4c288be424d006884990c65004447888f183981e6803f093113a002a00b443ed808c003454a02dc98de⟩,
⟨6387,0x1b4cd4d69b032014807082c01400910460184052019,9,0x59817c8016c7dc8fba1e680b44046001a⟩,
⟨2182,0xd3604641fa0a804f027412207002080d8062019,54,0x9bc85cd0be6472844318b7303c605cc03980631e654b87348ed731bc399c7360e90057e51749d915c51bd45b184cd099b170a5cd0b9a973631e45ce8baf17862e6e49889d002d1011824cc47f04ea09ba23f02dc81502e70163007e001a15221fc83ed8e76⟩,
⟨5213,0x69b02320fd07082c013a09a04882300e40700340168032008,18,0x5f218de04fe3a406738fbb1f723ee8c04982023944ec879a18f22e7449889d005b9⟩,
⟨5422,0x6b1b4d8119070034412208003901a00b40570208080032008,13,0x6dd0b402c905f2027f19ce16e0bda173631d863c8b9d18de⟩,
⟨6387,0x6c8832210007e83801ac0c1050027413408c02080dc062019,19,0x16c8480166c14384eac9d793dc23946140c0f180a300e60189d009332a505494b630b85⟩,
⟨4449,0x69b023210007e83901c009d04d024411806802d015c08203701880a4040019,34,0xa9e15492dce458476a96d6054e6384a970fba31e63ed479a18ec31e45ce893102d1011824cc48704ea09ba23f00a817380b1803f000d0d3d2a4a5b185c285b9⟩,
⟨188,0xd3605002320a804e81c0082019,56,0x1dae39b0ae515c822c251741cc002019d62e9c7180d141c4c382430704a809b609d40f1094309fa221826e84ea0fe41f9847f08fc12663f3815a86620e1402f0c6a001b0b7003f02c60b850b725cd4b9c18f22e745d20b909734091e00f80a802d10fb6023000d0e76⟩,
⟨188,0x69b02801190540274082019,67,0x19881d013d51b1e4fa8ab1161a251c4ec878316c61582266c1e50294024c175cae5032115502a943768a7617ca449c26e8d6f1c3663a4150029a2ae020a44188e5b051e020c15f82a602da24ac74e80bc05a205403ed98d4011803f000d058c170a5cd4b9c18f22e745fa8ba4173b2e685d78b9b864d24c400f82dc8e76⟩,
⟨666,0x23c10e01f009c04001f00d0058020006,3,0xf281cd01e2⟩,
⟨693,0x34d8136093047823410e04f01cc0820370140070032010,20,0x1130175c0f7029a09c619d827e86620e14635000d801a0b7016305c285b91ade38fc753094d⟩,
⟨2097,0x1baa0748324152078,5,0xed71ce65218a448e76⟩,
⟨2182,0xdd403a4152078,5,0x16db2928525876d18ed⟩,
⟨4046,0x1b4ed90e9b049411907083381900bc05802a413a09104001e40e40710340160082030,16,0x1fec336884b8dea11bc26684cd8b3f139a3cd0be617372fb45ce0a3c0e76⟩,
⟨4046,0x369db21d3604641c20ce06402a413a09104001e40e40710340104060019,29,0xcba1c1223784670c6918c63fd884b8caa2a4a2f906f505990b583f3879a0b852e685f30b9b98e431d863c8b9d13a028f049dc2dc8e76⟩,
⟨4449,0xc883c81d00b805802a4110087,4,0x1eee60dcc059808⟩,
⟨5213,0x1b7cd9086a01d00b805802a4122087,3,0x5b608561012⟩,
⟨5422,0x1a6c11884001d00dc06082a413a091,15,0x4a8896493760f92423493a18513074608879a12622740212ca3c1277⟩,
⟨6387,0xd3608c03500fd07403841780b0054828013a091,12,0x295248047e514bd1eee423488f927428f03e7c79a13b2⟩,
⟨6388,0x3f819c08003f41b80bf05e02ec14009d,5,0x12d02b284a88ac11376⟩,
⟨6389,0xd3608904422050fe07e82000fd06e02fc13a09a0488104050019,38,0x2eb07a003c435d827e8ee20cc41c2877a099a29b64f0445195942328464096811e225444728c6a001b00343ed479a05b8170a5d20b90973b091e193456718f4303c4e8093105b9⟩,
⟨6391,0xd3609283f819a0c804001fa0dc06082e816009d04d8254122088,10,0x9b6068927121968aca11e825a0635079a13a0⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨6387,0x34d820507e83a01c20a904e8244082019,48,0x3c413f4331070a13344f044519194232047888e398f70c1c63d4c7a0ace0f92613cc05181e302e60dcc1c1839306c60d4c7998bb316a54b89d915c531a8006c00d0fb50b702e14ba41721091e49889d0084b24ee16e47cf8f34⟩,
⟨6389,0xd36089044211e08702fc1740ac0208068032010,17,0x1e209fa1988385099a2782228c8ca119031a8006c00d0fb51e6816e02dc8ace⟩,
⟨6391,0x69b023c10e08003f01d00e106e02e815209d04d8244082019,60,0x2ac837ecb4493d91bd4261c4cd099b09fa5a38b6e839a26da58d496812ca1f943f1c1ed85640d124a508e310d50cb43ee88e80ff723c45070c7a860e31a82e142478f9f1e686260c5498af2a5c60dcc209817306a6078c1b180a30722b383e4984f307049d093b94782740212c93105b9⟩,
⟨1952,0x69b028011908003a01c20dc05d0274082019,79,0x3b5c73605ac10d61b5434f0604078c2d842eb839c10a855903d00dfb09fa37a867386620e1443ac190899a2a4a3d34a6d93c11f88228cc7a919423204b408f112a2239463dc56707c9309e6028c0f1837307060e4c1b127431a8023000d0fb50b7016305c2973531e45ce8ba417212e765ed0b9b048f0c9a49889d0084b28f049dc7cf8f3431e65cd0c57952e017800f82dc8e76⟩,
⟨6389,0x49411907c032010006102800e804001f00e006c03200f,17,0x18de1a382f902d605980daa181069503c60bae63c8b9d173b2e685ed0b9b0e76⟩,
⟨1370,0x12507e023210007f03a01c20b805802a4140095048821c0c204101f00e806e02000f807003200f,32,0x1384391c7480d510d0832b026b055a31ea2d84ab20dfb19ce43a87df10eb1ea26028c1c908d25924b40c79173a2e905cd0bed17381f3e13f41ed8e76⟩,
⟨1370,0x1a6c08c84001d00e106e02fc1760a904e8244082019,57,0xb3418f03bfc76a8b751cd03194ab61712285e5b5887410eb1eee42b08469012301260dcc10181f254415681ed839c09fa37a8331070a13345494ac09376278c54b056718d40b702e14c79173a2fc85cd43269262274051e093b8f9f1e6863ccb9a18af2a5c16e45488e76⟩,
⟨1370,0x34d814008c84001d00e106e0274082019,46,0x4e685ac1bd439a076a8b7513345494875956c212e3f287bb911f224e6028c1b942f0ec26140c2711150f9215683d018af2a5c03f000d058c170a63c8b9d12622740212ca3c12770b723e7c79a18f3017800f8b9a0e76⟩,
⟨1952,0x11907e03380e404101e807c01e00a,9,0xcac1d480f1c77f8321154e5ce8b9a8e76⟩,
⟨1952,0xd36064028011908083a01c209d0470104074019,55,0x7e8507960112621a783d0039c09fa19d815a86620e143f00c521823307460d488f90972a4a266c6f50dfe2cc443a8c6a001b011800682dc058c170a5d54bb417482e425cec247864d2740212cc7997341e182e10ae215c61ea249dc93105b91f3e02f079a003e⟩,
⟨5422,0x674049420502080e806e02000f807003200e,3,0xe7027e8676⟩,
⟨6389,0x69b040a0e805f02ec1520910478104038019,22,0x4c31517133454b8c2098350cc4447c7e10fca1f8e1bf41ed98d40b702e14a3c12770b723e7c79a0a91⟩,
⟨6391,0x34d814008c84041d00e105d8274082019,45,0xdea0cdc1988a928aa712164d8c84b8f061dfe39a89aa911f2e245c40a8e1708306e4584c0498080f4063d454898d40b182e14c7898f22e7419349d0147824ee3e7c79a18f3017800f8b9a0b842b8657182dc8e76⟩,
⟨1952,0x69b028011908083a01c209e04e8104074019,28,0x1bfc3ee86f511e213365288a970fc407b61e8079a0b852e681934931180a307249d0c7b92770b7251e005e003e0e1416e033118d4⟩,
⟨6392,0x1a6c125067032011e08083841b80ba058027412208f01f008003e019,16,0x133613f46f5039a1bfc18387dd11ca23c452887e203db1e6849889d005b9⟩,
⟨1952,0x34d814008c83a01c20dc04f0274082019,51,0x5ba8b270931242454948bf11901bd447886ff10d521d463e034f067914ec1e80331070a31a83ed42dc058c170a5d20b9a13a01e182e10ae195c6306e60e8c4c9835303c60d87a8980a307249d0c7b855a28f049dc93105b91f3e02f079a003e⟩,
⟨1370,0x1a6c0a004641d00e106e0274082019,23,0x54946f50ff91bfc59887fd07a03014608cc1c983524e863dc5c2055a1e682e14931147824ee02f02dc803e⟩,
⟨1952,0x34d80e807083741820ba054827c13a091,23,0x4f048c807c923c4598432d0ffa309e6028c1b9838307249d0c6a0fb524c44e80425947824ee3e7c79a0689⟩,
⟨652,0x1a6c0a004641d00e104f8274082019,21,0x15251bd44be06fa828c26c64f18c7b94da0f403f085c293a028f049dc2dc8f9f01783cd001f055a⟩,
⟨1952,0xd3608142000e806e82f81760a904e8244082019,24,0x26a647b4b8410d51eee6028c1b942330a26140c26984e31ea44543e4864d24c44e80425947824ee16e47cf8f34⟩,
⟨652,0x1a6c0a004641d00e105d8274082019,56,0xb5827685f28b751d9e5c38b8816eb2dc662b0a39916130166020c03980621d41ef41ed8dfc1bfe54b86f5099a2a4a54b03d018f715222e14bed17381cea63c4c79173a0c9a4988425947824ee16e47cf8f3431e602f001f1734275c156838505b80cc40a30c6a0e76⟩,
⟨1952,0x24a11086401c20dd06082fc16009d0488238114088,8,0x2a4a46506f511e21bf843548751262⟩,
⟨1952,0x34d824a11088743200fc07083741820bf05d02a413a091,31,0x28709731525133659b06f516e32cc059746fe16351f7447407fb91e2283852887e20fcd1f8e1e807da9262274049dc7cf8f34275c4ea89d39894⟩,
⟨652,0xd3605002320e80708274082019,29,0x11e229443ee87a696610f921e80c27980a307060e4c1b183524e80a302ad18f3170a5cd093113a0109651e093b85b91f3e02f079a003e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨1370,0x69b040a190074034017c0a904e8244082019,12,0x23c45288c7a8fba1e9a43a8326926224ee16e47cf8f34⟩,
⟨1952,0x1a6c08c83c01c00cc0300140082019,23,0x6881628c1505a431946af8e681b382c946f285921bd23cd0046001a0b705cd0bc3173731d863c8b9d0e76⟩,
⟨2853,0x69b040a19e0b004041c00d105002440c205c02080a0038019,28,0x19d61a1015a86621ff2363c2ce86dc0da81b7c39718d41e6816e0baa97682e905c84b9d848f13365494b630b851e182e102dc8ce7⟩,
⟨3573,0x1a6c0a004642020e804e8180082019,47,0x1a5837e89311e0c3bfc87416a42b9657283d0130c134030b46af98e9164816486f498d40b701630c7618f22e7449889d0099b307461ec673855a17086028c1c911f212e5494b63028c170a49dc2dc8f9f1e6802f001f1734⟩,
⟨6387,0x34d819c0c804781b80cd058027412208802080dc040019,15,0xe6827e86760c1c0f6c32d11ca21d0478cc6a0f34170a49889d005b9⟩,
⟨6389,0xd36067023c0dc068827412208f02080dc040019,15,0xe6830704fd0cec472833111db1f840f6cc6a0f34170a49889d005b9⟩,
⟨6391,0x34d814008c84041d009d020807c03200e,72,0x1d483c186329700242431c4480119019d61a186a6069d15220e941cf952e1f6a1630c7618f22e744e80c1b8f0c31e6478886a98f51b126078c1b02b50d12123cb9d97212ed05d5426f84fd164a15685c2180a3072608cc1a911f212e549493b8f9f1e68212c05e12620c9a00f8bda17360e5c37d4c6a05b82e905cd033b099b2d8c0a305c285b9⟩,
⟨6392,0x50023210107803801980c103901840ba05a02c014008202000f804001e006,26,0x76b89cd0d3639c87480ea431c231941e60c7103ba33ac34006820db263c8b9d17212e685ed0b9b099b2d8c2e147860e76⟩,
⟨6387,0x34d814008c84041e00e804e810403e019,53,0xceb0b401674c7c18f709be0ad427e86760d12006c00d17552ed05c84b9d848f19ce63cc6c48b250ab42e10c1198351096498832697b42e6c1cb86fa98d40b706028c1c981e306c447c84b952513365b181460b851f3e3cd093b80bc0b7200f8ba41734⟩,
⟨6391,0x1a6c08083a01c00d106082f816e0a904f827412208e,32,0x2d804848b2691902bee57f09b181fe240840e08670fc0003600687da98cb319a6350c1b9823310460d48f110d5301460e488f909724ee3e7c79a1262⟩,
⟨1370,0xd3605002321010740274082019,52,0xcc82f9065618de0b4a638494b928f0ace137cc7984fd0cec1988c7b98f51b122c943970df50ab42e1078618d40b701630ba417342f685cd832692621096266cc119835303c60d8c051839223e425ca9296c605182e1493b85b91f3e3cd001f00bc⟩,
⟨652,0x69b02801190740274082019,63,0x30b49860b240b242d8450892d02386183834e839a2a5c0f6c86a8fba09fa478849886620e14465050e13c8159c4f743e4855a309e62b4c3d980a303c60e8c1c1839306c447c84b952513365b1814618d41f6a16e02c60b852e905cd0c7618f22e74193493113a0109651e093b85b91f3e02f079a003e⟩,
⟨1370,0x69b033811907483801a20a904e824411e04101b808003e019,38,0xb8514840b0e58083d0163d2cca61d48e8183a307260d8807941c29442a44a9718f523b63f187e203db31a83cd0ba4173431d863c8b9d064d274049dc33b15252d8c2e142dc8ce7⟩,
⟨2852,0x8c81e40e4068030810406e019,4,0x138c16b05af0e76⟩,
⟨2853,0x8c83801980c804001c80d006102c014007c02000f806402c00a,20,0x17c8318c1840c71174233ac34104df0db21b5cba417342f0c5cdcbda173631c863b0c79173a⟩,
⟨2853,0x2320e907003301520720308140082037010007c03200a,17,0x18de31c22f9076385980b642c945ae88311d122c90c7618f22e74396c33b04fd⟩,
⟨1370,0x69b033819008c83a41c00d1054827412204101b808003e019,29,0x14980f40378c6f48b2521d01568673808c003463b0c79173a24c449dc2dc8f9f1e680ad4344884b0c9a123cb9d97212e905da0baa9734⟩,
⟨2853,0x1a6c10286401a00b004e824411004101b808003e019,14,0x54894a22a5c47881ed8fba1e9a43a8c6a0f34170a193493105b9⟩,
⟨1370,0x1a6c08c84001d20e0054827412204101b808003e019,23,0x54b0a5107c9201e4460c2818373042607c2ad0b251ffe5494b630b852e6849889d0084b24ee16e47cf8f34⟩,
⟨3573,0xd6305201980c80340184032005,7,0x1882cc02d217c83194c6f008c⟩,
⟨5422,0x4641d20cc06402a40e406102080dc032005,11,0x3b1cb8518e11bea2c90bc3173731d863c8b9d0e5b⟩,
⟨4046,0x1b21d63e9b0280119070834413a04101b808003e019,42,0x26d89430d8823f06788fce0b4216785b289d11ce83b1cb82970a0b725f68b9c18ec1cb60a3033b04fd056a1a2442580bc0c9a123cb9d97212e905da0baa9734251c4a58734129a007c63c8b9d0e76⟩,
⟨4046,0xd90e9b0280119070834413a04101b808003e019,47,0x31f85c48e091860137c5d7027f05820b480d10be418ca32b0c6f0fce1cd0023000d18f22e745e44b9a97862e6e396c146067609fa0ad4344884b01781934247973b2e425d20bb417552e68339c94d128e25284a5801f0e76⟩,
⟨4046,0x69b0280119070834413a04101b808003e019,49,0xc7e17123a247048c3009be16645d7027f05860b0416901a217c8319465618de31c23f3894b1294251c339c046001a31e45ce8bc897352f0c5cdc72d828c0cec13f415a8689109602f0326848f007c5cecb9097482ed05d54b9a0e76⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨1370,0x34d814008c840013a04101b808003e019,62,0xb02949c29821054b5614a226da4dd884b1413213047289d38ff623c654b874e88311d122c906f507c92a4a6140c0f18171ffe6028c039806164a3f382ad001a31966334c6a0b8531e45ce893113a028f049dc2dc8f9f1e68396c14602b50d12212c05e064d091e00f8b9d97212e905da0baa9734⟩,
⟨5893,0x69b049419c0a004d823c10e07083341780b0054828013a09104001c408203801b808003e016,18,0x34f088f12980788272060e212e1e408e513a71fec478c79a001b0034123ca3c0676⟩,
⟨5893,0xd3605002320e106402740e204101b808003e019,50,0x55386c4135a3bfc76a98e9285e1ef0a928dea2a5c5c1400d058c170a63c8b9d126227400a3033b04fd056a1a24425864d091e5cecb9097482ed05d5478615c52b8857182ad181e300e60dcc040b251f9c3e7c79a1277017816e401f1734⟩,
⟨5893,0x69b0280119070832013a04101b808003e019,18,0x2cc8be4148e63787448e902e0a16305c298f22e7402f072d828c2b8615682dc8e76⟩,
⟨4046,0x34d814008c838413a04101b808003e019,43,0x1b1055389ad1dfe2f34c768fb3106252246169705164a5718ae28fce1f6a63c4c7618f22e7451e093b85b91f3e3cd01460676056a1a2442580bc0c9a123c01f173b2e425d20bb417552e683c302ad0e76⟩,
⟨5893,0x2320f007483801920a9039010406e019,7,0x2c905ae083131d863c8b9d0e5b⟩,
⟨6387,0x928232101070021c0f2072034010406e019,6,0x2c90d5f1648291c2c60e76⟩,
⟨6389,0xdd503a41c00c805481e00b2019,8,0x31bc63845f20ec70b3016c8c760d9d⟩,
⟨3028,0x37540e906402a40f0048,5,0x18e11d8e63785ea0be4⟩,
⟨5893,0x34d8119074838015208003c01c80e204101b808003e019,21,0x4df0dae09fc5f802d217a863d4b828e9d01180068ba417342f685cd872d867609fa3674c79173a⟩,
⟨1370,0x1a6c0a0046413a04101b808003e019,26,0x744970531e63f38786055a056a1a2479a0b850b7263c8b9d17552ed05d20b90973b2e68123c01f064d109602f072d828c⟩,
⟨4046,0x3755a6c0b005201d20e0054828013e09103c0104040019,27,0x60947fc81fc1b1e2f0436c81ab17e02f50c7a8b5d1b3a20c4744801b00343e7c72d8fc22790425c81c15252d8c2e142dc8f34⟩,
⟨5893,0x119070021c0f2071034010406e019,10,0x2c90d5f164827345298b650b185f68b9c0e76⟩,
⟨6387,0x119070021c100079034010406e019,9,0x5921abe2c904e30a530b185f68b9c0e76⟩,
⟨2352,0x1a6c08c83a41c00bc054828013e09102080dc040019,24,0x126039a06f48b5e31e663bc73217051f9c5494b630b850b7263c8b9d17862e6e5ed0b9b14781cb63f0879a0e76⟩,
⟨4046,0xd3608901c20c105e02dc1600a004f8244110028,10,0xb3107c91f8043a8c27182530103f0879a13c4⟩,
⟨6389,0x34d80e907083041780b7054828013e091,20,0x2e0e4220b6794232bfc1f0c3de01fc306e610c7e71038212e006c00d084b24ee3e7c7e10f34⟩,
⟨5422,0x1a6c0c804641d20e1054828012208e030810406e019,15,0x3ac06fa952e21d03ef800d18f22e745e18b9b92770b723e7c79a0e5b⟩,
⟨6391,0x4641d20a90398184082019,8,0x1d8e16507598eac31e45ce8bed1738⟩,
⟨6392,0x69b023207f03901c40d0061024810406e019,16,0x1c1227480d2027f058a2fc02cc02d201180068bf517342f0c5cdc5ae8e76⟩,
⟨1370,0xd36050023209d02080dc040019,35,0x1844ae30f0631f02f5041888861d122c90c7b9850301454b86f5152531ea24c07e106620ab4635079a0b8531e45ce83269262274051e093b80bc0b7200f872d828c⟩,
⟨1370,0x69b028011904e810406e019,22,0xc798d9d31ea54946f506fc0e1415d02ad18d41e6816e05c298f22e74498801f13a00b7202f072d828c⟩,
⟨5422,0x69b028011904e81e4082019,46,0xa1187bc132060dcc20984e30981f24567069e12323b005560d431494291c2d60edc0b185f68b9c18ec31e45ce893113a0109651e093b8f9f007c396c1461097133402f079a072e1bd4266c2ad0b850b7263502dc0e76⟩,
⟨188,0x34d814008c8274082019,29,0xec72e1463846fa88312a5c3fd884b8dea2d8c26684cd855a1cb60a3093b947801784e8000d0f34170a16e4bc3173731d863c8b9d003e⟩,
⟨652,0x1a6c13304641d20bc05b82a4122078034010403a019,24,0x4fe12785f802d20cc42f50c7a88311d1263dcc6a008c01f80068c79173a2e845cd431f0dea24d85b185c285b9⟩,
⟨1370,0x8c81c80c203e01e00ec05c02000f8074032005,11,0x33ac32204fe0934040c2ec849e01f85cd0ba11735⟩,
⟨5422,0xd3609982320bc05b82c015009c04881a0082019,37,0x4232b8a4f70c260ff0278819882ad08fe0fee1374548808302a0022006c07db1e68023007e001a0b185ce0baf17370e1216e031f062b319a63506f5126c2d8c2e14a9405b9⟩,
⟨1370,0x4640e406101f00f007602000f8074032005,2,0x2ad0898⟩,
⟨6392,0x1baad3606a41c20c105e02dc12207802080c405a028,15,0x3b5c73615c42b861f248ca086b10fc3ed479a126c306c613cc1c0e76⟩,
⟨6393,0x375410107083040f0070,5,0xed71cd85710ae18e76⟩,
⟨6394,0xd484001f20f705e02e016e0b20548290138098,6,0x9829470306a60d8c1d1707⟩,
⟨6392,0x1baad3606a41d00e105e02dc1600a904e02440f004c02080e8062019,33,0x11982534319473618e11dae3b54c7d141c2a3054b08ca07c931f2223c42a18f82e0e24c4c6a0fb51e6816e093615280b72212cc1a98363074613cc1c0e76⟩,
⟨6395,0x69b04cc1a90a004641d00bc05b82c0152078039010407c019,52,0x285e4c14a8c18e9294051c0b8a156c0f923be87830b611e1819b8350869e31f015682c618f22e741c242dc063e027637a831580bc319a0068ba117352a5060d4c1b183a315a4f64c2798380cc43f38c1b8f9f1e68212c93616c6170a00f82dc98d4⟩,
⟨6396,0x1bd6d3607001fc0e106082f012207802080fc05001f,7,0x3b68ae20f060f9219f4567126c⟩,
⟨3764,0x1a6c13306a428011907402f016e0b005481e0082019,40,0xcdc63e078305d931da04d875a094d1d4a63ecc7e066227b23f38c27983730701630c79173a0e1216e031f126c2d8c04ec6f50b850b7218ac05e18cd31a80068ba1173510963e7c79a003e⟩,
⟨652,0x69b04cc14008c82f016e0b003c01a0082019,12,0x223e425c75a028c1f3e54b879a003e0c5602f0c6698d4⟩,
⟨5422,0x34d812805882440d0019,5,0x830f9c24cc046001a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨652,0x1a6c1330500232078034010406c019,49,0x136224083ff4c139818308a61084c110380cc4156847f04dd0106054084c8fc401101f6ca668ffe17045600a8d028c2a5c3cd004600fc00341630b9c175e2e6e1c242dc063e0c5602f0c6698d41bd449b0b630b85007c54a04cd05b9⟩,
⟨3795,0xd3609982320bd04e02440f006902080d8062019,57,0xed31ffa5590c6f1827105a2f90c228417315e26087a590380cb819882ad07f211fc1fdc7da98cb31e45ce824787090b7037a8a940e5b2a345674ac00b832132533440a84dd02a018f831598cd31a85ce02c600fc00345cd43ed8ffe16fa49b0b630b851e6816e44cd0e76⟩,
⟨3795,0x69b04cc11905e8270122078034810406c019,25,0x1f1051e0a7076982d102a01f6c4518ffe299a2df479a001b011800682c617552e685d78b9b926c2d8c2e142dc899a⟩,
⟨6392,0x11901c00d806002e0148090010006,7,0x7c4147829c2eaa5cd0baf1737⟩,
⟨6395,0xd3609982320bc058027012207802080d8052019,39,0x61309ee0ff027881988548855a31f21fc847f07f731f0137406c02d102a0212c79a001b011803f000d058c2e7063c8b9d07090b7018f831598cd31a837a893616c6170a54a04cd05b9⟩,
⟨652,0x1a6c13305002320b003c010406c019,13,0xeb4223e425c7cf87db31f63cd04cd0e5b1da60a3005e003e⟩,
⟨216,0xd36099828011903c010406c019,19,0x63e006c02d102a049dc3e709330518006c046001a0b72163001f063e0c5602f0c6698d4⟩,
⟨652,0xd36046416209102080a403a019,21,0x4f174a2a4496e02a02a5c4a0c49985b92ebc5cdc168808c09ba054031f17380b1803f000d0e76⟩,
⟨79,0x8c810406e0300148074032005,18,0x4a1804f09562e9496e02a001065d78b9b82d1011813740a8063e2e70163007e0e76⟩,
⟨3764,0x10287e02000f907a03a01c20c105c02d81600a804f825812208c04381c80c205401f00ec0700370100074032014,19,0x127c4f1120c30461404c03980609da3ee8760167e1bf655b4ab2156c2ed049b04a18fc2⟩,
⟨3795,0x6402320e1058028012208e046021c0d004c02080a4048008,5,0xc65054e4a507dd91c1⟩,
⟨3764,0x8143f010007c83d01d00e106082d81600a804f825812208c04381c80c205401f00ec0700370100074032014,2,0xab80eb4⟩,
⟨5422,0x2320b603401980c204902200f80700370190064010006,10,0x2768bbc0a02076016105982ed05cd0bc31737⟩,
⟨6396,0x37542300fc04001f20f407483040e0048,7,0x5c1caaa962617c863787471570⟩,
⟨6397,0x1bd610e87c02000f8072038416009103e01e00e004c,15,0x53ccb26129a18ca5b3477f8e6c31c25c4476d0ed71daa3b60c790e76⟩,
⟨1370,0x69b04cc11904881e0082037014808003a019,68,0x9da3b0028e956d1d6863f0ab818fd2a5c6288c56180b30146020c030ed3073000887130ba71a2838c075f00f71c123f0825408f80cc4250c2ad18f90fe41f8c47f07f7009e0a3026e812605a2054042598d41e68006c04600fc0b185ce0c79173a2ed05cd0baf17370c7c49b0b63013b1bd42e142dc801a2e845cd450e8e76⟩,
⟨3764,0xd7b69b04cc1f808f04001f20f407402c0152091024010406e019,23,0xe7c34403db0cc42f908750ffa2c3437ecab2155a31a837a87a891612ad851e093616c6170a16e47cf8f34⟩,
⟨3795,0x6f5b4d82660fc047823810007c83a01600a9048819409004101b808003a019,35,0xe601a60fba1dfe4a507520c6331bc2f9093a96d222f25c50a170eb422c255b07da80fc31ce6390c7618f224d85b1809d8dea170a16e400d14781f3e3cd07160e30⟩,
⟨3795,0x1bd6d36099823c11c08003e41d00b00548270122065024010406e019,22,0x86e8fca2838447c8bc97ff3074602cc578ed31f6a1c242dc062b319a635093616c6170a16e47cf8f34⟩,
⟨4725,0xdd503e01d00b805802a414009104381e00c204c02080dc03a019,9,0x10e818ca45842b098e12e223b5476c0f9f⟩,
⟨3795,0xdeb69b04cc11e08e03a01600a904e02440f0065024010406e019,16,0x1da6571093a8f3431e449b0b63013b1bd42e142dc862b319a635000d1478⟩,
⟨3795,0x6f5b4d826608f04701600a904e02440f0065024010406e019,4,0x17a820c476998f2⟩,
⟨5422,0x34d811907482a40f00660308124088019,11,0xa000ec0e891cb6006cc79173a05a4023000d0598⟩,
⟨640,0x1a6c08c81c80e20660308124088019,10,0xec0280182a006cb9a02d2011800682cc0e76⟩,
⟨6397,0x19108003e41d00b805802a4110087,4,0x2ad862b08b09808⟩,
⟨640,0x34d826608c8270122078032810406e019,45,0xe680ac23eec86a98fd0500571093a952e073000880d202d21da605587118e2c011803f0b9b98f22e745d20b9a126c2d8c04ec6f50b850b720068ba117350f9c51e07cf87db0ab418ac38485b8319a635079a0e76⟩,
⟨3795,0x1a6c13304641600a904881980c804101b808003a019,37,0x5870be843a03070c65026c4584c7b8eb0129a3a946b78e1a1c1263502c617482e765cd073a98f131e45ce831f126c2d8c04ec6f50b850b720068ba1173528f03e7c79a0e76⟩,
⟨5422,0x1a6c133082440a091047819c09204101b808003a019,27,0x12e40d1894e1afe33ac1d28569073e127833b06621f840f6cc6a0f3401f80068bb417482e8418f850e8e3f0b3037a85c285b9⟩,
⟨711,0xdd5081432014807082c0140091047022010e06702c0130092008,12,0x175c0b1c7480c3b18ca43ac8740f5131c863b071f8e76⟩,
⟨6398,0x1baa0c883a01c20c105c02c015209104381e00c204c02080dc03a019,5,0x18fd2b8849d49360f9f⟩,
⟨711,0xd36099823209103c019c09204101b808003a019,34,0x1a580a104fe2fc07448e5b31fc0b1ca97059805a4023007e173431e45ce8bc3173724d85b1809d8dea170a16e400d17422e6a1f38a3c0f9f0fb6156879a0e3f⟩,
⟨3028,0x1baa07482a40f0048,2,0x5ea0831⟩,
⟨5422,0x6b203200e1058028012208e044021c098048,4,0x18c62f908740fbe⟩,
⟨216,0x69b04cc14008c81e0082019,48,0x1d685b90c5696cd307060d488f111f1f9454b8ae218fe24ea2f501638e411da60a007cf94780f9c1f6c2ad00d81e685d20b9a18e731c863b0c79173a0e1216e093616c6007c04ec6f50b850b7218ac05e18cd31a80068ba11735⟩,
⟨640,0x34d820c0bc05b026c0c105b02000f2070034819c0b004c02080e006e01d,14,0x4e035d10a830fc44a89a911fc3ae83b0099c1486388c00d063e⟩,
⟨711,0xdeb06441d00e105c02c015209104381f00e004c,15,0x49fc6328eff1cd45c28b89171031444584c0518f131d863c87cf8e76⟩,
⟨1370,0x6eab4d819008f03e01c20b0048823011006903080f806e019,12,0x1cb4161c7dd8fb921aa635079a18df31c863b093605b9⟩,
⟨3764,0x20904001f40e406c033018408201d,3,0x2d583250e76⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨640,0x34d826608c82440f204101b808003a019,60,0x1afc0e7c1a5066207303f081ed855a2a5c0b1c75a0944095629347120e2d02ac38241400a2c1cb627345920a1d31a803f02c617362ed05d20b9a17c031c863b0c79173a0c7c49b0b63013b00345d08b9a8edd1db816b02ca17da2e701f38a3c0f9f0fb620386f50b850b7216e079a0e76⟩,
⟨711,0x3ec11907f03dc10007903901680b0038,14,0xb448d3d1c8233ac7048d161c5a293476017342fb45ce076e8e76⟩,
⟨711,0x69b04cc14008c81a4082019,60,0x159c1a784b38919058e127833113d92a5c3f38c27980a31486104c1b9838307260d488f8a2c1cb603f02c618e431d863c8b9d063e02760068ba117351db816b02ca17da2e703e7c84b8ffe13340a00315870901786334c6a126c2d8c3cd03ed87ce101c03606f50b850b7216e001f0e76⟩,
⟨216,0x34d82660a00464082019,42,0x3310f71093c3b0059b8d43148e28b81638ffe13340a007cf87ce0fb616502d60edc101c03609360dea2d8c3cd007e001a0b182e142dc97422e6a5f68b9c003e0e1216e031f062b01786334c6a0e76⟩,
⟨640,0x1a6c07083041780b705802a413e091,9,0x1837223e3f38c7a90971f3e212c79a1266⟩,
⟨711,0xd3604641c20bc05b82c013e09c048810406e019,26,0xc26115c27b82a44c7c87f20fee13a802787db050000687da8b8531e45ce831598cd31a854a09330fc2278816e481c0f34⟩,
⟨1370,0x6ea84121f009404001f00e807083201600af04881e00e407001b80a4048008,10,0xa7b94e0253438d81518e6c1ce620b476b8e76⟩,
⟨3671,0x375422510287c032018c09404001f20e807083781900c105b82c81600ac054029813e09c048821c0e406001b80a4048008,24,0x23fe47bc6da14f61f76395c72c02a31c1238c0b6795491d445c1c844184331be6390c7612661f844f1081c0e76⟩,
⟨1370,0x1baa118082440a1f80f8064031812808003d01d00e1064030416e0b205802bc1580a804f827012208703c01c80e006001b80a4048008,9,0x18251cae4f487fe95582a7c1568a941099⟩,
⟨711,0x34d826708c838416009f04e0244082019,64,0x1cd85bc076d18ef2e243bfc07b82a31cb615683f187f709ba13a80278150082e0bd8c55189e2ff460183ed88a3240e3d2c8ae0ffe17065668a669580297c5674a8d02c71c0c3ed4c6580fc003416305c297342e6a5ce0c79173a2ebc5cdc247863e0c566334c6a099b24cc3f089e205b92070549479a0e76⟩,
⟨1370,0x8c02320fc07481e00e003c01c00dc05c02c0148050010005,16,0x1cd85bc076d18ef2e243bfc07b82a31cb65ce8baf173709ba0540b9c0e76⟩,
⟨3671,0x8c03f01d80e004642000f907a03a01c00c806082dc1600a805001c807c03b01b80a404802000e8064028008,20,0x93e347828082751c1238c068c16d226105524aa5955a2ad855b450905b82e6854a04a58e76⟩,
⟨1370,0xd3604641c00bd05b82c013e09c048810406e019,57,0xf705463bfc4168eda1cae15683f907e311fc1fdc26e84ea009e054020b82f6315461dcc2607db1146481c7a5915c1ffc2e0cacd14cd2b0056747da98cb01f800682c60b852e6a5ce0c79173a2ebc5cdc24787090b7018f831598cd31a849987e113c40b7240e079a0e76⟩,
⟨1059,0xd3604641c00be05e02e01600a8050027c138096047010406e019,24,0x1dae39b0ae515c808464f70c26115c12221fdc275004f0fb600687da8f34170a16e4c79173a0c566334c6a0e76⟩,
⟨711,0x1a6c133846416009f04e0244082019,28,0x21ba6028bfd9839306c447ca5e89301fde425c7cf84230ab40b1c5c287090b706334c6a099b2a5049987e113c40b7240e0a928f34⟩,
⟨652,0x69b02320b1048810403a019,2,0x14607ce⟩,
⟨79,0xd36046408203a01b80a403a019,3,0x1fc8027801a⟩,
⟨1059,0x34d80c105f02ec16e0b0050027012c0910470104062028,21,0x15c42c0240b03e493d903f46290c2090de21be545c48894bd00360068a940f9f212e3ff83ed8f34⟩,
⟨1258,0x69b33f811907082f816e0ac050027012208e02d010407c03701880a0032016,37,0x5a119e4342c07a0e6806941374c7c95c3071a21ac0a887c910ce437807e001a0b185ce0c79173a2e845cd438485b80c7c3e7c4870ffe0fb63cd0146062b319a63502dc8e76⟩,
⟨1258,0x69b33f811907082f816e0a004e025812208e02d010407c03701880a0032016,26,0xaf79600140a3d447df0910301407e8c2c183a307260d480784ea003600687cf90971ffc1f6c79a028c0c566334c6a05b9⟩,
⟨1370,0x34d81190780380198070028010403a019,9,0x13b18ca1e80748001a31e45ce8ba11735⟩,
⟨1952,0xd3604641c00be05b82b4140096048823808203a01b80c403a019,31,0x57bc94b928f0ab4339cb000a0521d443a0488180a03f46160447983a307260d442a100f10fc635000d801a1f3e425c7ff07db009e3cd014605b9⟩,
⟨1370,0x34d819008c84041de0e0050024411c088038010403a019,6,0x2ad166a19ce43a8874028c⟩,
⟨1059,0x1a6c08c82f816e0a004e025812208e02d010407c03a01b80c4032016,38,0xb450e632e00281493a0910306e602cc04055a10d61f24c52121210ce437886f94a20f4013a8c6a8a72084663c8b9d15281f3e425c7ff07db009e3cd0146062b319a63502dc8e76⟩,
⟨1059,0xd36046417c0b7050027012208e02d010407c03a01b80c4032016,18,0x86e900f2ffe60e8c058931141e108c7cf8ffe0fb6013c79a028c0c566334c6a05b9⟩,
⟨1258,0x69b01ec0c105f02f016e0b2054828011e031,6,0xc230fcc1262635079a1528⟩,
⟨1370,0xdd569b04620e106082f816e0b005002200e0028,10,0x734142f2b861ef088b983a212e1f6c79a0e76⟩,
⟨1952,0xd3608c03500f70580298110028,6,0xb6916e80f86447c3ed9707⟩,
⟨1258,0x6f5b4d80c105f02dc1600ac050024411e05f02080c405001f,28,0x1e0c1a04c778cac1cd83a40ae187c927b2613cc1c07a00ab413a8a8b891112145288c6c18f21f3e425c7ff07db1f883f1879a0e76⟩,
⟨1370,0x1bd60e004041c20ce06082f016e0b005001c00be01f,10,0x783068131de32b07360e902b864f64c790e76⟩,
⟨2352,0x6eab4d811e078038012208f03800f806e019,7,0x37a42c38e681d20635079a0e76⟩,
⟨3671,0x2321010788380182087030010406e019,5,0xd5f134016486f4858c⟩,
⟨1059,0xd36046417c0b7050027012204101b80c403e019,40,0xac2159c72b89300ab41f24c27888f30702150807887e09d40e7c7e303db084663c8b9d17482e68124833b063e01f83ff83ed804f020813f400d07090b70163079a028c0c566334c6a05b9⟩,
⟨1059,0x69b02320b7050027012204101b80c403e019,23,0x60e8807893129442870a6a952c08463ff879a05b905181f6c027810409fa006838485b80b1818acc6698d4⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨1258,0x1baad36082440a1a907b02f81780b705802b41480a1048823c0e005f02d00f807803801b8098032016,30,0x2540d1402ac38246758e411a583a98b6904e3298a253c8e809301f98476479a00fc00345da0ba4152824d816e49ff983630746104c1a8e76⟩,
⟨1370,0x10481940aa03c01c00c8028005,3,0x12a068a0156⟩,
⟨1241,0x1b22d36082440a1a90a404001e40f1074038016e0b305802b414c09104702200be05a02080f006e02f013008003e019,31,0x53d826c94c502625b3471d0e411c1215686758bc11a583a980fd04e3141a253c79a001b0b7003f000d058c2ed05d2033b04fd306a6280c1b8e76⟩,
⟨1377,0x8902000f107603a01780b00568290142091,4,0x23c84744a7b18a0⟩,
⟨1241,0x3645a6c104881435214807b03c81e20b705802b41520a104882380be05a02080f006e02f013008003e019,26,0xb34143921b053148fb0561207840b026c94972a503e7c84b8f3424d82dec5bd0b790b7260dcc1d1841306a6028c1c941c⟩,
⟨1241,0x6eab4d820910286a42900f605b82c015a0a905082440e005f02d010406e026010007c03a019,37,0x10d8252647946560c6509b004ec6f48e681d20136427517482e8463b031f06761f3e3cd093613ff16f42de42dc980a3072507042a087e020813f400d18cd31a816e02c60e76⟩,
⟨1258,0x6ea82f00f8078038016e08003800dc066019,7,0x25182d60de91dae39a07360e76⟩,
⟨1241,0xdd569b04122050d485e02900b705802b41520a104e02440b404101b80c403e019,50,0x91101fa29ee5800b7516d2298a1584a4b84ea09c663e850c8a0f1d8013641cf83cc0ef6223c42a141c10fc006cbb417482a5019d808204fd00341c242dc058c0c566334c6a0f9f212e3cd0487126c27fe2dec5bc85b9306a60e8c501837⟩,
⟨1258,0xd484001fc0f707302f01700b70548290138098047022010e037,6,0xb448a0531f42864c521835⟩,
⟨3671,0x1bd60bf04701fc0fc06602000dc06102e816807c037010007402800c,6,0x77d09b106981918c7618f2⟩,
⟨1258,0x37ac1a90bf04702000f207883bc1c00bc05d02e016e0b005782b015209c048821c10005a02080f806e02000e806402800c,33,0x16e42ada4c302c90e5709d45644a0f128f2d9a3cd4a7014e222ca525c7da85b81f3e60d4c1d17fb316e60d8c05187b307262b4c1c0fc41d0436241a5063e⟩,
⟨1241,0x69b035211905b827012204101b80c403e019,73,0x15472b183b5c7448eff18ca03d01a6013b0b4a37a4c778e681cd83a402750d89069413741c6886b02a248487e2086729441364c5698b7307060d8c1a97ea2e685d08b9a97862e6e5f68b9c15280518124833b063e01f8425c3ed804f1e6824389ff98f22e742dec5bd0b7931aa29c8488926c084616e408204fd00341c242dc058c0c566334c6a0e76⟩,
⟨1059,0x34d811905b827012204101b80c403e019,29,0x18f31d8e396ca17911f0f7813649ff926c084624382dc98f22e740a307cf90970fb6013c08204fd00341c242dc058c0c566334c6a0f34⟩,
⟨1241,0xd3606a02320f207002dc16008802080dc050019,14,0x734170529303b1c72d942f223e1ef0c79173a212e1f6c79a0e76⟩,
⟨1258,0x10e87602320f20748380152087040810406e019,12,0x1d122d7459218f70b244c30a41149c1cb616e0c79173a⟩,
⟨3671,0x6f583e010007c03a016009103e01e00e004c,10,0x9400c651dfe63847360eda1daa3b5cc790e76⟩,
⟨3795,0xdeb08743e010007903c41d00cd05802440fc07c,8,0x2d9a5ba4b250efa29ec4a00a779295⟩,
⟨4046,0x37adba911803e41e40c105b82a40fc07c,4,0x28dc5c507830eff⟩,
⟨3671,0x1bd611808743e014008e04001e40e806082dc1600a904881e00e006102080f8070030010007c03a005,13,0xed318ca39b0c7098ef31d23f3872b86a10cdc04ec31f0e76⟩,
⟨3795,0xd484001fa0f907403041780b70548270130037,9,0x18fa14325078a9e15472a5060d4c569838⟩,
⟨3795,0x34d814008c83c81c00a103c01c0082019,64,0x28725ba481e16cd20585b90a8e954b2a4e3c185b78eff1da639a076a98e91bd2395cc79173a2e845cd4a940676212e3c30c1d1841315a60e0c50183709d461ecc1c983509b23e7c31704232a4a1f6c027810409fa006833102c7051800f838485b80b1818ac05e18cd31a8266c06c0f3416f42de42dc8e76⟩,
⟨3795,0x1a6c0a004641e40e005081e0082019,36,0x1f9c3b54c748de916cc2d9c5ae8ed30b7263c8b9d062e084660e826c8f9f0fb63cd0027810409fa006833102c70e1216e02c6028c0c5602f0c6698d4007c54944cd80d8⟩,
⟨4453,0xd3605002320f207001e4082019,60,0x1f165b8468c14f619d64a3c9400d31261839a05ba8d9c0b2437a43620b5e1dba5cd0c7618f22e74124833b063e01f83c30c29983630c06280c1b84ea30f660e4c1a84d91f3e18b821195250fb6013c08204fd00341988163828c007c1c242dc058c0c5602f0c6698d41336036079a0e76⟩,
⟨4725,0x6f581fc0f807002040f0041,4,0x1bd22d8476a98f2⟩,
⟨1241,0x69b02801190790380082019,51,0x395c5ae8de931d21a6893a93dd1ffc3b4c8b284ea3140613cc56987b307460dcc1c1839306a1364b9d17422e6a54a02dc86761f3e1f6c027810409fa006838485b80b183cd0786062e084654944cd8662058e0a3031598cd01b002f001f18d4⟩,
⟨1241,0x34d814008c8380082019,42,0x63290e80276161c7ff8de32e144ffc26c85b92e905cd0ba1173531d863c8b9d06761f3e1f6c027810409fa006838485b80b183cd0786062e084654944cd8662058e0a3031598cd01b002f001f18d4⟩,
⟨1258,0x1a6c08f04702000e106682dc1600a90488180082037010007c03a019,25,0x188c1bb2445c6c48d8f2a580d281cf94a223ca0e601ed8f4d1f7443a094a00fc003418f87cf90971ffe49b079a05b9⟩,
⟨1690,0x34d810006082ec16e0b0050024411e028,16,0xf403f30c1b9841309c613088b87c92a2e54b0a940f9f212e3ff83ed8f34⟩,
⟨3671,0xf0064023810007083781a00b0050024410e06001e008003a014,5,0x34a1b120e606ec8fba⟩,
⟨3795,0x1bd610a03f819c0cc02f80f007001f00e805001a005,11,0x3c183408ea41876319426e809d013c6390c7618f2⟩,
⟨4453,0x37adac707f03c0102041,6,0x5b38f061d203a9075818f2⟩,
⟨3795,0xdeb69b042811e08e038416e0b0048823c10206002d010406e028010007c03a019,45,0x18e919e43c18320068107423194656116506943b4c94d0e5727b2613cc45983830723f0c539069a1b1e0e7c1ed80fc0c7c54a033b010409fa0068c6698d40b7016307ff0f511ffe49b02dc8f9f1e6813a878607db⟩,
⟨5893,0x1bd6d36070023c0f007083381980bc05b82c012208102e8168082037010007c03a019,29,0x18e91e0c33c834083a1073e0f1c320088c18ca32b053911652a584f6493413dc2a5019d808204fd00346334c6a05b80b183c3093605b9⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨62,0x1a6c0a00464082019,52,0x201e60dc86f184e2e0a0d281cc10eb21aa3b4c2750f511ffe3ff8703126c09b23c3031704231f3e1f6c0278104092413f433b0662058e0a30a92899b01b018f83158709017800f8ba117482e705cd4b9a173a1e686334c6a05b801f800682dc858c⟩,
⟨79,0x1a6c0e082dc1600a004e0244032009,26,0x7e610dd0f40508c8078fae212e1ef03ed82d105ec023000d0fb51e6854a02dc985130826130c1b984e2ff66134c051850⟩,
⟨188,0x1a6c0e085001c20bc05b82c014009102080dc03a019,59,0x45946328fbb1b6c02741cc12de06843c307d39743116a437413281150fe4054030714bd15221f6c90212091ff83ff47f8028027883f0833105160a3a357c137825b04e4013cc45980a2ff6608cc28184d30983cd0c6698d40b7003f000d058c170a00f8326855e2a5016e47030a1d⟩,
⟨216,0x1a6c0a003841780b7058028013e09102080dc03a019,54,0x25005a931e439806ca011c17c85c1c7df0910300c481c8ae18de152229d42c287f20fee1a7828b051004b6050816895c42b863c303ed93dc050040e09e20fc2319a63500460fb51e6816e007e001a0b182e1401f064d0abc18f8a9405b91c0c287405e0e76⟩,
⟨652,0x3645ac7d3604702300fc07c016409a04100f807403200c,15,0x3b54780013e0c8618081a50342319a63502dc00fc0034157831f18e1⟩,
⟨652,0x6dfb4d819008c04041c20b0050024411c08802c812008203700f807403200c,27,0x2cd03218ed71cd05f9c77f98f22e8a5d1c146152e143c287cae215c51e1816e487598e91ce46384c6f0be41f7c3cd073a8e76⟩,
⟨711,0x34d81900a003841780b7058028012208e02080dc03a019,51,0x3a105b38b6e1e0e2dd03171470126260e880794a2143854b093413dc05183a8c25a18de17c83ef88758f340c7c54a09ec80bc13ac357c0c482f605a401dc03787db05a209c433100d80b182e142dc85b81c0c287407e18cd31a800f8046001a⟩,
⟨1059,0x6eaf58e24a07c02fc10205902080f804001f00e805001c00c,10,0x30103a306940d0876b174e2e8e2db8c79063e⟩,
⟨1059,0x34d81900a004001c20bc05b82c014009102080dc03a019,54,0x8fb14f6292e3eec94d0b74084663785f2062e1b5451c049898a0307460dc7e194a214e4287034d13dc2a5002f04eb06761abe0624169006f020813f42af07db05a209c433100d80b182e142dc85b81c0c287407e18cd31a800f8046001a07b63f101638f34⟩,
⟨1241,0x6eab643a6c0a003e01e004101f00f0074020,5,0x6c41cd03b5c7390e76⟩,
⟨1258,0xd916b1f4d814007c03c00b204101f00e804001f00e805001c00c,10,0x30103a306940d08ba7174731e41364c70863e⟩,
⟨188,0x1a6c0c805001c20bc05b82c014009102080dc03a019,69,0x16bd1baa40b08fc91ef284644bcc52900f0f786180bff188b2d9c44aca4191231f725200947147f1f582f90c6f04ea0b0a18b8ae215c317083c302118fcd1f8e0f6c1638fb51e681934a9413d90178275833b0d5f03120bd8169006f020813f42af07db05a209c433100d80b182e142dc85b81c0c287407e18cd31a800f8046001a⟩,
⟨188,0xd3605001c20bc05b82c014009102080dc03a019,30,0x488062e0f402e1078618371ffe602cc0400bc212e1f6c16882f604e2198806c0f34319a635004605b801f800682c60b850b7200f87030a1d⟩,
⟨216,0x24a0db830417c0ba05b828013e09c04b024411c087,7,0x4d889020ffd304e6060c229842⟩,
⟨711,0x49419e0cd030417c0ba05b828013e09c04b024411c087,3,0x4d889020ffd⟩,
⟨1059,0x2000e106c033c1820b704f824410e060,2,0x6d69296⟩,
⟨1258,0x23011284001f80f707a03c01de0e106d036019c0c805b82b01500a4050027c122060,19,0x503ca5815e8252859b8a2a8dd71bb45504aa593d52c9c6230c491898313a5b48b751707⟩,
⟨1258,0x230112864031810007e03dc1e80ef07083681b00ce06402dc1600ac054029014009f04e024410e060,10,0xb370db627a047bc6eb8fbb253413a8c461707⟩,
⟨3795,0x2300cf864031810007e03dc1e80e106c03381900be05b82c015e0ac054029014009f04e024410e060,24,0x28aa503caa595d32960593894a129a1ba85a0027516d22dd44854c1318251f884264c2b988c31246260c4e9707⟩,
⟨188,0x69b02800e105b82c014009102080dc03a019,55,0x4854275181a30320b1c7fe8ed30846422006c04172ff460187a5915c0cb8198828e8d5f04de096c0a102d10fb642647e20ffe17065668a668b822b0052f8a13159d2a3402f07030a1d01183ed479a18cb319a63502dc00fc003416305c285b9007c19342af048f⟩,
⟨5893,0x69b01dc0c105e82dc1600a004e0244082036,14,0x7d1898621be6110909121521323f10a668b82297c546879a1528⟩,
⟨6387,0x1a6c08c03b81c20b705802bc14009102080d803a019,57,0xe91010c00b41cc04b431c205403310ed41f7463783ed82c7009437f8ae215c32e0e2f907cf8fa305ec4f704b28fbe21be613cc22181b304e60289091215242c535484c8fc429b452cc79a18cd31a816e007e058c0abc18f8a9400891bd4266c5c2808c00345c1432685b9⟩,
⟨6389,0x1a6c0db04601f00f005f02dc12208902080d803a019,34,0x4301181d223b5025a18e131bc05405f207db131a012820b8f9f1f460bd87da8f3431966334c6a00fc0b18157831f048f2a5002246f5099b170a16e4046001a⟩,
⟨6391,0xd3607d836c0fe07c034017c0b705802981400960488238110036,6,0xb0081f913123cd000d801a⟩,
⟨6391,0x69b03ec1b608c03f81f00d005f02dc1600a6050024411c08801c00d8040019,18,0x4bc94230f401ef0168825b0a3a63dcc1b980b301043a879a008c01f80068a9405b9⟩,
⟨6394,0xd6389984940f802c815807802000e806402800c,8,0x31e45d1c68e034a0b58353c6f50e76⟩,
⟨6398,0x69b01f80f807903c01b00d006302f816e0b005682981480a004b024411008003b015809004101b00a003a019,37,0x17d82e86350c0a40e4731c839a076b8b47060263e873918e1073063787dd0be4301044ac4be07bc0fb66334c6a008c1f6a3cd007e001a0abc18f8a940dea13362e142dc8e76⟩,
⟨6399,0x1a6c02080fc05801f,3,0x21503350679⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨6389,0x69b04501b60a003b81c20be05b82c014c0a0048810403a019,62,0x25018f2057c1fc8c7c8e600d3c18e8c7f880e05a263f843f14a22a2e253ca118ec0131a26184b38fcd1f8e63dcc7a813d0cc43fe47020dfe1c025710ae195c51e184f7079a18cd31a816e007e058c0abc18f8a9400891bd4266c5c2808c003463cc01f1826314e4f64c279705017819342dc8e76⟩,
⟨1479,0x1ba907f02000e405e02e01580a804f02080f807602000e806802800f,13,0x3d40b8e29f44a50f06093e5d1cbf5174119da5d0c24d063e⟩,
⟨6398,0x69b04cc1f80a004001fc0e105b810407c02900f8074032010,53,0x153d2b6c5870aa90be431bc39b07520eda31de171c0ee8d76074033b425997212e905d0cba0849a0bb21fc83f3069e1aa2353c6ab0d5f051c18e8407014205a2054000d80fc0b18157831f15280112023009e98cd31a8006801f05b81bd42e142dc8e76⟩,
⟨6400,0xd3607f023010007c83c81c20bc05b82c015a0a9050027812206102b012007803b01c008003a019,45,0xd1709743bfc67886462e865640c7603511d4812d08fb11e531e401ec03798de1f74042418100531aec2f906fd8dff1abe55a8b0d1470293a633404605b801f8006832695281ffe16e4c1d100f1e68176433118d4⟩,
⟨6401,0x1a6c13308c043a1f60a003f81f00bc05b82a414c0a004f024408203e01d8074032009,50,0x76d0d161e0c06783430d7f19da0e8054003db03f45804172051d1262078834f04b32e425d205b097462e865d04ba3835100f601bc03b801b01f81630326855e0c7c123c09e98cd003400f82dc0dea170a16e47cf8f341130176433118d4⟩,
⟨6400,0x1a6c0fe07d828010007f03841780b705802b41520a6050027812204101f00ec03a019,44,0x7b60e800fd17482c025d04498849a0d3c14746a88d4f1aac096c13919013200176400d80fc0b18157831f0089011804f433118cd31a8006801f0dea133602f05c291071f3e16e02dc864d306a60e88078f34⟩,
⟨6401,0xbc05c01f00f004001f00e806802800e,4,0x2e905d041d0049a⟩,
⟨6402,0xd3609984601f00a004001f00f2077038415a0a9048810407c02f00f8074032008,28,0x24f8397c73002be0bb4640444783cc0d3c3b646a88d4f1aac012813918cd31a816e007e001a0b1800f82af063e1bd42e142dc8e76⟩,
⟨6403,0x13309281f00ce02c815807c03c017808003e01d00c8050018009,9,0x174809b05d04656034a31f40b906a78dea⟩,
⟨6404,0x34d823011085001fc0f805f82f016e0a905202800b805802080e806c02f012007403200c,41,0x3a00bb41a106758d1825784a9875f1518095224c41e604b3127a5d2034f17432e822d841a50300011803f02c6064d0abc18f8a940ace027a19889e218cd31a8006801f05b81bd4266c5c285b9⟩,
⟨6405,0x8e81680ac05401e00e0048014,4,0x96633acba19741⟩,
⟨6406,0x40a0fe04001d80dc05e02d01580a803e01e00e0048014,7,0x3c1825a8abc19d65fa8c748cf2⟩,
⟨6407,0x40807301e00e0048014,3,0x129c4a68ea5⟩,
⟨6402,0x1a6c0fe05001fc0f807903b81c20ce05f82f016e0ad054828012204101d00d803a019,57,0x15c02992136477c8f071d7c2af025589412fdc33bcc8399061d80224c49898e90d3c33c832506441b0435f83238d893208640c0378077320403f02c6055e0c7c2b385c2013d0cc44f10c6698d4003400f82dc0dea13362e142dc941c306c60e8c501837201e3cd042a087e⟩,
⟨6389,0x34d82280db05001dc0e105b82c014c0a0048810403a019,55,0x3b8c77a135c2b2058a88fb11e51f7437ec6ff8e002ad451c0a4e9902320061887a8983a306a441c7ff900f1f3e1f6cc7f136129441988a9613c417082b38c7a93d93166629cc27981a317262b4c6a0f340b70123ca940dea13362e14b82864d0b7263cc05e003e⟩,
⟨1479,0x69b04cc1900a003f81c20b0050024408203e014807c03a019,42,0x75218de0b8e2f900ee8fbe09665c841ed97432e82640424d05d90fe41f9834f0d511a9e3558147014205a2054079a001b01f816302af063e091e0224046013d319a635000d003e0b7037a85c285b9⟩,
⟨6400,0x34d81b60d406403180c105b82c01520a60500270122036,8,0x1f8e260c86e900c201e3e7c79a1528⟩,
⟨6402,0x45c0b805602a00f0076038012008003a014,7,0x177c676049a09ba5d08b99172f⟩,
⟨6403,0x34d82290db05001c20b7058029814009102080f803a019,55,0x2a0868084a90b8038c04a799052e865d04b680986093425b4a9a85d90b8e07a8c8107f20d3c3cd000d863e2a50054017f080e051c35586a785ad02846334c6a05b81bd4266c5c2851d04b60b443ed990030705ff4c0480bc0c9a16e4046055e0b1800f807e001a⟩,
⟨6387,0x1a6c0db05001dc0e105b82c014c0a0048810403a019,44,0x3d4640833c8a722a2e22304c3011311fc2b38c81851d1a9e0a3812d814205fc0b440a807db320060e0bfe980931ea6334c6a001b011816e007e001a0b1819342af063e2a5037a84cd8b850b7263cc05e003e⟩,
⟨6389,0x6dc1c20c105e02dc1600a004f824410e061,10,0x70213dc1f824f107e11528304e6114c261841⟩,
⟨1479,0x1a6c0db85001c20bc05b82c014009102080a403a019,39,0x3b6878315c42e8e4f7024d0ace0a0619f42e38d4f04b620380a102d1319a02302dc00fc0034163001f055e0c7c54a0c04984427b26130c20866231ea37a84cd80bc170a16e479a18d4⟩,
⟨5893,0xd3605001dc0e105b82c014c0a0048810403a019,47,0xd281cc064a2e8e3ee83368f060cdc37f8ae298e912201f24a1787a01f5c40307cf87db0b8e1988c7a93d9309860e0c04984630826110c2118f331a83ed479a00fc003416302af063e2a5037a84cd8b852e0a02f032685b9⟩,
⟨6387,0x28206102b0150078038012007c03a014,7,0x33bc24f04b32e845dd8bba1773⟩,
⟨1479,0x1a6c07082fc16e0b0053028012206102080a403a019,31,0x640cc5685c731fc63cc147013d31f620381688150319a02302dc00fc00341630326855e0c7c123c5670b82170854d433113c40b72635050e8e06⟩,
⟨6389,0x3e01ee0c804001fc0ef07083381600ae0568280122087,7,0x47d8a7b0fbb25345b98a6814cf⟩,
⟨6395,0x34d814106602600c205d02d010403e01d,10,0x323013d00346334c6a17362ee863b0c791778⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨6398,0xd36078032014108003841a00b00568280122088020807c03a019,23,0x15706af899b1bac37a8c7d8d8906960d288f2839821b416e007e001a170a16e42af063e2e845dccb9b1774⟩,
⟨6395,0xd36050419c0cc064027808203e016007403200c,41,0x3a1078e0d246550d0b09662f902ae007705a4266c1388dea10a863ec1a8834b0694633404605b801f800682c60b850b7219342af063e0cc46350ba417722e845dccb9b177431c863b0c791778⟩,
⟨2951,0x34d81900a0838417e0b705802a4140091044010403a019,41,0xb871bf602240250271013a01bc05018fb25284a38c7f188b3072507080798cd011816e007e001a0b182e145670b840cc44f10c6a087e294454b0a6a85b92e6c5dd0c7218ec31e45de07a88f34⟩,
⟨1479,0x1a6c08c038417e0b7058029814009102080a403a019,14,0x13885c705a2633404605b801f800682c60b850cc44f102dc98d4⟩,
⟨2951,0xd3605041c20bf05b82c014c0a0048810403a019,10,0x7ff8b871f3e1f6c2e397362ee83cd05c205b9⟩,
⟨1479,0x69b01c20bf05b82c014c0a0048810403a019,21,0x18f531406264c1b98351ea23ffc8078f9f0fb6171cb82803e170e5288a6a95352a582e1079a05b9⟩,
⟨2951,0x69b038219006082dc1600a90500270122036,9,0x19002ff660dcc20984d309c613084b8f34⟩,
⟨6389,0x1a6c0c803bc1c20c105f02dc1600a904e02440c2036,18,0x4be189a1f8e53408750f4d1bfc570c9ee13d9170e3d44a940f9f212e3ff89360f34⟩,
⟨5893,0xd3605002300e105f02dc1600a9048810403a019,26,0x7e398f71bfc5718ae2097c314861047ff9808300c63d46f5099b2e0a02f02c60b850c9a157893615280b723e7c84b8f34⟩,
⟨6389,0x69b0322141070830417c0b705802a4122038,34,0x75d0a5414023bfc7830ed531d2264072d942f2846447c3d007bc2b8c5710ae28f0c306e61047ff980b30106018936152810963e7c84b8f3431e45de0bec1774⟩,
⟨317,0x6f5b4d819008e04602020e10580244110061020807c03a019,17,0x18e91dfe0d601a6039821b437f809e98cd31a816e007e001a0abc49b0ae285b9⟩,
⟨317,0xd36064028210107082c0122088020807c03a019,36,0x6900e8c68583db06940a302ae067600de01dc169099b04e237a809e98cd31a802302dc00fc003416305c2855e0c7c49b02dc97482ee45d08bb997362ee863c4c791778⟩,
⟨79,0x69b02820e105f02dc1600a9048810403a019,23,0x9bc5c3804f27b804f4c7a97362ee863342dc00fc0034163032695281f3e19881400ffe24d83cd02dc98d4⟩,
⟨79,0x34d80e105f02dc1600a9048810403a019,3,0x5c1401f004f⟩,
⟨317,0xfc03e41d00e707083601820b7,3,0x5524b4c15c4⟩,
⟨62,0xd360464082019,3,0x5dd801f1738⟩,
⟨652,0xd3608942820e4030010403e019,66,0x6318ff618fc18ac3a5034b1c5a33c471018de0b3c04f87340be517c82f50a4c0e5b285e462088f87bc2d9e60dc7da8ddb0ac8275817b02d200ee01bc03d90971ffc49c02c90d5f03121f6c79a07ce05a209bc07e18cd01180638344803e133616e0c6a001a2a4a37a85c285b92ee85d08bb998e431d863c8bbc0e76⟩,
⟨79,0x1a6c07082dc1600a9048810403a019,6,0x2785c7212e3cd093818d4⟩,
⟨652,0x69b02820e4030010403e019,81,0x602156813581ba0cbc0d0231f87830e201d48459474818e118c632a8c6f0be4251c4a686738b2527b23d44c2718080518159033b04fd05ec0b48037807b1fec18ac84b8ffe24e0376cbf517912ee66390c760e741d440ad402785921abe062479a07ce0fb60638a9282d104de03f0046173b018e0068c6698d42e425d20bb417552ee463c8bbc09d60d1216e001f099b1bd42e142dc8e76⟩,
⟨652,0x34d8141030010403e019,66,0x34089d31e0c3a908b28e90195463785f2128e25344f645928f51309e6028c1c18391c121f0c718028c056a6390c76173b2e425d20bb417ea2eaa63c8bb917780ac8031c17b02d2212e3ff8938062b009e16486af81891e681f383ed82d104de03f0046018e0d1200f84cd85b8003454946f50b850b726334c6a0e76⟩,
⟨693,0x1bd6dd4e9b04ce1910a003841820910440104050020,20,0xd2c3c1877f89312b8c57143d018371ffe602cc04099b212e3ff893818d40fb63cd03e71525⟩,
⟨1241,0x6f5b755b22d63e9b0280101078038410007f02080dc03e019,24,0xce2250c67884d91402167809f0aa71daa3bfcae215c5319a16e42b2067603121a2400d18d4007c16e0c7498e1⟩,
⟨1479,0x3645ac704001fc0fa07902f01640ac04d01f00f006e019,10,0xbf517e3157c2a606b80c7619e23ae8500859e⟩,
⟨2853,0xdd56b1c4ce10007902c01520a604402000fe07d02f01640ac04d02400f8078019,11,0x60e8a38111f1a382f502e3899b2a4a357cc760e76⟩,
⟨2951,0xdd56c842000f206c02dc1600a905302200f0048,5,0x183a28e0447c76a8bd4⟩,
⟨2853,0x6eab58e2670c804001e40e105802a4140091044021c0fe07d03b01640ac054024010403e019,18,0x1cf974c07b65fb8a970abe164a35c03428cf10cec266c84b952531c863b05538b6f⟩,
⟨5893,0x3755b21d3603c81c20d806482c0152091,9,0x16d82da651fca400fac1f6a3cd093818d4⟩,
⟨6389,0x3300f207103401940a004d025011004800c,5,0x179206de1d287168c7e⟩,
⟨693,0x6f5b643a6c13385001e40e90708330122059020808003e019,67,0x57009d90eff164a136478313d9309e62dcc1c183613f25b78b7007c31c363880c7a8c3019e22d946348caa18c663787a88e6817ca2f9015a94982e0a63a4c7218ec1abe0bd803b806f00f6425c7ff0b4e1e6816e4315804f0f9c549472d813e0b3c2f503ed82d131e40b4813780fc319a63504cd803e0b70023000d0e76⟩,
⟨693,0x37ada6c13385001e40e90708330122059020808003e019,24,0x290460d45f207bc31bc50bcc7082b51e68549417b02d20fb61f38168826f01f86334c6a099b007c16e0046001a⟩,
⟨6389,0xd3608903200f1070830416e0a004e8244110028,10,0x8c8069a1e9a3fdc87595c325343ed479a07ce⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨79,0xdeb69b013c0910300164082019,80,0x23a05070a630eff1c402c940df91e21402167809f0e5a23282e1ca3807c9197831a426c91651cd063d478313d91d486384c278eb51954318cc6f0f51307460dcc1c183617ca2f908b0911f1f580ad47fb062b009e3ff884b87ce0fb60b4816882f6051809bc4eb06620e1463340460fb50b7003f000d003e1bb6266ca9298df31c863b0c790b4e0b24357c79a0dea170a16e4c6a0e76⟩,
⟨640,0xd3603841820b7054828013e091,4,0x1ffc0a0093b8f34⟩,
⟨216,0x69b01c20d806082f41600a004f82440c0041,40,0x242a13a8c0d1819058e3ff476997fa300c105c96e84232132481c8ae0f4b01b02e0cacd14cd27405600a5f14262b3a54687da98cb319a63506ed848f1f844f1081c0f34050054946f50b85⟩,
⟨188,0x1a6c058027012206002c8104052019,37,0x141094820540428d0d09665d7425417742ee6144005e063e04b60bf83158709319a16e007e058c007c266ca928b4e0b24357c79a0dea170a16e4c6a015005a2023000d0e76⟩,
⟨321,0x99c41a07203480f00700300148090028008,8,0x1c4c12a4705878505380a3cbae8e76⟩,
⟨652,0x1c107903841a80c105b827c122087,6,0xb388ffc1ffa608cc28984c⟩,
⟨693,0x37ac0f207083041780b0050027c12208703c01800b2056024010407a0380148098048008,18,0x76d0eff2b8857149ee028c1a302f20bd3175f051e23f05538ddb278854946f50b85⟩,
⟨711,0x3755b7cd3603c816009f04881800b205502080f0064019,32,0x107e0214ae215c32eb84f70254028c1a1a346004600fc0b1800f86ed899b278805403ed82802a4a006806c0b4e1bd42e14c6a05921e68357c2dc8e76⟩,
⟨693,0xdeb69b016009103c01c80c00590240104040019,39,0x63e43df07f7051e5d78bd197a517900b1c15a85100a14096c17f00fc0b1800f84cd815005a2023000d00d801781f6c140004f169c63502c90f341d442f58a928dea170a16e46af98f2⟩,
⟨711,0x1bd608c04041820b0050025812208e04381e00c005902a01200820290120064028008,36,0x1c6c274c79d8d27300c2f207df0fa02f4c5fa85f2175f2eb663781368e7331c23c1841f8ed81dae3b5476d18f92b8c5710ae18f0c133654946f50b8531e416486af8e76⟩,
⟨652,0x6f5b4d810005802440f006002c8120082019,63,0x1ba0470826d2b1e459473402b51d482120c70957c2534339c75a98de26c637585f28be4240848249d516801b54622cc0518b73160608c146185130a06134c2613dc01f800f86ed899b31e43f089e2103802a00b44046001a01b002f03ed8280009e2d38c6a05921e682f58a928dea170a16e46af8e76⟩,
⟨652,0x37ada6c05802440f006002c8120082019,50,0x1bd887b16662a70010171d2fc85d70553826d1dfe2e806868d0b107e3b6076d02c731f25710ae195c51e180a3007e003e133663c82478fc220700540168808c0034193405e07db0500013c5a718d40b24357c79a15251bd42e142dc8e76⟩,
⟨693,0xdeb04041c20c103c016409204101b80a4032005,25,0x9d21c125fa80a7175c2eb616a47598f061dfe05b441f8ed81daa3b68c7c95c62b88570cae28f0c31e405406168e76⟩,
⟨652,0x1bd6d3602c01220780300164082019,55,0x57fc9e5121203fc52888a011e2238c37587f913aa25904d8cb380ecf24083f047fe0ffd31166028c0f18ac30b0608cc28184d309c61309ee02b5185a0a3000d801a1bb6266cc790fc2278840e006c00bc0fb60a000278b4e31a816486af8f342a4a37a85c285b9⟩,
⟨693,0x6f582000c105e02c014009f04e824410e0790300164082019,51,0x171c4db0aa718c62dd47830eff24c0563c752167231c255f075a98de26c6363c5f28be424083f047fe0ffd241236a8c0518b7303c62c0c11985130a06134c2613dc1bb6266cc7218ec31e416486af8fc2278840e0a928dea170a3b742d08599⟩,
⟨711,0x1bd6d36099c1fc0fc07803201000790240104052019,26,0x52a0a011d745f647830eff2ebc3a901368eb531bc211c5f28be401f816e42c6003e13365494c79015005a2023000d0edd⟩,
⟨1059,0x23011088741cc0dc06d03601aa0d00648274110087,7,0x4ac0af516e01f225b349641683⟩,
⟨79,0xdeb69b01600910300164082019,48,0x28ac44e4b71909c2cd84b7821196b51f823ff07fe988f1e76608cc059808300e60187df128e1f400b1cae315c32b8a3c3015a85991dba0a3005e00d81bb63f089e210380fb60a000278b4e31a816486af8f342a4a37a85c285b9⟩,
⟨188,0x99c41217804001e40e806801e00e0048014,5,0x94714a812a04cd9525⟩,
⟨216,0x197607e83701a00cd05e02c015a0a004e824411c088,5,0x41521a8530c8f2848f⟩,
⟨640,0xd91e9bf3a224b08083e41c20c0054012408203a,15,0x266c5fa08ac11b623b860c8f071d243c00b6596c72d9463b07860e76⟩,
⟨652,0x6b241f00720308168092041,5,0xb4f18383b58c720e76⟩,
⟨693,0xd9183f81f00800390160092041,7,0x291852c8c1c1e0e3b58c760e76⟩,
⟨711,0x1b22d63e9b849611806b02600b4018,6,0xe90d67002e15502a318d1⟩,
⟨1241,0xb0038010006102b813c092020,4,0xdb232d05f60bfa⟩,
⟨1258,0x369db210b802000e2068028013c09a030,4,0x1c3632e846708de⟩,
⟨1479,0xcbb04400a003000f8044018008,4,0x772091c128048f⟩,
⟨1982,0x92c3f410107c83dc1c20da06b83441920ba,2,0xb651579⟩,
⟨2518,0x334417e08c030413007f03b01c40cc06102080f4058027008803c014005,12,0x3be031cb910ab303b40c845528a7616ba006c1e50e76⟩,
⟨2518,0x6eaf3440fe06082600ec07103081040520240088028010005,27,0x76853d068c0d3c275804b03ca05f80a9812800a42fe05de0bb0973a2e5a3c1cc79048f08b4202c243844716ba632c00d8e76⟩,
⟨2853,0x1baa09401c40c204101600a4048014008803c014005,29,0x69203e25dd0baa84b3320e29d842a18da31bc3a88c7103ca1ce8210417e02a601b20348248045a10160b3c2238b5d003639d4c788e76⟩,
⟨2951,0x81428008002b010407e03001600a404001900b803c014005,8,0xd2407a818d03c20226006cb970e76⟩,
⟨2951,0xdd565d8220071030810405202400c8044014005,33,0x8621052238846f03ce06421a783508b8704b61600be597742e705f00bae975f2eb85d6c5928097012c0940052048f08b4202c1678487088e2d7407e0e76⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨166,0xdd566884cc24a04c01c40820290120044014005,49,0x1ea0740049859285d731b40c84552887014ec637805304b31ade63886a88d4f1c1239d0414825b0284160015300d901a45cd8bae97422e765cb8ba417292e505c9c5c3849008b4202c16795b52d8c111c6f518cb003603f02ab8e76⟩,
⟨309,0x4a0220071030810407a0290100044014005,83,0x4fa8b04156227aa571836e03d8026a04589d40ed413ac18800ef88e21abe18ac2ab8c6331bc3aa07530eac1ade1a24ada8862057a0164c668be231b438380c708a62f7e5ea0b910f0010a6215018f81da06340c845538a76091e006c6f78b5d0878025404b82a602da396c41488401ce8036424803ca05f8202cc6f883301a45ce8bbc17b82f9e63c859280960148026c12582cf090e11680a80e76⟩,
⟨309,0x25011003881840820290100044014005,27,0x1a480f8831f2eb4383825a81352ef063c81e50829164a0bf015300d21016006c0a80b5d0148026c04b024b059e121c22d0e76⟩,
⟨1408,0x22007103081040780290100044014005,47,0x386c7150cba11ba23044218e7431c46378c6d18d4319a02980ef84a81c0c19e44a4869d06340f345c2869e0d401240405801b02a037bc5ae80a40136025812582cf090e1168bae18f22ec25c84bad97742f965d7409a8e76⟩,
⟨309,0x11003881840820290100044014005,22,0x431082911c423781e70321154e1600be597c02eba5d7009a8097012c092c052045a059e121c5ae8e76⟩,
⟨166,0x3881840820290100044014005,27,0x99407e00a60aae633435598d431b46378c710e7401b25dd8bae98f22e565ca4b96813516ba37bc248045a10160b3c0a80e76⟩,
⟨309,0x2660a001c408203e01e00e0060020,5,0xdea170a2d7434f869e⟩,
⟨1408,0xa0030010004101d80e006001b,3,0x22c42fa8a76⟩,
⟨968,0x25208002080e006e030017008002200f0060028010006,12,0x7901a780ea83212eb85c84bad972b2ebe5dd0bae8e76⟩,
⟨2214,0x12904001c40d005102080dc052020008803c014005,24,0x174c21880118aa7099a239c34f03ce079a21a41e4037a0fee202c167975f2f805d70bba17cb2eba006c0a80483⟩,
⟨166,0x9482000e205102080dc0520200088038014005,56,0x9207981d00bc809c6175c6488a531d4c35bc6990d151c121d244510ce319c22e14556094c04a60e9c358869e0ee2225418e009501400258122880b059e5d70bb417482e5c5cecbd7175b2e705cacbd3175f2fb25d7834917742eba1fdc00d8150014c121423e8e76⟩,
⟨166,0x4a4100071028810406e0290100044014005,25,0x20099a2e4034f0e09079a20a441583c8114c0de8053047d09061fdc40582cf2eb65de8bae17742eba006c0a80e76⟩,
⟨166,0x252080038810406e0290100044014005,26,0x4310829154e238846f069e079c0f3418e0097012c092c05280a610160b3cbe0175c2e565d7cbe586922ee85d743fb8e76⟩,
⟨968,0x9482000e206802800e80600200088028010007,11,0xc7010c038f11ba0948125972b2ebe5f2cbae8e76⟩,
⟨2214,0xcbb04a416e080038810406e029010004401e00a,37,0xe090ed621e067189b806b81d5034f001306420de810f021810165d6cbae1760045e3ac01e408431ce86388c6f18da003463c8bb084900000029834917742eba0b3c3fb8e76⟩,
⟨2518,0x197609482dc100071034013808203701700a404000e0068028010004,29,0xbbf110a08144738512071e1a3034f00130642202cbae17c52eb65f2c34917742eba1fdc00b822f00003ac0c6f18da003463c8bb08e76⟩,
⟨166,0x194809482000e204101b80a4040011,46,0x21b0008112a21a44eb0245114c54946f50487090a120c1e408431ce8632cc7118cd26be63788df11aa31b40060000001a014c1a483fb880b09200b3c19b171d2eb85cacbaf97742eba6370c6f98e431d863c8bb08e76⟩,
⟨968,0x36440f00700180090041,4,0x17c863785ae0de5⟩,
⟨2214,0x26711203fc1ec0e106082dc13e09d04b025010e021,19,0x471c9c511f423204d8c9e493d920544200c5f18b2309c607cc12873b0e6254d49d013d5⟩,
⟨2518,0x4041c20d905f02dc1600a004f8244110087,7,0x608cc030ff921d45a74b2f8fc2⟩,
⟨2853,0x19d0070830416e09c04c821c082021,22,0x86f14bd27b83f5c4eb12cc220643e47a613c41f84198892d0f9e0c581c0c31598cd0e7654a081b0b85⟩,
⟨2518,0x4940e106082dc14009f04e0264122087,15,0x4378a5e93dc1fae2758966110321f23d309e20fc22a5040d87cf125a⟩,
⟨2951,0x358e24a11488743d01c40c806301e80e106c83501900be05b82c81600a80520280138099048823810e080,21,0xa002e14266cb668dea281a37ecae9945421d443a087590e10404006c00b8f9e308262909a60e76⟩,
⟨3752,0x19d107083641a20ce06402a013209104000dc060005,24,0x2f0e5d7c161830f05a639283ec81a217c463706318caa31be6390500129425340230c6f18da31a8357c9a60e76⟩,
⟨3795,0x6b233a20f806603201500370180050018005,16,0x2ebe008c0a8030e05a639283ec81a217c4637063198df01186368c6a0e76⟩,
⟨3795,0xce888843e010007903841b20d406803301900bc05802a013809904682000ec04101b80c0028005,14,0xac694f3168e2800c720ed323ec47bcbfd8d5f26984d041cc0e76⟩,
⟨3795,0xce8888443a1f00f004001e40e106d83641a80d006402f81780b205802b815009c04c824411a08003b01800820370180084028005,8,0x2a2046386ec91e52c883b4c39d8731⟩,
⟨2951,0x7041c20c105f02dc138099048821c082021,74,0xd20020100c5d700a8030e05a639283ec8be231b8637c75798e4168e571476983981f743aa07030a1d1d805c1c96f09861f983f107e50b8726824d306af92c925a04b282698f4f1ea2440c83090f925a46284c45980a2ff64138c47985430266104c279850309a6138c26073b0118005ca941036170a1bf03740e7231c26378c6d18d4164a3e7892d0e76⟩,
⟨3752,0x69b41f80f80780320100072034016009204101b80c0052005,15,0x53877f88062eb85d840b0030f02a00230c748e7231c26378c6d0e76⟩,
⟨3795,0xd6384a41f00e703b01a00b0038,9,0xed5147e5f64c790e1e2ebc5d84c708e76⟩,
⟨4055,0x6f5b58e0fc07802000d00650278124060005,7,0x2fb40bf0e901dfe63c8c7498e1⟩,
⟨4055,0x6c8b58e0fc07c03c010006502d016009e04902080dc060005,11,0x6e47420f0013d02708bee0fd7183a5c287578e76⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨3752,0x674449410107f03f01f00f0070836417c0b705802801320910438200082030,39,0x5f644f40e0c1c2c3f5c6550e411ea25a24c0418a9209241387f087d91d5030745f118dc1aec637c6de970a1d5e6390500099b1bd43804b2f9341267a357c00b98de31b463507cf0e76⟩,
⟨4055,0x364212907f03f01f008003901a00c8038,14,0x52a0eba1c803b54bec8e091dfe3c18c79175e2eb65d84c748e76⟩,
⟨5204,0x19d112503f81f80f807802a013208003901a00c804902080e0060005,16,0x1bde37a871f099b31be38504df98dc0fb2057c7eb98e131bc6368c6a0e76⟩,
⟨5497,0x34de24a08083f81f80f80708200092041,7,0x303c6f518e41336637c4df98dc⟩,
⟨6389,0x8240fa0710340194092005,2,0xa70156⟩,
⟨6391,0xce889282020fe07e03e01e00e105402000d004902080e0060005,17,0xfd71d6063d477f98f22eb85d840b0015f0fb255e461698e931c26378c6d18d4⟩,
⟨6395,0x19d107f03f01f006803200dc052027,11,0x638873a09fd1c3638583ba18e131bc6368c6a0e76⟩,
⟨4055,0x33a224a0db03f81f80f805f02dc15009e04e0258100072034019008203801800a4048021,17,0x62b0cc0295431c86661d8037a84c4899b31f61e4039f8fd731c26378c6d18d4⟩,
⟨6395,0x1b2112506d81f00f0072038417c0b805b826412c08003900d8052021,8,0x1042398038c8def1bd426344cd8e76⟩,
⟨6398,0x358e0fe07e03c016e08003c81a00ca04401e00e006e03201800a4048014,10,0x714874d09583a4077f8e2d13fa1fa8c7498e1⟩,
⟨6398,0x1ac709403f81f80f807802dc100072034019407803801b80c0052005,13,0x7501e0063c876a8e8431fc1e1003d8074053a1cfcc708150⟩,
⟨4055,0x33a224a0db03f81f80f8078038417c0b805b82a013c09c04c8258100072034010407803801800a4042005,20,0x14a8280475d0ed52fb23bfc78318f22ebc5d84c7f18fb1c603f5cc7498e131bc6368c6a0150⟩,
⟨6395,0x33a20f804001cc0d0038,12,0x2fb863c852a0e161d603a987528e3f1c586378c6d18d4⟩,
⟨4055,0x19d112504041fc0fc07c03c01c20be05c02dc1600a804f027013209104382000d004101e00e0060021,27,0x37bc6f50e5d31c826344cd90f61fc6637c4ff0be331b81f647eb98fb31ee005cc20981130be60508818ea80e763e7881b0e76⟩,
⟨6391,0x3900e807083601920b00500264122087,3,0x43d87f18f9e⟩,
⟨2951,0x1c20c105f02dc138099048821c082021,30,0x5f195791c9463dc72d8fd730be3d84c0a11031d50570cae295c62b881cf05c39528206c1bf037686e80dd42c947cf125a13ac2e1439d8e76⟩,
⟨3658,0xd6483e01e0069,5,0xe461d243ac4c720e76⟩,
⟨3752,0xe8070832416e0b004c824410e021,6,0xc3098f722e44cf439d8731⟩,
⟨3752,0x67441f00f007082dc160099048821c0d2021,13,0xe601830309c5f10ea831be392872d98e131bc6368c6a0e76⟩,
⟨4055,0x69bb3a224a07f03f01f00f006402dc1600ad050026410e0700340104070030,20,0x144a3b006f50eba2fb825b84cd87d91e0063c84fe81601cd0398000b98e131bc6368c6a0e76⟩,
⟨5497,0x19d108003f81f80f807803841820b7050026412208704001e00e20680248104070030,26,0x7a88caa1ffe2fb4a2a08e003725f3c73a18e41e0e3c00c790e701dac3b5400b8b8531c26378c6d18d41f3c4968c7d8e76⟩,
⟨6391,0x6a6c2000fe07e03841820b7054828013209104382000f20710340124082030,29,0x17cc11bc5f6465e0bed13b62d006550d5f1ea2440c7ff8f61206c63a4c708f9e24b46390c760e7431c427f44cd8dea1bde2e14c6f0e76⟩,
⟨4055,0x1a6ece884001fc0fc07c03c01c20c105b82b4140099048821c1000680248104070030,22,0xc7a8eff2eb805c00af94540fb263dcabc8dea1bde3f5c6168017170a63a4c7098de31b4635092d18fb⟩,
⟨2518,0x1a9c07e03e01e00e106082dc138099048821c082021,31,0x18ac33006390ccc36a8c04981422e44cf48308be21fae5284c6898dc0e621bf037406ea31a827585c2873b170854b0a9a94d5170e3aa092d0b25⟩,
⟨2518,0x7e03e01e00e106082dc138099048821c082021,17,0xdea13361c644fe8b491dac63b0c7218df13ac2e1437e1535170e3aa092d0b25⟩,
⟨2951,0xd64eb1c4940fe07c03c013208003901a0082038,21,0xcfe145e274850189f7133637a8bf817dc1cea37bc78398f21d463a4876b18ec31d65c30c720e76⟩,
⟨1258,0x1b4ed9085c0100071034013c09a030,2,0x63484ea⟩,
⟨3752,0x4581c40c403d01d80e506a03301900b10520240112086,4,0x281c454cae98f10⟩,
⟨4055,0x92846022c11286c02000ff07d83d01d80e106e83681a80cc06302c414809904b0240112086,22,0xb2e1621248445387540dfc1bd45494b7f954125c84bacc2b98a326825a3cb3897082fec46dc8db0f14⟩,
⟨3752,0x12508c04582250d804001fe0fb07a03b01c20dd06d03501980be05c02c414009904b0240112086,24,0x2c4250389211155229c3aa0b6915ff2b4457f47eb92c9253c615cc6093412d1e59c4b8418132fec46dc8db0f14⟩,
⟨4836,0x8b03dc0f407783b01ca0ce06202c415c0a4,4,0x2a165338a0716dd⟩,
⟨5204,0xd64838010006102f014004001b,7,0x180c36c86dc2f7063c8c7618e4⟩,
⟨5497,0x1ac9ce888c02000f907a0360116037,26,0x3e90315293a3a3c72d8be32ac8553cc5791b7237046d81990b211d463ac4b86176131e463b0c7211be2ae056d49af91aa⟩,
⟨6391,0xce885002000f907883b01d00e707083601a008b03e818406e02f,13,0x145e0f8c53d83f309330d42225439895b513482c849af91aa⟩,
⟨6391,0xd64e7441f20f507883a01c20d004581840b2037,42,0x67f04ce1276250c25809a914e82228c7b88660ebe21e473e8b571a9c35588db91b8236c5de0bf498f213482c8450f15b526be46a86af8ebe2da83884b720e751d463ac4b860f002e2863b0c720e76⟩,
⟨6391,0x35939d107c83d41e20e1064822c0b2037,52,0x19fc2ac054b8e82195639f4a7b94e929ec24cc34b09b616de3c1ca9518a1317862c0c5698aa027a54946f518f72c1c46e039897782fd25fc0c790a1e2b6a39d47518eb131b846f86af96d42dc82a9c780171431d82c849af91aa2c4e6390b860e76⟩,
⟨6398,0x359207d03881940b2041,10,0x67f0a9716cc2d4871497e931e463b0c720aa7⟩,
⟨6400,0x5f010007d03a01b00b603c,3,0x35ac54e0aa1⟩,
⟨6402,0xe603c41ca0e106e033411604c,5,0xc572c9458f88ce91bb⟩,
⟨6403,0x11083c41ca0c105e02b414808c,3,0x4740a6294b8⟩,
⟨6404,0xce8047813c09802f00dc034019,7,0x13f426b06760cc41c2859085ce⟩,
⟨6406,0x8f017807c037010007c034019,2,0x27e84d6⟩,
⟨6408,0x11283a01b00d006482c015208a,2,0x8588f14⟩,
⟨6409,0x358e2300f807183501a60c803a01a00c906383141600a9050024410c070,20,0x29e848c88fd0f302bbe3a1cb4a0eac2d063c7c892146c1e5848b486d10ea30ae513088f9148⟩,
⟨6410,0x14e06701b80c205b028013c09a00e,3,0xed465b0c30⟩,
⟨6411,0x7f02000fd07883941b60bc,3,0x5aa4acb1591⟩,
⟨6412,0x8002020fe07c038017a0ad,3,0x56cca5f14c0⟩,
⟨6413,0x7f01fa0fa07603941b80bc,2,0xac916e5⟩,
⟨6414,0x69bc1f80f806d832009a005,13,0xc721e0006c4c760c071a0c6390c6f8be331b85a006bb168e⟩,
⟨6415,0x1b23d3683e019005a0100064022005,8,0xfa5ce82c685a631e43b58c76008c⟩,
⟨6416,0x266125050022005d01e00e006002000f806c02200c,8,0x78a0ce834f0cd31b0437a8b630b21⟩,
⟨6417,0x1a6ece8830417a0ae,3,0x5284ac014be⟩,
⟨6418,0x36420fc07802040c204101f00e0060020,4,0x1cd01a905ae8e76⟩,
⟨6419,0xdd585001fc0fc02080dc060020,3,0x1a587838f00⟩,
⟨6420,0x37520fe07e02040e2041,3,0x3be45b38b66⟩,
⟨6421,0x6701c20d505e028013a08c,2,0x9d511cd⟩,
⟨6422,0x3645ac70fe04001fa0f1072835817809d,4,0x2ce44eacc8593b1⟩,
⟨6423,0x23802000e8068022005,3,0xd0804a80fd⟩,
⟨6424,0xd37892816207903881a00c2019,46,0xb2c13e919563190b0b0a441cfa32c46368be31c42239c47216c611805f3c7118e3c1e0e266cc790a4014962d2451f058931d863906bb0e7531be293cc6e98dc1266543c5be8b772b6a163076e8b5e164216b074e8e76⟩,
⟨6425,0x99c2f014004001e40d005902080c0040017,5,0x6b014a8145828e0a59⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨6426,0x35921e008003841b00d0067828013a060,4,0x2ca84eb46eb8dd6⟩,
⟨6427,0x337623107c83d81820be05d02e016e028,12,0x293e3ec83eb87dd31a46374c7218df31b8634478b91bd⟩,
⟨6428,0x1a9d0fe04001fe0fd07283841be0c104001c40d0067,18,0x6348ccb18c839f4ac615c019745a0465596792cb05f3cc7918ec31c8637cacd16e5⟩,
⟨6429,0x9401c40d003801b80a402200a,3,0xb3c156045a⟩,
⟨6430,0x337424b070830414205b,3,0x35d09cd13be⟩,
⟨6431,0x337424b070828413205b,3,0x35d098d1315⟩,
⟨6432,0x19d106002a0072019,3,0x1ebc2bf058c⟩,
⟨6433,0x6dfb6461a807903a01b00d006482e016e0a904b023810e006,7,0x4318b6d01ff1f003e0c7d41097⟩,
⟨6434,0xd6488c01b40d80680324152087,3,0x3e107d4170c⟩,
⟨6435,0x3755ac707482a4120070,4,0x29363a30c7118e1⟩,
⟨6436,0x358e0e906482a40e4070,4,0x1d0e5200a3f9481⟩,
⟨6437,0x34da0e905481c80e0048,8,0x1d1a5c30c7218df17c46490c6f18da⟩,
⟨6438,0xbf02000fe07a03b01c40ce05e,2,0x6c50e3b⟩,
⟨6439,0x3755ac70b803c0100071037013c092030,4,0x11bc2fb460f8e76⟩,
⟨6440,0x4a00e206702080dc052024,2,0x3fb8741⟩,
⟨6441,0xb0038010006102d8140036019,5,0x5780c021b703028604⟩,
⟨6442,0x6d3b64210007c83941c20d80668324170087,7,0x617cc5690c22aa45820aec1629⟩,
⟨6443,0x16004001c40c205e02e0124040019,3,0x1b542cc0bf0⟩,
⟨6444,0x1a9cce886a01d00e505b821c090028,6,0x7c00fa817c41f64c6a18dc⟩,
⟨6439,0x1baad6385c0100071033813c092030,3,0x649c65d0e9d⟩,
⟨6445,0x3591a9b133092c2000e106c030416e09f04381e80c004c,5,0xdad2c72593c6218c63⟩,
⟨6446,0xda76c8b58e10007c83681b00c905c0280132087,6,0x7c38f6b2c523e94c70970a⟩,
⟨6447,0x6f5c1c208003c81c40d00670308104060027,7,0x33406a188c10f1c1e34be797dc⟩,
⟨6448,0xd3704a013006801c00c0052026,7,0x151800b82d100ee0aac39f8338⟩,
⟨6449,0x6d3b6420f907083681b00d00648318182088,9,0x18ae2ac06180c2e985c226a58a4ab815c4⟩,
⟨6450,0x3c81e20e806d03601a00c906082a414c087,2,0x8479466⟩,
⟨6451,0x37af9a4cbb026012006502800f007003201800a4040005,10,0x256809b1c4c092c068807908365cb4bb08150⟩,
⟨6452,0x1ce07703781ae0d00678328122087,3,0x48608638fc6⟩,
⟨6453,0x7e01f20f407403601ae0b7,3,0x558caa01529⟩,
⟨6454,0x33760c806002d815003a,3,0x23a04798b1c⟩,
⟨6455,0x10007f03881a00ce05e028010406e030,5,0x17cc2fda23784e98e3b⟩,
⟨6456,0x5c01000710328134092030,3,0x23385f58c10⟩,
⟨6457,0x1c008703c8164082019,3,0x16482d60d5f⟩,
⟨6458,0x69b01c009e04c01e4082037,13,0x491327213f401f00fc0e14155c00d0f34319a1988c6a09a4⟩,
⟨6459,0x1e60f106882a4122040,5,0x152525382c44b840b21⟩,
⟨6460,0x88443a0f607903c41d00d106303041780b0056829814808c,4,0x287259a0c8191d0⟩,
⟨6461,0xdd483f81f8079030816008203801b80c003e01d,7,0x5de04f9062e0d462d7833b062c⟩,
⟨6462,0x3081340920410120074010005,6,0x109743013a04ec0d100fd⟩,
⟨6463,0x3755b2113388c03f01c008003c41b00c105c02c0140078,6,0xb780a121d9e3b544cd9525⟩,
⟨6464,0x1ba90a483f81f808003c816c09a041,9,0xa9f18ec35c055397e41e0c3bfcbc21789⟩,
⟨6465,0x6d3c2020f206081e00e4070,6,0xae38ea01cd439d07518e76⟩,
⟨6466,0x4fc26606601fc0fa060,2,0x7820dea⟩,
⟨6467,0xda76c8425004901b80c005200a,2,0x40e830e⟩,
⟨6468,0x6c881c006002c8158092019,13,0xd781ac02c8467e0cf90b2616546af8de731a86368c6f0de5⟩,
⟨6469,0x1b4ed9083c41d20a9,3,0x5b5ca4a9493⟩,
⟨6470,0xdeb81b0078030016809003a005,2,0x1b0809c⟩,
⟨6471,0x125081423807e03e018407c03b019007c03a014,6,0x2e00d650bb2127853b17dd⟩,
⟨6472,0x8240880290120074022005,3,0xe8167808c⟩,
⟨1995,0x33a20f105d02c4122028,2,0x93c87cb⟩,
⟨6473,0x4cc24b078834412207a,4,0x2c9e3b9094b9295⟩,
⟨6474,0x34de19806d0330140099044021c0b4005,16,0x36a31c49a58dbe17bc63c87b498ec1a4433f869f18e418c8637cc6e0d68⟩,
⟨6475,0x4480da06802e81600a004d8244110087,7,0x46407e20f4521d446a8c041819⟩,
⟨6476,0xbf02000fe06e03380ec06e01b,2,0x2fd09fa⟩,
⟨6477,0x6b240b00500248110052005,9,0x2c500f02058758978931e463b0c720e76⟩,
⟨1370,0x8240ca05501e00e0064005,2,0x2ad0100⟩,
⟨6478,0x99c46010007e83dc1e20e807282f01740b0,9,0x16ff2af853f4c8595962dc2628cc5a98bb⟩,
⟨6479,0x6f582020f806081f00f0070,7,0x572077f8e6c1db43b5cc790e76⟩,
⟨6480,0x10a01e40ea07201b80a4048008,5,0xe0d054838b4baf8e76⟩,
⟨6479,0xdeb040418207c03c01c00c2005,3,0x653c0e598f2⟩,
⟨6481,0x4ce19108003e41e80e806082f01600a0,8,0x14226140c56180a3010266ca941525⟩,
⟨6482,0x33480e10608284030010,4,0xaaa106c98e926c⟩,
⟨6483,0x4001fe0fa07c83d81e40f107703781a00b0,6,0xb6796e72dbe62f8a7896bb⟩,
⟨6484,0x6701820a004e826812808c,2,0x8e193a0⟩,
⟨6485,0x6eab58e1f807c83c41c20da06c03241820b8,5,0x16722b6c5538ae198ec⟩,
⟨6486,0xcbb044012008b02800b403a008,8,0x4a00df022f073116424d7c8d5041b⟩,
⟨6487,0x4401160500178074022008,11,0x4a821804960948199073108c22c849af91aa⟩,
⟨6488,0xdd565d82801280800384132090045820007802f0148044010007,44,0x3154554878d92ef17c43880331081a108c1d583350ace05560bf04c8869e045c10e440583320e6263842308b2126584c74ada935f235439d0c7118de31b43cd07da94a131b8637cc7218ec236c46e08db8e76⟩,
⟨6489,0x10e03a01b00b00548280132088,3,0x4420c1a9811⟩,
⟨6490,0x46010007c83c81d00e106d03601700a9,2,0xa451559⟩,
⟨6491,0x1a6e08f022c0b205701b80c403e01d,49,0x931141e4b3088190fb301654948a191c01e3a10786f5054617f41658a3b040408361f4c22f07ff10a229cc1e605d9074613586af91b7237046d88ce919e0e623cd07da95b50cec2c849af91aa319663348df09330a0a349cc6f8d3e⟩,
⟨6492,0x2000f9079036016e0a9050026412208b,8,0x301651c08e0119d233c56d49af91aa⟩,
⟨6493,0x11803e41e40e106c030416e0a9,2,0xae21470⟩,
⟨6494,0xd37044011607102480e803a011,11,0x2144cab837c08fa09383988b2126be46a81680332⟩,
⟨6495,0x1bd7dbe668b2ec0f1048022c092037017007c03a011,56,0x314461aca7b0c571cfa65180a880e90000526c6318de5042e1e783e98f0c08f411f06738245328618b8cab037c08bc21448db91b6233a46ecada98e131bc636879a0fb52e5a5d1cbb097780c7c2c849af91aa1ce829ccc6e18df31c863ac17c873123700b401990e76⟩,
⟨6495,0xdebedf3345976078824011604901b807c03a011,51,0x32787410d8f07560e7811882260000526ca330caa012a1f4c786047b19ce0914ca1862e32ae0ee8230995f05a046dc8dc11b6066446788dd87312b6a6384c6f18da1e683ed4b96974e2ec25de033b0b2126be46a873a18dc31be6390c758e76⟩,
⟨6496,0x37ae08b038012006e02f00f8074022008,31,0x5f14bce8c9217842efc6578d8d19aa08241d5839e04620898000009507040914cab8fb506641cc4b96974e0cec0ee8317046116424d7c8d51778⟩,
⟨6497,0x6f5f59010007883a016008b02880dc06002f00f8038012007,21,0xcaa193c32bc7410d8f07560e781188210233c46ec39898da1e683ed4ba7067616424d7c8d50ce7⟩,
⟨727,0x6f5f69db2207883a0192099045814406e02f00f8074022009,48,0x31163758c1c933d224a06446f2952519a464406c4991701740000cb082d719ce1cc4c7098de31b43cd07da89a42e5a5d1c31f11be07740bd8786062e08c22c84bbc14660fa60b3c19911b8236e46d8c6e18df31c856d49af91aa⟩,
⟨727,0xdebedf3345948078822c090037017807c03a011,66,0x2110dea19485494a261125264661b4c1d189e314653dc74116d80756517cb0482311b1e318c000039e06fa02941cc833a05ae51983e985571e180b3c16702f60c5c65801dd0461236e46e08db0332233c1cc4ada972d2e9c5de074e867616424d7c8d50e7431b858945f118df31c863acc7098de31b43cd07da8e76⟩,
⟨6497,0x1bd7da76b202000f107403241600a904582200a0038016807c03a011,39,0x60e8c51912529ec549473e99102c1665180a89917017432a800003bc042c0ce8199073131c26378c6d0f341f6a123cb9697472ef018f8c6598cd237c6370c6f845e16424d7c8d5037c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨6498,0xdebeb202000f107402c01160510168074022005,24,0x30d0627c62b8c6329ec31ac73e8d89328c054405d119d23761cc4c6d0f341f6a5d1c31f045e16424d7c8d50ce7⟩,
⟨6497,0x1bd7da76c8b4800f1074032411608101f00e005c02d00f8074022009,44,0x307462308928dd7267a4c74a928de51bd433546c7839e04200000cb102da19ce65843cf07d30aae0b3c16702f6236e46e08db03320e6256d49af91aa31c26378c6d0f341f6a5d38c6691be31b8637cc720f0c⟩,
⟨727,0xdebedf01e208b01b807c03a011,54,0x680e1b0f3c2e98cb10025328c054407e8000042e655812299611e1818b81be045e2c4a21445f102d73194657cc6598cd14e646f8c6e18df31c839d0c7591b82b6a6384c6f18da1e683ed44d2048f2e5a5d84bbc063e0cec2c849af91aa05f21cc41990e76⟩,
⟨6495,0x1bd7d37099c15008b04081c00a203a0170074022005,34,0xbe08c3f028231ac6c204b4019e0344167809202a21f4c42891b7237046d819918de31b43cd07da976114b42438ada80fd01741cc431f0b2126be46a8ba38095⟩,
⟨6497,0x1bd7dd5899c1e20b104582040a203a0170074022005,50,0x9848dde09445a2cb558dd61bb25704b231888317461e4c34186b30d2315cb260c641e0019005d086451a3033f830198df1bc86370caf946616ee46748dd95b51d3a339c7861917069603f404a8d8919a402e8398863e16424d7c8d51747⟩,
⟨6499,0x3757a6f08003c41a00b004581740b401d,35,0x5630a298e8f1d1a62e8a7994f6311c61ac6270c4b18ae3134b26159a18c83c0032006451a3033f8b8618e41cea637cc6e98dc233a46ecada935f23543a746c48e76⟩,
⟨6500,0x353a10007883b01b80d005802a411604c,12,0x314453d8c358e8d18ae5c30c720c6431be46748dd8e9d⟩,
⟨6501,0xdebeb275399a208003c41d80b0054822c0c005d02d014404801b00a0044018005,26,0x9930be230bc60e817098a031460094a7b0ba103323a3467f06031bcc5c30c720f341f6a2c849af91aa091e5ce874e8ce7⟩,
⟨6495,0xdebe9b81e20b004582040a203a0170074022005,50,0x77f18ba2d9a5668c3598671e00315ca4a94933246318ccb1196532c831ac6c20e7d01240544caf8851233a46ecc6f18da1e683ed42478e9d19ce3c3048715b5322e0d2c07e80951b1237a866900ba0e6218f8590974726be46a8c6691be⟩,
⟨6498,0x23108002c015209f04e0240116060,19,0x509878e12fc27b846a0903985130503ed48dc119e1bb64f10a928dea2b6a4d7c8d511b1⟩,
⟨6500,0x2210e603701b20d0066832011604c,5,0x15e71896313c8ce91bb⟩,
⟨6501,0x1ac811087301b80d9068032011604c,5,0xc6332c8636879a0fb5⟩,
⟨6502,0x1b23d37064014009904581c809a04901b80c003a008,23,0x94023d037d083647003e98310236e46e08db0332233a467839895b526be46a8c6598cd237c5cb4c7918ec⟩,
⟨6503,0x3647a6e07c02c411607202c00dc022008,18,0x41a023b0fa6519876b09ef236e46e08db0332164256d49af91aa2ec263c8c760e76⟩,
⟨6504,0x6c8c4ce10007c83c81920b00500264116088,18,0x87d92cc302c4f7050718af1e4e4404aa31627267c3ed499615b526be46a84cd9525⟩,
⟨6505,0x8002dc1600a004f8264116088,8,0x2200608c97791a8278856d49af91aa⟩,
⟨6506,0x3647a6e058822c0e404901d00dc03a011,16,0x28cc3a483e9995e062046dc8dc11b6066456d49af91aa2e5a63c8c760933⟩,
⟨6507,0xd91899c1e00d806482c413208b044020407c038,28,0x26484424c20183a302c4ce4b138ed41d922d9445c0e92236e46d8c6f18da1e683ed4c7598ec1266543c5bb8b7c164256d49af91aa⟩,
⟨6508,0x3647a6e13383841920b104c822c110037,44,0x85ccb0824532ac0df04289960059e1f4ca330e9d32d60be433b062e0cc4188c869133d185a46dc8dc11b606641cc4b96977831e463b04d2093316ee2df059095250836632cc6691be24b456d49af91aa⟩,
⟨6509,0xdebe9b84421e007083601ac0d406402c412008b03c01c00c004801b807c03a008,23,0x339ccab0dd410a259b4cb00bd52e5a543c5bb95b5164254946f5135f23540be420d98cb319a46f83988332⟩,
⟨6508,0x3647a6e078838416209904582200c0037,61,0x75309c612d44a68ea6062065b4979051d2588134c88190fb0cec622cc0b063e0cc462b8c5598af0c464348aa3134c1dac20dc72d823b059e1f4ca330e9d236e46e08db03321e683ed4bb0976e31e463b04d209332a1e2ddc5be0b212a4a106cc6598cd237c4968ada996c1bd44d7c8d50e76⟩,
⟨6509,0x6c8c4ce0fd07803601620990458220102037,23,0x52788849324308060e8c0b18af115c3b2476b0b65236e46d8c76093316ee2df059095b526be46a8a928e92⟩,
⟨6510,0x1b2313384001f20f207083601820b80548280132088,6,0x884983a293c51accae9525⟩,
⟨6511,0x99c3300f207403681b00b80548280132088,8,0x2ce260e897912c42212440c87d9525⟩,
⟨6512,0x3647a9d070834419a08003b81c406002f,8,0x113c32ac471963919ce5f3cc7918ec⟩,
⟨6456,0xd9183c01c20d806402c413208b044018006e01f,64,0x2588312c87d98881bb03758cb8164718c864e04d10b63170e39c0cb70c162e1e39d4c6f888a17c6637475698dc10cc0c888df18cd14e8188c4380aac0d2418b834f196d236e46e08db03320e626378c6d0f341f6a63acbbc17cf31e4543c5bb8b7c2b6a37a845c0676126663b04d20b2126be46a87490e76⟩,
⟨6509,0x6c8c1e00e106c8264116037,4,0x13de4d306af8e76⟩,
⟨6456,0x36460f0070832016209904582200c0037,47,0x1a4853a0b650f2e39c0cab837c32dc11f412702d02e1e106c1888be331ba188cc658322237c1980331193821a465b474911b8066446f439898eb2e5a5de0c7918ec1266543c5bb8b7c16424968ada95251bd44d7c8d50e76⟩,
⟨6512,0x375797613383c4162090045820407402e014007c03a008,20,0x85ccb0824532ac0df03cb03320e625cb4c79093307f85198ada935f23543ed453a11b8⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨6513,0x6eaf5920f207883841b00d006783341900b104c822c1100790300138098037,31,0x312cc3712c41932591c87d8dd81e0e1a545b687312a1e18b831198cd16f82ddc331032228cc56d4499833221a454946f50b2126be46a8bbc18f2⟩,
⟨6513,0x6c8c1e20e106c032016209904582200c0037,64,0x2ac43c1c6eb8e5c1dac36346c7997107560e781188226000032ac632009508f611e8673824532ae0ee8cb8062e05a00be433b062331960ff033118cd06222f8c1910fb506641cc4b96974e2ef063c8c7609332a1e2ddc5be0b2124b44348a928dea1d3a5198ada935f23543ab4c6f98dc2e1e6374cb60e76⟩,
⟨6514,0x1b23d6483e41e40e807083601a00b104c822c110060,28,0x27205a20b2192c41ba8375887d91ad311661f8c11181625e462b8c5598af220254e4a878b7716f82df4ada8b212a4a37a89af91aa⟩,
⟨6515,0x1b2307883841b00d006482c413208b04402040c0037,34,0x8dd1673141e4bc8962110321f63760783869516da3b58cb9170f31be588cc6e98dc32d81cc4c7609332a1e2ddc5be0b7e16424348a928dea28cc56d49af91aa⟩,
⟨6497,0x1babd37099c1e20b104582040a204801b807c03a011,28,0x43a0bf012280000ea80df0cb0885132c00be416783320e625cb4bb098f213482c844998e9d0fa646e08db91b628cc56d49af91aa⟩,
⟨6516,0xd9183c41b00c9058826411608804081800a2037,22,0x20699610c461988c6691be1bc865cc6738f341f6a63b05bb8b7c164256d486915251bd44d7c8d50c2d⟩,
⟨6517,0x6f5c1c00d805882a013208b04401800a0048,32,0x10a2655ccab02f90c46632c1678662319a1f4c8df040d1bc846dc8dc11b606641cc479a0fb52e5a2ddc5be0b2124b456d44cd90d22a4a37a89af91aa⟩,
⟨6514,0x36460f107083601920b104c822c110060,38,0x31706230cc463343ea87ed1dac29d0cb906922e1e637ccb9962331ba6370b07196c236e46e08db07312ef063c8c76093316ee2df0590899b21a454946f514662b6a4d7c8d50e76⟩,
⟨6514,0x1b2307883601920b104c822c110060,25,0x62e0c461988c669974237c65d46f21972185a5de0c7918ec12662ddc5be0b2113364348a928dea28cc56d49af91aa⟩,
⟨6513,0xd9183c41b00b104c822c110060,24,0x6202f883e998df1b3637906f3197132e451988db91b8236c0cc8ada98de31b43cd07da8933133637a89af91aa⟩,
⟨6514,0xf007003601900b104c822c110060,34,0x17c995e0836188cc65972d0cc463345f118f2237c637c74918ec1bc837986f283320e626378c6d0f341f6a2ddc5be0b2124b456d44cd90d22a4a37a89af91aa⟩,
⟨6515,0x348197608802c412008b02800a003a008,7,0x1e60cab99562b6a4d7c8d5041b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<102 then (if page<51 then (if page<25 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then 0x8000fc01e803c007600e801c8038006e00d801a8034006600c80188030005e00b8016802c005600a80148028004e00980128024004600880108020003e007800e801c0036006800c8018002e005800a8014002600480088010001e0038006800c001600280048008000e00180028004000600080008000 else (if page<2 then 0x10001fc03f007d00f801ec03d007900f001dc03b007500e801cc039007100e001bc037006d00d801ac035006900d0019c033006500c8018c031006100c0017c02f005d00b8016c02d005900b0015c02b005500a8014c029005100a00138026993e0098012c02500490090011c02300450088010c0210041 else 0x17c657c05e9948017602e805c80b8016e02d8c8b80b5016802cc05900b1016002bcc8780ae015a02b005580aa015202a005380a50148028c05100a10140027c04f009d0138026c04d00990130025c04b00950128024c04900910120023c047008d0118022c04500890110021c04300850108020c0410081)) else (if page<4 then 0x1fe03f807e80fc01f603e807c80f801ee03d807a80f401e603c807880f001de03b807680ec01d603a807480e801ce039807280e401c6038807080e001be037806e80dc01b6036806c80d701ac035406a00d301a4034406800cf019c033406600cb0194032406400c7018c031406200c30184030406000bf else (if page<5 then 0x326604f809e013b0274651809c8138026e04d86fa8134026604c80988130025e04b8096812c025604a80948128024e04980928124024604880908120023e047808e811c0236046808c8118022e045808a8114022604480888110021e0438086810c021604280848108020e04180828104020604080808100 else 0x2fc05f40be017b02f405e40bc017702ec05d40ba017302e465340b8817002de05b80b6816c02d605a80b4816802ce05980b2816402c605880b0816002be05780ae815c02b605680ac815802ae05580aa815402a605480a88150029e05380a6814c029605280a48148028e05180a28144028605080a0013f))) else (if page<9 then (if page<7 then 0x37806ec0dd01b931ea06e00db81b6036a06d00d981b2036206c00d781ae035a06b00d581aa035206a00d381a6034a06900d181a2034206800cf819e033a06700cd819a033206600cb8196032a06500c98192032206400c7818e031a06300c5818a031206200c38186030a15680c20183030406040c0017f else (if page<8 then 0x3ee07d80fa81f403e607c80f881f003de07b80f681ec03d607a80f481e803ce07980f281e403c6078814d01e103c0077c0ef01dd03b8076c0ed01d903b0075cc7c01d603aa07500e981d203a207400e781ce039a07300e5994f329407280e481c8038e07180e281c403860708c8701c1038006fc0df01bd else 0x46a08d01198232046208c0117822e045a08b0115822a045208a01138226044a089011182220442088010f821e043a087010d821a0432086010b8216042a0850109821204220840107820e041a08301059958041408241040207040c0814102192104060808100820003fe07f80fe81fc03f607e80fc81f8)) else (if page<10 then 0x4e009bc137026d04d809ac135026904d0099c133026504c8098c131026104c0097c12f025d04b8096c12d196704b2096012b82560c3a655c12a996004a8094c129025104a0093c127024d0498092c12502490b8e09201238246048a091012182420482090011f823e047a08f011d823a047208e011b8236 else (if page<11 then 0x5560aa815482a8054e0a98152995005480a8c15108f805424b70150029f053c0a7414e029b05320a6014b8296052a0a50149829205220a40147828e051a0a2c145028905100a1c143028532cc6558cb98284050665c0141028104fe09f813e827c04f609e813c827804ee09d813a827404e605041390271 else 0x5dc0bb417602eb05d40ba417402e705cc0b9417202e305c40b8417002df05bc0b7416e02db05b40b6416c02d605aa0b5016982d205a20b4016782ce059a0b3016582ca05920b2016302c505880b0c16102c105800afc15f02bd05780aec15d02b905700adc15b02b405660ac815882b0055e0ab815682ac)))) else (if page<18 then (if page<15 then (if page<13 then 0x6580cac195032906500c9c193032506480c8c191032106400c7c18f031d06380c6c18d031906300c5c18b031506280c4c189031132860c40187830e061a0c30185830a06120c201838306060a0c10181830206020c0017f82fe05fa647417e02fb05f40be417c02f705ec0bd417a02f305e40bc417802ef else (if page<14 then 0x6d40da41b4036706cc0d941b2036306c40d841b0035f06bc0d741ae035b06b40d641ac035706ac0d541aa035306a40d441a8034f069c0d341a6034b06940d241a40347068c0d141a20343068463e81a08340067e644019f033d06780cec19d033906700cdc19b033506680ccc199033106600cbc197032d else 0x7520ea01d383a6074a0e901d183a207420e801cf839e073a0e701cd839a32020e641cc0397072c0e541ca039307240e441c8038f071c0e341c6038b07140e241c40387070c0e141c2038307040e041c0037f06fc0df41be037b06f40de41bc037706ec0dd41ba037306e40dc41b8036f06dc0db41b6036b)) else (if page<16 then 0x7d20fa01f383e607ca0f901f183e207c20f801ef83de07ba0f701ed83da07b20f601eb83d607aa0f501e983d207a20f401e783ce079a0f301e583ca07920f1c1e303c507880f0c1e103c107800efc1df03bd07780eec1dd03b9077064281db83b6076a0ed01d983b207620ec01d783ae075a0eb01d583aa else (if page<17 then 0x85210a02138426084a109021104210840107c20f041d0838106c20d04190830105c20b04150828104c20904110820103c207040d0818102c20504090810101c20304050808100c201040108000ffc1ff03fd07f80fec1fd03f907f00fdc1fb03f507e80fcc1f903f107e00fbc1f703ed07d80fac1f51952 else 0x8c8118c231046108c0117c22f045d08b8116c22d045908b0115c22b045508a8114c229045108a0113c227044d0898112c22504490890111c22304450888110c2210441088010fc21f043d087810ec053043a087210e021b995e086c10d4cb50434086610c821882d732c210c0217842e085a10b0215842a))) else (if page<21 then (if page<19 then 0x942395c250049f093c651cc79849d0938126c24d04990930125c24b04950928124c24904910920123c247048d0918122c24504890910121c24304850908120c2410481090011fc23f047d08f811ec23d047908f011dc23b047508e811cc239047108e011bc237046d08d811ac235046908d0119c2330465 else (if page<20 then 0x9b8136c26d04d809ae135826a84d409a6134826884d0099e133826684cc0996132826484c8098e131826284c40986130826084c0097e12f825e84bc097612e825c84b8096e12d889384b5096813742599907096402f0258990531ec12c025784ae095a12b025584aa095212a025384a6094a129025184a2 else 0xa3a147028d851a0a32146028b85160a2a145028985120a221440287850e0a1a1430285850a0a12142028399190a0c141428205030a04140428004ff09fc13f427e04fb09f413e427c04f709ec13d427a04f309e413c427804ef09dc13b427604eb09d213a027384e609ca139027184e209c2138026f84de)) else (if page<23 then (if page<22 then 0xab66410c8305590ab0155c2ab05550aa8154c2a905510aa0153c2a7054d0a98152c2a505490a90151c2a305450a88150c2a10541058e150029f853e0a7a14f029d853a0a7214e029b85360a6a14d029985320a6214c0297852e0a5a14b0295852a0a5214a029385260a4a149029185220a42148028f851e else 0xb2a00f82ca05930b2464e402785910b20163cc90058e0b1a16302c5858a0b12162059209300b0e16182b385850b08160c2c105810afe15f82be857c0af615e82bc85780aee15d82ba85740ae664ac2b905710ae015bc2b7056d0ad815ac2b505690ad015982b285640ac615882b0055f0abc15742ae1929) else (if page<24 then 0xba8174c2e905d10ba0173c2e705cd0b98172c2e505c90b9017182e285c40b8617082e085c00b7e16f82de85bc0b7616e82dc85b80b6e16d82da85b4323016cc2d905b10b6016bc2d705ad0b5816ac2d505a90b50169c2d305a50b48168c2d105a10b40167c2cf059d0b38166c2cd05990b30165c2cb1944 else 0xc221840307860e0c1a1830305860a0c12182030386060c0a181030186020c0218002ff85fe0bfa17f02fd85fa0bf217e02fb85f60bea17d0ca605f30b0017c82f885f00bde51502f705ed0bd817ac2f505e90bd0179c2f305e50bc8178c2f105e10bc0177c2ef05dd0bb8176c2ed05d90bb0175c2eb05d5))))) else (if page<38 then (if page<31 then (if page<28 then (if page<26 then 0xc9c1934326064b0c941924324064732c6191832286440c86190832086401d6818fc31f063d0c7818ec31d06390c7018dc31b06350c6818cc319063132b618c0317862e327a18b4316062b0c5418a431406270c4c189431206230c441884310061f0c3c187030d861a0c32186030b86160c2a18503098612 else (if page<27 then 0xd1a1a30345868a0d121a2034386860d0a1a1034186820d021a0033f867e0cfa19f033d867a0cf219e033b86760cea19d033986720ce219c0337866e0cda19b0335866a0cd219a0c7f86670ccc199433206630cc41984330065f0cbc197432e065b0cb4196432c06570cac195432a06530ca41944328064f else 0xd961b2836486c80d8e1b1836286c40d861b0836086c00d7e1af835e86bc0d761ae835c86b80d6e1ad835a86b40d661ac835886b00d5e1ab835686ac0d561aa835486a80d4e1a9835286a40d461a88c8906a10d401a7c34f01350d3a1a70c89869b0d321a6034b86960d2a1a5034986920d221a40347868e)) else (if page<29 then 0xe101c1c38307050e081c0c38107010e001bfc37f0b2513ac1bf437e06fb0df41be437c06f70dec1bd437a06f30de41bc437806ef0ddc1bb437606eb0dd41ba437406e70dcc1b9437206e30dc41b8437006df0dbc1b7436e06db0db41b6436c06d70dac1b5436a06d30da41b4436806cf0d9c1b3426c86cc else (if page<30 then 0xe8c1d143a2074332501d083a087400e7e1cf839e873c0e761ce839c87380e6e1cd839a87340e661cc839887300e5e2298397072d0e581cac39507290e501c9c39307250e481c8c39107210e401c7c38f071d0e381c6c38d07190e301c5c38b07150e281c4c38907110e201c3c387070d0e181c2c3850709 else 0xf081e0c3c1192f0f021e003bf877e0efa1df03bd877a0ef21de03bb87760eea1dd03b987720ee21dc03b7876e0eda1db03b5876a0ed21da03b387660eca1d903b199300ec41d843b0075f0ebc1d743ae075b0eb41d643ac07570eac1d543aa07530ea41d443a8074f0e9c1d343a6074b0e941d243a40747))) else (if page<34 then (if page<32 then 0xf881e803e187c20f821f003df87bd0f781eec3dd07b90f701edc3db192c0f6a1ed03d987b20f621ec03d787ae0f5a1eb03d587aa0f521ea03d387a60f4a1e903d187a20f421e7c3cf079d0f381e6c3cd07990f301e5c3cb07950f281e4c3c907910f201e3c3c7078d0f181e2c3c507890f101e1c3c30785 else (if page<33 then 0x1006200840088000ffe1ff83fe87fc0ff61fe83fc87f80fee1fd83fa87f40fe61fc83f887f00fde1fb83f687ec0fd61fa83f487e80fce1f983f287e40fc61f88c8d87e10fc01f7c3ef07dd0fb61f683ec87d80fae1f583ea87d40fa61f483e887d00f9e1f383e687cb0f981f283e4869a0f901f1c3e307c5 else 0x1088210c4210841108020fc41f083d107820ec41d0839107020dc41b0835106820cc4190830105e20b8416882c105620a84148828104e20984128824104620884108820103e207840e881c1036206840c8818102e205840a8814102620484088810101e2038406880c101620284048808100e20184028804)) else (if page<36 then (if page<35 then 0x1108220c4410881110021fc43f087d10f821ec43d087910f021dc43b087510e821cc439087110e021bc437086d10d821ac435086910d0219c433086510c8218c431086110c0217c42f085d10b8216c42d085910b0215c42b085510a8214c429085110a0213c427084d1098212c42508491090211c4230845 else 0x118a231046188c21182230045f88be117a22f045d88ba117222e045b88b6116a22d045988b2116222c045788ae115a22b045588aa115222a04539937114a229045188a21142228044f889e113a227044d889a1132226044b8896112a2250449889211222240447888e111a2230445888a111222204438885) else (if page<37 then 0x1208240c4810901120023fc47f08fd11f823ec47d08f911ee23d847a88f411e623c847888f011de23b847688ec11d623a847488e811ce239847288e411c6238847088e011be237846e88dc11b6236846c88d811ae235846a88d411a6234846888d0119e233846688cc09d4232c46508c91190649c46388c6 else 0x128a25104a189421282250049f893e127a24f049d893a127224e049b8936126a24d04998932126224bc497092d125824ac49509291250249c49309251248248c49109211240247c48f091d1238246c48d09191230245c48b09151228244c48909111220243c487090d1218242c48509091210241c4830905)))) else (if page<44 then (if page<41 then (if page<39 then 0x130a26104c18982130226004bf897e12fa25f04bd897a12f225e04bb897612ea25d04b9897212e225c04b7896e12da25b04b5896a12d225a04b3896612ca25904b1896212c225804af895e12ba25704ad895a12b225604ab895612aa25504a9895212a225404a7894e129a25304a5894a129225204a38946 else (if page<40 then 0x138a27104e189c2138227004df89be137a26f04dd89ba137226e04db89b6136a26d04d989b2136226c04d789ae135a26b04d589aa135226a04d389a6134a26904d189a2134226804cf899e133a26704cd899a133226604cb8996132a26504c98992132226404c7898e131a26304c5898a131226204c38986 else 0x1404280450009ff13fc27f44fe09fb13f427e44fc09f732d864e04fb18f713ea27d04f989f213e227c04f789ee13da27b04f589ea13d227a04f389e613ca27904f189e213c227804ef89de13ba27704ed89da13b227604eb993a13aa27504e989d213a227404e789ce139a27304e589ca139227204e389c6)) else (if page<42 then 0x147c28f451e0a3b147428e451c0a37146c28d451a0a33146428c45180a2f145c28b45160a2b145428a45140a27144c2e1c5128a2414462888cb58a211440287c50f0a1d1438286c50d0a191430285c50b0a151428284c5090a111420283c5070a0d1418282c505157932da28245040a07140c28145020a03 else (if page<43 then 0x14f429e453c0a7714ec29d453a0a7314e464d85388a7014de29b85368a6c050029ac5350a6914d0299c5330a6514c8298c5310a6114c0297c52f0a5d14b8296c52d0a5914b0295c52b0a5514a863ec5298a5214a229405278a4e149a29305258ed3149429245240a47148c29145220a43148429045200a3f else 0x15722ae055b8ab6156a2ad05598ab215622ac05578aae155a2ab05558aaa15522aa05538aa6154a2a905518aa215422a8054f8a9e153a2a7054d8a9a1532640054c0a97152c2a5454a0a9315242a445480a8f151c2a345460a8b15142a245440a87150c2a145420a8315042a045400a7f14fc29f453e0a7b))) else (if page<47 then (if page<45 then 0x15f02bdc57b0af515e82bcc579193b15e22bc05778aee15da2bb05758aea15d22ba05738ae615ca2b905718ae215c22b8056f8ade15ba2b7056d8ada15b22b6056b8ad615aa2b505698ad215a22b405678ace159a2b305658aca15922b205638ac6158a2b105618ac215822b0055f8abe157a2af055d8aba else (if page<46 then 0x166c2cd459a0b33166465005988b30165e2cb8596828c16582cac15a8b2a16522ca05938b2607902c8c5910b2116402c7c58f0b1d16382c6c58d0b1916302c5c58b0b1516282c4c5890b1116202c3c5870b0d16182c2c5850b0916102c1c5830b0516082c0c5810b0116002bfc57f0afd15f82bec57d0af9 else 0x16e62dc85b88b7016de2db85b68b6c24ea2dacc8a0b6a16d22da05b38b6616ca2d905b18b6216c22d805af8b5e16ba2d705ad8b5a16b22d605ab8b5616aa2d505a98b5216a22d405a78b4e31fc2d345a60b4b16942d245a40b47168c2d145a20b4316842d045a00b3f167c2cf459e0b3b16742ce459c0b37)) else (if page<49 then (if page<48 then 0x17662ec85d88bb0175e2eb85d68bac17562ea85d48ba8174e2e985d28ba417462e885d08ba0173e2e785ce8b9c17362e685cc8b98172e2e585ca8b9417262e485c88b90171e2e385c68b8c17162e285c48b88170c2e145c20b8317042e045c00b7f16fc2df45be0b7b16f42de45bc0b7716ec2dd48b28b74 else 0x17e02fbc5f70bed17d82fac5f50be917d02f9c5f30be517c82f8c5f10be117c02f7c5ef0bdd17b82f6c5ed0bd917b02f5c5eb0bd517a82f4c5e90bd117a02f3cc7e1925179c2f345e60bcb17942f245e40bc7178c2f145e2152e17862f085e08bc0177e2ef85de8bbc17762ee85dc8bb8176e2ed85da8bb4) else (if page<50 then 0x186030bc6170c2d185830ac6150c291850309c6130c251848308c6110c211840307c60f0c1d1838306c60d0c191830305c60b0c151828304c6090c111820303c6070c0d1818302c6050c091810301c6030c051808300c6010c0118002ffc5ff0bfd17f82fec5fd0bf917f02fdc5fb0bf517e82fcc5f90bf1 else 0x18d831ac6350c6918d0319c6330c6518c8318c6310c6118c0317c62f0c5d18b8316c62d0c5918b0315c62b0c5518a8314c6290c5118a0313c6270c4d18986408cb29964189631286248c48188e31186228c44188631086208c40187e30f8c968c3d187830ec61d0c39187030dc61b0c35186830cc6190c31)))))) else (if page<76 then (if page<63 then (if page<57 then (if page<54 then (if page<52 then 0x195832ac6550ca91950329c6530ca51948328c6510ca11940327c64f0c9d1938326c64d0c991930325c64b0c951928324c6490c911920323c6470c8d1918322c6450c891910321c6430c851908320c6410c81190031fc63f0c7d18f831ec63d0c7918f031dc63b0c7518e831cc6390c7118e031bc6370c6d else (if page<53 then 0x19d833ac6750ce919d0339c6730ce519c8338c6710ce119c0337c66f0cdd19b8336c66d0cd919b0335c66b0cd519a8334c6690cd119a0333c6670ccd1998332c6650cc91990331c6630cc51988330c6610cc1198032fc65f0cbd197832ec65d0cb9197032dc65b0cb5196832cc6590cb1196032bc6570cad else 0x1a5834ac6950d291a50349c6930d251a48348c6910d211a40347c68f0d1d1a38346c68d0d191a30345c68b0d151a28344c6890d111a20343c6870d0d1a18342c6850d091a10341c6830d051a08340c6810d011a0033fc67f0cfd19f833ec67d0cf919f033dc67b0cf519e833cc6790cf119e033bc6770ced)) else (if page<55 then 0x1ad835ac6b50d691ad0359c6b30d651ac8358c6b10d611ac0357c6af0d5d1ab8356c6ad0d591ab0355c6ab0d551aa8354c6a90d511aa0353c6a70d4d1a98352c6a50d491a90351c6a30d451a88350c6a10d411a8034fc69f0d3d1a7834ec69d0d391a7034dc69b0d351a6834cc6990d311a6034bc6970d2d else (if page<56 then 0x1b50369c6d30da51b48368c6d119421b4236806cf8d9e1b3a36706cd8d9a1b3236606cb8d961b2a36506c98d921b2236406c78d8e1b1a36306c58d8a324c36246c40d871b0c36146c20d831b0436046c00d7f1afc35f46be0d7b1af435e46bc0d771aec35d4c8f0d741ae6647c6b90d711ae035bc6b70d6d else 0x1bc8378c6f10de11bc0377c6ef0ddd1bb8376c6ed0dd91bb0375c6eb0dd51ba8374c6e90dd11ba0373c6e70dcd1b98372c6e50dc91b9064686e38dc61b8a37106e18dc21b8237006df8dbe1b7a36f06dd8dba1b7236e06db8db61b6a36d06d98db21b6236c0cb10daf32e265c86d70dad1b5836ac6d50da9))) else (if page<60 then (if page<58 then 0x1c4a38907118e221c42388070f8e1e1c3a387070d8e1a1c32386070b8e161c2a38507098e121c2238407078e0e1c1a38307058e0a1c1238207038e061c0a38107018e021c0238006ff8dfe1bfa37f06fd8dfa1bf237e06fb8df61be837cc6f90df11be037bc6f70ded1bd837ac6f50de91bd0379c6f30de5 else (if page<59 then 0x1cca39907318e621cc2398072f8e5e1cba39707250e5b1cb4396472c0e561caa39507298e521ca239407278e4e1c9a39307258e491c90391c7230e451c88390c7210e411c8038fc71f0e3d1c7838ec71d0e391c70647071b8e361c6a38d07198e321c6238c07178e2e1c5a38b07158e2a1c5238a07138e26 else 0x1d403a7c74f0e9d1d383a6c74d0e991d303a5c74b0e951d283a4c7490e911d203a3c7470e8d1d18648cc848e8b31f23a287448e881d0e3a18c920e851d083a0cca08e821d023a0073f8e7e1cfa39f073d8e7a1cf239e073b8e761cea39d07398e721ce239c07378e6e1cda39b07358e6a1cd239a07338e66)) else (if page<61 then 0x32923b7876e8edc1db63b6876c8ed81dae3b5876a8ed41da43b447680ecf1d9c3b347660ecb1d943b244430ec81d8e20c4c9f8ec61d8a3b107618ec21d823b0075f8ebe1d7a3af075d8eba1d723ae075b8eb61d6a3acc7590eb11d603abc7570ead1d583aac7550ea91d4e3a987528ea41d463a883ee0ea1 else (if page<62 then 0x1e363c6878c8f181e2e3c5878a8f141e263c487888f101e1e3c387eb8ea81e1a3c307858f0a1e123c207838f061e0a3c107818f021e023c0077f8efe1dfa3bf077d8efa1df23be077b8fce1dec3bd477a0ef31de43bc47780eef1ddc3bb47760eeb1dd43ba47740ee71dcc3b947720ee31dc43b847700edf else 0x1eb43d647ac0f571eac3d547aa0f531ea43d447a80f4f1e9c3d347a60f4b1e94652c7a48f481e8e3d187a28f441e863d087a08f401e7e3cf879e8f3c1e763ce879c8f381e6e3cd879a8f341e663cc87988f301e5e3cb87968f2c1e563ca87948f281e4e3c987928f241e463c887908f201e3e3c7878e8f1c)))) else (if page<69 then (if page<66 then (if page<64 then 0x1f2e3e587ca8f941f263e487c88f901f1e3e387c68f8c1f163e287c48f881f0e3e187c28f841f063e087c08f801efe3df87be8f7c1ef63de87bc8f7831fa3ddc8b08f761eea3dd07b98f721ee2108c7b80f6f1edc3db47b60f6b1ed43da47b40f671ecc3d947b20f631ec43d847b00f5f1ebc3d747ae0f5b else (if page<65 then 0x1fb23f607eb0fd51fa83f4c7e90fd11fa03f3c7e68fcc1f963f287e48fc81f8e3f187e28fc41f863f087e08fc01f7e3ef87de8fbc1f763ee87dc8fb81f6e3ed87da8fb41f663ec87d88fb01f5e3eb87d68fac1f563ea87d48fa81f4e3e987d28fa41f463e887d08fa01f3e3e787ce8f9c1f363e687cc8f98 else 0x2030405c80b10152028404c809101120205174807900e201a4030805900a201240208039006200a40108019002200240007ff8ffe1ffa3ff07fd8ffa1ff23fe07fb8ff61fea3fd07f98ff21fe23fc07f78fee1fda3fb07f58fea1fd23fa07f38fe61fca3f907f18fe21fc23f807ef8fde1fba3f707ed8fda)) else (if page<67 then 0x20ae415882a905420a641488289050209e4138826904c209641288249048208e41188229044208641088209040207e40f881e903c207640e881c9038206e40d881a9034206640c88189030205e40b8816902c205640a88149028204e40988129024204640888109020203e64d080f101d2038406c80d1019 else (if page<68 then 0x212a64c884a109321244244848108f211c4234846108b211442248441087210c4214842108321044204840107f20fc41f483e107b20f441e483c107720ec41d483a107320e441c4838106f20dc41b4836106b20d441a4834106720cc4194c97106420c64188830906020be417882e905c20b6416882c9058 else 0x21a465a486890d0219e433886690cc2196432886490c8218e431886290c421864308c9510c1218042fc85f10bd217842ecc9110ba217242e085b90b6216a42d085990b2216242c085790ae215a42b085590aa215242a085390a6214a429085190a22142428084f909e213a427084d909a2132426084b9096))) else (if page<72 then (if page<70 then 0x221a4430885910a221265bccb719592210441c88311052208440c8811101220043fc87f10fd21f843ec87d10f921f043dc87b10f521e843cc87910f121e043bc87710ed21d843ac87510e921d0439c87310e521c8036087190e221c2438086f90de21ba437086d90da21b2436086b90d621aa43508699968 else (if page<71 then 0x229a45308a5914a229245208a39146228a45108a191422282450089f913e227a44f089d913a227244e089b9136226a44d08999132226244c08979931225c44b4896112b225444a48941126224a449089191222242448088f911e223a447088d911a2232446088b9116222a4450889911222224440887910e else 0x231c46348c6118b231446248c41187321046188c29184230646088c0918022fe45f88be917c22f645e88bc917822ee45d88ba917422e645c88b8917022de45b88b6916c22d645a88b4916822ce45988b2116322c445808af915e22ba45708ad915a22b245608ab915622aa45508a9915222a245408a7914e)) else (if page<74 then (if page<73 then 0x2398472c8e511c92390471c8e311c5238865508e191c2238247008df91be237a46f08dd91ba237246e08db91b6236a46d08d991b2236246c08d791ae235a46b08d591aa235246a08d391a6234a46908d191a223424680cae119f233c46748ce119b233446648cc1197232c46548ca1193232446448c8118f else 0x241248209039206240a48109019202240248008ff91fe23fa47f08fd91fa23f247e08fb91f623ea47d08f991f223e247c08f791ee23da47b08f591ea23d247a08f391e623ca47908f191e223c247808ef91de23ba47708ed91da23b247608eb91d623aa640c8ea11d323a447448e811cf32784738c8a91cd) else (if page<75 then 0x249249209239246248a491092192422482490091f923e247a48f091d923a247248e091b9236246a48d09199232246248c0917922e245a48b0915922a245248a09139226244a489091192222442488090f921e243a487090d921a2432486090b9216242a4850909921224224840907920e241a4830905920a else 0x25104a1c943128525084a0c9411281250049fc93f127d24f849ec93d127924f049dc93b170524e849cc939127124e049bc937126d24d849ac935056124d249a0933926624ca4990931926224c2498092f925e24ba497092d925a24b2496092b925624aa4950929925224a24940927924e249a4930925924a))))) else (if page<89 then (if page<82 then (if page<79 then (if page<77 then 0x25904b1c96312c525884b0c96112c125804afc95f12bd25784aec95d12b925704adc95b12b525684acc95912b125604abc95712ad25584aac95512a925504a9c95312a525484a8c95112a125404a7c94f129d25384a6c94d129925304a5c94b129525284a4c949129125204a3c947128d25184a2c9451289 else (if page<78 then 0x26144c249841307260c4c14982130326044c0498012ff25fc4bf497e12fb25f44be497c12f725ec4bd497a12f325e44bc497812ef25dc4bb497612eb25d44ba497412e725cc4b9497192e225c24b8096f92de25ba4b6c96d12d925b04b5c96b12d525a84b4c96912d125a04b3c96712cd25984b2c96512c9 else 0x26944d249a41347268c4d149a2134326844d049a0133f267c4cf499e133b26744ce499c1337266c4cd499a133326644cc4998132f265c4cb4996132b26544ca49941327264c4c94992132326444c84990131f263c4c7498e131b26344c6498c1317262c4c5498a131326244c44988130f261c4c34986130b)) else (if page<80 then 0x27144e249c41387270c4e149c2138327044e049c0137f26fc4df49be137b26f44de49bc137726ec4dd49ba137326e44dc49b8136f26dc4db49b6136b26d44da49b4136726cc4d949b2136326c44d849b0135f26bc4d749ae135b26b44d649ac135726ac4d549aa135326a44d449a8134f269c4d349a6134b else (if page<81 then 0x27904f1c9e313c527884f0c9e113c127804efc9df13bd27784eec9dd13b927704edc9db13b527684ecc9d913b127604ebc9d713ad27584eac9d513a927504e9c9d313a527484e8c9d113a1274064589cf939e273a4e709cd939a273263d09cc1397272c4e549ca139327244e449c8138f271c4e349c6138b else 0x280c4b90a02940428065008a00940027fe4ff89fe93fc27f64fe89fc93f827ee4fd89fa93f427e64fc89f893f027de4fb89f693ec27d64fa89f493e827ce4f989f2995127c84f8c9f113e127c04f7c9ef13dd27b84f6c9ed13d927b04f5c9eb13d527a84f4c9e913d127a04f3c9e713cd27984f2c9e513c9))) else (if page<85 then (if page<83 then 0x288c5114a22144328845104a20143f287c50f4a1e143b287450e4a1c1437286c50d4a1a1433286450c4a18142f285c50b4a16142b285450a4a141427284c5094a12142328445084a10141f283c5074a0e141b28345064a0c1417282c5054a0a141328245044a08140f281c5034a06140b28145024a041407 else (if page<84 then 0x290c5214a42148329045204a40147f28fc51f4a3e147b28f451e4a3c147728ec51d4a3a147328e46568a38947028de51b8a36995d28d851aca35146928d0519ca33146528c8518ca31146128c0517ca2f145c28b65168a2c945828ae5158a2a945328a45144a28144f289c5134a26144b28945124a241447 else 0x2988530ca6114c1298052fcc8614be297a52f0a5d94ba297252e0a5b94b6296a52d0a5994b2296252c0a5794ae295a52b0a5594aa295252a0a5394a6294a5290a5194a229425280a4f949e293a5270a4d994529345264a4c1497292c5254a4a149329245244a48148f291c5234a46148b29145224a441487)) else (if page<87 then (if page<86 then 0x2a025400a7f94fe29fa53f0a7d94fa29f253e0a7b94f629ea53d0a7994f232a653c4a7814ef29dc53b4a7614eb29d453a4a7414e729cc5394a7214e3329c5388a7094e029be5378a6e94dc29b65368a6c94d829ae5358a6a94d429a65348a6894d0299e5338a6699112998532ca6514c92990531ca6314c5 else 0x2a8054fca9f19352a7a54f0a9d953a2a7204f4a9c15372a6c54d4a9a15332a6454c4a98152f2a5a54b0a95952a2a5254a0a9395262a4a5490a9195222a425480a8f951e2a3a5470a8d951a2a325460a8b95162a2a5450a8995122a225440a87950e2a1a5430a85950a2a125420a8395062a0a5410a819502) else (if page<88 then 0x2afe55f8abe957c2af655e83df15782aee55d8aba95742ae655c8ab895702ade55b8ab6956c2ad655a8ab495682ace5598ab295642ac65588ab095602abe5578aae955c2ab65568aac95582aae5558aaa95542aa65548aa895502a9e5538aa699552a98552caa515492a90551caa315452a88550caa11541 else 0x2b7a56f0add95ba2b7256e0adb95b62b6a56d0ad995b22b6256c0ad795ae2b5a56b0ad595aa2b5256a0ad395a62b4a5690ad195a22b425680acf959e2b3a5670acd959a2b325660acb95962b2a5650ac995922b226434ac8190b2b1e5638ac6958c2b165628ac495882b0e5618ac295842b065608ac09580)))) else (if page<95 then (if page<92 then (if page<90 then 0x2bfa57f0afd95fa2bf257e0afb95f62bea57d0af995f22be257c0af795ee2bda57b0af595ea2bd257a0af395e62bca5790af195e22bc25780aef95de2bba5770aed95da2bb25760aeb95d62baa5750ae995d22ba25740ae795ce2b9a5730ae595ca2b925720ae395c62b8a5710ae195c22b825700adf95be else (if page<91 then 0x2c7a58f0b1d963a2c7258e0b1b96362c6a58d0b1996322c6258c0b17962e2c5a58b0b15962a2c5258a0b1396262c4a5890b1196222c425880b0f961e2c3a5870b0d961a2c325860b0b96162c2a5850b0996122c225840b07960e2c1a5830b05960a2c125820b0396062c0a5810b0196022c025800aff95fe else 0x2cfa59f0b3d967a2cf259e0b3b96762cea59d0b3996722ce259c0b37966e2cda59b0b35966a2cd259a0b3396662cca5990b3196622cc25980b2f965e2cba5970b2d965a2cb25960b2b96562caa5950b2996522ca25940b27964e2c9a5930b25964a2c925920b2396462c8a5910b2196422c825900b1f963e)) else (if page<93 then 0x2d7a5af0b5d96ba2d725ae0b5b96b62d6a5ad0b5996b22d625ac0b5796ae2d5a5ab0b5596aa2d525aa0b5396a62d4a5a90b5196a22d425a80b4f969e2d3a5a70b4d969a2d325a60b4b96962d2a5a50b4996922d225a40b47968e2d1a5a30b45968a2d125a20b4396862d0a5a10b4196822d025a00b3f967e else (if page<94 then 0x2dfa5bf0b7d96fa2df25be0b7b96f62dea5bd0b7996f22de25bc0b7796ee2dda5bb0b7596ea2dd25ba0b7396e62dca5b90b7196e22dc25b80b6f96de2dba5b70b6d96da2db25b60b6b96d62daa5b50b6996d22da25b40b6796ce2d9a5b30b6596ca2d925b20b6396c62d8a5b10b6196c22d825b00b5f96be else 0x2e7c5cf4b9e173b2e745ce4b9c17372e6c5cd4b9a17332e645cc4b98172f2e5c5cb4b96172b2e545ca4b9417272e4c5c94b9217232e445c84b90171f2e3c5c74b8e171b2e345c64b8c17172e2c5c54b8a17132e245c44b88170f2e1c5c34b86170b2e145c24b8417072e0c5c10b8197022e025c00b7f96fe))) else (if page<98 then (if page<96 then 0x2efc5df4bbe177b2ef45de4bbc17772eec5dd4bba17732ee45dc4bb8176f2edc5db4bb6176b2ed45da4bb417672ecc5d94bb217632ec45d84bb0175f2ebc5d74bae175b2eb45d64bac17572eac5d54baa17532ea45d44ba8174f2e9c5d34ba6174b2e945d24ba417472e8c5d14ba217432e845d04ba0173f else (if page<97 then 0x2f7c5ef4bde17bb2f745ee4bdc17b72f6c5ed4bda17b32f645ec4bd817af2f5c5eb4bd617ab2f545ea4bd417a72f4c5e94bd217a32f445e84bd0179f2f3c5e74bce179b2f345e64bcc17972f2c5e54bca17932f245e44bc8178f2f1c5e34bc6178b2f145e24bc417872f0c5e14bc217832f045e04bc0177f else 0x2ffc5ff4bfe17fb2ff45fe4bfc17f72fec5fd4bfa17f32fe45fc4bf817ef2fdc5fb4bf617eb2fd45fa4bf417e72fcc5f94bf217e32fc45f84bf017df2fbc5f74bee17db2fb45f64bec17d72fac5f54bea17d32fa45f44be817cf2f9c5f34be617cb2f945f24be417c72f8c5f14be217c32f845f04be017bf)) else (if page<100 then (if page<99 then 0x307c60f4c1e183b307460e4c1c1837306c60d4c1a1833306460c4c18182f305c60b4c16182b305460a4c141827304c6094c12182330446084c10181f303c6074c0e181b30346064c0c1817302c6054c0a181330246044c08180f301c6034c06180b30146024c041807300c6014c02180330046004c0017ff else 0x30fc61f4c3e187b30f461e4c3c187730ec61d4c3a187330e461c4c38186f30dc61b4c36186b30d461a4c34186730cc6194c32186330c46184c30185f30bc6174c2e185b30b46164c2c185730ac6154c2a185330a46144c28184f309c6134c26184b30946124c241847308c6114c22184330846104c20183f) else (if page<101 then 0x317c62f4c5e18bb317462e4c5c18b7316c62d4c5a18b3316462c4c5818af315c62b4c5618ab315462a4c5418a7314c6294c5218a331446284c50189f313c6274c4e189b31346264c4c1897312c6254c4a189331246244c48188f311c6234c46188b31146224c441887310c6214c42188331046204c40187f else 0x31e463c4c7818ef31dc63b4c7618eb31d463a4c7418e731cc6394c7218e331c46384c7018df31bc6374c6e18db31b46364c6c18d731ac6354c6a18d331a46344c6818cf319c6334c6618cb31946324c6418c7318c6314c6218c331846304c6018bf))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5696 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5760 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5824 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5888 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5952 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6016 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6080 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6144 : ∀ i : Fin 64, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6208 : ∀ i : Fin 64, wantedMask (6208+i.val)=outRhs (6208+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6272 : ∀ i : Fin 64, wantedMask (6272+i.val)=outRhs (6272+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6336 : ∀ i : Fin 64, wantedMask (6336+i.val)=outRhs (6336+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6400 : ∀ i : Fin 64, wantedMask (6400+i.val)=outRhs (6400+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6464 : ∀ i : Fin 52, wantedMask (6464+i.val)=outRhs (6464+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<6516) : wantedMask i=outRhs i := by
  by_cases hh51 : i<3264
  · by_cases hh25 : i<1600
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
              · have h := outPg1536 ⟨i-1536,by omega⟩
                rw [show 1536+(i-1536)=i by omega] at h
                exact h
    · by_cases hh38 : i<2432
      · by_cases hh31 : i<1984
        · by_cases hh28 : i<1792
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
        · by_cases hh34 : i<2176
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
          · by_cases hh36 : i<2304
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
              · have h := outPg2368 ⟨i-2368,by omega⟩
                rw [show 2368+(i-2368)=i by omega] at h
                exact h
      · by_cases hh44 : i<2816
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
        · by_cases hh47 : i<3008
          · by_cases hh45 : i<2880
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
              · have h := outPg3200 ⟨i-3200,by omega⟩
                rw [show 3200+(i-3200)=i by omega] at h
                exact h
  · by_cases hh76 : i<4864
    · by_cases hh63 : i<4032
      · by_cases hh57 : i<3648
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
      · by_cases hh69 : i<4416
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
        · by_cases hh72 : i<4608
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
          · by_cases hh74 : i<4736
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
              · have h := outPg4800 ⟨i-4800,by omega⟩
                rw [show 4800+(i-4800)=i by omega] at h
                exact h
    · by_cases hh89 : i<5696
      · by_cases hh82 : i<5248
        · by_cases hh79 : i<5056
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
          · by_cases hh87 : i<5568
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
              · have h := outPg5632 ⟨i-5632,by omega⟩
                rw [show 5632+(i-5632)=i by omega] at h
                exact h
      · by_cases hh95 : i<6080
        · by_cases hh92 : i<5888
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
          · by_cases hh93 : i<5952
            · have h := outPg5888 ⟨i-5888,by omega⟩
              rw [show 5888+(i-5888)=i by omega] at h
              exact h
            · by_cases hh94 : i<6016
              · have h := outPg5952 ⟨i-5952,by omega⟩
                rw [show 5952+(i-5952)=i by omega] at h
                exact h
              · have h := outPg6016 ⟨i-6016,by omega⟩
                rw [show 6016+(i-6016)=i by omega] at h
                exact h
        · by_cases hh98 : i<6272
          · by_cases hh96 : i<6144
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
          · by_cases hh100 : i<6400
            · by_cases hh99 : i<6336
              · have h := outPg6272 ⟨i-6272,by omega⟩
                rw [show 6272+(i-6272)=i by omega] at h
                exact h
              · have h := outPg6336 ⟨i-6336,by omega⟩
                rw [show 6336+(i-6336)=i by omega] at h
                exact h
            · by_cases hh101 : i<6464
              · have h := outPg6400 ⟨i-6400,by omega⟩
                rw [show 6400+(i-6400)=i by omega] at h
                exact h
              · have h := outPg6464 ⟨i-6464,by omega⟩
                rw [show 6464+(i-6464)=i by omega] at h
                exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<6387, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank52851) j)) : ∀ i<6516, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  exact U25CarryPilot.exactCore
