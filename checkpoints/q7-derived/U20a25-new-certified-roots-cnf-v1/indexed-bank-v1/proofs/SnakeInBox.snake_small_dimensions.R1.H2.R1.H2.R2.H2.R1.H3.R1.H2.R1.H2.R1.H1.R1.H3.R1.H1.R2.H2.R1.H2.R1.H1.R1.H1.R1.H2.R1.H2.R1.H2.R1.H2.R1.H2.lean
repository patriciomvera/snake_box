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
    let pair : Nat × Nat := if page<102 then (if page<51 then (if page<25 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then (0x2f8501eb04400c307f09010304200c052f8502bb01c1061910060402e933b40c022c300f0a07020e0b041c0f11030d0f060332dc01c0160a10010e070303c520020518031d0704042a030612040602eb3487290c1001020c08031b02a201d920010f040b080332dc01cf0220040a0603378a010703bc042510030906025b33a10401a4040c030306090236ee04350321050336f22d0803041d06030403211403091807032f8d02b449082f29081014090330f948496f090102110803110e050c140b0d070302bd33d2205b39050403b1010803ad04031130050407140d0f1124060401af260a0c1a05042d33cf01800e140d2507053793010603d5010603d1010603cd010603c9010603c5010603c020020501d70821120e0510070401b55b34ed1111011307060802100f050c010e050b050804030e010205020034e801012eef02cb261909081f018d080131be018602010183010101e0100807040201f008040341050131ba1f200908703c070104b43284380c022806016e0c020424050103ad010503a938040321050130a303b357201d050133d001801a030102e9019e2e31e1180809372024190b010c0401d70a07070c041509012eef02ea40019104022eef03aa080f7a05021001d10f0c010209040c090101c020100f040201c0201c030905011001d70a0e10080706080101c02010080705060137a4010232c20102018501025b200183051305020402040300,530) else (if page<2 then (0x1c0200f10030c06025b019d329b7c11180603019f2138030501c0201807080705070133c618474004023c0102039d300c03240502328c08670303202002021c0102300103101002020c010233d42001970303380103180103080802020404020132a77c0460070950070232d357204039050532d3774029040601bd01cf020d0210010e080301872f34bb0264071110080501cf140d0305018732ff01e0030732a701de020801a708020e020806042d33d901e003071b028301ce12040735b90210010707060301e007090b040401bd01d70713040501d709110a0441060201d7190b04033e060203d92fcc018d305001840c1108052d329c018d3001cf050a12010e11300c0236d7032404282506023484671040392f060301c11e11010e050304872f8603b240280504049d2ebc03ee100f071a0719090433df01f808110721060201c030020501af30110f031e060230a102bb01801f10410603318a018040200404318a0180411f180503019c2f8502bb018004062eea1b02bb166a402010180902070802022a0a0903090903378a042503041404081d0705032eab028b30027e4f0908100904019d0c40030d03150702019f182028040301c0201807040302b3019f2139040402b301c0201906050336e31c03112702021108022f32ff55018b100807320f090204872f8503b3231d1430070303c4041c190c050230e002cb20510f07290703018732ff38019f09110e08210f0903050d00,539) else (0x19f300c24040302e932fd41250a30170c11090337241b0a0e0c060303c51b0507040301c01b21030401c0201c03040301e11c020432d001db101204041c0e1b010205033a03d61a02010c060201fc030309040204b52ebc1c03a90188050302eb308503bf6728050332c202e901bd022605032eef02b33d0183201f0603028f2d33c60c0401a10604378a09200304180d04081d0b060301b632f5306e3a050401c11621030401c11f1807040301e118060303338d03d8380319010408080231881f1c0445572907080201872d02a52d32a8045c35080303c0042510040331863b040801991c0c030c090101c020100304019f2127090f0503080425110709030c03090a0101e02f32a5570801910843080201e01008073c0502380102202002021801023001031010020208010233e5091728030185060331c604170918070f79080333e50642030e7706033c01031c01030c01032f8502b301e11e080408070103db2fb103a310542018070236eb3c031011050230a403e121120e150807021b02bb1601b119100f070330fa01b608043607090106080a03260a09080405039b08320807150305070901060101318a018008391f1816070202a101a916320107100313090201b7180828040332c4018040270721060333fb42025a19050633f9300186013018060410570a4f270a0e070433fb01b601073a050501c03807030401c0390610040301c12e09070f05050700,530))) else (if page<4 then (0x3001022f85028b01ff090107100b08020801020410020133cd0411076e08100202420a0201b434bd0265020c35010301230b0236da0107038c182904061e0602019c0b08042a05075b33ae1b027c0f10230204010902180e020f0385070f121c050509150a026237070708121a02040121020f0d010201f72f8502b3206001870702019e32c51a1050050230871b028301804e12100146090233fe07020e040501a708020707020f070334b30186020635b20712010e050301e0100b0404032d32cf018060220138070201d709100f0533060231863b0410018c050301a00f0918040433ef0f07120f083007025b01f72f8502b301801f192808032f8502b301804020050332b102b121780e0802100f11270b0232ac245b2008193f0a080331b837202069012607023192743b18040432c51b03cd0214100807191f0a0236da0c35030436e605300f1c050233fb300801c7040301af08093f040301e333c620205009112e080301cf210b042005032d33f901b73018050332c701af0f030534ab0186020635aa07083a040401af1138030402a301af1237040401c02711030401c03008030401c1300707040336f22d08030418060236ff010806190504019d5b30e672020c2f180f0a100b0333b62f091728034620080502bb01af14030602bb01c0031d040502e933b40c022c161a0f070a0a054601dd1801a61a16020807090f0b02318a0180610304318a7b085e18050320401f09080f11070432dc01af180f0a11060301af11200110050301c1061910010e060232d05c643e0d0502019f1c44030333af01fc0d375b20240c0c050a00,595) else (if page<5 then (0x4b32e31de082b151404060207091b0d01318a01801f2216221a070136de1809030c2c060201bb140c240402038c0441060e050336eb300c030907060236da250335040336e3130903140504601f03060b0c2103180901039538040612030315080132fe7c04600748060231b8019f181804030189018734c8020606171108033001cf12120c30060201e0130c032d05022008781f2805022e2d33af01803e061427080201f92f8503ea0921050301c10e12030333c6112f0a0707031e08100609081b0204011e120236d7071110012e06032d33fb01b73018050301c0011f010e05032d35ae45030436a05f210707050332c401e70a08040401f1070106040301b22317030401c12614041005022d5a33d118630b0809073a0a0336ef1001070729060301b501cb318a3e126e1921080301b55b01f72f8502eb0188210704019f22020501b70a200304018e1130030533b1018e30110405018e320f1217050336de24190a12050302ff30f9310197380504018e322f030432f003f63018040432f004b7020504a80f070304020f010609050301e32d01f72f850494120507080201c00116220403019901020b370418070301c0011f18040436e3380505120106070204872f8503ea0c38050336f60c142404032d3488713e2e020a070c040a0237820c2c0202050236ff20180303011407012f9002f8041f14240f1a13090101b55b01f72f8502eb018146021209012eef02b35d234f08092208020601900a060107010612210a02328a5d030117010207080201db100e01020304070201c00f111f03110601328804018303024010050300,595) else (0x30c0903150706032d33b12801c80f09100b04190a02319360206711050231f32070082b050101805b150c030917070236da301d0328050103ad30ce3017100801a0070230a502f16011013e060232f003e707181805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09030714040b0d05032f8502a20191430c20060234f10807051b05021f01402830050332f003a64107142406032f8502b30180030531b87a064017050301b72808180402348512080711050331b80180400116090f07022e33e77606041706042d33f901af05080410010e090401ef010801bd2001b608120807120e090230a402f1017930050302a301af30030401da071f030403050202021b060401d603050210080719080332c7605e29040432fd28580827050401c01f0811040302850804032d050403860d0102071206071108070b0231a93001873a0701062408012d33f901df120e050301c01f19030430fc0190085808070321080101b11ab6020201b31ab502024001022d33a901f807213306022d33d901f0080724060220010232a96e0c0904020801020420020136e303090318290602038c0c09030536da1104031c2506020c038408020b02151e13090236da28020636fa081904060e060230e0038c01020c091b130a0c1f0b012d01f931866f1c042c251c090230c0743b141d071809014c1b0b024330df7a064021060331850185241802021c0401170a0230a102bb01802f181906034331d9021c1f061a0a07100a02318a018040200f0503328a0e1808060c171108045c02fd31d9780f0910170a0707091b050e00,588)))) else (if page<9 then (if page<7 then (0x2d34aa04018301072107022d34b2042054111f070235a60b010705050336da0106038c0c09031c050235a9083860040331924f10150338060333a34c030c10180602028e33d1019c0211050201b52d33d004019405042d31d101f807113057070401e12d33f25a1c09060333d1220278040f060236de010603941d020536e31804030c050201d70910010806060201b55b33e7600102250b04440a0101e0100807040301d709100b040341070101e1338440432105021010020218010308040c04090503080802021c01030c01030404020234851011020240060136e3080403040333d9770d02040121070203a418040311050233af01fc0c181b4d0c0318093f0b012ebb02a7287c0408100f30090231865b20083d1b060231865b200838061a0702318a0180083817050232b20608380801020c080201f92f8502b301804f050331bc02ec20204901072108032f8502b30180400f083c0701432d32900a1e37213b08012ebb02a728018008100f3005370a0131ef40412536050104872f8602e9404128060232a4200180410f0f050c08022fac6401a8183f18110e321808330c0131b87a060859050201f92f8503b3372a050201b43293441b1205022f33e21a10191106025a3195202009180f30080331b87a0640040431b8220e270307050207222f170a0d0204872f8602e9406901320701038c0c090329050436f2010603a410020510038c1c09031904062d090101f730cf018010313706023192740c2f04042f853f02fc26090504030c0903041806032d33a4028408384f0102071807192b050e00,583) else (if page<8 then (0x1e0100e030301e018020401f0080601410501060c040c020a03040506071110050306013b1630140101b7390203082058680808060107120f0b0201c0300807040230030606040201c0300e030301c038020401f0080601210501038f040c0c06160601050406090c0201c02502180819060101c0201807040201b7291b04040201c020020401cf111e030301c038020401e018060111050102d75028060105040612100a01338c048a020f07050407050e0a011001d0100e04061001d01707010504060a090101bd4101180402019d020849040301c020100f0402019f213e030301c0201e030301c030020401e0100e01090501042c040802051d04080101c02010080703060101b1020e020d053c07020291022e0208050501e102060205051c070230b630024e304f0504081002120c030201de020e020d0504080210260201c60109060802010d0f0b1024020206120004872eea1c03a9019c05012d30fc02b3423e0193060133d903284c0d02650701018701e132f6106c0c0b610801048931e1042d0403048931a6600c2f0502318601800c1304032ef1029544201807030c0d1c0a0235a9083851040335d5404504080f5c070131d701be0e2c0711012d55090102b343020402db1b3d41040232df02db1642260219070201b632fc2040180f13070202f63d380952050101b42d5a2f338c08403d06510a0102ba33bd1453245006012e2d30fc03b33806064f080133a31812025a18040849090132f3041d137b050236da150318040236e31309030805020708030603150307025b2d34a30185080220024809012d2d2e2d3284141101f807031e177844050f00,607) else (0x2a301c0011e190722070120010230100202380103080802023e01030e010306022003015b33e76001271d040e090102160c0102b201c30c111f05021001e10707090712070130010220200202100102380103180802021e0103060210030101bd12020601c30c111e01090f070101c02018030401e10e0907050d06010180311106080a0601380102180102300103101002020801023e01031e01030e0208030130e60180402010140507010401013e01021e0102300103101002020e0102380103180103080802020602020133fb42027c30080721080204b430b618281f4809050b440d0618090e0202ff1f2c030121060436d1010703930107038b01070387010702ff40201008060107080002de062310050a06025b32fb01b60a10080711010e1308070d0202d219200704130603334001be1129070519080502e30f0e100b05041009020423050602eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e010080741060600,380))) else (if page<10 then (0x318a01804020190503318a0180570a180b060231b84140104628060310570a4f270a0e050b090334a9780a021c172107042d33af01bb250405339e4906018022050501c020020501c11f18030402bf01c3290c07090604018a45181e051306055a03d50807050407070301b70a38030402b301c0020602cf0408165a1006020e0220190c04517f050c1106060301b90739030501c01920040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c060101d7190f030233060201b532f64726191a2126080201b623182007180602019c2f8502bb01c00f210603019d5a2eac02bb01c0160a1008036001900f091f1a0f07030199040b21041c01030c0f0a0201853b2112040301b7308503f50d290408070c090336cc1b28110810020c0802019d5a30e7754b160a10050a090b010a290609060516070201c020100f0306060101ac29040803040518080230e60180402010050303d730dd2702601e0809340d140b02019f28082104042d31fd018e11411e010925410a055b32dd4f0a1109041226310a0501c020020501c11f10030432ac3050018404090f0f080330e601c020110e050301c02011040a05060201c0201f030401c030020501e0100f030204060101e0100f0603050134850207070a073f070201b5019d31e17e3802010e08032d33f901b7280811060434b37e08320107071f080201c0011f18040401c02117070403018e3217220404018e32201801060f070201c0270a0e04042d33f901af11271107180702080b00180802021e01030e0103060240070400,583) else (if page<11 then (0x1c0300807031e060132934030080c05022d33a95001a80711100f20090333ae297738040433ae29018827040401b70a2618040335ad7e12070920060f0803039b04033b040401af12020501c0013003042d33a95001af111001200e0903634f290601050907035b34ab0801c0040401a40c28030501a7080623040501af30081104044e2b0190030501c030020501c1010633c6404510052f0605019f08062c040534a83501aa03060301800621110505180703020c0807070333d47a4a030401b93709030401e70a080605050201c030020501c31c110f040401c038020501f0080703021c0601318a0180370c142106022eea1b02bb166a1f4110080235ab021c29371807060b15040e0c04192603020c050502eb33b5373f0a050632db01913f030707070504180a01318a01800d3339050234880180570a1817060101f82eac03b3180f0709182b160a0101b531de01f0070e1925041207130b0230e60180053b2310060201ca30e65f21053b280b080231e628180f11030409030902328a183f0a0711060304b52e8f02f64021050a470c06090b03318a01806001170102150801019d5a30df58683f060232d301a70a0e0a073007022ee91d02b2776226060234a6019d1a3a0404019f111001200e10070204872f8503cb3f1110060332f004aa0d070907060235f6562a2a18050302b301c020180106060201c0172404110501338d03944f1e120e13070201b22c040e050e060201c0201807030e060131bc03ee0f022c040f07045a039b092d04080705100902318a01804020180c06022ed802b201803828190b0c080900,592) else (0x2d31f11302ab09110f12170106080a5e0e03400103041c0240203e060308021e030102021c030101cb2fa1018801b63a010701970802103002022020020220100202380810030140020e030136cc4d031c0207060236cc4d1f0203040d07010838020262010320180202300103101002023001031008080301400103200206030120100f077d050220040202020204030131b108473f0402201f0202300103100f020238010318010308070109040061480c0305073507420f0f0b022d33d901d9020510060433bf01f9020601b430e301c101e00e02080741090101e010020501e30d0807033e060133fe0712030501e010020501e10f0807040301e010090605050201e0100f030401e018020501f0080703023c060132d32603486705023488018037071939060131b80180370c1d30060136d7070f02020c020807122f0b0131c3113f78040233ef0f020735a30e010712050536d70f0a0f080719280801348701bf02080720060201e1170106051b060230fe03d20f3a040330df039b2908110503019d31a9724e2e0a060330fe03d20f3204042d31d602a301c0040530a402a301be0230050402a301c0012f0805032d3294038d0742050401c03001070721080700,453))))) else (if page<18 then (if page<15 then (if page<13 then (0x10010101fc03040e040101e01e01090b050101fc030909040120100f060401040101020b020032dc50301f283f060103860d010202033030080131f3120e3e3a05023289201d5407260601039f290204032119040f24060103af010503aa010503a7010503a20105039f0105039b01050c0222203005040385012120040c0603300403050222060101c0011e020f0f060201b7091f080a0e0602039b2907090805020187339f380186210811070336ef1008071108060333a75e3303042d33f901df030535b1290205339f38018621040501c01f020536ef10080712050401c01f080a07071f070130bd02b81e01402841070401af30081107051a07013192740c052a11071911150a0101e0130507052b060233ef0f071208071917080230a403e102380710060201c0012e030432f004b7020536ef380709040301c0330507040235af7229091724060336fb0417091b040f07012e2ed802b277094044070201c12e0907050a060133ef0f07120f191f070201b70930010e18060201f00807030213060235901d04387f070218080336ef180f1107090f0702379c041701020c060236fb1b0a1a04080707012a060903020418060a09000180010103ad02040847050232a91d42030210100202180103080840030120023e0301380820090400,481) else (if page<14 then (0x30e3039d2b070a020a070236e6052b030436e6240c14040334b875018b030536da0106038f0c41030436da113c030403982b020536e60c2411040436eb010603ad010603a8010603a5010603a00106039d01060398300c0309050202fd31d37e03040809111d110203180d01542b030608030904140901348401bb0b152411060101c0201c03030e060133fa0920030533fa1a0807051b150702048931e1020604872d31b6045c41060304872d31b604702d060331b47e02611b0c06023486019132033905035b651b1014050335ea01072d358d5b045c0505019f1c41030401c13b020401c020020501cf1c02181c050401eb021804140403070334e04d01af2e040401e11b0102040302fb5e020702ae01aa1c0218021a0201090a0201c0201f030401fc030306040230e11c02d2019f031a1c0304050a02048731e304253741080408090101851a2838040201f72f8503b331300707090f09021c028a3001b32104081001040a0b0233ad32370722154e040106080b0230df03d10408071506033a03d4021a0201090305090135f6018023021c01020702060a0201c020100f03020c070036c6010134e3010133b0010132bd010104a6010104a20101049201010180010130010124010136b84423030122010101801d0b0300,475) else (0x3a6010603a30106039e01060397300e010918060131b201803d0a190717120801423e601f060b0f0a18090201c502191e040335ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a18060b060101c0201e030432ce01c01d150c010907022f864503c7041a010306080201c03e020501e01e010504080601021e021c0102030606090130b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b06014001021001020420020102a432a3020208180201318a6120105e0913070110300202201010030140010320010304020e0301400808030131c6011a03061906030f760a02043c020220200202201c020230010310100202300103100c04030101c020100c030501400103019d3382152904032001031002020d0400018060100c03033e0701027e6010020d0603018060100c03050302bd60120306028e01801f020a020109080232d16b10086d120603018060100f04040180601c0305018070020601e0100c03030638070134b024036410080102040517210c0103d92d2fd501fc0303011d01ac0c180c0c00,433))) else (if page<16 then (0x2eef038a201178050202a52dfe03a20304318020207104022eef03aa1b030330a302f32f090c0e6e070201c0201f09040220200185030331b11041030531b1210f051c156f070301c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010104a050020160200202101002027e01031e01030e0240030120043c03010180010320010310010302080202040438030140010210010202200201019e32a9280f051c160a041d0a010818020110300202201010030140010320010302040c0301329c060841370906012008020204040803012f8502cc0231330201860702202002022d31fd019f411e0109670803201e020230010332ac01c03f0a07110603100103020e020f04002d30b51b01fd0180540c10014f0a010180600d060b01023f080130ff01f00f0504384c0614090233a16a060e060502018060100e01053c0701018060100e0109060202b770040a01030607020180600d120404018060100f04040180601e0305018070020601e0100e01050438070103940a2907070121070136e60a290f061b060136e9010603ab300e0109180e0700,422) else (if page<17 then (0x40010320080202020602020401030201914d030a1202040809012eac03b337400907060101bd12111f09050601018d33201807050311080030a302da40080199050131ef400191030132af010331d94002032eef038a20080189050131e601022f31b9018003012f851a0380081f050231d3250b151b04050a7a090131ad3f017904012f8501bb01af141d100603318a1c03110c03090418780a0130c001c00f280d0506022eea1b01bb0196193128017709012eef03aa08137605012eef02ea404604022eef03aa083e4b05012c01b401f831a60304290713383e0b0101e0100f03023c0601338d552b18040201e01f020501f00f03020438060131f008170a070722271f310a012eef03aa085e2b0501500a2626040202f01b0f0869062a070104872f8603a90961050233a53e5403022f33e2431127050132ae01801f081948082008012eef038a10086f0c060301c0300f03021c060132f43865540707190701019e2f85038a100189050202be32f31807023f71070230a3038a1020690502180a5e0302019e329f09681805023381107613040201c0300f030301c0350204020a02290a0906023381100183030401c03f03020418060134e7030840301f11070130a20390030710041559060a0e0b0131e1010431c32020018504020c0a6a030231f920018303032eef03aa087b040303bb0a68030301c0201f03020c06011731c2202066200b07012eef02ea40030331c32020018908100600,540) else (0x1f00f05051e1906024330b70180403f0a071f080140010310021e03011b01db767a0f05043b080240010310041c03012f8502b36120105e06025b30a302d2081603176038090234e90103400103100103019d339702043381010408783e030432910180060908050202060202040418030132a93737090917060136f01802060f091801110e01091509012f8503ea02032eef02f07a03032eef03905a030332a237400302103002022f850104432eac048a030330b801c00197030320200202200103101010030132bd61020c09085a061f0504380c0232bb7010124e1f09013709022f8501eb0180601f0903062f090233946d13601f03150703018060071805132907022e5b5b02a52ebb02e640290e0a1f081b06180f026e2f8502bb6858050402a13220071701153a20100a0233fe070920040433fe071a0f180503309f01a90f300a0e060302e9019d5b31e61f0918160a070a0330b61801a83f0a0806090f090140010320020e030132de01851a280f1d060201c00f30030533ae29018f2003061b070201b533bd2619290f031a080230df03d10408070c060236eb300c0309070602400103200402025b358b6654040402bd308702f640260a30091118020c0c012f8603a9043c1236060201d110061830050201e00718032d05022eef02b33d018317280602018d33170a1e05022f8502bb019f241d17060233af0808110400,516)))) else (if page<21 then (if page<19 then (0x38c0441060e07060250741c1f030e20100f0a27241c0d0336fc1d020633a40287018c1c0216030912030a0201bb061f1d04034501e9019e021b23030913090301e00b0218041405070333af01fc020a14247e031b0102090c0136e339031409070601601f0302041724070301c0201c0303060601018d2a1830040213038c0502160204122b09022f8502a26977110f10070201e32d34c7071148060360019b042216210603328f201030061d020517070a024028170505180605080101be1d021c010207070201c02018070302140700368f01010180010104892fd901c91f07020305070f1a19274f0e011b02d1018903031b03d1092004021b02d10199030333ab226d030302046703032e30ff01f00f09384f070310100202339d01020c09100f0d2313250d03400e0120010310023e03012001031004020202023c03011b03cc021c10053b07015b01f730f00180600102250f09021b03d12903032001031008020202060202040438030132c51b02ce7c10201030080133c401032e3380061277050233cd010333ae4f020333980104329118370303019d2f8603ad022b400602339867020330100202038b061237310f060233ae06126e040333fb0104019d32e0020432ca010432914f02047032d63737040334ab0104019d3390020432fa010432a967070920110600,494) else (if page<20 then (0x36fc010701be0107241d030912050301bd12110f0f01090701038e2316030912010207090101c0201e010504060132d42501b221070502018e301d1f0204031608000180010131d21603071007080a0802041c027204016001010801020440020128010124010135ad7e0711312206011e0101100101380802010402060301308601e01c157205023c0102380802020404020140020215040001872d0187019e2d5b2fce01af490722730c0136da1c020534e04d01881309050436e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c042407011d01893209040336e4010534d4010503a10105039a0105039137020432fc7d033404045e019101f807050c2c070407061b1c040401c3040218040503019c1c0c14060314070236e33903011305020395380202021206020390281409040436e3010603a5010603a00106039c0106039901060395010603903804060e050234b10e7304030425090b090a0236960a3e050c270a0e0803070801101d0a090510090132ac245c5f081a070107100c0b0133ef01404103112709140900,425) else (0x180010103f0010201b201cf29071111600701200102080102024002011030020104a82802012d32cf01f8071110202108014331d9066104024040020278010338082003010180010340010308041c030104c0010201c038070190040202b30836060309107708020180010340010308100202040c10030101ef3801c007110f181108032e2ed7028b01c03f09081009090120180803014001032001030204040301201e02023808020201c03e01050c0187060338010318010302060217040036e1010603a20106039f01060397010603920106038f1806011130060134a57e070301171d0a08020180350b35040606022d328901a042018036071809011f01210d014331c7018040380606070235901b7e070708120705019907120f1a07060301804d022f04044001883601051c1e060418600b05018040380601051c0701754b0d280901050108090232f11b03d21230070713080101804038030401804137030401a907030e2a07060301c03b03011105020180403e0305018078020601c0380601050c10070136f02907050207050e080101a320020532e102c901881e040501c1021d1e040361241d031b0109160800,435))) else (if page<23 then (if page<22 then (0x1b90720190602060131b20180063a271d060201c02007170105011908002f850104432eac038a2001890501328a010231e101022d31df02022eef02f043030230a3038a02022505022eef03902303022eef02ea20200905022eef01052eac03ad0204018005012ed702f4407f04012eef038a20090705022f8501b301c01709220579080131fb1807017105012f8501b301c01739700601308a01c02018031606023394170a0e180a06022f8501ba01b91739016f070133d6126e030101f92f850204028f432eac02f279050201b52eef02f210694806012eef03b3020303ad02043d4305015b5930a302b3423e3e42080102d81318303f41060101e0180703023c0601019d31a9681810301f31080101e0180711040201e01f020501f80703020c3006012eea01ce7c4450012c1a29090133cd1051030232a738312804012eef03b3020302f0435d230401019d2f8603a307700502019d329118106705022eac03a31027040303a310081f40050210081f3010050230a303a211081f310f1908012f85028b43250b370e083f0306080c0230fa5f202009050630b765202003183f0a07180a01018a31d502d2380199050230a303a31708611006013288010431db047c030201f7319f38060e700602308601052fdb01fc156f04022eac02eb48572005060231df40037a040340090773040301c0201f0302040601329f035d20040231d90c0804030c1f7d0804329f010631dc037a020103180700,540) else (0x40c30030132d301d8020201ff061220040234c2087803030851271f0402590e20030302ea33bc1f310718060234b3770f131628060132be0e03773927060132ac01b0103f030202210801329118020333ae06126f0402400102082002010232cf01807807110e2208022f8602b2018040010e111f080134ab087016092a060201ff050d1e12050201a0070a07200a060202be32ce2e104f021f32080301f631b2018d0208262307080202010234881810306029011e080134a2202001801018060102bd2f6f2f8502ca081801b117090133ef070f103105025001a807120f0f20070201872d31bc03a64838060301b709011618050210010235bc03072a071006010830481f07120f070132ef01032eef03905a030331d9023b400402083802022f850104432eac048a03032eef03bb4f030320200202201808030101e00f1003021329070201c0010e08210502338c03f301160404318a018d330f080a17070202be2e32cb437a160602019d5a2eac028b01c03f06042f85028b01c0013e111007022f8602a3101c018b1d2b090709016001980703152a0603348801b7072318050201804f260a05130602028b01ff03020c110602081801c0030340010320020202028b01ff050c010f0106080108781f230505010180403f111305024001032004020233b101b704261703060201c02118020405010180601f060b3502190800,514)) else (if page<24 then (0x4331dc020431df407d03030180403c0303018060020401c0201c030310200c020e02011b080004b1010101c0201c03040201c03c02010181050136dd0106039e0106039b010603921c02011130060136dd0105039f0105039a01050396010503920105038f0105038b3c020434d43503091805012cd6067a030231b2018d0208291d0a1706090101bd0a160a18050201c007160a170105070102831e1e031b03031a080033ac01a70201018001012f31a602a10d0334103308022f33d40370076006012d32cf01f80711014e070101fb0411030330a50399380809074807015a33d7790807090741080134af1301870302028e2f32f5306f05025a33864050040233c60e3248081806022f33f10273040332f94d450303180802021337490704020233cf019e030334d8010432d4516e030333e767020432f5304f1f040335bf010434e8010433cf0197020433a567070140050120010308023e030101ff030e13040220010308043c030101f80106121e0502348101042f33d4019a03032001030810020230a102d84318081f190f0802020e020234c2018007030d30190700,416) else (0x309001c0013e0908100182080230a3039f1b0271050231d03f0505071a060a68021c0b0003af0102202002023c01031c0402023e01031e010302020180030120010201fe0109081305020401020240020134ec043e03015b34ea04033b05010180601f06030835070110300201338f6007050c0c0402060c290b0101ff041e1a26050101f731b724015b25060101fc0309191f21060140010201fe01090833050201fe01020718050301fe01111023050201fc03091821050240200202042002010180401b08040201fe0111072c041c0701081802010180403f06030815070131df403a202006060103f031bf3c18286006020180601f030501806f10060338060233e9601f030e30060230fa01802503183f061b08020180403f060318060201807f060308100507014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02040301018040201c030501403e02020180601f03060833070220200202600103201e02023285432d020f05023c01031c0402027c01033c01031c020203012d01ca31dc61040302b001c00204018040201e0402018931bc206f10011b0700,424)))))) else (if page<38 then (if page<31 then (if page<28 then (if page<26 then (0x2f302050f08100a4c021008021e0d00018001012d33ad01fc0c03444c070332fb02b1210311303907031c0440030103f0010220010304023e030102bc32ef0f2120252e033d090134d66b040304390601200103040838030120010304100202020e020208083003010389030b060605202408014001020420020136d703221d031e060131ce01bd0a460a47121108011010020101cf102003150c06012020040301018061021c03063803080104ac010201c03f146804020180601f060b050333c20180550b1f0908310802338f601f070a072a07026003031903061a031c0902038d02420418050232d001933202200612070236d7251d0e040334c2550b1f09080f0306080a0301c03f0a030435ab020183180917090107110a024001032002021d04003286010231dd01022d31db018003012ef102d92018077d06012ef102d50438070503308601e0220304308601e01c06010d060231a24206081006060870090131ca2018070e036c070101e01c03030638060101e01c03030e050201e01f020501fc0303060830060101f731b7018024040130a403a9085f09150601039d0105039801050394010503900105038d010503883c0311040231b60401830e1005012f8504ad02022eef0390019d03024331b6200183021c0600,476) else (if page<27 then (0x32d40180180711102f070201c10e3005050e09070132f003e70721171109070801308501f601f1182711070504200a00018001015b33c5086d040335d81e384704031e0240030120010302043c0301200103020838030120010302100202040c020208083003013e022003012d31ab727e0f090731012f01090f290e0234e8437e0a080d231f080135f7661f1a0605020204020235b2024037031c23031c09014001030208020235ab027c040b0a0623080335ad01840c171907060201ff021606260418070136da22020501091b1d030913070132f10e224e30120e070232ee10317f050c060201c11e020635ab0201801b20050408080235af019b200a07110601400103021002021b01cd01ff0c270e0f0702080810030134ab02130d0401328c084f0303202002030132bd6f110f044d1f093809020180601f090906290702019d3191018040480810011f090032b201023287010217328501800301338201bd06241a7f06012fa8018a01c32004170a780801338201be054a7305012f861902b1490710040b080330b201c31d28050a060230c001cf111f0504016908012f86029e1e2a3168060102bb432eac02eb0180050202bb2eef02eb255b42060101e01e01050438060101e01f020501fe0105040830060133ac067d1f040101c03f020501fe0105040810060134ae03100f0401039023084f20031e0700,509) else (0x32ac0180470830050233ac47060209270602018831d802da1017691f2108010180400b34031e0601019d319101801828441c070135f760031c060b12070301b55b33e7600324100b031b0a0132ac01c708300302021a0801318a6f200305318a018708022f200602318a01800806331f0602432fe001dd4f0a271a150a073f050c030180403f0302040602019d3191018040450318070134eb3f0808317f0603018041023c0a0502018040013e040433b301ff21213610300505170a0135f7630c10061d030a11090103f031bf3c4749050232e102c908018841050230e60180063d0419060235af3c4738040301ef3801c00711101711080230ff02ce1c01a20403019d31910180404205030180403f030401c7041c18030e06020180470830050c0602028a3f0201c40b050235aa01072d34e93f081801a0060430a1028b01c003052ed7028b655b040535af010735901d3c403f050435af3c4f3009050334b8757c3f040535b03b450a30050535af010734b07d0207359815019b030634a50c6f20040601c31c20030605030180403f05040401807f020601c03f020602a601cf300302040603028a60604503080602018831d902c90801c2050334eb420201bb04042d34e93f08380180060402ed30c0020282040203313f400a042f85028b01c00305019d31910180403f050401c1023c030433cd450f0a131238070433c9020c5738200a070335aa083801800505060301c03f0604040332e15201ff050c313942040107100c0101804304381205020180403f0504090f0701019d319101804044040c0c200900,586))) else (if page<29 then (0x2d31db0204329c01052eac03ad0204570502712dfe03bb030332b20e020332860104329c020c0303328a01042eef03b30204329c060204328804084f040231ef200a1b0312060304080f200a1b03080a090332b80908460402404002022f850104432eac03ea030330a3039a08480403020437030332880105020c0204328c082f0303202020030102b1261909080503019d309101c03f07030770080234e70b0769040233862d0b0721481f07010180010340021e0301018001034004020202021c0301018008180301018a01020180010340100202020e0202040c020208081003011338107004023384084007090801461907210b0002860180600f10063b070101b5328d01800f401107203909015f30700504030180601f03020438070132e601800f0838111f0901370a010180601f03020c060201eb01e01f060b050203d92f8502b21b021c601f0909030180601f03050180631c030605030180601f05040401807f020601e01f0302040806020180601f0505050335ad021c7f09010707020180601f0309053007010180601f03060b06022f8501eb0180601f090907030180601f060b01022d080101b543319742021c1f1108032d33e9601f030e0707020180601f0a0806290701018901b532ac4808304e3121200a00,476) else (if page<30 then (0x36d703110403101918080136fe041904060e0601338d03ca0711132c060202cd3e050330050401b70a260a0e050201af12020501b70a300707050235aa1237010605060101c0300807030224070002ca4302043f030106040301c03f03060107018f07010180010101f83197053d027b060101f82fdd01ba261c02017a080102d0182a067805012ef01902b12821071709080232b801037131b102032eef03902303032eef02f03f04086f060102f310020d0207086d08016a01012704140304018b01c01827110718096709014302a50915200a180207020d660c0132b80103432eac03b303032eef02f043030333ae2802032eef0390230303028f31c1180b2d113707022f850104712dfe03bb03032eef03900204038b052b0303328a01042eef03b30204038b28020430a402f03d0204082f070231e40718050c2d060231f0054a0a04034003151803072640080101b55b30a402d11806052d1111273f0c010180023e03010180010320043c030101800103200802020206020204043803010180010320100202020e0202040c0202080830030131d702f21e7a04024331d9025b04022f8503b302032eef01052eac02f04303032eef039023030332b20602033286045720210500,458) else (0x180010340010308040c030135f66107080901062011090a01041ad00202041acf02024001020180700e0109170602100102300802020208020132c601c027130505013b1a9602043d1a95043c040201ff050d0f2f05027032a0043803040807490403110c0230100202300e0202380802023801030801030801f702051a0818080706020b01030b01212001270700432ce70180030136e1050a180623060136e1010603a20106039e0106039b010603970106038f08060121200601018043350601110601373e02493e0504018040380601050c070132c401804027110a060132c601903030040401c0032d0807032607000180010150010108010204400201202002011801011401010e010132936e0c090401400102380802013c010238080202040402014002022504002d34aa0401840924060235ba044045040436da0c09030434e04d0190030536e3010603a4010603a00106039d010603990106039501060390080403210502039d0403101120240700,372)))) else (if page<34 then (if page<32 then (0x30c101f007080663060130bc018801b147040431c401c335030431ab01cf2911040532ec030c0c092004080a1e0a022e32cc011007200a15080433840e0a161a050a09600901338407090f290f0a070231c401f1070c1c05033288380401050203190c015f0b0133c6225e0301329010043d093f060101f0080703040602060103023c07015a33a026182f1029070101cb30a901c0032e303f070201f0080721040201f00f020501f807020506080103021c20070132fa310a1307045819080130a302da4071040232911868030201b430a103950d0c045907022e70329f205118060131fa1076030232a302046d040232ec3f05050710010302134c130c0131fa10100265050233b209710303370920510612060107051c170a1707080a500f0b0133ad0704057b050230c702b30130070a7a070233b80104329b0e7203023384101a2512510e070131fe01c828010e090315160a080b0132cf301001830402339701046f32aa20590605012f31e030100185050232d201042f32a5047c040232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f0302042807000180010103f05002011001020801020240020106020601051c2107012020020101fe0118092017060140400202780103380810030104b40c270300,493) else (if page<33 then (0x35a307070812170a070202010234af02700709061220010e0a0101803d1229070509070133b55a020233fb010333cd010333ae4f0203019d2f8603bb1f4005020838020230a303bb4f030333eb4002033010020233ae30500f0402019d32e0020432914f37030302fa2130030334ab010433de4f070908050130e203e7070841050230a402a301af0f211906022d34a30711101a070529024f080c02349237070f33050336d70106038d071230040336a03707142e05035001af1206200a070708014330e570503807051b1424120b02400103100206030133d9018a2e0b040240010310040429040035b1102001a104012f8a02b8033503040201018f090130a102da400302018731fa10030233ab0104019d3290020431fa07090189040133c4010232d40102019d01032d32a902023293010230a302da30100905027132a3020430a3039d020433b4010532970c02040180050130bb02b81f02380771070101b431c401e705020416070430873602c91020080c0407056c0b0133bb010332cf40020331e037020433ad0709200402329007090917050231ac01c03f03021c0f69080132ec3f060407100f02670901339001c00f210f0366070133c6010332a91d020232a0200663280500,460) else (0x34b3771003022d35b0020331d90187020334dd01820203080802022e3584080186040333a75e020334d001045c018734ce030433f601045d34b1020533d701050377020401b633a54f0f040334b3010533cf087e030435aa0708030334d8010433fe010435b1010534a901860107040301e334ce09030433a10291305602060140080110010308023e030110010308043c030130a1028b018047183806012f2c33aa018008652a070301b432bb0718040301b432c20810040332ee10305709050333ef070f0207073107012d31d701d201f90621060234af020c640707020612090235a3070708040e2f070135a3070f12012e060135e301032d35b8020310010308010301e334dd020434850104358c010533d70186020435b1010503970801200402021e0202041c020201b432ee1010771011070236d30c20030101e334d7060103021c1f080130e203ee080729050233d41f182004022d33a901f807051c171808014001020810020133cb04086a061018200f090130ce018f100216093107022d33a901f80721050301f807120f040334d231780e08060c21080201f80106210f12060234a57e0721170a0e290800,433))) else (if page<36 then (if page<35 then (0x1fe01091820050132be02087d0c0501338a010432c901044532c70878082e060031bc3e02019204010180010132bf212e1001030605095b0a0131ba021e7404020c0440030132c21402021001030408380301100103042002020818020231d50478081205142008011b01d12c047c5010010f040a0109190e01400102300102041002010e010132c9018002022f976e01b60a460a660a0909013c0102301002020c040201022d02002fb30390018f030132d001022d32a5020245328f0180030101f00c030938050101f00c0321040201f00f020401fc030918200501019d32900401830402328575020432851f3e02050e0601019d3390020432fa02080b0401349001020187338d02027131e030100183050201cb2ed803ad70040201b430a302f210306b060232cf40200303338f081863040234b20103019d339702033381010333e351020332910180060c040271329b020433870501800303319801f20d10080a5107032e2ff503957c0408022c0800018001015c2d34a9018f04022e2d34b103035c018733d70187040202be32f408285f050235b2721d030235d31040290400,420) else (0x31ff01f00f070218030617090132a2100246040201811e213f040234a5021b682117060201ff030607110f060202e833f60810180811070132f10e224e220e120e08012eef028b018523180504019e30b208565f0625160911063f050c0e0101f730e1019f0838110f092e090231c211102f22070f0202050216160a0e012f86028a019f08191f2907021d710b42040335af711a030401b50e0c33040335ad023c7f040430e201a404183f05040180430c300404048931e1045c20030607021c028a01c12e1305040180403f0302040602019e3190680f290713064503080b0130b75901820717070e0b49090232e15201ff212136103a080235aa080801b0040335ad023c7f04034330b701a2021c050431907f20081905042f9f01f1651d071e080a080530b85868170a1e1101073f0a03018041023c0403010e0901090e0f0a080201b50c1e2505050234a77c0708070218180107300b00018001010e02400301100103020838030110010302200202081820030101f00c03211d050101fe010509131d1207013001023e021003010c010101fe0126020818060240010302080803010801f60105021a081808070a013e010201fe01051c2d050236e10106038f0e0121150502301002020e010201fe011e0a2006022f08003390010232d301024332d102024332cf0180030132d83107070907050d59090101f00e010938050101f00f0918202e0600,523)) else (if page<37 then (0x180a1503031030020231f201d429020c0c24070234a2093769040334ac350505174817100801038b18181f310f0601018001030e161a020e0501018001034004020202020c03011001ec030a03340b070131fb186e030232933737030235b2081632301e200702019d32a90204329367020333c6184f0303019d32e0020432ca010433c60105329118373007050232911837310609060101800103400808030134a220204838050301f9328f030204010e03150908201f0a0631100031f3120e78040101f00f030204380601019c31900180471831060132e102ca070711090404301f1011300d015b33b301f00708050433b301f00906031e060201f00f03021c05025b2d33f82b027c0f07042d33b101f001020c06040192020b0109050301f00f0306040301f00f05030401ff030204040332f37c010e070218070201f00f0505040301f10608090117060235af7c0f090315060232c502e802027a0f090810200a0135ad7e0f090712060234ba019060030b01020708110a0235ad7e0f030535ad01850809040432ee080188070218011f080135af7c0f030535ab027c020d09060435a3010d01070218070301f00f09031503060235aa08187022050301f0030c031f05032d33b101f00f0919021d08012ef102a138080f0918070f0326180c0231ff01f00f031e050333b301f00e01051c060331ff01f30c03061807070201e332d701f00f0a1806070201f00f090318041907011b01db762b4f0f03062117300b00,549) else (0x780103380802020404020103df010303da010303d6010303d3010303cf010303cb040333040036d703041e040436d70107038c030919040403ad010536da1e04030436d822021d03090601452d99067a0605012d33eb01800d02200e3b07090201804f20090601053208000180010133be02047704012fa002ba3505050e096f080131d70390130f6805012ee902e73f18090712070202b702161812260a560801019c32904f030233c4010333ae01042eac038b183704022dfe02ea202004032f8602ea20190730060230a302f04b030330a303902b1f04023592051a0302019d018831b0030431fa17101018050233c6221540040110023e03011004020202023c030110080202020602020404380301019d2f8603bb1f162a060102d231da350505174827080110200202021e0202041c0202081820030101ea01807f0603081f0701039073170301039001031f067a03022fa002ba35030205175f080230a303a3224504024040020201f72eac03da03032eac02f06a03034a01033392023b03032eac03a3370303019d2f8603ad022b0503019d2f8603bb030402f04b1f0303019d32b810183010310700,429))))) else (if page<44 then (if page<41 then (if page<39 then (0x2bb0e3107070310070231b601f51209040431b601f51506010f060231b601f509060c070907020801d50208170603090808080b0201941c01c0220111080305600a0131b601c03828015f060102b2232005110603070a560a016b01f50a0e03010f0c54090102e70601070703100703101a070707030d070408102b07110607030e520a0101c0380601052b06022f5801a60f08200a07070901180c0201c03b03011c050301c03f1105020414070201a33f070710050331b601f80303120d060302b803152a040501cb380717040432f94302063c01071e21070704053f070304090712070201b7182603057a01b71b230a050401b718290601210f070201942601c70b060105020a060f0b03019d31df01330c0910080803019d31e0092a0c0913050a090201c0380728080502182006010512011107090201c038072e040301b706420826020602319802b8112a06010e07040e2a07050207210703670e01af11300106080e130a03019d31e9101a150505101a070e040531a501b1370810110151080101b52d31a402a4400a070721010e02410d01018733d0050c310707220610102b0c0133f501fe01050c1016061c280a01018771329b0e2807051c22090101f807020401fe01111020050133019501b709172828083b160a0133d0110718080a0e1f490b0a01338b120e11070a5f070202b13f03070406010d1806130505070a10560b02071127030205070722470a0b0132c304082f3e02090701712fb2019501f5030c0c105c04360b00018001014201014001010a010101a50102400102040802010601014040020201c13707212104330700,600) else (if page<40 then (0x33ab01ff08070210060334a57e07130e05035a33cd01831809050301e332cf018078180e0217080234a50185180a1605023485018006731e0c14070232f102047837050335a3070f0918050333e760070f0a0611070335a307020635a4060f120f050301ff081a0e080a06017132f24c0302400103083802023e010335aa400a3e1127020808015c32c9018606730e031020090236d802041e040335aa2020500a0c1d070201fe01110d0a19060201fe011117081107070135aa1030481e1d020508012f33a3020196026401020c090335901b027c0e0136070235aa4048030436d701061e2005025c33c6211f51171e070204010235a4020b0135050336d703041e1f0104070130a303a317085005024001020802020135a303040f040535a307050a02042c070233c060020634881810030534a20f013069050334a21030571220060202bc32f37c07081020090802420180360710020f1a0601370b0004b1010133b601023388010232cb01024332c902024332c70202019d329b02023285018002017132c30408780501338a010433b404080276050101c0380601050c7007016701c03e01060b010a65090132f91b1e0a071063070101c335060121050201c0380601051c060231b601c3390212050301b706380a040401c03807030402b11804031106060111090301c03e020601f80601050c1060360800,507) else (0x1b72d33e810560503060240030134b30f0840040434b3171030191633070132f102047818050235ad020183030335aa10304107050335ad018104113105010801030210020201f807050c013006012d35a4060807042f070101b532fd1030040634b30f1917180e0328080202bd48070b2629060101f831d8040410183e3222090135aa01062d34b1771030050435aa20204804032d34b17a027c050435b020203b072106022d35a4060819050234ab086521040334ab087016040334b370020533a73d0b070f050301b530bd1302ab0940291006120a0208105a06200806025b33cf0f202029161008035b32cf01f807110e02210801080103022002021010020201f80711070a050201f803042101200601368036110b1f050134b201802202490b0c1c0803039803041f0404039807051a02041d070101b42f8a02b81103356707022d33a901f807181806025b32cf01f80708171107022d33a901f803052f33a9019202640721070333d473071110050301ff050d0f0f1206010f08400e2122110701338c42061f380502339640191602081f07022d33a50601f9060813070301fe010e0a091d060201fe010e0a0c1a06022d33a901ff0819050334ba40291018050301b4339501401916060434a20f31480f05040199070701071206035c2d33a901807818060434a2404803052d33a901f80711050433d801857a0809050435a3010733ab01f8070f040501990707080210170a370900,538))) else (if page<42 then (0x35a4060f020709060233d970070f1005032c5b32cf01f804065b32cf7a027c071107045a34c9070f020e0220080131b80180080633050201e332cf01807b04080713080235aa20204811050301f807050c040335802d0183030501fb04080911050201f9020421040334a240480f12050318202048040533d401f8071110011f070101f807030e13050201f80711070c1d06010199070f03040199070708012006025a32fa01f807111f060233ef070f10040301885b32cf7a02047807110e110b02019d07030c12050301ff03110d0f05022e348401800870100612010e110b010230fd02cc060857190e0a270a0201ff03020c072006022c5b32cf01ff11070719080201fb04111116050201b632cf0186010840390f070415090c0131bc02f7180f18180e0307430a025b33ae22132d37280703010605060709061a06380a002e2d34a20304018733c82020018a050103af01023808020201e107110707021a07080206020180030140010308047c030102a3140d21070772070140010308100202040c700301029c07050c310707056d09013801c0071110170a07043801c007050c270504010710690c013801c70513200505071007620b0140010308200202041c0202101060030102b11c1c0401130407055d0a01348d402056040201f82fa102b007051c4d070234b30f08400e050233a538020332fc5110030332fc5a0706540501029f06012e1207071b07090202a620202906015007012f33c60e02304842070101b633c906067b40370700,561) else (if page<43 then (0x3e0204030101fe0102071820060204872d31b6043d25060301fe011110031d0307010201015b30fd02c92071171b02013b0a00338901022d338702022d33850180030131f3080a0e6e0501019d329002080b1161070101d001fc020141050101807c03030301807e020401fc02012120050101b432ca02022013060101b4019e2f8602ca081821185f08070b013381067a030232fb40710302019d309101c0490710055b080231e03709180851063a080001800101028f019d31d9420402019d32910a7d040171329b0e2f040202f033101f4005013c010108100202020e30030108200202021e20030101fc030c1014140601329b0e67030202f033105704024040020238080201018002060301040101019d31de7a39060139070031bf0450280a3e060101f80703020c050231d9780d030301f807060b3005012c5b32cf01f80711060434c907050c04045a34c9020733ef070f02070722070134a20e032f4821060201f80703021c050235a3010608040435a307030507120602339e3111710e050301f80705030401ff03020c040333ab01f8070a07050302b1180188030535a301060f0404018831bd1b02ce2c083818080702100c0234ae106519040301f807050d040332fa01f807080a050301d201ff050c010f060235a3070807040e060201ff030e030d20380700,493) else (0x1fe0105130920060132e15201f70811101718291f0a0335aa0838410a15060301fe0109080d061d070106080a09061a060101fe0111150219060101fe01090510050301fe01090f0612060201fe010905130f060201fe01020f130c113e080031ae01c03e0101820501018001015a32910410400501380101020e3003015b31d902c90188030c2d070132df02ce0183030e2b0601404002023c010202ea32ee02018b022e040701018001034002023d04002f33ff0184067203030e080235af7c06030401fc0303060830060101e230ff02ce030503090e0a0f1130011e0322100101fc0303011d050201fc03030618050201e233cd7c0113050301fc0309030401ff03060810050201e233cd7c0f0b0a060201fc030c0c0920060101fc03090811050201fc01020918011f070101fc0311130419060136d701020702191d023c0900348301012f850102432eac049003012eef02f001a003010180010132cf3010760401328d0271030130a301042eac03ad026104012eef02ea40105605017132c650030131b001d9070907030c0a4c09017c040202020240030135d52020460b062f070101b331ab7202018b103131021c260b0102bb2eef02eb0180040231d702f240392505010401030220020232e102ca20081c0c1007110107071e0d0231b2018d02082606060201fc03041d012006014c031110010b010209090a0101fe011110031a0607016a02140504013c043b0300,533)))) else (if page<47 then (if page<45 then (0x33cb01032f6f32af0303019d5a2fdd01f908050202a42619070a15060302a5251905020a100502590a0101f72fb70284040f0904055709012f851a02b13f092706020220280303019d3091180e01b20e110807110a032e338f0818040230f301f9261907050501993f050202180f070207050c0e0217071f0a510a011001b0102f06031018080233ae1810085005015d01c0011a240702080b1b0a025d01c0112e09081016080207029d071f19071a0f074a0a01019d30911801c02e1109070331ad01d00a0e040501d0030e030601c02619070307070306180a0231d401c03f030301b40101f62ecf019001cf290711090201e80306081007030e4809012f30a25d3004018c3f090817080a0c021f031d0a07100111070902019d31d1180e200a07091809031f05020a0f070a10010e090b0302cb0f09180f0908100f030601470d01061220112a460601019d2fd502023801c003041f021e020711263a100132a7102831040101ff030204083006012ed44302b348282021070133d01107060317071a02033b0b0233c93f111003043907020110071104091f090f08030e100f0a270a0201ff03020418050201ff03020c10200601039a0206010508040408040a02056502144005000180010132e15201f807141c1278080102043c030103f001020404380301040c02020808300301041c20030130a103a20266040240400202023e023f0400592dd90180030101fe01050408050201fe010c0530050135aa0838470404018832b301f00e01091b0419360a0401fe01050418050201fe01050c040301fe0109030401ff0207030401ff05040810203e0700,602) else (if page<46 then (0x35af018912030301ff090f0414050201fc030408040401fc03090315050335af019704050f050234e04b027c071e0e0c08012d32ab335301ff0513095710250b0c0133d851019304180502019e32a929061f050333cd7c070718050333ef070f10040333d101861103042c5b32cf01ff1107071108022f8502b301800e32050334a506780e0404018834a70183071a050301ff0503190f050203d930d90180030531a831080199040301f90611110e08060134b21001800303104828101807060133ef070f02101106410800048a0101338301022d338102022f32ff0202019d3291020231fb01022ff602f01b0180040131b7057b030133ac067a03010411101703020c07024302a40304053306042f852702b3102009060301020b0109180f0306090301c03f020601df20030204087007012ed44202a50f4805023c0e020232fd40086904012ed402e70f41070465070101c03f030204050303030108150506030c0c091b07060401fd0f3005020218070201c03f030e04032d3001c00f0504270705276401c026190906042f30ff01c044040501c03f05030501ff030204040402a42619070208060331ac01c03f030502b12619030506051c170a050426019a261907030710080202ce041e1a1805034e01fd3f0513050301fd3f0502110960070130a302ce401f5e050101c03f060308155b070133b50e020302d3328f10081059400700,519) else (0x18934a905135f050203060a0937284007015b34b60864023e060103105f04040202023c030132e1038b3e08040202060202040438030135d806185f0937060131d240330233050135ab027b030334a50477030333d0180605150a36070335b2050c101d030c110713100b02020e0202040c0202080802025b2d33e0450183030507022d35aa0302033006012f33ff018a7503010d2b080135d80677200402021e0202041c020208180202101020030134b2101769040201b630a102db180f3039070201b630a102db275005032d33c901ff090305301f08191f0b0101fc03030618050201fc0309081005020389030b0602040a070201ff040d0709050201ff030613040333a1306704051b060101ff0c0c0a040201ff110704061a06012e33fb08100659110610090234d00f020707190601019c2ee90386202048060234cc0c0c0c040235af7d0c1208180601318a01800806320502318a6f20022f05023384500828122e060234a70c70030431cd01fc0f0c04441d0721090234a7040182030301fb04031e040233ab01f807080217060201b533a97c018304045c32fc0185730705042d33a901f9030533d801857406040435ab027e051105032d33a901f8070a071007020199070f02020e060234a77c07070e0c17070101ff05030911050201a00f02070a050234b3010601e332cf018602770f120116090103880c11030d050201a0070a07070613410800,527))) else (if page<49 then (if page<48 then (0x10100202100e0202180103080802022d328402a7080642570703180103080103020602470400018060100e010504460800018001012d31f102bc0324293b24080134b9063107440502100102080102042002010b040c0411050131a701cf0809110a46320802200102080102041002016020020270010310100202100802027c01031c01030c0408030133f006020d1011060210100202100c020218010308080202180103080103040404030101d127020301e010080403050120010310010308020245040007071a0f1907051d4309014401801c100f03061c100f090b01018060100c030306070132d36710402910010e05090101e01008070302440700038a0180020140027e03014004020202027c030140080202020678030140100202020e0202040c0202080870030140200202021e0202041c020208180202101060030131a937290707092749080101b534a504770402028f33c90e030301e333cf086f40410600,358) else (0x101002021001030808080301200103100206030120010310040202020204030132cd0180600d0a070601490900018934a8080801a1050132f4180701019105015b3587020233d2010233a701022f33a50180030133a106122a6f050101b530bd02c74061050134c601043395010401b53393020432f41f020409160140040233a1063c1e51050131a50401d10b10123e400801338701e20e22040231a701e00e0a37123f070132f91b2103031b10113f040235c14031030232f91b3203031b10222e0402338c080204339301402130050102db16014021062a070132fa3801f807050b28510802338440370303403106022805015c34af0a40390622070101f0080703040602060103021c0701368b072807091906013393014039090f060101e0180703040612060103020c070131fe01e0030d50012610090901338620403906050132b601e0031c03063c070232b801af31100f0506018a308d02d0072a10050a0306013b0c0201e0100f030204480700018001011001020801020220020104a0180201200102080102021002016020020210100202100808030101800103200103100404470400,425)) else (if page<50 then (0xc0202030101f00e020201fc02014b04000180010103d931e101870302019d31d9503f04025b01b333c6221d050235d301032d35a8020331e17710030235db01032d35b0020334dd0182020334bd02730303368237020308010301e33398360108050201e333d70186030333f60f020333cf06027e040435aa010533d50277030532fd284f0708050333fe010433cf010532f50187020435b101050393010534a906018001070120070110010308021e030110010308041c030134a220018018040130fc02d813483f050234f901032f33d47a030302eb25422004021010020231d101fb0735095706031808020233d1010401e333cf019e030333d413018603035b34ce1f030335bf010434e801045b34e60204348e010433cf019707030333e76719060110060101f801061111050201f80712060a050220010308020e03013680361c0d040120010308040c03011b02cc02018c04031b02d1018903031b03cc020c200502081802021b02d1019903031b03cc021c1008490700,379) else (0x700103100c040301018060031c03060907022001031002024d0400181b02cc0201b10501181b02d101ae040133fa010233d101022d33cf018003012d31cf01db0c090c06070301db0c090c0303017d080102bd010802b510020a02010907022d31cf01e0100c06060301e0100c03030678070101e00b060b0309294f080101e7090c0309171c070231fa0201de100216270c4509012d31cf4001a01c0606181c090202b510020d0918100c44090101e0100c03033e060231d101cf110b17013d070202850808080403053c080231fa0201de10021606030201de10020d050401e0100c0309050301e0100f030501e01c020601f00c03030638060201f1030c15080403050c300a022d34a30f05100f03011909035b33c7030c090c0606030c1124400d0101db0c04050f42060231a75501f003090806035501f00309040502c5080403053d060201e0100f0939050233cb110b44123f060102c4040c020a030405330903090c0309020a0304051407180a0d023201ae0b070d031009160a02083b0d0101ad100f04433a060132ad181b03cd02300601181b03d1030218038666030230b71b02ea10572e060132c51b02ce018c02081b070101f00c03091805011802ec019a03022d30b51b02cb1f09170a18180d1a140d0101e01c0303060806012d33ba100183040233fa010433cd027e030231fa01e70642143d024c080001800101181b02d1018d22050120010204010202100201602004030101f00c0303017010024b0400,551))))))) else (if page<76 then (if page<63 then (if page<57 then (if page<54 then (if page<52 then (0x33f8010233cf01022d33cd0180030101e0100e0105047807016301e007090e0141070201e0100e01053c060231a902af100414050331f801072d31cd01e0100e0a060301e0100e0109050301ed060c0207050301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22090202ab0e0a080f050418200902010e091801051a1111090202a6100e060407050428100a0202af10040b09350340080101cf0e10110144060202bf080601073d3d070131cf01e01e060138060333bf140119100f0a070201f00e01054102060233bc06110416100f0901390a01020c090a0f024738080101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e0301200103100103040878030120010310010304400202083840030101e0100b04033e3b070101ad4f032e04010c04200301100103040818030135af7c0609101406016001031010020234e8010333af01fc0f0c295b06031c041003015b34a70c76011d0f070120010304020e030101895b33c640600202030d09015b34e60407090501200103040808030131d501e0100f410116200802600103041c02021010044d0400,443) else (if page<53 then (0x397010403930104180402621805030804020a040333e701800604025406000180010130b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a30467030233f83e2f0302602002021b02d10189030333cd025b03030204570303100103038666091010050104a001020180010320020e0301181b03d11d0402018001032004020202020c0301018001032008020202060202040408030101d7181003020351070001f00f0302041806010180601f0302040850080003af0102101002020e020180030120010310047c030120010310010302087803012001030240020201bd23100e0140060101c801f90e01090601090807380b0101d7190f413705010e022003011001030208180301101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f040004b14e0200,335) else (0x1801021e020803010401011e0102180802020602020101f80106030401f9020411040333c906087010081001570900349c01022d33f302022d33f1018003010235ce1a1852050135cd69020235c838020335e818361c040101e333cf01800303028f33d279040e14060101f806011110050134cc1c040756050001800101080102042002011e01011010020118010233cb0c573804031c04080301060101018219d60209018219d52002085806021e09021c0102180802020404020102550200349e01022d33f502022d33f3020233f30201800301038d04030c15050104030b0103120601039801050394010503910105038d0105038804031110050134ef01022e2d30fc03a3103e060701359c01022d34f102022f33d4019d0302349901850202349e010433f301042f33f1027e04022f319702b10d0102070702070f43300d0201e134e40f0302329401e01f0908032d013f0a0a0235c601035b34ed020303a6010403a30104039e0104039b180402540500,372))) else (if page<55 then (0x1e020403011e01021c04020202025b0300349d01022d349b02022d34990180030101d001fc020401807c020121050101b432932807040301b432932b0418070601349501042f3493067a065a060001800101028f2eef02d33d233f060108021e03010804020202021c030108100202020e0202040c10030101b52eef03833037050260200202348101042f33d47a030302d83842030308180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f040234d001045b34ce020433f6010433d47a1807015906002d2ec50180030132e102c910782105012d5b34a22068040b12080101f807030e10050101ff03050907090601442eab01eb01804808100f1003060b012f2ec1047c040232f3710b071d0458070034f2010101800101039a5a020101892e3483100641060230fc02db1006063b42070102ea0c3d03025b30fc02f10110310602180731030302f62d10410401411f02022eef02b33d43081722070106022003011c0101411f0f130401080103021010030118074137040201fe0105010b0d0a570800,404) else (if page<56 then (0x1f050c010e0a170111070a0201020b1111071217080531d01f0504082709070f030a025b319702c80e11380604011e05020b150a10050a0901270d0134c20103135a26030118039a4d021d050135ab0d12090803111c241c0a0130fc02d31868040233950161030201885b33ed01035e060235c109373118050134c2010333e76d020234f0066703025a1313030101e50a090730390602319902be1811380a17070232eb0e3249040301ff0302040810060135a90f314908050333de09680602060a070135ca67070108090601045a1c030435ca6e080402046007000180010104041803010210020208081003016020025f040001fe0105040810060101fe010504050a095e08000180010104021e0301040802020206180301181b02d1018d040204100202020e100301602002022d01f931e1280305090b0803041c0403011c03eb0202018001032001032eea1b03cc051902025d080035af7c06030301fc03030e105c06002d34ee02012f850102432eac03f003010180010130a302da40084e05012eef02ea20204605012eef01042eac03ad024104012eef02ea40083e05012eef02ea40103605017c040202020220030118010135af7c0f0c0a05011c045b0300,452) else (0x338f010234af010333d41302025b34dd120180040101e01f030204087007011802e702316c050133ef01045b33ed0110040202e7021c1008690601039159020101e01f03020438060201e01f03020c0503019901020b1109060401e01f0306040401e01f05030501ff030204040401e01f06030805031801e0071107090107080331e901e0011e090404300802018601ff06030f29060203110b0903050c24080201e31c0903050f06031404060b0708210702030319090305141c080206070a070504081818090202cb030c100903050807070a10400d0131e901e01f09040430013f09010201fd050705020529023e0a0102ad0c130903080c24080231e901e01f0908012f070301e01f090b042903070231e901e01f09083001023d090101e01f060338050301ff0603083005030196019a0e1104050b07050196019a0e1107020803080546019a1f07020902131a050a0201e01f0306083306030603040a0707020404181b023b0d0133ef01045b33ed020433ce1f0140040234c8011030390501338c0818062238060102a80e1109040430093709011503020401070a260a360a0101e007180c040501e01f0903082d0f070208090706033d02083109011f03020c121e0109082e0a0101a91f060b33112c07011f090b042c12060231e920281001971009201803040e0c020e11090f1118070806090202b150070a030c052b08011f0302043807030e080234b21927030510081017180e03280801071107090305071118190a021f0908010e0a181808021a02b10612070302040f20100b035b33ca2304120c180712090201a001901f090f19100f0803011e0901073007080a27600b00,615)))) else (if page<60 then (if page<58 then (0x8080202040402010265020034e801022d34bf02022d34bd018003012d34b640310a0e0601339e427d06040135e601022d35bd02022d35bb020234dd018d020234bd01042f34bb027e04022f34b0082063050231d9018012030234df01033485010333d4018902035b34bf7a030333ce1f01402f050334ba40310e040335b1010403a6010403a20104039f0104039b010403970104039301040c02720804035d34b10c740604026408000386010202ea0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c02020808700301023e0202043c02020838020210304003012201bd2302040811142a09012d018834a5047720060102021c030135ab027b080402020602020404180301280102020e0202040c0202080810030108650a17096106001c03ea020134c00102349701022d3495020233e901025b33e70180600400,338) else (if page<59 then (0x18833d502018004023591010435b110400303359301055d34b8202039050234a9087803035d31f102be0940050434b720203108050234b1092057040334b109710602066a070033d108018703010180010101e32b33a408285f0601019d31d93003032e01e033ac28203f060132fa2b4f0302019e32a91d1210050108020e03010804020202020c030133cf050182030232fa2b57030201e32b33a4304f0503080802020394070108040110040202020204030133d70277030333a74f0f030201e333cf0187030334ab0186020435aa070107016906006f2ee50202592ee3018068040001b733d4018c03010180010106021003010c010133d90180020234a90878080905010801020e020803010e0102080802020602020131a101fc01021804021e410f0901670d0001e333d4018d030134e601022d34bd02022d34bb018003015b34b2082063050134ab7d060f04012d32ab01ff101117500407660a000180010101e333de4031130501080102041002010e01012d31ab01f00f0a0631331009020801020c040803016f19e802077119e7086806020e07020c04650300,415) else (0x3585067a030232cd02b00e0a0707041e400902338101fc0608064f210406720a000180010132f620402804012e01b401f931de110927180e03170b0135ad01042d35ab027b10050102020c030135ab027b030332ad18039a4b080502020602020404087104005b34df020234b301025b34b1020201e333d7018003015b34aa020301e333ce1079040134b1094039040135ba60020201e333de40192005013197402a1e021601a8180702021507090f0b1611015b34ba71030235a920020432eb0e122049050235c14031080401018934b17e030233d70a0272040233ce090740040333de202037040231ff01d808100305074101150a0233cf0878030301b732eb40030434ce0f314906027007000180010102040c0301040408030101b333d40240160502020e026f04000180010104020e0301040802020206080301040c0403012d32ab01ff100809170a4609031002026d04006b01002d35e702012d35e502012d35e302015935b7020133d917400e21050103ac31d90180030231e82020030331d101f80e1802200f310e090134b109403106080601358a010334e101032f34df02032f34dd0203018934b102032d358b0204018934af020180066a0600,448))) else (if page<61 then (0x1b02da20401705011b01b201bf110f0a100f0a0d7a0b00018001011c03c908030102020479040035b00102358701022d358502022f3583020234ab0102018934a90180030101b633cf067a040101e333e60701035e060130fc02ea07011051060101e3319702b00a020339070233b2010632ab010631cf01f80d1b040332a601fd0c0319200602319702b0260202021c070234a3030309190b110440090134a60a031817090c34080135bf01032d34ba0203018934af0940040235c12020310401018931ba37383801c00f1917090810280d0133c901020c090d03201d230a0130f701f80f0b0c41060233e607014021050134a30e1a0f12070721080234ff0d124107030e10080134ff0d12291807050d0f780a00018001010206027704000180010134fe10304c04012f358306750805010402060301040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135ad010134ff010134d6010101e301025b01022d34d4020133fc0101018001012e35a2670301349e01032f33f1026104010801010401010273020001e134d50201358d01022d358b01800301018934a10303080109022a04080703340e0101b633cf018006720500,453) else (if page<62 then (0x2df100e0109060a070101c020100f040201c0201e0109050131be010203a7010203a30102039f0102039b010203970102039304020101c020100f040201c02018030301c030020401e0100803031a04077501b0010407080b0403060806150d0b12051a04077501b0010407080b040306080e0607110703060703170102d81a0f110807090f090201860b00018001012d35ab066d0a0181060030810180020131d302040539040e280180090001807f020035ad01022d35ab01807e040001800101181b02ff4d040201ff413b03021b02ea10401205021b01bb01b6110f0a100f0a08027d0c0035af01022d35ad0180030133af01fc0d2611050233af028306260c0540070133af01fc0d1244210601338f029c0d262d07030e0c090135d8010435ab027e030235a820204304025b31cf01f807110e02203a09022d32f902b707310a0e2b027c0a000384010202ec010202cf0102020202022d35ab02010180050135aa06020876050135aa060218040235aa060a1066050135aa060238040235aa061a20460501024040030101cb04021f0c03033e110901018119d60205018319d504027c0406017c01030202027b040001fc0201216005011b02da1010570501181b02ff52040101fc020141040201fc03020401fe01212040050103852d133f040102ff330d10357a0600,493) else (0x33ca0418070202021a1a090502d7021e0218050211080220010707050b050c08022d2f2d31ff01d709100f080430891b1b02b6120709040b090401e01009063805032eea1b516a018f1030111f09035102bc1d03042f851a02e120040501af121f03052f8501bb01c0031d0505018d0401cb040d05055a01f13f090810060401c00f120f0f050301b101e2020802ca4603071001030b0803308d02d70a20040602ca01090287010901ff010901e70109018d01b60a160a1006050a01b60a20030d060502ca0a160a0709050a080302d1121e3004042817030707100708080301a71a0906330504029f38070504180805090902580801d8080305080304082c0d0c030a080602080709081a0203090c030f05050f08071b08080806080c0212200601060b060302b61e1221080606020b0c2a050703041d040902028901087901c02e030707050c0e021e0208071f0a0302c9102f09070f0603018d0401bc04120a04100b07020101870d0033e6010133b801012eef02f055030101d719020401e0100807040201e0100e030301f00806014105012eef039d0226040101c0300807040201c038060121050102cb26190908101a070102b41c251f170501038215020101c1071110380706023f05050710010613080101c0201807040201c0201e030301c038020401e018060111050102d811090f2018060202e8191003031c110803052d34da120707090f070201e9070907080b060102f9080703020c080a01860900,547))))) else (if page<69 then (if page<66 then (if page<64 then (0x2be0505040c040b07030401dc040c010608070331de0198110e0a05042d2f2d31ff01e010060502b70718030631a701e0020702be0a0e030601c1030b020807060331a701e007090b050431a701e0100803050401e0100206328101e70205020902040803550401d20a0410040403410a0231a701e010030602be0a0e020b04033e08025f010a019907070a100f11300802010e09010f08071908035b34a1030903090c0c07050a0a280d02319902be1802080720070331f3018801b61a0807110704018801b60a1f020f0f07037501af020f31050401c0032e03045001a807210f1206045001af110709170a0e08030106120f280504319601e7040d040401910e0121160a06040f01a0073a04052d32fb020732a101c00206019107110306018801b60207019f0a3003050199072120040531c40108019d30a901c02e020807070301f10703042105020804030d090204251c09020a350505070709011709020f0402b70a02020305072c150b0202c910111e040402c9010702bd01071001b010210e050402d92107071005035b32af019f1f3a050402ac07180238050401c0013703042f8501b301c01721050401cf0108019f1802201805045b32af01b707231706041001c0020701a618022804063e010701d80a02070607070907050301c0380205121709060106060301d70a1a0404030703021a040803020c0e021e1a0502110101870c00,521) else (if page<65 then (0x2ca3f0a170304060302d90804200c040604019401c0042c010303070302b423020b131a060532fa1206020f0f110905020a031a1f05010805021001d010080a0706032e070a0230cf02c60e0f0e0313070303890203051703040305090201ac102908100705030a090138010201c03806010523060220200202180102300103101002020801023e010301c03f05042505031e0103319601f008071805030e0208030101bd031d0a18050301c0200717011106020b029d07050c140e0a04060c02080e0e0201af1819100f050332fa29080a07070907080903200b0507030503070801019f1031030501c020020501af18191004041c140c0309040f070302d90830070805030c140c100309030505090104010131e801e10f2116020f0703019f29110804042d31f202b8030e2a060107071f0b0232f002070509110703130a13130c0202c9100f11080710070333c907210f110117070f09027901e702080e050401b60a2e02080718070307090f1907090f07080222070818090f030403090102b30806015e05023e0102202002021e010201c0201e01160502300103101002020e01022d1ac602042f1ac5040c0402380103180103080802020602020101a004030a100f060301b4030a1004052f01b1040c010e060301b7010801a70a040c040b410101870900,489) else (0x29e18290e011e060232c503020c102f060330bf02b1090e19020420080332a101c0271804032fd81b4f01fd020903090c20130b0301b709310e040301c0013703042f8502d911180405081c0c1904045b32f901c0300807060301f10a0418040202ac03300f09050301b7093f0315050201f0080703021306025538019e0119050602bc010838019f09100f050501c1010610090603052f8501bb01c303063801a81003073801ab0d0b04190604018d0401c308040d1007030f05230305190f20030407073103070e060401913f0a030604060707090f060201c31a020501bd0a160a180503019f1031030501af1120070a050301c0200717010e0602028809100f19130603019f1034100403141104080703090703019f241d0305043401ac0c0404071908051507080c11100604018d01d6030709070307031902b1201f2101020c08022d02e303180404038907030e0a030b070201b60d040f0a1006040e0a07050a0a0709050a0a0201b709013e0403510291100f30050301af121f030431d0281703070717070330bc02be12030832fa0a0806020f2010080302ac210137040402b7071107020f29070402d9082003051802170305018d0401cb040d10060402e120070305308a01c0200804030907080302ca201f22040402ca3f070307110604100f3803051220060106050301d70a1a030408019f1020210304080a01870a00,516))) else (if page<67 then (0x2c9010602bd3102050f3003070e050402c938020502b3013903061001b030030601e92002061001db0508040502fa010602ee010602e5010601ff030e0b2a0506300107100f1203063801073f0307070709060301b718240507050212061a10040302ca0f111f180a060301b7182903040609060b1e05042101fd02090313021e02050a0501c2272001170106070201cf080a1a04030a0707050704060202b81f020f08071f070307180208070f1a0502120a0130010220200202100102380103180802023e01031e01030602100301029e091e01083906024201b607120f1a0721080201b718260a04040711010f1a07060401b718290601051c0702029d08080a0b1202090201030109180e0201b001c33c03044902b7022d0e050301c03806010509130702029e41070e040f060201c0200f0f01090602060204110404050304030e1f030f080107070a1f121e06030185019f07183a0504019f2237030407111335040401b201bf1029040401c02018030401e10e0907040301d007021e021d0205080202a937040c0c0703020d090101e0100707010539070202be0117020f050302be010a03031506040401ec0405030338070201e019060533050207050309010f020d191f0a0202aa0e3a081e0a01870700,470) else (if page<68 then (0x2ba0503071e23060201090e0208070818080308030a100f110f07032d32f901df030501af300205061b0f030502ab1802080a0e020807190707035b31f8087901b7092a0402080106031f0e0101c0300807051d0601070731030205070709190a0102ba1509011127060202a022201c04020c12200a18050201c0350a050c050302af2d11010907060201ac019f1f11040401ac01be020f2f050301c0031d031b050301c00f11070404241d02010417011808010c10030503042c16080101c020020501d7091e010513060101a31d020504030a10040502a71806010e050331a701e00e020807060301e0070909040402a7150a08060503110c070804300602019f180c142805022d32fb01c038040402c9070829040432a101df19030432a101c03008040401c031020501cd01db02060e10019f3b070505073011010707060301f107030410050201c0380601050c0d070201c807180139050301c901076001980711103806030185019f071804360603019f2435030330b8019f1917040401c0010e29040302b4190f052405032c5b33c7071f020f07050a0e0208071106041c0c110c180503019f30020501b718020501cf1811030501c00f0205100801061205041e01a2013707050402b00106071a1a060117090301b0071831040401cf010701b70107019801a618022f09071201870900,501) else (0x210612030449071001060e060201c0300f03035b59338d071129070806030a0101a7013711031c0602318e0d1a0a0e0a0e07080201980401980c03101904060207090f03040201881100018419d40201018419d3020101e0070903080442070110100202180103080802021e01030e010306024003015a33951102023e060101e0100807053d06012d34a1071404090b0411310a0107110709010818070202a40b071e12050202aa110601210f30070101cf10190601052b070102b6010702af050901211728070101b70a040c040b0603319902d60208040402c81003050720060201b531d101ff110718060401f709190f0818060232ae01c3080704040804030d0b04110f08024f01b0220e12050301b728080a040302b1070831040402b8081021090e060202bd100206110e0208071906032001c018070514060301c02b0d030331a402a50106050c30070401c0032d030401a80705020a020e2008042d32fb01df0305338701d002052e2d32f901c01f050501c31c110304030c09030920040808032d32f901df030531c401b60a1f04050a0e020807120604070402a5030801c107073a040501c201087501a9172a0601070708022601ca0f071008071b0509022d32f901b7390b0422070120010230100202380103080802023e01030e010306022001870400,490)))) else (if page<72 then (if page<70 then (0x28f432eac01b301c00505432eac23019001a61a200704432eac1b08019001a6290705019801a60a0e0208071118090301bf1001b010040601cf01a60a0e0220060531bc02e70707110917090f090402b401071001b01028070907110801321404030a041007011801a83f050507070504090f0b0102c910200f040501a201b20e310e030d070301c03802041807080429050434a307070a1021170704029c3f030e100706031f1a0303091504070302e9600301030e0601380707070310010d08012e309902b133070a070510090201c020180705050201c0201f030401e018020537040c04080703020c090101d70910030501e007090f040401b1040c040b0335070233c90718181907180702019d2eeb1b02cb0f090d1a09180a03019101ac142803050f070232fb1106110f0a0709050a0a0231d527074d40018f21090f0702130c0a0e030283111e0f0109050908010801d80808080a050336080a01019f28082104040f2808030204180704019f1031030501c00106020b01091820060501c31d10030401e308050f040301c1021d13040401c1022d030501c30429030530f9210c03110c030d030c0a0304019b04081c191407040401ab0202082910070404019f3d10040502d40420030602ec0107029101070401dc040c040b060301d6070d130a150a070302f40403090403080306090101c020100f04031907100502050305080201c001060f050418201f060401c030020501e0100f03042c0b05030c05040c141c030903030204090131bc02e70707291910070e0301880b00,576) else (if page<71 then (0x380810030140020e03014004020202020c0301083802022001030818020230010310100202300103100808030102b30806011f2018070201c02010080705014001032004020202020403010197101020260201890700328101d10f10040508040309040305070802328101e0100801020441080102b201060401d10b100f050301cf14100c04030198071a030501e0100807040301e010090204050301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c06012d34a818070208070305390a01060b100f030e30070130a101a301b7093f0502061b0f030401b71a0807031d060202a50711102805033a4e01aa07050a122608030291010f0807190603019d30a901c02905020807032d32f901c00305018801b60a31040401c50106019f2912070721060101a71a0807031f1f070101b7280818040301c0010507060b380404060b10030503110d2807031e070101c030080705050201c0300f030401f0080703021c060102ac3f0a07010609070202b13f030e04050830030204080703060902182703020c07050418090101d9080106050913070101ff0a0e0a07032d070201e3028d432ec70830025e019f300a041b02d1120703021329080331d501b3019f4104042f8501a201b007182206042f8501b301c02018071101880800,493) else (0x2e30c0222040103090318090309070301e130f602b00807020f070202b1070831090e060202bb37020402e3070908040202be1e020407240c030402bd01070289100807040401fc031503090f041908030289180705140503328801cb0806012f060401e130be02e8030501cf29110304080403210405150318090c08071f080102e30e03021d050107062a030502c91f1907040301cf2e02080205031c080102b82b0c091b050102b8113807051a06011a02b1182711070916080102cf031d031b011507010711200a0e10060202bc1d020401e107111038050301e1030c1504030d28080302d90f1217040302d9210e030430d60a0e021e0a070907090202d9010601e9201803040f060102d90f121e040301ab110722040502d9010601e9010601c52018030402fa0e0907050a060102c0010502b33709200402319802c927180403080403210309060401e130be02e80f020f180702029107090f191006030e29080302040f090f090202d908180810070807080102ca0711101a011d010909032d02df041a01030608040901030c0c0920020a022202018a0b000201f72f8502d32f0502080840030108023e03011001030804020202023c030120200202380820030108021e03010804020202021c03011030020220101001890400,479))) else (if page<74 then (if page<73 then (0x32ad01bb0b1a011b03070201ae0201e01505020111080101c0201c03030e060101bb0c1424040301c01b2103040d0601019f1c41030401c020020501c11f1c0309050201c0201f030401db21020501e01c03030608060101c020010f010e05070101c020100f040301cf18020601e0070907080302018c0800019d32c6020132b0010101fc0201700401400101010207150605030105041802011d33080130010124010122010102021b030201030830150a01019f1e2a030301bd0327180402019f1e301204020214020132ad01bb0b15240502019f1c25030301bb0520030332ad01bb0b1a1f0502019f340205061d1e01021206011001010105041b24050401dd0a18030301be40020401e0071701060e060102bc23081601070d070101e01e01090b0501019f1041030301c719100f040234c12a0711020c060218010307071a210e090708080201cf0828080706060104010102018b020031a502a50e0202333007012701ff07031502190205032d0b0102bb30070927050101a90e01090714060413029d0e01091806052d01f00f0901170313080313029d0e0124040f0a2609012101fd02090315200e24090102e002080b040202f7010402f2010402ef010402ea010402e70c0222018a0500,464) else (0x19f1e2a17010906022d02bf043a04051902f3041a010306070201c0201f030401c03e020501e01e01050408060101920401a811071c041a05020301070d0101c0031d030d0f0602141d0b05030c0602019d30b30201be021b210102030903018e0d00101002021b02d1092004031c01030c0440030120023e03012001031001030408020202063803014001021001020420020101c00b10081c050108180201201002023c0410030101c020100f040101bb0c2406040240010320010302b13c060510050304020e0301400802020206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101c01b21030201c0201c030201c030020301e0100c030401400103200103100202018d04007e01e704060e03013d08017e01e0110b0309060201e0100c030306380701030c090c0c200321080102b00c24050f050302c5010602c0010602bd010602b8010602b5010602b0300c030905020402a7040109170b05050c030702180e0101e103111020050401bb0c020501c007191c0311018c0700,403)) else (if page<75 then (0x1e0100f03023c060101e0100f05040301e01f020501f00f03020438060101c030050a21050101c0300f03021c060101c0300f09040201c03f020501f00f03020418060102ea32f91b3711050102a4030c10250b03020c030d0b0101c0201f03020c060130873602c910100b05081007090b0101c0201f09040201c03f020501e01f0302040806011c0407110303010306090102e80b11030502e0100c03030604019008001e0240030120010310010302043c030120083803014001021001020220020101c01f110f051d060108180201212010030101fe0105041b050240010320010302040c030120080202040408030102e23e020220200202201e020230010310100202300103100e020202c30a030b1c0d050208020a0101c020100e01018f060001e015020701053c070101b001cf0e21040501b001e01e030501b001f0020601e0100e01050438070102c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060101c007370105010b070130cf02c60e2003100602019f1e2003050183019f0d1e1321060401c02002050183019f0d1e161e010908018e0a00,433) else (0x18731fa020301f72eac038a03032f851a02f0030330100202019d31e037030333ab0104019d3290020431fa070920040101f0030c091b050301f30c0907141d1f070140010310021e030101f00f03060734060240010310041c0301400103019d31f62a0303100103019d329709080402018901b532fa11090f19070331c401c02e02080706020206020204010302a4301d030418060131ef0103433196400302103002022f85038a0203202002022001031010020202a40f05042c0c030903100a012f8502e3100305071910080201c03f0505080f0f070140010320020e0301030c091b1d0310070202c0300c0309070602400103200402021c03080429050301c708111c030c0601030c090d121c12070201b90720030401c019071906050201e007110f0a10050a080101c00f300302041f0702101802022f8502f3270810050201fb04030d040240010320010301c0201908040202060202040103019f302d03040301ae0201db120f0104070202ed060a0303050202b81f021e1f0208070104872f8603a909070501328302ec12020705060101bb14111c0309060201b718111807050301910800369801900200,433)))))) else (if page<89 then (if page<82 then (if page<79 then (if page<77 then (0x3801023c0408030140010304020603013c0102380802020404020102c841020302dd010402d9010402d4010402d1010402cd010402c838040304014001030802020195040002a4090f0d040402ad0f0409030839070102b025020502ad130903080435070102bc010602b9010602b4010602b1010602ad18040311300601030903190308040d28090102a10303152905040402c70904031904061e090102b937040c0414060102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e1006012501fc030903190309042b0a0201bb14200d0309060101c020020501cf111c030306060102d70217071f050302d007021e021d0205080101c02018070302019407001b02cc020c04031b02d1092004021b02d119030310010301f00f03020310060202b8050a100840060120010310023e03012001031004020202023c030102ee050a1008053b07011b02cc022c04031b02d1290303200103100802020206020204043803010504072003020427080132cd40020220202001910400,390) else (if page<78 then (0x2bf020407030e060201e01f020501f80703020c30060101d71018110729060102ae37041404030402a4021e1d0401050e080a0201c0201f030204019807002001020801020240020110300201380820030140010308041c030103c0010240010308101003012020020233b501032018080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806040201c020150603010197070002ba010602b7010602b2010602af010602aa010602a71806011105020703040a0a0402040e300a0106110a060111052b0801010504180601110828090105090106090108092009024201b607031e1a07070302aa191c030502c3040216060111070201c0380601050c10070102ca0106051c01110a04060c060a0d01071101060a380602241d0201091201090801029f0816060201090828090202a7050901070801112008080b0101c0201e010504060102b70318071105030f02ab041404060b032d090207111335040301b70c1d1807050202cb2817032104030196080060010108010204400201103002012801012401011e01011001950200,420) else (0x5b33ce1f030302b70718030333ce0916030334bf010433e801045b33e6020402a616020402ab11070140050120010308023e030120010308043c030120010308010333ef010401b53393020402af180110040202b00304071a0f0602020e020204010302b00721030402bc0f0904030c060202af010602a81d07030402ab2503080430060101fb0403152005022f8502cb07111314060201ff0305280828060130fe02cb0304110c212208014001020820020101a907070a0e221f070102b007070a0e23060201f807051d200502021e020110010232812001c007110719070301a701c106110709171107100a0101c03f0302040f060101c01f1907030d060102af28020602c4081904060e0b070131ef400202083802022f85038a0203202002022018020202a8021e1d04060e03080901400103200206030131d902cd041844050201bb061f011e0502018b0201c03d0502040602110a02400103200404030131d708100702031b1f080201b90720030401c019071906050202d7021e11040430d60117021e0a070905020a0101bb061f1f03010199070001e0180703023c060101e01807030301e01d02113001980600,434))) else (if page<80 then (0x6d01fe0160040120010201fc031111040201fc030c0c0a05020401020240020131e801e103041e033d070133ec01045b33ea04033b050110010202af1c020930050101e01e01050417060201e01e01050c0f24070101fe01091b040301020f0211050301fe01180c1d23060101b001c0190422050101fc03041e1f21060140010201fc030918210502040102022002010818020102de0e0511040101b90719071906060120200202201c02023e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a52040301fc0309084b05033c01031c0402023c01031c0202030101b001c0201e040201b001e0020401c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c02011130060102b2023f0201041d070102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d020109180701221d030608110203019a090001f807030213050202b70304011048060131d101f807050c0e4107011808020233d01f014001990500,402) else (if page<81 then (0x2ea2102023e0220030102041c03014001030208180301018b01c03f050408110701400103021002020808100301019d329002130d050120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe01050408300601232001de01051a06040216200b0101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440030101fc030c0c093f060102f0010220010304023e030133e8040739040101fc0303250402200103040838030101fc030c0c18050220010304100202020e0202080830030102b11c0308042c060103031e040311060202b41c030809270601400102042002015b31cb01fc030c0c0f1a1f090101f90309020c0c04290802100102030c0918031d0310080102c3101904060e060202a4111f1d0309070701202004030101e01f030609022d070260019c03211d03011b080260019c03091f280d070201bb06200304018101c11d03160503070102b23c0201041806020202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a83c03030915060102a8010602a53c03030e100601432eac03ad02019c0500,450) else (0x2b00c0305070c10190c09013e01fa050307170a13030a0a0101a903090c03102809080101c0012f0107070602010e09181908060301c03107010605060101b7092718040301c0300807030201a4070035b75202011c02eb020220023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c020208083003012f850104432eac02ea0303202020030140021e03014004020202021c030140100202020e0202040c1001a1040001e01f030204083007010309080b03060b040d1c0a01018b01c31c2003060602018b01c03f06031806014f3c01c0030319051b11090204111017030e060201d6019107050c270507030703021c1703020c080202cb07070a07071905020a0a02018b01c1023c0404018b01c31c20090503018b01c33c030501020b0109180f03060903018b01c03f030501c0011f1f05050401c03f020603060718080302040803018b01ff060308050201c11e20050507100701018b01c31c201105030407092804052d34a6042117030e070901a00a001e0240030102f0010220010302043c0301200103020838030102a20d130b35050120010302100202040c0202080830030101e00502170128060101ff0504152022019f0700,458)))) else (if page<85 then (if page<83 then (0x2080201300e020238010308080202380103080602030101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a7040406041e06020a05050401180207200901070302020406041e0e120a0102b1170118090f11070102ba0e0118061a09070102a3030e102805030711101b0d050302b30a022e0807060201b70930030401b70a2f0b040301a6070034fb01015001010801020440020102ad0f09040330060120010201f00c020301f8040320040101ff110709171c060118010114010101f8010611311206010e010102b00d23100c0501400102380102040802013c0102380802020404020102b445020202bf41020302c03d020302cd010402c8010402c1010402bd010402b8380403040140010308020201a5040002ad0309030502ad080403180425070102bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c1808011302a4020308040e1112130a0102bc0c041904060e01a40800,377) else (if page<84 then (0x10010334b1010402be010402ba010402ab09020308200202021e0202041c020201ff03021318050231c401b7111704025a30a402cb070817020f20090102a8090309040402bc080403211b06012e30c1028a02280f11070133b30102400102081002010191071011040301fd07130e04030f04029d071f050431d101f807110e050402b007070a07070220080201ff060230090f060102b0010632ab01f807071a21060202b106050231050302b70819030402b7071109170a06020201020199072120010e0601291001ec030d170409100406090c0132cd01036f31e04003020838020230100202019d31e0020402ac370203019d329007090805015001a8070a07013707022e308d02c91f04032e32cc1804020b06030f0c180419050201f811010609171107080101f00f03020736060240010310020603014001031004020201c0013007030401a9070001f0080703023c060101f0080721040201f00f020501f80703021c200601019907091604020c1010090101c0300f03020401a807001001020801020240020120200201380810030140010308040c0301400102100801a70300,421) else (0x1f00f03061823060110010304200202081820030140010230010201ff030618230502041002010e01013c01023719920205391991020836050201ff0418052b0502301002020c04020132b301f0010d010918070401f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101f00c020401f9030321040201f00f020401fc03091820050102a40a030f2015060102a1030a033405021001ec03030109072d080202b30a171010100601339001026f32a302020187328d020201f72eac039d03022f851a0383030202d90c020e0226060233b20103019d32970c0201ac050002b0070302024906015b34aa10030234aa010402b7010402a4070903025b01042d34b0020308010334b10104018901b532fa030402be010840040110010308023e030110010308043c030101e5020809073006012d32ab01f8010605032d32ab01f8030421060201ff03020c040301ff060b10040201f807140d040231f302b007070a0e022f080131d101f80721012e060102b007071107042d070134e301032d34b8020333e0202001a90400,413))) else (if page<87 then (if page<86 then (0x201fc01020403053302010a0b01019d31e0020431ca300709040102060801b1040001f00f03020438060101f10608050537060101f00f03021c05025b32b301f1020c050402aa010732b301f1020b0109060301f00f0306040301f00f020501f10e05030401ff03020418050201f00f050517050201f00f0309150502010501030401031008030105040503060a0e0802060809010f0820070101f00f03061b0502030309090c0c03070232b301f00e010919060301ff05040118050301f00f090316021d07017601f0060903061f070201f00f0a1806050201f00f0c18041906010309030903090c0c1409010503050410080f07020c09070c080503030c091305030c110801030c0903090c140c08013702b0030606090329020a01b00b000e0240030110010302083803011001030220020208182003013001023e021003010c0101010501050c01092609090101ff050108040301fe010504053a060240010302080803013e0102301002020e0201af030001f00e010938050101f00e0121040201f00f020401fe01091820050133ab0103019d3290040f04016f32c30c030101c03e0105040801ae07006f32d202010c0440030101fc03031504024e0201fc010414060210010304083801ad0400,465) else (0x22002021010020201f80705130a050201ff050c100120060102130a061d050101fb04030e27050201ff05011b1d050202041805011a060232ab01ff070a07050401ff11010609050301e404180504050302b7070a070702170a0801083802023e0208030101fe0105011b20060201fe01061c021d060201fe01051c0719060201fe0105012a110602010204110d1a0307080101c1030408090c200508014001030204020232a701fc01020605013501040a014c0401fb030b0a2d030801400102080202012501f801060502013908020501050c070320060101b70a0003b1010101f503070e33050101f806011130050101ff081029040101f8060121040201f807020401fe0111102005010801f60105020a080d1b0801b60b004201014001012501f8070315072707010a010140080201380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002be041d02010901b2070002c950020110023e030102023c03011008020202060202040438030110200202021e0202041c02020818200301018731ca0203103010030140020e030102020c01b10400,421)) else (if page<88 then (0x1fc03040d111f060201fc01022107190101bb08004e0201fc01040d3207016d01fc03030301fc020121040201f903031e032006015101f9080216070306080f0a0101f9060a1719050201ce02110e02170707014f02b5070810021e0201ba09003c0101020e300301021e0202101020030103030903020418170801380802010401b902002501f8070302020139080101f80703020c050201f807060b30050101f107050c040401a907020601ac04070a070722070101f80703021c05022d2f2d31cf01f807060431d101072501f8010611050301f80705030401ff03020c040301e10106070a050331d101f8070a07100602042501f8030601e1010601c1010601a90702055b31cf01f80106110e0703019907070a07070220080101f807050c11050202b007070a10011f070102b007110707041e070101f807031e031d060102b0071f0202021c070101f80703022b050202b007030411050301f107070c05050301f80714041805020b02a507030418060302b70302020a0e11070202b00705021a0f060201e331cf01f807180a0e070202a5071f04020b11070101e331cf01ff081007020f08090a01328801c10106030513200601b80a000602400301080103021030030102a4021303022501f8030411042d070132ab01f80711040332ab01f807070a10060201f906051309050202b0010631d101f807110e0221070108202001b70400,520) else (0x1fb04111004025b31cf01f906110504042501ff08090e0217080131cd01ff040d0b0b15070101ff0301180c14060101ff04081014050201fc030c1c080c060101ff0819030c0801c10700038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c02021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a080102070505041107011101be0a0004023e0301380101020e300301021e2003013c010201ff09180b04050140020201bd040001fc0303060830060101fc0303090c050201fc03030e0729060101fc03030618050201fc0309030401ff03060810050201fc030c0c040301ff030e0709050201ff040d0b0520060101fc030c0c0a1f060101fc030319040301ff0301180c19060102a1030b010b050b0218090101fc0318090f1106011401eb0a0a0d03110c080130bf02b102031306071c0201bc0a00338301012f850390020102024003010401030220020201fc03110b0620060102f520080e04013c01023e02040301040201bb0300,461))))) else (if page<95 then (if page<92 then (if page<90 then (0x2001020801020210020110100202100802021e01030e02080301100404030110100202100e020218010308080202180103080602030101e01002043201c607210208060101c7090001b001e0100e01050401c608001001020801020420020120010208010204100201181b02d129040201d31008080c050110100202100802021c01030c0408030101e00711030201e01008070401200103100206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c504007e01e0100c030306070101e0010f01070705070101e0100807030201c4070002023c0301020602020404380301020e0202040c02020808300301021e0202041c020208180202101020030101ff03011d040201ff040d030301fc03090810050201fc030315091b060101fb04031e1701c10600,329) else (if page<91 then (0x100103040c04030101f00f05040118060220010310020201cd0400181b02cc02310501181b02d12e040101f00c03041d050101f00c030918050101e01c0303060801cc070020010204010202100201101004030101f00c030301101002020c0103020202030101f00e020201fc020101cb04002d34a8020301e333ce10030234aa010402b7070903025b01042d34b0020332fe010308010302be010820040110010308021e030110010308041c030101ff030510180501101002021808020233d001045b33ce1f030302b70718030333e8070110040120010308020e030120010308040c03011b02cc020c200502081802021b02d119030310100202100103080808030120010310020603012001031004020202020401c9040001f008020506020703021c060101e018050211050101e0180703020c060101e0100f03020401c8070001f80601300401100102080102022001c70300,342) else (0x40402010201d5020002b0010502a504031110050133ca1e020302a20d11020b050102b11805060401349c01022d33f1020234c6010333ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c0301100802020206020204041803011b02d1091010050103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f0302041801d007000e0220030110010302081803011e0210030120010302040c03012001030208080301021e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c04200301100103040818030101fc03030910140601101002021c0410030101fc030309150f060120010304020e030133e804070904012001030408020202a10318090403080701041c020210100401cd0400,333))) else (if page<93 then (0x1f8060111070501021e0201df040001fe0105040810060131cb01fe010501080d0601de090004021e030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090001e133ec020131a901022f85010201892eef0202432eac02f0030102022003011801011c01021e020403011e01021c040202020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c1003010818080301200206030120040202020204030133d018020302a40711070101d9060001f807030e1005015201ff050c010f060101e1030301110c0401d8080006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d7030001f806010e13050101f806011110050133cc1c04070401040f0c0404015b33ca1c04040301d60700080102042002011e0101101002011c040803010601011c010218080401d50400,372) else (if page<94 then (0x121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed040008020e03010804020202020c03015b34aa02032d34a8020301e333ce02030808020202b7070108040110020603011004020202020401e9040006021003010c01010801020e020803010e010208080202060201e70300080102041002010e01010801020c040803010c010208080202040402010201e5020034a40d01020b050134e601025b01032d34bd02025b01032d34bb020201e333e102023389010234b101032d029132fa030302be010302ba010302b7010302b3010302af010302ab0c0201e4040002021c0301020602020404180301020e0202040c020208081001e104001c02ea020101ff030204081001e0070002041c03010208020204041803010390010202100202040c020208081001df0400,310) else (0x1f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d0200029001010288010102840289020002020401f90400020404030102060201f7040004020603010404020108020201f5040035b501013589010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f3020002020c03010206020204040801f1040002040c0301020802020404080301121ac6100201ef0500,292)))) else (if page<98 then (if page<96 then (0x1c1010101be02c7020001d0010101cc010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001d5010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101f1010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa029b0200,280) else (if page<97 then (0x1af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c602c70200,278) else (0x1a00101019c01010197010101940101018f038d020001a8010101a4010101a00101019c01010197010101930389020001930101018f010101870381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed0200,278))) else (if page<100 then (if page<99 then (0x7801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a010101910101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4038d0200,266) else (0x4401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015303d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015901015601015203cb02006701016401016001015c01015701015303c902006901015e01015901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501015e03bf02007a01017501017101016e01016901016603b70200018001017b03b10200,219)) else (if page<101 then (0x2501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501012e03ef02004301013f01013c01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005101014901014501014101013e03df02005301014b01014703dd0200,216) else (0x2b37ab02002b36ff02002b36fd02002d36fb02002b36cf02005b36cd0200018701015901012b36a30200018701012b36a102002b35f702002b35f50200018d35f202005901012b35c902002d01b602015901012b35c702002b359d02002b359b0200029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f902002b32f702002d32c902002b2ff10200152df702001804e702003504ca02002f01012701012301011b048102003101012d01012903ff0200,235)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539).symm
def seedValue (i : Nat) : Nat := bankIn (if i<6516 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<6516, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨6516,0x6f5f3440e106c034019a0b1045818009802d00f8074022008,24,0x31d6642c6550e311dae03a404880000442093c1c88345241c48b43b4896d2b1a2f10b1b8b6827a84870bd717c8⟩,
⟨6517,0xdebeb201e00e106c02c412008b030012403e01d,56,0x31e2642c9478e32181a379410903b4047608c00000094049e0f443e9997419fa32d824b04951a740a5455c032106145f88be797ae2454483c9168769328e657ccad8f98203a25b4ac68bc42c6e1aa04ea8e4516d04f5090e02e208646530ca7123032ba65801a28ed0⟩,
⟨6518,0x1bd6d37099c2220f207803841b00b104c822c110049,49,0x117a29c43c9c91615ca1ec22f005d78bc1101e23c432e03212fee5f78bd617aa245248a8914034532d46588caf995b1f3040744b6958d17962778328194e17922f103540693246044fcad189d516d03baccb992d02c6e4f5090e0ed0⟩,
⟨2610,0x7803601900b104c822c110060,42,0x2210128097412c997609303baccb9997505c410c8328194c0d2665389180c3132ba6580bc59965146438181a2876932be656c7cc101d12da2f105e48b6825a058dc4ea913f2b4639149ea121c⟩,
⟨3590,0x32ec110048022c0a003000f8074022008,7,0x110809404ba096c1a28769⟩,
⟨3623,0x37ac14007803a01c20d8068033416208b038818003e01d,27,0x5b247138f6117802f04478865c32d465884b68bc4179258dc4ef06a813aa39145b413d424385e2ccb6997332be656c7cc101d⟩,
⟨6518,0x1bd6cbb04401e00e806c032416208b03881800a001f00e804401a009,55,0x33f467d98ee11b03b707471908321a0ef01e18e320026379430203b407605f24bf98e272d1408741d70cb600000b9c1c9009407220d14907996212da56345e216370d502754722994b1e1e1bf45b4076927a84870cb2996d1d9c658ccb9995f32b63e6080e8ed0⟩,
⟨6519,0x1ac8d3708241c20d806802c411607103000b803e01d0088030012005,28,0x195463a465b190911623b5c71880791bbc223005d035b2f864838916876932b63e6080e896d2b1a2f10b1b866d16d04f5090e00fd⟩,
⟨4474,0x6f5b4dc110078036016209904582200c0050,66,0x8bd0e33245857287b08bc0178223c432e17f432ee5a3067e83d107a600001a6822032ec540440782e11c0c48a49151228068a65a8cb1096d2b1a2f2c4ef041c32981940ca70bc917881aa03499230227e568c4ea8e450dfa2da03b48a321dd64b40b1b93d424386594bc5996d1d9c658ccb9995f32b63e6080e8ed0⟩,
⟨3623,0x1bd60a003c01b00d0066832416208b038818003e01d,18,0xb550bc01c4e1970caf995b1f3040744b689d51c8a1bf4cb6997316d01da49ea121c⟩,
⟨6518,0xda769b82500e9064822c0e2037,18,0x407830e2a023ad0914922a24500d14cb1195f32b63e6080e89de16d04f5090e041c⟩,
⟨6519,0xdbe04a01e008b03880dc052011,14,0x1870884068a6588caf995b1f3040744ef0b6827a848707670ed0⟩,
⟨6520,0x1baa0bc057023811007c022c0e206002c813006001f00e8044018008,27,0x323053c8d5e06ca0d8005d00fd0000088412783450ed227784ea8e450cda2da09ea121c32da3cd4cb1195f32b63e6080e8ed0⟩,
⟨6521,0x2f015e0ac047811608003c81a00c0059028813809001f00e806002200d,20,0x147c33905380d630768157411803b900000e3c04a03450ed2277835409d51c8a2da09ea121c⟩,
⟨6520,0x1baa0bc05782b815808f04702200f804582000e2068030014409003000f8074030011,27,0x13b02ae836507720baccbc1979140c3cd43b499620d5027547228b6827a84870cb68ece32c6657ccad8f98203a12782500ed0⟩,
⟨6521,0x26708003e41e40e807083601820b80548280132088,5,0x117b31765388a7215a3⟩,
⟨3623,0x37ada6e08803c01b00b104c822c110060,60,0x1d4465e05e01979101e65dccbb182530b25f78be1982a305e5f24bfa97f42fe6389c65b049e1a7445e8914922a245025b4ac685e418f810704ea8693227e568c7228650329c48c05e48bc40dfa2da03b48a321dd64b40b1b93d424386594bc5996d1d9c658ccb9995f32b63e6080e8ed0⟩,
⟨3623,0x1bd6d3703c01b00b104c822c110060,46,0xcbc8bc0101e1970cbb99762fee5f78bd617aa1c4e3b38bc58eeb0dfa658ccb69973245248a8914076932be656c7cc101d12da5634968041c14642754349913f2b463914328194e24602f245e2163716d04f5090e0ed0⟩,
⟨4474,0x26711883a01b00b80548280132088,3,0x45ecc5d9897⟩,
⟨6518,0x3590110070834419208b018007c03a011,12,0x69a0f4c1c90cfd196c5a30b450d3a0ed2656c7cc101d⟩,
⟨6520,0x1a6e0cc83c01b00b104c822c110060,52,0x2de659a8b3f11a4234e53f07178e321c624e64c8518e0317e625cc4a1896312a48a4914158d2f1665d8720195f32b63e6080e996514c21970bfc89de0d505eb87138650329c2f245e2163716d01a4c918113f2b4610704ea8e4527a84870519096d⟩,
⟨2657,0xd3703c01b00b104c822c110060,49,0x117a29f86430c8693991c5e62fcb7a0e1326ce4cec8b9116a32f065d8720178b32ca298432e17f92f5c389c35406500d26653820e1230245248a0caf995b1f3040744b6958d17882f24b1b89de13aa2da089f95a31c8a4f5090e0a32⟩,
⟨3623,0x19807803601a00b104c822c110060,30,0x8bd14fe27326434c5f8e2f1c2648a4914158d146438fccb2978d2dea4d9c8b915a31c8a6580cae8a61267645a85e48bc42c6e2da09ea121c⟩,
⟨6520,0x36460f8078022c0e4055028013406e030,16,0x121427705d78d601d423cd851489de16d04f5090e0ef130a065cccb68ed0⟩,
⟨3623,0xcc03c01b00b104c822c110060,36,0x31824e64ae7917932f032dcb450d3a1c4e35649b3933b268e45c88b51229245025b4ac68bc417922da0b1b89d52b4639149ea121c14643c3071f99652f1a6580cae8a61⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨4473,0x36fda9dd2167441c20d1064830416208003c81c40d0028,16,0xfa422c446c0cfe196e2464490168c2d1434e84b6985032e665b4cb29960⟩,
⟨2610,0x3c01b00b104c822c110060,58,0xb350e2d1c6246908bc8ab914cc1b105d78ea11e6c53f844314e727326428c9798e0317e6250c4b18951c4e5fe4cb98efa1de265b4cb6178d32ca658071f995e1e1865745308a32245248a8914076932be656c7cc101d12da56345e216372b4627784ea8e4516d04f5090e0ed0⟩,
⟨2657,0xa083e010c03801b80c0052008,6,0x16008812fbc65ccbfa97f9⟩,
⟨3623,0x1bd607c03601a00b104c822c110060,53,0x122c2de829389b3933b22e445a87198f6d178465a8cb1158d17965e2c720195f32b63e6032e0a6105c210c8ca612d0068a203c9151229245053744ef101d12da2754349913f2b463914328194e24606574cb019651c0e28c85e48bc42c6e2da09ea121c⟩,
⟨3623,0x7c03601a00b104c822c110060,49,0x858088e3bfccb182c01c0c1120bf117ae1c4e1970530896d13bc2754bc58f0e32be656c7cc101d0d2644fcad18e450ca02f245e20b6805c210c8ca6194e24604b40407995d32c06594703922a245248a0a6e8a322c6e4f5090e0345⟩,
⟨529,0x37afac807883841b00d00588240116081039018003e01d,50,0x1088230000005401e887ab054a2230cba0cb61cd012545fe8850109e111ccb182c01c0c0c2822417e22f5c1da4caf995b1f3040744b689de13aa39145b402e108646530ca71230101e6574cb0122a245248a0a6e963727a848701a28ed0⟩,
⟨3834,0x1b4e094022c06e03001780a403e011,25,0x3bd041e302874982301cea00003c7815007a21eac152996232be656c7cc101d0d500b00170834513bc2da09ea121c⟩,
⟨6516,0x4a022008b03c01c80e006902400e006002d014807c03a011,20,0x420dc807e8bf11cfc00003e30221061a093c3c683910ed219b45b413d424380b841a28ed0⟩,
⟨6520,0x25008b03280ec06e030014807c03a011,13,0x239061a00003c780380ed227785b413d424380b841a2897d⟩,
⟨4512,0x37540da06c03401920b104c822c110060,34,0xb7a133b2cfc38c88b511a014b4576ccb1158d17882f245e5963716d02754ad18e4527a84870bc58e401c0e3bb477e0a321c4e3b38cb1995f32b63e6080e8ed0⟩,
⟨3625,0x1baa06c03401920b104c822c110060,29,0x15b6325a5d64c850e291c5e4680cb1158d178858dc5b415a31c8a4f5090e0e401c0e3bb477e0a321c4e3b38cb1995f32b63e6080e8ed0⟩,
⟨4512,0x1c20db06c034019e0c8058822c0c004e,11,0x642067596d81c5e5c40ac68bc42c6e2da09ea121c⟩,
⟨3623,0xdd503601a00b104c822c110060,59,0x5bd09b3933b22e445a8aed91a019fa125870317ac2fc00c8c6188e291d9c3bb4cb1996212da56344ea8efc2f163900caf995b1f304074349913f2b4639143280bc917882da017084323298653891812d0101e6574cb019651c0e48a8914922829ba28c8b1b93d424380d147138ed0⟩,
⟨3623,0x3601a00b104c822c110060,32,0xcb80844bfc99731c4e25b496809d51e1c3900caf995b1f304074349913f2b463914328194e24606574cb019651c0e28c85e48bc42c6e2da09ea121c⟩,
⟨2610,0x1b00b104c822c110060,47,0xc78bef08512f545ea46188e062d2034e871382e108641940ca60693329c203c918195d32c0390078719651c0e5374519113f245248a8914034532be656c7cc101d12da2f105e48b6825a058dc4ea95a31c8a4f5090e0ed0⟩,
⟨3591,0x34dc0f8058824011605002480dc03e01d,34,0x40794dd06462f00767065c32c65fdcbef19732f585ea8bd70e06245248a89140b682c6e4f5090e196232be656c7cc101d12da0b88219194c329c48c01a28ed0⟩,
⟨3623,0x34dc0f1070834416209904582200c001c,53,0x122e282c4f38a5913ba1f2458909918a332da85610ac314dd245048b4caf995b1f304074ac68bcb27644ed8b7016df14646364c98993d313c64ecc511371149c45a0c4a18a00ca448385e513390cb065389180bc417922da0b1b95a313aa39149ea121c⟩,
⟨3625,0x19d007c03c011605001b80c003e01c00b004401c008,18,0x3620bc02fee0ec8cb997ac2f505eb812e876932be656c7cc101d0d502da09ea121c⟩,
⟨3623,0x1ac8070834416209904582200c001f,54,0xbd6980904a603b004b0c8b00000f4c1108e2918d83c38bc58a471c4e14fc8b418942672628032c06521c0e4838caf995b12da2f105e48bca16d027547228db21a744f04171043232986538918195d25a058dc9ea121c186265809d90a321f3040741a28ed0⟩,
⟨4512,0x8883e01e008b03401680b0037,13,0x9fc17806164cb997aa2f5c2da09ea121c32be656c7cc101d⟩,
⟨6522,0x1ac808803841a209004580c003a008,19,0x88c64580000724025012e825b068a1da4cad8f98203a34e8219194c329c48c0cae9960⟩,
⟨3623,0xd6403841a20b104c822c110060,53,0x14dd101e3b081918a0b1d9c3cd4cb198592fbc65ccbd517ae32f41524c4f98a524341a4c71382e208646530ca7123018626574cb01229245448a01a2996232be656c7cc101d12da2f105b405e425a058dc4ea95a31c8a4f5090e0db227644f045190ed0⟩,
⟨3623,0x3841a20b104c822c110060,37,0x2e205b0104c5ef0cb730140c90619195d1d4665cc51996c029ba3cd8cb68d591d96659471393b4276c4f049d9101d068a25b4968163713aa39149ea121c1b6428c869d0ed0⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨6523,0x3647a9cd37036416209904581c806e029,18,0x9d9826818620b8419103451f3040744b68db208646530ca7123025a058dc9ea121c⟩,
⟨3623,0x1a20b104c822c110060,49,0x450028012e82db06a831941710c3127663bc451494dd101e65ec219194c30145eb8ca7197324606580cb68df11c7e39047200e271a7448a49151228068a1da4caf995b1f3040744b692d02c6e275472293d4243836c85190ed0⟩,
⟨6523,0x1c00d90588264116060,47,0x11400a004ba0b6c24c035418ca0b8861893b31de228a421914dd3298203cc0517ae329c65eccb9923032c065b46f88e3f1c823900914922a24500d143b4995f32b63e6080e896d25a058dc4ea8e4527a848706d90ed0⟩,
⟨6524,0x65d8290110048022c0d00580280124060011,9,0x450028012e82db04b61da41710345⟩,
⟨6525,0xd6403841b60d4068032016208b0300144092011,18,0xc848e3419365b60b630cfd196c125824a995b1f304074ac68bc42c6e2da09ea121c⟩,
⟨2631,0x35900f006c83401620990458180092011,38,0x4fe0bc030b665ccc04180a32f865f48d00dcb18d84ee8787178b148e2da0caf995b1f3040744b692d02c6e275472293d4243836c89d913c1276865ecca6194e24606574cb00ed0⟩,
⟨798,0x65d812008b03401600a004901b80c0052011,9,0x197c2f586020bf0031e068a2da09ea121c⟩,
⟨3623,0xd6402c413208b0440180092011,39,0x3bfc42c0c79063c65f49dd0f0e2f16203c51994dd148e6530ca7123032ba6580914922a24506588caf995b1f3040744b692d02c6e275472293d4243836c871393b227824ed0cbd8a32⟩,
⟨3623,0x2c413208b0440180092011,37,0xf1e24582a287b4985d13ea2dc075199731ad209a079b196d1ab2386078819651c4e0b881a2958d179658dc4ef09d51c8a2da09ea121c1b644ec89e093b6276865ec5190ed0⟩,
⟨6526,0x67441b20c80588264116037,12,0x1d966580a6e995d066a48c01a2963727a848704b68ed0⟩,
⟨2610,0xb104c822c110060,23,0x65945199960142230c86188e2708646530ca7197e276465ec51909d51c8a3e6080e92d02c6e4f5090e0ed0⟩,
⟨2611,0x6b241c20d90588264116061,21,0x80f10de3a8c5cc8dcb29ba3cd89dd8ecb1e206594914922a24502da0b1b93d424384ec89e08ed0⟩,
⟨3623,0xd9183e019008b02800c0052011,13,0x30b32e621c879b196d068a1da47cc101d16d04f5090e0ed0⟩,
⟨6527,0x36440f804581a00c205a02480c0052011,22,0xbf0985c04882dcc7670f3532c665cc185876916d04f5090e196232be656c7cc101d092e0b881a28ed0⟩,
⟨6527,0x34dc0e106c82a013208b0308124060011,21,0xeff10b031e4cbf8dcb27743c38bc58e27101e48a4915122832c4657ccad8f98203a4ec89e08497⟩,
⟨2611,0x1c20d90588264116061,40,0x14fa61746e58ebf18d42a70cb993ba1e1c5e2c75d0ec21de23918a6e997f08646530ca7123018626574cb00a3327824ec85b4196232be656c7cc101d12da4b40b1b93d4243839286d90ed0⟩,
⟨6528,0x1babd3767401f20e807002c413208b0440200092028,44,0xd3c56e83498a4e243445a0c9698a426726280c4f06580ca40a5455c08e90d9e48a8907076912da2f105e48bca1796568c4ef09d52e902da024b8a3205c410c8ca6194e25a058dc9ea121c068a5eb8bfc9973⟩,
⟨6528,0x69bb3a00f206c82c415209904582200e4049,43,0x56b47b486d817542c2ccc013bd18d83ad0cbe180a2f5c65cc76114dd110c1da4cb1195f32b63e6080e896d2b1a2f2c7250db22b4627784ea974814662da024b8a3208646530ca712d02c6e4f5090e0ed0⟩,
⟨6529,0x1bab13383e41d00db058822c102061,16,0x2b5a3da436c0baa16161da44b6958d179658dcad189de13aa2da09ea121c⟩,
⟨6528,0xd9169b81b20c80588264116088,58,0x18682390f1a000019780ca08a61b3ccc097dd2fe839947358f0032e62144428084f10b031e442b0eb4063c203ccc0049718626580787178b32ca48a49151228068a1da4cb1195f32b63e6080e896d1b6427785b4043232986538cbf09d52e9028cc51912d02c6e4f5090e0ed0⟩,
⟨6530,0x6eaf4dd97607c83641620990458184092029,40,0x61a08e43c680001118032822986cf330239ac428084f092e48a491512280ed2657ccad8f98203a5fe475a02c005c210c89681637068a5f88cb989de13aa5d205198b6827a848704b68ed0⟩,
⟨6528,0x69b81b20c80588264116088,49,0x7c2061a1b443c688ab1118114c36799811856660879b08721d680b00170880f2ff25f88a6e99731de265b4cc01229245448a01a287691f3040744b68e4a2b4627785b4043232986538cbf09d52e9028cc51912d02c6e4f5090e0ed0⟩,
⟨6528,0x1b20c80588264116088,56,0x32765854c5116ce2f2a194865b8f620ce833346b60dde0e1866046ac93c0276a4edc79b0ea31d6865f0c1c980a2f5c65cccb68ecb1b22659424b996018646574cc0043232986538cbf120e0ed225b4ac68bc417942da096816371b642754ba40a3314644f5090e0ed0⟩,
⟨6531,0x6f5c1f00b7058822c1000780380120074037,37,0x7c2061a1b443c688ab1118114cca6194e101e48c020d995d32c05374cb28eba1e6c48a49151228068a1da4b1b996232be656c7cc101d12da27785b413d424385f88bfc8ed0⟩,
⟨6532,0x37afa6e045820007403701800a404c011,16,0x11181e3422982a105c20d143b489de16d04f5090e17e22ff26530ca71230⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨6533,0x6eaf4dc0e806d8364162099045822010003c,53,0xa552318486c9a018b82e5e45a0c530f6226c848685c7869316221aa07b486d111be56345e4985d11d248c05e20bcb2c6e203ccc2041c0d7a660c9d98c7c3300568c7250db20d9e27785b417f90ed265cc4ea9748146628c89ea121c12da48a89149228⟩,
⟨6533,0x3757a6e074036c1b20b104c822c110080,67,0x529cb0b118c327662e0a5f142631446280b978a401d1c19603290f62151e2a103368aed15e4661475f8ef029ba203ccc2194e083848c0914922a24504838cb1195f32b63e6080e958d17882f245e5163730ba1af4cc186cf13bc5fe49d98c7c3300568c4ea8e4a12da65ccba40a3314642da09ea121c0ed236c8b970ed0⟩,
⟨1618,0x1bab06d83641620990458220100069,65,0x18a332841948b1386742ed65cbc22f8f1e1d1e65387b48a8f1508104c75789fa1ad253744fe996c1ab23b2ccb28ecf32c021d8caf195d330a5cb880e920e2b1a2f105e50bcb25a058dc6d913ac275a3ad0c1c985d33061b3c4b689de16d05fe43b49973276631f0cc015a313aa5d2051993d4243839285190ed0⟩,
⟨1618,0xdd583641620990458220100069,35,0x203ccc214dd08383bc461693b00ca41af4cc186cf245248a891407691f304074b1b896d1c9436c8ad189de13aa5d205198a3216d04f5090e0c7c27666600bfc9973⟩,
⟨1725,0xdebed3b4dc08b03480f807403801800a404c011,18,0x1e08e930444223073a80000f1a1e3c0a802a132c4657ccad8f98203a5f881708345⟩,
⟨1725,0x6f5f69da6e04581e00e4070034812007c03a01b80c0052011,13,0xd0111800003e307ab04721af41a289de16d04f5090e0ed0⟩,
⟨6532,0xdebed3b3440ff07d03c416e0b1048022c0f007203801a409003c01b80c8052027,33,0x658255a64f407e84f72c4e132cbb595c91d003a3800007c60f181eb811c9228068a6588caf995b1f304074ac68bc417942f2cb1b89de16d04f5090e0ed0⟩,
⟨1618,0x6eac1b20b104c822c110069,75,0x1a4c7bf82300a7e64dc28296101d2a39e873a80000f1e0540150998412fa1af4170994e101e48c0767041b32ba3cd0cb00f0e2f166594b9794dd183e3cd87b486d81c8c2ea05d50aee16161948bf797e232e648a49151228068a1da4cb1195f32b63e6080e896d2b1a2f105e50bcb25a058dc72515a313bc2754ba40a3314642da09ea121c18f84ecccc00ed0⟩,
⟨1618,0x1b20b104c822c110069,21,0x195d32c0203ca6e996511023baccb68652203a48a4915122825a058dc9ea121c1c9428c89d99980⟩,
⟨6532,0x6ea81f00b1048022c0e00680308160090037,31,0x91417097df101e616820d995d140c6580a6e8ba81d9c65947758f3532c665b4914922a24500d145b4163727a84870cb1195f32b63e6080e8ed0⟩,
⟨6533,0x25008b03400dc052011,6,0x12282e1068a2da09ea121c⟩,
⟨6534,0x99c2f014007c03c011607003401840b0030,13,0x6e81d7439183b48b6827a84870cb1195f32b63e6080e8ed0⟩,
⟨6535,0x37ae0f807002c411608003801a00b0048,14,0xcc186cf0dd01da44b695a313bc2754ba40b6827a84870bfc985d⟩,
⟨1618,0xd90588264116088,37,0x1985101e106ccae996032ca3cd85d4198729ba6618c2e97f92fc465cccc20652276631f0cc009d52e9028cc6d91229245448a07cc101d16d025b4968163727a848707250a32⟩,
⟨6528,0x12807c02c41160810340184090037,20,0x330a203c20d995d32c06594a6e8f361c8c2ea0914922a24503e6080e8b682c6e4f5090e0ed0⟩,
⟨6534,0xce8099c2800b104c822c110080,15,0x19703280693329c25b45e20bc916d058dc9ea121c13aa44fcad18652⟩,
⟨6528,0x1bd713383e016209904582200d0048,30,0xa6e880e1de220a4cb2996032ba48c0cc319830d9e6600914922a24501da4b1b896d1c94568c7300a3213bc27545b413d424385f88bfc8ed0⟩,
⟨6531,0x4ce14009403e41620990458220100068,40,0x267223948b50432312e6614c98080e2b88537475b0ef12f1a6594cb00f0c32ba48c0cc31229245448a0917896d2b1a2f105e48b6825a058dc9ea121c1c9428c84ea913f2b46194879e8ed0⟩,
⟨6535,0x26707c83241620990458220102010,40,0x26765bb88b513673256625c8b819812c7e4eb875b196d0dce5e34cb299601e18106c20e07691f3040744b6958d17882f24725065218f82754ad18e6014643cf45858b682c6e4f5090e0ed0⟩,
⟨6536,0x1a6f13383e41920b104c822c110081,35,0x4cecb77116a26ce64acc4b9170330258fc9d70eb632da1b9cbc6996532c03c30cae876912da56345e20bc91c941948ad18e6014643cf45858b682c6e4f5090e0ed0⟩,
⟨6528,0xdeb899c1920b104c822c110068,39,0x4eb8bc5917a0daa3bc4a7f94dd101e6620cc299871616660ccc017f92fc448a491512280ed26588caf995b1f3040744b6958d17882f24b1b8e4a1464194863e09de13aa2da09ea121c⟩,
⟨6528,0x99c1920b104c822c110068,72,0x32445b78c9716dd2d9c58fc67e8cb61e6a3d8424f849d1a742ea07b406d41c0c1b4446f97f52f5819b4bef17e00d501940ca619850d266538170880f2460106ccae996029ba5a9ccb28eeb32c665b4cb99980227e2778ad189d5245248a891403450ed265a8cb1195f32b63e6080e896d2b1a2f105e48b6825a058dc9ea121c1c9428c83290c7c⟩,
⟨6531,0x4001fa0f907903c41d00e106c03241820bc05c0280132088,19,0x5d7cb06966126ea46908d3963a26766380c9c18d422e445a8c97192c312e58fc9d71690⟩,
⟨6535,0x65d812006102e01340780300100074028008,7,0x5f0cbd4835f04b60e4824e8432⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨6537,0x1baa13307e41920b104c822c11005c,77,0xa5c13943e24a62968228925d64a31124e2d8c32d8cc396ee26ea4cec9a084f7234e45c88b5190c31c063a4c4898c7312e64bcc97192c325664c0907122d0ed225b4ac68bcb2f163b38b53996332c4657ccad8f98203a5a40ba4066d0ca02f245e2065216d00b84219194c329c48c0407995d32c06594cb6922a245248a0a6e8eeb1c9428c8968163727a848701a28ed0⟩,
⟨6537,0xdeb09981f20c90588264116088,48,0x31c0469cc4a968222d45d649a395d22bc84e90cc4867b1ec2660ccb5158d17945e2c76716a732c66588caf995b1f304074b480eeb1c9428c896817480ca06538918195d32c06594cb6997317922f10b1b8b6827a848703290ed0⟩,
⟨6538,0x1a6e10602c413208b04400fc07402c,17,0x113f0d26272c34e09f3065e2288914922a24500d145b413d4243819489180ed0⟩,
⟨6538,0x6f581920b104c822c110068,62,0x27a084906c0348c1c882943314299036888ea30b45fd4be197df2fbc5f741220f3c1e6a6624170866d08641940ca60847329c203c918195d32c0537476719651dd6658ccb69973245248a891403450ed26588caf995b1f3040744b68bc417922da096816371c9428c8329174833004f5090e0ed0⟩,
⟨6539,0x9401a007003001680a402200a,3,0xab83c682e1⟩,
⟨6540,0x4702000f907903a01c20d805c028013208802d808003a00c,5,0x116a09ee576c1b00dcb⟩,
⟨6541,0x34dc19907c83c01920b104c822c110028,33,0x6c62bca1f7c9d7192f29c4625cc4b18920ed225b4ac68bc916d058dc9ea121c0ca45e2c60e0f0e1de2657ccad8f98203a31f07250a32101e48a89149228⟩,
⟨6542,0x369db22cbb05e0238110070824011608003c81a00c2038018007402200c,19,0x348c1100a8b000013d005d03600cf029901a2876932be656c7cc101d0cda2da09ea121c⟩,
⟨850,0x1a6e06482c413208b04402000d0038016807402200c,68,0x11ee36e890d0d5a0d266244c54867406a4573c1ab835f26764d1c27b917222d46634cc60eba331c307075f8f0e2f163bc43ec880f331622909149228068a1da4cb1195f32b63e60ac68bc925a039285190c7c2e906600bd717c82fc46174336994c329c2ae047506522ff266285e2163716d04f5090e101d246025b49150ed0⟩,
⟨850,0xd370324162099045822010006801c007402200c,26,0x89f869313961a704f9888c11440d4847506d1203a48a491512280ed225b45e216370ca45fe4cc5066d16d04f5090e1230⟩,
⟨850,0x69b81920b104c822c110080034007402200c,68,0x2ddc5b6099d9462325645a8ada963f1b2033f4cc694ff1ec43510bc5968a07a63ae87610ef10d2632d86a8834d29ba44fc33906741a4c377840789cb06c00d841af8847153827782780352246048a491512280ed26588caf995b1f3040744b6958d17882f24b1b8e4a14641948ba419802f5c5f20cc5066d16d04f5090e0ed0⟩,
⟨2295,0xd6484700c203c010007402800c,4,0x1aa219d01b0035f⟩,
⟨850,0x1920b104c822c110080034007402200c,43,0x8581a682561a462a2c77f998c1aa2000027600fd09e813c047b8eb732d85e34cb299601e1865741a903450ed225b4ac68bc4179258dc7250a320ca45d20cc017ae2f906174cc5066d16d04f5090e0ed0⟩,
⟨850,0xc90588264116088034007402200c,21,0x42c02e81a682561bae34c01a903450ed225b4519174833005eb8be4198a0cda2da09ea121c⟩,
⟨6540,0x364622110e87e01e40d806081e00e005b,7,0x58f475b0f361de237086e58ed0⟩,
⟨6542,0x6641c20d8058822c0f007002d813803c004,27,0x5110943000e32ba33f4cb0196533183cb8c9798a4312c624cc49120f32be656c7cc101d2b1a2f105e48bcb2c6e2da09ea121c⟩,
⟨6543,0x2c411607001d00b8058028,15,0x6594cb00ef132ba1f4455c0ab9245458dc9ea121c118648a44511228⟩,
⟨6542,0x11c07082c413208b04402040b604e01d807803a004,18,0x27b84b522d41828cc7076917882f24b1b8e4a0ca419b45d40b6827a848706eb8a32⟩,
⟨6544,0x38416209904582200b404e00f007402a004,24,0x250c5110007195d314833f4cb018921aa245a827604f7241e656c7cc101d17882f245e5963716d04f5090e0652⟩,
⟨6545,0xd6406781c20b1045813803c004,16,0x250c5110007195d19fa6580907995b1f3040745e20bcb2c6e2da09ea121c⟩,
⟨6546,0xd6483841920b104c822c110081,26,0xcc186d81d6c3cd8778996d1e205e34cb2876912da56345e20bc9179439283290b0b153a58dc5d40a3216d04f5090e0ed0⟩,
⟨6542,0x69b826c11c07082c413208b044020405802800e804401e004,29,0x5060fbe44fc0070620096a6640cc7198f044e08901108223044448a83b48e4a0ca419b4000034516162a745b4163727a848706eb8a32⟩,
⟨6544,0xc9058826411608804081a003a011,65,0x14622898578800716c929fe3da4bc583b40daa39187610ef1075c652ca6e968a331c6530ca7080f2460657465b196033240c2c6f08d3017542a745859229245448a01a2876932c4657ccad8f98203a25b4ac68bc417922da0b1b8e4a14641948ba4198027a84870bd717c82f9e5fbccc5039101280e481a90ed0⟩,
⟨6547,0x1a6ecfe82c413208b04400fc03c004,8,0x227e272c00709f3245248a89140652⟩,
⟨6548,0x3fc1e40e807083341920b104f8264116088,19,0x5b18a31117c32106250c5498a4314c4890a26158d17882f245b4163727a84870329168a⟩,
⟨6549,0x1babcfe83c81d00e1066832416209f04c822c11003f,11,0x262c4f80f69332844fc914922a16d04f5090e0652⟩,
⟨6550,0x19fd06482c413208b04401a009803f01c0078022004,36,0x1cde1e3c11d02ae057e0b844070693332a537475b8ef132da5e34cb28cb732c03c30cae9993245248a8914163712da3928519174833004f5090e17e2331400001a28ed0⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨6550,0xc9058826411608804001a009803c01c00b0022004,29,0xe6f0f1e08e815702bf32c00b84cae998f11181aac34e19960da21da45b413d4243825b47250a322fc45fe4cc508a2245000001a28ed0⟩,
⟨6551,0x353a17c08f04701c20c9058826411608804001e00e804c01f00d805802800e8050022007,58,0x9e90de52d8a5bbc1da192f32584d9c29f86932b8a45c089f822213a235accc78ab91aa218a431a8f55096a2b906b60f620faa2038cc194dd1e6c3adc778996d1b223c40bc69965196e6580914922a245048b43b4958d17882f245e516371c9428c8329066d16d04f5090e0ed0⟩,
⟨850,0x6482c413208b04401a003a011,73,0x146232185b186f2992f2de80ed0af213670a7e4cec9a3917222d465d865b198d29fe65941108eba1de21a4ca6e913f101e272c918195d332e211c54e0a9b13bc2a942781996332000001c9009407220d48914922a24500d143b4996232be656c7cc101d12da56345e20bc92c6e392851906522e906600bd717c82f9e61a8cc5066d16d04f5090e0ed0⟩,
⟨6544,0x1bd7d64822c0d006101800a404801d,16,0x11ee01cc0370000043a0ab83bb83450ed25f20bf1066d108e2da09ea121c⟩,
⟨6552,0x353a0f107403941b00d0064822c11004c,9,0x18df31d4469065196cc2cb432dc907122d⟩,
⟨850,0x32416209904582200d001d,58,0x89f89d10d22233c34e08941572188c25a8ccd3330228473d878d0f1e13b4cc806d1108e2038b4814dd1d6e3bc4cc9178d32ca3b3ccb0195e1e186574918194e329810c81a9066d245248a8914122f0ed22da04b692d02c6e392851906522e9066009ea121c2f905fe4cc50ed0⟩,
⟨6553,0x1620990458220038010,17,0x189422d4628099c8548080e10c880e8bc417922da02f212d02c6e4f5090e0652⟩,
⟨850,0x1920b104c822c110068,40,0xf2a6658157198b093a034c18582e13332211c40714dd1de26648cb2996032ba48c0ca7065006a45f88cc51748330048a49151228068a1da44b68bc417922da0b1b93d4243839285190652⟩,
⟨6528,0x16209904582200d001c,31,0x203818594dd32e63bc4cb69965092e6580619195d24606538ccc8650245248a891403450ed225b45e20bc916d058dc9ea121c1c9428c83290352⟩,
⟨6538,0xd9182c413208b04401a0050011,44,0x1b521b10ba408bc2b461f5489f998f32f80a58349826232980c6c1710497329c30c8407080f30145fe4bd714dd32e63bc4cb69229245448a01a2876916d025b4968163727a848707250a320ca40d4833f1980⟩,
⟨6538,0x2c413208b04401a0050011,64,0xa0c13c027707df096a19e0cc9913f0c1431404510693044e0890cc7800032f80a5818d825d04c40384c0517ef2f905eb8cb98ec232985374ca702e2092e203c9180c3132ba6580cb2998a245248a891403450ed26588caf995b1f3040744b692d02c6e3928519065206a419f8336998016d04f5090e0ed0⟩,
⟨6538,0x16209904582200d0028,18,0xcb0195d32ca48c0778994e29ba6530209843233144074968163727a848707250a32⟩,
⟨6550,0xd37832011606803080c005201d,21,0x23a1cdc00003c782bf02c26640bf1197332da65941729960186465741a2884716d04f5090e0ed0⟩,
⟨6554,0xdeb832011606803080c0052011,22,0x7379960047430c4000078f092e034c15702bf06165f883b48f98203a211c5b413d424380b841a28ed0⟩,
⟨6555,0x1b4e04581a00a0030014809c022007,20,0x2fbc0ab8bd5078f04ba39d4113823a0ed26588caf995b1f3040744238b6827a848701708345⟩,
⟨6556,0x16209904582200d0004,55,0x5d206d495a30da244fccc98693063665f0bd618082fc00afcccd80000ca419f833688471d9c658ccaf995b04ce228814a049718626580cb2996d32e666687cc101d16d01da4170843232986538918199606a428c84b6998a068a6600968163727a848709140ed0⟩,
⟨850,0xb104c822c110068,30,0xbd617e003060348cce0c3132c06594cb69973333410c8ca6194e24606658423998a0cfc66001a90f98203a2da04b692d02c6e4f5090e0a32⟩,
⟨6528,0x1620990458220092029,51,0x14184e58793332644fc18688a20d26089c1120000052c0c6c12e80e1092e19f8219065032985fbcbf117ae329c65cc918085610aa0b94914922a24500d143b4995f32b63e6080e896d17882f249681637146419481a9084716d04f5090e0ed0⟩,
⟨6538,0xd3767f72ec13608802c413208b04401400700320130044010004,26,0x4e58506227e664c34982241c0c0974914922a24501da44b692d000000d14328194e24602f245e2163716d04f5090e0652⟩,
⟨6556,0x69bb3fa140058826411608802880e003c004,21,0x17481a60568c368913f33261a4c3b4896d146419b4328194e24602f245e216370ca42da09ea121c⟩,
⟨6557,0x6f5c11606102880f8078038018007c01c007,13,0x23013aa0ed0ba40d281a601b443b48b6827a84870be797f9⟩,
⟨6538,0x1bd7d3765d825011005882641160880148098022004,31,0x223034e06ab333a0884cce198a11441e343c9830d245025b4519084700000b841a2866d0ca065389180bc9178858dc3290b6827a84870bf797f9⟩,
⟨6538,0xdebe9bb2ec12808802c413208b04400a4022004,38,0x35586d111181a4c6980391227e5d20127825d13962754113823804726628bfc9229245448a03b4896d1464211c00002e1068a19b4328194e24602f245e216370ca42da09ea121c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨6538,0x69bb2ec12808802c413208b04400a4022004,44,0x2fd808402828c0a1d2a213011806a804421e3c3c98693061a44fc11c95a313aa6624618996032ca2204cb69973331448c0caf995b1f3040744b68e4a146419481a9084716d04f5090e198000000b841a28ed0⟩,
⟨6556,0x69bf2ec12805882641160880148098022007,68,0xa2022f089f88a10d2265383281987044208886668212196e14fca4511723258625caf215cf2ecc302873d8e6e0f1a1e3c3c9879a0f2a13b4186901d245248a0917876912da56345e20bc925a058dc3290eb4108e2da09ea121c05c20d1461919801d9e6578bc68ef11c9428c879b087606a45fbccb9996d32ca6580cae8ed0⟩,
⟨6538,0x32ec12808802c413208b04400a4022004,47,0x3d885d099831a4c34c0ba40e801cfc09744ea87c6044e08e4cce186a32e63cd8778996d2f1a6594cb0087618643c30cae998a0ed225b4ac68bc417922f28b1b8b6827a848707250a320ca43ad01a9198000000b841a28ed0⟩,
⟨6538,0x197609402c413208b04400a4022004,56,0x2612e877d078d0f2613b4349830d17542ea4585913f04721940cc315a313aa6538cc4923018626574cb00ece32ca2204787996332da5fdcbe199732f585ea4bd417ae3314657ccad8f98203a25b45e20bc92c6e28c83290352108e2da09ea121c330000001a28ed0⟩,
⟨6556,0x197707c83c41d00d806482c41160610148094030011,36,0x72432dc47b948a0a9064b0c5195e42b9e5d9873d878f0f341e5427687692b1a2f105e48b682c6e4f5090e0ecf32bc5e34be4197332da6594cb0195d24606538ca60ed0⟩,
⟨6538,0x9402c413208b04400a4022004,54,0x7b10ba13306349869817481d0039f812e89d50f8c089c11c82a1333861a8bd719731e6c3bc4cb6978d32ca658043b0c321e186574918194e32986628170876912da56345e20bc9179458dc2f20e4a1464194875a0352108e2da09ea121c330000001a28ed0⟩,
⟨6556,0x1ac907c83841920b104c822c110065,27,0x2e846b60f623324660cac68bc417922f28b1b8b6827a848703290eb42f1a36447788e4a146461a8cb9996d32ca39f87400352⟩,
⟨6558,0x197713383e41920b104e0264116088,20,0x11ca44fccc415a313aa48bc5b413d4243825b432917f932e665b4cb2996032ba48c0ca7194c⟩,
⟨6531,0x1620990458220052010,85,0x899250c3da4b6c0623073a33b068e16ef096a23dc7ca1375267613dc8d3917222d46380c7718d93152625cc97192c3256573cccc15d22ecc3a706b60e7b1cdc3d8836c199c2d20660cba4199e2f9065cc79b0ef132da3644bc699651d9e658043b0c3232bc6574918194e0cda19f8ca61999086440749078769328e25b4ac68bc417922f285e592d02c6e392851906521d680d484238b6827a84870cc00ed0⟩,
⟨6537,0x1620990458220052004,50,0x69403b4046038181108693161644fc328194c330c568c4ea994e331248c0618995d32c06594440996d2fea5eb0be499732fbc5f80bee17e2331400003b48f98203a25b45e20bc916d04b40b1b93d4243828c8329035233000b84cc18345⟩,
⟨6538,0x33a00b104c822c110029,39,0x6618ba40d251a4c096c05d17aa2f885fd404604d701fa02503368650329865383b4995f32b63e6080e896d17882f249681637146419484238b6827a848701709983068a0540cc48ed0⟩,
⟨6528,0xb104c822c110029,43,0x2ae444a06c4054a66204ea9748333803403e302a12ff25f88cb98f361de265b4cb2996010ec30c8786195d246066280a8198905c2660ccc0084724540d143b48b682c6e4f5090e096d1c9428c81a90ed0⟩,
⟨6531,0x34de2670588264116088,41,0x31b092e30c8cc40f360d262ea089f99862b460d144b697ae2ff265cccb68413203a4b4033f0650329c2038a6e8ef132ca6580cae8e4a14646600914122a24522f245e2163716d04f5090e0652⟩,
⟨6536,0x34de0b104c822c110081,49,0x122431521a4cc98031b2c7e30c879b0f690db066486980ba817542a7458583450ed225b49680eb406a45eb8cb9996d0cfc1940ca7080e29ba3bc4cb2996032ba39285191980245048a89148bc9178858dc5b406522e90660c9ea121c⟩,
⟨6537,0x34de0b104c822c110049,46,0x45e06c4227e1f54009069304c40a5818d82e2092e03841a2876912da5eb8bfc997332da104c80e92d0329819f8328194e101c5374778996532c065747250a32330048a0915122917922f10b1b8b6827a848703291988⟩,
⟨6538,0xd3782c413e09904582200a0007,63,0x665c54e04f011be3a003688f691cf66654cca1998196e0e441c902200ed225b475a03521d9e6578bc697ae2f905f3cbfc986a32e665b440b0413203a4b40ca6066d0ca0653840714dd330048a0915122917922f10b1b865216d06620b480c3233123bc4cb2996032ba3928519174833064f5090e0ed0⟩,
⟨6546,0x6b240c203c0100074022005,7,0x23dc07e80942f9065cccb69965⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨6536,0x34de0b104c822c110050,63,0x4834e06ab0da22a7077f999c1cf66660349839107246628110096d1d680d487860ecf32bc5e34cb617ae2ff265cccb6994c33105a4061919892e90660c00019920cda1940ca7080e245048a89148bc917882da0329041329ba3bc4cb28e4a33004074968163727a84870cb0195d14641da41a28ed0⟩,
⟨6531,0x1a6f0588264116088,38,0x94818ee2db659ccc6e97572358666065b8cfe093a127ccc4169018646624ba4198308265374778996532c0657480e920f245a651c968163727a848707250a320ca43ad01a91980⟩,
⟨6536,0x7803901c20d8068033c19a0c904c822c11008003801a40b804e,35,0x5b58b770cf219ea4e9cc770f6231c063745d091a71d0039f8b398e7a1dc6483c9168b6827a8487075a0f0e1d7e5e2c778986a32e63b08cb1195f32b63e6080e8ed0⟩,
⟨4686,0x3841920b104c822c110051,59,0x4d9cb788f90267649388c6117222d463a4c5a98bb312e6380c6f18e223485968a4b975f331034c0693120e245a2f105e48b680ca43ad01a9178b32be34e824f84a5196c1274219194c329c48c0968195b1f304074cb28ef129ba203ccc1922a245248a0cc0163727a848707250a32⟩,
⟨6534,0x2670588264116088,36,0x1c8c53a0cc3117a2b4656345e20bc916d0194875a035224605e2c77897f932e63b08a6e880f330648a89149228330058dc9ea121c1c9428c8cb1195f32b63e6080e8ed0⟩,
⟨6536,0x1920b104c822c110081,65,0x3b4331c1a4c1c892240a7e0880c54917200004eb8cc680ba1ed21b607230dd71bc22ea854e8b0b068a1da44b6958d08646530968066d0ca065389180bc9178819485b4178b1de25eb8be417cf2fde65cc76114dd101e660c915122924506600b1b8e4a14646588caf995b1f3040749271748330c4f5090e0ed0⟩,
⟨6537,0x369db210e403a01c20d8066832414e088,6,0xbac965a298a46908d3968a⟩,
⟨6538,0x8e018409a03c0100074028011,3,0xd7c1c90672⟩,
⟨6541,0x58826411608802e00fc074014,40,0xd38664c44608a207220d7c05d076908646530968066d0ca065389180bc9178819485b417c832e63b08a6e880f330648a89149228330058dc9ea121c1c9428c8cb1195f32b63e6080e8ed0⟩,
⟨6541,0x4620c90588264116088,80,0x2e5a58586dd0f621ab4518833d86740cf03778cc688ea0da22a7075d15e4321664bcc9c18e031c26378cc4968a196c66288c6133b26804d1c27b916a3176625c3b4896d2b1a2f2875a035208646530968066d0ca065389180bc9178819485b419651d7e5e2c77897c82ff265cc76114dd101e660c915122924506600b1b8e4a14646588caf995b1f304074ba4198627a84870cc40ed0⟩,
⟨6547,0x1920b104c822c11005d,69,0xd861ed22a3cb960e8015385bcc73d0eba2cb25188b0613ae19445a286c80f62196c35106d1067b0ce419d033c0dde241c48b4ac68bca06a41940ca7123017922f105b4065232ca3afcbc58ef130ba65cc76114dd101e660c915122924506600b1b8e4a14646588caf995b1f304074ba4198627a84870cc418ed321a64f0cc68ed0⟩,
⟨850,0xc90588264116088,74,0x6f2870a28c43670b630dcb1d745bccaea16762d043b8cb2d16592348469cb450cb60724088000000ba33266434c71198d331049381a2876912da563475a035208646530968066d0ca065389180bc9178819485b419652f163c3877897ae2f9060e4cb98ec229ba203ccc1922a245248a0cc016371c9428c8cb1195f32b63e6080e9748330c4f5090e0ed0⟩,
⟨850,0x588264116088,58,0x3ef86c4227e663ccc7000e04c40a5812e831b05c4125c0708c3106a45d20cc317f92fde5f20bd7196032e6659433f04321d843bc4328194c29ba65384079230330666003290e4a146448a49151228068a1da4cb1195f32b63e6080e896d17882f245b412d02c6e4f5090e0ed0⟩,
⟨1618,0x35900f0070832016209904582000c201d,75,0x5700aa68f93138633e89478c8826c863c4c8e18db3188272cc5398a628881b10cc88cfd2388663c1118392001c0000407997a04c40a5812e82561c0c038419317f92fc45eb875f99732f163b087789229245448a01a2920f245a1da4ca3996232be656c4b68bcb16d00c1c1a9067e1c94125c219194c329c48c0cae92d02c6e4f5090e0c3132c03e6080e8ed0⟩,
⟨2610,0x359019e0880384162099045814003a004,20,0x446664412e8e060ed225b4183835208646530ca7123032ba6580968163727a848700000345⟩,
⟨2610,0xd6406781c20b104c822c0e405002480a403a004,33,0x199b1d9c0afccb197de10a265ccbd517a92f5c28c8000034532be656c7cc101d12da0c1c1a9043232986538918195d32c04b40b1b884716d04f5090e0ed0⟩,
⟨2610,0x6b2033c0e10588264116072030812405201d,22,0x4617aa01fa02500c18a3212da19f824b843232986538918195d32c04b40b1b884716d04f5090e0ed0⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨1618,0x35900e106c032016209904582000c201d,47,0x1b344e597f92bca58fcae2177232e6389c7878f0e1e1628c8c9798a430f461e4c3a880f1ee853743291229245448a03b4995f32b625b4ac68bc916d00d4824b843232986538918195d25a058dc9ea121c186265807cc101d⟩,
⟨2610,0x334409004582000c204901b80c003e01d,12,0x2f565fd818d865c068a2da09ea121c0cfc125c219194c⟩,
⟨1618,0x1ac806c032016209904582000c201d,52,0x30ba285c75f99731d745e2076115e426a647108e294dd268e4d047ba1315325a61dcc621894314c4d9090c86931464568c4ea97480ca43928cb1195f32b625b4ac68bc417922f2c5b412d02c6e4f5090e035218623e6080e994e24606574cb00ed0⟩,
⟨4415,0xd3703e01e00e0058822c1000600248074028011,20,0x189a12f44f1898532e63cd8226996d144837c4720076932be656c7cc101d13aa39149ea121c⟩,
⟨4686,0x8c03c010007903841b00d4068028013e060,4,0x288e5bcc7190e2f⟩,
⟨4415,0x1ac806c0320162099045820003c01d,73,0x8a207480d3c4f989190d881b447598eeb309c5fdccb997ab2f585eb8cbd0d3a249c44fcbc415e426a647108e294dd26764d1c9a084f71ee84c54c84192d30ee6310c4a18a9314862989b212180d2648a03b4995f32b625b4ac68bc417922f2c18383520cda30c47cc101d08646530ca7123032ba658096816372b4627784ea8e450ca42da09ea121c⟩,
⟨1618,0xd6403601900b104c822c10001d,44,0x29ba203c761032309303b3870319632f565f78cb997f62fea5fe432e113f13aa39143290432329865389180c3132ba6580914922a24500d145b4196232be656c7cc101d12da4b40b1b93d424380c1c1a90ed0⟩,
⟨4415,0x6402dc1620a804c822c05001e,18,0x90c18a40d2661d44070f74203a48a4915122817882f2c5b412d02c6e4f5090e0352⟩,
⟨6528,0x1ac9ce803fc1b00b104c822c0e206002480e803c01d,33,0x16be196e38d4719039232ba64201aa044d314810c8a26121832981a4cca7158d17882f2c5b412d02c6e3c40bd7197332da659472089d52b4639149ea121c⟩,
⟨3402,0x35920ff070836016e0b1054827c13208b04001d80d0038,33,0x15c01a944d4c53813411dfe4d2498a94e831886250c5498a626c84860ac68bc417922f2cb1b8b6827a84870bc68f101b2265b0c2e997332da65948e20352⟩,
⟨3402,0xd806402c413208b040018009201d,47,0x126014b043211ca35283e9198018ca3bc4a6e913f06440d1491792d02c6e0c1c1a9067e1e205eb872095a30cb82ae4362122a1622233c7b489f00da22778bfc997312da1da43368b6813aa39149ea121c32da65943290ed0⟩,
⟨3402,0x6c032016209904582000c001d,45,0xe25321034e89a498a4052c4d9090c194c0d2623a4ca7088c246030c86a508cf0da2197036209de2b4627547208e450ed225b4ac68bc417922f2c9681637060e0d483368b6827a84870bd717f932e665b4cb28652⟩,
⟨4415,0x3593a6e0fc03601900b10540240116061,32,0xd9a272cb1f95c52bcc3cd84390eb4333410c8ca6194e101e48c0914922a24501da47cc101d12da56345e48b682c6e4f5090e17f932e665b4cb28ed0⟩,
⟨6528,0x1ac911807e02000ff07c83c41b00b8,3,0x5dc8af3178d⟩,
⟨6531,0xd3785201900a8048022c10007903080c003a008,13,0x49708260b6cccb0b6918da315c80e8b6827a848706190ed0⟩,
⟨1618,0x3601900b104c822c10001d,46,0x5f10e7b09c419d027617661e38354462895e433183cd875b1983186444fcc97987930ec61d47ba14dd1de239286a5180a1d9e65cc781996d1e205e34cb28652203a25b4ac68bc916d04b40b1b93d424380c1c1a90ed0⟩,
⟨3402,0xd6489283f00f90740360162081,11,0x2eec7b10f692c7e5798ac68bc916d058dccb69965⟩,
⟨4415,0x6b241f20e906402c413208b,18,0xc60187927323dd0bbb11c5203a48a491412d02c6e4f5090e035232ca3c0c788178d⟩,
⟨6534,0x359221d0f003fc1f20f007403681b00d405b82c413208b,25,0x167a2a945a049ac93672c485bb871696fb245256345e20bcb2c6e2da09ea121c2f1a6468c9e8e411c943bc4cb295ca⟩,
⟨4415,0x1ac907c83601900b104c822c10203c,48,0x263a293099d9349330c56b47b497952b4627547208bb111e41b407250ef1238653747ba190c30f4625cc97992c325664c06a5113f203a1da44b6958d17882f245e50bcb25a00d485858a9d16d058dc9ea121c2ff265cccb69965⟩,
⟨6534,0x6b241b00c8058826411601d,50,0x7150e2d1a743818349843224346530c8598a4329c61e0c3a83351ee853747788f691ec43904ad189d5175e2ee45dc0ba81e783bfc89f97ae32e665b4cb60f102f1a659480e834512da56345e212d02c6e0c1c1a9066d16d04f5090e0652⟩,
⟨6536,0x69b83f010007c03601700a804301a4092029,8,0x1e683cb863c885832c4657ccad8f98⟩,
⟨6541,0x6f5c19008b03400c0052011,7,0x39144ea999a330a5f889ea121c⟩,
⟨6536,0x7c03601900b1054026411601d,57,0x16fa1c5438c8cbd17ac2fc039001220ba81d9c5e2c79a996332da2f087b69973331a6620c85992f30f061e4c3b080f1ee848a49151228068a65a8cb1195f32b625b4ac68bc417922da018383520ca430c47cc101d08646530ca7123032ba6580cc312d02c6e4f5090e0ed0⟩,
⟨6542,0x7c03601900b104c822c0f201d,43,0x642071918a428984860349997a32ea39007788f69175e2ee44b6958d17882f2c968030706a430c4918195d32c06618bd719731780657ccad8f98203a2da0ad18e451c8c5374cc416370ca44f5090e0ed0⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨6536,0x3e01b00c8058826411601d,55,0x3838b64944c26c832d834983921ed265e8cba8259176223c87200eba1e6c6638ad197ae1c8a65cc7230bc029ba6620907876932c4657ccad896d2b1a2f105e5830706a42c2c54e865216d030c47cc101d08646530ca7123032ba6580cc312d02c6e4f5090e0ed0⟩,
⟨1101,0x6f5f5900f006c02c412008b030012403e01d,21,0x44d1be239001851975068a1da4caf995b1f304074219194c329c48c0cae996013aa39149ea121c⟩,
⟨1101,0x1bd707803601900b104c822c0c001d,41,0x15ec29d064b4c5498a624301a4c22691c5101e0c84914922a24500d14caf995b12da56345e20bc917962da0968163706a430c47cc101d24606574cb0198633105f884ea95a31c8a4f5090e0ed0⟩,
⟨6517,0xdd583601900b104c822c0c001d,38,0x36695e52c7e3ad0c97998d30f261d44078f7429ba11344ea8e45203a48a491512280ed225b4ac68bc916d00d48219194c329c48c0cae9960330c4b40b1b93d424386620bfc9973⟩,
⟨6517,0x6eac1b00c8058826411601d,51,0x4714b1f8f74325a61dcc531286288a33f411186930000097418d8f690372125c36c0baa32ea5eb8cb98345241e1da4cad896d17882f2c18383520cfc2c2c54e865216d030c47cc101d08646530ca7123032ba6580cc312d02c6e4f5090e1988⟩,
⟨6542,0x6eab4dc0f906c032016209904582040c2049,35,0x58fc7b0992f333461e463c880f1ee853747768ec217523928914922a24502da0cb5196212da0d48219194c329c48c0968163727a84870cb1995f32b63e6080e8ed0⟩,
⟨6547,0x3601900b1054026411601d,53,0xe2f32f458f4bb917ac27325f80c8598c0325e0c8cc3d187830f261d8c3a880f1ee848a49151228068a65884b6958d17882da09681637060e0d48bc58ece32c63900caf995b32da2754722998e32ea66206188f98203a6574cb019860ca44f5090e0ed0⟩,
⟨6548,0x11087802000ff07e83c81c20d80680304140060,3,0x5be87150e32⟩,
⟨6549,0x8843a00ff07e83e41e40f0070837c1b00d106402f0132090,10,0xb32132726764af4b0896fa2da45b88bca9938⟩,
⟨6549,0x37ac0f907903c01d00e106c032016209904582040f8060,40,0x26b24d9cb3d16ee257a5c0cb5f16241c6a6654cca18f5327a64b8c96192b24585c687b095ca2bc42f04cb5196232be656c7cc101d2b1a2f105e48bca17962da096816372b4639149ea121c⟩,
⟨1101,0x1b00c8058826411601d,28,0x89a66545d80eeb238a5374cc98e40331c5e2ccb69975331030c4cae9960330c19485b4195f32b63e6080e92d02c6e4f5090e0352⟩,
⟨1618,0xd6386c42000f906c03241700b7,11,0x571cbb3171a2b9e5aa0797192d318262f8c5e0f3d⟩,
⟨6517,0x13387e02000f907903c41b00c906082e0140099,12,0x312e5d5098a9766268e2938ae415e427482754ad196a4⟩,
⟨6534,0xf107002c413c099045818009001d,28,0x88e381832e194c2ff25eb8349994e32e648c0cb684241c7e39005b4195f32b63e6080e896d25a058dc183835213aa39149ea121c⟩,
⟨6536,0xdd5e9b84ce110078832416209e04c822c10201d,16,0x88e3818ca60693329c1070918096d25a058dc9ea121c060e0d4863e09d5⟩,
⟨6542,0x8f017807c037010007c022007,3,0xed01180221⟩,
⟨6547,0xdebea744420f407883a01ca0c9054027811606702f017007c0370180074022008,25,0xcb7072452281af879a09da0ab44070693331c000005d1229245448a01a287690cda27785b413d424385f20be797e2⟩,
⟨6547,0x1bd7dd5899c4420f407883a01ca0c9058827813208b04081780b801d,37,0x230000014140a807931d2a1a4415687ae058065302098432332639b8cae9988161640741a2922f12da4b40b1b830723800d484ef09d516d04f5090e0e8a2f5c5f88bf78ed0⟩,
⟨1663,0x37ae26711883c41620a804c822c10001d,33,0x78d11280a843e108cf0d2619fc55c86d10cb81b1080e922a0ed225b45e512d0060e0d4833689de13aa4860c548bc4179658dc5b413d42438568cbf117f9⟩,
⟨529,0x37ae1f907c83941b00b104c822c0c001d,47,0x48c0349995d04226580cb28f0f32da664c33f92d02d4864b06ef0e311bca38c8b48190c325e661890c18a932602f2c9cc86522b4639145e4995f32b63e6080e9229245047001a90c7c089a2f10b1b8b682b1a4f5090e1766⟩,
⟨6547,0x25008b033817806e030014807c022008,17,0x2102f9808c0110998e000030280689985203a0d143b487ae0d502da09ea121c⟩,
⟨529,0x1f907c83941b00b104c822c0c001d,65,0x1746638be197c92fba5f70cc986a80d26203c918041b32ba3a38cb00ece32ca658ccb6997304225d7c91503450ed265884b683070cda27546ef0e311bca38c8b48190c325e661890c18a932602f2c9cc86522b4639145e4995f32b63e6080e9229245047001a90c7c089a2f10b1b8b682b1a4f5090e0ed0⟩,
⟨6549,0x94822c0bc05c01b807c03a011,14,0xba331c5f0cbe497dd2fb80d143b4866d0d502da09ea121c⟩,
⟨6551,0x12804581c00cc05e02400dc06002900f8044010007,19,0x21303c7997305425f3c11c998e0ed2657ccad8f98203a27783540b6827a84870cc28ed0⟩,
⟨6553,0x26704581c00cc05e02e012006002900f8074022008,22,0xbe2028209ae02e807e81500000665ccc283450ed2657ccad8f98203a19b44ef0b6827a84870cca89d5⟩,
⟨6554,0x32ec26711883c41620a804c822c0cc05e02e012003e01d,26,0x1490260061419fccb9996d32ca6580cae880f333210c8914922a24500d143b4896d25a058dc9ea121c060e0d484ea8efc⟩,
⟨6555,0xce8899c15008b03300c003a008,29,0xfd099600003e002391d000a8416017e232e665b4cb2878f32c039b8cae880e246048a49151228068a19b44ef09d516d04f5090e0ed0⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨529,0x7c83c81b00b104c822c0c001d,45,0x199a32981a4cca7199b1d385d3c1088de51bbc38c87189690330c4860c8618a9325e64acc98197512da2f105e5830718f84e6432915a31c8a2f245b416372b1a4f5090e195f32b63e6080e9229245047002268352⟩,
⟨529,0x3e41b00b104c822c0c001d,38,0x7c79355237862d4c95932129225708797159a2f0e5db4bb2972e04225a909cc86521e7a48a4914195f32b63e6080e958d17922f285e5963716d0470022683522b4639149ea121c⟩,
⟨6554,0xce8899c1f00a804580c003a008,20,0x5805f8843419731e6c65b4cb2996032ba666c4071230245248a891409de13aa2da09ea121c⟩,
⟨6556,0xd37899c4620f807882c4150099045819009001d,37,0x198510d00a48130030a0cfe5f88cb98f3632da6594cb00e6e32ba0d143b489d508646530ca712d01df81a4c90c18a917882f2cb1b8b6827a84870ad1999a060e0d484b68ed0⟩,
⟨6558,0x1bd7d37099c1e20c9058827813208b040807c03a011,9,0x196333101120bd7195f32b63e6080e89d5⟩,
⟨6559,0x41211004581f00e006402880c005a02900f8074022008,17,0x39000032f85f30221191e093c1b883910f1a0d143b4866d16d04f5090e1841⟩,
⟨6560,0x2050a804400e0067030014409003e01800bc04c02000f8074022008,6,0x60708d707240ef012783d1⟩,
⟨6556,0x8c41f00f1073032416209904581900c001d,67,0x8c0000050801722230cd0199f1c0c6088bd617c32fd228d83d717e02fba5f7074702c01d9c3d9c4408f3532c62f08cb9999e0cb82984407999c245248a891403450ed26588caf995b1f30407463e09de08646530ca712d01df81aa0349921831522f105e596372b4666688e0030706a425b44ea8e4516d04f5090e0ed0⟩,
⟨6556,0x4620f807883981920b104c822c0c001d,31,0x667833f99732eb05d5c745199c0d264860c54995f32b63e6080e8bc417962da0ad1843232986538ccd0e4523800c1c1a9096d25a058dc9ea121c⟩,
⟨6559,0x34dc1e00788360162099045818003e01d,46,0xb7a17111c5465b47190e2f17843db4cb99690333c661832e06bb32d46588caf995b1f3056345e20c7c08646530ca7199a25a058dc530880f245448a491411c0089a0844183835213bc2da04ea8e4527a848704b6901d⟩,
⟨6560,0x8c02000f207883841b00d4064828013e060,3,0x4938b48190d⟩,
⟨6561,0x1a6e07883981b00b104c822c0c001d,57,0x2c02fc421a0cb98e691e6c65b46f88e4033403a28ba8178826a64cec9a08f8f262a62c8c621894314c62949b2121a0d26667c4079229245448a0caf995b1f304074ac68bc417922f2cb1b95a313bc27545b4199a1c8a4f5090e11c0060e0d484b6990d333808442268ed0⟩,
⟨6562,0x1ac90f003841b00d0058827c116060,20,0xd9a5c0ca260e250ed225b44ea8e451c6238c85e2163716d056349ea121c2ff265cccb69965⟩,
⟨6556,0x7883981b00b104c822c0c001d,44,0x331c1aa034999a2000002e8be797c832e637946ef196d1c6438c4cb2969032c038fccae99a1321a66701a287692b1a2f103368b6813aa10c8ca6194e3334084472291c0089a0c1c1a9096d25a058dc9ea121c⟩,
⟨6561,0xd9183e01e004101b80c003e01d,7,0x1970bfc8baf32e63bc479b196d⟩,
⟨6563,0x33a00f807802dc1620a804c822c06e01d,36,0x32e62f00bf1065c05802984438080f32ba6580787196533421a4c90c18a431784e64914922a2450657ccad8f98203a25b45e20bcb2c6e0c1c1a909de16d04f5090e0ed0⟩,
⟨658,0x375626707c03c81920b104c822c03e01d,38,0xcc28876333c0a4879a065c04c00c2822417f92fc465cc1a2876916d0657ccad8f98203a31f0219194c329c4b40b1b93d424383bf0cd1999a060e25b4ad189d523800d4835d8ed0⟩,
⟨6534,0x360162099045818003e01d,72,0x14944cecbbe16fa2dbc589cb1215c92ed62f087b69922327a524432e190b32126428c84190d14c2667c407995d32c01120cb2996332da0a48b4819860d7648a4915122832d46588caf995b1f304074ac68bc417922f285e58c7c13bc2da0219194c329c4b40b1b975f2eda5a84cce19a333340c1c4b682112b46275472293d4243847002268352⟩,
⟨529,0x1b00b104c822c0c001d,53,0x4c30f1e21bccb98e87101e3cd8cb68de71be238fc72019a0267613dc98a9894315262989b2121a0d26661874e176d2ebe6670cd1999a0422568c4ea8e45245248a8914195f32b63e6080e896d2b1a2f105e48b682c6e4f5090e0307238011341a90ed0⟩,
⟨6534,0xff077039c1b00b7058827c13208b,21,0x14462676589098a9941312862a0c5318a52b924d9090d158d17882f245e5963716d04f5090e176d⟩,
⟨6534,0xff078839c1b00c9058827c13208b,37,0x16f0272c5cacb8a94622c4a5890c8419412b205238c5218a8314c6294a2612242d205d20ad199862ed65db4baf922a245056345e20bc917942f2cb1b8b6827a848708e00352⟩,
⟨3953,0x7f83e01ee0e807303941c20d806a034016c0b104f826411601d,42,0x7b89617280a59b4b2d1340268e593c98a967f26ca5c40ace901d17922f2896803520cfc1134c5418a931fe64e0c52989431be649cc5318bf314e5188c8418a424482f10b1b8b68289856349ea121c⟩,
⟨3952,0xff07c03c81e20e106c035016c0b104f826411601d,42,0x7b813652d925d9cb780f422e563d54ac594402c483dc480e922a17922f2c9680352314c64c8c5f98a7328262a0a31190831482f10b1b8b6828985a40ac693d424385a8cc549750330c1134c529224⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨3952,0x7f83e01e40f1070836016c0b104f826411601d,30,0xb6e8f952c48593cace965d2dfc3dc0ba816a3203a56345e5963716d04f5090e19862d201134a2618a53152636cc6f9927314c6504c541224⟩,
⟨3953,0x9981fe0f8078836016209f04c822c06e01d,12,0x28805e24bc40f70328262a09120a5c2e9058dc9ea121c⟩,
⟨616,0x4701fe0f8078836016209f04c822c06e01d,60,0x1abe09a079b195d1aa23c40cb28cb7196c372ca4516f02ea05a8cae0178833144d4c99d9340268e4d0427b8f8f262a10c8c5918c431286530c5498a6314a65389b2121a3334568c7b892290ed2656c7cc101d12da2f105e48bcb25a058dc183866d16d04f5090e11c006a40844cc3044d⟩,
⟨3953,0x7f83e41e20c905b827c13208b,8,0x325a4e90c5315ca243458dc9ea121c⟩,
⟨616,0x1bab078836016209f04c822c06e01d,32,0x2ea03cb8ae9192d314c629491217482b463dc479e8268330c3da446f995f32b63e6080e896d2b1a2f24b1b866d16d04f5090e044d04225f20bfc9973⟩,
⟨3953,0x69bc1fe0f1070836016c0b104f826411601d,17,0x17662b9e62a4bab8f7024486618ac68bc916d058dc9ea121c089a5e34cb0195d⟩,
⟨6554,0xdd5eb2433e10007c83c41d00d80680324170099040018408201d,20,0x1dae2e8433a16de1e383d886ac95e12b9e4eb8aec93ab324464b4c5498a7314c61a8cb9978d⟩,
⟨6554,0x37560f9078836016c0b104f826411601d,44,0x29485244c9613212c705c18aca16f52bb0512472e11bc26ca4a1890b199a241e56345e20bc917942f2cb1b91c006a45a40b52844d32c065745d50f691ee2272c915122924505d204ea826804222da09ea121c⟩,
⟨3953,0x1bab078836016c0b104f826411601d,36,0x332021d83c688161144262c3688a9c1e6c66685d50f691ee26594cb0195d139648a491512280ed225b43368b68238011341a902112ff265ccba409d504d04f5090e0ed0⟩,
⟨616,0xdd583c41b00b104f826411601d,26,0xa640f8f138027189a0931531646310c4a18a626c848687b88268203a48a45e20bc9179658dc5b413d4243847002268352⟩,
⟨3953,0xf106c02dc16209f04c822c03c01d,78,0x7b408d3330c004cbac8391291402d81ad0cb60da223a8cc517f52f865f7cbef17e02fba5f881220ba811023cd4ae79340268e13dc98a989431526298c52936424340d143b4996a12da56345e20bc9060e19b41088f0f2f163b38b53996332c4657ccad8f98203a211c407922a245248a08e0044d06a42da0219194c329c48c0cae996032ca65b413412d02c6e4f5090e0ed0⟩,
⟨3952,0xf8078836016c0b104f826411601d,48,0x1ed05f8846f824414c2220479a8f70068a65a8cb1096d060e19b4108978b1d9c658ccaf995b1f304074423880f238011341a90b6808646530ca7123025a058dc4e5922a32ba6580cb2996d04d048a491417482b464f5090e0ed0⟩,
⟨4647,0x6ea833e0f907883841b00c9058827c13208b,38,0xb3096c62c9e489cb41198628925d64ae615d227484eb89d5992d31be6350c5498a6314a56345e20bc916d058dc9ea121c2f1665b476716a732c66588caf995b1f304074b480ed0⟩,
⟨616,0x78836016209f04c822c03c01d,46,0xa48965d26424c9cb83159432585bd0aec15cc289239708de1365250c48589138f702e90568c7b896a732c665b4134122a2450483ccb1195f32b63e6080e958d17882f245e50bcb2c6e2da09ea121c238011341a90211⟩,
⟨3952,0x33a20b604581940c20300148074022008,27,0x228445e044b047008e473f02a133201e3c9149228108e0000cc9066d16d04f5090e0769068a5f88cb9996d32ca6580cae9230⟩,
⟨3953,0x67441e20c905b02c41160610148074022008,47,0x64b4c7515d219463cd8b66165a10de32dccc502bf09da08e81568e6e1cf63dc0b4817482b464838916896d2b1a2f24b1b8f0c108e3b3ccaf0000332419b45b413d424381da41a297c82fc465cccb6996532c065749180ed0⟩,
⟨4647,0x1a6f08003c41ca0d806482dc0c203c01c00c005202000e8044010007,25,0x148a32585d98ae28f36196e21bccc502bf0f3413b411d02ad1cdc3a2878616a52f905f88cb9996d32ca6580cae8ed0⟩,
⟨616,0x3c41b00b104c822c03c01d,67,0x4a40b3996db31dc33f8c95849f2b8a097479b1690044e21bcba402a13320666c3c78e9c1cf65d5c9138f712fc45eb8cb9996d00006594cc90ecf32c010c842396a532bc3c30cae994c101c48c0348869304d048a49151228068a483c916922f0ed2651c4b6958d25a058dc183866d16d04f5090e11c0089a0d481088ed0⟩,
⟨1185,0x1b23ce883fc1e20e406c02dc16209904581a403a011,50,0x6b584a12df40974ad41624044264f4c989748000064b0c95999b33245714bb5976e1d385e40cb00f362eae6578cae8eaf2460407491503450ed225b4ac68bca179658dc183866d16d04f5090e11c0089a0d4810882682f5c65cccb68eb4⟩,
⟨3953,0x1b2307883901920b704c822c0d206102880c005201f00e8044010007,36,0x325a63c09d20cec1e6c572467f08762eae6574ba4088c13aa1aac34e06a80722667412782210ed258dcbd70f690d40211cbfc99730cda2da09ea121c32da34e824f8ed0⟩,
⟨1185,0xd9183c41c80d805b82c413208b03480a403a011,40,0x17e239a401282ad09ae03f404a015000003dc4703194c329c12841a2995f32b63e6080e92d02c6e0c1c1a9044d2f5c5f887b486a0108e5fe4cb9896d042209a03368b6827a84870cb68ed0⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨1185,0x6c8c1e20e406c02dc16209904581a405201d,64,0x238e4c9c99d94b32ef85be872e07cb2dbc56a0b1396242d200a84c91193d32625d203c7992e325864acccd8e7b2b8a5dacae48e9c2f203b3c79b175732bc3abc918194e329810c82508eb4245456345e592d02c6e0c1c8e0044d06a45f887b486a0108e5fe4cb9896d042209a03368b6827a84870cb68ed0⟩,
⟨1185,0x36460f1072036016e0b104c822c05201d,30,0x2f906040d5622307838e6e1cd208e811c00000f1a1e3c0a80793057e0ab82508847068a2da09ea121c12da0c1c1a902682fc465cccb68ed0⟩,
⟨1185,0x1b2307883901b00b7058826411601d,59,0x348c47e15a82e905b381490f362dbc5710ca09923326464b4c7918ef31e04a40b3996db196e33f824e849f1a743818ca61790329c5d5cb52995e32ba104c407080f09425eb8cb9996d203a48a49151228241e48b4ca38b6812da5634968163727a8487018391c0089a0d481088268⟩,
⟨3953,0xdebeea81e20e406c034019e0c905b822c06002900f8074022008,32,0x2b6c2214c9682ae31e05d203c7929013aa39e8b3996db08905a9c767175832c6483c91699472c6e6588caf995b1f3040744238b6827a84870bf10ed0⟩,
⟨5572,0x21d07903b81c80d0067832411604e,6,0xb398cf32e9e63b8907922d⟩,
⟨5580,0x7c02000ff078839c1a00cf066832416e08b,17,0x15a8328264c8c7918ef2d9c4a40b6f16732d4248a8907922d328e4f5090e16dd⟩,
⟨1663,0x1bd707883901b00b7058826411601d,55,0x19fccc4174819d863bcbaa17502b98647cae216dd1ed23dc465b0cfd093a127c69d06a01c0c5fe4bd7096d2b1a0c1c33682110d7609a0bc5995f32b63e6080e8847101e48a89149228238011341a90b6808646530ca7123032ba6580cb284a125a058dc9ea121c⟩,
⟨3953,0x359010007f83c81e20e707203401920b704581840a2011,11,0x647cae615c4196c33f424e849f32b63e6080e976b⟩,
⟨3953,0x1fe0f107203601a00b7058826411601d,81,0x16ee264e56b4bbe173923785b78b3f11c72c4e5890ad409c404726488a59193d3262631c000192e325864acc98003a27481f2c5f8888505420ab8bef17aa2f5238187b8834512da56345e58307042209a0bc5884716d010c8ca6194e24604b40b1b93d424385a9c3c78e7a1d9c658ccb1080f32ba6580cb284a1245448a491411c0089a0d48ae4976b2eb065cc33f995f32b63e6080e8ed0⟩,
⟨6534,0x35900f10688324116070033018406002900f8074022008,15,0x666435906722e9033f465b16902d1a5a2c9ea121c32b63e6080e8c7c⟩,
⟨1185,0x7883901b00b7058826411601d,61,0x192b2b885b6c9d20cfd2b90127c4428e06055c5eacbef17f62fea1a807b40f71330c1e3c73d0e9c1d9c5d60cb199730cfe10c8ca60847329c203c918195d32c05e2ccb284a1245248a8914196a32c4657ccad8f98203a25b49681637060e19b45b413d42438470022683521c9408441340ed0⟩,
⟨1663,0x1fc0e504581c80cc06101e00e006001f,18,0x7b486a032c65fcc7670e631d1c2da09ea121c32c4657ccad8f98203a3a28baf8ed0⟩,
⟨3953,0xdd583f80c204101e00e006001f,4,0xd405fe47b49973⟩,
⟨6534,0x1fc08b03f819c0c203c01800a403e008,23,0x1ab47498e95057e1f10bef186b2fea5fcc35786b80d402ea8cb5196232be656c7cc101d108e2da09ea121c⟩,
⟨532,0x34dc0fe07883941b00b104c822c0e401d,51,0x4c47502141a600000ba4078d02a027541568e0608905fe4bf117ae1ed0661833f834532d46588ac68bc4060e10c8ca6194e24604b40b1b99631ee2211c407922a245248a08e0044d06a409a0108866d12da2da09ea121c32be656c7cc101d⟩,
⟨532,0x1a6e07f03c41ca0d8058826411601d,22,0x78782141ee2211c4079229245448a0caf995b1f3040744b6866d16d04f5090e11c0089a0d481088268⟩,
⟨532,0x7f03c41b00b7058826411601d,46,0x651968b31d264b0b66165a2b8a32dc79b198a08262a7027819862f903dc47b4997332da6594cb00e6e32ba085080e920e245a1da44b6958d25a058dc183866d16d04f5090e11c006a408441340e8a2d3e12842268ed0⟩,
⟨1663,0x3fc1e20e506482c413208b03080a003e01d,45,0x192331d85b7865196dd2d98596867f0cb7093e34e81c9025d049e5eb81109973000065b4cc9196532c06574209880f203a48a49151228068a4838916876912da56349681637060e19b45b413d4243847001a9169f⟩,
⟨4647,0xd3783c41b00b7058826411601d,52,0x782089434e0894157265383020e93329812d415f84320ce808e89138d51000012ec3c6815009da0ab4bf117c832e665b4cb299601cdc657491503450ed225b4ac692d02c6e0c1c1a9066d1d14211c33f8214094209a0108844d16d04f5090e0ed0⟩,
⟨6534,0x353a10007f83c41ca0d0064822c09c04c,12,0x31d2648065196de2d985968b6e8cb719fc4838916969f⟩,
⟨658,0x1bab078836019a0b7058826411601d,58,0x4e1967f26ce3e5052e16dd05245b78af2964f1f1e648cc9698df31b262d4c6398ec31d463a0c768ca32d98596880e9229241c48b4ac68bc917962da08e0175f2eca5a7c250844d042834e824e8e062f5c65cc134030706a425b4108843232986538918122725a058dc9ea121c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨658,0xdd583c41b00b7058826411601d,45,0x88c0d561a70cce82210f1a000015699921cde32d8149049d1c0c5f88bd71973068a1da4cad8f98203a25b418383520cda3a28423867f042812841340211089a2da0219194c329c48c091392d02c6e4f5090e0ed0⟩,
⟨6536,0xcbb0240116072032018409a030014807c03a008,14,0x15584ed1c0c661c24e86720ed219b44238b6827a848702190ed0⟩,
⟨532,0x3c41b00b7058826411601d,66,0x1e51818093e0f4c35917dc19fa0910b6e8edc11023cd460696de2bca593cc91992d31be63b0c7518e819465b30b2d168b196c662076719651e1e658ccb6829208646530ca71230244e19fc10a169f1d1412841a2920e245a6588caf995b1f3040744b6958d17922da0968163727a848701838352089a08441340ed0⟩,
⟨658,0x1bd6dd504441e20e807083601a00cd058822c0c203c01b80a403e008,38,0xc9695e531d463a07b4088519541a8016016ce2d925fdcbef06d62f585ea8907122d0ed265a8cb1096d2b1a2f24b1b8ce11d9c658ccaf995b1f30407442386a816d04f5090e0ed0⟩,
⟨658,0xdd503c41b00cd058826411601d,61,0x1978066039d4cba086a2fec664c77d02c00cb866546980d261a523818149194c0890106c423994e1396203c918195d32c05a9c76719651e1e658ccb69229245448a01a2996232be656c7cc101d12da4b40b1b83070cda2da063e11c006a4392810882682d205d20ad1821427a848702268ed0⟩,
⟨1185,0x33fa0b604580fc06c01f,9,0xab911761aac34e122924542da09ea121c⟩,
⟨1663,0x6f5c16c0a804581840a203000f8074022008,32,0x13a22ae43ea8604108e0ed836884a111440e4412782210000197005d0d301a4c34a49151228068a1da43368b682e90568c9ea121c2f5c5f20be797f9⟩,
⟨1663,0x37ae0b6054022c0c203000f8074022008,9,0x442025012e82560cfe0d143b497ae⟩,
⟨4647,0xdebe7441e20b1045818405201f00e803c010005,33,0x620096a2ae40c386741128026c6a883e01cd223dc25d82a1055a03f40a8122a0ed258dc4b6866d2f905f884238b6827a84870786196532c065749180ed0⟩,
⟨550,0x6f5f3a20ff07883401920b1045818409802900f807401e008,23,0x39ec3c79986054208981138000244e0d144b6958d2fc4211c5b413d424383b3ccaf196532c065749180ed0⟩,
⟨4647,0x34de14e09403fc1e20d006482c4116064030814009802900f8038010007,23,0x3a4c1e502bf04861ac868e023a330c39b873d994712da56344238b6827a84870767995e32ca6580cae8ed0⟩,
⟨4647,0x19d10a704a01fe0f106482d816208b030814009802900f8038010007,23,0x22a855c88a1117622f011c823805421e3c9139229245448a04b696902e90568c4238b6827a84870caa1230⟩,
⟨6520,0x6f5f4de0ff07883a01c20d8058822c0c202900f8074010005,35,0x64f4b12192b2df65db8af30d6b1e6c5dac6a888761d1e12eccc802ad01fa05404b6958d17922f2cb1b866d2f905f884238b6827a84870767995e32ca6580cae8ed0⟩,
⟨550,0x3c41b00cd058826411601d,43,0x128432e199d1a60489c0001978044c5a9491819541ee26538423994c082610c833f981d2ff25f88cb9829219c240741a2896d25a058dc183866d16d047001a9021104d05a40ba415a304284f5090e044d⟩,
⟨658,0x674428012808f02d811606101b00c005201f00e8038010007,23,0x22844e8878d15720a843020232076c0ed06f086d1094248a891407690cda5d20ad1884716d04f5090e1954⟩,
⟨658,0x33a2140094047816c08b03080c005201f00e8038010007,12,0x7683784118065c0d500a483b48b682e90568c9ea121c⟩,
⟨658,0x6eac1e20d8058826411601d,50,0x45e0510114239b83c6878f0f260afc1508224044a089c149000032f05a949180f71329c211cca60413086419fcbfc97ef2fc45f3ccb9901d245248a01a2896d25a058dc183866d16d047002268352042209a0ba415a304284f5090e0ed0⟩,
⟨532,0x1e20d8058826411601d,50,0x283023904605fa400017a801fa13b87031987093a6530354041b108e65384e5880f246019c8cae8cb632c06594cb68292044c08501341229245448a01a2876932b63e6080e896d25a058dc183866d16d04f5090e0c7c238011341a90211⟩,
⟨550,0xdbeed382500f807903c011607201800a4022008,13,0x24410e03cd01a28b6827a84870cb1195f32b63e6080e8ed0⟩,
⟨529,0xd8058826411601d,53,0x6c62bca272c9d716a80ca40898219194c329c203c918195d1d7e6580bf1192d1e1c5e2ccb29973318262f8c5e0ef11de03b089cc82141c9408448e0044d245248a8914076932c4657ccad8f98203a25b4ac68bc916d04b40b1b93d424380c1c1a90ed0⟩,
⟨532,0x6bdb5920d6,2,0x6c88d75⟩,
⟨550,0x6ea80e400b,2,0x1a18342⟩,
⟨616,0xd1f029c05c028,2,0x7cb87d8⟩,
⟨658,0xdd56b240ca054,2,0x6c88d47⟩,
⟨834,0xd6481f40c205d,2,0x6c88d6c⟩,
⟨1101,0xd3700f405a01e,2,0x4558681⟩,
⟨1663,0xd3603000e2031,2,0xcaa8967⟩,
⟨1665,0x11603b41500a5,2,0xa4d1493⟩,
⟨2008,0xd20836c180040,2,0x5b40b62⟩,
⟨2407,0x19e05f027c12c08b,2,0x9119216⟩,
⟨2914,0x19e070027c13208b,2,0x9119219⟩,
⟨495,0x11602380d8030017,2,0x11a01ef⟩,
⟨3399,0x19c07e838413a08b,2,0xa0c1221⟩,
⟨2883,0x1a6e07e82f413c040,2,0x5b40b43⟩,
⟨3436,0x24a0cd036817a09b,2,0xb1b93ef⟩,
⟨1881,0xc004c02400c2021,2,0xb1b8759⟩,
⟨2404,0x197706002a00e2031,2,0xb1b8964⟩,
⟨1884,0xc005d82400c2021,2,0xb1b875c⟩,
⟨3002,0x1bab12502fc102079,2,0x5b40bba⟩,
⟨2026,0x1a6e07882c4080028,2,0x5b407ea⟩,
⟨3445,0x19d1054022c0f2069,2,0x9180eaf⟩,
⟨488,0x12603480a004e00f,2,0x11381e8⟩,
⟨1515,0x1ac703980f807601a,2,0x4c385eb⟩,
⟨3759,0x23107e838413a086,2,0xa0c0f8d⟩,
⟨194,0x34d811c060017003c011,2,0xd00c2⟩,
⟨1273,0x34d80f30208080032016,2,0x2df04f9⟩,
⟨3981,0x33c0be05b827c13208b,2,0x9119218⟩,
⟨4630,0x3220f205f027c13a08b,2,0xa04921e⟩,
⟨2146,0x337608003c81840b4029,2,0xca90862⟩,
⟨2145,0x337607903881840b4029,2,0xca90861⟩,
⟨4632,0x1c20db05f027c13a08b,2,0xa04921d⟩,
⟨2019,0x33760c1058828413e028,2,0x3f307e3⟩,
⟨3663,0x37adb2107e03e0102061,2,0xcb50e4f⟩,
⟨4633,0x3fa10007c83981b00a9,2,0xa7814ed⟩,
⟨223,0x37ae07d03880b4022005,2,0x45680df⟩,
⟨136,0x2300610248104032005,2,0x458088⟩,
⟨1053,0x37af9d0125028406e010,2,0x21a841d⟩,
⟨4637,0x3f00f907883541920c1,2,0xb4a9638⟩,
⟨4268,0x3300e1064827c132087,2,0x9c790ac⟩,
⟨1044,0x34dc24b06082c4122028,2,0x2550414⟩,
⟨1133,0x33a20a803880e8062011,2,0x23a846d⟩,
⟨4638,0x3380fd0668274132091,2,0x96492c8⟩,
⟨4641,0x3f410107f03ec1ba0ba,2,0xb9595fa⟩,
⟨3149,0x358e0e003c81680b2049,2,0x62b8c4d⟩,
⟨4647,0x3380dc060827413208c,2,0x9c4923b⟩,
⟨4667,0x4500fd06a8334192099,2,0x9d613a7⟩,
⟨4808,0x33210007c836016e0a9,2,0xa7194e2⟩,
⟨2389,0x34dc24b04801c40b6031,2,0x6e68955⟩,
⟨2736,0x337607103781b409a03a,2,0xca90ab0⟩,
⟨130,0x25006801800a4032005,2,0x458082⟩,
⟨220,0x25007903880a4022005,2,0x43d80dc⟩,
⟨129,0x25006801780a4032005,2,0x1a18081⟩,
⟨4769,0x37c0c005f82d813608f,2,0x9f592a1⟩,
⟨5031,0x3f00f907983c41820a9,2,0xa7794e9⟩,
⟨1136,0x33a20c001d00c4052011,2,0x23a0470⟩,
⟨5103,0x32210007c83a41b00a9,2,0xa7814ee⟩,
⟨2942,0x2f807d032818409a041,2,0x7440b7e⟩,
⟨1654,0x36440cc03081740ac01d,2,0x33c0676⟩,
⟨2148,0x34d814006001e40c2029,2,0xb1b8864⟩,
⟨2338,0x34d814006001e40c2030,2,0xcaa8922⟩,
⟨2713,0x34dd9d107981e4074039,2,0x54e0a99⟩,
⟨211,0x25006802080a4022005,2,0x23a00d3⟩,
⟨242,0x34dc08b0388184022005,2,0x91800f2⟩,
⟨704,0x25006801b80c0052008,2,0x41f02c0⟩,
⟨2659,0x2f007d03c81a00ae041,2,0x54e0a63⟩,
⟨2345,0x33a20c005401c4074031,2,0x4950929⟩,
⟨2201,0x334609e03f810407e02c,2,0x55f8899⟩,
⟨1392,0x337424b0608284122018,2,0x9660570⟩,
⟨2346,0x3f80fd078835419a0c1,2,0xb251639⟩,
⟨5267,0x4420e506e03601aa0a5,2,0xa5394a4⟩,
⟨2362,0x1800a804801c4080031,2,0xb1b893a⟩,
⟨145,0x37ae06c01800b403a005,2,0x4d8091⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨2066,0x34dc24b0788304162028,2,0xa6e8812⟩,
⟨3510,0x33760a804001e40c205a,2,0xca90db6⟩,
⟨3509,0x33760a803e81e40c205a,2,0xca90db5⟩,
⟨398,0x33760a8032012406e005,2,0xca9018e⟩,
⟨1899,0x337424b06d8260120021,2,0xa13876b⟩,
⟨2054,0x33a20c105d02c4122028,2,0x9770806⟩,
⟨1349,0x1c20a10488078038018,2,0x9668545⟩,
⟨1082,0x32ee24b04c0184042011,2,0x21f843a⟩,
⟨172,0x2300570208064022005,2,0x21f00ac⟩,
⟨3810,0x358e0f907482a40e4070,2,0xa898ee2⟩,
⟨2720,0x2f807d038818409a039,2,0x7240aa0⟩,
⟨5035,0x46010007c8354192099,2,0x9da93ab⟩,
⟨1443,0x23006102b8104052019,2,0x2e585a3⟩,
⟨1429,0x2300570248104040019,2,0x2e08595⟩,
⟨1042,0x34dc0b10540100050010,2,0x40a8412⟩,
⟨1396,0x337424b0708304142018,2,0x9c90574⟩,
⟨444,0x37ae07d0388194092005,2,0x62f81bc⟩,
⟨128,0x2300570148080032005,2,0x458080⟩,
⟨1489,0x34da0c803c81680b2019,2,0x79e85d1⟩,
⟨187,0x23805c0208074022005,2,0x22480bb⟩,
⟨434,0x37ae07902e0154092005,2,0x62381b2⟩,
⟨4178,0x3300e106b8264122087,2,0x9db1052⟩,
⟨4327,0x3300f506b8324132087,2,0x9d690e7⟩,
⟨4303,0x3300d70648280132087,2,0x9d690cf⟩,
⟨433,0x41a07902e0154092005,2,0x62381b1⟩,
⟨5284,0x3f80fd07d03c41c20cd,2,0xba516cb⟩,
⟨821,0x33a20c8054022c06e030,2,0x1a28335⟩,
⟨3007,0x37540f80798380102041,2,0xbc78bbf⟩,
⟨4840,0x4420fd06682b4152091,2,0x97492e8⟩,
⟨2932,0x35920f80308168092041,2,0x7880b74⟩,
⟨443,0x41207d0388194092005,2,0x62f81bb⟩,
⟨188,0x4120440148074022005,2,0xa800bc⟩,
⟨5346,0x359206101e0074022005,2,0x2251992⟩,
⟨179,0x6f5f4d82670540104032011,2,0xd00b3⟩,
⟨294,0x69b025004101b80bc052019,2,0xd0126⟩,
⟨5353,0x69b347c1fd07983c41920a9,2,0xb0494f2⟩,
⟨184,0x69b0238041018807c03a011,2,0xd00b8⟩,
⟨2039,0x69b03500b70580290110028,2,0x7cc07f7⟩,
⟨1080,0x46011605801c0064028011,2,0x3b48438⟩,
⟨4236,0x4001f20e806a8280132087,2,0x99d908c⟩,
⟨4727,0x38419a0b0052827412208e,2,0x96c9277⟩,
⟨2530,0x6c8c0fe07d03901c4076037,2,0x55d89e2⟩,
⟨4631,0x8741c20be05b027c13008b,2,0x9119217⟩,
⟨440,0x69bc19807d0388184092005,2,0x72401b8⟩,
⟨3308,0x7381fe0f1070833c11604e,2,0xb6a0cec⟩,
⟨376,0x69bc4940d903c819c052005,2,0x4340178⟩,
⟨4801,0x6601c20c905c0264128091,2,0x96692c1⟩,
⟨4068,0x68f83500c105e82c0152088,2,0x7cb8fe4⟩,
⟨334,0x8240fa0710328124048005,2,0x62f814e⟩,
⟨4139,0x68f83500b805802a412208f,2,0x7cb902b⟩,
⟨2968,0x69b04ce0e106082840b2041,2,0xcaa8b98⟩,
⟨5357,0x3fc1f20f107383601a00b0,2,0xbb4956d⟩,
⟨675,0x4a00ca04901c00a404c008,2,0x3c782a3⟩,
⟨208,0x6f5c0ca03801680a4022005,2,0x23700d0⟩,
⟨778,0x6f5c076037010007c03a011,2,0x1a2030a⟩,
⟨5146,0x4001fa0fa06c035418809d,2,0xa11141a⟩,
⟨4039,0x3d416e0b00548280132087,2,0x8060fc7⟩,
⟨2958,0x6c8c2f007903881bc0b0041,2,0x5d78b8e⟩,
⟨4323,0x7201d00e10678324132087,2,0x9d910e3⟩,
⟨2809,0x5f80fe076038818409e03e,2,0x7248af9⟩,
⟨2573,0x5f80fe0710338178082037,2,0x5d88a0d⟩,
⟨4325,0x8741ec0de06b8324132087,2,0x9d690e5⟩,
⟨887,0x6f5c0e206502080c005a00c,2,0x3c80377⟩,
⟨4052,0x8c41d00d805b82a4132087,2,0x8060fd4⟩,
⟨4051,0x8941d00d805b82a4132087,2,0x8060fd3⟩,
⟨4281,0x7041b00b00548280132087,2,0x9ce10b9⟩,
⟨4037,0x2f416e0b00548280132087,2,0x8060fc5⟩,
⟨4123,0x6441e40c905c02c0152087,2,0x80e901b⟩,
⟨5107,0x7781fc0e006f833817e09b,2,0x9fd93f3⟩,
⟨2529,0x6f5c10007d03c816c076037,2,0x55d89e1⟩,
⟨4802,0x6701c20cd05e0274128091,2,0x96c92c2⟩,
⟨2940,0x5f00fa074038817009a041,2,0x5d80b7c⟩,
⟨4826,0x8b01d80b0056829013a091,2,0xa0a12da⟩,
⟨1099,0x6f5c0d8030016809003a011,2,0x335044b⟩,
⟨5034,0x8c01e80e506e0354192099,2,0x9d613aa⟩,
⟨5108,0x7781fc0e006f835817e09b,2,0x9fd93f4⟩,
⟨2886,0x3f41f20db06082a4140040,2,0x5b40b46⟩,
⟨4049,0x8c41b00b705802a4132087,2,0x8060fd1⟩,
⟨4658,0x6401820a904c824411c08c,2,0x9661232⟩,
⟨1054,0x36c1800b10548100074010,2,0x5b4041e⟩,
⟨2475,0x69b01e60b00548280132036,2,0x7cc09ab⟩,
⟨3537,0x67404cc07f03d01840be05d,2,0x6ea0dd1⟩,
⟨2305,0x5c01000710328134092030,2,0x62f8901⟩,
⟨615,0x50411606802800c0052011,2,0x1788267⟩,
⟨2572,0x5f80fe071033816c082037,2,0x5d88a0c⟩,
⟨809,0x4a00ce04902380e005200a,2,0x4280329⟩,
⟨786,0x6f5c0b8058020807403200a,2,0x2d90312⟩,
⟨2325,0x5c00fe079038819c0a0030,2,0x74a0915⟩,
⟨808,0x4a00e204902080dc05200a,2,0x42b8328⟩,
⟨581,0x4a00d004101b80a402200a,2,0x1708245⟩,
⟨1410,0x6b2423006102e80dc03a019,2,0x2c20582⟩,
⟨2261,0x5f80fe07a038817808202f,2,0x5d888d5⟩,
⟨2928,0x6c8c1f80790390160092041,2,0xcb68b70⟩,
⟨2617,0x6eac2020f106081e40d0037,2,0x7b70a39⟩,
⟨335,0x6f5c0e8071034019409a005,2,0xab014f⟩,
⟨2557,0x6b241f80790308160082037,2,0xcb289fd⟩,
⟨2661,0x5e00f207603a01a00c2041,2,0x54e0a65⟩,
⟨1742,0x6c8c49410107c80dc060020,2,0xcb686ce⟩,
⟨4652,0x3fc1fa0f6070836c17c08b,2,0xba7122c⟩,
⟨2934,0x6b241f808003c8168092041,2,0x7880b76⟩,
⟨86,0x6c8028204902080c0052005,2,0x3b8056⟩,
⟨2668,0x6d335e417804001e4092038,2,0x63c0a6c⟩,
⟨5024,0x6a42000f907903a01b4099,2,0x9d113a0⟩,
⟨4007,0x9281f20e70648264122087,2,0x8db0fa7⟩,
⟨1387,0x69b01b00c105b82a4122018,2,0x7cc056b⟩,
⟨2941,0x5f00fa079038817009a041,2,0x5dc0b7d⟩,
⟨4949,0x8741e60be05c02dc14c096,2,0xb971355⟩,
⟨4908,0x8841e80e106a8334192094,2,0xb4a132c⟩,
⟨4911,0x8841fa0e506c035419a094,2,0xb83932f⟩,
⟨5358,0x8941fa0f107403941880a9,2,0xbb394f4⟩,
⟨1162,0x3001740a80388100062011,2,0xb1b848a⟩,
⟨1179,0x99849607f03e81840a2011,2,0x24e849b⟩,
⟨124,0x4600b00380100064022005,2,0x45807c⟩,
⟨4910,0x8841ca0e106c035419a094,2,0xb82132e⟩,
⟨1908,0x7002000c105f02dc160021,2,0xad30774⟩,
⟨2402,0x92c1c20c105402840e2031,2,0xa358962⟩,
⟨2885,0x92c3fa10006082f01520a0,2,0x5e90b45⟩,
⟨575,0x92c25006702480c0052007,2,0x428023f⟩,
⟨5137,0x8841fa0cd05802b414809d,2,0xa9f1411⟩,
⟨4196,0x30417a0b70548280122087,2,0x9771064⟩,
⟨127,0x4600b002900c8058014005,2,0x2d1007f⟩,
⟨3753,0x6eab58fa9c06401e40e2069,2,0x79e8ea9⟩,
⟨4843,0x69b03500e805d02c0152091,2,0xa7892eb⟩,
⟨4406,0x7201d00e106a8334192087,2,0xb4a1136⟩,
⟨5362,0x3fc1fa0f9070836c1820b7,2,0xb9515b8⟩,
⟨2011,0x69b01d00d805f026406c028,2,0x7cc07db⟩,
⟨52,0x6f5c09a0490120050022005,2,0x388034⟩,
⟨3456,0x5f80fe07a03c81b80c2057,2,0x7260d80⟩,
⟨3572,0x6eab58e0da06c83580f0060,2,0xcb68df4⟩,
⟨2873,0x674046210006082e0122040,2,0x5b40b39⟩,
⟨2443,0x67f41740b605701fc08203f,2,0x4f8098b⟩,
⟨297,0x4600b005701b80a4032005,2,0x2d10129⟩,
⟨4053,0x8c41d00d806382a4132087,2,0x8088fd5⟩,
⟨89,0x4a00ce04901b80a4010005,2,0x41f0059⟩,
⟨4739,0x6781fe0e1060827c12c08e,2,0xa1a9283⟩,
⟨4583,0x8b41bc0db05f02ec14009f,2,0x91511e7⟩,
⟨4162,0x36018c0a604f8264122087,2,0x9651042⟩,
⟨333,0x6f5c0fa06c0340194092005,2,0xab014d⟩,
⟨125,0x4600f20580100064022005,2,0x45807d⟩,
⟨51,0x82409a0490120050022005,2,0x388033⟩,
⟨4316,0x6b243500e805802a4132087,2,0x9ce10dc⟩,
⟨4482,0x6c8049619807c8280132088,2,0x9d11182⟩,
⟨5364,0x8c02000f907403601ae0b8,2,0xb8b15d9⟩,
⟨4163,0x3dc1ce0d804f8264122087,2,0x9651043⟩,
⟨5485,0x8842000fd07283601aa0cd,2,0xb6216c2⟩,
⟨84,0x4a00f20490148098010005,2,0x4240054⟩,
⟨5038,0x8c02000fd07c83c8192099,2,0x9d993ae⟩,
⟨4172,0x8941f20d70500264122087,2,0x9db904c⟩,
⟨4215,0x3e41e20d506482a4122087,2,0x9781077⟩,
⟨5069,0x8c41fe0fd05e02ec16e09a,2,0xad593cd⟩,
⟨4165,0x9282000e004f8264122087,2,0xb1b9045⟩,
⟨317,0x6f5c0f206102a812403a005,2,0x6af813d⟩,
⟨5258,0x8841e80f107283341920a4,2,0xb4f948a⟩,
⟨217,0x6d3825007102080a4022005,2,0x25580d9⟩,
⟨4169,0x3841920c70580264122087,2,0x9669049⟩,
⟨4026,0x7201d00d80678324122087,2,0x8040fba⟩,
⟨4193,0x6401e20e1054827c122087,2,0x9781061⟩,
⟨690,0x4640ea06902080c0052008,2,0x3cc82b2⟩,
⟨1562,0x6b241c008002f014004001b,2,0x720861a⟩,
⟨4682,0x8841e20e506082f015a08c,2,0xa4c924a⟩,
⟨1406,0x674023c09e02f00dc034019,2,0x2f2057e⟩,
⟨314,0x6f5c0d8030016809003a005,2,0x335013a⟩,
⟨696,0x8500f207501b80a4048008,2,0x78282b8⟩,
⟨5560,0x4a00d003801680a402200a,2,0x237198b⟩,
⟨5593,0x4700c204d01e0074028011,2,0x225198a⟩,
⟨1618,0x6b1c36210007c83601920b7,2,0xad38652⟩,
⟨1069,0xce8092c3200e106682c0110010,2,0x21b042d⟩,
⟨4265,0xe083fc1b00b7050027c132087,2,0x9ce90a9⟩,
⟨2990,0xda76c842820fc03c81d80e2041,2,0xcb50bae⟩,
⟨4181,0x12502e816e0a904f8270122087,2,0xb1b9055⟩,
⟨4222,0xd1f03e41ec0f40740360152091,2,0x7cb907e⟩,
⟨53,0xd36044008203f00f806c022008,2,0xd0035⟩,
⟨226,0xce804601c20c105080e006e005,2,0x21b00e2⟩,
⟨324,0xd36092c2200900308124060020,2,0xd0144⟩,
⟨197,0xd3604400c204901d00c003e011,2,0xd00c5⟩,
⟨1445,0xbc04a01000790338124052019,2,0x2e205a5⟩,
⟨1427,0xcd10460116058024810406e019,2,0x3b48593⟩,
⟨5584,0x11803e41ec0f407903681920b8,2,0xb5415d0⟩,
⟨5133,0xfe06702000fd06a82b414009d,2,0xb83940d⟩,
⟨1796,0xb0038010006102d813c09a020,2,0x65d8704⟩,
⟨4817,0xe004001e20c105f02f0132091,2,0x9d092d1⟩,
⟨4605,0xda869bc3f20c906082e815208a,2,0xa7791fd⟩,
⟨4366,0xd3606a01e40e806482dc1600a9,2,0x7cc110e⟩,
⟨5333,0xf883e41ce0e106c03041600a9,2,0xa8794d5⟩,
⟨5337,0xfc06a02000f9077839c1600a9,2,0xbb414d9⟩,
⟨436,0xdebebdb59207d0308160092005,2,0x10a01b4⟩,
⟨1049,0x12583041620a901d00b8058010,2,0x4468419⟩,
⟨383,0x4001f40e20650280124060005,2,0x62f817f⟩,
⟨4050,0xd406601d00d805b82a4132087,2,0x8060fd2⟩,
⟨785,0xce809282300a104c016002800a,2,0xca70311⟩,
⟨4505,0xfc839c1b00d006482c0152088,2,0xa7c9199⟩,
⟨1794,0xd7b6b241c008002f0140092020,2,0x7208702⟩,
⟨521,0x114831816e0a904c823810e006,2,0x8060209⟩,
⟨3978,0x8003041780b7058027c132086,2,0x9c70f8a⟩,
⟨4524,0xd6487201d00d80678334192088,2,0xb4491ac⟩,
⟨779,0xdeb81a00a004101800a4040011,2,0x19d830b⟩,
⟨2478,0xd3606d817c0bb05c0298132036,2,0x7cc09ae⟩,
⟨4059,0xd3606a01d00ba05802a4110087,2,0xa788fdb⟩,
⟨4045,0xce8092c3300d80608264110087,2,0x9c98fcd⟩,
⟨5355,0xd6487e02000f907403681b00a9,2,0xa7814eb⟩,
⟨348,0xce884a01f007101b80bc052005,2,0x411815c⟩,
⟨2456,0xd1f06641d00b1054826410e036,2,0x8060998⟩,
⟨450,0x4001e40e206e032814009a005,2,0x73f81c2⟩,
⟨4282,0xd406601d00b00548280132087,2,0x9ce10ba⟩,
⟨4041,0xd406601b00b00548280132087,2,0x8060fc9⟩,
⟨1691,0x133092c2fc07f039813005e01f,2,0x34e869b⟩,
⟨4468,0x11883a01b00a9053026412c088,2,0x9ce1174⟩,
⟨2457,0x74036017c0b7054826410e036,2,0x8060999⟩,
⟨4100,0xcc83e41ea0e806c0324110087,2,0xbc39004⟩,
⟨4038,0xcc830416e0b00548280132087,2,0x8060fc6⟩,
⟨4005,0xcc83c81b00cf0648258122087,2,0x8040fa5⟩,
⟨4312,0x8003e41920b705802a4132087,2,0x9d110d8⟩,
⟨4066,0xd406641f20f205802a4110087,2,0xa780fe2⟩,
⟨4490,0x11604001820b705782a4140088,2,0xa69118a⟩,
⟨4060,0xcc84001f20d805802a4110087,2,0xa780fdc⟩,
⟨1737,0xd3767442800c004000dc060020,2,0x5b206c9⟩,
⟨2040,0xd3603a01c20d80648280122028,2,0x7cc07f8⟩,
⟨1679,0xce808a01b60bb05b828012c01e,2,0xc53868f⟩,
⟨1634,0xd37838010005a028012403e01d,2,0x71f8662⟩,
⟨614,0xd36092c2200500208080022008,2,0xcaa8266⟩,
⟨41,0x10481700b00550220030010005,2,0x800029⟩,
⟨42,0x10681700b00550220030010005,2,0x80002a⟩,
⟨385,0x4001f40e20650308124060005,2,0x62f8181⟩,
⟨2911,0x7e83e41d00d806082f8160040,2,0xb0e0b5f⟩,
⟨1643,0xd3606781c20d7048810005c01d,2,0x7cc066b⟩,
⟨1415,0x125850008203c01800bc03e019,2,0x2c40587⟩,
⟨4310,0xdb03d817c0b70590298132087,2,0x9ce90d6⟩,
⟨4244,0xdb03d817c0b705902a412c087,2,0xa719094⟩,
⟨2813,0xdd584041f20c103b01840b603e,2,0x7b70afd⟩,
⟨2024,0xd9069b016c0a904e8264080028,2,0x5b407e8⟩,
⟨5381,0xd9188c02000f907903681b00a9,2,0xa8c1505⟩,
⟨4451,0xd6484001f20e106482c0152091,2,0x8dd1163⟩,
⟨4378,0x7c83681b00d006482c0152087,2,0xa7f911a⟩,
⟨5245,0xd484001fa0f407403941aa0ad,2,0xa4c947d⟩,
⟨4099,0xd483d41d00d806b8324110087,2,0xbc39003⟩,
⟨5548,0xe083f41f20f107403701780b7,2,0xbc215ac⟩,
⟨2296,0xcdd092c2800bb04c020008203c,2,0x4a688f8⟩,
⟨5626,0xd6487f81fe0fa07c83c41c80de,2,0xbc2973c⟩,
⟨1362,0xd3702a41300900388100062018,2,0x5b40552⟩,
⟨138,0xcd1046013009002b80e0040005,2,0x45808a⟩,
⟨126,0xd64e9bb3a20b601d00a4022005,2,0x45807e⟩,
⟨3252,0xe603c41ca0dc066832819204c,2,0xb458cb4⟩,
⟨1880,0xd37892c1b609e04c02400c2021,2,0xa138758⟩,
⟨2584,0xcdd88c41f20e807282c0092037,2,0xca90a18⟩,
⟨4363,0xe084001f20f205b82c0152087,2,0xad3910b⟩,
⟨3994,0x11883a01b00a90500264114088,2,0x7bd8f9a⟩,
⟨4197,0xc884001820b70548280122087,2,0x9771065⟩,
⟨4118,0x11086a01820bf05b82a412208a,2,0x7bb9016⟩,
⟨5549,0x7f83f41f20e806d830417c0b7,2,0xb2615ad⟩,
⟨2014,0xd3608941e40f106082e806c028,2,0x40d07de⟩,
⟨5473,0x7e83c41d00d506803341820b0,2,0xb251561⟩,
⟨2909,0xce808901e20e106082e0160040,2,0x5b40b5d⟩,
⟨363,0xce8046013005802b8104052005,2,0x423816b⟩,
⟨652,0x8c01e40d005701b80a4032008,2,0x2e6028c⟩,
⟨299,0xdeb82000f206802b80a4032005,2,0x2e6012b⟩,
⟨1456,0xce8092823005802b8124070019,2,0x2f205b0⟩,
⟨83,0xd36092c2200900388184040008,2,0xd0053⟩,
⟨1777,0xdd585002020f9078810406e020,2,0xb2486f1⟩,
⟨289,0xdeb81a00ae0500248080032005,2,0x2e08121⟩,
⟨4331,0x7f836c1780bb05b828013e087,2,0xad590eb⟩,
⟨1424,0xce8092c28008003f8104060019,2,0x2cd8590⟩,
⟨1202,0xce804a418004901c00a4032014,2,0xb1b84b2⟩,
⟨135,0xd3604a015006802080e8032005,2,0x458087⟩,
⟨60,0x36014008202d0100044010005,2,0x23c803c⟩,
⟨4396,0x8003e41d00e106b833c16e087,2,0xb87112c⟩,
⟨1216,0xd6483681b209902a811003a014,2,0x6d904c0⟩,
⟨4674,0xf084001fa0ec06e028013a08c,2,0xa0c1242⟩,
⟨5356,0x118088443a10007c83681b00a9,2,0xa7814ec⟩,
⟨2843,0xd6484001820b004e82640c0040,2,0x9c48b1b⟩,
⟨4159,0x12504001820b704e8264122087,2,0x9c4903f⟩,
⟨4283,0x11283c81e20b00548280132087,2,0x9ce10bb⟩,
⟨651,0xdebe74049608002080c0032008,2,0x2cd828b⟩,
⟨4269,0x12504001e20e0054827c132087,2,0xb1b90ad⟩,
⟨4326,0x7c83d41e40e806b8324132087,2,0x9d690e6⟩,
⟨312,0xdeb81d00c205802a810403a005,2,0x3340138⟩,
⟨3997,0xf883a01740b805802a4110087,2,0x80e8f9d⟩,
⟨4280,0xd4066017a0b00548280132087,2,0xaf790b8⟩,
⟨1045,0xdd569b01f20e106d0264050010,2,0x9e08415⟩,
⟨4091,0x11803e41e40da0680324110087,2,0xb4c8ffb⟩,
⟨1789,0xdd509281e00e00648180082020,2,0xcb686fd⟩,
⟨4827,0x8003f41e20e806682b413a091,2,0x97912db⟩,
⟨460,0xdd5092c1e00da04c01c00ae005,2,0x6c281cc⟩,
⟨4362,0xe083fc1d00be05b82c0152087,2,0xa71910a⟩,
⟨1449,0xd9084642020f1060818406e019,2,0x2d505a9⟩,
⟨4063,0xc884001f20e805802a4110087,2,0xa780fdf⟩,
⟨1647,0x10481f40e406c033018408201d,2,0x5d4866f⟩,
⟨974,0xa703380dc06102d813c09a00e,2,0x65d83ce⟩,
⟨4474,0x13388c41d00d80548280132088,2,0x9ce117a⟩,
⟨3834,0xda704a011603701780a403e011,2,0x2378efa⟩,
⟨5688,0xd6488c02000ff07c83c41b00b8,2,0xc981980⟩,
⟨4015,0x1a3e11883681a00b0050026c122088,2,0x7cb8faf⟩,
⟨65,0x1a6c106030414205002080e8022008,2,0xd0041⟩,
⟨59,0x1a6c0880140074030010007c022008,2,0xd003b⟩,
⟨2869,0x1a6c0fc84001b40ba05c0280122040,2,0x5b00b35⟩,
⟨2746,0x1b22d6389282020e1038016407c03b,2,0x55d8aba⟩,
⟨1319,0x19d0125850010004101c00c0040017,2,0xca70527⟩,
⟨1015,0x19a207883401820bc0458070030010,2,0x20483f7⟩,
⟨3621,0x1ac90f004001b00d4068028013e060,2,0x7208e25⟩,
⟨4164,0x24a08002e816e0b004f8264122087,2,0xb1b9044⟩,
⟨9,0x11c08600ec04001f00e8050020004,2,0x4550009⟩,
⟨4262,0x23107c83681920c105d026c132087,2,0x9d990a6⟩,
⟨4425,0x22405802b01520a004e026412208e,2,0x8da9149⟩,
⟨47,0x6c03401940880300168030010005,2,0x3c8002f⟩,
⟨4120,0x23107403601920b00548264114087,2,0x9ce1018⟩,
⟨4071,0x1f80d404001f20d806482dc152087,2,0x8080fe7⟩,
⟨4116,0xe807083601920b00548280122087,2,0x80e9014⟩,
⟨587,0x1b4ed9084a00e204902080c005200a,2,0x172824b⟩,
⟨80,0x1a6cce8092c22009002800c0040008,2,0xd0050⟩,
⟨4040,0x19807903681b00b00548280132087,2,0x8060fc8⟩,
⟨2931,0x1b4ed6385e00f20680308168092041,2,0xcb58b73⟩,
⟨2708,0x1b4ed6385e010007903401840b4038,2,0xcb58a94⟩,
⟨449,0x1b4ed9083f80f2071037813c09a005,2,0xcb501c1⟩,
⟨2685,0x1b4ed6385e010007903401680b0038,2,0xcb58a7d⟩,
⟨2332,0x1b4ed9085c00fe07d03881a00a0030,2,0x77b891c⟩,
⟨4384,0xf407603941b00cd06482e0152087,2,0xa7c1120⟩,
⟨4074,0x2300d403c81d00c906382e0152087,2,0x8088fea⟩,
⟨1131,0x8003881a009e03e01800bc04c011,2,0x250046b⟩,
⟨2486,0x22505f02dc1600a90530258110036,2,0xa7189b6⟩,
⟨4115,0xf206803241820a9050024411c087,2,0x80e9013⟩,
⟨3616,0x1ac90f004001c20d8068027c13a060,2,0xa048e20⟩,
⟨3916,0x1cc08083f41f60d0066832811807b,2,0xb9d8f4c⟩,
⟨4168,0x21d0c806301820bd0580264122087,2,0x9661048⟩,
⟨4564,0xf407603a01ca0c406082a412208a,2,0xa7791d4⟩,
⟨1187,0x1a6f0f804001e20e805801840a2011,2,0xcae84a3⟩,
⟨3580,0x1b22d6388c01d00da064824410e060,2,0x8040dfc⟩,
⟨3271,0x1babd916b1c2020c1030817c0ba04d,2,0x6de0cc7⟩,
⟨2147,0x1b7dda705e01f00f004581840b4029,2,0xcb58863⟩,
⟨3629,0x1ac90f004001fe0d806a0340140060,2,0x7208e2d⟩,
⟨3996,0x2210d403a01740b805802a4110087,2,0x80e8f9c⟩,
⟨2519,0x1babd3783f00f20710308104070037,2,0x5d389d7⟩,
⟨4175,0x19d008003601820be05b8264122087,2,0x968104f⟩,
⟨2855,0x1a906082f81600a004c8258110040,2,0x9d08b27⟩,
⟨4029,0xd805b82c01520a404c8250110087,2,0xa718fbd⟩,
⟨4606,0xf407883a01ca0cd062030415208a,2,0xa7791fe⟩,
⟨5008,0x22107c83dc1b20bc0590290142099,2,0xaf99390⟩,
⟨5645,0x22107e83c81e20e607083581a80bc,2,0xba5160d⟩,
⟨1474,0x1a6c12583cc1600900388160092019,2,0x2f205c2⟩,
⟨2458,0x1a6ece883a01b00be054826410e036,2,0x806099a⟩,
⟨604,0x11103280f007003001680a4018008,2,0x3c8025c⟩,
⟨2910,0x26711204001fa0f906082e0160040,2,0xbca8b5e⟩,
⟨2899,0xfd07883941b80c105d02e0140040,2,0xb250b53⟩,
⟨5540,0xff07d03e41e80e8070837817c0b7,2,0xad395a4⟩,
⟨5019,0x1ac90e406a01c20d006482c0152099,2,0xa80139b⟩,
⟨5365,0x1ac9d37892c2000f907883681920a9,2,0xb4d94f5⟩,
⟨5579,0x1ac90e083fc1f20f6078837817c0b8,2,0xbc295cb⟩,
⟨4124,0x1ac90f084001e20d005d02e0152087,2,0x80e901c⟩,
⟨3599,0xf907883a01c20db04d8264122060,2,0x9e08e0f⟩,
⟨4157,0x2240c8034019809f04e0264122087,2,0x965103d⟩,
⟨2895,0x2240e004001b40c105c02c0140040,2,0x5b40b4f⟩,
⟨1895,0x24b0e004001d00c10548244110021,2,0x9770767⟩,
⟨2995,0x1ac907c83841b60c105b82040e2041,2,0xb880bb3⟩,
⟨4902,0x10007e83c41b00d50668324178094,2,0xb839326⟩,
⟨5000,0x19d007c83c41c20da06a82e8136099,2,0x9da9388⟩,
⟨4387,0x1b7ed6487e01f20e10648304152087,2,0xa7f9123⟩,
⟨4370,0x1b7cda76c843500c905c02c0152087,2,0xa809112⟩,
⟨4475,0x2670d406601d00d80548280132088,2,0x9ce117b⟩,
⟨1831,0x1a6ece887002000ba05b82c0080021,2,0x5b20727⟩,
⟨4361,0x21d0d403fc1d00be05b82c0152087,2,0xa719109⟩,
⟨5476,0x10007e83c41d00e506e03401880b0,2,0xbb39564⟩,
⟨2505,0x21d0db03d816e0b10530294136036,2,0xa4f09c9⟩,
⟨402,0x1a6c0a404a015006702c0124088038,2,0xd0192⟩,
⟨4525,0xec07403941b80d806a8340192088,2,0xb8211ad⟩,
⟨4185,0xf106e035419a0c10580274122087,2,0x96c1059⟩,
⟨311,0xe004001840bc058026810403a005,2,0x3340137⟩,
⟨628,0x26710680c00520240100064028008,2,0x2d10274⟩,
⟨303,0x1b22d7a6b1c23005a02a0100032005,2,0x2f2012f⟩,
⟨44,0x6802b81240880380120064018005,2,0x3a802c⟩,
⟨67,0x1bd7ce8092c13007502c0110010005,2,0x27a0043⟩,
⟨4117,0x1a807903a01740b805802a4122087,2,0x80e9015⟩,
⟨4481,0x19d012586a41f20f205c0280132088,2,0xb991181⟩,
⟨4150,0x19d07883841700b004c8250122087,2,0x9669036⟩,
⟨4228,0x23007903c41ce0e10660324122087,2,0xbaf9084⟩,
⟨4076,0x1ac911803c81b40d80680324152087,2,0x8080fec⟩,
⟨4160,0x1980c803c41c20c104e8264122087,2,0x9c49040⟩,
⟨1457,0x1ac9d6385e01000790340168070019,2,0x79e85b1⟩,
⟨4183,0x24a11884001c00c104f8274122087,2,0xa049057⟩,
⟨4349,0xfd07a83a01b00c905c02a414c087,2,0xbc390fd⟩,
⟨5541,0x21d0fc04001fe0f907a03c81e20b7,2,0xad395a5⟩,
⟨1071,0x19d007e836019a0b804e8264114010,2,0x99c842f⟩,
⟨62,0x19d0125844009e0490180080022005,2,0x38803e⟩,
⟨1797,0x19d0125858010006102c013c09a020,2,0x72f8705⟩,
⟨133,0x1b2109403e00e407102080a4032005,2,0x458085⟩,
⟨4152,0x1a6c10e835c1920ba05602a412c091,2,0x7cc1038⟩,
⟨254,0x19d01258500082037018008002a005,2,0x27800fe⟩,
⟨3635,0x19907f83f41e40e106c0340140060,2,0xba70e33⟩,
⟨2660,0x1b4ed916b1c2f007903401840b4041,2,0x54e0a64⟩,
⟨692,0x11905b019c07c03701900a4048008,2,0x41f02b4⟩,
⟨5134,0x1fc0ce04001fa0dc05f82ec14009d,2,0xa0c140e⟩,
⟨3101,0x1baa11804001f20f407483040e0048,2,0xc980c1d⟩,
⟨2052,0x1a6c08003041760b7050024411e028,2,0x4050804⟩,
⟨1749,0x1b2107e03c010206102080f8070030,2,0x39486d5⟩,
⟨2077,0x19bb11883e41ec0c105f02e816e028,2,0xad3881d⟩,
⟨2272,0x7f03881a00ce05e028010406e030,2,0x5d888e0⟩,
⟨463,0x1a6f0cc03681980a004c822010e05a,2,0xb81cf⟩,
⟨3590,0x19760880240116050018007c03a008,2,0x2190e06⟩,
⟨5689,0x1a9d07883941b00d0064822c11004c,2,0xb4f9998⟩,
⟨4151,0x4940c105f82f016e09d04c8258122087,2,0x9c49037⟩,
⟨3542,0x35379a2060826412c09104401f40c205d,2,0x1a10dd6⟩,
⟨4432,0x32018c070837c1ba0d5056024411c088,2,0xa109150⟩,
⟨4006,0x2000d806082f816e0b00500264122087,2,0x8030fa6⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨55,0x37afa6c03280f006002000f8074022008,2,0xd0037⟩,
⟨3951,0x4940f206c03241700b00548280122086,2,0x8dd0f6f⟩,
⟨4166,0x334419806c02c01580a90500264122087,2,0x9ce1046⟩,
⟨134,0x3646128073039011407102080a4032005,2,0x458086⟩,
⟨2755,0x19808003e81b00b6050027813408803b,2,0x6648ac3⟩,
⟨795,0x334411004e0240116061028012406001f,2,0x1a2831b⟩,
⟨2323,0x375626607f03f01f407103401800a0030,2,0x77c8913⟩,
⟨660,0x32ec090034014008202d014808003a008,2,0x40f8294⟩,
⟨4478,0x337597712588a01e40d805c0280132088,2,0xc4a917e⟩,
⟨580,0x369c12803c81a00820300148044014008,2,0x2558244⟩,
⟨2415,0x369db2109b02a414e08703c80f806e032,2,0x880896f⟩,
⟨4008,0x4480da06802e81600a9050026c122087,2,0x8038fa8⟩,
⟨4075,0x36462300d403c81b00d006482e0152087,2,0x8080feb⟩,
⟨4080,0x3f019908003e41d00d806482e0110087,2,0xaf60ff0⟩,
⟨4412,0x3645ac7d3703841b40c904c8244116088,2,0x966913c⟩,
⟨2856,0x3645a6ed36e5dc4500c90500264110040,2,0xc4a8b28⟩,
⟨1795,0x34df9bacbb838013c09c0400140092020,2,0x71f8703⟩,
⟨132,0x25011806082dc0d004101b80a4032005,2,0x458084⟩,
⟨4084,0x35921c8070837c1b00cf0668324110087,2,0xb6c0ff4⟩,
⟨4943,0x43a0fe07b03801b00d7067031813c096,2,0xb88134f⟩,
⟨4951,0x1ec0f1074039c1c20d806b833c14c096,2,0xb3d9357⟩,
⟨396,0x33a19760708304142080038810406e005,2,0x9ca818c⟩,
⟨4488,0x1f20f106082f81780b00548298140088,2,0xa779188⟩,
⟨2518,0x2f013605b02000f2069033816007c037,2,0x4ef89d6⟩,
⟨5545,0x36461fc08003fc1fa0f707882f01760b7,2,0xbc415a9⟩,
⟨3594,0x2000f207083601920b804c8244116060,2,0x9668e0a⟩,
⟨2900,0x1fa0fa07c83c41b80c105d02e0140040,2,0xbc20b54⟩,
⟨4375,0x359222508003fc1f20f407402c0152087,2,0xa781117⟩,
⟨2461,0x359223107c83a017c0b7054822010e036,2,0xa78099d⟩,
⟨588,0x3647a6ece883c00e403a01c00dc052008,2,0x1a5824c⟩,
⟨5214,0x4961fc0e003f41f40e106e03041600a0,2,0xb23945e⟩,
⟨4506,0x4601f60d403f81ee0e806b02c0152088,2,0xbc4119a⟩,
⟨3876,0x35920ff07e83c41d00db06c02e0136078,2,0xbc30f24⟩,
⟨3980,0x43a19006d03401740b0050026c122088,2,0x7c60faa⟩,
⟨4010,0x46022911284001f20f205b82c0152087,2,0xad3910c⟩,
⟨1360,0x3374140070830414208002080dc060018,2,0x9c90550⟩,
⟨4119,0x359210007c83601920b805b8280132087,2,0x80e9017⟩,
⟨2448,0x35920f907083241820b70548228082036,2,0xa800990⟩,
⟨4364,0x4ce1c007f83e41d00e106082c0152099,2,0x9e0939a⟩,
⟨1293,0x26c0c103b01a408203701900c4052016,2,0x423850d⟩,
⟨1735,0x35920fc05b82a013c08b03c810406e030,2,0x3b486c7⟩,
⟨2333,0x369db2109483f81f808003881a00a0030,2,0xcb5091d⟩,
⟨1117,0x33a024b0b002000c205802a813c040011,2,0x72f845d⟩,
⟨1810,0x358c160068832412208003081600ae020,2,0x9828712⟩,
⟨4368,0x2000fd07883941b80bc05c02c0152087,2,0xa861110⟩,
⟨4459,0x34d9a3e11283d01820b00548290128088,2,0xb04916b⟩,
⟨2853,0x2000e106f030416e0b004f823810e040,2,0xa1a8b25⟩,
⟨152,0x33440dc06c0304140099045004401a005,2,0x9d08098⟩,
⟨4078,0x2000ff078839c1b00d006482c0110087,2,0xb508fee⟩,
⟨4171,0x4600f907903841b40c90500264122087,2,0x9df104b⟩,
⟨4561,0x2000f2064830417c0bc054828012208a,2,0xa7791d1⟩,
⟨1686,0x353a160078834419a080030816004001f,2,0xb600696⟩,
⟨4756,0x4480e106b832415a0a004d826412208f,2,0xb7f1294⟩,
⟨5018,0x4961fa08083e41ee0e106b83441920ba,2,0xb8815f9⟩,
⟨4173,0x34d80f207403801b40d806482a4132091,2,0x7cc104d⟩,
⟨1815,0x34d80e807002641200880438104050021,2,0x3b98717⟩,
⟨227,0x34d814008e030414209904000dc022005,2,0x59f80e3⟩,
⟨4174,0x34d823007903801b40d806482a4132091,2,0x7cc104e⟩,
⟨3584,0x2000ff070835c1a00a004c824410e060,2,0x9db0e00⟩,
⟨4261,0x1f20f206d03401920ba050026c132087,2,0x9d990a5⟩,
⟨3630,0x3f01e008003e41d00e106b8340140060,2,0xb870e2e⟩,
⟨3998,0x1fa0f207302dc1600ad0548230110087,2,0xa9d8f9e⟩,
⟨1452,0x3755a6c08f03c01c008f03800f806e019,2,0x77585ac⟩,
⟨4832,0x44810007883b01d00bc0568290142091,2,0x97912e0⟩,
⟨642,0x4ce20d03480f00700300148090028008,2,0x26a8282⟩,
⟨1237,0x4581ee07a03bc1d80e506703101620a4,2,0xaa8147e⟩,
⟨4397,0x369db2108003e41ca0e10668324170087,2,0xb4e112d⟩,
⟨4350,0x1e40f106d03601a00c906082a414c087,2,0xa7d10fe⟩,
⟨5246,0x1fe0fa07c83d81e40f107703781a00b0,2,0xbc2956f⟩,
⟨4686,0x46010007903841b00d4068028013e060,2,0xc86924e⟩,
⟨3611,0x780334100070836019e0cd05d0280136060,2,0x70f8e1b⟩,
⟨1034,0x69b04940ba05b82c014009c01700a003c010,2,0x7cc040a⟩,
⟨46,0x668842a0e104c02400c20380180030010005,2,0x3ad802e⟩,
⟨4153,0x7603900f807403801ac0cf0648260122087,2,0x8981039⟩,
⟨5003,0x92c3801be07f03041740b605802b813a099,2,0xa0b938b⟩,
⟨4025,0x67404cc24b0fd06402020f10608244110087,2,0x97e0fb9⟩,
⟨13,0x6f5f4dd9d006082a4142098030810403a004,2,0xca7000d⟩,
⟨609,0x6c8f4d826703280f00700300148074022008,2,0x7430261⟩,
⟨2536,0x6d4364217e0be03981c807f03e81c4076037,2,0x77b89e8⟩,
⟨701,0x6d3b64217809402000f205802480a4048008,2,0x42c02bd⟩,
⟨1062,0x6d3b4dd97606803341920a004c821809c010,2,0xcb58426⟩,
⟨323,0x66eb2ee09e04e02000c205b02080dc060005,2,0x3a30143⟩,
⟨1962,0x5f82ec07f03e81e00bc05601b00bc052027,2,0x3db87aa⟩,
⟨5210,0x92c1f20f207403841b40c105e02e81600a0,2,0xb23145a⟩,
⟨2639,0x7e03800f907a03841820bc05b82c0132037,2,0x9c90a4f⟩,
⟨4292,0x8c02000ff07c83c81b00be05b8280132087,2,0x9d110c4⟩,
⟨3030,0x6402980b0050024411c088036017009a044,2,0x8ab8bd6⟩,
⟨4028,0x6d43647af4d6387201e20e806c0324122087,2,0x8040fbc⟩,
⟨3583,0x4001c20dc068033c1820b7050027c10e060,2,0x8188dff⟩,
⟨2841,0x4001c20d8064830417c0b0048821c0c0040,2,0x9718b19⟩,
⟨4477,0x66eb2ee24b11808a01e40c905c0280132088,2,0xc4a917d⟩,
⟨846,0x6f5c1c206101f00f003e01d00b005001c00c,2,0x32d034e⟩,
⟨4986,0x88443a0f907b83641780b70590290138098,2,0xad3937a⟩,
⟨1199,0x67401820a104881840b603e01e00dc032014,2,0x3b984af⟩,
⟨4891,0x8843f810007e83c41b00d5066032013a094,2,0xb83931b⟩,
⟨415,0x6eac3f810007a0370182074034019409a005,2,0xd4819f⟩,
⟨2864,0x87438010007f83941820ba0580294114040,2,0xa4f0b30⟩,
⟨3224,0x8c01d80e806e036819a0c9062024410e04c,2,0x9818c98⟩,
⟨3589,0x4001f20e807083541a00c905c028010e060,2,0xb4a8e05⟩,
⟨2016,0x4001f20f406c030416e099048821c06e028,2,0x96607e0⟩,
⟨4620,0x8841f60f407883701b40c105f82e816e08a,2,0xc99120c⟩,
⟨5206,0x3fc1fa0f207883a01a00c105f02e01600a0,2,0xb271456⟩,
⟨2908,0x3fc1fa0f207883a01a00c105f02e0160040,2,0xb258b5c⟩,
⟨5487,0x7f83f80ff07e83e41ec0f105f02f01760b1,2,0xbcc957f⟩,
⟨4787,0x69b84ce23107403601900bd0580280132090,2,0xaf792b3⟩,
⟨1807,0x6ea73a024b08c83f81f808003081600a0020,2,0x72f870f⟩,
⟨329,0x69b041807f03e81c40d004d01d00c0048005,2,0x77b8149⟩,
⟨382,0x6d3b6421700a402000e20580268124060005,2,0x63a017e⟩,
⟨4373,0x6a02000f907a03c81d00e606c02c0152087,2,0xa781115⟩,
⟨4225,0x4001f20f4078839c1b00d606482c0122087,2,0xb521081⟩,
⟨3476,0x66eb2ec24b0b0026012008003881840bc058,2,0x72f8d94⟩,
⟨3581,0x67402000e106e03601a00a904c822810e060,2,0x9ca8dfd⟩,
⟨3345,0x9fc36e0be05802bc14c0a004f825810e04f,2,0x8180d11⟩,
⟨920,0x66881b80db06082f817009f04c821c02200d,2,0x84e8398⟩,
⟨4789,0x8901fa0f107082f01620ae056028013a090,2,0xba512b5⟩,
⟨4448,0x69b01e20e006d03241740a9050026c122088,2,0x9781160⟩,
⟨4133,0x69b01e40c906082dc1600a904c824411c087,2,0x9661025⟩,
⟨2042,0x69b347c0f207883841b40ba04d8244110028,2,0x98087fa⟩,
⟨611,0x46410007c038814009802f0160080022008,2,0x23e8263⟩,
⟨854,0x6b1c4cc24a07c01640ac03c010007403200c,2,0x2738356⟩,
⟨2735,0x6c8f4df9d108083e41c20c0054012408203a,2,0xb1b8aaf⟩,
⟨2662,0x6b2758e24a07f03e01e009904001a0082038,2,0x7880a66⟩,
⟨4301,0x6d3b58e10007c83681b00c905c0280132087,2,0xcb590cd⟩,
⟨1210,0x81423807e03e018407c03b019007c03a014,2,0x33304ba⟩,
⟨2020,0xd3604001820bc05b82c014009f04e0268076028,2,0x7cc07e4⟩,
⟨250,0xdebec8c1cc0e403f81f40e203b01c00dc028005,2,0x55d80fa⟩,
⟨849,0xd6304641ce0b0054821c0e402400f806402200c,2,0x21e8351⟩,
⟨897,0xd9183cc19e0cc034016009e04d024811005a00c,2,0x61c0381⟩,
⟨327,0xce806402380e106682c0152091044021c076020,2,0xb8147⟩,
⟨1108,0xdebe9bb3a397603881a00a003a01800a4040011,2,0x2550454⟩,
⟨349,0x10281fc0e407103781580a004901c00c0052005,2,0x42b815d⟩,
⟨29,0xdebec8b58e05a02480e006e02400c8030010005,2,0x7e001d⟩,
⟨2842,0x7903c41c20da064830417c0b0048821c0c0040,2,0x9718b1a⟩,
⟨2640,0xfc07002000f907a03a01820bc05b82c0140037,2,0xad30a50⟩,
⟨2814,0xdd589283f010107c83a01b00c105481840b603e,2,0x7b70afe⟩,
⟨2844,0xd6483e41d00db06c03041740a004f026c0c0040,2,0x7208b1c⟩,
⟨4450,0xd37099849610007883a01b60c105c0280122088,2,0xb991162⟩,
⟨3993,0x10e86403180d006602e81600ac04e0244114088,2,0x7bb0f99⟩,
⟨1876,0xdbf6b274dc24a07c83841b60a904c021c0c0021,2,0xb880754⟩,
⟨401,0xce8089023010006082a413008a02c0100070005,2,0xc678191⟩,
⟨4122,0xda86c8c4620f907b03a017c0b805b82c015208a,2,0x7bd901a⟩,
⟨2459,0x10e86d83500f907402dc1620a904d822010e036,2,0xa71899b⟩,
⟨2994,0xdd583e41e80e806c02ec17009b04a02040e2041,2,0xa9b8bb2⟩,
⟨2871,0xd3767443801a80cd03a01b40c905d02a4122040,2,0x5b20b37⟩,
⟨64,0xda76b1c29011003881a00ae0490208080022005,2,0x388040⟩,
⟨361,0xda76c8425007903a01b00b005702480dc052005,2,0x63b8169⟩,
⟨2666,0xdd56b1c2f00fe07e03e01000790340168092038,2,0xcb68a6a⟩,
⟨3995,0x8003e41e80e806d03601740b00548228110087,2,0xa780f9b⟩,
⟨4726,0xd37674433c19c06f037018209f04e826812208e,2,0x96e1276⟩,
⟨4155,0xd3603c81c00da06c03241740a9050026c132091,2,0x7cc103b⟩,
⟨3582,0x8003fc1fa0f207083401920b7050026410e060,2,0x80e8dfe⟩,
⟨2491,0xdf06d81c20df06b83001740b7057029812c036,2,0xa2389bb⟩,
⟨2658,0xdbeeb1c2f00f207883a415206102d0158082038,2,0x77e0a62⟩,
⟨4054,0x118088443a0e606e03601aa0d00648274110087,2,0xb810fd6⟩,
⟨4434,0xcbb03f41a00cd05e02c015a0a004e824411c088,2,0xa0f9152⟩,
⟨1894,0x13388901fe0f6070830416e09f04e825010e021,2,0x8500766⟩,
⟨4219,0x1a3e133092c3f80ff07e83d01e20e806e02f0152091,2,0x7cb907b⟩,
⟨3087,0x1ac8d1f08c41c20da05802801360910470220098048,2,0x7cb8c0f⟩,
⟨3595,0x1ac90f0070033018807883841b00b804e8264116060,2,0x9c50e0b⟩,
⟨320,0x1baada767441f008003881a00b004101b80a4040005,2,0x4198140⟩,
⟨4729,0x2300cf06681e40e106d02f817409b04c825812a08e,2,0x9c39279⟩,
⟨206,0x1a6ece8e5d822009e04e02400c204901d00c0040005,2,0x21900ce⟩,
⟨4484,0x1baad63e6eb2ee23011407d83300f90648280132088,2,0xc971184⟩,
⟨2821,0x1b230f804001e40f107403341920b003d01d80bc03e,2,0xcb68b05⟩,
⟨2337,0x1bab12503e41e40e106c03501a00a004081c40c0030,2,0x7b70921⟩,
⟨3622,0x24b08003f41e20e106c03541a00c806082e81600a0,2,0x72f8e26⟩,
⟨2850,0x24b08003c41d00d006082e01600a00488238110087,2,0x5e90b22⟩,
⟨2854,0x1a6ed1f88743801900c604001820b804c824410e040,2,0x9680b26⟩,
⟨2851,0x10007083701b40d006082e816009f048822010e040,2,0x96e0b23⟩,
⟨1300,0x1b4ed9088602f013605b02000f206102b80e006e016,2,0x6bd8514⟩,
⟨2482,0x2250fb06781f00e9070830416e0b0054827c10e036,2,0xa1a89b2⟩,
⟨3587,0x24b11884001f40e807083781b80d806482a4132087,2,0x72f8e03⟩,
⟨2310,0x19a211884401b00d006082e01400990450184092030,2,0x7bd8906⟩,
⟨879,0x1b4ece883f80fa07903881a00ae03a014809c04800c,2,0x779836f⟩,
⟨4031,0x1ac707e83e41c20da06b03501740a004d8264110087,2,0x9e08fbf⟩,
⟨4121,0x1a6f07f83f41ec0f1074035c1a00cd05d02c013a087,2,0x80e9019⟩,
⟨1968,0x1a6ccfe03701b00a004e826412208a02080f4052027,2,0x55d87b0⟩,
⟨3213,0x1ac8d4d899849610007083601820b704f821c0f404c,2,0x72f8c8d⟩,
⟨448,0x37adb7cda76c8443a2090fc04001f20f606c0304092005,2,0xcb501c0⟩,
⟨3400,0x35edac711803fc1e20ef07403841be0d806482180ac054,2,0x6a68d48⟩,
⟨1193,0x37579a20e484001c20d806a83401920ba050021c0c0011,2,0xb8104a9⟩,
⟨394,0x33a011807b03a01820be05b82c81600a90438160082037,2,0xb818a⟩,
⟨2293,0x33760f9074036015208703881bc0da0680330140074030,2,0x76888f5⟩,
⟨4002,0x1e40e807003681b00d0064830017009e04e0264120087,2,0x8068fa2⟩,
⟨4077,0x36f9b2108003f41e80f106e03401920c405d02c0110087,2,0xb538fed⟩,
⟨4266,0x43a1fc07f83f41e80f106f03701780b7050027c132087,2,0xa1e10aa⟩,
⟨4343,0x36f9b2111488843500f107402f81740b805782a414c087,2,0xa6990f7⟩,
⟨3223,0x1fa0f407403941b80da06803341920b0054824410e04c,2,0xb2d0c97⟩,
⟨524,0x36fdb230d403a01b00d006482e016e0a904b023810e006,2,0xbc8020c⟩,
⟨4675,0x44221d07b03c81e20e806883181820b0056829814808c,2,0xa9c1243⟩,
⟨4247,0x8742000f807803981b60c906382f81780bb05c02dc12c087,2,0xaab1097⟩,
⟨2341,0x6b273a00c105f02f01700b70548298122088030010406e031,2,0x4a48925⟩,
⟨4447,0xd90092c44821d0e806402020e006b83201820bf0560258122088,2,0xa34115f⟩,
⟨1114,0xdd5edf7645ac7cd1099c2020c104c02280c205901f00e0040011,2,0x7b7045a⟩,
⟨63,0xce8092c2c015c08e04401c006102c015c0a00300100044010005,2,0x6ae803f⟩,
⟨4409,0x11406403180e807283541780b805902c01520a00488238114088,2,0xb821139⟩,
⟨767,0xda76c8446021d07483601920b7050027c13209104380a404e009,2,0xbc882ff⟩,
⟨474,0x17e0b7052028c08003f81d80e0068032816009203e0170028010006,2,0x73e81da⟩,
⟨508,0x7f03e01d80e806e036819a0c906202f816e0a604b024411c088043813006c006,2,0x98181fc⟩,
⟨5503,0xcd26524120010,2,0xca68431⟩,
⟨1623,0x194904e0240038010,2,0x32b8431⟩,
⟨1073,0x194904c0240030010,2,0x2bc8431⟩,
⟨334,0x41207d0388194092005,2,0xab014e⟩,
⟨887,0x37ae071032810405a00c,2,0x4530377⟩,
⟨1401,0x4600e506e0354192099,2,0xb8213aa⟩,
⟨1023,0x337424b0608284030010,2,0x2b803ff⟩,
⟨5034,0x44a0fd07883941880a9,2,0xa8614ee⟩,
⟨1162,0x1800ba05401c4062011,2,0x245848a⟩,
⟨127,0x230058014806402c005,2,0x45807f⟩,
⟨89,0x25006702480dc052005,2,0x3b8059⟩,
⟨84,0x25007902480a404c005,2,0x3b8054⟩,
⟨4682,0x4420f1072830415a08c,2,0xa9c124a⟩,
⟨314,0x37ae06c01800b403a005,2,0xa8813a⟩,
⟨696,0x42807903a80dc052008,2,0x3cc82b8⟩,
⟨5358,0x25006801c00b4052011,2,0x1a095b8⟩,
⟨779,0x6f5c0d005002080a4040011,2,0x23a030b⟩,
⟨4059,0x69b03500e805d02c0152088,2,0x7cc0fdb⟩,
⟨2456,0x68f83320e805882a4132036,2,0x7cb8998⟩,
⟨385,0x1f40e20650308124060005,2,0x7240181⟩,
⟨2024,0x6c834d80a904e8264080028,2,0x5a087e8⟩,
⟨5245,0x6a42000fd07403941aa0ad,2,0xb82147d⟩,
⟨1880,0x69bc4960db04c02400c2021,2,0xa258758⟩,
⟨5549,0x3fc1fa0f9074036c1820b7,2,0xad915ad⟩,
⟨1456,0x674049411802b8124070019,2,0x2e085b0⟩,
⟨1202,0x67402520c002480a4032014,2,0x2d104b2⟩,
⟨135,0x69b02500a80340104074019,2,0xd0087⟩,
⟨1216,0x6b241b40d904c815408801d,2,0x27604c0⟩,
⟨4159,0x9282000b704e8264122087,2,0xb1b903f⟩,
⟨4326,0x3e41ea0e806b8324132087,2,0xb8b10e6⟩,
⟨1789,0x6ea84940f007003240c0020,2,0x5b406fd⟩,
⟨5560,0x6b244600ff07c83c41b00b8,2,0xbc29638⟩,
⟨4120,0x11883a01b00c905802a413208a,2,0x7bd9018⟩,
⟨587,0xda76c84250071024810405200a,2,0x419824b⟩,
⟨80,0xd36092c22009002800c0040008,2,0xcaa8050⟩,
⟨4074,0x11806a01e40c906382e0152087,2,0xa7e8fea⟩,
⟨1131,0x4001c40d004f01f00bc04c011,2,0x23e846b⟩,
⟨3616,0xd6487802000d8068027c13a060,2,0x7208e20⟩,
⟨4168,0x10e86403180c105e8264122087,2,0x9681048⟩,
⟨2519,0xdd5e9bc1f80790388184082037,2,0x54e09d7⟩,
⟨4029,0x6c02dc1600a90520264128087,2,0x8060fbd⟩,
⟨4606,0x7a03c41ca0cd062030415208a,2,0xa8611fe⟩,
⟨2910,0x13388902000fd07c8304160040,2,0xaf80b5e⟩,
⟨4157,0x112034019809f04e0264122087,2,0xc44903d⟩,
⟨2895,0x11204001b40c105c02c0140040,2,0xc678b4f⟩,
⟨5000,0xce803e41e20e106a82e8136099,2,0xb811388⟩,
⟨2505,0x10e83d816e0b10530294136036,2,0xc6109c9⟩,
⟨4185,0x78835419a0c10580274122087,2,0xa0e1059⟩,
⟨4481,0xce8092c3520f90790280132088,2,0x9d11181⟩,
⟨4228,0x11803c41ce0e10660324122087,2,0xbb69084⟩,
⟨4076,0xd6488c01b40d80680324152087,2,0xbc68fec⟩,
⟨1457,0xd64eb1c2f008003c81a00b4019,2,0x2d985b1⟩,
⟨4183,0x12508c42000e004f8274122087,2,0xb1b9057⟩,
⟨4349,0x7e83d41d00d806482a414c087,2,0xafa90fd⟩,
⟨5541,0x10e87e01fe0f907a03c81e20b7,2,0xbc295a5⟩,
⟨2660,0xda76b1c2f007903401840b4041,2,0xcb58a64⟩,
⟨4151,0x24a06082fc16e09d04c8258122087,2,0xa0b9037⟩,
⟨4006,0x10006c030417c0b70580264122087,2,0x9660fa6⟩,
⟨580,0x1b4e09401e40d004101800a402200a,2,0x1708244⟩,
⟨4412,0x1b22d63e9b81c20da064826412208b,2,0x8db113c⟩,
⟨4488,0xf9078830417c0bc0548298140088,2,0xa6e9188⟩,
⟨5545,0x1b230fe03fc1fa0f707882f01760b7,2,0xbc315a9⟩,
⟨3594,0x10007903841920b804c8244116060,2,0x9d90e0a⟩,
⟨2900,0xfd07d03e41e20dc06082e8140040,2,0xaf80b54⟩,
⟨588,0x1b23d3767441e007201d00dc052008,2,0x41f024c⟩,
⟨4506,0x2300d403f81ee0e806b02c0152088,2,0xc95119a⟩,
⟨4119,0x1ac908003e41b00c905b8280132087,2,0x9d11017⟩,
⟨1117,0x19d0125858010006102c015409e011,2,0x235045d⟩,
⟨4171,0x23007c83c81c20da0648264122087,2,0x966904b⟩,
⟨4756,0x224070835c1920ad04d826412208f,2,0x9669294⟩,
⟨1815,0x1a6c07403801320900440104050021,2,0x7cc0717⟩,
⟨227,0x1a6c0a004701820a104c820006e011,2,0xd00e3⟩,
⟨3584,0x10007f83841ae0d004c824410e060,2,0x9668e00⟩,
⟨1237,0x22c07a03bc1d80e506703101620a4,2,0xc8e84d5⟩,
⟨1962,0x2fc17603f81f40f005e02b00bc052027,2,0x3d587aa⟩,
⟨3583,0x2000e106e034019e0c105b827c10e060,2,0xa1a8dff⟩,
⟨4891,0x44210007e83c41b00d5066032013a094,2,0xc9c131b⟩,
⟨4620,0x4420fb07a03c41b80da06082fc16e08a,2,0xb01120c⟩,
⟨329,0x34d820c03f81f40e206802680e8060024,2,0xd0149⟩,
⟨3476,0x3375976125858012008003881840bc058,2,0x7250d94⟩,
⟨3581,0x33a010007083701b00d0054826410e060,2,0x80e8dfd⟩,
⟨3345,0x4fe1b705f02c015e0a6050027c12c087,2,0x6800d11⟩,
⟨920,0x33440dc06d830417c09f04c821c02200d,2,0x9d08398⟩,
⟨4789,0x4480fd07883841620ae056028013a090,2,0xa0c12b5⟩,
⟨4448,0x34d80f107003681920ba0548280136091,2,0x8dd1160⟩,
⟨4133,0x34d80f2064830416e0a904c824411c087,2,0x9771025⟩,
⟨2042,0x34d9a3e07903c41c20da04d8244110028,2,0xb0487fa⟩,
⟨611,0x23208003e01c40a004c0178080022008,2,0x4520263⟩,
⟨2735,0x3647a6fce884041f20e1054012408203a,2,0xb230aaf⟩,
⟨2662,0x3593ac712503f81f00f004c8200082038,2,0x75a8a66⟩,
⟨4301,0x369dac708003e41b40d80648280132087,2,0x9d110cd⟩,
⟨327,0x674032011c07083341600a9048821c076020,2,0x8038147⟩,
⟨1108,0x6f5f4dd9d1cbb01c40d005001d00a4040011,2,0x4188454⟩,
⟨29,0x6f5f645ac702d012406e02400c8030010005,2,0x2d5001d⟩,
⟨2842,0x3c81e20e106d03241820be048821c0c0040,2,0x97e0b1a⟩,
⟨2814,0x6eac4941f808083e41d00d805481840b603e,2,0xb1b8afe⟩,
⟨1876,0x6dfb593a6e12503e41b60a904c021c0c0021,2,0x7208754⟩,
⟨4122,0x6d4364623107c83d81d00be05b82c015208a,2,0xad3901a⟩,
⟨2459,0x8743500f907402dc1620a904d822010e036,2,0xc61099b⟩,
⟨361,0x6d3b64212803c81d00d805702480dc052005,2,0x6250169⟩,
⟨2666,0x6eab58e17807f03f01000790340168092038,2,0x79e8a6a⟩,
⟨3995,0x4001f20f407403681b00ba05802a4110087,2,0x80e8f9b⟩,
⟨3582,0x3fc1fa0f207083401920b7050026410e060,2,0xba70dfe⟩,
⟨2491,0x6f836c0e106f835c1800ba05b82b814c036,2,0x9bb89bb⟩,
⟨4434,0x65d81fa0d006682c015a0a004e824411c088,2,0xa9d9152⟩,
⟨1894,0x99c4480ff07b038418209f04e825010e021,2,0xad18766⟩,
⟨3595,0xd6487803801980c403c41b00b804e8264116060,2,0x7208e0b⟩,
⟨320,0xdd56d3b3a20f804001c40b004101b80a4040005,2,0x43e8140⟩,
⟨4484,0xdd56b1f37597711808a03300f90648280132088,2,0xc951184⟩,
⟨3622,0x12583f41e20e106c03541a00c806082e81600a0,2,0xb250e26⟩,
⟨2850,0x12584001e20e806803041700a00488238110087,2,0x97e0b22⟩,
⟨2854,0xd3768fc43a1c00c806302000c104c824410e040,2,0x9d08b26⟩,
⟨1300,0xda76c8443013605b02000f206102b80e006e016,2,0xc2e0514⟩,
⟨2482,0x11286781f00e9070830416e0b0054827c10e036,2,0xc9389b2⟩,
⟨3587,0x12588c42000fa07403841bc0dc06482a4132087,2,0x9d90e03⟩,
⟨2310,0xcd108c42200d806803041400990450184092030,2,0x9d08906⟩,
⟨879,0xda767441fc07d03c81c40ae03a014809c04800c,2,0x43d836f⟩,
⟨1968,0xd3667f01b80d804e826412208a02080f4052027,2,0x96487b0⟩,
⟨1193,0x1babcd107242000e106a83401920ba050021c0c0011,2,0xb4a04a9⟩,
⟨2293,0x19bb07c83a01b00a904381c40de06d0330140074030,2,0x75288f5⟩,
⟨4343,0x1b7cd9088a44421a807882f81740b805782a414c087,2,0xa8a90f7⟩,
⟨3223,0xfd07a03941b80da06803341920b0054824410e04c,2,0xa7c0c97⟩,
⟨524,0x1b7ed9186a01d00d8068032416e0a904b023810e006,2,0xa71820c⟩,
⟨4675,0x22110e83d81e40f1074034418c0c1056829814808c,2,0xa991243⟩,
⟨4247,0x43a10007c03c01b60c906382f81780bb05c02dc12c087,2,0x8991097⟩,
⟨2341,0x35939d006082f81780b70548298122088030010406e031,2,0xad30925⟩,
⟨4447,0x6c8049622410e86402020e006b83201820bf0560258122088,2,0xc7a115f⟩,
⟨1114,0x6df7645ac7cd1099c2020c104c02280c205901f00e0040011,2,0xcb1845a⟩,
⟨63,0x67404961600ae04702200e003081600ae0500180044010005,2,0x235003f⟩,
⟨767,0x6d3b64223010e83a41b00c905b827c13209104380a404e009,2,0x96502ff⟩,
⟨508,0x3f81f00ec07403701b40cd064831017c0b7053025812208e043813006c006,2,0x80401fc⟩,
⟨3095,0x1e00b104c822c05201c,39,0x39144ea8c1704943bc4cb6996532c03c30cae951b329c31f03298f74313e61dcc5e98be2570211c443101d245248a89140345241c25b45e50bc42c6e2da09ea121c24240c1c1a90ed0⟩,
⟨5625,0x7802c415009004580a0038018,13,0x189f0a9262f4ca712b8100248a49140bc42c6e2da09ea121c⟩,
⟨5688,0x33a20b104582000e204901b80a0022008,28,0xfa42ae41d206c412320990b1b896d18d05fe4c28049804b21da4bd7197332da6594cb0195d2a3648a0914922a16d04f5090e0ed0⟩,
⟨4415,0xd6483601900b104c822c102071,9,0x113f1e6c2bb85d78b682c6e4f5090e1965⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨4415,0x33a20f006c02c413208b,66,0xb8396fb1b8229ac71a89dc14cc3bfca120f1c29c864249b38a4a3146627cc5012af2672152020384322c7044fc4ef15a313aa391471f8e4a18d03bc4cb6996c2f1a6594cb00c321e186574a8d9229245448a0caf995b1f3040745e60bca17882f245b4163727a8487018391c3238057e460b8211242417901a90ed0⟩,
⟨5826,0x17008803e0116079038816809203a01c00b0022008,14,0x446026414d6319c3b4995f32b63e6080e8baf16d04f5090e0ed0⟩,
⟨5826,0x36460f006c02c413208b,69,0x122c14cc3904cb00c312d84372cb7808ab2e0e1b4447906c40d502ebc3498f3626ce4d90a740a4e14942778ad189d51c8a6140bfc97ae1c9465cc778996d0ed2657ccad8f98203a25b45e60bcb060e470032a843232984abcc50132226721960c510549329c44fc5e211c32bf2305c10892120bc80d485e50bc916d058dc9ea121c⟩,
⟨5835,0x1b22cbb03e01e009004581e40e206802d012406e030,16,0x300e6168cbe0a162340314ccaf995b1f30407424c0432175e2da09ea121c⟩,
⟨5948,0x364597611803e01ea0f2078035812008b03c81c409203701800b8010005,34,0xbf8f611cf45c1cb8216f31b965b2c767196332e600f45d79229245448a03b48b6827a84870cb5196232ba6580cb28498086431b0787195f32b63e6080e8ed0⟩,
⟨61,0x1e00d80588264116071,76,0x24583da4b780bb12e0e00f447919731e6e5cf000183d1044238a4354069326ce4d905270a4a13bc5390ad189d51bf4391424c0e4a245248a891407691d986588caf995b12da2f2c1838655329610c8ca618a026444ce4c510549238614fc9578658329c44fc5e50bc9178858dc5b413d424386574618996032ca5b088e015f9182e084490905e406a43e6080e8ed0⟩,
⟨2634,0x1bab10e87e01f20e806c02c4116037,13,0x6cd2c7e57943b4896d17982f245b4163727a84870bfc9973⟩,
⟨3625,0x369c1780a0022c0fa079034012406e030,18,0x5888e450da2285c54b8aed1e302ee03b4996232be656c7cc101d13bc2da09ea121c⟩,
⟨5948,0x1b4ed9108c045817807e83c81620a404c825c11608003c81a0092037,21,0x13972de64d9c5260dcb2b46314c7228a04142e6588caf995b1f3040745e50bc916d058dc9ea121c⟩,
⟨3625,0x1e00d80588264116037,65,0x16f3272e48b0527136714983da4ad18dfa17723cf05d4173c1ec438a46360eba149465884b68bcb238a4abcc4f19300caa30c4cb0196523803b107818f0e2d84657ccad8f98203a4c8899c865831441524ca7113f1788470cafc8c17042217901a90bca17922da0b1b93d424385fe4c2e99731dd600f49090ed0⟩,
⟨61,0xf006c02c413208b,57,0xc5732f831b075d049729d039144e589d51c526028bd719731dd600f4618995d32c03c38cb296c22644628899c84320caa152432c194c329c44fc8e011c32bf2305c914922a24506588caf995b1f3040744b68bcc17942f105e48b682c6e4f5090e05e424240d481088ed0⟩,
⟨3095,0x1bd705882a013208b03c818409201c,26,0xcbe0d75092e653821906530a90627cc3b0f7418ae31f080e920e12da2f285e2163716d04f5090e05e424240d48bd7180a⟩,
⟨3625,0xdeb83601900b104c822c0d0048,20,0x86466342a5080f186448a49151228241c25b45e20b680bc8484810894dd007a58dc9ea121c⟩,
⟨4415,0x1bd706c02c413208b03c81a00c2010,29,0x7c91cdc29943c78799055c0afc2a5041308644074907096d178817909090211060e0d48a6e803d2c6e2a705b413d424385f88c2e8ed0⟩,
⟨5625,0x1bd7133022c0f206801800a4022008,15,0x2a2c3cc8d23055c0c2c3b497481c8a2a705b40f3c27a84870bf1185d⟩,
⟨5826,0xd4ee74046022c10e83c41c20da06482dc13a09904b822c02200f,14,0xb6d95c42ea633f82bc83d328485bcc349936726c85a40bc69960⟩,
⟨5948,0x50016c0a804581e406c030014007c02200f,16,0xfaa22ac45e06d107a2128491492280ed22a705b40f3c13aa4f5090e0816⟩,
⟨5826,0x1bab11808b043a0f106d032416209d04c825c11607901b00a002200f,44,0x272e524036c057913165bcc7b48e5c26ca489094306932e78563cb611229245448a0907876912da2f285e58bc417925d2072289d515382da0bfc997310022058bc6996032ba1fd480e94dd2c6e4f5090e18a4⟩,
⟨3095,0xdd5836016209904581e40d0036,55,0x39ec7438b911516348c12e96c232ca64f0c51189e255e372c76799600caa152432c0a9132bc6574ca707f5100257e489f8e29203a1da44b68bcc17942f105e485e424240c1c1a9174815382da079e17ae30ba305ccb98e4513aa537401e963727a848701088ed0⟩,
⟨2961,0x6a744cc22c10e87f02000f2078834019209d04581e40a2011,14,0xb6d95c42ea633f85c8849f1a462da0ba40e451e784f5090e1960⟩,
⟨2961,0xdd5836016209904581e406c028,54,0x67f16d807a65188349942524305b0812e8b9132ba1fd43b4896d17982f2c18397ae32e60fe0957989e321a64f032a93232672196091418a217942f248d7974813aa3dd0c3b98a00a9265386ba8c17042217905e20b6806a4537401e963727a8487080e9212⟩,
⟨3625,0x6f5f4dc08b0400140074030014807c022008,13,0x20442032812e9229245448a03b48b6827a84870bd70ed0⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨2961,0x6eac1b00b104c822c0f2036,65,0x158b2b8832a864f141e196c33f424e849f1c521a4c9b208ea139621d843c0b911ee846bcc3b932331da6288c50189e255e4ce41fc06550a921960ca70d75182e5fe4cb99229245448a0907122d32b63e6080e896d17942f105e485e424240844183835229ba00f4b1b97481c8a2a705b40f3c13aa4f5090e0ed0⟩,
⟨2961,0x1b00b104c822c0f2036,85,0x3d1066809743500d2313262a2c5328e871cfa39e82bc94212de635f46e58a641ee81a4cc2d17f52f586144c3b936726c85f7cbef17e02fba5f70c5012af048819542a486580864653844089cb0a9448c0407995d32c03b38bc5996532c665b45c88f3c15383cf4914922a24500d14907076932c4657ccad8f98203a25b45e50bc417922da02f2121204220c1c1a914dd007a58dcba40e4513aa4f5090e0ed0⟩,
⟨3095,0x11607e02000f907903a01c20d806483041700b7,3,0x5d4cadb15d2⟩,
⟨3095,0x1a6e06c0324162099045814006c011,69,0xabb1ee22230676009519fa000c1e983d10442097412d97ae32e6659479b8f36182e1a4cb519364264664c0c7998a2255e4ce432a85490cb0652cca7084713961528918080f245248a8914120e0ed23b30cb1195f32b63e6080e896d17982f285e20bc916d017909090211060e0d48a6e803d2c6e5d2072289d527a848705c88ed0⟩,
⟨3230,0xd6489284600f907883a01b00d006482c4132061,22,0x76b8ae215da0d08b6f0f621e3857846a513ae2b9e64c0c920bcc17922da0b1b978d30d465cccb69965⟩,
⟨3402,0x35939fd0fc03e41d00d8058822c0c2038,18,0x4c586d81ed258fcaf315c5245248a83b4896d17982f245b4163727a84870cb69965⟩,
⟨4415,0xdd5e68c33c0b6058822c07e036,15,0x48907b4869113161284914922a245e2da0ba409d527a84870caa194e⟩,
⟨5826,0xd4ee68c39c19e07e03c416209904580d802200f,31,0x33b067f0f7107a61a447c6913f15da1b607b1122f0ed225b45e597481c8a2754cb6996532c0211c407194e245048a491514dd2c6e2da09ea121c⟩,
⟨3095,0x6c0324162099045814006c011,57,0x121a11781a4411102210004228404b0395196e58e8b61193831dc64b0c958d4a108e2038caa194e0caa62a464f025604ba5eb8cb98f3632da6594cb016a532ba305cb481229245448a0917876912da2f105e48b6804220c1c1a914dd007a58dcba40e4513aa4f5090e0b91⟩,
⟨3095,0x360162099045814006c011,46,0xcc61965049a658043c8c3232ba2038a8d994e1e5c194cc97989f30f261d8c3a8f74182e48a49151228068a4838caf995b1f3040745e60bca17922da09090211060e0d4877e14dd007a58dc72289d527a848705c88ed0⟩,
⟨2443,0x668c1b00b104c822c06c011,51,0x1a447c686af13161b607b4963a19d864e0c77192c325662a46a50c9e1e6c65b4cb28cb719fc658042396a518646574407151b32a86538914922a245048bc3b4896d17962da0a6e803d2c6e5d205c88d3a092e127c24e8c171c8a27549ea121c⟩,
⟨3230,0xd6489284600f107403601a00c905882640f0061,3,0x3cd864f1965⟩,
⟨2443,0x1b00b104c822c06c011,52,0x2cb25bcc65116d826ee5078a078cb619fa3278b518f7430ee4c8cc8698ed3144628095793390caa152432c098b093a127c69d0c1724504838916995b1f3040745e60bca17882f245b405e424240d4810894dd007a58dcba40e4513aa4f5090e0b91⟩,
⟨2443,0xd80588264116036,37,0x16a3193c3dd08d7996030ee4c8ccae98a33144628099c854a0a90101c219098b17223914ba409d5203a48a09070bca17882f245b405e424240d4810894dd007a58dc9ea121c⟩,
⟨2961,0xd6488c01f20d806482c413208b,18,0x36695b8275c1da44b68bcc17922da0b1b93d4243800f44c5978d2ff265cccb69965⟩,
⟨3095,0x1babcd186781f80b104c822c0c2037,13,0x122416c41a4434f06cd245e1da45b413d4243825b4bfc9973⟩,
⟨3230,0x668f2901fc0cf04401fe0fd07c83c41c20b10458184022008,22,0x180960442095812e849d196e1a44b1d1224245e1da4b1b93d4243825b4cae951b329c48a0914922a⟩,
⟨4527,0x6d43647a9dca407381fe0f1064822c06e030014807c02200f,17,0x16731d1e4a44b4680d119fc000c1e98221241e48b4ca393d424385f88cb9996d⟩,
⟨3095,0x36fdb23cd1e5203f81f00e706781fe0f90788324162099045818406e011,39,0x5d70ae61986196e33f824e849f1a7409748d795a30d225d205b10c9e245e1da44b68bcc16d00c1c1a90ecf2f5c65cc40714dd2c6e4f5090e195d2a36653891412292454305ccb68ed0⟩,
⟨3095,0xd6483601920b104c822c0f0061,56,0x11282ae445584530d88237c5d50f69182e6488c9c18ee325c64b0c958d4a101c6550219194b329c152032a98a331522e44bfc97e232e63c0c79b0eb732da3c40bc69965245248a8914076912da2f105e485e42424084477e14dd007a58dc4ef098b16d04f5090e0ed0⟩,
⟨2634,0x1b2310e87e01d00d8058822c0f0037,3,0x292879b196d⟩,
⟨3230,0x364423007c83c81b00c9058827413208b,31,0x3e2490c0a5c2e905bd0cba94f42756657ccad8f98203a2f305e5898b255e2f24c98188d255a48a0909133917942f10b1b8b6827a84870b51803d⟩,
⟨1725,0x6eaf69db22d6408743f81ce07903c41920b104e822c0f006903080dc03e016,41,0x14162b8859c8b6e92912d1a3dc467e8abb08721af4354069e241e48b4ca3896d17982f2877e09de16d0106c63e080f32ba6580915122924505374b1b93d424383c38caf995b1f304074be79973⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨1725,0x3601920b104c822c0f0061,76,0x29204e5cb0986cd2de03970912158f26ca48609430b6224341a4c35e82c02fc465cc7670a611e6e3cd064f0a4a2d46629029f9323327864c0c7998a231404ab495793390caa152432c194e2460203ccae9960182e48a49151228241e1da4766196232be656c7cc101d12da2f305e50bcb17882f242f2121204220c1c1a914dd007a58dc4ef098b16d04f5090e0ed0⟩,
⟨3095,0xc805882a012008b04480dc038018,13,0x189f0a9261d8ca70f74066a40744b68bc42c6e2da09ea121c⟩,
⟨2971,0xd9166881b00b104f8264116061,90,0x5cd98661dae3d8473d02c12dbc3670afc8ece2d02661044099632c9e1b34b359397263c5240baa13242de0397091216902b1e568c9b29218250c2d8890d120f0ed265a8cb1195f32b63e605e60bcb1df831f05d4043232984abcc5018e23248629095696a326464ce432c18a20a922f2832a8bc917882984407995d32c06594915122924503cf435e8c1729ba00f4b1b821124241790183835213bc2da09ea121c131625b480e8ed0⟩,
⟨2971,0xd9167433440d80588264116061,47,0x5f701d9045307a2223045586d10d501a4c5cd86c414c2203ccae996032ca4074914922a24501da44b6830713bc3cf45d406bd182e262ca6e803d06a41790219194c0a7e4abc32c021124242f285e48bc42c6e2da09ea121c⟩,
⟨3230,0x6f5f2ec08b04001e406e03001600a4022008,12,0x111821d822982c02fc41b10bfc876916d04f5090e0ed0⟩,
⟨3230,0x1babcbb03c41d00b104581e40c203700f8058022008,34,0x22f8f691a48348469486b8076809741e8995d331e1fd464f08ab0da21a78354101d1df85374b1b89de2f5c5f3cc1c86c42ff265cc5d4076912da2da09ea121c⟩,
⟨2971,0x67433440d80588264116061,58,0xa4813972c261b34b780e5c2448563c9b29218250c2d8890d0693193c5fe4cb9996d173648a8907876912da2f305e583070d7a10c8ca618a0327814fc95798a4255a5a8c99193390cb048a0c510549179419545e48bc416d0305c4c594dd2c6e4f5090e021106a448482f2003d⟩,
⟨3230,0x674415008b03c80dc060008,13,0x196d32e66594bf11960058065746ba880e2a3648a49151228⟩,
⟨1725,0xd80588264116061,17,0xb9b329c327835e896d060e305c4c594dd007a58dc9ea121c04220d4890905e4⟩,
⟨2971,0x6c883c010007883601ac0c9050027410c060,9,0x14212de838c471796901bf4657ccad8f98⟩,
⟨4527,0x8c02000f207883841b00d6064828013a060,6,0xa1096f31c6238bcb48190d⟩,
⟨2971,0x19a206c02c413208b,57,0xdf110de3cd88d782c02fc465cccb68b9b101e6574cb00e0b32ea6344c3b989426ce4c8cc98190d3144628095793390caa152432c1229245448a0caf995b1f3040744b68bcc17942f105e48b68060e305c4c594dd007a58dc108835224241790ad18e450d7a4f5090e0ed0⟩,
⟨61,0x6c02c413208b,79,0x4006a884b70c242ae427d08940a580a9415080d00f1e3a000018c18332e664c6f286a81c6410c8ca58691321815207c682c0325e628cc5497e22f9e65d45c899731e6c65b4bc699652d20658071f8f0c32ba3278407151b329c2e6cad18e450d7a31f060b89de1316537477e003d060e08441a912120bc848a49151228245e1da44b68bcc17962f105e48b682c6e4f5090e0ed0⟩,
⟨529,0xce883c41b00b1054022c0c0037,53,0x16f22cd459f88d211a71c6238bc7190f7232186380c3d192f325c64c0ae28f36193c0b8421916902d4a4bf080e8bcc178858dc5b4178d1c7e568c19a8578062c2038cb9996d32ca6580cae951b245048a49150e4527a848701a2876912da653c917803d⟩,
⟨529,0x67441b00b1054022c0c0037,52,0x31184510c9813052b8a5aa42190f36060e0c38425887104943b101088578062c0cd44070345241c483c3b4994f245e25b45e60bc42c6e00f44ef0b681e186578bc6996b2fc465cccb6996532c0657471f951b245048a491515a31c8a4f5090e0ed0⟩,
⟨1725,0x7e42000f207403841b00d00648280110060,12,0x2de459a8b3f0e311c5e38c88d211a731c064b8c86192f⟩,
⟨2443,0x45a1c60d403d01d00dc06c03581aa0d1067032418e0b805b82a4110086,6,0x8c61340297c4ca87ca1652⟩,
⟨2443,0x69bc3500f907083701b40d806b03441920b705882a4116088,45,0xf621738584473d95272352262cb830dbb2de440749140bca17923b3cc35197332da3b10a6e995e32d653f8c9798d932566454c9c192c31c064b8a7399652f1a2f305b4163727a84870b45168c04286580cae8ed0⟩,
⟨2961,0x37561fc07c83841be0dc06d822c06e030,11,0x5910366972d2e581da45b4163727a84870bfc9973⟩,
⟨2443,0x34de2670d403e41c20df06c03441920b1054822c110037,28,0x2c8857f0366971113162e44b71122a0ed225b4bfc997332da64c4c9599383258539cad199652f1a6580cae8bcc16d058dc9ea121c⟩,
⟨2961,0x1a6f07f03c019c05002080f806001f,11,0x2ec43510f6932da3b10caf196b32ca6580cae8ed0⟩,
⟨1725,0x334623107c83601920b104582200c0037,63,0x468cb3096812ebe5528b120b912b7e5c0cb8508f20d501a449430e3513165a30b450d3a0d7a6430c7018d4327a6468c97992e325864aca73920f245e25b45e60bcb178827785b4196d1c7e568c7228ec429ba58dc9ea121c32bc65aca7f178d04226594cb0195d2a3665389141229245462a4c5d8ed0⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨2443,0x1b230ce03e01e00e104c024011607101b80c003e009,16,0x5c0101c2a60d4711e41aa0cd0901d068a653c91789de16d04f5090e196d⟩,
⟨1725,0x19a311883601920b1045818006e009,45,0xa0e1ed2379491312860d22262c79b06bd060e483c917896d17962f105b4003d1d9e6174c38997332da38fcad18e4525dc3b10a6e82112c6e4f5090e195e32d66594cb0195d2a3665389141229245462a4c518ed0⟩,
⟨2443,0x34de19e074038416e0b104f822c0e2037,42,0x7aa96442e4e2c0c79b0d0f141c2ec44f80cfe2e143da436694441bca2938a24936c244c4a1893d120f0ed225b45e60bcb178858dc5b413d424383b3ccaf17f930ba61c4cb9996d32ca6580cae8ed0⟩,
⟨2961,0x1bd704e026011608001b80c003e008,16,0x4d41478278854c0da219703b4994f245e2778bdd97f90d502da09ea121c⟩,
⟨2971,0x88014009e030010007c022008,2,0x1e9825d⟩,
⟨5035,0x11804f027013009004580dc020008,14,0x13504e70a6c15e02038432203a1da4ca7922f13bc2da09ea121c⟩,
⟨1725,0xcd188c41b00c9058822c0c0037,58,0x67f0b9b2d1834e8cca192c2bc4539c79b0baf27563da45d88b911a8e23c8354069113161af4c5198a9245e1da44b68bcc17882f2401e89de16d05eb8bdd997332da38fcad18e4525dc3b10a6e963727a84870caf196b29fc5e34108996532c06574a8d994e245048a49150ed0⟩,
⟨1725,0x668c1b00c9058822c0c0037,54,0x7168e2a1ed223c850706a81bca1a4471919a222f22ae43620baf1d6a3cd8a74190d0d7a48bc3b4896d17982f104ef0b681d9e5e34bfc985d30e265cccb68e3f2b4639144430ec429ba0844b1b93d424386578cb5996532c06574a8d994e245048a49150ed0⟩,
⟨5142,0x33a20f807802c4130090045812406e028,25,0x163805c410c82bc05c4175e28a479b0345329e48bc5b413d424383b10caf196b32ca6580cae951b245048a49150ed0⟩,
⟨5580,0x37ae09c04c024011608002480dc06001f,12,0x5da101c2a60b910cb84074ca7922f16d04f5090e17f9⟩,
⟨5625,0x98048022c092009,7,0x10c82bc02e205c80d14ca7922f⟩,
⟨5580,0x668c1b00b104f022c0c0037,67,0x38d405400aa2da4000067f0221173609749d58d3a33283da45d895cc1d5e23c83540691203a0d143b4994f245e25b45e209de2f5c5eecbe4197332da38fc762195e32d653a0c96190c325e539ca0b14dd110c568c72299652f1a6580cae8bcc16d057e461906bd2a3648a0914922a25dc0844ca7163727a8487001e8ed0⟩,
⟨1725,0x33460d8058822c0c0037,34,0x4c595cc315253a0a8c941618641af476214dd25dc221810895a31c7e39145e60b682c6e4f5090e003d32bc5e34cb5996532c06574a8d994e245048a49150ed0⟩,
⟨5142,0xce882c41300900458184092037,32,0xaf0170c21902cd2c702e9c61f8ec429ba0cd4afc832218f80d14ca7922f16d058dc9ea121c12da3c30caf196b32ca6580cae951b245048a49150ed0⟩,
⟨5580,0x32ee19c058822c032015,13,0x656246a139c27b920e329e48bc5e50bc42c6e2da09ea121c⟩,
⟨5826,0x19a3cbb83a01b00b104581c406e008,37,0x9670a6c14fc13515cc314662a4c980d4a0b5e15e03b4994f245e2f2cb1b803d13bc6550bdd997332da6594cb0195d2a366538914122924543bf05d386bd16d04f5090e0ed0⟩,
⟨5948,0x668c33c0be04580dc032017,5,0x69112ce147829f922f⟩,
⟨6477,0x33460e806c02c411607101b8064022008,49,0x1445250c33f834882231ed21aa000108df0da203f0278826a2e7862a4c980d4a0b5e483c9178bcb178858dc4ef19542f765fe477e0ba716d04f5090e025d09441af43b4896d2f5c65cccb6996532c06574a8d994e245048a49150ed0⟩,
⟨6520,0xd3788c41d00b104f8260116071030814006e018,36,0xa9848f433c0dde1aa21c44383898b1f1037949bb928624f44074907120f0ed2653c9178bca17962f10b1b983932e665b4cb2996032ba2e9c5b413d4243862a4c519891⟩,
⟨6528,0x19d1058822c100037014007c02200f,24,0x11561f4836883d10d5058dc4ef0ab90d885fe4cb9996d32ca6580cae951b245048a43b4896d16d04f5090e122a⟩,
⟨5826,0x19a306c02c415209004581c406e008,52,0xfa40e901f2091912403ad479b0d4a326065e03489980329a097412d84a208645b08917963713bc6550caf17ae30a03bf055c86c4174e5fe4cb9996d0ed225b45b413d424382218a7f178d1864505835e803d32ca6580cae951b329c48a0914922a⟩,
⟨6477,0x690b3a21fc07e82c413008b03881bc0da061014004401e009,39,0x507cb06054c196e39ec47b88b111560ddc03987d200000f9010b02e70ed2653c9178bcc179458dc5b413d424383b3ccaf17c832e665b4cb2996032ba546c914122924540b801a28ed0⟩,
⟨6477,0x668c1d00d8058827c11607101b80a0022009,61,0x16241e3c51145d68cfe1ed21b9046c08dc11a81f481d2034d329a3b7048c892013ae28a475a8f361a946508c9e193032f01288170034517982f2cb1b803d13bc6550767995e2f5c614077e0ab90d882e9c35e97f932e665b4cb2996032ba546cca7122824521da44b68b6827a848709150ed0⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨2443,0x19a306c02c415209f048022c0e2037,79,0x330065b8711265a16086e084071cf648d4a4b934023183564525898b0b90173c7c404ac1bca4ddcae612862e783dfcc4898bb314662a4c97992b326035282d785780864653480e920e241e1da4ca7922f17942f2c5e20bc92c6e2778caa0ecf32bc5eecc1c997332da3bf05d38b6827a8487044314fe2f1a30c8a0b06bd007a6594cb0195d2a366538914122924540c1cb610ed0⟩,
⟨6477,0x19a306c02c415209004581c406e010,68,0x196e33008d6071131c03abc28086b6325c64c067f05cf1a9413f025605af0a6c15e02038432203a653ccaa17bb2f9e60e477e14fe2f1a30c8a0b003d060e5b0834f065c09e21f4845586d10d501a444c5922f13bc2218b1b8ab90d882e9c35e97f932e665b4cb2996032ba546cca7122824521da44b68b6827a848709150ed0⟩,
⟨2443,0xcd183601620a9048022c0e2037,75,0x52d4c9f94be2ce658907478f1e11b43b707b48cfe0a0a14181e086b81bca08b410e998e075c0008ca580c40af0660025102e0329a1f4845589860da21aa0348898b2d8453f84430345329e48bc5e60bcb2c6e2778767995e2f1a5eb8be797ef1864505801e8ab90d882e9c35e97f932e665b4cb2996032ba546cca7122824521da44b68b6827a848709150ed0⟩,
⟨2443,0x668c1b00b1048022c0e2037,28,0xaf00c54219086d08ae20384c583450ed2653c9178b6827a848704b6803d32e665b4cb2996032ba546cca71228245248a835e8ed0⟩,
⟨5826,0x668c1b00b1048022c06e019,46,0xc54973c2b9e09a851800fc1e6c5d200000c9e062c08d412402e3068a1da44b68bcc17962f244ef0b682f1a5eecbf1197332da30c8a0b06bd007a2038a6e8ef113166594cb0195d2a3658dc9ea121c245048a4915194e⟩,
⟨3952,0x668c4620b104c024011607003080dc030017,49,0xeaf0a985d207b8052f0a5830600ac80d1000008c034f069112ce14fc80e8bcb13bc2da07861416330a5f88cb9996d193c0b842190578329e48bc407034529ba3bc4cb2996032ba546cca71228245248a8b1b93d4243825b4c548ed0⟩,
⟨6477,0x33a219c058826011607002400dc022005,42,0x91a810109ee133855c88941d00034060c02a501a20540907194f245e2f285e209de16d03c30cc297e232e665b464f02e1101c0d14a6e8ef132ca6580cae951b245048a4915163727a848704b68ed0⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<103 then (if page<51 then (if page<25 then (if page<12 then (if page<6 then (if page<3 then (if page<1 then 0x9201200238046008a0110021003f007800e801c8038006c00c80150029005c00c40178030005a00740158028004e00980128024004600880108020003e007800e001b0034006400c0017002c005400a001300240044008000f001c6644006800c001600280048008000e00180028004000600080008000 else (if page<2 then 0x134026404c0097012c025404a0093012400b0048008f011c0234046008b0112020c03d807a00f201e003b807600ea01d0039807200e201c0037806e00da01b0035806a00d201a0033806600ca0190031806200c2018002f805e0086017402e005b00b4016002b805500a40144027804e009a0130025804a else 0xfc036006b80d601aa035006900d101a0010001f00cf019a033006580ca0192032006380c60188030c06080c0017602fca7100be017802f405d00b9016e02d805a80b4015802c805880b0015e02b8056807d00f802ac05500a90150029c01a00a60066029405200a301440284050009f013c027404e009b)) else (if page<4 then 0x100045808a8114022604480888110021e0438086810c021604280848108020e041808281040206040803f8101020003fc07f00fd01f803ec07d00f901f003dc07b00f501e803cc07900f101e003bc07700ed01d803ac07500e901d0039c07300e501c8653407080e001be037806e80dc01b6036806c80d3 else (if page<5 then 0x2aa05500a9815202a205400a6014b029405200450146028a03380a10140028204fc09f013d027004f009b813a012204ec09c8136026a04d00998132026204c0044012f025c04b4096012b025402180428129010804a0041012701020494092012302440484090011f023c047408e011b0234046408c0117 else 0x32206400c7818e031a06300c5818901c406200c38186030a06100c18182030206000bf817e02fa05f00a1817b02f405e40bc017702ec05d40ba017302e405c40b8016f02dc05ac0b6816c00b205a80b4816802ce05980b2816402c605880b0816000ac057c0af015d02b801500ad815a02b205600ab8156))) else (if page<9 then (if page<7 then 0x3a007380e681cc039607280e481c8038e07180e281c4033e053c0e181c2038207000df81be037805380dd81bd029a06e80dc81b8036e06d80da81b4036606c80d881b0035e06b80d681ac035606a80d481a8034e06980d281a4034606880d081a0033c06740ce019b033406640cc0197032c06540ca0193 else (if page<8 then 0x4260848108020f041c0834104820c041608281040207040c081410202030404080410001ff03fc07f40fe01fb03f407e40fc01f703ec07d40fa01f303e407c40f801ee03da07b00f581ea03d2079c0f301e503c8078c0f101e103c0077c0ef01dd03b8076c0ed01d903b0075c0eb01d503a8074c0e901d1 else 0x4b0095c12b025504a8094c129025104a0093c127024d049409241240247048c090c1210241048008fc11f023d047808ec11d0239047008dc11b0235046808cc1190231046008bc117022d045808ac115198e045208a011382250448088c11102210440087c10f021d0438086c10d02190430085c10b0215)) else (if page<10 then 0x5260a44148028f051c0a2c146828c05140a241440287050c0a14142028305040a04140027f04fc09f413e027b04f409e413c027704ec09d413a027304e409c4138026f04dc09b4136026b04d409a4020963804cc099413182641c522e6c01d826204c2098001b825f006a4eac12f025d04b8096c12d0259 else (if page<11 then 0x5940b2415c024c05900ac816382c6058a0b1016182c205820b0053082a3057e0af815e82bc05760ae815c82b7056c0ad415a02b305620ac015782ae055a0ab015582aa05520aa015382a6054a0a9015102a100a60a8014f8050053c0a7414e029b05340a645c8829832f4666ccc18297052c0a5414a0e06 else 0x6100c1c18303052bf20c10181830206020c0017f82fe05fa0bf017d82fa05f20be017b82f605ea0bd017982f205e20bc017782ee05da0bb017582ea05d20ba017382e605ca0b9017182e205c20b8016f82de05ba0b7016d82da05b20b6016b82d605aa0b5016982d205a20b4016782ce059a0b301658c9e)))) else (if page<18 then (if page<15 then (if page<13 then 0x6940d241a40347068c0d14113034406860d041a0033f067c0cf419e033b06740ce419c0337066c0cd0199833206620cc0197832e065a0cb0195832a04960ca41940327064c0c94192032306440c84190031f063a0c7018d031906300c5c18b031506280c4c189031106200c3c122830e04880c341860309 else (if page<14 then 0x7140e241c40387070c0e141c2038307040e041bb838006fe0df81be837c06f60de81bc837806ec0dd41ba037306e40dc41b8036f06dc0db41b6035606d60da81b4836806ce0d981b2836406c60d881b0836011ee0d7c1af035d06b80d6c1ad035906b00d5c1aa835406a60d441a8034f069c0d341a6034b else 0x7940f241e403c7078c0f141e203c307840f041e003bf077c0ef41de03bb07740ee41dc03b7076c0ed41da03b307640ec41d803af075c0eb41d603ab07540ea41d403a7074c0e941d203a307440e841d0039f073c0e741ce039b07340e641cc0397072c0e541ca039307240e441c8038f071c0e341c6038b)) else (if page<16 then 0xcae101c20304050808100c201040107fe100021883fe07fa0ff01fd83fa07f20fdc1fc03f607ea0fd01f983f207e20fc01f783ee07da0fb01f583ea07d20fa01f383e607ca0f901f183e207c20f800f403df07bc0f741ee03db07b40f641ec03d707ac0f541ea03d307a40f441e803cf079c0f341e603cb else (if page<17 then 0x614111822284440166110c2210441088010fc21f043d087810ec21c95d9087010dc21b0435086810cc219157f086010bc217042d085810ac21504290850109c21304250848108c21104210840107c20f041d0838106c20d04190830105c20b0415082610482088410081e1038206840c081610282048408 else 0x8f411e423c047732ee661423b047508e811cc239047008e266347138267063c11bca77046e08d611b0235046908d0119c21d046608ca1190231846208c2118022f845e08b8116c22d045908b0115c22b030b08a8115422980c51df4114822880c208a0113c227044c089611282248448088e02e0cbb1974))) else (if page<21 then (if page<19 then 0x96812cc25784b2096212c025704ad095812ac25504a90950129c25304a50948128c24d84a208ba128024f849e093a1270523849a0932126024b997d092c125424a00e3092612482488490091e1238245048d0918122c2448488090e1218242848408da120c2410481090011fccbf997c08fc11f423e047b else (if page<20 then 0x9ea13d027984f209e213c027784ee09da13b027595cc09d413a427404e709cc139427204e309c4138427004df09bc137426e04db09b4136426c04d709ac135026984d209a2134026784ce099a133026584ca0992132026384c6098a131026184c2098212fc25f04bd097812ec25d04b9097012dc25b04b5 else 0xa6414c4298052f0a5c14b4296052b0a5414a429405270a4c149429205232e78148829085200a3e147828e8f7003de147028d851a0a32146028b85160a2a145028985120a221440287850e0a1a1430285850a0a12142028385060a0a141028185020a02140027f84fe09fa13f027d84fa09f213e027b84f6)) else (if page<23 then (if page<22 then 0xae215ac2b8056f0adc15b42b6056a0ad215a02b385660aca15902b185620ac215802af855e0aba15702ad855a0ab215602ab85560aaa15502a985520aa215402a7854e0a9a15302a5854a0a92152060b85470a8c15142a205430a8415042a0053f0a7c14f429e053b0a7414e429c05370a6c14d429a0533 else 0xb605b082d485af0b5c16b42c985ac0b5616a82d405a70b2016982d285a40b4616882d081260b40167c2cf059d0b38166c2cd05990b30165c2cb05950b2816482c8858f0b1c16342c6058b0b0e16282c485880b0c16082c285840b0616042c0057f0afc15f42be057b0ae815e82bc05770aec15d42b98572) else (if page<24 then 0xbe017bc2f705ed0bd817a82f485e80bce17982f285e40bc617882f085e00bbe16c42ef05dd0bb8176c2ed05d90bb0175c2eb05d50ba8174c2e905d10ba0173c2e705cd0b98172c2e505c90b90171c2e305c50b88170c2e105c10b8016fc2df05bd0b7816ec2dd05b90b7016dc04385b60b6a16d02d985b2 else 0xc5e18b8316862c0c5618a831486280c4e189831286240c46188831086200c3e187830e861c0c36186830c86180c2e185830a86140c26184830886100c1e1838306860c0c16182830486080c0e181830286040c06180830086000bfe17f82fe85fc0bf617e82fc85f80bee17d82fa85f40be617ac2f905f1))))) else (if page<38 then (if page<31 then (if page<28 then (if page<26 then 0xcd819ac3350669332c664033406670ccc199433206630cc4198470386600cbe197832e8a323342197032d865a0cb2196032b06550ca8194c32886500c9e1938326864c0c96192832486480c8e191832286440c86190832086400c7e18f831e863c0c7618e831c86380c6e18d831a86340c6618c83188630 else (if page<27 then 0xd521aa035386a60d4a128435206a306361a883508f710d401a7c34f069b0d3a1a7034d06990d301a5c34b06950d281a4c34906910d201a3c347068d0d181a2c34506890d101a1c34306850d081a0c341044d0d0019f833e867c0cf619e833c86780cee19d833a86740ce619c83388670098019bc337066d else 0xdd6051037506e90dd01b9c37306e50dc81b8c37106e10dc01b7c36f06dd0db81b6c36d06d90db01b5c36b06d40da61b4836886d00d9e1b3836486cd0d981b2c36506c80d8c1b1436206c30d841b0436006bf0d7c1af035d86ba0d721ae035b86b60d6a1ad035986b20d621ac035786ae0d5a1ab035586aa)) else (if page<29 then 0xe541ca439407270e4c1c9439207230e441c84390071f0e3c1c7438e071b0e341c6438c07170dfa1c5838a87140e261c4838887100e1e1c38386870c0e161c2838487080e0e1c1838207050e061c0838087000dfe1bf837e06fb028e1be837c86f80dee1bd837a86f40de61bc837886f00dde1bb837686ec else (if page<30 then 0xed41da43b387680ecc1d943b207630ec41d843b0075f0ebc1d743ae075b0eb41d603ac87570eac1d543aa07530ea41d443a8074f0e9c1d343a6074b0e941d243a407470e8c1d143a207430e841d043a0073f0e7c1cf439e073b0e741ce439c07370e6c1cd439a07330e641cc4398072f0e5c1cb4396072b else 0xf521ea03d387a60f4a1e903d187a20f421e803cf879e0f3a1e703cd879a0f321e603cb87960f2a1e503c987920f221e403c7878e0f1a1e303c5878a0f121e203c387860f0a1e103c187820f021e003bf877e02921df43be077b0ef41de43bc07770ee81dd83ba87730ee41dc43b8076f0edc1db43b5876c))) else (if page<34 then (if page<32 then 0xfd41fa43f407e70fcc1f943f207e20fc21f803ef07df0fba1f703ed87da0fb209a03eb87d60faa1f503e987d20fa21f403e787ce0f9a1f303e587ca0f921f203e387c60f8a1f103e187c20f821f003df87be0f7a1ef03dd87ba0f721ee03db87b60f6a1ed03d987b20f621ec03d787ae0f5a1eb03d507ab else (if page<33 then 0x104e20984128824104620884108820103e207840e881c1036204840d08191030205c40b08151028204c4088810101e20383f1880d1018202c40508090828202040388060ff0201440208031004200440007ff0ffc1ff43fe07fb0fee1fe83fc87f60fea45e43fa07f30fe41fc43f807ef0fdc1fb43f607eb else 0x10cc2194432086310c42184430085f10bc217442e085b10b4216442c085710ac215442a085310a42144428084f33042138426884c109621284248848108e21184228844108621084208840107e20f841e883c107620e841c8838106e20d841a8834106620c84188830105e20b8416882c105620a84148828)) else (if page<36 then (if page<35 then 0x114c229445208a311442284450089f113c227444e08991136226844c0897112c225444a089311242244448088f111c2234446088b111422244440887110c2214442088311042204440087f10fc21f443e087b10f421e443c087710ec21d443a087310e421c4438086f10dc21b4436086b10d421a44340867 else 0x11ca239047188e211c21b1c47008df11bc237446e08db11b4236446c08d711ac235446a08d311a4234446808cf119c233446608cb1194232446408c7118c231446208c31184230446008bf117c22f445e08bb117422e445c08b7116c22d445a08b3116422c445808af115c22b445608ab115422a445408a7) else (if page<37 then 0x1248248c49109211240247c48f091d1238246c48d09191230245c48a89161228244c48909111220243c487090d1218242c48509091210241c48309051208240c4810901120023fc47f08fd11f823ec47d08f911ec23d447a08f311e423c447808ef11dc23b436a88ec11d623a819a88e911d05b2c47388e6 else 0x12ca25904b1896212c225804af895e12ba25704ad895a12b225604ab895612aa25504a9895212a225404a7894e129a25304a5894a129225204a38946128a25104a189421282250049f893e127a24f049d893a127224e049b8936126a24d04998932125224c4498092f125c24b4496092b1250249c4930925)))) else (if page<44 then (if page<41 then (if page<39 then 0x1350269c4d309a51348268c4d109a11340267c4cf099d1338266c4cb8996132a26504c98992132226404c7898e131a263089f898a131226204c38986130a26104c18982130226004bf897e12fa25f04bd897a12f225e04bb897612ea25d04b9897212e225c04b7896e12da25b04b5896a12d225a033f8966 else (if page<40 then 0x13ce27884f309e513c227904f189e013be27784ee89dc13b627684ec89d813aa27504e989d213a227404e789ce139a27304e589ca137627244cc09c8135c26ac4e389c6138a27104e189c2138227004df89be137a26f04dd09b9137026dc4db09b5136826cc4d909b1136026684cc89af135a26b04d509a9 else 0x234028885108a20143e287850e8a1c1436286850c8a18282c285c50b0a151428284c5090a111420275c5078a0e141a28300c50a0b141428245040a07140c28145020a031404280450009ff13fc27f44fe09fb13f427e44fc09f713ec27d44fa09f313e427c44f809ef13dc27b44f609d613d627a84f489e8)) else (if page<42 then 0x14c4298052f8a5e14ba297052d8a5a14b2296052b8a5614aa29505298a5214a229405278a4e149a29305258a49149065f85230a451488290c5210a411494290051f8a3e131628f451e0a3b147428e451c0a37146c28d451a06bd042228c45180a2f145c28b45160a2b145428a45140a27144c28945120a23 else (if page<43 then 0x15462a885508aa0153e2a7854e8a9c15362a6854c8a98152e2a5854a8d4a15282a4c5490a9115202a3c5470a8d15182a2c5450a8915102a1c5430a8515082a0c5410a81150029fc53f0a7d14f829ec53d0a7914f029dc53b0a7514e829cc5390a7114e029bc5360a6e14da29ac5350a6914d0299c0c90a66 else 0x15c42b845700adf15bc2b7456e08f815b62b6856c8ad815ae2b5856a8ad415a62b485688ad0159e2b385668acc15962b285648ac8158e2b185628ac415862b085608ac0157e2af855e8abc15742aec55c8ab8156e2ad855a8ab415662ac85588ab0155e2ab85568aac15562aa85548aa8154e2a985528aa4))) else (if page<47 then (if page<45 then 0x16462c845900b1f163c2c7458e0b1b16342c6458c0b17162c2c5458a0b1316242c445880b0f161c2c345860b0b16142c245840b07160c2c145820b0316042c045800aff15fc2bf457e0afb15f42be457c0af715ec2bd457a0af315e42bc45780aef15dc2bb45760aeb15d42ba45740ae715cc2b945720ae3 else (if page<46 then 0x16c82d8c3ec0b6116c02d785af8b5d16b82d6c5ad0b5916b02d5c5ab0b5416aa2d4c5a90b5116a02d3c5a70b4d16982d2c5a50b4916902d1c5a30b4416862d085a08b40167e2cf859e8b3c16762ce859c8b38166e2cd859a8b3416662cc85988b30165e2cb85968b2c16562ca85948b28164e2c985928b24 else 0x17482e8c5d10ba117402e7c5cf0b9d17382e685320b9917302e5c5cb0b9517282e4c5c90b90171e2e385c68b8c17162e285c48b88170e2e185318b8517082e0c5c10b8117002dfc5bf0b7d16f82dec5bd0b7916f02dd85bb8b7516e82dcc5b90b7116e02dbc5b70b6d16d82dac5b50b6916d02d9c5b30b65)) else (if page<49 then (if page<48 then 0x17c82f8c5f10be117c02f7c5ef0bdd17b82f6c5ed0bd917b02f5c5eb0bd517a82f4c5e90bd117a02f3c5e70bcd17982f2c5e50bc917902f1c5e30bc517882f0c5e10bc117802efc5df0bbd17782eec5dc8bb8176e2ed85da8bb417662ec85d88bb0175e2eb85d68bac17562ea85d48ba8174e29945d30ba5 else 0x184a30906118c221842308060f8c1e183a307060d8c1a1832306060b0c151828304c6090c11181e30406070c0d1818302c6050c091810301c6030c051808300c6010c0118002ffc5ff0bfd17f82fec5fd0bf917f02fdc5fb0bf517e82fcc5f90bf117e02fbc5f70bed17d82fac5f50be917d02f9c5f30be5) else (if page<50 then 0x18ca31906318c6218c2318062f8c5e18ba317062d8c5a18b2316062b8c5618aa31506298c4d18a431446280c4f189c31306258c4a189231206238c46188a31106218c421882310061f8c3e187a30f061d8c3a187230e061b8c36186a30d06198c32186230c06178c2e185a30b06158c2a185230a06138c26 else 0x1948328c6510ca11940327c64e8c9c1936326864c96391930325c64b0c951928324c6490c91191a32406478c8e1918322c6450c89330c32206438c86190a32106418c821902320063f8c7e18fa31f063d8c7a18f231e063b8c7618ea31d06398c7218e231c06378c6e18da31b06358c6a18d231a06338c66)))))) else (if page<77 then (if page<64 then (if page<57 then (if page<54 then (if page<52 then 0x19c8338c6710ce119c0337c66f0cdd19b8336c66d0cd919b0335c66b0cd519a8334c6690cd119a0333c6670ccd1998332c6638cca199233206630cc51988330c6610cc1198032fc65f0cbd197832ec65d0cb9197032dc65b0cb5196832cc6590cb1196032bc6570cad195832ac6550ca91950329c6530ca5 else (if page<53 then 0x1a48348c6910d211a40347c68f0d1d1a38346c68d0d191a30345c68b0d151a28344c6890d101a1e34386868d0c1a1634286848d081a0e34186828d041a0634086808d0019fe33f867e8cfc19f633e867c8cf819ee33d867a8cf419e633c86788cf019de33b86768cec2b8833ac6750ce919d0339c6730ce5 else 0x1aca35906b18d621ac235806af8d5e1aba35706ad8d5a1ab235606ab82921aac35546aa0d531aa435446a80d4f1a9c35346a60d4b1a9235206a30d451a88350c6a10d411a8034fc69f0d3d1a7834ec69d0d391a7034dc69b0d351a6834cc6990d311a6034bc6970d2d1a5834ac6950d291a50349c6930d25)) else (if page<55 then 0x1b4e36986d28da41b4636886d08da01b3e36786ce8d9c1b3636686cc8d981b2e36586ca8d941b2636486c88d901b1e36386c68d8c1b1636286c48d881b0e36186c28d841b0636086c08d801afe35f86be8d7c1af635e86bc8d781aee35d86ba0d731ae435c46b80d6f1adc35b46b58d6a1ad235a06b38d66 else (if page<56 then 0x1bc8378c6f10de11bc0377c6ef0ddd1bb8376c6ed0dd91bb0375c1a10dd61baa37506e98dd21ba237406e78dce1b9a37306e58dca1b9237206e38dc61b8a37106e18dc2331837046e00dbf1b7c36f46de0dbb1b7436e40e78db81b6e36d86da8db41b6636c86d88db01b5e36b86d68dac1b5636a86d48da8 else 0x1c48388c71111af1c42388070f8e1e1c3a387070d8e1a1c32386070b8e161c2a38507098e121c2238407078e0e1c1a6688706197b1c1638287048e081c0a37fc7020dfd1c0437f86fe0e011c0037ec6fd0df91bf037dc6fb0df51be837cc6f90df11be037bc6f70ded1bd837ac6f50de91bd0379c6f30de5))) else (if page<60 then (if page<58 then 0x1cc439847300e5f1cbc397472e0e5b1cb4396472c0e571cac395472a0e531ca439447280a331c9e66047270e4d1c98392c7250e491c90391c7230e451c88390c7210e411c8038fc71f0e3d1c7838ec71d0e391c7038dc71b0e351c6838cc7190e311c6038bc7170e2d1c5838accca0e2a1c50389492719a0 else (if page<59 then 0x1d443a847500e9f1d3c3a7474e0e9b1d343a6474c0e971d2c3a5474a0e931d243a447480e8f1d1c3a347460e8b1d143a247440e871d0c3a147420e831d043a047400e7f1cfc39f473e0e7b1cf439e473c0e771cec39d473a0e731ce439c47380e6f1cdc39b47360e6b1cd439a47340e671ccc39947320e63 else 0x1dc43b847700edf1dbc3b7476e0edb1db43b6476c0ed71dac3b5476a0ed31da43b447680ecf1d9c3b347660ecb1d943b247640ec71d8c3b147620ec31d843b047600ebf1d7c3af475e0ebb1d743ae475c0eb71d6c3ad475a0eb31d643ac47580d751d5c3ab47560eab1d543aa47540ea71d4c3a947520ea3)) else (if page<62 then (if page<61 then 0x1e463c887908f201e3e3c7878e8f1c1e363c6878c8f181e2e3c5878a8f141e263c487888f101e1e3c387868f0c1e163c287848f081e0e3c187828f041e063c087808f001dfe3bf877e8efc1df63be477c0ef71dec3bd477a0ef31de43bc47780eef1ddc3bb47760eeb1dd43ba47740ee71dcc3b947720ee3 else 0x1ec43d847b00f5f1ebc3d747ae0f5b1eb43d647ac0f571eac3d547aa0f531ea43d447a80f4f1e9c3d347a60f4b1e943d247a40f471e8c3d147a20f431e843d047a00f3f1e7c3cf479e0bba1e763ce879c8f381e6e3cd879a8f341e663cc87988f301e5e3cb87968f2c1e563ca87948f281e4e3c987928f24) else (if page<63 then 0x1f603eb87d68fac1f563ea47d20fa31f423e807cf8b221f3c3e607cb8f961f2a3e507c98f921f223e407c78f8e1d5e3e2c7c50f891f103e1c7c30f851f083e0c7b78f821f023e007bf8f7e1efa3df07bd8f7a1ef23de07bb8f761eea3dd07b98f721edc3db47b60f6b1ed43da47b40f671ecc3d947b20f63 else 0x20003ffc7ff0ffb1ffa3ff07fd0ff91ff03fdc7fb0ff51fe83fcc7f90ff11fe03fbc7f70fed1fd23fa07f30fe21fbe3f707f28f9b1fc63f847f00fde1fba3e747ed0f9c1fb23f607eb8fd61f9a3f407e78fce1f983f2c7e50fc41f863f087e08fc01f7e3ef87dd8fb91f703edc7db0fb51f683ecc7d90fb1)))) else (if page<70 then (if page<67 then (if page<65 then 0x1f4c41308251047208c411482190442084410081f9041207c40f481e103a20723e9481b90361f4440d481a1033206440c4818102f205c40b4816102a205240a0813902620264094812102320444084810101f203c407480910112020403c807100d2018402c80510092010401c80310052008400c8011001 else (if page<66 then 0x210e42187de10851f74421084190822102420083f907720fa41f083d107920f041d880a907520e841cc839107120e041bc837106d20d841ac835106920d0419c832906620c84050831906220c2418082f905e20b2417482e105b20b4416082b905620aa41507d4105320a43e9c82590512090413c8281049 else 0x2182430085f90be217a42ec85e10ba21723f247e410b8216e42d885a8fc7216842cc8590fc6216242c07e290af215842b885690ab215242a885410a7214c429485210a321444284850109f213c427484e109b212e426884c9098212c425484a1093212434448489090211e3ef4847108d211642288449088)) else (if page<68 then 0x21f043dc87b10f521e843cc87910f121e043bc87710ed21d843ac875101921d243a087390e621ca439087190e221c243807018fd51fa83f4c7e910df21b8437886e90db1fa2436086d10d921ae435886a90d421a64348868908c21a0433486790ce2198432c86510c92190431c80b90c6218a431086190c2 else (if page<69 then 0x226644c88989130225e44b8896912c225644a88949128224e44987f611252248448c89111211fd644807f5101c1fce447c88f111d2238445c88a911b2234446488c111622284448889901b222244407d5110b221e443488511092210441c88311052208440c8811101220043fc87e90fe21f843ec87d10f9 else 0x22e645c88b8917022de45b88b6916c22d645a88b4916822ce45988b2916422c445847d78f8c22be45788ae915022b8456c8ad115922b0455c8ab115522a8454c8a91151229e45388a6914c229645288a41147228c45148a21143228445041a91140227c44f489d8f9a22743e6489c9138226e44d889a9134))) else (if page<73 then (if page<71 then 0x236446c48d811ae235a46b08d591aa235246a08d391a6234a46908d191a22342467c8cf119d2338466c8cd11991fc83f6c8cc1197232c46548ca1989232646488c89190231e46388c6918c231646288c41189230e46188c29182230246108c1918022fe45f88be917c22f445eccbc917822ee45d88ba9174 else (if page<72 then 0x23e047bc80d11ee23da47b08f591ea23d247a08f3101823ca47908f191e223c247808ef91de23ba47708ed91da23b247608eb91d623aa47508e9901623a447448e811cf239c47348e611cb239447248e411c7238c47148e211c3238447048e011bf237c46f48de11bb237446e48dc11b7236c46d48da11b3 else 0x245e48b8916922c245648a89149228244c489491212231a8e4888910121f242c486090e003d16c4486c90d0f8d242e259c90a9214242644f090912112420483c907120d2418482c90512092410481c90312052408480c9011201240047fc8ff11fd23f847ec8fd11f923f047dc8fb11f523e847cc8f911f1)) else (if page<75 then (if page<74 then 0x24e049bc937126d24d849ac935126924d0499c933126524c8498c931126124c0497c92f125d24b8496c92d125924b0495c92b125524a8494c929125124a0493c926924c2494492c9249248248e49189229244248649089209240247e48f891e9227247848e891c9238246e48d891a9234246648c89189230 else 0x255c4ab495612ab25544aa495412a7254c4a9495212a325444a84950129f253c4a7494e129b25344a648159298252e4a5894a929425264a489489290251e4a38946928c25164a289449288250e4a18942928425064a08940928024fe49f893e927c24f649e893c927824ee49d88a4927524e849cc9391271) else (if page<76 then 0x25d04ba497392e625ca4b9097192e225c24b8096f92de25ba4b7096d92da25b24b6096b92d625aa4b5096992d222c04b44968104e209a4b3c96712cd25984b2c965121e25924b1c96312c520764b1081c12c325844b0496012bf257c4af495e12bb25744ae495c12b7256c4ad495a12b325644ac495812af else 0x264c4c94992132326444c84990131f263c4c7498e131b26344c6498c1317262c4c5498a131326244c44988130f261c4c34986130b26144c249841307260c4c14982130326044c0498012ff25fc4bf497e12fb25f44be497c12f725ec4bd497a12f325e44bc483f107b25e04bbc97712ed22c64bb097592ea))))) else (if page<90 then (if page<83 then (if page<80 then (if page<78 then 0x26cc4d949b2136326c44d849b0135f26bc4d749ae135b26b44d649ac135726ac4d549aa135326a44d449a8134f269c4d349a6134b26944d249a41347268c4d149a2134326844d049a0133f267c4cf499e133b26744ce499c1337266c4cd499a133326644cc4998132f265c4cb0996932b26544ca49941327 else (if page<79 then 0x274c4e949d213a327444e849cf939e273a4e709cd910c27324e609cb9396272a4e509c9939227224e40cba938f271c4e349c6138b27144e249c41387270c4e149c2138327044e049c0137f26fc4df49be137b26f44de49bc137726ec4dd49ba137326e44dc49b8136f26dc4db49b6136b26d44da49b41367 else 0x27cc4f949f213e327c44f849f013df27bc4f749ee13db27b44f649ec13d727ac4f549ea13d327a44f449e813cf279c4f349e613cb27944f249e413c7278c4f149e213c327844e809e093c0277e4ef89de93bc27764ee89dc93b8276e4ed89da93b4275c4ecc9d913b127604ebc9d68579275848ec9d493a8)) else (if page<81 then 0x284e5098a12942428465088a109420283e5078a0e941c28365068a0c9418282e5054a0a141328245044a08140f281c5034a06140b28145024a041407280c5014a02140328045004a0013ff27fc4ff49fe13fb27f44fe49fc13f727ec4fd49fa13f327e44fc49f80d6c27dc4fb49f613eb27d44fa49f413e7 else (if page<82 then 0x28c8518ca31146128c0517ca2f145d28b8516c713145a28b25160a2b945628aa5150a29945228a251405a2944f289c5134a26144b28945124a241447288c5114a22144328845104a20143f287c50f4a1e143b287450e4a1c1437286c50d4a1a11e7286650c8a189430285e50b8a16942c285650a8a149428 else 0x294a524ca5194a229425280a4f949e293a5270a4d949a29325260a4b9496292a1a04a4a149229225240a47948e291a5230a45948a29125220a439486290a5210a4194822902520026a947f28f851eca3d147928f051dca3b147528e851cca39147128e051bca37146d28d851aca35146928d0519ca331465))) else (if page<86 then (if page<84 then 0x29ca5390a7194e129c0537ca6f14dd29b8536ca6d14d929b0535ca6b14d5221c5350a6994d229a25340a6794ce299a5330a6594ca29925320a6394c6298a5310a6194c229825300a5f94be297a52f0a5d94ba297252e0a5b94b6296a52d0a5994b2296252c0a5794ae295a52b0a5594aa295252a0a5394a6 else (if page<85 then 0x2a48548ca9115212a40547ca8f151d2a38546ca8d15192a30545ca8b15152a28544ca8915112a20543ca87150d2a18542ca85150927de5420a8392192a0c53b0a8294eb2a08540ca7495022a025400a7f94fe29fa53f0a7d94fa29f253e0a7b94f629ea4ea8a7993a729e253c0a7794ea259053a0a7394e6 else 0x2ac65588ab095602abe5578aae955c2ab65568aac95582aae5558aaa95542aa65548aa895502a9e5538aa6954c2a965528aa495482a8e5518aa295442a865508aa0954028fa54fca9f153d2a7854eca9d15392a7054dca9b15352a6854cca9915312a6054bca97152d2a5854aca9515292a50549ca931525)) else (if page<88 then (if page<87 then 0x2b465688ad095a02b3e5678ace959c2b365668acc95982b2e5658aca95942b265648ac895902b1e5638ac6958c2b165628ac495882b0e5618ac295842b065608ac095802ade55f8abe957c2af655e8abc95782aee55d8aba95742ae655c8ab8957028fc55b8a76956c2ad655a8ab495682ace5598ab29564 else 0x2bc8578caf115e12bc0577caef15dd2bb8576caed14f42bb0575caeb15d52ba8574cae915d12ba0573cae715cd2b965728ad295c92b90571cae315c52b865708ae095c02b7e56f8ade95bc2b761948add15b92b5a53c8adb95b62b6a56d0ad995b22b625690ad815af2b5c56b0ad595aa2b5256a0ad395a6) else (if page<89 then 0x2c465888b1096202c3e5878b0e961c2c365868b0c96182c2e5858b0a96142c265848b0896102c1e5838b06960c2c165828b0496082c0e5818b0296042c065808b0096002bfe57f8afe92212bf857ec9cd15f82bee57d8afa95f42be657c8af895f02bde57b8af695ec2bd657a8af495e82b70579caf315e5 else 0x2cc65988b3096602cbe5978b2e965c2cb65968b2c96582cae5958b2a96542ca65948b2896502c9e5938b26964c2c965928b2496482c8e5918b2296442c865908b2096402c7e58f8b1e963c2c7658e8495121d2c6e58d8b1a96342c6658c8b1896302c5e58b8b16962c2c5658a8b1496282c4e5898b129624)))) else (if page<96 then (if page<93 then (if page<91 then 0x2d465a88b5096a02d3e5a78b4e969c2d365a68b4c96982d2e5a58b4a96942d265a48b4896902d1e5a38b46968c2d165a28b4496882d0e5a18b4296842d065a08b4096802cfe59f8b3e967c2cf659e8b3c96782cee59d8b3a96742ce659c8b3896702cde59b8b36966c2cd659a8b3496682cce5998b329664 else (if page<92 then 0x2dc65b88b7096e02dbe5b78b6e96dc2db65b68b6c96d82dae5b58b6a96d42da65b48b6896d02d9e5b38b6696cc29485b28b6496c82d8e5b18b6296c42d8655b4b6096c02d7e5af8b5e96bc2d765ae8b5c96b82d6e5ad8b5a96b42d665ac8b5896b02d5e5ab8b5696ac2d565aa8b5496a82d4e5a98b5296a4 else 0x2e445c84b90171f2e3c5c74b8e171b2e345c64b8c17172e2c5c54b8a17132e245c44b88170f2e1c5c3410a170c2e165c28b8497082e0e5c18b8297042e065c08b8097002dfe5bf8b7e96fc2df65be8b7c96f82dee5bd8b7a96f42de65bc8b7896f02dde5bb8b7696ec2dd65ba8b7496e82dce5b98b7296e4)) else (if page<94 then 0x2ec45d84bb0175f2ebc5d74bae175b2eb45d64bac17572eac5d54baa17532ea45d44ba8174f2e9c5d34ba6174b2e945d24ba417472e8c5d14ba217432e845d04ba0173f2e7c5cf4afd173b2e745ce4b9c17372e6c5cd4b9a17332e645cc4b98172f2e5c5cb4b96172b2e545ca4b9417272e4c5c94b921723 else (if page<95 then 0x2f445e84bd0179f2f3c5e74bce179b2f345e64bcc17972f2c5e54bca17932f245e44bc8178f2f1c5e34bc6178b2f145e24bc417872f0c5e14bc217832f045e04bc0177f2efc5df4bbe177b2ef45de4bbc17772eec5dd4bba17732ee45dc4bb8176f2edc5db4bb6176b2ed45da4bb417672ecc5d94bb21763 else 0x2fc45f84bf017df2fbc5f74bee17db2fb45f64bec17d72fac5f54bea17d32fa45f44be817cf2f9c5f34be617cb2f945f24be417c72f8c5f14be217c32f845f04be017bf2f7c5ef4bde17bb2f745ee4bdc17b72f6c5ed4bda17b32f645ec4bd817af2f5c5eb4bd617ab2f545ea4bd417a72f4c5e94bd217a3))) else (if page<99 then (if page<97 then 0x30446084c10181f303c6074c0e181b30346064c0c1817302c6054c0a181330246044c08180f301c6034c06180b30146024c041807300c6014c02180330046004c0017ff2ffc5ff4bfe17fb2ff45fe4bfc17f72fec5fd4bfa17f32fe45fc4bf817ef2fdc5fb4bf617eb2fd45fa4bf417e72fcc5f94bf217e3 else (if page<98 then 0x30c46184c30185f30bc6174c2e185b30b46164c2c185730ac6154c2a185330a46144c28184f309c6134c26184b30946124c241847308c6114c22184330846104c20183f307c60f4c1e183b307460e4c1c1837306c60d4c1a1833306460c4c18182f305c60b4c16182b305460a4c141827304c6094c121823 else 0x31446284c50189f313c6274c4e189b31346264c4c1897312c6254c4a189331246244c48188f311c6234c46188b31146224c441887310c6214c42188331046204c40187f30fc61f4c3e187b30f461e4c3c187730ec61d4c3a187330e461c4c38186f30dc61b4c36186b30d461a4c34186730cc6194c321863)) else (if page<101 then (if page<100 then 0x31c46384c7018df31bc6374c6e18db31b46364c6c18d731ac6354c6a18d331a46344c6818cf319c6334c6618cb31946324c6418c7318c6314c6218c331846304c6018bf317c62f4c5e18bb317462e4c5c18b7316c62d4c5a18b3316462c4c5818af315c62b4c5618ab315462a4c5418a7314c6294c5218a3 else 0x32446484c90191f323c6474c8e191b32346464c8c1917322c6454c8a191332246444c88190f321c6434c86190b32146424c841907320c6414c82190332046404c8018ff31fc63f4c7e18fb31f463e4c7c18f731ec63d4c7a18f331e463c4c7818ef31dc63b4c7618eb31d463a4c7418e731cc6394c7218e3) else (if page<102 then 0x32c66588cb0996032be6578cae995c32b66568cac995832ae6558caa995432a66548ca89950329e6538ca6194b32946524ca41947328c6514ca2194332846504ca0193f327c64f4c9e193b327464e4c9c1937326c64d4c9a1933326464c4c98192f325c64b4c96192b325464a4c941927324c6494c921923 else 0x32e665c8cb8997032de65b8cb6996c32d665a8cb4996832ce6598cb29964))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5696 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5760 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5824 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5888 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5952 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6016 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6080 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6144 : ∀ i : Fin 64, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6208 : ∀ i : Fin 64, wantedMask (6208+i.val)=outRhs (6208+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6272 : ∀ i : Fin 64, wantedMask (6272+i.val)=outRhs (6272+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6336 : ∀ i : Fin 64, wantedMask (6336+i.val)=outRhs (6336+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6400 : ∀ i : Fin 64, wantedMask (6400+i.val)=outRhs (6400+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6464 : ∀ i : Fin 64, wantedMask (6464+i.val)=outRhs (6464+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6528 : ∀ i : Fin 16, wantedMask (6528+i.val)=outRhs (6528+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.u25Bank54760]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<6544) : wantedMask i=outRhs i := by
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
  · by_cases hh77 : i<4928
    · by_cases hh64 : i<4096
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
          · by_cases hh62 : i<3968
            · by_cases hh61 : i<3904
              · have h := outPg3840 ⟨i-3840,by omega⟩
                rw [show 3840+(i-3840)=i by omega] at h
                exact h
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
      · by_cases hh70 : i<4480
        · by_cases hh67 : i<4288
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
        · by_cases hh73 : i<4672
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
          · by_cases hh75 : i<4800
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
              · have h := outPg4864 ⟨i-4864,by omega⟩
                rw [show 4864+(i-4864)=i by omega] at h
                exact h
    · by_cases hh90 : i<5760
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
          · by_cases hh88 : i<5632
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
              · have h := outPg5696 ⟨i-5696,by omega⟩
                rw [show 5696+(i-5696)=i by omega] at h
                exact h
      · by_cases hh96 : i<6144
        · by_cases hh93 : i<5952
          · by_cases hh91 : i<5824
            · have h := outPg5760 ⟨i-5760,by omega⟩
              rw [show 5760+(i-5760)=i by omega] at h
              exact h
            · by_cases hh92 : i<5888
              · have h := outPg5824 ⟨i-5824,by omega⟩
                rw [show 5824+(i-5824)=i by omega] at h
                exact h
              · have h := outPg5888 ⟨i-5888,by omega⟩
                rw [show 5888+(i-5888)=i by omega] at h
                exact h
          · by_cases hh94 : i<6016
            · have h := outPg5952 ⟨i-5952,by omega⟩
              rw [show 5952+(i-5952)=i by omega] at h
              exact h
            · by_cases hh95 : i<6080
              · have h := outPg6016 ⟨i-6016,by omega⟩
                rw [show 6016+(i-6016)=i by omega] at h
                exact h
              · have h := outPg6080 ⟨i-6080,by omega⟩
                rw [show 6080+(i-6080)=i by omega] at h
                exact h
        · by_cases hh99 : i<6336
          · by_cases hh97 : i<6208
            · have h := outPg6144 ⟨i-6144,by omega⟩
              rw [show 6144+(i-6144)=i by omega] at h
              exact h
            · by_cases hh98 : i<6272
              · have h := outPg6208 ⟨i-6208,by omega⟩
                rw [show 6208+(i-6208)=i by omega] at h
                exact h
              · have h := outPg6272 ⟨i-6272,by omega⟩
                rw [show 6272+(i-6272)=i by omega] at h
                exact h
          · by_cases hh101 : i<6464
            · by_cases hh100 : i<6400
              · have h := outPg6336 ⟨i-6336,by omega⟩
                rw [show 6336+(i-6336)=i by omega] at h
                exact h
              · have h := outPg6400 ⟨i-6400,by omega⟩
                rw [show 6400+(i-6400)=i by omega] at h
                exact h
            · by_cases hh102 : i<6528
              · have h := outPg6464 ⟨i-6464,by omega⟩
                rw [show 6464+(i-6464)=i by omega] at h
                exact h
              · have h := outPg6528 ⟨i-6528,by omega⟩
                rw [show 6528+(i-6528)=i by omega] at h
                exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<6516, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank53539) j)) : ∀ i<6544, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  exact U25CarryPilot.exactCore
