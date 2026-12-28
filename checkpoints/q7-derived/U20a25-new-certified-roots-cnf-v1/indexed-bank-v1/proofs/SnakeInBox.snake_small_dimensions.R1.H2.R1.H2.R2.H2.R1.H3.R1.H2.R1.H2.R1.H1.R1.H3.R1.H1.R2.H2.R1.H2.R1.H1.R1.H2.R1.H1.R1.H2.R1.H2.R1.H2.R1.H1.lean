import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
    let pair : Nat × Nat := if page<104 then (if page<52 then (if page<26 then (if page<13 then (if page<6 then (if page<3 then (if page<1 then (0x19d0c40030d03150702018732e718686018070908072e130c0201c0201807040302b3019f2139040402b301c0201906050336e31c03112702021108022f32ff55018b100807320f090203c4041c190403019d2f32a90b0c04442114090303c8041c09100c060201b331a101fc0321204311100807380c03328e0b01f119020411070917101b0f16101907092713032f8501eb04400c307f090107201f0c0301c304191004041c0f140d040401f630e601c0160a09070f080336f21c25030503c520020518031d0704042a03061201020c07031b02a201d920010f040b080336fb182403090309070201b5030903211808080804080b025b33a10401a4040c030306090203ad04030c3d050303b1010703ad0403113805032f8d02b449082f290824080336ee04350305040321140321060336f22d0803041d060330f948496f09010211080301b55b34ed1112130b0d080302bd33d2205b39050407140d0f1124060401d50a0c1a04042d33cf0180220d2506053793010603d5010603d1010603cd010603c9010603c5010603c020020501d729120e051006040a100f050c010e050b050804030d010205020034e801012eef02cb261909081f018d080131be018602010183010131ba1f200908703c070103a938040321050130a303b357201d050133d001801a03010c0401d70a07070c041509012eef02ea40019104022eef03aa080f7a05021001d11b010209040c080101c0201c030905011868601807090305073f01050c0137a401025b200183051305020402040300,570) else (if page<2 then (0x3c01031c01030c01032f8502b301e11e08040602019d2f86039001aa020208070103db2fb103a3105420180702110e050c140b0d070230a40482120e150806021b02bb1601b119100f070330fa01b60c36070901060809030a09080305039b3a080715030507080106010133d973450107071f070202a101a9480107100313080233fb01b6014107100f0702019d31a801e802080707090f07050b0133c618474004023c0102039d300c03240502328c08670303202002021c010234e8251c03140502300103101002020c010233d42001970303380103180103080802020404020132a77c0460070950070232d357204039050532d3774029040601bd01cf020f10010e070301872f34bb0264071110080501cf140d0305018732ff020832a701e0020701a70a0e0208050435bb01072d33d901e003071b028301ce1210010707080301e007090b040401bd01d71a030501d709110a0441060201d7190b04033e060204872f8503b3231d143c070203d92fcc018d305001840c1108052d329c018d3001cf051c010e11300b0236d7032404282506023484671040392f060333c609073048070a070b0d120e0c0304872f8603b240280504049d2ebc03ee100f21071907210a0201c0300f031e0502318a018040200404318a0180411f1805032eea1b02bb166a402010180902070a022a0a0903090803378a042503041404081d0705032eab028b30027e4f090810031503050d00,533) else (0x2a301af1237040401c03008030401c1300707040336f22d0b04180502018732ff38019f09110e082109032f8502bb01c1030636ff0108061910060333b62f091728034620080502bb01af14030602bb01c0031d04054601dd1801c016020807090f0a02318a0180610304318a7b085e18050320401f09080f11110803019f1031030501af11200110050301c1061910010e0602019f1c440303019f300c24040334e825020431b473381520050432ff506b20051f060303c51b020437241b0a0e0c060301c0201c03040301e11c02041c0e1b010205033a03d61a02010c060201fc030309040204b52ebc1c03a90188050301c11628030332c202e901bd022605032eef02b33d0183201f0603028f2d33c60c0401a10604378a09200304180d04081d0b060301b632f5306e3a0504019f2138030401c020020501c11f1807040301e118060303338d03d8380319010408080231881f1c0445572907080201872d02a52d32a8045c350803378a010603c0010603bc042510040331863b040801991c0c030c090101c020100304019f2127090f05030c25110709030c0309090101e02f32a5570801910843080201e01008073c05023801022f8503b3241804031d2b08022020020218010230010310100202329601c03f100c050208010233e5091728030185060331c6041721070f79070333e50642030e770408050900,510))) else (if page<4 then (0x4a80f0709040301e32d01f72f850494120507080201c00116220403019901020b370418070301c0011f18040436e3380505120106070204872f8503ea0c38050336f60c142404032d3488716c020a070c0803028e34e80722180304070237820c2c0202050236ff20180303011407012f9002f8041f14240f1a13090101b55b01f72f8502eb018146021209012eef02b35d234f08092208020601900a060107010612210a02328a5d030117010207080201db100e01020304070201c00f020501c30c111f040301c02f1003110501328804018303024001023001022f85028b01ff0a07100b07020801020410020133cd0411076e18020242090201b434bd0265020c360301230a0236da0107038c182904061e0602019c0b0c2a04075b33ae1b027c0f10230204010902180e020f038507211c050509150902623707071a1a02040121020f0c010201f72f8502b320600187070233fe090e030501a70a0707020f060334b30198020535b219010e040301e0100b0404032d32cf018060220138070201d709100f0533060231863b0410018c050301a01818030433ef0f190f083006025b01f72f8502b301801f192808032f8502b301804020050332b102b121780e0a100f11270a023192743b18040432c51b03cd0214100807191f0a0236da0c44030336e605300f1c050233fb300801c7040301af0848030301e333c620205009112e080301cf210b0420050334a601b730030401c0271803035b019d329b7c11050332c701af49030434ab0186020535aa0742030401af113807180c050700,578) else (if page<5 then (0x318a018008391f1806024330df7a064021060331850185241802021c0401170a02019d5b30e672020c2f180f0a100b02318a018040200f05035c02fd31d9780f19170a0e0903328a0e180e0c171107091b0a01318a01801f2216221a070136de180c0c2c050236e313090314050301bb140c240402000636eb3c0204038c0c350c03100602038c0441060e07060236da250335040303ad0403082d050301c708111c0318060133d160100309062f070236de241a03140916070101c0201c0304039538040612030315080132fe7c04600748060231b8019f181804030189018734c8020606171108033001cf12120c30060201e0130c032d050232fd28580f2005032008781f040301b718082804022e2d33af01be061427070201f92f8503ea0921050301c10e12030333c6112f0a0707031e08100f081b0204011e110236d70711112e05032d33fb01b7030533fb42025a19050533f9300186013018060301c00120030410570a4f270a0e070334b3774903042d35ae45030401c038020436a05f210707050301c039020401f1070106040301b22317030401c12614041005022d5a33d118630b11073a090336ef11070729050301b501cb318a3e126e1921080301b55b01f72f8502eb0188210704019f22020501b70a200304018e1130030533b1018e30110405018e320f1217050336de24190a12050302ff30f93101970405019f18380304018e322f030401c12e020432f003f63018040432f004b707090714050700,550) else (0x30c0c150705032d33b12801c80f190b0419090201cb31a93030206711070231f320700804024331d9021c1f061a0a072b0a0101805b150c030917070236da301d0328050103ad30ce3017100801a0070230a502f160123e0502019d2f8602d3370709212027090332f003e707181805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09030714040b0d05032f8502a20191430c20060234f10807051b05021f01402830050332f003a64107142406032f8502b30180030531b87a064017050331b80180400116050301b7280818040234970807110f050201c11e02042e33e77c0417050401ef010701bd2001b61a0807120e080230a402f10179300503019d30f12030501f08191f062b0b0331d601ea6901af040402a301af30030401da071f0304030702021b050401d6030710080719070332c7600187030432fd28580827050433df01f8020501c01f0811040330fc019008292f050402850804032d050403860d01021906071108090302e9019d32e0091b0c07020107070b0202a301af301a040331a93001873a04042d33f901df120806060203da31d53c077910040324090101af302003032d33f901df120e050301c01f19030430fc0190085808070321080101b11ab6020201b31ab502024001022d33a901f807213306022d33d901f0080724060220010232a96e0c090402080102042002010c038408020b171e13080236da28020603a024020636fa081904060e1f07012d01f931866f1c042c251c1b050b00,555)))) else (if page<9 then (if page<7 then (0x31924f10150338060333a34f0c10180502028e33d1019c0211050201b52d33d004019405042d31d101f807113057070401e12d34cc1c09050333d1220278040f060236de010503941d07030336da1c09030436e31804030c050201d70910010806060201b55b33e7600102250b04440a0101e0100807040301d709100b040341070101e133844043210502101002021801030c0c04090403080802021c01030c010304040202349511020240050136e3080403040333d9770d060121060203a4180403113f060131ca2907107005022ebb02a7287c0408100f30090231e23128071820060231865b20083d1b0602318a0180083817050232b20608380801020c080201f92f8502b301804f050331bc02ec202049012807032f8502b30180400f083c0701432d32900a1e37210702328908182f2108103b08012ebb02a728018008100f3005370a0131ef4041253605012fdb01e01f07030e210a02010209090e080908261202162ef002ea0612300607162ef01a02d0182b02030909161c1b350e0104872f8602e940412806022fac028c183f18110e321808330b0131b87a060859050201f92f8503b3372a05023293441b1204025a31952020210f30070331b87a0640170a060231b86f0b0e1f3109070204872f8602e940040431b837202069013207012ef002cb07071a040c2f090916210911310f01038c0c090329050436f2010603a410020510038c1c09031904062d09012e019d31a93030081878080201f730cf018010313706022f853f02fc03053192740c2f04040c0c041804032d33a4028408384f0102071807192b050e00,594) else (if page<8 then (0x1b7291b04040201c0201e030301c038020401e018060111050102d75028060105040612100a014d0e25020502020f03100a02338c048a020f07050407050e0a011001d0100e04061001d01707010504060a0901019d020849040301c020100f0402019f213e030301c0201e030301c030020401e0100e010905012c040802051d04070101b1020e020d053c07020291022e0208050501e102060205051c070230b630024e304f0504081002120c030201de020e020d0504080210260201c601090608030d0f0b1024020206110004872eea1c03a9019c05012d30fc02b3423e0193060133d903284c0d670601018701e132f6106c0c0b070202ba33d153080902610701048931e1042d0403048931a6600c2f0502318601800c1304032ef1029544201807030c0d1c0a0235a9083851040335d5404504080f5c07012ed8028a28018008130c115b090102b343020402db1b3d41040201b632fc20401822060232df02db16422819060202f63d380952050101b42d5a2f338c08403d06510a01338e08085428050202ba33bd145324050236da1804090350060101f72f8502b33848380c07022e2d30fc03b3040531d702eb06043e3806064f090132df1b02af081f0a0708182226104c0d0133a31812025a18040849090132f3041d137b050236da15020433af01fc0c181b4d0c070436de08020536e303090318050236e6090310040336e31309030805022d34a30185080220024808015a2e2d3284141101f807031e17780c022d34aa040183012806022d34b2042054111f070236da0105038c0c020435a60b010c040336da1104031c050235a90838601844050700,606) else (0xe0103060240030102a301c11e19072206013e01030e0103060220030102b201c30c111f050201c0032c03041001e107070907120701300102100102180802021e0103060210030101c02018030401e10e0907050d060101c0200717010e06020180311106080a06013801021801020801023e01031e01030e020803010401011e0102300103101002020e0102380103180103080802030133fe1903050741060233fb42027c3008072108022d338b1f20080199100f09090201892d01b3019d32d2171f0f0306081f0201070f0002de062310050a060202e30f0e100b05035b32fb01c0100807120e1308070b0202d219200704130603334001be11290705190b09041009020423050602eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f0080601410501060c040c020d0405060711100503073b1630120101b7390203082058680808060107120f0b0201c0300807040230030606040201c0300e030301c038020401f0080601210501038f040c0c06160601050406090c0201c02502180819060101c020180711060600,435))) else (if page<11 then (if page<10 then (0x31b84140104628060310570a4f270a0e050b090334a9780a021c172107042d33af01bb250405339e4906018022050501c020020501c11f18030402bf01c3290c07090604018a45181e051306055a03dd07050407060301b70a38030402b301c0020602cf0408165a10080e0220190b04517f050c1106060301b90739030501c01920040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c060131d903ca07210f38060201d7190f03023306025b019d2f8603a32f3f060330e002cb20510f0729070230a102bb01c00f210503019d5a2eac02bb01c0160a1008030199040b21041d060436d70108039101086001900f091f1a0f0f080201c0011f030532dc01c0160a10010e070201af141d1003050302eb3487290c1001020c0802019d5a30e7754b160a1005090332dc01cf0220040a0907010a290609060516070201c020100f0306060101ac29040803041d070230e60180402010050303d730dd2702601e11340d140a0204e12fcc0c5f153b410f100506020408070908100903081502019f28082104042d31fd018e11411e010925410a055b32dd4f0a1109041226310a0501c020020501c11f10030432ac3050018404090f0f080330e601c020110e050301c02011040a05060201c0201f030401c030020501e0100f030204060101e0100f0603050133fe1007110403348707070a040433fe1702062c5b32ff01e00e0208073f090234b37e3a0107071f070201c0011f18040401c02117070403018e3217220404018e32201801060f020809001e0240070400,581) else (0x1c031020449724e01070721070101c31c110f040301c038020401c0300807031e060132934030080c0502019d172eef01cf5401981003150d320b032d33a95001a807210f20080333ae297738040433ae2901882718050335ad7e12070920060f080301af12020501c0013003042d33a95001af111001200e0903634f2907050906035b34ab0801c0040401a70e23030501af30020607051c0f081106044e2b0190030501c030020501c1010633c6404510052f0605019f0e2c030534a83501aa030603018027110405180703020c0807070333d47a4a030401b93709030401e70a080605050201c0300f030401f0080703021c060133a7670731040302e833a7600707052c0819090130a102bb01801f10410602318a0180370c142106022eea1b02bb166a1f41070330a102bb0180402010060235ab021c29371807060b15040e0c04192603020c050502eb33b5373f0a050632db01913f030707070504180a0134880180570a18170601328a183f0a071102150801019d5a30df58683f060232d301a70a0e0a0730070204872f8503cb3f11170602019f1111200e10060233d0180801a118050332f004aa0d070907060202b301c020180106060201c01724030301e001170102041107012d32eb018e2f3b077f0807050d0f0c01338d03944f1e120e13070201b22c040e050e060201c0201807040301e0180304030e060131bc03ee112c040f06045a03a42d04080705100802318a01804020180c06022ed802b2018038280504318a01804020190503318a0180570a180b0c080800,575)) else (if page<12 then (0x8021e030101cb2fa1018801b63a010701970802103002022020020220100202380810030140020e0301083802022018020230100202300103100808030101c0201008070501400103200206030120100f077d0502020204030131b108473f0402201f0202300103100f0202380103180103080701090400442eac038b18370960070161480c0305073507420f0f0b022d33d901d9020510060433bf01f9020601b430e301c101e00e02080741090133fe10090f040301e010020501e30d0807033e060133fe19020501e010020501e10f0807040301e0100906040301e00118020405060201e0100f030401e018020501f0080703023c060132d32603486705023488018037071939060101f92f8503b33729050231b80180370c1d050232f701940f0c050c30070136d70711020c020807122f0a0135a30e0119040536d70f0a0f080719280801348701bf02080720060201e1170106051b0602029033cb7c072105052d33a95001a80711100f110f0a02039b043e030301b5019d31e17e38030e070230fe03d249030301a40c28030430df039b2908110503019d31a9724e2e0a060330fe03d24103042d31d6020730a402a301c0030533ef071130040402a301c0012f0805032d3294038d0742070721080900,469) else (0x31f320710726050103c80104032119040f24060103df010403da010403d7010403d2010403cf010403cb01040c02225004040385012120040c06030403050222050133a767070a27050234a601b7280818050201c11e020f0f050201b728080a0e05020187339f3801a70811060336ef1008071108060333a7019102042d33f901df0305339f3801a7030535b129020501c01f020536ef1008071207071f080101af121e120e050330bd02b81e01402841070401af30081107051a070133fe170a0730050201e0130507052b060233ef0f1908071917070230a403e3380710050201c0012e030432f004b7020536ef380709040301c0330507040235af722909040536fb041724040f060102bf01af30200a080d07012f8602b277094044060201f90c33090107070203040c0b0201c12e0907050a060133ef0f190f191f060234a601af112718050333fe3a020401c0270a030401b70930010e050334a601af1127110718070201f00807030213060235901d04387f0702180f09023192019f103110030c070201b70c1e1e040336fb1b0a1a040807070106090302041806070131b87a06612602050a08000180010131a701d709100c03422b010b470b0103ad02040847050210100202180840030120023e030138082003012d31f11302b4110f121806080a5e0c03400103041c0240203e021e090900,504))))) else (if page<19 then (if page<16 then (if page<14 then (0x36eb010603ad010603a5010603a00106039d01060398300c0309050202fd31d3018104081a1d110203180b01542b030608030904140901348401bb0b152411060133fd60130903320f070101c0201c03030e060130e11c02d2019f031a1c03040d0a0133fa0920030533fa1a0807051b150702048931e1020604872d31b6045c41060304872d31b604702d060331b47e02611b0c06025b651b1014050335ea01072d358d5b045c0505019f1c41030401c13b020401c01b21030433ad01bb25030501c020020501cf1c02181c050401eb021804140403070334e04d01af2e040401e11b0102040302fb5e020702ae01aa1c0218021a0201090a0201c0201f030401fc0303060402048731e304253741080408090101f72f8503b331300707090f090233ad32370722154e0506080a0230df03d10408071506033a03d4021a0201090305090135f6018023021d02070206090201c020100f03020c070036c6010134e3010133b0010132bd010104a601010492010136b867020130010124010122010101801d020110010101fc03040e040101e01e01090b050101fc030909040120100f060401040101020b020032dc50301f283f060103860d0102023330070131b80180082f0c1d2e070131f3203737032d060131f3120e78260a0600,477) else (if page<15 then (0x1c502191e040335ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a18060b060101c020020501c31d1e030432ce01c01d150c010907022f864503c7041a010306080201e01e010504080601021e021c0102030606090130b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b06014001021001020420020102a432a3020208180201318a6120105e0913070140010320010304020e030131c6011a031f0612760802043c02022020020230010310100202300103100c04030101c020100c030501400103019d3382152904032001031002020d0400018060100c03033e070133d1600b120b0502027e6010020d0603018060100c03050302bd60120306028e01801f020a020109080232d16b10086d120603018060100f04040180601c0305018070020601e0100c03030638070134b02403641009020405170a0236e60c241421050103d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a070236e6052b030436e6240c14040334b875018b030536da0106038f0c41030436da113c030403982b110309180c0700,438) else (0x20200185030331cc200f091a6a060301c0201f05040301c03f020501e01f02051a061903020408070131e120018c050401049d2eef03bb131e07031025070504100d000180010104a050020160200202101002027e01031e01030e0240030120043c03010180010320010310010302080202040438030140010210010202200201019e32a9280f051c160a041d0a0108010201bd4101180401201010030140010320010302040c0301329c060841370906012008020204040803012f8502cc0231330201860702202002022d31fd019f411e0109670803201e020230010332ac01c03f0a07110603100103020e020f04002d30b51b01fd0180540c10014f0a010180600d060c023f070130ff01f00f0504384c0614090233a16a060e060502018060100e01053c0701018060100e0109060202b770040a01030607020180600d120404018060100f0404018070020601e0100e01050438070103940a2907070121070136e60a290f061b060136d80e30030f050336e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a190717120801423e601f060b0f0a18110e0b00,426))) else (if page<17 then (0x31d94002032eef038a20080189050131e601025b31b902022dfe03ad020c018005012f851a0380081f050231d3250b151b040f7a08010382200b0213050231ad3f017904012f8501bb01af141d2806022f85018201d0112e11210702318a1c03110c03090418780a0130c001c00f280d0506022eea1b01bb01961931280177090131b20117020f082807032eef03aa08137605012eac03ad02042eac03822b022b6106012eef02ea404604022eef03aa083e4b050101e0100f03023c060101e01f020501f00f03020438060131f008170a070722271f310a012eef03aa085e2b0501500a262604021b0f0869062a060104872f8603a96a27050132ae01801f08194808200801038a10086f0c050301c0300f03021c0601019e2f85038a100189050202be32f3180741710602180a5e030233bd09681804023381107613040201c0300f030301c0350204020a02290a0906023381100183030401c03f03020418060134e7030840301f11070130a20390030710046e060a0e0a0131e1010431c320200185040231ad0c7403020c0a6a030231f920018303032eef03aa087b04032ef002ca2028180713070403bb0a68030301c0201f03020c06011731c2202066200b070131e110019903022eef02ea4003032eef038a020431c320200189040231b10878030202a52dfe03a203043180202071040231db40026f04022eef03aa1b030330a302f32f090c0e6e070201c0201f0908100600,535) else (if page<18 then (0x32910186020408783e090805020206020201c0300b030304041803012fe13001c0030c09180f0910085f1009170f010f0919110f050336f018110e01091507012f8503ea02032eef02f07a03032eef03905a030332a237400302103002022f850104432eac048a030330b801c00197030320200202200103101010030132bd61020c09085a061f0504380c0232bb7010124e1f090137090233946d13601f03150703018060071805132907025b5b02a52ebb02e640290e29081b06180d026e2f8502bb6858050402a13220071701153a20100a0233fe21020536ef180f18040302e9019d5b3285091816110803309f01a90f300a0e060330b61801a83f0a0806090f090132dc01af180f0a11060240010320020e030132d05c643e0d0501338b394744040201c00f020601c10e3003061b0602338b01802011040430df03d10408070c060236eb3c03090705022004020202a5328a480f0504081003090232d001db10120403379c041701020c06012f8603a9043c1236060201d110061830050201e00718032d050202eb308503bf6704032eef02b33d0183172806022f8502bb019f241d17060233af010331d9027b030340010320080202019f300206120e0a18040302060202040408030101bd12111f0905060101bb14111f090311070030a302da40080199050131ef400191030132af080189100400,505) else (0x1c02018070302140700368f0101018001012ed41c038a5060050104892fd901c91f0c05070f1a19274f0c011b02d1018903031b03d1092004021b02d10199030333ab226d0303020467030330ff01f00f09384f06031b03cc021c040310104003012f8501eb01e01f090306070220010310023e03012001031004020202023c03015b01f730f00180600102250f09021b03d12903032001031008020202060202040438030132ef0408301070060232c51b02ce7c10201030080132ac245b2008194926080133c401032e3380061277050233cd010333ae4f02033398010432911802040612370303019d2f8603ad022b40060233986702033010020233ae06126e040333fb0104019d32e0020432ca010432914f02047032d6020532a93737030334ab0104019d3390020432fa010432a967070920050101f00f05051e19060202a73086019d06090807200907110837110f1110024330b70180403f0a071f080140010310021e030140010310041c03012f8502b36120105e06025b30a302d2081603176038090233fe102018040234e90103400103100103019d339702043381090818110500,424)))) else (if page<22 then (if page<20 then (0x40020215040001872d0187019e2d5b2fce01af490722730c0132ef01020c212010160412140803410e01028e34cc041807160602028e33d1019c020214060236da1c020534e04d01881309050436de1d020536e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c042407011d01893209040336e4010534d4010503a10105039137020432fc7d033404045e019101f807050c2c070407061b1c040401c30402180414060236e3390301130502039535030404040395380202021206020390281409040436e3010603a5010603a00106039c0106039901060395010603903804060e050234b10e73040725090b09090236960a3e050c270a0e08030709101d0a090507022d31ba4e01f101af3d0408070203100c0132ac245c5f081a070107100a020c3303020202020608040c3303020406020c040c0a01038c0441060e07060250741c1f030e20100f0a27241c0d0336fc1d020633a40287018c1c0216030912030a0201bb061f1d040301e9019e021b23030913080301e00b0218041405070333af01fc020a14247e031b0102090c0136e339031404030395380402120907070131860180041b221a0522080201c0201c0303060601028e34cc1c0716050313038c0502160204122b0902328f201030061d02051e090231a769772010050201e32d34c7071148060360019b042216210707024028170505180605080101be1d021c01020702140900,548) else (if page<21 then (0x4001032001030204040301201e02023808020201c03e01050c01870603380103180103020602030101cf111e0117050036e1010603a20106039f01060397010603920106038f1806011130060134a57e070301171d0a08020180350b35040606022d328901e201803607180a1f01210b014331c7018040380606070235901b7e07071a1a07080301804d022f04044001883601051c1e060418600b05018040380601051c07014201b60711012906010e0902754b0d280a050108080232f11b03d21230070713080101804038030401804137030401a907030e2a07060301c03b03011105020180403e0305018078020601c0380601050c10070136f02907050207050e080101a320020532e102c901881e040501c1021d1e040336fc010701be0107241d030912050301bd12110f0f0109070101bd061d1e010207070101c0201e030403aa1d030912010504080132f901b221030334e807221807031607000180010131d21603071007080a0802041c027204016001010801020440020128010124010135ad7e0711312206011e01011001013808020104020603013288127103023c0102380802020404150300,430) else (0x5b5930a302b3423e3e42080102d81318303f050201e32eef5301fa05030e202c040738410d0101e0180703023c0601019d31a9681810301f31080101e0051a030301e0180711040201e01f020501f80703020c3006012eea01ce7c4450012c1a29090133cd1051030232a738312804012eef03b3020302f0435d230401019d2f8603a307700502019d329118106705022eac03a31027040303a310081f40050210081f30040333c637102010050233c511081f310f1907012f85028b43250b370e083f0306080c020f1012060742060330fa5f202021050530b765202003183f0a07180a01018a31d502d2380199050230a303a317086110060131e120018503023288010431db047c030201f7319f38060e70060230a31a02b1182711077b02100a0231df40037a0403401073030301c0201f0302040601329f035d20040231d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f0600201200102080102024002011030020104a82802012d32cf01f8071110202108014331d9066104024040020278010338082003010180010340010308041c030104c0010201c038070190040202b30836060309107708020180010340010308100202040c10030101ef3801c007110f181108032f85028b01c03f090810090801201808170400,485))) else (if page<24 then (if page<23 then (0x5001a807121e20060201872d31bc03a6483818070210010230a402db01c0030335bc03072a040330fe03d2410807050232c401e70a08061006010830481f07120f070132ef01032eef03905a400402083802022f850104432eac048a03032eef03bb4f030320200202201808030101e00f1003021329070201c10e08210402338c03f301160a17060202be2e32cb437a160602019d5a2eac028b01c03f111008022f8602a3101c018b1d2b0907090101804f260a05130602028b01ff03020c110602028b01ff050c01100602081801c00303400103200206030108781f230505010180403f111305024001032004020201bb061a22040301c021020435bf200a18020406010180601f060b35060201b90720190602060131b2018040271d011907002f851a02d0091b01a506012f850104432eac038a03032eef02ea202001890501328a01022d31df02022eef01042eac02f043030230a3038a02022505022eef03902303022eef01052eac03ad0204018005012ed702f4407f04013394170a0e1805022eef038a201004022f8501b301c01709220579080131fb1807017105012f8501b301c01739700601308a01c02018031606022f8501ba01b91739016f070133d6126e030101f92f850204028f432eac02f279050201b52eef02f210694806012eef03b3020303ad02043d43180600,498) else (0x28e2f32f5306f05025a33864050040233c60e3248081806022f33f10273040332f94d450303180802021337490704020233cf019e030334d8010432d4516e03035b34ce020433e767020433a54f1f030335bf010434e8010433cf0197020433a567070140050120010308023e030101ff030e13040220010308043c03015b30fc02f1423e01053b080101f80106121e0502348101042f33d4019a03032001030810020230a102d843201f190f0702020e020234c2018007030d0502040c30030132d301d8020232f7010430a502d267030332f7472050040234c2087803030851271f040232f70187161a0402590e20030302ea33bc1f310718060234b377221628050132be0e0377392706012ef003a33737040232c40180402707050232ac01b0103f030202210801329118020333ae0612030333b80e6f0302400102082002012f8602b201c10e111f0601348818103060050334ab08701f2a050201ff050d1e12050201a0070a07200a060202be32ce2e10511f32070301f631b2018d020826230708022f85029501804f2604060702021e020134a2202001801018060102bd2f6f2f8502ca081801b108022f85028b01c0013e1117070133ef071f3110190600,451)) else (if page<25 then (0x180601f030501806f10060338060233e960220e30050230fa01802503183f06040180471820061b06020180403f060318060201807f060308100507014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02040301018040201c030501403e02020180601f03060833070220200202600103201e02023c01031c0402027c01033c01031c0202030102b001c00204018040201e0402018931bc206f1005024331dc020431df40020431bc207d03030180403c0303018060020401c0201c0303200c020e02011b070004b1010101c0201c03040201c03c02010181050136dd0106039e0106039b1c02011130060134d4350321040136dd0105039f010503920105038f0105038b3c03091805012cd6067a030231b2018d0208291d0a1706090101bd0a160a18050201c007160a170105070102831e1e03040434c9033f02011b03031a090033ac01a702010180010130ff02d20810606706012f31a602a10d0334103308022f33d40370076006012d32cf01f80711014e070130a502d2083f50050201fb0411074805010232cf01f807110e06025a33d77908100741070134af13018740190500,433) else (0x30e203ee11074205020180601f060b310602338f6030072a0502038d0242030436d8023f030418060236d7251d0e1105022002021d0400328601022d31db018003012ef102d92018077d06012ef102d50438070503308601e022010d050231a242060810060608700901442eac03a31027163f070101e01c03030638060101e01c03030e050201e01f020501fc0303060830060101f731b7018024040130a403a9085f09150601039d0105039801050394010503900105038d010503883c0311040231b60401830e10050132ae48380a36102f090810040b012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080230a3039f1b0271021c070003af0102202002023c01031c0402023e01031e010302020180030120010201fe0109081305020401020240020134ec043e03015b34ea04033b05010180601f06030835070110300201338f6007050c0c0402060c290b0101ff041e1a26050101fc0309191f21060140010201fe01090833050201fe01020718050301fe01111023050201fc03091821050240200202042002010180401b08040201fe0111072c041c0701081802010180403f06030815070131df403a202006060103f031bf3c182860051b0800,462)))))) else (if page<39 then (if page<32 then (if page<29 then (if page<27 then (0x36da22020501091b1d030913070132f10e224e30120e070232ee10317f050c060235ad019d020635ab0201801b200504081109011b01cd01ff0c271d060240010302100202080810030134ab02130d04010180403f090b040a0701328c084f0303202002030132bd6f20044d1f093808020180601f090906290702019d3191018040480810011f090032b201023287010217328501800301338201bd06241a7f06012fa802cd2004170a780701338201be054a7305012f861902b1490710040b080330b201c31d28050a060230c001cf111f05040169080102bb432eac02eb0180050202bb2eef02eb255b42060101e01e01050438060101e01f020501fe0105040830060133ac067d1f040102eb1b021c041f030914090101c03f020501fe0105040810060134b1100f0301039023084f20031e07000180010134e801032d33ad01fc0c03444c07031c0440030103f0010220010304023e030134d66b0407390501200103040838030120010304100202020e02020808300301038c0b060605202407014001020420020133cd7c010b08301f070136d703221d031e0601028b01c718201113060131ce01bd0a4651121107011010020101cf102003150c06012020040301018061021c03063803080104ac010201c03f1468021d0600,477) else (if page<28 then (0x180470830050c0602028a3f0201c40b050201f72eac028b01804048060335aa01072d34e93f081801a0060435aa1010217f050430a1028b01c003052ed7028b655b040535af010735901d3c403f050435af3c4f3009050334b8757c3f040535b03b450a30050535af010734b07d0207359815019b030601c31c20030605030180403f05040401807f020601c03f020602a601cf300302040603028a6060450308060231d902c90801c20403019d319101804049050335ad010634eb420201bb04042d34e93f08380180060402ed30c0020282040203313f400a042f85028b01c03f040401c1023c030433c9020c5738200a070335aa083801800505060301c03f0604040332e15201ff050c313942040107100c0101804304381205020180403f0504090f0701019d319101804044040c070235f76001020c1012110709020c0c0132d40180180711102f070201c10e3005050e090701308501f601f1182711070504200a00018001015b33c5086d040335d81e384704031e0240030120010302043c0301200103020838030120010302100202040c020208083003013e022003012d31ab727e0f090731012f01090f290e0234e8437e0a080d23070201ff050c0d20031f070135f7661f1a0605020204020235b2024037031c23031c09014001030208020235ad01840c171907060201ff0216062604181f0800,507) else (0x338408470908471907080101da01f00f090137070206210a0002e9019d329118101860070132e002da1017694006012d32bb6f2008491f07030286018060030532ee0838410f10063b080101b5328d01800f401107203909015f30700504030180601f0302043807015b5a328d6309030908130c11301f0a0e0232e6018f0838111f09013709010180601f03020c060201eb01e01f060b050203d92f8502b21b027c1f0908030180601f03050180631c030605030180601f05040401807f020601e01f0302040806020180601f0505050335ad021c7f0901070702018732bb0180124e011e0704060a020180601f0309053007010180601f03060b06020180601f060c05032f8501eb01e01f090906032d2e32a93e01801f0a1f070a071f0b0601022d110101b543319742021c3007032d33e960220e0706020180601f0a080629070132d903fe0f030d06030909260a01018901b532ac4808304e31080232ac0180470830050233ac47060209272107010180400b34031e0601019d319101801828441c070130c0743b141d07180a4c090235f760031c060b12070301b55b33e7600324100b031b0a0132ac01c708300302021a0801318a6f200305318a018708022f200602318a01800806331f0602432fe001dd4f0a271a150a073f050c030180403f0302040602019d3191018040450318070134eb3f080801b0050334881b023c7f0503018041023c0a0502018040013e040433b301ff21213610300505170a0135f7630c10061d030a11090103f031bf3c4749050232e102c908018841050230a102bb01802f18050330e60180063d0419060235af3c473804032d34e347030530060301ef3801c00711101711080230ff02ce1c01a20403019d31910180404205030180403f030401c7041c18030e10200800,662))) else (if page<30 then (0x2540020101b55b30a402d11e321111273f0a010180023e03010180010320043c030101800802020206020204043803010180010320100202020e0202040c0202080830030131d702f21e7a04024331d9025b04022f8503b302032eef01052eac02f04303032eef039023030332b2060203328601042d31db0204329c01052eac03ad0204570502712dfe03bb030332b20e020332860104329c020c0303328a01042eef03b30204329c060204328804084f040231ef200a1b0312060304080f200a1b03080a090332b80908460402404002022f850104432eac03ea030330a3039a084804033288010502043703032eef03bb020432880105020c0204328c082f0303202020030102b1261903050c03140a030c09080803019d309101c046030770070234e70b0769040233862d0b0721481f07010180010340021e0301018001034004020202021c0301018008180301018a01020180010340100202020e0202040c020208081003011338107007210600,369) else (if page<31 then (0x35ba044045040436da0c09030434e04d0190030536e3010603a4010603a00106039d010603990106039501060390080403210502039d0403101120060136d703110403101918080136fe041904060e060130e0038d020c091b130a0c0901338d03ca0711132c060231e75a0394083018060234d80a06110f090f070202cd3e050330050401b70a260a0e050231c2027701051c1d11080301af12020501b70a300707050235aa1237030434c90f053408010605080101c0300807030224070001c03f0307040302ca4302043f03010607018f06010180010102d0182a0678050132fd40080b020c06022ef01902b12821071709080232b801037131b102032eef02f04303032eef039023086f050102f310020d0207086d0801018b01c0182718050427041418096706014302a50915202202090d0902270414180a66060131c3302047040232b80103432eac03b303032eef02f043030333ae2802032eef0390230303028f31c1180b2d113707022f850104712dfe03bb03032eef02f04b03032eef03900204052b0203328a01042eef03b3020430a402f043030428082f030231e40718050c2d060203b101041028020231f0054a0a040340031518030726070203c40103383b2540210500,460) else (0x180010103f050020110010208010202400201060207051c2106012020020101fe0118092017060140400202780103380810030104b401020180010340010308040c0301041ad00202041acf02024001020180700e0109170602100102300802020208020132c601c027130505013b1a9602043d1a95043c040235a307070a10050301ff050d0f2f05027032a0043b0408074904140a0230100202300e0202380802023801030801f702051a082707030806020301030c212001270600432ce70180030136e1050a180623060136e1010603a20106039e0106039b010603970106038f08060121200601018043350601110601373e02493e0504018040380601050c070132c401804027110a060132c601903030040401c0032d080403603030300107070326090001800101500101080102044002011801011401010e01014008020108040321019b05022d34a107111020018f07023c010238080202040425030033a74f0d071031240700,364)))) else (if page<35 then (if page<33 then (0x32cf40020330a3038a10030331e037020433ad010532900709200402338407090f29050331ac01c03f03021c0f69080132ec3f0604170f02670801339001c00f210f0366070130bc018801b1030531db019a47030431c401c335030431ab01cf2911040532ec030c0c092004080a1e0a0231c401f1070c1c05022e32cc0110073f060433840e0a161a050a096009013288380401050203190c015f0b0133c6225e030101e15b7131f01008081031070809400d01329010043d093f060101f008020506020703023c06015a33a026182f1029070101cb30a901c0032e303f070201f0080721040201f00f02050609020501f80703021c20060132fa310a1307045819080132fd4071030232911868030201b433c30c04590502019e01052e70329f200403019e2faf02b53f09070c5108022ed4038620072a0a4618080131fa1076030232a302046d040232ec3f050507100103025f130b0133b209710303370920510612060107051c170a1e080a500f0a0130c702b30130070184060233ad0704057b050233b80104329b0e7203023384101a25630e060131fe01c828010e090315160a080b0132cf30100183040233977902026f32aa20590605012f31e030100185050232d201042f32a5047c040245328a2065040232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f030204280700,521) else (if page<34 then (0x35aa08091017180601319c435f0302400102081002015c2d33a90180780a023c080201b632f134480721060333cb04086a061018200f090130ce018f100216093107022d33a901f80721050301f807120f040334d231780e0e0c21070201f80106210f12060234a57e0721040435a307071a170a060202010234af027007091820010e090101803d1229070509070133fb010333cd010333ae4f0203019d2f8603bb1f4005020838020230a303bb4f030333eb4002033010020233ae30500f0402019d32e0020432914f37030334ab010433de4f070908050130e203e7070841050230a402a301af301905022d34a30711101a070529024f080c023492370742040336d70106038d071230040336a03707142e05035001af1206200a070708014330e570503807051b1424120b02400103100206030133d9018a2e0b04024001031004020236eb042711030429070035b1102001a1040130a102da40030230a302da3010040233ab0104019d3290020431fa07090189040133c4010232d40102019d01032d32a90202329301027132a3020430a3039d020433b4010532970c02040180050131fa10100277050130bb02b81f02380771070101b431c401e70502041607056c0a0133bb2069280400,462) else (0x2e2ff503957c0408022c0800018001015c2d34a9018f04022e2d34b103035c018733d703032e3584080187040233a7010302be32f408285f050235b2721d030235d3010334d001035c018734ce030333f6010334b301045d34b1020433d701040377020301b633a54f10040234b3010433cf087e030335aa070903022d35b0020334d8010333fe010331d90187020334dd0182020308010335b1010434a901860108040233a102913058040301e334ce090740050110010308023e030110010308043c030132ac018047183805012ef003bb0a0d1e32060132bb0718030333ef0106018732cf01f80711050433cf0870100807073108012d31d701d201f90621060234af020c6407070218080235a307070c0e2f060135a30721012e050135e301032d35b8020301e334de020334860103358c010433d70187020310010335b10104039709020308200202021e0202041c020201b432ee1010018711060236d30c20030101e334d70703021c1f070130e203ee0830040233d41f180303308803ee08102005022d33a901f807051c1718290900,403))) else (if page<37 then (if page<36 then (0x1fe011e0a2006022f08003390010232d301024332d102024332cf0180030132d83107070907050d59090101f00e010938050101f00f020401fe01091820050132be02087d040231d76b3f030232c2142b0c0401338a010432c901044532c70878082e060031bc3e02019204010180010132bf212e1001030605095b0a0131ba021e7404020c0440030132c21402021001030408380301100103042002020818020231d5047808120514200801400102300102041002010e010132c901800903013c0102301002020c040201022d02002fb30390018f030132d001022d32a5020245328f0180030101f00c030938050101f00c0321040201f00f020401fc03091820050132851f3e02130501019d3290040183040232857502050e0501019d3390020432fa02080b040131fb430c3a07040601349001020187338d02027131e030100183050201cb2ed803ad70040201b430a302f210306b060232cf40200303338f081863040234b20103019d339702033381010332910180060c040271329b020433870501800303319801f20d10080a5108022c0a00,407) else (0x35aa08187022050301f0030c031f05032d33b101f00f0919060334c90f091801021d070130891b02cf7c010e2807022ef102a138080f21070f29090332f37c010e1018060231ff01f00f031e050333b301f00e01051c060331ff01f30c03061807070201e332d701f00f0a1806070201f00f0c18041906011b01db762b4f0f030621090231ff01f00f0918030617080101811e213f040234a5021b682117060201ff030607040401ff030904110f060202e833f60810180811070132f10e224e220e12070201885832f10e224e22110f0e0a0101f730e1019f0838110f092e0a0a012f86028a019f08191f29070235ad023c7f040430e201a404183f05040180430c30040434a50c6f2020030607021c028a01c12e1305040180403f03020408070132840f280742050232e15201ff212136103a080201f731e1091b0420283019090235aa080801b0040335ad023c7f04034330b701a2021c050431907f20081905042f9f01f1651d071e080a080530b85868170a1e1101073f0a03018041023c04030e0901090e0f0a0702319001a20e103f0505070234a77c07080918180107300a00018001010e02400301100103020838030110010302200202081820030101f00c03211d050101ff0509131d1206013001023e021003010c010101fe0126020818060240010302080803010801f60105021a081808070a013e010201fe01051c2d050236e10106038f0e0121150502301002020e022f0300,539)) else (if page<38 then (0x2f04b1f0303019d32b810180403180a1503031030020231f201d429020c0c24070235d608300818180a260803018933994003050188339a330d501020070201bb440908101b060234ac350505174817070235a90811100f0818180a260a0434a10811100f0818180a16100b15100e0118181f310f0501018001030e161a020e0501018001034004020202020c03011001ec030a03340b070131fb186e0302329301043291183737040235b2081632301e20070233c40104019d32a90204329367020333c6184f0303019d32e0020432ca010433c637300709050101800103400808030134a220204838050301f9328f0302050e031509281f0a06310e0031bb0304080903110c0801900a0131c2310f0189040131f3120e780401018858338e104011500701339f1d1040110f09070201f00f03020438060132ac0180471831050132e102d10711090404301f1011300c015b33b301f00708050433b301f00906031e060201f00f03021c050232f37c010e04042d33b101f1020c05040192020b0109050301f00f0306040301f00f05030401ff03020418050201f106080a040301f00f050517050235af7c0f090315060232c502e80202018909081020090135ad7e0f090712060234ba019060030b01020708110a0235ad7e0f030535ad0185080918011f070101f00f03061b050235af7c0f030535ab027c020d050535a3010d010918060301f00f090315031d300800,530) else (0x40802014040020201c1370721210502780103380802020404020103df010303da010303d6010303d3010303cf010303cb040333040036d703041e040436d70107038c030919040403ad010536da1e04030436d822021d03090601452d99067a0605012d33eb018d02200e3b07080201804f20090601053208000180010133be02047704012fa002ba3505050e096f080131d70390130f6805012ee902e73f18090712070202b702161812260a56080133ac4f020233c4010333ae010431b7183703022dfe02ea2020040302ea20190730050230a302f04b030330a303902b1f0402019d018831b0030431fa17101018050233c622154004011004020202023c03011008020202060202040438030131c201890f30040130a303bb1f162a050102d231da350505174827080110200202021e0202041c0202081820030101ea01807f0603081f0701039073170301039001031f067a03022fa002ba35030205175f080230a303a3224504024040020201f72eac03da03032eac02f06a03034a01033392023b03032eac03a3370303019d2f8603ad022b0503019d2f8603bb1f3010310700,420))))) else (if page<45 then (if page<42 then (if page<40 then (0x1b706380a040401c03807030402b118040311060601110903019d309b01c03e06050401c03e020601f80601050c050302bb0e3107070310070231b601f51209040431b601f51506010f060231b601f509060c0709070201941c01c0220111080305600a0131b601c03828015f060102b2232005110603070a560a016b01f50a0e03010f0c54090102e70707070310060302cb3f0a0707030603070903101a070707030d070408102b07110607030e520a0101c0380601052b0602018701a60f08200a07070a180a0201c03b03011c050301c03f11050204140702019d31e9101a150504101a070e040401a33f070710050302b803152a040501cb38071704043c01071e21070704053f070304090712070201b7182603057a01b71b230a050401b718290601210f070201942601c70b060105020a060f0b03019d31df01330c0910080803019d31e0092a0c0913050a090201c0380728080502182006010512011107090201c038072e040301b706420826020602319802b8112a070e06040e2a070502072107037501af113106080e1301510a0101b52d31a402a4400a070721010e02410d01018733d0050c310707220610102b0c0133f501fe01050c1016061c280a01018771329b0e2807051c22090101f807020401fe01111020050133019501b709172828083b160a01338b120e11070a5f070202b13f03070406010d1806130505070a100a030302040105020a060a090305040105020a060109560a02071127030205070722470a023e01b70a07070907120e1110180a0d01712fb2019501f5030c0c105c04360b00018001014201014001010a010101a501024008330300,611) else (if page<41 then (0x19907070a040433ab01ff020633d801857a080910060334a57e07130e050333cd01831809040301e332cf018078180e0217080234a50185180a1605023485018006731e0c14070232f102047837050335aa1818030333e76007190611060335a307020535a406210f040301ff081a0e040335aa0809130c080a0701400103083802023e010335aa400a3e1127020808015c32c9018606730e031020090236d802041e040335aa2020500a0c1d0702420180360710020f1a080201fe01110d0a19060201fe011117081107070135aa1030481e1d020508012f33a30201960265020c080335901b027c0e050435a4020b0136050235aa4048030436d70106030436d703041e2005025c33c6211f51171e07020404020130a303a317085005024001020802020135a3030411040435a307050c042c060234a77c0708090d23070233c060020634881810306920060201f8030413020a02041c01370b0004b1010133b601023388010232cb01024332c902024332c70202019d329b02023285018002017132c30408780501338a010433b404080276050101c0380601050c06020801d502081706030908700a0102a73f060b010a65070131a501b13708040332f91b1e0a0710060231b601f80303120d060232f94307090763060101c335060121050201c0380601051c060231b601c33902121060360800,503) else (0x2a6202029060150070134b30f0840040334b3171030194906012f33c60e02304842070101b633c906067b050201b72d33e810560503060240030132f102047818050235ad020183030335aa103048040335ad018104113105010801030210020201f807050c013006012d35a406080b2f060130a502c9050379240124080134ab087028040235aa01062d34b1771030050435aa20204804032d34b17a027c050434b370020435b020203b072106022d35a4060819050201b530bd1302ab0940291018090201fb04080910050208105a06200806025b33cf0f2020292607035b32cf01f807110e02210801080103022002021010020201f80711070a050201f803042101200601368036110b1f0501039803041f0404039807051a040401f807070a070702041d09012d33a901f807181806025b32cf01f80708171107022d33a901f803052f33a9019202640721070333d473071110050301ff050d0f0f12060132f95506570402338c42061f38050271308901a2020c100f30080232f3018308102005023396401918081f060201fe0105041805032d33a50601f9060813070301ff0e0a091d050201ff0e0a0c040333ef01021f02011a070231b8220e270307050207222f0b0334a20f31482105032d33a901ff080404348821780e0119060334ba4029101805035c2d33a901807818060434a24048030535a3010633ab01072d33a901f8071110170a370900,526))) else (if page<43 then (0x34b37007100403018d01ff080811050202b1180188030435a30106110403339e3111710e050301f80705030401ff03020c040301ff060b0303018831bd1b02ce2c08381808090a0333ab01f8070a0710060234ae106519040301f807050d040332fa01f807080a050301d201ff050c010f060235a307080b0e050201ff030e030d050235a406110709050233d970071f04035a34c90206018732cf01f803065b32cf7a027c07110e02200a0131b80180080633050201e332cf01807b04081a070235aa20204811050301f807050c040335802d0183030501fb04080911050234a24048030401f9020421040318202048040533d401f8071110011f070101f807030e13050201f80711070c1d06015a32fa01f8073005020199071020040233ef071f030301e332cf7a027c07110e110902019d07031e040301ff03110d0f05022e3484018008701018010e110a0132a4200180410f0f050c08010230fd02cc060857193f080201b632cf018601084048070415090b015b33ae22132d37280703010605060709061a06380a002e2d34a20304018733c82020018a050103af01023808020201e107110707021a070180090140010308047c030102a3140d21070772070140010308100202040c700301029c07050c310707056d09013801c0071110170a07043801c007050c2705050710690b013801c705132005050717620a0140010308200202041c600301029f06012e1207071b0750370b00,538) else (if page<44 then (0x1fe011110031a0607016a02140504013c01023e0204030135aa1030410a050401fe0102071820060204872d31b6043d25060301fe011110031d06025b30fd02c92071171b030801023b020031c2102901860401338901022d338702022d33850180030131f3080a0e6e0501019d329002080b1161070101d001fc020141050102ea30c50282011d22391010270a0101807c03030301807e020401fc02012120050131ba081870091816070132ca02022013050131fb18401f0f050101b4019e31d00818395f080709013381067a030232fb40710302019d309101c0490710055b080231e03709180851063a080001800101028f019d31d9420402019d32910a7d040171329b0e2f040202f033101f4005013c010108100202020e30030108200202021e20030101ff0c1014140501329b0e67030202f033105704024040020238080201018002060301040101019d31de7a3f013906002c01b531f501970840190741090131bf0450280a3e060131f501882848071031070101f80703020c050231d9780d030301f807060b30050133a748071f040233ef07031504035a34c9020633ef0106018732cf01f80711070722080130a102b301800838050234a20e032f4821060201f80703021c050201f807061b040235a3010608040335a30703051920380700,486) else (0x35aa08384b15050301fe0109080d061d070106080a09061a060101fe010504150a060201fe0111150219060101ff090510040301fe01090f0612060201fe010905130f060201fe01020f130c11070134c901021f02011a033e090031ae01c03e0101820501018001015a329104104005015b31d902c901880339060138010132df02ce0183030e2b0601404002023c010202ea32ee02018b022e040701018001034002023d040034a2202047010203033509012f33ff0184067203030e080235af7c06030401fc0303060830060101fc0303011d050201fc03030618050201e233cd7c0113050301fc0309030401ff03060810050201e233cd7c0f0b0a060201fc030c0c0920060101fc03090811050231d17c7c071110172819240a0301fc01020918011f070101fc031113041906012eef028b018523183f060201ff110b05071405070136d701020702191d023c0900348301012f850102432eac049003012eef02f001a003010180010132fb40760301328d0271030130a301042eac03ad026104012eef02ea401056050131b001d9070907030c0a4c09017c040202020240030135d52020460b35060101b331ab7202018b103131021c260b0102bb2eef02eb0180040231d702f240392505010401030220020232e102ca20081c0c1007110107071e0d0231b2018d020826050334c903041806050201fc03041d0120060101fc03041e0e1206014c0311110b010209093b0a00,534)))) else (if page<48 then (if page<46 then (0x19d5a2fdd01f908050202a42619070a15060302a5251905020a100502590a0101f72fb70284040f0904055709012f9f02b13f092705020220280303019d3091180e01b20e110f1109032e338f0818040230f301f92620040501993f050202180f070207050c0e0217071f0a510a011001b0102f06031018080233ae1810085005010e3011010906124e08015d01c0011a24070a0b1b09025d01c0112e09081016080207029d071f19071a0f074a0a01019d30911801c02e1109070331ad01d00a0e040501d0030e030601c02619070307070306180a0231d401c03f030301b40101f62ecf02df290711080201e8030e1007030e4808012f30a25d3004018c3f28080a0a021f031d0a071111070802019d31d1180e200a07091809031f05020a0f070a110e0901470c01061220112a460601019d2fd502023801c003041f021e020711263a100132a7102831040101ff030204083006012ed44302b34828202107010f090703020c0f090810400b0233d0110d0317071a02033b0a0233c93f1113043906020110071108032d07041f090f08030e1f0a27090201ff03020418050201ff03020c10200601039a0206010508040408040a02056502144005000180010102043c030103f001020404380301040c02020808300301041c20030130a103a20266040240400202023e023f0400592dd90180030101fe01050408050201fe010c0530050135aa083847040432b301f00e01091b041936090401fe01050418050201fe01050c040301fe0109030401ff0207030401ff05040810050201fe0105130920060132e15201f70811102f48061d3e0b00,598) else (if page<47 then (0x1ff0903150f050234e04b027c071e0e0c08012d32ab335301ff0513095710250b0c0131fa1937091f050234a506780718050333d85101930418050233ef070204019e32a929061f050333d10197071104022f8502b301800e32050334a506780e040434a70183071a040301ff0503190f050203d930d90180030531a831080199040301f90611110e08060134b21001800303104828101807060133ef0711101106410700048a0101338301022d338102022f32ff0202019d3291020231fb010232e61b0180030131b7057b030133ac067a03014302a403043811060204111017030e06022fac02b31020090503020b0109180f0306080301c03f020601df20030204087007010503042d3034018c0c0309030b11080908026e12012ed44202a50f4805023c0e020232fd40080302019d31d10e290b020c076909012ed402e70f410704650701030108151b071a070201fd0f3005040401c03f03020405030c0c091b07050401fd0f3005020218070201c03f030e04032d3001c00f050427070502a426190904042f30ff01c044040501c03f05030501ff030204040402a42619070208060331ac01c03f030502b12619030506051c170a050426019a2619070307100802041e1a18040301fd3f0502110960070132f1401f5e040101c03f060308155b070133b50e020302d3328f100810050233cb01032f6f32af0859400600,513) else (0x34a50477030333d018061a0a36060335b2050c101d031d0713100a02020e0202040c0202080802022d33e0450183030506022d35aa0302033006012f33ff018a7503010d2b080103d931d95047040235d80677200402021e0202041c0202081802021010020201ff03020c0720060134b2101769040201b630a102db180f3039070201b630a102db2750191f070101fc03030618050201fc0309081005020389030b06060a060201ff040d0709050201ff030613040333a13067030401ff031504051b060101ff0c0c0a040234c901020418061a070133d7100659081f06022e33fb081006591116080234d00105018732cf01ff11070719070130850386202048050234cc0c0c0c040235af7d0c1208180601318a01800806320502318a6f20022f05023384500828122e060234a70c700721050234a7040182030301fb04031e040233ab01ff080217050201b533a97c018304045c32fc0185730705042d33a901f9030533d801857406040435ab027e051105032d33a901f8070a0710070201990711020e050233cd7c0715040334a77c07070e0c17070101fb0411030301ff05030911050201a011070a040234b3010501e332cf01860277210116080134cc03190c040201ff110b050714060103880c11030d050201a0070a07070613070133d01906017803020c0f090135af018912030335af0197020401ff1804140c410600,515))) else (if page<50 then (if page<49 then (0x100102080102042002010f0c0411040131a701cf0809110a46320802200102080102041002016020020270010310100202100802027c01031c01030c0408030133f006021d11050210100202100c020218010308080202180103080103040404030101d127020301e010080403050120010310010308020245040007071a0f1907051d43090144019c100f03061c100f090a01018060100c030306070132d36710402910010e05090101e01008070302440700038a0180020140027e03014004020202027c030140080202020678030140100202020e0202040c0202080870030140200202021e0202041c020208180202101060030131a937290707092749080101b534a504770402028f33c90e030301e333cf086f040201895a33cf18040335b205135f040203060a09372840070133d90f0810493f06015b34b60864023e060103105f04040202023c030102060202040438030135d806185f0937060131d240330233050135ab027b1030410600,368) else (0x33d2010233a701022f33a50180030133a106122a6f050101b530bd02c74061050134c601043395010401b53393020432f41f020409160140040232ef07110e020837070233a1063c1e51050131a50401d10b10123e400801338701e20e22040231a701e00e0a37123f070132f91b2103031b10113f040235c14031030232f91b3203031b10222e0402338c080204339301402130050102db16014021062a07015c34af0a403905023384403703034031060228050101f008020506020703021c06013393014039090f060133964045030201e0180703040612060103020c0701338620403906050132b601e0031c0405018a308d02d0072a10050a03063c0b0232b801af31100f0306013b090201e0100f030204480700018001011001020801020220020104a0180201200102080102021002016020020210100202100808030101800103200103100404030110100202100e0202180103080802022d328402a708064257070318010308010302060247040033b507090f19100f0a16030d06150d01018060100e010504460800018001012d31f102bc0324293b24080134b90631074420450700,424)) else (if page<51 then (0x38c010433d50277030432fd284f0709050235db01032d35b0020333fe010333cf010432f50187020334dd0182020334bd02730303368237020308010335b101040393010434a9060180030401e3339836010820060110010308021e030110010308041c030130fc02d813483f050234f901032f33d47a030302eb2542200402101002021808020233d1010401e333cf019e030333d413018603035b34ce020433e7671f030335bf010434e801045b34e60204348e010433cf0197070110050101f801061111050201f80712060a050220010308020e03013680361c0d04012001030804020233e9630c19030c06011b02cc02018c04031b02d10189030331d86b01ff063b072807031b03cc020c04031b03d109200402081802021b02d1019903031b03cc021c0403101002021001030808080301200103100206030120010310040202020204030132cd0180600d0a070601490900018934a8080801a1050132f4180701019105015b35870180480400,369) else (0x2b510020a02010907022d31cf01e0100c06060301e0100c03030678070132ad1802e5083875060101e00b060b0309294f080101e7090c0309171c070231fa0201de100216270703031107150309081f0c450a012d31cf4001a01c0606181c090202b510020d0918100c44090102c110020a020141070201e0100c03033e060202850808080403053c080231fa0201de10021606030201de10020d050401e0100c0309050301e0100f030501e01c020601f00c0303063806022d339b0318090c070d080301f1030c15080403050c300a025b33c7030c090c0606030c1124400d0102c4040c020d0405330803090f09020a03041907180a0b023201ae0b070d031009160a02083b0d0101ad100f04433a060132ad181b03cd02300601181b03d1030218038666030230b71b02ea1057050230b71b02fa084f05022d30b51b02cb1f09170a18180d2e0c0132c51b02ce018c02081b070101f00c03091805011802ec019a14040101e01c0303060806012d33ba100183040233fa010433cd027e024c050001800101181b02d1018d22050120010204010202100201602004030101f00c030301701002020c0202030101f00e020201fc02014b040001f92fae01d61a0f033e160214124a0c000180010101e333d7020303d931e101870302019d31d9503f04025b01b333c6030434aa50221d040235d301032d35a8020333f6010331e17710030232f508780f040233cf06027e040335aa070920490500,540))))))) else (if page<78 then (if page<65 then (if page<58 then (if page<55 then (if page<53 then (0x1ed060c0207050301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22090202ab0e0a080f050418200902010e091801051a1111090202a6100e060407050428100a0202af10040b09350340080131cf01e01e060138060333bf140119100f0a070201f00e01054102060233bc06110416100f0901390a01020c090a0f024738080101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e0301200103100103040878030120010310010304400202083840030101ad4f032e04010c04200301100103040818030135af7c0609101406016001031010020234e8010333af01fc0f0c295b06031c04020201895b33c6406002021008015b34a70c76011d0f070120010304020e03015b34e60407090501200103040808030131d501e0100f410116200802601c020210100202700103100c04030170010915031d050517200f090315030f01018060031c03060907022001031002024d0400181b02cc0201b10501181b02d101ae040133fa010233d101022d33cf018003012d31cf01db0c090c06070301db0c090f03017d070102bd10020a020109784c0900,441) else (if page<54 then (0x1008020202060202040418030133a30467030233f83e2f0302602002021b02d10189030333cd025b0303020457030331d501e0100f4117060330f7019401c20d070a100f0901160b03100103038666091010050104a001020180010320020e0301018001032004020202020c0301018001032008020202060202040408030101d7181003020351070001f00f0302041806010180601f0302040850080003af0102101002020e020180030120010310047c030120010310010302087803012001030240020201bd23100e014006010e022003011001030208180301101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e01050478070101f30d0304020801090c1f0203480d016301e007090e0141070201e0100e01053c060231a902af100414050331f801072d31cd01e0100e0a060301e0100e010938404e0800,365) else (0x1e333cf01800302028f33d2790422050135cd69020235c838020335e818361c040101f80601111056060001800101080102042002011e01011010020118010233cb0c573804031c04080301060101018219d60209018219d52002085806021e09021c0102180802020404020102550200349e01022d33f502022d33f3020233f302018003010187328101e007090b0441340901038d04030c15050104030c0312050101e134e4110301039801050394010503910105038d0105038804031110050134ef01022e2d30fc03a304045b30fc02f132103e060701359c01022d34f102022f33d4019d0302349901850202349e01042f33f1027e04022f31ff01e007090b044101310a022f319702b10e02070702070f43300c02329401e01f0908032d013f0a0a0235c601035b34ed020333d710473f040334b00a0e0a07111807122d0a0303a6010403a30104039e0104039b01040397010403930104180402621805030c020a030333e701800604025406000180010130b71b02fd540920060110021e03011004020202021c510400,398))) else (if page<56 then (0x1800101028f2eef02d33d23050201f82eac02d35a02043f070108021e03010804020202021c030108100202020e0202040c10030101b52eef03833037050260200202348101042f33d47a030302d83842030308180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f040201b533a567030334d001045b34ce020433f6010433d47a1807015906002d2ec50180030132e102c9107821050101f807030e1005012ef01b018801a70f31181020180a0201ff03050907090601442eab01eb01d0100f10030609012f2ec1047c0458060034f2010101800101039a5a020101892e3483100641060230fc02db1006063b42070102ea0c3d03025b30fc02f10110310602180731030302f62d104104010004411f02022eef02b33d43081722070106022003011c0101080103021010030118074137040201ff05010b0d0a06011801021e020803010401011e0102180802020602020101f80106030401f9020411040333c906087010081001570900349c01022d33f1018003010235ce1a1852560600,399) else (if page<57 then (0x1ff03020408050233de0968060210060135ca67070108090601045a20030335ca6e0c020460060001800101040418030108081003016020025f040001e901fe01050c050201fe0105040810060101fe01050108050301fe010504050a095e08000180010104021e0301040802020206180301181b02d1018d040204100202020e10030131a101fc0318295b06026020020234cc010301f931e1280305090b0703041c0403011c03eb0202018001032001032eea03e7051902025d070035af7c06030301fc03030e10050132ee080877110b025c08002d34ee02012f850102432eac03f003010180010130a302da40084e05012eef02ea20204605012eef01042eac03ad024104012eef02ea40083e050131d940103604012eef1a02e120100f09012c09017c040202020220030118010135af7c0f0c0a050130ff02c9206107180607011c0102319f01fe070833075607031e020403011e01021c04020202025b0300349d01022d349b02022d34990180030131d701be0e2c0711012d080101d001fc020401807c020121050132932807030332932b0418070501349501042f3493067a065a0600,424) else (0x2b00e1109040430070302b00e011009040b29013f0a010201fd050705020529023e0a0102ad0c130903080c24080231e901e01f0908012f070301e00f10090b2d060302b00e011009020d070401e01f090b042906030f02a10e030905070208220e030c0231e901e0280831023d070101e01f060338050301ff0603083005030196019a0e1104050b07050196019a0e1107020803080546019a1f090902131a05090201e01f0306083306030603040a0707020404181b023b0d0133ef01045b33ed020433ce1f0140040234c8011030390501338c0818062238060102a80e1109040430093709011503020401070a260a360a0101e007180c040501e01f0903082d0f070230fe02d91e0b082302030803080907064002083108011f03020c121e0109082e0a0101a91f060b33112c070132ef0102150e0208072009162a0c0132b101be2317071106021f0302043807030e280901319902b10207150a0e07045b33c7180a0202030a0420220b020711070c050711181909021f050c03071f0908010e0a1818080231d01f050408271007035b33ca2304120c180704020b1111071217071209025b319702c80e1138060301a001901f090f19100f0803011e0a0737080a0702011e05020b150a10050a0901270d0134c20103135a020230a402cf1b060a10041d0515260b0118039a4d021d050135ab0d12090803111c24090235ab0e1109081401041701090810021c0f0130e31b6b01e003250830261a0a0130fc02d31868040233950161030201e333ed01035e050235c109373118050134c2010333e76d020234f0066703025a1313030101e50a090730390602319902be1811380a17070232eb0e32030435a90f31490810600700,631)))) else (if page<61 then (if page<59 then (0x5d34b10c740a0264070031c2019802010386010202ea0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c02020808700301043c0202083802021030400301338e183038040120230e07090109050a260a0101b534a5047720050102021c030135ab027b08040202060202040418030102e9019d329118370502280102020e0202040c0202080810030131c201890f6104001c03ea020134c00102349701022d3495020233e901025b33e70202338f010234af010333d41302025b34dd120180040101e01f020603011107030204087009011802e702316c050133ef01045b33ed0110040202e7021c1008690601039159020101e01f03020438060201e01f03020c0503019a020b1109050401e01f0306040401e01f05030501ff030204040401e01f06030805031801e00711070a07070331e901e00127040430070231e901e01f070209022d0802018601ff06030f29060231e901e001021c05064101e001020b110908080401e31c0903050f210702030319090305141c080201020b1109080f0a0710400b0131e901e028040430013f600900,425) else (if page<60 then (0x100402020202046904006f2ee50202592ee30180030101e130a41b02cf07020f110f0b0215070f0968100001b733d4018c03010180010106021003010c010133d90180020234a90878080905010801020e020803010e0102080802020602020131a101fc01021804021e410f0901670d0001e333d4018d030134e601022d34bd02022d34bb020233e30180020134ab7d060f04012d32ab01ff101117500407660a000180010101e333de4031130501080102041002010e01012d31ab01f00f0a0631331009020801020c0408030104020a0208680402020e0a020c0102080802020404020102650200339e420183030134e801022d34bf02022d34bd018003012d34b640310a0e060135e601022d35bd02022d35bb020234e301023489010234dd010333d4018d02025b34bf020334bd01042f34bb027e04022f34b0082063050233ce1f014033050231d90180020334ba403112040235b1010303a6010303a20103039f0103039b010303970103039301030c02720c02640600,378) else (0x1e30103018833d702022d358b0203018934af0203018833d5020180040101e333ce1079040130ff01f001132319013f08013591010335b1010433ce10020334b109400302359301045d34b8202039050135ba60020201e333de401920050134a9087803025b34ba71030235a920020432eb0e122049050235c101045d31f102be0940050334b7202031080501018934b17e030233d70a0272040234b1092057040231ff01d808100305074101150a0233cf0878030334b10971030301b732eb40030434ce0f314906027007000180010102040c0301040408030101b333d40240160502020e026f04000180010104020e0301040802020206080301040c0403012d32ab01ff100809170a4602026d0c0033d1010301e333cf08018704010180010102bd32fd020301e32b33a408285f0601019d31d93003032e01e033ac28203f0601019d32890f2030050133d70277030233a7010332d451020332fa2b4f10040108020e03010804020202020c030101e333cf0187030233cf050182030232fa2b57030201e32b33d44f04030808020234ab0186020335aa01040394070108690500,419))) else (if page<63 then (if page<62 then (0x31e82020030231d101f80e1802200f31080133ca020c090d03201d23090130f701f80f0b0c41060233e607014021050134ff0d124107030e100801339520111012050234ff0d12291807050d0f780a0001800101020602770400018001012f358306750805010402060301040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135ad010134ff010134d6010101e301025b01022d34d4020133fc0101018001012e35a2670301349e01032f33f10261040101f72f8501b301cf1118072608010801010401010273020001e134d50201358d01022d358b01800301018934a10303080109022a04080703340e0101b633cf018003023585067a030234b1094031040234a30e1a210e030d030e100a02338101fc0608064f210406720a000180010132f6204028040131e902820213300820070130a41b02b7071107030e30120a022ef002cf1407060337080909160b0135ad01042d35ab027b10050102020c03012eab02f012400f09060135ab027b030332ad18039a4b08050202060202040408710400358a010234e101025b01032f34df02022f34dd020234b30102018901035b34b10180700400,441) else (0x33af01fc0d1244050231a22901fc1f07040237210901338f029c0d262d07030e0c090135d8010435ab027e030232ad181b02ff4e050235a820204304025b31cf01f807110e02203a09022d32f902b707310a0e2b027c0a000384010202ec010202cf0102020202022d35ab02010180050135aa06020876050135aa060218040235aa060a1066050135aa060238040235aa061a20460501024040030101cb04022b03033e110801018119d60205018319d504027c0406017c02027b040001fc0201216005011b02da1010570501181b02ff52040101fc020141040201fc03020401fe01212040050103852d133f040102ff330d103505011b02da20401705011b01b201bf110f0a100f0a0d7a0b00018001011c03c9020232e1038b3e030232e1018a01c00f58081008080102020479040035b00102358701022d358502022f3583020234ab0102018934a9020203ac31d90180030101b633cf067a040101e333e60701035e060101895a33de20040230fc02ea07011051060131a202a5030418180849080101e3319702b00a020339070233b2010632ab010631cf01f80d1b040332a601fd0c0319200602319702b0260202021c070234a3030309190b11044009015c2d5a33ca0c040527070307380c0134a60a031817090c34080135bf01032d34ba0203018934af0940040235c1202031780500,501)) else (if page<64 then (0x1b101e2020802ca4603071001030b080302ca01090287010901ff010901e70a160a1005050a01b60a20030d050a0803029f38070504180805090902580801d8080305080304082c0d0c030f05050f08071b08080806080c0212200601060b060302b61e122108050302cb0f09180f09180f03060a020b0c2f0703041d040101870a0033e6010133b801012eef02f055030133c707110e02203207012eef039d022604012eef02da400823050101c0300807040201c0010538060121040102cb26190908101a07013f050507110613070101c0201807040201c0201e0111050102d811090f201806022ef002cb2619091806031c010702d81a0f110805052d34da120707090f07020117020f0828060309030418081117070301e9070907080b060101c020100f040201c0201e0109050131be010203a7010203a30102039f0102039b010203970102039304020101c020100f040201c02018030301c030020401e0100807030186060001800181020030810180020131d302040539040e280180090001807f020035ad01022d35ab01807e040001800101181b02ff4d040201ff413b030201fe01601c04021b02ea10401205021b01bb01b6110f0a100f0a08027d0c0035af01022d35ad0180030133af01fc0d2611050233af028306260c05407c0800,484) else (0x31de0198110e0a05042d2f2d31ff01e010060531a701e0020702be0a0e030601c1030b020807060331a701e007090b050431a701e0100803050401e0100206328101e702070902040703550401d20a0410040403410a0231a701e010030602be0a0e020b04033e080201c1030b0d09020208070d340b025f019907110406019907070a100f11300802010e0a0f08071907035b34a1030903150c07050a0a280c0201a701092e020f06037501af020f31050401c0032e03045001af110709170a0e08030f01a007420404019107113804040199072103050106120f28050407050c0e021e060501910e0121160a06042d32fb020732a101c00206018801b60207019f0a3003050289010730a901087901c02e020807060301f10703042105020804030d090204251c09020a350505070709011709020f0402b70a040305072c150a022f8501b301c0172805035b32af019f1f3a050402ac07180238050401c00137030401cf0108019f1802201805045b32af01b707231707070301c0380205121709060106060301d70a1a0404030703021a040803020c0e021e060633ca04180704021a1a080502d7021e0218050211080201e11707050c05022eea1b01b2019804062eea1b516a018f10300704010e0a0f0807083008035102bc1d03042f851a02e120040501af121f03052f8501bb01c0031d0505018d0401cb040d05055a01f13f090810060401c00f120f0f0503019d30c101c00f070a10030c090101870c00,546))))) else (if page<71 then (if page<68 then (if page<66 then (0x308a01c02804030907070302ca20410304100f39030402ca46030711050412200706040308019f102024050402ca49020501d70a1a04040302d90804200c04060402d4042d0303050302b423020b131a050208031a1f05010805021001d010080a07063107090201a71a0906330503038902081a040305070201ac1029081705030a08010a080602080709081a0203090c022002010f0c01020904090a0138010201c03806010523060220200202180102300103101002020801023e010301c03f05042505031e01030e0208030101bd031d0a18050301c0200717011106020b029d07050c140e0a04060c02080e0e0201af181910040422070818090f060332fa29080a0e10080703200b0507030503070801019f1031030501c020020501af18191004041c140c0309040f070302d90830070805030c140c100309030505090102b30806015e05023e0102202002021e010201c0201e01160502300103101002020e01022d1ac602042f1ac5040c0402380103180103080802020602020101a0040d100f050301b40d1003052f01b1040c010e060301b7010801a70a020702be0505040c040b07030401dc040c010608070302b707180a07410101870800,447) else (if page<67 then (0xc09030506020f08111f0a0202aa0e3a080403029e18290e011e0602081c0c030430bf02b1090e19020420080332a101c0271804035b32f901b7390f050301b709310e040301c0013703042f8502d9111819050407090f081105045b32f901c030040501b60a2e020807060301f10a0418040202ac03300f09050301b7093f0315050201f0080703021306025538019e0119050602bc010838019f09100f050501c1010610090603052f8501bb01c303063801a81003073801ab0d0b04190604018d0401c308040d1007030f05230305190f20030401913f0a03050707310307050504060e030407090f1907090f070201c31a020501bd0a160a180503019f1038030401af1120070a050301c0200717040401a101b21224030403050909010e0c02028809100f1905041c080c11130503019f1034100403141104080703090703019f241d0305043401ac0c04040719100904018d01d6030709070307031902b12041020c06022d02e3031804040390030e0a030b060201b60d040f0a10060402ca0a1603070e0a07050a0a0709050a0a0202d1121e030402b7071107110504510291100f300503018d0401cb0424050331d0281703071e060301af121f0304180217030409100f08110504281703070717060302ac2237030402d90820030509100f110810060402e120070907080a01870800,500) else (0x1001c0020601a618022804051001db0d030502fa010602ee010602e501063e010601ff030e0b2a0506300107100f12030601d80a02063801073f0307030606070709040301c033020401b718240507050201b7182a030312061a10040302ca0f11370a05030609060b1e050401c2272103052101fd020903130220051701060c0201cf080a1a04030a0707050704060202b81f1108071f060307180a070f1a050212090130010220200202100102380103180802023e01031e01030602100301029e091e01083906024201b607120f1a070703029d08081512020902010301210c0201b718260a04040711010f1a07060401b718290601051c070201b001c33c03044902b7022d0e050301c038070509130602029e41070e040f060201c0200f0f040401c801f90e01090601090802060204110404050304030e1f030f080107070a1f121e0603210707050b05030185019f07183a050401b201bf1029040401c02018030401e10e0907040301d007021e021d0205080202a937040c0c0703020d090101e010070701053907022d2f2d31ff01d70910070402be0117020f050301e0100906040302bf0a061504040401ec0405030338070201e01906053305020705030a0f020d191f0a01870b00,462))) else (if page<69 then (0x1ac01be020f2f050301c0031d031b050301c00f11070404241f010417011807010c10030503042c070232f002070509110703130a130b020804215401a801020b1120070307070c16100101c020020501d7091e010513060101a31e0204040d11030402a718070e040331a701e00e020807060301e00712030402a7150a08060503110c070804300602019f180c14280502050306010f0f0b071e09021a02b106120703021320090302c910111e040302c9010602bd01061001b010210e05032d32fb01c038040402c9070829040432a101df19030401c031020502d9210205073012030501cd01db02060e10019f3b070707070301f107030410050201c03807050c0d060201c807180139050301c901076001980711103806030185019f071804360603019f24020407111335040330b8019f19170404018733c7071f020f060401c10e29030302b4190f052405030a0e0208071106041c0c110c180503019f30020501b718020501cf1811030501c0010633c907210f0405100801061205041e01a20137040502b00106071a1a0717080301b0071831040401cf010701b70107019801a618022f050402c9010602bd3102050f3003070e050402b30141030502c901061001b038030501e9280709071201870700,470) else (if page<70 then (0x2d2801c80e010910090619290b0102b6010702af050901211728070101b70a040c040b06030008319902d60208040402c81003050720060201b531d101ff1818050401f709190f0818060232ae01c3020631f3018801b61a0807060408070d0b04110603018801b629020f050331e801e10f2116020f07025001a807210f05044f01b0220e12050301b728080a040302b1070831040402b8081021090e060201a80705020a020e28080302bd1002061f0208071905032001c018070514060301c02b0d030301c0032d03042d32fb02062e2d32f901df0405338701d00205019f29020501c31c110304030c0c092004080703070402a5030701c107073b04042d32f901df03050a0e02080712060401c201077501a9172a07070707022601ca0f071008071b0509022d32f901b7390b0422070120010230100202380103080802023e01030e0103060220030102ba0503071e2306020105190a190601050c0902080d100f2005030117020807081807032d32f901df030501af300205061b0f030502ab1802080a0e020807190707035b31f8087901b73304020906031f0c0101c0300807051d0601070731030205070709190a0102ba1509011127060202a022201c04020c12200a18050201c0350a050c050302af2d11010907060201ac019f1f112f011801870800,489) else (0x1c0201f030401e018020537040c04080703020c090101d70910030501e007090f040401b1040c040b0335070230881b02cb0f090d1a09180903019101ac142803050f070201bb019609111f020f10010e0a02308d02d70a200405018d01b60a160a10050a080231d52707018d018f21090f070213160c030283111e0f0109050908010801d80808080a050336080a010401ab020208291b0703019f2808210404019f1031030501c00106020b01091820060501c31d10030401e308050f040301c1021d13040401c1022d030501c30429030530f92d031d030d030c080304019b04081c1914070404019f3d10040502d40420030602ec0107029101070401dc040c040b060301d6070d130a150a0306090101c020100f04031907100502050305080201c001060f050418201f060401c030020501e0100f03042c0b05030c0504281007030505040c141c030903030204090101a7013711031c060202c9102f09070f0602318e0d1a0a0e0a0e0703018d0401bc04120a04100b070a0201980401a403101904060207090f03040201881000018419d40201018419d3020101e0070c080442060110100202180103080802021e01030e010306024003015a33951102023e060101e0100807053d060134a30303010809100807083a0b012d34a10714041406040711030d080304113109010711070a0818060202a40b071e12050202aa110601210f30070101cf10190601052b01870800,535)))) else (if page<74 then (if page<72 then (0x1cf14100c04030198071a030501e0100807040301e010090204050301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e06020233c707050c0e060b050c300b0130a101a301b7093f0502061b0f030401b71a0807031d060202a5071110280503319601e7040d040331c401c02e0a040307070a030d0f110704019d30a901c02905020807032d32f901c00305018801b60a31040401c50106019f291207072106012d32d901e007090b0422080201a71a0807031f1f070101b7280818040301c0010507060b38040403110d2807031e070101c030080705050201c0300f030401f0080703021c060102ac3f0a08060906020830030213050402b13f030e0703060702182703020c07050418090101d9080106050913070101ff0a0e0a07032d070231d501b3019f5904032f8501a201b00752050301e3028d432ec7080190019f3008041b02d112070302132908032f850107028f432eac01b301c00505432eac2302b61a200604432eac1b0802b6291118080332b101be022117050301bf1001b0102f050402b401071001b01028070907110801321404030a041007011801a83f050507070504090f0b0102c9102f030501a201b20e310e050502c42807030d050301c03802041807080429050434a307070a1021170704029c3f030e100706031f1a0303091504070302e9600301030e0601380707070310010d08012e309902b13311070510080201c0201807050c01880700,557) else (if page<73 then (0x2d31f202b8030e2a0707071f0a0102e30e03021d050107062a030502c91f1907040301cf2e02080205031c080102b82b0c091b050102b8113807051a06011a02b1182711070916080102b20241050902121008010711200a0e050302c9100f190710060202bc1d020401e107111038050301e1030c1504030d28080302d90f1217040302d9210e030430d60a0e021e0a070907090202d9010601e9201803040f060102d90f121e040301ab110722040502d9010601e9010601c52018030402fa0e0907050a060102c0010502b33709200402319802c9270304080403210318060301e130be02e80f020f06037901e702080e180602029107090f191006030e2908030213090f080202d908180810070807080102ca0711101a011d010909032d02df041a01030608040901030c0c0920020a022202018a0b000201f72f8502d32f0502080840030108023e030108043c0301380820030108021e03010804020202021c0301103002022010020238081003014004020202020c0301083802022001030818020210100202300103100808030102b30806011f2018070201c020100807050140010320040401890400328101d10f1004050403090403050741080102b201060401d10b100f033e01880800,464) else (0x400103200103100202018d04007e01e0110b0309060201e0100c03030638070102b00c24140402030c090c0c200321080102c5010602c0010602bd010602b8010602b5010602b0300c030905020402a7040109170b05140702180c0101e10311103c050301bb0c020501c007191c040332ad01bb0b1a011b03070201ae0201e01505020111080101c0201c03030e060101c01b020401bb0c1424040d0601019f1c41030401c020020501c11f1c0309050201c0201f030401db21020501e01c03030608060101c020010f010e05070101c020100f040301cf1810080302018c0700018b010031a502a50e02023330070102a6070315021902082d090102bb30070927050101a90e01090714060413029d0e01091806052d01f00f0901170313080313029d0e0124040f0a2609012101fd02090315200e24090102e002080b040202f7010402f2010402ef010402ea010402e7010402e30c02220401318e01f90e020807200702030c18090318060201e130f602b0080711060202b1070831090e060202bb37020402e3070908040202be1e020407240c030402bd01070289100807040401fc031503090f041908030289180705140503328801cb0806012f060401e130be02e8030501cf29110304080403210405150318090c08071f018a0900,480))) else (if page<76 then (if page<75 then (0x1b001cf0e21040501b001e01e030501b001f0020601e0100e01050438070102c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060101c007370105010b070130cf02c60e2003100602019f1e2022040301c02002050183019f0d1e161e0604019f1e2a17010906022d02bf043a04051902f3041a010306070201c0201f030401c03e020501e01e01050408060101920401a811071c041f020301070c0101c0031d030d0f0602141d0b080c0502019d30b30201be021b220203090a0202f404030904030803018e0900101002021b02d1092004031c01030c0440030120023e03012001031001030408020202063803014001021001020420020101c00b10081c050108180201201002023c0410030101c020100f040101bb0c2406040240010320010302b13c060510050304020e0301400802020206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101c01b21030201c0201c030201c030020301e0100c03018d0500,399) else (0x2d9211703031001b01028070907070202060202019f3030030304010301ae0201db120f0104070202b81f021e1f050332fa1206020f0f11090502080b0104872f8603a90907050130cf02c60e0f0e03130702328302ec12020705060101bb14111f04032d018101c2200c0e0201090301910b00369801013590010101e0100f03023c060101e0100f05040301e01f020501f00f03020438060101c030050a21050101c0300f03021c060101c0300f030301f0050a09040201c03f020501f00f03020418060102ea32f91b3711050102a70c103003020c030d090101c0201f03020c060130873602c910100b0d1007090a0101c0201f09040201c03f020501e01f0302040806011c040711030301030609010199010e110f030d0901170a0402c91f010a110504221d020109060c0309090202e80b11030502e0100c03030604019008001e0240030120010310010302043c03014001021001020220020101c01f110f051d06010818020101fe01091b040240010320010302040c030120080202040408030102e23e020220200202201e0202319601f0080718050230010310100202300103100e020202c30a0e1c12020802080101c020100e01018f060001e015020701053c018e0800,459)) else (if page<77 then (0x32cd40020220200202018731fa020301f72eac038a03032f851a02f0030330100202019d31e037030333ab0104019d3290070920050101f0030c091b050301f30c0907141d1f070140010310021e030101f00f03060734060240010310041c030101ff090310251b060132c503020c102f06022fd81b4f01fd020903090c20130b02400103019d31f62a0303100103019d32970908040233c90718180404018901b532fa11090f19070331c401c02e0a0705020206020202a430200303040418030131ef0103433196400302103002022f85038a0203202002022001031010020202a40f05042c0f090310090102bc010701d009100f04042f8502e3100305071910080201c03f0505080f0f070140010320020e0301050407200a1a0602030c091b2010060202c03c0309070502400103200402021c03080429050301c708111c030c0601030c090d121c12070201b90720030401c019071906050201e007110f0a10060332fb1106110f1109050a090101c00f3003022306021018020230bc02be12030732fa0a0806020f2007032f8502f3270810050201fb04030d040240010320010301c02019080801910600,431) else (0x404020102c4093309040202c841020302dd010402d9010402d4010402d1010402cd010402c83804030401400103080202019504000402a90205070a020202420a0102a4180d030402bc0409030839060102ad130c030402b02503080435060102bc010602b9010602b4010602b1010602ad18040311300601030c190308040d280801142501fb04020f27020503230b0102a10303152905040402c70904031904061e090102b8142904060915070102b937020502cb040218040c0414080102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e10060102a1030c190309042b080201bb14200d0309060101c020020501cf111c030306060102cd1721030302d5201807040202d70217071f050302d007021e021d0205080101c02018070302019407001b02cc020c04031b02d1092004021b02d119030310010301f00f03020310060202b8050a100840060120010310023e03012001031004020202023c030102ee050a1008053b07011b02cc022c04031b02d1290303200103100802020206020204043803015b34a40c0c04180803060902050407200302042701910900,428)))))) else (if page<91 then (if page<84 then (if page<81 then (if page<79 then (0x1d710181107290601351001ec030301090f2005040606030d0f0202be37040606040c070202ae37041404030402a4021e1d05050e08090201c0201f030204019807002001020801020240020110300201380820030140041c030103c00102081010030133b518080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806040201c020150603010197070002ba010602b7010602b2010602af010602aa010602a71806011105020703040a0a0402040e300a010105041806011108280901050901060901082908024201b607031e1a07070302aa35020502c3040216060111070201c0380601050c10070102ca0106051c01110a04060c060a0d01071101060a380602241d0201091201090801029f08160801090828080202a7050901070801112008080b0101c0201e010504060102b70318071105030f02ab041404060b032d09020705160601110f1e080201b70c1d180403100f1907030607070202cb2817032104030196080060010108010204400201103002012801012401011e01011001013808020140010304020603013c010238080401950400,430) else (if page<80 then (0x32ef0f020432f6081018040220010308010301b53393020402af180110040230ca02b41007020f0602020e020202cb09070303040c020202ab28020402af010602a81d07080430060102ad180403112b060101fb0403152005022f8502cb07111314060201ff0305280828060130fe02cb0304110c212208014001020820020102b007070a0e23060201f807051d200502021e02012702ab180719070a17080102cb0601140508070820090210010232ef07090f072908070232812001c7110719060332fb01b60a1f1101070710090101c03f0302040f060101c01f1907030d060102af28020602c4081904060e0b070131ef400202083802022f85038a0203202002022018020202a8021e1d0a0e0308080102bd10080729050202cd1b1d030202a8071110190701170802018b01c02602171110070201ef1a0f2009070601400103200206030134a6041844040201bb061f011e0502018b0201c03d070406021109024001032004020201b101a0070119390204080131d708100c1b1f060201b90720030401c019071906050202d7021e11040430d60117021e0a070905020a0101bb061f1f03010199070001e0180703023c060101e01807030301e01d0211040202bf020407030e060201e01f020501f80703020c3001980700,476) else (0x1fc03041e1f21060140010201fc030918210502040102022002010818020102de0e0511040101b90719071906060120200202201c02023e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a52040301fc0309084b05033c01031c0402023c01031c0202030101fc03090830050201b001c0201e0402019f5d020301b001e0020401c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c02011130060102b2024101041d060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d020109180701221d030608110203019a090001f80703021348060133d4031047040131d101f807050c050302b0010601a907070a0e4106011808020233d001045b33ce1f030302b70718030333ce0916030334bf010433e801045b33e6020402a616020402ab11070140050120010308023e030120010308043c030102b0030407293001990700,373))) else (if page<82 then (0x1c03e01050c050201c03f020501fe0105040810019e07001c0440030101fc030c0c093f060102f0010220010304023e030133e8040739040101fc0303250402200103040838030101fc030c0c18050220010304100202020e0202080830030102b11c0308042c06010303220311050202b41c030809270601019c040709110b0c2408014001020420020101f90309020c0c04290802100102030c0918031d0310080102c3101904060e060202a4301d0309070601202004030160019c03211d041b070260019c0328280d060201bb06200304018101c11d03160503070102b23c0201041806020202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a83c03030915060102a8010602a53c03030e100601432eac03ad02019c05006d01fe0160040120010201fc031111040201fc030c0c0a05020401020240020131e801e103041e033d070133ec01045b33ea04033b050110010202af1c020930050133ec07112a040131cd0401fb04111f0826080101b001bb20030201e01e010917050201e01e01110f24060101fe01091b040301020f0211050301fe01180c1d23060101b001c01d22019b0500,449) else (if page<83 then (0x8083003012f850104432eac02ea0303202020030140021e03014004020202021c030140100202020e0202040c1001a1040001e01f03020408300701018b01c31c2003060602018b01c03f06031806014f3c01c30319051b11080204111017030e060201d6019107050c270507030703021c1703020c080202ce0c10090305080707090302d2070a07071905020a0902018b01c1023c0404018b01c31c20090503018b01c33c03060503018b01c03f030501c0011f1f05050401c03f020603060718080302040803018b01ff060308050201c11e200505071007014e01fd3f05130502018b01c31c2011050304070928030e070901a009001e0240030102f0010220010302043c0301200103020838030102a20d130b35050120010302100202040c0202080830030101e00502170128060101ff0504152022060102ea2102023e0220030102041c03014001030208180301018b01c03f050408110701400103021002020808100301019d329002130d050120200202021e02030102cf031d031b01019f070001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe01050408300601232001de01051a06040216200b0101c03e01050418019e0700,453) else (0x34a30e01050616180807090201b70930030401b70a2f0b040301a6070034fb01015001010801020440020102bc09040330050120010201f00c020301f8040320040101ff110709171c060118010114010101f8010611311206010e010102b00d23100c0501400102380102040802013c0102380802020404020102bf010302b445020202c03d020302cd010402c8010402bd010402b8380403040140010308020201a5040002ad030c030402ad0804031805030804030d08030425080102bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c1808011302a4020308040e1112130a0102bc0c041904060e070102b8050307170a130d08016c01c40c030504030c05081c0b0202b00c0305070c10190c090101c0012f0107070602010e09181908060301c03107010605060101b7092718040301c030020501df110807030201a4070035b75202011c02eb020220023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c3001a10400,391)))) else (if page<87 then (if page<85 then (0x2c9010501b7031c0303080403180412060202b106050231050302b7081917040301e132f2041e0e04080a0802020e0201291001ec030d170409100406090c0132cd01036f31e04003020838020230100202019d31e0020402ac370203019d329007090805015001a8070a083706022e308d02c91f04032e32cc1804020b06030f0c180419050231c401b60a1f1205032d32aa028011270a0707080101f00f03020736060240010310020603014001031004020201c001300703040601072d01f00f0504012d0e0301a90b0001f0080703023c060101f0080721040201f00f020501f80703021c200601019907091604020c1010090101c0300f03020401a807001001020801020240020120200201380810030140010308040c030140010210010202080201300e020238010308080202380103080602030101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a7040406041e06020a05050401180207200901070302020406041e0e120a0102b1170118090f11070102ba0e0118061a09070102a3030e102805030711101b0d050302b30a022e08070301a60800,430) else (if page<86 then (0x2b30a171010100601339001026f32a302020187328d020201f72eac039d03022f851a0383030202d90c020e0226060233b20103019d32970c0201ac050002b0070302024906015b34aa10030234aa010402b7010402a4070903025b01042d34b0020308010334b10104018901b532fa030402be010840040110010308023e030110010308043c030101e5020809073006012d32ab01f8010605032d32ab01f803042106020191071011040201ff03020c040301ff060b10040201fd07130e040201f807140d04020f04029d071f050331d101f807110e022f070131d101f80721012e060102b007071107042d07012e30c1028a0228050234e301032d34b8020333e0010310010334b1010402be010402ba010402ab09020308200202021e0202041c020201ff03021318050231c401b7111704025a30a402cb0708171120080102a80c0c030302bc080403211b060101ff06023004025001af08090106091718090133b301024001020810020102b007070a0707022008020804030d0b041107022f8a02c02808090f060101990721030302b0010632ab01f807071a210e01a90800,419) else (0x303090309150603030c0903090c140702030c09030414110c01b009000e0240030110010302083803011001030220020208182003013001023e021003010c0101010501050c01092609090101ff050108040301fe010504053a060240010302080803013e0102301002020e0201af030001f00e010938050101f00e0121040201f00f020401fe01091820050133ab0103019d3290040f04016f32c30c030101c03e0105040801ae07006f32d202010c0440030101fc03031504024e0201fc0104140602100103040838030101a90315031028060101f00f03061823060110010304200202081820030140010230010201ff030618230502041002010e01010304090b04100c07013c01023719920205391991020836050201ff0418052b0502301002020c04020132b301f0010d010918070401f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101f00c020401f9030321040201f00f020401fc03091820050102a40a030f2015060102a1030a033405021001ec03030109072d1001ac0a00,403))) else (if page<89 then (if page<88 then (0x1fe0111102005010801f60105020a080d1b0801b60b004201014001012501f8070315072707010a0101380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002be041d02010901b2070002c950020110023e030102023c03011008020202060202040438030110200202021e0202041c02020818200301103010030140020e030102020c03010201fd020403053302010a0a01019d31e0020431ca30070904010206080301020408092703020104060a0101c03e0105040501b1070001f00f03020438060101f10608050537060101f00f03021c05025b32b301f1020c050402aa010732b301f1020b0109060301f00f0306040301f00f020501f10e05030401ff03020418050201f00f050517050201f00f03091505020501030401031007030105040503060a0e080206080a0f0820060101f00f0504191f060101f00f03061b0502030309090c0c03070202b0010732b301f00e010919060301ff05040118050301f00f090316021d07017601f0060903061f070201f00f0a1806050201f00f0c1804190601030c0903090c0c1408010503050410080f07020c09070c0805030c091305030c11070132ef0f050718040c0d01b00900,454) else (0x30bf010802b007110305019907070a07070220080101f807050c11050202b0071110011f060102b007110707041e070101f807031e031d060102b0071f0202021c070101f80703022b050202b007030411050301f107070c05050301f807140418050202b70302021805030f04029d07110e11070202b00705021a0f060201e331cf01f807180a0e070202a5071f04020b110701328801c206030513200601b8090006024003012501f9060502013a0701080103021030030102a4021303022501f8030411042d070132ab01f8071110050201f906051309050202b0010631d101f807110e02210701080103022002021010020201f80705130a050201ff050c100120060102130a061d0501329601b10721040302b007120f0f12060102a60e0901210f060101fb04030e27050201ff05011b1d05020204110d0403020418061a050232ab01ff070a07050401ff11010609050301e404180504170a0701083802023e0208030101fe0105011b05030501050c070320070201fe01061c021d060201fe01051c0719060201f901050107110d16080201fe0105012a1107070101c40408090c200507010204020232a701fd02060635010408014c0401fb030b0a2d030801400102080201b7030003b1010101f503070e33050101f806011130050101ff081029040101f8060121040201f80711102001b60600,505)) else (if page<90 then (0x1ff03060810050201fc030c0c040301ff030e07040301fc03140409050201ff040d0b0520060101fc030319040301ff0301180c19060102a40b010b050b0218080101fc03180414050201fc0318090f1106011401eb0a0a0d03110c080130bf02b102031306071c0201bc0a00338301012f85010201f72eac0390030102024003010401030220020201fc03110b0620060102f520080e04013c01023e020403010402020101fc03040d111f060201fc01022107190101bb08004e0201fc01040d32070101f903031e2305016d01fc03030301fc0201212005012d01f00f020205011703130a015101f90802160a06080f090101f9060a1719050201ce02110e02170707014302a4020111070b07034f02b5070810021e0201ba09003c0101020e300301021e0202101020030103030903020418170801380802010401b902002501f8070302020139080101f80703020c050201f807060b30050101f107050c040401a907020601ac04070a070722070101f80703021c0502319902b106081905022d2f2d31cf01f807060431d101072501f8010611050301f80705030401ff03020c040301e10106070a050331d101f8070a0710060201f80711030d0502042501f8030601e1010601c1010601a90702055b31cf01f8010611060402b007070a0e022001b80800,488) else (0x1e0100807030201c4070002023c0301020602020404380301020e0202040c02020808300301021e0202041c020208180202101020030101ff03011d040201ff040d030301fc03090810050201fc030315091b060101fb04031e040201fb041110040201a007011704035b31cf01f906110504042501ff03062c01f808090e0217070131cd01ff040d0b0b15070101ff0301180c050201fc0311130414060101ff04081014050201ff0c1c080c050131cd0401f80304121e070231d101f80708171108070101f50a161a0601c10600038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c02021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a080102070505041107011101be0a0004023e0301380101020e300301021e2003013c010201ff09180b04050140020201bd040001fc0303060830060101fc0303090c050201fc03030e0729060101fc03030618050201fc030908102001bc0700,442))))) else (if page<97 then (if page<94 then (if page<92 then (0x1b02d11903031010020202ec09180303100103080808030120010310020603012001031004020202020401c9040001f008020506020703021c060101e018050211050101e0180703020c060101e0100f03020401c8070001f8060130040110010208010202200201200102080102021002011e01030e02080301100404030110100202100e020218010308080202180103080602030101e01002043201c607210208060101c7090001b001e0100e01050401c608001001020801020420020120010208010204100201181b02d1290c050110100202100802021c01030c0408030101e00711030201e01008070401200103100206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c504007e01e0100c030306070101e0010f0107070501c40800,325) else (if page<93 then (0x3b1010101f00e010918050101e01e0105040801ce07000c04200301100103040818030101ff030910140501101002021c0410030101fc030309150f060120010304020e03012001030408020202a103180d03080601041c020210100202100103040c04030101f0030c09040401f00f05040118060220010310020201cd0400181b02cc02310501181b02d12e040101f00c03041d050101f00c030918050101e01c0303060801cc070020010204010202100201101004030101f00c030301101002020c0103020202030101f00e020201fc020101cb04002d34a8020301e333ce10030234aa010402b7070903025b01042d34b0020332fe010308010302be010820040110010308021e030110010308041c030101ff030510180501101002021808020233d01f020302b70718030333e801045b33e6070110050120010308020e030120010308040c03011b02cc020c20050208180801c90400,346) else (0x1801021e020803010401011e010218080202060201d703002d33f3020101f806010e13050101f8060111100501040f0c0404015b33ca1c04040301d60700080102042002011e0101101002011c040803010601011c010218080202040402010201d5020002b0010502a504031110050102a20d11020b050102b11805060401349c01022d33f1020234c6010333ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c0301100802020206020204041803011b02d1091010050103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f0302041801d007000e0220030110010302081803011e0210030120010302040c03012001030208080301021e020210100202100103020e0201cf0400,313))) else (if page<95 then (0x2b3010302af010302ab0c0201e4040002021c0301020602020404180301020e0202040c020208081001e104001c02ea020101ff030204081001e0070002041c03010208020204041803010390010202100202040c0202080810030101f8060111070501021e0201df040001fe0105040810060131cb01ff0501080d0601de080004021e030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090001e133ec020131a901022f85010201892eef0202432eac02f00301020220030118010101fc030c0c0a05011c01021e020403011e01021c040202020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c1003010818080301200206030120040202020204030133d018020302a40711070101d9060001f807030e1005015201ff050c010f060101e1030301110c0401d8080006022003011c0101080103021010030101f8071101060a01d70700,377) else (if page<96 then (0x35b501013589010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f3020002020c03010206020204040801f1040002040c0301020802020404080301020e0201ef040004020e0301040c04030110020201ed040008020e03010804020202020c03015b34aa02032d34a8020301e333ce02030808020234aa010402b7070108040110020603011004020202020401e9040006021003010c01010801020e020803010e010208080202060201e70300080102041002010e01010801020c040803010c010208080202040402010201e5020034a40d01020b050134e601025b01032d34bd02025b01032d34bb020201e333e102023389010234b101032d029132fa030302be010302ba010302b70c0201e40400,295) else (0x1f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d0200029001010288010102840289020002020401f90400020404030102060201f7040004020603010404020108020201f50400,287)))) else (if page<100 then (if page<98 then (0x1c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d0010101cc010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001d5010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f802a10200,280) else (if page<99 then (0x19901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b602cf0200358a010101cb010101c802cd0200,280) else (0x1940101018f0101018c010101870101018303990200019a0101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c01010197010101940101018f038d020001a8010101a40101019c01010197010101930389020001930101018f010101870381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d02f70200,280))) else (if page<102 then (if page<101 then (0x6401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b0200019803990200,244) else (0x4301013f01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005101014901014501014101013e03df02005301014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015303d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015901015601015203cb02006701016401016001015c01015701015303c902006901015603c702006b01016803c50200,218)) else (if page<103 then (0x41348102004133ff02004133fd0200019b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f702002d32c902002b2ff10200152df702001804e7020002a701022d712f8504cb04003504ca02002f01012701012301011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501012e03ef0200,243) else (0x2b37ab02002b36ff02002b36fd02002d36fb02002d36d102002d01012b36cf02005b01012d36cd0200018701015901012b36a30200018701012b36a102002b35f702002b35f50200018d35f202005901012b35c902002d01b602015901012b35c702002b359d02002b359b0200029001012d01012b34ef02002d34ed02002b34c302002b34c10200,136)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871).symm
def seedValue (i : Nat) : Nat := bankIn (if i<6622 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<6622, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨6622,0x1a6f07883841b40d7064826410e040,45,0x11542c06472c894882001864e804c6040929904f289ef198b23906510c92190023144380638903c20a0003466606092ff26134cee99d42dfc5c4c7ca13fe3398671cce217b928465a88c8193f927f82e9cb5a93ff⟩,
⟨6623,0x69bf3fd9a4ca4832418009904482000f203a,14,0x23f82c2116a21f421e08492412484418499c7338866d4cda19b3⟩,
⟨6622,0xd3783c41c20da06b8324132040,33,0x13b6239047f49e519df337c2b9858b0ba5328863eccd98fd41fb46778cdb0ba72dfc5c4c7ca13fe3398671cce20fcf28465a88b5a93ff32064fe49fe1260⟩,
⟨6624,0xdd586681f80e106d03001420990400120082038,6,0x4c606f727941e8ca1196a2⟩,
⟨6625,0x21c07403601ae0d00648280132088,5,0x13b6239047f4c7d9944⟩,
⟨6626,0xd64892c1760a804301e4090008,6,0x42402c91fda2630aca15b4⟩,
⟨6627,0x37579baca483f01800a80480200082038,10,0x24786f708781d9c58b19b62d4466d4cda19b3⟩,
⟨6625,0x69bc1f80f807403601ae0d0064830014009904302000fe041,34,0x265850b0f8625b044a0ed2058422d477c0848159e678c9049211061267847ea0fda1ecc3dc856a0d9d0c9c1870b5118d533ba3e507e199d43398671cce21260⟩,
⟨5113,0x69bc1e20e106d035c192099,27,0x640081e1050222c6784cf00ad433bc3330bfc96fe2e263e509ff0fcf2d6a5ee07e597b927fe6750ce619c73388640c9fc93fc⟩,
⟨338,0x34de0f10708368192099,49,0x82002a4465488a103c20a03f6800709043366230c70e8e1711c82e9c32686470cae193832a99af1c125de49fc93fc2ff26354c6e19dd2dfc5c4c7e78fcb2f721870a1196a22d6a3dc87e197b827fe67507ca13fe3398671cce21260⟩,
⟨5113,0xe8070836c1a00c9050026c132060,4,0x32e24f6073a13fc⟩,
⟨6622,0xd64e74418007901d00a4022005,7,0x30023f88b5309a6774cea19cc⟩,
⟨6624,0xd3783c41c20c904c822010e040,62,0xadb147f2ba864c481010d52c0a4e18b9391bf2e7e5b70b7810e5325640e88c39132208847c8c8f99903292407c81712432a6c4f9841019de08122c545d30ba70c124ff0cec99c52ff23e509ff19cc338e6710bdc976f293e5e8032e861c28a44fe40a914232d445ad49ff97132dfc3ab80069260⟩,
⟨6625,0xcdd092c2380e106d82840fa05501e0078030005,9,0x7d06cc1a4831104090c38508c3d180e9⟩,
⟨6624,0x69bc1e20e10648264110087,41,0x9e8141a1900cf086ca16aa1c485970ad40e1c6780006860927f860d0c3219dd1f284ff87e78fcb2f723f0cbdc19d4339818706ce8e1c338e67103d193f902a4508cb5116b527fe5c4cb7f0eae⟩,
⟨1802,0xdd583f01b60c004802180f2020,12,0x9202c403850ba7087666cc7f78fda293e51e8b511260⟩,
⟨338,0x1a6f0788384192099,21,0x19e020a01c2898107a327f20548a1196a22f705ad49ff8f9427fc5c4cb7f19d43398671cce20eae⟩,
⟨5118,0x5c022008003881a00a00300178080022005,3,0xfa8047894f⟩,
⟨5119,0x34de0fc07403841b60c9050826410e079,41,0x1949225644c8b028d49097412c49ff082011861c1806604950192102458a8f500c124ff0c0d184d317667743d193de26045148a1196a227b6003478717f91e903d080a90fc333a86730ce399c4⟩,
⟨5119,0x1a6f07e03841b60c9050826410e079,27,0x208038300c912d4102458a86402aac4ffc7a406092ff26134cee8f4202a41e8c9ef061c2d444f6c0068fc333a86730ce399c4⟩,
⟨6624,0xd91892c1f40f004001c806002f0148080022005,14,0x25d0a1427fc0afc17488ad30346134c5d99dd33a83d081a5861c⟩,
⟨6628,0x4cc24b0b804401f408003e81c40c00300178080022005,8,0x1a4033744a98d4b07d40f6804784ba⟩,
⟨3926,0x69bf3a20fa070832418009904382000fa07802000e8040011,38,0x49f8d041a9240e889919491eac44ac86f91532c0a679041019e011864ff0c0d18bb1d5c5a8882817171eb2674cce319c31ecc5fe424a80cc33ba67507a101523398671cce2000d⟩,
⟨3926,0x1a6f07e03841b60c9050826410e080,46,0x25d008f14280f8850d99e10e021bdc5970f56303460d0c3219dd1b3a38703d1861c28a4508c0068fc333a81254204860927bc2c547a817171eb24ffcce999c633863d98bfc93fc26043d080a919cc338e6710b5113db⟩,
⟨3920,0xd3783f01c20db0648284132087,49,0xd04016c2080b7b8d84225a3a5cccb16482c982fec7a78fcf1eac12542048b151ea04fb4b8b8f5927fe3f0c30493fc1ecc6718ce197f933a66068cee99d41d5c3d080a919cc338e67103d193de26045148a27944e28465a889ed800d⟩,
⟨3926,0x1a6fce884001fa0fa07c83841bc0dc064830013208702000c0040011,20,0x1a0802d841016f71b0844b474b14002e2e4ff0bfc981a33ba6750ce619c733883ab8b51000d⟩,
⟨3926,0x34df9ba08003841b60c9050826410e040,47,0x25346ac0f1c1b0807946a494511d2e40e889919a232e865248969558104003287ca0f021eac4ff07b3184d31766774cea0eae0f465148a27944e284600348280f50092a102430493de1e840548ce619c733882c54b5113db⟩,
⟨5119,0x1a6fcdd03841b60c9050826410e081,39,0x4e20916143f2c0a6678b7f99921d2c5930a0013ed2e2e3f2c7ac8bfc17f43d587e793fc1ecc6718ce197f933a667507570f4202a46730ce399c428a4513ca2714232d444f6c7a81260⟩,
⟨6625,0x6c8c4960fd07d03e41e40e106f03701b00c905f018008203f,10,0x7e59610145c581450a16ff1d2c6004b8b99d4⟩,
⟨6629,0xda86c8f3740fd07903841b60d8064830014209e04001c40c005502080c0022005,24,0x11e0f8825d06ac16a61be05fc0ad41b6e3e50cf089310e026068c3219dd33a81e8c30e1452289e5138a1196a2⟩,
⟨6630,0xd9189984960fe07d02000e40710340180060011,7,0x352c66e8946128212e87e599d4⟩,
⟨3926,0xd37e6e81c20db0648284132087,41,0xa7114e42850cf30db71f283c087e597ba2f783d58cf293ff092a102458a860927f83d98cec99c52ff26320cee99d41d5c3d080a919cc1b3a3870ce399c427bc4f4ca2914232d444f6c0068f50⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨406,0x69bc1c20db0648284132087,43,0x44b4a00171710903f3c7ac887c0e021bfc31c864615ec25fc0cb0ba71eac3d400068f66338c670cbfc99d330c86774cea0f4202a467306ce8e1c338e67103d193de26041870a29144f289c508cb5113db⟩,
⟨3920,0x6eaf6fbac711803c819209904081c80e2041,6,0xa000f591f862fe85fd8fcf⟩,
⟨3926,0x36a1b2312587801fa0fa07903841bc0dc06c032417c08003901c40c005502080fc060011,10,0xbde0e9733cc5bfc5a98bf81b6e3e5078119e1⟩,
⟨406,0x34de0e106d8324142099,63,0x19dc1cd86ad07061b284698fcb2f7655045068a1b0f903d6437b86400e143f0c7ab09310e023d404c299b4174e65bc21d99b31fde3f647ea0fda032c5138a27945228461870b5113d3279c4c089ed87a327f83d98ce319c333b26714bfc99d330c86774cea0eae1e840548ce60d9d1c38671cce21260⟩,
⟨1802,0x1a6f07c83841b60c9060026410007d,45,0x48b087a24fc461979e1cea23905d39974164619205f592311a243480b028d041a925bfc9a216f72df24fe4a2917a028461870b5113fc31aa6774cea0eae1e8405480cb0db81b3a3870b8b97f93398671cce21260⟩,
⟨1802,0xd3783e41c20db064826410007d,28,0x177e34485d60d0428465bdc73a8e8a24665ad8385171727f85fe4c6a99dd33a83ab87a10152339806586dc0d9d1c38671cce21260⟩,
⟨2437,0x1ac907e03c018208003c81a00c0041,11,0x286850a0bde1d422f6456a0c1e1e843f0ccea19cc⟩,
⟨3926,0x1a6f12584001c20db06482640fa068,36,0x2961ef876c16db188447dc87296ff23ac397cb029050001a65189188fd932e265d073a93fc33b26714cee99d41d5c3d080a919cc338e67100cb1452289e5138a119260⟩,
⟨3685,0xd3783f01c20db0648304132080,41,0x43d01925e784088a0d001a48c47ec93d432e83a1850a0a911eac3994a3d17a0293e2eb04c293fc33b26714bfc984d33ba3ab8bb781961e043d987a101521f281c287e199d43398671cce21260⟩,
⟨5119,0x6b274819d10f083c01b00c9060028013207d03c8100074005,17,0x7215be283c4b5082024624f50cba17f91e8467301a5861c2d4466ec5d59260⟩,
⟨5119,0xd3783f01c20db0648264100040,35,0x29c80f28a142dee3a1873a13ff001a3fbc58a8ba6174e4ff0c6419dd1d5c06586dc0d9d1c383c087b30f4202a43e503850fc333a86730ce399c428465e80b510e65⟩,
⟨1802,0x69bc1f80e106d8324132080,41,0x195232e433ec74316ca2dee28506820a1a1db0348078e0bde16382f6456a0b2e27fe508cb510e651f283c083850fc327f83d98cec99c531aa6774cea0eae1e840548ce60d9d1c38671cce20196⟩,
⟨3685,0x1a6f133092c1c20db0648264100041,45,0xed8034e30e0be70f1c155c36dcb3f8ad7001a3e50ccf13d7246848c47ec97171e284f50cb8197132e84fe474316ff27f86764ce297f933ba6750ce60eae02a4367470e19c733880658bcb870a2f405148a119260⟩,
⟨3685,0xd37892c1c20db0648264100041,31,0x25046820f021f9625fcb7b8d842f745ef07a90e741cea65d091896051cca513ca1193fc1ecc67507570f4202a46730ce399c4032c5e5c3851260⟩,
⟨3685,0x69bc1c20db0648264100041,25,0x1799152c3a40a0019742462286cb028a142d6e3a84b510e6527f86718ce197f9338e67107570152032c5e5c3851260⟩,
⟨5076,0x69bc4ce0e106d8324132080,35,0x28705500f941e0429ecbdd17bc1cea65d0918960514284ff07b319c633865fe4ce998c833ba67507570f4202a467306ce8e1c338e67100cb070a28462eb07329260⟩,
⟨1802,0x34de0e106d8324132080,38,0x8fb81e721ca3c708e4167f20a000347ca199e27ae651891a0fd932005c5ccb8197132e84fe474316ff27a85148a118bac1cca5e5c38513fc33985fe4ce399c41d5c05480cb1260⟩,
⟨3685,0x26608003f41c20db0648280132060,14,0xb40999e27ae48d0a29197032e265d0a118e861d424ff0bcb9260⟩,
⟨5076,0x34de230070836c192099,21,0x1423175839d47a8197427f83d98ce319c32ff2674ccea0eae1e840548ce619c7338806587e7870a⟩,
⟨406,0x1a6f070836c192099,25,0xf1423ac3d58a27144f28a43f0ca118e651d42581482812311fb24f507e7870a032c4ff0cea19cc338e67107571260⟩,
⟨1802,0x69bc4620e10648280132081,56,0x141e1f880f28ae60f4e05142ad8b5610402e9c4b50bfa27cc4fb057119bb0c8e18e034b0f941e044700cd794230c38382488d13811b72439475097792ec64720b02911620a000349188fd9320018249fe0f661bba6134cee99d41d5c3d080a919cc338e67100cb1260⟩,
⟨3685,0x6b244cc1e007083601920a004081e40e2060,11,0x5dc07460e881d243f2c7e18f491e906750ce60fcf⟩,
⟨3926,0xd9188c02000f90790368192099,2,0xa081717⟩,
⟨3920,0x69bc1c20d50648280132081,45,0xd1e184234106c216c918843b6032806541d184dbc9fb8d9d2ee05dd09c08db927f86764ce2988233ba3ab8cba061c17583d40ce999c633863d987e18f481f283d583850fcf032c5fe47a1015233a86730ce399c4⟩,
⟨1802,0x34de0e10648280132081,32,0x31fc3f5c8e8918a24304e949d616232efc3a20bb18f502c0a3f2c7328f491f283d58cba070a1f9e4ff0bfc99d41d5c3d080a919cc338e67100cb1260⟩,
⟨3685,0xd6484001b40c905b828013209004301c40c0031,13,0xb90134225f49088e6031f666cc7eb0fd41fb426a89f49260⟩,
⟨3920,0x44810006d02e01500a004801c4080031,3,0x25cc5c809aa⟩,
⟨4632,0x6b272ee2670e003c01c20c105b82c01500a004001e40d0067032018009004101700b003000a,23,0x529057c8a1e336c3f2c19b88481496220cc4705771b3a36dc50c8a1c14d428506ee98dc33ba67507a119cc⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨3685,0x34de10007083441920b705002640f2068,48,0x1d42260890c09a1087a12684808f5011ce359c8b119221ab03b60c7e98fe03ca073003991112220003473293e919981824cec99c52ff262eccee99d41d5c06589a209aa12783410b7b870a1a925be46c20f4202a46730ce399c4⟩,
⟨4632,0x1ac912584001b40d806b8324140099048021c0e2031,13,0x43d134212749ea912632746488c7f98fe222c26a84c60ccc⟩,
⟨4632,0x34de100070835c1a20c905002640f2068,33,0x11ce2ab048444d093d5326c647cc7d99b31fa83f6890c0ea12c0a39944d5093c1a0835249a216f72df236109fe0eae1e840548ce619c7338806583851260⟩,
⟨3920,0x10006d02a014009904802180e2031,8,0x27d83d404d0897d1fac66cc7ed1260⟩,
⟨3920,0x69bc2000fe06d03601920a004c825810c08003c81c40d004f,17,0x2c210fa107825889461ea048249088309239063ec7ea19d43398671cce21260⟩,
⟨3920,0xd3788c02000e106a0324140099,44,0x1f861ef8b9b814b2da23b60b6d8c4223ee31c4828000d1ea035249dc16eb2e883a307468e8824305d8c66613fc33b26714cee99d41d5c1c28ca0994932e83c087b30f4202a43e507ab01962ff26730ce399c4⟩,
⟨4632,0x6dfb53a0f007083741aa079,19,0x18705d60657177e3dc868b0fc31a085dc0b990e3231aa6774cea0f42339836746dc99c7⟩,
⟨3604,0x69bc4601000708324140099,37,0xe141f4a3ee8b7f8ea11f92581470897531cca5bdc76c0e901d184fdc90c0d9d1b723d407ca0f021eac4ff07b319d9338a5fe4cea0eae1e840548ce619c7338806583851974⟩,
⟨3685,0x1a6f11804041c20d50648264100079,40,0x1a9634247d28c211a3c195c32806541428341030e0a712d923108b510fcb26de5adcbde17741c223be476c17c527ee48609fe19d9338a6208cee99d41e840548ce613811b3a36e4ce399c4⟩,
⟨3685,0xd3788c02020e106a8324132080,34,0x71986551eee384c30e0ed12c663f2cb510e111f865dccbdd96b627da5ee87ac8e651b3a36e47b319c633865fe4ce998dc33ba67507a101523398671cce20196⟩,
⟨3920,0xd3788c01f80f906d032417008003f81c40b601b,19,0x58cc7bb97d41c663b6076886551c263844cec99c52ff26370cee8fc333a86730ce399c4⟩,
⟨5076,0xd3788c01f20e50708324140099,48,0x2d945164b5f8e8b26fe5bfc9aa160527725bb0bb3961f2c665f509fe0eae329265a4cba19962e2e4fb47e30fcb2f763f0cbdd19d43338508c7eb98fb1fa83d44b5116b62ec6399470a070a2ff23d080a919cc338e67100cb1260⟩,
⟨5113,0x6a743c00e106f03601920a003e81800ba055,5,0xe8b2dee34106890e32⟩,
⟨3920,0x69bc4600f90708324140099,66,0x15f88ad141e20805730ba50c902fac4d093f924220c249d613b823804d509c616491dc05e0476c17c527a836e06ce8f50337666d4cda18fb33663f507ed0f510c383f2cb510fc32f765ad89f697172f744ff07b319d9338a5fe4c2698d533ba67507570f4202a46730cba19962ec6399470a070a338e67100cb1260⟩,
⟨1572,0x34df977080838416c09b04001f40f206c03401700b401b,32,0x2d702b983120fcb141e284477c0a191da21ef061c0aa0155a239034587c915a42c8c5f598c8337666d4cda0d9d0c906354cee99d43398671cce20f72⟩,
⟨2577,0x1a6fcbb87801c20de06c032416c0a004f02000fa07903881b40d0060,19,0x5150a388a0d1d1629c8b7b8ed11a083b8069018c833ba6750ce619c733883dc87509605⟩,
⟨1572,0x1a6fcbb87802020e106f03601920b605002000fa07903601a00c005a,9,0x13f90c483674ce399c40c38508c7509605⟩,
⟨1572,0x1a6f11803f01c20de0648280132097,33,0xe220cae19503120a110c383a84cd996051fb44ea89d610e027f83ab8cba17631cca385038501961e043d987a101521f283d407e199d43398671cce21260⟩,
⟨2577,0x34de23007e03c01bc0d806b832412c08003c81a00c005b,28,0x274a3ddcb708acd2e7e2b486720d160c9a195c32a061c1d4228505390ed11c226714c6418d533ba3d087b90fc333a86730ce399c4⟩,
⟨5076,0x1b7ed91892c4600fc07803781b00d7064825810007a03c81a00b8055,20,0x2e7e5b8467213a514283ddc50c8aa01dc02b487108d16164c6320c6a99dd1e843dc87e199d4⟩,
⟨2389,0x69bc49623007083781920a004c82580ee067,43,0x12c421e0955336c2684173920924220c248e418fb336635247ea0fda2d705b848c50fcb274a3bd077c0f7727f86714c5d99dd33a85d8c7328e140e1406587810f661e8405487ca0f503398671cce21260⟩,
⟨5119,0x1a6f13308c01c20c9063828013209603d8130080028,26,0x4101211336a3eb48e419b419ba63eccd9973f1fa83f68b70918a27f86750ce60eae2ec6399470a070a338e67100cb1260⟩,
⟨5119,0x69bc4cc24b11803941c20c9050026412c07b0260100074028,33,0x19e609263eb4b5c041e10404824828121a2aac47dcb5f93ff2d945bdc68213fc338c670cbfc99d41d5c1c28ca48e141e043d407b30f4202a46730ce399c4⟩,
⟨2389,0x69bc4cc24b11803841bc0c9050026412c07d03d81900aa03a,28,0x1a404ffc58e087d15a437885500bf812aa3b6076899d9338a6320c6a99dd33a81c287810f661e8405487b90f941ea06730ce399c4⟩,
⟨5119,0x1ac904001f40f207103401940b805a,11,0x30e03df0aad0f922b4859018d533ba6750ce60d9d⟩,
⟨1572,0xd3788c01f80e106f0324140099,36,0x12aa193030e13d41d4228505390ed127fe4fe46ce8a110c484ff0ce298c833ba3ab8cba17631cca385038501961e043d987a101521ee43f0ccea0f941ea06730ce399c4⟩,
⟨1572,0x69bc4600fc0708324140099,39,0x359c6848d2019ba3f18a118bac142826146ad0d492e7e29e0b508fcb2e885eb03120fc331766774cea0eae333866b0bb18e651c281c280cb0f021ecc3d080a90f941ea06730ce399c4⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨2389,0xd37830010007f03c81c40d005e0278134090018,37,0x49f061615d0573087d11862fe055009001b5c36745a20de20cac3be076888e71a3c359c4c60d0912886764ce298bb31900d2c3248d5a31b86774cea19cc338e671030e16a2⟩,
⟨779,0x1800ba038810007403101700b0050018,7,0x12742ba030b11860d2c30e16a2⟩,
⟨2577,0x37ae0ce064830017409e04001fc0f807903881800bc05a02a814009e04c0220100072031016009003000c,31,0x66cc217000e0d34005033802f331286020c3b187b09ee333c56c83d116880fa02458900061621f42848ccc311019246ad18dc0c385a886db9260⟩,
⟨1070,0x53819c0c906002e813c07c03a01c40dc05e02d014009e04c022010007403801b00c4058028012006002800c,20,0x3366003821700140d340bcc33584e013726020c3b187b199e0f441f4048b06163330b511260⟩,
⟨1070,0x1ac907f03381920c005d027810007c03c81c40d006002f01680a004f0260110080036016009003000c,26,0x26f06690d020cd019d06ae10b02190217050b155a28444a29888069619246ad18dc33ba1870b510fcb33a867306db8d9d⟩,
⟨2577,0x1ac912583681b00cd05d028013c09904b02340f2068033019407403801b00c0058029,20,0x252a50909289901122a63ec0f811c8044c0c2416487cf309a6774cea19cc28460d2c30e1260⟩,
⟨2777,0xd37e7fb3480ec06e03601920c0050026412c08003c8130074004,8,0x2390677c673000e001a3410ce21260⟩,
⟨1070,0x69bc4cc230070837c1920a004c81b4080036,89,0x43611b24ba894a92fc284864a0c7a1908320263f8c7e18fb2aac47208fe8309003412c421707cb11d25fe4ca48fc92dd6526c1d98fab18843b60b650cfd2ea45c7cca719541a086764ce280e915b266f8573143e284666d85d397eb19ba3ab83248d5a31b867749dc17a627f8367432b8ce412aa352471d0fcb2f7867507ca0f021ea03d987a1015233981824666173f2e885d8c732870a032c1870b5116b70c483850ce399c4⟩,
⟨1070,0x34de26611803841be0c90500264080036,60,0x34c10b856c99be336c2b985d393fc277019246ad18dc33ba1870a1f14232d44310876c19d9338a3be4be296ca19fa5fac66e973f1d5c5d48bd3171f329c655068209551a925d10bb18e65032c38e87e597bc33a85adc3120e141f283c087a80f660e143d080a919cc338e182466619c4⟩,
⟨1995,0x6f5c3900fd07b03b01ce0dc06d03601a00ce066832418c0ba050027813609904b01940bc05a02b013008804101f00e806c02c00d8050018005,35,0xee83b301fe118460784ff061d06744b5048a92c125f81a681fb942404266420c8098eb32563398c7f18fc31f6546c8e411fd061200680a580110c1260e81a58af4⟩,
⟨1070,0x1a6f13308c01c20df0648280132036,89,0xa11101225a894a9211243450908e4190319cc3f5800687cb0a162d48556838917f02b5021713fc338c670c6ee99492efe5baca4d93b807663eaccdf8af4287c508c3248d5a31b867746210db71b3a195c672061c2d443b60cec99c51df25f14b650cfd2fd63374b9f8eae2ea45e98b8f994e32a834104aa8d492e885d8c73281961c743f2cbde19d42d6e189070a0f941e043d407b3070a1e840548ce619c70c123330ce21260⟩,
⟨1070,0xd3789984600e106f8324140099,43,0x29c42170ef92f8a5b2867e97eb19ba6764ce28eae32a85e98ba9173f2e3e653868209551a925d10bb18e65032c38e87e597bc33a85adc3120e141f283c087a80f660e143d080a919cc338e182466619c4⟩,
⟨1070,0x69bc4600e106f8324140099,40,0x1b3a2a8032b8a7b143838d850a042e1ab43524ba20e3a338c670cbfc99d331906370cee97631cca1c280cb0f021ecc3d080a90f941ea03f2cbde19d43398671cce2061c2d445adc3120e14⟩,
⟨779,0x34de2300708324140099,66,0x21e122f09165560cdb030b12e62e9c43e8bf81540192c77c0db71da236744738d1e0caa26304d50d6712aa25146ad0d041a925bdcb7c8d841ea43a2c217061c2d443f2cbd316b72f7818907ca0f021ea03850cba0ccc0c124ff07b319d9338a5fe4c5d98c831b86774cea0eae1e840548ce619c7338806583851260⟩,
⟨1070,0x6a744cc24b06602000f407903881a0060005,11,0x35606a589441f4a079468218bb33ba6750ce619c7⟩,
⟨779,0x1a6f0708324140099,45,0x11f7328a5b249b896f7085c25a89f313ec0c8e195c7ca0f022454508c30e19af1c1244689c090e51d425de4bb191c82c0a4458828000d246848c47ec990006161c289fe0f661d5c3d080a919cc338e67100cb1260⟩,
⟨1572,0x69bc1c20d006482640f205b,41,0x112b11a255608bd88e210901bfc38080ca1fb400384b18bfa087a66cc5d38e181c2e191c9fe184d30c86774cea0f4202a46730ce399c4032c1e8c98113ce27a61870a1196a227b60c2c7ce9260⟩,
⟨1802,0x1ac906d03601a00c905b82a4132087,3,0x44acaac117b⟩,
⟨405,0xd3788c41c20c905b82a013208703c8168074005,45,0x9eb1eee29cc3828eec10404600065143c270c10249e5122c032a6418c98060927f86764ce2984d33ba67503d19302279c4f4ca1196a21f3a3674bbc8e09032c4fa44b513de1e840548ce619c733884f6c1859260⟩,
⟨405,0x34de0e1066832416e09904381e4074005,45,0x4b1128a10246a481972e885df8a6413a52c425f14b6511f732e865240ca896a0c1267507570f4233984f7898113ce27a6508cb5113db06163c380a917f920a043808c517791c12189038516f7032c671cce213fc⟩,
⟨405,0x1a6f07083341920b704c821c0f2005,31,0x208037f80ca093a10f45880af61628065438513fc309a6190cee99d41e840548ce619c7338806583d193de26044f389e996a227b60c2c7ce96f7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨407,0xd91e7441e00c0054027813809003c80ec040005,15,0x208037f80ca093a10f45880af616286134c3219dd33a83d08b510f9d⟩,
⟨1802,0xce885001800b605402000f207102d00e8050020,12,0xc3a238834506c2120e1bfc380881110401870b51096a⟩,
⟨1995,0x49609e04e02400e2010,2,0x217843d⟩,
⟨2389,0x32ee140060027813808003c81c4060020,12,0xd6e1ab4462067711c41a2837f8701174e2c40a2a16a2⟩,
⟨2419,0x69bc1c20d006482a4132087,20,0x25d84f28921992a22ec45ec9f313fc338e6710cec99c502a4065898114232d444f6c1859260⟩,
⟨405,0x1a6f070833419209904382000f2005,26,0x385019712e60654c3207a327bc1890b7b80ca0f965a889ed93d3279c4c081858f421f3a6134cee99d43398671cce20152⟩,
⟨407,0x32ee140060027813808003c81c4040011,5,0x49612aa2c40a2a16a2⟩,
⟨405,0x69bc1c20cd0648264100079,22,0xca8fda001c66cc0cb986433ba67503d187cb2d444f6c9e993ce26040c2c7a101523398671cce21260⟩,
⟨405,0x34de0e10668324132079,29,0x82012e603287ed000e336651505d38bfa032a5bdcc2699dd33a84f783e596a227b64f4c9e7130206163d080a919cc338e67107ce9260⟩,
⟨1572,0x34de0e10648264102079,43,0x3978b11912b2c0a3a484b99558104003287ed000e2ef266cc70494541c2e3f2c5d38fc31e922fe87a413fc309a6774cea0eae032c4f783e596a227b64f4c9e7130206163d080a919cc338e67107ce9260⟩,
⟨1802,0x69bc4cc0e106482a4132079,34,0xa1316ff320c25cc77d93e627f86764ce2819628463c38bfc8fda3366065c31207cb2d444c089e993ce27b61e8c1858f4202a46190cee99d43398671cce21260⟩,
⟨829,0x34de0e106482640f205a,49,0x33d0dfe4ff84a0842e104012783850a1414e436dc6ce8f66303462ecc6413de069618702578d0401943e74c2681e5001c66cc0cb86240f965a8898113d3279c4f6c3d1830b30c86774cea0f423398065478701522ff2671cce21260⟩,
⟨405,0x1a6f0708324132079,41,0x94415d212541ca8e170c8e194032a033d00fe0038cd981970c4812bc68201951e1c5fe4c32188231766774cea07a327bc1870a1187cb2d444f6c9e993ce26040c2c7a101523398671cce21260⟩,
⟨407,0xd3783841920a904c821c100068,30,0x975924332545650ada0efb1ef24ff0cec99c51e8405480cb1302279c4f4cb5113db06164fb47ac819533a66730ce399c4338c670c7b31260⟩,
⟨407,0x69bc1c20c90548264100068,33,0x12ec27944f90a61190332886494c8f8fee1fac3f500cb93fc02a4065898114232d444f6c18597172ff24fb47ac819533a66730ce399c4338c670c7b31260⟩,
⟨829,0x66ec2500c005401a0022005,3,0x3144240ba7⟩,
⟨1572,0x34df9fd0db03e81f20f006b83001760b804382000d00300148080022005,20,0x13d658884788bab33c00c500628f66309a6774cea0f423398671cce2142306961870b5115b4⟩,
⟨1802,0x674436c0f906b82ec1700a804d821c06c028,3,0x27acb110811⟩,
⟨1572,0x69bc1c20c904c82000d0005,53,0x68a0cc41bb83610a1b0e141c044100624284c4f28c8319301ea23f68bbc99b31c12515070b833d2ff26134c3219dd33a806583d199bb28464fb47ac819533a66718ce18f66093c065c9ef07cb2d444f4c9e713021e840548ce619c733884f6c1859260⟩,
⟨407,0x34de0e10648264100068,32,0xc805150bdd19b31fdc00380068624032e4ff0cea01960f464f389e9861c2d444f6c18597172ff24fb47ac819533a66730ce399c4338c670c7b31260⟩,
⟨407,0x34de0e106482a0132080,50,0x34506620ddc1b0850d870a27946418c980f511fb45de4cd98e090e02515070b882010901278bfc986433ba67500cb07a327bc508c3e596a227b64f4c9e7130206164fb47ac819533a66718ce18f661150065c7a101523398671cce21260⟩,
⟨1572,0x34de0e106482a4132087,24,0x1eac44b4a6114c0298250f84b98f79032c508cb5113db06165c5c7ac819533a66718ce18f662ff26730ce399c4⟩,
⟨1572,0x1a6f0708324152099,33,0x12ec27944f90a61190332886494c8f8fee1fac3f5031213fc02a4065898114232d444f6c18597172ff24fb47ac819533a66730ce399c4338c670c7b31260⟩,
⟨405,0xd378384192099,49,0xbfb10403f0c05b13ee1a084f28a6016f71b080034c830c751fdc3d587e78197093c18909f697171eb206543e594232d444f4c9e7130227b64f783d1830b032c3d080a9181a33ba6750ce997f933986718ce38f663386671066613fc⟩,
⟨407,0x1a6ece8e5d849611005d82400a00300100044010005,3,0x1ec0478258⟩,
⟨1572,0x7242000f907403681b00b8,5,0x19952c8a6520ca29944⟩,
⟨2369,0x1b21d6383a419207802080a4022005,5,0x184d33ba03147c78f14⟩,
⟨2389,0x69bb47e21d0e0064031810004c824410e040,2,0x5d48b67⟩,
⟨2419,0x36420fe07802040f2041,4,0x1f963d046020bfa⟩,
⟨2577,0x36420fc07c02040c204101f00e0060020,3,0x3e4c3790bf2⟩,
⟨2777,0x13f07381dc0de067832818c08e,2,0x6b28d3e⟩,
⟨2919,0x9f84600fe07803981bc0cf065031815c08e,4,0x2b562b64cc2195a⟩,
⟨332,0x3834132095044821c04a005,3,0x4644826014c⟩,
⟨332,0x132095044821c04a005,4,0x232041340a6814c⟩,
⟨332,0x19806c035c1700a004c821c04a005,3,0x5308659016⟩,
⟨333,0x8743f00f907b03a01bc0d806b82e012c087,6,0xbde918e2fa84e80b249783⟩,
⟨3302,0x1fa07f03f01f609b,3,0x598ca29143e⟩,
⟨3604,0x12587802000e106f03701b00d0,2,0x74b8ebc⟩,
⟨3678,0x1b23d3767440f207201d00a4022005,2,0x608481⟩,
⟨3685,0x12584001f20e006d83601600a904c82400c0049,55,0x5624a3f1584173e5774ae68c1e1e845f6897201c62d145800b23178722385928ab295402acc5df4a4f947a001a4080827865d0c38508caa399313316647ccbe192031fe645cc9199943272648889419d91fde66e474d95751eb83918bce0e9c338c6708cde17a0⟩,
⟨3835,0xdd5e9bb3a21a00cc04041f20f1070036013c09c04c8240110087,15,0x283886f870e0ec847205d412e41f963f0cb5c97f12fe066e4c3219dd⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨3685,0x92c1f20e006d83601600a904c82400c0049,47,0x58a877616051de667987e59803129e558c25501c6196626787a10efb1f9e3994cca191731fe6488c91904f2250527ca3d1452284667640068fef31766774cea043d2f3c66e474d95751eb83918bce0e9c338c6708cde17a0⟩,
⟨3920,0x1b23d4e69b84961a908083e41b60d805802a41400900390180080020,60,0x18fa45f00e317d42c922a3c50a147e33c82e34ac488c511a42364066099e2d7a3c887e7976f33786748cec800d1fde66f85798b1128f4527c32e861c303462eccee843d2f3c66e47ce95751eb85e70aa39931323e6650c9c99221f865ad0ccf1920175266f4cdd97a028a45138a1199d4⟩,
⟨3920,0x4960f9070036c1b00b00548260120060,46,0xb450b8f2c943d4097099393328645cc91192309fc1768075079d0b1e66f4cdd99c71d3a66d8bcf19dd33a867640068fef337266f85798b1128f4527c74d865d0c38508caba8f5c1c8c5e7074e19c6338466f0bd01547⟩,
⟨3685,0x24b07c83801b60d805802a4120060,80,0x231208506a403f708f00f1c48407eb118a03307e189fa29765ad09c312e4219c437c87b11531de62678b000fcb1e84600c77d95631d8e53acb2317d42f9a3b9c8be1994322e63fcccf198b325631f4c9119233240647c732904f22503d40bb7977d28a45138a1199c71d3a2c44a3d149f33ba6750cec8011001a3fbc21e979e33723a6caba8f5c1c8c5e7074e19c6338466f0bd01547⟩,
⟨3835,0x3647a6e125836c12008003901c40b0049,9,0x4aa05a22678175034b0c3810f4bcf19b9⟩,
⟨3920,0x49610107c83801b60b00548264120060,50,0x87a0b55141c1c0437104910ec83f2c7e18ba825c85fc4bf80f221e843becbc98fcf162251e8a4f99d230c86774cea043d2f3c3e746ff8c7d27fa3994ce38e9d322e648c89419d91fde66e474d95751eb83918bce0e9c338c6708cde17a0⟩,
⟨2961,0x69bb3a221d0fc07c03d81c008003f01f20f107403581700b0050026c08003a,19,0x5f34b0015842b6a5950ae695952b4c5a285c90b7017222b905c7998b175266f4cdd9260⟩,
⟨3921,0x1ac8d4d87b02900fc076833015807803901c00b00490140044010005,8,0x10520b7477380d7094e06a4ac20d03⟩,
⟨3922,0xd646a6c46021d0f605202000fc07903c41da0e805d02c015807803901c00b00490140044010005,4,0x2e60496c7a89260⟩,
⟨4038,0x6b234dc24b11808b444821d0f807b029010007e03c41d00db064030417a0b0054825811007803901c00b0011,28,0x4285b8096a95242b9c57747a911522b2a5698bbe979c0cba508cce10011001a3fbccdc88be32840ba863e99bc2f40671c1a5861c⟩,
⟨4172,0x36a1b230ec83e41d00be05b82c0152087,8,0x2c52459c91f992432be6590aa39260⟩,
⟨4173,0x10e87e02000f907903c41c80be05b82a4132087,7,0x57f486a96552c52437caa3992b⟩,
⟨4470,0xd6469b8496230116889044221d0e005202000f907883a01b60d9064030417c0a904c82200e4070,21,0xfc627565ad021e857517242e7ca2714522f3c3078a1199b91f3a551ccbe199e2a681824cc38dff⟩,
⟨4470,0x1ac711083e41c00d9064030417c0a904c821c0e0060,41,0xa8d26bc5950a7597d418244e0082691042c0a2850bdb0bac22ec3a7474d954730ea6774cea104f323e648cc909924281e3c88ce90f9d332864e4c91112833b23d707230e992a683d0879b0e9c⟩,
⟨3921,0x1ac711083e41c00d906403041580a904c821c0e0060,59,0xba87a8843e2bba57345c895b618fa6708b5a125233785138a29065d162a3078bd014230c383a84b02925722ec37fcce38e9d33720d5474d88be2a8e0034cbe199e30ea6774cea191f332864e4c91198732425df4a07912833b23d70a9a0f421e6c3c88ce90e9c1c8c3e7474c9260⟩,
⟨4496,0x8c03f019808003e41e20e8070036c1b00c1054826410e060,7,0x399475093012c0a4470a9d9534⟩,
⟨3921,0x6b1c4420f907003041580a904c821c0e0060,21,0xf5127fa4640cca18ff281e6490c91192322503cd879119d21f3a54d07a10e9c33b23d707230e99⟩,
⟨4496,0x8842000f907903c41d00e006d83641900b0054826010e060,29,0x1423287e3a84ac216052bba5734b1515302ca85f04a7494fb22ce45a0cca998824726490cb1996232c84f00bbe976f2a8e65f0ccf1260⟩,
⟨4497,0x358e23011087e035010007c83c41d00e006d03641600ac054826010e060,42,0x32b8fa31c0250f40f414230c383a84b40976c2c0a5610bb097dc2c545774ae6963c2a0a54c0a7d905420a45f288a3902422ce45a0aa3800d32f86660ccf19d91eb8391874c982733ba675074e198a⟩,
⟨5076,0x1ac712588c01c00da06b032016c0980300160040005,20,0x20e31f450719bc0b0207507008db903d05d84ce38e9d33723a6c74c982733ba675074e1260⟩,
⟨5092,0x6b1c4962300fc06a42000f907883a01c00da06c83201820b6054826010e060,32,0x28fc5f30adb150722a85f285cf948e2fa85a28b75177c2c784f500068e9c1eb8391874c8dff3262647c5c21423327264883d18b90183c54d0aa39921⟩,
⟨5113,0x7e036c10007c83a01ae0b805b829810e036,5,0x15fd13f658f0b1110e4⟩,
⟨5119,0x358e24b11807002000e006d03581900ba05b82c013006002c010006e005,20,0x18fa041c3a799bc0b0207507008db903d05d84ce38e9d33723a6c74c982733ba675074e1260⟩,
⟨5119,0xd63899c4962300fc03e41e20e006d03641900c1054826010e060,73,0x24c07c0129c03f8d481a06090cacd0c7d33840c2493a19bc04284a380c9043d258250909859749320263ac928813e2a10648cc90191f2b5e1e8cbe51147173e52a4a4717d429f65a28b75163c2c4443909ff8b84183c508cce38e9d33720d5474d9547002200347ab8f9d1eb83918c0d182733ba675074e0dff1428454c8af96052a683a64b5c9260⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨5477,0x1ac712507e01f20f107003681b20d7064030416e0a904c021c0c0037,72,0xac603b49ad054c0d2438c80c401b51b0a2cdc6a40c7d338466f0602943318262d540c70fcb21aa4508ba497cc1e426420c80992b2a106480c8f8b2e1db05f288a38fc32fa84e30a7d968a1eea57f4b0d16ea2c7858888720ddc338e3a74cdb19b91d36551c0068f571f3a67647ae0e461d32609cc6e19dd33a83a70b5c95341bfe454c50d8bac⟩,
⟨5119,0x6b1c4ce2300fc03e41e20e006d03641900c1054826010e060,59,0x2b421e85630b28041c6818c7d338466f0cda8bdc1f8651a48508c122fa25350c90124f2a9653ac8b387a62f922a3cb150a8d2ca85b60bb997612aca2eb09ff915f2c0a2850ce38e9d336c66e474d9547001a3d5c7ce99d91eb8391874c982730686774cea0e9c2d7254d06ff9260⟩,
⟨5477,0x1ac712588c03800f907883801b40d906b03201820b705482600c0005,50,0x681924f01265f2463e99c208200c74072962a0e9e66f057206380d2c1604b2a01d416123804b6c17731b7207a0bb099c71d3a66e41aa8e9b1eae3e74cec8f5c1c8c3a64c1399dd33a83a706ff99960c382e10a1195472a683078b5c9260⟩,
⟨6623,0x358e23007c83c41c00da06c83201820b7054826010e060,22,0xc911147325c53ec9fc963c2aca2a408af91532a8e00347ab8e9c1f3a3a6472316b92a683a849ff9996⟩,
⟨4497,0x1ac711803e41e20e006d03641900c1054826010e060,25,0x14a90f4664dc9ea11912c7853a4a7d914722d04f90cef8ea127fe6658aa3800d1eae3a707ce8e991c8c5ae4a9a0dff⟩,
⟨5076,0x358e24b11884001f20f407403901c00da06c83181820bc05c02c01580a604c0180010005,27,0x28381218e1e0b0238040f4177c2a0a56bcadb1256173e2e103a88c1e284666e41aa8e9b1d32609ccee99d41d3837fcc9d9260⟩,
⟨4497,0xd6383e41e20e006d03641900c1054826010e060,30,0xb2a162a2a565814bdb13d420a80c24be514e9242653ec812116722d048e4c9211912a8e00347ab8e9c1f3a67647ae0e461d325ae4a9a1260⟩,
⟨4497,0x6b1c1f20f107003641900c1054826010e060,13,0x196027804640bbe976f23223d5c74e0f9d1d323918b5c9534⟩,
⟨5092,0x11004001f20e806c02c0152087,6,0xa7d964a228e6648c901547⟩,
⟨5119,0xd6383e41ea0f1070036c1b00c1054826010e060,38,0x7fc104a173e4e9c32e8e65183c527ca11861c1d425bbcb0297873272592cc7b953b332c6488c8f97ca2472451cbea14fb2d14551c7ab8e9c1f3a3d707230e992d7254d0bbe9260⟩,
⟨5119,0x6b1c1f20f1070036c1b00c1054826010e060,20,0x1cca412875090242c0a6490a9599962c944ffcaa38f571d383e74cec8f5c1c8c3a64b5c9534⟩,
⟨4497,0x358e0f907883801900c1054826010e060,51,0x4dacbae94f52f025734a8295b628584958a120b9f1708523891c0c1e28463a84b0296ab2a566644b2514e9270a53ec82a10522f94451c812116722d0590cb20164227fe64f4c8113e42322551c7ab8e9c1f3a67647ae0e461d325ae4a9a1260⟩,
⟨5119,0x49621d0e0068032018c08003c41c00db06603241820be05802b0130088,11,0x464c9a292e11724197460f147a293e508c30e1260⟩,
⟨4574,0x22807c83d01e20c105f02c81520a60520274136088,5,0x138223bc4d80a349547⟩,
⟨4574,0x49422811088741f20f707a03c41b60d906082f81740b705902bc15209b04c0258110087,12,0x21a63048a1293bb23bc513cc86990122a653acb148bac⟩,
⟨6623,0x12506a41f20f106082e816e0a9050027c138087,17,0x12522b2a41a08a3121c291e4384a9a191f3240594ccca19222d72551cab79260⟩,
⟨6624,0x35210007c83a01c20d406482e0110087,6,0x82216342e14594ccca1922⟩,
⟨4756,0x4ce1a907c83c41c80c906082e8152087,60,0x1f483ed4a111294251c45185410ff425024b0493913452e3440d8929125931d66528ccb98e6327a6520c918a142c50462cadd168a29f652108a115fd2caa58a48a9992b32d4678092490532b8c661cc9095342efa58c8c9217d923045814c8f97be2ca66650c9116b92a8e55bcc901260⟩,
⟨6625,0x112072033818c08003c41d00db06483181820be05e02ec1640b00508274128088,12,0x253c47e0aeb16f825044998bcc1418262050c0cc39594⟩,
⟨4756,0x2670d483e41e20e40648304152087,48,0x253c40d88fc15d6233a4d1497099e120d84518b05129422844e30b4515fd2caa462cb1497be205264acc731908327a645cca41923330e6484b1919243240647cb2999943244678092490532ade551c8a991232c0a5ae4a9a1260⟩,
⟨6625,0x1a908003f81e20e807303401920c405802b8110087,10,0x8c495a923f0575ccc0191f3290648ccc39921⟩,
⟨6629,0x1a907f03e41ee0f407883a01cc0d906483101820bb05b82c014c0a404c022010e037,23,0x4b0410a16fa2dc66784a2e9310150a4eecb3495b400220034b5c9920324663acc8f9994327264885418a8d⟩,
⟨6631,0x4ce1fa07f03f01f60ba,2,0x7d20fb5⟩,
⟨6632,0x8a044210007e03e41e80e807003741a80cc06082e016e0b20580290130037,8,0x26fc2a149b0146928b46598cca1939⟩,
⟨6633,0xf804001e20e806783241600af,3,0x575cadc16fa⟩,
⟨4574,0x3520f907883941920c105d02dc152087,58,0x9dd945d18244aa48341484283c67a0cf391de151a2a0c50a17b617584ffc92b953c20526434cb5199731cc645cc9199392ca65df4cf0124920a65e6cccf16322c6e4ff4b8d19e924a46480acf14d129d65918cca19222a8e6490bea1987324255bcca5191f2a5a54d0b5c9260⟩,
⟨4574,0x1a907c83c41ca0c906082e8152087,37,0x13ff2b6a5ed8b00160523bc4948814998b31cc645cc9199392efa58c8c90191f33c0492482997cd2a5a58dc9fe959e29a253aca9a164633286488b5c956f2a8e6490bea1260⟩,
⟨5119,0x10e87003401900c604001ee0f107303801b60d606603241820bb05b02c0130088,7,0x4ffcb3517b62c005814aca198b⟩,
⟨4590,0x22107c83c41ca0cc06483041760a9,36,0x2cd82850cf099e52a78454c9ff96dc2aec645c9fe97052e105344cf019243246647c92111ee29d64588bea17d32f9a551c92498e62052414c7ea96b92ade54d0ada1260⟩,
⟨5119,0x22107c83c41980c906082ec16e0a9,18,0x81b166c32924a50c8f91e4247845bc8a9956f24925ae4a9a193d20a63f548f71260⟩,
⟨6625,0x1c40d484001f20e807203501a00cc06482e0110087,7,0x594c81b199432906488c91991f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨4590,0x11083e41e20cc06483041760a9,22,0xaa519952f7c65208aa116922986784b36160527fe5b448f715472ade4924b5c9534327a414c7ea9260⟩,
⟨4574,0x8841f20f106603241820a9,26,0xa2916fd284645f0bdb165333c24a50b19199423bc6780c921922323e40788f715472ade4924b5c9534327a414c7ea9260⟩,
⟨4590,0x22108003e41e20cd06482e81600a9,12,0x2f3858c892d9924323e4078aa3956f20a63f54b7c1260⟩,
⟨4756,0x8843520f907883241820a9,20,0xcba508c30e17b62c644a50cf01924323e551cab7924920a63f54a9691ee23bc54d0b5c9260⟩,
⟨4574,0x4420f907883241820a9,28,0x17083078a1197b632705c28b1791f62f065e70bdf160522a845608b7914c252847b8a9691de20a63f54aa3956f24925ae4a9a1260⟩,
⟨4590,0x3e41e20c906082ec152087,22,0xabc97b62c0a4550b82970a22de45308b113e4249254d0c90165333244778b5c95472ade56d0aca1260⟩,
⟨4756,0x3e41e20e406483041760a9,25,0x162a2c345814ac2166c2bba5734aeb95302f8254d0c9019862ca666488ef16b92a8e55bcaca0fd832f63f508f71260⟩,
⟨4590,0x1f20f106483041760a9,29,0xc1e2f6c2e7c50a151915143faca6595762c6853acbea17cd25283f648f716692b6854d0c8d1920326e594ccc911de2d72551cab79260⟩,
⟨4756,0x7e03e01a808003e41e20e506482e81600a9,17,0x15162ba4494c90c959e23c45344a658fd91fac5918a7591622fa8551cab79260⟩,
⟨5119,0x11807e03e010007c83c41dc0e706482c01520a7,14,0xa1194522e105ed8ae397872c0a5474a8996532a8e5bf8aeb956f⟩,
⟨4756,0x1f20f10648304152086,23,0x58c4a7d9219299a47989ff95d72a605f047ec8fd82ca6551cab7929423dc6648cc3192023bc54d0b5c9260⟩,
⟨4574,0xf907883241820a9,18,0x92b14e922a440888a3914c20a64a508f71653332464808ef15472ade5ae4a9a1260⟩,
⟨4590,0x1a808003dc1e40e806c83581820b805802a414e087,22,0x60f14c6173e529cb351600331864ec92997bf2f7c5814811115222a8454c829116822ce53a48a39260⟩,
⟨4756,0x2660e004001b20c105f02f01700b0,4,0x183c53185cf94a7⟩,
⟨5119,0x7d81ee0e606b030417e0bb,3,0x5800b35160a⟩,
⟨5450,0xdd583f80f40760308178082037,5,0xa4e17e863707e599dd⟩,
⟨5497,0x1baadbe83c81cc0e4,4,0x33846718be197c6⟩,
⟨6624,0x6c844401c007c83dc1e40f107303901b20d606403041780bb05c02c01300900120050010005,41,0x13c02d4c5a9c68186e70126124421e8c7d33841650cde02430632609ccee95792c5a581450a0c1e0f464a505cf94a727fe671ccdb19cc334066e4be417c42f805f14b5c80731bfe6580cc60b14⟩,
⟨6624,0x4401f80e006a01f20f106082ec152087,34,0x7590ea12f6c508ca1e12942c0a575cb15153033c04778006916822ce1f34a7e10b00612413c28711e523dc5928b1e165429f6594cb5c91472a6855bcaa39986⟩,
⟨6625,0x13309281b20d1,3,0x3ac875097b6⟩,
⟨6629,0xdebe6e84960cc064027813009002c015006e0240100050010005,14,0x63e8093338e340c6ce99c20b0210f4cde0243027c0648c138073⟩,
⟨6632,0xd916b1f37424b08c035813005801b8080014008,6,0x2bf858104866710ce399cc⟩,
⟨6634,0x6c8b4db9ba12583581980c8060828413c09802c00dc05c02400e0050010005,16,0x1194105001c009130486088cf40d03338c31f4ce100730f466710ce399cc⟩,
⟨6629,0xcdd092c1ac0cc064030416c0a104f026012007603301600a803e01b80b805002400e0050010005,16,0x4081490c2a18410a70608433181920b3066f0cf519d433ba679400887a3⟩,
⟨6634,0x1baad90892c1b40cc064030416c0a1033015006c02e00e0050010005,24,0x38048403f8e080828387858b8598336a28380d58c7d33883b4c68199c733b06730ce519d4183c6718ce10a13⟩,
⟨6635,0xd916a6c2c00e006601840b005602a014004001b,7,0x1cb432a8d141a063640ce619c6⟩,
⟨6636,0xdebeb201980c806082d81420360120070028005,10,0xcda8414141c024c63e99c41a06671cce10a13⟩,
⟨6634,0xd90892c1f20e006d03581980c806082d814209e04c02400ec06603081600a805001f00b805002400e0050010005,12,0xe5a195432a0d9d33d86290cee99ea33ca3af830e07a3⟩,
⟨6636,0x4622200fc06a01f20f10738304152087,59,0x284cce119e5338c66e48c88e9b33d436e4a3d069a27804b84a5f923833c252305aa8d842c0a4aecae695d72c5454c077c88be23bc00343e694fc1eee37fc85803092090413c28711e523dc5928b1e165429f6594cb5c991832c0661848a925633c064eca7491472a6855bcaa39260⟩,
⟨6637,0x7d81ee0e606b030417e0af,3,0x5800ada95af⟩,
⟨6638,0x2fc11006081fc0ec06e027812408203e010007c022005,4,0x1688261c36700af⟩,
⟨6624,0x23111007e03500f90788304152087,84,0x1f865a9805711912780158ca44945d0d5867b868180931a90671821e8c7d33841650cde0a2e04860c647e58a1417b830783d195bc2b703c8494a0b9f294e4adccf698dc3068609cc0d19dd338e66d8abc99cc334066e4be417c42f805f14cf6125633c06630cb011de22d0459c039800d0f9a53f0a748f771bfe42c01849048209e14388f291ee2c9458f0b2a14fb2ca65ae48a395342ade551cc9d9260⟩,
⟨6636,0x46221d077030417e0b0056029813e087,4,0x24ac4504a489260⟩,
⟨6638,0x37afa6ecdd027813809804801840b004902080e806e005,9,0x491087a04f009f0192304e60683a999b6⟩,
⟨6639,0x34dd9d1cbb044013c09c048018409204101d0080022005,2,0x248813c⟩,
⟨6640,0xce80278130061027810406e011,4,0x88e165435719b5⟩,
⟨6640,0x1ba9d3703f013c09803601840a004f02080f80740370100044010005,8,0x7b4023c37808c5092267c00188a1b⟩,
⟨6641,0xdd4eb234db9ba12507383981ca07e03b81bc0db068032c1900c606202781380980480238118066030816008203e01d00dc010005,24,0xd18608833b813e087a67c07b48fc233ba67b878e127c2e34321c6b28c7d33883504ce399ad0ea666d8ce319c2⟩,
⟨6642,0xd64e6901f20e106c827013009003301680700240100050010005,12,0xfa10f400d19dd0ac616500d799d4051e367476919cc⟩,
⟨6643,0x69b013c098048010406e005,5,0x5df0b2a0648cda99bc⟩,
⟨6644,0x1ac8d4d87301b80d0065031011804c,2,0x6768d03⟩,
⟨6641,0x1b21d6466e84941ce0e607283180fc07703781b80db068032018c0c4056027813809804802380cc06102c010407c03a01b8090010005,25,0x43d0cee67c00208d1f33e83b4ccec19ca1f846774cf899ee250067443a999b6338c67106438d41338431f4ce399f3⟩,
⟨1262,0x6b2337424a11887383981ca07e03b81c20de06e036c1a00c806303101780ac052828013c09804802380cc06102c010407c03a01b8050010005,38,0x61e80571d8200702771821027c10f4cf80f1c19f634b448a9282076649589ad126728c067c49c287cd33a253f0c8618ea1c381d4ccdb0a1b3388321c6a099c218fa671ccf99260⟩,
⟨1262,0xd6408c43f81ce0e607281f20f107703841bc0dc06d83401900c606203041780ac052828013c09804802380cc06102c010407c03a01b8050010005,33,0x31118a10f448a867724ac067c020935a2cdc3c70681943f2d6859ecb5384ee190e31f4ce20d41338e5ae49c287cd321830783a999b61d7c6708cf99260⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨3323,0x6b2734819c07c83841b60d905e028013009404801980700240100050010005,11,0x681d999dd24ce06bccea19f21b3a3b48ce60e1c⟩,
⟨6641,0xdd483f00ca04901e00e006402400a0030010005,6,0x7728fc209bc006800b81ab⟩,
⟨6644,0x82016c07603300f807003701900b8050006,4,0xfa40810c2a9842⟩,
⟨1262,0x11887f039c1cc0e503e41e20ee06d83641900c606203041780b6056029414009e04c024011c076033010407c0370140050010005,46,0x10106ac30de1c5002b82de1b1236900d5818709b8038476119f409d826e857b090a190e31f42770d41338e33ecce319c233e6286c7ce8011270a1f346ff990c33c23ad875b97b61c381d4ccdb0ebe1d423078b029260⟩,
⟨6645,0x1ba9d6407f039c0fe07c83c41dc0de068032018c0c105b027813009004701d80b004101f00ec06c005,28,0x168c2c305fa0fc231ac3f28b539821304e340c3668bdc033e1ab8cda8a0e190e31f4ce20d41338e5ed87508c1e2c0a67085099260⟩,
⟨6646,0x1babcd206701c20a004c02500ca06102c015408202400c0050010005,10,0x93483b30ac63f0c00d013603aa06bc6da99dd⟩,
⟨6646,0x359219c07c83841b60d905e028013009404801980c20410120050010005,12,0x1da467d82e699d419f63674ce60dff1c381d4ccdb0ebe⟩,
⟨415,0x46222107f03e41e40f107703a01c80d906b032018c0c105f82f016c0b0056029814a098048023810e07602080a0028008,66,0x312865e015c0ef07e1182f305060d41ec96a730446084c13843d1a061b345ee19b4033e1ab8cda8a0e190e31f4ce219f51a82671ccfb19c2142613b8cf619550ea63870cc299b62eba5b1caeb8ebe1d6e5db4cf08ea12f6c304c60f16b9001a4e143e699d129f837fcc86193d32966540ccf0ef92f7c58145aa9260⟩,
⟨1262,0xdd483f01c006102c014009e02000f8044018008,8,0xe5e62847e11817303409301ec86cd⟩,
⟨6634,0x1b21d6469004961fc07f03e41e20ee07403681ac0d506403181820bf05b02c014209e04c024011c07603301840b003a01b00b805002400e0050010005,30,0xb950d411a9013b8a22996a32aa6614b5315cd33d412a403f04140d5c66d463e99c2117e283850996b933a22d54a1187a31d7836e4ce219c7⟩,
⟨6645,0xd36027813009002681240740370170050010005,5,0x18240070064846319bc⟩,
⟨6647,0x19d0060828413c09804801340920370120070028005,5,0x91304410500c919b5⟩,
⟨6645,0x34dd9fe12583581820ac050827813009002d016009a04901d00dc05c02400e0050010005,15,0x6750cee857f0486006800e008811b267dcce319c233ea06a403987a3⟩,
⟨6647,0x1ba9d6467f84961cc0e503f01e20dc06d03581a20cd06403101820ac050827813009004601840b405801d00dc05c02400e0050010005,19,0x13b820a00880d5c66d46a408c6337831fc63e99f519e25ca8b980d840f463af0ce219c7⟩,
⟨6648,0xdd4eb204cc24b0e703f01f40ee06f03401900c6060828413c08e030816009003a0170070010005,14,0x3f04ee0970105035719b51a822318cde0c7f18fa1e8c75e19c7⟩,
⟨6649,0x37539d012583f81f809e04c02400c205802800dc040005,6,0x7558fc21f941cc4c138192⟩,
⟨6650,0x375211907f03f01c006102c014009e020,7,0x1cbc6ab18a01f843f28c119827⟩,
⟨6629,0xd90eb204961fc0fd07303940fe07c83c41dc0e806e03681ac0d506403181880c105f82e816c0b0056028413c098048023811807603301840b405801d00b805002400e0050010005,38,0x3f04ee0ab4102012199fa11b267e46a58d0633ea3234cfc19f7288a65a8caa9663330a5a98ae699e533d466f857996b900e66744b028b550c38508c3d18ebc1d7c36e4ce219c7⟩,
⟨6645,0x3753a9ccdd092c3f81fa08003f81aa0c805d02d813a098033016007602e0120080028005,22,0x700fc209d8609cce314760b88041c63e99c21f462838cde064c162e15cc57b08e10c3851e8ce21260⟩,
⟨6629,0x6c8759024b0fe07e83981ca07f03e41e20ee07403581aa0c806303101820bf05d02d81600ac050827813a09804802380ec066030816005c0280120050010005,31,0x1cb4c5004a918fa608c21e99bc0486195432a0e1d1c3c1604cf519e515e667d4ce219c72d7201ccce8861c0f463af075f069a28f450b09471423⟩,
⟨6629,0x364224b11086801fc0f907903c41dc0e806c83581900c606082fc1740b605802b014209e04c024011c076033018405c0280120050010005,29,0x72d097062907d1843d33ba195432a06571c3a368c6ce8ed233ca5b606dc975d28f44b8475f0ebc1bfe652cca81998333c581430e07a3⟩,
⟨5076,0x92c46210007c83d01d00e406c83581aa0c606082f01700b605802b014c0980480180010005,17,0x19d433ba3800c138e1e0324284ccde19c2338c37089ea01d92eda5dbca47193b⟩,
⟨6634,0xdd56c844960db06402d813c098033016009a02e0100050010005,23,0x22000e08c50486164c5888a0e337206ac63e99c41da6671ccec19cc33946750039947a338c6708cde17a0⟩,
⟨6645,0xdeb892c1b60c804f026012004d0120060028005,7,0x24c63f043d337216382c9947a⟩,
⟨415,0x11887e03500f90788304152087,75,0x24c21e8c7e297a2838506824333ea609ccee99ea1a0c5cfc95e1955330a575ca5f9452289e5e808c814492eba4f50cf2891524ac2e103d1948e28462e385d6019f25285814bee162a2a603be4bdf19e03276646045f11de22d0459c039800d0f9a53f0a748f771bfe42c018490542090413c28711e523dc5928b1e165429f6594cb5c91472a6855bcaa39260⟩,
⟨415,0x7e03500f90788304152087,56,0x22824944c9b148e290c2b647db0fa3287a5ad0bb612ed2e365d84aae143f28465610cf096052bba5734aeb97dc2c5454c0be119a233386628cbf996e32bc6568ca7019f209041508f290b023dc5928b1e165429d253ec8a3916722d054d08ef16532d72551cab79260⟩,
⟨4496,0x12587e03500f907883541820a9,30,0xbe094eb2a3a47888f28fd12ca84c2ca080fe82ee65dbc8ef16532ade3f607ec98e032063f585c21423183c551ca9a19361fa8067cb5c9260⟩,
⟨4496,0x12587e03500f907883681820a9,26,0xa7d91e22c783f44985976128203fa08ef16532ade3f64c7019031fac2e10a118c1e2a8e54d0c9b0fd4033e5ae48c81260⟩,
⟨4590,0xcdd892c2000fa07883a01c20c105c02a414a086,17,0x15d72b6c5d509298b9f173053a4a798fd6330a2e10a118c1e2a6864d87ea1260⟩,
⟨6624,0x1c20c80608284112086,6,0x7e8931e27b663807ea1260⟩,
⟨4496,0x92c3f01a807c83c41820a9,31,0x39407478b8e33c047888f70e9b1d4466e4b5a179e28a45138a279190183c508caa38f542ade5ae4a9a11de33663f68c9b196f333a3f500cf9260⟩,
⟨4590,0xfc06a01f20f106082f41520a4,26,0xcf096052ba45f04a6715162a3a494cb2516542b2a59a4b4516532d723f587ec19851fa8067c8c814cc2a6855bcaa39260⟩,
⟨5449,0x13307e03500f907883441820a9,13,0x17c12a925918cf097b62ca65ae4aa3956f1fb0067c8c81260⟩,
⟨6634,0x99c45821c08003e41e40e805802a414e0a4,6,0xbea17c1150e544cb028a14⟩,
⟨4496,0x7e03500f907883041520a4,31,0x5950a8c97d41fd65f04a8b1530294e575ccf015492f6c67a88f711e2299854d08ef16532d72551cab78fd8326c66147ea191a1faa067c8c81260⟩,
⟨415,0x3f01a807c83c41820a9,20,0x2a925814aeb962a2a605f04b2a14eb29f64640cc28fd81fa8067cb2995472ade5ae4a9a1260⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨4496,0x1a6f118833019006603081680a0008,18,0xcee81b533a83b7868d0d9d3398092064e8d04338e3b4463f19c406a400347ec9260⟩,
⟨4590,0x34dc0cc06402d813809804801840b404101b0080010005,15,0x60bc05518220d1400f42e685ef087a19e02ca99b4336a2838ce10a13⟩,
⟨5424,0x8c440a0b603b019807c03801b80b8058028,11,0x26e83e90204066e6150c208352002200347ec9260⟩,
⟨5424,0xd3766e84620b604f027013009003b01b00cc058028010407c03701700a0022008,18,0x530563118a1ab0121819217b86084c17153000620d480068fd9336c1da450d9260⟩,
⟨5449,0x69b7375977066032013c09c04c01840b404101b8090010005,12,0x8231f468199c70a2215402ca0677336c1da450d99c2⟩,
⟨4496,0x133092846222110e83f81fa0f907a03c81dc0e806b03441980c806203041780b605802b014c09804a02400ec06c03300a0048008,38,0xaa519d41be037a4a98043d2a9267cc8f71190122a495870e166e1f685d743b499ec16aa5ad09b5926829623acc75f0eaf33c23a84bdb0bac321866780068fd91b084a08c751260⟩,
⟨4496,0x4cc1a807c83c81e20ee068830416c0a9,63,0x4f50cf2935c122a5d70a121256173e50fc5c2148e24703078a1191902b083c70b6317dc2f023ddcaee95cd2a0e22f8b5c91de320c6460c9d993d32f86678cc91988332800348b414fb270a1f34a7e14e91df242dc18490542090413c28711e522a85ef48b3954733223f6491c9996033e55bca9a1260⟩,
⟨5076,0x92c38010006082ec1700b0,3,0x2e1060f1423⟩,
⟨5424,0x266114888443a1c007c83d01e40f107783901a20c806303041780b805802b012c094,26,0xa0f175d287859ac9b5971a2d8c4e80a578eb31d5e5cbc75a19e11d425ed89ea12542e8656e8bed16b9329464f4bde9260⟩,
⟨4496,0x13306a01f20f207883441820a9,27,0x58a48c815072a60413882a11e522a85ef48ef199133246650c9d916822ce3f64aa394fb270a53a491c9996033e55bca9a1260⟩,
⟨5424,0x26611884001f20f307402dc1600a9,7,0x41388f210d722a664c07ec9260⟩,
⟨5449,0x13307e42000fd07983a01c00dd06603041600a9,12,0x285c48e0a1194582f6c6658cb3199e33245dc8bce1260⟩,
⟨5449,0x13306a01f20f107703441820a9,26,0x7508eb32ea85524b5a15842bba5734b5c997c333c6648cc4199422ce3f64aa394e9247266580cf956f2a685fd48c81260⟩,
⟨6629,0x24b11884001de0c105e02e01600ac,7,0x56d892b0b9f27a83078c9d9260⟩,
⟨4496,0x9983500f907883441820a9,30,0xb3515a924a856d8a578eaf33c23a84bdb19e52e865524bfa17db2320551cb5c9994330066448b40fd929f653a491c9996033e55bca9a1260⟩,
⟨5449,0x3500f9078830416e0a9,20,0x209c43548f292572c52454ccc899923260459c7ec954729e053a491c9996033e55bca9a1260⟩,
⟨6636,0x24a11883cc17c0bc05d82c813c09c,6,0x30d065e28365fd4bce1906⟩,
⟨6645,0x4942310fe07b03981c407d03e41da0e406e03401900c105f02f01760ac052827813808c,12,0x29ec33b4a25176f1a5a1868ac2065e2d68506cc8314f0⟩,
⟨6647,0x9283d81cc0e203ec1da0e406e036c1a00c805d82b014a08c,7,0x34b4676958429ec5c8cb37176f⟩,
⟨5799,0x12508c444221d07c83c41da0e407083701b00d606803201820be05e02ec1600ac052827813808c,18,0xb63136b2d4e5d70bca99f733ea573cbde99ec332e64f4ca8197c333c53c0a7d9385⟩,
⟨6645,0x92846222911088741f20f607883bc1da0e407083781b80d806803201820be05e02c01580a504f0270118089,26,0x6768d2d2b085ad0b8f94f62fea5e70bb917be2b704ad492b16a727404138824105420a43f64ca5193d32a065f0ccf1260⟩,
⟨5321,0x6a01f20f6078830417c0a9,42,0x9d016a722b0438c80f11e533ea4778cc8999222ce575894a14c929123ac4750928028c663a898f14a732765ed8cf295d723206620cca14e9247245a07ec956f332c067ca9a16b92a8e5814aa49260⟩,
⟨5799,0x10e83dc1de0e4,3,0x5ef4bed17f4⟩,
⟨6645,0xe607283880dc06b834019c0cd064029411804c,5,0xced2e3e53d8bbe976b⟩,
⟨6647,0x7783981c407f037c1b80d6068033819a0c8052827811804c,5,0xced29ec5c88bb79483⟩,
⟨6648,0x6ea75919ba07f03f019c0c804f027013009003b01b80d8066030816008203e01d00dc010005,22,0x34618d70cee2d0c6ab0f69087a3f087e519dd33e0321ccf70d48338c31f4ce119f30ea666d8ce219c7⟩,
⟨6651,0xd6406d81ec0ce06402ec1700b6059029812c09003601840820360170080010005,14,0x18843d190e66d06a419b518fa670846089fc14266704ce219c7⟩,
⟨6648,0x3753ac8cdd03f81f80ce064027813809804801b80d8066030816008203e01d00dc010005,19,0x6088346013e0cee10f47e119f0190e67b86a40f5f18fa6708cfc19f30ea666d8ce219c7⟩,
⟨6645,0x24a10e87f03d81e00e6071036c19c08003f81f40f907b03c81da0e406e034019c0c806082f01760b805b02b014c0a5050027813809804b024011806e01f0050010005,47,0x1228cfd84550d14173421e8c870cf01654cda0d48338c66d463e99c213f8284ccfc19c4338e67d8bc40dff296a67dccfa8d2d2b085ad0ca5196a29e04e143e699d129f83c70bdb0b141df25ef43a98bac336c3af87509605⟩,
⟨6647,0x7b01da0e407083741b60ac,3,0x5610b9a1797⟩,
⟨6651,0x10e87f03d80fa07c83d81e40ed07203841ba0c606082b012c061,8,0x2b085cc8b54975c33ee4e8075c8eb6⟩,
⟨6645,0x3500f907903c41820a9,63,0x4a00cfa935a33f61438827030923ca5bb8ba49154216e5ef48ef1930321863a8c9e995032f86678cc91973332a00349c295d61e425ed87508b552202304c5d619e522d06400b35143c2cd6524492a15b629d248e4a6496a72bae4640b0295492d726620cca11671fb26658a9a15472ade66440cf9260⟩,
⟨6651,0x34d80f305b0278130041,2,0x5298a13⟩,
⟨6652,0x1a6ece8e5d822009e04e02400c204902080e8040005,2,0xcf7843d⟩,
⟨6653,0xd3767473759760c806302200ed06782c01520a004f0270130087030812408203a,6,0x8d29066209467f03b4800d⟩,
⟨415,0x1a807c83c41820a9,70,0xac20fc926b23efccfe99b50b281654091182730346774be319c618fa6708cfd99c72b525f14bfc97db33ea5244a1e166a1628495088095b618265324b5399b61d7c3a84bdb0bac33ca5758aeb91902c0a5524a74938522ce45a00069988333c65f0cc012391fb263a8c8618f632006650cc91991332c067caa3956f2d7254d08ef1260⟩,
⟨4496,0x9984941f80fb07c01f20f407883a01ac0c105f82ec1700b0,7,0x575cbed19e127fe5928b2a16b9⟩,
⟨5321,0x6f5f5379ba10e838419c09e04e026012006102c010403e008,21,0x3e0049835bc6a4007d014e02b0345043d0ac616501211834304e60681a8800d1fa866d83b49260⟩,
⟨5321,0xdd4ea6f3759a310e83f81f80e1067032016c09e04e026012006e03601980c205802080f8074008,13,0xa0e338867e0ce399cc33a86774a6486ac336a00347ea1260⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨5321,0xd4d88c045a21d0fc07c03d819c08003f81f80fa07c83c41d00e707203841b60d006402f016c0b005702b014c0a004f0268130094030810407c03a,52,0x1c23b044da0fc233f06088c1098271ed21a2814785cd17b8078c33c059529920c2410a12c120b64a7ca11076901d43adc6ff935a2f0e5610cfb8f1c2ddc5d24b538f212bac575cc7598f5002200347ea19b61d7c4e9cbbe98f71df25e88ce31260⟩,
⟨5449,0x2300e503e81e20e106d8344134061,6,0xa11171a1d683accba1172f⟩,
⟨4496,0x24a07c83c41820bf05d82a413c098,57,0x5df0b2a0638cda8dff142666f0bc399c22d4e5324aeb954922a85f08c0097d427184640bbe96511d425ed8b02966b287859a892b8c1316aa54d08ef192332486528cc5990832f86480cc39921001a3f50c8f9653332864880cf96b92a8e55bc5d60b142b685650b349260⟩,
⟨5321,0x99849421d0fc07c03800f907883a01c80c105f02f01700b0,9,0x16a72bae5e1c75792941d425ed8a5396b9⟩,
⟨6645,0x24a07c83c41ce0c105f02ec152098,52,0x28305c8ca250ced1a5c5610aeb1280297e530ca31931e27805b1cbae976e23005954afc16282a8258a4b0294c92f9a4778c92192b1fa8647cc73193d32a065f0c9019633246661cc909653332855bcaca14a72d7264e4c91019f2cd254d0aa39260⟩,
⟨4496,0x12503e41e20c105d82a413c098,32,0x2780518ca6a13bb151a581450a12942c785950b2314eb2fa85ef8cfa94a7232054d08ef191f3240658cc9199392ca66650c91019f2d72551cab79669⟩,
⟨5119,0x12503e41e20e606082ec152099,28,0x151a4f64b028a14294e5ed89ff940e2ca85918a7597d42f7c54d0c90198b323e64e4b34977d281e594ccca19222d72551cab7819f⟩,
⟨6648,0x7c83c41c80c105b82b0152099,13,0x104d24ae64807ea191f2ca66650c91019f2d72551cab79260⟩,
⟨5119,0x9281f20f106082ec152099,19,0x44709ed940e2f6c5814cfc17cd27fe55bcb5c8fd4323e63fcc9199943244067caca1260⟩,
⟨4496,0x4940f907883041760a9,28,0x277657e0b2a16052c8c53acbea17b62f7c5174a4499f5294e52448c813ff2cd254d0c8f99203272594ccca1922033e5ae4aa3956f⟩,
⟨5119,0x99c3520f907b83641820a4050827c130041,8,0x27765174609191f32402a3450a1605⟩,
⟨6623,0x24a07c83c41820be05b82a414009f,13,0x146933be529caa396b92a683f50c8f99393244067c8c81260⟩,
⟨5119,0x13389281f20f1072830415209f,20,0x27fe4f6460919df32402eb0a759646151a2a3cb0296542fa855bcb5c9547332864880cf8a14⟩,
⟨6623,0x133888443a1d807c83dc1ca0d906b03201820b80520284130041,8,0x2780518ca6a13bb18242a3450a1605⟩,
⟨6638,0x19ba07f03381980c804f027013009003b01840b0054026010406e005,16,0x160e67b8aa50fcb33ba3550cea0c7d33883674ce60cd91a08340cce119f3⟩,
⟨6645,0xdebe69043a09c04c01840b004d02080dc040008,9,0x563026a090cc1a182706a200347ea1260⟩,
⟨6648,0x8003f81f40ec06e0360170076037,6,0xc6818d71c422d285860a1e⟩,
⟨6638,0x66e845a21d07f03f01e20ef07303801ac0cc06402bc14c09e04e026012c09003b01b00c205802a010406e020,35,0x10f409f19f033f4321c63e99c4145c67e06a419c7339834605fa19d41f843f28cee99f533dc0c2410a16e02b704b54790994200224bc8ce119f3001a3f50cdb1260⟩,
⟨6638,0x3f81f80f907883981c00c105f02bc1520a604f0270130096048010406e020,43,0x41ac97692b82ba467b878e154b249e3af8b6c0db923224f00a9a11de32486574cb19923330e6484b1e0dff2c8c3ddcb2a17d42f7c594cc90156f2d72551ccca1922338c6708cf9800d1fa8647c0cf9260⟩,
⟨6640,0x4601ca07d03c41c20db06c834419809a,5,0x14222e345d38ba69742⟩,
⟨6653,0x37adba9d6383f81f807603701780b405802a014009e049022010406e008,11,0xb60c388c4631b036405a18a2e33a83f087e519dd⟩,
⟨6653,0xcdd03f81f80d606a03381980c804f027013009003b01b80bc05a02c01500820370100028010005,22,0x1260086087a0f802b1813e0486609cc0d19fd0352321063e8d031a90671c6d392f2338c6708cf999b6⟩,
⟨6654,0xdebe69043a09c04c01600aa04d01e00dc040008,9,0x563025c090cc1a182706a200347ea1260⟩,
⟨6654,0x37539a410e83f81f809c04c01d80dc05e02c015409a04101e00dc040008,14,0x27898d61a2436e05a18a2e1f843f28cff01ac01d400347ea1260⟩,
⟨6653,0xcdd08741fc0fc07c83841b20d6067033019009e04e026012007603701780b404101e00dc040008,21,0x1301f8667742b199d4051e673068199fe33fa66d81a88dff14364bc8ce119f3001a3f50bb69260⟩,
⟨6654,0xd3783381980c80320160010005,13,0x187533ba0b74cea0c84339806a46a48d04338e3b4463f19c4⟩,
⟨6655,0x1bd7cdd087413c09c04c02400b805801e00dc040008,12,0x14e10f42b1813e048660d0c138351001a3f50cdb1260⟩,
⟨6656,0x19c0b805802a813c09a0490100074010005,5,0x12f30e00b740d48c84⟩,
⟨5119,0x13389281f20f10730304152098,96,0x1a06680033c0d900d58354c3670c7d1dd63520ce399d833986728cea0fca33ba67fc71914221c7467f4cdc99fe06120850b8d16e02b704b5479095d733e0387092e165133dc6718ce119e724a65094cf992f125e45a1caca946916684288a5399df23bc6490c8099423294665ccb19923330e6484008800d1758464077394eb2c7837fcb230f771506454c7ea191f2c5a1e98c9c9534151e5814b2a17d414284ffcbdf165333286488b5c95472ade64800cf9260⟩,
⟨5119,0x99c4940f907883981820a9,26,0x9ec8c1221e64ffc5478a8d2c0a2850a9a0fd4323e2eb0a7596462ca85f50bdf1653324055bcb5c9547332864880cf9260⟩,
⟨5119,0x4940f907883981820a9,54,0x7d20fb4283e5094a34971a20c2580094a15b825aa56f0adb12532b3c5e6caeb15d71d6e3ad892e165133c2531875097b627fe58f0b2a16462fa85ef8a9a190d32026528cc599971fa8647cccf19203272661cc909653332864880cf96b92a8e55bc8c81260⟩,
⟨4173,0x12503e41e20d906082f816e0a9,53,0x171a283e5d24a12950d2988518ca61925c21ca5d749e019e721aa460082694a7252854d08ef192032426490c80994a32c6648cc9c9608332e58a08c819a32d145db88a115fd2caa594ccca19222d7255bcaa396292f9a45509ff8fd43256647c0cf9260⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨6638,0x34da0cc06401d00cc05c02d0160098014,11,0x677427b8c2e33a831f47690d9d3398341068199c2⟩,
⟨6653,0xdd4e9b41fc0fc06603200e806c03301700b4058020808003a005,12,0x16463014c698fc21f9460c8c1a0368010c67b8073068a⟩,
⟨6656,0x1ba9d6383f81f807a03701780ba05a02680f806e01d,10,0x5310d9016846750c6e0fbb1f863f08348068d⟩,
⟨6656,0xdd4e9b41fc0fc06603200f407403701b00cc05e02d016008203e01b808003a005,10,0x7e1869233a83674ce60d03340067f4ce319c2⟩,
⟨6657,0xd4d83e41c20d9066027013004c01c0080038008,7,0x66d8cdc856333880a3c6820d03⟩,
⟨6658,0x1ac907e01740b404d,5,0xfc31a2467506ce99cc⟩,
⟨6659,0x6b235360ce04f027013009002f01600820370100070014008,15,0x60d41dd982107b2090c21e85630cee1ab0cdb19b933883520ce38678⟩,
⟨6656,0x1fc0fc07c83841b20ce066032013c09c04c02400f407403701b00cc05e02d010407c0370100028010005,18,0xcee84f701d206b4cea1a021b3a37747b519cc34066804d000dff14364bc8ce119f3⟩,
⟨6660,0x13c09c04c0240082021,7,0x10f42b1045e0cf216903568760⟩,
⟨6657,0x10e83f01f20e106c833819809e04e026012007403901980bc05a02080dc038008,20,0x33ba13dc07481ad33a868086ce8ddd3398680cd0083511bfe286cce119f3001a3f50d021260⟩,
⟨6659,0x1ba9d90e9b41f80ce06401740b40580268074010005,15,0x52402119d8190831f4ce518751a90671c7e18fc234041a40ce319c2⟩,
⟨6656,0xd484001fc0fc07d03e41e20e807083701b20ce066032018c0b805802b815a0a6050027813809a04c02580e806e033010407c037,46,0x7e1869233a83674ce60d03340667f4d008f6034006810184821433844b04cf992f125e4416c94d0f1c2bac38e8cf8141f1c385944c9218eb06a263d4c9199873242594ccca1922002200347ea0dff2e346528c8f9260⟩,
⟨6657,0xd6481d00cc06102d016003a005,9,0x19dd09ee06bccea06991da43674ce600e6⟩,
⟨6661,0x9281fc0fc07c83c41c00ce066030415209e04c01d00b405802600dc04001d,22,0xcfd018e190e66f063f99c21a063368d0099d12322672468291de001a3f50c8f819f17583be49ff9260⟩,
⟨6662,0x69b013c09802c010406e005,5,0x5df0b2a0638cda99bc⟩,
⟨6659,0xd3683f81f80ce06603200f007403801980c205a02c01340820280100074010005,18,0x29882a1a3e67f4d018c7d338e68047e1183433a26724ce319c2314e61c4c180135⟩,
⟨6657,0x4940fe07e03e41e20e006703301820a904f02600e805a02c00dc04001d,26,0x3410d56313e3f287e1182f306804d4d0299d133923520d009191338c477877c93ff338468185d6000d1fa8647c0cf9260⟩,
⟨6661,0x375211d07f03f00e806102e016c08203c,7,0x2c745fa18d31f843f28c191834⟩,
⟨3011,0x24a07c83c41c00d906703301820b705480dc04001d,57,0xc87178631f432a8cd91a0634100958135340a1a50d00868a2c10665cb14119033463dd4ce899c92efa4f00bb7196323226718ce11a06228457f48aa192b1bfe00348ef10ca182641345d60fd431fe648c9c616552c525f349ff991f2ca66650c91019f2d7255bcaa39260⟩,
⟨1879,0x12503e41e20e006c83381980c105b82a4138037,60,0x12ec1b88cea18621f843f28cee9825304e12fc29d06ac0cf0158c0750bc30eae66d875f119123bc5820ccb96282320668cb450a1b33a26724ce319c2340c4328609904d31fe648c9c611422bfa5954b29999432445ae4ab795472c525f348aa13ff325637fc5d6000d1fa8647c0cf9260⟩,
⟨1879,0x13389281f20f106e036419c0cc06082dc15209c,54,0xd0016ee1e42575ccf816510eae54d08ef19243294661cc908ef91eea2d5492b99202b5e43286098bac31fe648c9c619e72c10668cb14199715042850826942523204508afe96552ca66650c9116b92ade551cb1497cd22a84ffc7ea192b3202647c0cf9260⟩,
⟨3011,0x35379ba07e038019c09e04e026012006102c014006e02000e0030014008,16,0x33a86730cee8d48304e13b8121843d0d58158c33b867833a26724ce319b6⟩,
⟨6656,0x1bd6dd483f81f80e003081600a0041010007402800c,8,0x314660cc397036a0d2e2fd07e10fca⟩,
⟨1876,0x99c4940f907883701b20ce06082dc15209c,79,0x13b86a4043d0d580d9c09f0bdc3068609cd00068a178603a818499b604283af89608754076646449a592721b085bb892e125a2b9a1d5ca9a11de31d60d44cc3992100225820ccb96282320668ca7d9257324056bc54119d133926718ce11a0614284328609904d31fe648c9c611422bfa5954b29999432445ae4ab795472c525f348aa13ff325637fc5d6000d1fa8647c0cf9260⟩,
⟨1879,0x11803d81e20e8073833c14c087,3,0x5434ba4918d⟩,
⟨3011,0x6f5c1ac0d4064027013007402e016006e02000e0028010005,10,0x6d381b5338e31f8ce219b9336c158c1219827⟩,
⟨3011,0x11808b43e01dc0e506382000fe07e03e81ec0f107403741b20d406703301900c606082f016e0b005702b414c0a004f027013409804b021c0e806602080f806e00a,37,0x185f0dd82fa84bb0c05165c3da4cea0fc21f9467745e1830933fa0850d0212c120b64a6878e15d633e05df470e145a28b263d40088a1b33a26724ce319c2340c37fc0068e32⟩,
⟨3011,0x46022d11088743e010007f03f01f40f607903c41d00e706e83641a80c806303041780ba05b82c015c0ad053029014009e04e026813009603a010407c037,12,0x254049c892d0bc331d665281a899661df21d5c7ea1260⟩,
⟨1876,0x26712503e41e20d906082dc15209c,60,0x33e05734aeb93c02eba5bb8b750bc30ea85094a9a11de32026528cb1998732423dd4b4514fb2edc4508afe992b16aa495cc9015af2194304c5d618ff32464e30b2a96532a8e1d5cb1491541fa86490cf3960833464640b1416b92f9a4ffcab799943244665cc8f819f150428508269260⟩,
⟨3011,0x4421d807903741b20d606a032013a098,3,0x51e09e0175d⟩,
⟨3011,0x4942210fc076033410007e03e41e40e807383741b20d406402f01740a004f0274130094,8,0x26b25c90a1917802efa2f0cc841966⟩,
⟨6631,0xdeb03f81f80f606082f016e0a004f0260120058028010407c0370100030010005,24,0x4b004f8c0b982333726184c3019c40dd8671c4bb19cc180a2cb8cea0fc21f94677450d99d133926718ce11a06⟩,
⟨3323,0x1a9bcdd06a423011007c83841b60d906a03381780a004f026012809003301400700370120080018008,19,0x3a467d8da71a900f80126043d027c66d8c841920001a3f50bbe82431bfe0d44c8f9260⟩,
⟨6640,0xd3783841b20d606a03440fa005,4,0x1b4e671c0eb99c4⟩,
⟨3323,0xd3706a423011007c83d81c20db06c835019c0c105e02dc14009e04c0250120066028010407c0370100068018008,20,0x1d8e18584bb04910296096021e8cfb027c66e450d99c6338468186ff8192001a3f50c8f9260⟩,
⟨3323,0xd483f81f80f907b036c1b20d406703301900c105e02dc14009e04c0250120066028010407c0370100068018008,26,0x1c91a021db806a468219c700b03b4463f19c419f66208c3a98273034679c0068fd4323e37fc70e13c02efa658cc919260⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨1876,0x13389281f20f106c830416e0a9,79,0x6750ce60fc3338e67c0ce219b90ec233ec18482142ddc36109e015dd2bac4b04bbe929a252a4a181d994330cbc49a09ad0bc30ea82a0850a153423bc63acc80990832c6661cc908011001a3be4b0419972c504640cd1968a2edc4508afe992b16aa495cc9015af2194304c8268bac31fe648c9c616552ca66650c9116b92a8e1d5cb1497cd22a84ffc7ea191f3248067cab79260⟩,
⟨1876,0x9281f20f106c830416e0a9,54,0x7d20fb4283e5094934129a2e34575875b0eb724b85944cf08ea12f6c1d503ab9257182641348a1138c2d1457f4b2a96082c5058a4a9a192432566404ca5199733466420c9019873242594ccca19222d72551cab78bac23205f348aa13ff1fa8647c0cf9260⟩,
⟨3011,0x4941fa07f03f01f60ba,2,0x7d20fb4⟩,
⟨3047,0x34de0fc06601980c2041,6,0x68d0be71a08671c76899c4⟩,
⟨3323,0x1ac9cd203e41c20d904e02400cc05a01c0080010005,5,0x14b33e43b48075140e⟩,
⟨4173,0x37539a410e83f013809803081740b004d02080dc040008,3,0x3f08cfa8d18⟩,
⟨6642,0x1a6c04c02400b0041,6,0x2ef8bdc0b2a66d4cde1260⟩,
⟨6653,0xcd2027013009003281840b404d0248104010005,7,0x27021e85630cee01040a58ee3⟩,
⟨1876,0x4940f907883641820a9,89,0x19d833943b5ccee99fd33ea340cce30c7d338467c8ce38cfb143647b85f3830904284ebc967142217861d4c978926820b651f894d180127185324928971a2caa5a18add17d92ddc5d24b5399b61c385758aeb8eb61d7c3adca07125c2ca26784a630ea12f6c58143aa0dff2a684778c9219313294665cc84197c324063d4c919939330e6484b29999432445ae4aa3956f002200345d611902f9a3be48aa13ff1fa8647c0cf9260⟩,
⟨4173,0x669043a0fe07e03381980c804e026012007803a01c00d806603081680b004d02080dc050008,21,0x182217d4090c5fa0f690ac667187e10fca33ba680cce1104d33ea67c81a8800d1fa84bc83a99260⟩,
⟨6645,0x37ac0fc064027012008003a01b00c205c02d0164082005,11,0x788cda98323378634c6f48beb33a83f08cee92f2⟩,
⟨4173,0x669043a0fe07e038419c0cc064027013009003c01d00e006c03301840b404d02080dc050008,14,0xcde05ef336a158c33c0135306867d46f68df5209a00347ea1260⟩,
⟨6645,0x1f80e1066032013809003a01b00c205a02c8130082005,12,0x18fe340c64f19cc33a83f0c5f598d533ea37b46fa8d05⟩,
⟨1876,0x24a07c83c41820a9,87,0x3f0ccea0e293398340cce119ee33e467d482691ee0612085007513af259c49a0a3f129a2b121d4ccdb111c2b083c705f395491d665d089a80ebe18265774ae695d71d425ed8a648bc32dde5a9c9c60f752c0a3870a80964b2d5e5e1cb25153b2c841d508aa0ef92f9a4ffc8c80bac1f3a22f8aa38f542ade5ae4a9a11de324864c4ca51997321065f0c9018ff32466650c9c9922330e6484008800d1fa8647c0cf9260⟩,
⟨4173,0x26607c83d01e20e006082a4138098,42,0x54809fa2bf45800bed15bc2282494c91f1595275c50d0a470b9028485dbc9e0164a2c785950ab791de324264acc80998b1fa8647ccb199233328508c60f13d40ea864e4c91019f2a685ae4aa39260⟩,
⟨4173,0x13303e41e20e006082a4138098,34,0xb5397872bae4f009a9177d25c25098a1214a9291c5dccbea168a209a55bc8ef1901323e645ccb199233328661cc90942327a81d50c9c9922033e54d0b5c9547⟩,
⟨4496,0x13308c03f01be0db04001f20f507883681b20bf05d02a413c087,16,0x27f22a40a3f15ba2fb25434b7511542ec25f08bc897732fa8594caa3956f⟩,
⟨4590,0x22110e83dc1e20ef06082fc17408c,5,0x125124f456d8b539260⟩,
⟨5119,0x8904421f607b83c41ca0d606082fc17408c,5,0x125333da49e8be69260⟩,
⟨4173,0x9981f20f10700304152098,67,0x3e8c7db16b415b2561096a1589288a51f8b7797dc2c525f089ff92ed2e365774ae695d723dc58f0b2a119026164a38a160b9f1720590832c146928f441348ef192432566404c98994a32aa65a8cc599971fa8647ccbe199e32406574c9199873242594ccca156f0c38508c60f13d40ea864e4c91019f2a685ae4aa39260⟩,
⟨4173,0x4cc0f90788304152098,39,0x49e892897be250256e0ba4931e2e7e2d78aeb97272ea85138a27945228f43af092e1651209a647cc731920330e6484b2999942ade508c60f13d40ea864e4c91019f2a685ae4aa39260⟩,
⟨4496,0x24b0d483f01f20f207883a01ca0db06c835819c0c806082f41740b0052027013009001b80a0040008,47,0x31f47a919c730e40a3cc1204ec028c1710121843d01d423482c9979e336c2c44cdc99c633fc5348ce1125c33784f00a4f97a02ede3e747aa16b932480d44c9e997c3240658cc91800d1fa8647c6ff8ee72fa82cd0aca9260⟩,
⟨5321,0x6ea7591a9bcdd092c1fc0fc070035819c0cc06082f414209c04c01840b00370100028010005,14,0x1b6007f33a8158c20419e8048667e86840d481a0603a8cdb19c6⟩,
⟨5330,0x35939ba12582600b005401b8080014008,7,0x609c12199dd0b0267506ce99cc⟩,
⟨5321,0x1a9b07c83c41de0e506082a4138098,65,0x156529926718b160b9225e45944a6919b933fc493cb6c0ee71b725d748c8104a1746307845f030904205b80adc163c23bc6508be68011001a454c54192d524a656549dd8a8d29d66480c9093d41fa81e9854796542fa864e4a9a0dff2a825814b2999943244551cab799242d722850826875406a2647c0cf9260⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨4496,0x7c83c41de0e506082a4138098,84,0x1d3834140f119d4012260bc7e119dd028c6088c13843d118c090ccda0b170b3066d4cde0c7f3384532407519b6337267f892796d82eba59448c812f220940c2410816e02b704b5445f11de32840d44008800d1746454c7ea0dff1dce5f34b1e0a83172430783d30a8f122a494caca93bb151a2850c8f95412ca66490b2a17d42ade6650a759605209a6480c9093d40ea864e4c91019f2a685ae4aa39260⟩,
⟨4417,0x3e41e20e506082a4138098,41,0x12e1297e450485895d72320494caca8b9227762a3c546965429d65f50c9019173246661cc908c1e27a81d50c9c95341428454c7ea191f2a825814826965333286488aa3956f3248067cb5c9260⟩,
⟨4496,0x19ba12583e41c20db06c83381980c804c024006e02c0100028010005,23,0x93003f8c8418fa0f686a40d03338e605c19b828f304860842e20243087a164c58a979e1bfe6708cde17a0⟩,
⟨4417,0x1f20f106082a4138098,77,0x19dd036a6750d010da733983410ce38c7e338866e48c8030904205bb896095d7263c52fc92e13c011de5df470e0a822b5e495c3d19424173e52a48a117732d143dd4afe87572caa58a4be1114123bc6480c9598eb32020d44cb19923330e0044006942327a864e450a0ba3183c1d50c90953422a63f50c8f8dff2a825814826965333286488aa3956f3248067cb5c9260⟩,
⟨4496,0x19bb07c83681b2070,4,0x1c943a88cdc8f9d⟩,
⟨5321,0x35939ba12587e02000f9074036817009803081600920370100028010005,4,0x1c1236c40dd94d2⟩,
⟨5377,0xd64092c1fc0fc067033013c09804801840b004c02480dc040005,7,0x67e4cde0c873384336868192f2⟩,
⟨5321,0x337424b0fc04001fc0fc07c83a01c00da06703301820b80508278130090030816009203700e0028010005,17,0x4ee00fe1568204024333f43520ce119bc33f23214a8094c90c38508c3d192f2⟩,
⟨5377,0x35939ba12582600e8066030816009a0370100028010005,8,0x33ba13c007481af33a8534876919cc⟩,
⟨5377,0xcdd092c1fc0fc067032013c09804801d00cc06102c01340900370100028010005,9,0x19f93378342063e8d48338e54049790c7f⟩,
⟨5321,0xcdd092c3f010007f03f01f20e8070036819c0cc06403041700a104f026012007403301840b003700e0028010005,9,0x19bc032231f46818d042a0231fca6487a3⟩,
⟨4173,0xf90788304152098,84,0x302e093003f982407b210500c906ae336a66f06420c7f3384352868299c6232253248c8030904204b04b7507571df25668bae97c224e85dcc7ba927a29d2595454116122b5e495c547928e0f462e7c9858b902ca21960a34947a0d3445046ff954122a62e8cb028a14209a3d508ef192032426490c75990106a2594ccca156f002200347ea191f0c38508c60f13d40ea864e4c91019f2a685ae4aa39260⟩,
⟨4417,0x6d43647ac8d4d899c46022d11086381f20f207882fc1780ae054829013c09604a024011008702c0124022008,24,0x5b0316825402141a904b040d587571db05f08bea135e151e454c54616051428551cab78011001a61d4cee99d4⟩,
⟨4497,0xd91888443a10007d03e41e40f106f036417e0bc05d02e016c0ae052028413c099,10,0xbe617d42f564f649af147e2be464c4cd19380⟩,
⟨5321,0x34dd9d10db03e41ea0d905c029812c036,3,0x27f0bc895fd⟩,
⟨4417,0x1f20f106c8304152060,68,0x2bf24d78b2a14c91520454c8c8914105d431f4cec9380275610f8ce38f5c171e2554cdc959529d2562474e0e9d1c8c3a6c8bb0f511ea84778c92192b31d60d44c73192031ea648c60f13d4327254d08278fd4323e527ca29144f284666f4cdd99c6338466f0bd0140f2ca66650c9116b92a8e55bc0cf87541bfe50388269260⟩,
⟨4470,0x1c008003dc1820b805b82cc160040,3,0x2e7cafc95fa⟩,
⟨4470,0x2210e006d82000f707a03041700b705802a414209604a021c080036,7,0x52e44fd135e22ec27c88a99260⟩,
⟨4497,0xd3783f01ac0d406401840b0005,11,0x13e87e199dd035403a4cea0da73398671c63f19c4⟩,
⟨5377,0x3e41e20d906082a4142036,38,0x8bb16542992454c5071534325664e460f17a0232245046ff96b428a46678c90144e28461d50bbe976f281e594ccca19222d72551cab7800d1fa8647c0cf91de27564e008269260⟩,
⟨3366,0x1bab13303e41e80f106c83041520a1,52,0x1a4c496c92797be1a0c5c9cbee0d4b1f961b34369872f0d5862907e181e333ba64900068fd4323e4f50c9c953428f4527cb5a199e324051386ff940e0f464c0425c1452281e594ca11843e209a1d5075f11412ca855bcb5c9547332864880cf9260⟩,
⟨3922,0x1ac8d37092c46022d112088443a14808003f01e80f207883a01b60c806082e81700b2054825812808803c01c80b0011,22,0x7a915242f8453a4a75935e1f8c22f87aa153432f8661c0068fd433840ba863e99c733785e801a89260⟩,
⟨3366,0x13303e41e80f106c83041520a1,78,0x27c8db8035403a46c806cf0c3c02b839798a1305e60a07e1187230e061bcc3a8f5218fa671cce60f6933a834987ce99233242649030e104f1c386744ce717a1338c6708cde17a0281c2c548c88dff2d686678c90144e2efa5dbc0068fd423bc1e8c9d5938009705148a079653332855bca11843e209a3af88a095f2152054049ea075432726488a9a16b92a8e647c0cf9260⟩,
⟨3363,0x9981f20f106c83041520a1,38,0x93a15241a4634ac92d0d062e4e5cfc3ab91542f845e44bea14fb2d143498c9019241fa8647ccc3992127a864e4a9a1452281e4134b29999432445ae4aa3956f033e508c3aa1260⟩,
⟨3366,0x11808b43e01c00c703e41ea0f207883a01c00d906403041700b7058029813c096048022010e040,17,0x12ed2b9a575cb77021425821d5cad797c2173e5e44bea168a2d726574008800d⟩,
⟨3922,0x21d0e803c41da0e006883301900be05802bc14c090,6,0x83592b625da5d607ea1260⟩,
⟨4038,0x11687181e20ef07303581900af0530258110087,6,0x10a16e025aa56e0008800d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨3363,0x1f20f106c83041520a1,57,0xf522bba5734aeb8fc62b4c2e7cb150a8f2ca834988a996051a4654049d593012a686490c75994232ba648cc9c99873242307882797a0293e50388c891411bfe5ad0a29199e32405138a1187542efa5dbca07904d2ca66650c9116b92a8e55bc0068fd4323e067c8ef1260⟩,
⟨2961,0xf907883641820a9,37,0xb911a46464458a8ebe228237fca9a11de32f864e4cc39921001a3f50c8f8c1e2ede5df4bd016b428a46678c90144e281e4134b29999432445ae4aa3956f033e508c3aa1260⟩,
⟨1876,0x7c83c41820a9,41,0x15892b0851f8aee95cd173e5a9cb45164b2c8c5e1cb25153b17225ad0a271452293e503c82693d4183c508c3aa1653330e64e4cca199e32f864c4c92192132446480c8f819f2a685ae4ab79547⟩,
⟨2961,0x9984960fe07e03e81f20db06c03201820b00548284132005,27,0x1b4c39786ac314812e07e58fc303c667746f4843e1e7e3d0875f0ea61cca4f6c98087541c3851e8a4f87a3338c6708cde17a0⟩,
⟨3363,0xd9167441e00c805b01680b00500100064010005,15,0x3328cee8057304e041c5070c7d3388671c7b419cc338c6708cde1260⟩,
⟨3366,0x66e849621d07e03c01b60c805b026012005802800b8040008,19,0x230812180cc304e3f0ccee8f4233a8348c21e979f0b265e781a8800d1fa83870bd01260⟩,
⟨3366,0x49621d07e03c01b60c805b026012005802800b8040008,10,0x7a119cc048e671c63f19c4337234981a88e1c⟩,
⟨4173,0x33760f907a83c0190005,9,0x1c61e846730ce38c7e1ecc6710cdd19b9⟩,
⟨4417,0xd91e74443a0fc07803200b405001d00b8032011,12,0x64831f846280cc1f8667747a119d406a200347ea1260⟩,
⟨2961,0x19ba10e87803801a008003f81f80f906d83601a80c806303041780b605802a414c040,51,0x36542f105e018fa671cce619cf228210f42c98b152f3c34986c20e1425c241281848210274e2e44ce319c225a82454cde144e289e33983d1947e293e51e8bd013d428462e385cf8bac2a8e1d50c7b9931332e00440068fd41c385df4b029260⟩,
⟨3366,0x69bb3a397607e02400c205002080f80740380170080010005,7,0x960378007e09222314979043d⟩,
⟨4417,0xd91674737424a0ce03f01e00dc06b03501900bc05b028013c09804a02400ec06602d014008203e01700a0010005,38,0xc1b81fb0a2819782a006cf26b436542b18187014c3b08c1799f413742bd8693043d0d5816502ca8f681a46671850d8de933842838cde0011339e6710ce399cc0ea63a84b0299b6⟩,
⟨4574,0x19a213308741e00c804c02400c204902080f805c020,18,0x375849a30c40cf80921825304467c809105e40b9a10f42ca99b406a200347ea1260⟩,
⟨5377,0xd91674443a0f006402d80b40580280124040019,6,0x1760d2306a200347ea1260⟩,
⟨3366,0x36459ba12508743380fc07803701b60d406402f016c0a004c025012007603a01980a004902080f805c028,41,0x135a0abe03a801704dc0356052c76119f413742bd836b0d2622820ba821e85942a023da0ce30a1b1bd2670850719bc336a47781a88011001a3f5070e177d3388671cce607531d425814cdb1260⟩,
⟨4417,0x6c8b3a39a410e83f01e00e1068832016c09804801840b4050024810407c02f,24,0x19b60f68019008f0de01228175043d0b28540450d8de933842838cde0351001a3f50ce219c733984bc83a99260⟩,
⟨3366,0xd9166e849421d0ce03f01e00db06a03441900bc05b026012809003b01d00cc050024810407c028,31,0x336c1ed19c20064023c37819f209140bb02f205cd087a1654cda19b5228234983a992f206a200347ea0e1c336c67307578eb31d425ed8b029260⟩,
⟨4417,0x1ac810e83c01980c80308124082019,16,0xa6340c78999c230e467742ef9824304e048817605e406a200347ea1260⟩,
⟨3274,0x33a211907801c80b40580280124010005,4,0x1994677402b9827⟩,
⟨5435,0x37afaf6cdd06701b80db06a02f014009804a01d80e806102c013c09a04902080dc030005,18,0x2a0055f0a6a4d686230d520ac6365409a81c930685df4cdb19c6338466f0cda8595⟩,
⟨3366,0x6c8b37421d0e006702000fe07e03c01b60d406883201820bc05c02d816009804a01d80e80660280124082028,42,0xc6b8bea1674348068c0f3f1f943f0860699dd2a763da0bd10d481a0667186f499c2141c66f0cda859522824d309a50d2616aa529c7598eaf001a3f5070e17b61d423078b0299cf3388671cce61260⟩,
⟨4417,0x1bd6dd4e9b443a0fe07e03c01c80c803a0140092041,29,0xb0c164e0cf0c69090111bc1ee43dd8ee002fe06ac0a58ed733b02cb8ce50f3f1e263f287e10c0d33ba0d440068fd433926718ce11260⟩,
⟨5435,0xdebeeab753a6ed36e7441fc0fc078039019007403081680b0050024810406e005,23,0x245049708c512c83eec2728065071207100a480591dae676004599ca1e7e3c4cce499c6338461d4c5d8a1b⟩,
⟨5449,0x1babd646a6f37421d0c805f82800fc07703841b60d0063030416009803f81d80e206102080e806e018,22,0x82410050ea63500ba305680de435204b20b3a32aa3f50cdb19c4338e66d42ca8a1b17e63f0c5171260⟩,
⟨5477,0x37579ba0ce05001fc0fc07083701b60c105e026012806102080dc060018,14,0x9ad055f0d061d602b406bb0de466d850d8b2e17e63f0c5170fcb⟩,
⟨5435,0x6c8b4db9ba10e86703200fe07e03c81e00ee072036c1a80d006403181820bc05c02d81600a904c02500ec07402c0140092041,55,0x158c84b0697087a1cb024887452aca5cd06818bc11d7e552457d0dca1b2a28b80db0bf31f963f0ca9d8a0e336a16502ca812231b86290c32182722823d707b417a233926718ce1000d1c385df477c91542f7a3f50cdb17b61d423078b0299cf3388671cce61260⟩,
⟨5435,0x36459ba10e86703200fe07e03c81e00ee072036c1a80d006403181820bc05c02d81600a904c02500ec07402c0140092041,11,0x4270d0319f2142654ec0068fd42f6c3078b029260⟩,
⟨5449,0x6c8819009803081680b2049,5,0x19b50b2a66f02f20de9⟩,
⟨5477,0x34d80980308124082005,5,0x5df02441654cda99bc⟩,
⟨4417,0x1ba9d3688741fc0fc07803901900740308124082019,8,0x2282322cc138124024400347ea1260⟩,
⟨6638,0x6b2353797610e83b81c20db06301840a2049,11,0x41986a01746087a35202548c871b0865547ea1260⟩,
⟨3366,0x1b22cdd087438019c0c804001fc0fc07903c01dc0e406d83501900c606082f01700b605802a413009403b01d0092041,23,0x54ec69319ee0b284504bd119c633845594aa488be001a3f5070e0ef92f7a66d8bdb0ea1183c5814ce61260⟩,
⟨4417,0x3f019808003e41d00e106c0304132087,2,0x9ed911c⟩,
⟨3366,0xd9166e843a1c00ce06402000fe07e03c81e00ee072036c1a80c806303041780b805b02c015209804a01d80e8041,33,0x21020c615605ed8bdc031c12fc2fe05df01ca165450d8795336a284ccde19c618fa31fc69319c73398673c008800d2efa4550bde8fd41d423078b029260⟩,
⟨5435,0xdd5e9b01fc0fc07082d813007603a01c40c2041,18,0x5f40e2516182be8463090111bc1b9c5170795142666f07e18fcb17e26354c6e19dd⟩,
⟨6050,0xdd5eb241f808003881980c203c,3,0x38a45908fc3⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨3366,0x21d0fc04001f20e806c03041600a9,67,0x55287130a0e17d066d47b005951d8e04880e20c7d3388671cbd1153b165c6354c138bf11f8667747a119d41a4c450475097b6183c2e448269939322e63fcc7a997422f86488c9196052dde455077c9239228e5a9cb1497bd1eee5dcc9c614fb2d143dd4b22964b2d5e5918bc3964a2ca6551c3aa000d32104f907ea1260⟩,
⟨5435,0x6c8f5381a80ce03e41d00e707083701820b0054825010e06102c010404001c,26,0x1d9825524d0518c21e85630b2804881848c7d23ca4530cf91154216e00348b4181a304e6774cea0ea61e841d50cdb0ebe⟩,
⟨6638,0xd4d06401e60e105b02c015209804381840b0041,8,0x268831fc84e19f22aca67ecce1000d⟩,
⟨6645,0x6688338118070833417809804a016008201c,4,0x25e819e05ee1260⟩,
⟨5424,0x6c8c4cc23111088742000f907403041600a903e81840ba041,53,0x148a2866529c9ac94630ac6042850719b533ea366068199c633dc3824a98179c2f7c54ecce219c71c5236c834b8d180ef837b87058e3232020034c8418f6327645a08b399242a8e3f509c294e92472609ccee99d41d4c3d083aa19b61d7c5ed860f1260⟩,
⟨5435,0x1bd7ce809984421c00d404001d00c105c02c015208703e81c40c2041,19,0x412821e901e093426103778b550b9a529c2ca99b403d21e54cda800d22d0619060f0ea6⟩,
⟨6645,0x34dd9d1cd2088438014008e04001c20c105e02e01600ac03e81c40c20410100060022005,12,0x14362838377925716aa529ca318563015c12687531260⟩,
⟨6645,0x3757a6ece8e6904421c00d404001f80e807083041700b005602a410e0710308104040018,20,0xdcc59a84c20a0e203c488482514a7087a101ccfa800d22d060d0c3219dd1f8616507531260⟩,
⟨6649,0x1babd3767473742210e006a02000fc07403841820b805802b01520870388184082018,10,0xa4506ac294e1ac83d199f50b2a45a075319b6⟩,
⟨5424,0x1b2313308742000fc07c83a01b00c105802a40c2041,48,0x24004560829914b18fa671cbfc8f5c09da04882e680e533f266f0a9d99c533b23b6059015302f6c0034c9e93e43276651ccca11673248551c7ea07cd29d248e4ccb0d26304e6354cee8c1e165c2fec7e199d41e841d5075f1260⟩,
⟨5435,0x88443a1a807c83a01820b705902c01580a9,11,0x413886a91e524ae58a48a9992b22ce551c7ea1260⟩,
⟨6649,0xdebe7404cc19c07e83e41d00d806082c01280900388104010005,27,0xecc9348252124e12685aa8d6c0b9a10f4a588bdc0b2a66d00f499b53034609cc3217b617e21d4ccdb0ebe1d4c3a8460f1260⟩,
⟨6653,0x334819c08803f41c20c104a02400e20610208060010005,12,0x24d2518c2b1807d07660948259849a087a16503a98ea6⟩,
⟨6656,0x45217008003e41d00e7070835c12008904381c40ca061028010406e017,11,0x24b824d0f21087a41542a81781272e3af8753104e⟩,
⟨6657,0xd3767442e014008801c40d806503081400820370100044010005,8,0x7d4231449706df011e00c424d0bf1⟩,
⟨5424,0x364621d08003e41d00d806082c0152041,66,0xa58948a2912154021e9a011e385aa8d000ed2338e28386b60c7d18fc09b001e81220b9a67f4cde19f90a1c0c248f2914c0ea6455085b8ef92f7a66d8ac08ea61d7c54c075097b6183c0034c84199e332845a08b39547270a5814a9d94e929e048e4c9219961a4c4f907ea0f420ea86068c13986431766774cea1260⟩,
⟨6649,0x19d008c04401900c105d02d81520a104f02400e206002000b8010005,19,0x948255007e091231f445f99c7087a2bcc5098e9d1d3666d058b818d297c66d45d607a3⟩,
⟨6656,0x364621d0fe07803801a008003f81f20e106c032018c0c105e02d81600a9053024008002e,28,0x144623107b300cc141a66e47e18b91287e5dbc3e5943828c664040068fd41e841d50cee8b8e28464f50a470bac2a8e3f2ccea1260⟩,
⟨3790,0x6c8c43a1fc07f03e41dc0e807203801b80d806403181820ba05b02c01520a60508278130090030010005c008,35,0x3e8cb5a06571f8638040e101e81d9c5e0477c8c7d1eb8541cbde99c71c8c3a6474e8e65338c6708cde19f9332e00347ea0f420ea86068c1399dd33a818705d61260⟩,
⟨6649,0x1a6dce866e82c00c8054827812007f03881840b4040,9,0xddf0da617bccda06ae0ae866d45d60ea5⟩,
⟨1376,0x674737424b118858022010007403201820b0054828413009003f81c40c202e00e0060010005,17,0x7e04a4158024b8df61bbe12cc36984080ab416502b9861c28461e8c75299b6⟩,
⟨1376,0x1b2310e84001f20e806c03041600a9,64,0x18fc092450702430bde1580cfc873a1d4a0a7475f0ece28581a689709a001f9656d448a904a20a6413c82a0309247c495880f07a333ca52389ea1423171c2e7c5d615303148609cc0d19dd1e8467503aa0351001a6678c8c193b32e666548b411672a8e5814a9d94e929e048e4c9219961a4c4f907ea1260⟩,
⟨2961,0x19ba10e87f03c01c00d004001fc0f906d83601900c606082f016c0b00548298136040,3,0x2e44a1f976f⟩,
⟨3551,0x1b2212588741f20ee07403901c00da0630298130060,15,0x7486dc8e1e2eb866f0bc099c22a0e5ef4ce30e9a1d3800347ea1260⟩,
⟨3574,0x1bd7d9167404960c805b027813009003080b804001900a0044010005,20,0x7bc0930254826d00fc31f46f488bf14260648c13981a0c382c5c70f06ae335c6710ce399cc⟩,
⟨3790,0xd916c873a024b10e83f81f20f007703a01c80e006d032018c0c105b029814209e04c024011c03e0170070028008,32,0x3032636c14e8b3a3384350cce30d9003b836e4a43175c2f023ddca8397bd29943d047e519dd1bec10502cc0e1e336a65a80068fd433a21e8c6ef9260⟩,
⟨599,0x24b10e84001f20e806c03041600a9,80,0xfc095c12188c5087a17903238e1d0b0236400ee0db92eb85e04a8397bd1ed05fdcce30c7d33842838cde0ece1bbe1a68a121438172256d448a850e2094414c827904820a80c245aa923e24ac40783d18b9f33ca52389ea1238183c508c30e075432020d44006999e323064eccb9999522d0459caa399d029f854eca7494f024726490ccb0d2627c83f50cdc99c4338e67302b01260⟩,
⟨2961,0x1a80cc03a01c20c105802a4132087,2,0x9ed9101⟩,
⟨3790,0xdebea733a024a11884001900c105e02e016c0b00560260120005,17,0x1256291852440c90a1318fa529c09101e9304e64ec5d60ea12c0a1654cda9260⟩,
⟨4574,0x3755a9cd36e7404cc21d0780320130090038818408203e,17,0x263304847780910f1318fa00347ea079505d010f4cda03510b2a66d45f89260⟩,
⟨5424,0xdd56a733a023110e83c01900c105f82d815809804801c40c2041,14,0x92b148c292206482ef8a1323bc2d540068fd42c0a1654cda9260⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨5424,0x1b21d4e674049423110e84001e00c806082f01700b605802b0130090,30,0xce3045533841a285098678031e518ca53953009342fc42598f4133ba3b380068fd432765ed83ca8ea12c0a17342ca8bac087a66d0cda9260⟩,
⟨6656,0x2210d403e41d00d806482c0152087,8,0x2f7c47d88aa11582298414c8b39547⟩,
⟨5424,0x3643a9cce8092846222110e84001e00e806403041700b605802b0152094,25,0x135a1d6646848d7143c20d4529c80f11e526444128a9818e6321063d8c9d91681d422e44bdb1605324864007ea1260⟩,
⟨6645,0xdd5e9bb3a22210e006a022010007403841820b805802b0152094048021c0e20610208080030008,6,0xcfe99f5001a6420cdb19b9⟩,
⟨6657,0xdebe69049421d0ce02e814a0a004f02600ca04900c0050022008,11,0x49b41d98563003400bc0d59901001a3f503e69260⟩,
⟨6645,0x6dfb643a6ece888843801a808804001e00e807083041700b005602a412809004381980c80610208080030008,9,0x19ca33ea676075f8ed722ce6718ce119bc⟩,
⟨6657,0x37afb7ed64674449422110e870035010007803a01c20c105c02c01520a505002601200660308124028008,32,0x26b250f02b19a01005e67d46818093087a1650091182730340034c8413850f9a53f0ce119bc0ea62eb0cdb19b92914529c8b40fd429d26710ce39260⟩,
⟨6653,0x1bd6dd4e6903380e106082f014009804a02400e2065030812408202400c0050010005,17,0x12680ac60ecc04a802e002a60bcc0a99fd1f8405fc24d043d0b28322c5f881ab⟩,
⟨6657,0x6c8b3a224a11088743801a808003c01d00c806082e016c0b00548294140098,50,0x6e481ef2a02179009119fd03563b5ccec0c8b1e263d6c7a099dd34020044006990822d04e143e699d129f85ed863e8f5c1ed03be43a990b71d4258145d619b633726710ce399cc061214388f291542f7a5fdcce319c23378459c7ea1260⟩,
⟨6645,0xdebedfb643a6ece888843801a808003c01d00e106082e01600ac0548284130094048021c0cc0610248104048008,12,0x5e158ccfa84070244609cc0d000d0ea666d8cdc9463⟩,
⟨6659,0x33480e1060828413007102481100820240100060010005,7,0x605412a802e00fa158c2039463⟩,
⟨599,0x10e84001f20e806c03041600a9,64,0x1b9207bca8085e40244680c0d58ed733b0322c7898f5b1e826774cfa9a01061247943a99154216e3be47ae17bd1ed05fdcce30c7d338466f0a981a0017223a84bdb0bac04ae66d8cdc99c4338e67302b016052a7653a4a7e07cd270a53c08b3923932766490c8019961a4c4f90aa38754002200347ea1260⟩,
⟨1376,0x4cc24b08803c01900bb04c02400c00300100060014005,24,0x4c212c43568f421a96158cce60cdd00fa671c019007705d431f8ce2043d337216382c8143e0cb2196ca11861c⟩,
⟨123,0xd91899849617008803f01e00c805d82400c00300100064014005,24,0x7ea24d8b9f8d4b1966337463f0f6600fe01ec129008f05d012e83e58fc31e846750b39143e0cb2196ca11861c⟩,
⟨2961,0x6f5c4960fc07803201760b604c02400c00560180080014005,25,0x5e01b20090c70c8307141c66e463e99c4338e673003d85603176609cc0d06590cb6508c30e19c6338466f0b391605⟩,
⟨3366,0x37559d112588741f40f006402d813c09c04c02400ac020,19,0x17806c815010b1e3864cdc8c7d3388671c25d07cb33983d04cea12f1338c6708cde1605⟩,
⟨5054,0x49621d08003f41f20e807083601820a9,23,0x4ef8ccf197c33245abc3aa1669287c1964a1d163e27b652ccb21865d28461870aa392512a50549812b9260⟩,
⟨3366,0x24b10e83f01e00c805d82d81300900300158060020,13,0x19dd172234981a8800d1fa859c8a1f06590cb6508c30e1260⟩,
⟨1376,0x49611007803201820bb04c02400c00300100060014005,14,0xce619c71e84671025e043d337215802c705900cb2196ca11861c⟩,
⟨123,0x1b23125887435017008e04602200fc07c83a01900c105d82dc15209003000c0040019,40,0x104e671c25506532c52096005390d500fa1a2c2ac066204d8515004b82430b880ba025e0a140f963f0c03d8f4233a822f83aa192b06a259c8a1e06590cb61870a1d142301ca00347ea1260⟩,
⟨123,0x6f5c49621d0d404001f80f907403841900c105b82b81580a904c0240060020,37,0x11831a9007a02540e08032e10f470c83072af666e463e99c4338e673003d8560317660d0c13981a0ea80d440068fd40cba196432d94230c386718ce119bc2ce4494475e1260⟩,
⟨123,0x49621d0d404001f80f907403841900c105702b01520980480158060020,46,0x8a80fca1b82254070401971c3212a8183957b337231f4ce219c70f9667307b48f131e8267507e119dd00f6454c69315470ea800347ea12f225e250f032e943e0cb2196c30e143a28466718ce119bc2ce4494475e1260⟩,
⟨1376,0x6f5c4cc24b0e403c01d00e106c03241760ae056026012008804380c004000a,31,0x12bc7a101971a0c3820174173f03d010f42c78e1923124628abd99b923fa40f4b7f800d0cba50f832c865b28461870ce319c2337859c8c0d1827⟩,
⟨3366,0x49621d08003e41d00e106c030416e0a9,40,0x2c3256a8a6096f923fa46088c597be33242e6c8b8953f0ea86600cd18c1e287c1890b1f105300f64ef89ed87a32966590cb21065d2846494430e15471bb65498a94132a1354095c7ea1260⟩,
⟨123,0x24b10e84001f20e807083601820a9,44,0x1c10370470c99d4231466e4cee91fd207a1580b7f96051a4c414c03d93be27b61d501a88fd413544ca86ed943e0cb2196cb210624338c6708cde16720f4652ccb21865d28461870aa392512a50549812b9260⟩,
⟨3366,0x99849611007803801900bb05702b01200600180080014005,20,0x5d4065c63e84ba0f96671cabd8f421d3a3a6c74e143e0cb2196ca11861c338c6708cde1672⟩,
⟨3366,0x133092c2200f907803801900bb05702b01320900180080014005,17,0x13c18fa6710ce399cc1e8451507530ebe1a4c2c5032c865b28461870cde1672⟩,
⟨4432,0x3755b21d6383c01c0099,4,0x1d4c3a707a099d4⟩,
⟨5054,0x66ec1f20e0,3,0x3a6c75f19b9⟩,
⟨3366,0x12588742000f907803a01c00d805702b01520990480158060020,39,0x5ef48aa13e7239647f48700d262c0a5d70c0d112c225636e4cee96401b1e4540a09104f06a200347ea12f1287c189032e9547338c6708cde16721c324ef832c865b2846494430e1260⟩,
⟨123,0x12588742000f907403601820a9,24,0x2abe6460c8a12e11a4c01ec3d194b32c86196c32c865d1bb6508c30e15470ea826a899512512a50549812b9260⟩,
⟨3366,0x21d08003e41d00e106c0304152099,19,0x4784c91115431fc5ef48a094f42c8c594cccb1195209e551c7ea0c10175801ec12b9260⟩,
⟨4417,0x1f20980480184082021,3,0x66d83a98ebe⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨5092,0x364621d0d405f81f20e806082f816e0b20548280138098048010406e021,21,0xe3a14983f2c8288eec2c5a40b4b1519ba228466d8d020760321a64ac8a98fd433a83d083aa1260⟩,
⟨5095,0x23110e83e41d00c105f02dc15c0ac054827c13a021,12,0x209040b43cd90e1228464ac8a98fd42bf04944c921260⟩,
⟨5377,0x6b2446221d0f004001f20f4070836017c0bc05d82dc1620a90500274112060,15,0x3a40af894772ec64e10b11136221aa4850827154732563f50afc1260⟩,
⟨5092,0xdebec8c43a10007c83a01c20d80640304152021,60,0x1cf83410bae89342300517c76c17bd23c240b0a8099c72ff031f8ce2104d337466e43b093e727c865ccc92190c332a6648ccb0f422c4e551c3aa192b001a26a8b348c17182062ecc6e075c338c6708cde079f1428454c7ea15f82c0a3a848a08d2617584ca803d92512a50549812b9260⟩,
⟨5092,0x6f5c43a10007c83a01c20d80640304152021,26,0x9f387600ec266d8cdc99c42a82671cbfb99cc27c858147509141338c6708cde079f265454a0a930c17175801ec12b8d26⟩,
⟨5095,0x34df9a408c03201380980480184082005,9,0x43d01581a282ca05630244671c63f19c4⟩,
⟨782,0x19a2088027012007103080c004000a,4,0x61c10f433c19b4⟩,
⟨5424,0x1ac9cd202701300900308104030005,5,0x43d01581a282ca0563⟩,
⟨5435,0x6f5f53ba6ecd2092833c0e105f028013e09c04801c40c203a01b80c004001900a0044014005,22,0xa4c12b01a9215601cc026c04b00fdc33b82e8011e12cc04b1827336a0c38c0d0a1b17581b587b519c7⟩,
⟨5435,0x1bd7d4ee9bb34826612506781c20be050027c13809804801c40740370180080014005,19,0x234004286eb06ce1a2833b843d2a7654c0ce3983430c803a8cda830e1d42606850d8bac⟩,
⟨6645,0x1bd7cd2027013009003881840920410180080014005,10,0x12c007d05d410f42ca056319160488c0d1827⟩,
⟨5095,0x37af9ba12506781c20c805f02d814009c04c02400e203a0180080014005,22,0x21e8097123a1ab0a98153b338e31f4cfa8a0e337866d418713e73034609cc3219b617e23a84b028bac⟩,
⟨6657,0x43a10007c83a01c20d805f02f01760b8050027c13a061,16,0x2fea5d70a0b1384270c4d68c86163e29363ae4a4e9138285264347ea1260⟩,
⟨6659,0xdebec8f53a10007c83a01c20d805e02ec1700a004f027413009003881840920410180080014005,34,0xba2126e296a0eccb94947104b03524cb9990c1a080ba80579995332c1c1c21e86ac2c9416502ca81c619160488c0d1827336c3af8cec8f5c1ed45fe4ce39260⟩,
⟨6661,0x6f5f757ac9d2167403380f907803a01c20c105d82e016c0b104f02601200610280104022005,14,0x47108c10d761734058048d0b2a1ab80c919b513543040c0d1827⟩,
⟨6663,0x37afa6ece882000c205002080e806e030010007c022005,8,0x11c41bb046286c201606068c320a1b⟩,
⟨6664,0xdebeeaf53ba6e0ce04001f20f007403841b00c105d82e016c0b104f027413009004381c40c2048020808002200a,48,0x2e884e7c62f97811a9249b89378eea0ab00e601d9947c1496387013602580dcc3f2c2f882e801ca12345ee059533681ab0d038a1b141c66f0d02808f096600344d50b142cd23040c0d182730c8637075f0bf12ff2671cce09260⟩,
⟨6665,0xdebeb274dd9ba06082d816209e04c024010006102080a0040010,23,0xf9820c051f11c427081dc86ec0a221b0829c0a0e0b9a1ab0cda8594336810f44d5183a30b46190cdb19c1⟩,
⟨6659,0x1bd7d91ea7443a10007c83a01c20d8064030416c0a9,52,0x17bc07546d38fc31db05dbcb5796462c7c58eccc9990c32126820d048c7e340667647ae0f6a2ff2671c45f19d417e268049f38f420ea83af89f20d2616284ca84d5000d1fa80d44c868ea12c0a304060b8bac00f659a492895282a4c095caa39260⟩,
⟨6664,0x1bd7d4e67473740c805b0278130080030814008203a0180080022005,9,0x5950d580488d038c7d141c66f0c1399c4⟩,
⟨6665,0x6a733a011806402d813c0980480184082005,6,0x63e8122142616540c919b5⟩,
⟨6659,0xdebec8c43a10007c83a01c20d8064030416c0a9,39,0x10f4d0405941916048863e99bc3412680cd0093e717e23d08aa38754321a0d440068fd413544ca858a166924a254a0a930c1718202eb012b8d26304e4f90cdb0ebe1d42581403d9260⟩,
⟨6664,0x1bd7cd2027013009003081240820300100044014005,9,0x7d04b016502b182ea09520488c0d1827⟩,
⟨6666,0xdebea733480e106402d813809804801840820300100044014005,10,0x18606780b2a37b4cda99f2142666f063e9a08⟩,
⟨5095,0x6f5f5399ba12506781e00e106402f816c0a004e026012003a0180080014005,12,0x33780490cda8594336810f4d0513e717583a84b0299b6⟩,
⟨6659,0x6f5c43a10007c83a01c20d8064030416c0a9,47,0x1f8462825801600ba8254843d0d5816502ca812218fa66f0d049a0127ce6710ce399cc340666d875f0ea12c0a551c3aa190d06a200347ea09aa26542c50b3492512a50549860b8c10175801ec12b8d263034609c9f21260⟩,
⟨6666,0xda86c8c43a1a80bf03e41d00c105f02dc1640a9050027c082037,17,0xa4c1c743f2c8288eec2c5a40b4b151142321a64ac8a98fd433a83d083aa1260⟩,
⟨6667,0x6f5f7579ba125088417c0bc05d82c813c09c04c01c406e0300100060022005,19,0x59c07e18fcb282e2fec22d065e0dd81b08051868a0d58158c2ca983430c8286c5d619b6⟩,
⟨6668,0x6f5f7579ba125088417c0bc05d82c813c09c04c01c80e20370180080022005,7,0x19e004b06ac012e682c58a1827⟩,
⟨6669,0x6f5f647ac9cdd092846222110e83e41d00e106082f81760b7054828013809804800dc060020,32,0x28383f2c7e1868017f82fec5ff06ac123a19dccda043d34186828cec8f5c1ed45fe4c80800d1fa859a45d6186431b857e0cdb19d41e841d50c921260⟩,
⟨6670,0x1bab118888443a14008003e41d00c105f02ec16e0a9050027c13809802080dc060020,23,0x50f4954938b26f01b9882413662fa858b4816962921c24508aa3990d325659a48a98fd42bf06490ccf1260⟩,
⟨6667,0xdebeeaf37424a11082f81780bb0590278138098038812406e0300100044014005,10,0x33c007d0d58094804b82ea0954682cc0d1827⟩,
⟨6667,0x37afb23cdd08742000f907403841b00c806082a4138037,42,0x14582ec0d5819dc2ca19b4087a682c63e99f3341c671cd069992332c3d08b1399d40ea80d440068fd413544ca8b348c1718203498c13986427c857e0d0192512a50549812b8a1b175801eccdb1260⟩,
⟨6669,0x1bd710e84001f20e807083601900c1054827c138060,65,0x19bc1e2666d44a701a3180050f478e0d841e824aa4a6c0e8c32e66838824138927164de0cca999223c26490ab093662c8c53acbea15412c5a58a8b1497f421c24508aa38754321a64ac00689aa25e44bc49951669182e30405d60d26304e6190c5d93e422a63f50afc1a0324a254a0a93025714283a8403d9260⟩,
⟨6671,0x1bd7cdd0278138098038812406e0300100044014005,11,0x1ab004b86780ac601f412902ea09546068c1399b6⟩,
⟨6672,0x66eb2ee11804f026009203801b808002800a,5,0x26c05d815402ca19b6⟩,
⟨6673,0xdebeeaf591a9bcdd04001f20f207403841b00c105c02dc14009e04e02600c004c024810406e0300100060022005,15,0x1b9cb2416141d1838c866d80a7015e1a2835605630b2a6068c1a19b6⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨6667,0x1bd7cdd08742000f907403841b00c806082a4138060,47,0x19e03560096012e68447a09a0f0e0e10f4d080f682fee31f4ce399cc341603a8cdb15470ea80d444d512f116284944a94152618206068c1393e43406286cce319c233e66834995025717582850750807b1a4c00347ea1260⟩,
⟨3719,0xdebe6ec3c010007c83841b00c105b82800e206002481040740300100044014005,21,0xe871a922ff81ed02621188341003f008f0064095425502ea303462ec65999cc338e67107b319b9⟩,
⟨6673,0xd64e5dc46219a0a003e41c20c105d82dc13c09c04c021c0e204101b80c0040018,17,0x141c1f963f0c3400bfc17f62ff837606c20d5a1a282ca05622cd2286ccea19cc⟩,
⟨3719,0xdeb88742000f907403841b00c806082a4138060,62,0x5258fcb1dd458b486c90d50ab009b0176010801ca684421e8e871e846750cb999cc332a5504ce3964a2ff031f8ce2104d337466e4d0599c6338467ccd0695470ea864acc808351001a3f504d5132a1628305c6080d26304e6190c6e13e42bf0680c92895282a4c095c50d8a141d422eb003d9260⟩,
⟨6667,0x43a10007c83a01b00c105b82a413e09d,26,0x8f09924209053acaa092a92c525fd0a1490e12284551cc86992b182e30405d6007b22a63f50afc12512a50549812b9260⟩,
⟨6669,0x1a9dcbb0780220100070836014009d0480180092030010007c022005,8,0x2e5239ec6a48d04015e1c1cce39260⟩,
⟨6673,0x1a6ece8e5d822009002800e806002000f8044010005,5,0x8c507ae01f80478258⟩,
⟨6674,0x6a743c0100070836014009d03881800a2011,5,0xd491cf612c46c219c7⟩,
⟨751,0xdebec8f53b9d1cdd078035010007403841b00c805b82a414009e04e8260120087038818008203a0180080030011,23,0x3b601c4902c118a0bbc18483d7342231f8d0686ac0b281654cdb19d91eb83da8bfc99c7011e6848c0d000d⟩,
⟨751,0x6f5f647a9dce8e6e836c10007c83a01c20d806402f81780bb05b82a414009e04e82601200870388180082038018008002200a,23,0x588893710d507661560129026c05d003941779a12338e003458a181a304e57e0c861924332c65cccca9627⟩,
⟨478,0xdebec8f37424a0db04001f20e807083601900be05e02ec16e0a9050027813a098048021c0e2060018008002200a,34,0x936143d28f860047e181de0d586844d0800830766095425502ea18fa67101778b143034619050d8192304e67cc5d60a141d420034cea190c332c6678cc91627⟩,
⟨478,0x37afb23cdd08742000f907403841b00c806082a40e2060,58,0x73e12972eb849b88c0145f29f65ef4ce391e1205831bc63e8309342009b007285940aa010f40ef18ea32486430cca99962c4e3e74aa3992b06a226a8b348c171820609c9f211532bf04944a941526143667ccd058e8734064ca812b8bac14283a8403d8d26001a3f50cdb1260⟩,
⟨751,0x1ac8d4de74443a19c08804001f20f207403841780bb05b828013a07102480c0040011,22,0xa18175c24d8460ca388d4824e0340c1cc03b3011e00c812904aa05d40d440068fd416286710ce39260⟩,
⟨478,0x1bd7cdd08742000f907403841b00c806082a40e2060,41,0xe53420165021e82ef321831f4aa099c72fee67300ef0351135459a492895282a4c3040c0d13e414360648c1399c6338467ccd058e8734064ca812b8bac14283a8403d8d26001a3f50cdb1260⟩,
⟨6669,0xdd587842000f907903a01c20dc06c03041700b702080dc060020,3,0x1b9cb241614⟩,
⟨6669,0x3757ac8d4de74422010007c83c81d00e106c03041700b705002740c004902080e806e0300100044014005,13,0x39804a4023c66d8d841d186834a388d0300640ba8ce219c7⟩,
⟨478,0xdebe6e843a10007c83a01c20d80640304152060,44,0x1ca68402ca043d341a31f4ce397f733983d047a101de336c551c3aa035113544bc458a12512a505498608181a27c8286c0c91827338c6708cf99a0b1d0e680c995025717582850750807b1a4c00347ea1260⟩,
⟨478,0x6f5c43a10007c83a01c20d80640304152060,59,0x50f47e1947725b607088c013851db05ef48f0902c2a023d08cea1973333c6490ce61993332a6648aa099c72c945fe063f0f6633884134cdd19b903bc6718ce119f334163a1c50a0ea12a8e1d50c95800d265459a460b8c10175801ec69311531fa857e0d0192512a50549812b9260⟩,
⟨478,0x37ae21d08003e41d00e106c03201820a9,24,0x3248550481697f4209c27b44fd0a901d7a0778afc11533406551cc958fd424a254a0a930c17175801ec12b9260⟩,
⟨3719,0x21d08003e41ee0e806c032416e0a9,4,0x2a7e5504b1497f4⟩,
⟨5092,0x12508c444221d07b03c01d00e406f836819c0c605f02f01760b2057029813c09c,9,0x61a0cbc505cbd795aa2a0e67b0c809980⟩,
⟨5092,0x43a10007c83a01c20d80648304152060,45,0x127025064f90748176f2da45b44b7c96f723f247f4cb99947327a54fcc75190c21ca6654cca1992332c43548a117871d0e57e08a996051d421d50c95932a2cd24944a941526182e30405d6007b04ae414c7ea1260⟩,
⟨5377,0x8e04401f20e807083601920c105b02a4138098048021c0e206102080d806000a,24,0x4a401fc174043d0cee04d46820d762074651ccca153022f0671cce299c4141c66d4187000d20a64504cdb0ebe⟩,
⟨5377,0x8e04602200f907403841b00c906082d815209c04c024010e06102080d806000a,22,0x22a868a1ad8173421e867817b81654cda19b5141c6710ce399cc1e845404ce319c214261d508a09260⟩,
⟨5435,0xdebea7449419e07c83a01c20d8064830417c0a9050027c138098048021c0e206101d00dc06000a,25,0x25200fe0ba021e8677026a34106bb103a328e66508bc19c52a6054ecce3800d303460d08298ebd22822eb0cdb0ebe⟩,
⟨6636,0xd64e9bb3a219e08c04401f20e807083601920c105f02a414009f04e0260120087030814008203a01b80c002200a,30,0x66c94981b4c4ac0ca3839800fe1560cca025204d845e0cec830d05d03d70a980f6a2ff2414c07519b61d7c286cce119bc07ee023c8a0800d⟩,
⟨6659,0xd4d892833c11c08003e41d00e106c032417c0b8050027c110087030808003a011,12,0xc4847f4a4e913722705bdc32f00aa01461a280068bac⟩,
⟨6636,0x37ae21d08003e41d00e106c030415209f04e01c406e011,49,0x14981a904ac01cc055804a409b01740563340667b01fb808f0966551cc13983420a603a800699b61d7c286cce119bc336a0c388a0981a338854ec9f201de1a4c304060b8bac00f62c5092895282a4c4ca84d502571fa80d44c869260⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨5435,0x1bd710e84001f20e807083601820a904f82700e2037,50,0x1b004ec010a051846806eb021403e034505940cee10f4cf619c42a766718ce119bc336a0c38c86835113542c5092895282a4c305c608181a304e60d0c320ebd22824ca812b80ea001a3f5069319b61d7c4f900ef0a1b175801ec36b1260⟩,
⟨6636,0x24a0cf04702000f907403841b00c905f02e014009f04e02601100870308080030011,8,0x338466f0d0199b50ac61654cdb0ebe⟩,
⟨6659,0x1bd7d64092833c10007c83a01c20d806482f81700a004f82701300880438184074037018008002200a,30,0x6a419c2073066f0a4c19b5256019e01fb830c011e09482ac0ded1ad809b004c82e833d86068c13983401d40034cdb0ebe14362eb0ce219c7⟩,
⟨5435,0xdeb88742000f907403841b00c1054827c138037,48,0xc4838706ca0d901a066718ce119bc021404d407c19b50b2819dccda043d34066730ce78f422a76551c3aa190d06a200344d50b1424a254a0a930c171820609cc1a10531fa845046930bac00f64ca812b99b61d7c4f900ef1260⟩,
⟨6659,0x19ba0a0046022009e04e0260120071030810406e0300100044014005,9,0x45b0ac61b0804b86ac061c2fc4cdb0a1b⟩,
⟨6669,0x66e828011c0708278138098030810406e0300100060022005,10,0x71506ec014e1b0834506ac0ac61654cdb0a1b⟩,
⟨6669,0x1bd7cdd09281e00e104f027013009003080e806e0300100044014005,16,0xcf01ab004b0097341a3da07a11a033034609cc1a1864338c6708cf98bac⟩,
⟨5377,0x6f5c43a10007c83a01c20d806082d815209c,30,0x6fa813e123a10f4d06953b2a021d501a8800d1fa826a858a12512a505498c0d18273068619075f114127c807786930bac00f64ca812b9260⟩,
⟨5435,0x6f5f3460f907403841b00c906082d815c0ac054827810e06102080d8060011,24,0x70a051803f88d91a0823c881d00b1328e3d08cca19cc22f0671cce299c4141c1ab0cda8754001a60688298ebe⟩,
⟨6661,0x37afac908003e41e00e807083601920c105d82e016c0b104f0260120088030816409804101b0064022005,19,0x681450719c133883410c860da62c7c1890cec8e1c1eb867502f88f6a2ff267306b605ea⟩,
⟨5435,0xdeb88742000f907403841b00c105b02a406c011,43,0x2c035708f1141c6704ce219c7340a236803f007f04a435b01740bdc0b2a54ec3aa0351001a26a8c0d182720a63f508a08d2626546804a8093e403bc304060b8bac00f659a492895282a4c095caa39260⟩,
⟨6661,0xdeb83e41d00e106c03241820a904f0260120087038818408203a01b80c0030011,24,0x328e47f4cca16f9231245e0ce38d49338a67101f01a07011e12cc5f8981a20a645040c91827001a1ab02ca8ebe⟩,
⟨6661,0x1bd710e84001f20e807083601820a904e80dc030011,57,0x11e823c24a5c9c2926c25b650f4ca39924333e6424c7399942c623e34a3e16af30021bc8bfb8f3e1e823d08d0286c20d5816547ce875413544bc458a10531d7c450450d99c6338467cc9951a0127c807786080c17175801ecb3492512a50549812b95471a4c00347ea1260⟩,
⟨1165,0x1bd7d6488742000f907403841b00c1054827406e011,53,0x126c287a51f0c0086e6091a6678c8619922c7c45e070e0f5c33a817c47b517f933981d50c3206ac012e3af8d008c10182e59a492895282a4c551c1d982521ad80264c138a1b001a3f504d5114127c807786930bac00f64ca812b981a05d068141a89260⟩,
⟨1165,0x6f5c43a10007c83a01c20d806082d8152011,50,0x3120d3f207046246a403983388340cce3848d00fe0fdc129008f1ad802641741a05338467cc0c90a1b2a7665541a8800d13542c50c0d182720a63f508a08d2626546804a8093e403bc304060b8bac00f659a492895282a4c095caa39260⟩,
⟨5435,0x6f5f4de21d08003e41d00e106c030415209d,58,0x49f0f551de03b48a1f093c2db83b9c9360d4920823accb7c91f9207a4628bbe926e1a084a0c81d0d7617e2651cccf193d31d464307a119d333286648ccb17f9339845e0ce399c51ecc67107ce875413544ca8b3492512a5054986080bac00f6095cc5d90531fa84f900ef1260⟩,
⟨1165,0x37ae21d08003e41d00e106c030416c0a9,49,0x3e6118a147c47109c207741bb06f80df50d8404f82a80a0e2a76173435619b50b2866d021e848d34025404aa3800d1fa826a858a166924a254a0a930c171820609cc1d185a30c845046930bac00f64ca812b99b61d7c4f900ef1260⟩,
⟨478,0x1bd710e84001f20e807083601820a9,19,0x27b45480e872bf0123475e93e403bc551cc958fd424a254a0a930c17175801ec12b9260⟩,
⟨1165,0x10e84001f20e807083601820a904f82700c0011,80,0x66a2450c2f09530dc41bd07e10031287a3c706c20e3a25525360746105120900c249c49973205a28b85fe138b26f06654cc919241f9455849b3164629d65f50aa0962d2c5458a4bfa10e12284551cc86992b06a200344d512f2162859a460b8c101e821d509788a1b1428454c7ea15f82c0a3a8492895282a4c1d805d6007b336c66e4ce219c733986750cee81de2654095c6931260⟩,
⟨5377,0x6d3b4dc09e04e026012007203881a00c004902080e806e03000c0044010005,35,0x14466e0bfb1b1036b022d805906d2029cc311871305e6254c0c1816302a60503611a1100fa1a2835619b50ac616502ca8a1b01d41d80cdb19b9338c6708cf984aa⟩,
⟨5435,0x358f9a204e02600a004101c00c0040011,3,0x11543450678⟩,
⟨1165,0x8742000f907403841b00c105482700c0011,52,0xcee01f4d088252302e609004b86ac336a54eca8099d81ed2672825502ea338c3c4c63e99c233e612341a8800d1fa826a858a12512a5054987a0875425e24f9050d8a141d421d805d6007b336c66e4ce219c733986750cee81de2654095c6931260⟩,
⟨5377,0xdeb6ea7643ac710e86a01f20e806082f816e0b2054828013e04101e00dc060020,27,0x6358c2f0b441c741bb05170ef320a230347e50eeb205a58b4b150f7722846434c958f410ea8286c8a98fd433b06728cee9260⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨1165,0x43a10007c83a01c20d806082a4138060,72,0x2e6e3a306818fc22c9032186c20bfb181a332837605f630c41300c1286c234201ab02a8150132485504bfb8f6905d8671863e99c233781a28cda85940cee66d021e848d0ec003a8aa38351001a3f504d512f2182e30406930f410ea84bc499519b633726710ce399cc33a867740ef13e4143628505d615f82c0a3a8403d92512a50549812b9260⟩,
⟨6661,0x1bd6dd4ec8758e1b60b804001f20f0074036017c0b705902a412c0870340140082030,12,0x129e3bcc6068fca1dd658b486c90d51e826760ce519dd⟩,
⟨6669,0x87422210007c83a01c20d806082a40c0050,66,0xa1f14761f844b6cccf17620386664ccc9145f270a3b5c81591e1205841388721a0531726060c0a9547325626a89791669182e30407a092f122a657e092895282a4c31f4ce399cc1e264f903aa19d833946430c9215412fee6718ce119f334161234995025717582850693000d1fa86750cee81de2c0a3a8403d9260⟩,
⟨751,0x43a10007c83a01c20d806082a40c0011,52,0x66e60841eb807e0d5c0648047825505de683425502ea06a226a858a166924a254a0a930c101e821d5097887613372671063e99c733984f90c8615412fee6718ce119f334161234995025717582850693000d1fa86750cee81de2c0a3a8403d9260⟩,
⟨6669,0x369db22d90eb1c43a2110d406701d00e105f02f01760b805b82a414009d04b8124028008,16,0x24e00eccbb100170356517c3e68ed723c240b082710e4001a454c7ea1260⟩,
⟨751,0x21d08003e41d00e106c0304152060,79,0x38e85260d41209041507e515ab19103610775902d2c5a681486c90d5341a62e0c6b1824304209b017600e50aa0165021e82ef32486430aa099d82fee6728ce30f1318fa6708cf9876134161234afc0a1b2c0a28509f20ea12a8e64accaa998006a200347ea09aa25e459a492895282a4c305c6080bac00f634987a0875425e24ca812b99b633726710ce399cc33a867740ef1260⟩,
⟨1165,0xdd5099843a0f0064030416c09c04c02400c204101b00c0040011,15,0x2b4ca9d99c623bc66d4ce10a0e14266710ce399cc33a812cc7a092f1⟩,
⟨5092,0x1a9c125032013809803880e804001e00c0044014005,14,0x175025518fa605ccde00a400fa66d42b18595175866d8cdc99c4⟩,
⟨6669,0x19a2125027012007103080e806002000f0044014005,4,0x302e02901870678⟩,
⟨5092,0x6ea84940f0064027013009003080e806002000f0044014005,21,0x2550116605cc3918240bc804887898c7d337866d4d0682e827c82eb0ce399cc33a812cc7a092f1⟩,
⟨6674,0x1a6ece8827813809804801c40c204902080f80740380100060022005,9,0x18623030116ccf785630b2866d8cdc8bf1⟩,
⟨1165,0xdd5099849421d07803201820b604e026012006101d00c0040011,30,0x12a808b302e61c8c1205e4012e684817511de1e2631f4cf986c20dac4f9050d848d09660d440068fd417583d0497899c4338e6730cea1260⟩,
⟨1165,0x6ea84cc24a10e83c01900c105b027013009003080e8060020,34,0x45836930e460bc69198243044179009102ec19163c4c63e99bc336a165033b99b4087a12341a88bac1e824bc4075000d1fa866d8cdc99c4338e6730cea1260⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<105 then (if page<52 then (if page<26 then (if page<13 then (if page<6 then (if page<3 then (if page<1 then 0x7000dccfb003633fa00d401a0033032e00c80188030342200bc017002d005800ac0150df6005200a00138026004a009001180220042679c010001f003c007400e001b0034006400c0017002c005400a19f1002600480088010001e0038006800c001600280048008000e00180028004000600080008000 else (if page<2 then 0x3410683cd01806f27c86834037006d00d801ac035006900d0019c033006500c8018c031006100c067f802f805e00ba017002d805a1994016402c005700ac015402a005300a40144028004f009c0134026004b00940124024004719f601180228044008601080208040007e00f8691803d007800ec01d0039 else 0x15802ac05500a90150029c05300a50148028c05100a10140027c04f009d0138026c04d00990130025c04b009534240250049809201220240047808e011a0230045808a011202200438086010a021004180820102020003f807e00fa01f003d007900f001dc03b007500e801cc0390b9133ea4f9c0388070)) else (if page<4 then 0x1c6038807080e001be037806e80dc067a036c06d00d901b0035c06b00d501a8034c06900d101a0033c06700cd0198032c06500c90190031c4a080c6018a0310cef0e5e0186030806080c0017e02f805e80bc017667bc05d00b9341867909ff00b8016e02d805a80b4016602c805880b0015e681c05700ad else (if page<5 then 0x2440484090011f023c047408e011b0234046408c0117022c045408a011302240444088010f021c0434086010b021404240840107020c041408201030204040408000ff01fc03f407e00fb01f403e407c00f701ec03d407a153001e603c807880f001de03b807680ec01d603a807480e801ce039807280e4 else 0x2c605880b0816002be05780ae815c02b605680ac815802ae05580aa815402a605440a8014f029c05300a5814a029205200a38146028a05100a1814202820500cfe013f027c04f409e013b027404e409c0137026c04d409a0133026404c4098012f025c04b4096012b025404a40940127024c04940920123))) else (if page<9 then (if page<7 then 0x341206880d081a0033c0674ab2819c033606680cc81980328064c0c90191032067cc0c79a06031c06340c6018b031406240c40187030c06142170184030606080c0818002fe05f80be817c02f605e80bc817802ee05d80ba817402e605c80b8817002de05b80b6816c02d605a80b4816802ce05980b28164 else (if page<8 then 0x3c407840f001df232207740ee01db03b407640ec01d703ac07540ea01d303a407440e801cf039c07340e601cb039407240e401c7038c07140e201c3038407040e001bf037c06f40de01bb037406e40dc01b7036c06d40da01b3036406c40d801af035c06b40d601ab035406a40d401a7034c06940d201a3 else 0x43c087410e021b0434086410c0217042c085410a021304240844108020f041c0834106020b041467d01048208040e0818102820404060808100820003fe07f80fe81fc03f607e80fc81f803ee07d80fa81f403e607c80f881f003de07b80f681ec03d607a882681e903d03b38cf801e703cc07940f201e3)) else (if page<11 then (if page<10 then 0x4b8096c12d025904b0095812a825404a609481288250049e13b8127024d0498092c12502490490091c123024533d05348122024304840904120023f047c08f411e023b047408e411c0237046c08d411a0233046408c4118022f045c08b4116022b045408a41140227044c0894112022304440884110021f else 0x33fe0a6c14d029905300a5c14b029505280a4c149029105200a3c147028d05180a2c145028905100a1c143028505080a0c1410281050009fc13f027d04f809ec13d027904f009dc13b027504e809cc139027104e009bc137026d04d809ac135026904d0099c133026504c8098c131026104c0097c12f025d) else (if page<12 then 0x5b60b6816c82d805ae0b5816a82d405a60b4816882d0059e0b3816682cc05960b2816482c8058e0b1816282c405860b0816082c0057e0af815e82bc05760ae815c82b8056e0ad815a82b405660ac815882b0055e0ab815682ac05560aa815482a8054e0a9815282a405460a8815082a0053e0a7814e829c else 0x6380c6c18d031934200c6018b8316062a0c50189831206220c40187830d06180c281848308060e0c18182830406060c08180830005fe0bf817e82fc05f60be817c82f805ee0bd817a82f405e60bc817882f005dc0bb417602eb05d40ba417402e705cc0b9417202e333c40b8817082e005be0b7816e82dc)))) else (if page<19 then (if page<16 then (if page<14 then 0x6b60d681ac835806ae0d581aa835406a60d481a88350069e0d381a6834c06960d281a48348068e0d181a2834406860d081a08340067e0cf819e033b06740ce419c0337066c0cd419a033306640cc4198032f065c0cb4196032b06540ca41940327064c0c942b0030e06480c8c191032106400c7c18f031d else (if page<15 then 0x7360e681cc8398072e0e581ca839407260e481c88390071e0e381c6838c07160e281c48388070e0e181c2838407060e081c0838006fe0df81be837c06f60de81bc837806ee0dd81ba837406e60dc81b8837006de0db81b6836c06d60da81b4836806ce0d981b2836406c60d881b0836006be0d781ae835c else 0x7b60f681ec83d807ae0f581ea83d407a60f481e883d0079e0f381e683cc07960f281e483c8078e0f181e283c407860f081e083c0077e0ef81de83bc07760ee81dc83b8076e0ed81da83b407660ec81d883b0075e0eb81d683ac07560ea81d483a8074e0e981d283a407460e881d083a0073e0e781ce839c)) else (if page<17 then 0x836106820c8418082e105820a8414082610482088410081e1038206840c081610282048408080e1018202840408061008200840007fe0ff81fe83fc07f60fe81fc83f807ee0fd81fa83f407e60fc81f883f007de0fb81f683ec07d60fa81f483e807ce0f981f283e407c60f881f083e007be0f781ee83dc else (if page<18 then 0x8b4116422c045708ac115422a045308a41144228044f089c1134226044b089411242240447088c1114cf60444088611082208440087e10f821e843c087610e821c8438086e10d821a8434086610c82188430085e1f2c216842c085610a82148428084e10982128424084610882108420083e107820e841c else 0x932126024b8496092a125024984920922124024799e6091c1230245848a091212202438486090a121024184820902120023f847e08fa11f023d847a08f211e023b847608ea11d0239847208e211c0237846e08da11b0235846a08d211a023384662a761194232046308c41184230045f08bc117422e045b))) else (if page<22 then (if page<20 then 0x9b2136026b84d609aa135026984d209a2134026784ce099a133026584ca0992132026384c6098a131026184c20982130025f84be097a12f025d84ba097212e025b84b6096a12d025984b2096212c025784ae095a12b025584aa095212a025384a6094a129025184a20942128024f849e093a127024d849a else (if page<21 then 0xa34146428c05170a2c145428a05130a241444288050f0a1c1434286050b0a14142428405070a0c141428205030a04140428004ff09fc13f427e04fb09f413e427c04f709ec13d427a04f309e413c427804ef09da13b027584ea09d213a027384e609ca139027184e209c2138026f84de09ba137026d84da else 0xab415642ac05570aac15542aa05530aa415442a8054f0a9c15342a6054b0a9415242a405470a8c15142a205430a8415042a0053f0a7c14f429e053b0a7414e429c05370a6c14d429a05330a6414c4298052f0a5c14b4296052b0a5414a429405270a4c149429205230a441484290051f0a3c147428e051b)) else (if page<24 then (if page<23 then 0xb3616682cc85980b2e16582ca85940b2616482c885900b1e16382c6858c0b1616282c485880b0e16182c285840b0616082c085800afe15f82be857c0af615e82bc85780aee15d82ba85740ae615c82b885700ade15b82b6856c0ad615a82b485680ace15982b285640ac615882b0855f0abc15742ae055b else 0xbb617682ec85d80bae17582ea85d40ba617482e885d00b9e17382e685cc0b9617282e485c80b8e17182e285c40b8617082e085c00b7e16f82de85bc0b7616e82dc85b80b6e16d82da85b40b6616c82d885b00b5e16b82d685ac0b5616a82d485a80b4e16982d285a40b4616882d085a00b3e16782ce859c) else (if page<25 then 0xc36186830c86180c2e185830a86140c26184830886100c1e1838306860c0c16182830486080c0e181830286040c06180830086000bfe17f82fe85fc0bf617e82fc85f80bee17d82fa85f40be617c82f885f00bde17b82f685ec0bd617a82f485e80bce17982f285e40bc617882f085e00bbe17782ee85dc else 0xcb6196832c86580cae195832a86540ca6194832886500c9e1938326864c0c96192832486480c8e191832286440c86190832086400c7e18f831e99eb0c7818ec31d06390c7018dc31b06350c6818cc31906310c6018bc317062d0c5818ac31506290c50189c31306250c46188831086200c3e187830e861c))))) else (if page<39 then (if page<32 then (if page<29 then (if page<27 then 0xd361a6834c86980d2e1a5834a86940d261a4834886900d1e1a38346868c0d161a2834486880d0e1a1834286840d061a0834086800cfe19f833e867c0cf619e833c86780cee19d833a86740ce619c833886700cde19b8336866c0cd619a833486680cce199833286640cc6198833086600cbe197832e865c else (if page<28 then 0xdb61b6836c86d80dae1b5836a86d40da61b4836886d00d9e1b3836686cc0d961b2836486c80d8e1b1836286c40d861b0836086c00d7e1af835e86bc0d761ae835c86b80d6e1ad835a86b40d661ac835886b00d5e1ab835686ac0d561aa835486a80d4e1a9835286a40d461a8835086a00d3e1a7834e869c else 0xe301c5c38b07150e281c4c38907110e201c3c387070d0e181c2c38487080e0e1c1838287040e061c0838087000dfe1bf824686fd0df81bec37d06f90df01bdc37b06f50de81bcc37906f10de0284437786ee0dda1bb037586ea0dd21ba037386e60dca683837206e30dc41b8437015010dbe1b7836e86dc)) else (if page<30 then 0xeb01d583aa875322821d483a887500e9e1d383a6874c0e961d283a487480e8e1d183a287440e861d083a087400e7e1cf839e873c0e761ce839c87380e6e1cd839a87340e661cc839887300e5e1cb8396872c0e561ca8394872833f41c9c39307250e481c8c39107210e401c7c38f071d0e381c6c38d0719 else (if page<31 then 0xf2e1e583ca87940f261e483c887900f1e1e383c6878c0f161e283c487880f0e1e183c287840f061e083c087800efe1df83be877c0ef61de83bc87780eee1dd83ba87740ee61dc83b887700ede1db83b6876c0ed61da83b487680ece1d983b287640ec61d883b0876034081d7c3af075d0eb81d6c3ad0759 else 0xfb01f5c3eb07d50fa81f4c3e907d10fa01f3c3e707cd0f981f283e487c80f8e1f183e287c40f861f083e087c00f7e1ef83de87bc0f761ee83dc87b80f6e1ed83da87b40f661ec83d887b00f5e1eb83d687ac0f561ea83d487a80f4e1e983d287a40f461e883d087a00f3e1e783ce879c0f361e683cc8798))) else (if page<35 then (if page<33 then 0x102e205840a88141026204840888100e14203c407080d1018202c40508091010201c40308051008200c401080110001ffc3ff07fd0ff81fec3fd07f90ff01fdc3fb07f50fe81fcc3f907f10fe01fbc3f707ed0fd81fac3f507e90fd01f9c3f307e50fc81f8c3f107e10fc01f7c3ef07dd0fb81f6c3ed07d9 else (if page<34 then 0x10ae215842a885410a621484288850109e2138426884c109621284248848108e21184228844108621084208840107e20f841e883c107620e841c8838106e20d841a8834106620c84188830105e20b8416882c105620a84148828104e20984128824104620884108820103e207840e881c1036206840c8818 else 0x112e225844a8894112622484488890111e2238446888c111622284448888110e2218442888411062208440888010fe21f843e887c10f621e843c887810ee21d843a887410e621c8438887010de21b8436886c10d621a8434886810ce2198432886410c62188430886010be217842e885c10b6216842c8858)) else (if page<37 then (if page<36 then 0x11ae235846a88d411a6234846888d0119e233846688cc1196232846488c8118e231846288c41186230846088c0117e22f845e88bc117622e845c88b8116e22d845a88b4116622c845888b0115e22b845688ac115622a845488a8114e229845288a41146228845088a0113e227844e889c1136226844c8898 else 0x122e245848a8914122624484888910121e2438486890c121624284848908120e2418482890412062408480890011fe23f847e88fc11f623e847c88f811ee23d847a88f411e623c847888f011de23b847688ec11d623a847488e811ce239847288e411c6238847088e011be237846e88dc11b6236846c88d8) else (if page<38 then 0x12b0255c4ab095412a625484a88950129e25384a6894c129625284a48948128e25184a28944128625084a0093f127c24f449e093b127424e449c0937126c24d449a0933126424c44981a05125e24b8496892c125624a84948928124e24984928924124624884908920123e247848e891c1236246848c8918 else 0x133426644cc0997132c26544ca0993132426444c8098f131c26344c6098b131426244c40987130c26104c18982130226004bf897e12fa25f04bd897a12f225e04bb897612ea25d04b9097112e025bc4b7096d12d825ac4b5096912d0259c4b3096512c8258c4b1096112c0257c4af095d12b8256c4ad0959)))) else (if page<45 then (if page<42 then (if page<40 then 0x13b227604eb89d613aa27504e989d213a227404e789ce139a27304e589ca139227208bb09c7138c27144e209c3138427044e009bf137c26f44de09bb137426e44dc09b7136c26d44da09b3136426c44d809af135c26b44d609ab135426a44d409a7134c26944d209a3134426844d0099f133c26744ce099b else (if page<41 then 0x1430285c50b0a151428284c5090a10141e28385068a0c141628285048a08140e28185028a041406280850094c9140027fc4ff09fd13f827ec4fd09f913f027dc4fb09f513e827cc4f909f113e027bc4f709ed27f227b04f589ea13d227a04f389e613ca27904f189e213c227804ef89de13ba27704ed89da else 0x14aa2950d050a5314a429445280a4f149c2934526154a149629285248a48148e29185228a44148629085208a40147e28f851e8a3c147628e851c8a38146e28d851a8a34146628c85188a30145e28b85168a2c145628a85148a28144e28985128a24144667e05110a211440287c50f0a1d1438286c50d0a19)) else (if page<43 then 0x152a2a505498a9215222a405478a8e151a2a305458a8a15122a205438a86150a2a105418a8215022a0053f8a7e14fa29f053d8a7a14f229e053b8a7614ea29d05398a7214e229c05378a6e14da29b05358a6a14d229a05338a6614ca29905318a6214c2298052f8a5e14ba297052d8a5a14b2296052b8a56 else (if page<44 then 0x15a82b4c5690ad115a02b3c5670acd15982b2c5650ac915902b1c5630ac515882b0c5610ac115802afc55f0abd15782aec55d0ab915702adc55b0ab515682acc5590ab115602abc5570aad15582aac5550aa915502a9c5530aa515482a8c5510aa115402a7c54f0a9d15382a6c54d0a9915302a5c54b19e3 else 0x162a2c505898b1216222c405878b0e161a2c305858b0a16122c205838b06160a2c105818b0216022c0057f8afe15fa2bf057d8afa15f22be057b8af615ea2bd05798af215e22bc05778aee15da2bb05758aea15d22ba05738ae615ca2b905718ae215c22b8056f8ade15ba2b7056d8ada15b02b5c56b0ad5))) else (if page<48 then (if page<46 then 0x16a82d4c5a90b5116a02d3c5a70b4d16982d2c5a50b4916902d1c5a30b4516882d0c5a10b4116802cfc59f0b3d16782cec59d0b3916702cdc59b0b3516682ccc5990b3116602cbc5970b2d16582cac5950b2916502c9cbd10b26164a2c905918b2216422c8058f8b1e163a2c7058d8b1a16322c6058b8b16 else (if page<47 then 0x17282e4c5c90b90171e2e385c68b8c17162e285c48b88170e2e185c28b8417062e085c08b8016fe2df85be8b7c16f62de85bc8b7816ee2dd85ba8b7416e62dc85b88b7016de2db85b68b6c16d62da85b48b6812aa2d985b28b6416c62d885b08b6016be2d785ae8b5c16b62d685ac8b5833f22d5c5ab0b55 else 0x17a82f4c5e90bd117a02f3c5e70bcd33dc2f305e58bca17922f205e38bc6178a2f105e10bc117802efc5df0bbd17782eec5dd0bb917702edc5db0bb517682ecc5d90bb117602ebc5d70bad17582eac5d50ba917502e9c5d30ba517482e8c5d10ba117402e7c5cf0b9d17382e6c5cd0b9917302e5c5cb0b95)) else (if page<50 then (if page<49 then 0x33be67ec6078c0e181a30306058c0a181230206038c06180a25cc6020c03180430046000bff17fc2ff45fe0bfb17f42fe45fc0bf717ec2fd45fa0bf317e42fc45f80be717de2fb85f6898517d82fac5f50be917d02f985f28be417c62f885f08be017be2f785ee99f217b82f6c5ed0bd917b02f5c5eb0bd5 else 0x189e31386268c4c189631286248c48188e31186228c44188631086208c40187e30f861e8c3c187630e861c8c38186e30d861a8c34186630c86188c30185e30b86168c2c185630a86148c28184e30986128c24184630886108c20183e307860e8c1c1836306860c8c18182e305860a8c14182630486088c10) else (if page<51 then 0x191e32386468c8c191632286448c88190e32186428c84190632086408c8018fe31f863e8c7c18f631e863c8c7818ee31d863a8c7418e631c86388c7018de31b86368c6c18d631a86348c6818ce31986328c6418c631886308c6018be317862e8c5c18b6316862c8c5818ae315862a8c5418a631486288c50 else 0x199c33346660ccb199233206638cc6198a33106618cc21982330065f8cbe197a32f065d8cba197232e065b8cb6196a32d06598cb2196232c06578cae195a32b06558caa195232a06538ca6194a32906518ca21942328064f8c9e193a3270aa48efb1936326864c8c98192e325864a8c94192632486488c90)))))) else (if page<78 then (if page<65 then (if page<58 then (if page<55 then (if page<53 then 0x1a20343c6870d0d1a18342c6850d091a10341c6830d051a08340c6810d011a0033fc67f0cfd19f833e867c8cf819ee33d867a8cf419e633c86788cf019de33b86768cec19d633a86748ce819ce33946720ce319c433846700cdf19bc337466e0cdb19b4336466c0cd719ac335466a0cd319a433446680ccf else (if page<54 then 0x1aa235406a78d4e1a9a35306a58d4a1a9235206a38d461a8a35106a18d421a82350069f8d3e1a7a34f069d8d3a1a7234e069b8d361a6a34d06998d321a6234c06978d2e1a5a34b06958d2a1a5234a06938d251a4834886908d201a3e347868e8d1c1a36346868c8d181a2e345868a8d143404344c6890d11 else 0x1b2236406c78d8e1b1a36306c58d8a1b1236206c38d861b0a36106c18d821b0236006bf8d7e1afa35f06bd8d7a1af235e06bb8d761aea35d06b98d721ae235c06b78d6e1ada35b06b58d6a1ad235a06b38d661aca35906b18d621ac235806af8d5e1aba35706ad8d5a1ab235606ab8d561aaa35506a98d52)) else (if page<56 then 0x1ba237406e78dce1b9a37306e58dca1b9237206e38dc61b8a37106e18dc21b8237006df8dbe1b7a36f06dd8dba1b7236e06db8db61b6a36d06d98db21b6236c06d78dae1b5a36b06d58daa1b5236a06d38da61b4a36906d18da21b4236806cf8d9e1b3a36706cd8d9a1b3236606cb8d961b2a36506c98d92 else (if page<57 then 0x1c2638487088e101c1e38387068e0c1c1638287048e081c0e38187028e041c0638087008e001bfe37f86fe8dfc1bf637e86fc8df81bee37d46fa0df31be437c46f80def1bdc37b46f60deb1bd437a46f40de71bcc37946f20de31bc437846f00dde1bba37706ed8dda1bb237606eb8dd61baa37506e98dd2 else 0x1ca639487288e501c9e39387268e4c1c9639287248e481c8e39187228e441c863d447210e411c8038fc71f0e3d1c7838ec71d0e391c7038dc71b0e351c6838cc7190e311c6038bc7170e2d1c5838ac7150e291c50389c7130e251c48388c7110e211c40387c70f0e1d1c38386c70d0e191c30385c70b0e15))) else (if page<61 then (if page<59 then 0x1d243a441778e901d1e3a387468e8c1d163a287448e881d0c3a147420e831d043a047400e7f1cfc39f473e0e7b1cf439e473c0e771cec39d473a0e731ce439c47380e6f1cdc39b47360e6b1cd4377c7348e681cce39987320e651ea0398c7310e611cc0397c72e8e5c1cb6396872c8e581cae395872a8e54 else (if page<60 then 0x1da43b447680ecf1d9a3b307658eca1d923b207638ec61d8a3b107618ec21d823b0075f8ebe1d7a3af075d8eba1d723ae075b8eb61d6a3ad07598eb21d623ac07579a011d5c3ab47560eab1d543aa47540ea71d4c3a947520ea31d443a847500e9f1d3c3a7474e0e9b1d343a6474c0e971d2c3a5474a0e93 else 0x1e263c487888f101e1e3c387868f0c1e163c287848f081e0e3c187828f041e063c087808f001dfe3bf877e8efc1df43be477c0ef71dec3bd477a0ef31de43bc47780eef1ddc3bb47760eeb1dd43ba47740ee71dcc3b947720ee31dc43b847700edf1dbc3b7476e0edb1db43b6476c0ed71dac3b5476a0ed3)) else (if page<63 then (if page<62 then 0x1eaa3d507a98f4f1e9c3d347a60f4b1e943d247a40f471e8c3d147a20f431e843d047a00f3f1e7c3cf479e0f3b1e74464079c8f381e6e3cd879a8f341e663cc87988f301e5e3cb87968f2c1e563ca87948f281e4e3c987928f241e463c887908f201e3e3c7878e8f1c1e363c6878c8f181e2e3c5878a8f14 else 0x1f2c3e547ca0f931f243e447c80f8f1f1c3e347c60f8b1f143e247c40f871f0c3e147c20f831f043e047c00f7f1efc3df47be0f7b1ef43de47bc0f771eec3dd47ba0f731ee43dc47b80f6f1edc3db47b60f6b1ed43da47b40f671ecc3d947b20f631ec43d847b00f5f1ebc3d747ae0f5b1eb43d647ac0f57) else (if page<64 then 0x1faa3f50cf00fd31fa43f447e80fcf1f9c3f347e60fcb1f943f247e40fc71f8a3f107e18fc21f823f007df8fbe1f7a3ef07dd8fba1f723ee07db8fb61f6a3ed07d98fb21f623ec07d78fae1f5a3eb07d58faa1f523ea07d38fa61f4a3e907d18fa21f423e807cf8f9e1f3a48607ce0f9b1f343e647cc0f97 else 0x2028404c80910112020403c807100d20183f18805900a201240208039006200a40108019002200240007ff8ffe1ffa3ff07fd8ffa1ff23fe07fb8ff61fea3fd07f98ff21fe23fc07f78fee1fda3fb07f58fea1fd23fa07f38fe61fca3f907f18fe21fc23f807ef8fde1fba3f707ed8fda1fb23f607eb8fd6)))) else (if page<71 then (if page<68 then (if page<66 then 0x20ac415482a105320a44144828104f209c412c82510492090411c82310452088410c8211041208040fc81f103d207840ec81d1039207040dc81b1035206840cc8191031206040bc817102d205840ac81510292050409c81310252048408c81110212040407c80f101d2038406c80d10192030405c80b1015 else (if page<67 then 0x212c425484a109321244244848108f211c4234846108b211442248441087210c4214842108321044204840107f20fc41f483e107b20f441e483c107720ec41d483a107320e441c4838106f20dc41b4836106b20d441a4834106720cc4194832106320c44184830105f20bc417482e105b20b4416482c1057 else 0x21ac435486a10d321a4434486810cf219c433486610cb2194432486410c7218c431486210c32184430486010bf217c42f485e10bb217442e485c10b7216c42d485a10b3216442c485810af215c42b485610ab215442a485410a7214c429485210a321444284850109f213c427484e109b2134426484c1097)) else (if page<69 then 0x222a4450889911222224440887910e221a4430885910a221244208839106220a441088191022202440087f90fe21fa43f087d90fa21f243e087b90f621ea43d087990f221e243c087790ee21da43b087590ea21d243a087390e621ca439087190e221c2438086f90de21ba053486e10db21b4436486c10d7 else (if page<70 then 0x22ac45548aa115322a41d5c8a8914f229c45348a6114b229445248a41147228c45148a211432284450089f913e227a44f089d913a227244e089b9136226a44d08999132226244c0897912e225a44b0895912a225244a08939126224a449089191222242448088f911e223a447088d911a2232446088b9116 else 0x232e46588ca9194232646488c7918e231a46308c5918a231246208c39186230a46108c19182230246008bf917e22fa45f08bd917a22f245e08bb917522e845cc8b9117122e045bc8b7116d22d868008b5916a22d245a08b3916622ca45908b1916222c245808af915e22ba45708ad904c22b445648ac1157))) else (if page<74 then (if page<72 then 0x23ae47588ea91d423a647488e891d0239e47388e691cc239647288e491c8238e47188e291c4238647088e091c0237e46f88de91bc237646e88dc91b8236e46d88da91b4236646c88d891b0235e46b88d691ac235646a88d491a8234e46988d291a4234646888d091a0233e46788ce919c233646688cc9198 else (if page<73 then 0x2434486490b9216242a4850909921224224840907920e241a4830905920a241248209039206240a48109019202240248008ff91fe23fa47f08fd91fa23f247e08fb91f623ea47d08f991f223e247c08f791ed23d847ac8f511e923d0479c8f311e523c8478c8f111e123c0477c8ee91dc23b647688ec91d8 else 0x24b4496492c125724ac495492a125324a44944928124f249c4934926124b249449249241247248c4914922124324844904920123f247c48f491e123b247448e491c1237246c48d491a1233246448c4918122f245c48b4916122b245448a49141227244c4894912122324444884910121f243c487490e121b)) else (if page<76 then (if page<75 then 0x25324a6094b9296252a4a4c949129125204a3c947128d25184a2c945128925104a1c943128525084a0c9411281250049fc93f127d24f849ec8f713ff24f449e493c127724ec49d493a127324e449c4938126f24dc49b4936126b24d449a4934126724cc4994932126324c44984930125f24bc497492e125b else 0x25ae4b5896a92d425a64b4896892d0259e4b3896692cc25964b2896492c8258e4b1896292c425864b0896092c015b24afc95f12bd25782d9c95d92ba25724ae095b92b6256a4ad095992b225624ac095792ae255a4ab095592aa25524aa095392a6254a4a9095192a225424a8094f929e253a4a7094d929a) else (if page<77 then 0x262c4c5498a131326244c44988130f261c4c34986130b26144c249841307260c4c14982130326044c0498012ff25fc4bf497e12fb25f44be497c12f725ec4bd497a12f325e44bc497812ef25dc4bb497612eb25d44ba497412e71ea44b9897292e425c64b8897092e025be4b7896e92dc25b64b6896c92d8 else 0x26ac4d549aa135326a44d449a8134f269c4d349a6134b26944d249a41347268c4d149a2134326844d049a0133f267c4cf499e133b26744ce499c1337266c4cd499a133326644cc4998132f265c4cb4996132b26544ca49941327264c4c94992132326444c84990131f263c4c7498e131b26344c6498c1317))))) else (if page<91 then (if page<84 then (if page<81 then (if page<79 then 0x272c4e549ca139327244e449c8138f271c4e349c6138b27144e249c41387270c4e149c2138327044e049c0137f26fc4df49be137b26f44de49bc137726ec4dd49ba137326e44dc49b8136f26dc4db49b6136b26d44da49b4136726cc4d949b2136326c44d849b0135f26bc4d749ae135b26b44d649ac1357 else (if page<80 then 0x27b04f5c9eb13d527a64f489e893d0279e4f389e693cc27964f289e493c8278e4f189e293c427864f089e093c0277e4ef49de13bb27744ee49dc13b7276c4ed49da13b327644ec49d813af275c4eb49d613ab27544ea49d413a7274c4e949d213a327444e849d0139f273c4e749ce139b27344e649cc1397 else 0x282c5054a0a141322a05048a089410281e5038a06940c28165028a049408280e5018a02940428065008a009400032a05480cb0f5627fa4ff09fd93fa27f04fdc9fb13f527e84fcc9f913f127e04fbc9f713ed27d84fac9f513e927d034989f313e527c64f889f093e027be4f789ee93dc27b64f689ec830b)) else (if page<82 then 0x28aa5150a298ce628a45144a28144f289c5134a26144b28945124a241447288c5114a22144328845104a20143f287c50f4a1e143b287450e4a1c1437286c50d4a1a1433286450c4a18142f285c50b4a16142b285450a4a141427284c5094a12142328445084a10141f283c5074a0e141b28345064a0c1417 else (if page<83 then 0x2928524ca4914912920523ca47148d2918522ca4514892910521ca4314852908520ca411481290051fca3f147d28f851eca3d147928f051dca3b147528e851cca39147128e051bca37146d28d851aca35146928d0519ca33146528c8518ca31146128c0517ca2f1a0b28ba5170a2d945a28b25160a2b9456 else 0x29aa5350a6994d129a0533ca6719ea299a5330a6594ca2990531ca6314c52988530ca6114c1298052fca5f14bd297852eca5d14b9297052dca5b14b5296852cca5914b1296052bca5714ad295852aca5514a92950529ca5314a52948528ca5114a12940527ca4f149d2938526ca4d14992930525ca4b1495))) else (if page<87 then (if page<85 then 0x2a2c5454a8a15132a245444a88150f2a1c5434a86150b2a145424a8415072a0c5414a8215032a045400a7f94fe29fa53f0a7d94fa29f253e0a7b94f629ea53d0a7994f229e253c0a7794ee29da53b0a7594ea29d253a0a7394e629ca5390a7194e229c25380a6f94de29ba5370a6d94da29b25360a6b94d6 else (if page<86 then 0x2aa8554caa915512aa0553caa7154d2a98552c0cf875400f60778aa415472a8c5514aa215432a845504aa0153f2a7c3a1ca9e953c2a7454e4a9c15372a6c54d4a9a15332a6454c4a97952e2a5a095ca96152b2a5454a4a9415272a4c5494a9215232a445484a90151f2a3c5474a8e151b2a345464a8c1517 else 0x2b28564cac915912b20563cac7158d2b18562cac515892b10561ccfb95862b0a5610ac195822b025600abf99e52afc55f4abe157b2af455e0abb95762aea55d0ab995722ae255c0ab7956e2ada55b0ab5956a2ad255a0ab395662ac8558cab115612ac0557caaf155d2ab8556caad15592ab0555caab1555)) else (if page<89 then (if page<88 then 0x2ba0573cae715cd2b98572cae515c92b90571cae315c52b88570cae115c12b8056fcadf15bd25284f50ade15bb2b7456e4adc15b72b6c56d4cf695b42b6656c8ad895b02b5e56b8ad695ac33d256acad515a92b50569cad315a52b48568cad115a12b40567cacf159d2b38566cacd15992b30565cacb1595 else 0x2c20583cb07160d2c18582cb0516092c10581cb0316052c08580cb0116012c0057fcaff15fd2bf857ecafd15f92bf057dcafb15f52be857ccaf915f12be057bcaf715ed2bd857acaf515e92bd0579caf315e52bc8578caf115e12bc0577caef15dd2bb8576caed15d92bb0575caeb15d52ba8574cae915d1) else (if page<90 then 0x2c9e5938b26964c2c965928b2496482c8e5918b2296440c48590cb2116412c8058fcb1f163d2c7858ecb1d16392c7058dcb1b16352c6858ccb1916312c6058bcb17162d2c5858acb1516292c50589cb1316252c48588cb1116212c40587cb0f161d2c38586cb0d16192c30585cb0b16152c28584cb091611 else 0x2d1c5a34b46168b2d145a24b4416872d0c5a14b4216832d045a04b40167f2cfc59f4b3e167b2cf459e4b3c16772cec59d4b3a16732ce459c4b38166f2cdc59b4b36166b2cd459a4b34166717865998b3296642cc65988b3096602cbe5978b2e965c2cb65968b2c96582cae5958b2a96542ca65948b289650)))) else (if page<98 then (if page<94 then (if page<92 then 0x2d9e5b38b6696cc2d965b28b6496c82d8e5b18b6296c42d865b08b6096c02d7e5af8b5e96bc2d765ae8b5c96b82d6e5ad8b5a96b42d665ac8b5896b02d5e5ab8b5696ac2d565aa8b5496a82d4c5a94b5216a32d445a84b50169f2d3c5a74b4e169b2d345a64b4c16972d2c5a54b4a16932d245a44b48168f else (if page<93 then 0x2e1e5c38b86970c2e165c28b8497082e0e5c18b8297042e065c08b8097002dfe5bf8b7e96fc2df65be8b7c96f82dee5bd8b7a96f42de65bc8b7896f02dde5bb8b7696ec2dd65ba8b7496e82dce5b98b7296e42dc65b88b7096e02dbe5b78b6e96dc2db65b68b6c96d82dae5b58b6a96d42da65b48b6896d0 else 0x2e9c5d34ba60e142e965d28ba497482e8e5d18ba297442e865d08ba097402e7e5cf8b9e973c2e765ce8b9c97382e6e5cd8b9a97342e665cc8b9897302e5e5cb8b96972c2e565ca8b9497282e4e5c98b9297242e465c88b9097202e3e5c78b8e971c2e365c68b8c97182e2e5c58b8a97142e265c48b889710)) else (if page<96 then (if page<95 then 0x2f1a5e30bc5978a2f125e20bc397862f0a5e10bc197822f025e00bbf977e2efa5df0bbd977a2ef25de0bbb97762eea5dd0bb997722ee25dc0bb7976e2eda5db0bb5976a2ed25da0bb397662eca5d90bb197622ec25d80baf975e2eba5d70bad975a2eb25d60bab97562eaa5d50ba997522ea25d40cf0974f else 0x2f985f2cbe517c92f905f1cbe317c52af25f10be197c22f825f00bdf97be2f7a5ef0bdd97ba2f725ee0bdb97b6277c5ed4bda17b32f645ec4bd817af2f5c5eb4bd617ab2f545ea4bd417a72f4c5e94bd217a32f425e80bcf979e2f3a5e70bcd979a2f325e60bcb97962f2a5e50bc997922f225e40bc7978e) else (if page<97 then 0x30166028c049808300e6018c02980430066008c0098002ffe5ff8bfe97fc2ff65fe8bfc97f82fee5fd8bfa97f42fe65fc8bf897f02fde5fb8bf697ec2fd65fa8bf497e82fce5f98bf297e42fc65f88bf097e02fbe5f78bee97dc2fb65f68bec97d82fae5f58bea97d42fa65f48be897d02f9e5f38be696a7 else 0x30966128c249848308e6118c22984430866108c209840307e60f8c1e983c307660e8c1c9838306e60d8c1a9834306660c8c189830305e60b8c16982c305660a8c149828304e6098c12982430466088c109820303e6078c0e981c30366068c0c9818302e6058c0a981430266048c089810301e6038c06980c))) else (if page<101 then (if page<99 then 0x31166228c449888310e6218c42988431066208c40988030fe61f8c3e987c30f661e8c3c987830ee61d8c3a987430e661c8c38987030de61b8c36986c30d661a8c34986830ce6198c32986430c66188c30986030be6178c2e985c30b66168c2c985830ae6158c2a985430a66148c289850309e6138c26984c else (if page<100 then 0x31966328c6498c8318e6318c6298c431866308c6098c0317e62f8c5e98bc317662e8c5c98b8316e62d8c5a98b4316662c8c5898b0315e62b8c5698ac315662a8c5498a8314e6298c5298a431466288c5098a0313e6278c4e989c31366268c4c9898312e6258c4a989431266248c489890311e6238c46988c else 0x32166428c849908320e6418c82990432066408c80990031fe63f8c7e98fc31f663e8c7c98f831ee63d8c7a98f431e663c8c7898f031de63b8c7698ec31d663a8c7498e831ce6398c7298e431c66388c7098e031be6378c6e98dc31b66368c6c98d831ae6358c6a98d431a66348c6898d0319e6338c6698cc)) else (if page<103 then (if page<102 then 0x32966528ca49948328e6518ca2994432866508ca09940327e64f8c9e993c327664e8c9c9938326e64d8c9a9934326664c8c989930325e64b8c96992c325664a8c949928324e6498c92992432466488c909920323e6478c8e991c32366468c8c9918322e6458c8a991432266448c889910321e6438c86990c else 0x33166628cc49988330e6618cc2998433066608cc0998032fe65f8cbe997c32f665e8cbc997832ee65d8cba997432e665c8cb8997032de65b8cb6996c32d665a8cb4996832ce6598cb2996432c66588cb0996032be6578cae995c32b66568cac995832ae6558caa995432a66548ca89950329e6538ca6994c) else (if page<104 then 0x33966728ce499c8338e6718ce299c433866708ce099c0337e66f8cde99bc337666e8cdc99b8336e66d8cda99b4336666c8cd899b0335e66b8cd699ac335666a8cd499a8334e6698cd299a433466688cd099a0333e6678cce999c33366668ccc9998332e6658cca999433266648cc89990331e6638cc6998c else 0xcee99dc33b66768cec99d833ae6758cea99d433a66748ce899d0339e6738ce699cc))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5696 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5760 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5824 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5888 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5952 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6016 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6080 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6144 : ∀ i : Fin 64, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6208 : ∀ i : Fin 64, wantedMask (6208+i.val)=outRhs (6208+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6272 : ∀ i : Fin 64, wantedMask (6272+i.val)=outRhs (6272+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6336 : ∀ i : Fin 64, wantedMask (6336+i.val)=outRhs (6336+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6400 : ∀ i : Fin 64, wantedMask (6400+i.val)=outRhs (6400+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6464 : ∀ i : Fin 64, wantedMask (6464+i.val)=outRhs (6464+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6528 : ∀ i : Fin 64, wantedMask (6528+i.val)=outRhs (6528+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6592 : ∀ i : Fin 64, wantedMask (6592+i.val)=outRhs (6592+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6656 : ∀ i : Fin 18, wantedMask (6656+i.val)=outRhs (6656+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<6674) : wantedMask i=outRhs i := by
  by_cases hh52 : i<3328
  · by_cases hh26 : i<1664
    · by_cases hh13 : i<832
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
      · by_cases hh19 : i<1216
        · by_cases hh16 : i<1024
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
        · by_cases hh22 : i<1408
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
              · have h := outPg1600 ⟨i-1600,by omega⟩
                rw [show 1600+(i-1600)=i by omega] at h
                exact h
    · by_cases hh39 : i<2496
      · by_cases hh32 : i<2048
        · by_cases hh29 : i<1856
          · by_cases hh27 : i<1728
            · have h := outPg1664 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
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
            · by_cases hh31 : i<1984
              · have h := outPg1920 ⟨i-1920,by omega⟩
                rw [show 1920+(i-1920)=i by omega] at h
                exact h
              · have h := outPg1984 ⟨i-1984,by omega⟩
                rw [show 1984+(i-1984)=i by omega] at h
                exact h
        · by_cases hh35 : i<2240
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
      · by_cases hh45 : i<2880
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
        · by_cases hh48 : i<3072
          · by_cases hh46 : i<2944
            · have h := outPg2880 ⟨i-2880,by omega⟩
              rw [show 2880+(i-2880)=i by omega] at h
              exact h
            · by_cases hh47 : i<3008
              · have h := outPg2944 ⟨i-2944,by omega⟩
                rw [show 2944+(i-2944)=i by omega] at h
                exact h
              · have h := outPg3008 ⟨i-3008,by omega⟩
                rw [show 3008+(i-3008)=i by omega] at h
                exact h
          · by_cases hh50 : i<3200
            · by_cases hh49 : i<3136
              · have h := outPg3072 ⟨i-3072,by omega⟩
                rw [show 3072+(i-3072)=i by omega] at h
                exact h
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
  · by_cases hh78 : i<4992
    · by_cases hh65 : i<4160
      · by_cases hh58 : i<3712
        · by_cases hh55 : i<3520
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
        · by_cases hh61 : i<3904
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
      · by_cases hh71 : i<4544
        · by_cases hh68 : i<4352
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
          · by_cases hh76 : i<4864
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
              · have h := outPg4928 ⟨i-4928,by omega⟩
                rw [show 4928+(i-4928)=i by omega] at h
                exact h
    · by_cases hh91 : i<5824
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
          · by_cases hh89 : i<5696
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
              · have h := outPg5760 ⟨i-5760,by omega⟩
                rw [show 5760+(i-5760)=i by omega] at h
                exact h
      · by_cases hh98 : i<6272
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
        · by_cases hh101 : i<6464
          · by_cases hh99 : i<6336
            · have h := outPg6272 ⟨i-6272,by omega⟩
              rw [show 6272+(i-6272)=i by omega] at h
              exact h
            · by_cases hh100 : i<6400
              · have h := outPg6336 ⟨i-6336,by omega⟩
                rw [show 6336+(i-6336)=i by omega] at h
                exact h
              · have h := outPg6400 ⟨i-6400,by omega⟩
                rw [show 6400+(i-6400)=i by omega] at h
                exact h
          · by_cases hh103 : i<6592
            · by_cases hh102 : i<6528
              · have h := outPg6464 ⟨i-6464,by omega⟩
                rw [show 6464+(i-6464)=i by omega] at h
                exact h
              · have h := outPg6528 ⟨i-6528,by omega⟩
                rw [show 6528+(i-6528)=i by omega] at h
                exact h
            · by_cases hh104 : i<6656
              · have h := outPg6592 ⟨i-6592,by omega⟩
                rw [show 6592+(i-6592)=i by omega] at h
                exact h
              · have h := outPg6656 ⟨i-6656,by omega⟩
                rw [show 6656+(i-6656)=i by omega] at h
                exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<6622, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank58871) j)) : ∀ i<6674, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  exact U25CarryPilot.exactCore
