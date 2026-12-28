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
    let pair : Nat × Nat := if page<105 then (if page<52 then (if page<26 then (if page<13 then (if page<6 then (if page<3 then (if page<1 then (0x3c4041c190403019d2f32a90b0c04442114090332ad01a31806021d1c0804042a05201d0e0403c8041c091005032d0485308801bb20051c0804041f0c0418081d0c040c130201b331a101fc0321204311100807380c03328e0b01f119020411070917101b0f16101907092713032f8501eb04400c307f090107201f0c03019d5b2eab02bb552b4020080501c304191004041c0f140d040401f630e601c0160a09070f0803019d5b30e6018040160a10010e0a0336f21c25030503c520020518031d0704042a03061201020c07031b02a201d920010f040b080336fb18240309050401b502d22f850383121806082f330e070503090f0201b5030903211808080804080b025b33a10401a4040c030306090203ad04030c3d050303b1010703ad0403113805032f8d02b449082f290824080336ee04350305040321140321060336f22d0803041d060335d802063505051702060838080f03071714110330f948496f09010211080301b55b34ed1112130b0d080302bd33d2205b39050407140d0f1124060401d50a0c1a04042d33cf0180220d2506053793010603d5010603d1010603cd010603c9010603c5010603c020020535ad01971c0d04060e070501d729120e051006040a100f050c010e050b050804030d010205020034e801012eef02cb261909081f018d080131be018602010183010131ba1f200908703c070103a938040321050130a303b357201d050133d001801a03010c0401d70a07070c041509012eef02ea40019104022eef03aa080f7a05021001d11b010209040c080101c0201c030905011868601807090305073f01050c0137a401025b200183051305020402040300,615) else (if page<2 then (0x4b3328804082f1808110805049d329c0204272812070630fa2808720204081f10200a07100d04019d31a801e802080707090f090332e002da282c04082f07082ed803ae0c1f10270a10020d07050c0133c618474004023c0102039d300c03240502328c08670303202002021c010234e8251c03140502300103101002020c010233d42001970303380103180103080802020404020133a10204640c050332a77c0460070950070232d357204039050532d3774029040601bd01cf020f10010e070301872f34bb0264071110080501cf140d030531b8297e180406018732ff020832a701e0020701a70a0e0208050435bb01072d33d901e003071b028301ce1210010707080301e007090b040401bd01d71a030501d709110a0441060201d7190b04033e060204872f8503b3231d143c070203d92fcc018d305001840c1108052d329c018d3001cf051c010e11300b0236d7032404282506023484671040392f060333c609073048070a070b0d120e0c0304872f8603b240280504049d2ebc03ee100f21071907210a0201c0300f031e050202a531ab18083d0c2a0c220904318a018040200404318a0180411f1805032eea1b02bb166a402010180902070a022a0a0903090803378a042503041404081d0705032eab028b30027e4f0908100904019d0c40030d03150702018732e718686018070908072e130c0202d131e128125c020830080401c0201807040302b3019f2139040402b301c0201906050336e31c03112702021108022f32ff55018b100807320f03050b00,569) else (0x34e825020431b473381520050432ff506b20051f060303c51b020437241b0a0e0c060301c0201c03040301e11c02041c0e1b010205033a03d61a02010c060201fc030309040204b52ebc1c03a90188050301c11628030332c202e901bd022605032eef02b33d0183201f0603028f2d33c60c0401a10604378a09200304180d04081d0b060301b632f5306e3a0504019f2138030401c020020501c11f1807040301e118060303338d03d8380319010408080231881f1c044557290703019d32b30204081f1018080304021808070f0201872d02a52d32a8045c350803378a010603c0010603bc042510040331863b040801991c0c030c090101c020100304019f2127090f05030c25110709030c0309090101e02f32a5570801910843080201e01008073c05023801022f8503b3241804031d2b08022020020218010230010310100202329601c03f100c050208010233e5091728030185060331c6041721070f79070333e50642030e7706033c01031c01030c01032f8502b301e11e080408070103db2fb103a3105420180702110e050c140b0d070230a40482120e150806021b02bb1601b119100f070330fa01b60c36070901060809030a09080305039b3a080715030507080106010133d973450107071f0702338c02cf0c280d051e08300a260b0404b3328804081f10180811090402bb01e22ef001ac01ae0f190a0816040408560a1016110202a101a9480107100313080233fb01b6014107100f05050900,546))) else (if page<4 then (0x1b434bd0265020c360301230a0236da0107038c182904061e0602019c0b0c2a04075b33ae1b027c0f10230204010902180e020f038507211c050509150902623707071a1a02040121020f0c010201f72f8502b3206001870702319368184057050233fe090e030501a70a0707020f060334b30198020535b219010e040301e0100b0404032d32cf018060220138070201d709100f0533060231863b0410018c050301a01818030433ef0f190f083006025b01f72f8502b301801f192808032f8502b301804020050332b102b121780e0a100f11270a023192743b18040432c51b03cd0214100807191f0a0236da0c44030336e605300f1c050233fb300801c7040301af0848030301e333c620205009112e080301cf210b042005035a33de205137050434a601b730030401c0271803035b019d329b7c040401f83291473f040401b5019d32d8073811060332c701af49030434ab0186020535aa0742030401af1138030402a301af1237040401c03008030401c1300707040336f22d0b04180502018732ff38019f09110e08210903019d5b30e672020c2f1808071a0b032f8502bb01c1030636ff0108061905042c03f12ef02902e302010914020426013a071010031b01db60167a030c113009056001900f091820010f080333b62f091728034620080502bb01af14030602bb01c0031d04054601dd1801c016020807090f0a02318a0180610304318a7b085e18050320401f09080f11110803019f1031030501af11200110050301c10619030502e9019d32d11f110f07030710010e0c02019f1c440303019f300c240c0c050700,593) else (if page<5 then (0x1b718082804022e2d33af01be061427070201f92f8503ea0921050301c10e12030333c6112f0a0707031e08100f081b0204011e110236d70711112e05032d33fb01b7030533fb42025a19050533f9300186013018060301c00120030410570a4f270a0e070334b3774903042d35ae45030401c038020436a05f210707050301c039020401f1070106040301b22317030401c12614041005022d5a33d118630b11073a090336ef11070729050301b501cb318a3e126e1921080301b55b01f72f8502eb0188210704019f22020501b70a200304018e1130030533b1018e30110405018e320f1217050336de24190a12050302ff30f93101970405019f18380304018e322f030401c12e020432f003f63018040432f004b7020504a80f0709040301e32d01f72f850494120507080201c00116220403019901020b370418070301c0011f18040436e3380505120106070204872f8503ea0c38050336f60c142404032d3488716c020a070c0803028e34e80722180304070237820c2c0202050236ff201803030114070102a5328804082f202907022f9002f8041f14240f1a13090101b55b01f72f8502eb018146021209012eef02b35d234f08092208020601900a060107010612210a02328a5d030117010207080201db100e01020304070201c00f020501c30c111f040301c02f1003110501328804018303024001023001022f85028b01ff0a07100b07020801020410020133cd0411076e180202420f050b00,545) else (0x19d30f12030501f08191f062b0b0331d601ea6901af040402a301af30030401da071f0304030702021b050401d6030710080719070332c7600187030432fd28580827050433df01f8020501c01f0811040330fc019008292f050402850804032d050403860d01021906071108090302e9019d32e0091b0c07020107070b0202a301af301a040331a93001873a04042d33f901df12080624070101af302003032d33f901df120e050301c01f19030430fc0190085808070321080101c0011f1807126207024001022d33a901f807213306022d33d901f0080724060220010232a96e0c090402080102042002010c038408020b171e13080236da28020603a024020636fa081904060e1f07012d01f931866f1c042c251c0902019d5b30e672020c2f1808071a0b02318a018008391f1806024330df7a064021060331850185241802021c0401170a02019d5b30e672020c2f180f0a100b02318a018040200f05035c02fd31d9780f19170a0e0903328a0e180e0c171107091b0a01318a01801f2216221a070136de180c0c2c050236e313090314050301bb140c240402000636eb3c0204038c0c350c03100602038c0441060e07060236da250335040303ad0403082d050301c708111c0318060133d160100309062f070236de241a03140916070101c0201c0304039538040612030315080132fe7c04600748060231b8019f181804030189018734c8020606171108033001cf12120c30060201e0130c032d050232fd28580f2005032008781f2814050700,563)))) else (if page<9 then (if page<7 then (0x1cc31b850121806082f080331e23128071820060231865b20083d1b0602318a0180083817050201f92f8502b301804f050331bc02ec2020490128070333d4371803032f8502b30180400f083c0701432d32900a1e37210702328908182f2108103b08012ebb02a728018008100f3005370a0131ef40412536050104872f8602e940412806022fac028c183f18110e321808330b0131b87a060859050201f92f8503b3372a05023293441b12040233ce06084f04035a31952020210f30070333ce010631b87a0640170a060231b86f0b0e1f3109070204872f8602e940040431b837202069013207012ef002cb07071a040c2f090916210911310f01038c0c090329050436f2010603a410020510038c1c09031904062d09012e019d31a93030081878080230b71b02ff4c0601080938090201f730cf018010313706022f853f02fc03053192740c2f04040c0c041804032d33a4028408384f010207180a04030c0c150705032d33b12801c80f190b0419090201cb31a93030206711070231f320700804024331d9021c1f061a0a072b0a0101805b150c030917070236da301d0328050103ad30ce3017100801a0070230a502f160123e0502019d2f8602d3370709212027090332f003e707181805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09030714040b0d05032f8502a20191430c20060234f10807051b05021f01402830050332f003a64107142406032f8502b30180030531b87a064017050331b80180400116050301b7280818040234970807110f050201c11e02042e33e77c0417050401ef010701bd2001b61a0807120e080230a402f10179300724050800,612) else (if page<8 then (0x318601800c1304032ef1029544201807030c0d1c0a0235a9083851040335d5404504080f5c070132f326020c670953070102b343020402db1b3d41040201b632fc20401822060232df02db16422819060202f63d380952050101b42d5a2f338c08403d06510a01338e08085428050202ba33bd145324050236da1804090350060101f72f8502b33848380c07022e2d30fc03b3040531d702eb06043e3806064f090132df1b02af081f0a0708182226104c0d0133a31812025a18040849090132f3041d137b050236da15020433af01fc0c181b4d0c070436de08020536e303090318050236e6090310040336e31309030805022d34a30185080220024808015a2e2d3284141101f807031e17780c022d34aa040183012806022d34b2042054111f070236da0105038c0c020435a60b010c040336da1104031c050235a9083860040331924f10150338060333a34f0c10180502028e33d1019c0211050201b52d33d004019405042d31d101f807113057070401e12d34cc1c09050333d1220278040f060236de010503941d07030336da1c09030436e31804030c050201d70910010806060201b55b33e7600102250b04440a0101e0100807040301d709100b040341070101e133844043210502101002021801030c0c04090403080802021c01030c010304040202349511020240050136e3080403040333d9770d060121060203a4180403113f060131ca2907107005022ebb02a7287c0408100f303c050b00,544) else (0x33fb42027c3008072108022d338b1f20080199100f09090201892d01b3019d32d2171f0f0306081f0201070f0002de062310050a060202e30f0e100b05035b32fb01c0100807120e1308070b0202d219200704130603334001be11290705190b09041009020423050602eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f0080601410501060c040c020d0405060711100503073b1630120102d24010280601050406220a0101b7390203082058680808060107120f0b0201c0300807040230030606040201c0300e030301c038020401f0080601210501038f040c0c06160601050406090c0201c02502180819060101c0201807040201b7291b04040201c0201e030301c038020401e018060111050102d75028060105040612100a014d0e25020502020f03100a02338c048a020f07050407050e0a011001d0100e04061001d01707010504060a0901019d020849040301c020100f0402019f213e030301c0201e030301c030020401e0100e010905012c040802051d04070101b1020e020d053c07020291022e0208050501e102060205051c070230b630024e304f0504081002120c030201de020e020d0504080210260201c601090608030d0f0b1024020206110031c204052801c3050104872eea1c03a9019c05012d30fc02b3423e0193060102bb01cc2f861902b1380705040206041408018b0f01338e080302035478070133d903284c0d670601018701e132f6106c0c0b070202ba33d153080902610701048931e1042d0403048931a6600c2f5c050700,605))) else (if page<11 then (if page<10 then (0x32dc01cf0220040a0907010a290609060516070201c020100f0306060101ac29040803041d070230e6018040201014060204e12fcc0c5f153b410f100506020408070908100903081502019f28082104042d31fd018e11411e010925410a055b32dd4f0a1109041226310a0501c020020501c11f10030432ac3050018404090f0f080330e601c02011040435ad1c7f0908012f010e090301c02011040a05060201c0201f030401c030020501e0100f030204060101e0100f0603050133fe1007110403348707070a040433fe1702062c5b32ff01e00e0208073f090234b37e3a0107071f07025b028d2eef02b3423e40210804028f2eef03b340041d1716080201c0011f18040401c02117070403018e3217220404018e32201801060f020809001e01030e0103060240030102a301c11e19072206013e01030e0103060220030102b201c30c111f050201c0032c03041001e107070907120701300102100102180802021e0103060210030101c02018030401e10e0907050d060101c0200717010e06020180311106080a06013801021801020801023e01031e01030e020803010401011e0102300103101002020e0102380103180103080802030133fe190305074101070800,455) else (0x49d2f9d02ff02040834041c05170b022eea1b02bb166a1f41070330a102bb0180402010060235ab021c29371807060b15040e0c04192603020c050502eb33b5373f0a050632db01913f030707070504180a0134880180570a18170601328a183f0a071102150801019d5a30df58683f060232d301a70a0e0a0730070204872f8503cb3f11170602019f1111200e10060233d0180801a118050332f004aa0d070907060202b301c020180106060201c01724030301e001170102041107012d32eb018e2f3b077f0807050d0f0c01338d03944f1e120e13070201b22c040e050e060201c0201807040301e0180304030e060131bc03ee112c040f06045a03a42d04080705100802318a01804020180c06022ed802b2018038280504318a01804020190503318a0180570a180b060231b84140104628060310570a4f270a0e050b090334a9780a021c172107042d33af01bb250405339e4906018022050501c020020501c11f18030402bf01c3290c07090604018a45181e051306055a03dd07050407060301b70a38030402b301c0020602cf0408165a10080e0220190b04517f050c1106060301b90739030501c01920040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c060131d903ca07210f38060201d7190f03023306025b019d2f8603a32f3f060330e002cb20510f0729070230a102bb01c00f210503019d5a2eac02bb01c0160a1008030199040b21041d060436d70108039101086001900f091f1a0f0f080201c0011f030532dc01c0160a10010e070201af141d1003050302eb3487290c1001020c0802019d5a30e7754b160a10050a09080c00,615)) else (if page<12 then (0x1e00118020405060201e0100f030401e018020501f0080703023c060132d32603486705023488018037071939060101f92f8503b33729050231b80180370c1d050232f701940f0c050c30070136d70711020c020807122f0a0135a30e0119040536d70f0a0f080719280801348701bf02080720060201e1170106051b0602029033cb7c072105052d33a95001a80711100f110f0a02039b043e030301b5019d31e17e38030e070230fe03d249030301a40c28030430df039b2908110503019d31a9724e2e0a060330fe03d24103042d31d6020730a402a301c0030533ef071130040402a301c0012f0805032d3294038d0742050401c031020449724e01070721070101c31c110f040301c038020401c0300807031e060132934030080c0502019d172eef01cf5401981003150d320b032d33a95001a807210f20080333ae297738040433ae2901882718050335ad7e12070920060f080301af12020501c0013003042d33a95001af111001200e0903634f2907050906035b34ab0801c0040401a70e23030501af30020607051c0f081106044e2b0190030501c030020501c1010633c6404510052f0605019f0e2c030534a83501aa030603018027110405180703020c0807070333d47a4a030401b93709030401e70a080605050201c0300f030401f0080703021c060133a7670731040302e833a7600707052c0819090130a102bb01801f10410602318a0180370c142118080800,534) else (0x35af722909040536fb041724040f060102bf01af30200a080d07012f8602b27709404406024330df7a064f110117080301f90c33090107070203040c0b0201c12e0907050a060133ef0f190f191f060234a601af112718050333fe3a020401c0270a030401b70930010e050334a601af1127110718070201f00807030213060235901d04387f0702180f090201b70c1e1e040336fb1b0a1a040807070131b87a06612602050a08000180010131a701d709100c03422b010b470b0103ad02040847050210100202180840030120023e030138082003012d31f11302b4110f121806080a5e0c03400103041c0240203e060308021e030101cb2fa1018801b63a010701970802103002022020020220100202380810030140020e0301083802022018020230100202300103100808030101c0201008070501400103200206030120100f077d04060131b108473f0402201f0202300103100f0202380103180103080701090400442eac038b18370960070161480c0305073507420f0f0b022d33d901d9020510060433bf01f9020601b430e301c101e00e02080741090130fe039013220d3140070133fe10090f040301e010020501e30d0807033e060133fe19020501e010020501e10f0807040301e0100906053c080700,471))))) else (if page<19 then (if page<16 then (if page<14 then (0x33ad32370722154e0506080a0230df03d10408071506033a03d4021a0201090305090135f6018023021d02070206090201c020100f03020c070036c6010134e3010133b0010132bd010104a601010492010136b867020130010124010122010101801d020110010101fc03040e040101e01e01090b050101fc030909040120100f060401040101020b020032dc50301f283f060103860d0102023330070131b80180082f0c1d2e070131f3203737032d060131f3120e78040231f320710726050103c8040f24040103df010403da010403d7010403d2010403cf010403cb01040c02225004040385012120040c06030403050222050133a767070a27050234a601b7280818050201c11e020f0f050201b728080a0e05020187339f3801a70811060336ef1008071108060333a7019102042d33f901df0305339f3801a7030535b129020501c01f020536ef1008071207071f080101af121e120e050330bd02b81e01402841070401af30081107051a070132f11b018301d80807090f0e0d02140808015710033192740c1f10311016080133fe170a0730050201e0130507052b060233ef0f1908071917070230a403e3380710050201c0012e030432f004b7020536ef380709040301c03305070f0a0600,465) else (if page<15 then (0x100c04030101c020100c030501400103019d3382152904032001031002020d0400018060100c03033e070133d1600b120b0502027e6010020d0603018060100c03050302bd60120306028e01801f020a020109080232d16b10086d120603018060100f04040180601c0305018070020601e0100c03030638070134b02403641009020405170a0236e60c241421050103d92d2fd501fc0303011d01ac0c0a0230e3039d2b070a020a070236e6052b030436e6240c14040334b875018b030536da0106038f0c41030436da113c030403982b11030436eb010603ad010603a5010603a00106039d01060398300c0309050202fd31d3018104081a1d110203180b01542b030608030904140901348401bb0b152411060133fd60130903320f070101c0201c03030e060130e11c02d2019f031a1c03040d0a0133fa0920030533fa1a0807051b150702048931e1020604872d31b6045c41060304872d31b604702d060331b47e02611b0c06025b651b1014050335ea01072d358d5b045c0505019f1c41030401c13b020401c01b21030433ad01bb25030501c020020501cf1c02181c050401eb021804140403070334e04d01af2e040401e11b0102040302fb5e020702ae01aa1c0218021a0201090a0201c0201f030401fc0303060402048731e304253741080408090101f72f8503b331300707090f050c0b00,504) else (0x2d31fd019f411e0109670803201e020230010332ac01c03f0a07110603100103020e020f04002d30b51b01fd0180540c10014f0a010180600d060c023f070130ff01f00f0504384c0614090233a16a060e060502018060100e01053c0701018060100e0109060202b770040a01030607020180600d120404018060100f0404018070020601e0100e01050438070103940a2907070121070136e60a290f061b060136d80e30030f050336e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a190717120801423e601f060b0f0a18090201c502191e040335ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a18060b060101c020020501c31d1e030432ce01c01d150c010907022f864503c7041a010306080201e01e010504080601021e021c0102030606090130b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e03012f8502b3018040202b06014001021001020420020102a432a3020208180201318a6120105e0913070140010320010304020e030131c6011a031f0612760802043c02022020020230010310100202300c040d0400,446))) else (if page<17 then (0x1c0300f030301c0350204020a02290a0906023381100183030401c03f03020418060134e7030840301f11070130a20390030710046e060a0e0a0131e1010431c320200185040231ad0c7403020c0a6a030231f920018303032eef03aa087b04032ef002ca2028180713070403bb0a68030301c0201f03020c06011731c2202066200b070131e110019903022eef02ea4003032eef038a020431c320200189040231b10878030202a52dfe03a203043180202071040231db40026f04022eef03aa1b030330a302f32f090c0e6e070201c0201f09040220200185030331cc200f091a6a060301c0201f05040301c03f020501e01f02051a061903020408070131e120018c050401049d2eef03bb131e07031025070504100d000180010104a050020160200202101002027e01031e01030e0240030120043c03010180010320010310010302080202040438030140010210010202200201019e32a9280f051c160a041d0a0108010201bd4101180401201010030140010320010302040c0301329c060841370906012008020204040803012f8502cc02313302018607022020020f0400,419) else (if page<18 then (0x1c10e3003061b0602338b01802011040430df03d10408070c060236eb3c03090705022004020202a5328a480f0504081003090232d001db10120403379c041701020c06012f8603a9043c1236060201d110061830050201e00718032d050202eb308503bf6704032eef02b33d0183172806022f8502bb019f241d17060233af010331d9027b030340010320080202019f300206120e0a18040302060202040408030101ac01821c071107090f0b0618010304100126410807140101bd12111f0905060101bb14111f090311070030a302da40080199050131ef400191030132af010331d94002032eef038a20080189050131e601025b31b902022dfe03ad020c018005012f851a0380081f050231d3250b151b040f7a08010382200b0213050231ad3f017904012f8501bb01af141d2806022f85018201d0112e11210702318a1c03110c03090418780a0130c001c00f280d0506022eea1b01bb01961931280177090131b20117020f082807032eef03aa08137605012eac03ad022b040203ad020c1f6105012eef02ea404604022eef03aa083e4b050101e0100f03023c060101e01f020501f00f03020438060131f008170a070722271f310a012eef03aa085e2b0501500a262604021b0f0869062a060104872f8603a96a27050132ae01801f08194808200801038a10086f0c050301c0300f03021c0601019e2f85038a100189050202be32f3180741710602180a5e030233bd0968180402338110761318100600,548) else (0x33ae06126e040333fb0104019d32e0020432ca010432914f02047032d6020532a93737030334ab0104019d3390020432fa010432a967070920050131bd1b02cd047a0e010908300a0201f00f05051e1906024330b70180403f0a071f080140010310021e030140010310041c03012f8502b36120105e06025b30a302d2081603176038090233fe102018040234e90103400103100103019d339702043381010432910186020408783e090805020206020201c0300b030304041803012fe13001c0030c09180f0910085f1009170f010f0919110f050336f018110e01091507012f8503ea02032eef02f07a03032eef03905a030332a237400302103002022f850104432eac048a030330b801c00197030320200202200103101010030132bd61020c09085a061f0504380c0232bb7010124e1f090137090233946d13601f03150703018060071805132907025b5b02a52ebb02e640290e29081b06180d026e2f8502bb6858050402a13220071701153a20090302a5328604480f090810080233fe21020536ef180f18040302e9019d5b3285091816110803309f01a90f300a0e060330b61801a83f0a0806090f090132dc01af180f0a11060240010320020e030132d05c643e0d0501338b394744040201c00f3003061b0c110800,475)))) else (if page<22 then (if page<20 then (0x36960a3e050c270a0e08030709101d0a090507022d31ba4e01f101af3d0408070203100c0132ac245c5f081a070107100a020c3303020202020608040c3303020406020c040c0a01038c0441060e07060250741c1f030e20100f0a27241c0d0336fc1d020633a40287018c1c0216030912030a0201bb061f1d040301e9019e021b23030913080301e00b0218041405070333af01fc020a14247e031b0102090c0136e339031404030395380402120907070131860180041b221a0522080201c0201c0303060601028e34cc1c0716050313038c0502160204122b0902328f201030061d02051e090231a769772010050201e32d34c7071148060360019b042216210707024028170505180605080101be1d021c010207070201c02018070302140700368f0101018001012ed41c038a5060050104892fd901c91f0c05070f1a19274f0c011b02d1018903031b03d1092004021b02d10199030333ab226d0303020467030330ff01f00f09384f06031b03cc021c040310104003012f8501eb01e01f090306070220010310023e03012001031004020202023c03015b01f730f00180600102250f09021b03d12903032001031008020202060202040438030132ef0408301070060232c51b02ce7c10201030080132ac245b2008194926080133c401032e3380061277050233cd010333ae4f02033398010432911802040612370303019d2f8603ad022b4006023398670203301020110400,535) else (if page<21 then (0x1c1021d1e040336fc010701be0107241d030912050301bd12110f0f0109070101bd061d1e010207070101c0201e030403aa1d030912010504080132f901b221030334e807221807031607000180010131d21603071007080a0802041c027204016001010801020440020128010124010135ad7e0711312206011e01011001013808020104020603013288127103023c0102380802020404020140020215040001872d0187019e2d5b2fce01af490722730c0132ef01020c212010160412140803410e01028e34cc041807160602028e33d1019c020214060236da1c020534e04d01881309050436de1d020536e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c0424070136e4010534d4010503a10105039137020432fc7d033404045e019101f807050c2c070407061b1c040401c30402180414060236e3390301130502039535030404040395380202021206020390281409040436e3010603a5010603a00106039c0106039901060395010603903804060e050234b10e73040725090b0910140b00,415) else (0x329f010631dc037a0201031807000180010103f0600201200102080102024002011030020104a82802012d32cf01f8071110202108014331d9066104024040020278010338082003010180010340010308041c030104c0010201c038070190040202b30836060309107708020180010340010308100202040c10030101ef3801c007110f181108032f85028b01c03f09081009080120180803014001032001030204040301201e02023808020201c03e01050c01870603380103180103020602030101cf111e0117050036e1010603a20106039f01060397010603920106038f1806011130060134a57e070301171d0a08020180350b35040606022d328901e201803607180a1f01210b014331c7018040380606070235901b7e07071a1a07080301804d022f04044001883601051c1e060418600b05018040380601051c07014201b60711012906010e0902754b0d280a050108080232f11b03d21230070713080101804038030401804137030401a907030e2a07060301c03b03011105020180403e0305018078020601c0380601050c10070136f02907050207050e080101a320020532e102c901881e1d1e0109160900,434))) else (if page<24 then (if page<23 then (0x1b90720190602060131b2018040271d011907002f851a02d0091b01a506012f850104432eac038a03032eef02ea202001890501328a01022d31df02022eef01042eac02f043030230a3038a02022505022eef03902303022eef01052eac03ad0204018005012ed702f4407f04013394170a0e1805022eef038a201004022f8501b301c01709220579080131fb1807017105012f8501b301c01739700601308a01c02018031606022f8501ba01b91739016f070133d6126e030101f92f850204028f432eac02f279050201b52eef02f210694806012eef03b3020303ad02043d4305015b5930a302b3423e3e42080102d81318303f050201e32eef5301fa05030e202c040738410d0101e0180703023c0601019d31a9681810301f31080101e0051a030301e0180711040201e01f020501f80703020c3006012eea01ce7c4450012c1a29090133cd1051030232a738312804012eef03b3020302f0435d230401019d2f8603a307700502019d329118106705022eac03a31027040303a310081f40050210081f30040333c637102010050233c511081f310f1907012f85028b43250b370e083f0306080c020f1012060742060330fa5f202021050530b765202003183f0a07180a01018a31d502d2380199050230a303a317086110060131e120018503023288010431db047c030201f7319f38060e70060231df40037a0403401073030301c0201f0302040601329f035d20040231d90c0804030c1f7d020103180c00,547) else (0x34c2087803030851271f040232f70187161a0402590e20030302ea33bc1f310718060234b377221628050132be0e0377392706012ef003a33737040232c40180402707050232ac01b0103f030202210801329118020333ae0612030333b80e6f0302400102082002012f8602b201c10e111f0601348818103060050334ab08701f2a050201ff050d1e12050201a0070a07200a060202be32ce2e10511f32070301f631b2018d020826230708022f85029501804f2604060702021e020134a2202001801018060102bd2f6f2f8502ca081801b108022f85028b01c0013e1117070133ef071f3104025001a807121e20060201872d31bc03a6483818070210010230a402db01c0030335bc03072a040330fe03d2410807050232c401e70a08061006010830481f07120f070132ef01032eef03905a400402083802022f850104432eac048a03032eef03bb4f030320200202201808030101e00f1003021329070201c10e08210402338c03f301160a17060202be2e32cb437a160602019d5a2eac028b01c03f111008022f8602a3101c018b1d2b0907090101804f260a05130602028b01ff03020c110602028b01ff050c01100602081801c00303400103200206030108781f230505010180403f111305024001032004020201bb061a22040301c021020435bf200a18020406010180601f060b3502190800,504)) else (if page<25 then (0x1c0201c03040201c03c02010181050136dd0106039e0106039b1c02011130060134d4350321040136dd0105039f010503920105038f0105038b3c03091805012cd6067a030231b2018d0208291d0a1706090101bd0a160a18050201c007160a170105070102831e1e03040434c9033f02011b03031a090033ac01a702010180010130ff02d20810606706012f31a602a10d0334103308022f33d40370076006012d32cf01f80711014e070130a502d2083f50050201fb0411074805010232cf01f807110e06025a33d77908100741070134af1301870302028e2f32f5306f05025a33864050040233c60e3248081806022f33f10273040332f94d450303180802021337490704020233cf019e030334d8010432d4516e03035b34ce020433e767020433a54f1f030335bf010434e8010433cf0197020433a567070140050120010308023e030101ff030e13040220010308043c03015b30fc02f1423e01053b080101f80106121e0502348101042f33d4019a03032001030810020230a102d843201f190f0702020e020234c2018007030d0502040c30030132d301d8020232f7010430a502d267030332f747205028190600,435) else (0x1c0402023e01031e010302020180030120010201fe0109081305020401020240020134ec043e03015b34ea04033b05010180601f06030835070110300201338f6007050c0c0402060c290b0101ff041e1a26050101fc0309191f21060140010201fe01090833050201fe01020718050301fe01111023050201fc03091821050240200202042002010180401b08040201fe0111072c041c0701081802010180403f06030815070131df403a202006060103f031bf3c18286006020180601f030501806f10060338060233e960220e0403018732bb0180146b09020204300a0230fa01802503183f06040180471820061b06020180403f060318060201807f060308100507014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02040301018040201c030501403e02020180601f03060833070220200202600103201e02023c01031c0402027c01033c01031c0202030102b001c00204018040201e04024331dc020431df40020431bc207d03030180403c0303018060020401c0201c0303200c020e02011b070004b11a0200,407)))))) else (if page<39 then (if page<32 then (if page<29 then (if page<27 then (0x39023084f20031e07000180010134e801032d33ad01fc0c03444c07031c0440030103f0010220010304023e030134d66b0407390501200103040838030120010304100202020e02020808300301038c0b060605202407014001020420020133cd7c010b08301f070136d703221d031e0601028b01c718201113060131ce01bd0a4651121107011010020101cf102003150c06012020040301018061021c03063803080104ac010201c03f1468040230e203ee11074205020180601f060b310602338f6030072a0502038d0242030436d8023f030418060236d7251d0e1105022002021d0400328601022d31db018003012ef102d92018077d06012ef102d50438070503308601e022010d050231a242060810060608700901442eac03a31027163f070101e01c03030638060101e01c03030e050201e01f020501fc0303060830060101f731b7018024040130a403a9085f09150601039d0105039801050394010503900105038d010503883c0311040231b60401830e10050132ae48380a36102f090810040b012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080230a3039f1b0271021c070003af0102202002023c0401801b0400,453) else (if page<28 then (0x19d319101804044040c070235f76001020c1012110709020c0c0132d40180180711102f070201c10e3005050e090701308501f601f1182711070504200a00018001015b33c5086d040335d81e384704031e0240030120010302043c0301200103020838030120010302100202040c020208083003013e022003012d31ab727e0f090731012f01090f290e0234e8437e0a080d23070201ff050c0d20031f070135f7661f1a0605020204020235b2024037031c23031c09014001030208020235ad01840c171907060201ff021606260418070136da22020501091b1d030913070132f10e224e30120e070232ee10317f050c060235ad019d020635ab0201801b200504081109011b01cd01ff0c271d060240010302100202080810030134ab02130d04010180403f090b040a0701328c084f0303202002030132bd6f20044d1f093808020180601f090906290702019d3191018040480810011f090032b201023287010217328501800301338201bd06241a7f06012fa802cd2004170a780701338201be054a7305012f861902b1490710040b080330b201c31d28050a060230c001cf111f05040169080102bb432eac02eb0180050202bb2eef02eb255b42060101e01e01050438060101e01f020501fe0105040830060133ac067d1f040102eb1b021c041f030914090101c03f020501fe0105040810060134b1100f1e0400,512) else (0x1b55b33e7600324100b031b0a0132ac01c708300302021a0801318a6f200305318a018708022f200602318a01800806331f0602432fe001dd4f0a271a150a073f050c030180403f0302040602019d3191018040450318070134eb3f080801b0050334881b023c7f0503018041023c0a0502018040013e040433b301ff21213610300505170a0135f7630c10061d030a11090132e102c908018841050230a102bb01802f18050330e60180063d0419060235af3c473804032d34e347030530060301ef3801c00711101711080230ff02ce1c01a20403019d31910180404205030180403f030401c7041c18030e06020180470830050c0602028a3f0201c40b050232c41c2d02ad28070b1a04082f270a0d0201f72eac028b01804048060335aa01072d34e93f081801a0060435aa1010217f050430a1028b01c003052ed7028b655b040535af010735901d3c403f050435af3c4f3009050334b8757c3f040535b03b450a30050535af010734b07d0207359815019b030634a5047720040601c31c20030605030180403f05040401807f020601c03f020602a601cf300302040603028a6060450308060231d902c90801c20403019d319101804049050335ad010634eb420201bb04042d34e93f08380180060432fa100401dd400711270303040e0901030457110402ed30c0020282040203313f400a042f85028b01c03f040401c1023c030433c9020c5738200a070335aa0838018004052d01885a31aa7501af11270307050909015e0505110301c03f0604040332e15201ff050c313942040107100c0101804304381205020180403f0504090f200800,600))) else (if page<30 then (0x3288043703032eef03bb020432880c0204328c010561082f0303202020030102b1261903050c03140a030c09080803019d309101c046030770070234e70b0769040233862d0b0721481f07010180010340021e0301018001034004020202021c0301018008180301018a01020180010340100202020e0202040c02020808100301133810700402338408470908471907080101da01f00f090137070206210a0002e9019d329118101860070132e002da1017694006012d32bb6f2008491f07030286018060030532ee0838410f10063b080101b5328d01800f401107203909015f30700504030180601f0302043807015b5a328d6309030908130c11301f0a0e0232e6018f0838111f09013709010180601f03020c060201eb01e01f060b050203d92f8502b21b027c1f0908030180601f03050180631c030605030180601f05040401807f020601e01f0302040806020180601f0505050335ad021c7f0901070702018732bb0180124e011e0704060a020180601f03090530070135901b021c7f0908012f09010180601f03060b06020180601f060c05032f8501eb01e01f090906032d2e32a93e01801f0a1f070a071f0b0601022d110101b543319742021c3007032d33e960220e0706020180601f0a080629070132d903fe0f030d06030909260a01018901b532ac4808304e31080232ac0180470830050233ac47060209272107010180400b34031e0601019d319101801828441c070130c0743b141d07180a4c090235f760031c060b12031b200a00,562) else (if page<31 then (0x270414180a66060131c3302047040232b80103432eac03b303032eef02f043030333ae2802032eef0390230303028f31c1180b2d113707022f850104712dfe03bb03032eef02f04b03032eef03900204052b0203328a01042eef03b3020430a402f043030428082f030231e40718050c2d060203b101041028020231f0054a0a040340031518030726070203c40103383b02032540020101b55b30a402d11e321111273f0a010180023e03010180010320043c030101800802020206020204043803010180010320100202020e0202040c0202080830030131d702f21e7a04024331d9025b04022f8503b302032eef01052eac02f04303032eef039023030332b2060203328601042d31db0204329c01052eac03ad0204570502712dfe03bb030332b20e020332860104329c020c0303328a01042eef03b30204329c060204328801050204084f040231ef200a1b0312060304080f200a1b03080a090332b80908460402404002022f850104432eac03ea030330a3039a08482020210700,382) else (0x39e0106039b010603970106038f08060121200601018043350601110601373e02493e0504018040380601050c070132c401804027110a060132c601903030040401c0032d080403603030300107070326090001800101500101044002011801011401010e01014008020108040321019b05022d34a107111020018f07023c010238080202040425030033a74f0d071031060135ba044045040436da0c09030434e04d0190030536e3010603a4010603a00106039d010603990106039501060390080403210502039d0403101120060136d703110403101918080136fe041904060e060130e0038d020c091b130a0c0901338d03ca0711132c060231e75a0394083018060234d80a06110f090f070202cd3e050330050401b70a260a0e050231c2027701051c1d11080301af12020501b70a300707050235aa1237030434c90f053408010605080101c0300807030224070001c03f0307040302ca4302043f03010607018f06010180010102d0182a0678050132fd40080b020c06022ef01902b12821071709080232b801037131b102032eef02f04303032eef039023086f050102f310020d0207086d0801018b01c0182718050427041418096706014302a50915202202090d66210b00,459)))) else (if page<35 then (if page<33 then (0x33b209710303370920510612060107051c170a1e080a500f0a0130c702b30130070184060233ad0704057b050233b80104329b0e7203023384101a25630502309b01bd221c03100d14510e0a0131fe01c828010e090315160a080b0132cf30100183040233977902026f32aa20590605012f31e030100185050232d201042f32a5047c040245328a2065040232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f0302042807000180010103f050020110010208010202400201060207051c2106012020020101fe0118092017060140400202780103380810030104b401020180010340010308040c0301041ad00202041acf02024001020180700e0109170602100102300802020208020132c601c027130505013b1a9602043d1a95043c040235a307070a10050301ff050d0f2f05027032a0043b0408074904140a0230100202300e0202380802023801030801f702051a082707030806020301030c212001270600432ce70180030136e1050a180623060136e1010603a20806012120260700,409) else (if page<34 then (0x100206030133d9018a2e0b04024001031004020236eb042711030429070035b1102001a1040130a102da40030230a302da3010040233ab0104019d3290020431fa07090189040133c4010232d40102019d01032d32a90202329301027132a3020430a3039d020433b4010532970c02040180050131fa10100277050130bb02b81f02380771070101b431c401e70502041607056c0a0133bb010332cf40020330a3038a10030331e037020433ad010532900709200402338407090f29050331ac01c03f03021c0f69080132ec3f0604170f02670801339001c00f210f0366070130bc018801b1030531db019a47030431c401c335030431ab01cf2911040532ec030c0c092004080a1e0a0231c401f1070c1c05022e32cc0110073f060433840e0a161a050a096009013288380401050203190c015f0b0133c6225e030101e15b7131f01008081031070809400d01329010043d093f060101f008020506020703023c06015a33a026182f1029070101cb30a901c0032e303f070201f0080721040201f00f02050609020501f80703021c20060132fa310a1307045819080132fd4071030232911868030201b433c30c04590502019e01052e70329f200403019e2faf02b53f09070c5108022ed4038620072a0a4618080131fa1076030232a302046d040232ec3f050507100103025f13280c00,499) else (0x33cf0870100807073108012d31d701d201f90621060234af020c6407070218080235a307070c0e2f060135a30721012e050135e301032d35b8020301e334de020334860103358c010433d70187020310010335b10104039709020308200202021e0202041c020201b432ee1010018711060236d30c20030101e334d70703021c1f070130e203ee0830040233d41f180303308803ee08102005022d33a901f807051c060335aa08091017180601319c435f0302400102081002015c2d33a90180780a023c080201b632f134480721060333cb04086a061018200f090130ce018f100216093107022d33a901f80721050301f807120f040334d231780e0e0c21070201f80106210f12060234a57e0721040435a307071a170a060202010234af027007091820010e090101803d1229070509070133fb010333cd010333ae4f0203019d2f8603bb1f4005020838020230a303bb4f030333eb4002033010020233ae30500f0402019d32e0020432914f37030334ab010433de4f070908050130e203e7070841050230a402a301af301905022d34a30711101a070529024f080c023492370742040336d70106038d071230040336a03707142e05035001af1206200a070708014330e570503807051b1424120b02400206290400,472))) else (if page<37 then (if page<36 then (0x1f00c030938050101f00c0321040201f00f020401fc03091820050132851f3e02130501019d3290040183040232857502050e0501019d3390020432fa02080b040131fb430c3a07040601349001020187338d02027131e030100183050201cb2ed803ad70040201b430a302f210306b060232cf40200303338f081863040234b20103019d339702033381010332910180060c040271329b020433870501800303319801f20d10080a5107032e2ff503957c0408022c0800018001015c2d34a9018f04022e2d34b103035c018733d703032e3584080187040233a7010302be32f408285f050235b2721d030235d3010334d001035c018734ce030333f6010334b301045d34b1020433d701040377020301b633a54f10040234b3010433cf087e030335aa070903022d35b0020334d8010333fe010331d90187020334dd0182020308010335b1010434a901860108040233a102913058040301e334ce090740050110010308023e030110010308043c030132ac018047183805012ef003bb0a0d1e32060132bb0718030333ef0106018732cf01f80711070731290900,412) else (0x319001a20e103f0505070234a77c07080918180107300a00018001010e02400301100103020838030110010302200202081820030101f00c03211d050101ff0509131d1206013001023e021003010c010101fe0126020818060240010302080803010801f60105021a081808070a013e010201fe01051c2d050236e10106038f0e0121150502301002020e010201fe011e0a2006022f08003390010232d301024332d102024332cf0180030132d83107070907050d59090101f00e010938050101f00f020401fe01091820050132be02087d040231d76b3f030232c2142b0c0401338a010432c901044532c70878082e060031bc3e02019204010180010132bf212e1001030605095b0a0131ba021e7404020c0440030132c21402021001030408380301100103042002020818020231d5047808120514200801400102300102041002010e010132c901800903013c0102301002020c040201022d02002fb30390018f030132d001022d32a5020245328f01802c0400,374)) else (if page<38 then (0x1f00f03020438060132ac0180471831050132e102d10711090404301f1011300c0133b301f00906031e060201f00f03021c050232f37c010e04042d33b101f1020c05040192020b0109050301f00f0306040301f00f05030401ff03020418050201f106080a040301f00f050517050235af7c0f090315060232c502e80202018909081020090135ad7e0f090712060234ba019060030b01020708110a0235ad7e0f030535ad0185080918011f070101f00f03061b050235af7c0f030535ab027c020d0918070301f00f09031503060235aa08187022050301f0030c031f05032d33b101f00f0919060334c90f091801021d070130891b02cf7c010e2807022ef102a138080f21070f29090332f37c010e1018060231ff01f00f031e050333b301f00e01051c060331ff01f30c03061807070201e332d701f00f0a1806070201f00f0c18041906011b01db762b4f0f030621090231ff01f00f0918030617080101811e213f040234a5021b68211706022d01885a32914670070908101a070509130f1f18120301ff030607040401ff030904110f060202e833f60810180811070132f10e224e220e12070201885832f10e224e22110f0e0a0101f730e1019f0838110f092e0a0a012f86028a019f08191f29070235ad023c7f040430e201a404183f05040180430c30040434a50c6f2020030607021c028a01c12e1305040180403f03020408070132840f280742050232e15201ff212136103a080201f731e1091b0420283019090235aa080801b0040335ad023c7f04034330b701a2021c050431907f20081905042f9f01f1651d071e080a080530b85868170a1e1101073f0a03018041023c04030e0901090e0f0a07300900,628) else (0x33c622154004011004020202023c03011008020202060202040438030131c201890f30040130a303bb1f162a050102d231da350505174827080110200202021e0202041c0202081820030101ea01807f0603081f0701039073170301039001031f067a03022fa002ba35030205175f080230a303a3224504024040020201f72eac03da03034a01033392023b03032eac03a3370303019d2f8603ad022b0503019d2f8603bb030402f04b1f0303019d32b810180403180a1503031030020231f201d429020c0c24070235d608300818180a260803018933994003050188339a330d501020070201bb440908101b060234ac350505174817070235a90811100f0818180a260a0434a10811100f0818180a16100b15100e01018001030e161a020e0501018001034004020202020c03011001ec030a03340b070131fb186e0302329301043291183737040235b2081632301e20070233c40104019d32a90204329367020333c6184f0303019d32e0020432ca010433c637300709050101800103400808030134a220204838050301f9328f0302050e031509281f0a06310e0031bb0304080903110c0801900a0131c2310f0189040131f3120e780401018858338e104011500701339f1d1040110f0938300900,466))))) else (if page<45 then (if page<42 then (if page<40 then (0x1c038072e040301b706420826020602319802b8112a070e06040e2a070502072107037501af113106080e1301510a0101b52d31a402a4400a070721010e02410d01018733d0050c310707220610102b0c0133f501fe01050c1016061c280a01018771329b0e2807051c22090101f807020401fe01111020050133019501b709172828083b160a01338b120e11070a5f070202b13f03070406010d1806130505070a100a030302040105020a060a090305040105020a060109560a020711270302050707220903610a01b609033309010707080b020d470f023e01b70a07070907120e1110180a0d01712fb2019501f5030c0c105c04360b00018001014201014001010a010101a50102400102040802014040020201c1370721210502780103380802020404020103df010303da010303d6010303d3010303cf010303cb040333040036d703041e040436d70107038c030919040403ad010536da1e04030436d822021d03090601452d99067a0605012d33eb018d02200e3b07080201804f20090601053208000180010133be02047704012fa002ba3505050e096f080131d70390130f6805012ee902e73f18090712070202b702161812260a56080133ac4f020233c4010333ae010431b7183703022dfe02ea2020040302ea20190730050230a302f04b030330a303902b1f0402019d018831b0030431fa1710101840310700,513) else (if page<41 then (0x34a77c0708090d23070233c060020634881810306920060201f8030413020a02041c01370b0004b1010133b60102338801024332c902024332c70202019d329b02023285018002017132c30408780501338a010433b404080276050101c0380601050c06020801d502081706030908700a0102a73f060b010a65070131a501b13708040332f91b1e0a0710060231b601f80303120d060232f94307090763060101c335060121050201c0380601051c0602019d309b01bd041c21060431b601c3390212050301b706380a040401c03807030402b118040311060601110903019d309b01c03e06050401c03e020601f80601050c050302bb0e3107070310070231b601f51209040431b601f51506010f060231b601f509060c0709070201941c01c0220111080305600a0131b601c03828015f060102b2232005110603070a560a016b01f50a0e03010f0c54090102e70707070310060302cb3f0a0707030603070903101a070707030d070408102b07110607030e520a0101c0380601052b06024201b60711111f01111f0902018701a60f08200a07070a180a0201c03b03011c050301c03f11050204140702019d31e9101a150504101a070e040401a33f070710050302b803152a040501cb38071704043c01071e21070704053f070304090712070201b7182603057a01b71b230a050401b718290601210f070201942601c70b060105020a060f0b03019d31df01330c0910080803019d31e0092a0c0913050a090201c038072808050218200601051201110751360b00,568) else (0x33d473071110050301ff050d0f0f1206012d3286752a018511270307050909015e0e0232f95506570402338c42061f38050271308901a2020c100f30080232f3018308102005023396401918081f060201fe0105041805032d33a50601f9060813070301ff0e0a09040335ad01840415031d060201ff0e0a0c040333ef01021f02011a070231b8220e270307050207222f0b0334a20f31482105032d33a901ff080404348821780e0119060334ba4029101805035c2d33a901807818060434a24048030535a3010633ab01072d33a901f807110504019907070a040433ab01ff020633d801857a080910060334a57e07130e050333cd01831809040301e332cf018078180e0217080234a50185180a1605023485018006731e0c14070232f102047837050335aa1818030333e76007190611060335a307020535a406210f040301ff081a0e040335aa0809130c080a0701400103083802023e010335aa400a3e1127020808015c32c9018606730e031020090236d802041e040335aa2020500a0c1d0702420180360710020f1a080201fe01110d0a19060201fe011117081107070135aa1030481e1d020508012f33a30201960265020c080335901b027c0e050435a4020b0136050201020708021021070235aa4048030436d70106030436d703041e2005025c33c6211f51171e07020404020130a303a317085005024001020802020135a3030411040435a307050c042c01370800,534))) else (if page<43 then (0x1b632cf018601084048070415090b015b33ae22132d37280703010605060709061a06380a002e2d34a20304018733c82020018a050103af01023808020201e107110707021a070180090140010308047c030102a3140d21070772070140010308100202040c700301029c07050c310707056d09013801c0071110170a07043801c007050c2705050710690b013801c705132005050717620a0140010308200202041c600301029f06012e1207071b07090202a6202029060150070134b30f0840040334b3171030194906012f33c60e02304842070101b633c906067b050201b72d33e810560503060240030132f102047818050235ad020183030335aa103048040335ad018104113105010801030210020201f807050c013006012d35a406080b2f060130a502c9050379240124080134ab087028040235aa01062d34b1771030050435aa20204804032d34b17a027c050434b370020435b020203b072106022d35a4060819050201b530bd1302ab0940291018090201fb04080910050208105a06200806025b33cf0f2020292607035b32cf01f807110e02210801080103022002021010020201f80711070a050201f803042101200601368036110b1f0501039803041f0404039807051a040401f807070a070702041d09012d33a901f807181806025b32cf01f80708171107022d33a901f803052f33a90192026407210f12370a00,517) else (if page<44 then (0x38080201018002060301040101019d31de7a3f013906002c01b531f501970840190741090131bf0450280a3e060131f501882848071031070101f80703020c050231d9780d030301f807060b30050133a748071f040233ef07031504035a34c9020633ef0106018732cf01f80711070722080130a102b301800838050234a20e032f4821060201f80703021c050201f807061b040235a3010608040335a307030519050234b37007100403018d01ff080811050202b1180188030435a30106110403339e3111710e050301f80705030401ff03020c040301ff060b0303018831bd1b02ce2c08381808090a0333ab01f8070a0710060234ae106519040301f807050d040332fa01f807080a050301d201ff050c010f060235a307080b0e050201ff030e030d050235a406110709050233d970071f04035a34c90206018732cf01f803065b32cf7a027c07110e02200a0131b80180080633050201e332cf01807b04081a070235aa20204811050301f807050c040335802d0183030501fb04080911050234a24048030401f9020421040318202048040533d401f8071110011f070101f807030e13050201f80711070c1d06015a32fa01f8073005020199071020040233ef071f030301e332cf7a027c07110e110902019d07031e040301ff03110d0f05022e3484018008701018010e110a0132a4200180410f0f050c08010230fd02cc06085719070303f17130cd3c1818103f09380a00,535) else (0x2eef02f001a003010180010132fb40760301328d0271030130a301042eac03ad026104012eef02ea401056050131b001d9070907030c0a4c09017c040202020240030135d52020460b35060101b331ab7202018b103131021c260b0102bb2eef02eb0180040231d702f240392505010401030220020232e102ca20081c0c1007110107071e0d0231b2018d020826050334c903041806050201fc03041d0120060101fc03041e0e1206014c0311110b01020909090101fe011110031a0607016a02140504013c01023e0204030135aa1030410a050401fe0102071820060204872d31b6043d25060301fe011110031d06025b30fd02c92071171b030801023b020031c2102901860401338901022d338702022d33850180030131f3080a0e6e0501019d329002080b1161070101d001fc020141050102ea30c50282011d22391010270a0101807c03030301807e020401fc02012120050131ba081870091816070132ca02022013050131fb18401f0f050101b4019e31d00818395f080709013381067a030232fb40710302019d309101c0490710055b080231e03709180851063a080001800101028f019d31d9420402019d32910a7d040171329b0e2f040202f033101f4005013c010108100202020e300301082020030101ff0c1014140501329b0e67030202f03310570402404008390400,499)))) else (if page<48 then (if page<46 then (0x2043c030103f001020404380301040c02020808300301041c20030130a103a20266040240400202023e023f0400592dd90180030101fe01050408050201fe010c0530050135aa083847040432b301f00e01091b041936090401fe01050418050201fe01050c040301fe0109030401ff0207030401ff05040810050201fe0105130920060132e15201f70811102f48080335aa08384b15050301fe0109080d061d070106080a09061a060101fe010504150a060201fe0111150219060101ff090510040301fe01090f0612060201fe010905130f060201fe01020f130c11070134c901021f02011a033e090031ae01c03e0101820501018001015a329104104005015b31d902c901880339060138010132df02ce0183030e2b0601404002023c010202ea32ee02018b022e040701018001034002023d040034a2202047010203033509012f33ff0184067203030e080235af7c06030401fc0303060830060101e233cd7c0f0b0525070101fc0303011d050201fc03030618050201e233cd7c0113050301fc0309030401ff03060810050201e233cd7c0f0b0a060201fc030c0c0920060101fc03090811050231d17c7c071110172819240a0301fc01020918011f070101fc031113041906012eef028b018523183f060201ff110b05071405070136d701020702191d023c0900348301012f850102432eac04903b0400,509) else (if page<47 then (0xc0c091b07050401fd0f3005020218070201c03f030e040302a426190904042f30ff01c044040501c03f05030501ff030204040402a42619070208060331ac01c03f030502b12619030506051c170a050426019a2619070307100802041e1a18040301fd3f0502110960070132f1401f5e040101c03f060308155b070133b50e020302d3328f100810050233cb01032f6f32af0303019d5a2fdd01f908050202a42619070a15060302a5251905020a100502590a0101f72fb70284040f0904055709012f9f02b13f092705020220280303019d3091180e01b20e110f1109032e338f0818040230f301f92620040501993f050202180f070207050c0e0217071f0a510a011001b0102f06031018080233ae1810085005010e3011010906124e08015d01c0011a24070a0b1b09025d01c0112e09081016080207029d071f19071a0f074a0a01019d30911801c02e1109070331ad01d00a0e040501d0030e030601c02619070307070306180a0231d401c03f030301b40101f62ecf02df290711080201e8030e1007030e4808012f30a25d3004018c67080a09021f031d0a071111070802019d31d1180e200a07091809031f05020a0f070a110e0901470c01061220112a460601019d2fd502023801c003041f021e020711263a100132a7102831040101ff030204083006012ed44302b34828202107010f090703020c0f090810400b0233d0110d0317071a02033b0a0233c93f1113043906020110071108032d07041f090f08030e1f0a27090201ff03020418050201ff03020c10200601019d1630da01981f0b0e110e10071a0c01039a0206010508040408040a020565021440050001803f0200,616) else (0x5c32fc0185730705042d33a901f9030533d801857406040435ab027e051105032d33a901f8070a0710070201990711020e050233cd7c0715040334a77c07070e0c0602328a019d122b060711112609170b0101fb0411030301ff05030911050201a011070a040234b3010501e332cf01860277210116080134cc03190c040201ff110b050714060103880c11030d050201a0070a07070613070135af018912030335af0197020401ff180414040201ff0903150f050234e04b027c071e0e0c08012d32ab335301ff0513095710250b0c0131fa1937091f050234a506780718050333d85101930418050233ef070204019e32a929061f050333d10197071104022f8502b301800e32050334a506780e040434a70183071a040301ff0503190f050203d930d90180030531a831080199040301f90611110e08060134b21001800303104828101807060133ef0711101106410700048a0101338301022d338102022f32ff0202019d3291020231fb010232e61b0180030131b7057b030133ac067a03014302a403043811060204111017030e06022fac02b31020090503020b0109180f0306080301c03f020601df20030204087007010503042d3034018c0c0309030b11080908026e12012ed44202a50f4805023c0e020232fd40080302019d31d10e290b020c076909012ed402e70f410704650701030108151b071a070201fd0f3005040401c03f0302041860400800,528))) else (if page<50 then (if page<49 then (0x46044501df02120c030e07091403090e0232f93d180657050131a937290707092749080101b534a504770402028f33c90e030301e333cf086f040201895a33cf18040335b205135f040203060a09372840070133d90f0810493f06015b34b60864023e060103105f04040202023c030134a30e6f08040202060202040438030135d806185f0937060131d240330233050135ab027b030334a50477030333d018061a0a36060335b2050c101d031d0713100a02020e0202040c0202080802022d33e0450183030506022d35aa0302033006012f33ff018a7503010d2b080103d931d95047040235d80677200402021e0202041c0202081802021010020201ff03020c07050232f330660520050134b2101769040201b630a102db180f3039070201b630a102db275019060233cd0c2f410711081f080101fc03030618050201fc0309081005020389030b06060a060201ff040d0709050201ff030613040301ff031504051b060101ff0c0c0a040234c901020418061a070133d7100659081f06022e33fb081006591116080234d00105018732cf01ff11070719070130850386202048050234cc0c0c0c040235af7d0c120818060133d408380302318a01800806320502318a6f20022f05023384500828122e060234a70c700721050234a7040182030301fb04031e040233ab01ff080217050201b533a97c0183111017410800,513) else (0x1800103200103100404030110100202100e0202180103080802022d328402a708064257070318010308010302060247040033b507090f19100f0a16030d06150d01018060100e010504460800018001012d31f102bc0324293b24080134b9063107440502100102080102042002010f0c0411040131a701cf0809110a46320802200102080102041002016020020270010310100202100802027c01031c01030c0408030133f006021d11050210100202100c020218010308080202180103080103040404030101d127020301e010080403050120010310010308020245040007071a0f1907051d43090144019c100f03061c100f090a01018060100c030306070132d36710402910010e05090101e01008070302440700038a0180020140027e03014004020202027c030140080202020678030140100202020e0202040c0202080870030140200202021e0202041c020208180202101060410400,348)) else (if page<51 then (0x1b03d109200402081802021b02d1019903031b03cc021c0403101002021001030808080301200103100206030120010310040202020204030132cd0180600d0a070601490900018934a8080801a1050132f4180701019105015b3587020233d2010233a701022f33a50180030133a106122a6f050101b530bd02c74061050134c601043395010401b53393020432f41f020409160140040232ef07110e020837070233a1063c1e51050131a50401d10b10123e400801338701e20e22040231a701e00e0a37123f070132f91b2103031b10113f040235c14031030232f91b3203031b10222e0402338c080204339301402130050102db16014021062a07015c34af0a403905023384403703034031060228050101f008020506020703021c06013393014039090f060133964045030201e0180703040612060103020c0701338620403906050132b601e0031c0405018a308d02d0072a10050a03063c0b0232b801af31100f0306013b090201e0100f030204480700018001011001020801020220020104a0180201200102080102021002016020020210100202100808470400,416) else (0x1fc02014b040001f92fae01d61a0f033e160214124a0c000180010101e333d701870302019d31d9503f04025b01b333c6030434aa50221d040235d301032d35a8020333f6010331e17710030232f508780f040233cf06027e040335aa0104038c010433d50277030432fd284f0709050235db01032d35b0020333fe010333cf010432f50187020334dd0182020334bd02730303368237020308010335b101040393010434a9060180030401e3339836010820060110010308021e030110010308041c030130fc02d813483f050234f901032f33d47a030302eb2542200402101002021808020233d1010401e333cf019e030333d413018603035b34ce020433e7671f030335bf010434e801045b34e60204348e010433cf0197020434da3037070110060101b530a302f04b100e01190f090101f801061111050201f80712060a050220010308020e03013680361c0d04012001030804020233e9630c19030c06011b02cc02018c04031b02d10189030331d86b01ff063b072807031b03cc020c2008490700,390))))))) else (if page<78 then (if page<65 then (if page<58 then (if page<55 then (if page<53 then (0x31d501e0100f410116200802601c020210100202700103100c04030170010915031d050517200f090315030f01018060031c03060907022001031002024d0400181b02cc0201b10501181b02d101ae040133fa010233d101022d33cf018003012d31cf01db0c090c06070301db0c090f03017d070102bd010802b510020a02010907022d31cf01e0100c06060301e0100c03030678070132ad1802e5083875060101e7090c0309171c070231fa0201de100216270703031107150309081f0c450a012d31cf4001a01c0606181c090202b510020d0918100c44090102c110020a020141070201e0100c03033e060202850808080403053c080231fa0201de10021606030201de10020d050401e0100c0309050301e0100f030501e01c020601f00c0303063806022d339b0318090c070d080301f1030c15080403050c300a025b33c7030c090c0606030c1124400d0102c4040c020d0405330803090f09020a03041907180a0b023201ae0b070d031009160a02083b0d0132ad181b03cd02300601181b03d1030218038666030230b71b02ea1057050230b71b02fa084f05022d30b51b02cb1f09170a18180d2e0c0132c51b02ce018c02081b070101f00c03091805011802ec019a14040101e01c0303060806012d33ba100183040233fa010433cd027e024c050001800101181b02d1018d22050120010204010202100201602004030101f00c030301701002020c0202030101f00e014b0400,538) else (if page<54 then (0x600103021e020210100202700103100103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e01050478070101f30d0304020801090c1f0203480d016301e007090e0141070201e0100e01053c060231a902af100414050331f801072d31cd01e0100e0a060301e0100e0109050301ed060c0207050301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22090202ab0e0a080f050418200902010e091801051a1111090202a6100e060407050428100a0202af10040b09350340080131cf01e01e060138060333bf140119100f0a070201f00e01054102060233bc06110416100f0901390a01020c090a0f024738080101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e0301200103100878030120010310400202083840030101ad4f032e04010c04200301100103040818030135af7c0609101406016001031010020234e8010333af01fc0f0c295b06031c04020201895b33c6406002021008015b34a70c76011d0f070120010304020e030133cd019f030d04015b34e604070905012001030408084d0400,433) else (0x35c601035b34ed020333d710473f040334b00a0e0a07111807122d0a0303a6010403a30104039e0104039b01040397010403930104180402621805030c020a030333e701800604025406000180010130b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a30467030233f83e2f0302602002021b02d10189030333cd025b0303020457030331d501e0100f4117060330f7019401c20d070a100f0901160b03100103038666091010050104a001020180010320020e0301018001032004020202020c0301018001032008020202060202040408030101d7181003020351070001f00f0302041806010180601f0302040850080003af0102101002020e020180030120010310047c030120010310010302087803012001030240020201bd23100e014006010e022003011001030208180301101002021e0210030120010302040c03012001030208084f0400,348))) else (if page<56 then (0x6022003011c0101080103021010030118074137040201ff05010b0d0a06011801021e020803010401011e0102180802020602020101f80106030401f9020411040333c906087010081001570900349c01022d33f1018003010235ce1a1852050101e333cf01800302028f33d2790422050135cd69020235c838020335e818361c040101f80601111056060001800101080102042002011e01011010020118010233cb0c573804031c04080301060101018219d60209018219d52002085806021e09021c0102180802020404020102550200349e01022d33f502022d33f3020233f302018003010187328101e007090b0441340901038d04030c15050104030c0312050101e134e4110301039801050394010503910105038d0105038804031110050134ef01022e2d30fc03a304045b30fc02f132103e060701359c01022d34f102022f33d4019d0302349901850202349e01042f33f1027e04022f31ff01e007090b044101310a022f319702b10e02070702070f43300c02329401e01f0908032d013f0a02540c00,393) else (if page<57 then (0x20220030118010135af7c0f0c0a050130ff02c9206107180607011c0102319f01fe070833075607031e020403011e01021c04020202025b0300349d01022d349b02022d34990180030131d701be0e2c0711012d080101d001fc020401807c020121050132932807030332932b0418070501349501042f3493067a065a060001800101028f2eef02d33d23050201f82eac02d35a02043f070108021e03010804020202021c030108100202020e0202040c10030160200202348101042f33d47a030302d83842030308180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f040201b533a567030334d001045b34ce020433f6010433d47a1807015906002d2ec50180030132e102c9107821050101f807030e1005012ef01b018801a70f31181020180a0201ff030509070906012f2ec1047c0458060034f2010101800101039a5a020101892e3483100641060230fc02db1006063b42070102ea0c3d03025b30fc02f10110310602180731030302f62d104104010004411f02022eef02b33d43081722570800,405) else (0x11e05020b150a10050a0901270d0134c20103135a020230a402cf1b060a10041d0515260b0118039a4d021d050135ab0d12090803111c24090235ab0e1109081401041701090810021c0f0130e31b6b01e003250830261a0a0130fc02d31868040233950161030201e333ed01035e050235c109373118050134c2010333e76d020234f0066703025a1313030101e50a09073039060231a602a8191f150310120803319902be1811380a17070232eb0e32030435a90f3149040301ff03020408050233de0968060210060135ca67070108090601045a20030335ca6e0c020460060001800101040418030108081003016020025f040001e901fe01050c050201fe0105040810060101fe01050108050301fe010504050a095e08000180010104021e0301040802020206180301181b02d1018d040204100202020e10030131a101fc0318295b06026020020234cc010301f931e1280305090b0703041c0403011c03eb0202018001032001032eea03e7051902025d070035af7c06030301fc03030e10050132ee080877110b025c08002d34ee02012f850102432eac03f003010180010130a302da40084e05012eef02ea20204605012eef01042eac03ad024104012eef02ea40083e050131d940103604012eef1a02e120100f09012c5b0a00,480)))) else (if page<61 then (if page<59 then (0x2e7021c10086906010391590201029d07110709171849080101e01f03020438060201e01f03020c0503019a020b1109050401e01f0306040401e01f05030501ff030204040401e01f06030805031801e00711070a07070331e901e001270404300702018601ff06030f29060231e901e001021c05064101e001020b110908080401e31c0903050f210702030319090305141c080201020b1109080f0a0710400b0131e901e028030602b00e1109040430070302b00e011009040b29013f0a010201fd050705020529023e0a0102ad0c130903080c24080231e901e01f0908012f070301e00f10090b2d060302b00e011009020d070401e01f090b042906030f02a10e030905070208220e030c0231e901e0280831023d070101e01f060338050301ff0603083005030196019a0e1104050b07050196019a0e1107020803080546019a1f090902131a05090201e01f0306083306030603040a0707020404181b023b0d0133ef01045b33ed020433ce1f0140040234c8011030390501338c08180622050231d72e02a40b0604040614200e380c0102a80e1109040430093709011503020401070a260a360a0101e007180c040501e01f0903082d0f07020809070640020831080102d2190503280719070202ca0819052b0710093009011f03020c121e0109082e0a0101a91f060b33112c070132ef0102150e0208072009162a0c0132b101be2317071106021f0302043807030e2809015b33c7180a0202030a0420220b020711070c050711181909021f050c03071f0908010e0a1818080231d01f050408271007035b33ca2304120c180704020b1111071217071209025b319702c80e1138060301a001901f090f19100f0803011e0a0737080a27600900,639) else (if page<60 then (0x34e301023489010234dd010333d4018d020234bd01042f34bb027e04022f34b0082063050233ce1f014033050231d90180020334ba403112040235b1010303a6010303a20103039f0103039b010303970103039301030c02720c04025d34b10c740a0264070031c2019802010386010202ea0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c02020808700301043c0202083802021030400301029d071107091a0201031801023c0d01338e183038040120230e07090109050a260a0101b534a5047720050102021c030135ab027b08040202060202040418030102e9019d329118370502280102020e0202040c0202080810030131c201890f6104001c03ea020134c00102349701022d3495020233e901025b33e70202338f010234af010333d41302025b34dd120180040101e01f020603011107030204087009011802e702316c050133ef01045b33ed011069600600,359) else (0x2bd32fd020301e32b33a408285f0601019d31d93003032e01e033ac28203f0601019d32890f2030050133d70277030233a7010332d451020332fa2b4f10040108020e03010804020202020c030101e333cf0187030233cf050182030232fa2b57030201e32b33d44f04030808020234ab0186020335aa010403940701080401100402020202046904006f2ee50202592ee3018068040001b733d4018c03010180010106021003010c010133d90180020234a90878080905010801020e020803010e0102080802020602020131a101fc01021804021e410f0901670d0001e333d4018d030134e601022d34bd02022d34bb020233e30180020134ab7d060f04012d32ab01ff101117500407660a000180010101e333de4031130501080102041002010e01012d31ab01f00f0a0631331009020801020c0408030104020a0208680402020e0a020c0102080802020404020102650200339e420183030134e801022d34bf02022d34bd018003012d34b640310a0e060135e601022d35bd02022d35bb02640400,389))) else (if page<63 then (if page<62 then (0x338101fc0608064f210406720a000180010132f6204028040135ad01042d35ab027b10050102020c03012eab02f012400f09060135ab027b030332ad18039a4b08050202060202040408710400358a010234e101025b01032f34df02022f34dd020234b30102018901035b34b1020201e30103018833d702022d358b0203018934af0203018833d5020180040101e333ce1079040131c21f0169040130ff01f001132319013f08013591010335b1010433ce10020334b109400302359301045d34b8202039050135ba60020201e333de401920050134a9087803025b34ba71030235a920020432eb0e122049050235c101045d31f102be0940050334b7202031080501018934b17e030233d70a0272040234b1092057040231ff01d808100305074101150a0233cf0878030334b10971030301b732eb40030434ce0f314906027007000180010102040c0301040408030101b333d40240160502020e026f04000180010104020e0301040802020206080301040c0403012d32ab01ff100809170a4602026d0c0033d1010301e333cf08018704010180690200,409) else (0x2d358502022f3583020234ab0102018934a9020203ac31d90180030101b633cf067a040101e333e60701035e060101895a33de20040230fc02ea07011051060131a202a5030418180849080101e3319702b00a020339070233b2010632ab010631cf01f80d1b040332a601fd0c0319200602319702b0260202021c070234a3030309190b11044009015c2d5a33ca0c040527070307380c0134a60a031817090c34080135bf01032d34ba0203018934af0940040235c1010431e82020030231d101f80e1802200f31080133ca020c090d03201d23090130f701f80f0b0c41060233e607014021050134ff0d124107030e100801339520111012050234ff0d12291807050d0f780a0001800101020602770400018001012f358306750805010402060301040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135ad010134ff010134d6010101e301025b01022d34d4020133fc0101018001012e35a2670301349e01032f33f10261040101f72f8501b301cf1118072608010801010401010273020001e134d50201358d01022d358b01800301018934a10303080109022a04080703340e0101b633cf018003023585067a030234b109403106720600,460)) else (if page<64 then (0x3970102039304020119072018040201c020100f040201c02018030301c030020401e0100807030186060001800181020030810180020131d302040539040e280180090001807f020035ad01022d35ab01807e040001800101181b02ff4d040201ff413b03021b02ea10401205021b01bb01b6110f0a100f0a08027d0c0035af01022d35ad0180030133af01fc0d2611050233af028306260c0540070133af01fc0d1244050231a22901fc1f07040237210901338f029c0d262d07030e0c090135d8010435ab027e030232ad181b02ff4e050235a820204304025b31cf01f807110e02203a09022d32f902b707310a0e2b027c0a000384010202ec010202cf0102020202022d35ab02010180050135aa06020876050135aa060218040235aa060a1066050135aa060238040235aa061a20460501024040030101cb04022b03033e110801018119d60205018319d504027c0406017c02027b040001fc0201216005011b02da1010570501181b02ff52040101fc020141040201fc03020401fe01212040050103852d133f040102ff330d103505011b02da20401705011b01b201bf110f0a100f0a0d7a0b000180010101e133ad0f04085c06011c03c9020232e1038b3e030232e1018a01c00f58081008080102020479040035b0010235870180780300,483) else (0x19f1802201805045b32af01b707231707070301c0380205121709060106060301d70a1a0404030703021a040803020c0e021e060633ca04180704021a1a080502d7021e021805021108026701d50209100e1909100e0a0201e11707050c05022eea1b01b2019804062eea1b516a018f10300704010e0a0f0807083008035102bc1d03042f851a02e120040501af121f03052f8501bb01c0031d0505018d0401cb040d05055a01f13f090810060401c00f120f0f0503019d30c101c00f070a10030c090301b101e2020802ca4603071001030b080302ca01090287010901ff010901e70a160a1005050a01b60a20030d050a0803029f38070504180805090902580801d8080305080304082c0d0c030f05050f08071b08080806080c0212200601060b060302b61e122108050302cb0f09180f09180f03060a020b0c2f0703041d040101870a0033e6010133b801012eef02f055030133c707110e02203207012eef039d022604012eef02da400823050101c0300807040201c0010538060121040102cb26190908101a07013f050507110613070101c0201807040201c0201e0111050102d811090f201806022ef002cb2619091806031c010702d81a0f110805052d34da120707090f07020117020f0828060309030418081117070301e9070907080b060101c020100f040201c0201e0109050131be010203a7010203a30102039f0102039b0401860300,524))))) else (if page<71 then (if page<68 then (if page<66 then (0xc140c100309030505090102b30806015e05023e0102202002021e010201c0201e01160502300103101002020e0102380103180103080802020602020101a0040d100f050301b40d1003052f01b1040c010e060301b7010801a70a020702be0505040c040b07030401dc040c010608070302b70718030531de0198110e0a05042d2f2d31ff01e010060531a701e0020702be0a0e030601c1030b020807060331a701e007090b050431a701e0100803050401e0100206328101e702070902040703550401d20a0410040403410a0231a701e010030602be0a0e020b04033e080201c1030b0d09020208070d340b025f019907110406019907070a100f11300802010e0a0f08071907035b34a1030903150c07050a0a280c0201a701092e020f06037501af020f31050401c0032e03045001af110709170a0e08030f01a007420404019107113804040199072103050106120f28050407050c0e021e060501910e0121160a06042d32fb020732a101c00206018801b60207019f0a3003050289010730a901087901c02e020807060301f10703042105020804030d090204251c09020a350505070709011709020f0402b70a040305072c150a022f8501b301c0172805035b32af019f1f3a050402ac07180238050401c00137030401cf1802201807110101870900,487) else (if page<67 then (0x141104080703090703019f241d0305043401ac0c04040719100904018d01d6030709070307031902b12041020c06022d02e3031804040390030e0a030b060201b60d040f0a10060402ca0a1603070e0a07050a0a0709050a0a0202d1121e030402b7071107110504510291100f300503018d0401cb0424050331d0281703071e060301af121f0304180217030409100f08110504281703070717060302ac2237030402d90820030509100f110810060402e120070305308a01c02804030907070302ca20410304100f39030402ca46030711050412200706040308019f102024050402ca49020501d70a1a04040302d90804200c04060402d4042d0303050302b423020b131a050208031a1f05010805021001d010080a07063107090201a71a0906330503038902081a040305070201ac1029081705030a08010a080602080709081a0203090c022002010f0c01020904090a0138010201c03806010523060220200202180102300103101002020801023e010301c03f05042505031e01030e0208030101bd031d0a18050301c0200717011106020b029d07050c140e0a04060c02080e0e0201af181910040422070818090f060332fa29080a0e10080703200b0507030503070801019f1031030501c020020501af18191004041c140c0309040f070302d908300708050501870800,496) else (0x4902b7022d0e050301c038070509130602029e41070e040f060201c0200f0f040401c801f90e01090601090802060204110404050304030e1f030f080107070a1f121e0603210707050b05030185019f07183a050401b201bf1029040401c02018030401e10e0907040301d007021e021d0205080202a937040c0c0703020d090101e010070701053907022d2f2d31ff01d70910070402be0117020f050301e0100906040302bf0a061504040401ec0405030338070201e01906053305020705030a0f020d1908030c09030506020f08111f0a0202aa0e3a080403029e18290e011e0602081c0c030430bf02b1090e19020420080332a101c0271804035b32f901b7390f050301b709310e040301c0013703042f8502d9111819050407090f081105045b32f901c030040501b60a2e020807060301f10a0418040202ac03300f09050301b7093f0315050201f0080703021306025538019e0119050602bc010838019f09100f050501c1010610090603052f8501bb01c303063801a81003073801ab0d0b04190604018d0401c308040d1007030f05230305190f20030401913f0a03050707310307050504060e030407090f1907090f070201c31a020501bd0a160a180503019f1038030401af1120070a050301c0200717040401a101b21224030403050909010e0c02028809100f1905041c080c11130503019f1034100c0a01870700,516))) else (if page<69 then (0x2b4190f052405030a0e0208071106041c0c110c180503019f30020501b718020501cf1811030501c0010633c907210f0405100801061205041e01a20137040502b00106071a1a0717080301b0071831040401cf010701b70107019801a618022f050402c9010602bd3102050f3003070e050402b30141030502c901061001b038030501e901061001c0020601a618022804051001db0d030502fa010602ee010602e501063e010601ff030e0b2a0506300107100f12030601d80a02063801073f0307030606070709040301c033020401b718240507050201b7182a030312061a10040302ca0f11370a05030609060b1e050401c2272103052101fd020903130220051701060c0201cf080a1a04030a0707050704060202b81f1108071f060307180a070f1a050212090130010220200202100102380103180802023e01031e01030602100301029e091e01083906022501ff030e0a06011f2209024201b607120f1a070703029d08081512020902010301210c0201b718260a04040711010f1a07060401b718290601051c070201b001c33c0e130f01870700,410) else (if page<70 then (0x380103080802023e01030e0103060220030102ba0509011829060202ba0503071e230602080d100f2005030117020807081807032d32f901df030501af300205061b0f030502ab1802080a0e020807190707035b31f8087901b73304020906031f0c0101c0300807051d0601070731030205070709190a0102ba1509011127060202a022201c04020c12200a18050201c0350a050c07060201ac019f1f11040401ac01be020f2f050301c0031d031b050301c00f11070404241f010417011807010c10030503042c070232f002070509110703130a130b020804215401a801020b1120070307070c16100101c020020501d7091e010513060101a31e0204040d11030402a718070e040331a701e00e020807060301e00712030402a7150a08060503110c070804300602019f180c14280502050306010f0f0b071e09021a02b106120703021320090302c910111e040302c9010602bd01061001b010210e05032d32fb01c038040402c9070829040432a101df19030401c031020502d9210205073012030501cd01db02060e10019f3b070707070301f107030410050201c03807050c0d060201c807180139050301c901076001980711103806030185019f071804360603019f24020407111335040330b8019f19170404018733c7071f020f060401c10e29071201870600,492) else (0xc141c030903030204090101a7013711031c060202c9102f09070f0602318e0d1a0a0e0a0e0703018d0401bc04120a04100b070a0201980401a403101904060207090f0304020188100001e0070c080442060110100202180103080802021e01030e010306024003015a33951102023e060101e0100807053d060134a30303010809100807083a0b012d34a10714041406040711030d080304113109010711070a0818060202a40b071e12050202aa110601210f30070101cf10190601052b07012d2801c80e010910090619290b0102b6010702af050901211728070101b70a040c040b06030008319902d60208040402c81003050720060201b531d101ff1818050401f709190f0818060231f3018801b61a0807060408070d0b04110603018801b629020f050331e801e10f2116020f07025001a807210f05044f01b0220e12050301b728080a040302b1070831040402b8081021090e060201a80705020a020e2808037901af11100f050402bd1002061f0208071905032001c018070514060301c02b0d030301c0032d03042d32fb02062e2d32f901df0405338701d00205019f29020501c31c110304030c0c092004080703070402a5030701c107073b04042d32f901df03050a0e02080712060401c201077501a91703062d32ca01e0112a07070708022601ca0f071008071b0509022d32f901b7390b0422070120010230102001870400,520)))) else (if page<74 then (if page<72 then (0x1e3028d432ec7080190019f3008041b02d112070302132908032f850107028f432eac01b301c00505432eac2302b61a200604432eac1b0802b6291118080332b101be022117050301bf1001b0102f050402b401071001b01028070907110801321404030a041007011801a83f050507070504090f0b0102c9102f030501a201b20e310e050502c42807030d050301c03802041807080429050434a307070a1021170704029c3f030e100706031f1a0303091504070302e9600301030e0601380707070310010d08012e309902b13311070510080201c020180705050201c0201f030401e018020537040c04080703020c090101d70910030501e007090f040401b1040c040b0335070230881b02cb0f090d1a09180903019101ac142803050f070201bb019609111f020f10010e0a02308d02d70a200405018d01b60a160a10050a080231d52707018d018f21090f070213160c030283111e0f0109050908010801d80808080a050336080a010401ab020208291b0703019f2808210404019f1031030501c00106020b01091820060501c31d10030401e308050f040301c1021d13040401c1022d030501c30429030530f92d031d030d030c080304019b04081c1914070404019f3d10040502d40420030602ec0107029101070401dc040c040b060301d6070d130a150a0306090101c020100f04031907100502050305080201c001060f050418201f060401c030020501e0100f03042c0b05030c0504281007030503020401880900,554) else (if page<73 then (0x201f72f8502d32f0502080840030108043c0301380820030108021e03010804020202021c0301103002022010020238081003014004020202020c0301083802022001030818020210100202300103100808030102b30806011f2018070201c020100807050140010320040401890400328101d10f1004050403090403050741080102b201060401d10b100f050301cf14100c04030198071a030501e0100807040301e010090204050301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e06020233c707050c0e060b050c300b0130a101a301b7093f0502061b0f030401b71a0807031d060202a5071110280503319601e7040d040331c401c02e0a0403019d30a901c02905020807032d32f901c00305018801b60a31040401c50106019f291207072106012d32d901e007090b0422080201a71a0807031f1f070101b7280818040301c0010507060b38040403110d2807031e070101c030080705050201c0300f030401f0080703021c060102ac3f0a080609060202b13f030e0703060702182703020c07050418090101d9080106050913070101ff0a0e0a07032d070231d501b3019f5904032f8501a201b00752071101880800,463) else (0x2d01f00f0901170313080313029d0e0124040f0a2609012101fd02090315200e24090102e002080b040202f7010402f2010402ef010402ea010402e7010402e30c02220401318e01f90e020807200702030c18090318060201e130f602b0080711060202b1070831090e060202bb37020402e3070908040202be1e020407240c030402bd01070289100807040401fc031503090f041908030289180705140503328801cb0806012f060401e130be02e8030501cf29110304080403210405150318090c0806032d31f202b8030e2a0707071f0a0102e30e03021d050107062a030502c91f1907040301cf2e02080205031c080102b82b0c091b050102b8113807051a06011a02b1182711070916080102b20241050902121008010711200a0e050302c9100f190710060202bc1d020401e107111038050301e1030c1504030d28080302d90f1217040302d9210e030430d60a0e021e0a070907090202d9010601e9201803040f060102d90f121e040301ab110722040502d9010601e9010601c52018030402fa0e0907050a060102c0010502b33709200402319802c9270304080403210318060301e130be02e80f020f06037901e702080e180602029107090f191006030e2908030213090f080202d908180810070807080102ca0711101a011d010909032d02df041a01030608040901030c0c0920020a022202018a0b00,511))) else (if page<76 then (if page<75 then (0x1001020420020101c00b10081c050108180201201010030101c020100f040101bb0c2406040240010320010302b13c060510050304020e0301400802020206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101c01b21030201c0201c030201c030020301e0100c030401400103200103100202018d04007e01e0110b0309060201e0100c0303063807010402a606022e0504032b01ff060c0f1502052e0a0102b00c24140402030c090c0c200321080102c5010602c0010602bd010602b8010602b5010602b0300c030905020402a7040109170b05140702180c0101e10311103c050301bb0c020501c007191c040332ad01bb0b1a011b03070201ae0201e01505020111080101c0201c03030e060101c01b020401bb0c1424040d0601019f1c41030401c020020501c11f1c0309050201c0201f030401db21020501e01c03030608060101c020010f010e05070101c020100f040301cf1810080302018c0700018b010031a502a50e02023330070102a6070315021902082d090102bb30070927050101a90e01090714060413029d0e01091803130a26018a0b00,433) else (0x10010302043c03014001021001020220020101c01f110f051d06010818020101fe01091b040240010320010302040c030120080202040408030102e23e020220200202201e0202319601f0080718050230010310100202300103100e020202c30a0e1c12020802080101c020100e01018f060001e015020701053c070101b001e0100f040401b001cf0e21040501b001e01e030501b001f0020601e0100e0105043807014e02b20e0a080f050418200a0102c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060101c007370105010b070130cf02c60e2003100602019f1e2022040301c02002050183019f0d1e161e0604019f1e2a17010906022d02bf043a04051902f3041a010306070201c0201f030401c03e020501e01e01050408060101920401a811071c041f020301070c0101c0031d030d0f0602141d0b080c0502019d30b30201be021b220203090a0202f404030904030803018e0900101002021b02d1092004031c01030c0440030120023e03012001031001030408020202063803014020018d0300,414)) else (if page<77 then (0x40010320020e0301050407200a1a0602030c091b2010060202c03c0309070502400103200402021c03080429050301c708111c030c0601030c090d121c12070201b90720030401c019071906050201e007110f0a10060332fb1106110f1109050a090101c00f3003022306021018020230bc02be12030732fa0a0806020f2007032f8502f3270810050201fb04030d040240010320010301c0201908040202d9211703031001b01028070907070202060202019f3030030304010301ae0201db120f0104070202b81f021e1f050332fa1206020f0f11090502080b0104872f8603a90907050130cf02c60e0f0e03130702328302ec12020705060101bb14111f04032d018101c2200c0e0201090301910b00369801013590010101e0100f03023c060101e0100f05040301e01f020501f00f03020438060101c030050a21050101c0300f03021c060101c0300f030301f0050a09040201c03f020501f00f0302041806014d01df040d0f05040a0e0109160c0102ea32f91b3711050102a70c103003020c030d090101c0201f03020c060130873602c910100b0d1007090a0101c0201f09040201c03f020501e01f0302040806011c040711030301030609010199010e110f030d0901170a0402c91f010a110504221d020109060c0309090202e80b11030502e0100c03030604019008001e0240030120043c018f0400,509) else (0x2d70217071f050302d007021e021d0205080101c02018070302019407001b02cc020c04031b02d1092004021b02d119030310010301f00f03020310060202b8050a100840060120010310023e03012001031004020202023c030102ee050a1008053b07011b02cc022c04031b02d1290303200103100802020206020204043803015b34a40c0c041808030609020504072003020427080132cd40020220200202018731fa020301f72eac038a03032f851a02f0030330100202019d31e037030333ab0104019d3290070920050101f0030c091b050301f30c0907141d1f070140010310021e030101f00f03060734060240010310041c030101ff090310251b060132c503020c102f06022fd81b4f01fd020903090c20130b02400103019d31f62a0303100103019d32970908040233c90718180404018901b532fa11090f19070331c401c02e0a0705020206020202a430200303040418030131ef0103433196400302103002022f85038a0203202002022001031010020202a40f05042c0f090310090102bc010701d009100f04042f8502e3100305071910080201c03f0505080f0f01910800,424)))))) else (if page<91 then (if page<84 then (if page<81 then (if page<79 then (0x241d0201091201090801029f08160801090828080202a7050901070801112008080b0101c0201e010504060102b70318071105030f02ab041404060b032d09020705160601110f1e080201b70c1d180403100f1907030607070202cb2817032104030196080060010108010204400201103002012801012401011e01011001013808020140010304020603013c0102380802020404020102c4093309040202c841020302dd010402d9010402d4010402d1010402cd010402c83804030401400103080202019504000402a90205070a020202420a0102a4180d030402bc0409030839060102ad130c030402b02503080435060102bc010602b9010602b4010602b1010602ad18040311300601030c190308040d280801142501fb04020f27020503230b0102a10303152905040402c70904031904061e090102b8142904060915070102b937020502cb040218040c0414080102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e10060102a1030c190309042b080201bb14200d0309060101c020020501cf111c030306060102cd1721030302d52018070501940600,424) else (if page<80 then (0x2bd10080729050202cd1b1d030202a8071110190701170802018b01c02602171110070801400103200206030134a6041844040201bb061f011e0502018b0201c03d070406021109024001032004020201b101a0070119390204080131d708100c1b1f060201b90720030401c019071906050202d7021e11040430d60117021e0a070905020a0101bb061f1f03010199070001e0180703023c060101e01807030301e01d0211040202bf020407030e060201e01f020501f80703020c30060101d71018110729060102be37040606040c070202ae37041404030402a4021e1d05050e08090201c0201f030204019807002001020801020240020110300201380820030140041c030103c00102081010030133b518080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806040201c020150603010197070002ba010602b7010602b2010602af010602aa010602a71806011105020703040a0a0402040e300a010105041806011108280901050901060901082908024201b607031e1a07070302aa35020502c3040216060111070201c0380601050c10070102ca0106051c01110a04060c060a0d01071101060a380901960800,456) else (0x2a33c0205029e241d020109180701221d030608110203019a090001f80703021348060101895a33d7030333d4031047040131d101f807050c050302b0010601a907070a0e4106011808020233d001045b33ce1f030302b70718030333ce0916030334bf010433e801045b33e6020402a616020402ab11070140050120010308023e030120010308043c030102b0030407290502338e010332fe10180302338e0612030231f302b007071811060220010308010301b53393020402af1801100402020e020202cb09070303040c020202ab28020402af010602a81d07080430060102ad180403112b060101fb0403152005022f8502cb07111314060201ff0305280828060130fe02cb0304110c212208014001020820020102b007070a0e23060201f807051d200502021e02012702ab180719070a170801029d071107091718070210010232ef07090f072908070232fb01b60a1f1101070710090101c03f0302040f060101c01f1907030d060102af28020602c4081904060e0b070131ef400202083802022f85038a0203202002022018020202a8021e1d0a0e03080801338e18290701990500,424))) else (if page<82 then (0x2a53c03030e100601432eac03ad02019c05006d01fe020301fc020160040120010201fc031111040201fc030c0c0a05020401020240020131e801e103041e033d070133ec01045b33ea04033b050110010202af1c020930050133ec07112a040131cd0401fb04111f0826080101b001bb20030201e01e010917050201e01e01110f24060101fe01091b040301020f0211050301fe01180c1d23060101b001c01d22040101fc03041e1f21060140010201fc030918210502040102022002010818020102de0e0511040101b90719071906060120200202201c02023e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a52040301fc0309084b05033c01031c0402023c01031c0202030101fc03090830050201b001c0201e0402019f5d020301b001e0020401c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c02011130060102b2024101041d060102b7010602b2010602ae010602aa010602a73c02010918019a0700,400) else (if page<83 then (0x1ff0504152022060102ea2102023e0220030102041c03014001030208180301018b01c03f050408110701400103021002020808100301019d329002130d050120200202021e02030102cf031d031b01019f070001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe01050408300601232001de01051a06040216200b0101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440030101fc030c0c093f060102f0010220010304023e030133e8040739040101fc0303250402200103040838030101fc030c0c18050220010304100202020e0202080830030102b11c0308042c06010303220311050202b41c030809270601019c040709110b0c2408014001020420020101f90309020c0c04290802100102030c0918031d0310080102c3101904060e060202a4301d0309070601202004030160019c03211d041b070260019c0328280d060201bb06200304018101c11d03160503070102b23c020104180602029d071110170a0e0a08020202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a83c03030915060102a83c03030e10019c0700,451) else (0x1302a4020308040e1112130a0102bc0c041904060e070102b8050307170a130d080102b00c0305070c10190c090101c0012f0107070602010e09181908060301c0310701060506013b10029c07070a380702030a0101b7092718040301c030020501df110807030201a4070035b752020120023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c020208083003012f850104432eac02ea0303202020030140021e03014004020202021c030140100202020e0202040c1001a1040001e01f03020408300701018b01c31c2003060602018b01c03f06031806014f3c01c30319051b11080204111017030e060201d6019107050c270507030703021c1703020c080202ce0c10090305080707090302d2070a07071905020a0902018b01c1023c0404018b01c31c20090503018b01c33c03060503018b01c03f030501c0011f1f05050401c03f020603060718080302040803018b01ff060308050201c11e200505071007014e01fd3f05130502018b01c31c2011050304070928030e070901a009001e0240030102f0010220010302043c0301200103020838030102a20d130b35050120010302100202040c0202080830030101e00502170128019f0700,461)))) else (if page<87 then (if page<85 then (0x40010210010202080201300e020238010308080202380103080602030101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a7040406041e06020a05050401180207200901070302020406041e0e120a0102b1170118090f11070102ba0e0118061a09070102a3030e1028050302b30a022e040434a30e01050616180807090201b70930030401b70a2f0b040301a6070034fb01015001010801020440020102bc09040330050120010201f00c020301f8040320040101ff110709171c060118010114010101f8010611311206010e010102b00d23100c0501400102380102040802013c0102380802020404020102bf010302b445020202c03d020302cd010402c8010402bd010402b8380403040140010308020201a5040002ad030c030402ad0804031805030804030d08030425080102bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c1801a40900,365) else (if page<86 then (0x2ba010402ab09020308200202021e0202041c020201ff03021318050231c401b7111704025a30a402cb0708171120080102a80c0c030302bc080403211b060101af0104083002022e029d071110050333ba029d071107091718080133b301024001020810020102b007070a0707022008020804030d0b041107022f8a02c02808090f060101990721030302b0010632ab01f807071a21060202c9010501b7031c0303029d07020f100f0603080403180412060202b106050231050301e132f2041e0e04080a0802020e0201291001ec030d170409100406090c0132cd01036f31e04003020838020230100202019d31e0020402ac370203019d329007090805012e308d02c91f04032e32cc1804020b06030f0c1804190502029d0711101711060231c401b60a1f1205032d32aa028011270a0707080101f00f03020736060240010310020603014001031004020201c001300703040601072d01f00f0504012d0e0301a90b0001f0080703023c060101f0080721040201f00f020501f80703021c200601019907091604020c1010090101c0300f03020401a807001001020801020240020120200201380810030140010308040c01a70400,441) else (0xe01010304090b04100c07013c01023719920205391991020836050201ff0418052b0502301002020c04020132b301f0010d010918070401f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101ff090304022f060101f00c020401f9030321040201f00f020401fc03091820050102a40a030f2015060102a1030a033405021001ec03030109072d080202b30a1710101006011a02b1112e050408040801339001026f32a302020187328d020201f72eac039d03022f851a0383030233b20103019d32970c0201ac050002b0070302024906015b34aa10030234aa010402b7010402a4070903025b01042d34b0020308010334b10104018901b532fa030402be010840040110010308023e030110010308043c030101e5020809073006012d32ab01f801062106020191071011040201ff03020c040301ff060b10040201fd07130e040201f807140d04020f04029d071f050331d101f807110e022f070131d101f80721012e060102b007071107042d07012e30c1028a0228050234e301032d34b8020333e0010310010334b1010402be09202001a90500,427))) else (if page<89 then (if page<88 then (0x105040503060a0e080206080a0f0820060101f00f0504191f060101f00f03061b0502030309090c0c03070202b0010732b301f00e010919060301ff05040118050301f00f090316021d07017601f0060903061f070201f00f0a1806050201f00f0c1804190601030c0903090c0c1408010503050410080f07020c09070c0805030c091305030c11070132ef0f050718040c0d08010303090309150603030c0903090c140702030c09030414110c080101a601c027180302040702018b01c03f06030801b007000e0240030110010302083803011001030220020208182003013001023e010301ff111015021006010c0101010501050c01092609090101ff050108040301fe010504053a060240010302080803013e0102301002020e02020101f00f091906190101af080001f00e010938050101f00e0121040201f00f020401fe01091820050133ab0103019d3290040f04016f32c30c030101c03e0105040801ae07006f32d202010c0440030101fc03031504024e0201fc0104140602100103040838030101a90315031028060101f00f03061823060110010304200202081820030140010230010201ff030618230502041001ad0300,441) else (0x501050c070320070201fe01061c021d060201fe01051c0719060201f901050107110d16080201fe0105012a1107070101c40408090c200507010204020232a701fd02060635010408014c0401fb030b0a2d030801400102080201b7030003b1010101f503070e33050101f806011130050101ff081029040101f8060121040201f807020401fe0111102005010801f60105020a080d1b0801b60b004201014001012501f8070315072707010a0101380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002be041d02010901b2070002c950020110023e030102023c03011008020202060202040438030110200202021e0202041c02020818200301103010030140020e030102020c03010201fd020403053302010a0a01019d31e0020431ca30070904010206080301020408092703020104060a0101c03e0105040501b1070001f00f03020438060101f10608050537060101f00f03021c05025b32b301f1020c050402aa010732b301f1020b0109060301f00f0306040301f00f020501f10e05030401ff03020418050201f00f050517050201f00f0309150502050103040103100e2001b00a00,440)) else (if page<90 then (0x1f80703021c0502319902b106081905022d2f2d31cf01f807060431d101072501f8010611050301f80705030401ff03020c040301e10106070a050331d101f8070a0710060201f80711030d0502042501f8030601e1010601c9010601c1010601a90702055b31cf01f8010611060402b007070a0e050330bf010802b007110305019907070a07070220080101f807050c11050202b0071110011f060102b007110707041e070101f807031e031d060102b0071f0202021c070101f80703022b050202b007030411050301f107070c05050301f807140418050202b70302021805030f04029d07110e11070202b00705021a0f060201e331cf01f807180a0e070202a5071f04020b110701328801c206030513200601b8090006024003012501f9060502013a0701080103021030030102a4021303022501f8030411042d070132ab01f8071110050201f906051309050202b0010631d101f807110e02210701080103022002021010020201f80705130a050201ff050c100120060102130a061d0501329601b10721040302b007120f0f12060102a60e0901210f060101fb04030e27050201ff05011b1d05020204110d0403020418061a050232ab01ff070a07050401ff11010609050301e404180504170a0701083802023e0208030101fe0105011b200701b70800,490) else (0x1ff05040810200601010501030e0a061a080102070505041107011101be0a0004023e0301380101020e300301021e2003013c010201ff09180b04050140020201bd040001fc0303060830060101fc0303090c050201fc03030e0729060101fc03030618050201fc0309030401ff03060810050201fc030c0c040301ff030e07040301fc03140409050201ff040d0b0520060101fc030319040301ff0301180c19060102a40b010b050b0218080101fc03180414050201fc0318090f1106011401eb0a0a0d03110c080130bf02b102031306071c0201bc0a00338301012f85010201f72eac0390030102024003010401030220020201fc03110b0620060102f520080e04013c01023e020403010402020101fc03040d111f060201fc01022107190101bb08005001fc02014105014e0201fc01040d32070101f903031e2305016d01fc03030301fc0201212005012d01f00f020205011703130a015101f90802160a06080f090101f9060a1719050201ce02110e02170707014302a4020111070b07034f02b5070810021e0201ba09003c0101020e300301021e0202101020030103030903020418170801380802010401b902002501f8070302020139080101f80703020c050201f807060b30050101f107050c040401a907020601ac04070a07072201b80800,487))))) else (if page<98 then (if page<94 then (if page<92 then (0x100206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c504007e01e0100c030306070101e0010f01070705070101e0100807030201c4070002023c0301020602020404380301020e0202040c02020808300301021e0202041c020208180202101020030101ff03011d040201ff040d030301fc03090810050201fc030315091b060101fb04031e040201fb041110040201a007011704035b31cf01f906110504042501ff03062c01f808090e0217070131cd01ff040d0b0b15070101ff0301180c050201fc0311130414060101ff0c1c080c050131cd0401f80304121e070231d101f80708171108070101f50a161a0601c10600038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c02021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe010908102001be0700,408) else (if page<93 then (0x8021e030110010308041c030101ff030510180501101002021808020233d01f020302b70718030333e801045b33e6070110050120010308020e030120010308040c03011b02cc020c200502081802021b02d11903031010020202ec09180303100103080808030120010310020603012001031004020202020401c9040001f008020506020703021c060101e018050211050101e0180703020c060101e0100f03020401c8070001f8060130040110010208010202200201200102080102021002011e01030e02080301100404030110100202100e020218010308080202180103080602030101e01002043201c607210208060101c7090001b001e0100e01050401c608001001020801020420020120010208010204100201181b02d1290c050110100202100802021c01030c0408030101e00711030201e0100807040120020601c50400,325) else (0x206020204040801d1040001f00f0302041806016b01e01f0302040801d008000e0220030110010302081803011e0210030120010302040c03012001030208080301021e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c04200301100103040818030101ff030910140501101002021c0410030101fc030309150f060120010304020e03012001030408020202a103180d03080601041c020210100202100103040c04030101f0030c09040401f00f05040118060220010310020201cd0400181b02cc02310501181b02d12e040101f00c03041d050101f00c030918050101e01c0303060801cc070020010204010202100201101004030101f00c030301101002020c0103020202030101f00e020201fc020101cb04002d34a8020301e333ce10030234aa010402b7070903025b01042d34b0020332fe010308010302be010820040110021e01c90400,351))) else (if page<96 then (if page<95 then (0x818080301200206030120040202020204030133d018020302a40711070101d9060001f807030e1005015201ff050c010f060101e1030301110c0401d8080006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d703002d33f3020101f806010e13050101f8060111100501040f0c0404015b33ca1c04040301d60700080102042002011e0101101002011c040803010601011c010218080202040402010201d5020002b0010502a504031110050102a20d11020b050102b11805060401349c01022d33f1020234c6010333ef01035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c0301100802020206020204041803011b02d1091010050103a0010220020e03012004020202020c03011c02f1020220080801d10400,335) else (0x34a40d01020b050134e601025b01032d34bd02025b01032d34bb020201e333e10202338901022d358b020334b101032d029132fa030302be010302ba010302b7010302b3010302af010302ab0c0201e4040002021c0301020602020404180301020e0202040c020208081001e104001c02ea020131c219020101ff030204081001e0070002041c03010208020204041803010390010202100202040c0202080810030101f8060111070501021e0201df040001fe0105040810060131cb01ff0501080d0601de080004021e030104100202020e100301041c04030120020201dd040001fc03030e1005010102030408020e0201dc090031a901022f85010201892eef0202432eac02f00301020220030118010101fc030c0c0a05011c01021e020403011e01021c040202020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c1001d90400,354)) else (if page<97 then (0x1ff010101fc010101f7028d0200029001010288010102840289020002020401f90400020404030102060201f7040004020603010404020108020201f5040035b501013589010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f3020002020c03010206020204040801f1040002040c0301020802020404080301020e0201ef040004020e0301040c04030110020201ed040008020e03010804020202020c03015b34aa02032d34a8020301e333ce02030808020234aa010402b7070108040110020603011004020202020401e9040006021003010c01010801020e020803010e010208080202060201e70300080102041002010e01010801020c040803010c010208080202040402010201e5020002a6080b01e40400,301) else (0x1eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284028d0200,278)))) else (if page<101 then (if page<99 then (0x1bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d0010101cc010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001d5010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f002a90200,280) else (if page<100 then (0x1910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c002d10200,280) else (0x1900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a0101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c01010197010101940101018f038d020001a8010101a40101019c01010197010101930389020001930101018f010101870381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d010101990101019502fb0200,279))) else (if page<103 then (if page<102 then (0x5601015203cb02006701016401016001015c01015701015303c902006901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194039d0200,235) else (0x2603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501012e03ef02004301013f01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005101014901014501014101013e03df02005301014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015303d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015903cb0200,218)) else (if page<104 then (0x2b35c902002d01b602015901012b35c702002b359d02002b359b0200029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d102000396010101b301014301011533bb02001533a502002d33a302002b32f702002d32c902002b2ff10200152df702001804e7020002a701022d712f8504cb04003504ca02002f01012701012301011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012903f70200,258) else (0x2b37ab02002b36ff02002b36fd02002d36fb02002d36d102002d01012b36cf02005b01012d36cd0200018701015901012b36a30200018701012b36a102002b35f702002b35f50200018d35f202005935c90200,83)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515).symm
def seedValue (i : Nat) : Nat := bankIn (if i<6674 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<6674, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨1129,0xdeb6ea76439d112508742000f907403841b00c906082f81760b8050027c13809804401c40c20370180080030011,54,0x912997b2f1e3c10887910c29646724ce419c612224b5ca65967b07423fcc47c0a5600e8106c388827601426258c259866016e023c35704690b0e65040068ffe167c67a8cf699f833f6680077584d90df429085eb982b34106830cff19fa33ec67c0d089285⟩,
⟨6674,0x6b233a21ce08804001f20e807083601920b8044021c0a003a0180080022008,16,0x2ce635b483191b31aec34c81de0091083609d8050800d33f067eccfb19f0⟩,
⟨57,0x37ac24a10e84001f20e807083601920c105d82e016c0b104f827013009004401c40c2011,74,0xb01cb0fe23bcc3888a7514ac3fcc01c827a012234c86e116731c8e679c2be8e1a1c3a36f834d828f015802d019800b731da6258c2b99043214612cc26184a30926120d09030d08d23e48cfd0a4233ec28d8cf819e900f41be8cc48375139e4c6c98d0b3e188e3100d018eeb0ef630785eb8106001a3ff8cf519ed33f067ecd001a08342233f426c9285⟩,
⟨1129,0x6ea82000f907083241700b604f027013009004381c40c204101d00c0030011,40,0x12220e84782007411da46bc01980c4017a6830c25986333fc6254c4999fa09002908cfb06e6146c67c004786ae0da067a42c385b80b72003498d19ea33da67e0cfd9a0034101dec60f04d9⟩,
⟨5747,0x69b816c09c04c014008203801b00c0040011,6,0x24599fa33d267d851b0a3a⟩,
⟨57,0x1bd612508742000f907403841b00c906082ec1700b6058827013009004401c40c2011,31,0x615cc2500aa34241b40cf4848b33f467d80d71673061a17c4234803909b266241ba800d1ffc273c59f19ed33f067ecd001a0834221dec5eb9285⟩,
⟨1129,0xda708742000f907903a01c20d806683241820a9,18,0xce4951e32f848209119218236a45f4bf791af2e4e55c098d13532aac41f07ff1285⟩,
⟨57,0x43a10007c83a01c20d806082d815209c,57,0x90f0742059047c0711312c6198c32809802a434c82349a0c305667f8cfd19f6146c67c02f886ae33d216e034d99e808c200e483e07252ae000347ff09cf167c49d8aa8954f1edc55d098d19ea33da67e0cfd9a0034106844ab90eeb0ef63af4a070bd72ae64d4caab1285⟩,
⟨1829,0x4cc21d08003e41d00d805f02ec16e0a9,14,0xcac156a20b060a083b8a1414422ae8b13917c2ae0657c7ff1285⟩,
⟨5406,0x3755a6dce803c01900b604f02601200610208080010005,19,0x9e404e984b314c616030401bf1e7e32b4cfd9a00341016e426c846133d067a47b7131a⟩,
⟨634,0x21d08003e41d00e106c0304152036,77,0x146625224aa8ce9993d32363ed8a53983504f4350814782c00168615cc2518ed320e09cc01300911a6411a467e951e09b2683018685f102021184cf3982b33fc16e4cf419fa0da467a4cfb0a3614743f1c1ba800d1ffc273c98d99f833f66800d04077b281c30787b71a112ae455d098d13531db800e43928eeb1d7a31006238bd72ae65a6893b15512a9e5558ab81285⟩,
⟨6674,0xd3767441f20e807083601820bc04f027413009003881a00c205002080e806e03000c0044010005,21,0x16ac1e9067484bb19c631da529cb6f984c0e2e00cc37306d00b7016e498d99ea33da1dec60f0a42⟩,
⟨6674,0x37540f907803a01c20d806403041780b604f027413009003081040740370180044014005,21,0x279013a612cc5318580c1004fcd09151e061e67e03bd8f3f197632b4cfd9a00341006b87b7131a⟩,
⟨1491,0x1baa07c83c01d00e106c03201820bc05b027813a098048018408203a01b80c0014005,32,0xba61bd429f98d430d20114c2b98550dcc182009f83110da067a42ba85b833d01184d090cbb195a67a8cf699f833f66800d04077b183c3db898d01ae⟩,
⟨6674,0x1ac708003f41f20e106603241820bb058828013a090,11,0x4a44a3312aa33a664f4c8d8fb6294e60d47e3969a⟩,
⟨6675,0x37520fc03e81c80e206c03081700a004101f00e0060020,6,0x60a989312e61c5438d8c1e⟩,
⟨53,0x6c028010405a02000c8044014005,2,0x1868035⟩,
⟨57,0x10e84001f20e807083601820a9,64,0x8c200d42dc99e812021b4036909240dcc24bcd098d481aa03fb0d090d3d1a6411a42e99a0c30563e48cff19fa33ec06b8521027a1db800e4392877b1dd63af4cf699f533f067ecd000f6e34106844ab9140e2ae055d01ba800d1ffc273c98d931a26a62cf8b4d12762aa2553c6238c4017ae55ccaab1285⟩,
⟨634,0x6601b00b70548280132087,3,0x47c08849078⟩,
⟨1129,0x1a6ece8e5d82200900388124074030010007c014005,4,0x660c3c2680461⟩,
⟨207,0x10e84001f20e806c0304152060,80,0x25544a50b8116f82f1c487c911948a235446d490417fd20f8213c6568469019e1b403c48a7d32f665c4c88184e33906718d089a0d323c6560ca00f6f2cac68207c2956a1d9239c876319fa33ec67c023099e90b7016e4cfd8eca1d90050047315702ae8657c1ba800d139e4d4c59f169a188e28eccf517e722f8589c93b15512a9e09e8ab596342fd000e46200bd72ae655587ff1285⟩,
⟨125,0x37af9ba04f027013009003881840820370180080014005,7,0x11844a2807d309c616cc4c0c1e⟩,
⟨1829,0x37ae21d08003e41d00d806082a4138071,47,0x6820d00070a33f6671865696762ad45598b2c182822d601f4cf819e90690020cab8195f06ea00344e78c47147667a8bf3917c2c4e49d8aa8954f0ef6033c13d156b2c685fa001c8c401ffc2f5cab993532aac6138c4c1285⟩,
⟨1802,0x37ae21d08003e41d00d806082a413e09c,36,0x338c1c28b3b156a2cb060a08b5957032be273c6238a3b22f8589c93b15512a9e1dec067827a2ad658d0bf4003918803ff85eb957331303db8392957426344d4caab1285⟩,
⟨3773,0x1a6ecdd046022009e04e026012006102480e80700370180080014005,5,0x33b02b20418cf501b1⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨1802,0x1bd710e84001f20e806c030415209c,68,0x2dc61c34ad6977a2e045be08ed121f24466640cbd99d2336065c48d611b5339067187aa119c20f8213c6568ebd32b055a87c8982b33f467d80d881ae0e1467e0cfd9a001edc3dbc392985b309c2398aba0375001a273c98d0b3e24ec5544aa797e7148428ec3bd80cf04f455acb1a17e8007231007ff0bd72ae64d4caab1285⟩,
⟨123,0x21d08003e41d00d806082a413e09c,49,0x19fa33ec1c10cf806ae33d21a6ccf4046132b001ecab51566305045ac37d157432be0dd400689cf26364c6859f0c47147667a8bf3917c2c4e49d8aa8954f0ef6033c13d156b2c685fa001c8c401ffc2f5cab993532aac68443851285⟩,
⟨1796,0x358f9a204e026012005002080e0060020,3,0x118424599e8⟩,
⟨167,0xd3767441e00e004f027013009003901c40c204902080e806e02000f8044014005,16,0xa721bd433118d430d2018cc2b98550aba182009f80a7061e290865d86e6⟩,
⟨167,0x69bb3740f0070027813809804801c80e206102481040740370180080014005,19,0x18c30403110676065c2dc0461014e1b40cf487041976290808319ea183c67e8cfb01ae⟩,
⟨123,0x10e84001f20e806c030415209c,80,0xe365b8c52b15ad1fe62558b8117261b645de87a691da243e488ccc8197b33a466c0cb891ac221e6720ce30f042fde43f88ce15682acc41f065680a732b06830ab519fe1f2260accfd19f6035c01eccfc19fb183c68007b71a0834221c28aba195f06ea00344e7931b26342cf862397e7148428ecb1392762aa2553c3bd80cf04f455acb1a17e8007231007ff0bd72ae64d4caab1285⟩,
⟨167,0x3757a6dcd1099c43a10007c83a01b00c805f02f01640a904e82601200710308104060011,34,0xb53949d2b185960699910221fc02447f6857d04ec32b45ac828f061a04fc08081b50b72657c1ba800d1ffc58d05210a3b0ef66138c2d98983422307826c9285⟩,
⟨167,0x6eac43a10007c83a01b00c806082a40e2011,55,0x5b8ca4e99d21e9034ccce30976006c0c3cb6f8cec195c67e038c80c20dcc1b4005384d906ea273c59f169a188e5f9c521162724ec5544aa7877b035c6138c7781b130b66844a44007b26a6003413d156b2c683100aab0ffe14765fa001c8c1e019e2f5cab99285⟩,
⟨1802,0x37af9bacbb89282000f907403601900bc05b82c41520a6050027813a098048018406e005,33,0x1303275c1a08ce392080a723e9cb3899fb0dea391c1968c9f195a1b98309828f027e0404368015b0aea16e0cf40fc72ae067a8521077b035c2f5cc2d986e⟩,
⟨167,0x1bab10e84001f20e806c03201820a9,47,0xcc18784cf195a67e036819fb0b7268000a08f6f014e1184385157406ea273c59f169a24ec5544aa797e722f81dec06781ae309c06c4c2d9a11291001ec9a9800d04f455acb1a0c4017ae55587ff0a3b2fd000e4ab99285⟩,
⟨1829,0x21d08003e41e00e807003601920be05e02dc1640b1054828013a090,28,0x251a4eb89551702241048888ed121f332065eccb89568323c6560ca0110f33906718ce510fe2f72559883e157032be45f07ff1285⟩,
⟨1802,0x37afa6ecdd09282000f907403601900bc05b82c41520a6050027813a09804801c40c204901d00dc014005,11,0x1b402dc8469027e06c4385185b309c273c3bd8bd7⟩,
⟨3773,0xda7668813009003881a00c204902080c0014005,15,0xc284bb0957314c63b0c2c030d0c1004fc23085b933d04c6860f0cbb⟩,
⟨866,0x37adba9da76c8b643a6d0db04442000f907803a01b00c805f02dc1640a904381c40d006102080f8070030010007c02200a,26,0x1ee8e1607f615f4185036212b025d84ab871231da6258c52986930986128c24984833f467d860f0cbb061e32b4cfd9a00⟩,
⟨866,0x6f5b753b4ed916c874db9d10db04001f20f007403601900be05b82c815208703881a00c204101f00e8070030010007c02200a,12,0x11da0240062827606c40c3c00699f8197632b4cfd9a00⟩,
⟨57,0x8742000f907403601820a9,71,0x1d5829f98d430d20180c2b98550622182009f85750b7011841b106e60da067a475e870a197632b4cfc19fb34183078d000f3f1f2467f87b71a08014e1c94cfd19f6035c522003d877b019e09e8ab5962722f82908cf5163414765f9cbf400391880311c5eb95732d342cf893b131a2636553caa89353139e55580068ffe06ea657caba1285⟩,
⟨123,0x7002000d806082f01700a90500264128040,6,0x9381381177453785eb9285⟩,
⟨123,0x8003e41d00d806082a4132040,23,0x44348f3920820f04010cf385bb2fce500c03d862d325e654ccb516bb2a4a4ed4b3d19c5007255c05eb9285⟩,
⟨167,0x10007c83a01b00c10548240080021,23,0x59b4764127b0f8a1ec4aa7955110ea21d85dd14de0f8e1f2c473196a2d7659e8ce280392ae02f5c03d9285⟩,
⟨207,0x2000f907403841b00c105482800c0040,17,0x127b2cda553caa88ea217745378cb519a32d7659e8ce280392ae051305eb9285⟩,
⟨866,0xd3787e01f20f50708304152087,12,0x195c078c7b791a234006834cfd99f91f1e67e0aba000d⟩,
⟨132,0xdeb892c3900fc07803a01c20d805d82d815c0ac05482601200870300158060020,7,0xd2483e008406de1900b1a000d⟩,
⟨132,0xce8892c3f01c807c83dc1ea0e807203841b00c105b02c4152098048021c0c0020,22,0xbd997942ff26820d0880840d0221d81b108e62ae85b7cbd28640289867e8cfb19f0139e5544aa78e09⟩,
⟨841,0x358e24b08003e41d00d806082c4152086,8,0xd0249c080c10002ae01900a261285⟩,
⟨132,0x4001f20e807083601820b105482400c0040,25,0x6812c9a21d8042036206922398cbc17b92cec5e94b3d19c5007255c0320144c00f6029ccfd19f633e053a40678bd7⟩,
⟨167,0x1a807c83dc1e40e807202c01520a4,6,0xaa317f429ec4978ab81285⟩,
⟨132,0x8003e41d00e106c0304152040,14,0x420eea26a6029ca92967a2cec5ee4b4199c52ae0654c01c8bd7⟩,
⟨207,0x4961c00d004001c00c105d82e0130090,6,0x984867f0cfa5378320144c⟩,
⟨123,0x4001f20e806c0304152040,34,0x5e0130929525328a52981032ce59bcab517f124f249ec93800cf010801ec5eb994732d45aec9a995512a9e029ca92967a2cec5ee4b4199c52ae0654c01c9285⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨132,0x8003e41d00e106c0304152060,43,0x1e2438692cf2fee67b48398ea220066518bfd97f824105934b2e156a2c88496c55a0aad2c6828ec76719a32dbe5e944e7931a26a631386238c4000f6029ca92967a2cec5ee4b4199c52ae0654c01c9285⟩,
⟨841,0x8003e41d00e106c0304152099,39,0x67e051b19e933f61c34cf41a003020679c7b70f6f2fe81ea48020ed324b649648a31574325e5b7c4e7931a26a63138620007b014e5494b3d16762f725a0cce2957032a600e40421285⟩,
⟨1802,0x2000f907403841b00c105d02d8152087,46,0xa6412d62a3c41f083b9073065a1c34904181022fa6510b3697f1146421d893c927b10ee49c047315742dbe273caa8954f188e31003bd8349010801ec9a980a72a4a59d8bdc968332a600341b1167a2ae0671401c9285⟩,
⟨1829,0x1babce808701f80e105e02ec1580a004a02400c20410180080032005,21,0x4030da40f606cd1452051e02b0981185b309c1c641001a1133ce04042f8830d08c267a0cf48086⟩,
⟨122,0x668849421c05e02ec1580a004f825012007103080c0040005,8,0x28a44c0803d06fa010c2cf823099e8⟩,
⟨2392,0x1a6ecd102d81380980400140082030010007c022008,5,0x2b72ce61a702f885b9⟩,
⟨3804,0x3755a6dce807e02000f907803841b40d405c02d813c0980480184082005,13,0x17942cbe67e8a8f19f60ef60c3423099e8010c16e4cf49a08⟩,
⟨3804,0x1baace807e02000f907803841b40d405c02d813c0980480184082005,3,0x6b851d0edc⟩,
⟨122,0x69bb3a024a10e04001f80f907803841a80bc05d82e016c0ac05002601280900308104060005,19,0x3b70a2c930212b01b4803d04d9183c3db8392830d08c216e4cf419e9338a4c683bd8086⟩,
⟨1829,0xd6383fc1f20f707903901c20d405f02ec14009f,7,0x52c8bca17f62fe65ed8c0814cb⟩,
⟨1829,0x34da21c07e03e41ee0f207803a01c80e106a02f81780bb05602a41480a004f82601280900438184082037,34,0x7f60083033a4c08656945f20f83c10bca120833f66830bd9917d340067f8bfc8f6e34101c343929570139e029cca9931b263467a8776077b010c0034cfd19f6⟩,
⟨2392,0xdd5eb1c1f80f907b83c81c80d405e02ec1620a004f025012006102080dc040005,14,0x98282002f285fd8bf886d02f6c6040373070d0e32273c7760a42⟩,
⟨59,0x10007c83a01c20d806082d8152087,69,0x3b04c8018065d807d020c385865685d31e7e05a4723907c065a3c10bca120833f66830bd9917d34003e48cff17f91edc68204ac072533f467d851b19f000f42cf8385008606c40034aba193b2dbe5aec9da97a5139e553c98d931a189c311c62019ea1dd81dec1a4808400f64d4c05395252cf459d8bdc9683338a55c0ca98039⟩,
⟨122,0xcf03841b60be05d828013e096,3,0x4ef0a64145f⟩,
⟨59,0x8003e41d00e106c030416c0a9,65,0x184b04ec619426c80c1011e3db800106de0dbe093c368007a0d5c0cb434d92080be24c1480798102a8c16e0cf4166d2cd45fccc96127032861180cf3900320043ffc8001004007655d0b6f96bb276a273c98d931a188e3100cf50eec0ef60d24042007b26a6029ca92967a2cec5ee4b4199c52ae0654c01c9285⟩,
⟨59,0x4001f20e807083601820a9,25,0x1077144241588be100332c82ae8ab5003b1dd60210b160c4700f6029ca92967a2cec5ee4b4199c52ae0654c01c9285⟩,
⟨57,0x2000f907403601820a9,43,0x1c34bfb8788260a5fc4bfd927b26fa5934b2e16592ad42ab4cf5163414765f9cbf4003b1880313803d931a2a9e55449a989cf014e5e949da95252d765b7cb3b17b92cf45a0cce29953325e00e4ab81285⟩,
⟨59,0x1a6e12583601820ba05882a4132088,10,0x822193110ec49c047310172aa2553ccf69285⟩,
⟨123,0x12584001f20d806082ec1520a0,9,0x158a32de65accb5068129bc55c0320144c⟩,
⟨132,0x1a6e12583a41b00c105d02c4152099,2,0x1d923c⟩,
⟨167,0x10007c83601820a9050026410e040,14,0x9d890f41774414c89510782ae0021003d8bd72ff05654ac98039⟩,
⟨123,0x8003e41c20d806082a4132040,13,0x10122032029c042007b280655c0cf697f82b2a564c01c8bd7⟩,
⟨132,0x2000e607203601820ba05c02c4152078,9,0x19fa1f6467d8bf899c710ee49c04731285⟩,
⟨591,0x26612584001e00e607203601820b805882a4130078,29,0x37309c1380d088f6b2ff267e8cfb030d33e01f10a3385b42d46021000684612ff4405cad2131a2a9e55449a989cf33da0de4bfc144c⟩,
⟨841,0x8942000f907303901b00b8,5,0x167f3050609cbf899c7⟩,
⟨591,0x8003e41b00c105882a4130040,43,0x32b403f19fb1ed66844d0019fa1f545678cfb0bc633e0003423097fa2c6828ec3e2067d0cfe5a8c80b95a42634093c042154f2aa24d4c4e78fc72ae055d0ac119ed06f25fe0aca959300721900a260bd7⟩,
⟨866,0x22408003841b00c105c02c0140040,6,0x5de0ea2334a51307750bd7⟩,
⟨123,0x4001f20e106c0304152040,57,0x8f0c8c09d82348cad09846138cfd8f6b1b646844d0019fa1d883ea8acf030d33ec5fe8a3b94782f9c1184cf8131a16765184a7405ba29d24d1ca4714b40f960d88af5000c049e01ec775144c0c802f5c7e395742b0467b41bc97f8326e65b0cd283492b2a564c01c9570⟩,
⟨866,0x10007c83841b00c105882a4132061,31,0x56747d0925327500770cf4901b002067c0c270caf33ec6844cfd0f711edc3d887698fc72ae055d0ac10c4000f65fe898d13532b26565401c9285⟩,
⟨866,0x8003e41c20d806082c4152099,14,0xb3397b52f9c5e9092a925b2c683b381b11570189c310003d9285⟩,
⟨1491,0x22810e06782000f9070836017c0bc05d82e01580a004f8274120087,9,0x167f2f3253209d693b522c44c08a2919c5⟩,
⟨130,0x9282000f907903c01d20e106c02f81780bb05b02b01520a004c0240082030,43,0x11a436805b80b723dac09f99fa195a67d8cf801bf0ba60208c2d984e001a67ecd08900334003ea8bf9159c2b3a56787e3958206f267a8cf697f832860d24ab80b3e2ff44c68ac995950ef63b38b1a1285⟩,
⟨130,0x12504001f20f007483841b00be05e02ec16c0ac05482981480a004c0240082030,48,0x1a4234c84b58cbb183c3dacbfc99fa33ec5bdc61f197128a456ccce312b327584e94a2215aa2cfe4e2cb338c9c305a58acc149828304e5ed4be717a401043b38b1a0fc71e805608ac61980330a66c41a495702ff44c68ac99595⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨1802,0xdd5e74045021c0f006d833c10007c83901c20d806082f81780bb05c02dc1580a60500260120087030010406000a,28,0x1b6409d8758008f0e1a0c3434e165c2c9a1b3823085d3221645ac37d05b933d006c43e399e92c4e0034c27185b342228ec7670c4e⟩,
⟨1491,0x66e845021c0cf04001f20e106c02f81780bb05c02b0140098048021c082021,4,0xba61e243c419ea⟩,
⟨1829,0x6eac4ce2310fe07b03c010007c83dc1e00e907203841b40d805e02e016e0b205602901400800300104060020,17,0xb711cca3f7c75e0a562b544ed07fa070d27165970b26981a1f406440d088a3b⟩,
⟨1829,0xdd5899c4621f808003e41e00e907083681b00be05e02dc1640ac05482901400800300104060020,15,0x4438bd410fe2cfe1c94ac619a533620d24aca95932ae065908019285⟩,
⟨1802,0x10007c83c81c20d806082c4152060,51,0x3af0be617ca28823a8839289491ed667e8cfb19f00e1428ec7670379334a5fe8b1380822a7654504e78c4e2ae83ea898d1964338a174c801959d2fe456701b10c40188c311c0420fc72a9e4d4c03d9943069267b4bfc15952b2600e4ab81285⟩,
⟨1829,0x668823811807082701300900308104040005,8,0x1741ab870d04610d38301ccf41285⟩,
⟨2392,0xdebed3f5399a4078038419009c04c02400c20410180080014005,10,0x7b5808333f432b4cfb19f033d21c94c2d9868⟩,
⟨3804,0x1babce803f813c0980308104078030,5,0x5f10dbe16e436919e9⟩,
⟨1491,0x8003e41e40e106c03041620a9,79,0x25c07b58d7633f467d8cf80edc16b24b9c7f697cc2ea65a7ca2094592c9a4eb44ac0c212bac3fd09c5910b221e4240b2e181a1442285055d0eeb0e14174c00699fb3422400ccb21a001f545fc8ace159d2b3c3d00ac1037933d467b4bfc1943331666d41a499e12aa25fe898d162701040d886200c46188e553ca9d951426a6273c627007b2ae80210aca9593007255c07e39285⟩,
⟨130,0x4001f20e106c03041620a9,51,0x5b0cae994ae2ee03af075c0eeb157445ac51893ac274a400ccb214442716599cc149828304e5ed4be717a40ba6589c04103621880311862380842a9e54eca8a155126a6273c7e3957433406694cda99d906925654ac980392ae0313803d9285⟩,
⟨866,0x4620d805802a4140099,5,0x112920066560c9a1285⟩,
⟨1491,0x46010007c83a41b00a9,6,0xb3397b52f9c5e90ace9570⟩,
⟨1802,0x8c41c20d806082c0152099,2,0x1b11403⟩,
⟨4001,0x6eaf5399d00fe07e81f20e106d03201820bf05d02d813a0980480104060005,17,0xfcd1fbc5b90a5387190be252f42dc81bf33d21dec7671634189c616cd088b80⟩,
⟨4001,0x3757b4fd4e69b83f81fa0fc07002000f907803841b40d806403041740b805b02c01400980480104060005,22,0x7e696cb1fbc5b90a5396e00e32290851b0fa117005348a4a095806f267a8cf6877b1d9c58d06271a11⟩,
⟨4007,0x66882300f907482a41300900308104062005,9,0x19fa1ec432bc260013f08c216e4cf41582⟩,
⟨4007,0xd4e04601f20f007482a41300900308104062005,19,0x118426005b81ed604fccfd0cad33ec67c0cf48fa72b0467a8cf697f82ff44c68ac99595⟩,
⟨4111,0x35ed9a208c036c1900980480184082005,9,0x19fa195e188009f8c070b725e84bd79285⟩,
⟨4182,0x1babd7b69b83f81f80fb03e41cc0e106d83601900c105f82d813a0980480104060005,18,0xb65962f2dc85b8038c8a42146c67a480794a32f5e1dec7671634189c616cd088b80⟩,
⟨518,0x2000f907903841b00c105b02a4140090,53,0x70d146c56a8103169b2d3856fc7d0905629a452504ac0fa730b668447d517fa0ef64c687e395742b0456301bc99ea33da5fe0cb619b1339a0d24ab8000d20061c2804105d334066714ace19c02fe05654ac999fb3400567801c8ece2c68313803d9285⟩,
⟨4001,0x1bd7ce803e41e40e906702d81520980308104060005,34,0x4888efa11dc68346c309380e063e144bb0957183c35f47c88f6233fa35d8cfd0a3a195e32b409f85b90f7a67a47a015822b265654cfd9a002b3c616cc4c18ef⟩,
⟨4001,0x37561fc07c83c81d20e1067030416c0a904c0104060005,34,0xbb396ac2d7034c84b901e81e1c3be8d068f481b0c3e144bb0957183c35f47c88f6233fa35d8cfd19f633e03e84c779a111e80564caca9a002b3c3b38b1a0c4e⟩,
⟨4182,0x37540e9073039015209803c0184082005,5,0x19f633f406e4bfc8c9e⟩,
⟨4508,0x6eaf3a01c008003041700b605802800ec071030813c07c03801b80c8038019,8,0xd0815747fa054d16ca6238c881a11⟩,
⟨4508,0x33a010007c83c81c20d806082d81520a0,62,0x5f50fed1f3c5b80b3f8fa0233805486a10d320e82277c4770929120c3d880938d7633f428e86578cad027e16e4cf4958232d80d24ab819c52b3867ecd00159e30b661a0c849a110eda26204cc8fa120ac3b38b1a0c4e2b263f1c817958f20ea08183850082001a400c2e9958c2b2a00e403d9285⟩,
⟨4514,0x375623106082fc1740b805b02c015208803b01c40c204f01f00e006e032,13,0x151324f6481caf108261fe81fe45b29958311c6440d089285⟩,
⟨4699,0xdd5ed4364210007c83d81e40e106d03601820a904881c4076037,27,0x5ec09e68ff42302443452690d81fda5ea0a9296e02cfe55c0cac10030ba60208bf995952b266714ace003932126440d089285⟩,
⟨4514,0x6eac46210006082e81700b605802a414008803b01c40c204f01f00e006e032,6,0x902882623441fe4c471a11⟩,
⟨4699,0x34da10007c83d81e40e106c0304152091030813c076037,39,0x31dc0e78efa1c2c07847238fed24b65b807a019c52b3862a4d0890560e14020803d800d2006174caca95931f8e32b4cfd9a002b0467f46be8f62341a3e147c899fa33ec567801c9285⟩,
⟨518,0x10007c83c81c20d806082d81520a0,40,0x23443e804d5125b13be262c7b10d7633f467d851b19f0233826644c40fa120ac40bc83a82061d9c58d07e395702b1e5630bfc15952b2600348018c4e00f61c2804105d33400567801c9285⟩,
⟨4001,0x6eac38010007c83dc1e40e906082dc1600a9050010406e030,7,0x1c30a6607ce15725970c4c1a11⟩,
⟨4508,0x4001f20f207083601820a9050024006e030,31,0x1c343c494cf22d65aecb1616e02cfe3e84cf697f832d80d24aca95932ae0659003d870a01046714ace117c040c400c2e98faa26343f1c01c9285⟩,
⟨4514,0x9284621c008003041700b705802a414009f,11,0x4b4883994942d344814a69110b297445f08019285⟩,
⟨4508,0x2000f907903841b00c10548280120037,42,0x80833b0b7011842600f6233f432b4cfb01ae23382908ac1037933d4003480199fb34005678c2d9a111f544c687e3878923440818627196c069255c0cf697f82b2a564c38500820ba600e403d9285⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨4699,0x6eaf5399d007f038419009e04c02400c20410180080010005,16,0x50632b46cd013f08c22c8060385b933d01b4876e19e9309c616cd089285⟩,
⟨4508,0x10007c83c81c20d806082a4140090,66,0x94e83d71e9009ec4bb0cbb0b703d8809f99fa195a67d8cf8125b065a4120a898c2124f63fd0aed9639299e5348a4a09581f4e3b3851d919c0f1263bcc2d984e34223ea8bfd131a1f8e55d07a0158206f267a8cf697f832b00034801870a33f66800acf11a2040c0208627007b0ba665b01a495952b2600e4ab81285⟩,
⟨518,0x8003e41e40e106c03041520a0,18,0x93c16392680436c86510cb23380818cb603492b2a564cab819582006174c01c9285⟩,
⟨4508,0xfe07002000f907983a41c20c105b02c01520a004c0240082005,33,0x19e9146c16e452105f10e322e007f914d21fd252504ac0fa730b668443bd90561d9c58d07e395702ae856081bc99ea33da5fe0aca9593189c60c4cfd982d⟩,
⟨5134,0xdd588843f810007983841820bf05c02dc15209802080dc060020,11,0x3fa49f287072a263fd093e164118966260d089285⟩,
⟨5256,0x46210007b030417c0b705902c01520a0,7,0x41dc87f120532c845f08019285⟩,
⟨5134,0x2210fe04001f20f307483841820bf05b82a413c098048010406e005,27,0x3fa4525898b1fe850380d8985b342260ac7b117f933f467d80d70f8e0f1267b4bfc15952b2659049f2951324f855c06259285⟩,
⟨4508,0x11888843f81c008003e41e60e907083041600a90500260120041,18,0x5111077281c412093e1488234445f08ce157032c865600069003189c60a0b159285⟩,
⟨5134,0x3539a6e08c032016c098030810406c005,6,0x2dc813f33d232b451b0a3a⟩,
⟨5406,0x1bab11087f02000f307803841780b805482600c204101f00e0060020,8,0x27ca544c7f495ab0e2a1c64c4c1a11⟩,
⟨3063,0x8843f819008003e41e60e907083381820bf05e02d81600a904c021c082030,35,0x25b87b114bd1aec67e83680bf70b721e882ea879f0dac1e0ca8f15702ae83d00cf68b8014845038c2d9a1120ac3f1c7671634189c67ecc16800d2ff05654ac99582⟩,
⟨5406,0x4622210c803cc1d20d806402f01700b0054828013009103c0120082031,14,0x95693e524f647084d5150b22f6424c64b0c9c1f1c41d48019285⟩,
⟨5462,0xd376744442190079830417e0bc05c02c01520a004f8260122087,7,0x4ab49f291c22a264230a5a9075⟩,
⟨518,0x4001f20e106c03041520a0,67,0x40a877113e52fb8544cae9927b2bc440889e8955613543d88cf499fa0b7267d809f81b92a3c2fdcc2d9a1120ac3b38b1a12462e205348817902d20ea4670cbb19c6338a59fcc149828304e5ed41030fc72ae85608ac7958c2ff0646ccb619b533b20d24aca95932ae06560c97000d2006313803d870a0104174c01c9285⟩,
⟨3063,0xf907903c01d20e105482701300900308104040005,18,0x7d389582b040de4cf519ed2ff05fe8ac9959533f66800acf185b34223ea898d0fc7⟩,
⟨3063,0x4940f907903c01d20e105482781380980480104040005,29,0x7e098011847b1033b33f432b4cfb01ae148428ec7670bf730b667ecd089a001f5456787e3958206f20418cf519ed2ff05654ac9931a⟩,
⟨2392,0x37afa9c07c83c01d20e105482701300900308104040005,12,0x1f4e2560ac1037933d467b4bfc17fa2634564caca985b⟩,
⟨123,0x2000f907083601820a9,51,0x1f82600f6233f41184cfb033b035c290851d8ece12b03270a85985b27166844cfd93a529e860b4b1598272f482fdc0831347291c52d062107cb040c1c280410c4e00f63f1cab815742b040de4cf519ed2ff05654ac9800d2006174c01c9285⟩,
⟨130,0x4001f20d806082a4140099,10,0xbf41634189c495405390030ba600e403d9285⟩,
⟨167,0x10007c83c81b00c10548280120040,26,0xaf092782cfe5ebcae016bb177a2ef0a6a00cf049e2f5cca4996c069255c003d8082338a5670ce017f02b2a564c01c9285⟩,
⟨207,0xd9104001c00d804c0180082005,7,0x67c0cfb19e933f416e47648140⟩,
⟨518,0xdebe68813809804801840820370180080014005,13,0xd9704ec0cbc047830d08c21a7060385b933d06138c2d9285⟩,
⟨518,0x1bd7d4e03e41d20a904e026012006102080dc060005,16,0x1ec4020ccfd0cad33ec67c0cf482062b040de4cf519ed2ff05654ac9877b⟩,
⟨815,0x1af6ce8089036c11807c83901900c105d82dc1620a605002741300900438184082037,11,0x4eb4981964d28a445ac80781b133d200346231627⟩,
⟨132,0x6f5f64410007c83601820b10548280120041,53,0x90105a09e418780cd08c232ec60f05b81ec404fccfd0cad33ec67c019782060108273c7e388e61e805608cfa837933d467b4bfc03492b2a564cab81964340667ecd00184e30b663bc51d917c2c685fa0627077b019e01ec00690030ba600e40411285⟩,
⟨132,0x8003e41e40d806082a4140090,39,0x534c38614942dc008187d08fa701081dec067963414765fa062700a73130616cd088faa26343f1caba196c06925654ac99570001a400c2e9807b01046714ace19fb3400567801c9285⟩,
⟨167,0xd3708c444821c08003041700b00500244110040,11,0x472c97e15c0294a57445de8bba17782e9c5eb996c⟩,
⟨132,0x4001f20f206c03041520a0,24,0x24f0576cb1c90db219658d0bf40c4e014e4d4c83a80842b385fe01a495952b2655c0cac10030ba600e403d9285⟩,
⟨167,0x4001f20d806082a4140040,10,0x5de024f06925654ac980392ae00208be70084⟩,
⟨815,0xd3767472ec14008803041620a904001c409204101b808003e005,5,0x4690e064d4c4e78379⟩,
⟨130,0x2000f906c03041520a0,58,0x38184691f4e4918a44032f0dac1b40cf485b80b7204fcc4c185b309c3078d088f622ff23b18cfd19f614f845ac64f917c2c6828ecbf40c4e014e6718cfd967f305a58acc141827010802087e395702ae856081bc99ea33da5fe0aca959332c8656000690030ba600e403d9285⟩,
⟨132,0x7c83c01d20e00548284132040,8,0x1d923b4cacf0f62287467e8cfb0bad⟩,
⟨167,0x369fb2212584401e40f007003201820ba05082400c000a,19,0xaf426804c708c20c4458e19e80b782d04cf499f01ee232bccfb0f8533f439cc76487cb⟩,
⟨815,0x3757b22ce8092c38010006403041700b6058028413009003080c0014005,21,0x4cf195a031051d06d2036200b018694b908c2040410099e80b7867a43e599fb34006138c2d9a11⟩,
⟨1802,0x4600c204901b8080032005,3,0x18200921285⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨815,0x1babd91092c38010007c83a41820b605802a41420980480184060005,32,0x13a09ec70b030f0b4a10b02dc070a19763d88cfd0cad33ec28d8cf8032f2ae03d00ac1037933d467b4bfc15952b261f2ccfd9a00309c616cc549a11⟩,
⟨2392,0x69b73a016007c83a415209e04801fc0c2040,11,0x3d88cfd0b8333ec5608cf697f82b2a564c7248bd7⟩,
⟨4001,0xdd5e74038010007c83a41820b705802a41420900308100060005,27,0x67e87b10caf05821cc04ac0ff42c820c34a5c8bca08c20804cf405bc33d255c0ac103792ff05654ac987cb17ae6138c6c1a11⟩,
⟨4111,0x19a20a4044013009003401840a00490180080014005,6,0x4e827b0c100c442dc99e8⟩,
⟨4508,0x3645a6dcdd092c290110064030414209804801a00c20500180060014005,12,0x13a09ec70b030f0b4a10b02dc19ea0f9632b4cfd9a00⟩,
⟨815,0xdd5ec8838010007c83a41c00c105802a41420900308100060005,34,0xe38dbe0cc40c0809586080622467065d8f6233f432b4cfb19f01f420cbc7a0158233da0de4bfc15952b261f2c3200bd7010855d0cfd9a00309c62a4c6c1a11⟩,
⟨44,0xdebec8b3a024b07c83a416c0a904f02601200610188080032005,18,0xcfd0f6233ec12c451d002c2b040404186846133d067a41bc97f82b2a564c0d8985b⟩,
⟨4001,0x36420f207803981c8070,7,0x3be87920f101f0a3dc47b997fa⟩,
⟨44,0x3757b22ce807002000f907483041600a904c02400e206102000c4040005,23,0x3fd0b208b83005812f8a5c8bca08c20804cf40b4133d255c0ac119ed31b068442c789b817ae5fe0aca9593⟩,
⟨44,0x1c008003e41e40e907003041600a90508240080005,41,0x1c7027c0c0865d831133f4184c65699f633e000b071a09b80b1e270c7d0832f014e62a4c2d984e34223ea8bfd131a1f8e3d00ac103792ff05654ac987cb010855d0af50bd72ae067ecd00159e⟩,
⟨167,0x4621fc0e006682000f907903a41c00c105802a4142040,42,0x6df012b03a6684465d99fa1fda3e847d50613195a67d8b720ecb340467c0a3b947b2fa6391c5d393340b3200b0cfd9a002b3c3f1caba0f402b045fe0aca9593001a400c3e5944c2bd42f5cab81285⟩,
⟨815,0x4960f307003201820b605482840c0005,14,0x30e81240b7828e8cf80caf33ec67e876307cb30b66844a7a1285⟩,
⟨4508,0x19d012587002000f306403041700b605802841300900340184014005,28,0x800a40cfd0613195a67d851d01b109bc0c34a5c846102020804cf405bc33c63924cf487cb305267ecc16963430b662a4d0894f4⟩,
⟨167,0x2000f906c0304152040,57,0x27b061e02742c7842c0b7033747b1070a197a67e865699f6146c67c08ce032f3152616cc271634342267ec99a0bc629e860b4c1497ce014e57a8127808428982f5caba0f402b0456301bc99ea33da5fe0c9b996c06925654ac99570001a400c2e9803900f61f2c0411285⟩,
⟨518,0x7c83c81e00e90548284130090030810406e005,32,0x8d21b402dc05b90e1432b438181b1035c3078a438fa1040c3e9c98d158206f267a8cf697f80f9667ecd00159e309c616cc4c1a1120ac5654ac98fc7⟩,
⟨518,0x2000f907903601820a9,62,0x3ac0e160dee13d435706d01fe8161c2dc8c1e2cb832ec3850fa12cfe32b4a93152533e0041886c132026724cf810318d830d0616cd08905633f667140679a002b3856787e395702ae85608cf519ed2ff05654ac99958001a1f2c51d914e188002088be16342fd03138053807b2006174c01c9285⟩,
⟨57,0x10007c83601820a9,61,0x98b0890292c26007191fda60ac7b10ec62b562958cfd10481fe867d883b94ac14f86718d0890fe22d659fca7a162b305260a0c1397b52f9c3e38bd2020622f84538521163414765fa06218c421880313805387cb010401ec801995832c8174ccec99a006925fe0aca9593007255c0aba1285⟩,
⟨123,0x36459ba12588c44480fc07903a41c00c806082c4152078,30,0xe98cd01d92371ccfd0e34195a67d87f69a111c8867c07d5067d0cfe1a04ad1931a24e03824aa7955126a61900a2619fb340000348019285⟩,
⟨130,0xdebe9b013009004001f40e206802480e8010005,8,0x11dc039c14384610f8e67a0cf499f0⟩,
⟨130,0x6c8835019007f03f01e40f007483981c80e006402e81700b0054828013008704001e00c0040,38,0x6a80d341b2a47506d912ef216e41d40410f2006222c70777059816820784cf80caf33ec63bcbe999fa1fe83fb4d088fa11d963b247398e741d9a51301b7864017ae3d00bf8800d⟩,
⟨167,0x1babce803f01f20e905482400fe0710308100040005,16,0x5822560186867c08c20800cf4059833d251301b7864017ae6138c6c1a11⟩,
⟨518,0xfe07e03e41e40f0074838015209804802000c2040,32,0x1b7c074c3a90e160eb432eccfd0cad33ec67c005398d81fe83fb4d088fa11f541ec498d0fc72fce2f5cac115932b2a67ecd00159e001a400cace9285⟩,
⟨591,0x3753b22d36e7402020f906403040c20500200080032005,19,0x74c7f69a11027c1d640ee99fa1c2c32b4cfb0ff82dd85bb4cfd9a001c685f487248bd7⟩,
⟨326,0x1babd9167401fc0fc070033019008003401840a00400100064018005,18,0x3a806f7027c1a1c0a3038e31b062a4c34185b1fe83fb4d088e342fa439245eb8101⟩,
⟨815,0xdd504041f20e906082a40c2005,3,0x77464f0fc7⟩,
⟨326,0xdd5eea76459d011883e41b00c806082c01520a004881a00c2040,29,0x14607ae47508e112ef1638093c6d905ac20601ef45a08ff82dcc5bb0b768039326864a8cac000d06c453405eb957032de41d48019285⟩,
⟨123,0x7c83c81d20d806082a4140040,57,0x151324f64360846909323a834c86a80d951e403bb80f08cbb1f223d88cfd0cad33ec67c00a318ef1fe83fb4d08832f20ea081804114d006c401ec00699fb200665bccac192a34005fc4ace959e1f585654ac995821e803f1cab815741ff05bb0b7697e72dcc00e45eb9285⟩,
⟨130,0xdebed43647ac8d4d892c4601a807f03e81f20f207803a01cc0d806b82b815208804382000fe06e01b80c005e011,29,0x174c2eae35b06b78d760834424cbd8971c07d612785b79634241059e44090a9e20ae5454c040f192bac5fd0ab8198e33706728c880930⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨130,0x92c1f20f207403601820b10548280132060,63,0x77c6568f0520e06004041093c105a68340738f851fe83fb4d088f901d9250ec6f78e6e33f438b4c9819f61c8844d08988a0f33e019f433f94670d025a8ccbe803b237a41e047315741ff05bb0b7686402898273cb0a0e092634003480b97e733ea67ec76504612b483b20b7300392aa2553c9a99285⟩,
⟨326,0x67404960fe07e03c01c00c105882b81580980480180050005,37,0xc680036099008d808e14760af8c2d984e34223dbcd040db31d9267e8a3e19f6061a0404ce80e2d10ee16e4ad187c71c925f48b5199e928980dbc32009cf1c121184ad20ec8⟩,
⟨130,0x4960f907903a01b00c105882a4140060,59,0x4f08cb21651221c45f0833907c2c6832b427004d01b6400dcc271a111bde3dbcd040e2d1d920c3472219fa0b681f1033e867f28ce518c34099f610ec67c00a3008208c267ecad20eca1d902398ab815742dd85bb4a26036f0c80273cb0a13531c12003480b954f2aa25f9cb730039⟩,
⟨59,0x19ba12583f81f80f207803a01c00d806082e01620a90500264100061,45,0x7501b6436f889f19fa0dee32b4cfb06861c880564cf800c10f6819f433f86812d462cf8230803b2b4867e0c6c1868309c67ec7fa0fed342268007b70f6f1da641e0320144c139e382498d1353001a405caa79551⟩,
⟨326,0xdd5e7404960fe07e03e813009003080c0040005,19,0x13680260a3b036219f0c2d984e04003fd07f69a1128980c342dc836f0c801184cf419e9⟩,
⟨326,0x67401f20f207403601820b105482600c2040,60,0x20ae41b041d906720f809903ac99f8049e18386f799fb09b236f871a1a001edc68200a319fa28f867d8caa830d08c26740cbe997510ee49c02dc99e82b463924be916a333d22398aba0ff82dd85bb4a26036f0c80273c704931b2634003480b954f2aa21ec49a997e72dcc00e45eb9285⟩,
⟨2392,0x37579d1cdd092c1f80e005d826012008003f8184060005,24,0x33f067ec01b866109b428ec18686f701541184368147e040016d033e867f28980dbc32007b11fda6138c2d9a11⟩,
⟨1889,0xdd5e7444960f907903a01b00c105882a4130061,48,0x12e63bf86a80f141a665c048300da4243e467883e0de7195c372c4b107611ede6800cfd99f832f465c8caa927b10ec49c04ac18ef1fe83fb4d0888e62ae055d07fc16ec2dda273c00690172a9e55443d893532fce5b9801c9285⟩,
⟨59,0x7c83c81b00c105882a4140040,54,0x6f0075631aa3fb0307184b309c36f801b8e4409b20c342da067d0cfe118443b15a433f067ecd000f6e34101d84cfd19f633e005183d8803b0104003480b931a26363824aa7955126a6273c47315702ae83fe0b7616ed2fce5b9801c944c06de19005eb807b⟩,
⟨130,0x19d012583c81d00d805802a4140099,7,0x679c92a19e82fa45a8ccf49285⟩,
⟨326,0x6d436460f907903a01b40b00548280132087,2,0x8a91134⟩,
⟨1889,0x37ae24b08083e41e40e807003601600a9050026412007f03e81c40c0005,33,0x97709a0339449e0cad11da48dc07384bd168047dc23019e71ffc40100a30e8f1ff067a8bf38ec833f63b2876498ef341a3e1473919fa33ec67c00411285⟩,
⟨2392,0x6d436460f907903601820a90500264122040,31,0x56d096514a921202ee48f8027a205a64ccc8d14ca294a6554cab995429a041300a3115222543ff8cb291f7245c55c0b76803917ae01ec01d9285⟩,
⟨326,0xf907903601820a905002640c0040,49,0xf011e4025c84bb84d019ca32b491b84bd168047dc23019e71ffc00380a307611d1e2560d0698ef1f0a3dbc7fa0fed342239c8764943b33f467d8cf800822ae83fe0b7616ed33d45f9c5eb807b00763b3476419fb1d945b9801c9285⟩,
⟨1889,0x1b50d91ea734da1a807402e01600a904381f40e4071,6,0xef8cad1e0a46408c8800d⟩,
⟨2392,0x364614803901c40aa04900c8044014005,4,0x38e0d182680ce5⟩,
⟨3694,0x6c8f591a6d0a603e41e40e806d03601ae0b0054821c0fa0720388154090011,23,0xed80488d501a8231c8699121f20be36c88da119420f832b4cbe195832ae1d84cfb157033f60034d068f85⟩,
⟨3727,0x6eaf4d99d008083e41d00c105802a4140098048021c0e2040,40,0x29742ee40d8996d2c6828eccab0d2b22e035e4a8995d209ae240849e8472057a67c447704be163855c0b518b410f8e0c341b7864017ae16e4c27185b01ce003423099e833d23fb4b761a11⟩,
⟨4012,0x1babd91e7401f20f206c03041520a0048021c0c0040,33,0xe6e12b0081c0f88e7233f467d87478f6f2ae80dbc320007b1d9400342dc81461c5a39247480bd700765b9823099e833d23fb4b76003930b662a4c5b1a11⟩,
⟨4508,0x34d99d011884601f20e806082c01520a004c024010e040,19,0x6c4a5b8a1e2b4441dc91c9513177248548c9125e32de6560cb21570001a5a8c5eb9285⟩,
⟨5406,0x37afb4ed90e7f03500e805c02c01520870248050022008,10,0xd80900390240878215130fe846448b8000d⟩,
⟨5462,0x6b1b3a024b11806a423011007c83041600ad05482800a00310100064022005,23,0x59604e695c41a6828e894d0091011c0f5c137840c11dc5700a89891716820c341b7864033ec67e8ca99955⟩,
⟨5478,0x1b2212583801b409803001680a8005,4,0x1c1437200f78e2c⟩,
⟨5406,0x6f5f69db21d3667f33441f807c83a01b00d706082c01520a004381d00aa049010006c032011,25,0x13b5251a5938a4a03d71cba28e834e001b03a40d000920112038e1810c9e19542a3c55c0080800d061a0dbcc2d9285⟩,
⟨4012,0xdd5e7401f20f206c03041520a0048021c0c0040,60,0x12040590aab00b018e40af469a121f1b64417c82691b4232841f0657951e2f3037986f39566339465f48ce0f4e33e23a3c58e19f633f438b07648e731f58616cc270fed34223f1cab816ec00f63b3474816e6007200ec00696a3168239243e3830d08c267a01b7864017ae16e4cf48146⟩,
⟨5406,0x35340f906d03601600a904381c40a2011,4,0x195e46502680db2⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨4012,0x67401f20f206c03041520a0048021c0c0040,60,0x76c02446a80d4118e434d090f905f236841f0657997d19da46704bc185731623fcc7f6184a3092613815e951e097c5e60cfb0de733f455987160ec91ce63b147b71a081f580c3423085b933d01f1c7248b4133d255d0b7616ed06de190003d9a051d9a05187480bd72dcc00e401d800d⟩,
⟨5462,0xda86b1c3f00fe07e03e81f20e807003681b00a904c02401000710300124080005,33,0x58f068c25c466101c72c683758b27179d040e38b433d0fa01e4059e478081e303c23394ab8036f0c802f5c7640e721fda3fd0c2d98a932206844d040ec9⟩,
⟨3694,0x1b23d6469b41f20f207403681b00b0054821c0fa0720388154090011,12,0x2f1c39b86f398b634226820ca98761341a3e14cfd9570⟩,
⟨5483,0x1ac712583801b409803001680a8005,8,0x1c14081c6d98e2d30b66844d040ec9⟩,
⟨2428,0x6d43647a6e12583f012008003f81c40b6050,13,0x9b812f83c8072f0f010cf619e471e864031de6440d089a08⟩,
⟨4012,0x1f20f206c03041520a0048021c0c0040,77,0x129a07ae23e848083b6032c67c86a80d41163a34c8b860c721680545482f921f08c241b08da0e6e040e55ac716897c1b64465083e0cad2aac5340a3e196d339065f0cb899cb32b06554cab195732a8654c3b098b630b668347fa0fed34223e147b79a081ce43b24cfd19f633e03eb000695702ae83fe0b7616ed2fce513003d8ec833f63b280a30e9017ae5b9801c803b⟩,
⟨4012,0xf907903601820a905002400c0040,46,0xa9596592a785fd055a963414761380144984e097a67a4d08947c061a2d00cf40f6f3410673423007c633ce16a473f100320003ff88020fac2ae85bb0b7699ea2fce51301b7864017ae01ec01d8ec82dcc00e40a31285⟩,
⟨5490,0x364614803901c40aa0500248064014005,3,0x71c1a30ce5⟩,
⟨5491,0x4961a907d03e41ae0d106482a4122087,5,0x163423364dbcce41956⟩,
⟨5747,0x36a1b23d646a6c3f01be0c805c01fc0f907403941b00d705f82e81600a0048822010e08003e81c40a0030,9,0xd3223a8354084709732c9c3c04c040f14⟩,
⟨5747,0x6d43647ac8d4d85c01fc0f907903a01b00d705f82e81600a9050024410e08003e81c40a0030,19,0x3d344bd95361e1a5ecc8dc117d1e0a5fd0b39904c20ea6560cb299533390655886e1570⟩,
⟨5964,0x49622811088741fc0f907403941b00d706a02fc1780ba0548260122087,16,0x274219f09c490222c484f88b8e164e2cf25454c0415700c80513083a99c8⟩,
⟨5747,0x6eaf647ac7ce8092c1f20f207403601820bf05802a4140098048821c0c0019,60,0x26e439ecb1a15d52f1a578c4e695362f6646e08be97f42e9859cc65795732ae468346f38f85040e07c47390ff806de1900765000d1fda3fd0c2d98a931de68447b795741c5a3924b73195632b066d0a3e19cb2dd85bb401c8db223ba5f48a26102d32346550ca990dc2d46413083a9570⟩,
⟨5490,0x1b230a401c40aa0500248064014005,2,0xab90de4⟩,
⟨6674,0xd91eb1b3f82240b803e41e40e806882f01600a904001fc0fa0720388190092005,21,0x129a258434d048112661aa0241c7a415151b2a25dc78281e31e40683477a8ce51f0a55c06d91285⟩,
⟨6676,0x1babd3603f010007f03981c407c03a,11,0x2d4c48a090c11dc24f05ba0f891f0e3fb4c881a11⟩,
⟨6674,0x6f5f647ac6cfe08901f20f207403441780b005482000fe07d03901c4092005,3,0x68480f098ef⟩,
⟨5747,0xdd5ec8f3a00f907903601820a9050021c0c0040,53,0x16792f4a2ae4bc71634147655cc9b78caf34246850cf88b1c33ec67e8b398b80177240b4a3e196d339064688ee99cb32aa6558caa195321b816605a097d22d463fe0a260bd7028c003482610751f5801ecab8003b34223fb4b760ff42dda00e47b79574⟩,
⟨6677,0x358e24b114088443a11807f03e41d00e507003681b00bf05e02e8152098048821c0c005a,6,0xba60de7040e55ac716800d⟩,
⟨6677,0x37afb50d91eb1c49622811088741fc0f907403801b00bf05e02e8152098048821c10007f03e81c40c0049,26,0x9c49628274258bca5297af2f42685433d0fa02a2a3c8079316791e0a3bd40f181e12ae01900006985b322039c8cdf99c8⟩,
⟨5747,0x6eaf6460f907903601820a9050021c0c0040,58,0xbfa11ac2414575455c95db22f858d051d97572ede43508688cad342a2ee4a68102d28f865b4cbe191a339666d0cac195632ae6550ca98761341a3e1473919fa33ec67c0b398f6f2ae83fe0a260bd733f63b28b730146209841d47d6007b2ae000ecd088fed2dd83fd0b768039⟩,
⟨5747,0x37560f907903601820a9050021c0c0040,61,0x15d526e4578c69a0e961a8246e08be81d22fe81810ba60caf177255cc816947c2f3065b4c8d19cb336837986f3995832ac6550ca995661c58215c86e05b91c925a8ccf499f033ec5f4ccfd0ecb1d9259cc7f69a1111cc55d0b7316ec2dda00e4a260bd7028c003482610751f5801ecab8003b⟩,
⟨5747,0xf907903601820a9050021c0c0040,62,0xf00fec314862a41a30ced038e3c10657974c2ae65e606f38db2177255987160857205a51f02cc0e492d4665b4c8d19cb33e06558caa195333ec4374be999fa1f083b2c7648e731d8a3db8d041673209841d400688e62ae055d0b7616ed28980dbc3200bd700f600ecd028ecd2dcc00e40a30fac⟩,
⟨6677,0x6d43647ac712587e01f40f907403801b40d804c01c80e206002d0124032005,14,0xb1a0cc22c9c55c8103956b03c60dbc3200e2d30b662a4d089a08⟩,
⟨6678,0x364607203401540a004900c8028010007,9,0xef504c23178182834631526844d040604⟩,
⟨6679,0x364624b07d01c80e20550248064010007,14,0x14882540bd028ec6611a160c08149c1b7864030b66844d040ce5⟩,
⟨326,0x7c83c81b00c105482800c0040,70,0xbfa1659156a58d051d8cc22cf20c14bd282600c0c37586d99a17000068546728cad065a2e945cd18a91c5a67a4d089a0d28f83920b5119e833f43dbcd040f85339a64dcce2996a32a6679ccfb05a9203239f8738100320003ff8802101b2ce63eb00a319fb1d943b20ab815742dd85bb4bf396e6007251301b7864017ae01ec01d9285⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨130,0x24b07c83c81d00d806082c01520a004c824010e061,49,0xd2b1a9035e43ad84da08d01b9c37b857d146c58d0368020008c247c013d19f80f6a5328a5291fb32666360c3719fb22646558cab8ff41fda6844d00104d1edc3dbc83c00821da60d88ab815741ff05bb0b7697e72dcc00e4006931a⟩,
⟨4012,0x6c8f3a00f907903601820a9050024010e040,47,0x5dbcb930d2b1a6435203ad8661232828ec37b8b8303621a1c26c867c0d7c1184cfb020033d03a3c72497d233d23fe0320144c001a1ec4041003b00f65f9cb730bd7028c3dbcaba0fed2dd83fd0b76803930b66360d089a08⟩,
⟨5747,0xdebe9bb3a39ba125826012007d03880b8030005,6,0x7388ed08c2165c2dc19ea⟩,
⟨6677,0xd37674737411c08802a413009003e81c40c20500200060010005,12,0xafe030401984610b1e165c2dc19ea0c8051303d88bd7⟩,
⟨6680,0x37579d108083e41820a904c02400e20610248100010005,30,0x6bc8d2b1b082c0c3ac0044147618203851a1504d80dbc3200fed2dd83fd0b76984e30b661a0c84875a19766360d0887b12fce5b987fc0bd7⟩,
⟨6680,0x1babce884041f20c105482601200710308124080005,11,0x16e02308311061e6860cf517e72dcc0dbc3200bd7⟩,
⟨5747,0x6f5f3a39ba07002a413009004001fc0fa0710308100030005,19,0x310b39858f33f067ec33086f70afe030426c84610b7067a8320144c0f622f5cc271868⟩,
⟨6681,0x69b4496160070032010006102e0140040019,3,0x184c3ab075a⟩,
⟨1052,0x6f5f4db9ba125838019009004001f40e20610240080032014,13,0x41c0ebc13b46e586151c90118426c9a191ca867ec65698d8⟩,
⟨6682,0x1ac90b004041a207d0308168040019,3,0x1d7c30a8e54⟩,
⟨6683,0xd91e9bb3a397611808841f20f207283681920c105d02c015209004001fc0e40500160080036008,27,0x4a647a403d7120225ec13d99f211f412f458e866f1f403c80b310ef52a2a602078a15701ede55d0c2718ef32206844d040461⟩,
⟨6683,0xd91eb233a397607c83c81d00da06c03241820ba05802a41200870390080036019,38,0x58921f02d246d48d30f052fec686c073830d08c23fe01b7800d1ede55d0d088fed2dd83fd0d0416ed007267d8cf8195432b065f0cab904a2ae041f06d9119433f067ecd068f85⟩,
⟨6684,0x69bb3a397712584400e205001d0080032011,5,0x4bd05120c341b78640⟩,
⟨6685,0x16007002000fa06102a8140040019,3,0x1d586f0060e⟩,
⟨6686,0xd646a6c1e80e506c03241700a904381f40e206d,4,0x1a64467c6a80f48⟩,
⟨6687,0x3591a9bcdd65dc4961c80bf04701d00d8064822010e07f03e81d80e206e03080f8040014,12,0x1300e38699064720c61bdc6bb0b6e16ca1900a26000d⟩,
⟨6687,0x3647ac8ce8e5dc1f20f207283681b00c906082a41400870390100040014,51,0xf301ca08ed177224a05c01a1f12e668787d00f202cc43bd4c040f141ff067a80a30f6f2ae83fb4b760ff42dda61a0c77991034226820cfb19f032b065f0cab904a29a0499c03d957020f836c88ca003b33f067ec5a00bd72fce5b9801c9285⟩,
⟨6683,0xd9183e41e40da06c03041520a0048021c0e4040,64,0x1b08340c3ad8c511a9062b06990c721b70417c90f81f91e1a46d48d30f052fec687cd0d9a0d1f0a1900c5b19f632b065f0cab904a29a0499cab8107c34341d68d0e8db2232810700809a1833e059cc7d60ff42dda3dbcaba000d31b068447f69a082dd81ec4041003b00f65f9c5eb81462dcc3fe001c9285⟩,
⟨6683,0x6c8c1f20f206d03601820a9050024010e040,43,0x39846c20d881a2835d8bb797261a6435347c49a1b34341d686d9119431b06440cfb041c020259cc7fa16ed34300034cf80fac1fda5bb0d089a081ede55d03d88082007601ec0a30bd72fce5b987fc0039⟩,
⟨4012,0x36460f907903601820a9050024010e040,40,0x66270ccfc19fb0cc21bdc26c830d0da0114810017d0167e5328a529a1b2ce63eb0c270ff41fda68447b79a082ae83fe0b7616ed06de190000687b1010400ec03d97e72dcc00e45eb8146⟩,
⟨6683,0xdd5ec8b3a010107c83a01820b0054828013009004381c40c2040,24,0x27c67e8d0e99f631b0616c7478fed34223fe0b76000d0f625f9cb7305981c683924be90bd709b21184cf419e9⟩,
⟨6687,0x36459d007f03f01c009004001f00e20610200080032005,25,0x6f70d0e1d4008b013e33f467d816098d830b661387f28fec263638d072497d2061a0dbc3200bd709b21184cf419e9⟩,
⟨6688,0xdebec8b5e80e004802000fa07103081680a00400100064010005,9,0x19fa027c67d8d0e82c131b0616cc270bd7⟩,
⟨6689,0x6ea7645ac7ce803f81f809804001840a80500200080032005,7,0x1d64306813e1c683924be90bd7⟩,
⟨591,0x1baadd4ec8b643a6dce803e41e40e806c03041600a904c021c0fa0710308100040011,35,0x2d34d0f190415fa41c4c6980eb0eb24698bca1a1d1bcc37803070de73442463cd0619fe20f867e812799f62ae03fe0b7316ec2dda00e40069a002fa42f5c2cc04d9⟩,
⟨4508,0x67401f20f206c03041520a0048021c0e2040,66,0xb7c14972f4a34d0aac19561a90461c8cd9555195e1d6c51d19fa0dee02a809f19ca0d0e68748ce01ff01826354c2b986330966128c248b1c0582093c7f99a20343e0774d0d84d9061a118471a19e80b3039245a097d22d4667a47fc16ec2dda0dbc320000d26364c683d88082007601ecbf396e600722f5c0a30fac⟩,
⟨5461,0x3645ac70d4858023011007d03e41e40e807003601920a904c024010e0800388184080018,30,0x20d17570ea00284b1a105f1bac13648cd91b42f3a38d0230858f0b4616942db85b833d400343d897e717ae67e0cfd9a0020f86560ce41956⟩,
⟨6683,0xd916a6c46016008c03c81d00e006d0360192098044021c1000610280100040019,14,0x6a00d320eac417c30711b4027c081c71a000d340067e83ad0bd7⟩,
⟨6683,0x3645a9bcdd08c02c011808803c81d00e006c0324130090044021c1000710308140080019,23,0x101c368075801420d20229062013865328a5297af2f42686c1b78640001a1ec45eb9a0333f067ecd0019fa⟩,
⟨6688,0xd9169b41f20f207403601820b0054826012008703e01c40c2040,38,0xbe8046103dc13646d91a1b2aaa51f0ce5995832a641f08c79a0c195a67f80ee98d830b661387f68fec2ae03fe0b7616ed2fce5b9801c944c17ae003498d931a33f66800cfd19f6⟩,
⟨5747,0x6eaf3a39ba07f038015209804802000fa0710308100030005,3,0x59cc7fa1a11⟩,
⟨6690,0xdebec8b58e1a907d03e41e40e807003601920a904c024010e0800388184080018,4,0x2aaa6360c2d984e⟩,
⟨5461,0x6c8b5361a90b004601f40f907903a01c00d80688324152098048021c10007d0388184080018,30,0x4b998ed1dde3c50d0f184c309041b083895550b4655c07c899fa0b4a2f5c2c799f833f6680026c84610b7067a8bf3907c32e26550cbe1957⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨6677,0x69bb3a39ba08c82a413009004001fc0fa0710308100030005,28,0x6b40e9806206f7080c01d0035857f01426854060984b30c6615cc2c185630aa51301b786400f62165c5eb858f09b211842dc19ea⟩,
⟨5461,0xd9167441f20f207403601820b005482601200870388184080018,56,0x12e663b07788f14343c6354c6a106c20e255542d19a151fe66888a3e197c32e2672ccab995432a6465083e118f341832b4cff01dd2ce61364230858f0b4a16dc2dc15701ff05bb0b7699ea2fce5b9801c944c17ae003498d931a33f067ecd000f9133f467d8d1019f0⟩,
⟨6677,0x6eac1f20f206c03041520a0048021c0e2040,37,0x17d008c2465026c8db2343665605cd14d024ce41f065698d830b66138d0c1a112ae03fe0bf396e600720034cfc19fb340067d8cf8155523383eb00410bd7028c00ec03d9285⟩,
⟨6683,0xdebec8b5379ba11803c81d00e006c0324130090044021c1000710308140080019,4,0x34366360c2d984e⟩,
⟨6690,0xd916b1c49616007002000fe07d0308140040019,6,0x3ac0df80c2236f8d0e875a⟩,
⟨6691,0xd916b1c41a1c807403681b00c904c022010e07d0308168080019,14,0x6390518243e37986f0060e236804f81038e3417ae04040069857⟩,
⟨6692,0x369dac8d4d892c2f817007c83601920a9048021c10007f03e81c40b6050,14,0xd0f18081e083c2472609790cf619e04dc15700c804c68cfc19fb⟩,
⟨6683,0x6d3b6459d111807201fc0f907903a01c00d806482a413009004382000fa0710308140080019,36,0x660c34368045203fe270cbe80b3f29945294d119a24309663b0c82186331aa6350c699a221fe6686c1b78640001a4c6c3d897e717ae67e0cfd9a0033f467d8cf8107c⟩,
⟨494,0x1f20f206c03041520a0048021c0e2040,37,0x17d008c207b826c8db2343665f0cac1957231e683065699fe03ba6854aaa9a2033f467d8cf8119c2ae03fe0b7697e72dcc00e4006931a0104051801d807b17ae67ecd000fac⟩,
⟨4508,0x1babd9167404960f906c03041600a904c024010e061,40,0x2ede5c988ca0d2b1a6832bc3040d4833f41d5c3ad9a2209b428ec37b81b10d0e19f035f0461040016e4cf417d233d23fe0320144c001a1ec4bf396e61fda5bb07fa16ed0072616cc6c1a11⟩,
⟨6677,0x6c8b4da24b0b004702300f907003601600a904c024010e08003f81f40c2018,28,0x232838586d9075e0eb61bdc6f0057f1bac0304bce8e3408c2168c2d285b70b7067a8320144c001a1ec4bf399f833f66800cfd19f6⟩,
⟨6692,0x49611803f81f40c20510248080032005,3,0x28ec65e070a⟩,
⟨130,0xf907903601820a9050024010e040,48,0x2366137490c046117345f40a68119424ce41f06569a241b646888d0a99fa33ec67c08ce18d830d0616c7fa0fed34223db80f719f833f668007d607b101044c68ab815741ff05bb0b7697e72dcc00e45eb807b007605180069285⟩,
⟨494,0x1a6dce8092c2c00e006402000fe07d0308140040019,7,0x1bdc34387580d76184cd0c8e49⟩,
⟨494,0x1ac8d36e7404961c80c805801d00e006c02c014009104382000fe07d0308140040019,9,0x75b1b0835206bb0d3221a843440f719f6⟩,
⟨4012,0x1b2308083e418207203881840a00490100064014005,17,0xc861a56073c02e07581476339418886080e143fe0b73185b31526360d089a08⟩,
⟨6693,0x1ac8d4de74049621d0fc06703200fe07c83c81d00e006c02fc1780b8058028012208804381f40c205d,22,0xb2891062f1c423884814b026e44cdc8ea06fa1a641a703438d480d7667a4cb2999e23ba5f48b51944c⟩,
⟨6694,0x33a024b0c804701820b0048822010e07d030808003c014,4,0x71c0f5c34386ca⟩,
⟨494,0x36479d007c83c81b00c1054828010e040,67,0x59e4bd28ab92f1c58d051d95731fdc32bcd12875b0dee68987d61a1403dc2e005dc902d343436c8a3e196d339064f0c8d11dd33966558caa19530202437022c85980f7a39245a097d22d463fe0b73144c06de19005eb800d09c6413083a808200f655c001d8fed2dd83fd0b7680391da63dbcaba014630d06360d089a08⟩,
⟨1113,0xdebebdb59207d0308168092005,2,0x66881d7⟩,
⟨6695,0x3591a9b0c805301600a0048823811007d0388170092005,5,0xc521aa0071869911d4⟩,
⟨4358,0x1ac8d4d88743f01d00ce05f81fc0f907903c01d00e006d03601a20c805f82f01740b8050026c12208f04381fc0e2061,15,0x44187d0178e16ca4cdca26946d1aec5c84846108f212064d4ccf0b80⟩,
⟨1113,0xdebea6c43a1f80e806703200fe07c83c81e00e807003681b00c805f82f01740b80580280136091044021c0fe07d03881840b4049,11,0x35206991a2723a8441822c800d316c644071a91dd⟩,
⟨1441,0x36479d112583f81f20f207803a01c00d806402fc1780b0054828012208704001f40c2018,58,0x8e112ad211e2404aea95e312181684a980b4a03e446e0bd9917d1e0a5fd8d06974c1bce3e14cf917ab1b9639507c98b1d33f632b865684592898003482610751fe86424d089a0833ec67c02cb8e350b4a16dccda195332786550cc899573390655886e05b41da63dbcbf39570⟩,
⟨1441,0x36460f907903601820a9050021c080018,45,0x16792f4a2ae4bc71634147655cc7f705a1177240b4a3e196d339064688ee99cb32ac6550ca990dc0b6e16d07fc17e72dcc51305eb904c20ea020803d957000763fb4b760ff434105bb401c8ed31ede55d00a301ee⟩,
⟨1113,0x1b2307c83c81b40d806403041520a00438124080021,43,0x2ee422c996d33906644c9e195632ae6550ca990dc0f721efcbf3944c209841d4041007b2ae000ec7f696ec1fe85bb476999f633e007b82e00cbb1ede55d02d098d834226820b730ff8007219005eb8146⟩,
⟨1113,0xd9183e41e40da06c03201820a9050021c092040,30,0x6bc8d2b1b0828ec6a407580e14686422c860819763fe0b730bd7028c00347b795741fda5bb07fa16ed0072616cc6c1a11341067c00f705a1⟩,
⟨1113,0x6c8c1f20f206d03601900c1054828010e040,52,0x1e0a5d306f381f22f56372c3098e350b8036c88ee8bb929a040b4cb6991a341a6558caa19531f0a41387c999fb195a11647fc16e62dda1900a260bd7001a413083a808200f655c001d8fed2dd800e47698f6f2ae80518c6c1a11341067c00f705a1⟩,
⟨1113,0x36460f907903681b00c1054828010e040,35,0x5e94b3c978e1572466c5dc99c821946558ca99634147643707f894d02ede4dac8ca126721a811645eb904c20ea020803d957000763fb4b760ff434105bb401c9285⟩,
⟨4358,0x34db9ba12585801c00db06402000fe07d0308140040019,9,0x6460dee1aec3ac1a190c8051303098e47⟩,
⟨3491,0x1a9b11206401820ba058028012208804381c40c2051,4,0x211e47586d18db2⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨494,0x1b2307c83c81b00c1054828010e040,56,0x1f4059e45b298081aec469886a0dcb220c68746d18b80177240b4cb699c832346554cab195432a6437034087bb1c8e5e8422c85a133ec67c00f7191031b03b4c7fa0fed34223dbcd0415741ff05bb0b7697e72dcc00e4320144c17ae05188261075010401ecab8003b⟩,
⟨1113,0x1b2208083e41e40e806082c01520a004c024410e07c0388120080018,33,0x15730b4651f0c2d99fa23ba672c7f60cad33ec654cd0299f021b816282cc05a50b6e16d047316ed2fce5b98a260bd7209841d4ab819f833f668007f696ec⟩,
⟨1418,0x6c881fc0fc07403801b40c8050026012208804001f00c204802000a0032005,27,0x1bdc3438750022c04f86d918d830b638d042b8fe51fd81ef472496a31f0c67c0cfd0f96195a32bc658144c17ae67ecd000fed⟩,
⟨1418,0x1f20f206d03601820a9050021c0f8040,44,0x2cc42ae4bd2963414765e385dc936f2ae640b4a3e191a33966560caa195321b853408ca12670b1423987fc16e62dda51305eb904c20ea55c022c8ed303ba07f47f696ec028c00340f70082007601ec01c9285⟩,
⟨1113,0xf907903601820a9050021c0f8040,50,0x6c2075831b035d83100da31fca3fb086a19fa32aa681465699f621b86808cf806810f765f4cbe917af2f42162822c8ed303ba07f47f68ff82dd85bb4bf396e600721900a260bd7028c00348261075010401ecab8003b340667ecd0001ee⟩,
⟨1418,0xfe07903a01b00c105c02c01520a004c824410e040,23,0x4724ada108e29522ee413d10b229945294c99991a2264655ccaa196529a041348fb912a06c42f5c8261075⟩,
⟨1441,0x6c8849610107c832018209803e8184030005,20,0x1c1436f82d181d330b668440ee8e16195a67e0cfd9a000b4a5f9cb7319fa33ec67c0cf485b9⟩,
⟨1441,0x1b2212584041f20f207403681820b0054828013009104381f40c2018,28,0x3f237bcbc715730b4267e8a3e19f623ba672ccf819531c6867a486e05a50b7216d0aba16ec2dda5f9cb73144c001a413083a9570⟩,
⟨3491,0xd9169b432010107c83201820b0050024411008703e8184036019,28,0x1b7c04f02e00a3b196e34ac6bb176f211e475069901d003a66360c2d8ff4342218200ee99fa195a67d87fc16e62dda0034cfd9a00⟩,
⟨6694,0x6eaf6459d012586401fc0e00640304160091044021c10007d0308140040019,13,0x6080eae32bc37b99fa344c6888c6c18681fe86844080800d⟩,
⟨1441,0x1f20f206d03601900c1054828010e040,59,0x73078205172e98634cbca1a1d1bcc18386f39a2133fa3e18d1299fa1f2c32bc65801dd344c2ee4816996d339064f0c8d0db232ac6550ca9885721b81ef4b5199f01b4623987fc16e62dd81900a26104c20ea680008085a10b145bb4ab8045903dc02080a3003b00f62f5c01c800d⟩,
⟨1441,0xf907903681b00c1054828010e040,33,0x166215725e94b1a0a3b2f1c2ee49b79573205a51f0c8d19cb32b06550ca990dc29a0465093385a12dd85bb401c944c17ae413083a808200f655c001d9285⟩,
⟨130,0x7c83c81b00c1054828010e040,47,0x2ae4b1a0a3b177259e4bab902d21a06020bb799c832f864688d3126721a86558cab995432a6368c86e19f028f61a042db97d22f4216842c5045903dc413083a80822ae05bb4bf396e600721900a260bd700f600ec0a31285⟩,
⟨494,0x1b23cd265dc4960fc078038010006102d00e8040011,16,0x33f6372ccfc1a1d343816e0c6c184e09b23b4c7f69a111ede6820cf499e8⟩,
⟨1113,0x3645a6d07f03f01e00e005482641120800308168040011,16,0x1bc236f43ab0752099e636070b0cad342248dca1d99fd33f467d8cfd9a00⟩,
⟨1418,0x1ba9d3765dc4960fc07802400f806101d0080032011,8,0x34381364c270f5e1fd83fb4cf499e8⟩,
⟨1441,0xdd5ec8b58e24b07f03801b409804001f40c205a0100064022008,12,0xc1a09901980a3b09b46888c6c185b1fe868441b78640⟩,
⟨1113,0x1a6dcd265243801a807f03f01e00e807003681740a9050024010006102d0100074020,27,0x6888c6a8ff330966138d0e04d91ebc16842c505b808b20cb45cd19f833f668000f7046017ae67a4cf419e7340a67f4cfd19f6⟩,
⟨3491,0x34db9bacbb892c2c011807d038015209104482000fe07d0388184040019,15,0x191c37b86bb0eae68646d38a3b04c8184c919032d28980dbc3200e48⟩,
⟨3491,0x3647a6dcbb892c3f01a807f03f01f40f907903c01d00e006c02c01520910400184040019,17,0x15462fec59e4a8a9525241848246d198d830b63fd07f69a111ede6820ab817e7⟩,
⟨5491,0x3645a6d07e03c019007c0308168014008,17,0x1a0c04d232ecc5499fe1e7e3db07f60fed340a67f4cfd19f61c2c32b4cfd9a00⟩,
⟨5964,0x6eaf645ac712583f81f40e004001f40c20580248080032008,10,0x65e8a3b34440990c6c185b1fe868441b78640⟩,
⟨59,0x3e41e40d806082a4140040,66,0xd1118d51fe66298c548269341832eccff0f3f1ed85d30ab9832d195a38585cd0ba533f067ecd000da30b704c9c22c9a0533d267f4a3e14d016803920cf419fa339a64dcce2996a32a664bccf399f620321e9c8000ffe2008406c0410146007601ecab815741ff05bb0b7699ea2fce5b9801c944c06de19005eb9285⟩,
⟨123,0x8c03cc1c00a904801c40c0040,12,0x15e018742f40598171a28e8cf819f633f43b185eb8bc6⟩,
⟨130,0x37579ba07f038015209804802000fa0710308100030005,2,0x2cc1673⟩,
⟨167,0x6eac1f80f9074838015209004001fc0e20610240100032005,11,0x67c020e00a72b0468447f687b11da65f9c5eb8101⟩,
⟨326,0x6f5f5eda6d12583e41e60e8070036015209004382000fa0710308150090019,15,0x38246e3119633f41070cfb07b11da65f9c080800d338c6560ce5158d⟩,
⟨1113,0x1b2307c83601820a9050024010e040,44,0x61a117874782c133e00518ce5158d014e3eb0d0e80821c6a1d683d88da71da601ecc6c185b309c3fd07f69a111ede6820aba0ff82dd85bb4bf396e600720dbc3200bd71f1c5f38c149634178c00ec0069285⟩,
⟨1168,0x1af4ce8092c1fc0fc07c83cc1e00e006c02a4140099048021c100061,26,0x37b868709200304c6c1868192c3fd07f69a1120723d7883c0ed31f8e51307c717ce304e60a000696a30f6e1184cf419e9⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨1113,0x7c83601820a9050024010e040,38,0x1530759061a17a031201010b72124026f04611c6867a03db8e4933d228e8cf819f633f43b1cc1584592ae83fe0b7316ec2dda00e41b7864017ae5f38c1498332c682f1801d800d⟩,
⟨1168,0x7f03f01f20f307803801b00a90488180080005,36,0x1b8855c809e0cc0195e56089ab8e2d163816607248b412d4662a4c2d8a3a33e03fd07f69a1133ec3dbcd0419fa1d8e3b181b7864017ae5e90be717b5304e60a0b1a0bc6⟩,
⟨3491,0x3647a6d12583e41e60e907002a40fa0710308140030005,24,0x18f6371877b01cf03a6077c2d10cad2b043d007e38f8e33f660b4c549a11341038d42d28ed32fce5f38cfd19f6⟩,
⟨3491,0x36460f907983801b00b0054822010e07d0388184080018,17,0x195833944128ac68da333e016602da15702fce00347698da7305258d05e30bd7⟩,
⟨4502,0x1b23d7b69b41f20f307482a40fa0610280064014005,16,0x1b8c017c0e98311195a56087a019fb305a6844d04062033f467d8bd217b5⟩,
⟨4951,0x7c83a01b00c1054828010e040,13,0x14d0209265bccac19c633945634ab80bd700764d4c83a8459⟩,
⟨3491,0xd9183e41e60e906c03041600a9044021c0c2040,36,0x33f432bc6e30fac343a049c3de8a3a33e0465871a85c01b466360c2d8da71da63fb4d088f6f341055d07fc16e62dd800e41b7864017ae3e38be718292c682f180069582⟩,
⟨4502,0x37afb21d6309981e00e607203601820b8054828012208704001fc0fa068030810006e018,35,0x2d9054f0efa03d635e469a0ff1170047505dc92ef205a6558c8d1932326064bc7b9912a0b5416b02cc05b9001a4d4c83a991033d22c705a096a333e067d8cfd0bd7⟩,
⟨1113,0x3e41b00c1054828010e040,36,0xbb61c288cb0a3a33e032bccfb185b33f43fd07f69a1130560cbc6d195821e804d5c248107526a6116400695702ae83fe0b7316ec2dda00e4c03980f305e58d05e3003b⟩,
⟨59,0x1f20d806082a4140040,40,0x4c8616c1888613195a28d8d0885a92b0467a4bfc943a2b1a3920cf419fa338a679ccfb07a71cfa3ff8802101b08b267ecbfc0bc6305a603cc03803b06de19005eb95742fce5b9801c9285⟩,
⟨1113,0xd91ea734da19e05f02a414009f044821c0fe07d03901c4082037,11,0x3bd453a81df1cca32b483d107c001a6440d089a08⟩,
⟨3491,0xd9182000e40710370124060011,6,0x4bb84d019ca63bcd089a08⟩,
⟨4502,0x6d43647ac8d4d83e41b00c9054821c10007d03881b80a0030,13,0x119f301034c87828d501e123d204bb897b2ae063bcd089a08⟩,
⟨1113,0x6d43647ac8d3769b73a39bacbb072033c0f9074036017c0a9050026012008704001fc0fa072038810406e021,21,0x11b31aec488c26b8db2232c32b46d18459127823b4073878908c267ec0069a11341067d84c58a4b⟩,
⟨4951,0xd91eb235379ba0cf064017c0b70580280130091044021c10007f03e81c80e204902080dc060021,19,0x4ab83c891c7218834c86d90e6512d825dc53a8f201dea33940ef800d31de6440d089a08⟩,
⟨1113,0x3647a6d12504041f20f2070036017c0b0054828010e07f03e81c40c0041,44,0x12ce36206990d7621a24350656935720ea1164398898b33d216e02dc827a32f864ccc94994132ae654c3b09a0d14963e1473919fa33ec55c07fc19ea2fce28ecb1a17e81d9067ec76505fe2b3c63bcd089a08⟩,
⟨5747,0x6c030416e0b00548280132087,2,0x88f827a⟩,
⟨1113,0x7c83c81b00c1054828010e060,24,0x8b23fd07f68f6f34103b24cfd19f633e067a42dc96730bfc55d0b7616ed18903134b1a17e8189c00ecb730039⟩,
⟨6689,0x7c83c81b00b705802a410c037,10,0xa9596592a785674bf98ab5200640087ff1285⟩,
⟨6693,0x375797608083e418209804801c40c2041,11,0x130038284610ef628ecbf40c4e2dcc2d647f696ec⟩,
⟨6694,0x33759a308083041520910438184082021,5,0x108c0da01ea836b0c4d⟩,
⟨6695,0x6eaf5360fc06601cc0c2041,3,0x34c85f68f93⟩,
⟨6696,0x1b23d4d84041f20f206082a41400980438184082018,36,0x195c26800ed898b1496689c8ea108f133c1c14d13104c20ea6894cf485b90b7055c0cf517e7189028ecbf40c4e2dcc0034acf0f6f2ae868447fa16ed16b23fb4d0416ec⟩,
⟨6697,0x1b23ce883f015208904381fc0e206102080dc062019,15,0x292c4c58c09195c099083e032d010c3fb42ea813f30b66844d04000d⟩,
⟨6698,0x6c8f4db9d106401fc0fa071024010406e031,6,0x7c98a4b33f6262c6568cae⟩,
⟨6697,0x6c8f4db9d112504041f80f907903801b00cf05802a40fe0710308104062019,38,0x6dc835f343a292c6d91a272430418c8d99a2a16d66720cbe195632ae4830d148ff822f80218acf0fed31b02958cfb013f024e17540069a212c6828ecbf4185b342268204830929⟩,
⟨6696,0xd91e9b41f20f206c03041520a0,50,0x5b59a1a339067ec8eb1956195a413084790dc134041d40da99e9345226784d78705027e1754d1419f62ae03fe0006967308b26884b1a0c482b3c3dbcaba185b31306360d088b591fda5bb052b0ff434105bb451d97e8189c00ecb730039⟩,
⟨2462,0x6c8c1f20f206c03041520a0,43,0x689c52591d411dc423c8260929120c26784cf90750e0a06d43de99e933e068a05ac989830b63fd07f69a111ede5678d0415702ae83fe0b7616ed001a59cc22c9a212c6828ecbf40c4e2dcc312001d8039⟩,
⟨1790,0x1babd6469b41f20d806082a413009004381c40c2041,48,0x244465f469911b324c241f06a68cad166c35d809f898b0dfc16e0cf48929120c68940da8ff833d45f9c624117c2c6867e0c4c0a561fe85bb47d387050ef62d647f696ec14765fa062716e6007267ec006985b342255d0cfb1285⟩,
⟨2463,0x3757b22d6383f81f80e0040018409203e01d8080022005,8,0x1b7c1d480e987400e7e133cd088fed⟩,
⟨6693,0xbf02000fe07a030815c07c037,2,0x5460b67⟩,
⟨2463,0x1babd9169b449410107f03f01f20e807003601600a9053026012006102080c4030005,36,0xcd837986f00dbe344a2dacce51261195a267c31c8b3613cc12dccf484610b7216e07fc19ea2fce67e0cfd9a001fda6424c881a1114ac3fd051d97e80ef667e8cfb1285⟩,
⟨315,0xdd5ec8b4da0f906c0304152098048021c0c2041,43,0x147c6df007816d60990ce5013b24c241f00a081270202267c37f19fa33ec3fe06240a4222f858d00430a561fe85bb47d387050ef62d647f696ec14765fa062716e6007267ecd00000d30b66844aba1285⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨315,0xdd583e41e40d806082a4140090,68,0x1cca4ef0ab3866e0d043c10657857c0c7203f8cfd028f166c2798247030d0bec04047a70f6d08c216e40da99e822163024cf481ae181006e4cf8013b1f4e1c143bd931a1f8e55d07fc0c4d148459cc22c8086001a6884b1a0c4833f668004cf185b31306440d088b591fda5bb052b0ff42dda28ecbf40c4e00765b9801c9285⟩,
⟨1166,0x1babd4e69b73a010107c8304152098048821c0c2041,17,0xcad134004fc38285b90f7a67a451d97e8189c5b98006985b34222d647f696ec⟩,
⟨2463,0x36a1ac7d3767442fc17c07c83a415207f03e810406e031,6,0x4c58a4d1ec45654ac999fd⟩,
⟨2463,0x1babd3683e41e40d806082a4140020,55,0x35d8847874823a836f869901d303a038585b599c832ac4830826099f195a268038295701ff000348be19f831b06424c881a1116b23fb4b760a561fe85bb483a9a0d1f0a3e44cfd19f6091c04eccfd9a00133c1164b399a212c6828ecbf40c4e2dcc312001d8039⟩,
⟨6693,0x337410106082a41300910438184082021,3,0x16e4d1305d5⟩,
⟨6694,0x1b50d63e9b02fc17c07c83a415207f03e810406e031,8,0x11dc24a44830a4d1ec45654ac999fd⟩,
⟨315,0x6eac1f20f206c03041520a0,57,0x1ab0c1c430c6df1658156e2dac4e699c832b06558ca9920c344c68347c28f9133f4049c65785b0037267c04d009af133e1c14d129075027629585ac99103212616c7fa0fed34225bb0b7697e7189a3130006917c2ce61164d10963414765fa062716e6189000ec01c899e⟩,
⟨870,0xda76c8b58f9d012507e02fc11807c83a01b00d604c02400fe071030810406e00a,12,0x2f703c60bd28a731b8636f81b30ad51484680c98d1285⟩,
⟨2463,0xdebed3b4dd9d1cdd067817c0b7050026012008704001fc0e206102080dc040018,30,0x7800f1f12ac2dbc73280cd1278422836808ed0836030848500a10e061c4826c84c008c216e42dc19ea1484003498d184e313063bcc880a56⟩,
⟨2464,0x6f5f591a9b13387201d00d8064822010e07f03a01c40c205501f00e0040019,12,0x1aec2d94831857c1a6413940f3060e30b66440080800d⟩,
⟨2923,0x1b4ed916c8758e24a0fc05f81f20e806c03580fe07102b0150082037,7,0x5ee078c17a514e6370c6df1a03⟩,
⟨2463,0x6d3b645a9b12508743f01c807f03f01f20f207403801b00d606482f8140098048022010e08003e01c40c2041,43,0x4ef073294530ebc1a6c2ba857d1bc41184272978e13400cc030701151bce2dac0938101133e0d9852b191031b0616c7f28fec33d45f9cb1a0a4214765fa0043000d33f067ecd00131b26341deccfd1941⟩,
⟨870,0x6d3b645ac7ce8099c4941f807f03e41d00d806b026012007d0388184082005,19,0xd98c2b990a1fe66250c4918980e2a02cc26004610b7267a0cf48a421476021898d877b⟩,
⟨2464,0x3753ac8d4d86a41f80f907903a01b00c9054821c0fa07203881840aa04101f00e0040011,9,0x1a1e3010684c8d30de01bce55c026004d9⟩,
⟨4291,0x6c8b58e24a0bf047823410e04001fc0e206102d015008203a01b807001e006,8,0x42a362049e063214a036f83248a56⟩,
⟨2464,0x3753b4ed916c8753624a0fc06a41f80f907903a01b00d606482a410e08003f81f40e206102080dc040011,27,0x2c908618a8c1bf037dc5b589a00182618cc2e184230d26428050989331241c5c38384d909802908008800d34003e44cfd0a56⟩,
⟨4291,0xda76c8b643a9b12507e035214107c83c81d00d806b032415208703f81f40e206102080dc040019,19,0x6878c040b44234c37806f38b6b024e615cc82190a3128624cc491570001a6800cfd0b59⟩,
⟨6686,0x4600fa06102a80f00700370190080032005,10,0x3c051a0a0a09901a00de61bc018380430101⟩,
⟨251,0xda76c8b53624a11806a41fc0fc07c83c81d00e006c0324152098048021c10007f03e81c40c2041,44,0xb8036c8c6b063623466438c858dc316d636f8d0f0127166c279807d898b1252241838910c3020216e023089a014ac67a8bf38a421476680ccfc19fb34004c6c98d077b16b20d988cd9634339467e800697e8⟩,
⟨2464,0x6f5f4dd9d103e81c40c204101b8080022005,6,0x47c071501ce13005211898⟩,
⟨4291,0x1bd7d37674416e07d03881840820370180080032005,11,0x1ac14783a702c815cc47c07151484616cc4c0101⟩,
⟨251,0xd3683e41e40d806082a4140090,60,0x1b7c687839909e61316266486181270b7011844d0185b1fe603ec1b30b59133e466cd0619ca32fa654ccff126122ea41f0cfd0cad33ec3fe0b7616ed33d45f9c6268a4222f867e0cfd9a00133c077419781fd0276003498d877b08b259ccd108a3b2c685fa062716e6189000ec01c9285⟩,
⟨870,0x3753a6c12503f81f808003e01d80e206102b015008203e01b80c0058020,14,0xc7f8db8162c3f785b48b7516e824f04770703322062607f28fec⟩,
⟨251,0x3e41e40d806082a4140090,56,0x14e63bbc6db190a1fe63c487c39892313013e838a8b5906cc15c42be009001320a3c13d8717061a136405984c00c1c1844301810108c216e4cf419e9181067c007d877b26363fe0b7616ed148459cc04301fd027611640069a212c6828ecbf40c4e2dcc312001d8039⟩,
⟨870,0x6eab645a6d12506401f80f907403801b00b0054828012208704001fc0f80710308120082020,33,0xa5016d61d40c8818d81fd836106c41a0c340a36986bb19fe33fa466c86890d433f432b4cfb19fb340065f0cab99c832ac483083a917c2c68295851d97e8⟩,
⟨2463,0x7e036c0f907403601ae0be05c02dc14c087,5,0x13c22c585944b27110e⟩,
⟨4291,0x34d821d07903581820b704c024410e06102a810406e019,7,0x43200d6178e0c1c379c0069941⟩,
⟨6694,0x1baad916b1c4941f807e03e41d00d806b01fc0f807102b0150082037,7,0x64405b58fec34186814cff19fd⟩,
⟨6696,0x6f5c10007f03c01c40dc06102f014009a04802080dc060028,8,0x109829d45ba095612d86440c778a56⟩,
⟨870,0x7c83c81b00c105482800fe07c,67,0x29cc78d190a2f706348bd2874d1b8836fcd011a0a340a3fb0d140d841b1035f469a0d781334434486a0caf33f4689886181270c0616c01b30fc711cc3fe0b76099e03ba07f4d1296732fce4130cbe1957133e6720cab195f32a6483083a80fb065e04ec006845922f8688451d8c482c685fa062716e6189a00ec01c9570⟩,
⟨870,0x3e41e40d806082a414007c,53,0x74d1b7e34d06bc01272186434486a05b0195e67d8cfd19fd31b0616cd028fe61fca0d987fc16ec2dda0774d1296732fce4130cbe1957133e6720cab195f32a6483083a80fb065e04ec006845922f8688451d8c482c685fa062716e6189a00ec01c9570⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨2459,0xd3683e41e40d806082a414007f,55,0x2940c85099b31a4684c3ad8d501a9036106c41a051a6436986bb0f9133fa434486a19fa195a67d87fc16ec148467ecd00099e03ba07f4d1296732fce4130ab8197c32ae483083a80fb22f80cbc09d800d08b26884b1a0c4806cc295851d97e8189c00ecb730039⟩,
⟨2923,0x6eab645ac712507e01f20e807003601ac08003f81f40e206102b0150082020,20,0x13681c1c3ad8e4c312e6358c82190f321c642c5b58e391c7e38dcd060dbe33fc67f451d97e8⟩,
⟨2459,0x3e41e40d806082a414007f,56,0x31d862544b38d880e2434d06bc099a21a2435065799fa16d6049c86186030b60266c52b0ff8148426780ee81fd344a59ccbf3904c32f8655c4cf99c832ac657cca9920c20ea03ec197813b001a11648be1a2114763120b1a17e8189c5b9862680392ae02d641b3003b⟩,
⟨1867,0xd9169b439019e0c803f81d00e006c03581820b7058028013009104382000fc07d0388184090020,18,0x6f7874b0ea663607f98d48340a34c86d30d7633fa434486a19fa195a67d8cfd9a00⟩,
⟨2923,0x6c8b58f9d012503f81f20f207403601ac0bc05b82c01520a004881f80c205602a010406e019,32,0xb861b4834e108c292046e8a8a8ab72fe861a0b3c97b81fe65e94d028dc31b7c67f4d01904c2ae06560c8d195433906558906107522f86884cf49285⟩,
⟨3494,0x37afa6c04001f409a04101b80c0040005,8,0x125e23b83818712032a62605210b59⟩,
⟨251,0x1f20f206c03041520a0,67,0x25ccc760c1531aa634c3a68dbf1f2a68147f98da61aa035206be8d341af0266886890d4195e67e85b581272186180c2d819f00e96266c1b3099f339065f0caf994132ac655cca9920c2098689483a80fb03fa0cbc0ee813b133c1164b39917c001a6884ab80ff82dda5f9c6240c4d189828ecb1a17e8189c00ecb730039⟩,
⟨315,0xf307003601820b005482800c0041,12,0x33e067a4cfb05b92ce667e82ff0e7d1d8c58d0bf40c4e⟩,
⟨870,0x1f20d806082a4140087,40,0x13161c342471a250dfc292c7aa182b33f43fd07f699f603ba06e464e11742ce645f00068fc72ae85bb0b7697e7147658d0bf40c4e1f1c5fe0c07980733f660b409d80fb189000ecb730039⟩,
⟨59,0xf906c03041520a0,35,0x292c4c58ff41fda1c3ccf48f5433fc60accf419fa33ce67d83d4900420360d9809d97f83064603cc038f8e01f628ecbf40c48189c00ecaba16e62dd85bb401c9285⟩,
⟨251,0x69b84960e806c030417c0a9050826410e036,2,0x5079404⟩,
⟨870,0xdd5e9b41f20f206c030415209004381fc0c0036,52,0x33d267a051b0461233639b8103956b1c5a25f06d9106b20f832b4aab00fb28f86720ce5995832ac654c3b09a0d1f0a3dbcacf0e721d9267e8cfb15702ae83fe0b7694e628983b20cfd8eca001a3fb4b76185b34223a405eb8c442dcc538c01d8039⟩,
⟨1113,0xd7a6b1c49611807c83c81c00d805f02dc1600a904c021c0c0036,10,0xcaf8a252a565944887159e040e3b24006917c⟩,
⟨1166,0x3535a6c12584401f20da06c02c015209004381c4040008,8,0x57a547825f0b4108c267a0cf499f0⟩,
⟨870,0x6eac1f20f206c030415209004381fc0c0036,43,0x5674a95996432be2894b28910e2f30379cab30e2c1ede1238cfd0459061a118471699e822f816f072499e914742eb4cf803661d2055d0b7307cb29c653981b7864017ae311001d8039001a6138c2d9a11⟩,
⟨1790,0x6c8c4cc24b0a401fc0fa07102a8124032005,4,0x2ae433001b78640⟩,
⟨1867,0x37afac7133092c1c007f03e81c40c005a0248080032005,8,0x1b6604ac37f0ce5198062a47648e72⟩,
⟨870,0x37560f907903601820a904381fc0c0036,52,0x2df45d5c8d8976f234c4dbc8768cad0e9665f0cab947b2f4248307168f6f2b3c116476499fa22f867d851b19f01c8841d49a41339267c4ca82cc836630b63fb4d0895742dd85f9c3e594e329cc51305eb8c4400763b20cfd8eca2dcc00e40068a3b⟩,
⟨251,0xdd503e41b00c1054821c0c0036,31,0x657c512952b2ca24438bcc0de72acc38b08be0e49147467c0cfb17d333f403ec7658ec91ce868207e394e329cc2f5c622003b1d905b9801c800d⟩,
⟨251,0x7c83c81b00c1054821c0c0036,5,0x3661fe803ecb768039⟩,
⟨870,0x1babd91e9b41f20f206d03601820a904c821c0fe060,42,0x6d9119620d632b46d1893c11da039c261107808c44fd4a0213fa1ff05f9c5eb8c441d900034d088a4b01f665603b09a0d1f0a538c01d8fed2dd83dbcaba159e1ce467e8cfb19fb1d945b9801c9570⟩,
⟨870,0xdd5ec8f4da0f907903601820a9048021c0fe060,75,0x65848099f21a824a6458e99e91a645c3095c8c722d4467a0a8a9222243e4768230906c236839b8103956b1c5a25f06d9106b20f832b4aab03661d203fe0a728ec8001a616cc5b1a11149603eccac191a32e26550cbe199132ae6720cab147c3396654c3b09a0d1f0a538c7f68f6f2ae8567873919fa33ec67ec76516e62ae05bb0a260bd7188800ecb768039⟩,
⟨1113,0x358e11807001800b404901b8080032005,5,0xdb30c0804f00921285⟩,
⟨1867,0x9984961a907d03c81d00d806482a4122087,11,0x4698b7d11a323625d5c9b799582ede43b4cbe1957⟩,
⟨870,0x6eaf647a6d07c83c81b00c1054821c0fe060,58,0x55b938924145454c0413a3234c5e847168207233645f0b1a074b195a1164722107526724cf8995059906cc51f0ce419cb32ac654c3b09a0d1f0a39c8cfd19f62ae05bb4bf387cb29c65394a260bd7188800ec76419fb1d945b9800680fb1fda5bb001c985b342256787b79574⟩,
⟨190,0x3757b2307c83c81b00c1054821c0fe060,40,0x33f40a7c24700be0d5e0c3434384610df404042f40e2d33d006a82de0e492fa44d20cf499f006cc3dbcaba16e60f96538c1b7864017ae311001d800d01f63fb4b760039309c616cc341a11⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨190,0x1bab07c83c81b00c1054821c0fe060,36,0x1741abc6ed068715e0118437d05e82acc67a00d885bc1c924d20cf48bad33e067d8be999fa1d963b2405f186830b63fb4d0896e62dd81f2c5eb8c44007600e400680fb⟩,
⟨251,0xdd503e41e40d806082a410e060,45,0xba0fe21a1c00b0c681bb402a80470af030ae618cc251849091c0c3423081010bd05598cf405bc1c924d20cf48bad33e067d8be999fa1d963b247359a081f8e5b983e594e306de19005eb8c44007600e400680fb⟩,
⟨190,0x3e41e40d806082a410e060,5,0xbe1fe803ecb768039⟩,
⟨190,0x1f20f206c0304152060,39,0x6884b1a0a3b09c06870225184e266867a4d08947c2d4416ec5a019e81ede6820ce6993733ce406473f1000200802f8aba16ec2dda5f9c3e594e328982f5c622003b1d905b9801c9285⟩,
⟨190,0xf906c0304152060,17,0x49000f6616c0068f6f342239f476394f4017c55d0b7316ec2dda311001d8039⟩,
⟨251,0x6eaf4db9d013303e41b00c1054824010e071,41,0x17262ede34c86958d480eb6372c8ca06f7343a2e0c34384da290e1af8230820033d05f48cf494e317ae3fd0041000d1fda5bb07698c442fce5bb43b118d834225b983e5803b017c3fe001c99f6⟩,
⟨870,0x1a6f0b003a01c00d806482e01600a904402000fa0710308168040019,10,0x6d2197d343a49a06e59a0d33f667e4cfc1285⟩,
⟨1113,0x1bab13303e41e40e806d03601920c105b82a4120087,29,0xd591a564c64bb791b329fe4894a8a96582cc45e94bc991942ae055d0b73195332fa66488cd99ca24c248308be107c29c600ec01c9285⟩,
⟨251,0x6eaf647a6d07c83c81b00c1054824010e036,39,0x4c24a6514a508b2652ccab920c22f828d81b3107c0838686007d957029c62f5cacf010101043fb4b760ed318885f9cb76800d0ec428ecc6c1a112dcc1f2c01d8f6f2ae802f87fc0039⟩,
⟨1113,0xd36092c2200900388184040019,8,0x8c267a018699e9058267c01b78640⟩,
⟨1166,0x1babce803f0142098048018406e005,6,0xa438200036267a4c2d9a11⟩,
⟨1168,0x3757ac8d4d89982020f9068832418204c,4,0x2e4c5dbc6990d2b⟩,
⟨1168,0x3757a9b133092c2020f906883241820710308168040019,20,0x2e4c5d5c6bb0d791b083f603ad8d4d1a901240d0d0db21ff05b987f696ec1fe85bb4c6c1a11⟩,
⟨2428,0x24b07c83a01c00d806803241600a90508260120087,6,0x9849949299452948ca9194⟩,
⟨2458,0x34dd9d107f03e41e40f007403801b40d8068832417c0b705802a414209b04c024010e01b,33,0x15a125b8571033f976e26324c248d9909629fe408491295152cb05964b3117a52f2655c0ca9995632fa6648cdc194b32ae466cce51261241845f083e1285⟩,
⟨2458,0x3757b2307c83c81b00c1054824010e05a,47,0x4c24a6514a51334652ccab920c22f858d024803662ae05398320144c31b067d883e048e12f8107038500fb30b61164c27010101045bb40068fed2dd868443e597e71ff03b4c7b79574017c56785eb8c4429c600ecb730039⟩,
⟨251,0x1babd9183e41e40d806082a4120087,32,0xeb426686d9097c08381c2807d8459020202087fc16ed2fce5b983e594e317ae311001d800d1fda5bb001c984e30b66360d08959e1da63dbcaba00be⟩,
⟨1052,0x3757b23d37899849610107c83201820710308080032005,10,0x7d60cbc195c3e3c1b786401fda5bb07fa16ed⟩,
⟨1052,0x6eaf6460f907403601900c1054824410e036,44,0xd0c1bdc35d93340eae68648830da7289e64d4ca9920c22f828d820e06131ff01f2ca71944c017c00347f696ec1fe85bb4c6c1a111ede55d02d790751c884ce4bf396e6267c67c09a40bd7188800e401d8a3b⟩,
⟨870,0x1babd9183e41e40d806082a410e036,38,0x3a5920c28f645f08ca0a3609200d9820e0a3b2ae03fe03e594e3289802f87f696ec31b06844acf0f6f2ae816bc83a8e4426725f9cb73133e33ec67c09a400fb17ae311001c803b⟩,
⟨1052,0x6f5f4da0c803e81840b40370100064014005,9,0x4ed00f067ec1320cad0c260404385185b⟩,
⟨2458,0x1babd9189981f20f206c0304152087,36,0xe964370a3d868123281240ab814e3289856787b7957433ec10701b319f02690391099c933e0b5e03ecbf396e61fda5bb0d08800d017c0dbc3200bd7188800e43e5803b⟩,
⟨2459,0x375619a07c83681b00d606703241820a9048821c0e2048,31,0x36204b38d321aec26c49b597ab2668465071a8ff829c651307f696ec1fe85bb4c779a111c884ce4bf396e6267c67d8cf8134817ae311001c803b⟩,
⟨251,0xdd5ec8c1f20f206c0304152087,56,0x156e4e24905151530104e848d317a11336466c8769935339465f4cab195432a64984906117c2c68266820e070a06cc67c0722107526904ce42d7933e01f63b4c7b7959e2ae055d0bf396e60f96538ca72836f0c802f5c622003b017c00347f696ec0072616cd089285⟩,
⟨870,0x6c8b4da16007003200fa06102f0168040011,6,0x2678757195a3858cfd9a00⟩,
⟨2458,0x3757ac8d4d89984961c808083e41d00d806483041100870308178040011,15,0x418cbb78d321a5635203ad84da1ff05b987f696ec1fe85bb4c6c1a11⟩,
⟨132,0x1bab07c83c81b00c1054824010e018,83,0x4b7884a0d761246361c49d8f4d163a3c605b786812cb23e809e191ea2754479c8cd910922f858d04cd193332aa655cca9904d339465f492d03660dce1bdc7b58e4416761b4050790781da602109fa93fa33f41620d0a99f6018267c0cf7842c0b7855c0aba0ff82fce5b983e594e329cc1900a260bd7188800ec05f000d1fda5bb07fa16ed0072616cc3418d832206844cfc19fb340003ec98d1285⟩,
⟨132,0xdd583e41e40d806082a4120087,33,0xcad12f868906d91a2233f467d8cf8119c040c18b404215741ff05b983e594e317ae311001d80be001a3fb4b760ff42dda00e4c2d98d8342267ecd0000fb⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨132,0x6eac1f20f206c0304152087,59,0x2adc9c4920a2a2a60208c093a12c6828ec8d3121832ac65503a590dc28f61a04bd091941f5032b4d120db2344467e8cfb19f020ea4d2099c85af26540210cfd9a0001f66360c2d8ff41fda68447e395701ff05bb0b7697e72dcc1f2ca7194e50c8051305eb8c44007600e405f000d⟩,
⟨251,0x3e41e40d806082a410e018,18,0xaaa85bc0b32538c5eb8c4400760cbc76981fd0072003405f19f833f66800d040084⟩,
⟨518,0x7c83c81b00c1054824010e07c,20,0x33e06880d0f8ff82dcc5bb0b7687cb29c6311001d9a08065e3b4c0fe80840072003405f00fb⟩,
⟨591,0xd3683e41e40d806082a4120087,40,0x8c267a012799e9343665f0cac1957231e68306d919fe12f867e865699f62ae03fe0b7316ed0f96538c5eb8c44007607741978ed303fa00e400680be33f66800d04008401f64c6c98d0206⟩,
⟨518,0x3e41e40d806082a4120087,62,0xbb797261a2834d04be0f891a9032bc6db075b147667e814c06f703626874d110687290e1364060830d03fe1184c6a985730c63fcccf4184b30946124c24184e1c9267a422c99f0049e081898d8ff82dcc5bb43e594e306de19005eb8c44007668200ee832f1da607f40420039017c040407d800d⟩,
⟨591,0x6c8b5360fe07e038019c08003e01840b405001b8080032005,9,0x1270ea26360c2d8fe51fd86814cfe99fa⟩,
⟨2428,0x3645ac70e405841d00d806b032413008804381f40c205a02000dc040019,19,0x1e013205171bcc37803100dbe2f42049cd11985731a8634c1b7864017ae680c080800d⟩,
⟨132,0x1f20f206c0304152087,60,0x24e616c6df0ff3343a68884be024f233635f4b1a0a3b1aec1d2c876944f339065f0c9a995632ae654c86e9a0533fc67f4cfd0cad33ec67c0722107526904ce499f020601f667ec7699a0003fa0cbc0ee9a08010855c07fc16ec2dda5f9cb7307cb29c651305eb8c44007600e405f000d⟩,
⟨130,0x3757a6ecdd03f81c00a905082000fa0710308100030005,3,0x2082cc8ed3⟩,
⟨167,0x1bab07e03e41e60e006c02a412008704001fc0e20610240100040019,17,0x146014e1164006984e1c6a1d88be71a1d31b068447f68da72c682f18c148bd7⟩,
⟨130,0x36460f906c0304152087,44,0x920465065699f633e04d200538fac0104369c3b10f6f2ae83fe0bf396e60f96538c1b7864017ae02f80068f8e2f9c60a4bfc180f300e67ecc168fed2dd83fd0b769634178c311001c98d8342253d0042003b⟩,
⟨130,0xf906c0304152087,19,0x12389a40a3a175a67c0cfb19fa305602085e314f401080034b760bd7188800ec01c80be⟩,
⟨132,0x33759771258304142091,3,0x51f899c933e⟩,
⟨57,0x7c83601820a9,49,0x1a2231aa3fccc25984e343813647aa85a10b1467e0cfd8f9134000c340f704600108681431699e933fa16ec5a00e4833d067e8cf399f62032401080d8082017c0dbc3200bd718881f2c01d99ea2fce5bb4b7616e61ff000e4aba1285⟩,
⟨130,0x24b07c83c81d00e106d03041520a0,13,0x127029bc4974cb517902cd25ee8ab816e62f5a5e7c01c9285⟩,
⟨167,0x19bb12583e81900c104f027013009003881680b000a,7,0xcac13504e0195c1388cf68452⟩,
⟨251,0x12583e41e40e807083041520a004801c403000a,12,0xb6e029ca3d94ca294a391c04114362e7438ac01c944c⟩,
⟨326,0xda86c8c4960fd07c83801820a9050021c0c0018,35,0x148ccaa8105177867c8ab58876163a16e02d285b40b0250c85d996ec11cc55c001c800d34226820320144c33f467d8cf805981ede55d06270ec833d45f9ccfd8eca⟩,
⟨518,0x6c8f4da24b07c83c01c00d904c82400c0005,22,0x6de81c701e603c02290ce5299452947238cad1d32508c7158f6f31526844d040e7233f467d8cfd8eca⟩,
⟨518,0x6c8f4da24b07c83c01c00d90480180030005,26,0x7801c719ca32b4b9a820708c238b4ab585b80b6e169410319fb33d439c876517e71c563dbcc2d98a934226820cfd19f6⟩,
⟨251,0x6c8c4960f907903841820a9050024003000a,4,0x1f656787b79574⟩,
⟨251,0x364624b07c83041520a00480180030005,31,0x71c6e300f001e6118471a85b80b4a67a8cf70cb11e6260b0be700fb286c5ce810319fa33ec67c02cc0e2b007202187b7957431526844d040c4e⟩,
⟨815,0x34dd9d108003e41e40c105d02a414008702000e806c02c,7,0x46245dd0a3611f421d84731570⟩,
⟨1168,0x6c8c4960f907903841820a9050024010e019,35,0x3d86760cae065e17a00738b3f01643fb4053845228f61a045d994ca294a5f4872380822dcc5ce87158039010c00347b7957430b66844d04064028983138316959e⟩,
⟨1418,0xd91e9b73a024b07c83801b20710300064022005,19,0x32b44ac173503e239c810399fa33ec0218c2d98a93422682031699fb1d9438b472497d2⟩,
⟨2428,0x6c8f3a024b07c83c81820a9050024010e060,28,0x23122edc747887714741628132030d08c267a03e396a333d223987158039010c3dbcaba185b34226820627062d2b3c124007d800d⟩,
⟨2458,0x6c8f58e24b07e83e41e40e006082a41400900300168092005,33,0x127024ba5a88ce395a008c259acbd70958040e55ac7168bb32dd855c001c808630b662a4d089a08189c18b407d959e1d90078c7b79574341a3e147391285⟩,
⟨2459,0xd91eb1c49610007c83c81c00da06082a41400900300168092005,30,0x938125d2d44671cad004612cd65eb84ac02072ad638b4ab80039010c616cc549a11341018b407d959e1d90078c7b79574341a3e147391285⟩,
⟨2459,0x6c8f3a224b08003e41e40e006403041520a004801800b4005,23,0x4974ccc087627d01a04bd797a11336239801c8640289818b407d959e1d9067e8cfb0cad33e067ec7651285⟩,
⟨2458,0x36479d112583e41e40e006403041520a004801800b4005,39,0x1082f4064708c228ec08909580dfc55ac7fa0ccc2dda3fe04cd8fed13340c446568e2b007202187b7957430b662a4d089a080c80513031680fb2fce3b20cfd8eca1ce467e8cfb19f0⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨206,0x6c8c4960f907903041520a0048021c0c005a,45,0xff8019c0cbc51d88ed04c8039c1868fed08a4270c3e2947b0d022ecca6514a51c5a2ccc1039735133438ac01c80861ede55d0c27185b31de6844d0406402898313831697e71d90124007d800d33f467d8cf8097c⟩,
⟨206,0x364624b07c83c81820a9050024010e060,51,0x134017a8cad1ff05ce05de195832aa148ccf90876163a0c3436404611b8e196c3358e48137037dc6ef8e47019c68347c28e7233f467d8cf8097c33f63b2876417e709202398ab80e2b007202187b7957434226820320144c189c040407d800d⟩,
⟨815,0xd37674049611808803e816c090038816003200a,14,0x47384b1095e099015f030d08c267a03e399e2168267a43169634⟩,
⟨206,0x1b2312583e41820a9050024010e060,38,0x6bc8c771a1c3bf00e301c8039e0c08661031133f43cc465899f633e00cbcb9d16341cec01ec5e318292f9c033807d8c4e1f8e38ac01c8086001a3dbcaba184e30b662a4d089a08⟩,
⟨251,0x3647af6d6383581a807102c0124022005,9,0xf019ca071c7c58dc331526844d0400f3⟩,
⟨1168,0xd9183e41c20da06c83041200710300104030005,30,0x13c8783013a0bd46728e3e1c6a03ec26004d0061e11842dc19ea33da32c473b0fc7010c6138c549a1134105eb4bcf99fa33ec3020a1b0e2b⟩,
⟨1736,0xd6467441f20f207083701820bc05b82a414009004381c40c005f02d015809c04902080b8042011,30,0x48783b50122071841698cf2eb234308b786c51d0e52e836b878911cc5b98cfa99ea33da09a8268030f010c00346bb19f6181050d87158039⟩,
⟨1736,0x6c8f3a20fd07c83c81c20db06082a41400900438180092011,41,0x8ed01201c0c13c86c81b1024f053b8b741f263e247c402f5185229587fa17c92c8c5ae0c27189832206844d040a3b2c683b382600bd7019c03cc13504d0061e02180068e2b0072391c7b79574⟩,
⟨1736,0x1b2307c83c81c20c105482801200870300124030011,52,0x12782dd07fa13bf2c4e20b443b116f221652e8a4a07890b0e1c4824002f511f030a00738b591fda1b20cf519ed33ea09a826004d0061e2398715808631306440d089a082c68290851d8ece2dcc67a42dc94361c8e12405eb80ce1ede55d00068039⟩,
⟨2428,0x364797713383f41f20dc06d830416209804001c409204101800a0030005,18,0xce8943f2dc8162c0dd162710ea311cc4c1a11341028ecb1a0f8f33da67a82dc16b8⟩,
⟨2458,0x36a1b2308003e41e80f206082f016e0b0054828010e037,4,0x155e4624aaa159e⟩,
⟨2428,0x6c8f2ee26707e83e41e40e106d83041520a00438124082018,23,0x25f04e7899a2f925ae04730a3b2dcc67b8104973a001a30accfd99f833da67a82dc1436007258d07b79574⟩,
⟨1419,0xd9183e41e40e106082a41400900438180092018,59,0x29d47328ff41d765590cd414440b1606e8b138875188e273c4cd14940b0c1ad872e81d21dfc379810281e11fda25f06e58c2b33f63e3ccfc020933dc67b4cf505b808c21b204730e2b31306440d089a08147658d0767173a2dcc50d8bd6979f1c8e12405eb80ce1ede55d00068039⟩,
⟨1736,0x36a1b23d3703f41f20f2070836c1820b7054828010e08002080dc030011,31,0x5110a2c99d60b0e5b90240169f2c4e295843b0c471fe82668be49646306a5ae04730f6f2ae86260d089a0814845b98cf485b9286c00e4cf519ed⟩,
⟨1419,0x6c8c1f20f207083041520a0048021c0c0018,40,0x11f01c480738b591fda1b2026004610f4c68342dc0f8533d430ac7c999ed33f632b8656858b092067a460405b9286c5ce87158039001a3dbcaba189834226820b1a0a4214763b385eb80ce⟩,
⟨1736,0x6c8f5ec19c07403801b60d606a030413209004401c40b004902080a0022005,20,0x2520526c34e0d34011e0f5c01b027933d21d9ccf819f633f403ec260030f010c6138d089a08⟩,
⟨2428,0x6c8f4dd9d113383f41f20f206082a414009904381c8092041,26,0xa2081ba10ec2ae455b899a28d05924b7616b811cc28ec89799ca33ac50cc89816342b3c00e40f19a0d1f0a3dbcaba000d⟩,
⟨1736,0xd9183e41e40e006082a4140099048021c0c0049,64,0xf1845a481d8d76326632e0cab89771cca1c3082b8f2014ea262c7828f01149607847f6897c18523fd0ab201e3341a33947c28e7233f467d8cf819e933d0118436408e61c5600347b79574313063bcc881a1134102f5c51d97e71d903b307651078285450b0a1991300072650cc9e912f2b3c58d076700ce⟩,
⟨2428,0x1b50d91e9b04481fc0fc04001fa0f9079036c1820b7054828010e037,12,0x28825a7c43b8ab9156e2668a341649306a5ae0473159e⟩,
⟨1736,0x6c8c1f20f207003041520a004c824010e060,50,0xa6493bc28d824fcb2e164118502d643868fed12f81cc42600461341a67a07c299e91ce41d9ccf819fa195a32bc364194328666770ceb19ca225e44c088490782846239801c8f6f2ae86260d089a0817ae28ecb1a0ece019c5678cfd8eca⟩,
⟨2428,0x1b2306081c80e20580248104022005,13,0x2790f06027417a8ce509a00c3c043184e31526844d0404c0⟩,
⟨2459,0x9281f20f207403681b20c905b82a414c088,15,0x5a10a92961f2c9a4820ce292612ad06560bc717382ae05cccb9a9285⟩,
⟨2462,0x36a1b23d3766901fa0f9079036c1820b7054828013008702080dc030011,29,0x19d62dc85110a5214590b0e1200b4f96271852295843b0c471fe82668b2396ec306a5ae04730f6f2ae86260d089a0814845678cf485b9⟩,
⟨2463,0x4620db05f02f01760b2050027c134096,4,0x2f984ef0a221946⟩,
⟨2923,0x2670bf04001f60f9079036c17c0bc05d82b01520a004f827412008704001fc0dc03e,12,0x2b404ed47d0109716ea5f307ef899f2c4e442cb1a1453⟩,
⟨2947,0xd91e9bb3a226708003e41e40db06082f81520a004f8274120088043820007c02c,28,0x275c48209811955287e51045b5893c1fe84598b13882d10ec553c8b788e62ae03dbcaba1910342268208be16342b3c67d4a4a1453⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨231,0x36460f907903041520a0048021c0c0018,65,0x17c827064ef0c9e194132a8654c8f507612c3e5f145c1910b28a652f8a4a07890b0e1c4824008f81850039c5ac8fed133c266c83e0cad12f868347c28e72098067e823099f633d216e060405b90d9067eccf50eca1d905f9c2c595701c5600e40068f6f2ae86260d089a08148428ec5eb917c2c683b38067159e⟩,
⟨1419,0x49411807c83c81d00e106d03041520a0048021c0c0019,45,0x164d20ae4f0883996270f8621d8aa79551234452e82be87890f1067a8cb20109024867b4cb516692d0232c473b17ba1f8e2398ab8000d148428ec8be16341d9c3020cf48c070c5a38ac5eb96e62f5a5e7c01c9285⟩,
⟨1736,0xd91e9bc2000fd070836c1780a0038818009203c01c00c8032005,23,0x6748cd216a81d763c14bbb01a51aee34cc6e58cb8196c36c8d0699fb068e67e4cfc00863422682072397c9⟩,
⟨1736,0xd91e7441fa0f9070836c1820b1050024010e071030012408203801900a0042019,14,0xb7219d12d3e45b43c4887633da1b20be4800d0c5a5b983b90c46⟩,
⟨2462,0x1b23d37899c2000e106d83641ac0d406082c414009004381f40e20600248104050019,32,0x374511ca2c887533481e1c3c48ebb2e9a3a1cbbb17641aee34cc65c0cb6040a0d1c7c799f8010c58d03168e470248003451d985b342268207159285⟩,
⟨1736,0xd9183e41e40e106082c41520a0048021c0c0049,58,0x47681641278144c5b581ba291252c87fa14c80f1045983c499ea088021d8cf699f5133c3fb43640c46188e553c4730f6f2ae8644008099e9180e18b4b7317ad2f3e162cacf07740ee41e0c23701240ae20424c2d9a11341029085eb8e2b00720034073963414763b380671285⟩,
⟨1736,0x6c8c1f20f207083041520a0048021c0c0049,27,0x266810499ee0f1252e83e707cd23121b2009215741c560034c2d9a1134102f5c51d96341d9c033831680e72e7400e4b731285⟩,
⟨2462,0xd91e9bb3a397713384001f20f206d83041520a004f8240110087040010407c03d,8,0x17061a6c48506ae33d467b4a5d1634⟩,
⟨1419,0x36460f907903841820a9050024010e060,58,0x34d8b83072224180af8712133c52e80ad85770ae21184035832d09ca02b013203400f4c3e14cf50dcb18563e4ccf699fb195c32b43640e470b165b98b9d00861ede55d0c3418982c68290851d8ece2b3c04040068c0833d2301c31680e71c5600e4c2d9a1134102f5c0671285⟩,
⟨1736,0xd3767442000f907a03c81d00da06082f816e0a9050027c13a096048023810e021,17,0x13b326045e4cca0966b259e6728a2907c310ec553caa8916f11cc55c001c9494⟩,
⟨1736,0x3647ac8d3709281f20f207003681820b70548280120087039012406e019,53,0x11691cca650453a99531e021d840f08ff41fda587cb7696ec0d9042486bb0cb8297c0bd42be87880f121e0c3b681e3021204901889570010c00347b7957432202908acf19e9180e616cd089a0833ec30203168bd71c5600e4cf517e733f668347c29285⟩,
⟨1736,0x1b23d6469b84940f907903801b40c105b82a414009004381c806e019,12,0x133641f065686c822f85678604062d17ae38ac01c99fb⟩,
⟨1889,0xda86c8c4940f907403801b60c105b82a4140090043812406e019,30,0x9d78a7d26064610cac1453292852f8cca999333301e203c493e8024833f47158039001a616cc881a1134102f5c31699ea2fce5e84bd79285⟩,
⟨1958,0x7f01fa0f906d830417609d,3,0x5b90b4f94a4⟩,
⟨2685,0x1b23d7b6b1f4dd9d113384001f20f206d830417c0a9050027c13a090044021c10003e01e00e0060019,33,0x1611b8615c42b0829100d60e9c7f687a633ac267cb13816410ec2e0c8b788e61c5600e47b7957430b66844d040a3b02020034bd097af221658d0a4a1453⟩,
⟨2685,0x36a1b23d7b69b84ce24a07c83c81c00db06483041520a0048021c042019,43,0x5f209c1916232786504caa1953232047a8b0f97c514fa514ca4a110b297c1e203c487830ee41db43ba1570148428ec8be163433d2301cc2d9a11341067e8cfb0c080c5a2f5c715803933d45f9c83e1285⟩,
⟨2462,0xd91e9bb3a397713384001f20f206d83041620a9050027c120088043810407c020,17,0x712133c30a47fa116610ec31184e788e61ede55d0c4c1a11341058d05210a3b⟩,
⟨2947,0xdd5830417a05501c00c8048005,5,0xfed02c25ae05af9a11⟩,
⟨2462,0x1b23d3767472ee26708003e41e40db06082f81780a9050027c120088043810407c020,3,0x45bc4cf1634⟩,
⟨231,0x1b2307c83c81820a9050024010e060,60,0x1496262c7fa0fed0e625bb4b76099e170652f86e1815b0aee15c42b0846109ca02b01a00a7d20f832b43b097af2f421b20d068f8533f639c87650ecc1d905f9c2c599fa33ec67a46040c07020218b4073959e1c5600e4043000d1ede55d0c2d9a11341058d05210a3b1d9c2f5c0671285⟩,
⟨1419,0x6c8f5900f907083681b20c105b824010e0720388180082037,31,0x3a1ca4e0d761a6432e065b0db205ea1e203c487830eda04901888cb133ec302024814362dcc38ac043000d30b66844d0419ea33da39d87e39285⟩,
⟨206,0xd9183e41820a9050024010e060,25,0x46112f867a065319e9181067c0cfb19fa1d8c162cc1697ce1f1c039cb1a0a3b1d9c2f5c0670e2b007200347b79574⟩,
⟨231,0xd91892c1f20f207083681820a905082400c0005,28,0x28c200dca7404d0065664e826119ed1962561c73b0fc7309c6844d0407cb2dcc50d8bd6803928981148a5a148e1ede55d0cf814e9⟩,
⟨1218,0x69bc19007102d0160022005,3,0x3d86760cae⟩,
⟨231,0x6c8c4960f907903841820a905082400c0005,36,0x11e191813b0033138613082700a3b0bd00c3405617d0167e16dc053947b1c8e039c22914e92898190071580861ede55d0c27185b342268203e5973a286c00e4a5a148e⟩,
⟨1419,0x1b2307c83841b40d906082400e206002080e0040005,12,0x6220a740808cb109200218c2d9a1134103020a1b0e2b⟩,
⟨1736,0x6c8f4de0f907903841820b7054829814205a0248104030005,35,0x674cb54152a2ff059646998fed2d08052c0a686ae2aa8078c6e58423341a67ec26119f91f1e67e0ab80e2b1ede55d0c341a1134101f2cacf173a00725b986200c42⟩,
⟨1736,0x6c8c1f20f2070830416e0a905302840b404902080dc030005,16,0xfc130021599ea33da1b200430f6f2ae86844d0407cb286c00e4a5a148e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨1736,0x6c8f4da0f907903841b60c105b82a414c0a102080dc030005,18,0x260042b0b1867a861599ed33f632b865686c81ede55d0c4c1a1134105ce801c8e47⟩,
⟨231,0x1b2307c83c81c20c1054824010e060,30,0xcf6815b195c118409200ac0d90162c8be0a422c6828ec60414f117ae039ca5a14362e7438ac01c800d1ede55d0c2d9a1134101f2c0671285⟩,
⟨518,0xd91892c1f20f007003641820a10480180030005,3,0x67c010305bc⟩,
⟨1736,0xd91892c1f20e006c82d812007103000d8032005,7,0x1184cf4058a33d228e851b0ec8⟩,
⟨1889,0x1b23ce8092c1f20e006c82400e20600248080032005,13,0x4be057a1628268046133d02d04cf4984e342268201888086⟩,
⟨2392,0x3647ac712583801b409003881800b00490100064022005,16,0x137009d8ab5809d12b01340c2718a934226820764062d062202186728e72⟩,
⟨1889,0x364624b07c83c81c00da06082a41200600248080032005,41,0xfd82cd632fc66115542ae4081c43b156b1c5a5a88724046112b0078cd068f851ce467e8cfb19f00ec21b2051d812411cc55c07158039010c3dbcaba185b31526844d04159e2fce3b203169285⟩,
⟨2392,0x12584601f20e006c82400c004801b8080032005,19,0x5e5c36497352e6667e82ae8461195a67d827280ac15e017a071597e733f63b283168101⟩,
⟨1418,0x3647a6d12583e41e40e006d030416e0a905302840c004801b0064022005,33,0x166629c6593451419c524c255a0cb2178e2e705cd4b998cad0b1455c07b795742b3c3b20cfd8eca0afa0a401868086020238ac01c87cb30b66844d041285⟩,
⟨2462,0x3f010007c83a01ae0b705802a410e036,8,0x32ac45c0cb11525142659acab8117c⟩,
⟨1418,0x6c8c4960f907903681820a9048021c0c0011,45,0x12612e7032bccfd0207133c5550d068f851fb03e2426f82be057a38b425f08771c922d04b5199f00b140c344730086309c56783168a3b22f81b204ac07610f96616cd089a08040c03380738f6f2ae8003401c9285⟩,
⟨1418,0x364624b07c83c81b40c1054824010e060,31,0x4984b9c0cad33e021d8cf496a233d011842c5117c0d9025603b088e61ede616cd089a080f96567876419fb1d94081807380ce001a00e4aba1285⟩,
⟨1418,0x1b2312583e41e40c1054824010e060,29,0x107c27d04124cca99553290652443b13090d025328a5297d22f5e5e842c5062d040c513032008e62ae055d001c800d019c567876400e7⟩,
⟨1736,0xd9183801820a103881800b00490208060022005,17,0x19e933e01620cfb008f33f409d8739030f09a025f02600086309c6844d0407cb⟩,
⟨1889,0x2000f907903a01b40b705802a4132087,2,0x8a79437⟩,
⟨1889,0x36460f907903681820a9048021c0c0018,27,0x266c83e0cad0d9011842dc0c080ec238ac0068f6f2ae85678cf517e733f63b280738c4418802f5c8be163429e216280670039⟩,
⟨2392,0x36460f907903041520900438180092018,42,0xa8a94012cb02adcb4201e3341a3e14ce40e7232ac6550ca999fa229e67d82dc19f008c2112036415701c5600347b7957434226820acf19ea2fce039c6220c4018842f5c51d963429e216280670039⟩,
⟨2685,0xd91ea704940f907403041520a104c821c090011,27,0x60d43810fed185230a05ad19c809946558656914f284661a0c4c1a1134101f2c6201634148428eca78803909803dbcaba0bd7⟩,
⟨2947,0x1b50d91888443a0f206a032417c0b704f826811c08804381c4082037,12,0x1fe829d4a628e651e324b4480f191034226820ca0910b⟩,
⟨2947,0x36a1b23d646a6f34824a11088741e40d406482f816e0a104f826011008703880dc030011,18,0x26b8d760142424820d8b830d0402d82c39487001a6138c341a1134101f2c2600bd7⟩,
⟨3276,0x3647ac8d4de6e846021d08003e41e40e806483041700b70530278130090044021c082037018008003000f,16,0x2a5a5fd838698082c925a105568231236635d8202041b00220034d0419ca⟩,
⟨1889,0x36460f907903041520900438180030011,61,0x70d2a5a595cbfb16fa243c46cc6990d7609aa135c6d900a119982e0cd068f8532a8654cce5197d1ce445d4930907c33f432b4cfb0c0814fa1300ab80e2b001a3dbcaba184e342268203e5959e33d45f9ccfd8eca01ce31106200c4317ae28ec8be163429e2162806700392f421d844ac1285⟩,
⟨1889,0x1b2307c83c81820a9048021c0c0018,20,0x284632b42dc19f008c211203b0895834226820cf517e733f63b280738a3b29e216280670039⟩,
⟨231,0xd9183e41e40c1054824010e060,38,0xaf8db3071a0cf835719fa086867d82b8855d0ac201ac60404e5015809901a001010c5a1d845211634147653c45eb858a2fce039c7158039010c0034c2d9868342268203e580ce⟩,
⟨518,0xd91e6e84960f907803641820a10480180030005,2,0x10305ba⟩,
⟨518,0xd9183e41820a9048021c0c0018,29,0x4640d903020cf80caf33ec4988cfd117c1d8c58d02480c40188853c45eb82061c5600347b79574019c67b473b17ce01ce3f1c01c9285⟩,
⟨123,0x6c8c4960f907983041520900300080032005,22,0x920cb1146c67c0197807b178c313871580861ede55d0c27185b34226820c148e762f9c3f1c01c9285⟩,
⟨123,0x6c8c1f20c1054824010e060,19,0x67e876319f60b1630202f88bd700f618b410317ce01ce1f2c0670e2b007200347b79574⟩,
⟨206,0x1bab12583e41e40e807083041600a90500180030005,19,0x81475d99ed1fda66a0a3b94780b6e2ecc92e80822f3e5eb4a1b16e6007251306271285⟩,
⟨231,0x4481be07f02fc1740b605802a414009e04e0264122087,4,0x2b684b28a54908e⟩,
⟨231,0x1b23d6469bb4db9fd12583e41e40e006082a4140099048821c0fa072,68,0x25c4423c6450d7633c820044010a9e15742048504092324f8576c0738f201e4c3c0458e81e119ca2cfca6514a528dc51c86569432285850a8a11800d1ede55d0d08944c33f467d8bf399fb32aa6560cb2999e29a02ee4be280391fe85bb45dd102d323465508261953189c65b4cab104f341a3e1483a959e26a655c0d041285⟩,
⟨206,0x364624b07c83c81820a9050021c0c0018,56,0x26e435d86990c771a823c0462781d2038e07846728cad1bcc36c8b9c156b204e16dc2d280e729a065b4cac195532ac3fb48278146341a3e14cfd8e721d943b20bf380ce2b3c55c07158039001a62a4d089a0826a641d403d944c33de67e8cfb19f00b3031387b79574⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨206,0x1b2312583e41820a9050021c0c0018,33,0x5b5177a2eec812137a0b6867b8b7316341d3239d8c160ec6178c60a4be700ce33f467d8cf899f033de1660627144c1f8e55c001c8f6f2ae84d4c83a807b⟩,
⟨231,0x12503e41e40e8070830416e0a9050024410e037,46,0xa23944e2e945dfcbbf12ad23a847588e110962a605a5caea927c2c725f0cc1a980821904d008658aaf205e533cbdd16e62ae800e4865104c2ae06550ca0993532fc66d0ce59953339065b4cab120c22f84d4c83a9285⟩,
⟨326,0x36460f907903681820a9050021c0c0018,50,0x9ab87311316292c7f68ff4189a5bb07fc15641334078cd068f851ce467e865699f633e067a42dc899b226800e40069a081ede55d05eb90ca209855c0cac194132a648308be135320ea5f9c76419fb1d94039cacf163414763b38067007b⟩,
⟨518,0x3e41d00c105b82a4140099048821c082037,20,0x22923134be293af155e40d489180392194657cca9993332ae6720cb69956241845f09a99075⟩,
⟨815,0x1b2310e87e038010007c83c81e00e807003381920c105e02e016e0b0050024410e037,8,0x23585fd8aea980829a64d0055799b4⟩,
⟨326,0x1b2307c83c81820a9050021c0c0018,65,0x1a513c63bd46d98b6f14ea293c3790d8816b23fd07f696ed2dd83fe01978e7233f435d837319f621a81b400d613e80b72081886417af1c8e5e840a30eca2fce039ccb699c8332e6504cab195732a64830826159e2ae038ac01c800d1ede55d0c881a1134104d4c83a8a4214762f5c865007b22f858d076700ce⟩,
⟨1168,0x34dd9d108003f41e60f006082f01700b705802b0140091,6,0xb1c95a129a44d00cb595ab⟩,
⟨1168,0x1b23d3703e41e60e106082dc1520a0048821c082037,44,0x33a43fa4caa11f521b612407f681df1dec31dc0e78cb81aec32b4cfb0f40205e06b00d5904624164330a1b16e62e743f1cab80e2b007200347b7957430b662a4d089a0826a641d4865117c1f1c60a0cfd982d⟩,
⟨206,0xd9183e41820a9050021c0c0018,42,0x3890c290d3a3fd036906ae2c8252f85c0069c139a44788509126223e16e4cf499f033ec67e876304901cec60a0be7014621942908b1a0a3b1d9c2f5c0670fc700723dbcaba1898342268209a9807b⟩,
⟨326,0x364624b07c83c81c20c1054828010e060,35,0x40b45dd996d32340814cf8995632a8654c75d8fed33de4134cd4147728f02eccbe9125d01045e7cbd696e600720034d04144c189c4130acf10752ae04d4c03d9285⟩,
⟨1418,0xd91e9b44960f907903681820b6054828010e060,54,0x69901c623a80c088470cc219ca0c44a3e0bb9195a5bb4b7614d0205a5ce05de196d3234672ccb2995832aa6558caa1953209e68347c28e7233f467d87158039010c00347b7957431526844d0400ce28983138826159e20ea55c09a9807b33f63b280a31634⟩,
⟨1419,0x1b23cfe674049622407c83c81c00d105e02c015208003f81f40e40710300124032005,11,0x7c4d091572010c616cc549a11341018b4acf0db2⟩,
⟨497,0x6c8c4960f907903681820b6054828010e060,59,0x31480e48d411aa007c469919fa195e162c8ea1a14211c2e007fa0fed17725bb4b760ff8205a5ce05de196d32346594cf8995832aa6558caa19531638215c86e0b412d4667c02c508e6007200347b7957430b662d8d089a080c5a0338a260c4e2098567883a957026a601ec7650146⟩,
⟨497,0x364624b07c83c81b40c1054828010e060,47,0x54c0ae215d52e42423c84b129923844ab4a89944d24f852e8aed91dd2dda5f145dc94d02e702ef0cb69991336864d4cac195532ac655ccaa1953241845f086501f12ae800e4a260c4e2098567883a957026a601ec0a31285⟩,
⟨1418,0x92c37c19007f03e81920c105f82e816c0a004f0244110087,4,0x20564dbca549634⟩,
⟨326,0x1b2312583e41e40c1054828010e060,56,0x2560471c73d936f14762ad89c49513163416287fa176f2dda5f1086a0bb929a84fa0816996d332e4e84c8d196532ac655ccaa195321b83fb459f947b0d022ecca6514a52fa45ebcbd081f11d905f9c0a3104c2b3c55c001c9a0826a641d403d862d019c1900a260c4e⟩,
⟨497,0x26612587042000fa07b03c01cc0e106d03581600a0048822010e060,28,0x1d7652b86a98d352d864ae8bb795d3238e40bc33e867f28ca56fcaf019a732526468ceb99b4333c4090cb7196b32d41900a26137a⟩,
⟨497,0x9984960fa07c83d81cc0e106d03581820a9050024410e060,19,0x472c931909321b05700a4a151d29a853400f8995517785b98ab8157426a641d46271285⟩,
⟨1418,0x4001f20e607203801b40d906b03501820b80580280130040,3,0x4fa8b2f0bbc⟩,
⟨326,0xd91892c1f20c1054828010e060,34,0x9f4199726de655c42b934f2f841628b5199f033ec67e876301f12c682f18c149828301e601cbda97ce2f480518627144c11cc55c001c935320ea01ec31680ce⟩,
⟨1418,0xd4e092823010007c83c81d00da06082dc1520a0048821c06e019,31,0x4903c88cad263806b09da9639297c4d0055790cb1c5600343168bd721945f9c073995332786550ce4196d32ac48309a9899b22f841d401c9285⟩,
⟨1419,0xd91e9b737419e0c803801900c105f02dc1600a0048822010e08003f81f40e206002c010406e019,15,0x4d5c3b68e72024867e865699f6001a616cd089a080c5a67ec7651285⟩,
⟨1418,0x1b2307c83c81b40c1054828010e060,49,0x17182eda5eb011891d621884f6884601ac0b163fd07f68c4d2dda5bb07fc058a133638ac01c8011001a3dbcaba185b3422682031680ce17ae4130ab817e733f63b280738a3b32826678ca9920c2b3c45f0b1a0ece028c4d4c83a807b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨815,0xd9183e41e40c1054828010e060,64,0x238e4ab89b587911a641cc44b3898b1b10292c7fa0fed1ce45bb4b760ff833f435d819799f621a806ac0d613e821905ebcbd0858a32da6720ccb994132ac655cca98eca1d905f9c906104c01ce5678ab80e2b007200347b7957430b663bcd089a0826a641d431680ce17ae28ec865007b22f858d07670146⟩,
⟨206,0x6c8c1f20c1054828010e060,33,0x17c214e24118a5f01ac33e067d8cfd0ec6092039d8b1598282f9c0cbc865163414763b385eb81460c5a03387e38e2b00720034c2d9a1134104d4c83a807b⟩,
⟨326,0xd91892c1f20da06082a410e060,49,0xa3613f80490bd7146328ca32b410393342e7038b47158039001a616cd089a080f964ca876419fb1d94513021604e31c885f9c99c933e32b064d4ca9904f341a3e14739107526a655c0acf0ec633f467d8cf81348268e033803d9285⟩,
⟨815,0x6f5f58f9ba070030414207d03001680b003700c8050020005,9,0x14d086836cc2ae856109ca17a0c2d87cb⟩,
⟨1168,0x110870036c10007c83dc1820bf05b82c01520a104a021c080036,5,0x9ed27bc5f0cab80039⟩,
⟨1168,0x34dd9d1118088443a1c80e004001f20f207403501a00c906082fc1520a1048821c080036,22,0x8e292b02120418451418082b40124093e0039209841d4ab8135332be65c49d09339265445f051b1285⟩,
⟨1168,0x34dd9d1118088443a1c80e004001f20f207403501a00c906082e81520a1048821c080036,21,0x121e2df4443cb2c11bb144227f0ae016291788124099c904c20ea55c09a9995f323445f051b1285⟩,
⟨1418,0x99843a1c80e206403180fe07903c01d00de06a03401980ca06483181740b004e024411c08804381fc0fa060,11,0x575897195b430025dbc8dd90611cf66624cda1285⟩,
⟨326,0x6c8c4960f906082a410e060,87,0x54b0bb797f61a1c49e0b7d0d522560162890f11c5221e280451294e62f8a12407fa164822f84dbc51b0a3b065e3fb4b7213e828e61a04a3b94782f5e5e840a3144f32da665ccbe19d232e26468ceb993532be6560caa995632ae6550ca9904f20986834acf0f851d8c39c8cfd19f633e039109a4042c189c513032015702ae838ac01c9a113410138c9a99075267c3b2008319ea2fce4d1c99c800d2654033803d9285⟩,
⟨815,0x6d43647a9cd36899c44221d0fc07601f20e806403041520a104c01c8082005,13,0x1515187e5960b42166b03c632b4ab800391ede55d06221634⟩,
⟨1168,0x44221d07c83dc1b20bc05b82a4128037,6,0xa8a93872cb02adcbe19570⟩,
⟨123,0x36460f906082a410e060,64,0x13c21c4807f0b591316142c0b48c281e0a3fb4c040f9e2c92568024813a12e660cbccac195432a655508c2120c341a56787c28ec61ce467e8cfb117c148467c0b1a0a3b18863108622132029e22f5c0a3010633f667a87650ec82fce4ce499513470f96033883a935300f66260d088f6f341055d001c800d⟩,
⟨130,0x12583e41e40e106d03041520a0,8,0x2fe45654ac9979101045eb4bcf8039⟩,
⟨206,0x34dc24b06d8304162028,5,0x8760d025f48320144c⟩,
⟨206,0x6c884960d606a0304162028,10,0xb51887733e067d8cfd1794019c67e0cfd9a00⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<104 then (if page<52 then (if page<26 then (if page<13 then (if page<6 then (if page<3 then (if page<1 then 0x8601080208040007e00f801e803c007400e001b8036006800cc0190031006000bc017002d005600a80148028004e00980128024004600880108020003e007800e801c0036006800c8018002e005800a8014002600480088010001e0038006800c001600280048008000e00180028004000600080008000 else (if page<2 then 0x8d20204ab90080083801fc03f007c006a01e403c007700ec01d403a007300e401c4038006f00dc01b4036006b00d401a4034006700cc0194032006300c40184030005f00bc017402e005b00b4016402c005700ac015402a005300a40144028004f009c0134026125b009601280248048008e01180228044 else 0x184030406000bf017a02f005d80ba017202e005b80b6016a02d005980b2016202c005780ae015a02b005580aa015202a005300a50148028c05100a10140027c04f009d0138026c04d00990130025c04b00950128024c04900910120023c047008d0118022c04500890110021c0430ebd010a403c041807d)) else (if page<4 then 0x204040408000ff01fc03f407e00fa01f203e007b84c201f603d807a80f401e603c807880f001de03b8076897c01d803ac07500e901d0039807280e401c6038807080e001be037806e80dc01b6036806c80d801ae035806a80d401a603484d000d101a0033406600cb0194032406400c7018c031406200c3 else (if page<5 then 0x28004fc09f013d027804e809c8138026e04d809a8134026604c80988130025e04b8096812c025604a80948128024e093c093070a024a04900919a1e02440484090011f023c047408e011b0234046408c0117022c045408a011302240444088010f021c0434086010b021404240840107020c04140820103 else 0x2fa05f00bd817a02f205e00bb817602ea05d00b9817202e205c00b7816e02da05b00b5816a02d205a00b3816602ca05900b1816202c205800af8bf70e4a05780ae815c02b605680ac8da602b0055c0ab015502a8054c0a9015102a0053c0a7014d0298052c0a501490290051c0a281440dfc050c0a10141))) else (if page<9 then (if page<7 then 0x37206e001601b7036c06d40da01b3036406c40d8048e035e06b80d681ac035606a80d481a8034e50380d301a50348068c7d381a2034206800cf819e033a06700cd819a033206600cb8196032a06500c98192032206400c7818e031a06300c5818a031206200c38186030a06100c18182030206000bf817e else (if page<8 then 0x3ee07d80fa81f403e607c80f815662ad607bc0f681ec03d607a80f481e803ce07980f281e403c607880f081e003be07780ee81dc03b607680ec81d803ae07580ea81d403a607480e881d0039e07380e681cc039607280e481c8038e07180e281c4038607080e081c0037e06f882b00cf037a06f00dd81ba else 0x47008dc11b0235046808cc1190231046008bc117022d045808ac11502290450089c11302250448088c11102210440087c10f021d0438086c10d02190430085c10b02150428084c10902110420083c107020d0418082c10502090410081c102820404060808100820003fe07f80fe81fc03f607e80fc81f8)) else (if page<11 then (if page<10 then 0x4ec09d413a027304e409c4138026f04dc09b4ab9826c04d609a8134826804ce0998132826404c60988130826004be097812e825c04b6096812c825804ae095812a825404a609481288250049c0934126024b049409241240247048c0914122024304840904120023f342e08f811e9a16047808ec11d0239 else 0x56a0ad0159974c05640ac415802af055c0ab415602ab05540aa415402a7054c0a9415202a305440a84150029f053c0a7414e029b05340a6414c0297052c0a5414a029305240a44148028f051c0a34146028b05140a241440287050c0a14142028305040a04140027f0b4209f813e827c04f609e413c0277) else (if page<12 then 0x5ea0bd017982f205e20bc017782ee05da0bb017582ea05d20ba017382e605ca0b9017182e205c20b8016f82de05ba0b7016d82da05b20b6016b82d605aa0b5016982d205a20b4016782ce059a0b3016582ca05920b2016382c6058a0b1016182c205820b0015f82be057a0af015d82ba05720ae015b82b6 else 0x66c0cd419a033306640cc4198032e065a0cb0195832a06520ca01938326064a0c90191832206420c8018f831e063a0c7018d831a06320c6018b8316062a0c50189831206220c40187830e061a0c30185830a06120c201838306060a0c10181830206020c0017f82fe05fa0bf017d82fa05f20be017b82f6)))) else (if page<19 then (if page<16 then (if page<14 then 0x6f00ddc1bb037506e80dcc1b9037106e00dbc1b7036d06d80dac1b50369014e0da01b3836506c80d8c1b0836006be0d781ae835c06b60d681ac835806ae0d581aa835406a60d481a88350069e0d381a6834c06960d281a40347068c0d141a2034306840d041a0033f067c0cf419e033b06740ce419c0337 else (if page<15 then 0x7700edc1db03b507680ecc1d903b107600ebc1d703ad07580eac1d503a907500e9c1d303a507480e8c1d103a107400e7c1cf039d07380e6c1cd039907300e5c1cb039507280e4c1c9039107200e3c1c7038d07180e2c1c5038907100e1c1c3038507080e0c1c1038107000dfc1bf037d06f80dec1bd0379 else 0x7f00fdc1fb03f507e80fcc1f903f107e00fbc1f703ed07d80fac1f503e907d00f9c1f303e507c80f8c1f103e107c00f7c1ef03dd07b80f6c1ed03d907b00f5c1eb03d507a80f4c1e903d107a00f3c1e703cd07980f2c1e503c907900f1c1e303c507880f0c1e103c107800efc1df03bd07780eec1dd03b9)) else (if page<17 then 0x87210e021b8436086a10d02198432086210c0217842e085a10b0215842a085210a02138426084a109021184220842108020f841e083a106c20d04190830105c20b04150828104c20904110820103c207040d0818102c20504090810101c20304050808100c201040108000ffc1ff03fd07f80fec1fd03f9 else (if page<18 then 0x8f411e423c047708ec11d423a047308e411c4238046f08dc6870236846c08d611a8234046708cc1194232046308c41184230045f08bc117422e045b08b4116022b845608aa1150229845208a21140227844e089a1130225844a089211202238446088a111022184420882110021f843e087a10f021d843a else 0x97212e025b84b6096a12d06d184b3096412c425804af095c12b425604ab095412a425404a7094c129425204a309441284250049f093c127424e049b0934126424c0497092c125424a049306cc1248248848f03dc1234246048b091412242440487090c1214242048309041204240047f08fc11f423e047b))) else (if page<22 then (if page<20 then 0x9f413e427c04f709ec13d427a04f309e413c427804ef09dc13b427604eb09d413a427404e709cc139427204e309c4138427004df09bc137426e04db09b4136426c04d709ac135426a04d309a4134426804cf099c133426604cb0994132426404c7098c131426204c30982130025f84be097a12f025d84ba else (if page<21 then 0xa7414e429c05370a6c14d429a05330a6414c4298052f0a5c14b4296052b0a5414a429405270a4c149429205230a441484290051f0a3c147428e051b0a34146428c05170a2c145428a05130a241444288050f0a1c1434286050b0a14142428405070a0c141428205030a04140428004ff09fc13f427e04fb else 0xaf415e42bc05770aec15d42ba05730ae415c42b8056f0adc15b42b6056b0ad415a42b405670acc15942b205630ac415842b0055f0abc15742ae055b0ab415642ac05570aac15542aa05530aa415442a8054f0a9c15342a6054b0a9415242a405470a8c15142a205430a8415042a0053f0a7c14f429e053b)) else (if page<24 then (if page<23 then 0xb7a16f02dd85ba0b7216e02db85b60b6a16d02d985b20b6216c02d785ae0b5a16b02d585aa0b5216a02d385a60b4a16902d185a20b40167c2cf059d0b38166c2cd05990b30165c2cb05950b28164c2c905910b20163c2c7058d0b1816242c405870b0c16142c205830b0416042c0057f0afc15f42be057b else 0xbf217e02fb85f60bea17d02f985f20be217c02f785ee0bda17b086185eb0bd417a42f405e70bcc17942f205e30bc417842f005df0bbc17742ee05db0bb417642ec05d70bac17542ea045934446864d0e85d20ba217402e785ce0b9a17302e585ca0b9217202e385c60b8a17102e185c20b8217002df85be) else (if page<25 then 0xc7218e031b86360c6a18d031986320c6218c0317862e0c5a18b0315862a0c5218a031386260c4a189031186220c42188030f861e0c3a187030d861a0c32186030b86160c2a185030986120c221840307860e0c1a1830305860a0c12182030386060c0a181030186020c0218002ff85fe0bfa17f02fd85fa else 0xcf219e033b86760cea19d033986720ce219c0337866e0cda19b0335866a0cd219a033386660cca199033186620cc2198032f865e0cba197032d865a0cb2196032b86560caa195032986520ca21940327864e0c9a1930325864a0c92192032386460c8a191032186420c82190031f863e0c7a18f031d863a))))) else (if page<39 then (if page<32 then (if page<29 then (if page<27 then 0xd721ae035b86b60d6a1ad035986b20d621ac035786ae0d5a1ab035586aa0d521aa035386a60d4a1a9035186a20d421a8034f869e0d3a1a7034d869a0d321a6034b86960d2a1a5034986920d221a40347868e0d1a1a30345868a0d121a2034386860d0a1a1034186820d021a0033f867e0cfa19f033d867a else (if page<28 then 0xdf41be437c06f70dec1bd437a06f30de41bc437806ef0ddc1bb437606eb0dd41ba437406e70dcc1b9437206e30dc41b8437006df0dbc1b7436e06db0db41b6436c06d70dac1b5436a06d30da41b4436806cf0d9c1b3436606cb0d941b2436386c60d8a1b1036186c20d821b0035f86be0d7a1af035d86ba else 0xe7a1cf039d873a0e721ce039b87360e6a1cd039987320e621cc0397872e0e5a1cb0395872a0e521ca039387260e481c8c39107210e401c7c38f071d0e381c1038d871a0e321c6038b87160e2a1c5038987120e221c40387870e0e1a1c3038587090e101c1c38307050e061c0838087000dfe1bf437e06fb)) else (if page<30 then 0xefe1df83be877c0ef61de83bc87780eee1dd83ba87740ee61dc83b887700ede1db83b6876c0ed61da83b487680ece1d983b287640ec61d883b0075f0ebc1d743ae075b0eb41d643ac07570eac1d543aa07530ea41d443a8074f0e9c1d343a6074a0e921d203a387460e8a1d103a187420e821d0039f873e else (if page<31 then 0xf801efc3df07bd0f781eec3dd07b90f701edc3db07b50f681ecc3d907b10f601ebc3d707ad0f581eac3d507a90f501e9c3d287a40f461e883d087a00f3e1e783ce879c0f361e683cc87980f2e1e583ca87940f261e483c887900f1e1e383c6878c0f161e283c487880f0e1e183c287840f061e083c08780 else 0x10001ffc3ff07fd0ff81fec3fd07f90ff01fdc3fb07f50fe81fcc3f907f10fe01fbc3f707ed0fd81fac3f507e90fd01f9c3f307e50fc81f8c3f107e10fc01f7c3ef07dd0fb81f6c3ed07d90fb01f5c3eb07d50fa81f4c3e907d10fa01f3c3e707cd0f981f2c3e507c90f901f1c3e307c50f881f0c3e107c1))) else (if page<35 then (if page<33 then 0x108020fc41f083d107820ec41d0839107020dc41b0835106820cc4190831106020bc417082d105820ac41508291050209c41308251048208c41108211040207c40f081d1038206c40d08191030205c40b08151028204c40908111020203c407080d1018202c40508091010201c40308051008200c4010801 else (if page<34 then 0x10fe21f843e887c10f621e843c8878019c21dc43b087510e821cc439087110e021bc437086d10d821ac435086910d0219c433086510c8218c431086110c0217c42f085d10b8216c42d085910b0215c42b085510a8214c429085110a0213c427084d1098212c42508491090211c42308451088210c4210841 else 0x117e22f845e88bc117622e845c88b8116e22d845a88b4116622c845888b0115e22b845688ac115622a845488a8114e229845288a41146228845088a0113e227844e889c1136226844c8898112e225844a8894112622484488890111e2238446888c111622284448888110e22184428884110622084408880)) else (if page<37 then (if page<36 then 0x11fe23f847e88fc11f623e847c88f811ee23d847a88f411e623c847888f011de23b847688ec11d623a847488e811ce239847288e411c6238847088e011be237846e88dc11b6236846c88d811ae235846a88d411a6234846888d0119e233846688cc1196232846488c8118e231846288c41186230846088c0 else 0x127e24f849e893c127624e849c8938126e24d849a8934126624c84988930125e24b8496892c125624a84948928124e24984928924124624884908920123e247848e891c1236246848c8918122e245848a8914122624484888910121e2438486890c121624284848908120e24184828904120624084808900) else (if page<38 then 0x130025fc4bf097d12f625e84bc897812ee25d84ba897412e625c84b8897012de25b84b6896c12d625a84b4896812ce25984b2896412c625884b0896012be25784ae895c12b625684ac895712ac25544aa09531db825484a88950129e25384a6894c129625284a48948128e25184a28944128625084a08940 else 0x138a27104e189c2138227004df89be137a26f04dd89ba137226e04db89b6136a26d04d989b2136226c04d789ae135a26b04d589aa135226a04d389a6134a26904d189a2134226744ce09991330265c4cb09951328264c4c909911320263c4c7098d1318262c4c509891310261c4c309851308260c4c10981)))) else (if page<45 then (if page<42 then (if page<40 then 0x140c28145020a031404280450009ff13fc27f44fe09fb13f427e44fc09f713ec27d44fa09f313e427c44f809ef13dc27b04f589ea13d227a04f389e613ca27904f189e213c227804ef89de13ba27704ed89da13b227604eb89d613aa27504e989d213a227404e789ce139a27304e589ca139227204e389c6 else (if page<41 then 0x148a29105218a421482290051f8a3e147a28f051d8a3a147228e051b8a36146a28d05198a32146228c05178a2e145a28b05158a2a145228a05138a26144a28905118a221442288050f8a1e143a287050d8a1a1432286050b8a16142a28504cf0a13142428445080a0f141c28345060a0b141428245040a07 else 0x150a2a105418a8215022a0053f8a7e14f8081853d8a7a14f229e053b8a7614ea29d05398a7214e229c05378a6e14da29b05358a6a14d229a05338a6614ca29905318a6214c2298052f8a5e14ba297052d8a5a14b2296052b8a5614aa29505298a5214a229405278a4e149a29305258a4a149229205238a46)) else (if page<43 then 0x15842b045600abf157c2af455e0abb15742ae455c0ab7156c2ad455a0ab315642ac45580aaf155c2ab45560aab0920039c5550aa934422aa05538aa6154a2a905518aa215422a8054f8a9e153a2a7054d8a9a15322a6054b8a96152a2a505498a9215222a405478a8e151a2a305458a8a15122a205438a86 else (if page<44 then 0x16042c045800aff15fc2bf457e0afb15f42be457c0af715ec2bd457a0af315e42bc45780aef15dc2bb45760aeb15d42ba45740ae715cc2b945720ae315c42b845700adf15bc2b7456e0adb15b42b6456c0ad715ac2b5456a0ad315a42b445680acf159c2b345660acb15942b245640ac7158c2b145620ac3 else 0x16822d0059f8b3e167a2cf059d8b3a16722ce059b8b36166a2cd05998b3216622cc05978b2e165a2cb05958b2a16522ca05938b26164a2c905918b2216422c8058f8b1e163a2c7058d8b1a16322c6058b8b16162a2c505898b1216222c405878b0e161a68505860b0b16142c245840b07160c2c145820b03))) else (if page<48 then (if page<46 then 0x17022e005bf8b7e16fa2df05bd8b7a16f22de05bb8b7616d62dd45ba0b7316e42dc45b80b6f16dc2db45b60b6a16d22da05b38b6616ca2d905b18b6216c22d805af8b5e16ba2d705ad8b5a16b22d605ab8b5616aa2d505a98b5216a22d405a78b4e169a2d305a58b4a16922d205a38b46168a2d105a18b42 else (if page<47 then 0x17842f045e00bbf177c2ef45de0bbb17742ee45dc0bb7176c2ed45da0bb317642ec45d80baf175c2eb45d60bab17542ea45d40ba7174c2e945d20ba317442e845d00b9f173c2e745ce0b9b17342e645cc0b97172c2e545ca0b9317242e445c80b8f171c2e345c60b8b17142e245c40b87170c2e145c20b82 else 0x180630086008c0017fe2ff85fe8bfc17f62fe85fc8bf817ec2fd45fa0bf317e42fc45f80bef17dc2fb45f60beb17d42fa45f40be717cc2f945f20be317c42f845f00bdf17bc2f745ee0bdb17b42f645ec0bd717ac2f545ea0bd317a42f445e80bcf179c2f345e60bcb17942f245e40bc7178c2f145e20bc3)) else (if page<50 then (if page<49 then 0x188431046200c3e187a30f061d8c3a187230e061b8c36186a30d06198c32186230c06178c2e185a30b06158c2a185230a06138c26184a30906118c221842308060f9a27183c307460e0c1b0276306860c8c18182e305860a8c14182630486088c10181e30386068c0c181630286048c08180e30186028c04 else 0x190432046400c7f18fc31f463e0c7b18f431e463c0c7718ec31d463a0c7318e431c46380c6f18dc31b46360c6b18d431a46340c6718cc31946320c6318c431846300c5f18bc317462e0c5b18b4316462c0c5718ac315462a0c5318a431446280c4f189c31346260c4b189431246240c47188c31146220c43) else (if page<51 then 0x198433046600cbf197c32f465e0cbb197432e465c0cb7196c32d465a0cb3196432c46580caf195c32b46560cab195432a46540ca7194c32946520ca3194432846500c9f193c327464e0c9b1934326464c0c97192c325464a0c93192432446480c8f191c32346460c8b191432246440c87190c32146420c83 else 0x1a0634086808d0019fe33f867e8cfc19f633e867c8cf819ee33d867a8cf419e633c86788cf019de33b86768cec19d633a86748ce819ce33986728ce419c633886708ce019be337866e8cdc19b6336866c8cd819ae335866a8cd419a633486688cd0199e33386668ccb199433246640cc7198c33146620cc3)))))) else (if page<78 then (if page<65 then (if page<58 then (if page<55 then (if page<53 then 0x1a8635086a08d401a7e34f869e8d3c1a7634e869c8d381a6e34d869a8d341a6634c86988d301a5e34b86968d2c1a5634a86948d281a4e34986928d241a4634886908d201a3e347868e8d1c1a36346868c8d181a2e345868a8d141a2634486888d101a1e34386868d0c1a1634286848d081a0e34186828d04 else (if page<54 then 0x1b0636086c08d801afe35f86be8d7c1af635e86bc8d781aee35d86ba8d741ae635c86b88d701ade35b86b68d6c1ad635a86b48d681ace35986b28d641ac635886b08d601abe35786ae8d5c1ab635686ac8d581aae35586aa8d541aa635486a88d501a9e35386a68d4c1a9635286a48d481a8e35186a28d44 else 0x1b8a37106e18dc21b8237006df8dbe1b7a36f06dd8dba1b7236e06db8db61b6a36d06d98db21b6236c06d78dae1b5a36b06d58daa1b5236a06d38da51b4836886d08da01b3e36786ce8d9c1b3636686cc8d981b2e36586ca8d941b2636486c88d901b1e36386c68d8c1b1636286c48d881b0e36186c28d84)) else (if page<56 then 0x1c0a38107018e021c0238006ff8dfe1bfa37f06fd8dfa1bf237e06fb8df61bea37d06f98df21be237c06f78dee1bda37b06f58dea1bd237a06f38de61bca37906f18de21bc237806ef8dde1bba37706ed8dda1bb237606eb8dd61baa37506e98dd21ba237406e78dce1b9a37306e58dca1b9237206e38dc6 else (if page<57 then 0x1c8a39107218e421c82390071f8e3e1c7a38f071d8e3a1c7238e071b8e361c6a38d07198e321c6238c07178e2e1c5a38b07158e2a1c5238a07138e261c4a38907118e221c42388070f8e1e1c3a387070d8e1a1c32386070b8e161c2a38507098e121c2238407078e0e1c1a38307058e0a1c1238207038e06 else 0x1d0a3a107418e821d0207c47400e7f1cfc39f473e0e7b1cf439e473c0e771cec39d473a0e731ce439c47380e6f1cda39b07358e6a1cd239a07338e661cca39907318e621cc2398072f8e5e1cba397072d8e5a1cb2396072b8e561caa39507298e521ca239407278e4e1c9a39307258e4a1c9239207238e46))) else (if page<61 then (if page<59 then 0x1d8c3b147620ec31d843b047600ebf1d7c02f875e0ebb1d743ae475c0eb71d6c3ad475a0eb31d643ac47580eaf1d5c3ab47560eab1d543aa47540ea71d4c3a947520ea31d443a847500e9f1d3c3a7474e0e9b1d343a6474c0e971d2c3a5474a0e931d243a447470e8d1d183a2c7450e8900f63a207438e86 else (if page<60 then 0x1e103c1c7830f051e083c0c7810f011e003bfc77f0efd1df83bec77d0ef91df03bdc77a8ef41de63bc87788ef01dde3bb87768eec1dd63ba87748ee81dce3b987728ee41dc63b887708ee01dbe3b7876e8edb1db43b6476c0ed71dac3b5476a0ed31da43b447680ecf1d9c3b347660ecb1d943b247640ec7 else 0x1e903d1c7a30f451e883d0c7a10f411e803cfc79f0f3d1e783cec79d0f391e703cdc79b0f351e683ccc7990f311e603cbc7970f2d1e583cac7950f291e503c9c7930f251e483c8c7910f211e403c7c78f0f1d1e383c6c78d0f191e303c5c78b0f151e283c4c7890f111e203c3c7870f0d1e183c2c7850f09)) else (if page<63 then (if page<62 then 0x1f0e3e187c28f841f063e087c08f801efe3df87be8f7c1ef63de87bc8f781eee3dd87ba8f741ee63dc87b88f701ede3db87b68f6c1ed63da87b48f681ece3e847b30f651ec83d8c7b10f611ec03d7c7af0f5d1eb83d6c7ad0f591eb03d5c7ab0f551ea83d4c7a90f511ea03d3c7a70f4d1e983d2c7a50f49 else 0x1f943f247e40fc71f8c3f147e20fc31f843f047e00fbf1f7c3ef47de0fbb1f743ee47dc0fb71f6c3ed47da0fb31f643ec47d80faf1f5c3eb47d58faa1f523ea07d30fa51f483e8c7d10fa01f3e3e787ce8f9c1f363e687cc8f981f2e3e587ca8f941f263e487c88f901f1e3e387c68f8c1f163e287c48f88) else (if page<64 then 0x201440248041007200c40148021003200440048000fff1ffc3ff47fe0ffb1ff43fe47fc0ff71fec3fd47fa0ff31fe43fc47f80fef1fdc3fb47f60feb1fd43fa47f40fe71fcc3f947f20fe31fc43f847f00fdf1fbc3f747ee0fdb1fb43f647ec0fd71fac3f547ea0fd31fa43f447e80fcf1f9c3f347e60fcb else 0x2098412c82510492090411c82310452088410c8211041208040fc81f103d207840ec81d1039207040dc81b1035206840cc8191031206040bc817102d205840ac81510292050409c81310252048408c8111020203e407880e901c2036406880c9018202e405880a9014202640488089010201c4034806100b)))) else (if page<71 then (if page<68 then (if page<66 then 0x211a4230845908a211242208439086210a421084190822102420083f907e20fa41f083d907a20f241e083b907620ea41d0839907220e241c0837906e20da41b0835906a20d241a0833906620ca4190831906220c2418082f905e20ba417082d905a20b2416082b905520a8414c829105120a0413c827104d else (if page<67 then 0x219c433486610cb2194432486410c7218c431486210c22182430085f90be217a42f085d90ba217242e085b90b6216a42d085990b2216242c085790ae215a42b085590aa215242a085390a6214a429085190a22142428084f909e213a427084d909a2132426084b9096212a4250849909221224240847908e else 0x221c4434886110b221444248841107220a441088191022202440087f90fe21fa43f087d90fa21f243e087b90f621ea43d087990f221e243c087790ee21da43b087590ea21d243a087390e60e96439487210e321c4438487010df21bc437486e10db21b4436486c10d721ac435486a10d321a4434486810cf)) else (if page<69 then 0x229a45308a5914a229245208a39146228a45108a191422282450089f913e227a44f089d913a227244e089b9136226a44d08999132226244c0897827a225c44b4896112b225444a48941127224c4494892112322444484890111f223c447488e111b2234446488c1117222c445488a111322244444888110f else (if page<70 then 0x231e46388c6918c231646288c49188230e46188c29183230446048c0117f22fc45f48be117b22f445e48bc117722ec45d48b9917222e245c08b7916e22da45b08b5916a22d245a08b3916622ca45908b1916222c245808af915e22ba45708ad915a22b245608ab915622aa45508a9915222a245408a7914e else 0x23a447448e811cf239c47348e611cb239447248e411c7238c47148e211c3238447048e011bf237c46f48de11bb237446e48dc11b7236c46d48da11b3236446c48d811af235c46b48d611ab235446a48d411a7234c46948d211a3234246808cf919e233a466c8cd11992330465c8ca9194232646488c89190))) else (if page<74 then (if page<72 then 0x242648489089210241e4838906920c241448249041207240c481490212032404480490011ff23fc47f48fe11fb23f447e48fc11f723ec47d48fa11f323e447c48f811ef23dc47b48f611eb23d447a48f411e723cc47948f211e323c447848f011df23bc47748ee11db23b447648ec11d723ac47548ea11d3 else (if page<73 then 0x24a649489289250249e4938926924c249649289249248248e49189229244248649089209240247e48f891e923c247648e891c9238246e48d891a9234246648c89189230245e48b8916922c245648a89149228244e48989129224244648889109220243e487890e921c2436486890c9218242e485890a9214 else 0x25284a4c949129125204a3c947128d25184a2c945128925104a1c943128525084a0c9411281250049fc93f127d24f849ec93d127924f049dc93b127524e849cc939127124e049bc937126d24d849ac935126924d0499c933126524c8498c931126124c0497c92f125d24b8496892c925824ae495892a9254)) else (if page<76 then (if page<75 then 0x25a84b4c96912d125a04b3c96712cd25984b2c96512c925904b1c96312c525884b0c96112c125804afc95f12bd25784aec95d12b925704adc95b12b525684acc95912b125604abc95712ad25584aac95512a925504a9c95312a525484a8c95112a125404a7c94f129d25384a6c94d129925304a5c94b1295 else 0x26284c4c989131126204c3c987130d26184c2c985130926104c1c983130526084c0c981130126004bfc97f12fd25f84bec97d12f925f04bdc97b12f525e84bcc97912f125e04bbc97712ed25d84bac97512e925d04b9c97312e525c84b8c97112e125c04b7c96f12dd25b84b6c96d12d925b04b5c96b12d5) else (if page<77 then 0x26a84d4c9a9135126a04d3c9a7134d26984d2c9a51349269002109a39346268a4d109a1934226824d0099f933e267a4cf099d933a26724ce099b9336266a4cd0999933226624cc0997932e265a4cb0995932a26524ca09939326264a4c90991932226424c8098f931e263a4c6c98d131926304c5c98b1315 else 0x272a4e509c9939227224e409c7938e271a4e309c5938a27124e209c39386270a4e109c1938227024e009bf937e26fa4df09bd937a26f24de09bb937626ea4dd09b9937226e24dc09b7936e26da4db09b5936a26d24da09b3936626ca4d909b1936226c24d809af935e26ba4d709ad935a26b24d609ab1355))))) else (if page<91 then (if page<84 then (if page<81 then (if page<79 then 0x27a64f489e893d0279e4f389e693cc27964f289e493c8278e4f189e293c427864f089e093c000f44efc9df13bd2778267c9dd93ba27724ee09db93b6276a4ed09d993b227624ec09d793ae275a4eb09d593aa27524ea09d393a6274a4e909d193a227424e809cf939e273a4e709cd939a27324e609cb9396 else (if page<80 then 0x28265048a089410281e5034a06140b28145024a041407280c5014a02140328045004a0013ff27fc4ff49fe036227f64fe89fc93f827ee4fd89fa93f427e64fc89f893f027de4fb89f693ec27d64fa89f493e827ce4f989f293e427c64f889f093e027be4f789ee93dc27b64f689ec93d827ae4f589ea93d4 else 0x28a8514ca29145128a0513ca27144d2898512ca2514492890511ca2314452888510ca211441288050fca1f143d287850eca1d1439287050d8a1a9434286650c8a189430285e50b8a16942c285650a8a149428284e5098a12942428465088a109420283e5078a0e941c28365068a0c9418282e5058a0a9414)) else (if page<82 then 0x29281e98a49949229225240a47948e291a5230a45948a2912521ca4314852908520ca411481290051fca3f147d28f851eca3d147928f051dca3b147528e851cca39147128e051bca37146d28d851aca35146928d0519ca33146528c8518ca31146128c0517ca2f145d28b8516ca2d145928b0515ca2b1455 else (if page<83 then 0x29a25340a67808200765338a6694cc2910532ca6514c92990531ca6314c52988530ca6114c1298052fca5f14bd297852eca5d14b9297052dca5b14b5296852cca5914b1296052bca5714ad295852aca5514a92950529ca5314a52948528ca5114a12940527ca4f149d2938526ca4d14992930525ca4b1495 else 0x2a225440a87950e2a1a5430a85950a2a125420a8395062a0a5410a8195022a025400a7f94fe29fa53f0a7d94fa29f253e0a7b94f629ea53d0a7994f229e253c0a7794ee29da53b0a7594ea29d253a0a7394e629ca5390a7194e229c25380a6f94de29ba5370a6d94da29b25360a6b94d629aa5350a6994d2))) else (if page<87 then (if page<85 then 0x2aa45544aa8154f2a9c5534aa6154b2a945524aa415472a8c5514aa215432a845504aa0153f2a7c54f4a9e153b2a7454e4a9c15372a6c54d4a9a15332a6454c4a98152f2a5c54b4a96152b2a5454a4a9415272a4c5494a9215232a445484a90151f2a3a5470a8d951a2a325460a8b95162a2a5450a899512 else (if page<86 then 0x2b2c5654aca15932b245644ac805d32b1e5638ac6958c2b165628ac495882b0e5618ac295842b065608ac095802afe55f8abe957c2af655e8abc95782aee55d8aba9574007255c4ab8156f2adc55b4ab6156a2ad255a0ab395652ac8558cab115612ac0557caaf155d2ab8556caad15592ab0555caaa1553 else 0x2bac5754aea15d32ba45744ae815cf2b9c5734ae615cb2b945724ae415c72b8c5714ae215c32b845704ae015bf2b7c56f4ade15bb2b7456e4adc15b72b6c56d4ada15b32b6456c4ad815af2b5c56b4ad615ab2b5456a4ad415a72b4c5694ad215a32b445684ad0159f2b3c5674ace159b2b345664acc1597)) else (if page<89 then (if page<88 then 0x2c2c5854b0a16132c245844b08160f2c1c5834b06160b2c145824b0416072c0c5814b0216032c045804b0015ff2bfc57f4afe15fb2bf457e4afc15f72bec57d4afa15f32be457c4af815ef2bdc57b4af615eb2bd457a4af415e72bcc5794af215e32bc45784af015df2bbc5774aee15db2bb45764aec15d7 else 0x2cac5954b2a16532ca45944b28164f2c9c5934b26164b2c945924b2416472c8c5914b2216432c845904b20163f2c7c58f4b1e163b2c7458e4b1c16372c6c58d4b1a16332c6458c4b18162f2c5c58b4b16162b2c5458a4b1416272c4c5894b1216232c445884b10161f2c3c5874b0e161b2c345864b0c1617) else (if page<90 then 0x2d2c5a54b4a16932d245a44b48168f2d1c5a34b46168b2d145a24b4416872d0c5a14b4216832d045a04b40167f2cfc59f4b3e167b2cf459e4b3c16772cec0d24b3a96742ce459c4b38166f2cdc59b4b36166b2cd459a4b3416672ccc5994b3216632cc45984b30165f2cbc5974b2e165b2cb45964b2c1657 else 0x2dac5b54b6a16d32da45b44b6816cf2d9c5b34b6616cb2d945b24b6416c72d8c5b14b6216c32d845b04b6016bf2d7c5af4b5e16bb2d745ae4b5c16b72d6c5ad4b5a16b32d645ac4b5816af2d5c5ab4b5616ab2d545aa4b5416a72d4c5a94b5216a32d445a84b50169f2d3c5a74b4e169b2d345a64b4c1697)))) else (if page<97 then (if page<94 then (if page<92 then 0x2e2c5c54b8a17132e245c44b88170f2e1c5c34b86170b2e145c24b8417072e0c5c14b8217032e045c04b8016ff2dfc5bf4b7e16fb2df45be4b7c16f72dec5bd4b7a16f32de45bc4b7816ef2ddc5bb4b7616eb2dd45ba4b7416e72dcc5b94b7216e32dc45b84b7016df2dbc5b74b6e16db2db45b64b6c16d7 else (if page<93 then 0x2eae5d58baa97542ea65d48ba897502e9e5d38ba6974b2e945d24ba417472e8c5d14ba217432e845d04ba0173f2e7c5cf4b9e173b2e745ce4b9c17372e6c5cd4b9a17332e645cc4b98172f2e5c5cb4b96172b2e545ca4b9417272e4c5c94b9217232e445c84b90171f2e3c5c74b8e171b2e345c64b8c1717 else 0x2f2e5e58bca97942f265e48bc897902f1e5e38bc6978c2f165e28bc497882f0e5e18bc297842f065e08bc097802efe5df8bbe977c2ef65de8bbc97782eee5dd8bba97742ee65dc8bb897702ede5db8bb6976c2ed65da8bb497682ece5d98bb297642ec65d88bb097602ebe5d78bae975c2eb65d68bac9758)) else (if page<95 then 0x2fae5f58bea97d42fa65f48be897d02f9e5f38be697cc2f965f28be497c82f8e5f18be297c42f865f08be097c02f7e5ef8bde97bc2f765ee8bdc97b82f6e5ed8bda97b42f665ec8bd897b02f5e5eb8bd697ac2f565ea8bd497a82f4e5e98bd297a42f465e88bd097a02f3e5e78bce979c2f365e68bcc9798 else (if page<96 then 0x302e6058c0a981430266048c089810301e6038c06980c30166028c049808300e6018c02980430066008c0098002ffe5ff8bfe97fc2ff65fe8bfc97f82fee5fd8bfa97f42fe65fc8bf897f02fde5fb8bf697ec2fd65fa8bf497e82fce5f98bf297e42fc65f88bf097e02fbe5f78bee97dc2fb65f68bec97d8 else 0x30ae6158c2a985430a66148c289850309e6138c26984c30966128c249848308e6118c22984430866108c209840307e60f8c1e983c307660e8c1c9838306e60d8c1a9834306660c8c189830305e60b8c16982c305660a8c149828304e6098c12982430466088c109820303e6078c0e981c30366068c0c9818))) else (if page<100 then (if page<98 then 0x312e6258c4a989431266248c489890311e6238c46988c31166228c449888310e6218c42988431066208c40988030fe61f8c3e987c30f661e8c3c987830ee61d8c3a987430e661c8c38987030de61b8c36986c30d661a8c34986830ce6198c32986430c66188c30986030be6178c2e985c30b66168c2c9858 else (if page<99 then 0x31ae6358c6a98d431a66348c6898d0319e6338c6698cc31966328c6498c8318e6318c6298c431866308c6098c0317e62f8c5e98bc317662e8c5c98b8316e62d8c5a98b4316662c8c5898b0315e62b8c5698ac315662a8c5498a8314e6298c5298a431466288c5098a0313e6278c4e989c31366268c4c9898 else 0x322e6458c8a991432266448c889910321e6438c86990c32166428c849908320e6418c82990432066408c80990031fe63f8c7e98fc31f663e8c7c98f831ee63d8c7a98f431e663c8c7898f031de63b8c7698ec31d663a8c7498e831ce6398c7298e431c66388c7098e031be6378c6e98dc31b66368c6c98d8)) else (if page<102 then (if page<101 then 0x32ae6558caa995432a66548ca89950329e6538ca6994c32966528ca49948328e6518ca2994432866508ca09940327e64f8c9e993c327664e8c9c9938326e64d8c9a9934326664c8c989930325e64b8c96992c325664a8c949928324e6498c92992432466488c909920323e6478c8e991c32366468c8c9918 else 0x332e6658cca999433266648cc89990331e6638cc6998c33166628cc49988330e6618cc2998433066608cc0998032fe65f8cbe997c32f665e8cbc997832ee65d8cba997432e665c8cb8997032de65b8cb6996c32d665a8cb4996832ce6598cb2996432c66588cb0996032be6578cae995c32b66568cac9958) else (if page<103 then 0x33ae6758cea99d433a66748ce899d0339e6738ce699cc33966728ce499c8338e6718ce299c433866708ce099c0337e66f8cde99bc337666e8cdc99b8336e66d8cda99b4336666c8cd899b0335e66b8cd699ac335666a8cd499a8334e6698cd299a433466688cd099a0333e6678cce999c33366668ccc9998 else 0xd089a10341e6838d069a0c34166828d049a08340e6818d029a0434066808d009a0033fe67f8cfe99fc33f667e8cfc99f833ee67d8cfa99f433e667c8cf899f033de67b8cf699ec33d667a8cf499e833ce6798cf299e433c66788cf099e033be6778cee99dc33b66768cec99d8))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5696 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5760 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5824 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5888 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5952 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6016 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6080 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6144 : ∀ i : Fin 64, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6208 : ∀ i : Fin 64, wantedMask (6208+i.val)=outRhs (6208+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6272 : ∀ i : Fin 64, wantedMask (6272+i.val)=outRhs (6272+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6336 : ∀ i : Fin 64, wantedMask (6336+i.val)=outRhs (6336+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6400 : ∀ i : Fin 64, wantedMask (6400+i.val)=outRhs (6400+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6464 : ∀ i : Fin 64, wantedMask (6464+i.val)=outRhs (6464+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6528 : ∀ i : Fin 64, wantedMask (6528+i.val)=outRhs (6528+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg6592 : ∀ i : Fin 58, wantedMask (6592+i.val)=outRhs (6592+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank60117]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<6650) : wantedMask i=outRhs i := by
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
      · by_cases hh97 : i<6208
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
          · by_cases hh95 : i<6080
            · have h := outPg6016 ⟨i-6016,by omega⟩
              rw [show 6016+(i-6016)=i by omega] at h
              exact h
            · by_cases hh96 : i<6144
              · have h := outPg6080 ⟨i-6080,by omega⟩
                rw [show 6080+(i-6080)=i by omega] at h
                exact h
              · have h := outPg6144 ⟨i-6144,by omega⟩
                rw [show 6144+(i-6144)=i by omega] at h
                exact h
        · by_cases hh100 : i<6400
          · by_cases hh98 : i<6272
            · have h := outPg6208 ⟨i-6208,by omega⟩
              rw [show 6208+(i-6208)=i by omega] at h
              exact h
            · by_cases hh99 : i<6336
              · have h := outPg6272 ⟨i-6272,by omega⟩
                rw [show 6272+(i-6272)=i by omega] at h
                exact h
              · have h := outPg6336 ⟨i-6336,by omega⟩
                rw [show 6336+(i-6336)=i by omega] at h
                exact h
          · by_cases hh102 : i<6528
            · by_cases hh101 : i<6464
              · have h := outPg6400 ⟨i-6400,by omega⟩
                rw [show 6400+(i-6400)=i by omega] at h
                exact h
              · have h := outPg6464 ⟨i-6464,by omega⟩
                rw [show 6464+(i-6464)=i by omega] at h
                exact h
            · by_cases hh103 : i<6592
              · have h := outPg6528 ⟨i-6528,by omega⟩
                rw [show 6528+(i-6528)=i by omega] at h
                exact h
              · have h := outPg6592 ⟨i-6592,by omega⟩
                rw [show 6592+(i-6592)=i by omega] at h
                exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<6674, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank59515) j)) : ∀ i<6650, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  exact U25CarryPilot.exactCore
