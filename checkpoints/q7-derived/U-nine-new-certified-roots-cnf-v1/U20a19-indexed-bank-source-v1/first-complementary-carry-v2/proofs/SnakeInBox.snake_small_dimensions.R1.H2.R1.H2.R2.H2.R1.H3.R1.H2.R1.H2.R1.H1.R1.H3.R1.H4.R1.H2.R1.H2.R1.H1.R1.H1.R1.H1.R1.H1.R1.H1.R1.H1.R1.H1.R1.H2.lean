import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
def writes : Nat → Store4 → List Step → Store4
  | _, s, [] => s
  | depth, s, t::ts => writes depth (put4 depth s t.slot (val t.word)) ts

theorem run_writes (depth : Nat) (s : Store4) (ts : List Step)
    (ok : (run depth s ts).1 = true) : (run depth s ts).2 = writes depth s ts := by
  induction ts generalizing s with
  | nil => rfl
  | cons t ts ih =>
    by_cases he : rup t.count s (val t.word) t.code = true
    · simp only [run, he, if_true] at ok ⊢
      change _ = writes depth (put4 depth s t.slot (val t.word)) ts
      exact ih _ ok
    · simp [run, he] at ok

theorem writes_good {f : Nat → Bool} (depth : Nat) (s : Store4) (h : Good4 f s)
    (ts : List Step) (ok : (run depth s ts).1 = true) :
    Good4 f (writes depth s ts) := by
  rw [← run_writes depth s ts ok]
  exact run_good depth s h ts ok

def fitsCarry (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i,w)::t => (get4 s i == val w) && fitsCarry s t

def carry (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i,w)::t => put4 depth (carry depth s t) i (val w)

def checkCarry (depth : Nat) (s : Store4) (ts : List Step) (a : List (Nat × Nat)) : Bool :=
  let z := run depth s ts
  z.1 && fitsCarry z.2 a

theorem carrySound {f : Nat → Bool} {depth : Nat} {s r : Store4}
    (hs : Good4 f s) (hr : Good4 f r) {a : List (Nat × Nat)}
    (ok : fitsCarry r a = true) : Good4 f (carry depth s a) := by
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i,w⟩
    simp only [fitsCarry, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact hr i

theorem checkedCarry {f : Nat → Bool} (depth : Nat) (s : Store4) (hs : Good4 f s)
    (ts : List Step) (a : List (Nat × Nat)) (ok : checkCarry depth s ts a = true) :
    Good4 f (carry depth s a) := by
  simp only [checkCarry, Bool.and_eq_true] at ok
  exact carrySound hs (run_good depth s hs ts ok.1) ok.2

end Q7RupNew
namespace U19CarryPilot
open Replay ReplayFast
def bankIn : Nat → Nat := (fun j : Nat =>
    let page := j/64
    let k := j%64
    let pair : Nat × Nat := if page<52 then (if page<26 then (if page<13 then (if page<6 then (if page<3 then (if page<1 then (0x300103101002023c01031c01030c040803012020020210100202180804030101804020100804030508000183010104b0018002010180601008070503018060180305018070080403033e0701018040300807031e07010180402018070503018040201c0404018040380403030e070101804020100f0503018040201c0404018040300305018060100c030306070101850102018901032010080402422010080402040c00080802020c0103040401800301101040030138082003011070020220200202380802023c0402023e02100301087802022020020210100202700802021c0402021e020803012020020230010310100202700c020238010318010308080202780402020e010306020403012020020230010310100202700e020238010318010308080202780602023c01030c0103040402027c0202030400020100,318) else (if page<2 then (0x18040201807050602018040201f0404018060180703020c070101804020100f0306070101804020100f050602018040201f0404018040300305018060100f03020408080010100202180103080802021e01030e010306024003013e01030e0103060220030120200202380103180802023e01031e0103060210030120200202300103101002023e01031e01030e0208030120200202101002021808020301018040201008060107080001c020100806010181070104b0018002010180601008070503018060100e0404018060180305018070080601053c0701018040300807051c07010180402018070503018040201e0404018040380305018060180601050c070101804020100f0503018040201e0404018040300305018060100e01050406080010100202180103080802021c01030c010304044003013c01030c0103040420030120200202380103180802023c01031c01030404100301202008050400,352) else (0x100103040c0403014001032001031002020d040004b00180020101c020100f040401c0201c030501c030020601e0100c030306780701018060100c03033e0701018060100c03090602018060100f04040180601c03050180700c030306380701018040300c0309180701018040201c03030e0701018040201c03090602018040201f04040180403c03050180601c03030608070101804020100f03020c080040400202701002027c0402027e02200b040004b001800201018060100c030503018060100e04040180601c020109380701300c020a1820300c020a0a0201c0300c020109180701018040201c030503018040201e04040180403c03050180601c02010908070101804020100c03030a080070100202780103080840030120600202404002027010020278082003010180021e03010180041c030120100202380810030140020e030140040c0301201802023010020210080809040004b00180020101c030080703027c0701018060100807033e0701018060100807050602018060100f0404018060180305018070020601e010080703023c070130080a021c2030080a090301c030080703021c0701018040201807030e080800,441))) else (if page<4 then (0x40010320010302040c0301400103200103020802020404080301023e020220200202201e020230010310100202300103100103020e020f040004b00180020101c020100e01057c070101c020100f040401c0201e030501c030020601e0100e010504780701018060100e01053c0701018060100e01090602018060100f04040180601e03050180700e010504380701018040300e0109180701018040201e01050c0701018040201e01090602018040201f04040180403e03050180601e010504080e080003af01800201101002021c01030c0440030120010310010304023e030120010310010304080202020638030140010310010304021e030102061803011030020220200202201002023c01031c0410030140010320010304020e0301400103200802020206080301043c020220200202201c020230010310100202300c040d0400,324) else (if page<5 then (0x101040030120010310023e03012001031004020202023c030120010310080202020602020404380301400103100802020206020204041803011030020220200202201010030140010320020e03014001032004020202020c0301400103200802020206020204040811040004b00180020101c020100f03027c070101c020100f0306060201c020100f05050301c0201f030501c030020601e0100f030204780701018060100f03023c0701018060100f03060602018060100f0505030180601f03050180700f030204380701018040300f03021c0701018040201f03020c0701018040201f03060602018040201f0505030180403f03050180601f0302040810080003af01800201101002021e01030e0240030120010310010302043c030120010310010302080202040438030140010310010302041c030104041803011030020220200202201002023e01031e02100f0400,339) else (0x1e0180601050c70070101806018060111300701018040380601051c07010180403806011106020180403e0305018078020601c0380601050c100701018040201e01050416080003af0180020120010308010304023e0301020e30030140400202780103380802027c042003010180010340010308021e03010180010340010308100202020e1003012020020220010308180803014001032001030402060301043c0202201c020238080202380103180103040404030140010308020215040004b00180020101c0201807040401c0201c030501c038020601e0180403030e70070101806018040311300701018040380403031e07010180403804031106020180403c0305018078020601c0380403030e100701018040201c0303060701018040201807030214080060200202780802027c0402027e024013040004b001800201180402123020180402120a0201e018040201113007010180403804030503018040380604040180403c02011110070101804020180601050701018040201804030312080003af0180110300,396)))) else (if page<9 then (if page<7 then (0x3af01800201180840030120010308023e030120010308043c030120010308100202020e0202040c30030108100202040c10030108380202202008030140010320020603014001032004020202020419040004b00180020101c020180703027c070101c0201807030e060201c020180705050301c0201f030501c038020601e0180703020c700701018060180703023c07010180601807030e060201806018070505030180601f03050180780703020c300701018040201f03020418080003af0180020120010308010302043c0301040c3003014040020278010338082003010180010340010308041c03010180010340010308100202040c10030120200202200103081802023e020803014001032001030204040301201e02023808020238010318010302060217040004b00180020101c020180601057c070101c0201807040401c0201e030501c0380601050c70160800,339) else (if page<8 then (0x1807e010504083007010180403e01050c06020180403f030501807e01050408101e080003af018002011c0440030120010304023e0301200103040838030120010304100202020e020208083003013c0420030104021e0301400103040802020206180301041002020808100301043c020220200403014001032002021d040004b00180020101c0201c03030678070101c0201c03030e060201c0201c0309050301c0201f030501c03c020601e01c030306087007010180601c0303063807010180601c03030e06020180601c030905030180601f030501807c030306083007010180403c03030e06020180403f030608101c080003af018002012001030401030208380301080830030140010304010302100202080810030120200202201c02023e0204030120200202201e02023c0402023c01031c01030202021b040004b00180020101c0201c03040401c0201e030501c03c020601e01c020109087007010180601c0201113007010180403c020109181a0800,374) else (0x8083003014040020220202003010180010340021e0301018001034004020202021c03010180081803010180010340100202020e0202040c1021040004b00180020101c0201f03020478070101c0201f03020c060201c0201f0306050301c0201f05040401c03f020601e01f030204087007010180601f0302043807010180601f03020c06020180601f030605030180601f05040401807f020601e01f030204083007010180403f0302041807010180403f030605030180403f05040401807f020601c03f030204081020080003af018002011e0240030120010302043c0301200103020838030120010302100202040c02020808300301202002023e0220030140010302041c0301400103020802020404180301400103021002020808100301023e020220200202021e021f040004b00180020101c0201e01050478070101c0201e01050c060201c0201e0109050301c0201f030501c03e020601e01e010504087007010180601e0105043807010180601e010905030180601f050408301e0800,386))) else (if page<11 then (if page<10 then (0x10040429040028010010010308043c0301041c2003014040020278010338081003010180010340010308040c03014001031004040301027e02024040020270100202300e02027808020238010308060227040004b00180020101c0300807051c60070101807008060121200701018040380601050c26080010010308023e0301021e2003014040020278010338081003010180010340010308020e03014001031002060301047c02024040020270100202300c02027808020238010308040403010180020225040004b00180020101c0300807031e60070101807008040321200701018040380403030e24080004b001800201080402222030080402220a0201f008040201212022080003af018002010180010320023e0301018001032004020202023c030101800103200802020206020204043803010180010320100202020e0202040c30210400,329) else (0x1001030401030208380301081820030110700202403002023c0402023e010302021003014001030401030208080301047c0202403c020230100202700c02023e01030e02040301027e0202403e020230100202700e02023c01030c0402027c02022b04002a01003010020238010308080180030140010310010308027e03014001031001030804020202027c030140010310010308200202021e0202041c60030140400202080840030110010308023e030110010308043c030110010308200202021e0202041c20030140300202380810030108020e03014001030804020202020c030108780202403802023010020270080803014001031002060301400404290400,259)) else (if page<12 then (0x1c0380403040401c03806030501c03c020111106032080010023e03011004020202023c030110200202021e0202041c20030140401003010180010340020e0301018001034004020202020c31040004b00180020101c0300f03021c6007010180700f0302043807010180700f03021c06020180700f030605030180700f05040401807f030204182007010180403f030204083008000e0240030110010302083803011001030220020208182003013e021003014001030208082f040004b00180020101c0300e0109186007010180700e0105043807010180700e01051c06020180700f030501807e01050418202e08000c0440030110010304083803011001030420020208182003013c041003014001030408082d040004b00180020101c0300c0309186007010180700c0303063807010180700c03031e06020180700f030501807c03030618202c0800301002023c01030c0402023e01030e010302020180030140010310010304010302206003014040402b0400,375) else (0x400103083802023e0208030140010302040437040004b1010104b00180020101c0380601050c70070101c0380601051c060201c038060111050301c03e020601f80601050c106007010180780601050c3007010180780601051c060201807807030501807e01050c102036080003af0102380802023c010304040180030140010308027e030140010308100202020e70030140010308010304200202021e0202101060030104044003010801030410300301080103042002021010200301400103083802023c040803014001030402060301403c020278040435040004b1010104b00180020101c0380403030e70070101c0380403031e060201c038040311050301c03c020601f80403030e106007010180780403030e3007010180780403031e060201807807030501807c03030e102034080003af018002011010200301404002027801033808040301404002027801033808020204020233040004b00180320300,355))))) else (if page<19 then (if page<16 then (if page<14 then (0x1fe010504081060070101807e0105040830070101807e01050418060201807e01050c050301807e0109040401807f05040810203e080003af01800201020638030104100202020e0202080830030104200202021e020208180202101020030140400202043c040301018001034002023d040004b00180020101c03c03030e050301c03f0306081060070101807c0303060830070101807c03030618060201807c03030e050301807c0309040401807f03060810203c0800020240030104010302202003013e020403013c04023b040004b00180020101c03c0201091860070101807c0201090830070101807c03030501807e01090810203a080003af0180020140400803010180020603010180040439040004b0018002010180780703020c3007010180780703021c060201807807030e05030180780705040401807f03020c102038080003af010238080180030140010308047c030140010308100202040c70030140010308200202041c020210106003010602400301080103021030030108010302200202101020370400,398) else (if page<15 then (0x4b00180020101e0100807040401e0100c030501e018020601f0080403033e400701018060100c0303060701018060100807030244080004b00180020101806010080601050701018060100804030342080003af0180020140027e03014004020202027c03014008020202060202040478030140100202020e0202040c70030140200202021e0202041c020208180202101060030102023c0301020602020404380301020e0202040c02020808300301021e0202041c02020818020210102041040004b1010104b00180020101c03f0302040870070101c03f03020418060201c03f0306040401c03f05030501ff030204081060070101807f0302040830070101807f03020418060201807f03020c050301807f0306040401807f050408102040080003af0180020102080202040438030102100202040c02020808300301041c020208180202101020030140400202023e023f040004b00180020101c03e0105040870070101c03e01050418060201c03e01050c050301c03e0109040401c03f05040810603e0800,393) else (0x1e0100f030501e018020601f0080703023c400701018070080703021c0701018060180703020c0701018060100f03020448080003af0180020110010308010302041c030120010308010302040c030110100202100802021e01030e0208030120010310040403016020020270010310100202100e02027801031801030808020218010308010302060247040004b00180020101e010080601057c070101e0100807040401e0100e030501e018020601f0080601053c400701018060100e01050446080003af0180020110010308010304021e030120010308010304020e030110100202100802021c01030c0408030120010310010304020603016020020270010310100202100c020278010318010308080202180103080103040404030101800103200103100103080202450400,303))) else (if page<17 then (0x2001030408080301041c020210100202040c0403012001031002024d040004b00180020101e0100c03030678070101e0100c03033e060201e0100c0309050301e0100f030501e01c020601f00c030306384007010180700c0303061807010180601c030306084c080003af0180020120010304010302080803011010040301101002020c01030202024b040004b00180020101e0100c03040401e0100e030501e01c02010938404a080003af01021010020218010308080180030120010310010308027e03012001031001030804020202027c030110010308400202023e0202043c40030160100202180810030120010308020e030120010308040c03016018020210100202700103100103080808030120010310020603012001031004020202020449040004b1010104b00180020101e010080703027c070101e0100807033e060201e0100807053c40480800,334) else (if page<18 then (0x601e020218080202780602021c0103040402027c020253040052010003af0180020110021e03011004020202021c0301100802020206020204041803016020020210101003010180010320020e0301018001032004020202020c030101800103200802020206020204040851040004b00180020101e0100f03020478070101e0100f03023c060201e0100f0306050301e0100f05040401e01f020601f00f030204384007010180700f0302041807010180601f0302040850080003af018002010e022003011001030208180301101002021e0210030120010302040c03012001030208080301021e020210100202020e024f040004b00180020101e0100e01050478070101e0100e01053c060201e0100e0109050301e0100f030501e01e020601f00e010504384007010180700e0105041807010180601e010504084e080003af018002010c042003011001030408180301101002021c0410030120010304020e4d0400,356) else (0x1807c02010908105a080003af0180020108021e03010804020202021c030108100202020e0202040c100301602002020818080301018001032002060301018001032004020202020459040004b00180020101e0180703020c70070101e0180703023c060201e01807030e050301e0180705040401e01f020601f80703020c3040580800060220030108010302101003011e0208030118080257040004b00180020101e018060111304007010180780601050c10560800040420030108010304101003011c0408030118080455040004b00180020101e018040311304007010180780403030e10540800180802021c0103040402021e010306010302020180030120010308010304010302404003012060200301080103040103021010030108780202601802021c0402021e01030202080301047c0202601c020218080202780402021e01030602040301027e02530400,337)))) else (if page<22 then (if page<20 then (0x20100202020e0202040c02020808700301023e0202043c020208380202103040030102021c0301020602020404180301020e0202040c020208081061040004b1010104b00180020101e01f0302040870070101e01f03020438060201e01f03020c050301e01f0306040401e01f05030501ff030204083040070101807f030204081060080003af0180020102041c030102080202040418030102100202040c0202080810030160200202021e025f040004b00180020101e01e0105040870070101e01e01050438060201e01e01050c050301e01e0109040401e01f020601fe010504083040070101807e01050408105e080003af0180020104021e030104080202020618030104100202020e0202080810030160200202041c040301018001032002025d040004b00180020101e01c0303060870070101e01c03030638060201e01c03030e050301e01c0309040401e01f020601fc030306083040070101807c03030608105c080002022003011e020403011c04025b040004b00180020101e01c02011130405a0800,393) else (if page<21 then (0x20802020404080301020e026f040004b00180020101f00e0105041860070101f00e01050438060201f00e01051c050301f00f020601fe0105041820406e080003af0180020104020e0301040802020206080301040c0403011002026d040004b00180020101f00c0303061860070101f00c03030638060201f00c03031e050301f00f020601fc0303061820406c080004b001806a030008020e030108040c0301100206030102020469040004b00180020101f0080703021c6068080006021003010e020867040004b00180020101f008060121204066080004041003010c040865040004b00180020101f0080403212040640800080802020c0103040402020e01030601030202018003017008080301047c0202700c020208080202780402020e01030602040301027e0202700e020208080202780602020c0103040402027c020263040062010003af0180020120027e03012004020202027c03012008020202060202040478610400,363) else (0x1ff0504081020400180080003af01807f030004b00180020101fe010504081060070101fe0105040830060201fe01050418050301fe01050c040401fe0109030501ff0504081020407e080003af01807d030004b00180020101fc030306081060070101fc0303060830060201fc03030618050301fc03030e040401fc0309030501ff0306081020407c080003af018002010202027b040004b00180020101fc020109081060070101fc0201090830060201fc03020601fe0109081020407a080003af0180020102020479040004b00180020101f80703020c30060201f80703021c050301f807030e040401f80705030501ff03020c10204078080003af01800201020404030102060277040004b00180020101f80601050c1060070101f80601050c30060201f80601051c050301f807020601fe01050c10204076080003af018002010402060301040404030108020275040004b00180020101f80403030e1060070101f80403030e30060201f80403031e050301f807020601fc03030e10204074080004b0018072030003af0180020102020c03010206020204040871040004b00180020101f00f0302041860070101f00f03020438060201f00f03021c050301f00f0306040401f00f05030501ff03020418204070080003af01806f0300,481))) else (if page<24 then (if page<23 then (0x4004020202020c0301201802023010020210080803014002060301400103100402020202040189040001e010080703023c070101c030080703021c0188080010100202180103080802021e01030e010306024003013e01030e0103060220030120200202380103180802023e01031e0103060210030120200202300103101002023e01031e01030e02080301202002021010020218080201870400018501001010400301380820030120200202380802023c0402023e0210030120200202101002021c0402021e020803012020020230010310100202380103180103080802023e01030e0103060204030101c0201008040201018308000182010003af01800181030004b00180020101ff030204081060070101ff0302040830060201ff03020418050301ff03020c040401ff03060810204001800800,311) else (0x20200202201002023e01031e0210030140010320010302040c0301400103200802020404080301023e020220200202201e020230010310100202300103100103020e02018f0400101002021c01030c0440030120010310023e030120010310010304080202020638030140010310010304021e030102061803011030020220200202201002023c0410030140010320020e0301400103200103040802020206080301043c020220200202201c020230010310100202300103100103040c040301400103200103100202018d040001c0201c03030608018c080001c0300c02010918018a0800080840030110010308023e03011001030804020202023c030120100202380810030140010308020e01890400,273)) else (if page<25 then (0x8010304023e0301020e300301380820030140010308021e030140010308100202020e10030120200202201802023c040803014001032001030402060301201c02023808020238010318010304040403014001030802020195040001c0380403030e100194080001e018040201113001920800101040030120010310023e03012001031004020202023c030120010310080202020602020404380301400103100802020206020204041803011030020220200202201010030140010320020e03014001032004020202020c0301400103200802020206020204040801910400101002021e01030e0240030120010310043c030120010310010302080202040438030140010310010302041c03010404180301103010018f0400,281) else (0x206180301041002020808100301043c02022020040301400103200202019d04002001030401030208380301080830030140010304010302100202080810030120200202201c04030120200202201e02023c01031c0103020202019b0400180840030120010308023e030120010308043c030120010308100202020e0202040c30030108100202040c1003010838020220200803014001032002060301400103200402020202040199040020010308010302043c0301040c300301380820030140010308041c030140010308100202040c10030120200202200103081802023e01031e020803014001032004040301201e0202380802023801031801030206020197040001c0380601050c100196080020023e01950400,279)))))) else (if page<39 then (if page<32 then (if page<29 then (if page<27 then (0x21e200301380810030140010308020e03014001031002060301300c020238010308040401a5040001f008040201212001a2080020023e03012004020202023c030102060202040438030120100202020e0202040c02020808300301202020030140021e03014004020202021c030140100202020e0202040c1001a1040001e01f0302040830070101c03f030204081001a008001e0240030120010302043c0301200103020838030120010302100202040c02020808300301202002023e0220030140010302041c0301400103020802020404180301400103021002020808100301023e020220200202200103021e02019f04001c0440030120010304023e0301200103040838030120010304100202020e020208083003013c0420030104021e0301400103040818019d0400,301) else (if page<28 then (0x1001030220020208182003013e0210030140010302080801af04000c0440030110010304083803011001030420020208182003013c0410030140010304080801ad0400100103040103020838030108182003013c0402023e010302021003014001030401030208080301301002023e01030e02040301301002023c01030c040201ab040001aa0100080840030110010308023e030110010308043c030110010308200202021e0202041c200301380810030108020e03014001030804020202020c03013010080301400103100206030140010310040401a9040001a8010010010308043c0301041c200301380810030108040c03014001031004040301300e020238010308060201a7040010010308023e01a50400,277) else (0x21e0202041c02020818020210102001c1040003b101c0020002080202040438030102100202040c0202080830030102200202041c0202081802021010200301023e0201bf04000206380301020e02020808300301021e020208180202101020030140020201bd0400020240030104010302202003013e020403013c040201bb040006024003010801030210300301080103022002021010200301083802023e0208030140010302040401b7040003b101b60200040440030108010304103003010801030420020210102003013c0408030140010304020601b5040003b101b40200101020030138080403013808020204020201b3040010023e03011004020202023c030110200202021e0202041c20030140020e03014004020202020c01b104000e0240030110010302083801af0400,305))) else (if page<30 then (0x101002020c010302020201cb0400180810030120010308020e030120010308040c030110100202100103080808030120010310020603012001031004020202020401c9040003b101c8020010010308010302041c030120010308010302040c030110100202100802021e01030e02080301200103100404030110100202100e02021801030808020218010308010302060201c7040010010308010304021e030120010308010304020e030110100202100802021c01030c04080301200103100103040206030110100202100c020208080202180103080103040404030120010310010308020201c5040002023c0301020602020404380301020e0202040c020208083001c10400,263) else (if page<31 then (0x18080201d70400040420030108010304101003011c0408030118080401d5040008010304010302101003011c0402021e01030202080301180802021e01030602040301180802021c010304040201d3040001d2010010021e03011004020202021c030110080202020602020404180301101010030120020e03012004020202020c0301200802020206020204040801d104000e022003011001030208180301101002021e0210030120010302040c03012001030208080301021e020210100202100103020e0201cf04000c042003011001030408180301101002021c0410030120010304020e03012001030408080301041c020210100202100103040c04030120010310020201cd0400200103040103020808030110100401cb0400,284) else (0x20802020404080301020e0201ef040004020e0301040802020206080301040c04030110020201ed040008020e03010804020202020c030110020603011004020202020401e9040006021003010e020801e7040004041003010c040801e50400080802020e01030602040301080802020c010304040201e3040001e2010002021c0301020602020404180301020e0202040c020208081001e1040003b101e0020002041c030102080202040418030102100202040c02020808100301021e0201df040004021e030104080202020618030104100202020e02020808100301041c04030120020201dd040002022003011e020403011c040201db040008021e03010804020202021c030108100202020e0202040c100301081808030120020603012004020202020401d90400060220030108010302101003011e020801d70400,319)))) else (if page<35 then (if page<33 then (0x1e7029b020035be010101fd010101f9010101f7010101f1010101ef010101eb029902003080010101ff010101fb010101f9010101f3010101f1010101eb029702000281010101fd010101fb010101f5010101f1010101ef0295020035c60101028501010281010101fd010101fb010101f7010101f30291020030880101028701010283010101ff010101fd010101f9010101f3028f0200308a010102890101028501010281010101ff010101f9010101f7028d020035d00101028f0101028b0101028701010283010101fb0287020035d2010102910101028d010102890101028501010281010101ff0285020002020201fb040002020401f90400020404030102060201f70400040206030108020201f5040002020c03010206020204040801f10400,292) else (if page<34 then (0x1df010101dd010101d9010101d302af020035aa010101e9010101e7010101e1010101df010101d9010101d702ad02002fec010101eb010101e9010101e3010101e1010101db010101d702ab020035ae010101ed010101eb010101e5010101e1010101df010101db02a902002ff0010101ef010101ed010101e7010101e3010101e1010101db02a7020001f1010101ef010101e9010101e5010101e1010101df02a5020001f5010101f1010101ef010101eb010101e7010101e302a1020035b8010101f7010101f3010101f1010101ed010101e9010101e3029f020035ba010101f9010101f5010101f3010101ef010101e9010101e7029d02002ffc010101fb010101f7010101f5010101f1010101eb029b0200,276) else (0x1c3010101c1010101bb02c7020001d3010101cd010101c9010101c5010101c1010101bf02c502003596010101d5010101d3010101cf010101cb010101c7010101c302c1020001d7010101d5010101d1010101cd010101c9010101c302bf020001d9010101d7010101d3010101cf010101c9010101c702bd0200359c010101db010101d9010101d5010101d1010101cb010101c702bb020035a0010101df010101dd010101d9010101d3010101d1010101cb02b7020035a2010101e1010101df010101db010101d5010101d1010101cf02b5020001e3010101e1010101dd010101d7010101d3010101cf02b3020001e5010101e3010101dd010101db010101d7010101d302b1020035a8010101e7010101e502af0200,278))) else (if page<37 then (if page<36 then (0x1a702db020001bf010101b9010101b7010101b1010101af010101ab02d902003580010101c1010101bb010101b9010101b3010101b1010101ab02d702003582010101c3010101bd010101bb010101b5010101b1010101af02d5020001c5010101bf010101bd010101b7010101b3010101af02d3020001c7010101c1010101bd010101bb010101b7010101b302d102003588010101c9010101c3010101bf010101bd010101b9010101b302cf0200358a010101cb010101c5010101c1010101bf010101b9010101b702cd020001cd010101c7010101c3010101c1010101bb010101b702cb0200358e010101cf010101c9010101c5010101c1010101bf010101bb02c902002fd0010101d1010101cb010101c702c70200,278) else (0x19302f1020001a9010101a50101019f0101019d010101990101019302ef020001ab010101a7010101a10101019f010101990101019702ed020001af010101ab010101a5010101a10101019f02e9020034f0010101b1010101ad010101a7010101a3010101a10101019b02e7020034f2010101b3010101af010101a9010101a5010101a10101019f02e502002fb4010101b5010101b1010101ab010101a7010101a30101019f02e3020034f6010101b7010101b1010101af010101ab010101a7010101a302e1020001b9010101b3010101b1010101ad010101a9010101a302df020001bb010101b5010101b3010101af010101a9010101a702dd020034fc010101bd010101b7010101b5010101b1010101ab02db0200,278)) else (if page<38 then (0x1930389020001a7010101a30101019f0101019b01010199010101930387020001ab010101a7010101a30101019f0101019b01010197038302000197010101930101018f0101018b01010187010101830381020034d80101019901010195010101910101018d010101890101018302ff020034da0101019b01010197010101930101018f010101890101018702fd0200019d0101019901010195010101910101018b0101018702fb020034de0101019f0101019b01010197010101910101018f0101018b02f9020001a10101019d0101019901010193010101910101018b02f7020001a30101019f0101019b01010195010101910101018f02f5020034e6010101a7010101a30101019d0101019b0101019702f10200,278) else (0x189010101870101018301017f01017b03a10200018f0101018b01010189010101850101018101017b039f020001910101018d0101018b010101870101018101017f039d020001930101018f0101018d010101890101018301017f039b02000195010101910101018f01010189010101870101018303990200019701010193010101910101018b010101890101018303970200019901010195010101930101018d010101890101018703950200019d0101019901010195010101930101018f0101018b03910200019f0101019b0101019701010195010101910101018b038f020001a10101019d0101019901010197010101910101018f038d020001a5010101a10101019d010101990101019703890200,273))))) else (if page<45 then (if page<42 then (if page<40 then (0x6901016301015f03bb02007701017501017101016b01016901016303b702007901017701017301016d01016901016703b502007b01017901017501016f01016b01016703b302007d01017b01017501017301016f01016b03b102007f01017d01017701017501017101016b03af0200018101017f01017901017701017101016f03ad020001830101018101017b01017901017301016f03ab020001850101018301017d01017901017701017303a9020001870101018501017f01017b01017901017303a702000189010101870101018101017d01017901017703a50200018d03a10200,227) else (if page<41 then (0x5501014f01014b01014703d302005f01015901015501015301014f01014b03d102006101015b01015701015501015101014b03cf02006301015d01015901015701015101014f03cd02006501015f01015b01015901015301014f03cb02006701016101015d01015901015701015303c902006901016301015f01015b01015901015303c702006b01016501016101015d01015901015703c502006d01016b01016701016301015f01015b03c102006f01016d01016901016501016101015b03bf02006b01016701016103bd02007301017101016d03bb0200,216) else (0x3701013303e902004901014501013f01013b01013901013303e702004b01014701014101013d01013901013703e502004d01014901014301013f01013b01013703e302004f01014901014701014301013f01013b03e102005101014b01014901014501014101013b03df02005301014d01014b01014701014101013f03dd02005501014f01014d01014901014301013f03db02005701015101014f01014901014701014303d902005901015301015101014b01014901014303d702005b01015501015301014d01014901014703d502005d01015703d30200,216))) else (if page<43 then (0x2f01012b01012701012301011f01011b048102003101012d01012901012501012101011b03ff02003301012f01012b01012701012101011f03fd02003501013101012d01012901012301011f03fb02003701013301012f01012901012701012303f902003901013501013101012b01012901012303f702003b01013701013301012d01012901012703f502003f01013b01013501013301012f01012b03f102004101013d01013701013501013101012b03ef02004301013f01013901013701013101012f03ed02004701014301013d01013903e90200,214) else (if page<44 then (0x2d8b0101172cf80201172cf6020129029805bb030027b70101029905b902002cf90101172ce405b703002ce505b5020005b1010005af010005ad010005ab010005a9010005a7010005a5010005a10100059f0100059d0100058f0100058d0100058901000581010004ff010004fd010004fb01001804f9020004f7010004f501002104f0020004ef010004ed010004e901001201010a04e702002c0101080c0201080a0104e5040018070d03010c01010304e4020004e3010004d1010004cf010004cd010004cb010004c9010004c7010004c5010004c1010004bf010004bd01000204af02000204ab02000204a702000204a3020002049f020002049b02000204970200020493020002048f020002048b020002048702000204830200,285) else (0x1728da02011728d802011728d602012907f605e10300172ea20201172ea00201172e9e0201172e9c05df0300172e8e0201172e8c0201172e8a0201172e8802012907a805dd03001728bc02011728ba02011728b802011728b602011728b402012906b405d703001728a802011728a602011728a402011728a202011728a005d50300172dea0201172de80201172de60201172de402012905e605d3030028a301011728920201172890020117288e05d10300172dd60201172dd40201172dd205cf0300172dc20201172dc00201172dbe05cd030028930101172882020117288002011727fe05cb0300172db00201172dae0201172dac02012904a605c903001727f202011727ee02011727ec05c7030027ed01011727dc02011727d805c50300172d9e0201172d9c0201172d9a02012903b205c30300172d8a0201172d880201172d8605c103001727ca02011727c805bf030027c901011727b405bd0300,350)))) else (if page<48 then (if page<46 then (0x1729f006810300172fb40201172fb20201172fb005ff0300172fa00201172f9e0201172f9c05fd03001729e202011729e005fb0300172f8e0201172f8c0201172f8a05f903001729d202011729d002011729ce02011729cc02011729ca0201290ba205f703001729bc02011729ba02011729b80201290afa05f50300172efe0201172efc0201172efa0201172ef80201290ad205f30300172ee80201172ee60201172ee405f103001729ac02011729aa02011729a80201290a8405ef030017299a020117299802011729960201172994020117299202012909dc05ed0300172ed80201172ed60201172ed40201172ed205eb030017298602011729840201172982020117298002011728fe05e90300172ec60201172ec40201172ec20201172ec005e70300172eb20201172eb00201172eae0201172eac05e503001728f402011728f202011728f002011728ee02011728ec05e303001728e002011728dc05e10300,354) else (if page<47 then (0x2911f202012911f006a303001730c802011730c602011730c402011730c206a10300172b880201172b86069f0300172af40201172af2069d03001730b802011730b602011730b402011730b202011730b002012910d802012910d6069b0300172ae20201172ae00201172ade0201172adc02012910b002012910ae069903001730a602011730a402011730a202011730a0020117309e06970300173090020117308e020117308c020117308a06950300172ffc0201172ffa0201172ff80201290f960201290f9406910300172abe0201172abc0201172aba068f0300172aaa0201172aa80201172aa40201290ec8068d0300172fee0201172fec0201172fea0201172fe80201172fe6068b0300172a980201172a960201172a9406890300172fdc0201172fda0201172fd80201172fd60201172fd406870300172fc60201172fc40201172fc20201172fc00201290dae068503001729f402011729f206810300,352) else (0x27179d020027179b02002716a1020027169f02002715f902002715f702002715d102002715cf02002714ff02002714fd02002714d502002714ad020027148502002713dd020027138b02002712e302002712bb020027129302002711eb02002711c3020027109d0200270fa10200270ef90200270ed10200270ea90200270e810200270daf0200270cdd0200270cb50200270be30200270b910200270ae90200270ac10200270a9902002709c7020027099f02002708cd02002708a502002707fd0200172bd00201172bce02012913fe06b10300173192020117319006af03001730fe02011730fc02011730fa06ad0300172bc00201172bbe0201172bbc06ab03001730ec02011730ea02011730e806a90300172bac0201172baa0201172ba802012912be06a70300172b9a0201172b980201172b9606a503001730dc02011730da02011730d802011730d606a30300,336))) else (if page<50 then (if page<49 then (0x152f9f0200152f9d0200152f9b0200152f990200152f970200152f950200152f850200152f830200152f810200152eff0200152ee90200152ed90200152ed50200152ed30200152ed10200152ec10200152ebf0200152ebd0200152ebb0200152eb90200152eab0200152ea90200152ea70200152ea50200152ea30200152ea10200152e950200152e930200152e910200152e8f0200152e8d0200152e8b0200152dfb0200152df90200152df70200152df50200152de70200152de50200152de30200152de10200152ddf0200152dd10200152dcd0200152dcb0200152dc90200152db50200152db30200152d9f0200152d9d0200152d890200152d870200152cf102001ad90100271a8702002719df02002719b7020027198f02002718e702002718bf02002718bd02002717ed02002717eb02002717c502002717c30200,319) else (0x1531ed02001531eb02001531e902001531d702001531d502001531d302001531d102001531bf02001531bd02001531bb02001531b902001531a902001531a702001531a502001531a302001531930200153191020015318f020015318d02001530fb02001530f902001530e502001530e302001530e102001530df02001530cf02001530cd02001530cb02001530c902001530b902001530b702001530b502001530b302001530a302001530a1020015309f020015309d020015309b020015308d020015308b0200153089020015308702001530850200152ff70200152ff50200152ff30200152ff10200152fef0200152fe10200152fdf0200152fdd0200152fdb0200152fd90200152fcb0200152fc90200152fc70200152fc50200152fc30200152fb50200152fb30200152fb10200152faf0200152fad0200152fab0200,320)) else (if page<51 then (0x15359f020015359d020015359b0200153599020015358902001535870200153585020015358302001534ef02001534db02001534d902001534d702001534d502001534c502001534c302001534c102001534bf02001534af02001534ad02001534ab02001534a902001534a7020015349902001534970200153495020015349302001534910200153483020015348102001533ff02001533fd02001533fb02001533eb02001533e902001533e702001533e502001533d502001533d302001533d102001533cf02001533bb02001533a702001533a502001533a302001533a10200153391020015338f020015338d020015338b02001532f902001532f702001532f502001532e302001532e102001532df02001532cb02001532c902001532c702001532b302001532b1020015329b02003299010015328302001532810200,319) else (0x37d901001537c302001537c102001537ad02001537ab02001537a90200153797020015379502001537930200153791020015378102001536ff02001536fd02001536fb02001536eb02001536e902001536e702001536e502001536e302001536d502001536d302001536d102001536cf02001536bd02001536bb02001536b902001536b702001536b502001536a702001536a502001536a302001536a1020015369f0200153691020015368f020015368d020015368b020015368902001535fb02001535f902001535f702001535f502001535f302001535e302001535e102001535df02001535dd02001535db02001535cb02001535c902001535c702001535c502001535b502001535b302001535b102001535af0200,279))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.u19Bank0 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.u19Bank0).symm
def seedNeed : Nat := 0xfffbffffffffffffffffffff7ffffebffbb7ffffff7f6ff7d7effffdfbffffffffffffffffffffffffffffdfffffffff77f7fdfdffff9efffffbfbfffffffffffffffff7fffff701ffc0dc103f001ffffff7c00bf03ffff00b2c17441ff007ea881ffffffffffe07ff97f8022e197ffff81028011800320c0fffffff00003f81ffffe000801400a040000ff02125fffffffffffc081480c0040474003ffe8322203f850000ea080fffe0001625b17e52bffe000fc00a3fb80801987709c000a893fffffffffe7f8fc6c0360272ac232bfe1a1deff10003e00023d7fd6b401f0000001f401284082863f2d7fffffff07ffed1ff99c41fff31550c577fffffc000fff90001800903c46b42181fffffffff000800bf4ddcbc7bdcf0700014a3dbd3f82823efe8000079e82c7fffc100c06e8163bbc7bf81103ff04fce83bf0302f028ff67feefcffffffffffffffffffffa1ff7f87fefe100760007ff863f6f580d23fb7b81ff034fc73fd740fa0012606efa000061f99ff91b7d79ae820801e0110fa230801e000007dffbffa0fe2ff3fd038407ffc80797effe03ffffffffff
def seedValue (i : Nat) : Nat := bankIn (if i<3320 then if seedNeed.testBit i then i else 0 else 0)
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
def s0 : Store4 := build4 6 seedValue
theorem seedInit (f : Nat → Bool) (h : ∀ j<3320, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.u19Bank0) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · split
        · exact h _ (by assumption)
        · exact h 0 (by decide)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨1,0xe005,3,0x42c38000⟩,
⟨5,0x16005,3,0x142c38000⟩,
⟨9,0x26005,3,0x242c38000⟩,
⟨15,0x16007,3,0x3c2c38000⟩,
⟨19,0x26007,3,0x4c2c38000⟩,
⟨25,0x2600b,3,0x642c38000⟩,
⟨28,0x11600b,3,0x702c38000⟩,
⟨33,0x126013,3,0x842c38000⟩,
⟨2,0x34012005,2,0x10000⟩,
⟨3,0x54012005,2,0x18000⟩,
⟨4,0x114012005,2,0x20000⟩,
⟨6,0x5401a005,2,0x30000⟩,
⟨7,0x9401a005,2,0x38000⟩,
⟨8,0x11401a005,2,0x40000⟩,
⟨10,0x9402a005,2,0x50000⟩,
⟨11,0x11402a005,2,0x58000⟩,
⟨12,0x11404a005,2,0x60000⟩,
⟨13,0x3c012007,2,0x68000⟩,
⟨14,0x5c012007,2,0x70000⟩,
⟨16,0x5c01e007,2,0x80000⟩,
⟨17,0x9c01e007,2,0x88000⟩,
⟨18,0x11c01e007,2,0x90000⟩,
⟨20,0x9c02e007,2,0xa0000⟩,
⟨21,0x11c02e007,2,0xa8000⟩,
⟨22,0x11c04e007,2,0xb0000⟩,
⟨96,0x44012007,2,0x30027e⟩,
⟨97,0x64012007,2,0x30827e⟩,
⟨98,0x124012007,2,0x31027e⟩,
⟨56,0x44012005,2,0x1c027e⟩,
⟨57,0x64012005,2,0x1c827e⟩,
⟨58,0x124012005,2,0x1d027e⟩,
⟨139,0x64022009,2,0x45827e⟩,
⟨141,0x124022009,2,0x46827e⟩,
⟨145,0x124032009,2,0x48827e⟩,
⟨151,0x112009,3,0x25c366027e⟩,
⟨23,0x1a00b,3,0x5c1530000⟩,
⟨24,0x1e00b,3,0x601530000⟩,
⟨26,0x3600b,3,0x681530000⟩,
⟨27,0x9600b,3,0x6c1530000⟩,
⟨29,0x2a013,3,0x7423c8000⟩,
⟨30,0x2e013,3,0x7823c8000⟩,
⟨31,0x36013,3,0x7c23c8000⟩,
⟨32,0x66013,3,0x8023c8000⟩,
⟨34,0x23,4,0x44141c1530000⟩,
⟨598,0xd405a025,2,0x12b027e⟩,
⟨71,0xb404a005,2,0x23827e⟩,
⟨599,0x19405a025,2,0x12b827e⟩,
⟨72,0xd404a005,2,0x24027e⟩,
⟨601,0x19406a025,2,0x12c827e⟩,
⟨73,0x19404a005,2,0x24827e⟩,
⟨49,0x49014806401a00b004a004,2,0x188022⟩,
⟨604,0x14a025,3,0x970366027e⟩,
⟨620,0xdc05e027,2,0x136027e⟩,
⟨111,0xbc04e007,2,0x37827e⟩,
⟨621,0x19c05e027,2,0x136827e⟩,
⟨112,0xdc04e007,2,0x38027e⟩,
⟨623,0x19c06e027,2,0x137827e⟩,
⟨113,0x19c04e007,2,0x38827e⟩,
⟨88,0x49814c06601b00b804e006,2,0x2c0022⟩,
⟨626,0x14e027,3,0x9c8366027e⟩,
⟨597,0x4e025,3,0x954366027e⟩,
⟨622,0x62027,3,0x9b8366027e⟩,
⟨624,0x72027,3,0x9c0366027e⟩,
⟨147,0x4e009,3,0x24c366027e⟩,
⟨625,0xd2027,3,0x9c4366027e⟩,
⟨600,0x62025,3,0x960366027e⟩,
⟨602,0x72025,3,0x968366027e⟩,
⟨146,0x4a009,3,0x248366027e⟩,
⟨603,0xd2025,3,0x96c366027e⟩,
⟨643,0x72031,3,0xa0c366027e⟩,
⟨148,0x62009,3,0x250366027e⟩,
⟨645,0xd2031,3,0xa14366027e⟩,
⟨149,0x72009,3,0x254366027e⟩,
⟨652,0xd2039,3,0xa30366027e⟩,
⟨150,0xd2009,3,0x258366027e⟩,
⟨129,0x4a00d00380180098048008,2,0x40827e⟩,
⟨646,0x162031,3,0xa18366027e⟩,
⟨662,0x1d2069,3,0xa58366027e⟩,
⟨679,0x5e02d,3,0xa9c37002a6⟩,
⟨682,0x7602d,3,0xaa837002a6⟩,
⟨166,0x5a00b,3,0x29837002a6⟩,
⟨684,0xd602d,3,0xab037002a6⟩,
⟨688,0x7602f,3,0xac037002a6⟩,
⟨167,0x5e00b,3,0x29c37002a6⟩,
⟨690,0xd602f,3,0xac837002a6⟩,
⟨168,0x7600b,3,0x2a037002a6⟩,
⟨698,0xd603b,3,0xae837002a6⟩,
⟨169,0xd600b,3,0x2a437002a6⟩,
⟨160,0x25406a01d00b805800a,3,0x2801530022⟩,
⟨685,0x15a02d,3,0xab437002a6⟩,
⟨691,0x15e02f,3,0xacc37002a6⟩,
⟨699,0x17603b,3,0xaec37002a6⟩,
⟨704,0x1d606b,3,0xb0037002a6⟩,
⟨680,0xf406202d,2,0x15402a6⟩,
⟨210,0xc405a00d,2,0x6902a6⟩,
⟨681,0x1b406202d,2,0x15482a6⟩,
⟨605,0xf405a025,2,0x12e82a6⟩,
⟨209,0xb404a00d,2,0x6882a6⟩,
⟨606,0x1b405a025,2,0x12f02a6⟩,
⟨211,0xf405a00d,2,0x6982a6⟩,
⟨683,0x1b407a02d,2,0x15582a6⟩,
⟨212,0x1b405a00d,2,0x6a02a6⟩,
⟨686,0xfc06202f,2,0x15702a6⟩,
⟨262,0xc405e00f,2,0x8302a6⟩,
⟨687,0x1bc06202f,2,0x15782a6⟩,
⟨627,0xfc05e027,2,0x13982a6⟩,
⟨261,0xbc04e00f,2,0x8282a6⟩,
⟨628,0x1bc05e027,2,0x13a02a6⟩,
⟨263,0xfc05e00f,2,0x8382a6⟩,
⟨689,0x1bc07e02f,2,0x15882a6⟩,
⟨264,0x1bc05e00f,2,0x8402a6⟩,
⟨641,0x10406202f,2,0x140827e⟩,
⟨307,0xc405e011,2,0x99827e⟩,
⟨642,0x1c406202f,2,0x141027e⟩,
⟨639,0x10406202d,2,0x13f827e⟩,
⟨306,0xc405a011,2,0x99027e⟩,
⟨640,0x1c406202d,2,0x140027e⟩,
⟨308,0x104062011,2,0x9a027e⟩,
⟨644,0x1c4082031,2,0x142027e⟩,
⟨309,0x1c4062011,2,0x9a827e⟩,
⟨325,0x4c816407201d00d8066012,2,0xa28022⟩,
⟨324,0x4c816407201d00d0066012,2,0xa20022⟩,
⟨323,0x4c816407201b00d0066012,2,0xa18022⟩,
⟨647,0xe406e035,2,0x143827e⟩,
⟨650,0x104072037,2,0x145027e⟩,
⟨648,0x104072035,2,0x144027e⟩,
⟨436,0xe406a019,2,0xda027e⟩,
⟨649,0x1e4072035,2,0x144827e⟩,
⟨437,0x104072019,2,0xda827e⟩,
⟨651,0x1e4082039,2,0x145827e⟩,
⟨695,0xfc07a03b,2,0x15b82a6⟩,
⟨692,0xf4076033,2,0x15a02a6⟩,
⟨465,0xf407601b,2,0xe882a6⟩,
⟨696,0x1ec07a03b,2,0x15c02a6⟩,
⟨693,0xfc076033,2,0x15a82a6⟩,
⟨466,0xfc07601b,2,0xe902a6⟩,
⟨697,0x1ec07e03b,2,0x15c82a6⟩,
⟨464,0xec06601b,2,0xe802a6⟩,
⟨694,0x1ec076033,2,0x15b02a6⟩,
⟨467,0x1ec07601b,2,0xe982a6⟩,
⟨35,0x43,4,0x46141c23c8000⟩,
⟨52,0x51018806402a013008a004,2,0x1a0023⟩,
⟨51,0x510188064026012008a004,2,0x198023⟩,
⟨50,0x510188054026012008a004,2,0x190023⟩,
⟨950,0x51018806402a0130090045,2,0x1db0023⟩,
⟨92,0x51818c06602b013808e006,2,0x2e0023⟩,
⟨91,0x51818c06602b012008e006,2,0x2d8023⟩,
⟨90,0x51818c066027012008e006,2,0x2d0023⟩,
⟨89,0x51818c056027012008e006,2,0x2c8023⟩,
⟨951,0x51818c06602b0138090047,2,0x1db8023⟩,
⟨164,0x52819406a02d013809600a,2,0x520023⟩,
⟨163,0x52819406a02d013009600a,2,0x518023⟩,
⟨162,0x52819406a027013009600a,2,0x510023⟩,
⟨1146,0xae055,3,0x11e83d68479⟩,
⟨1149,0xb6055,3,0x11f43d68479⟩,
⟨1151,0xe6055,3,0x11fc3d68479⟩,
⟨329,0xaa013,3,0x5243d68479⟩,
⟨1155,0xb6057,3,0x120c3d68479⟩,
⟨1157,0xe6057,3,0x12143d68479⟩,
⟨330,0xae013,3,0x5283d68479⟩,
⟨1162,0xe605b,3,0x12283d68479⟩,
⟨331,0xb6013,3,0x52c3d68479⟩,
⟨332,0xe6013,3,0x5303d68479⟩,
⟨326,0x2a407202d01580a8012,3,0x51823c8023⟩,
⟨1152,0x1aa055,3,0x12003d68479⟩,
⟨1158,0x1ae057,3,0x12183d68479⟩,
⟨1163,0x1b605b,3,0x122c3d68479⟩,
⟨1167,0x1e6073,3,0x123c3d68479⟩,
⟨1147,0x1740b2055,2,0x23d8479⟩,
⟨981,0x1640aa045,2,0x1ea8479⟩,
⟨1148,0x1d40b2055,2,0x23e0479⟩,
⟨372,0x1640aa015,2,0xba0479⟩,
⟨982,0x1740aa045,2,0x1eb0479⟩,
⟨1150,0x1d40ba055,2,0x23f0479⟩,
⟨373,0x1740aa015,2,0xba8479⟩,
⟨983,0x1d40aa045,2,0x1eb8479⟩,
⟨371,0x15408a015,2,0xb98479⟩,
⟨374,0x1d40aa015,2,0xbb0479⟩,
⟨1153,0x17c0b2057,2,0x2408479⟩,
⟨1011,0x1640ae047,2,0x1f98479⟩,
⟨1154,0x1dc0b2057,2,0x2410479⟩,
⟨412,0x1640ae017,2,0xce0479⟩,
⟨1012,0x17c0ae047,2,0x1fa0479⟩,
⟨1156,0x1dc0be057,2,0x2420479⟩,
⟨413,0x17c0ae017,2,0xce8479⟩,
⟨1013,0x1dc0ae047,2,0x1fa8479⟩,
⟨411,0x15c08e017,2,0xcd8479⟩,
⟨414,0x1dc0ae017,2,0xcf0479⟩,
⟨1159,0x17c0ba05b,2,0x2438479⟩,
⟨1068,0x1740b604b,2,0x2160479⟩,
⟨1160,0x1ec0ba05b,2,0x2440479⟩,
⟨469,0x1740b601b,2,0xea8479⟩,
⟨1069,0x17c0b604b,2,0x2168479⟩,
⟨1161,0x1ec0be05b,2,0x2448479⟩,
⟨470,0x17c0b601b,2,0xeb0479⟩,
⟨1070,0x1ec0b604b,2,0x2170479⟩,
⟨468,0x16c09601b,2,0xea0479⟩,
⟨471,0x1ec0b601b,2,0xeb8479⟩,
⟨1288,0xce065,3,0x14203f38507⟩,
⟨1291,0xd6065,3,0x142c3f38507⟩,
⟨1293,0xe6065,3,0x14343f38507⟩,
⟨1297,0xd6067,3,0x14443f38507⟩,
⟨1299,0xe6067,3,0x144c3f38507⟩,
⟨1301,0xe606b,3,0x14543f38507⟩,
⟨590,0x16203901a80cc064,4,0x49c141c0118022⟩,
⟨1294,0x1ca065,3,0x14383f38507⟩,
⟨1300,0x1ce067,3,0x14503f38507⟩,
⟨1289,0x1b40d2065,2,0x2848507⟩,
⟨1290,0x1d40d2065,2,0x2850507⟩,
⟨984,0x1a40ca045,2,0x1ec0507⟩,
⟨1292,0x1d40da065,2,0x2860507⟩,
⟨985,0x1b40ca045,2,0x1ec8507⟩,
⟨614,0x1b40ca025,2,0x1330507⟩,
⟨986,0x1d40ca045,2,0x1ed0507⟩,
⟨615,0x1d40ca025,2,0x1338507⟩,
⟨613,0x19408a025,2,0x1328507⟩,
⟨1295,0x1bc0d2067,2,0x2878507⟩,
⟨1296,0x1dc0d2067,2,0x2880507⟩,
⟨1014,0x1a40ce047,2,0x1fb0507⟩,
⟨1298,0x1dc0de067,2,0x2890507⟩,
⟨1015,0x1bc0ce047,2,0x1fb8507⟩,
⟨636,0x1bc0ce027,2,0x13e0507⟩,
⟨1016,0x1dc0ce047,2,0x1fc0507⟩,
⟨637,0x1dc0ce027,2,0x13e8507⟩,
⟨635,0x19c08e027,2,0x13d8507⟩,
⟨659,0x1c40d2067,2,0x149827e⟩,
⟨660,0x1e40d2067,2,0x14a027e⟩,
⟨654,0x1a40ce049,2,0x147027e⟩,
⟨657,0x1c40d2065,2,0x148827e⟩,
⟨658,0x1e40d2065,2,0x149027e⟩,
⟨653,0x1a40ca049,2,0x146827e⟩,
⟨661,0x1e40e2069,2,0x14a827e⟩,
⟨655,0x1c40d2049,2,0x147827e⟩,
⟨656,0x1e40d2049,2,0x148027e⟩,
⟨701,0xda06b,3,0xaf428382a6⟩,
⟨702,0xde06b,3,0xaf828382a6⟩,
⟨703,0xf606b,3,0xafc28382a6⟩,
⟨700,0xd604b,3,0xaf028382a6⟩,
⟨1164,0xea073,3,0x12302838479⟩,
⟨1165,0xee073,3,0x12342838479⟩,
⟨1166,0xf6073,3,0x12382838479⟩,
⟨776,0xe6033,3,0xc202838479⟩,
⟨36,0x116087,3,0x902c38000⟩,
⟨37,0x126087,3,0x942c38000⟩,
⟨0,0x12608b,3,0x982c38000⟩,
⟨38,0x6081840a2049022810c084,2,0x2c40587⟩,
⟨1416,0x23c112087,2,0x2c48587⟩,
⟨1417,0x25c112087,2,0x2c50587⟩,
⟨1418,0x31c112087,2,0x2c58587⟩,
⟨1419,0x25c11e087,2,0x2c60587⟩,
⟨1420,0x29c11e087,2,0x2c68587⟩,
⟨1421,0x31c11e087,2,0x2c70587⟩,
⟨1422,0x29c12e087,2,0x2c78587⟩,
⟨1423,0x31c12e087,2,0x2c80587⟩,
⟨1424,0x31c14e087,2,0x2c88587⟩,
⟨1425,0x244112087,2,0x2ce86cc⟩,
⟨1437,0x264112087,2,0x2cf06cc⟩,
⟨1438,0x324112087,2,0x2cf86cc⟩,
⟨1439,0x264122089,2,0x2dd86cc⟩,
⟨1467,0x324122089,2,0x2de86cc⟩,
⟨1469,0x324132089,2,0x2e186cc⟩,
⟨1426,0x11a08b,3,0x16483700587⟩,
⟨1427,0x11e08b,3,0x164c3700587⟩,
⟨1428,0x13608b,3,0x16503700587⟩,
⟨1429,0x19608b,3,0x16543700587⟩,
⟨1430,0x12a093,3,0x16583d68587⟩,
⟨1431,0x12e093,3,0x165c3d68587⟩,
⟨1432,0x136093,3,0x16603d68587⟩,
⟨1433,0x166093,3,0x16643d68587⟩,
⟨1434,0xa3,4,0xb341f9c3700587⟩,
⟨1475,0x2d415a0a5,2,0x35b86cc⟩,
⟨1719,0x39415a0a5,2,0x35c06cc⟩,
⟨1720,0x39416a0a5,2,0x35c86cc⟩,
⟨595,0x6901c80b40560294108024,2,0x129859a⟩,
⟨1721,0x2dc15e0a7,2,0x36106cc⟩,
⟨1452,0x2bc14e087,2,0x2d606cc⟩,
⟨1730,0x39c15e0a7,2,0x36186cc⟩,
⟨1453,0x2dc14e087,2,0x2d686cc⟩,
⟨1731,0x39c16e0a7,2,0x36206cc⟩,
⟨1454,0x39c14e087,2,0x2d706cc⟩,
⟨618,0x6981cc0b6057029c10c026,2,0x135059a⟩,
⟨668,0x14e0a5,3,0xa70366027e⟩,
⟨672,0x1620a7,3,0xa80366027e⟩,
⟨673,0x1720a7,3,0xa84366027e⟩,
⟨664,0x14e089,3,0xa60366027e⟩,
⟨674,0x1d20a7,3,0xa88366027e⟩,
⟨669,0x1620a5,3,0xa74366027e⟩,
⟨670,0x1720a5,3,0xa78366027e⟩,
⟨663,0x14a089,3,0xa5c366027e⟩,
⟨671,0x1d20a5,3,0xa7c366027e⟩,
⟨675,0x1720b1,3,0xa8c366027e⟩,
⟨665,0x162089,3,0xa64366027e⟩,
⟨676,0x1d20b1,3,0xa90366027e⟩,
⟨666,0x172089,3,0xa68366027e⟩,
⟨677,0x1d20b9,3,0xa94366027e⟩,
⟨638,0x1d2089,3,0xa6c366027e⟩,
⟨667,0x6a01d00b80580298148088,2,0x2da86cc⟩,
⟨709,0x15e0ad,3,0xb1437002a6⟩,
⟨710,0x1760ad,3,0xb1837002a6⟩,
⟨705,0x15a08b,3,0xb0437002a6⟩,
⟨711,0x1d60ad,3,0xb1c37002a6⟩,
⟨712,0x1760af,3,0xb2037002a6⟩,
⟨706,0x15e08b,3,0xb0837002a6⟩,
⟨713,0x1d60af,3,0xb2437002a6⟩,
⟨707,0x17608b,3,0xb0c37002a6⟩,
⟨714,0x1d60bb,3,0xb2837002a6⟩,
⟨678,0x1d608b,3,0xb1037002a6⟩,
⟨708,0x3540ea05d02b815808a,3,0x1728370059a⟩,
⟨1461,0x2f41620ad,2,0x37086e0⟩,
⟨1482,0x2c415a08d,2,0x2f106e0⟩,
⟨1506,0x3b41620ad,2,0x37106e0⟩,
⟨1722,0x2f415a0a5,2,0x35d06e0⟩,
⟨1505,0x2b414a08d,2,0x2f086e0⟩,
⟨1723,0x3b415a0a5,2,0x35d86e0⟩,
⟨1507,0x2f415a08d,2,0x2f186e0⟩,
⟨1732,0x3b417a0ad,2,0x37186e0⟩,
⟨1508,0x3b415a08d,2,0x2f206e0⟩,
⟨1761,0x2fc1620af,2,0x37206e0⟩,
⟨1538,0x2c415e08f,2,0x30106e0⟩,
⟨1762,0x3bc1620af,2,0x37286e0⟩,
⟨1733,0x2fc15e0a7,2,0x36286e0⟩,
⟨1537,0x2bc14e08f,2,0x30086e0⟩,
⟨1734,0x3bc15e0a7,2,0x36306e0⟩,
⟨1539,0x2fc15e08f,2,0x30186e0⟩,
⟨1763,0x3bc17e0af,2,0x37306e0⟩,
⟨1540,0x3bc15e08f,2,0x30206e0⟩,
⟨1743,0x3041620af,2,0x36786cc⟩,
⟨1563,0x2c415e091,2,0x30d86cc⟩,
⟨1744,0x3c41620af,2,0x36806cc⟩,
⟨1741,0x3041620ad,2,0x36686cc⟩,
⟨1562,0x2c415a091,2,0x30d06cc⟩,
⟨1742,0x3c41620ad,2,0x36706cc⟩,
⟨1564,0x304162091,2,0x30e06cc⟩,
⟨1745,0x3c41820b1,2,0x36886cc⟩,
⟨1565,0x3c4162091,2,0x30e86cc⟩,
⟨767,0x6c81e40ba05b02cc124032,2,0x17f859a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def a1 : List (Nat × Nat) := [(0,0x12608b),(1,0xe005),(2,0x34012005),(3,0x54012005),(4,0x114012005),(5,0x16005),(6,0x5401a005),(7,0x9401a005),(8,0x11401a005),(9,0x26005),(10,0x9402a005),(11,0x11402a005),(12,0x11404a005),(13,0x3c012007),(14,0x5c012007),(15,0x16007),(16,0x5c01e007),(17,0x9c01e007),(18,0x11c01e007),(19,0x26007),(20,0x9c02e007),(21,0x11c02e007),(22,0x11c04e007),(23,0x1a00b),(24,0x1e00b),(25,0x2600b),(26,0x3600b),(27,0x9600b),(28,0x11600b),(29,0x2a013),(30,0x2e013),(31,0x36013),(32,0x66013),(33,0x126013),(34,0x23),(35,0x43),(36,0x116087),(37,0x126087),(38,0x6081840a2049022810c084),(49,0x49014806401a00b004a004),(50,0x510188054026012008a004),(51,0x510188064026012008a004),(52,0x51018806402a013008a004),(56,0x44012005),(57,0x64012005),(58,0x124012005),(71,0xb404a005),(72,0xd404a005),(73,0x19404a005),(88,0x49814c06601b00b804e006),(89,0x51818c056027012008e006),(90,0x51818c066027012008e006),(91,0x51818c06602b012008e006),(92,0x51818c06602b013808e006),(96,0x44012007),(97,0x64012007),(98,0x124012007),(111,0xbc04e007),(112,0xdc04e007),(113,0x19c04e007),(129,0x4a00d00380180098048008),(139,0x64022009),(141,0x124022009),(145,0x124032009),(146,0x4a009),(147,0x4e009),(148,0x62009),(149,0x72009),(150,0xd2009),(151,0x112009),(160,0x25406a01d00b805800a),(162,0x52819406a027013009600a),(163,0x52819406a02d013009600a),(164,0x52819406a02d013809600a),(166,0x5a00b),(167,0x5e00b),(168,0x7600b),(169,0xd600b),(209,0xb404a00d),(210,0xc405a00d),(211,0xf405a00d),(212,0x1b405a00d),(261,0xbc04e00f),(262,0xc405e00f),(263,0xfc05e00f),(264,0x1bc05e00f),(306,0xc405a011),(307,0xc405e011),(308,0x104062011),(309,0x1c4062011),(323,0x4c816407201b00d0066012),(324,0x4c816407201d00d0066012),(325,0x4c816407201d00d8066012),(326,0x2a407202d01580a8012),(329,0xaa013),(330,0xae013),(331,0xb6013),(332,0xe6013),(371,0x15408a015),(372,0x1640aa015),(373,0x1740aa015),(374,0x1d40aa015),(411,0x15c08e017),(412,0x1640ae017),(413,0x17c0ae017),(414,0x1dc0ae017),(436,0xe406a019),(437,0x104072019),(464,0xec06601b),(465,0xf407601b),(466,0xfc07601b),(467,0x1ec07601b),(468,0x16c09601b),(469,0x1740b601b),(470,0x17c0b601b),(471,0x1ec0b601b),(590,0x16203901a80cc064),(595,0x6901c80b40560294108024),(597,0x4e025),(598,0xd405a025),(599,0x19405a025),(600,0x62025),(601,0x19406a025),(602,0x72025),(603,0xd2025),(604,0x14a025),(605,0xf405a025),(606,0x1b405a025),(613,0x19408a025),(614,0x1b40ca025),(615,0x1d40ca025),(618,0x6981cc0b6057029c10c026),(620,0xdc05e027),(621,0x19c05e027),(622,0x62027),(623,0x19c06e027),(624,0x72027),(625,0xd2027),(626,0x14e027),(627,0xfc05e027),(628,0x1bc05e027),(635,0x19c08e027),(636,0x1bc0ce027),(637,0x1dc0ce027),(638,0x1d2089),(639,0x10406202d),(640,0x1c406202d),(641,0x10406202f),(642,0x1c406202f),(643,0x72031),(644,0x1c4082031),(645,0xd2031),(646,0x162031),(647,0xe406e035),(648,0x104072035),(649,0x1e4072035),(650,0x104072037),(651,0x1e4082039),(652,0xd2039),(653,0x1a40ca049),(654,0x1a40ce049),(655,0x1c40d2049),(656,0x1e40d2049),(657,0x1c40d2065),(658,0x1e40d2065),(659,0x1c40d2067),(660,0x1e40d2067),(661,0x1e40e2069),(662,0x1d2069),(663,0x14a089),(664,0x14e089),(665,0x162089),(666,0x172089),(667,0x6a01d00b80580298148088),(668,0x14e0a5),(669,0x1620a5),(670,0x1720a5),(671,0x1d20a5),(672,0x1620a7),(673,0x1720a7),(674,0x1d20a7),(675,0x1720b1),(676,0x1d20b1),(677,0x1d20b9),(678,0x1d608b),(679,0x5e02d),(680,0xf406202d),(681,0x1b406202d),(682,0x7602d),(683,0x1b407a02d),(684,0xd602d),(685,0x15a02d),(686,0xfc06202f),(687,0x1bc06202f),(688,0x7602f),(689,0x1bc07e02f),(690,0xd602f),(691,0x15e02f),(692,0xf4076033),(693,0xfc076033),(694,0x1ec076033),(695,0xfc07a03b),(696,0x1ec07a03b),(697,0x1ec07e03b),(698,0xd603b),(699,0x17603b),(700,0xd604b),(701,0xda06b),(702,0xde06b),(703,0xf606b),(704,0x1d606b),(705,0x15a08b),(706,0x15e08b),(707,0x17608b),(708,0x3540ea05d02b815808a),(709,0x15e0ad),(710,0x1760ad),(711,0x1d60ad),(712,0x1760af),(713,0x1d60af),(714,0x1d60bb),(767,0x6c81e40ba05b02cc124032),(776,0xe6033),(950,0x51018806402a0130090045),(951,0x51818c06602b0138090047),(981,0x1640aa045),(982,0x1740aa045),(983,0x1d40aa045),(984,0x1a40ca045),(985,0x1b40ca045),(986,0x1d40ca045),(1011,0x1640ae047),(1012,0x17c0ae047),(1013,0x1dc0ae047),(1014,0x1a40ce047),(1015,0x1bc0ce047),(1016,0x1dc0ce047),(1068,0x1740b604b),(1069,0x17c0b604b),(1070,0x1ec0b604b),(1146,0xae055),(1147,0x1740b2055),(1148,0x1d40b2055),(1149,0xb6055),(1150,0x1d40ba055),(1151,0xe6055),(1152,0x1aa055),(1153,0x17c0b2057),(1154,0x1dc0b2057),(1155,0xb6057),(1156,0x1dc0be057),(1157,0xe6057),(1158,0x1ae057),(1159,0x17c0ba05b),(1160,0x1ec0ba05b),(1161,0x1ec0be05b),(1162,0xe605b),(1163,0x1b605b),(1164,0xea073),(1165,0xee073),(1166,0xf6073),(1167,0x1e6073),(1288,0xce065),(1289,0x1b40d2065),(1290,0x1d40d2065),(1291,0xd6065),(1292,0x1d40da065),(1293,0xe6065),(1294,0x1ca065),(1295,0x1bc0d2067),(1296,0x1dc0d2067),(1297,0xd6067),(1298,0x1dc0de067),(1299,0xe6067),(1300,0x1ce067),(1301,0xe606b),(1416,0x23c112087),(1417,0x25c112087),(1418,0x31c112087),(1419,0x25c11e087),(1420,0x29c11e087),(1421,0x31c11e087),(1422,0x29c12e087),(1423,0x31c12e087),(1424,0x31c14e087),(1425,0x244112087),(1426,0x11a08b),(1427,0x11e08b),(1428,0x13608b),(1429,0x19608b),(1430,0x12a093),(1431,0x12e093),(1432,0x136093),(1433,0x166093),(1434,0xa3),(1437,0x264112087),(1438,0x324112087),(1439,0x264122089),(1452,0x2bc14e087),(1453,0x2dc14e087),(1454,0x39c14e087),(1461,0x2f41620ad),(1467,0x324122089),(1469,0x324132089),(1475,0x2d415a0a5),(1482,0x2c415a08d),(1505,0x2b414a08d),(1506,0x3b41620ad),(1507,0x2f415a08d),(1508,0x3b415a08d),(1537,0x2bc14e08f),(1538,0x2c415e08f),(1539,0x2fc15e08f),(1540,0x3bc15e08f),(1562,0x2c415a091),(1563,0x2c415e091),(1564,0x304162091),(1565,0x3c4162091),(1719,0x39415a0a5),(1720,0x39416a0a5),(1721,0x2dc15e0a7),(1722,0x2f415a0a5),(1723,0x3b415a0a5),(1730,0x39c15e0a7),(1731,0x39c16e0a7),(1732,0x3b417a0ad),(1733,0x2fc15e0a7),(1734,0x3bc15e0a7),(1741,0x3041620ad),(1742,0x3c41620ad),(1743,0x3041620af),(1744,0x3c41620af),(1745,0x3c41820b1),(1761,0x2fc1620af),(1762,0x3bc1620af),(1763,0x3bc17e0af)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := Q7RupNew.carry 6 s0 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : Q7RupNew.checkCarry 6 s0 p1 a1 = true := by decide +kernel
def p2 : List Q7RupNew.Step := [
⟨766,0x6c81e40ba05a02cc124032,2,0x17f059a⟩,
⟨765,0x6c81e40b605a02cc124032,2,0x17e859a⟩,
⟨1746,0x2e416e0b5,2,0x36906cc⟩,
⟨1749,0x3041720b7,2,0x36a86cc⟩,
⟨1747,0x3041720b5,2,0x36986cc⟩,
⟨1631,0x2e416a099,2,0x32f86cc⟩,
⟨1748,0x3e41720b5,2,0x36a06cc⟩,
⟨1632,0x304172099,2,0x33006cc⟩,
⟨1750,0x3e41820b9,2,0x36b06cc⟩,
⟨1764,0x2fc17a0bb,2,0x37506e0⟩,
⟨1765,0x2f41760b3,2,0x37386e0⟩,
⟨1650,0x2f417609b,2,0x33906e0⟩,
⟨1766,0x3ec17a0bb,2,0x37586e0⟩,
⟨1767,0x2fc1760b3,2,0x37406e0⟩,
⟨1651,0x2fc17609b,2,0x33986e0⟩,
⟨1768,0x3ec17e0bb,2,0x37606e0⟩,
⟨1649,0x2ec16609b,2,0x33886e0⟩,
⟨1769,0x3ec1760b3,2,0x37486e0⟩,
⟨1652,0x3ec17609b,2,0x33a06e0⟩,
⟨1415,0xc3,4,0xb361f9c3d68587⟩,
⟨958,0x7101c80d40660314108044,2,0x1df0587⟩,
⟨957,0x7101c80d40640314108044,2,0x1de8587⟩,
⟨956,0x7101c80cc0640314108044,2,0x1de0587⟩,
⟨955,0x7101a80cc0640314108044,2,0x1dd8587⟩,
⟨992,0x7181cc0d6067031c10c046,2,0x1f00587⟩,
⟨991,0x7181cc0d6064031c10c046,2,0x1ef8587⟩,
⟨990,0x7181cc0ce064031c10c046,2,0x1ef0587⟩,
⟨989,0x7181ac0ce064031c10c046,2,0x1ee8587⟩,
⟨993,0x7181cc0d6067032018e046,2,0x1f08587⟩,
⟨1062,0x7281d40da067032c11404a,2,0x2130587⟩,
⟨1061,0x7281d40da066032c11404a,2,0x2128587⟩,
⟨1060,0x7281d40ce066032c11404a,2,0x2120587⟩,
⟨1172,0x1ae0d5,3,0x12503d68479⟩,
⟨1173,0x1b60d5,3,0x12543d68479⟩,
⟨1174,0x1e60d5,3,0x12583d68479⟩,
⟨1168,0x1aa093,3,0x12403d68479⟩,
⟨1175,0x1b60d7,3,0x125c3d68479⟩,
⟨1176,0x1e60d7,3,0x12603d68479⟩,
⟨1169,0x1ae093,3,0x12443d68479⟩,
⟨1177,0x1e60db,3,0x12643d68479⟩,
⟨1170,0x1b6093,3,0x12483d68479⟩,
⟨1145,0x1e6093,3,0x124c3d68479⟩,
⟨1171,0x3a40f206d03581a8092,3,0x18a03d68587⟩,
⟨1435,0x3741b20d5,2,0x3d707ad⟩,
⟨1576,0x3641aa0c5,2,0x3ab07ad⟩,
⟨1770,0x3d41b20d5,2,0x3d787ad⟩,
⟨1598,0x3641aa095,2,0x31f07ad⟩,
⟨1771,0x3741aa0c5,2,0x3ab87ad⟩,
⟨1772,0x3d41ba0d5,2,0x3d807ad⟩,
⟨1599,0x3741aa095,2,0x31f87ad⟩,
⟨1878,0x3d41aa0c5,2,0x3ac07ad⟩,
⟨1597,0x35418a095,2,0x31e87ad⟩,
⟨1600,0x3d41aa095,2,0x32007ad⟩,
⟨1879,0x37c1b20d7,2,0x3d887ad⟩,
⟨1880,0x3641ae0c7,2,0x3b487ad⟩,
⟨1897,0x3dc1b20d7,2,0x3d907ad⟩,
⟨1621,0x3641ae097,2,0x32a87ad⟩,
⟨1898,0x37c1ae0c7,2,0x3b507ad⟩,
⟨1966,0x3dc1be0d7,2,0x3d987ad⟩,
⟨1622,0x37c1ae097,2,0x32b07ad⟩,
⟨1899,0x3dc1ae0c7,2,0x3b587ad⟩,
⟨1620,0x35c18e097,2,0x32a07ad⟩,
⟨1623,0x3dc1ae097,2,0x32b87ad⟩,
⟨1967,0x37c1ba0db,2,0x3da07ad⟩,
⟨1921,0x3741b60cb,2,0x3c087ad⟩,
⟨1968,0x3ec1ba0db,2,0x3da87ad⟩,
⟨1654,0x3741b609b,2,0x33b07ad⟩,
⟨1922,0x37c1b60cb,2,0x3c107ad⟩,
⟨1969,0x3ec1be0db,2,0x3db07ad⟩,
⟨1655,0x37c1b609b,2,0x33b87ad⟩,
⟨1923,0x3ec1b60cb,2,0x3c187ad⟩,
⟨1653,0x36c19609b,2,0x33a87ad⟩,
⟨1656,0x3ec1b609b,2,0x33c07ad⟩,
⟨1302,0x1ce0e5,3,0x14583f38507⟩,
⟨1303,0x1d60e5,3,0x145c3f38507⟩,
⟨1304,0x1e60e5,3,0x14603f38507⟩,
⟨1305,0x1d60e7,3,0x14643f38507⟩,
⟨1306,0x1e60e7,3,0x14683f38507⟩,
⟨1287,0x1e60eb,3,0x146c3f38507⟩,
⟨1307,0x1e207903a81cc0e4,4,0xd6c1f9c2c3859a⟩,
⟨1718,0x3b41d20e5,2,0x3f407e7⟩,
⟨1970,0x3d41d20e5,2,0x3f487e7⟩,
⟨1881,0x3a41ca0c5,2,0x3ac87e7⟩,
⟨1971,0x3d41da0e5,2,0x3f507e7⟩,
⟨1882,0x3b41ca0c5,2,0x3ad07e7⟩,
⟨1728,0x3b41ca0a5,2,0x36007e7⟩,
⟨1883,0x3d41ca0c5,2,0x3ad87e7⟩,
⟨1729,0x3d41ca0a5,2,0x36087e7⟩,
⟨1727,0x39418a0a5,2,0x35f87e7⟩,
⟨1972,0x3bc1d20e7,2,0x3f587e7⟩,
⟨1973,0x3dc1d20e7,2,0x3f607e7⟩,
⟨1900,0x3a41ce0c7,2,0x3b607e7⟩,
⟨1974,0x3dc1de0e7,2,0x3f687e7⟩,
⟨1901,0x3bc1ce0c7,2,0x3b687e7⟩,
⟨1738,0x3bc1ce0a7,2,0x36507e7⟩,
⟨1902,0x3dc1ce0c7,2,0x3b707e7⟩,
⟨1739,0x3dc1ce0a7,2,0x36587e7⟩,
⟨1737,0x39c18e0a7,2,0x36487e7⟩,
⟨1757,0x3c41d20e7,2,0x36e86cc⟩,
⟨1758,0x3e41d20e7,2,0x36f06cc⟩,
⟨1752,0x3a41ce0c9,2,0x36c06cc⟩,
⟨1755,0x3c41d20e5,2,0x36d86cc⟩,
⟨1756,0x3e41d20e5,2,0x36e06cc⟩,
⟨1751,0x3a41ca0c9,2,0x36b86cc⟩,
⟨1759,0x3e41e20e9,2,0x36f86cc⟩,
⟨1753,0x3c41d20c9,2,0x36c86cc⟩,
⟨1740,0x3e41d20c9,2,0x36d06cc⟩,
⟨1754,0x1da0eb,3,0x1bb83f386e0⟩,
⟨1774,0x1de0eb,3,0x1bbc3f386e0⟩,
⟨1775,0x1f60eb,3,0x1bc03f386e0⟩,
⟨1760,0x1d60cb,3,0x1bb43f386e0⟩,
⟨1773,0x1ea0f3,3,0x1edc3f387ad⟩,
⟨1776,0x1ee0f3,3,0x1ee03f387ad⟩,
⟨1975,0x1f60f3,3,0x1ee43f387ad⟩,
⟨1807,0x1e60b3,3,0x1c3c3f387ad⟩,
⟨39,0x49022810c084009002800c004,5,0x270b0e16680118022⟩,
⟨161,0x1d40ba05702b011406a01d00b805800a,3,0x2842cd0022⟩,
⟨327,0x1e40da06b035012407202d01580a8012,3,0x51c2c38023⟩,
⟨591,0x7903a81cc0e403901a80cc064,5,0x24f0b0e16680118022⟩,
⟨53,0x568004,2,0x1a859c⟩,
⟨34,0x2d2,3,0x9402cd0022⟩,
⟨592,0xbc45b9,2,0x5918022⟩,
⟨35,0x2f2,3,0xee02c38023⟩,
⟨952,0x10dc845,2,0x5b28023⟩,
⟨1965,0x1903,2,0x6408c82⟩,
⟨1976,0x18ed,2,0x63f87ad⟩,
⟨1976,0x18d7,2,0x63e07b8⟩,
⟨1977,0x339d9b7,2,0x5920022⟩,
⟨2023,0x33a19b9,2,0x5928022⟩,
⟨2024,0x33a59bb,2,0x5930022⟩,
⟨34,0x33a99bd,2,0x5938022⟩,
⟨2025,0x3505a6b,2,0x5b30023⟩,
⟨2026,0x3509a6d,2,0x5b38023⟩,
⟨2027,0x350da6f,2,0x5b40023⟩,
⟨35,0x3511a71,2,0x5b48023⟩,
⟨2028,0x1bc3,2,0x67b0cf7⟩,
⟨2029,0x1bad,2,0x67a07ec⟩,
⟨2851,0x1b97,2,0x67887ed⟩,
⟨2852,0x1b81,2,0x6768b23⟩,
⟨2853,0x1b6b,2,0x6748b24⟩,
⟨2854,0x1b55,2,0x6720b25⟩,
⟨55,0x41008802400a0030010005,2,0x1b859c⟩,
⟨38,0xc10248114086,4,0x4c161c2cd059c⟩,
⟨137,0x620190098048022410c008,2,0x44859c⟩,
⟨185,0x6301980ac04e023411400c,2,0x5c859c⟩,
⟨184,0x6301980ac048023411400c,2,0x5c059c⟩,
⟨183,0x63019809c048023411400c,2,0x5b859c⟩,
⟨182,0x63015809c048023411400c,2,0x5b059c⟩,
⟨344,0x6501a80b404e0254124014,2,0xac059c⟩,
⟨343,0x6501a80b404c0254124014,2,0xab859c⟩,
⟨342,0x6501a809c04c0254124014,2,0xab059c⟩,
⟨341,0x65016809c04c0254124014,2,0xaa859c⟩,
⟨595,0x3480e405a02b014a024,2,0x129859c⟩,
⟨958,0x3880e406a033018a044,2,0x1df059c⟩,
⟨957,0x3880e406a032018a044,2,0x1de859c⟩,
⟨956,0x3880e4066032018a044,2,0x1de059c⟩,
⟨955,0x3880d4066032018a044,2,0x1dd859c⟩,
⟨223,0x11a00d,2,0x6f8acc⟩,
⟨275,0x11e00f,2,0x898acd⟩,
⟨320,0x122011,2,0xa00ace⟩,
⟨375,0x12a015,2,0xbb8acf⟩,
⟨415,0x12e017,2,0xcf8ad0⟩,
⟨447,0x132019,2,0xdf8ad1⟩,
⟨472,0x13601b,2,0xec0ad2⟩,
⟨507,0x13a01d,2,0xfd8ad3⟩,
⟨544,0x13e01f,2,0x1100ad4⟩,
⟨589,0x142021,2,0x1268ad5⟩,
⟨777,0x166033,2,0x1848ad6⟩,
⟨858,0x172039,2,0x1ad0adf⟩,
⟨889,0x17a03d,2,0x1bc8ae0⟩,
⟨912,0x17e03f,2,0x1c80ae1⟩,
⟨987,0x18a045,2,0x1ed8ae3⟩,
⟨1017,0x18e047,2,0x1fc8ae4⟩,
⟨1071,0x19604b,2,0x2178ae6⟩,
⟨1095,0x19a04d,2,0x2238ae7⟩,
⟨1117,0x19e04f,2,0x22e8ae8⟩,
⟨1144,0x1a2051,2,0x23c0ae9⟩,
⟨1214,0x1b2059,2,0x25f0aea⟩,
⟨1239,0x1ba05d,2,0x26b8aeb⟩,
⟨1256,0x1be05f,2,0x2740aec⟩,
⟨1334,0x1da06d,2,0x29b0aed⟩,
⟨1344,0x1de06f,2,0x2a00aee⟩,
⟨1355,0x1e2071,2,0x2a58aef⟩,
⟨1366,0x1ea075,2,0x2ab0af0⟩,
⟨1375,0x1ee077,2,0x2af8af1⟩,
⟨1383,0x1f2079,2,0x2b38af2⟩,
⟨1390,0x1f607b,2,0x2b70af3⟩,
⟨1398,0x1fa07d,2,0x2bb0af4⟩,
⟨1406,0x1fe07f,2,0x2bf0af5⟩,
⟨1414,0x202081,2,0x2c30af6⟩,
⟨39,0x248114086009002800c004,2,0x13859c⟩,
⟨1415,0x1a5e331,2,0x5eb0c0b⟩,
⟨1434,0x317e325,2,0x5e307b8⟩,
⟨1436,0x31d632b,2,0x5e807ad⟩,
⟨1965,0x3202331,2,0x5ec0c82⟩,
⟨1976,0x367a317,2,0x5d40b26⟩,
⟨2764,0x36a631b,2,0x5da8b25⟩,
⟨2765,0x36d2321,2,0x5de8b24⟩,
⟨2766,0x36fe323,2,0x5e18b23⟩,
⟨2029,0x372a329,2,0x5e687ed⟩,
⟨2028,0x375632d,2,0x5e987ec⟩,
⟨2767,0x378232f,2,0x5ea8cf7⟩,
⟨2768,0x8983fd,2,0x5ec8bda⟩,
⟨2768,0x8e83fd,2,0x5680bdb⟩,
⟨2769,0x13188ea2c3,2,0x5ee0b07⟩,
⟨2770,0xb20541,2,0x5ef8be0⟩,
⟨2770,0xb70541,2,0x5690be1⟩,
⟨2771,0xd08635,2,0x5f18be4⟩,
⟨2772,0xef0729,2,0x5f38be8⟩,
⟨2773,0xf90779,2,0x5f48bea⟩,
⟨2773,0x1fc8ef22ed,2,0x56a8b58⟩,
⟨952,0x10dc81d,2,0x5f583b8⟩,
⟨952,0x226103a2f5,2,0x1dc0b6a⟩,
⟨2774,0x12248c3,2,0x5f60bed⟩,
⟨2783,0x12c4913,2,0x5f70bef⟩,
⟨2784,0x2771316305,2,0x5f88b82⟩,
⟨2785,0x14589dd,2,0x5f90bf3⟩,
⟨2785,0x14a89dd,2,0x5708bf4⟩,
⟨2787,0x1548a55,2,0x5fa8bf6⟩,
⟨2787,0x2b394aa311,2,0x5718b9b⟩,
⟨2788,0x2be154e311,2,0x5fc8b9c⟩,
⟨2788,0x2c8154e311,2,0x5fd8ae4⟩,
⟨2790,0x168caf7,2,0x5fd0bfc⟩,
⟨2790,0x2dc15ee319,2,0x5730ba9⟩,
⟨2791,0x2dc9642319,2,0x5fe8baa⟩,
⟨2790,0x5cd2bdc636319,2,0x5730baf⟩,
⟨2791,0x5ce2c84636319,2,0x5738bb0⟩,
⟨2790,0x5e12bdc636319,2,0x5ff0ae6⟩,
⟨2791,0x5e22c84636319,2,0x5ff8ae7⟩,
⟨2790,0x5f52bdc636319,2,0x6000ae6⟩,
⟨2791,0x5f62c84636319,2,0x6008ae7⟩,
⟨2790,0x6092bdc636319,2,0x6010ae6⟩,
⟨2791,0x60a2c84636319,2,0x6018ae7⟩,
⟨2790,0xc3c57b8c8c636319,2,0x5df0ae6⟩,
⟨2791,0xc3e5908c8c636319,2,0x5df8ae7⟩,
⟨2791,0xc665908c8c636319,2,0x6028ae7⟩,
⟨2792,0x1a0ccb7,2,0x6040c09⟩,
⟨2792,0x1a5ccb7,2,0x5740c0a⟩,
⟨1415,0x196e331,2,0x5740587⟩,
⟨2792,0xb685a8458e2c5,2,0x5860b10⟩,
⟨2792,0xb735a8458e2c5,2,0x60b0ae8⟩,
⟨2793,0x2e6d70b,2,0x6100c26⟩,
⟨2793,0x5d3ae162e1,2,0x5748b3d⟩,
⟨2794,0x2f81795,2,0x61d0c40⟩,
⟨2795,0x30357ef,2,0x6280c55⟩,
⟨2795,0x30617ef,2,0x5758c5a⟩,
⟨2796,0x309181d,2,0x62d8c5f⟩,
⟨2797,0x62330be319,2,0x6338bab⟩,
⟨2798,0x623b0c2319,2,0x6340bac⟩,
⟨2799,0x319d8a3,2,0x6388c75⟩,
⟨2799,0x639b146327,2,0x5778bc8⟩,
⟨2800,0x65d328e2c3,2,0x6430b08⟩,
⟨1977,0x339d9a1,2,0x64987b9⟩,
⟨1977,0x33c99a1,2,0x3dc8c98⟩,
⟨2024,0x33d19bb,2,0x3f40c9a⟩,
⟨34,0x33d59bd,2,0x110c9b⟩,
⟨2801,0x68633d62dd,2,0x6520b37⟩,
⟨2802,0x695344e2eb,2,0x6550b54⟩,
⟨2025,0x3505a55,2,0x65987e9⟩,
⟨2803,0x6c235b630b,2,0x6640b8f⟩,
⟨2804,0x6d8b66a31b,2,0x66e0bb1⟩,
⟨2805,0x6e436c6323,2,0x6728bc0⟩,
⟨2806,0x6efb72232d,2,0x6770bd1⟩,
⟨53,0x3234004,2,0x1a8af7⟩,
⟨2807,0xf48110008,2,0x57d008a⟩,
⟨138,0x59c0110008,2,0x57d808a⟩,
⟨2810,0x5a1811800c,2,0x58080ba⟩,
⟨186,0xb4459c411800c,2,0x5d0b00⟩,
⟨2811,0xb4f5a1c11c00e,2,0x780b02⟩,
⟨240,0xb505a2411c00e,2,0x780b03⟩,
⟨2767,0x6f041fc07e,2,0x567857d⟩,
⟨1405,0xdeb6efc1fc07e,2,0x2be8bd4⟩,
⟨2768,0x11d07a62bb,2,0x5680afc⟩,
⟨2812,0x146098e2c9,2,0x5ee8b11⟩,
⟨2812,0x150098e2c9,2,0x5ef0afc⟩,
⟨592,0xbc4541,2,0x1280ad2⟩,
⟨2770,0x18d0bc62d7,2,0x5f10b2d⟩,
⟨2770,0x1a10bc62d7,2,0x5698ad2⟩,
⟨2771,0x1c00d5e2e1,2,0x5f28b3c⟩,
⟨2771,0x1ca0d5e2e1,2,0x5f30ad3⟩,
⟨2772,0x1fc8e522ed,2,0x56a0ad5⟩,
⟨952,0x46120745ee2f5,2,0x5b703b8⟩,
⟨2773,0x12c48c3,2,0x56f8ad6⟩,
⟨2774,0x27712c6305,2,0x5f80ae0⟩,
⟨2783,0x29f93ba30d,2,0x5708b94⟩,
⟨2784,0x2b393ba311,2,0x5708ae3⟩,
⟨2783,0x2a993ba30d,2,0x5fb8adf⟩,
⟨2784,0x2bd93ba311,2,0x5fc0ae0⟩,
⟨2785,0x18ccaa71918c6c632311,2,0x5720ae7⟩,
⟨2787,0xc6457b8c8c636319,2,0x6020ae6⟩,
⟨2787,0x191caf71938c8c636319,2,0x5e38ae3⟩,
⟨1415,0x191e331,2,0x2c38c07⟩,
⟨2788,0x5a18110008,2,0x606008a⟩,
⟨138,0x16880460220018008,2,0x4500ba⟩,
⟨186,0x169e0460220018008,2,0x607008a⟩,
⟨138,0x5a8011c08c0440038018008,2,0x78008a⟩,
⟨240,0x2d65687,2,0x6068c0f⟩,
⟨2790,0x5ad2d0e2c5,2,0x6068b0b⟩,
⟨138,0x16e61638b1411c08c0440038018008,2,0x574008a⟩,
⟨138,0x16fc1638b1411c08c0440038018008,2,0x60d808a⟩,
⟨2791,0x2e7170d,2,0x6138c21⟩,
⟨2792,0x5ce2e162d7,2,0x6138b2e⟩,
⟨2816,0x2e7570f,2,0x6140c22⟩,
⟨2817,0x5ceae1a2d7,2,0x6140b2f⟩,
⟨2818,0x2e79711,2,0x6148c23⟩,
⟨2819,0x5cf2e1e2d7,2,0x6148b30⟩,
⟨2823,0x2e7d713,2,0x6150c24⟩,
⟨2824,0x5cfae222d7,2,0x6150b31⟩,
⟨2827,0x2e81715,2,0x6158c25⟩,
⟨2828,0x5d02e262d7,2,0x6158b32⟩,
⟨2832,0x5dbae822e1,2,0x61a0b41⟩,
⟨2833,0x5dfaea22e9,2,0x6188b4f⟩,
⟨2851,0xbbf5d3c5d22e3,2,0x5a78b42⟩,
⟨2852,0x5e6aeda2e9,2,0x61c8b52⟩,
⟨2853,0xbce5db45da2e9,2,0x5a90b5c⟩,
⟨2854,0xbcf5dbc5da2e9,2,0x5a98b5d⟩,
⟨2794,0x2f8177f,2,0x61b0aea⟩,
⟨2854,0xbda5dbc5da2e9,2,0x61f8b26⟩,
⟨2794,0x5f62efe2f7,2,0x5750b6f⟩,
⟨2855,0x2fb17ad,2,0x6208c46⟩,
⟨2861,0x5f6af5a2f7,2,0x6208b70⟩,
⟨2855,0x2fdd7ad,2,0x6258b27⟩,
⟨2794,0x5fbaefe2f7,2,0x6258aea⟩,
⟨2862,0x300d7db,2,0x6260c51⟩,
⟨2863,0x6022fb6301,2,0x6260b7f⟩,
⟨2862,0x30397db,2,0x62b0b2e⟩,
⟨2864,0x303d7f3,2,0x62b8c52⟩,
⟨2863,0x607afb6301,2,0x62b8b2f⟩,
⟨2865,0x30417f5,2,0x62c0c53⟩,
⟨2866,0x6082fe6301,2,0x62c0b80⟩,
⟨2871,0x30457f7,2,0x62c8c54⟩,
⟨2876,0x608afea301,2,0x62c8b81⟩,
⟨2795,0x6122fde30d,2,0x5758b95⟩,
⟨2877,0x30c1835,2,0x6300c64⟩,
⟨2881,0x618b06a30f,2,0x6300b99⟩,
⟨2797,0x6233092319,2,0x6318aed⟩,
⟨2877,0x623b06a319,2,0x59e8aee⟩,
⟨2798,0xc47612463230f,2,0x5770b98⟩,
⟨2882,0x30f184d,2,0x6348c65⟩,
⟨2881,0x61e306a30f,2,0x6348b41⟩,
⟨2895,0x30f584f,2,0x6350c66⟩,
⟨2898,0x61eb09a30f,2,0x6350b9a⟩,
⟨2899,0x31cd8bb,2,0x63b0c79⟩,
⟨2900,0x63a3176327,2,0x63b0bc9⟩,
⟨2904,0x31d58bf,2,0x63d8c78⟩,
⟨2908,0x63ab17a325,2,0x63d8bc5⟩,
⟨2899,0x63fb17632b,2,0x5a98bce⟩,
⟨2799,0xc7f628c656327,2,0x5e70aef⟩,
⟨2909,0x3260004,2,0x1a8c83⟩,
⟨53,0x64c856e004,2,0x1a8af8⟩,
⟨2808,0x652056e004,2,0x6428035⟩,
⟨53,0xca50aec56e004,2,0x1a8afe⟩,
⟨2814,0xcb00aec56e004,2,0x6440035⟩,
⟨53,0x19621608aec56e004,2,0x5830035⟩,
⟨53,0x19781608aec56e004,2,0x6458035⟩,
⟨2822,0x3341975,2,0x6460c8f⟩,
⟨2841,0x668b2ea2cd,2,0x6460b19⟩,
⟨2836,0x669b2f22c9,2,0x6490b14⟩,
⟨1977,0x33c9975,2,0x58307b9⟩,
⟨2822,0x66e32ea2cf,2,0x5830b1c⟩,
⟨2844,0x33a19a3,2,0x3f38c94⟩,
⟨2023,0x67432ea2cf,2,0x3f38b06⟩,
⟨2822,0x33d59a7,2,0x110c96⟩,
⟨34,0x67ab34a2cf,2,0x110b1e⟩,
⟨2846,0x33f5975,2,0x3dc8c9c⟩,
⟨1977,0x67f32ea2dd,2,0x3dc8b34⟩,
⟨2868,0x33f99d1,2,0x64c8c9d⟩,
⟨2869,0x67fb3a22dd,2,0x64c8b35⟩,
⟨2917,0x33fd9bb,2,0x3f40c9e⟩,
⟨2024,0x68033762dd,2,0x3f40b36⟩,
⟨2870,0x3421975,2,0x58f0ca0⟩,
⟨2846,0x684b2ea2df,2,0x58f0b38⟩,
⟨2872,0x344d975,2,0x59b0ca5⟩,
⟨2870,0x68a32ea2e5,2,0x59b0b47⟩,
⟨2875,0x68bb4022df,2,0x6548b3b⟩,
⟨2801,0x68bb3d62dd,2,0x6548af1⟩,
⟨2887,0x68fb2ea2e7,2,0x59c0b4b⟩,
⟨2802,0x69532ea2eb,2,0x59c0af2⟩,
⟨2872,0x34b5a2f,2,0x6590cae⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def a2 : List (Nat × Nat) := [(34,0x67ab34a2cf),(35,0x3511a71),(38,0xc10248114086),(39,0x248114086009002800c004),(53,0x19781608aec56e004),(55,0x41008802400a0030010005),(137,0x620190098048022410c008),(138,0x16fc1638b1411c08c0440038018008),(161,0x1d40ba05702b011406a01d00b805800a),(182,0x63015809c048023411400c),(183,0x63019809c048023411400c),(184,0x6301980ac048023411400c),(185,0x6301980ac04e023411400c),(186,0x169e0460220018008),(223,0x11a00d),(240,0x2d65687),(275,0x11e00f),(320,0x122011),(327,0x1e40da06b035012407202d01580a8012),(341,0x65016809c04c0254124014),(342,0x6501a809c04c0254124014),(343,0x6501a80b404c0254124014),(344,0x6501a80b404e0254124014),(375,0x12a015),(415,0x12e017),(447,0x132019),(472,0x13601b),(507,0x13a01d),(544,0x13e01f),(589,0x142021),(591,0x7903a81cc0e403901a80cc064),(592,0xbc4541),(595,0x3480e405a02b014a024),(765,0x6c81e40b605a02cc124032),(766,0x6c81e40ba05a02cc124032),(777,0x166033),(858,0x172039),(889,0x17a03d),(912,0x17e03f),(952,0x46120745ee2f5),(955,0x3880d4066032018a044),(956,0x3880e4066032018a044),(957,0x3880e406a032018a044),(958,0x3880e406a033018a044),(987,0x18a045),(989,0x7181ac0ce064031c10c046),(990,0x7181cc0ce064031c10c046),(991,0x7181cc0d6064031c10c046),(992,0x7181cc0d6067031c10c046),(993,0x7181cc0d6067032018e046),(1017,0x18e047),(1060,0x7281d40ce066032c11404a),(1061,0x7281d40da066032c11404a),(1062,0x7281d40da067032c11404a),(1071,0x19604b),(1095,0x19a04d),(1117,0x19e04f),(1144,0x1a2051),(1145,0x1e6093),(1168,0x1aa093),(1169,0x1ae093),(1170,0x1b6093),(1171,0x3a40f206d03581a8092),(1172,0x1ae0d5),(1173,0x1b60d5),(1174,0x1e60d5),(1175,0x1b60d7),(1176,0x1e60d7),(1177,0x1e60db),(1214,0x1b2059),(1239,0x1ba05d),(1256,0x1be05f),(1287,0x1e60eb),(1302,0x1ce0e5),(1303,0x1d60e5),(1304,0x1e60e5),(1305,0x1d60e7),(1306,0x1e60e7),(1307,0x1e207903a81cc0e4),(1334,0x1da06d),(1344,0x1de06f),(1355,0x1e2071),(1366,0x1ea075),(1375,0x1ee077),(1383,0x1f2079),(1390,0x1f607b),(1398,0x1fa07d),(1405,0xdeb6efc1fc07e),(1406,0x1fe07f),(1414,0x202081),(1415,0x191e331),(1434,0x317e325),(1435,0x3741b20d5),(1436,0x31d632b),(1576,0x3641aa0c5),(1597,0x35418a095),(1598,0x3641aa095),(1599,0x3741aa095),(1600,0x3d41aa095),(1620,0x35c18e097),(1621,0x3641ae097),(1622,0x37c1ae097),(1623,0x3dc1ae097),(1631,0x2e416a099),(1632,0x304172099),(1649,0x2ec16609b),(1650,0x2f417609b),(1651,0x2fc17609b),(1652,0x3ec17609b),(1653,0x36c19609b),(1654,0x3741b609b),(1655,0x37c1b609b),(1656,0x3ec1b609b),(1718,0x3b41d20e5),(1727,0x39418a0a5),(1728,0x3b41ca0a5),(1729,0x3d41ca0a5),(1737,0x39c18e0a7),(1738,0x3bc1ce0a7),(1739,0x3dc1ce0a7),(1740,0x3e41d20c9),(1746,0x2e416e0b5),(1747,0x3041720b5),(1748,0x3e41720b5),(1749,0x3041720b7),(1750,0x3e41820b9),(1751,0x3a41ca0c9),(1752,0x3a41ce0c9),(1753,0x3c41d20c9),(1754,0x1da0eb),(1755,0x3c41d20e5),(1756,0x3e41d20e5),(1757,0x3c41d20e7),(1758,0x3e41d20e7),(1759,0x3e41e20e9),(1760,0x1d60cb),(1764,0x2fc17a0bb),(1765,0x2f41760b3),(1766,0x3ec17a0bb),(1767,0x2fc1760b3),(1768,0x3ec17e0bb),(1769,0x3ec1760b3),(1770,0x3d41b20d5),(1771,0x3741aa0c5),(1772,0x3d41ba0d5),(1773,0x1ea0f3),(1774,0x1de0eb),(1775,0x1f60eb),(1776,0x1ee0f3),(1807,0x1e60b3),(1878,0x3d41aa0c5),(1879,0x37c1b20d7),(1880,0x3641ae0c7),(1881,0x3a41ca0c5),(1882,0x3b41ca0c5),(1883,0x3d41ca0c5),(1897,0x3dc1b20d7),(1898,0x37c1ae0c7),(1899,0x3dc1ae0c7),(1900,0x3a41ce0c7),(1901,0x3bc1ce0c7),(1902,0x3dc1ce0c7),(1921,0x3741b60cb),(1922,0x37c1b60cb),(1923,0x3ec1b60cb),(1965,0x3202331),(1966,0x3dc1be0d7),(1967,0x37c1ba0db),(1968,0x3ec1ba0db),(1969,0x3ec1be0db),(1970,0x3d41d20e5),(1971,0x3d41da0e5),(1972,0x3bc1d20e7),(1973,0x3dc1d20e7),(1974,0x3dc1de0e7),(1975,0x1f60f3),(1976,0x367a317),(1977,0x67f32ea2dd),(2023,0x67432ea2cf),(2024,0x68033762dd),(2025,0x3505a55),(2026,0x3509a6d),(2027,0x350da6f),(2028,0x375632d),(2029,0x372a329),(2764,0x36a631b),(2765,0x36d2321),(2766,0x36fe323),(2767,0x6f041fc07e),(2768,0x11d07a62bb),(2769,0x13188ea2c3),(2770,0x1a10bc62d7),(2771,0x1ca0d5e2e1),(2772,0x1fc8e522ed),(2773,0x12c48c3),(2774,0x27712c6305),(2783,0x2a993ba30d),(2784,0x2bd93ba311),(2785,0x18ccaa71918c6c632311),(2787,0x191caf71938c8c636319),(2788,0x5a18110008),(2790,0x5ad2d0e2c5),(2791,0x2e7170d),(2792,0x5ce2e162d7),(2793,0x5d3ae162e1),(2794,0x5fbaefe2f7),(2795,0x6122fde30d),(2796,0x309181d),(2797,0x6233092319),(2798,0xc47612463230f),(2799,0xc7f628c656327),(2800,0x65d328e2c3),(2801,0x68bb3d62dd),(2802,0x69532ea2eb),(2803,0x6c235b630b),(2804,0x6d8b66a31b),(2805,0x6e436c6323),(2806,0x6efb72232d),(2807,0xf48110008),(2808,0x652056e004),(2810,0x5a1811800c),(2811,0xb4f5a1c11c00e),(2812,0x150098e2c9),(2814,0xcb00aec56e004),(2816,0x2e7570f),(2817,0x5ceae1a2d7),(2818,0x2e79711),(2819,0x5cf2e1e2d7),(2822,0x33d59a7),(2823,0x2e7d713),(2824,0x5cfae222d7),(2827,0x2e81715),(2828,0x5d02e262d7),(2832,0x5dbae822e1),(2833,0x5dfaea22e9),(2836,0x669b2f22c9),(2841,0x668b2ea2cd),(2844,0x33a19a3),(2846,0x684b2ea2df),(2851,0xbbf5d3c5d22e3),(2852,0x5e6aeda2e9),(2853,0xbce5db45da2e9),(2854,0xbda5dbc5da2e9),(2855,0x2fdd7ad),(2861,0x5f6af5a2f7),(2862,0x30397db),(2863,0x607afb6301),(2864,0x303d7f3),(2865,0x30417f5),(2866,0x6082fe6301),(2868,0x33f99d1),(2869,0x67fb3a22dd),(2870,0x68a32ea2e5),(2871,0x30457f7),(2872,0x34b5a2f),(2875,0x68bb4022df),(2876,0x608afea301),(2877,0x623b06a319),(2881,0x61e306a30f),(2882,0x30f184d),(2887,0x68fb2ea2e7),(2895,0x30f584f),(2898,0x61eb09a30f),(2899,0x63fb17632b),(2900,0x63a3176327),(2904,0x31d58bf),(2908,0x63ab17a325),(2909,0x3260004),(2917,0x33fd9bb)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := Q7RupNew.carry 6 s1 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : Q7RupNew.checkCarry 6 s1 p2 a2 = true := by decide +kernel
def p3 : List Q7RupNew.Step := [
⟨2891,0x696b45a2e7,2,0x6590b4e⟩,
⟨2894,0x3511a5b,2,0x118cb6⟩,
⟨35,0x6a234b22f1,2,0x118b64⟩,
⟨2916,0x3539a6f,2,0x3f58cba⟩,
⟨2027,0x6a7b4de2f9,2,0x3f58b76⟩,
⟨2918,0x355da83,2,0x65c0cbc⟩,
⟨2919,0x6ac35062fd,2,0x65c0b79⟩,
⟨2920,0x3589a83,2,0x5b30cc0⟩,
⟨2918,0x6b1b5062ff,2,0x5b30b7c⟩,
⟨2921,0x3595a9f,2,0x6618cbf⟩,
⟨2922,0x6b2b53a2fd,2,0x6618b7b⟩,
⟨2926,0x35b5a83,2,0x5b40cc4⟩,
⟨2920,0x6b73506305,2,0x5b40b83⟩,
⟨2927,0x6bcb506307,2,0x5b70b87⟩,
⟨2803,0x6c2350630b,2,0x5b70af3⟩,
⟨2926,0x364dafb,2,0x66b0cd1⟩,
⟨2928,0x6c9b5f230b,2,0x66b0b93⟩,
⟨2934,0x3669b09,2,0x6690cd7⟩,
⟨2937,0x6cdb612315,2,0x6690ba0⟩,
⟨2939,0x6d33612317,2,0x5bb0ba4⟩,
⟨2804,0x6d8b61231b,2,0x5bb0af4⟩,
⟨2934,0xdeb6ea41fc07e,2,0x679057d⟩,
⟨1405,0x1bd6dc88cb41fc07e,2,0x57b057d⟩,
⟨2806,0xcdd668c13c01e,2,0x1048b1d⟩,
⟨2023,0xce865d413c01e,2,0x10487e7⟩,
⟨34,0xcf5669413c01e,2,0x1048022⟩,
⟨521,0xd646ac419c04e,2,0x2280b7d⟩,
⟨2845,0xd656acc19c04e,2,0x2280b7e⟩,
⟨1104,0xd636a0c19c04e,2,0x2280b66⟩,
⟨2028,0x6eac1f807c,2,0x3f60575⟩,
⟨2918,0xde06ea41f807c,2,0x2ba8bd2⟩,
⟨1397,0x37adb9107f03f00fc07c,2,0x2ba857d⟩,
⟨952,0x4b120745ee2f5,2,0x56a83b8⟩,
⟨1405,0x191caa71918c6c632311,2,0x6030ae1⟩,
⟨2773,0x645b1d2331,2,0x63e8bd7⟩,
⟨2785,0xc8b62ec66232b,2,0x5eb8b53⟩,
⟨2799,0x1916c518cc4656327,2,0x5eb8aef⟩,
⟨2843,0x67ab31e2cd,2,0x5830b1b⟩,
⟨2822,0x67ab2f22c9,2,0x5830b14⟩,
⟨2836,0x696b42e2e5,2,0x59c0b4a⟩,
⟨2875,0x696b4022df,2,0x59c0b3b⟩,
⟨2801,0x696b3d62dd,2,0x59c0af1⟩,
⟨2872,0x6c9b5c6307,2,0x5b70b8b⟩,
⟨2768,0x2630f4c5862bb,2,0x5680ad1⟩,
⟨592,0x178898e2c9,2,0x1280afc⟩,
⟨2769,0x357178c5ba2d7,2,0x5690b33⟩,
⟨2770,0x40e1ca45de2ed,2,0x56a0b5e⟩,
⟨1405,0x32393ba32318d8c6462230d,2,0x56f857d⟩,
⟨2772,0xb5a5a1c11c00e,2,0x6080afb⟩,
⟨186,0x16b40460220018008,2,0x60800ba⟩,
⟨2783,0x5b2858e2c5,2,0x5868b0e⟩,
⟨2811,0x2d91687,2,0x780c11⟩,
⟨240,0x5b2ad0e2c7,2,0x780b0e⟩,
⟨2812,0x5b8ad6a2c7,2,0x60a8b0f⟩,
⟨2829,0xb725ad45962c7,2,0x5878b17⟩,
⟨2830,0x2de96c9,2,0x6098c17⟩,
⟨2831,0x5bdad922d1,2,0x6098b1f⟩,
⟨2839,0x5bd85a22cb,2,0x58c0b1f⟩,
⟨2840,0x2ded6cb,2,0x60a0c18⟩,
⟨2847,0x5be2d962d1,2,0x60a0b20⟩,
⟨2837,0xb7c5b245a22cb,2,0x58a8b20⟩,
⟨2848,0x2e216e5,2,0x60d0c1f⟩,
⟨2849,0xb895b8c5aa2d1,2,0x5908b2b⟩,
⟨138,0x2e282d51638b1411c08c0440038018008,2,0x596008a⟩,
⟨2793,0x5d3adea2e1,2,0x60e0ae9⟩,
⟨2792,0x5ce2dea2d7,2,0x60e0ae8⟩,
⟨2859,0x2e716f7,2,0x60e8ae7⟩,
⟨2817,0x5ceadee2d7,2,0x60e8b01⟩,
⟨2791,0x5ce2dea2d5,2,0x5738b28⟩,
⟨2856,0x2e756f9,2,0x60f0b00⟩,
⟨2860,0x5cf2df22d7,2,0x60f0b03⟩,
⟨2816,0x5ceadee2d5,2,0x5800b29⟩,
⟨2819,0xb9e5bdc5ae2d5,2,0x5948b03⟩,
⟨2823,0x2ea9713,2,0x5838c2f⟩,
⟨2824,0x5d52e222d7,2,0x6178b08⟩,
⟨2827,0x5dbae2a2e1,2,0x5858b10⟩,
⟨2828,0x5d5ae262d7,2,0x6180b0c⟩,
⟨2832,0x5da2e762e3,2,0x6168b43⟩,
⟨2857,0x5dfae762e9,2,0x6168b11⟩,
⟨2867,0xbb45ce45c62e1,2,0x59f0b43⟩,
⟨2833,0xbbf5ce45d22e1,2,0x59f0b11⟩,
⟨2878,0x2ed173d,2,0x6170c32⟩,
⟨2883,0x5daae7a2e3,2,0x6170b44⟩,
⟨2890,0x5da2e762e1,2,0x6190b3f⟩,
⟨2879,0xbb55cec5c62e1,2,0x59f8b44⟩,
⟨2884,0x5e5aed22e9,2,0x61b8b50⟩,
⟨2896,0xbcc5da45da2e9,2,0x5a80b5a⟩,
⟨2899,0x5e62ed62e9,2,0x61c0b51⟩,
⟨2897,0xbcd5dac5da2e9,2,0x5a88b5b⟩,
⟨2853,0xbd95db45da2e9,2,0x61f0b25⟩,
⟨2906,0x2f89799,2,0x61e0c42⟩,
⟨2907,0x5f1af322f5,2,0x61e0b6c⟩,
⟨2910,0x5f12f2e2ef,2,0x6210b5f⟩,
⟨2911,0xbe35e5c5ea2ef,2,0x5af8b6c⟩,
⟨2924,0x2f8d79b,2,0x61e8c43⟩,
⟨2925,0x5f22f362f5,2,0x61e8b6d⟩,
⟨2912,0x5f1af322ef,2,0x6218b60⟩,
⟨2926,0x2fc17b5,2,0x6228c4a⟩,
⟨2940,0x2fe57c7,2,0x6240c4d⟩,
⟨2941,0x5fcaf8a2f7,2,0x6268b71⟩,
⟨2929,0xbfa5f145f62f7,2,0x5b88b78⟩,
⟨2936,0x2fe97c9,2,0x6248c4e⟩,
⟨2930,0x5fd2f8e2f7,2,0x6270b72⟩,
⟨2796,0x30917db,2,0x5970aec⟩,
⟨2862,0x60d2fb6309,2,0x5970b8c⟩,
⟨2942,0x30697f3,2,0x5980c5c⟩,
⟨2864,0x60dafe6309,2,0x5980b8d⟩,
⟨2943,0x60d2fb6301,2,0x62e0b2f⟩,
⟨2863,0xc1b5f6c612301,2,0x5978b8d⟩,
⟨2944,0x306d7f5,2,0x5988c5d⟩,
⟨2865,0x60e2fea309,2,0x5988b8e⟩,
⟨2945,0x60dafe6301,2,0x62e8b32⟩,
⟨2866,0xc1c5fcc612301,2,0x5990b8e⟩,
⟨2871,0x30717f7,2,0x59b8c5e⟩,
⟨2876,0x60e2fea301,2,0x62f0b3c⟩,
⟨2946,0x30f1837,2,0x6308b42⟩,
⟨2947,0x61eb06e30f,2,0x6308b52⟩,
⟨2882,0x61e306a30d,2,0x5a10b96⟩,
⟨2898,0xc3d60d461e30d,2,0x5cb0b52⟩,
⟨2951,0x30f5839,2,0x6310b4f⟩,
⟨2895,0x61eb06e30d,2,0x5a78b97⟩,
⟨2797,0x628b092319,2,0x6368aed⟩,
⟨2955,0x314d87b,2,0x6360c6f⟩,
⟨2956,0x629b0f2319,2,0x6378bad⟩,
⟨2957,0xc5461e463a319,2,0x5d68bb7⟩,
⟨2958,0x62a30f6319,2,0x6380bae⟩,
⟨2959,0x31a58a7,2,0x6398c77⟩,
⟨2908,0x63ab14e325,2,0x6398b5c⟩,
⟨2963,0x634b14a31f,2,0x63b8bb8⟩,
⟨2964,0x3152325,2,0x63a059a⟩,
⟨2965,0x31d58a9,2,0x63a0b58⟩,
⟨1434,0x629c64a31f,2,0x2cd0bb9⟩,
⟨2904,0x63ab14e31f,2,0x5ac0bb9⟩,
⟨2966,0x64031a632b,2,0x63d0bcf⟩,
⟨2967,0x645b1a6331,2,0x63d0ad5⟩,
⟨2968,0xc8062ec656327,2,0x5aa0bcf⟩,
⟨2773,0xc8b62ec662327,2,0x5aa0ad5⟩,
⟨2900,0x328c2b7,2,0x57c8c84⟩,
⟨2809,0x65205762b7,2,0x57c8afd⟩,
⟨2969,0x328c004,2,0x5ae8c84⟩,
⟨2813,0x6520576004,2,0x5ae8afd⟩,
⟨2909,0x32e9949,2,0x6438c89⟩,
⟨2970,0x65db2922c3,2,0x6438b09⟩,
⟨2820,0xcbb651c5862c1,2,0x5820b09⟩,
⟨2825,0x65db2922c1,2,0x6450b05⟩,
⟨2821,0xcbc65245862c1,2,0x5828b0a⟩,
⟨2971,0xcbb0aec56e004,2,0x6450afe⟩,
⟨2814,0x19781618aec56e004,2,0x5850afe⟩,
⟨2826,0x3345977,2,0x6468c90⟩,
⟨2972,0x66932ee2cd,2,0x6468b1a⟩,
⟨2976,0x668b2ea2c9,2,0x6480b12⟩,
⟨2834,0xcd265d459a2c9,2,0x5890b1a⟩,
⟨2842,0x3349979,2,0x6470c91⟩,
⟨2980,0x67ab2f22cd,2,0x6470b1b⟩,
⟨2984,0x66932ee2c9,2,0x6488b13⟩,
⟨2835,0xcf565dc59a2c9,2,0x5898b1b⟩,
⟨2843,0x34259d1,2,0x59a0ca1⟩,
⟨2868,0x68533a22df,2,0x59a0b39⟩,
⟨2985,0x684b2ea2dd,2,0x65087b9⟩,
⟨1977,0xd0a65d45be2dd,2,0x3dc8b39⟩,
⟨2873,0x34299bb,2,0x5b28ca2⟩,
⟨2917,0x685b3762df,2,0x5b28b3a⟩,
⟨2986,0x68533a22dd,2,0x6510b35⟩,
⟨2869,0xd0b67445be2dd,2,0x59a8b3a⟩,
⟨2874,0x342d9eb,2,0x64f8ca3⟩,
⟨2987,0x696b3d62df,2,0x64f8b3b⟩,
⟨2988,0x685b3762dd,2,0x65187e8⟩,
⟨2024,0xd2d66ec5be2dd,2,0x3f40b3b⟩,
⟨2875,0x347da13,2,0x6530cab⟩,
⟨2989,0x69034262e7,2,0x6530b4c⟩,
⟨2990,0x68fb2ea2e5,2,0x6558b36⟩,
⟨2870,0xd2065d45ce2e5,2,0x59b0b4c⟩,
⟨2892,0x3481a15,2,0x6538cac⟩,
⟨2991,0x690b42a2e7,2,0x6538b4d⟩,
⟨2992,0x69034262e5,2,0x6560b48⟩,
⟨2888,0xd21684c5ce2e5,2,0x5a40b4d⟩,
⟨2893,0x3485a17,2,0x6540cad⟩,
⟨2993,0x696b42e2e7,2,0x6540b4b⟩,
⟨2997,0x690b42a2e5,2,0x6568b49⟩,
⟨2889,0xd2d68545ce2e5,2,0x5a48b4b⟩,
⟨2891,0x3505a3f,2,0x65787e9⟩,
⟨2999,0x69b347e2f1,2,0x6578b62⟩,
⟨2025,0x6a0b2ea2eb,2,0x3f48af2⟩,
⟨2802,0xd3665d45e22eb,2,0x5790b62⟩,
⟨2914,0x34d9a41,2,0x6580cb4⟩,
⟨3000,0x69bb4822f1,2,0x6580b63⟩,
⟨3001,0x69b347e2eb,2,0x65a0b55⟩,
⟨2901,0xd3768fc5e22eb,2,0x5aa8b63⟩,
⟨2915,0x34dda43,2,0x6588cb5⟩,
⟨3005,0x6a234862f1,2,0x6588023⟩,
⟨3006,0x69bb4822eb,2,0x65a8b56⟩,
⟨35,0xd4469045e22eb,2,0x5ab0023⟩,
⟨2902,0x3535a6f,2,0x65b8cb9⟩,
⟨3007,0x3535a6d,2,0x3f50cb9⟩,
⟨2026,0x6a734da2f9,2,0x3f50b75⟩,
⟨2933,0x3595a89,2,0x65d8b69⟩,
⟨2027,0x6b2b4de2f9,2,0x5b487eb⟩,
⟨2921,0x358da9b,2,0x65e8cc1⟩,
⟨3008,0xd646a6c19c04e,2,0x65e8209⟩,
⟨3011,0x6b1b5062fd,2,0x6608b67⟩,
⟨521,0x1ac8d418bf419c04e,2,0x5b38209⟩,
⟨2919,0x3591a9d,2,0x65f0cc2⟩,
⟨3013,0xd656a7419c04e,2,0x65f0b1d⟩,
⟨3014,0x6b235362fd,2,0x6610b7a⟩,
⟨2845,0x1acad4d8bf419c04e,2,0x5bd0b1d⟩,
⟨2938,0x35e5ac7,2,0x6628cc9⟩,
⟨3015,0x6bd358e307,2,0x6628b88⟩,
⟨3016,0x6bcb506305,2,0x6648b68⟩,
⟨2920,0xd7a6a0c60e305,2,0x5b40b88⟩,
⟨2952,0x35e9ac9,2,0x6630cca⟩,
⟨3017,0x6bdb592307,2,0x6630b89⟩,
⟨3021,0x6bd358e305,2,0x6650b84⟩,
⟨2948,0xd7b6b1c60e305,2,0x5c20b89⟩,
⟨2953,0x35edacb,2,0x6638ccb⟩,
⟨3022,0x6be3596307,2,0x6638b8a⟩,
⟨3023,0x6bdb592305,2,0x6658b85⟩,
⟨2949,0xd7c6b2460e305,2,0x5c28b8a⟩,
⟨2954,0x3641af5,2,0x6670cd3⟩,
⟨3024,0x6c8b5ea311,2,0x6670b9e⟩,
⟨3025,0x6c835e630b,2,0x6698b90⟩,
⟨2960,0xd916bcc62230b,2,0x5c80b9e⟩,
⟨2974,0x3645af7,2,0x6678cd4⟩,
⟨3026,0x6c935ee311,2,0x6678b9f⟩,
⟨3027,0x6c8b5ea30b,2,0x66a0b91⟩,
⟨2961,0xd926bd462230b,2,0x5c88b9f⟩,
⟨2975,0x3649af9,2,0x6680cd5⟩,
⟨2962,0x6c935ee30b,2,0x66a8b92⟩,
⟨3028,0x3699b21,2,0x66c0cdd⟩,
⟨3029,0x6d3b642317,2,0x66c0ba5⟩,
⟨3030,0x6d33612315,2,0x66e8b79⟩,
⟨2937,0xda76c2462e315,2,0x5bc8ba5⟩,
⟨2981,0x369db23,2,0x66c8cde⟩,
⟨3031,0x6d43646317,2,0x66c8ba6⟩,
⟨3032,0x6d3b642315,2,0x66f0ba1⟩,
⟨2977,0xda86c8462e315,2,0x5d08ba6⟩,
⟨2982,0x36a1b25,2,0x66d0cdf⟩,
⟨3033,0x6d4b64a317,2,0x66d0ba7⟩,
⟨3034,0x6d43646315,2,0x66f8ba2⟩,
⟨2978,0xda96c8c62e315,2,0x5d10ba7⟩,
⟨2983,0x36a5b27,2,0x66d8ce0⟩,
⟨3035,0x364e317,2,0x66d87b8⟩,
⟨3036,0x6d4b64a315,2,0x6700ba3⟩,
⟨1976,0x6c9462e315,2,0x3dc0ba3⟩,
⟨2979,0xdbd6c2464231b,2,0x57a0bba⟩,
⟨2804,0xdc86c2464631b,2,0x57a0af5⟩,
⟨2805,0x36f5b4f,2,0x6708ce6⟩,
⟨3002,0x6df369e321,2,0x6708bbb⟩,
⟨3037,0x6deb69a31b,2,0x6730bb2⟩,
⟨2994,0xdbe6d3464231b,2,0x5d90bbb⟩,
⟨3003,0x36f9b51,2,0x6710ce7⟩,
⟨3038,0x6dfb6a2321,2,0x6710bbc⟩,
⟨3039,0x6df369e31b,2,0x6738bb3⟩,
⟨2995,0xdbf6d3c64231b,2,0x5d98bbc⟩,
⟨3004,0x36fdb53,2,0x6718ce8⟩,
⟨3040,0x36a6321,2,0x6718acd⟩,
⟨3041,0x6dfb6a231b,2,0x6740bb4⟩,
⟨2765,0x6d4464231b,2,0x5668bb4⟩,
⟨2996,0x3751b7d,2,0x6758cef⟩,
⟨3042,0x6eab6fa329,2,0x6758bcc⟩,
⟨3043,0x6ea36f6323,2,0x6778bc1⟩,
⟨3009,0xdd56dec652323,2,0x5e08bcc⟩,
⟨3020,0x3755b7f,2,0x6760cf0⟩,
⟨3044,0x36fe329,2,0x67607ed⟩,
⟨3045,0x6eab6fa323,2,0x6780bc2⟩,
⟨2029,0x6df4652323,2,0x3f68bc2⟩,
⟨3010,0x37adbab,2,0x6798cf5⟩,
⟨3046,0x6eac1fc07e,2,0x6798acf⟩,
⟨3047,0xdeb6ea41f807c,2,0x67a8b66⟩,
⟨2767,0x1ba907f03f00fc07c,2,0x5678b66⟩,
⟨2350,0x10403a00f007003481980c8048,2,0x49703fc⟩,
⟨2351,0x10503a00f007003481980c8048,2,0x49783fc⟩,
⟨2352,0x10703a00f007003481980c8048,2,0x49803fc⟩,
⟨2353,0x10a03a00f007003481980c8048,2,0x49883fc⟩,
⟨1020,0x10c03a00f007003481980c8048,2,0x49903fc⟩,
⟨2354,0xc75634c1ec076,2,0x2ae0bca⟩,
⟨2918,0x1900c5d8cac1ec076,2,0x2ae0b98⟩,
⟨2773,0x1916c5d8cc41ec076,2,0x2ae0ad5⟩,
⟨2799,0x322d8a31988cac1ec076,2,0x2ae0aef⟩,
⟨1372,0x32395ee32318d8c641ec076,2,0x2ae0ae3⟩,
⟨1436,0x63ac1f407a,2,0x2ce056c⟩,
⟨2787,0xc80634c1f407a,2,0x2b60b96⟩,
⟨2785,0x1916c5d8cc41f407a,2,0x2b60ae1⟩,
⟨2918,0x32018bb07d03d80f4076,2,0x2b60b66⟩,
⟨1388,0x645b14633107d03d80f4076,2,0x2b60aef⟩,
⟨2138,0x81014806401a00b004a004,2,0x42d0031⟩,
⟨2139,0x81814806401a00b004a004,2,0x42d8031⟩,
⟨2140,0x82814806401a00b004a004,2,0x42e0031⟩,
⟨2141,0x83814806401a00b004a004,2,0x42e8031⟩,
⟨2142,0x85014806401a00b004a004,2,0x42f0031⟩,
⟨49,0x85814806401a00b004a004,2,0x42f8031⟩,
⟨2143,0x10202c00e004001880b8058010,2,0x4418119⟩,
⟨2179,0x10402c00e004001880b8058010,2,0x4420119⟩,
⟨2180,0x10602c00e004001880b8058010,2,0x4428119⟩,
⟨2181,0x10702c00e004001880b8058010,2,0x4430119⟩,
⟨2182,0x10a02c00e004001880b8058010,2,0x4438119⟩,
⟨281,0x10b02c00e004001880b8058010,2,0x4440119⟩,
⟨2183,0x40407202d01580a8012,2,0x4728146⟩,
⟨2184,0x40c07202d01580a8012,2,0x4730146⟩,
⟨2277,0x41407202d01580a8012,2,0x4738146⟩,
⟨2278,0x42007202d01580a8012,2,0x4740146⟩,
⟨2279,0x42407202d01580a8012,2,0x4748146⟩,
⟨326,0x43007202d01580a8012,2,0x4750146⟩,
⟨2280,0x10d0248114086,2,0x4b98026⟩,
⟨2281,0x10f0248114086,2,0x4ba0026⟩,
⟨2282,0x1110248114086,2,0x4ba8026⟩,
⟨2419,0x1130248114086,2,0x4bb0026⟩,
⟨2420,0x1150248114086,2,0x4bb8026⟩,
⟨38,0x1170248114086,2,0x4bc0026⟩,
⟨2421,0x10d031814c096047022010e006,2,0x4bc805e⟩,
⟨2422,0x110031814c096047022010e006,2,0x4bd005e⟩,
⟨2423,0x111031814c096047022010e006,2,0x4bd805e⟩,
⟨2424,0x113031814c096047022010e006,2,0x4be005e⟩,
⟨2425,0x115031814c096047022010e006,2,0x4be805e⟩,
⟨94,0x117031814c096047022010e006,2,0x4bf005e⟩,
⟨2426,0x870190098048022410c008,2,0x4bf8089⟩,
⟨2427,0x880190098048022410c008,2,0x4c00089⟩,
⟨2428,0x888190098048022410c008,2,0x4c08089⟩,
⟨2429,0x898190098048022410c008,2,0x4c10089⟩,
⟨2430,0x8a8190098048022410c008,2,0x4c18089⟩,
⟨137,0x8b8190098048022410c008,2,0x4c20089⟩,
⟨2431,0x4380e405a02b014a024,2,0x4e08253⟩,
⟨2432,0x43c0e405a02b014a024,2,0x4e10253⟩,
⟨2433,0x4440e405a02b014a024,2,0x4e18253⟩,
⟨2434,0x44c0e405a02b014a024,2,0x4e20253⟩,
⟨2435,0x4580e405a02b014a024,2,0x4e28253⟩,
⟨595,0x45c0e405a02b014a024,2,0x4e30253⟩,
⟨2436,0x8681cc0b6057029c10c026,2,0x4e3826a⟩,
⟨2497,0x8801cc0b6057029c10c026,2,0x4e4026a⟩,
⟨2498,0x8881cc0b6057029c10c026,2,0x4e4826a⟩,
⟨2499,0x8981cc0b6057029c10c026,2,0x4e5026a⟩,
⟨2500,0x8b01cc0b6057029c10c026,2,0x4e5826a⟩,
⟨618,0x8b81cc0b6057029c10c026,2,0x4e6026a⟩,
⟨2501,0x8701d00b80580298148088,2,0x4e6829b⟩,
⟨2502,0x8801d00b80580298148088,2,0x4e7029b⟩,
⟨2503,0x8881d00b80580298148088,2,0x4e7829b⟩,
⟨2504,0x8981d00b80580298148088,2,0x4e8029b⟩,
⟨2505,0x8b01d00b80580298148088,2,0x4e8829b⟩,
⟨667,0x8b81d00b80580298148088,2,0x4e9029b⟩,
⟨2506,0x4340ea05d02b815808a,2,0x4e982c4⟩,
⟨2507,0x43c0ea05d02b815808a,2,0x4ea02c4⟩,
⟨2508,0x4480ea05d02b815808a,2,0x4ea82c4⟩,
⟨2509,0x44c0ea05d02b815808a,2,0x4eb02c4⟩,
⟨2510,0x4580ea05d02b815808a,2,0x4eb82c4⟩,
⟨708,0x45c0ea05d02b815808a,2,0x4ec02c4⟩,
⟨2511,0x10e03b01780b0056829011802c,2,0x4ec82cf⟩,
⟨2512,0x10f03b01780b0056829011802c,2,0x4ed02cf⟩,
⟨2513,0x11203b01780b0056829011802c,2,0x4ed82cf⟩,
⟨2514,0x11303b01780b0056829011802c,2,0x4ee02cf⟩,
⟨2515,0x11603b01780b0056829011802c,2,0x4ee82cf⟩,
⟨719,0x11703b01780b0056829011802c,2,0x4ef02cf⟩,
⟨2516,0x10d03b817c0b0057829811c02e,2,0x4ef82de⟩,
⟨2517,0x11003b817c0b0057829811c02e,2,0x4f002de⟩,
⟨2518,0x11203b817c0b0057829811c02e,2,0x4f082de⟩,
⟨2519,0x11303b817c0b0057829811c02e,2,0x4f102de⟩,
⟨2520,0x11603b817c0b0057829811c02e,2,0x4f182de⟩,
⟨734,0x11703b817c0b0057829811c02e,2,0x4f202de⟩,
⟨2521,0x10e03c01800b105702b0120030,2,0x4f282ef⟩,
⟨2522,0x11003c01800b105702b0120030,2,0x4f302ef⟩,
⟨2523,0x11203c01800b105702b0120030,2,0x4f382ef⟩,
⟨2524,0x11303c01800b105702b0120030,2,0x4f402ef⟩,
⟨2525,0x11603c01800b105702b0120030,2,0x4f482ef⟩,
⟨751,0x11703c01800b105702b0120030,2,0x4f502ef⟩,
⟨2526,0x10d03e817c0bc05d82c813403a,2,0x4fe835e⟩,
⟨2527,0x10f03e817c0bc05d82c813403a,2,0x4ff035e⟩,
⟨2528,0x11203e817c0bc05d82c813403a,2,0x4ff835e⟩,
⟨2529,0x11403e817c0bc05d82c813403a,2,0x500035e⟩,
⟨2530,0x11603e817c0bc05d82c813403a,2,0x500835e⟩,
⟨862,0x11703e817c0bc05d82c813403a,2,0x501035e⟩,
⟨2531,0x4340f206d03581a8092,2,0x51e0493⟩,
⟨2532,0x43c0f206d03581a8092,2,0x51e8493⟩,
⟨2533,0x4440f206d03581a8092,2,0x51f0493⟩,
⟨2534,0x4500f206d03581a8092,2,0x51f8493⟩,
⟨2535,0x4540f206d03581a8092,2,0x5200493⟩,
⟨1171,0x4600f206d03581a8092,2,0x5208493⟩,
⟨2536,0x10e03d01b80d806a8310128054,2,0x521049b⟩,
⟨2537,0x10f03d01b80d806a8310128054,2,0x521849b⟩,
⟨2538,0x11103d01b80d806a8310128054,2,0x522049b⟩,
⟨2557,0x11403d01b80d806a8310128054,2,0x522849b⟩,
⟨2558,0x11503d01b80d806a8310128054,2,0x523049b⟩,
⟨1179,0x11803d01b80d806a8310128054,2,0x523849b⟩,
⟨2559,0x10d03d81bc0d806b831812c056,2,0x52404a3⟩,
⟨2560,0x11003d81bc0d806b831812c056,2,0x52484a3⟩,
⟨2561,0x11103d81bc0d806b831812c056,2,0x52504a3⟩,
⟨2562,0x11403d81bc0d806b831812c056,2,0x52584a3⟩,
⟨2620,0x11503d81bc0d806b831812c056,2,0x52604a3⟩,
⟨1187,0x11803d81bc0d806b831812c056,2,0x52684a3⟩,
⟨2621,0x10d03e81bc0dc06d832813405a,2,0x52a04c0⟩,
⟨2622,0x10f03e81bc0dc06d832813405a,2,0x52a84c0⟩,
⟨2623,0x11203e81bc0dc06d832813405a,2,0x52b04c0⟩,
⟨2624,0x11403e81bc0dc06d832813405a,2,0x52b84c0⟩,
⟨2625,0x11503e81bc0dc06d832813405a,2,0x52c04c0⟩,
⟨1216,0x11803e81bc0dc06d832813405a,2,0x52c84c0⟩,
⟨2626,0x21a07903a81cc0e4,2,0x536051b⟩,
⟨2627,0x21e07903a81cc0e4,2,0x536851b⟩,
⟨2628,0x22207903a81cc0e4,2,0x537051b⟩,
⟨2629,0x22607903a81cc0e4,2,0x537851b⟩,
⟨2630,0x22c07903a81cc0e4,2,0x538051b⟩,
⟨1307,0x23007903a81cc0e4,2,0x538851b⟩,
⟨2631,0x10e03d01d80e80728310148064,2,0x539051c⟩,
⟨2632,0x10f03d01d80e80728310148064,2,0x539851c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def a3 : List (Nat × Nat) := [(34,0xcf5669413c01e),(35,0xd4469045e22eb),(38,0x1170248114086),(49,0x85814806401a00b004a004),(94,0x117031814c096047022010e006),(137,0x8b8190098048022410c008),(138,0x2e282d51638b1411c08c0440038018008),(186,0x16b40460220018008),(240,0x5b2ad0e2c7),(281,0x10b02c00e004001880b8058010),(326,0x43007202d01580a8012),(521,0x1ac8d418bf419c04e),(592,0x178898e2c9),(595,0x45c0e405a02b014a024),(618,0x8b81cc0b6057029c10c026),(667,0x8b81d00b80580298148088),(708,0x45c0ea05d02b815808a),(719,0x11703b01780b0056829011802c),(734,0x11703b817c0b0057829811c02e),(751,0x11703c01800b105702b0120030),(862,0x11703e817c0bc05d82c813403a),(952,0x4b120745ee2f5),(1020,0x10c03a00f007003481980c8048),(1104,0xd636a0c19c04e),(1171,0x4600f206d03581a8092),(1179,0x11803d01b80d806a8310128054),(1187,0x11803d81bc0d806b831812c056),(1216,0x11803e81bc0dc06d832813405a),(1307,0x23007903a81cc0e4),(1372,0x32395ee32318d8c641ec076),(1388,0x645b14633107d03d80f4076),(1397,0x37adb9107f03f00fc07c),(1405,0x32393ba32318d8c6462230d),(1434,0x629c64a31f),(1436,0x63ac1f407a),(1976,0x6c9462e315),(1977,0xd0a65d45be2dd),(2023,0xce865d413c01e),(2024,0xd2d66ec5be2dd),(2025,0x6a0b2ea2eb),(2026,0x6a734da2f9),(2027,0x6b2b4de2f9),(2028,0x6eac1f807c),(2029,0x6df4652323),(2138,0x81014806401a00b004a004),(2139,0x81814806401a00b004a004),(2140,0x82814806401a00b004a004),(2141,0x83814806401a00b004a004),(2142,0x85014806401a00b004a004),(2143,0x10202c00e004001880b8058010),(2179,0x10402c00e004001880b8058010),(2180,0x10602c00e004001880b8058010),(2181,0x10702c00e004001880b8058010),(2182,0x10a02c00e004001880b8058010),(2183,0x40407202d01580a8012),(2184,0x40c07202d01580a8012),(2277,0x41407202d01580a8012),(2278,0x42007202d01580a8012),(2279,0x42407202d01580a8012),(2280,0x10d0248114086),(2281,0x10f0248114086),(2282,0x1110248114086),(2350,0x10403a00f007003481980c8048),(2351,0x10503a00f007003481980c8048),(2352,0x10703a00f007003481980c8048),(2353,0x10a03a00f007003481980c8048),(2354,0xc75634c1ec076),(2419,0x1130248114086),(2420,0x1150248114086),(2421,0x10d031814c096047022010e006),(2422,0x110031814c096047022010e006),(2423,0x111031814c096047022010e006),(2424,0x113031814c096047022010e006),(2425,0x115031814c096047022010e006),(2426,0x870190098048022410c008),(2427,0x880190098048022410c008),(2428,0x888190098048022410c008),(2429,0x898190098048022410c008),(2430,0x8a8190098048022410c008),(2431,0x4380e405a02b014a024),(2432,0x43c0e405a02b014a024),(2433,0x4440e405a02b014a024),(2434,0x44c0e405a02b014a024),(2435,0x4580e405a02b014a024),(2436,0x8681cc0b6057029c10c026),(2497,0x8801cc0b6057029c10c026),(2498,0x8881cc0b6057029c10c026),(2499,0x8981cc0b6057029c10c026),(2500,0x8b01cc0b6057029c10c026),(2501,0x8701d00b80580298148088),(2502,0x8801d00b80580298148088),(2503,0x8881d00b80580298148088),(2504,0x8981d00b80580298148088),(2505,0x8b01d00b80580298148088),(2506,0x4340ea05d02b815808a),(2507,0x43c0ea05d02b815808a),(2508,0x4480ea05d02b815808a),(2509,0x44c0ea05d02b815808a),(2510,0x4580ea05d02b815808a),(2511,0x10e03b01780b0056829011802c),(2512,0x10f03b01780b0056829011802c),(2513,0x11203b01780b0056829011802c),(2514,0x11303b01780b0056829011802c),(2515,0x11603b01780b0056829011802c),(2516,0x10d03b817c0b0057829811c02e),(2517,0x11003b817c0b0057829811c02e),(2518,0x11203b817c0b0057829811c02e),(2519,0x11303b817c0b0057829811c02e),(2520,0x11603b817c0b0057829811c02e),(2521,0x10e03c01800b105702b0120030),(2522,0x11003c01800b105702b0120030),(2523,0x11203c01800b105702b0120030),(2524,0x11303c01800b105702b0120030),(2525,0x11603c01800b105702b0120030),(2526,0x10d03e817c0bc05d82c813403a),(2527,0x10f03e817c0bc05d82c813403a),(2528,0x11203e817c0bc05d82c813403a),(2529,0x11403e817c0bc05d82c813403a),(2530,0x11603e817c0bc05d82c813403a),(2531,0x4340f206d03581a8092),(2532,0x43c0f206d03581a8092),(2533,0x4440f206d03581a8092),(2534,0x4500f206d03581a8092),(2535,0x4540f206d03581a8092),(2536,0x10e03d01b80d806a8310128054),(2537,0x10f03d01b80d806a8310128054),(2538,0x11103d01b80d806a8310128054),(2557,0x11403d01b80d806a8310128054),(2558,0x11503d01b80d806a8310128054),(2559,0x10d03d81bc0d806b831812c056),(2560,0x11003d81bc0d806b831812c056),(2561,0x11103d81bc0d806b831812c056),(2562,0x11403d81bc0d806b831812c056),(2620,0x11503d81bc0d806b831812c056),(2621,0x10d03e81bc0dc06d832813405a),(2622,0x10f03e81bc0dc06d832813405a),(2623,0x11203e81bc0dc06d832813405a),(2624,0x11403e81bc0dc06d832813405a),(2625,0x11503e81bc0dc06d832813405a),(2626,0x21a07903a81cc0e4),(2627,0x21e07903a81cc0e4),(2628,0x22207903a81cc0e4),(2629,0x22607903a81cc0e4),(2630,0x22c07903a81cc0e4),(2631,0x10e03d01d80e80728310148064),(2632,0x10f03d01d80e80728310148064),(2765,0x6d4464231b),(2767,0x1ba907f03f00fc07c),(2768,0x2630f4c5862bb),(2769,0x357178c5ba2d7),(2770,0x40e1ca45de2ed),(2772,0xb5a5a1c11c00e),(2773,0x1916c5d8cc41ec076),(2783,0x5b2858e2c5),(2785,0x1916c5d8cc41f407a),(2787,0xc80634c1f407a),(2791,0x5ce2dea2d5),(2792,0x5ce2dea2d7),(2793,0x5d3adea2e1),(2796,0x30917db),(2797,0x628b092319),(2801,0x696b3d62dd),(2802,0xd3665d45e22eb),(2803,0x6c2350630b),(2804,0xdc86c2464631b),(2805,0x36f5b4f),(2806,0xcdd668c13c01e),(2809,0x65205762b7),(2811,0x2d91687),(2812,0x5b8ad6a2c7),(2813,0x6520576004),(2814,0x19781618aec56e004),(2816,0x5ceadee2d5),(2817,0x5ceadee2d7),(2819,0xb9e5bdc5ae2d5),(2820,0xcbb651c5862c1),(2821,0xcbc65245862c1),(2822,0x67ab2f22c9),(2823,0x2ea9713),(2824,0x5d52e222d7),(2825,0x65db2922c1),(2826,0x3345977),(2827,0x5dbae2a2e1),(2828,0x5d5ae262d7),(2829,0xb725ad45962c7),(2830,0x2de96c9),(2831,0x5bdad922d1),(2832,0x5da2e762e3),(2833,0xbbf5ce45d22e1),(2834,0xcd265d459a2c9),(2835,0xcf565dc59a2c9),(2836,0x696b42e2e5),(2837,0xb7c5b245a22cb),(2839,0x5bd85a22cb),(2840,0x2ded6cb),(2842,0x3349979),(2843,0x34259d1),(2845,0x1acad4d8bf419c04e),(2847,0x5be2d962d1),(2848,0x2e216e5),(2849,0xb895b8c5aa2d1),(2853,0xbd95db45da2e9),(2856,0x2e756f9),(2857,0x5dfae762e9),(2859,0x2e716f7),(2860,0x5cf2df22d7),(2862,0x60d2fb6309),(2863,0xc1b5f6c612301),(2864,0x60dafe6309),(2865,0x60e2fea309),(2866,0xc1c5fcc612301),(2867,0xbb45ce45c62e1),(2868,0x68533a22df),(2869,0xd0b67445be2dd),(2870,0xd2065d45ce2e5),(2871,0x30717f7),(2872,0x6c9b5c6307),(2873,0x34299bb),(2874,0x342d9eb),(2875,0x347da13),(2876,0x60e2fea301),(2878,0x2ed173d),(2879,0xbb55cec5c62e1),(2882,0x61e306a30d),(2883,0x5daae7a2e3),(2884,0x5e5aed22e9),(2888,0xd21684c5ce2e5),(2889,0xd2d68545ce2e5),(2890,0x5da2e762e1),(2891,0x3505a3f),(2892,0x3481a15),(2893,0x3485a17),(2894,0x3511a5b),(2895,0x61eb06e30d),(2896,0xbcc5da45da2e9),(2897,0xbcd5dac5da2e9),(2898,0xc3d60d461e30d),(2899,0x5e62ed62e9),(2900,0x328c2b7),(2901,0xd3768fc5e22eb),(2902,0x3535a6f),(2904,0x63ab14e31f),(2906,0x2f89799),(2907,0x5f1af322f5),(2908,0x63ab14e325),(2909,0x32e9949),(2910,0x5f12f2e2ef),(2911,0xbe35e5c5ea2ef),(2912,0x5f1af322ef),(2914,0x34d9a41),(2915,0x34dda43),(2916,0x3539a6f),(2917,0x685b3762df),(2918,0x32018bb07d03d80f4076),(2919,0x3591a9d),(2920,0xd7a6a0c60e305),(2921,0x358da9b),(2922,0x6b2b53a2fd),(2924,0x2f8d79b),(2925,0x5f22f362f5),(2926,0x2fc17b5),(2927,0x6bcb506307),(2928,0x6c9b5f230b),(2929,0xbfa5f145f62f7),(2930,0x5fd2f8e2f7),(2933,0x3595a89),(2934,0xdeb6ea41fc07e),(2936,0x2fe97c9),(2937,0xda76c2462e315),(2938,0x35e5ac7),(2939,0x6d33612317),(2940,0x2fe57c7),(2941,0x5fcaf8a2f7),(2942,0x30697f3),(2943,0x60d2fb6301),(2944,0x306d7f5),(2945,0x60dafe6301),(2946,0x30f1837),(2947,0x61eb06e30f),(2948,0xd7b6b1c60e305),(2949,0xd7c6b2460e305),(2951,0x30f5839),(2952,0x35e9ac9),(2953,0x35edacb),(2954,0x3641af5),(2955,0x314d87b),(2956,0x629b0f2319),(2957,0xc5461e463a319),(2958,0x62a30f6319),(2959,0x31a58a7),(2960,0xd916bcc62230b),(2961,0xd926bd462230b),(2962,0x6c935ee30b),(2963,0x634b14a31f),(2964,0x3152325),(2965,0x31d58a9),(2967,0x645b1a6331),(2969,0x328c004),(2970,0x65db2922c3),(2971,0xcbb0aec56e004),(2972,0x66932ee2cd),(2974,0x3645af7),(2975,0x3649af9),(2976,0x668b2ea2c9),(2977,0xda86c8462e315),(2978,0xda96c8c62e315),(2979,0xdbd6c2464231b),(2980,0x67ab2f22cd),(2981,0x369db23),(2982,0x36a1b25),(2983,0x36a5b27),(2984,0x66932ee2c9),(2985,0x684b2ea2dd),(2986,0x68533a22dd),(2987,0x696b3d62df),(2988,0x685b3762dd),(2989,0x69034262e7),(2990,0x68fb2ea2e5),(2991,0x690b42a2e7),(2992,0x69034262e5),(2993,0x696b42e2e7),(2994,0xdbe6d3464231b),(2995,0xdbf6d3c64231b),(2996,0x3751b7d),(2997,0x690b42a2e5),(2999,0x69b347e2f1),(3000,0x69bb4822f1),(3001,0x69b347e2eb),(3002,0x6df369e321),(3003,0x36f9b51),(3004,0x36fdb53),(3005,0x6a234862f1),(3006,0x69bb4822eb),(3007,0x3535a6d),(3008,0xd646a6c19c04e),(3009,0xdd56dec652323),(3010,0x37adbab),(3011,0x6b1b5062fd),(3013,0xd656a7419c04e),(3014,0x6b235362fd),(3015,0x6bd358e307),(3016,0x6bcb506305),(3017,0x6bdb592307),(3020,0x3755b7f),(3021,0x6bd358e305),(3022,0x6be3596307),(3023,0x6bdb592305),(3024,0x6c8b5ea311),(3025,0x6c835e630b),(3026,0x6c935ee311),(3027,0x6c8b5ea30b),(3028,0x3699b21),(3029,0x6d3b642317),(3030,0x6d33612315),(3031,0x6d43646317),(3032,0x6d3b642315),(3033,0x6d4b64a317),(3034,0x6d43646315),(3035,0x364e317),(3036,0x6d4b64a315),(3037,0x6deb69a31b),(3038,0x6dfb6a2321),(3039,0x6df369e31b),(3040,0x36a6321),(3041,0x6dfb6a231b),(3042,0x6eab6fa329),(3043,0x6ea36f6323),(3044,0x36fe329),(3045,0x6eab6fa323),(3046,0x6eac1fc07e),(3047,0xdeb6ea41f807c)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := Q7RupNew.carry 6 s2 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : Q7RupNew.checkCarry 6 s2 p3 a3 = true := by decide +kernel
def p4 : List Q7RupNew.Step := [
⟨2633,0x11103d01d80e80728310148064,2,0x53a051c⟩,
⟨2634,0x11303d01d80e80728310148064,2,0x53a851c⟩,
⟨2635,0x11603d01d80e80728310148064,2,0x53b051c⟩,
⟨1308,0x11803d01d80e80728310148064,2,0x53b851c⟩,
⟨2636,0x10d03d81dc0e8073831814c066,2,0x53c0520⟩,
⟨2637,0x11003d81dc0e8073831814c066,2,0x53c8520⟩,
⟨2644,0x11103d81dc0e8073831814c066,2,0x53d0520⟩,
⟨2645,0x11303d81dc0e8073831814c066,2,0x53d8520⟩,
⟨2646,0x11603d81dc0e8073831814c066,2,0x53e0520⟩,
⟨1312,0x11803d81dc0e8073831814c066,2,0x53e8520⟩,
⟨2647,0x10e03e01e00e90730390190068,2,0x53f0524⟩,
⟨2648,0x11003e01e00e90730390190068,2,0x53f8524⟩,
⟨2649,0x11103e01e00e90730390190068,2,0x5400524⟩,
⟨2668,0x11303e01e00e90730390190068,2,0x5408524⟩,
⟨2669,0x11603e01e00e90730390190068,2,0x5410524⟩,
⟨1316,0x11803e01e00e90730390190068,2,0x5418524⟩,
⟨2670,0xcbb6524120010,2,0x928b09⟩,
⟨2671,0x1976ca38b0c120010,2,0x928b04⟩,
⟨2672,0x1978ca48b0c120010,2,0x928b05⟩,
⟨53,0x32f02bb15b8240020004,2,0x928035⟩,
⟨293,0xd4d6a0c190048,2,0x2018b74⟩,
⟨2026,0xd4e69b4190048,2,0x20187ea⟩,
⟨1027,0xd6569bc190048,2,0x20187eb⟩,
⟨2027,0xc6962941dc06e,2,0x29e0b93⟩,
⟨1434,0xc538c941dc06e,2,0x29e059a⟩,
⟨1340,0xc75629c1dc06e,2,0x29e0b58⟩,
⟨2673,0x62a41e8074,2,0x5ca0552⟩,
⟨2674,0xc6962ec1e8074,2,0x2a90bc4⟩,
⟨2675,0xc75629c1e8074,2,0x2a90b5c⟩,
⟨1362,0x18a707a03b80e806e,2,0x2a9059a⟩,
⟨1434,0x81008802400a0030010005,2,0x4048037⟩,
⟨2057,0x81808802400a0030010005,2,0x4050037⟩,
⟨2058,0x82808802400a0030010005,2,0x4058037⟩,
⟨2059,0x83808802400a0030010005,2,0x4060037⟩,
⟨2060,0x84808802400a0030010005,2,0x4068037⟩,
⟨2061,0x85808802400a0030010005,2,0x4070037⟩,
⟨55,0x6f5c08802400a0030010005,2,0x4078037⟩,
⟨2062,0x101021808c02600b0038010007,2,0x408005f⟩,
⟨2063,0x105021808c02600b0038010007,2,0x408805f⟩,
⟨2064,0x107021808c02600b0038010007,2,0x409005f⟩,
⟨2065,0x109021808c02600b0038010007,2,0x409805f⟩,
⟨2066,0x10b021808c02600b0038010007,2,0x40a005f⟩,
⟨95,0xdeb821808c02600b0038010007,2,0x40a805f⟩,
⟨2067,0x80814c06601b00b804e006,2,0x4300058⟩,
⟨2068,0x82014c06601b00b804e006,2,0x4308058⟩,
⟨2069,0x82814c06601b00b804e006,2,0x4310058⟩,
⟨2144,0x83814c06601b00b804e006,2,0x4318058⟩,
⟨2145,0x85014c06601b00b804e006,2,0x4320058⟩,
⟨2146,0x85814c06601b00b804e006,2,0x4328058⟩,
⟨88,0x645c14c06601b00b804e006,2,0x4330058⟩,
⟨2147,0x8100d00380180098048008,2,0x4338081⟩,
⟨2148,0x8200d00380180098048008,2,0x4340081⟩,
⟨2149,0x8280d00380180098048008,2,0x4348081⟩,
⟨2150,0x8380d00380180098048008,2,0x4350081⟩,
⟨2151,0x8500d00380180098048008,2,0x4358081⟩,
⟨2152,0x8580d00380180098048008,2,0x4360081⟩,
⟨129,0x6f5c0d00380180098048008,2,0x4368081⟩,
⟨2153,0x40406a01d00b805800a,2,0x43700a0⟩,
⟨2154,0x40c06a01d00b805800a,2,0x43780a0⟩,
⟨2155,0x41806a01d00b805800a,2,0x43800a0⟩,
⟨2156,0x41c06a01d00b805800a,2,0x43880a0⟩,
⟨2157,0x42806a01d00b805800a,2,0x43900a0⟩,
⟨2158,0x42c06a01d00b805800a,2,0x43980a0⟩,
⟨160,0x322e06a01d00b805800a,2,0x43a00a0⟩,
⟨2159,0x10202b00d803c01800b404800c,2,0x43a80b0⟩,
⟨2160,0x10302b00d803c01800b404800c,2,0x43b00b0⟩,
⟨2161,0x10602b00d803c01800b404800c,2,0x43b80b0⟩,
⟨2162,0x10702b00d803c01800b404800c,2,0x43c00b0⟩,
⟨2163,0x10a02b00d803c01800b404800c,2,0x43c80b0⟩,
⟨2164,0x10b02b00d803c01800b404800c,2,0x43d00b0⟩,
⟨176,0xdeb82b00d803c01800b404800c,2,0x43d80b0⟩,
⟨2165,0x10102b80dc03e01800bc04c00e,2,0x43e00e5⟩,
⟨2166,0x10402b80dc03e01800bc04c00e,2,0x43e80e5⟩,
⟨2167,0x10602b80dc03e01800bc04c00e,2,0x43f00e5⟩,
⟨2168,0x10702b80dc03e01800bc04c00e,2,0x43f80e5⟩,
⟨2169,0x10a02b80dc03e01800bc04c00e,2,0x44000e5⟩,
⟨2170,0x10b02b80dc03e01800bc04c00e,2,0x44080e5⟩,
⟨229,0xdeb82b80dc03e01800bc04c00e,2,0x44100e5⟩,
⟨2171,0x10102e80f403e01e00ec06401a,2,0x44e81c0⟩,
⟨2172,0x10302e80f403e01e00ec06401a,2,0x44f01c0⟩,
⟨2173,0x10602e80f403e01e00ec06401a,2,0x44f81c0⟩,
⟨2174,0x10802e80f403e01e00ec06401a,2,0x45001c0⟩,
⟨2175,0x10a02e80f403e01e00ec06401a,2,0x45081c0⟩,
⟨2176,0x10b02e80f403e01e00ec06401a,2,0x45101c0⟩,
⟨448,0xdeb82e80f403e01e00ec06401a,2,0x45181c0⟩,
⟨2177,0x10203500e805c02c0154088014,2,0x4758154⟩,
⟨2178,0x10303500e805c02c0154088014,2,0x4760154⟩,
⟨2205,0x10503500e805c02c0154088014,2,0x4768154⟩,
⟨2206,0x10803500e805c02c0154088014,2,0x4770154⟩,
⟨2207,0x10903500e805c02c0154088014,2,0x4778154⟩,
⟨2208,0x10c03500e805c02c0154088014,2,0x4780154⟩,
⟨340,0xdeb83500e805c02c0154088014,2,0x4788154⟩,
⟨2209,0x10103580ec05e02c015c08c016,2,0x479017e⟩,
⟨2210,0x10403580ec05e02c015c08c016,2,0x479817e⟩,
⟨2211,0x10503580ec05e02c015c08c016,2,0x47a017e⟩,
⟨2283,0x10803580ec05e02c015c08c016,2,0x47a817e⟩,
⟨2284,0x10903580ec05e02c015c08c016,2,0x47b017e⟩,
⟨2285,0x10c03580ec05e02c015c08c016,2,0x47b817e⟩,
⟨382,0xdeb83580ec05e02c015c08c016,2,0x47c017e⟩,
⟨2286,0x10103680f405e02e016c09401a,2,0x47f81c1⟩,
⟨2287,0x10303680f405e02e016c09401a,2,0x48001c1⟩,
⟨2288,0x10603680f405e02e016c09401a,2,0x48081c1⟩,
⟨2289,0x10803680f405e02e016c09401a,2,0x48101c1⟩,
⟨2290,0x10903680f405e02e016c09401a,2,0x48181c1⟩,
⟨2291,0x10c03680f405e02e016c09401a,2,0x48201c1⟩,
⟨449,0xdeb83680f405e02e016c09401a,2,0x48281c1⟩,
⟨2292,0x20203901a80cc064,2,0x48c824e⟩,
⟨2293,0x20603901a80cc064,2,0x48d024e⟩,
⟨2294,0x20a03901a80cc064,2,0x48d824e⟩,
⟨2295,0x20e03901a80cc064,2,0x48e024e⟩,
⟨2296,0x21403901a80cc064,2,0x48e824e⟩,
⟨2303,0x21803901a80cc064,2,0x48f024e⟩,
⟨590,0x191703901a80cc064,2,0x48f824e⟩,
⟨2304,0x10203900e806c0340194088024,2,0x4900252⟩,
⟨2305,0x10303900e806c0340194088024,2,0x4908252⟩,
⟨2306,0x10503900e806c0340194088024,2,0x4910252⟩,
⟨2307,0x10703900e806c0340194088024,2,0x4918252⟩,
⟨2308,0x10a03900e806c0340194088024,2,0x4920252⟩,
⟨2309,0x10c03900e806c0340194088024,2,0x4928252⟩,
⟨594,0xdeb83900e806c0340194088024,2,0x4930252⟩,
⟨2329,0x10103980ec06e034019c08c026,2,0x4938269⟩,
⟨2330,0x10403980ec06e034019c08c026,2,0x4940269⟩,
⟨2331,0x10503980ec06e034019c08c026,2,0x4948269⟩,
⟨2332,0x10703980ec06e034019c08c026,2,0x4950269⟩,
⟨2333,0x10a03980ec06e034019c08c026,2,0x4958269⟩,
⟨2334,0x10c03980ec06e034019c08c026,2,0x4960269⟩,
⟨617,0xdeb83980ec06e034019c08c026,2,0x4968269⟩,
⟨2335,0xcf565e4130018,2,0xd60b06⟩,
⟨592,0x2f1131c130018,2,0xd60250⟩,
⟨2336,0xcd165d4130018,2,0xd60ba0⟩,
⟨2337,0xcd265dc130018,2,0xd60ba8⟩,
⟨2338,0x19a4cba8b34130018,2,0xd60b12⟩,
⟨428,0x19eacbb8b34130018,2,0xd60b13⟩,
⟨2339,0xb715b2c13401a,2,0xe30b16⟩,
⟨2340,0xb7b0b4413401a,2,0xe30b17⟩,
⟨2341,0x16e4b5a8b1c13401a,2,0xe30b0d⟩,
⟨454,0x16f8b648b4413401a,2,0xe30b15⟩,
⟨2342,0xcd165d413801c,2,0xf30b19⟩,
⟨2343,0xcd265dc13801c,2,0xf30b9c⟩,
⟨2344,0xcf565e413801c,2,0xf30ba4⟩,
⟨2338,0x334997504e0260038018,2,0xf30922⟩,
⟨428,0x33d597704e0260038018,2,0xf301ac⟩,
⟨486,0xd0965d415c02e,2,0x16f8b1e⟩,
⟨2345,0xd0a674415c02e,2,0x16f8b34⟩,
⟨2346,0xd0b66ec15c02e,2,0x16f8b65⟩,
⟨2347,0xd2d67ac15c02e,2,0x16f8bab⟩,
⟨1977,0x1a14cba8b7415c02e,2,0x16f87b9⟩,
⟨2348,0x1a16ce88b7415c02e,2,0x16f8b35⟩,
⟨735,0x1a5acdd8b7415c02e,2,0x16f87e8⟩,
⟨2024,0xd2d685c168034,2,0x1898b14⟩,
⟨2349,0xd1f65d4168034,2,0x1898bae⟩,
⟨2676,0xd20684c168034,2,0x1898bb0⟩,
⟨2677,0xd216854168034,2,0x1898bb5⟩,
⟨2678,0x1a40cba8b9c168034,2,0x1898b36⟩,
⟨2679,0x1a42d098b9c168034,2,0x1898b48⟩,
⟨787,0x1a5ad0a8b9c168034,2,0x1898b49⟩,
⟨2680,0xd1f65d416c036,2,0x19c8b47⟩,
⟨2681,0xd20684c16c036,2,0x19c8bad⟩,
⟨2682,0xd21685416c036,2,0x19c8baf⟩,
⟨2683,0xd2d685c16c036,2,0x19c8bb1⟩,
⟨2678,0x348197505b02d006c034,2,0x19c8a76⟩,
⟨2679,0x3485a1305b02d006c034,2,0x19c8a77⟩,
⟨787,0x34b5a1505b02d006c034,2,0x19c8313⟩,
⟨825,0xd2d690c17403a,2,0x1af8b57⟩,
⟨2025,0xd4165d417403a,2,0x1af87e9⟩,
⟨2684,0xd3668fc17403a,2,0x1af8bb9⟩,
⟨2685,0xd37690417403a,2,0x1af8bbe⟩,
⟨2686,0x1a6ccba8bc417403a,2,0x1af8af2⟩,
⟨2687,0x1a6ed1f8bc417403a,2,0x1af8b55⟩,
⟨35,0x1a88d208bc417403a,2,0x1af8023⟩,
⟨863,0x6dfc1f0078,2,0x5f20565⟩,
⟨2688,0xdd46e441f0078,2,0x2b28bcb⟩,
⟨2689,0xdd56df41f0078,2,0x2b28be2⟩,
⟨2029,0xdbe8c8c1f0078,2,0x2b287ed⟩,
⟨1381,0x1baadbd8c8c1f0078,2,0x2b28bc1⟩,
⟨1965,0x6404200080,2,0x3d68585⟩,
⟨1415,0x323c200080,2,0x2c38585⟩,
⟨2690,0xc8b634c200080,2,0x2c28b97⟩,
⟨2691,0x322d8bb08003d8100076,2,0x2c28ad5⟩,
⟨2773,0x322d8bb08003e810007a,2,0x2c28ae1⟩,
⟨1388,0xc8b628c2000fa07b02000f4076,2,0x2c2856c⟩,
⟨1413,0xc1a5f6c1b0058,2,0x2580b2e⟩,
⟨2785,0xc1b5fcc1b0058,2,0x2580b30⟩,
⟨2799,0xc1c5fd41b0058,2,0x2580b31⟩,
⟨2802,0x1836bed8c041b0058,2,0x2580b2f⟩,
⟨1200,0x1838bf98c041b0058,2,0x2580b32⟩,
⟨2803,0xd846a0c1b405a,2,0x2608af3⟩,
⟨2820,0xd936be41b405a,2,0x2608b70⟩,
⟨2821,0xd906bcc1b405a,2,0x2608bd1⟩,
⟨2822,0xd916bd41b405a,2,0x2608bd3⟩,
⟨2825,0xd926bdc1b405a,2,0x2608b92⟩,
⟨2829,0x1b22d798c441b405a,2,0x2608b90⟩,
⟨1217,0x1b24d7a8c441b405a,2,0x2608b91⟩,
⟨2834,0xc53623c1d806c,2,0x2980bb6⟩,
⟨1328,0x18a8c3c8c641d806c,2,0x2980b8d⟩,
⟨2835,0x6d4c1e0070,2,0x5f00547⟩,
⟨2836,0xdbe6d3c1e0070,2,0x2a38bba⟩,
⟨2837,0xdbf6d441e0070,2,0x2a38bde⟩,
⟨2765,0xda88c6c1e0070,2,0x2a38acd⟩,
⟨2838,0x1b7ad848c6c1e0070,2,0x2a38ba3⟩,
⟨2839,0x1b7cda68c6c1e0070,2,0x2a38bb2⟩,
⟨1351,0x1b7eda78c6c1e0070,2,0x2a38bb3⟩,
⟨2775,0x99016e037,2,0x56b8350⟩,
⟨2781,0x9c416e037,2,0x56e8350⟩,
⟨848,0x9e416e037,2,0x56f0350⟩,
⟨826,0x13c09c04ca036,2,0x19d0ada⟩,
⟨1818,0x13c09c04ca0b6,2,0x38d0ada⟩,
⟨2778,0x9c01c2061,2,0x5710506⟩,
⟨2780,0x9941c2061,2,0x56e0506⟩,
⟨1286,0x9e41c2061,2,0x5728506⟩,
⟨1265,0x13c09c44c8060,2,0x2788ad9⟩,
⟨2016,0x13c09c44c80e0,2,0x3f00ad9⟩,
⟨1265,0x9e04c8060,2,0x56c04f1⟩,
⟨2016,0x9e04c80e0,2,0x56c07e0⟩,
⟨826,0x9e04e0036,2,0x56c033a⟩,
⟨1818,0x9e04e00b6,2,0x56c071a⟩,
⟨2777,0xc88634067,5,0x5070a9814a82898511⟩,
⟨2782,0xc886340e7,5,0x5150a9814a828d0519⟩,
⟨1748,0x1f20b9,5,0xad80e761c4036b06d4⟩,
⟨649,0xf2039,5,0xad807380c501458289⟩,
⟨651,0x5e01f008003c81d80e8068,2,0x1448355⟩,
⟨853,0xb703b80e006f03501980be02e,3,0x116416e82da⟩,
⟨864,0x1f407a03b,5,0xad806280e7018c0360⟩,
⟨1750,0x4ca10007f03f41f40f707a83c81d80e606e03580f8076,9,0xac615382ab82ad85710e320cb83880314⟩,
⟨2786,0x19a2cba8c402680dd06d82040fa07302080f006a005,10,0x49300440d14053c2780288073e12301840048⟩,
⟨2786,0x37579a2cba8c402680dd06d82040e604101d80e006a005,10,0x34589260fd80110571014f062e01202460308⟩,
⟨2789,0x6eac6200dd06d8274102041,5,0x39f0fd813c0345868a⟩,
⟨2841,0x19a2cba83dc1e40e606f03581820b804f826810e07600f007402a005,15,0x156034c869504102a704da8ac6134606982ce865b0b4c24800208177⟩,
⟨2846,0x3757b53d21685734597507c83dc1ea0c104382040fa039,26,0x4e406d115922c4c4d3054a03502f982ce85a70e4816b44900a7a064c0ca40da02870e200c5056c039c06b20d683fa87cb⟩,
⟨2862,0x6eac2f80fc04001cc0d803b,5,0x36906c01fb0246048e⟩,
⟨2863,0xdebedfc1f00c004001cc08203b,17,0x33a067610101748290050a0a2c1af88b612b01230246831705100c5056c073b⟩,
⟨2864,0xdbfed4f4da17808083e01ee0f206d8334182080,40,0x158c2a70548055b0a821b443a1077216261fa814a8290052c0a2c1af848c091a1b683770b67170a129024b84850938125423f8b9f0f70147428b852a0a2a14342a6052115bc2b645660ace⟩,
⟨2865,0x17e07f02000fe07303881b40d203b,10,0x19d039c06780d841bf04040a4c0a3c246848e⟩,
⟨2866,0xdeb84681fc0ba04001fc0f4076030816807c03c01d80c8038012,7,0x2740ec021f03800df44b600a8⟩,
⟨2868,0x7d03781b80db06502f814009f04d02580b401e,4,0x13742b2c10404c0⟩,
⟨2869,0x7f02000fd07583701820b5,5,0x5710e2615d836d06ef⟩,
⟨2870,0x6dff485a1507f83dc072035,5,0x72414f40d7c1438289⟩,
⟨2887,0x1ac8d4de74328e2c30e004782000ff07b837c1b60c105e010007c01a,20,0x1e60390537824d0c381f9c5e0039907341a883cd073309d02bc05850b1c0da61c4056c039c⟩,
⟨2888,0x40810407a03b,5,0xad806281cec18b8370⟩,
⟨2889,0x1bd7dbfe90b42a0ff07b8300102073030810407c03c,16,0x4d029e8137072404440d7c11e839e113822d8246830805100c5056c073b⟩,
⟨2901,0x1bd7dd5e90b42b9a2ca38c401f40f707903b81cc0dd06d830413e09a04382040fc07302080ec03c005,36,0x23e16802c8861c0c2a29bc01d80df015c264458c8ac60da62ad053a857915c41a6411f0359109822542468497161416185f30b4809ae1ebc4930ae515e00520249014c⟩,
⟨2903,0x668b2ea10006082f8170096044010002a005,16,0x159028384d28399034c1a0032c892612400110021017706281c4056c039c⟩,
⟨2904,0xdbfe90b42b9d0cba84d02000f6060821c0fe07302000fc076005,33,0x1aa0cb61990490035f03680a244d1814f158c2d5c4fb859e066c1dbc2d485ad0fce0ce853d021406780adc1c8048c06102c7002403140da61c4056c039c⟩,
⟨2908,0x6dff485a15cd165d44e010007b02e010e039,26,0x19181a8066a269c4fb8aca158c2a9855105620cc81b302ce876f0b4e16b4490033a14f40d7c0da028705120c503880ad8⟩,
⟨2917,0x6dfc6200d9064826410207f,5,0x4f606be13c03320663⟩,
⟨2928,0x668b2ea13405a826412a07301d80e006a024,7,0x7b4493014f0c5a05dc2460308⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def a4 : List (Nat × Nat) := [(35,0x1a88d208bc417403a),(53,0x32f02bb15b8240020004),(55,0x6f5c08802400a0030010005),(88,0x645c14c06601b00b804e006),(95,0xdeb821808c02600b0038010007),(129,0x6f5c0d00380180098048008),(160,0x322e06a01d00b805800a),(176,0xdeb82b00d803c01800b404800c),(229,0xdeb82b80dc03e01800bc04c00e),(293,0xd4d6a0c190048),(340,0xdeb83500e805c02c0154088014),(382,0xdeb83580ec05e02c015c08c016),(428,0x33d597704e0260038018),(448,0xdeb82e80f403e01e00ec06401a),(449,0xdeb83680f405e02e016c09401a),(454,0x16f8b648b4413401a),(486,0xd0965d415c02e),(590,0x191703901a80cc064),(592,0x2f1131c130018),(594,0xdeb83900e806c0340194088024),(617,0xdeb83980ec06e034019c08c026),(649,0xf2039),(651,0x5e01f008003c81d80e8068),(735,0x1a5acdd8b7415c02e),(787,0x34b5a1505b02d006c034),(825,0xd2d690c17403a),(826,0x9e04e0036),(848,0x9e416e037),(853,0xb703b80e006f03501980be02e),(863,0x6dfc1f0078),(864,0x1f407a03b),(1027,0xd6569bc190048),(1200,0x1838bf98c041b0058),(1217,0x1b24d7a8c441b405a),(1265,0x9e04c8060),(1286,0x9e41c2061),(1308,0x11803d01d80e80728310148064),(1312,0x11803d81dc0e8073831814c066),(1316,0x11803e01e00e90730390190068),(1328,0x18a8c3c8c641d806c),(1340,0xc75629c1dc06e),(1351,0x1b7eda78c6c1e0070),(1362,0x18a707a03b80e806e),(1381,0x1baadbd8c8c1f0078),(1388,0xc8b628c2000fa07b02000f4076),(1413,0xc1a5f6c1b0058),(1415,0x323c200080),(1434,0x81008802400a0030010005),(1748,0x1f20b9),(1750,0x4ca10007f03f41f40f707a83c81d80e606e03580f8076),(1818,0x9e04e00b6),(1965,0x6404200080),(1977,0x1a14cba8b7415c02e),(2016,0x9e04c80e0),(2024,0xd2d685c168034),(2025,0xd4165d417403a),(2026,0xd4e69b4190048),(2027,0xc6962941dc06e),(2029,0xdbe8c8c1f0078),(2057,0x81808802400a0030010005),(2058,0x82808802400a0030010005),(2059,0x83808802400a0030010005),(2060,0x84808802400a0030010005),(2061,0x85808802400a0030010005),(2062,0x101021808c02600b0038010007),(2063,0x105021808c02600b0038010007),(2064,0x107021808c02600b0038010007),(2065,0x109021808c02600b0038010007),(2066,0x10b021808c02600b0038010007),(2067,0x80814c06601b00b804e006),(2068,0x82014c06601b00b804e006),(2069,0x82814c06601b00b804e006),(2144,0x83814c06601b00b804e006),(2145,0x85014c06601b00b804e006),(2146,0x85814c06601b00b804e006),(2147,0x8100d00380180098048008),(2148,0x8200d00380180098048008),(2149,0x8280d00380180098048008),(2150,0x8380d00380180098048008),(2151,0x8500d00380180098048008),(2152,0x8580d00380180098048008),(2153,0x40406a01d00b805800a),(2154,0x40c06a01d00b805800a),(2155,0x41806a01d00b805800a),(2156,0x41c06a01d00b805800a),(2157,0x42806a01d00b805800a),(2158,0x42c06a01d00b805800a),(2159,0x10202b00d803c01800b404800c),(2160,0x10302b00d803c01800b404800c),(2161,0x10602b00d803c01800b404800c),(2162,0x10702b00d803c01800b404800c),(2163,0x10a02b00d803c01800b404800c),(2164,0x10b02b00d803c01800b404800c),(2165,0x10102b80dc03e01800bc04c00e),(2166,0x10402b80dc03e01800bc04c00e),(2167,0x10602b80dc03e01800bc04c00e),(2168,0x10702b80dc03e01800bc04c00e),(2169,0x10a02b80dc03e01800bc04c00e),(2170,0x10b02b80dc03e01800bc04c00e),(2171,0x10102e80f403e01e00ec06401a),(2172,0x10302e80f403e01e00ec06401a),(2173,0x10602e80f403e01e00ec06401a),(2174,0x10802e80f403e01e00ec06401a),(2175,0x10a02e80f403e01e00ec06401a),(2176,0x10b02e80f403e01e00ec06401a),(2177,0x10203500e805c02c0154088014),(2178,0x10303500e805c02c0154088014),(2205,0x10503500e805c02c0154088014),(2206,0x10803500e805c02c0154088014),(2207,0x10903500e805c02c0154088014),(2208,0x10c03500e805c02c0154088014),(2209,0x10103580ec05e02c015c08c016),(2210,0x10403580ec05e02c015c08c016),(2211,0x10503580ec05e02c015c08c016),(2283,0x10803580ec05e02c015c08c016),(2284,0x10903580ec05e02c015c08c016),(2285,0x10c03580ec05e02c015c08c016),(2286,0x10103680f405e02e016c09401a),(2287,0x10303680f405e02e016c09401a),(2288,0x10603680f405e02e016c09401a),(2289,0x10803680f405e02e016c09401a),(2290,0x10903680f405e02e016c09401a),(2291,0x10c03680f405e02e016c09401a),(2292,0x20203901a80cc064),(2293,0x20603901a80cc064),(2294,0x20a03901a80cc064),(2295,0x20e03901a80cc064),(2296,0x21403901a80cc064),(2303,0x21803901a80cc064),(2304,0x10203900e806c0340194088024),(2305,0x10303900e806c0340194088024),(2306,0x10503900e806c0340194088024),(2307,0x10703900e806c0340194088024),(2308,0x10a03900e806c0340194088024),(2309,0x10c03900e806c0340194088024),(2329,0x10103980ec06e034019c08c026),(2330,0x10403980ec06e034019c08c026),(2331,0x10503980ec06e034019c08c026),(2332,0x10703980ec06e034019c08c026),(2333,0x10a03980ec06e034019c08c026),(2334,0x10c03980ec06e034019c08c026),(2335,0xcf565e4130018),(2336,0xcd165d4130018),(2337,0xcd265dc130018),(2338,0x334997504e0260038018),(2339,0xb715b2c13401a),(2340,0xb7b0b4413401a),(2341,0x16e4b5a8b1c13401a),(2342,0xcd165d413801c),(2343,0xcd265dc13801c),(2344,0xcf565e413801c),(2345,0xd0a674415c02e),(2346,0xd0b66ec15c02e),(2347,0xd2d67ac15c02e),(2348,0x1a16ce88b7415c02e),(2349,0xd1f65d4168034),(2633,0x11103d01d80e80728310148064),(2634,0x11303d01d80e80728310148064),(2635,0x11603d01d80e80728310148064),(2636,0x10d03d81dc0e8073831814c066),(2637,0x11003d81dc0e8073831814c066),(2644,0x11103d81dc0e8073831814c066),(2645,0x11303d81dc0e8073831814c066),(2646,0x11603d81dc0e8073831814c066),(2647,0x10e03e01e00e90730390190068),(2648,0x11003e01e00e90730390190068),(2649,0x11103e01e00e90730390190068),(2668,0x11303e01e00e90730390190068),(2669,0x11603e01e00e90730390190068),(2670,0xcbb6524120010),(2671,0x1976ca38b0c120010),(2672,0x1978ca48b0c120010),(2673,0x62a41e8074),(2674,0xc6962ec1e8074),(2675,0xc75629c1e8074),(2676,0xd20684c168034),(2677,0xd216854168034),(2678,0x348197505b02d006c034),(2679,0x3485a1305b02d006c034),(2680,0xd1f65d416c036),(2681,0xd20684c16c036),(2682,0xd21685416c036),(2683,0xd2d685c16c036),(2684,0xd3668fc17403a),(2685,0xd37690417403a),(2686,0x1a6ccba8bc417403a),(2687,0x1a6ed1f8bc417403a),(2688,0xdd46e441f0078),(2689,0xdd56df41f0078),(2690,0xc8b634c200080),(2691,0x322d8bb08003d8100076),(2765,0xda88c6c1e0070),(2773,0x322d8bb08003e810007a),(2775,0x99016e037),(2777,0xc88634067),(2778,0x9c01c2061),(2780,0x9941c2061),(2781,0x9c416e037),(2782,0xc886340e7),(2785,0xc1b5fcc1b0058),(2786,0x37579a2cba8c402680dd06d82040e604101d80e006a005),(2789,0x6eac6200dd06d8274102041),(2799,0xc1c5fd41b0058),(2802,0x1836bed8c041b0058),(2803,0xd846a0c1b405a),(2820,0xd936be41b405a),(2821,0xd906bcc1b405a),(2822,0xd916bd41b405a),(2825,0xd926bdc1b405a),(2829,0x1b22d798c441b405a),(2834,0xc53623c1d806c),(2835,0x6d4c1e0070),(2836,0xdbe6d3c1e0070),(2837,0xdbf6d441e0070),(2838,0x1b7ad848c6c1e0070),(2839,0x1b7cda68c6c1e0070),(2841,0x19a2cba83dc1e40e606f03581820b804f826810e07600f007402a005),(2846,0x3757b53d21685734597507c83dc1ea0c104382040fa039),(2862,0x6eac2f80fc04001cc0d803b),(2863,0xdebedfc1f00c004001cc08203b),(2864,0xdbfed4f4da17808083e01ee0f206d8334182080),(2865,0x17e07f02000fe07303881b40d203b),(2866,0xdeb84681fc0ba04001fc0f4076030816807c03c01d80c8038012),(2868,0x7d03781b80db06502f814009f04d02580b401e),(2869,0x7f02000fd07583701820b5),(2870,0x6dff485a1507f83dc072035),(2887,0x1ac8d4de74328e2c30e004782000ff07b837c1b60c105e010007c01a),(2888,0x40810407a03b),(2889,0x1bd7dbfe90b42a0ff07b8300102073030810407c03c),(2901,0x1bd7dd5e90b42b9a2ca38c401f40f707903b81cc0dd06d830413e09a04382040fc07302080ec03c005),(2903,0x668b2ea10006082f8170096044010002a005),(2904,0xdbfe90b42b9d0cba84d02000f6060821c0fe07302000fc076005),(2908,0x6dff485a15cd165d44e010007b02e010e039),(2917,0x6dfc6200d9064826410207f),(2928,0x668b2ea13405a826412a07301d80e006a024)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := Q7RupNew.carry 6 s3 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : Q7RupNew.checkCarry 6 s3 p4 a4 = true := by decide +kernel
def p5 : List Q7RupNew.Step := [
⟨2932,0xdebe7432ea0c105d028413207a01f00ec06a032,8,0x38007200f689260fce196432d8b1c⟩,
⟨2957,0x1bd7cd165d433210006d83041740ac050025011407a03a010007c03c01d80e0064005,27,0x2e030e0685072e07800f28680124c011000301d8029e070044a804806281b4c3880ad8073826184d80ac71348283856409a5⟩,
⟨2957,0x6f5f7579a2cba86642000fa076036c1820ba056028012808a03d01d008003e01d80e0064005,14,0x2b8868b124c1fb00f6836006f22e345578ac713480c5056c039c⟩,
⟨2957,0x6f5f757a42d0ae7402000fa076036c1820ba05602280e604001f00ec070018,36,0x14f405f42d3819f034c2e345ba0b700b3a248044a889c09181234247030815e02bfc02e800115f2012018a0afd17342c2858e01480924053005280a80da61c4056c039c⟩,
⟨2960,0x188078033811808003701b60bc04e825007001c00c8058028008,10,0x277067709e007940d984be049a01f803e81bf⟩,
⟨2961,0x1bd7da9e74328e1c00ce03701b60c105e028012808103f81cc08003e00e006402e008,33,0xfc06f401e029e818514de2c4c3f380df0c381b44143066c03c60e5c0f2882a12d812342470b0a0afc1618369871015b00e704930af0029012480a60b1c⟩,
⟨2960,0x6f5f6a79d0ca38c403c01c00ce03701b60c105e025010207f039810007c03800e0064028008,22,0x202033a0370061827807e700fe19ec33c824d17222e4041f0586073806fc4930af0029012480a60b1c⟩,
⟨2961,0xdbf8c403f011807b03d01820b8050827410207f01c0064028008,10,0x1af856309ec12f8278007f0cf609342c301bf⟩,
⟨2904,0x6f5f757b7fda9ebdf4820f604081fc0e6040,96,0xac80d7c2a48b130da20a901cb8b91064c2e404d98aa314ce28345650ac715642abc59a868b124c1fb00f6836006f2053c01c8042171a2d705ac06d300901c4018a0ad807360e7041f089509180c2036d06ef17a42ee03dc8af015fe01740008afd15f22e685850b1c12580b4015502c7169a2d8c15802c9029012480a600a5015029f45b20b67170a129024b848509381254584848a08fe2e7c3dc051d0a2e14342908ade15b22b3816502a60a5414545660586⟩,
⟨2960,0x4d00e603c01c00d4028005,4,0x29e01202460308⟩,
⟨2961,0x2000fd07c83d81e80eb07403700f8078,8,0x158e2a8c55785640ae81b6837786d4⟩,
⟨2904,0x37afbabdbfed4f5efa4107b02040fe073,69,0x28804a2012053a871917221b7c3e70b1309e00d7c3f60b4807460e801d283a616b0161844a848c06102f483dc8af015fe2bf45cd0b0a163824b016802aa058e2d345b182b005920520249014c014a02a053e8b6416ce2e142520497090a127024a8b09091411fc5cf87b80a3a145c286852115bc2b6456702ca054c14a828a8acc⟩,
⟨2962,0xd2168542680b40398104076005,7,0x9441440317009029d42460308⟩,
⟨2963,0x1b7fda985e02020c104001cc082031,8,0x5160d7c3a00b1305080a14246048d⟩,
⟨2964,0xd2168541ec0b8050026412808703f80fc076018,11,0x2b184d189f7034c0cd82d385ad14f40cf01c8059d⟩,
⟨2866,0xdebe90b42b9a2cba8c402340fa07b036c1940c105d02d410e08003f81e80ec07402d00f007603801a80c8024005,25,0x9b415960794260068a09e007602740b3203800df45ca06590d0024984900044008405dc0a7889512d815f802406d3⟩,
⟨2966,0x6f5f757a4207b03ac1b60c105a81f80e604001e80ec070035,45,0x18602fa29e83f3871d0d4415ec2be0ab4158c2ab85c68b350d161d1449307ec03da0d8015b889c091a0c2016506da0ddc1bbc58e092c169a1ee45780aff014a02a015301480924053016802aa058e0ac01648be6⟩,
⟨2967,0xdebeeaf485a15ce804001f40f607703b01b60c105e02e81700ac05002280fc07302000ec070018,8,0x158c283055a03990af60e405c68be6⟩,
⟨2968,0x6dff6a617808083fc182073,9,0x29505160d7c58987440e841618246048d⟩,
⟨2966,0x6f5f757b7fd2104001ec0eb06d830416a07e0398100076035,43,0x2e5c3400659124c24800220042029e2e585ae039c112a123018402ca0db41bb837787b915e02bfc02e800115f2012057e8b9a16142c7049602d005540b1c5a682b005920520249014c014a02a015306d3⟩,
⟨2967,0xdebeeaf6ffa4218804001ec0eb06d830416a08103f01cc076035,56,0x73e1fb02780b350f9e2ac851e8aca158c26cc4d781e50d001964493092003b0011002101770380053c1c38ae206b20dc05cb089509141230247030805941bbc3700af015fe2f980240afd17342c2858e092c05a00aa81638b4d05600b240a404920298029405402a6⟩,
⟨2962,0x690b42a13405a01cc076005,4,0x7382b605c90710⟩,
⟨2972,0xdd58c402000ff075836c1820bc05a828013a09a04c82040b4041,17,0x39f0fd813c059a87cf156428f45650ac6136626bc0f2862d15ca07ec37786e0⟩,
⟨2976,0x33a197508003fc1ec0eb06d830414009a04c821c0fc01e,11,0x2b284dc8ab8041015f02d306990d441f9c37706ef⟩,
⟨2972,0x6eaf3a197518804001ec0eb06d830416a0a004c821c10207e02d010407601b,8,0x17381a0049301c817402c705f301d8⟩,
⟨2972,0x37579d0cba8c402000f6075836c1820b504c821c10207e02d010407601b,7,0x72049307e70cb2196c5ce0b1c⟩,
⟨2979,0x33a197518809902300c105082600760380100074036005,12,0x80806e03f004f00d1e01fc3f38041039000e44900b1c⟩,
⟨2979,0x6eaf3a1975188099023010007b03ac1b60c105a828413008103f00ec036005,21,0x39f0fd813c059a867b15ca24985d18aae158c2ad02bd83aa0ddc1bbc58e0be606b208f81ce0ad8⟩,
⟨2980,0xdd58c403fe10007f83e81d80dc06d832816a09d04d02040b4041,12,0xae21a043f6039f09e01f3c51f0aae158e2b1855a8ab4⟩,
⟨2984,0x6eaf6ffb5308003d81d60dc05a82040c2041,9,0xb910dbe1c6458987ec06be0e741cf839e⟩,
⟨2987,0xdebe7432ea0db05d027413607a02080f0076032,5,0x2130fce070033601d8⟩,
⟨2989,0x1bd7dd5edff6a7af708003fc1be0c004081cc08203b,60,0x1692084c5d407e709e01a883e78b920f720c5c571028806282b6039d8afd17342c285780aff014a02a015301480924053058e092c05a00aa81638b4d16c62d905b38b850948125c242849c092a11fc5cf82b005922c242450bd20f70147428b852a0a2a14342908ade15b22b305670895⟩,
⟨2990,0x6eaf6ffb5308003ac1b80c105a82040fe041,15,0x2a4c564854515621b4436f8b3516260d7c3f603a3074a0e9836d06ee⟩,
⟨2991,0xdbfed4f5ee1fd08003fc1b80c104d02040e6041,33,0x5450da21b7c589835f073a0e7827807cf152228f45638ac6155e2ab836d06ee0dde1b805e90b0909141ee028e85170a541454286852115bc2b645660ace⟩,
⟨2990,0xdd5edff6a7af708003701820b504d02040e6041,36,0x15282b282a28a410da21b7c3e78b1309e00d7c1d1039f07481fb059a8baf17cc2eb836d06ee0dde1b805e90b0909141ee028e85170a541454286852115bc2b645660ace⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def a5 : List (Nat × Nat) := [(2866,0xdebe90b42b9a2cba8c402340fa07b036c1940c105d02d410e08003f81e80ec07402d00f007603801a80c8024005),(2904,0x37afbabdbfed4f5efa4107b02040fe073),(2932,0xdebe7432ea0c105d028413207a01f00ec06a032),(2957,0x6f5f757a42d0ae7402000fa076036c1820ba05602280e604001f00ec070018),(2960,0x4d00e603c01c00d4028005),(2961,0x2000fd07c83d81e80eb07403700f8078),(2962,0x690b42a13405a01cc076005),(2963,0x1b7fda985e02020c104001cc082031),(2964,0xd2168541ec0b8050026412808703f80fc076018),(2966,0x6f5f757b7fd2104001ec0eb06d830416a07e0398100076035),(2967,0xdebeeaf6ffa4218804001ec0eb06d830416a08103f01cc076035),(2968,0x6dff6a617808083fc182073),(2972,0x37579d0cba8c402000f6075836c1820b504c821c10207e02d010407601b),(2976,0x33a197508003fc1ec0eb06d830414009a04c821c0fc01e),(2979,0x6eaf3a1975188099023010007b03ac1b60c105a828413008103f00ec036005),(2980,0xdd58c403fe10007f83e81d80dc06d832816a09d04d02040b4041),(2984,0x6eaf6ffb5308003d81d60dc05a82040c2041),(2987,0xdebe7432ea0db05d027413607a02080f0076032),(2989,0x1bd7dd5edff6a7af708003fc1be0c004081cc08203b),(2990,0xdd5edff6a7af708003701820b504d02040e6041)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := Q7RupNew.carry 6 s4 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : Q7RupNew.checkCarry 6 s4 p5 a5 = true := by decide +kernel
def p6 : List Q7RupNew.Step := [
⟨2901,0xdebeeaf48431008003fc1e40eb07303741b60c104081cc08203b,60,0x33e082003e89b9008200e45650ba312402ae05ce057716aa1a642bf083e09141bb8377805d00022be45c907b9047c07603d7831415c40d6457e8b9a161422543f381c8124c2b9458e01c0070e0c205a4048e059424b016802aa058e2d3415802c915e02bfc05280a8054c0520249014c⟩,
⟨2901,0x6f5f757a4218804001e40eb07303741b60c104081cc08203b,7,0x1f3827807ec07400e985f30b55⟩,
⟨2888,0x6f5f757b7fda9ebdc2000f2060820408203b,57,0xb55175c07600e003871690123818402ca17a42e4857e8b9a16142c704960b4d0f722bc057f80a501500a980a4049202980b4015502c705600b245b18b6416ce2e142520497090a127024a8b09091411fc5cf87b80a3a145c29505150a1a148456f0ad9159815305670895⟩,
⟨2901,0xce865d46202fc08e03f41ba0db067830417008702080ec036005,28,0x158c268c4da81a60408169832d859d124001040bb85a4015c1f9c01f81e9039010e027809260f1a1f383458b1c09ae1ebc33b01d1⟩,
⟨2972,0x6eac2f80fc04001cc0b803c,4,0x6d01fb0246048e⟩,
⟨2841,0x1bd7dd5eb2353631008003c81d60e606e836c182080039810407601b,62,0x5d0065b12402f980208b1908b002b811507e7007e10e40f481c8178010e0278092616aa1e343e7068b17380744426091812ca123424b8bc600ba000457c86d317242bf45cd0b0a163824b05a687b915e02bfc05280a8054c0520249014c05a00aa816382b005922d8c5b20b67112a135c3d78676⟩,
⟨2901,0xdebeeaf34597517e03741b60c105d02000e604101e00ec034005,14,0x1f80af0870249811e078d0d1607005ce084c12ca123818404d7⟩,
⟨2901,0x6f5f7579a2cba8bf01ba0db06082e810007302080ec034005,6,0x34589260fd807c01b00b55⟩,
⟨2841,0xdebeeaf591a9b18804001e40eb07303741b60c104001cc08203b,26,0x5aa8b1905942f185780aff15fa2e685850b1c12580b4015502c7169a2d8c5b20b6705600b240a404920298029405402a6⟩,
⟨2901,0x37afac8d4de74328e310161878033819008003701b60c105e02d411808701f00e004001c00d0050020008,27,0x13b82780219097c03905e0007f12401f9c2d101130c5a19b033b811f03c607902c8861c0c2629bc41f0853161424985780b1c⟩,
⟨2976,0x6f5f591a9bce8651c6202c30f0073038819c0c804001d60dc06d83041780b504380f807002000e006801a005,16,0x77a1d2421a0436087000f45aa80060010000806f85170db41b8024a8bc6⟩,
⟨2979,0x7f41d60dc06a033411804c,14,0x1de874907b610d021b05170db41b8050a0ac8156028b45648ab1⟩,
⟨2990,0x1ac8d4d87383981c408803ac1b80d4048021c0980300100044018008,17,0x5af08960ef41ed8bc0086e03e023c011300f601e028b86da0ddc1b8021c0bc6⟩,
⟨2991,0x3591a9b16187f42200eb06e035013a04c01d80c004000c,37,0x38175c29bc2e88ba308702f1857f805d00022bf457c8b9a16142c7049602d005540b1c5a68b6316c82d9c15802c9014a02a01530a30158c2ab850a0ac8156028b45648ab1⟩,
⟨2992,0x1a9cd36e68b2ea2640cc02e016a0a004e8220012005,9,0x6630fc006a431687ea0808248001d0039⟩,
⟨2993,0x3591a9bce865d43c019008f04001c20dc06482c014009104380f804001a,13,0x4ed043213a00720bc00fce16882d00113024618800a00591⟩,
⟨2994,0xcd165d46202640cc05801c00b805a828013a088040017009a020,10,0xd4862d124006e025f0228080c10103f004f0⟩,
⟨2995,0x3485a150cc04d81700b5050027413208804381cc07c038,9,0x17d14f4169c0cf81a60c5a06fc2468308⟩,
⟨2994,0x37afac8d4de9b742b9d0cba8c404c81e00cc064031814608003701820b5056027411a08a04382000e606602e013407c0380100068018005,34,0x2e03ed07f2021011301b812402ecc058804a080c13c43f5076f17622ec85d805910c38173c05c08531138232846b8918090a2d8c5b20b67163800043698447⟩,
⟨2901,0xdebeb23537a6dce8651c6202c313207803381980c804001b80db06082f016a091046021c07c0380100070034005,12,0x16aa05dc5d801e30b22184c0a00b670da624985780b1c⟩,
⟨2997,0x65db28e2c3132044012004d0180080018005,7,0x10102788136027601ec01c0a6f⟩,
⟨2998,0x6b235379d0cba8c404c81e00c804782000dc058028012208703000f804001a,4,0xede2ec427884f0⟩,
⟨3001,0x6f5f757a42d0ae7432ea27911503e81b80db065030417e09d04c02000c205a02800e0040008,18,0x38e8a7a17cc061810f87e70cd829042740080045206e02830404107c24604900b1c⟩,
⟨2901,0x6f5f757b53d646a6f4da3100a304001b80db06082000e606602080f407601a,95,0x1514589828f052c021c02507ea09662ec43f00bb908762ed85d90bb317601a905aa85910c38184c5da8baf174026cc516898814282a445338a0d134826485650ac915902b1c5590ab115602abc59a892606281fb01ab81f0062e08e81798360056e0de441508531138232824506da0ddc1bbc370049500ba000457c86d317242bf45cd0b0a163824b05a687b915e02bfc05280a8054c0520249014c05a00aa816382b0059214a828a8acc16c62d905b38895⟩,
⟨2901,0xdebeeaf6ffb53d7bea6f4da1460800370182080039810407601a,99,0x13b825f068f06a813c01af81fa0e4824985ce07ec066c19b059a89f9147c2ab85330ac8158e2b1855b0ab5156815e42d485ad0d4429e83f38be60676084c1ac0361072007005aa895812ca1230246848e06100b2837706ef0dc02f4802e800115f21b4c5c90afd17342c2858e092c169a1ee45780aff014a02a015301480924053016802aa058e0ac01648b6316c82d9c5c284a4092e121424e04951612122823f8b9f0f70147428b852a0a2a14342908ade15b22b305670895⟩,
⟨2993,0x4d00e604101e00d403a005,6,0x22014f051001202460308⟩,
⟨2994,0xdd585f81be0db04f82000e603e,6,0x1be8be60d4413a0246848e⟩,
⟨3001,0x1bd7dd5e7406202fc08003ac1b80db06082d410007302080ec03a01b,43,0x13b453307710d1e1dbc27884f0087007e82218b9c165c1fb059a8aae158c28f45d9031417621f9c0e4089512ca25b024506ef0dc02bc057f8afd17342c2858e01480924053005280a8054c07600e881d2⟩,
⟨2990,0x3591a9bcd1651c5861ce0e6071033811007583701a80bc05a82801340870260104038005,16,0x175c04a009a0038124029bc31685d101be07940f20b0a124c2bc021c0bc6⟩,
⟨3002,0x668b28e2c30a0030414209d040010407c03c,10,0x1108134036a29bc49006130cb209345780b0a⟩,
⟨3006,0xda9e5db28e2c308003ac1b80cd04e8130082031,15,0x2b1c5158a91086c15102e8862414de2c4c09a0284050c1b6837706e0⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def a6 : List (Nat × Nat) := [(2841,0xdebeeaf591a9b18804001e40eb07303741b60c104001cc08203b),(2888,0x6f5f757b7fda9ebdc2000f2060820408203b),(2901,0xdebeeaf6ffb53d7bea6f4da1460800370182080039810407601a),(2972,0x6eac2f80fc04001cc0b803c),(2976,0x6f5f591a9bce8651c6202c30f0073038819c0c804001d60dc06d83041780b504380f807002000e006801a005),(2979,0x7f41d60dc06a033411804c),(2990,0x3591a9bcd1651c5861ce0e6071033811007583701a80bc05a82801340870260104038005),(2991,0x3591a9b16187f42200eb06e035013a04c01d80c004000c),(2992,0x1a9cd36e68b2ea2640cc02e016a0a004e8220012005),(2993,0x4d00e604101e00d403a005),(2994,0xdd585f81be0db04f82000e603e),(2995,0x3485a150cc04d81700b5050027413208804381cc07c038),(2997,0x65db28e2c3132044012004d0180080018005),(2998,0x6b235379d0cba8c404c81e00c804782000dc058028012208703000f804001a),(3001,0x1bd7dd5e7406202fc08003ac1b80db06082d410007302080ec03a01b),(3002,0x668b28e2c30a0030414209d040010407c03c),(3006,0xda9e5db28e2c308003ac1b80cd04e8130082031)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := Q7RupNew.carry 6 s5 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : Q7RupNew.checkCarry 6 s5 p6 a6 = true := by decide +kernel
def p7 : List Q7RupNew.Step := [
⟨3009,0xeb06e035019a0c105e028013a09a048821c09801c,22,0x1de83db0c3c10d00910a2d142826485648ac8158e26c84d889b003c817442c8861c0280145c36d06e0⟩,
⟨3012,0x3485a15cd165d41b80bc05c02d414009a043810407201c,13,0xac7134826c00d301e50b4e18b42ce892014f406d41450926⟩,
⟨3018,0x37afbabd2168573459750e004001820b5050027412a080039810407c03c01c007c036005,22,0x1be8be60e3a29e8352018603180a1803e8221036000e4490062d02ee20f845b096c091a12383698680⟩,
⟨3019,0x6eac2fc0fe04001cc0bc03e,4,0x6fa2f98246848e⟩,
⟨2966,0x6f5f757b7fd2104001d60df06d830417e080039810007c03b,31,0x2e58399857e179613a04b60b9215fa2e685850b1c12582d343dc8af015fe029405402a6029012480a602d005540b1c15802c9112a0c5056c039c⟩,
⟨3025,0x334597509a02d413a09503980f006a005,5,0x1b412402e403168177⟩,
⟨3027,0x37afbabdbfe90838010007583701b60c1050027410007302000f807803b,43,0x2b1851e89af172c07941cc848a0dde1b8036981fb0d0007600e00308091c0b285e8831415b00e705c907b915fa2e685850af015fe029405402a6029012480a60b1c12580b4015502c7169a0ac01648895⟩,
⟨3038,0x26807301e00d4032005,6,0xa78042036812301840048⟩,
⟨3027,0xdebeeaf6ffa4208003ac1b80db060827410007302000f807803b,41,0xac7141a26c05e981e516e824805ef0bd103b00700247030805940c5056c039c03f61a005c90afd17342c2858e092c169a1ee45780aff014a02a015301480924053016802aa058e0ac01648895⟩,
⟨2887,0x6f5f757b7fd646a6c3fc1c008003ac1be0db06082f010007302000f807601a,27,0x2d1c2bd857e17962e58274085312d81bb837781480924053049602d005540b1c5a68b6316c82d9c15802c915fe029405402a6⟩,
⟨2966,0x1bd7da9eb2353631016187f42000eb06e036c1820be05a827408003e01d80e0034008,52,0x27801ec5898a6f175e2e8036882860c2609341cd03991054125457f805d00022bf457c8b9a16142c7049602d005540b1c5a68b6316c82d9c15802c9014a02a015306d303f61a004c90a0d14ce2b1c5578a1415902ac05168ac9156226cc5650ab2⟩,
⟨3040,0xc404e0118060828413a03800f8064028008,10,0x202033a03700618278007f00fa19ec12681bf⟩,
⟨2887,0x6f5f757b7fda9ebdf53610006e030413a080039810007c03b,104,0x27801ec5d78ba0024e29bc589861c0da20a181cb8be00fce19b051e8b47136628b450a0a67141a264855a0aca15922b205638ac615642ac45580aaf155c00e459a8b8d0fd805c418a836003a22f4c415083e05941b6837786e017a401740008af90da60c5056c039c03f61a005c90afd17342c2858e092c169a1ee45780aff014a02a015301480924053016802aa058e0ac01648b6316c82d9c5c284a4092e121424e04951612122823f8b9f0f70147428b852a0a2a14342908ade15b22b305670895⟩,
⟨2887,0x37afbabdbfed4f5efa9b080037018209d04001cc08003b,77,0x21014f41f9c2d3866c034c07944d289b015902b1c5070a0d073219642ce892017bc2f4415b8390168e1a000fd805d00022be43698b9215fa2e685850b1c12582d343dc8af015fe029405402a6029012480a602d005540b1c15802c916c62d905b38b850948125c242849c092a2c24245047f173e1ee028e85170a541454286852115bc2b645660ace112a0c5056c039c⟩,
⟨3027,0xce865d42000d806082dc16a0a604b02200fe04001f80ec06c018,20,0x6540e6419a0a0e13ee2b2056309a5134606a832d87e704280e40369831415b00e704900b1c⟩,
⟨2887,0x1bd7dd5edff6a7af7d4d84001b80c104001cc08003b,89,0xb340d2a1f9c27401c803b02f2c5ba01c017a619905f3076f0b4e16b459b033a14f40d7c2ce8b5c050e0a244900b9017bc01100f68926168e25b0247030805941bbc370005d00022be43698b9215fa2e685850b1c12582d343dc8af015fe029405402a6029012480a602d005540b1c15802c916c62d905b38b850948125c242849c092a2c24245047f173e1ee028e85170a541454286852115bc2b645660ace112a0c5056c039c⟩,
⟨2846,0x37afbabdbfed4f5ee10006e030410207302000f8076018,86,0x58f07ec0ac22cd45530aaf15942b1c4d389a403541b305b28be60ede169c59b033a14f40d7c5ae028705122e345ba048e06100b2836d06ef17a41b4c5c907b9112a0c5056c039c0b3a24805780aff00ba000457e8af917342c2858e092c05a00aa81638b4d16c62d905b38b850948125c242849c092a11fc5cf82b0059205202490b0909141ee028e85170a1a148456f0ad9159c053005280a8054c14a828a8acc⟩,
⟨2870,0x1babdbfe90b42b9d0cba84d02000c104381cc08003f01e00ec06c005,24,0x17a62f983320b3606be2d701448b9016ae1dbc2d385ad067429e83698b920b3a24805ef031415b00e7058e0390⟩,
⟨2908,0x1bd7dd5edff6a7af70800370182081039810007803b,68,0xb4c2d5c3f3814f04200a1c59b0390163c16744900bde09180c2002e800115f21b4c5c907b915e02bfc44a804806282b601ce0afd17342c2858e092c05a00aa81638b4d16c62d905b38b850948125c242849c092a11fc5cf82b0059205202490b0909141ee028e85170a1a148456f0ad9159c053005280a8054c14a828a8acc⟩,
⟨2917,0x4d817e09703980f8070037,5,0x17d0690067c2468308⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def a7 : List (Nat × Nat) := [(2846,0x37afbabdbfed4f5ee10006e030410207302000f8076018),(2870,0x1babdbfe90b42b9d0cba84d02000c104381cc08003f01e00ec06c005),(2887,0x1bd7dd5edff6a7af7d4d84001b80c104001cc08003b),(2908,0x1bd7dd5edff6a7af70800370182081039810007803b),(2917,0x4d817e09703980f8070037),(2966,0x1bd7da9eb2353631016187f42000eb06e036c1820be05a827408003e01d80e0034008),(3009,0xeb06e035019a0c105e028013a09a048821c09801c),(3012,0x3485a15cd165d41b80bc05c02d414009a043810407201c),(3018,0x37afbabd2168573459750e004001820b5050027412a080039810407c03c01c007c036005),(3019,0x6eac2fc0fe04001cc0bc03e),(3025,0x334597509a02d413a09503980f006a005),(3038,0x26807301e00d4032005),(3040,0xc404e0118060828413a03800f8064028008)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := Q7RupNew.carry 6 s6 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : Q7RupNew.checkCarry 6 s6 p7 a7 = true := by decide +kernel
def p8 : List Q7RupNew.Step := [
⟨3027,0xdebeeaf6ffb53d7be9043ec0f206082fc16c08101f00e006e019,52,0x16b015605f306990fce06180be889c091a0c2049602d005540b1c5a68b6305600b245780aff014a02a053e8b6416ce2e142520497090a127024a847f173e0b28153014809242c2424507b80a3a145c29505150a1a148456f0ad9159805302a60ace⟩,
⟨2904,0xdebeeaf6ffb53d7be9042000f606082040e6035,51,0x2e5c5ac0bd217242bf45cd0b0a163824b05a687b915e02bfc05280a8054c0520249014c05a00aa816382b0059229f41650b6316c82d9c5c284a4092e121424e04951612122823f8b9f0f70147428b852a0a2a14342908ade15b22b305670895⟩,
⟨2967,0xdebeeaf6ffb53d7be9043ec0f7079030417e08101f00e006e019,2,0x1a78bd3⟩,
⟨1750,0xdebeeaf6ffb53d7bea6f4821000790370182040,103,0x4b853784f000fe18703be04be072e15845f006cc0ace1f9c2ad86d60ede1a5438e833a14f42e5c5ac0aa3141a2a705638ac6172c2abc5570b35007206fc49307ec163c05c418a81ed06c0074415b837916b82d1c41f048d0db41bbc5e906d317242bf45cd0b0a163824b05a687b915e02bfc05280a8054c0520249014c05a00aa816382b0059229f41650b6316c82d9c5c284a4092e121424e04951612122823f8b9f0f70147428b852a0a2a14342908ade15b22b302a60ace112a0c5056c039c⟩,
⟨2846,0xdd5e68b2ea0dd06d80f4076035,5,0x68b124c1fb00f68360⟩,
⟨2904,0x37afbabce865d46200dd06d830417e0ba05b81cc07803b,19,0x2e7027b84f00fd81a283458926039007003f38be60d2a1c741c80965091c0c2058e04d7⟩,
⟨2870,0xdebeeaf6ffa42d0ae74062010007d03b01ba0db06082e815808a0398100076036,48,0x6540e6419a0a0e13ee2b2056309a5134606a8332035f05122dd05c68b3616b0169c2cf076f0b5a0ce853d048e061001740008af90da62e484900bde163c0c5056c039c15fa2e68585089516382bc057f80a501500520249014c⟩,
⟨2904,0x6dff6a617808083f4182073,9,0x29505160d7c58987430e8212302468586⟩,
⟨2864,0x6f5f6ffb53d7be9b42020f8079033418207f036813007803b,77,0xb32107e0c5056007e012661cf01658b1308080a54148028b05122cc01af895809181234247030805941b6837786e017a401740008af917242bf45cd0b0a163824b05a687b915e02bfc05280a8054c0520249014c05a00aa816382b005922d8c5b20b67170a129024b848509381254584848a08fe2e7c3dc051d0a2e14a828a850d0a422b7856c8acc0a982b3844a8586⟩,
⟨2866,0x37afbabd2168541fc0fa06e036c1940ba05c02d414009d04c821c10007301f00f0076038,14,0x5630a3d134613a00ec0bb31796070044e096c09141238184059d⟩,
⟨2908,0x3485a15ce865d42020f906e036c1780b8050025010e07f01f80ec038018,14,0x56389b0134807940d4866c0f9a1f9c5ca0214124c16744900b1c⟩,
⟨2908,0x37afbabd2168573a197508083f81f40f906e036c1940c105d021c0e603c01d80d4038005,25,0xac6135e28f40f284e803b02f2c0e00b5c0cb224805e88bde12d8122824703080da616185f30680124c2c705c90895⟩,
⟨2864,0x6f5f757b7fda9ebdf4da2fc08083c818203b,91,0x9201108bcb17882eac1b08b9307560e7056c031416b81a0049301fa09e01cf459804380886135c1b40360165c1fb05ac0be61730161845b095812ca25b0246048e06100b2837786e017a401740008af90da62e4857e8b9a16142c704960b4d0f722bc057f80a501500a980a4049202980b4015502c705600b245b18b6416ce2e142520497090a127024a8b09091411fc5cf87b80a3a145c29505150a1a148456f0ad9159815305670895⟩,
⟨2908,0x1bd7dd5eb2353631008003ac1b80db06082000fe073026010407803b,58,0x5d70a31145428484d78ac7158c2ee83400a3e147a24982740bb903b02f2c0e003610afc20a845b096c0914123818402ca0dde1b8024a8bc600ba000457c8b9215fa2e685850b1c12582d343dc8af015fe029405402a6029012480a602d005540b1c15802c916c62d905b38895⟩,
⟨2932,0x37afbabda9e9086202fc08003fc1b80db06082000e604c02080f807803b,58,0x59a06990b4c2ec83f38920025a04a0537822117822f105df0bba0d0024985dc81d8038022d84b6048a091c0c2016506ef0dc0125402e800115f21b4c5c90afd17342c2858e092c169a1ee45780aff014a02a015301480924053016802aa058e0ac0164852a0a2a2b3044a8438⟩,
⟨2901,0x1bd7dd5edff6a7af7d4de9b42000c104001f40e603b,93,0x29505160d7c392033613f22b201658ab6126615e456005ad0d4416a445e8a7a0fce2d5419d821303a40e405ba0be616b82d1c22184d706d00da41b0057612b02594246048d091c1b6837706ef17a42f1802e800115f21b4c5c90afd17342c2858e092c169a1ee45780aff014a02a015301480924053016802aa058e0ac01648b6316c82d9c5c284a4092e121424e04951612122823f8b9f0f70147428b852a0a2a14342908ade15b22b305670895⟩,
⟨2908,0x67432ea1fe08003fc1d60db03f010407e03b,7,0x1a883f3857904260e4037706ef⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def a8 : List (Nat × Nat) := [(1750,0xdebeeaf6ffb53d7bea6f4821000790370182040),(2846,0xdd5e68b2ea0dd06d80f4076035),(2864,0x6f5f757b7fda9ebdf4da2fc08083c818203b),(2866,0x37afbabd2168541fc0fa06e036c1940ba05c02d414009d04c821c10007301f00f0076038),(2870,0xdebeeaf6ffa42d0ae74062010007d03b01ba0db06082e815808a0398100076036),(2901,0x1bd7dd5edff6a7af7d4de9b42000c104001f40e603b),(2904,0x6dff6a617808083f4182073),(2908,0x67432ea1fe08003fc1d60db03f010407e03b)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := Q7RupNew.carry 6 s7 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : Q7RupNew.checkCarry 6 s7 p8 a8 = true := by decide +kernel
def p9 : List Q7RupNew.Step := [
⟨2908,0x6f5f757b7fda9ebdf53610007e837018208003f01cc07803b,84,0x179407945e207e717742ec84930a3d177207600e00b5c1366283455a0aca158e2b185590aaf155c2cd45a388b612d8123818402ca0dde1b805e90bc600ba000457c86d30e262e4857e8b9a16142c704960b4d0f722bc057f80a501500a980a4049202980b4015502c705600b245b18b6416ce2e142520497090a127024a8b09091411fc5cf87b80a3a145c29505150a1a148456f0ad915982b3844a8be6⟩,
⟨2932,0x1bd7dd5edff591a9b18804001fa0f207583981ba0db060820007803b,39,0x2e40022028706282b60493039c0d162cd858c889505941b6837787b915e02bfc57e8b9a16142c7049602d005540b1c5a68b6316c82d9c15802c9029012480a6054c159c029405402a6⟩,
⟨2908,0x1bd7dd5edff6a7af7d4d84001fa0f2060820007803b,67,0x28f427401d81796070056303610afc2ab85ae0b35168e2dd04b6048e06100b2837786e017a42e4857e8b9a16142c704960b4d0f722bc057f80a501500a980a4049202980b4015502c705600b245b18b6416ce2e142520497090a127024a8b09091411fc5cf87b80a3a145c29505150a1a148456f0ad9159815305670895⟩,
⟨2932,0x6f5f757b7fda9ebdf53610007e837018208003f81cc07a03b,97,0xbb60c38184c5da821f175e1f9c5d0066c136628b450a0a67132428f45650ac915902b1c563092606282ac85588ab0155e2ab81ab81f0062e08e81798b35168e20a842986ef0dc02f4802e800115f21c4c5c90afd17342c2858e092c169a1ee45780aff014a02a015301480924053016802aa058e0ac01648b6316c82d9c5c284a4092e121424e04951612122823f8b9f0f70147428b852a0a2a14342908ade15b22b30567089503a213a01be82b70afc1234247096c⟩,
⟨2841,0xdebeeaf591a9b18804001e40eb07303741b60c104001cc07a03b,24,0x15b00c501ce0b1e16322c7049602d005540b1c5a68b6316c82d9c15802c915e02bfc05280a8054c0520249014c⟩,
⟨2841,0x6f5f757b7fda9ebdf537a6d079030410003b,106,0xc307e702fa29e849006990e3a2ecc35205910c38184c5da8baf174026cc5168a1414ce28344d2099215942b245640ac7124c0c505f30ab215622ac0557835703e00c5c11d02f316e82cd45a38b1903a20adc5ae07130fd82d54415089c091a0c205e9005d00022be43698b9215fa2e685850b1c12582d343dc8af015fe029405402a6029012480a602d005540b1c15802c916c62d905b3889516602f185c284a4092e121424e04951612122823f8b9f0f70147428b852a0a2a14342a6052115bc2b645660ace⟩,
⟨1750,0x37afbabdbfed4f5efa9bd36e9041e40c1,77,0x5a60fce2d5c10803900b3a2e405c68920050e2f7858f0314166c2b6036b039c16902c6459806d30db41bbc5e90bc600ba000457c8b9215fa2e685850b1c12582d343dc8af015fe029405402a6029012480a602d005540b1c15802c914fa0b285b18b6416ce2e142520497090a127024a8b09091411fc5cf87b80a3a145c29505150a1a148456f0ad9159815305670895⟩,
⟨2841,0xdebeeaf6ffb53d7b8400180081039810407e03b,69,0xba40af22eb45f3038607201b6837706ef0dc02e483dc8bab124c2ec418b82ca06101238571028806282b6039d8afd17342c285780aff014a02a015301480924053058e092c05a00aa81638b4d16c62d905b38b850948125c242849c092a11fc5cf82b005922c242450bd20f70147428b852a0a2a14342908ade15b22b305670895⟩,
⟨2864,0x375631008003ac1b80b504e826813209404081fc08201c,13,0x9b415960794559865a0ae21a0427807ec07400e9836d06ef⟩,
⟨2786,0x6f5f757b7fda9ebdc2000c004081cc08203b,86,0x32d0bb309e0268c5a48ac60af828f45d20bad17cc2cc058c8ae211381b6837706ef0dc02f4832f859d00ba000457c8b7012402f78144004817241ee45d5892617622bf45cd0b0a112a2c7018b831415b01cec5780aff014a02a015301480924053049602d005540b1c5a68b6316c82d9c5c284a4092e121424e049508fe2e7c15802c9161212283dc051d0a2e14342908ade15b22b38165052a0a2a2b30184048e⟩,
⟨2841,0x33a19750a0030014209d04c820008203b,10,0x10987e7044a1960126831705100c5056c073b⟩,
⟨2870,0xd2168573a197507f83e81b80db065028013408702d010407e03b,8,0x16681a882d48a7a0fce0cec1098390⟩,
⟨2887,0x1bd7da9e90b42a10007c830016a0a004e826410e080039810407c03c,23,0x151454906df15902c4c4d28284050c2ecc174889c116c1b68377052a0a2a2b30144031415b01cec32f859d⟩,
⟨2786,0x37afbabdbfed4f5ee10006001cc08203b,75,0x2e7034584d7166c2f981b08b4716322cbc57108b612ca1bbc370005d00022be45c907b912402f785d5892617622bf45cd0b0a112a2c7018b831415b01cec5780aff014a02a015301480924053049602d005540b1c5a68b6316c82d9c5c284a4092e121424e049508fe2e7c15802c9161212283dc051d0a2e14342908ade15b22b38165052a0a2a2b30184048e⟩,
⟨2870,0x6eaf485a15ce865d42f810107d03e41b60ca050026810e07302080fc07803b,8,0x9ae2e7059b080717cc0d842450586⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def a9 : List (Nat × Nat) := [(1750,0x37afbabdbfed4f5efa9bd36e9041e40c1),(2786,0x37afbabdbfed4f5ee10006001cc08203b),(2841,0x33a19750a0030014209d04c820008203b),(2864,0x375631008003ac1b80b504e826813209404081fc08201c),(2870,0x6eaf485a15ce865d42f810107d03e41b60ca050026810e07302080fc07803b)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := Q7RupNew.carry 6 s8 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : Q7RupNew.checkCarry 6 s8 p9 a9 = true := by decide +kernel
def p10 : List Q7RupNew.Step := [
⟨1750,0x1bd7dd5edff6a7af7d4de9b74820f2,85,0x4d716642e70400880016260a101748b3616322cbc2c30ae21756197c493092005102ec45ef031706282b601cd873b0dac2e4802e800115f22bf45cd07b916142bc058e0aff1258029416800a805600aa85dc0a7d112a22d84b2848e06100b1c16482ca054c1bbc3700148092405305a68b6316c82d9c5c284a4092e121424e04951612122823f8b9f0f70147428b852a0a2a14342a6052115bc2b645660ace⟩,
⟨2786,0xd0a0b0c1d603b,11,0x2bc057f87b9014a0b4005402b005540b1c16482a6⟩,
⟨2815,0x328c08a,4,0xa02945cc8aff⟩,
⟨2841,0xd0a65d41d600b,6,0x3dc82d0014e029816382c9⟩,
⟨2866,0x6f5f4dda14ca38c405760db06002e815c0ac04001cc07402e,54,0x980a6f09e016803508203041026d456309a3034c1698336059d0cbe1f9c493092007200828126817717622f7817482231720017400082d104fe0a2057c8afd07362e6853f8b0a05a02cec58e07b903cc24a444a88b615e00520249014c06281c4056c073b⟩,
⟨2870,0x37afbabce865d41b60c004e821c10007302080f005e005,30,0x56309b5134608200d306a20b4c19b05f307e70b3a197c1710390041409344900bd105d2088c5ef0895116c1c4058e028806282b6039d8281⟩,
⟨2887,0x1babd20684f3a197507d03701b60ca050027413208702d010407e02f,11,0x2cd033606a20b4e1f9c5f30a79041c0b881700390⟩,
⟨2888,0x1a40d0984d813209704381cc07c038,6,0xbe8a790b4e067c2468308⟩,
⟨2889,0xdebeeaf6ffb53d7be9001800a004e8264100073,97,0x7e2162613c014a828b04160d7c3f387190cd815bc2b881e5155e26c056389a4034c2d201120b47113822d84ac048c091a1b6837786e005100a040fd83790d161fb018c8b36073629fc59d8ba9062806fc32f859d00ba2be40008afd17342c2858e0baa05a00a9c5990ae216c82d9c5c284a4092e121424e049508fe2e7c5e902ca05920b1c0528b1916982bc057f814809242c2424507b80a3a145c286852115bc2b64567014c054c14a828a8acc0c5a1c4056c073b⟩,
⟨2889,0x6f5f757b7fda9ebdf4800c004e8264100073,57,0x20e0fce089032c024d169222d85d5028806282b6039d8281073629fc59d8ba905a00a9c59900a516322bc05710148092405305a60b6416ce2e142520497090a127024a847f173e2c242450bd20f70147428b850d0a422b7856c8ace15fe0a9816502c9058e14a828a8acc⟩,
⟨2901,0x6f5c180098040010405e0240100064028008,16,0x8281dbc2020081067409cc170007f044820f845b028806282b6039d8281⟩,
⟨2870,0x37afbabdbfed4f5efa400600274100073,87,0xc980f2856f135e2ac85630aca147a290433606a10fce13c00d801b2049a2d5401c892016921a2c3f6017106320de459b01fb0db41bbc3700710073629fc59d8ba900900c5056c073b00ba2be40008afd17342c2858e0baa05a00a9c5990ae216c82d9c5c284a4092e121424e049508fe2e7c5e902ca05920b1c0528b1916982bc057f814809242c2424507b80a3a145c286852115bc2b64567014c054c14a828a8acc⟩,
⟨2866,0x1bd7dd5edff6a7af7d200300100073,57,0xbb103dc249859b0afd07362e6853f8b0a16762c705d48baa05a00a9c5990895058e0b241650bd216c82d9c5c284a4092e121424e049508fe2e7c57100a516322d305780aff02901248584848a0f70147428b850d0a422b7856c8ace02980a98295051515980c5056c073b⟩,
⟨2870,0x26807302080d403a005,2,0x5d881ee⟩,
⟨2889,0x21a07d03841b80db065027c13a05a,3,0x28f4350866c⟩,
⟨2864,0x6eac62021a07583841b60b504e8268132094040816808201c,8,0x17cc1f3c5980a3d0dde1b802c30ae5⟩,
⟨2887,0x6f5f757b7fda9ebdf4800c005001cc07802f,95,0xe84589835f0c4e19a427684ee0cee2cc0537812d0fce2d245340ac8158c26944d184f0034c08f45a40222168e227045b06ef0dc01618144028115ca2cc85e90bd1124c2cd81cd8a7f16762ea45b20b67170a129024b84850938125423f8b9f15c40b2832f87100b3a24805ef031415b01cec44a805d15f2000457e8b9a16142c705d502d0054e0b1c0528b1916982bc057f814809242c2424507b80a3a145c286852115bc2b64567014c054c14a828a8acc⟩,
⟨2887,0x37afbabdbfed4f5efa4006001cc07802f,63,0x8383f382220cb009345a3892017bc22d81440281124c2cd857e8b9a1614029458c839b14fe2cec5d48b6416ce2e142520497090a127024a847f173e2b88165031415b01cec44a8af015fe0a980a40492161212283dc051d0a2e14342908ade15b22b380a60b1c17540b4015382c70a5414545660b4c⟩,
⟨2889,0x37afbabdbfed4f5efa4006002640e602f,102,0x2a307c908f02c4c1af807c01e400e05d4039d073c29bc3f384f00c1c196032f01a603502d20316859d0cbe06fc415089c0ddc1c40144028100ba2be4000836d047226905488ac7155e15c43f6037906322d1c37786da0b0c2b944930b3615fa2e6858500a516320c5056c073b112a2c705d5039b14fe2cec5d482d0054e0b1c5780aff054c2d905b38b850948125c242849c092a11fc5cf8ae216980520249014c05942cc8584848a17a41ee028e85170a541454286852115bc2b645660ace⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def a10 : List (Nat × Nat) := [(1750,0x1bd7dd5edff6a7af7d4de9b74820f2),(2786,0xd0a0b0c1d603b),(2815,0x328c08a),(2841,0xd0a65d41d600b),(2864,0x6eac62021a07583841b60b504e8268132094040816808201c),(2866,0x1bd7dd5edff6a7af7d200300100073),(2870,0x26807302080d403a005),(2887,0x37afbabdbfed4f5efa4006001cc07802f),(2888,0x1a40d0984d813209704381cc07c038),(2889,0x37afbabdbfed4f5efa4006002640e602f),(2901,0x6f5c180098040010405e0240100064028008)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := Q7RupNew.carry 6 s9 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : Q7RupNew.checkCarry 6 s9 p10 a10 = true := by decide +kernel
def p11 : List Q7RupNew.Step := [
⟨2908,0x36ffa40d0989c03f010007e816406c019,13,0x5610d981c641af81b90da41dbc2020a7906741c4056c04be⟩,
⟨2887,0x1bd7dd5edff6a7af7d2003000e602f,92,0xac21c641af86d209740a58134008104d82d7025f007f007224805a48aa3158e2abc2b887ec047205c41b6831906f22d1c5728926166c0120140828815fa0e6c5cd0a7f16142cec58e0ba917540b40153883e112a22702468308058e0b2836d06ef17a42d905b38b850948125c242849c092a11fc5cf8ae2014a2c645a60af015fe05202490b0909141ee028e85170a1a148456f0ad9159c0530153052a0a2a2b3018a071015b01cec2c30b32⟩,
⟨2889,0x2000fd07c83ac1d00dc06c02e016a09d,11,0x2a90564056115601c642b886810aec1b683778567⟩,
⟨2908,0x1babda98c405f80f907583a01b60d805c02d413a081036810407e02d,23,0x2b1855a0a900af215183e78788162613c021c03a2073e0b583f60b490db41bb8377858615ca0e405f30386⟩,
⟨2928,0x1bd713803e41d203f01c00c0048008,7,0x9e438d033a0ede02043660296⟩,
⟨2908,0x37afbabdbfed4c6202fc13803e41d60db04e826410206d02080fc05a008,20,0xe481c685d4076f09e019903348b5c16e0161812b0288062809fc572865f0e202b605f30386⟩,
⟨2908,0x1bd7dd5edff6a631017e09c01d60db04e826410206d02080fc05a008,23,0x2ad45638579155e1f3c2b8868109e01fb01cf03a406be2d705f3038607201b6837706ef0e202b602c30ae5⟩,
⟨2789,0x37afbabdbfed4f5efa6dd200bf0180073,103,0x21c148035f0fd419a425f077508f013b8276867714d02cc05640ac6134a268c27801a6047a09345a4022216b802c02ce865f15ca000c005800602ee24804930b9017bc017459b000105a209fc1440af915fa0e6c5cd025614fe2c281680b3b16381ee40f30929168e1618599071006282b6039d8895113822d846502c705920b285e90b6416ce2e142520497090a127024a847f173e2b880528b1916982bc057f814809242c2424507b80a3a145c286852115bc2b64567014c054c14a828a8acc⟩,
⟨2864,0x6eac6200fa07c03c81dc0ec073036c1820b504081e40ec041,20,0xe3c155c2bc857c15682a705630aae0ae21f3838987cf09e01fb05f3039e07480e9424b8586⟩,
⟨2866,0x8682000ff07d03e01e40ee07303781ac076,7,0x1c782ab85790af815f854e0ab4⟩,
⟨2887,0x3757b5310d03e01e40eb07303841bc0dc06d830416a08103c81d80b4040,29,0x1c20d1a19ec1cb839a141a2b1c5578b350e261b443f60b130acc15245f30b3203b028f44d482ca054c1bb837786e0092e12482c306d3⟩,
⟨2887,0x1bd7dd5ed4f591a9bd36e8505860f807903ac1cc0e106f03701b60c105a82040f207603a01800b4040,53,0x7c026600e057e892901e629bc5cd0b1c15ec2484490068f0cba093427701b9097c0d443f50bc0052c189c3bb879508f015142a206d1162615203f60b35155c2a405330ac6168e20a84ac02c90db41bb85b38c951672029458c8af015fe0a982c30289⟩,
⟨2887,0x6f5f757b53d646a6f4dba141880b0c1f00f207583981b80db06082d410207903b01d00c005a,24,0xd5e15101cb8a91141a2b1c5578b350e261b443f60b130acc15245f307cf168e13c02c306d316601bbc37706da⟩,
⟨2887,0x37afbabda9eb23537a6dd0a0c405860f807903ac1cc0dc06d830416a08103c81d80e805a,19,0x2a4c564854515621b4414b0b3516260d443f604f2096c13d45a389580db41bb82c30289⟩,
⟨2908,0x1babda985e01f40f807903b81d80e606f035818208103c81d80e8061,14,0x5480545158c1b4414b0b3216260d445f304f2096c13d82c30289⟩,
⟨2864,0x6f5f757b7fda9ebdf537a6d07c03c816a081,63,0x1c6838e876f07301ddc35705441520283056306d116642c4c5f305480acc1fb03e704f016b81ebc5a3839c16600d7c4ac048c091a1b6837706ef17a40520249014c169816183698ae50dac2f185c284a4092e121424e04951612122823f8b9f0f70147428b852a0a2a14342908ade15b22b302a60ace⟩,
⟨2887,0x138088838810007c83c41c80e106a03301700b605a82c010e04d,20,0x138e164019485b60ac20ef83be07770b3c01283b7840406281c6856c05670dbe28805520036⟩,
⟨2908,0x37afa40cba88883fc1c407f83f01f40f907883b81c80e106f03501980c105a82b815808704081f40f407603a017009a032,23,0x9b01340a7917521ee416802d606ca0d641b8039c168e0e4039205790af815f844e09651698161836986d1⟩,
⟨2932,0x11104001f20e807083241700b5058029810e035,7,0xca42b089c70ef816782b38aa4⟩,
⟨2957,0xfc07002000f907403841ba0c105f02d4160040,10,0x2b086b1065c0e601cd06d30ace0c5056c039c⟩,
⟨2887,0x37afbabda9e9001f20e106e836c1820b504081cc0e004d,63,0xe5c19706b10ac815881a78b8d06741dbc5ba05ad06282d1c56c039c074c2f985ae0a0f1548284c4740ab415922b205638ac615262a485488a900a8a1b7c3688b13091812342470308058e0b2428b86da0ddc1bbc24a8af015fe0a98295051515980520249014c0b0c1b4c2b384d70f5e1e303f607ce⟩,
⟨2887,0x1bd7dd5ed4f4802fc07c83841ba0db06082d4102073,33,0xb1c1754249816801ef05a40c5056c0365073814c81d10b4708701fb0345078c0f9c2594246048e058e2bc057f82a60a5414545660148092405305a604d7⟩,
⟨2908,0x34282c30a603ac12008103e81700a004d02200f406a005,13,0xb0a163829bc5d5003d05a002d01690377058e2bfc1530447⟩,
⟨2908,0xdebe8503b81c007583801ba0db06082d416008103e81cc0c204d024810006a005,33,0xbaa16380b4049002d617bc0d945ae06130cb20e5c34004c800941018223889511ae2594246048e058e12545780aff054c0520249014c0b0c1b4c26b8576⟩,
⟨2957,0x348197516e84d816c0ae03b00f806a032,7,0x9b0134028714f22ea43dc8b4c⟩,
⟨2963,0x37ae09c03e81cc0b803c016808003a014,8,0x15c03501b2884c12ca12302470576⟩,
⟨2908,0xdebeeaf6a7a4017e03e41ba0db06082d410207d0398184080035,61,0x2d2172601100f409260fce2c7049482a705a02e34342843816b8101038d06990e3a0e4001b0579141e296c4740ab415922b1c5630a9315222a402a286df0da22c4c5f304f309ee22702468308058e0b2436d06ee0dde2bc057f82a60a5414545660148092405305a6058609ae1ebc5a3839c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def a11 : List (Nat × Nat) := [(2789,0x37afbabdbfed4f5efa6dd200bf0180073),(2864,0x6f5f757b7fda9ebdf537a6d07c03c816a081),(2866,0x8682000ff07d03e01e40ee07303781ac076),(2887,0x1bd7dd5ed4f4802fc07c83841ba0db06082d4102073),(2889,0x2000fd07c83ac1d00dc06c02e016a09d),(2908,0xdebeeaf6a7a4017e03e41ba0db06082d410207d0398184080035),(2928,0x1bd713803e41d203f01c00c0048008),(2932,0x11104001f20e807083241700b5058029810e035),(2957,0x348197516e84d816c0ae03b00f806a032)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := Q7RupNew.carry 6 s10 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : Q7RupNew.checkCarry 6 s10 p11 a11 = true := by decide +kernel
def p12 : List Q7RupNew.Step := [
⟨2963,0x6f5f42997513802b813807302680d405a005,16,0x808012819d0037050e02545c8004403d6249858e092900800a9c44a8048⟩,
⟨2964,0xdeb89c009a03901a8050018005,7,0x1010025033a006e0a1c04a8048⟩,
⟨2966,0x33459750fc04602000f907a032417006101c0074028005,9,0x7f035e00e44900664097c15843660567⟩,
⟨2908,0x1bd7dd5ed4f539a6dd200bf01f20dd06d830416a0810398184080035,47,0xdc025003a0fd42e585ca0044007e249858e0baa05a02e4c0240036154623a05638ac6155e2ab821c05730f1a1a2c38c87130fd82d701ce083e058e0b2436d06ef15e02bfc153052a0a2a2b300a4049202982d302c306d3⟩,
⟨2964,0x1babda983e41d60c105a82040c2041,17,0xac715222abc2a285730dbe1b4438c871316261fb01ce839f0db41bb83778586⟩,
⟨2887,0x6f5f757b53d4e69b748031017e03e41ba0db06082d4102073,10,0x18a0ad816b80e705ca04f0168e14a828a8acc⟩,
⟨2908,0x10007e83e41d60e806e03601820b5,8,0x158e2a8c5578561166a1c643698567⟩,
⟨2966,0x6eaf6a631013203e41d60dc06d830416a081,25,0xac914d22a4c27785450eee1b443e78b1317cc0e881d307ec16b81df0366076f09e213c05ca039c15b01b683770586⟩,
⟨2967,0x3757b5307583a01c20dc06d83601920c104081f40c0041,15,0x2b245348a9309de15143bb86d10f9e2c4c5f303a2074c1b683770586⟩,
⟨2932,0x2000f907903c41dc0ec07403981c20dc06d83241820b504501d80c0035,25,0x5580f9e16b4277856216e829a455208e815382b245640ac615262a4854805450eee1b442a5849709241b4c2b3877c⟩,
⟨2976,0xf884001fe0fa07703841b80db06c03281820ba04501f80c005a,16,0x38419ec34c84ee03b015e45348a3d156826a45648ac615262a4024907cf⟩,
⟨2980,0x11404001fe0fa07703841b80db06c03281820ba04501f80c005a,12,0x3841a3433d81d80af213b85200ab714d226b024907cf⟩,
⟨2963,0xdebe8532ea2fc13807802000e106f03701b00c906082b815807d039818006a005,17,0xae008800fc0fa81ef124c2c705d502d0172610e033d824d0ee213b8277884c⟩,
⟨2932,0xdebeeaf6a7a4017e03e41e40e807303841b80db064830416a08103e81cc0c0035,72,0x1600b4806f828605a0078c1cb8b8d0e3a19ec0fd81c2065c0c9834c83900ac207602bc8a10154826c051e8ab413522b285640ac7158c29a85340a6714cc2e4c024003612e62b245d207cf17cc14c82a50b1316e80e705cb877c113812282468308058e0b2416506da0ddc1bbc3700af015fe0a98295051515980520249014c169816183698567⟩,
⟨2963,0x36a62780f803fc1d60e806082fc10207d,10,0x2a28b13075a0e881ce071a0e3a1b683770586⟩,
⟨2967,0x1b5313c03fc1d00e106e036c1b00c104081f40e6060,28,0x3841a3c33d81d809dc28f84d50a66158e2b1855a8ab40af22e4c5d007cf0afc122816502a60ddc1bbc370052a0a2a2b302490586⟩,
⟨2967,0xdd5ed4c4f00f907403841b80db06c030416a08103e81cc0c0035,29,0x39a069e0cb82b10561141e2a905648ac815262a482a286d10e340ce8589839c0a940e985f30b970db41bb82950515159816183698567⟩,
⟨2976,0x10d03e81c20dc06d83641940c105d028411405a,8,0x384076051e86b20d1e19ec24909a9⟩,
⟨2980,0x6d4c4f00f907403841b80db06c830416a08103f81f40e6035,35,0x15901a7832e07300e5c5d00a0f15482b245640ac615262a4854805450da21c6819d0b13073815281d3048a05940a9836d06ee0dde1b802950515159816183698567⟩,
⟨2963,0x37afb53d2009e01fe0e806082fc13009204081f40e6035,36,0x1240010858e0036029e24a4474035905a209581538ac607380b40548071a171a2e4c38e8390112a2270246048d06100b1c1648af015fe0a982950515159805200a60b4c⟩,
⟨2984,0x6d4c3e010007583a0182070,5,0x5450da22c4c36d06ee⟩,
⟨2932,0x6f5f757b53d200bf01f20f207403981c20dc06d830416a08103e81cc0c0035,50,0xe1067b0b520e64320832e065615902d687240e340e701d10ba803b027e451f08e913542a885480a0c15902b1c5630ab6156a2ad02bc8b930f9e2f985d20669172e1dbc5ba048a05940a9837706ef0dc014a828a8acc092416183698567⟩,
⟨2932,0x37afbabda9e9005f80f907903981c20dc06d830416a08103e81cc0c0035,39,0x708347868003b00e601cd0a3e135428305638ac6156a2ad02bc871d0f9e1c685f3039c0a940e883b78b130d981b7c1520b7409140b2815306ee0dde1b802950515159812482c306d3⟩,
⟨2963,0x8683f01c008003e81f20f407483841b80db06503041780ba05c02280b4040,12,0xac60d3c5d0071a06740e681cb839c0ace0a903b786cc⟩,
⟨2963,0x6eaf6a621a0fc070036813407d03e41e80f207703a41c20dc06d83281820bc05d02d411408103a016806a032,23,0xbfc39206290af81f3c0bb8be6029e0e8c1ac837017262c4c36f829f0b0c1b4c4f58ab4009000d84740492⟩,
⟨2967,0x37afbab0f003841b80db064030414008103981c40c0058024810406a005,18,0x23c04ed010e1f3c0058be6029e0e8c1ac8370112a232824603080b0c012001d028f⟩,
⟨2932,0x37afbabda9ea734dba4017e09941f20f207303841b80db06082d4102073,51,0xd3c38d033a07320e705cb87ea0ede2e803be04be17502e445ae0b93006c27cc5518a9114ce28344740ac8158e2b185580aaf155c2cd438c87130fd82dd056e08950914123018402ca054c1bb837786e00a54145456604920b0c1b4c2b38314⟩,
⟨2963,0xdebe9032ea1c00da04001fe0f406082f016c0b505902b81580a004c01d80c205802000d4064008,23,0x1fc14381b1124029e43f38b1c03cc24a415382d002ee2e34314869907200a741cc8397107c22705a606d3⟩,
⟨2967,0xd2065d42300b605702600b00350170080010005,9,0x7f00840a1c4900a79163807984948b4c⟩,
⟨2963,0xdebeeaf6a7a40cba88804340f907903ac1d00dc06082d412408103b018406a032,50,0x40828704e629e45c68ba905a00a081538b97049a2e4c332028f00741dbc20209f305fe1c685640724097c2ac05c88b5c166a1c6438987ec17cc13cc27a0ba81522283441f089c058e0b2416505860ace0e705ca09eb009000d847402a6⟩,
⟨2967,0x69032ea11807582d813005801a8080010005,14,0x3f8042050e248053c8b1c17522ea816802a7172e0b1c1648b4c⟩,
⟨2976,0xff04001fe0f9075830416e07e,5,0x57b0e481c7437706ef⟩,
⟨2967,0xd2065d42300f907583641920b601a8080010005,3,0x2e5c33204be⟩,
⟨2967,0x1bd7d2008683f01c008003fc1f20eb07403701b60c105b02d41600a103e81cc080035,49,0x920163819645ef092903840b4815381d805a028f45c687330d1a0e401cd032e0ac215885cb824d107c225444e048a091a0c2016382c905941bbc3700af015fe05200a60b4c0da6159c4d4876f0074101038d039c006c23a01530492⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def a12 : List (Nat × Nat) := [(2887,0x6f5f757b53d4e69b748031017e03e41ba0db06082d4102073),(2908,0x10007e83e41d60e806e03601820b5),(2932,0x37afbabda9ea734dba4017e09941f20f207303841b80db06082d4102073),(2963,0xdebeeaf6a7a40cba88804340f907903ac1d00dc06082d412408103b018406a032),(2964,0x1babda983e41d60c105a82040c2041),(2966,0x6eaf6a631013203e41d60dc06d830416a081),(2967,0x1bd7d2008683f01c008003fc1f20eb07403701b60c105b02d41600a103e81cc080035),(2976,0xff04001fe0f9075830416e07e),(2984,0x6d4c3e010007583a0182070)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := Q7RupNew.carry 6 s11 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : Q7RupNew.checkCarry 6 s11 p12 a12 = true := by decide +kernel
def p13 : List Q7RupNew.Step := [
⟨2963,0xdebeeaf6a7a4010d03e41e40e806e036c1820b504081cc0c2035,50,0xe101d8147a1ccc2b206990d000cb81cc0397172e2e805078aa415922b205498a920da22ea05898be609e613dc3f60b35155e2b1c5c98ab413521228246830805941bbc3700af015fe0a980a40492029816183698567172814a828a8acc⟩,
⟨2963,0x6f5f757b53d2003e41e40e806e036c1820b504081cc0c2035,12,0xfd813cc59a8ba8155c2a405630b930a5414545660586⟩,
⟨2864,0x37afbabdbfed4f5efa9bd3683c816a081,51,0x2b185570ab4166a2e803f60be60e3413cc27a076f16261b3036f8b9307382e502780b7406282e585a38b3017a42d9c57286d6178c2e142520497090a127024a8b09091411fc5cf87b80a3a145c29505150a1a148456f0ad9159815305670586⟩,
⟨2887,0x68505862bb09a02d015807401e00e006a032,10,0x58e0b0a17542e681680afd04ac00281288153⟩,
⟨2932,0x684b2ea0eb,6,0x15382d003cc2ea416382c9⟩,
⟨2963,0xdd587f02000f9075830416a07c,6,0x2b987190e261fb036d06ef⟩,
⟨2964,0x3757b5310e04001f20eb06082d40da02d,7,0x1b7c5d40b1305b22e4c5570a90⟩,
⟨2966,0x1babce8651c5861f80e006d036414008003e41e80f207403041740b5058027412809204000f0068032,19,0x1f9c10a867917741a905f3070e0e480bfc188856415e01b4c1ce0ad806282c702b38680⟩,
⟨2980,0x674328e2c30a0030414209d04001fc08203c,6,0x3f382150cf22ee85780b1c⟩,
⟨2989,0x1bd7dd5e74328e2c30e004001fc0c105e02e016009d04001cc0c205d02080f0070030,9,0x248179608841c806a417482f9845b096c⟩,
⟨2990,0xce865d42800ff06082fc10006102080f0070030,5,0x20b0fce088434c8390⟩,
⟨2989,0x37afbabda9e9002000f906d830416a08003e81cc0da06102080f007002d,51,0x8443f38bba0d441a902bc8bae14f22e802bf0bad141e2b2454985450d001b7c3688926162607e816c83680aec22d84b2848c091c1b6837706ef16e82bc057f82a6029012480a606d304fe2c7049482a716980b2455a0ac6172814a828a8acc⟩,
⟨2966,0x3757b53ce80bf058614008003e41e40eb06d830416a08003e01b407803401900b402a005,49,0x610016c24805d1878d0d48010421c070e124c0b542b20b9617500bfc14f829d06220c404c409f315462a445068ac915902b1c5588ab0155e1c643898b930fd80b1c165049509242bc057f82a60da62c700bb80060ace27ac5630b94⟩,
⟨2966,0x37afbabda9e9006202fc08003e41e40db06082000e603c01c00d005a015,66,0x5b06180cf613ac21b0a69145626185648ac715262a443be05450ede1e2036f86d109e213c021c0b1309ae2eb416b02d906d015d85cb08b612ca123024703080db41bb83700a7416e802c0003004715fa2e685850b1c12520a9c16480a516322d305780aff029012480a602a604fe0e7056c0314058e14a828a8acc⟩,
⟨2966,0xdebeeaf6ffb53d7be9005f80f9079030410003c01c00d005a015,46,0x16c8b130fd81d005ac0b9612b02f480580006008e2bf45cd0b0a163824a415382c9014a2c645a60af015fe05202490b0909141ee028e85170a1a148456f0ad902980a9813f839c15b00c50163852a0a2a15305670acc⟩,
⟨2966,0x6f5f757b7fda9ebdf4dba4017e03c810003c01c00d005a015,77,0x9a8159606a432e8a95124015180df073c0eee167827887e016261fa820204be052a0a4014b035405160d7c5cb017712b0123024686da0ddc2d9c5c284a4092e121424e049508fe2e7c18a06d314e82dd0572805d15f2000457e8b9a16142c7049482a70592029458c8b4c15e02bfc0a40492161212283dc051d0a2e14342908ade15b20530153052a0a2a15305670acc⟩,
⟨2990,0x37afbabdbfed4c4c810007c036c1820b504001cc078038,24,0xf9c2cd45ce0aaf09662b1c27887e0152210105d4029505200a581aa028b06be25604b2848c091a14a828a8acc⟩,
⟨2989,0x6f5f757b53d200c405f826408003e41b60c105a82000e607001e00e005a014,53,0x3707b600e821b84040f1013c4278043809ae03505d682d606d00da42bb0b93155e28ac5638a910a8a1b7c3688b1312ca123024706da0ddc1b801ce0ad8008e2bf45cd0b0a163824a415382c9014a2c645a60af015fe0520249014c054c14a828a8acc⟩,
⟨2991,0x5f010007d03981c407802d,5,0x2d906d215d8246048e⟩,
⟨2994,0x62026408003f41f20eb06d830416a060,7,0x1f385ae077c0d981dbc27884f0⟩,
⟨2995,0x334597508c02600c205802080e0028005,4,0x36401fc01c8920⟩,
⟨2998,0x334597513204601f20d903080e0028005,8,0xede1f803320669176612f81ce0ad8⟩,
⟨2989,0xdebeeaf6ffb53d7be9005f8100079030410003c01c00d005a014,76,0x2ac197433d86a40fc01c3817f876f06200c4836602a4053e158c2b08bb613e626645518a0d13d62b205638ac615602abc5570bb20e321c4c5c987ec175e2eb42b38bae107c259418402ca17a4125418a06d314e82dd057e8b9a16142c7049482a70592029458c8b4c15e02bfc0a40492161212283dc051d0a2e14342908ade15b20530153052a0a2a15305670acc⟩,
⟨3001,0x6f5f757b7fda989902020c104001cc07802d,15,0xa40202028b0fc00d7c39e074016262ebc3f60b5812b02594246048d⟩,
⟨2966,0x37afbabdbfed4f5efa6dd200bf01e408001e00e006802d,7,0x2eb45cb0bb906282b942a60ace⟩,
⟨2989,0xdebeeaf6a62fc13204001f80f906082000e603c0168050010005,30,0x3b787e00ee41e2021b8a2b158e2a445d403db0dbe00dc589843801a8135c5d782d606d22e703f609650918123836d06e00a5414545660047⟩,
⟨3002,0xfc04001f20f406482e0132078,3,0x158433206cc⟩,
⟨3006,0x1bab13204001fa0f9075830416a09904b02200f0018,14,0xd5065d0cd21f803b78bba154626905638aaf17261c642bb06d3⟩,
⟨2966,0x1bd7dd5edff6a7af7d36e9005f80f204000f006802d,68,0xede1f803320669035026945640a9217501b7c5898177175e2eb43f60bbe0b3a169c4900a7906be06d41450289012a2e585dc89650da629d05ba0ae507382b6018a005d15f2000457e8b9a16142c7049482a70592029458c8b4c15e02bfc0a40492161212283dc051d0a2e14342908ade15b20530153052a0a2a15305670acc⟩,
⟨2989,0xda989e43e017008003e41d60c104001b00c2030,8,0x5d60a3c206854b17501b303b78404⟩,
⟨3001,0x10007e83e41d60e106e03241820b5,3,0x2d703be06cc⟩,
⟨3006,0x5c01000710360184092030,4,0x5d60a3c206854b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def a13 : List (Nat × Nat) := [(2864,0x37afbabdbfed4f5efa9bd3683c816a081),(2887,0x68505862bb09a02d015807401e00e006a032),(2932,0x684b2ea0eb),(2963,0xdd587f02000f9075830416a07c),(2964,0x3757b5310e04001f20eb06082d40da02d),(2966,0x1bd7dd5edff6a7af7d36e9005f80f204000f006802d),(2980,0x674328e2c30a0030414209d04001fc08203c),(2989,0xda989e43e017008003e41d60c104001b00c2030),(2990,0x37afbabdbfed4c4c810007c036c1820b504001cc078038),(2991,0x5f010007d03981c407802d),(2994,0x62026408003f41f20eb06d830416a060),(2995,0x334597508c02600c205802080e0028005),(2998,0x334597513204601f20d903080e0028005),(3001,0x10007e83e41d60e106e03241820b5),(3002,0xfc04001f20f406482e0132078),(3006,0x5c01000710360184092030)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := Q7RupNew.carry 6 s12 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : Q7RupNew.checkCarry 6 s12 p13 a13 = true := by decide +kernel
def p14 : List Q7RupNew.Step := [
⟨2989,0x36a7a9cd368c404c81f00b804001fa0f907583701b60c105a82000d8030,9,0x6df17502c4c5df07ea17721f805d68bb2⟩,
⟨2966,0xdebeeaf6ffb53d7be9b74802fc079020006802d,67,0x2ea014a829605160d7c5d68a91158e2abc2b8868b16b024983f602ab03d80b4c1bc8b96163824a413f82a7128a2560246048d05921b683778bd216ce2e142520497090a127024a847f173e2d305728a7416e82bc057f82a602901248584848a0f70147428b850d0a422b7856c814c0a5414542a60ace15980e7056c0314⟩,
⟨2989,0xdebeeaf6ffb5313204001f00f206d830416a080,34,0x3e78b3217962b1825a8a9009e21f805d4040406dc0a541480296175c0d50145828906be25604b60ade0918123437706ef0a5414542a60ace1598125c1ce0ad8⟩,
⟨2990,0xdd585f81fc080039818407c01f,3,0x87c5e58be6⟩,
⟨2994,0xd20684c26c0b603980f8070026,4,0x4d029e42468308⟩,
⟨3001,0x7f82000ff07c83ac1820b7,2,0x5d0057e⟩,
⟨3009,0xdd5e7432ea3100bf03f81820a104e82000e603e,5,0xbae0fce13c033c867b⟩,
⟨3009,0x3757ac8d4de7406201fe0f007002fc10007c83c41d60db06082f01700b704e82000e603e,25,0x4ed0f2a1a282780bae0fce1a543520bc117801164274037e17962f985dc848d091c2bc057f82a6029012480a606d1⟩,
⟨3012,0xd20684c26c0b603980f807002f,3,0x9b05d90a79⟩,
⟨3009,0xdd5ed4f591a9bce80c403fc17e08003e41d00db06082dc16a080039810407a02f,32,0x124c07c45e08b9314d2283c5578ac9158e2a4c5488ba816260ba01bf0be6177212342470af015fe0a98295051515980520249014c0da62c701bc836e⟩,
⟨3018,0xdd585f81fc08003981c407c02f,5,0x2e806fc2f98246848e⟩,
⟨3009,0x6f5f757b53d646a6f4819d018809c42000f9074036c1820b504001cc07a02f,52,0x10000e449004be0b4e067c2b103360e481c745e50ba813f22a885480ac8158c2ad855a0bc10b5a2b745e2035704740db841f089c12d82dd0369839c00ba2be40008afd17342c2858e00a516322d305780aff029012480a602a60a5414545660567⟩,
⟨3027,0xce865d44e214008003fc1f20eb06082e016e08704000f8078030,18,0x11081b0036a1f9c49005a90b4e0cd84fc8ac8156c2ee4392071d0b5a2b741ce0b1c⟩,
⟨3012,0xd20684c26c0b6039810407c02f,3,0xa285e20a79⟩,
⟨3042,0xdebeeaf6a7ac8d4de9033a197513884001f20e806082d410e08003980f807802f,44,0xb1a113c22707850870110c5ce03690aec2e4c5578a30158e2b185488a9017802ea0589845909d00df85e50bcb17cc2f4c5e2089c116c25944b6048c091a123837706e016e814a828a8acc178c1b4c140839c⟩,
⟨3044,0x1babd2067432ea10007c83ac1820b8043810407e02f,16,0x13f20cd856405a9156c1c902d687e717402f9853c820e05c40b801c80b74⟩,
⟨3042,0x37afbabda9eb23537a40ce865d44e210007c830416a08704001cc07802f,17,0xb1317941b7c5e98be2116c25b01408bc417c81b4c1ce0b740a541454566089c⟩,
⟨2989,0x37afbabdbfed4f5efa9bd3684001e4034,81,0x92603e219ec5c986a4155c28305630ab417721c743f00bca0ede2c4c36606df05482f041bc8be217882f905d6889c12d82f483698ae507382b6018a07b90592017457c800115fa2e685850b1c17540b405cb0b3014e82dd05e30b850948125c242849c092a11fc5cf82c7014a2c645a606d615e02bfc0a40492161212283dc051d0a2e14342908ade15b20530153052a0a2a15305670acc⟩,
⟨2966,0x1bd7dd5edff6a7af7d4de9b41e4034,60,0x520101014587e006be1cf03a00b1317940b885f30b98175a1ee41680b9607382cc056c0a74062825604b6048c091a0b1c1648b7415e02bfc1530148092405305a60ae50dac2f185c284a4092e121424e04951612122823f8b9f0f70147428b852a0a2a14342908ade15b22b302a60ace⟩,
⟨2989,0x6f5f757b7fda9ebdf4dba40080833c18208003980f806a02f,82,0x5630a9012ea15042d205ad169016bc3ba059e00ba000449007ea15f22bf43f381be05200a585cd0bae06a80a2c1448b0a09e00d7c58e073c0da21d005c68baa16260b405e502a7113825b0246048d06100b1c16486da0ddc2f485b38b850948125c242849c092a11fc5cf8b74014a2c645a60af015fe05202490b0909141ee028e85170a1a148456f0ad9159c0530153052a0a2a2b305cc0958⟩,
⟨2989,0x1bd7dd5edff6a7af7d4de9b748010104001cc07c035,61,0x4b106a80a24278035f0e781d005898b9c175e0b4816807b9175a2f0022c837e0fd82f2c5f30b58173025604b2896c0918123424702c705922f485780aff054c0520249014c16982b945e30b850948125c242849c092a2c24245047f173e1ee028e85170a541454286852115bc2b645660ace⟩,
⟨3009,0x36ffb53d4e69b42f010007c037819e0c104382000e604e,21,0xa30089e2b182d7877415202c4c3f50ba8052a0a4014b028b06be123024686ee0dc014a828a8acc⟩,
⟨3044,0xe703c41d60de067832410e04e,5,0x44f0b5e1dd037706e0⟩,
⟨3048,0x7381d60de068033c10e04e,5,0x58d089e113837706e0⟩,
⟨3049,0x1babda9ea734da2fc0a604001f20cf060821c0e607003781980be04e01700b4014005,39,0x110c0590b93016201283f5071000801f8021c07950f0a11e05f4076f17c802905578a3011982b1c5630ac115222a4049d05450dbe1b441aa8b1309141b6837706e00a54145456604e8⟩,
⟨2868,0x37afbabce8651c6202fc07f03e81b60d1067832818208704001cc0e204901f00d405a005,47,0x1a5459a071a0cd816981ce09260fce04c0126812c175c1dbc03d8a6f09e01dc031107840f1a248021c07ec17bc0b5416c80d405560bac147803a105422544a2848a15e00520249014c16142c702740bcb12d8152c1400478⟩,
⟨2868,0x6f5f757a9cd36e7406202fc08003f81f20eb06d834419e0c104382000e607101f00d405a005,46,0x5630aae14602e4c22602d2022602c003d071000700b5402007e014de10e03b9861f0b5e1dc03f50404166811e041502c70ddc1bbc3700aff054c0520249014c16142c7012b04e808b22f2c1bf048d091c25b05f30280⟩,
⟨3050,0xdd5ea734db9a2cba87f039013408003e41d60d0067830410e07302400d405a005,14,0x1690b9317bc1c4049007e00cc81df020085af0b3c1b303f50404⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def a14 : List (Nat × Nat) := [(2868,0x6f5f757a9cd36e7406202fc08003f81f20eb06d834419e0c104382000e607101f00d405a005),(2966,0x1bd7dd5edff6a7af7d4de9b41e4034),(2989,0x1bd7dd5edff6a7af7d4de9b748010104001cc07c035),(2990,0xdd585f81fc080039818407c01f),(2994,0xd20684c26c0b603980f8070026),(3001,0x7f82000ff07c83ac1820b7),(3009,0x36ffb53d4e69b42f010007c037819e0c104382000e604e),(3012,0xd20684c26c0b6039810407c02f),(3018,0xdd585f81fc08003981c407c02f),(3027,0xce865d44e214008003fc1f20eb06082e016e08704000f8078030),(3042,0x37afbabda9eb23537a40ce865d44e210007c830416a08704001cc07802f),(3044,0xe703c41d60de067832410e04e),(3048,0x7381d60de068033c10e04e),(3049,0x1babda9ea734da2fc0a604001f20cf060821c0e607003781980be04e01700b4014005),(3050,0xdd5ea734db9a2cba87f039013408003e41d60d0067830410e07302400d405a005)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := Q7RupNew.carry 6 s13 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : Q7RupNew.checkCarry 6 s13 p14 a14 = true := by decide +kernel
def p15 : List Q7RupNew.Step := [
⟨3051,0x1babda9e85058621c09a04001f20c103981b406a02d,18,0x1ce028815b02d1c3880b940556123018402c7014a2c645780aff054c14a828a8acc⟩,
⟨2868,0xdebeeaf6ffb53d7bea6f4dba1408003f818208003980f806a02e,81,0x4ed0c301e30537843809e004e42038bbe05d62fac1478bea155c299850f0ac614602fa059a02800a962fa45e08bc008b213a01bf0bcb17cc225446b894512b025b0246848e17a42d9c5e30b850948125c242849c092a11fc5cf82d00f720b1c02e8af900022bf45cd0b0a163824a416480a516322bc057f814809242c2424507b80a3a145c286852115bc2b64567014c054c14a828a8acc⟩,
⟨3006,0x37afbabda9e8506202fc10e04001f20de06d8304100073038812406a02e,34,0x27686180f1829bc21c04f00272101c23c0bbe05d62fac5330895128a2c2858e09290a960a0016807b915e02bfc15301480924053016482c70a541454566028f⟩,
⟨3006,0xdebeeaf6a7a401880bf02000ff07c836c19e0c104001cc0e2066027012406a02e,60,0xb80fe445f80850ee02b08005843812762e4016a82ab05b60a1c17582ec14f211e05dc8be8156828c05630bbe051e00e844a88ca128a12143770b7400ba2be40008afd17342c2858e0929014a2c642bf079a0a960a0016807b916982bc057f82a6029012480a602c9058e14a828a8acc⟩,
⟨3049,0xd20674058627810d05002000ff07c83ac1bc0cf064830410004e01f00d406002d,33,0x22105a204b41ce02870fce29bc38d0a790b48187c5dc844c17d02ad051806ee0dc02dd02d7805d15f2000457e8b9a16142c700528b1916982bc057f82a6⟩,
⟨3006,0x37afbabda9ea734dba401880bf02000ff07c836c19e0c104001cc0e206602700f806a02e,47,0xb485c980b00e2001003f004380ee61dc05f50beb155c28785630be90fd410105df0280112a22d812b02d00f720b1c02e8af900022bf45cd0b0a163824a416480a516322d305780aff029012480a602a60a541454566079a⟩,
⟨3006,0x37afbabdbfed4f5efa9bd36e90010007302700f806a02e,81,0x22102600b44099039c050e29bc278071a14f218983ca876f17722fa05f20ab414602b1854805450dbe1b445898bbe17821e685e008b612b01b683770bd216ce2dd016807b9058e017457c800115fa2e685850b1c12520b240528b1915e02bfc0a4049202980a9859a0bad15ca2f185c284a4092e121424e04951612122823f8b9f0f70147428b852a0a2a14342908ade15b22b305670b4c⟩,
⟨2967,0x6f5f757a40ce8088843c21a0e004001fe0f907583a01b60c105f82c014c08003980d405a017,45,0xb9709ae0ea85ce01a605a415d81910b931300271c2ce8920030c1f9c34c8965058e145c12b005d15f2000457e8b9a16142c700528b1916981b5055789a5154829e45dc8ab416e82bc057f82a6029012480a6019f⟩,
⟨2967,0xdebeeaf6a7a40ce804001fe0f906d830410007303800f806a02d,69,0x221049a0e6835202d206502e4c4c009c70b3a24800c307e70d4415e45cb826e04e405f4134028714f22ee45078aaf15682b245640ac7158c2a4c5490a9115202ea036f86d4113822d82468308058e145c37706ef16e8095802e8af900022bf45cd0b0a1638029458c8b4c15e02bfc0a4049202980a982950515159815f83688b13⟩,
⟨2967,0x1bd7dd5edff6a7a6dd2067402000ff06d830410007303800f806a02d,76,0x4420b44126839a0d480ca04c00a0f138e2b245640ac70b3c2a4c5490a910e3a16b436a87ea17502ec81480296050a09c4145828906be2e5c3688b13113822d84ac048c091a0b1c5b38b850948125c242849c092a11fc5cf87b80a3a145c286852115bc2b645670b7404ac017457c800115fa2e685850b1c014a2c645a60af015fe0520249014c054c14a828a8acc⟩,
⟨3049,0x36fe17807c02000e6071,5,0x29505160d7c246048d⟩,
⟨3050,0x6f5f757a9cd36e90334597508003fc1f20eb06081cc0e206901f00d405a005,27,0xb485c98bde0e2024803f006640ef815885570aa2158c2ad05dc87240fd410105d9028f052c0a30138889511382dd02b386d4⟩,
⟨3052,0x5c010007103601a009e030,4,0x8a60bb8175854b⟩,
⟨2868,0x1bd7dd5edff6a7af7d4de9b748008003980f806a02e,84,0x134806985638659155e24985c9804402ee2d205a38b90050e29e45dc859d156824805630bde17d60b641558bec17d41b505f48280172e2ef859a005d00022be457e8b9a16140b4058e07b91252225444e094512b0123018402c705922d9c5ba00a516322d305780aff029012480a602a615ca2f185c284a4092e121424e04951612122823f8b9f0f70147428b852a0a2a14342908ade15b22b305670bad⟩,
⟨2967,0x1bd7ce865d42000ff07c83ac1820b704382000e603e01e00d4060005,24,0x50e053c19b0b570b4e16741da892017a62f7844a88b609180c2058e06d5009016b438e872413f22b2055b0bb9⟩,
⟨3006,0x36c1b207b03c817c0ba05c02dc14c09201e80e406a032,4,0x6700bf81438315⟩,
⟨3027,0x19a2cba87e036c1b208c04001f20f607902f81740b805b824810e03d01b00d4064005,15,0x1f801c84be1240158c0b885a7033e0cac17f03360670159c5df05ad⟩,
⟨3006,0xdebe68b2ea1f80e006d836410007c83d81e40c105f02e816e09204381d807c03d01a80c805e005,20,0xac80cac15206410734067c38803b502f209b056b8add17a62ef81bc883e11381b542d68567⟩,
⟨2967,0x1bd7ce804001fe0f907903ac1820b7049021c10007301f00d405e005,34,0x5ab8b900b4e1674140828312402e5c5ef0bbe13f227b05510a0c15902b1c5630ab6156a2ad05dc87240e3a2254246830805942bc057f82a60290053058e06d5⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def a15 : List (Nat × Nat) := [(2868,0x1bd7dd5edff6a7af7d4de9b748008003980f806a02e),(2967,0x1bd7ce804001fe0f907903ac1820b7049021c10007301f00d405e005),(3049,0x36fe17807c02000e6071),(3052,0x5c010007103601a009e030)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := Q7RupNew.carry 6 s14 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : Q7RupNew.checkCarry 6 s14 p15 a15 = true := by decide +kernel
def p16 : List Q7RupNew.Step := [
⟨2967,0xdebeeaf6a7ac8d4de9b73a010007c83c81820b7049021c10007301f00d405e005,42,0x3d003d14de10e001d06260f0a11e03f50be817c828c05630a9017502f0036f82af02100b9458984e806fc2f285e58be6172e20a84b6048d091c2bfc153052a0a2a2b300a4014c16ce2f185850b1c⟩,
⟨3006,0xdebeeaf6ffb53d646a6f4da10007f03e018208704001cc07c02f,12,0x17822f0017284e806fc2f2c5f3095812d812342470b67⟩,
⟨2868,0x37afbabdbfed4f5efa9bd3683c810003e,99,0xc643f60221166a09343d786a407342cc838e8bbe065026005078aaf138e2b245640ac7158c16785498a9215222a403f50ba80da20a4014b028516260a2c1448be906be2e5c2d6805d0090000457c8afd17342c2836a8b1c171a2ea816802a716682eb444e08b612b012302468308058e0b2437706ef16ce029458c8b4c15e02bfc0a4049202980a9857286d6178c2e142520497090a127024a8b09091411fc5cf87b80a3a145c29505150a1a148456f0ad9159815305670b96⟩,
⟨2864,0x1bd7dd5edff6a7af7d4de9b41e4081,46,0x5a3835906e00e7056c0710166022542460308058e029458c8b4c15e02bfc0a4049202980a9857286d6178c2e142520497090a127024a8b09091411fc5cf87b80a3a145c29505150a1a148456f0ad9159815305670b96⟩,
⟨2957,0x6eac6202fc13888884341fc0be04001fe0f807903c41d60e8073036c1b00c906082f816a0800398120078035,34,0x200858f0ee40cd021c03270884271c5ce07ec0b5a2b742780b350aae1f3c3d7857b166415f824686ee0dde125c36986d113ee2a7055a0a200b3c23a01530492⟩,
⟨2957,0xdd5ed4f48031017e05f02000f807903a01cc0db06c03241820b504001cc0e004802080fc078035,41,0x3360b5216b43f38a7912520cf410a82e20ab62f985c68aaf11d02a704fb8ac8158e2b185490a9115202ea024682c9092e2dd05780aff054c0520249014c0a5414545660b4c07201b4c1da8b13⟩,
⟨2957,0xdebeeaf6ffb53d7be9b74802fc07c03c810004101f80f0070035,85,0xac713602a440f285410cd824983b907e7163810e049481fa0884135c10a82e209e02e703f60be60e780ecc1d58b5817302e340bb87ea029e1b4425f0290052c096c589835405162fa41af895812ca123416486da0ddc2f485b38b850948125c242849c092a11fc5cf8ae5168e029458c8af015fe0a985a6014809242c2424507b80a3a145c286852115bc2b640a602c70a5414545660308091815305670895⟩,
⟨2967,0x37afbabdbfed4f42997508083e4182080039810407e03c,17,0x2d00f722ebc1710b130fd82f983a00b58173025604b282c7059214a828a8acc⟩,
⟨2980,0xdebeeaf6a7a4008003e41b60c104001fc0e604101f80f0070035,62,0xf287af1360082056389b513482b180d30b940cd82e90340059d0b5202c0490092600ba00185ef0b36000205dc57c8afd029e2e6812b0b0a05a01f9c58e0a790f7224a419e821505c422d81648b7407201b4c5a380a516322bc057f82a616980520249014c058e14a828a8acc0610123044a82f5⟩,
⟨2964,0xdebeeaf6a7a4008003e41b60c103f01cc08203f01e00e006a02e,44,0xfce08443510a790af22ee455a0ac6172802c00030afd029e2e6812b0b0a05a02c703dc892905921bb83778b7407202d1c0528b1915e02bfc1530b4c029012480a602c70a54145456603080918225417a8be6⟩,
⟨2957,0x6f5f757b7fda9ebdf537a6d0790104078038,59,0x2b1c4748ab517c42e805d50a7905a00b801538b9417cc2e905cb8b8d076a2dd05728bc6170a129024b84850938125423f8b9f16682cc05a38b96014a2c645780aff054c2d3036b014809242c2424507b80a3a145c286852115bc2b640a602c70a5414545660308091815305670895⟩,
⟨2964,0xdebe9034279751618aec2000c105601cc08003f01e00e006a02f,29,0xa7902f6169c0cf8b570b3a248002e8b9017bc000457c8afd17342c2858e0baa05a009cc153889c091a0e403698b4716980c202460895⟩,
⟨2903,0x1bd7d20684f2ea2c315d84001f20c105702b00e604001f80f0070035,39,0x6a433209a50ede2b2038d0a0e0b4e0e645ab86800cb21674493092000ba01105ef000102ee2be457e814f1734095858502d016381ee44948b9407201b4c5a38b4c0610123044a839c⟩,
⟨2903,0x6f5f757b7fda9ebdf4800f906082000e604001f80f0070035,55,0xa3c176040408d60ce826c02e1055c0ac43dc82d0175e13c05898b9c0fd82f9839e874016b02e605ab894512b025944b6048d091c0b1c1648bd216e8029458c8b4c15e02bfc0a40492161212283dc051d0a2e14342908ade15b22b380a602a60a541454566039c⟩,
⟨2964,0x6f5f757b7fda9ebdf4282fc08083a01920c105a82000e607002000fc078037,53,0xa1115960e5854a86790d0015044930772163810e03f3892903f4110810902e109e02e703f60be60e782d605cc095812ca0b2436d06ee17a42bc057f82a602901248584848a0f70147428b852a0a2a14342908ade15b22b30567014c07201b4c3688b13⟩,
⟨2887,0x37afbabdbfed4f5efa9bd3683c8078038,76,0x6500a6c1cd059e0b5a283c4740acb15922b1854a8a9315202ea05ca033a0e341fa820206d105200a58589828b17d20d7c5ab839c171a1b4c5a3889512b012302468308058e2d9c0528b1916982bc057f8148092405301530ae50dac2f185c284a4092e121424e04951612122823f8b9f0f70147428b852a0a2a14342908ade15b22b302a60ace172c0e4059a0b30⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def a16 : List (Nat × Nat) := [(2864,0x1bd7dd5edff6a7af7d4de9b41e4081),(2868,0x37afbabdbfed4f5efa9bd3683c810003e),(2887,0x37afbabdbfed4f5efa9bd3683c8078038)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := Q7RupNew.carry 6 s15 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : Q7RupNew.checkCarry 6 s15 p16 a16 = true := by decide +kernel
def p17 : List Q7RupNew.Step := [
⟨2903,0x1b5308003ac1d00c906082f81700b704901c0080035,20,0x6500a6c1cd059e0b5a283c4740acb15922b1854a8a9315201b445d40b13054c1c4056c039c⟩,
⟨2957,0xdebeeaf591a9bd0a65d462010007c836c1920c105e82e016a0ae05602000f007303881a009203f01e00d4060018,30,0x53404ee0cba1e645640bc009e02a9020481fa0cc82ee8176092612400ac458e07b917540b4026b8baf17381fb03898680065c25144b2854b⟩,
⟨2964,0x6b23537a14cba8c402e010007c836c1920c105e02e015808003881a009204001f80c005e018,27,0x2b285080a6a07321a943c6065d0ef81e644900bc009e010e058e0409081a10f423c0baa05dc0bb016802b1054e2f181c8054b⟩,
⟨2903,0x1bd7dd5ed4f591a9bd0a0c402000f906d83241820b805b82000f0073034012408003f01e00d4060018,34,0x5520ac817742ac038c8b930fd82ebc49002d016381ee44948b94171a2d5c4a28965058e0b245780aff054c14a828a8acc029012480a603900e202b601ce06cc⟩,
⟨2887,0x1bd7dd5edff6a7af7d4de9b41e403c,69,0x2b10f720bb0168040d175e13c058987ec0e7a1d005ac0b570ede101019d0a7907380d7c0da028705100a241ad028c05062d1c4a2895812ca0b1c1648bd216e82bc057f82a6029012480a60b4c15ca1b585e30b850948125c242849c092a2c24245047f173e1ee028e85170a541454286852115bc2b64566054c159c2e5859a0b30⟩,
⟨2903,0xdebeeaf6ffb53d0a0b0c2020c103980fc07a035,41,0x74016260d7c1478290010200e857e840417340ce858502e104e60ab858e07b917540b4016907ec17cc2d605cc0958058e0b240528b1915e02bfc153052a0a2a2b3018a82630e202b601ce036e⟩,
⟨2904,0x1b5308003ac1d00c105f02f00e0040,11,0x2844565839a152a1b445d40b130da61c4056c039c⟩,
⟨2957,0x6f5f757a14cba87042000f9075830412406802480fc07a035,24,0x10209cc15707b905a00b4801d0b93006c2abc4740ac7158c283450602c705920a9818a82630e202b601ce036e⟩,
⟨2964,0x37afac8d4de8532ea31008003e41b60c906082f0158080038812408003f01c00c005e024,10,0x488081172809cc4a286d30e202b601ce028f⟩,
⟨2957,0x37afbabda9eb23537a141880b0c4f210007c83ac1b60c104000fc07a035,36,0x2720bac53782ab16140b4058e07b912522e5030e028607342e34147854b16b01b303b78404128a0b1c164849215e02bfc153039006f21b4c18a82630e202b601ce036e⟩,
⟨2964,0xcbc024812008a0090028012004,7,0x180538002715fa00d80a400a5⟩,
⟨2967,0x68533a20eb,6,0x16802a7175424a416382c9⟩,
⟨2968,0x1babce80b0c2000eb06d830417804001f80bc012005,28,0x156815e456306a214181f9c5f3039a041a0b8430e033a14de101001c003a0ddc1bbc5780aff054c0e40369871015b00e705850b1c⟩,
⟨2904,0x37afbabdbfed4f5efa9bd0a030410007301f80f406a02f,77,0x32b0c8215904fc8aa215902b1855b0ab40b522ee439207e717cc083417085ad06741c685c6829517d22d6014b0081173009cc157095817a42e142520497090a127024a847f173e0e401bc86d3062a098c3880ad807380db85ab805d15f2000457e8b9a16142c705cb80a516322bc057f814809242c2424507b80a3a145c286852115bc2b64567014c054c14a828a8acc⟩,
⟨1750,0xdebeeaf6ffb53d7bea6f4da0f2,79,0x2f8001c07e7124029bc33c86590c380e641cd0a0d158e2abc59a868b124c1fb00f582d205a01ee45ac0afd17342c2858e0b9716ae05c418a86d30e202b601ce036e06f22d1c1c80b3416602e5857280a516322d3036b083e058e0b245e90af015fe0a980a4049202982f185c284a4092e121424e04951612122823f8b9f0f70147428b852a0a2a14342a6052115bc2b645660ace⟩,
⟨2789,0x69b05860eb,10,0x5710b4c14f82d881650b3b16e82bc057f82a6⟩,
⟨1750,0x37afbabdbfed4f5ee0f2,20,0xdac2efc572814809242c24245014c0f70147428b852a0a2a14342a6052115bc2b645660ace⟩,
⟨2864,0x1af6d63836c0ac054,5,0xb840948127024b8495⟩,
⟨2868,0xdbf89902f00f804001cc070019,8,0x9e210100df01b906a80d7c246048d⟩,
⟨2869,0x13203e41b20d5,4,0xfc01dbc3dd0779⟩,
⟨2887,0x6eac3f810007a03ac17807c,4,0xae61fb036d06ef⟩,
⟨2789,0xda903ac1aa073,20,0x178e2c185b48ba2177e148428e8ae50a32145c245050d0a2612542520494090a0520248014c⟩,
⟨2903,0x3d01d80e807283101700b50580298110064,4,0x15960a6c28e06b8⟩,
⟨2904,0x6d43646073,7,0x1458290851d17ae2f682868513⟩,
⟨2957,0x69b33a202d,9,0x929059029f059d8b1b054e0aa85a60b62⟩,
⟨2966,0xd360b0c05a004,16,0x167629f00f302c30584029457e8b9a16142c705c682a7055402985780b99⟩,
⟨2968,0x6d4b64a073,7,0x145828e852117b82f642868513⟩,
⟨2980,0x4600700370100064028007,4,0xfa01a803081bf⟩,
⟨2984,0x1a9cd368520190071030816008c008,4,0x110103414787ea⟩,
⟨2989,0x3940ea06d033019608a,2,0x212842f⟩,
⟨3006,0x8802400e20500088038018008,2,0x9a807a⟩,
⟨3009,0xd0b66ec0e2031,6,0x16282d012540a001410bac⟩,
⟨3027,0x685b3760eb,6,0x153892a05a00b241638bac⟩,
⟨3040,0x6bdc1aa073,9,0x6d617842f305de0b981612125424b048a⟩,
⟨3042,0xd3769045b80af,5,0x2aa14fa0b4016402c5⟩,
⟨3042,0x34dd9bb,12,0x58c29f416802b0054e24a85f10bac169a2d8c5a60b39⟩,
⟨3040,0x6b241aa073,5,0xbc909482f802428494⟩,
⟨3044,0xd2d690f3760eb,8,0x5be0b4015802aa06720b2816482c7⟩,
⟨3050,0xdeb82180ce04600b0038010007,2,0x2f8071⟩,
⟨3051,0xc5862806b,5,0x5160a421474288850b⟩,
⟨2982,0x36fdb25,12,0xa10148428e85190a2e14a85f58bdc17b22f845de0ba6⟩,
⟨1750,0x6c975ee0f2,7,0x2e6036b054c159c2f085e60ba6⟩,
⟨2820,0xd936b8c1b40d6,5,0x48309482c1059c0ccc⟩,
⟨2820,0x35efae3,14,0x56c852115982f6c5d38b040a34126424c06d6159c2e985cf8ccc⟩,
⟨2872,0xd2d690f37606b,8,0x5be0b4016402c606720ae815902ac⟩,
⟨2983,0xda96c975ee064,4,0xa3a14605ee06d6⟩,
⟨3035,0xd926bdc60c0f3,5,0x4831612129024c8498⟩,
⟨3053,0x5c00e206c034019c0a002f,4,0x5d40b98141054b⟩,
⟨3054,0xa403200d0057028012402e008,3,0x2200cd819c⟩,
⟨3055,0x6df36460ea,7,0x2fac2950bd717b42f7c5dd8ba5⟩,
⟨3056,0xd926bdc60c073,5,0x497161212902450485⟩,
⟨3057,0x6b246440d5,3,0x15305f00496⟩,
⟨3055,0x36f9b23,9,0x5080a42147428c851717ae2f685f78bbb⟩,
⟨3058,0x6c8b592054,10,0x2418b060948125424a049c179e2f245cf0b88⟩,
⟨3059,0xd648c8860a0f2,6,0x5c28bf0173e153036b0bcf⟩,
⟨2983,0x364baf719103981c8064,6,0x56c852115981ee05d3851d⟩,
⟨2983,0x364baf719103a81cc0e4,7,0x2b305ec852a0a42142c2840ba7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def a17 : List (Nat × Nat) := [(1750,0x6c975ee0f2),(2789,0xda903ac1aa073),(2820,0x35efae3),(2864,0x1af6d63836c0ac054),(2868,0xdbf89902f00f804001cc070019),(2869,0x13203e41b20d5),(2872,0xd2d690f37606b),(2887,0x6eac3f810007a03ac17807c),(2903,0x3d01d80e807283101700b50580298110064),(2904,0x6d43646073),(2957,0x69b33a202d),(2964,0xcbc024812008a0090028012004),(2966,0xd360b0c05a004),(2967,0x68533a20eb),(2968,0x6d4b64a073),(2980,0x4600700370100064028007),(2982,0x36fdb25),(2983,0x364baf719103a81cc0e4),(2984,0x1a9cd368520190071030816008c008),(2989,0x3940ea06d033019608a),(3006,0x8802400e20500088038018008),(3009,0xd0b66ec0e2031),(3027,0x685b3760eb),(3035,0xd926bdc60c0f3),(3040,0x6b241aa073),(3042,0x34dd9bb),(3044,0xd2d690f3760eb),(3050,0xdeb82180ce04600b0038010007),(3051,0xc5862806b),(3053,0x5c00e206c034019c0a002f),(3054,0xa403200d0057028012402e008),(3055,0x36f9b23),(3056,0xd926bdc60c073),(3057,0x6b246440d5),(3058,0x6c8b592054),(3059,0xd648c8860a0f2)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := Q7RupNew.carry 6 s16 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : Q7RupNew.checkCarry 6 s16 p17 a17 = true := by decide +kernel
def p18 : List Q7RupNew.Step := [
⟨3035,0x6b24644305,9,0xb8517b62e7c5d385070a3414605f98bcf⟩,
⟨3059,0x1b7ed9183a81cc065,6,0x5f08bd70a5414842858508⟩,
⟨3060,0x1b7ed9183a81cc0e4,9,0x5110a5414845f08ba217b414745f98bbc⟩,
⟨3061,0xd3767441d602e,11,0xb4049602aa169a29f45b182c705920b285a60b97⟩,
⟨3062,0x9e0072035,4,0x6740e701438288⟩,
⟨3063,0x34dd9d105700e805c02c,8,0x58c29f41680b4c125824a45a68b63⟩,
⟨3063,0x1a6ece880e805c02c,7,0x2d305d50a7d05a00b201628bf7⟩,
⟨3064,0x1b7ed91eb2b3a20ea07303200e2069,11,0x2fdc15d02b2055814a85f08bd7080614841478293⟩,
⟨2957,0x34d99d1,12,0x56029f049482c6058a0b405d50b4c171a2d8859d8b1b⟩,
⟨3065,0x1978161802800c004,5,0xafe014a01740148036⟩,
⟨3066,0x1b5107501a007003501800b404c008,7,0x2f305e10be1010214a812b02ac⟩,
⟨2789,0xdd56df76460d5,10,0x5f0852a15ca2d6028a854c17782f945e60496⟩,
⟨3067,0x7203781980c804e00f003c014006,7,0x2088562805311fe042015f0113⟩,
⟨3068,0x4001f20f407403841bc0dc06c02800f0060,6,0x5640a68154813b82b086d4⟩,
⟨3069,0xdeb83e016a07903781a00ce05801c00d4060008,6,0x13203510102144813e0958⟩,
⟨3070,0xd916b1c0e6054,10,0x24a049c09482f345e38b06166012282428b9e⟩,
⟨3071,0x5c00e407103601a00cc064028013806002e,10,0x49d8ac205b623d829e8540057c0bac175054b⟩,
⟨3072,0xd3767440d602e,3,0x2fdc15d02ac⟩,
⟨3073,0x1b22d638358126054,9,0x48309482c185c20bcd093812482480b9e⟩,
⟨3074,0x1b22d638c141b40d6,6,0x24184a4160c2e105e68b9e⟩,
⟨3075,0xd916b1c1e6054,5,0xc020938126424c0496⟩,
⟨3076,0x1a16ce8822c05c02c,4,0x12580b4016102c1⟩,
⟨3073,0xd916b1c126054,2,0x6008491⟩,
⟨2789,0x6eab592054,6,0x24e0bdb15ca2f945f78bf2⟩,
⟨3035,0x6b24644054,3,0x12705ed8bf1⟩,
⟨3057,0x34b5a43cdd80e805c02c,5,0x2df05a00b201630339⟩,
⟨3077,0x329000b,5,0x5d15f000d80078005⟩,
⟨3078,0x652000c004,3,0x17457c0036⟩,
⟨2820,0xd3783200a8048,17,0x48309482c245e7049509282e7c24e0ba6170c2b385820bdb17122d9c2018b64⟩,
⟨3079,0xd0965d415c0ac,4,0x54e0b400f30ba9⟩,
⟨3080,0x1bd703881b00ce05001c00c0048008,6,0x13e008105d40a4c2a58945⟩,
⟨3081,0x6dfb64620a07501a80cc064,4,0x16b02f8447b052a⟩,
⟨3082,0x66932ee11807c83841b203801b807c028008,5,0x18600fc248433484be⟩,
⟨3083,0x66932ee118070830414203801b807c028008,5,0x7d030c248432e824d⟩,
⟨3084,0x8802400e205000f8044018008,4,0x1e201ec5df0135⟩,
⟨3081,0x6b1c2220ea03501980c8054,10,0x5ff0c0911e82b004120ac2104c2f305e1082a⟩,
⟨3085,0xdd584041c20c103881b00ce050,9,0x52217cc117c39f85860a9625145e10293⟩,
⟨3040,0x6b240e6054,9,0xbf0170a2f3c24e0be0173e2e985670bdb⟩,
⟨3056,0xd4165d407402e,5,0x1e605902cec3f48b4b⟩,
⟨3086,0x1b22d6383a81cc0e403501980c8054,3,0x93c6018bfe⟩,
⟨2025,0xd4165d415c03a,5,0xc07058c2cec3f48b4b⟩,
⟨3075,0xd916b1c644054,3,0x15306018bfe⟩,
⟨3087,0x1b52d9183cc0cc064,5,0xba20a42147428d0518⟩,
⟨3088,0xdd56c8c6360f2,6,0x5ac054c17c22f945e60bef⟩,
⟨2966,0x34d82c305702b005c004,7,0x1ee41680b4c172c2d885780b99⟩,
⟨3089,0x69bb2ea0ba05702b00d602e,6,0x5a607b914fa0b4015d02ac⟩,
⟨3091,0xda86c8c0cc064,5,0x5160a4214745eb8bda⟩,
⟨2950,0x6c93596054,11,0x120c58484a4092a125024e0b86179c2e246660b9f⟩,
⟨3092,0x337597708e03841820a101e00ec02800c,9,0xab0390249c57b067b0d1e093464a8b0a⟩,
⟨3093,0x67c1dc0e606f036419e0ca064023810c046,10,0x1ef8758089828cc50d0ac9159026e04db845d⟩,
⟨2966,0x34d82c305d02b8158004,7,0xac05cb0a7c1676301c5780b99⟩,
⟨3094,0x33459750ce037016a0a004d026411801c,3,0x18b40f08926⟩,
⟨3095,0x1b24d648c141b40d6,6,0x24184a416122e145e78b9f⟩,
⟨2891,0x6a0b2ea02e,8,0x5a00b1415501e617e02ea459d8b4b⟩,
⟨2025,0x3505975,4,0xfd20acc1580b4b⟩,
⟨2891,0x1baad9183c81cc0e4,11,0x2e8828e85210a1a2b642a60bbc17ca30405e60bef⟩,
⟨1750,0x1ac918283c81b40d6,3,0x1b5860b8bcf⟩,
⟨2782,0x364a0f2,14,0x3dc051d0a42145c56f052a15982e6028a85130a1a15305670ba6⟩,
⟨2968,0x69b32ea0eb,12,0xf720b4015802aa169829f05b102c705920b2859d8b74⟩,
⟨3056,0x3649ac718283681ac073,5,0xb84161212902450485⟩,
⟨3096,0x13c09c007e017,3,0x66438d033a⟩,
⟨3098,0xdd56b1c126054,11,0x2f942a60bef17e0300424884920938124056f0479⟩,
⟨3088,0xdd56c8c1e40ea,6,0x28a854c0a542f946080bef⟩,
⟨3099,0x3645a8318283681ac073,5,0xb68160c12902450485⟩,
⟨3100,0x67441d409303301900a802e,20,0x159c2f842a60c1317e030045b4852a177e30005c68b6416ce1b5824e04900924124456f0479⟩,
⟨3101,0x226073833c16e0b0057827c11c02e,4,0x13ae1a4437e86c3⟩,
⟨3102,0x7381ee0e706f033c19408e,4,0x8981db83db045d⟩,
⟨3103,0xd648c1c0b4054,9,0x49509382c245c28bc9173e2e985670bdb⟩,
⟨3104,0x652056e08a,3,0x29457c8c05⟩,
⟨3105,0xb08116006,4,0x1205200148000⟩,
⟨3106,0x3592013,13,0xbcf09382c2424b8494174c12905670c1f17b605240a5014b⟩,
⟨3107,0xe206c0340140070030017809001e008,7,0x251056282ea10d00420082854b⟩,
⟨3108,0x69bb3a206b,2,0x60002b2⟩,
⟨3109,0x28c06602b013808e006,2,0x2e03f9⟩,
⟨3061,0x69bb3a20eb,6,0x53e8b4c05602e5c5fa82ca⟩,
⟨3110,0xd7a6b1c0ac054,5,0x494093812905e68bc7⟩,
⟨3111,0x1b22d6381680ac054,4,0x16602c185cf0c26⟩,
⟨3112,0x37ae0c803881b00ce0500248110060008,7,0xfdc1750085128a23282a5828f⟩,
⟨3113,0xdd56b1c1d4093,10,0x5e384a4160c11f423d0c10183412442490479⟩,
⟨3114,0xa403200d00570280124088008,3,0xfcc0428087⟩,
⟨3115,0x93026804401a006,3,0xa001e8017⟩,
⟨1750,0x3592093,12,0x17922c24252047d08f4127036b04900922124856f0479⟩,
⟨3117,0x69bb3a200b,4,0x17ee02a005380a6⟩,
⟨2171,0x8080f403e01e00ec06401a,2,0x15d887b⟩,
⟨3118,0x1a6c161822c05e006,11,0x301c5780b3b16a829f002e82c30582009015802b3⟩,
⟨2815,0x328c006,4,0x48017457f8b54⟩,
⟨2900,0xd360b0c116006,14,0x1550a7c05a02cec3dc8c07185c0b0c16102c115e02bfc5a60b62⟩,
⟨3118,0x6d4358e073,3,0x2d605ff047f⟩,
⟨3119,0x29806b028013408800c,4,0x1640af015e8447⟩,
⟨3120,0x2e816c04081d40e406d035015008202c,7,0xe84167049a0a1814d029b0556⟩,
⟨3121,0x5300d805c026812808800c,2,0x598447⟩,
⟨3122,0x35921f808003d01d00b805b81f80f0054,8,0xac81c903f68bef17cc2f6c5f90ae5⟩,
⟨2900,0xd360b0c56e006,6,0x5cd0b0a18402c705aa0b8d⟩,
⟨3124,0x19e07f82dc14009f04d025811c01e,2,0x34b0203⟩,
⟨3126,0x6b243f010007a02e016e07e03c01c00c8054,11,0x2f6828e8b150db81b7c61907ed17de2fc85670bdb⟩,
⟨3127,0x35921f808003d01920b805b81f80f0054,6,0x3660c320fda2f6c5f78bf2⟩,
⟨3128,0x36fdb2307801c00d4064,7,0x147428b8bda0a542c542a38ba5⟩,
⟨3002,0x4001f20f406482e014009904b02200f0018,6,0x4d40acb03542a9c3320bba⟩,
⟨3129,0x6b24622057,11,0x127024a8bcf09822f482418b88174c2b385ed847a⟩,
⟨3130,0x5b80fc06f035019809c02e,2,0x16d8540⟩,
⟨732,0x5b80fc07003781a809c02e,2,0x16e0540⟩,
⟨3132,0xd916b1c622057,8,0x9382f3424a8bd0161a11e82418b7a⟩,
⟨3133,0x6c8358e057,8,0x93812545e68b05171411e82418b7a⟩,
⟨3134,0xcbb0240020005,10,0x2e8025184005206108a6e14de002457f8001⟩,
⟨3135,0x32e8005,10,0x2e8025184005206108af016ba002457f8001⟩,
⟨3136,0x9c028004101f00f0040009,4,0x76a088804a0095⟩,
⟨164,0x29406a02d013809600a,2,0x21780a4⟩,
⟨3137,0x2f008003c81d80b0009,4,0x6a6159c04a8096⟩,
⟨747,0x5c010007103601a00a0030,2,0x2a582eb⟩,
⟨3138,0x9c028008002080f8078009,4,0x5d20ed404a0095⟩,
⟨3139,0x6c23506057,7,0x127024a8bc815e6333423d0483⟩,
⟨1350,0x7c02000f107703b01a0070,3,0xa902a20546⟩,
⟨3141,0x2e016e04001f80de06c035019805c009,6,0x5f602dd1874150004a0096⟩,
⟨3142,0x2e008003881b80d8009,4,0x5dc152c04a0096⟩,
⟨2815,0x1946,3,0x457f8b99⟩,
⟨2969,0x13c0990102079,4,0x73c0e702788ad8⟩,
⟨3144,0x13403c819407803801a80c8048014,2,0x18f814f⟩,
⟨3145,0xd0965d405c02c,4,0x58a0b400f30ba9⟩,
⟨3146,0x1b2319184001ec0f407603401820b803c01c00d4064,11,0x2b205490aa40a84159036886df0fda30e05f78ace⟩,
⟨3147,0x2e008003881b80a0009,4,0x5d8152c04a0096⟩,
⟨3148,0x2f407e03e01ec0d4057,4,0x97e15b82418485⟩,
⟨3149,0x1a6ccba80e805c02c,9,0x7b905a00b201630b4c14f82d8859d8c49⟩,
⟨3150,0x4700b803c010007403400c,2,0x5781fb⟩,
⟨3152,0x1a5acdd81ac05c02c,6,0x16282d012542eb05a68b38⟩,
⟨3121,0x29806b030813408800c,5,0xc2f087630c415e82bc⟩,
⟨3051,0x6d3b64206b,3,0x2fac5ec0bd5⟩,
⟨3153,0xf804001e20ee0680324182070,3,0x150c36886d9⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def a18 : List (Nat × Nat) := [(164,0x29406a02d013809600a),(732,0x5b80fc07003781a809c02e),(747,0x5c010007103601a00a0030),(1350,0x7c02000f107703b01a0070),(1750,0x3592093),(2025,0x3505975),(2171,0x8080f403e01e00ec06401a),(2782,0x364a0f2),(2789,0x6eab592054),(2815,0x1946),(2820,0xd3783200a8048),(2891,0x1baad9183c81cc0e4),(2900,0xd360b0c56e006),(2950,0x6c93596054),(2957,0x34d99d1),(2966,0x34d82c305d02b8158004),(2968,0x69b32ea0eb),(2969,0x13c0990102079),(3002,0x4001f20f406482e014009904b02200f0018),(3035,0x6b24644054),(3040,0x6b240e6054),(3051,0x6d3b64206b),(3056,0x3649ac718283681ac073),(3057,0x34b5a43cdd80e805c02c),(3059,0x1b7ed9183a81cc065),(3060,0x1b7ed9183a81cc0e4),(3061,0x69bb3a20eb),(3062,0x9e0072035),(3063,0x1a6ece880e805c02c),(3064,0x1b7ed91eb2b3a20ea07303200e2069),(3065,0x1978161802800c004),(3066,0x1b5107501a007003501800b404c008),(3067,0x7203781980c804e00f003c014006),(3068,0x4001f20f407403841bc0dc06c02800f0060),(3069,0xdeb83e016a07903781a00ce05801c00d4060008),(3070,0xd916b1c0e6054),(3071,0x5c00e407103601a00cc064028013806002e),(3072,0xd3767440d602e),(3073,0xd916b1c126054),(3074,0x1b22d638c141b40d6),(3075,0xd916b1c644054),(3076,0x1a16ce8822c05c02c),(3077,0x329000b),(3078,0x652000c004),(3079,0xd0965d415c0ac),(3080,0x1bd703881b00ce05001c00c0048008),(3081,0x6b1c2220ea03501980c8054),(3082,0x66932ee11807c83841b203801b807c028008),(3083,0x66932ee118070830414203801b807c028008),(3084,0x8802400e205000f8044018008),(3085,0xdd584041c20c103881b00ce050),(3086,0x1b22d6383a81cc0e403501980c8054),(3087,0x1b52d9183cc0cc064),(3088,0xdd56c8c1e40ea),(3089,0x69bb2ea0ba05702b00d602e),(3091,0xda86c8c0cc064),(3092,0x337597708e03841820a101e00ec02800c),(3093,0x67c1dc0e606f036419e0ca064023810c046),(3094,0x33459750ce037016a0a004d026411801c),(3095,0x1b24d648c141b40d6),(3096,0x13c09c007e017),(3098,0xdd56b1c126054),(3099,0x3645a8318283681ac073),(3100,0x67441d409303301900a802e),(3101,0x226073833c16e0b0057827c11c02e),(3102,0x7381ee0e706f033c19408e),(3103,0xd648c1c0b4054),(3104,0x652056e08a),(3105,0xb08116006),(3106,0x3592013),(3107,0xe206c0340140070030017809001e008),(3108,0x69bb3a206b),(3109,0x28c06602b013808e006),(3110,0xd7a6b1c0ac054),(3111,0x1b22d6381680ac054),(3112,0x37ae0c803881b00ce0500248110060008),(3113,0xdd56b1c1d4093),(3114,0xa403200d00570280124088008),(3115,0x93026804401a006),(3117,0x69bb3a200b),(3118,0x6d4358e073),(3119,0x29806b028013408800c),(3120,0x2e816c04081d40e406d035015008202c),(3121,0x29806b030813408800c),(3122,0x35921f808003d01d00b805b81f80f0054),(3124,0x19e07f82dc14009f04d025811c01e),(3126,0x6b243f010007a02e016e07e03c01c00c8054),(3127,0x35921f808003d01920b805b81f80f0054),(3128,0x36fdb2307801c00d4064),(3129,0x6b24622057),(3130,0x5b80fc06f035019809c02e),(3132,0xd916b1c622057),(3133,0x6c8358e057),(3134,0xcbb0240020005),(3135,0x32e8005),(3136,0x9c028004101f00f0040009),(3137,0x2f008003c81d80b0009),(3138,0x9c028008002080f8078009),(3139,0x6c23506057),(3141,0x2e016e04001f80de06c035019805c009),(3142,0x2e008003881b80d8009),(3144,0x13403c819407803801a80c8048014),(3145,0xd0965d405c02c),(3146,0x1b2319184001ec0f407603401820b803c01c00d4064),(3147,0x2e008003881b80a0009),(3148,0x2f407e03e01ec0d4057),(3149,0x1a6ccba80e805c02c),(3150,0x4700b803c010007403400c),(3152,0x1a5acdd81ac05c02c),(3153,0xf804001e20ee0680324182070)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := Q7RupNew.carry 6 s17 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : Q7RupNew.checkCarry 6 s17 p18 a18 = true := by decide +kernel
def p19 : List Q7RupNew.Step := [
⟨3154,0x68581820b101700b0020005,8,0x163824b058502d0187c1b3c366861c⟩,
⟨3155,0x36f9b2107801c00d4064,7,0x145c28e852a17b02c5c58a0bd4⟩,
⟨3156,0x4001e20ec06803241820be05e02e0140070,7,0x2b245078a930d48150836886d9⟩,
⟨3157,0x1b4ecba83ac0cc057,7,0x30f45b48bd5177e14845cc0519⟩,
⟨3158,0x47007802000e806802800c,2,0x5581fb⟩,
⟨3159,0x2b807c03001740ae01c,4,0x3be135c23d0483⟩,
⟨3160,0xdbe6d372ea0f003801a80cc057,4,0xa54315458b8b14⟩,
⟨2800,0x32e82c3,2,0x5780aff⟩,
⟨2671,0xcbb0b0c120010,2,0x5378aff⟩,
⟨2815,0x32ec2c3132044012004d0180080018005,2,0x5da8aff⟩,
⟨2997,0x342997507882c405c02c,4,0x5a01ee436706d0⟩,
⟨3161,0x2f008003c81d00ae009,6,0x24103520516025404b0567⟩,
⟨3162,0xce865d41b00be05c0280134096047022003c018,8,0x158c268c4da81aa040624803f38b1c⟩,
⟨3163,0x2e807c03c01d40c8057,4,0x934155823d0485⟩,
⟨3164,0xd0a674405c02c,4,0x5a00b145d50929⟩,
⟨3165,0x3fc1fa08003fc1f80f607702f817407e,7,0x1ec42b4056e0f6e1bbc2bd8578⟩,
⟨3146,0x1ac908003d81e80ec068030417007803801a80c8054,3,0x31285ed8bf2⟩,
⟨3166,0xd0b66ec05c02c,4,0x5a00b145d6092a⟩,
⟨3167,0xb801f40e2067028013c082009,3,0x312c22d03a2⟩,
⟨3168,0x3755b7bd6383e00f0054,4,0x18062fbc2b28a81⟩,
⟨3169,0x3591a6d0688244098048,6,0x30f04380fd42f185b38bbf⟩,
⟨3170,0x7083241700b0050026412c0910470220030010,7,0x2b204c989a5024606a83100663⟩,
⟨3171,0x36fdb2307801c00d4066,7,0x1464290852a17ae151c58a8ba5⟩,
⟨3172,0x21a07b02f81700b704b0248114036,4,0xb5a0cd847409f7⟩,
⟨3173,0x2e807c03c01d40da057,2,0x62d850c⟩,
⟨3174,0x36fdac719103a81cc057,6,0x5fa05181806153023d0485⟩,
⟨3175,0x6eab4dd9d107c01e00d4057,10,0x5ee8bd418c030f45b4852a177e2fd45c6847a⟩,
⟨3176,0xd6483e00f0054,4,0xfda2fbc5ed8bf2⟩,
⟨3177,0xdb03fc1ce0be05c02dc164096,3,0x190439186c3⟩,
⟨3174,0x1b7ed638c881d4057,4,0xa3431982a60485⟩,
⟨3178,0x1a6ecba8bc417e0b705700e805c01e,8,0xd2829fc3f38b3b125207985a60bb8⟩,
⟨3178,0xd3765d45e20bf05b80e805c01e,7,0x2c6c59d87e714fe1a441640c6a⟩,
⟨3180,0x36fdb2307801b40ca02d,4,0x18c60b5c28402ac⟩,
⟨3181,0x36fdb230f804001c20c905801b40ca02d,6,0x2a107770db231b016b8536⟩,
⟨3183,0x5e00fa07902b810406a009,3,0x31641d20321⟩,
⟨3184,0x34280c105880b8020005,6,0x58e0b0a125230f8367861c⟩,
⟨3185,0x7f83a019e0be05c02dc1600af052023811002e,5,0xac8138e275837f86b9⟩,
⟨3187,0x34b59bb06082c405c02c,4,0x5be0b4036786cd⟩,
⟨3188,0x8003a01820be05b82d41600ad0500248114088,11,0x16b44e388e815902b185070a0c0d481bc42e186d5⟩,
⟨3189,0x13403e81d007603801b80d4048014,3,0xd800a78301⟩,
⟨3190,0x8500f404101d80dc06a01a,5,0x87f062e0cec15d8301⟩,
⟨3191,0x34280b101700b0020005,9,0x2d00f72186830d8c3e16142c7062e0c3f⟩,
⟨3174,0x36fbac707c03a80f0057,3,0x31983f6835f⟩,
⟨3192,0x10e03a01700b5058029814009904b022006a018,4,0x64406984e289a3⟩,
⟨3193,0x1a6ece88bc407402e,7,0x24a41640b4c14fe2ee059d8b1b⟩,
⟨3194,0x1b7dd6383e00f0057,5,0x54c0a0e1fb46330485⟩,
⟨3157,0x375597507c03ac0f0057,14,0x28e850817b0315461e8af516d215945df854c1730141c28b8485⟩,
⟨173,0x4700b803c00e806802800c,2,0x5681fb⟩,
⟨3195,0x4001e20ec074034014009104702200e0010,6,0x56509951528048c2a1061d⟩,
⟨3193,0xd3767445e203a,10,0x1680baa058c0a9c5a60a7f18f22ee059d8b1b⟩,
⟨3196,0x7403601a00c906202e014009904b0220090018,5,0xac91442269820001aa⟩,
⟨3193,0x69bb3a22f1,6,0x62e02b005542d3063c8bb8⟩,
⟨3197,0xcbb0124014009,7,0x2e6c052805d005200d8031003a⟩,
⟨3199,0x9002800c004,4,0x4e00a40140036⟩,
⟨3201,0xd0a65d411603b,6,0x3dc82d005840b0415502b0⟩,
⟨3202,0x6401a00af0488238118088,3,0x48430d8140⟩,
⟨3203,0x1b24d648c441b40d4,6,0x23e849c09822f3c5c40bd2⟩,
⟨3204,0x9e01720b5,4,0xe761c6836986d2⟩,
⟨955,0x1c406a03301900c5,2,0x1dd83db⟩,
⟨3205,0x33459750cc0360170096044010404201d,4,0x35424800d7024d⟩,
⟨3206,0x19d0cba86781bc0a004d025811c01e,2,0x10207e7⟩,
⟨3207,0x34d997501e80d405c01d,3,0x31340f681eb⟩,
⟨3208,0x8e02700b603c010007402800c,3,0x75405700ab⟩,
⟨3209,0xd3665d45e20af,7,0x312459d82aa176e29f815982c8⟩,
⟨518,0x6781bc0be050027c12c08e,2,0x1030220⟩,
⟨3210,0x19a2cba86601b00b80500258110018,2,0xd50920⟩,
⟨3211,0x19760c803401600a00470220020005,2,0x918c3e⟩,
⟨3212,0x3300b80500264126088,4,0x34c06fc2cb0597⟩,
⟨3213,0x3b00f80700364130093,4,0x95c12f82480491⟩,
⟨3214,0x7b81fc0ef075039819c0ae,2,0x29c0540⟩,
⟨3215,0x31c0ce057024c12008f,4,0x1da044c0128000⟩,
⟨3216,0x3180cc056024011a08a,2,0x5c00df⟩,
⟨3217,0x3380bc050027412608c,4,0x3c007ec2cb0598⟩,
⟨3218,0x32e808a,5,0xa515fa301461f8b5d⟩,
⟨3073,0x6c8b58e093,8,0x178e2c18252047d08f430042488492⟩,
⟨3219,0x1bd707201f40e8068032815409a024,3,0x94822283d3⟩,
⟨3220,0x69b32ea00b,4,0x189a02a005380a6⟩,
⟨3222,0xcbb0240114010,5,0xa515fa30145370c3e⟩,
⟨3224,0xcd165d43380dc050024c11801c,4,0x3c224982cb0598⟩,
⟨3225,0x334597508c02600b003801a808003a008,3,0x57403f8920⟩,
⟨3226,0x1b2204980e805c02c,6,0x5df8c4d16d232486008000⟩,
⟨3227,0x11804901840aa038010007403200a,10,0x138029006c018401c807f02bc06e80a481bf⟩,
⟨2800,0x32e8092,6,0x98148180c2bc061f8b5d⟩,
⟨2909,0xc8048014009,3,0x31fc0308039⟩,
⟨3135,0x34dd97504580e805c02c,7,0x2d3053e87b905a00b0c16102c1⟩,
⟨3228,0x3220d8068032418c096047021c090006,9,0x401054428804ba8ac8158c264c4c8859e⟩,
⟨3229,0x32ec110048022806002000e8038010005,3,0xec03c0c96⟩,
⟨3230,0x32ec110048022808202000e8038010005,3,0x4d064e8c96⟩,
⟨3231,0x6f5c08802d00e8050010005,3,0xdc01f0047⟩,
⟨3232,0x7202b015006c03300e806c02e005,14,0xe4805711ce20c85620ac1111a22280a280010012067c18481d0⟩,
⟨3233,0xdd585f01f808003d01b00b803c,2,0x3f60367⟩,
⟨3234,0x6c8358e054,3,0x309861e8b8a⟩,
⟨3235,0x6deb6420ea,5,0x52a17d62f7457a8bd4⟩,
⟨3236,0x3940ea06d033819608a,2,0x213042f⟩,
⟨3237,0x6b241f00d602d01640a8049,4,0x948104860f8c68⟩,
⟨3238,0x1b2307c03980f0072,7,0x2fd028385180a981fb45f7835f⟩,
⟨3239,0x3645a8318383cc0b4054,5,0xb68160c127024c8496⟩,
⟨2800,0x1974,3,0x5780c92⟩,
⟨2025,0x1a82,2,0x3f48af0⟩,
⟨2900,0x1a6ccbb024810c006,9,0xb9b001202940a40c2116a8017464a0af0⟩,
⟨2966,0xd3665d8124007,12,0x172c0b0c16102c1014a2bf45cd01480026000464a0af0⟩,
⟨3218,0xd0a02b815803b,5,0x7b905a00ac01550af0⟩,
⟨3240,0xd3602d015e034,9,0x2aa14f831244968a7416c40acc1640af0⟩,
⟨3241,0x69b02680b605a010407003501700b0048014,8,0x602054053c8317189231345b10af0⟩,
⟨3242,0xc402300a104f826012204901c0064028008,5,0x1b809e001fc30b024d⟩,
⟨1746,0x1720b7,5,0xad80e201cec36906d5⟩,
⟨1749,0x34d813405b02d015c03801700b0032005,10,0x210ca9009029d00f30b6207382b603880af0⟩,
⟨3243,0x69b00d602c,4,0x189a0ae81590af0⟩,
⟨3244,0x1a6c09a02d816803801700b0048014,8,0x14e832a46248b6207382b603880af0⟩,
⟨3245,0xd3602d006802e,5,0x1e6195029d05b10af0⟩,
⟨3051,0x1b7cd9083c00e0064,3,0x2fac58a0c53⟩,
⟨3155,0x4001e20ec07403601a00c9058028012208804381c0090010,7,0x28802008ac80b1a2a4863d8542⟩,
⟨3243,0x34d806b,2,0x65582ac⟩,
⟨3246,0x7403841a00c906203041700b0052026410e048,10,0x4e48aca0b1c288863e04000cc619740df859e⟩,
⟨3247,0x66884440e806c02e01600a4050022010e018,5,0x58e1914271c4d28af0⟩,
⟨3248,0xf004001c20db06c0340140060,3,0x1ebc27604eb⟩,
⟨3249,0x44009a0490208064022005,7,0x1ec09b003d026804a00a0003a⟩,
⟨3250,0x1a4005a02b004a005,6,0x5d48a7405a001200238af0⟩,
⟨3240,0xd3602d0158034,5,0xc07195029d05b10af0⟩,
⟨3251,0x4400c20490208044018008,5,0x7b027004d00980140⟩,
⟨3252,0xd3604d016c0b401c00c4048014,6,0x656028104fe0e7056c0710⟩,
⟨3253,0x1a6c05b02b0074036,7,0xb2053e0c0714f029e45b10af0⟩,
⟨3247,0xcd103a01c20c906082e01480a004c823810e010,12,0x1590264c65781230c40187061f0b0a006c16780df8663⟩,
⟨3254,0x18809902e00f007001c40dc068,9,0x2ec081a0e7420204f00fc00a101ce0ad8⟩,
⟨3255,0x19d008c03841820a101c00dc028008,9,0x7d030c24803f3865d0d1e2c701268af0⟩,
⟨3253,0xd3602d8158036,7,0xb401550ba9196a29e45b10af0⟩,
⟨647,0x72037,5,0xad806280e70143828a⟩,
⟨650,0xb803c00e206e034018409e041,4,0x5d811481ce8284⟩,
⟨3256,0x1a4005b019c058027,5,0xa79189209bc1368af0⟩,
⟨3257,0xd3602d815a036,9,0x2b014f8079853c0a7916c40b141630af0⟩,
⟨3258,0x74039419a0c905e02e01600ad052024410e010,13,0x1210b1826544e38aca1590274c4e885d40c3c1bd0156859e⟩,
⟨3259,0x8881d00b8058029014009904a022010e018,4,0xb1c06984e389a5⟩,
⟨3260,0x1a9a0e403c41d00c60620244110048,4,0x7fc188409287e9⟩,
⟨3261,0xd6305201e20d1048819c088031,11,0xf94042812508a01884313047816d2025014287e9⟩,
⟨3253,0x69b016c036,2,0x65c8cb5⟩,
⟨3257,0xd6305201e20d1048819c062005,9,0x4a024a10e065e86210c482da45e187e9⟩,
⟨3261,0x3b01d00d005e02e01600ad0520244118087,9,0x58c024227184c90ac713a005002c882ad⟩,
⟨3262,0xce804601820a104880dc062005,14,0x3e8041030c24983f389200c261854308024d16380a0c04a0af0⟩,
⟨3263,0x9b02d80fe06701d80dc064031,5,0x26806780d101370283⟩,
⟨3264,0x1babd0a66882000f107283341920b805a821c0c803b01b80d406202c,32,0x124c177802209d018ea32483f605ac0e300cb82ab09c714902b205638a92152215083a587720f2022545e100360d70152c36d825805060a182cf0af0⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def a19 : List (Nat × Nat) := [(173,0x4700b803c00e806802800c),(518,0x6781bc0be050027c12c08e),(647,0x72037),(650,0xb803c00e206e034018409e041),(955,0x1c406a03301900c5),(1746,0x1720b7),(1749,0x34d813405b02d015c03801700b0032005),(2025,0x1a82),(2671,0xcbb0b0c120010),(2800,0x1974),(2815,0x32ec2c3132044012004d0180080018005),(2900,0x1a6ccbb024810c006),(2909,0xc8048014009),(2966,0xd3665d8124007),(2997,0x342997507882c405c02c),(3051,0x1b7cd9083c00e0064),(3073,0x6c8b58e093),(3135,0x34dd97504580e805c02c),(3146,0x1ac908003d81e80ec068030417007803801a80c8054),(3154,0x68581820b101700b0020005),(3155,0x4001e20ec07403601a00c9058028012208804381c0090010),(3156,0x4001e20ec06803241820be05e02e0140070),(3157,0x375597507c03ac0f0057),(3158,0x47007802000e806802800c),(3159,0x2b807c03001740ae01c),(3160,0xdbe6d372ea0f003801a80cc057),(3161,0x2f008003c81d00ae009),(3162,0xce865d41b00be05c0280134096047022003c018),(3163,0x2e807c03c01d40c8057),(3164,0xd0a674405c02c),(3165,0x3fc1fa08003fc1f80f607702f817407e),(3166,0xd0b66ec05c02c),(3167,0xb801f40e2067028013c082009),(3168,0x3755b7bd6383e00f0054),(3169,0x3591a6d0688244098048),(3170,0x7083241700b0050026412c0910470220030010),(3171,0x36fdb2307801c00d4066),(3172,0x21a07b02f81700b704b0248114036),(3173,0x2e807c03c01d40da057),(3174,0x36fbac707c03a80f0057),(3175,0x6eab4dd9d107c01e00d4057),(3176,0xd6483e00f0054),(3177,0xdb03fc1ce0be05c02dc164096),(3178,0xd3765d45e20bf05b80e805c01e),(3180,0x36fdb2307801b40ca02d),(3181,0x36fdb230f804001c20c905801b40ca02d),(3183,0x5e00fa07902b810406a009),(3184,0x34280c105880b8020005),(3185,0x7f83a019e0be05c02dc1600af052023811002e),(3187,0x34b59bb06082c405c02c),(3188,0x8003a01820be05b82d41600ad0500248114088),(3189,0x13403e81d007603801b80d4048014),(3190,0x8500f404101d80dc06a01a),(3191,0x34280b101700b0020005),(3192,0x10e03a01700b5058029814009904b022006a018),(3193,0x69bb3a22f1),(3194,0x1b7dd6383e00f0057),(3195,0x4001e20ec074034014009104702200e0010),(3196,0x7403601a00c906202e014009904b0220090018),(3197,0xcbb0124014009),(3199,0x9002800c004),(3201,0xd0a65d411603b),(3202,0x6401a00af0488238118088),(3203,0x1b24d648c441b40d4),(3204,0x9e01720b5),(3205,0x33459750cc0360170096044010404201d),(3206,0x19d0cba86781bc0a004d025811c01e),(3207,0x34d997501e80d405c01d),(3208,0x8e02700b603c010007402800c),(3209,0xd3665d45e20af),(3210,0x19a2cba86601b00b80500258110018),(3211,0x19760c803401600a00470220020005),(3212,0x3300b80500264126088),(3213,0x3b00f80700364130093),(3214,0x7b81fc0ef075039819c0ae),(3215,0x31c0ce057024c12008f),(3216,0x3180cc056024011a08a),(3217,0x3380bc050027412608c),(3218,0xd0a02b815803b),(3219,0x1bd707201f40e8068032815409a024),(3220,0x69b32ea00b),(3222,0xcbb0240114010),(3224,0xcd165d43380dc050024c11801c),(3225,0x334597508c02600b003801a808003a008),(3226,0x1b2204980e805c02c),(3227,0x11804901840aa038010007403200a),(3228,0x3220d8068032418c096047021c090006),(3229,0x32ec110048022806002000e8038010005),(3230,0x32ec110048022808202000e8038010005),(3231,0x6f5c08802d00e8050010005),(3232,0x7202b015006c03300e806c02e005),(3233,0xdd585f01f808003d01b00b803c),(3234,0x6c8358e054),(3235,0x6deb6420ea),(3236,0x3940ea06d033819608a),(3237,0x6b241f00d602d01640a8049),(3238,0x1b2307c03980f0072),(3239,0x3645a8318383cc0b4054),(3240,0xd3602d0158034),(3241,0x69b02680b605a010407003501700b0048014),(3242,0xc402300a104f826012204901c0064028008),(3243,0x34d806b),(3244,0x1a6c09a02d816803801700b0048014),(3245,0xd3602d006802e),(3246,0x7403841a00c906203041700b0052026410e048),(3247,0xcd103a01c20c906082e01480a004c823810e010),(3248,0xf004001c20db06c0340140060),(3249,0x44009a0490208064022005),(3250,0x1a4005a02b004a005),(3251,0x4400c20490208044018008),(3252,0xd3604d016c0b401c00c4048014),(3253,0x69b016c036),(3254,0x18809902e00f007001c40dc068),(3255,0x19d008c03841820a101c00dc028008),(3256,0x1a4005b019c058027),(3257,0xd6305201e20d1048819c062005),(3258,0x74039419a0c905e02e01600ad052024410e010),(3259,0x8881d00b8058029014009904a022010e018),(3260,0x1a9a0e403c41d00c60620244110048),(3261,0x3b01d00d005e02e01600ad0520244118087),(3262,0xce804601820a104880dc062005),(3263,0x9b02d80fe06701d80dc064031),(3264,0x1babd0a66882000f107283341920b805a821c0c803b01b80d406202c)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := Q7RupNew.carry 6 s18 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : Q7RupNew.checkCarry 6 s18 p19 a19 = true := by decide +kernel
def p20 : List Q7RupNew.Step := [
⟨3259,0xcd103a01a00b8058029012c08804380d402a010,19,0x163064589c813262b2456409a6197606983070920124c01080220177187c2c2801b0af0⟩,
⟨3265,0x3c41ca0d005c02d41600ad04e8244118087,5,0x67d197a1bdc35c06db⟩,
⟨3266,0x37afa14cd103c41ca0d005c02d4160091044021c09a04901d8090028008,17,0xaca132a272464105a10b5832486608926007e037c01b804a006c1ae036d8af0⟩,
⟨3264,0x3757ac6cd103c41ca0c005c02d816a08703380c405c02c,58,0x5488541158e1ff45240cc00e961e4021c0cc20aac053c65d819f197205e861f0317067604d05f3039b197e2edc1808b3b189a31245e18b0a16982d8844a889c11942f0801b05080d70152c36d8cb5177e2da4137025805060250143031415b010102cf076f0e341cec57807e9⟩,
⟨3267,0xd36030006202f,10,0x6038b3b058c2edc53f039b05020acc1580af0⟩,
⟨3268,0x19760f806403180f107283241820af056021c082010,17,0x7900a8402e41d5861301be322c09085a10c4230f801200360a961b6c2cf06d1⟩,
⟨3269,0x7c41d00d005c02c01480a0048822010e010,8,0x24616304ca89c715942b2054a0a92⟩,
⟨3270,0xce804601820a104880dc010005,13,0x7d0082061849307e71240184c30a8610049a2c701438af0⟩,
⟨3271,0x990428110070019c0c20380180098022005,9,0x710ce32cc147040407381f8056c0038⟩,
⟨2686,0xd360bc417403a,2,0x53f0af0⟩,
⟨1104,0x6b1819c04e,2,0x22807e9⟩,
⟨3016,0x35e4305,2,0x5e407e9⟩,
⟨2023,0x674013c01e,2,0x3f38af0⟩,
⟨2992,0xd4e69b73442640cc02e016a0a004e8220012005,2,0x5d80af0⟩,
⟨486,0x684815c02e,2,0xf30af0⟩,
⟨3079,0x684815c0ac,2,0x6038af0⟩,
⟨2985,0x34242dd,2,0x5d48af0⟩,
⟨1977,0xd0a0b7415c02e,2,0x3dc8af0⟩,
⟨2846,0x6eaf3440dd06d80f4076035,2,0x58f0af0⟩,
⟨2342,0x668813801c,2,0x4930af0⟩,
⟨2803,0x6c201b405a,2,0x57987e9⟩,
⟨3025,0x19a209a02d413a09503980f006a005,2,0x5e88af0⟩,
⟨2995,0x19a208c02600c205802080e0028005,2,0x5d98af0⟩,
⟨2998,0x19a213204601f20d903080e0028005,2,0x5db0af0⟩,
⟨2336,0x6688130018,2,0x4900af0⟩,
⟨2338,0x19a404e0260038018,2,0x4910af0⟩,
⟨293,0x6a68190048,2,0x9287e9⟩,
⟨521,0xd640bf419c04e,2,0x10487e9⟩,
⟨2920,0x6bd060e305,2,0x5b407e9⟩,
⟨2927,0x35e4307,2,0x5b787e9⟩,
⟨2349,0x68f8168034,2,0x4968af0⟩,
⟨2932,0x34240eb,2,0x5ba0af0⟩,
⟨2841,0x68501d600b,2,0x58c8af0⟩,
⟨2987,0x6f5f3a00db05d027413607a02080f0076032,2,0x5d58af0⟩,
⟨2680,0x68f816c036,2,0x53c0af0⟩,
⟨2678,0x1a4005b02d006c034,2,0x53b0af0⟩,
⟨3011,0x358c2fd,2,0x5e187e9⟩,
⟨3139,0x3610057,2,0x62187e9⟩,
⟨3149,0xd3600e805c02c,2,0x6268af0⟩,
⟨3089,0x34dc0ba05702b00d602e,2,0x6088af0⟩,
⟨3145,0x684805c02c,2,0x6248af0⟩,
⟨3099,0x1b2218283681ac073,2,0x60d87e9⟩,
⟨2968,0x34d80eb,2,0x5cc0af0⟩,
⟨3094,0x19a20ce037016a0a004d026411801c,2,0x60b0af0⟩,
⟨3160,0x6df369a0f003801a80cc057,2,0x62c0af0⟩,
⟨3201,0x685011603b,2,0x6408af0⟩,
⟨3162,0x67401b00be05c0280134096047022003c018,2,0x62d0af0⟩,
⟨3209,0x69b05e20af,2,0x6448af0⟩,
⟨3207,0x1a6c01e80d405c01d,2,0x6438af0⟩,
⟨2997,0x1a1407882c405c02c,2,0x5da8af0⟩,
⟨3178,0x69b85e20bf05b80e805c01e,2,0x6350af0⟩,
⟨3206,0xce806781bc0a004d025811c01e,2,0x6430af0⟩,
⟨3210,0xcd106601b00b80500258110018,2,0x6450af0⟩,
⟨3205,0x19a20cc0360170096044010404201d,2,0x6428af0⟩,
⟨3157,0x1baa07c03ac0f0057,2,0x62a8af0⟩,
⟨3220,0x34d800b,2,0x64a0af0⟩,
⟨3224,0x66883380dc050024c11801c,2,0x64c0af0⟩,
⟨3225,0x19a208c02600b003801a808003a008,2,0x64c8af0⟩,
⟨2800,0x1a6e04580e805c02c,2,0x61f8af0⟩,
⟨2025,0x1b2218383cc0b4054,2,0x65387e9⟩,
⟨3135,0x2fc0fe04001fc0fa0760370104076037,3,0xdf81b2033b⟩,
⟨3239,0x8701d00d005c02c01480a0048822010e010,4,0xb18048c4e28991⟩,
⟨3272,0x34281f00f703c41d40e807303941a00c1048823c10e03b,11,0x14e02a007420a82150837b8c920b4416842a586d1⟩,
⟨3273,0xe703b81b60d0067833418c08e,3,0x112c3bf045d⟩,
⟨3274,0x16007002000c2058028013c03e01d,3,0x8a40f40219⟩,
⟨3275,0x14e06701fc0ce050027811803e00e,3,0x3a422d821a⟩,
⟨3276,0xd910c441e6054,10,0x24184a4161a2da05e4049c0932126024b0bd0⟩,
⟨3278,0x3610054,7,0x1250252049c16de2f206218ccd⟩,
⟨3279,0x1cc07e83c41b80cd065032418804c,3,0x10dc3c90772⟩,
⟨3280,0xe403e41aa0d00648318188088,3,0x16d83bc86cc⟩,
⟨3281,0x37ae0f804081e40e206f034019c0b0008,8,0x5f82ff414483140e202b601ce03a1⟩,
⟨3282,0x1bd713c03c416206803380e0048008,6,0x19d026f0e7602043688286⟩,
⟨3283,0x3f010007c83d81d00d5,5,0x6ea0ac815882b386d4⟩,
⟨3282,0xdeb89e01e20b1034019c048008,5,0x33a050e1cec66906d1⟩,
⟨3284,0x3755b7b19185e01f008003b01a00b0038,2,0x1a98565⟩,
⟨3285,0x7f83e41e80e806c02e016e09904a021c0f0018,8,0x1594269c55301a80ac0169c392059d⟩,
⟨3286,0x1976068030417009904b025012208e0440060020005,7,0x2b204d28993034c322c308061c⟩,
⟨2686,0x34d82f1,8,0x14fc0ac016301e6180e2cec5db8c89⟩,
⟨2999,0x3980ec071034019c08c0380178098048008,5,0xac01232218c1730282⟩,
⟨3209,0x197606783341820b804c825812808a0438060020005,5,0xcd60c44168864b059d⟩,
⟨3287,0x4600b00380100064028008,2,0x3f81bf⟩,
⟨3288,0x19a208c02600b005701c00dc028008,3,0x62403f0920⟩,
⟨3289,0xf803fc1e20ec0740340160070,3,0x1ff42a08542⟩,
⟨3290,0x8b81fe0ea05f82dc15808a,3,0xb1037d871c⟩,
⟨3291,0x19a208c02dc12e08702c00e0028008,4,0xfc24802d3819f⟩,
⟨3292,0x1ac707803a80e6070,4,0x159a14a86170515⟩,
⟨3293,0x16007001840b6058028013c04001d,3,0x89c0fc0456⟩,
⟨3294,0x6c8060a073,8,0x92e12905828b68179012142450b8a⟩,
⟨3294,0x3640073,10,0x5b78b050948125424a049c19bc11fc242848a⟩,
⟨3295,0x44413805c02d008003c01d00a004801800a,11,0x27c0e881d8015c02b041f8ac01048211c5608825⟩,
⟨3296,0x29406a02d013009600a,2,0x51842f⟩,
⟨3297,0x22c05601b006002e005,4,0xac067c0008009⟩,
⟨2891,0x6eab6460f2,4,0x1696146428b8c10⟩,
⟨3088,0x4700b803c010007402800c,2,0x5701fb⟩,
⟨3298,0x6eab5ee05a,6,0x24c8b4b16122e785d30bcc⟩,
⟨3299,0xdd56b240b4056,8,0x16962c1824c049709482f245c40ce2⟩,
⟨3300,0x1a6ece8822c07402e,5,0xb4c14fa24a416182c2⟩,
⟨3301,0x34dd9d105b00e806c02e,7,0xb204948a7d14f429e458d8b63⟩,
⟨3302,0x36a6067,4,0x159c2b645de0acc⟩,
⟨3303,0x1bab0bf03e41ee0d704001b80bc03e,4,0x6f62f983e1855f⟩,
⟨3304,0x1b2318d83c00e4070,12,0xa10148428e851a0a301530567054717ae2f685d28acd⟩,
⟨3305,0x22206c02e0140099049023c110018,5,0x58b035423a84d28593⟩,
⟨3307,0x4400f7057029c12e086,4,0x138219403658272⟩,
⟨3308,0x3180ac04e024011a08a,2,0x5b00df⟩,
⟨3299,0x6eab59205a,3,0x11e85728ce3⟩,
⟨3309,0x3f013807d03d01d00c205c020807402800c,8,0x158821284b180ae06d007c41cf81e9⟩,
⟨159,0x23409a02d00e803c01b,3,0x27c00f801a⟩,
⟨2900,0xd3665d8124086,2,0x5cb0b54⟩,
⟨3310,0x69b0124086,4,0x16a82c2858e0b8d⟩,
⟨3311,0x6c8b59205a,8,0x948125c23d0bc9160c2fc85cf0b88⟩,
⟨3312,0x1bd706a01d00c205c02a8124088014,2,0x2078154⟩,
⟨3022,0x6c9359605a,8,0x948125c23d0b09170c2f385c48b9f⟩,
⟨3312,0xdeb81d00c205c02a8124088014,2,0x6780480⟩,
⟨3152,0xd2d66ec0d602c,2,0x62802b2⟩,
⟨3313,0xd3783a8190048,11,0x2e9c28d0518159c2b785d30bce171211f42018b04⟩,
⟨3314,0x1f808003e41e60d8,5,0x5630de01bb42b386d4⟩,
⟨3315,0x21a07c83c81d40e9,3,0x290836f06dc⟩,
⟨3316,0xdeb81d00c20550268124088014,2,0x678043e⟩,
⟨2950,0x3649acb,3,0x11f45e70b86⟩,
⟨3022,0x696b3760eb,3,0x2d345f20bd3⟩,
⟨3027,0xe603b01c20cd065031011804c,3,0x1e1821a0433⟩,
⟨3044,0x3880f5072032018a044,2,0x3ab03bd⟩,
⟨3317,0x17007802000fe071036014009e041,3,0xbb422e0284⟩,
⟨3318,0x3647ac718d83c01d4070,2,0x6740cdc⟩,
⟨520,0x6781bc0be050027c134096,2,0x1100208⟩,
⟨3319,0x3940ea067032c13608a,2,0x33a8ca4⟩,
⟨3320,0x6681b409e04e026c12408a,2,0xe181d8⟩,
⟨3321,0x3640f205b02d0166092,2,0x17e8309⟩,
⟨3044,0x1c407a832018a044,2,0x5f2075b⟩,
⟨3322,0xc803401820a00488230110010,2,0x91061c⟩,
⟨3323,0x6381c20df06d82b812008f,5,0xef0f321a842c98113⟩,
⟨2789,0x3755ac9,3,0x11f45728ce3⟩,
⟨3299,0xdebedfb6460f007503900fa0740350198088024,7,0x94828f029118262f84631852a⟩,
⟨3324,0x6b246440f2,3,0x11fc5ed854c⟩,
⟨3325,0x5f81fc08003f81d80d605e,3,0x136015f82be⟩,
⟨3058,0x3645ac9,3,0x11f46778bf2⟩,
⟨3311,0x33442c308c026012005802080e0028008,5,0x7f025029bc4900b0a⟩,
⟨3326,0x19a40a003001380980400104078011,9,0x922025004ac111813405100c5056c073b⟩,
⟨3327,0x69b85e208b,9,0xb3b14fe301c64082c305840b045a60bb8⟩,
⟨2329,0x8080ec06e034019c08c026,2,0x28a0919⟩,
⟨3328,0x9e40b2047,3,0xfac3b78404⟩,
⟨3329,0x2000f207603a01a007803801a80c8048014,6,0x560895311200a2c0a78567⟩,
⟨3330,0xbf02000fe076037016c07c03b,3,0xd8c1bf057e⟩,
⟨3331,0x6c8f58e10107e83b40e006a,4,0x19ec14a83fc86da⟩,
⟨3332,0xd0a03ac05c02c,4,0xf720b4016482c7⟩,
⟨3333,0x1b22d638c1c1b40d4,6,0x23e849c160c2e105e38b9e⟩,
⟨3074,0x1b22d6383681ac0d4,5,0x47a094812706828c02⟩,
⟨3333,0x375621c08003f41f40f407803901780ac,9,0x78f0a5614d82b90b470ae615d85420aae⟩,
⟨3133,0x6c8358e0d6,4,0x9482f1c61e8b8a⟩,
⟨3334,0x5e01f008003c81d00b0031,3,0xd481428283⟩,
⟨3335,0xb802000e2068032818409a030,3,0xbac21e0444⟩,
⟨3336,0x8681dc0ea06d034019e0cc063023811404e,4,0x8962eb45180a24⟩,
⟨3337,0x19a20c804701a00b0048823811005c02080d4020005,9,0xc1003dc0110493024d0b9e037c0918121⟩,
⟨3338,0x6c835c18c0be05c02dc1640a6047022010e006,6,0x4fd8aca0c8225e43b48655⟩,
⟨3339,0x1baa18d85e01f008003b01cc0b0038,12,0xa2c14742908bd817aa2f7c540835419bc1230289850d⟩,
⟨3139,0x36100d6,4,0x9482dbc6218ccd⟩,
⟨3277,0x37817c0b8050027c13409904b0250110018,5,0xac6136a268c10401a6⟩,
⟨3340,0x21c05e02ec14009d04d025012001c,8,0xbc032400f281e0135e261416302c3⟩,
⟨3341,0x43419805c028013e09904a0228110018,4,0xb4c23a00d30c8c⟩,
⟨3342,0x21e05e02ec14009d04d025012001c,8,0xbc032400f281e01360261816302c3⟩,
⟨3341,0x17c0bc05d82e016a0a004f8274132090,23,0x3b43000113040608202cb88e80b3a34344d209b513162b1c5630d0e1a1819ac31681fb05900b0c11001bf⟩,
⟨3342,0x22005f02ec14009f04d0258120086,10,0x7686000226080c10402c8058608804c609b6⟩,
⟨3343,0x1cc0e203701a80d0066832819008c,6,0x3ad03bd07b610d82190447⟩,
⟨3344,0x6d01e60bc05c02d4148094,3,0x18a438786ed⟩,
⟨3345,0x685b3760bb,6,0x15382d012542eb016302c8⟩,
⟨2953,0x35960ea,8,0x174e146828c0ace15bc2e985c30b89⟩,
⟨3346,0x10004041f60f807803801b60bb,4,0xb081c9c3940586⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def a20 : List (Nat × Nat) := [(159,0x23409a02d00e803c01b),(293,0x6a68190048),(486,0x684815c02e),(520,0x6781bc0be050027c134096),(521,0xd640bf419c04e),(1104,0x6b1819c04e),(1977,0xd0a0b7415c02e),(2023,0x674013c01e),(2025,0x1b2218383cc0b4054),(2329,0x8080ec06e034019c08c026),(2336,0x6688130018),(2338,0x19a404e0260038018),(2342,0x668813801c),(2349,0x68f8168034),(2678,0x1a4005b02d006c034),(2680,0x68f816c036),(2686,0x34d82f1),(2789,0x3755ac9),(2800,0x1a6e04580e805c02c),(2803,0x6c201b405a),(2841,0x68501d600b),(2846,0x6eaf3440dd06d80f4076035),(2891,0x6eab6460f2),(2900,0xd3665d8124086),(2920,0x6bd060e305),(2927,0x35e4307),(2932,0x34240eb),(2950,0x3649acb),(2953,0x35960ea),(2968,0x34d80eb),(2985,0x34242dd),(2987,0x6f5f3a00db05d027413607a02080f0076032),(2992,0xd4e69b73442640cc02e016a0a004e8220012005),(2995,0x19a208c02600c205802080e0028005),(2997,0x1a1407882c405c02c),(2998,0x19a213204601f20d903080e0028005),(2999,0x3980ec071034019c08c0380178098048008),(3011,0x358c2fd),(3016,0x35e4305),(3022,0x696b3760eb),(3025,0x19a209a02d413a09503980f006a005),(3027,0xe603b01c20cd065031011804c),(3044,0x1c407a832018a044),(3058,0x3645ac9),(3074,0x1b22d6383681ac0d4),(3079,0x684815c0ac),(3088,0x4700b803c010007402800c),(3089,0x34dc0ba05702b00d602e),(3094,0x19a20ce037016a0a004d026411801c),(3099,0x1b2218283681ac073),(3133,0x6c8358e0d6),(3135,0x2fc0fe04001fc0fa0760370104076037),(3139,0x36100d6),(3145,0x684805c02c),(3149,0xd3600e805c02c),(3152,0xd2d66ec0d602c),(3157,0x1baa07c03ac0f0057),(3160,0x6df369a0f003801a80cc057),(3162,0x67401b00be05c0280134096047022003c018),(3178,0x69b85e20bf05b80e805c01e),(3201,0x685011603b),(3205,0x19a20cc0360170096044010404201d),(3206,0xce806781bc0a004d025811c01e),(3207,0x1a6c01e80d405c01d),(3209,0x197606783341820b804c825812808a0438060020005),(3210,0xcd106601b00b80500258110018),(3220,0x34d800b),(3224,0x66883380dc050024c11801c),(3225,0x19a208c02600b003801a808003a008),(3239,0x8701d00d005c02c01480a0048822010e010),(3259,0xcd103a01a00b8058029012c08804380d402a010),(3264,0x3757ac6cd103c41ca0c005c02d816a08703380c405c02c),(3265,0x3c41ca0d005c02d41600ad04e8244118087),(3266,0x37afa14cd103c41ca0d005c02d4160091044021c09a04901d8090028008),(3267,0xd36030006202f),(3268,0x19760f806403180f107283241820af056021c082010),(3269,0x7c41d00d005c02c01480a0048822010e010),(3270,0xce804601820a104880dc010005),(3271,0x990428110070019c0c20380180098022005),(3272,0x34281f00f703c41d40e807303941a00c1048823c10e03b),(3273,0xe703b81b60d0067833418c08e),(3274,0x16007002000c2058028013c03e01d),(3275,0x14e06701fc0ce050027811803e00e),(3276,0xd910c441e6054),(3277,0x37817c0b8050027c13409904b0250110018),(3278,0x3610054),(3279,0x1cc07e83c41b80cd065032418804c),(3280,0xe403e41aa0d00648318188088),(3281,0x37ae0f804081e40e206f034019c0b0008),(3282,0xdeb89e01e20b1034019c048008),(3283,0x3f010007c83d81d00d5),(3284,0x3755b7b19185e01f008003b01a00b0038),(3285,0x7f83e41e80e806c02e016e09904a021c0f0018),(3286,0x1976068030417009904b025012208e0440060020005),(3287,0x4600b00380100064028008),(3288,0x19a208c02600b005701c00dc028008),(3289,0xf803fc1e20ec0740340160070),(3290,0x8b81fe0ea05f82dc15808a),(3291,0x19a208c02dc12e08702c00e0028008),(3292,0x1ac707803a80e6070),(3293,0x16007001840b6058028013c04001d),(3294,0x3640073),(3295,0x44413805c02d008003c01d00a004801800a),(3296,0x29406a02d013009600a),(3297,0x22c05601b006002e005),(3298,0x6eab5ee05a),(3299,0xdebedfb6460f007503900fa0740350198088024),(3300,0x1a6ece8822c07402e),(3301,0x34dd9d105b00e806c02e),(3302,0x36a6067),(3303,0x1bab0bf03e41ee0d704001b80bc03e),(3304,0x1b2318d83c00e4070),(3305,0x22206c02e0140099049023c110018),(3307,0x4400f7057029c12e086),(3308,0x3180ac04e024011a08a),(3309,0x3f013807d03d01d00c205c020807402800c),(3310,0x69b0124086),(3311,0x33442c308c026012005802080e0028008),(3312,0xdeb81d00c205c02a8124088014),(3313,0xd3783a8190048),(3314,0x1f808003e41e60d8),(3315,0x21a07c83c81d40e9),(3316,0xdeb81d00c20550268124088014),(3317,0x17007802000fe071036014009e041),(3318,0x3647ac718d83c01d4070),(3319,0x3940ea067032c13608a),(3320,0x6681b409e04e026c12408a),(3321,0x3640f205b02d0166092),(3322,0xc803401820a00488230110010),(3323,0x6381c20df06d82b812008f),(3324,0x6b246440f2),(3325,0x5f81fc08003f81d80d605e),(3326,0x19a40a003001380980400104078011),(3327,0x69b85e208b),(3328,0x9e40b2047),(3329,0x2000f207603a01a007803801a80c8048014),(3330,0xbf02000fe076037016c07c03b),(3331,0x6c8f58e10107e83b40e006a),(3332,0xd0a03ac05c02c),(3333,0x375621c08003f41f40f407803901780ac),(3334,0x5e01f008003c81d00b0031),(3335,0xb802000e2068032818409a030),(3336,0x8681dc0ea06d034019e0cc063023811404e),(3337,0x19a20c804701a00b0048823811005c02080d4020005),(3338,0x6c835c18c0be05c02dc1640a6047022010e006),(3339,0x1baa18d85e01f008003b01cc0b0038),(3340,0x21c05e02ec14009d04d025012001c),(3341,0x17c0bc05d82e016a0a004f8274132090),(3342,0x22005f02ec14009f04d0258120086),(3343,0x1cc0e203701a80d0066832819008c),(3344,0x6d01e60bc05c02d4148094),(3345,0x685b3760bb),(3346,0x10004041f60f807803801b60bb)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := Q7RupNew.carry 6 s19 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : Q7RupNew.checkCarry 6 s19 p20 a20 = true := by decide +kernel
def p21 : List Q7RupNew.Step := [
⟨3104,0x6520114086,6,0x8afd00ba02946100c05⟩,
⟨3347,0x900450218026010,12,0x192a2f8858d0b64006a2d9c052805d184400640098009⟩,
⟨3348,0x33d60bb,10,0x15382d012562bc416302c8169c2dd45c482ca⟩,
⟨3349,0x6601700a004f8264128087,4,0x34c16742d301bf⟩,
⟨1376,0x7e01f20f607a03a01b00b8,2,0x2b00567⟩,
⟨3350,0x6ea41fc0ae034013c06e030017809001c008,9,0x87505ca0b845600b7610c60204143826c⟩,
⟨3234,0x6c8358e0da,4,0x8fa2c146510b7a⟩,
⟨3351,0x36f7b4dd638c6c1fc0f807903c0100078028013c092030,13,0x2ec08b825145f30bc2051e159458b87ed0a9830b85f0835f⟩,
⟨3352,0x1baadbeeb1c6360f2,5,0xc2e0a982f845f28bcc⟩,
⟨3353,0x6b241f00f204001d80b0049,10,0x1a98290051225603f68bef178433f05f90ae5⟩,
⟨3351,0x6def69b9d107f03e01e40f007503381000760308160092030,29,0xb7617c611702a602ec185c2c5c5f08d18179825045e10ac212b025501a982900512345c2950c2408102d905e00b671a322da45df8b8d⟩,
⟨3354,0xda86c8c0e2069,3,0x304c1488293⟩,
⟨3355,0x6b246440ea,12,0x174e2c245e484a40a34146024c849808fa11e867e0bdb⟩,
⟨3356,0xe403a01ae0c9062026410e048,4,0x7fe19882d8059d⟩,
⟨3357,0xff04001fe0fa07b033c17c07e,3,0x1e702bd057b⟩,
⟨3358,0x1b52d9183ac0cc064,5,0xba20a42147428c8517⟩,
⟨3359,0x17807c01fc0f207103401600ae038,3,0xd4c2a484a9⟩,
⟨3360,0x1b7ed9181a80cc064,5,0x52a17c234786098bbc⟩,
⟨3361,0x11803e41e80ec072831016a064,3,0x147036e06b8⟩,
⟨3362,0x2e008003881ac0d0050,4,0x8be0af815e854b⟩,
⟨3363,0x1b7ed9187381bc0d0067822c0ca04e,7,0x1db45f9844e08940a982ca8593⟩,
⟨3095,0x35920fd07083741ac054,7,0x305c24e07ce0f762e985670bdb⟩,
⟨3364,0xd3707f42000f907a03841b80d80680180030010,19,0x184464b092016142c705fa82a619e633c82b084eb1546299c5638ac6155e2ab82b386d4⟩,
⟨3365,0x36fdac9ce8831c10e06502c0138092044,17,0xbf516c82fcc5e285b10b5e02181fc828d17e423285e10ae5170c2e9801d0036⟩,
⟨3366,0xd6567443980eb06e034011804c,7,0x2da821c0b64086c2fd437006da⟩,
⟨3367,0x7701f80e006e83681a80cc,2,0x26584d7⟩,
⟨3368,0xe003fc1f20c105f02f01600a0,3,0x1a903a206d4⟩,
⟨3056,0x6b1c126073,8,0x9382fc023f84900922124856f0479⟩,
⟨3369,0xd638c4460e093,10,0x24e047d170813045e9049009242b7823c8bc7⟩,
⟨3370,0x4341b407e83a817c0bc05b82d4126036,13,0x7180c52290814e06cb06680cdc2cb05970b3211e436909f7⟩,
⟨3371,0x8b01d40bf05b82b013e08a,3,0x273834a0691⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def a21 : List (Nat × Nat) := [(1376,0x7e01f20f607a03a01b00b8),(3056,0x6b1c126073),(3095,0x35920fd07083741ac054),(3104,0x6520114086),(3234,0x6c8358e0da),(3347,0x900450218026010),(3348,0x33d60bb),(3349,0x6601700a004f8264128087),(3350,0x6ea41fc0ae034013c06e030017809001c008),(3351,0x6def69b9d107f03e01e40f007503381000760308160092030),(3352,0x1baadbeeb1c6360f2),(3353,0x6b241f00f204001d80b0049),(3354,0xda86c8c0e2069),(3355,0x6b246440ea),(3356,0xe403a01ae0c9062026410e048),(3357,0xff04001fe0fa07b033c17c07e),(3358,0x1b52d9183ac0cc064),(3359,0x17807c01fc0f207103401600ae038),(3360,0x1b7ed9181a80cc064),(3361,0x11803e41e80ec072831016a064),(3362,0x2e008003881ac0d0050),(3363,0x1b7ed9187381bc0d0067822c0ca04e),(3364,0xd3707f42000f907a03841b80d80680180030010),(3365,0x36fdac9ce8831c10e06502c0138092044),(3366,0xd6567443980eb06e034011804c),(3367,0x7701f80e006e83681a80cc),(3368,0xe003fc1f20c105f02f01600a0),(3369,0xd638c4460e093),(3370,0x4341b407e83a817c0bc05b82d4126036),(3371,0x8b01d40bf05b82b013e08a)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := Q7RupNew.carry 6 s20 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : Q7RupNew.checkCarry 6 s20 p21 a21 = true := by decide +kernel
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<53 then (if page<26 then (if page<13 then (if page<6 then (if page<3 then (if page<1 then 0x18e118ef18a519ad191300110080000f007e007c000d007a0078007615ff000b1761007500090073000700710005198d193f193d193b006f101b10191017101510130b35000315fb15f1173715fd006c006900670065006310bd10bb10b910b710b50060005e005c006b005a0058005600541729180d005217f30050004f18ff else (if page<2 then 0x12ed12eb00ba1939184b00b900b700b500b300b110c510c310c1102b1029102700ae00ac00aa00a8185717f700a600a400a200a0009e009c009a009800960094172517a31973197d1965009300190091008f166d176317bd0dab194119c30017008c0015008a0088008600840082176d176717210013198f1963187d19171a13 else 0x16ab00fc00fa18471a2d00f80175196700f618190115177d00f400f200f0172d00ee00ec00ea00e800e600e400e3002d00e100df002b00dc002900da00d800d600d400d217490027002500d0002300ce00cc002100ca00c800c6001f00c500c3001d00c1001b17d500bf102510231021101f101d18431a1500bd12f312f112ef)) else (if page<4 then 0x13018bf1885012b18df0129188b01270125188101230120011e011c011b0118011718fb16bb15c915ef011312fd12fb12f912f712f519a317510110010e1855010c010a01080106185117fb17f519a5181116e1010310d110cf10cd10cb10c910c70104176f193317dd010019b719df196f19b1198518151817195519af00fe else (if page<5 then 0x168016601640162016110e910e710e510e310e110df189d015e182919db1821015c1911015b015818ad015601541929185b180b16330039015300370151014f014d003500330031002f014a014919c101470145014110dd10db10d910d710d510d301431937013c013a0138013619bf012f188d012d188318b3189701340132 else 0x1d601d401d201d001ce01cc01cb10f510f310f110ef10ed10eb199701c801c601c401c201c001bf01bc01ba01b801b601b401b201b001ae01ac01aa01a901a701a501a301a0019e019c019a01980196019401920190018e018c018a01880186018401820180017e017c017a0178017615f501730171016f016d016a1863185f))) else (if page<9 then (if page<7 then 0x198b18f7023c18a7023a02380236023419890233110d110b1109110710bf023018c51a49022e022c022a022819771a270227022402220220021e021c021a02180216021402120211020f020d020b0208020602040202020001fe01fc01fa01f801f601f401f201f001ee01ec01ea01e801e601e401e215a901de01dc01da01d8 else (if page<8 then 0x4302990297029502930041003f003d003b0290028d11cf11cd11cb1111110f028f028b02890287028402820281027e027c027a02780276027402720270026e026c19fd026b02690267026502620260025e025c025a02580256025402520250024e024c14dd14df14e10248192d024619f5024402420240023e1975195f194f else 0x2fa02f802f602f402f202f002ef02ed02eb02e902e702e402e202e002de02dc02da02d802d602d402d202d002ce02cc02ca02c802c602c402c202c002be02bc02ba02b802b602b402b202b102af02ad02ab02a91141113f113d113b1105110319e119e902a602a418eb02a202a0029e1a031891196919591953029c029a1845)) else (if page<11 then (if page<10 then 0x4a103561915035403520350034e034c199b19d3177519ab034a18f9034803460344034218f118b5124503590340033f033d033b033903371831033403320330032e032c032a03280326032403220320031e031c031a03180316031403120310030e030c030a0308030603040302030002fe02fd11db11d911d7114711451143 else 0x3af03ad03ab03a903a703a503a303a1039e039c039a013f03980396039403920390038e12471249038d124b038a038803860384038311e711e511e311e111df11dd18ed10f70381110110ff10fd10fb10f9037f037c037a03780376037403720370036e036c036b166903690366036403620360035e035c035a1241123f1243) else (if page<12 then 0x4140fcf004515ed040e190d040a04080406186904040402040003fe18d503fc03fa03f803f703f403f203f003ee03ec03ea03e803e603e403e203e003de03dc03da190f03d803d603d4190b03d219bb199503d003ce124d1251124f03ca1a1903c8182d03c603c403c203c0193118af03be03bc03ba03b803b603b403b203b1 else 0x4920490048e048c048a04880486048404820480047e047c047a04780476047404720470046e046c046a04680466046404620460045e045c045a04580456045404520450044e044c044a04480446044404420441043e043c043a04380436043404320430042e042c042a175d04280426042404220420041e041c041a04180416)))) else (if page<19 then (if page<16 then (if page<14 then 0x4ec04ea04dd04e904db04e704d9197104d604d513891387138513831309123304d3123d123b123912371235176504d004b904b704cf04cd04cb04b504c804b304c604c404c204c004be04b104bd04af04bb04ad04ab04a7130713051303130112ff04a8192719c704a5120b1209120712051203120104a2049b049804960494 else (if page<15 then 0x5b605b419c919cb195b17ff055b05b2055918d918db05b005ae05ac05aa05a8055705a6175f055505a405a20501055304ff0551054f05a0059f13a713a513a313a1139f18a1059c059a059805961861189318b918bd1a09176b18e71809189b17ef17e3193515e1198104e504e304fb04f904f704e104f404df04f204f004ee else 0x5e605e405e20507197f05e005df13bb13b913b713b513b305dc05da05d805d705d417d91a0f1a2f05d2056705d0056505ce05cc17db05ca05c805c6056305c417951789056105c205c019870505055f0503055d03cd1257125312550f73125905bf05bd13b113af13ad13ab13a9183b18e31801182305ba06ab183905b91875)) else (if page<17 then 0x640063e063c063a0638063606340632163d0630062e17ed062c0511062a0628125b0fd114eb14e91951062406220620061e061c061a06180616061414ed062714ef06130611056d056b0569060e060c060a0608060606040602060005ff05fd05fb1757050d178305f805f605f4050b1a0d05f205f005ee05ec050905ea05e8 else (if page<18 then 0x6a606a406a21a3f169106a115bb15af069e069c069a06980696069406920690068e068c068a06880686068406820680067e067c067a187f06780676050f16cb0675196b14f114f714f514f30670066e066c066a06681a5518c90666066406620660065e065c065a06580656065406520650064e064c064a0648064606440642 else 0x6f006ee06ec06ea06e806e606e406e206e006de06dc06da06d806d606d406d206d01739194306ce06cc06ca15c5057719251903199106c8165d0575166306c606c4165f057306c21a0506c10571056f067314fb14f9004714ff06bd13c513c313c113bf13bd06ba06b806b606b50513051906b206b006ae06ac06a81a1719a9))) else (if page<22 then (if page<20 then 0x7680766076407620760075e075c075a07580756075407520750074e074c074a07480746074407420740073e073c073a051519eb07380736073407320730072e072c072a07280726072407220721071e071c071a07180716071407120710070e070c070a0708070607040702070006fe06fc06fa179719cf06f806f606f406f3 else (if page<21 then 0x7e707e407e207e007de07dc07da07d807d607d407d207d007ce07cc07ca07c807c6076f07c307c407c107bf07bd07bb182b07b807b707b507b307b107af07ad07ab07a807a607a407a207a0079e079c079a07980796079407920790078e078c078a0788076d0786078407820780077d17c9077b0779077e07741a4b0772076a else 0x840083e083c083a08380836083408320830082e082c082a0521051f051d051b082808261a33082408220820081e194b081c081a08180816081408120810080e080c080a0808024b08070fd519e308040802080007fe07fc07fa19791a39195d07f912631261125f125d160907f618c307f407f307f107ef07ed1a0107eb07e9)) else (if page<24 then (if page<23 then 0x8a808a608a408a208a1178b17810413163b089e089c089a0898089608941a1117d108921a470890088f088c088a08880886088408820880087e087c087a08780876087408720870086e199f1a4d1747086c086a17a708680866086408620860085f0579085d085b08590856085408520850084e084d084b0849084608440842 else 0x1999182f0938093713fd13fb13d513d313d1183518d118c11865186f17c117fd0934186d18951813181d183f0fd3184d1661184f08f108ee08ec08ea08e808e608e408e208e008de08dc08da08d808d608d408d208d008ce08cc08ca08c808c608c408c208c008be1a45181b08bc08bb08b808b608b408b208b008ae08ac08aa) else (if page<25 then 0x9720970096e096c096a096809660964096215df15c30b0b096115e5095e095c095a09580956095418731879090d18f518ab18cd0952090b18cb189918cf0950094e18b118b70909094c09070905094a090309480947147914051403140113ff09440901094208ff0940093e08fd093c08fb08f9093a08f708f5199d17b71807 else 0x9d109ce09cc09ca09c809c609c409c209c009be09bc09ba09b809b609b409b209b019fb09af09ac09aa09a809a609a409a209a0099e099c099a09980996099409920990098e098c098a0917098809150913098609110984090f19c515e71613160d160b0983161b098114831481147f147d147b097e097d097a097809760974))))) else (if page<39 then (if page<32 then (if page<29 then (if page<27 then 0xa3c0a1705250a1505230a130a110a3a1a430a391497149514931491148f16af17d718711827181f1a3d1a41049d11ff11f111ef11ed11eb11e9049f0a0d15b515b90a0a0a080a060a040a020a0009fe09fc09fa09f809f609f409f209f009ee09ec09ea09e809e609e409e309e009de09dc09da09d809d609d4196117f909d2 else (if page<28 then 0xa6a0a680a660a640a6216250a610a5e0a5c0a5a0a580a561957184916710581057f0a2b057d057b0a541a07052d0a520a501a3517f1052b0a4e0a4c0a4a0a4914db14d914b314b114af0517196d19cd15b30a290a460a270a250a440a2305290a2105270a1f0a420a4114ad14ab14a9149b149918c717e70a1d0a3e0a1b0a19 else 0xaae150716cd0ad90aad0aaa0aa80aa614e514e314e70aa20aa00a9e0a9c0a9a16b119bd185d091f183717e1091d091b09190a98194d0a970a940a920a9017d31627162b1629159b0a8f162f162d19ed0a8d18a30a8a0a880a860a8419b30a8218a919b919d10a810a7e0a7c0a7a0a790fd70a760a740a720a700a6e0aa50a6d)) else (if page<30 then 0xb0f0b080b060b040b020b000afe0afd17cd16ed0af80af60af40af20af00aee1a3b18bb17410aed0fd917cf0ae80ae6168f0ae40ae20ae00ade1727159f0aeb0add0ada0b3915c70ad60ad40ad20ad015ab0acf17330acc150106bf15030fdb0acb0ac80ac60ac40ac217230abf0abc0aba12650ab90ab616650ab40ab20ab0 else (if page<31 then 0xb6e0b6c19a1053713931391138f138d138b1919190518e90b680b660b640b620b600b5e0b5d0b210b5b0b590b1f0b560b1d0b540b520b500b4e0b4c1a2b004b0b1b0b4a0b190b480b460b170b440b420b40197b198300490b3d0b150b3b0b130b230b1119d719dd16a91a1d1841004d12e912e711d511d311d10b0d0f5b1505 else 0xbb20bb00bae0bac0baa0ba80ba60ba40ba20ba00b9e0b9c0b9a0b981a1f0b96192319ff054d0b2b0587058505830b2900010b270b251949175b19b50589139d139b1399139713951a5719ef19f1192119d904fd0b920b900b8e0b8c0b8a0b88053505330531052f0b7b0b840b820b800b7e0b7c0b770b780b3f0b740b720b70))) else (if page<35 then (if page<33 then 0xc260c240c220c200c1e0c1c1a1b0c1a0c180c160c140c120c100c0e0c0c0c0a0c090c070c050c030c000bfe0bfc0bfa0bf80bf60bf40bf20bf00bee0bec0bea0be80be60be40be20be00bde0bdc19f7191f183d1993040d0bda0bd80bd60bd40bd20bd00bce0bcc0bca0bc90bc70b950bc30bc00bbe0bbc0bba0bb80bb60bb4 else (if page<34 then 0xc7f0c7d0c7b0c780c760c740c720c700c6e0c6c0c6a0c680c660c640c620c600c5e0c5c0c5a0c580c560c541a210c520dad18031a5308f318530925092309210b330b31191b0b2f0b2d092713cf13cd13cb13c913c719f30c4e0c4c0c4a0c480c460c440c420c400c3e0c3c0c3b0c390c370c350c320c300c2e0c2c0c2a0c28 else 0xcfa0cf80cf60cf40cf20cf10cef0ced0ceb0ce90ce70ce50ce30ce00cde0cdc0cda0cd80cd60cd40cd20cd00cce0ccc0cca0cc80cc60cc40cc20cc10cbf0cbc0cba0cb80cb60cb40cb20cb00caf0cad0cab0ca90ca60ca40ca20ca00c9e0c9c0c9a0c980c960c940c920c900c8e0c8c0c8a0c880c860c8418d30c8204110c81)) else (if page<37 then (if page<36 then 0x53b0d770d6f0d750b8705390d6a0d680d660d640d620d600d5e0d5c0d5a0d580d560d540d520d500d4e0d4c0d4a1a510d480d460d440d420d400d3e0d3c0d3a0d380d360d340d320d300d2e0d2c0d2a0d280d260d240d220d200d1e0d1c0d1a0d180d160d140d120d100d0e0d0c0d0a0d080d060d040d020d000cfe16930cfc else 0xe0c0da30e0a0e080e0605470e0405930e020e000dfe0dfc0dfa0dc70df805910df60df40da10dc50d9f0dc3191d0df2058f0df00dee0dec0dea0de80d890de6058d0de40de20d9d0bc50d9b0b6b058b1a0b180f05450d970d950d9305430d870d900d8e05410d8d0d850d8b0d73053f0d830d810d7f053d0d710d7c0d7a0d78) else (if page<38 then 0xe660e640e620e600e5e0e5c0e5a0e580e560e541a291a230e5205950e500e4e1a250dd10e4c0dcd0e4a0dc90da9054b0ac10e480e460e440e420e400e3e17730e3c0e3a0e380e360da50e350e320e300e2e0e2c0e2a0e2816b90e260e240e2219090da70e200e1f0dd30dcf0dcb0e1c0e1a0e180e160e140e1205490e100e0e else 0xee40ee20ee00ede0edd0edb0ed90ed70ed50eb10ed00ece0ecc0eca0ec80ec60ec40ec20ec00ebe0ebc0eba0eb80eb70eb50eb30ead0dd70c510eaa0ea80ea60ea40ea20ea00e9e0e9c0e9a0e980e960e940e9207770e900e8e0e8c0e8a0e880e860e840e820e800e7e0e7c0e7a0e780e760e740e720e700e6e0e6c0e6a0e68)))) else (if page<46 then (if page<42 then (if page<40 then 0xf580f560f540f520f500f4e0f4c0f4a0f480f460f440f420f400f3e0f3c0f3a0f380f360f340f320f300f2e0f2c0f2a0f280f260f240f220f200f1e0f1c0f1a0f180f160f140f120f100f0e0f0c0f0a0f081a4f0dc10f070f050f030f000efe0efc0efa0d990db30db10daf0ef80ef60ef40ef20ef00eee0eec0eea0ee80ee6 else (if page<41 then 0xfc40fc20fc10fbe0fbc0fba0fb80fb60fb40fb20fb00fae0fac0faa0fa80fa60fa40fa20fa009330f630f9e0f610f9c0f5f19450f9a0f980f960f940f920f900f8e0f8c0f8a0f8819e50f8609310f840f820f5d0f80092f0ed30f7e0eaf1887187b0f7c092d19a70f7a0f780dd90f76092b166b0dd50f740b37092919071805 else 0x19f91a311004100210000ffe0ffc0ffa0ff80ff60ff40ff20ff0173116e917eb172f179d0ddf0a0f0ddd0db5194717131a370fee0fec0fea0dbf0fe80fe60fe419e70fe20a350f6d0fe00a330dbd0f6b0dbb0f690fde0a310f670fdc0a2f0db90f650db70d6d0a2d17e9174f0a37148d148b1489148714850fcc0fca0fc80fc6)) else (if page<44 then (if page<43 then 0x109410921090108e108c108a10881086108410821080107e107c107a10781076107410721070106e106c106a10681066106410621060105e105c105a10581056105410521050104e104c104a10481046104410421040103e103c103a10381036103410321030102e102c1010100e100c100a100810060f6f0de10ddb15bd1697 else 0x1180117e117c117a11781176117411721170116e116c116a11681166116411621160115e115c115a11581156115411521150114e114c114a114811381136113411321130112e112c112a11281126112411221120111e111c111a111811161114111210b210b010ae10ac10aa10a810a610a410a210a0109e109c109a10981096) else (if page<45 then 0x126a126812661230122e122c122a12281226122412221220121e121c121a12181216121412121210120e120c11fc11fa11f811f611f411f211c811c611c411c211c011be11bc11ba11b811b611b411b211b011ae11ac11aa11a811a611a411a211a0119e119c119a11981196119411921190118e118c118a1188118611841182 else 0x130e130c130a12e412e212e012de12dc12da12d812d612d412d212d012ce12cc12ca12c812c612c412c212c012be12bc12ba12b812b612b412b212b012ae12ac12aa12a812a612a412a212a0129e129c129a12981296129412921290128e128c128a12881286128412821280127e127c127a12781276127412721270126e126c))) else (if page<49 then (if page<47 then 0x13e213e013de13dc13da13d813d61380137e137c137a13781376137413721370136e136c136a13681366136413621360135e135c135a13581356135413521350134e134c134a13481346134413421340133e133c133a13381336133413321330132e132c132a13281326132413221320131e131c131a13181316131413121310 else (if page<48 then 0x146e146c146a14681466146414621460145e145c145a14581456145414521450144e144c144a14481446144414421440143e143c143a14381436143414321430142e142c142a14281426142414221420141e141c141a14181416141414121410140e140c140a1408140613f813f613f413f213f013ee13ec13ea13e813e613e4 else 0x154e154c154a15481546154415421540153e153c153a15381536153415321530152e152c152a15281526152415221520151e151c151a15181516151415121510150e150c150a150814d614d414d214d014ce14cc14ca14c814c614c414c214c014be14bc14ba14b814b614b414a614a414a214a0149e149c1476147414721470)) else (if page<51 then (if page<50 then 0x1667175315e317551759161916111659160315d115a31654160115cf16071644163f161f164315f901e115cd15bf173515a115f315b615b01596159415921590158e158c158a15881586158415821580157e157c157a15781576157415721570156e156c156a15681566156415621560155e155c155a15581556155415521550 else 0x168315dd169f168515d70afb16a516df1793178f1791179f179b15ad16d1170b17091679170316ff178716d5178d16ee16e616e516fb165b15d516e316d616db16b7077114fd177b177118f316c216c116bd16bf16b215a5164916a716891653164d164b16a316a1168c168a16871621164716801695161715d315a71623167f) else (if page<52 then 0x171f18e418dc171718d6170f1705166f170116fd189e15d916f116f9188e16dd1888164f16d916b51876186a1866167d1858160f160516511657164118321631161d182415f7159d17cb17c7159917c317bf17bb15e9171d171915db167b17b317af17ab16f717b917b517b117ad0f711745174316f3173a17a517a115c11707 else 0x17851799176919d41779177715eb174d17df174b17a9173f173d1715170d15cb17e5171116f516cf16d316eb16c916ad177f169d16c716c5169b169916771675171b163717c51673192e192a163916351615190018fc172b)))))) else 0; (w >>> (16*(i%64))) &&& 65535
theorem outRefEq : outRef = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u19TaggedBank := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u19TaggedBank).symm
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u19Bank2176) i
def newAt : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<53 then (if page<26 then (if page<13 then (if page<6 then (if page<3 then (if page<1 then 0xd2cd2cd2cd2cd2c02e02c02a024d2c00b017016015014d2cd2cd2cd2cd2cd2cd2cd2cd2c0017887a07944942fd1ff1fa1f91f81f712412211e11d11c11b0a80a50a309c09b09909609208f08d05905004e04503a03803503002d02b02901d7e7 else (if page<2 then 0xd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2c0a90a70a6d2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2c09109008e08b083d2c07a079078077076d2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2c05a058057d2cd2cd2cd2cd2cd2cd2c else 0xd2cd2cd2cd2cd2c0b9146145144143d2cd2cd2cd2cd2c13bd2cd2c12dd2cd2cd2c12312112011fd2c11911711610e1152b4d2cd2cd2cd2cd2cd2cd2c1071050fc0fa0f80f70f5d2cd2cd2c0f1d2c0ef0b50ead2cd2cd2cd2cd2cd2cd2c0d5d2c)) else (if page<4 then 0xd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cc6bd2cd2cd2cd2cd2cd2cd2cd2cd2cd2c179d2cd2cd2cd2cd2c16cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2c16116015f15ed2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2c else (if page<5 then 0xd2cd2cd2cd2cd2cd2cd2cd2cd2cd2c1dd1dc1db1dad2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2c55cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2c1b6d2cd2cd2cd2cd2c1a7d2cd2cd2cd2cd2cd2cd2cd2cd2cd2c19c19b19a199d2cd2cd2cd2cd2c else 0xd2c246d2cd2cd2cd2cd2cd2c239238237236235d2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2c21a219218217216d2cd2cd2cd2cd2cd2cd2c1fe1fd1fc1fbd2c1ef1f51ee1ed1ecd2cd2c1e9))) else (if page<9 then (if page<7 then 0x296d2cd2cd2cd2cd2cd2cd2cd2cd2c28c28ad2cd2cd2cd2cd2cd2cd2c26ad2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2c268267266265264d2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2c else (if page<8 then 0xd2cd2cd2cd2c2edd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2c3d5d2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2c2c02bf2be2bd2bc2bb2ba2b92b8d2cd2cd2cd2cd2cd2cd2cd2cd2c2abd2cd2cd2cd2c2a529c else 0xd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2c316d2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2c5b8881d2c814d2cd2cd2cd2cd2cd2c)) else (if page<11 then (if page<10 then 0x3a77d6388387386d2cd2cd2cd2cd2cd2c37c37a38a38938538337d37b379d2c37636fd2c365364363d2cd2cd2cd2cd2cd2c35935736736636236035a358356355d2c35434bd2c27f6a26a9343d2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2c else 0x6ef6ed6ec58e4a84a249d49949841c41b41a3ea3e83e13dd3d83d63b93b73af3ac3a83a63a57ed96894293a91591190d9089048ff8fa7bc7cf7ce7cd7cc6e96e46d06ce6bd6bb5735725715704876da4e748843246140d4084023fc3d93d73a9) else (if page<12 then 0x41141040fd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2c3f9d2cd2cd2c3f0d2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2c3cf3ced2c3c1d2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2c3a3d2cd2cd2cd2c97293893092791f9187e17eb7ea7e96f0 else 0xd2cd2cd2cd2cd2c45f497d2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2c420d2cd2cd2cd2cd2cd2cd2cd2cd2c41e41dd2cd2cd2cd2cd2cd2cd2cd2c)))) else (if page<19 then (if page<16 then (if page<14 then 0xd2cd2cd2cd2cd2cd2c4c0d2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2c49a752492d2cd2cd2c489d2cd2cd2cd2c3c3d2cd2cd2cd2c47ad2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2c else (if page<15 then 0xd2c508506505995d2cd2cc9e52e50dd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2c4d9d2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2c else 0xd2cd2cd2c54fd2cd2c54654554454354154053fd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2c52d52b52a529528d2c52552452352252152051fd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2c)) else (if page<17 then 0xd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2c58f58d58c58bd2cd2cd2cd2cd2c585584583d2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2c55bd2cd2cd2c else (if page<18 then 0x60c6096076066046038645e5d2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2c5c8d2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2c5bbd2cd2cd2cd2cd2cd2cd2cd2c5abd2cd2cd2cd2cd2cd2cd2c else 0xd2c644d2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2c633d2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2c615d2cd2cd2cd2cd2cd2cd2c5fcd2ca2ca19a14a0da07a0285a86286186072c72972872765a65865765565362962461c61a61961760e))) else (if page<22 then (if page<20 then 0xd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2c68ad2cd2cd2cd2cd2cd2cd2cd2c67fd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2c66dd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2c64d64b else (if page<21 then 0xd2cd2cd2c708d2cd2cd2cd2cd2c700d2cd2cd2cd2cd2c6f9d2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2c6e0d2cd2cd2c6cbd2cd2cd2c6b6a49a5da5aa54a51a4c6ee6d66d46d36d16cf6cd6c36c16c06be6bc6ba6b9a6c6a1d2cd2cd2cd2cd2cd2c else 0xd2c778cbad2cd2cd2cd2cd2cd2c76c760d2cd2cd2cd2cd2cd2c75fd2c73cd2cd2cd2cd2c756d2c74fd2cd2cd2cd2c967749d2cd2c745d2cd2cd2cd2cd2c73bd2cd2cd2c701d2cd2cd2cd2cd2cd2c724d2cd2cd2c71b717d2cd2cd2cd2cd2c70c)) else (if page<24 then (if page<23 then 0xd2cd2c7cbd2c7c5d2cd2cd2cd2cd2c919d2cd2cd2cd2cd2cd2c7ad7ab7aad2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2c7c379379175da0301e85f85e85c85b7ec7e87e67e578f7ac7a97a779f79d79a79279078e77f782634d2cd2cd2cd2cd2c else 0xd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2c80a80991b807d2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2c808d2cd2cd2cd2cd2cd2c8fbd2cd2cd2c) else (if page<25 then 0x87f87e87dd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2c9a3d2cd2cd2cd2cd2cd2cd2cd2cd2cd2c849848847846d2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2c82f82e82d82cd2c else 0xd2cd2cd2cd2cd2cd2cd2c8ba8b98b88b78b68b58b48b3d2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2c8a28a1d2cd2cd2cd2cd2cd2cd2c899898897896d2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2c880))))) else (if page<39 then (if page<32 then (if page<29 then (if page<27 then 0x905d2cd2cd2c8fe8fc9099038fda4dd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2c else (if page<28 then 0xd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2ca83a6da6ba82a099a4a0594b96e94a96c94996a93292c92a9d5a63a59a57a50a4ea6a9cc9cb9ca86705396994e95b93e92d92b91c91a9cd914913912d2cd2c90c90a92191090b907906 else 0xd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2c95ad2cd2cd2cd2cd2cd2cd2cd2cd2cd2c94cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2c)) else (if page<30 then 0xd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2c9bb9ba9b99b89b7a13d2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2c9a89a79a69b6a119a5d2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2c else (if page<31 then 0xd2cd2cd2cd2cd2cd2c3d1cc8a84a5ca58a56a53a4fa2ba29a27a16781d2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2c9d49d39d2d2c else 0xd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2c75076b70755a5e942e2fed2cd2cd2cd2cd2cd2ca3dd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2c))) else (if page<35 then (if page<33 then 0xd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2c07207107008a08908808708602302202102001fd2cd2cd2cd2cd2cd2cd2cd2cd2c else (if page<34 then 0x29a29929829729d17817717617517417313a13913813713613511411311211111010f0d40d30d20d10d00cf0750740731b101301201101000fd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2c else 0xd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2c242241240215214213212d2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2c1f11f01b51b41b31b221121029b)) else (if page<37 then (if page<36 then 0x6a8d2cd2cd2cd2cd2cd2c6a76a66a56a46a32a42a32a22a12a029f2452442437857847831f41f31f2d2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2c else 0xd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2c74654e54d54c54b42f3d03d43d23d32d32d22d42aa2ac2ad26b28028228136e36d36c36b36a370d2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2c34a349348347346345) else (if page<38 then 0x34f0e90e80e70e60e508208108007f07e787786d2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2c else 0xd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2c371353352351350)))) else (if page<46 then (if page<42 then (if page<40 then 0x6105fb5fad2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2c5f95f85f785985885785685549149048f48e48d3f83f73f63f53f43cd3cc3cb3ca3c93a23a13a039f39e7e07df7de7dd7dc7bb7ba7b97b87b7375374373372d2c else (if page<41 then 0x648647646614d2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2c613612611 else 0x493c9d49649545c45b45a45d41f42142d42c7357377361cb1cc1cd6df6ded2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2c6dd6dc6db6ca6c96c8d2cd2cd2cd2cd2cd2c6c76c66b56b46b36b26b1a48a47a46a45a4464a649)) else (if page<44 then (if page<43 then 0xd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2c73e780751753 else 0x3101901cc6ccdd147c6601b0eb2fcd25cd5651632c7d38c636cbecd2cf4cbbca3c83c76c72c6ad1c0ec75c4a9635cc1c69a8147969fd2c6a06d7d2c478cb2757184c82c94c75c67761cdc71ccd9d2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2cd2c) else (if page<45 then 0xc80ce8cd1caed0dd0cd086f1cf8056a0628bc7f7434a15e749e4a3ca4c78ce3d2cc90ce4ceec8fc8ec93c87d2cc6dce2c6f4375b7d05d0ad04125ce071a71971e71d71f6fac81c88c6ecdf64cc7ac84d03650c79ce664f64e54ac71ce5c77c73 else 0xcaccf6ca5cf2ccdd19cc5cf3d2c776d16a71d2cca6ca20d6cb8cf0ca0cedd2ccaad17cb1d1873d460d15d11d10d2cc98c96c970ed953c9fcecd2c72f6b0d140bf78bc92cb9c8dc8ccbdd12d0fd0ea80c858c147b767d2cd2cc91c89cbccbfd2c))) else (if page<49 then (if page<47 then 0xd130b4c9cd27d26275960c9b0cd048393d2904736905502f3ad30a7e3c7b40ec7cc7e0e3a4ad24d2209d598cc7cc676dd20d1fd2c4ae01ac68755a72a6f0b0d0000676205f74a046cffcd4d0bcd3cfcd1ea68d1acfad1dcb0cafcc0cf9cadcf7 else (if page<48 then 0x3ba5f00da68106a0d90036e538f434a70a4b6c4d1b38e72ad230cb3e53ee6af08c7205af76a777cdb507cdad09cd85f1cd7054cd6ccc601ccbcd0ccaccfcc9cced21595cc305ecc2cb4a6ecb3d2a4c53dfcb7cb5cb6ca95ba3decabd2b40c5b9 else 0x464042a0f62ad2c3c062b6ae5f25eed2c2f6d2c5f314139814072d127d2c06b0e08630db5e65e807b6f20bc2000857895ea8163c83c272b5f6d2c2635fe2ce5271326add2c3c51306ac5eb5ca0b60c30c45ec0d7916005126391600a008663c6)) else (if page<51 then (if page<50 then 0xd2c0ee2721be628c9a26d03e29e20b7b4392d2c3c703f0fbd2c3b53b6d2c2f18835f56216266234536c51af5485f40fe39576e39661d26c10361e2c812b62770f1bc03d71639dd2c1343906221025ed397206d2c1060f9d2ca100fd1040f6 else 0x3fb05c7965521a91c205d3780c76d945e2050b805b0436821c15503bb2046f30c220342b1c07255687e4a69a264ad05202702602507c10d38d0cc2c9d2c1c9d2c12834d4a77ef7d881792985d7b604127d03b12e2de2fa2da94fa017b54a6d2c) else (if page<52 then 0x7ee1de66ea7f8181c78547d97da7184e620ea5fa1b55920f0c878c1317d778dd2c27670d4c46d83bc3bd34c65205111810872e2d870e0c97e27110c60c103c274480a0c0d80e47bd59a6022775ff1722d78154a50440281bf1b73da0c579538b else 0x7db4548658e89d65995021ae5ad5cb6b76aa47c6ab76f551a676e656da7e3ec0bb7a19751a896f9748697f178a8392d04810840405b03ed4079173946ea49b207542)))))) else 0; (w >>> (12*(i%64))) &&& 4095
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem routePg0 : ∀ k : Fin 64, outRef (0+k.val)%2≠0 → outRef (0+k.val)/2<3372 ∧ newAt (outRef (0+k.val)/2)=(0+k.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem routePg64 : ∀ k : Fin 64, outRef (64+k.val)%2≠0 → outRef (64+k.val)/2<3372 ∧ newAt (outRef (64+k.val)/2)=(64+k.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem routePg128 : ∀ k : Fin 64, outRef (128+k.val)%2≠0 → outRef (128+k.val)/2<3372 ∧ newAt (outRef (128+k.val)/2)=(128+k.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem routePg192 : ∀ k : Fin 64, outRef (192+k.val)%2≠0 → outRef (192+k.val)/2<3372 ∧ newAt (outRef (192+k.val)/2)=(192+k.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem routePg256 : ∀ k : Fin 64, outRef (256+k.val)%2≠0 → outRef (256+k.val)/2<3372 ∧ newAt (outRef (256+k.val)/2)=(256+k.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem routePg320 : ∀ k : Fin 64, outRef (320+k.val)%2≠0 → outRef (320+k.val)/2<3372 ∧ newAt (outRef (320+k.val)/2)=(320+k.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem routePg384 : ∀ k : Fin 64, outRef (384+k.val)%2≠0 → outRef (384+k.val)/2<3372 ∧ newAt (outRef (384+k.val)/2)=(384+k.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem routePg448 : ∀ k : Fin 64, outRef (448+k.val)%2≠0 → outRef (448+k.val)/2<3372 ∧ newAt (outRef (448+k.val)/2)=(448+k.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem routePg512 : ∀ k : Fin 64, outRef (512+k.val)%2≠0 → outRef (512+k.val)/2<3372 ∧ newAt (outRef (512+k.val)/2)=(512+k.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem routePg576 : ∀ k : Fin 64, outRef (576+k.val)%2≠0 → outRef (576+k.val)/2<3372 ∧ newAt (outRef (576+k.val)/2)=(576+k.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem routePg640 : ∀ k : Fin 64, outRef (640+k.val)%2≠0 → outRef (640+k.val)/2<3372 ∧ newAt (outRef (640+k.val)/2)=(640+k.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem routePg704 : ∀ k : Fin 64, outRef (704+k.val)%2≠0 → outRef (704+k.val)/2<3372 ∧ newAt (outRef (704+k.val)/2)=(704+k.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem routePg768 : ∀ k : Fin 64, outRef (768+k.val)%2≠0 → outRef (768+k.val)/2<3372 ∧ newAt (outRef (768+k.val)/2)=(768+k.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem routePg832 : ∀ k : Fin 64, outRef (832+k.val)%2≠0 → outRef (832+k.val)/2<3372 ∧ newAt (outRef (832+k.val)/2)=(832+k.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem routePg896 : ∀ k : Fin 64, outRef (896+k.val)%2≠0 → outRef (896+k.val)/2<3372 ∧ newAt (outRef (896+k.val)/2)=(896+k.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem routePg960 : ∀ k : Fin 64, outRef (960+k.val)%2≠0 → outRef (960+k.val)/2<3372 ∧ newAt (outRef (960+k.val)/2)=(960+k.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem routePg1024 : ∀ k : Fin 64, outRef (1024+k.val)%2≠0 → outRef (1024+k.val)/2<3372 ∧ newAt (outRef (1024+k.val)/2)=(1024+k.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem routePg1088 : ∀ k : Fin 64, outRef (1088+k.val)%2≠0 → outRef (1088+k.val)/2<3372 ∧ newAt (outRef (1088+k.val)/2)=(1088+k.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem routePg1152 : ∀ k : Fin 64, outRef (1152+k.val)%2≠0 → outRef (1152+k.val)/2<3372 ∧ newAt (outRef (1152+k.val)/2)=(1152+k.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem routePg1216 : ∀ k : Fin 64, outRef (1216+k.val)%2≠0 → outRef (1216+k.val)/2<3372 ∧ newAt (outRef (1216+k.val)/2)=(1216+k.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem routePg1280 : ∀ k : Fin 64, outRef (1280+k.val)%2≠0 → outRef (1280+k.val)/2<3372 ∧ newAt (outRef (1280+k.val)/2)=(1280+k.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem routePg1344 : ∀ k : Fin 64, outRef (1344+k.val)%2≠0 → outRef (1344+k.val)/2<3372 ∧ newAt (outRef (1344+k.val)/2)=(1344+k.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem routePg1408 : ∀ k : Fin 64, outRef (1408+k.val)%2≠0 → outRef (1408+k.val)/2<3372 ∧ newAt (outRef (1408+k.val)/2)=(1408+k.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem routePg1472 : ∀ k : Fin 64, outRef (1472+k.val)%2≠0 → outRef (1472+k.val)/2<3372 ∧ newAt (outRef (1472+k.val)/2)=(1472+k.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem routePg1536 : ∀ k : Fin 64, outRef (1536+k.val)%2≠0 → outRef (1536+k.val)/2<3372 ∧ newAt (outRef (1536+k.val)/2)=(1536+k.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem routePg1600 : ∀ k : Fin 64, outRef (1600+k.val)%2≠0 → outRef (1600+k.val)/2<3372 ∧ newAt (outRef (1600+k.val)/2)=(1600+k.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem routePg1664 : ∀ k : Fin 64, outRef (1664+k.val)%2≠0 → outRef (1664+k.val)/2<3372 ∧ newAt (outRef (1664+k.val)/2)=(1664+k.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem routePg1728 : ∀ k : Fin 64, outRef (1728+k.val)%2≠0 → outRef (1728+k.val)/2<3372 ∧ newAt (outRef (1728+k.val)/2)=(1728+k.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem routePg1792 : ∀ k : Fin 64, outRef (1792+k.val)%2≠0 → outRef (1792+k.val)/2<3372 ∧ newAt (outRef (1792+k.val)/2)=(1792+k.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem routePg1856 : ∀ k : Fin 64, outRef (1856+k.val)%2≠0 → outRef (1856+k.val)/2<3372 ∧ newAt (outRef (1856+k.val)/2)=(1856+k.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem routePg1920 : ∀ k : Fin 64, outRef (1920+k.val)%2≠0 → outRef (1920+k.val)/2<3372 ∧ newAt (outRef (1920+k.val)/2)=(1920+k.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem routePg1984 : ∀ k : Fin 64, outRef (1984+k.val)%2≠0 → outRef (1984+k.val)/2<3372 ∧ newAt (outRef (1984+k.val)/2)=(1984+k.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem routePg2048 : ∀ k : Fin 64, outRef (2048+k.val)%2≠0 → outRef (2048+k.val)/2<3372 ∧ newAt (outRef (2048+k.val)/2)=(2048+k.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem routePg2112 : ∀ k : Fin 64, outRef (2112+k.val)%2≠0 → outRef (2112+k.val)/2<3372 ∧ newAt (outRef (2112+k.val)/2)=(2112+k.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem routePg2176 : ∀ k : Fin 64, outRef (2176+k.val)%2≠0 → outRef (2176+k.val)/2<3372 ∧ newAt (outRef (2176+k.val)/2)=(2176+k.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem routePg2240 : ∀ k : Fin 64, outRef (2240+k.val)%2≠0 → outRef (2240+k.val)/2<3372 ∧ newAt (outRef (2240+k.val)/2)=(2240+k.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem routePg2304 : ∀ k : Fin 64, outRef (2304+k.val)%2≠0 → outRef (2304+k.val)/2<3372 ∧ newAt (outRef (2304+k.val)/2)=(2304+k.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem routePg2368 : ∀ k : Fin 64, outRef (2368+k.val)%2≠0 → outRef (2368+k.val)/2<3372 ∧ newAt (outRef (2368+k.val)/2)=(2368+k.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem routePg2432 : ∀ k : Fin 64, outRef (2432+k.val)%2≠0 → outRef (2432+k.val)/2<3372 ∧ newAt (outRef (2432+k.val)/2)=(2432+k.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem routePg2496 : ∀ k : Fin 64, outRef (2496+k.val)%2≠0 → outRef (2496+k.val)/2<3372 ∧ newAt (outRef (2496+k.val)/2)=(2496+k.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem routePg2560 : ∀ k : Fin 64, outRef (2560+k.val)%2≠0 → outRef (2560+k.val)/2<3372 ∧ newAt (outRef (2560+k.val)/2)=(2560+k.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem routePg2624 : ∀ k : Fin 64, outRef (2624+k.val)%2≠0 → outRef (2624+k.val)/2<3372 ∧ newAt (outRef (2624+k.val)/2)=(2624+k.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem routePg2688 : ∀ k : Fin 64, outRef (2688+k.val)%2≠0 → outRef (2688+k.val)/2<3372 ∧ newAt (outRef (2688+k.val)/2)=(2688+k.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem routePg2752 : ∀ k : Fin 64, outRef (2752+k.val)%2≠0 → outRef (2752+k.val)/2<3372 ∧ newAt (outRef (2752+k.val)/2)=(2752+k.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem routePg2816 : ∀ k : Fin 64, outRef (2816+k.val)%2≠0 → outRef (2816+k.val)/2<3372 ∧ newAt (outRef (2816+k.val)/2)=(2816+k.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem routePg2880 : ∀ k : Fin 64, outRef (2880+k.val)%2≠0 → outRef (2880+k.val)/2<3372 ∧ newAt (outRef (2880+k.val)/2)=(2880+k.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem routePg2944 : ∀ k : Fin 64, outRef (2944+k.val)%2≠0 → outRef (2944+k.val)/2<3372 ∧ newAt (outRef (2944+k.val)/2)=(2944+k.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem routePg3008 : ∀ k : Fin 64, outRef (3008+k.val)%2≠0 → outRef (3008+k.val)/2<3372 ∧ newAt (outRef (3008+k.val)/2)=(3008+k.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem routePg3072 : ∀ k : Fin 64, outRef (3072+k.val)%2≠0 → outRef (3072+k.val)/2<3372 ∧ newAt (outRef (3072+k.val)/2)=(3072+k.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem routePg3136 : ∀ k : Fin 64, outRef (3136+k.val)%2≠0 → outRef (3136+k.val)/2<3372 ∧ newAt (outRef (3136+k.val)/2)=(3136+k.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem routePg3200 : ∀ k : Fin 64, outRef (3200+k.val)%2≠0 → outRef (3200+k.val)/2<3372 ∧ newAt (outRef (3200+k.val)/2)=(3200+k.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem routePg3264 : ∀ k : Fin 64, outRef (3264+k.val)%2≠0 → outRef (3264+k.val)/2<3372 ∧ newAt (outRef (3264+k.val)/2)=(3264+k.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem routePg3328 : ∀ k : Fin 44, outRef (3328+k.val)%2≠0 → outRef (3328+k.val)/2<3372 ∧ newAt (outRef (3328+k.val)/2)=(3328+k.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem routeEq (i : Nat) (hi : i<3372) : outRef (i)%2≠0 → outRef (i)/2<3372 ∧ newAt (outRef (i)/2)=(i) := by
  by_cases hh26 : i<1664
  · by_cases hh13 : i<832
    · by_cases hh6 : i<384
      · by_cases hh3 : i<192
        · by_cases hh1 : i<64
          · have h := routePg0 ⟨i-0,by omega⟩
            rw [show 0+(i-0)=i by omega] at h
            exact h
          · by_cases hh2 : i<128
            · have h := routePg64 ⟨i-64,by omega⟩
              rw [show 64+(i-64)=i by omega] at h
              exact h
            · have h := routePg128 ⟨i-128,by omega⟩
              rw [show 128+(i-128)=i by omega] at h
              exact h
        · by_cases hh4 : i<256
          · have h := routePg192 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · by_cases hh5 : i<320
            · have h := routePg256 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
            · have h := routePg320 ⟨i-320,by omega⟩
              rw [show 320+(i-320)=i by omega] at h
              exact h
      · by_cases hh9 : i<576
        · by_cases hh7 : i<448
          · have h := routePg384 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
          · by_cases hh8 : i<512
            · have h := routePg448 ⟨i-448,by omega⟩
              rw [show 448+(i-448)=i by omega] at h
              exact h
            · have h := routePg512 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
        · by_cases hh11 : i<704
          · by_cases hh10 : i<640
            · have h := routePg576 ⟨i-576,by omega⟩
              rw [show 576+(i-576)=i by omega] at h
              exact h
            · have h := routePg640 ⟨i-640,by omega⟩
              rw [show 640+(i-640)=i by omega] at h
              exact h
          · by_cases hh12 : i<768
            · have h := routePg704 ⟨i-704,by omega⟩
              rw [show 704+(i-704)=i by omega] at h
              exact h
            · have h := routePg768 ⟨i-768,by omega⟩
              rw [show 768+(i-768)=i by omega] at h
              exact h
    · by_cases hh19 : i<1216
      · by_cases hh16 : i<1024
        · by_cases hh14 : i<896
          · have h := routePg832 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
          · by_cases hh15 : i<960
            · have h := routePg896 ⟨i-896,by omega⟩
              rw [show 896+(i-896)=i by omega] at h
              exact h
            · have h := routePg960 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
        · by_cases hh17 : i<1088
          · have h := routePg1024 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
          · by_cases hh18 : i<1152
            · have h := routePg1088 ⟨i-1088,by omega⟩
              rw [show 1088+(i-1088)=i by omega] at h
              exact h
            · have h := routePg1152 ⟨i-1152,by omega⟩
              rw [show 1152+(i-1152)=i by omega] at h
              exact h
      · by_cases hh22 : i<1408
        · by_cases hh20 : i<1280
          · have h := routePg1216 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
          · by_cases hh21 : i<1344
            · have h := routePg1280 ⟨i-1280,by omega⟩
              rw [show 1280+(i-1280)=i by omega] at h
              exact h
            · have h := routePg1344 ⟨i-1344,by omega⟩
              rw [show 1344+(i-1344)=i by omega] at h
              exact h
        · by_cases hh24 : i<1536
          · by_cases hh23 : i<1472
            · have h := routePg1408 ⟨i-1408,by omega⟩
              rw [show 1408+(i-1408)=i by omega] at h
              exact h
            · have h := routePg1472 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
          · by_cases hh25 : i<1600
            · have h := routePg1536 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
            · have h := routePg1600 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
  · by_cases hh39 : i<2496
    · by_cases hh32 : i<2048
      · by_cases hh29 : i<1856
        · by_cases hh27 : i<1728
          · have h := routePg1664 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · by_cases hh28 : i<1792
            · have h := routePg1728 ⟨i-1728,by omega⟩
              rw [show 1728+(i-1728)=i by omega] at h
              exact h
            · have h := routePg1792 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
        · by_cases hh30 : i<1920
          · have h := routePg1856 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
          · by_cases hh31 : i<1984
            · have h := routePg1920 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
            · have h := routePg1984 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
      · by_cases hh35 : i<2240
        · by_cases hh33 : i<2112
          · have h := routePg2048 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
          · by_cases hh34 : i<2176
            · have h := routePg2112 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
            · have h := routePg2176 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
        · by_cases hh37 : i<2368
          · by_cases hh36 : i<2304
            · have h := routePg2240 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
            · have h := routePg2304 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
          · by_cases hh38 : i<2432
            · have h := routePg2368 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
            · have h := routePg2432 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
    · by_cases hh46 : i<2944
      · by_cases hh42 : i<2688
        · by_cases hh40 : i<2560
          · have h := routePg2496 ⟨i-2496,by omega⟩
            rw [show 2496+(i-2496)=i by omega] at h
            exact h
          · by_cases hh41 : i<2624
            · have h := routePg2560 ⟨i-2560,by omega⟩
              rw [show 2560+(i-2560)=i by omega] at h
              exact h
            · have h := routePg2624 ⟨i-2624,by omega⟩
              rw [show 2624+(i-2624)=i by omega] at h
              exact h
        · by_cases hh44 : i<2816
          · by_cases hh43 : i<2752
            · have h := routePg2688 ⟨i-2688,by omega⟩
              rw [show 2688+(i-2688)=i by omega] at h
              exact h
            · have h := routePg2752 ⟨i-2752,by omega⟩
              rw [show 2752+(i-2752)=i by omega] at h
              exact h
          · by_cases hh45 : i<2880
            · have h := routePg2816 ⟨i-2816,by omega⟩
              rw [show 2816+(i-2816)=i by omega] at h
              exact h
            · have h := routePg2880 ⟨i-2880,by omega⟩
              rw [show 2880+(i-2880)=i by omega] at h
              exact h
      · by_cases hh49 : i<3136
        · by_cases hh47 : i<3008
          · have h := routePg2944 ⟨i-2944,by omega⟩
            rw [show 2944+(i-2944)=i by omega] at h
            exact h
          · by_cases hh48 : i<3072
            · have h := routePg3008 ⟨i-3008,by omega⟩
              rw [show 3008+(i-3008)=i by omega] at h
              exact h
            · have h := routePg3072 ⟨i-3072,by omega⟩
              rw [show 3072+(i-3072)=i by omega] at h
              exact h
        · by_cases hh51 : i<3264
          · by_cases hh50 : i<3200
            · have h := routePg3136 ⟨i-3136,by omega⟩
              rw [show 3136+(i-3136)=i by omega] at h
              exact h
            · have h := routePg3200 ⟨i-3200,by omega⟩
              rw [show 3200+(i-3200)=i by omega] at h
              exact h
          · by_cases hh52 : i<3328
            · have h := routePg3264 ⟨i-3264,by omega⟩
              rw [show 3264+(i-3264)=i by omega] at h
              exact h
            · have h := routePg3328 ⟨i-3328,by omega⟩
              rw [show 3328+(i-3328)=i by omega] at h
              exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg0 : ∀ k : Fin 64, newAt (0+k.val)<3372 → wantedMask (newAt (0+k.val))=get4 s21 (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u19Bank2176]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg64 : ∀ k : Fin 64, newAt (64+k.val)<3372 → wantedMask (newAt (64+k.val))=get4 s21 (64+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u19Bank2176]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg128 : ∀ k : Fin 64, newAt (128+k.val)<3372 → wantedMask (newAt (128+k.val))=get4 s21 (128+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u19Bank2176]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg192 : ∀ k : Fin 64, newAt (192+k.val)<3372 → wantedMask (newAt (192+k.val))=get4 s21 (192+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u19Bank2176]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg256 : ∀ k : Fin 64, newAt (256+k.val)<3372 → wantedMask (newAt (256+k.val))=get4 s21 (256+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u19Bank2176]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg320 : ∀ k : Fin 64, newAt (320+k.val)<3372 → wantedMask (newAt (320+k.val))=get4 s21 (320+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u19Bank2176]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg384 : ∀ k : Fin 64, newAt (384+k.val)<3372 → wantedMask (newAt (384+k.val))=get4 s21 (384+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u19Bank2176]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg448 : ∀ k : Fin 64, newAt (448+k.val)<3372 → wantedMask (newAt (448+k.val))=get4 s21 (448+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u19Bank2176]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg512 : ∀ k : Fin 64, newAt (512+k.val)<3372 → wantedMask (newAt (512+k.val))=get4 s21 (512+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u19Bank2176]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg576 : ∀ k : Fin 64, newAt (576+k.val)<3372 → wantedMask (newAt (576+k.val))=get4 s21 (576+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u19Bank2176]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg640 : ∀ k : Fin 64, newAt (640+k.val)<3372 → wantedMask (newAt (640+k.val))=get4 s21 (640+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u19Bank2176]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg704 : ∀ k : Fin 64, newAt (704+k.val)<3372 → wantedMask (newAt (704+k.val))=get4 s21 (704+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u19Bank2176]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg768 : ∀ k : Fin 64, newAt (768+k.val)<3372 → wantedMask (newAt (768+k.val))=get4 s21 (768+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u19Bank2176]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg832 : ∀ k : Fin 64, newAt (832+k.val)<3372 → wantedMask (newAt (832+k.val))=get4 s21 (832+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u19Bank2176]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg896 : ∀ k : Fin 64, newAt (896+k.val)<3372 → wantedMask (newAt (896+k.val))=get4 s21 (896+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u19Bank2176]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg960 : ∀ k : Fin 64, newAt (960+k.val)<3372 → wantedMask (newAt (960+k.val))=get4 s21 (960+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u19Bank2176]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg1024 : ∀ k : Fin 64, newAt (1024+k.val)<3372 → wantedMask (newAt (1024+k.val))=get4 s21 (1024+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u19Bank2176]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg1088 : ∀ k : Fin 64, newAt (1088+k.val)<3372 → wantedMask (newAt (1088+k.val))=get4 s21 (1088+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u19Bank2176]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg1152 : ∀ k : Fin 64, newAt (1152+k.val)<3372 → wantedMask (newAt (1152+k.val))=get4 s21 (1152+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u19Bank2176]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg1216 : ∀ k : Fin 64, newAt (1216+k.val)<3372 → wantedMask (newAt (1216+k.val))=get4 s21 (1216+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u19Bank2176]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg1280 : ∀ k : Fin 64, newAt (1280+k.val)<3372 → wantedMask (newAt (1280+k.val))=get4 s21 (1280+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u19Bank2176]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg1344 : ∀ k : Fin 64, newAt (1344+k.val)<3372 → wantedMask (newAt (1344+k.val))=get4 s21 (1344+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u19Bank2176]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg1408 : ∀ k : Fin 64, newAt (1408+k.val)<3372 → wantedMask (newAt (1408+k.val))=get4 s21 (1408+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u19Bank2176]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg1472 : ∀ k : Fin 64, newAt (1472+k.val)<3372 → wantedMask (newAt (1472+k.val))=get4 s21 (1472+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u19Bank2176]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg1536 : ∀ k : Fin 64, newAt (1536+k.val)<3372 → wantedMask (newAt (1536+k.val))=get4 s21 (1536+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u19Bank2176]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg1600 : ∀ k : Fin 64, newAt (1600+k.val)<3372 → wantedMask (newAt (1600+k.val))=get4 s21 (1600+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u19Bank2176]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg1664 : ∀ k : Fin 64, newAt (1664+k.val)<3372 → wantedMask (newAt (1664+k.val))=get4 s21 (1664+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u19Bank2176]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg1728 : ∀ k : Fin 64, newAt (1728+k.val)<3372 → wantedMask (newAt (1728+k.val))=get4 s21 (1728+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u19Bank2176]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg1792 : ∀ k : Fin 64, newAt (1792+k.val)<3372 → wantedMask (newAt (1792+k.val))=get4 s21 (1792+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u19Bank2176]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg1856 : ∀ k : Fin 64, newAt (1856+k.val)<3372 → wantedMask (newAt (1856+k.val))=get4 s21 (1856+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u19Bank2176]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg1920 : ∀ k : Fin 64, newAt (1920+k.val)<3372 → wantedMask (newAt (1920+k.val))=get4 s21 (1920+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u19Bank2176]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg1984 : ∀ k : Fin 64, newAt (1984+k.val)<3372 → wantedMask (newAt (1984+k.val))=get4 s21 (1984+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u19Bank2176]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg2048 : ∀ k : Fin 64, newAt (2048+k.val)<3372 → wantedMask (newAt (2048+k.val))=get4 s21 (2048+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u19Bank2176]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg2112 : ∀ k : Fin 64, newAt (2112+k.val)<3372 → wantedMask (newAt (2112+k.val))=get4 s21 (2112+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u19Bank2176]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg2176 : ∀ k : Fin 64, newAt (2176+k.val)<3372 → wantedMask (newAt (2176+k.val))=get4 s21 (2176+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u19Bank2176]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg2240 : ∀ k : Fin 64, newAt (2240+k.val)<3372 → wantedMask (newAt (2240+k.val))=get4 s21 (2240+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u19Bank2176]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg2304 : ∀ k : Fin 64, newAt (2304+k.val)<3372 → wantedMask (newAt (2304+k.val))=get4 s21 (2304+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u19Bank2176]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg2368 : ∀ k : Fin 64, newAt (2368+k.val)<3372 → wantedMask (newAt (2368+k.val))=get4 s21 (2368+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u19Bank2176]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg2432 : ∀ k : Fin 64, newAt (2432+k.val)<3372 → wantedMask (newAt (2432+k.val))=get4 s21 (2432+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u19Bank2176]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg2496 : ∀ k : Fin 64, newAt (2496+k.val)<3372 → wantedMask (newAt (2496+k.val))=get4 s21 (2496+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u19Bank2176]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg2560 : ∀ k : Fin 64, newAt (2560+k.val)<3372 → wantedMask (newAt (2560+k.val))=get4 s21 (2560+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u19Bank2176]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg2624 : ∀ k : Fin 64, newAt (2624+k.val)<3372 → wantedMask (newAt (2624+k.val))=get4 s21 (2624+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u19Bank2176]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg2688 : ∀ k : Fin 64, newAt (2688+k.val)<3372 → wantedMask (newAt (2688+k.val))=get4 s21 (2688+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u19Bank2176]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg2752 : ∀ k : Fin 64, newAt (2752+k.val)<3372 → wantedMask (newAt (2752+k.val))=get4 s21 (2752+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u19Bank2176]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg2816 : ∀ k : Fin 64, newAt (2816+k.val)<3372 → wantedMask (newAt (2816+k.val))=get4 s21 (2816+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u19Bank2176]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg2880 : ∀ k : Fin 64, newAt (2880+k.val)<3372 → wantedMask (newAt (2880+k.val))=get4 s21 (2880+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u19Bank2176]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg2944 : ∀ k : Fin 64, newAt (2944+k.val)<3372 → wantedMask (newAt (2944+k.val))=get4 s21 (2944+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u19Bank2176]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg3008 : ∀ k : Fin 64, newAt (3008+k.val)<3372 → wantedMask (newAt (3008+k.val))=get4 s21 (3008+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u19Bank2176]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg3072 : ∀ k : Fin 64, newAt (3072+k.val)<3372 → wantedMask (newAt (3072+k.val))=get4 s21 (3072+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u19Bank2176]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg3136 : ∀ k : Fin 64, newAt (3136+k.val)<3372 → wantedMask (newAt (3136+k.val))=get4 s21 (3136+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u19Bank2176]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg3200 : ∀ k : Fin 64, newAt (3200+k.val)<3372 → wantedMask (newAt (3200+k.val))=get4 s21 (3200+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u19Bank2176]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg3264 : ∀ k : Fin 64, newAt (3264+k.val)<3372 → wantedMask (newAt (3264+k.val))=get4 s21 (3264+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u19Bank2176]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newPg3328 : ∀ k : Fin 44, newAt (3328+k.val)<3372 → wantedMask (newAt (3328+k.val))=get4 s21 (3328+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.u19Bank2176]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem newEq (i : Nat) (hi : i<3372) : newAt (i)<3372 → wantedMask (newAt (i))=get4 s21 (i) := by
  by_cases hh26 : i<1664
  · by_cases hh13 : i<832
    · by_cases hh6 : i<384
      · by_cases hh3 : i<192
        · by_cases hh1 : i<64
          · have h := newPg0 ⟨i-0,by omega⟩
            rw [show 0+(i-0)=i by omega] at h
            exact h
          · by_cases hh2 : i<128
            · have h := newPg64 ⟨i-64,by omega⟩
              rw [show 64+(i-64)=i by omega] at h
              exact h
            · have h := newPg128 ⟨i-128,by omega⟩
              rw [show 128+(i-128)=i by omega] at h
              exact h
        · by_cases hh4 : i<256
          · have h := newPg192 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · by_cases hh5 : i<320
            · have h := newPg256 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
            · have h := newPg320 ⟨i-320,by omega⟩
              rw [show 320+(i-320)=i by omega] at h
              exact h
      · by_cases hh9 : i<576
        · by_cases hh7 : i<448
          · have h := newPg384 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
          · by_cases hh8 : i<512
            · have h := newPg448 ⟨i-448,by omega⟩
              rw [show 448+(i-448)=i by omega] at h
              exact h
            · have h := newPg512 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
        · by_cases hh11 : i<704
          · by_cases hh10 : i<640
            · have h := newPg576 ⟨i-576,by omega⟩
              rw [show 576+(i-576)=i by omega] at h
              exact h
            · have h := newPg640 ⟨i-640,by omega⟩
              rw [show 640+(i-640)=i by omega] at h
              exact h
          · by_cases hh12 : i<768
            · have h := newPg704 ⟨i-704,by omega⟩
              rw [show 704+(i-704)=i by omega] at h
              exact h
            · have h := newPg768 ⟨i-768,by omega⟩
              rw [show 768+(i-768)=i by omega] at h
              exact h
    · by_cases hh19 : i<1216
      · by_cases hh16 : i<1024
        · by_cases hh14 : i<896
          · have h := newPg832 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
          · by_cases hh15 : i<960
            · have h := newPg896 ⟨i-896,by omega⟩
              rw [show 896+(i-896)=i by omega] at h
              exact h
            · have h := newPg960 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
        · by_cases hh17 : i<1088
          · have h := newPg1024 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
          · by_cases hh18 : i<1152
            · have h := newPg1088 ⟨i-1088,by omega⟩
              rw [show 1088+(i-1088)=i by omega] at h
              exact h
            · have h := newPg1152 ⟨i-1152,by omega⟩
              rw [show 1152+(i-1152)=i by omega] at h
              exact h
      · by_cases hh22 : i<1408
        · by_cases hh20 : i<1280
          · have h := newPg1216 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
          · by_cases hh21 : i<1344
            · have h := newPg1280 ⟨i-1280,by omega⟩
              rw [show 1280+(i-1280)=i by omega] at h
              exact h
            · have h := newPg1344 ⟨i-1344,by omega⟩
              rw [show 1344+(i-1344)=i by omega] at h
              exact h
        · by_cases hh24 : i<1536
          · by_cases hh23 : i<1472
            · have h := newPg1408 ⟨i-1408,by omega⟩
              rw [show 1408+(i-1408)=i by omega] at h
              exact h
            · have h := newPg1472 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
          · by_cases hh25 : i<1600
            · have h := newPg1536 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
            · have h := newPg1600 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
  · by_cases hh39 : i<2496
    · by_cases hh32 : i<2048
      · by_cases hh29 : i<1856
        · by_cases hh27 : i<1728
          · have h := newPg1664 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · by_cases hh28 : i<1792
            · have h := newPg1728 ⟨i-1728,by omega⟩
              rw [show 1728+(i-1728)=i by omega] at h
              exact h
            · have h := newPg1792 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
        · by_cases hh30 : i<1920
          · have h := newPg1856 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
          · by_cases hh31 : i<1984
            · have h := newPg1920 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
            · have h := newPg1984 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
      · by_cases hh35 : i<2240
        · by_cases hh33 : i<2112
          · have h := newPg2048 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
          · by_cases hh34 : i<2176
            · have h := newPg2112 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
            · have h := newPg2176 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
        · by_cases hh37 : i<2368
          · by_cases hh36 : i<2304
            · have h := newPg2240 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
            · have h := newPg2304 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
          · by_cases hh38 : i<2432
            · have h := newPg2368 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
            · have h := newPg2432 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
    · by_cases hh46 : i<2944
      · by_cases hh42 : i<2688
        · by_cases hh40 : i<2560
          · have h := newPg2496 ⟨i-2496,by omega⟩
            rw [show 2496+(i-2496)=i by omega] at h
            exact h
          · by_cases hh41 : i<2624
            · have h := newPg2560 ⟨i-2560,by omega⟩
              rw [show 2560+(i-2560)=i by omega] at h
              exact h
            · have h := newPg2624 ⟨i-2624,by omega⟩
              rw [show 2624+(i-2624)=i by omega] at h
              exact h
        · by_cases hh44 : i<2816
          · by_cases hh43 : i<2752
            · have h := newPg2688 ⟨i-2688,by omega⟩
              rw [show 2688+(i-2688)=i by omega] at h
              exact h
            · have h := newPg2752 ⟨i-2752,by omega⟩
              rw [show 2752+(i-2752)=i by omega] at h
              exact h
          · by_cases hh45 : i<2880
            · have h := newPg2816 ⟨i-2816,by omega⟩
              rw [show 2816+(i-2816)=i by omega] at h
              exact h
            · have h := newPg2880 ⟨i-2880,by omega⟩
              rw [show 2880+(i-2880)=i by omega] at h
              exact h
      · by_cases hh49 : i<3136
        · by_cases hh47 : i<3008
          · have h := newPg2944 ⟨i-2944,by omega⟩
            rw [show 2944+(i-2944)=i by omega] at h
            exact h
          · by_cases hh48 : i<3072
            · have h := newPg3008 ⟨i-3008,by omega⟩
              rw [show 3008+(i-3008)=i by omega] at h
              exact h
            · have h := newPg3072 ⟨i-3072,by omega⟩
              rw [show 3072+(i-3072)=i by omega] at h
              exact h
        · by_cases hh51 : i<3264
          · by_cases hh50 : i<3200
            · have h := newPg3136 ⟨i-3136,by omega⟩
              rw [show 3136+(i-3136)=i by omega] at h
              exact h
            · have h := newPg3200 ⟨i-3200,by omega⟩
              rw [show 3200+(i-3200)=i by omega] at h
              exact h
          · by_cases hh52 : i<3328
            · have h := newPg3264 ⟨i-3264,by omega⟩
              rw [show 3264+(i-3264)=i by omega] at h
              exact h
            · have h := newPg3328 ⟨i-3328,by omega⟩
              rw [show 3328+(i-3328)=i by omega] at h
              exact h
end U19CarryPilot
open U19CarryPilot
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have g0 := seedInit f h
  have g1 := Q7RupNew.checkedCarry 6 s0 g0 p1 a1 ok1
  have g2 := Q7RupNew.checkedCarry 6 s1 g1 p2 a2 ok2
  have g3 := Q7RupNew.checkedCarry 6 s2 g2 p3 a3 ok3
  have g4 := Q7RupNew.checkedCarry 6 s3 g3 p4 a4 ok4
  have g5 := Q7RupNew.checkedCarry 6 s4 g4 p5 a5 ok5
  have g6 := Q7RupNew.checkedCarry 6 s5 g5 p6 a6 ok6
  have g7 := Q7RupNew.checkedCarry 6 s6 g6 p7 a7 ok7
  have g8 := Q7RupNew.checkedCarry 6 s7 g7 p8 a8 ok8
  have g9 := Q7RupNew.checkedCarry 6 s8 g8 p9 a9 ok9
  have g10 := Q7RupNew.checkedCarry 6 s9 g9 p10 a10 ok10
  have g11 := Q7RupNew.checkedCarry 6 s10 g10 p11 a11 ok11
  have g12 := Q7RupNew.checkedCarry 6 s11 g11 p12 a12 ok12
  have g13 := Q7RupNew.checkedCarry 6 s12 g12 p13 a13 ok13
  have g14 := Q7RupNew.checkedCarry 6 s13 g13 p14 a14 ok14
  have g15 := Q7RupNew.checkedCarry 6 s14 g14 p15 a15 ok15
  have g16 := Q7RupNew.checkedCarry 6 s15 g15 p16 a16 ok16
  have g17 := Q7RupNew.checkedCarry 6 s16 g16 p17 a17 ok17
  have g18 := Q7RupNew.checkedCarry 6 s17 g17 p18 a18 ok18
  have g19 := Q7RupNew.checkedCarry 6 s18 g18 p19 a19 ok19
  have g20 := Q7RupNew.checkedCarry 6 s19 g19 p20 a20 ok20
  have g21 := Q7RupNew.checkedCarry 6 s20 g20 p21 a21 ok21
  have ee : outRef i%2≠0 := by rwa [outRefEq]
  change Replay.Sat f (wantedMask i)
  obtain ⟨bb,rr⟩ := routeEq i hi ee
  have q := newEq (outRef i/2) bb (by rw [rr]; exact hi)
  rw [rr] at q
  rw [q]
  exact g21 _
