import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
    let pair : Nat × Nat := if page<78 then (if page<39 then (if page<19 then (if page<9 then (if page<4 then (if page<2 then (if page<1 then (0x30e001fc4f20510f0729080332dc01c0160a10010e07030f1c0d040615060401af220705020a020110090403c520070c04031b02a201994020010f040b090332dc01cf02051a01040a080301872d02a52d32a8045c3508043782082910040418031d07040501c501e0030d0c0c1804030903090c0203cd08180808080408080236ef01093801a8100807290f07045b33a10401a404070425040c030306070236ee043503091806032f8d02b449082f29081014090303bc08111404070d070301af260a0c1a05042d33cf01800608140d2508053793010603d5010603d1010603cd010603c9010603c5010603c02010030436ff1424070508060332dc507f070a10010608090401c4110c0c030d0c070503120b050b0305040309010205020031be018602010183010101e0100807040201f008040341050104b43284380c0228060103ad010503a9010503a038040321050131cc201805057a0414080103c5010503b038040311050101952b3906180d060101c020100f040201c0201c0309050136b84402210705011001d70a0e10080706080101c020100807050231e847300f01050601338c04852010080604070130fa105720600a0e09070f03030c0132c2010204c501020185010236e33c0b091e050233dc0201800a040232ec010334c45a2656040378010408010331e801800604040201c02018070302040700,510) else (0x19f2127090f0309070133e5040801c8040238010220010333b1040c04080601290f0a3f1b200d021801023001031010020204872f8503ef04033c0c070208010233e5091728030185060333e50642030e050431960c02b21a07080d0c0304170802770e033c01031c01030c010333d21c030c0d1c01840b04080a0133982c400c04030c3d080203db2fb103a310542018070234af01f807033d045108080204b5328a431d14040f0703260a0905031506040c0807031203050708010601012f853f02fc260918191016050a01061ad20202061ad102023c01022ed903b3086704032f31dd019f41100f03650803202002021c0102300103101002020c0102380103180103080802020404020132d2018060070c054807022d33d901e003071b028301ce12100107074109023192740c2f18192807022d5b2d32d357200937390f20210c0201af143c031e050232860408340417210703318a018040200404318a0180411f18050302fe31c8043e2e060a19110709180c0230dd59304f050408030d02160b02713402082603070208070c0b032eab028b30027e4f090810090414090818040315070204872f8503d61d033c06032d33fb01b7301805042d33fb01b33d080710070304a80f07090705032d34887136082e020208070c04110d0201872d5b2d328b01c818100f0306300f350e0335db7c032404281907032f339177330214300f0a1f1f11010e150f03077501e01c0309201c031120100c03019d0c340c030d03090c090201a708020e020807370a03050b00,568)) else (if page<3 then (0x36da21040335050401bb14111c040432a55940241b05041803090302d02fe6743b3110184d1b090502d02fe601af191810060f03ac2eac1a01a001900206040a090b020c0c0c0c04180807211a02010301170102091e0233845020470917091f080332f004af0807090705070230b50395330203040120030902328a5a03030117010207090301db100e01020304020f09010e010133ac095d190302020a0710070b0201b432ab01ff0304020a020c1e020a02032901020b08090b020c0703020401061d1e0334a3020a02066a070304021a02130302040105040218020d17012f30871b028301804e121001460a0201e00b0c080339060201e001100a040401e01008030438060233d43003040c1406032d01f92fd601b0301c0606780b300b020199070f09090f080927090231b8372020690126070201c027020431c61b213807180818080302ea6018072612060302a301af1237040401c130070718050201f00807030401f009060315050236e605300f091306025b02ff31b80a481801061803061a0d110e0301c3041910040360019007080c0431010f0f0a02318a7b085d01180603318a01806001170504349e085c1804020420080532dc01af180f0a10010e080232d05c643e0d050233af01fc0d375b20060401c01b24030337241b0a0e0c0603348601893a031a1c03070301e11b020532d001db100306338c601f030617030d1101020c0c0204b52ebc1c03a90188050335aa08385030050401c01728030332c202e901bd0226050302a72801980f040602a728019f08300523070302eb308503bf6721070603318a01e1020501c02118030402d12f8502b31a04020602700e1a1a0d120e04318a01e1170106050301e535b1020533b10280240304338d03d8310703190104080301b55b33e760260227120402080b0271018007071206060201a708020707020f37010c0a0101c020100f0309050700,701) else (0xc03840802050602151e131f0b013191792618110504318a0180400f082106022d01f931866f1c042c251c090231850185241802021c0401170a0230a102bb01802f1819101b0801318a0180410e082206022d01f9308a08743b2009081007030e4d1b0f03318a0180370a1f18011a080133d16116380402318a0180410e082418070102e81f0243061203031509013001cf12120c30060201e0130c032d0502160a08781f28060232d45806620f0f21070202eb33ab0a43330a0509080301c137020407091711040433f93006087801073208090436a05f20010707060332c401e7070308050401f1070106040301c126140304713e03231601041008025729040f05030d070202d001072d02a5318a01cf0821060332d520304f1f01210704019f301118040301e302a42f8502d8019220090117090336de2419040612060333ac303817070d0d070302ff30f9310197380906030a430a290a0702050306070b0204b532ae380505120106080204872f8503ea0c38050336fb0417030436f60c1424040302d2318a2501aa0821060401e535910917040720401f07020b0c0901170304140d012f9002f8041f14240f1a130901318a01801f22162209070201c00f111f0311060101b11ac6020201b31ac50202328804018303024001023001020801020410020133cd0411076e08100202420a0201852f34bd026401020c3302010301230e0236da0107038c180206039b142904061e060201b35d33d5020a0204260c022c01021d1f03020401061d150232f90297190703040802300145082e0d07019c0b08042a05075b33ae1b027c0e0110230204010902180f026e2f8502af01c01b020305080404b531eb1f241c1c04011709036e2f853f01f0019b152b02030513040c0f050f00,651))) else (if page<6 then (if page<5 then (0x32ac2a56402a15090810090a0201bb25020401c0201807040201c0201e030301c038020401e018060111050130030606150c060101c020100f040201c0201e030301c030020401e0100e01090501042c040802051d070202b1396c0a410203100a040a0101c0201008070306013796020f070504050205090301b2101707110c0202030c0a0230b630024e304f050408100212040d0202ea6c0a4102030407050a0202060d00018701e132f6106c0c0b61080101b3018733bd145324500701018933a31812025a180408490a0136de080c184805012d30b51b01ff0180520e0b0512450b0136da0c0c030336e30305071c4406011b02834e01890910030c080301e0100807040301d709100b04034107011010020218010308040c04090503080802021c01030c0103040440030136e308040321050203a41804031105021b02834e018909100f03023f0a0132b20608380801020c080231b87710390f083c070132d458062208381e35080132a420018040010f0f050c090231ef4041250333060136da0c09032409062d080101f730cf01801031372b070132f003a641071424060301b7091f030414040b0d0818060232f003e7071818110f070201c11e11010e0502338d03ca0f09010e29072409012d33f901df11010e060301af1138030430fc0190084f11050430fc01900858040501c03008070321060101b11ab6020201b31ab502024001022001020801020420020136da1104031829060233e504087418251f050800,552) else (0xe0103060220030102b201c0030c111f060201807807050905032d33ed0e01ea060105020710120b0130010220200202100102380103180802023e01031e0103060210030132f103f00e300107071308025d33af380180061111180709030601da030318010204030f0a0101c02018030401e0010e0907050d07010c0101082f01802908100106080331e6094e3222220408080201e001170705030a0701380102180102300103101002020801023e01031e01030e020803010401013e0102202002021e0102300103101002020e010238010318010308080202060202012f33fb42027c3008072109021001e0010707090711080236d1010703930107038b01070387010702ff40201008060107080002eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f008060141050101c0300807040201c0300e030301c038020401f008060121050131f5150f111509016918060a00,377)) else (if page<7 then (0x31b80180370c1d240602318a01804020180c06022ed802b201803828190603318a0180570901180b07022f33a5353248050331b841401046050401b718082804031e625f1906010519080310570a0f40270a0e050b0a0334a9780a021c172107042d33af01bb25040501c02018030436d60841080705060543380401100306052f12063803020407080331d702d9020601093739060a08390c0401b70a3803044601ed01a61129050502b301c0201906050301d90719040205060201c0201f030401c038020501e01807030401d7091b0403020c0701018a45181e04011307060945181903020401070c0a060b02d2433802021103040705020a0d0101e0011806053306022d31d301b81f09100f3a0701670b036001970809073106056001900f091f19010f0f090202d030e61f1010416010030c090b0101e019040205050707010a290609060516070201c02010030401c00f18090f030607012f8502b301804020240705080130e6018040201014060233b62f0208018e08111f080301b828100f3a0701670804019f28082104042d31fd018e11411e010925410a0501c02010030432ac30507f050202090f0f0a0301cf1210030401c10629010e05060201c0201f030401c030020501e0100f0302040601318a0180053b20011716080201952b013707100f07020a764019120f050a050202080c0010100202180802021e01030e0103060240030136ef100807110806032c32c56801fe060c0186012f01050207220e0120010230100202380103080802023e0220070400,571) else (if page<8 then (0x18d333f03033001031008080301400103200103211ab20204231ab11e02060501400103200402020202040301308a01e0180d6a05034a201f03022e30ce019005035116031c09026a100f03024a3802037a010401853b3f08070109070061480c0305071d1807420f0b032d32d357101069030d0f410a0101e0100807033e060101e01002050180610f0807050301e010090605050201e0100f030401e018020501f0080703023c060132d32603486739060102e931c3113f7828060101e502a4308601a0401c0d131b0425040105090f023d582b38040301af1435030335ed571a111028060302a301c0012f0805033e572b310707060202339f38018a2e0b0421080101c0300807031e0601329702a80402019720060201b1102f03042f050309101709070435ad7e12070920060f08030e724f2906010509080301c02711030401c001060f03020430050534a83501aa11040501c126020601a708062309080705080201c0300f030401c038020501f0080703021c0601318a0180370c14210602318a7b083d20180602192603020408060502eb33b5373f0a050632db01913f030707070504180a01318a01800d3339170601328a183f030707110703318a018060011701021508015001a807120f0f110f10090232f004aa0508070907070232d401853b38040402b301c02018010611070101c0201807030e060101c11e1907140d080700,520) else (0x20b020001f00e0141040103211904030c24070103af010503aa010503a7010503a20105039f0105039b0105300c022220300c0222090136a0241a142e05043e5722091f1206040e2807050c2c04252b01290707071f0f0104b5328a052209100f111809022f01cb318a1f1808465c0803318a4f36020831210703318a0180051a300504318a0180053218120603318a0180053b0f110117160901318a0180053b0f2a15070131a237400e1a184314080101952c28120410060232f003d463030536c42b380709070602029034b4322302010306090903040f0d01318a0180053b0f11180c0a090160010e1003061a0409110f0b02318a0180053b380c03070801318a770e5c0e0a0f060a0900339a0711032d1015018a0801018001011010020218010308084003012001035919fa02045b19f91e030308023e030120043c0301048220020238082003011e1ab802031e1ab7020340010308021e03010804020202021c0301103002022020020204a2010320100202380103180810030140010308020e03014004020202020c0301420103083802022020020204a2010320180202300103101008090400,427))))) else (if page<14 then (if page<11 then (if page<10 then (0x4001032001031002020d0400018060100c03033e07012d32cf0180610f18060233d1611b0c0402027e6010020d0603018060100c03050301fe01eb060b01020907022d32cf7b083825220703018060100f04040180601c030502b301f0020601807002065101801f030601e0100c03030638070130e3039d2b070a020a0702038c0c35030536eb010603ad010603a8010603a5010603a00106039d01060398300c030918060133af02a0071504403b0908030904140d0101c0201c03030e0601048931e1045c410c06025b651b101405032d358d5b045c0505019f1c41030401c11a21030401c020020501c11f1c03040302fb5e021a020109070201c0201f030401fc0303060402048731e304253741080408090101cf1c02181c050501eb021804140403070402ae01aa1c0218021a02010902060c0102ae01817e03043a03d4020802b101dd021a0201090305090101c020100f040301e00709070803020c080034e10101019d33c602017132c30c01a3040133b40c0201a1040102a531b70202038b018702010180010160010140010130010124010122010133c601801d030110010101fc030909040108010101c020100f060501040b0200,443) else (0x23e0202202002022d31fd019f411e0109670803201e02021010020230010310010302010332ac01c03f0a0710010e020f0a00018060100e01053c070130b71b01fd542c5d0310180902018060100e010906020180600d120404018060100f04040180601e0305018070020601e0100e01050438070136e9010603ab010603a6010603a30106039e01060397300e010918060160673701111020070560673701111f060601c7081107170111070101c0201e01050c060131b2018040201e0a060201c0201e010905022f864503c7041a010306080201c03e020501e01e01050408060101c00f140d030c060230b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e030120083803014001021001020420020102a432a302020818020110300202201010030132880a02065d0c06070240010320010304020e0301400802020206080301043c020220200202201c020230010310100202300103100c04030101c020100c030d0600,379)) else (if page<12 then (0x38019711071805073801a807090f19100f0901770b015001901f090f1913020a0a27500c012eea0198340a01960c0d110303100a2927140f0201e0100f03023c060101e01f020501f00f03020438060134c4500a26262a060102d431b870070e332f21080131907f20211f20090107200a01318a1c03110c03090416025c0b0201c0300f03021c060133811076130402019e2f85038a107712060201c0300f0303020a02290a0906023381100183030401c03f020501f00f030204180601328f200183030230a2038907030710041559060a0e0c0131e1010431c320200185040231f9200183030301c0201f03020c06012eef02ea40090180050232810e7b030202a52dfe03a22071050230a302f32f090c0e6e070201c0201f0306050201c0201f05040301c03f020501e01f02051a06190302040807012f31b7027e040231802017097106021008000180010160200202700103101002027e01031e01030e024003010180010320010310043c0301018001032001031001030208020204043803014001021001020220020108180201103002022020020208180202201010030140010320010302040c0301200802020404080f0400,439) else (if page<13 then (0x301002026551020332914f37030334ab0104019d3390070920050101ff060a201105024330b70180403f0a071f080140010310021e03011b01db767a0f05043b080240010310041c03012f8502b36120105e060230861b02d8018230180602028a60601f26120602348d0103400103100103019d339709080402020602020404020233f801ee020107040318080136f018110e010915070132ef400202103002022f85048a020330b801c03f0355050320200202200103101010030133c42807122603020517090230b61801a83f0a070106090f0a0132dc7d32180f0a06030180403f0a071106020180403f030f100602400103200202025b33c9140a60010618090f08030201030117110335ad1e29371f091a03040611010e0d0103db2f8502af5b045c44070201c00f300302041b07020180403f090b1006024001032004020232ce020189371e07061101020c0b0130b6027c043e021d031805144f0117060910012f8602ac7d043c1236070201e007090f032d06022f8504aa02034001032008020232ac0180403f05021a0703018d33170a1707060202010332d401853b38010606020401030e52051b172a170304080a0130a1426101e709311e041c3503110c0031e601022d31b9018003012f851a02c739081f7a07012f8501bb01af141d05042ed2181b516a018f031d20111018780d012eea1b01bb01961931280177100a00,517) else (0x2d31c2018d6001980707010712380b0330c078183f050507100e0c450a0c04019f221f011707060202b2381f692712060301c021020535ab473707071a1a060806402817050401170106050a01318a0180370a1f180a070201be1d021c010207070201c0201803040707080210170a17070302140c00368f010135e1010132e30101018001016001014801014401014201012001010801010401010213020003a6010503a30105039e0105039b0105039701050393010518040242201804024209010612060103020c3608010308040c0411330701039803041f0406039807051a02041c0125090103da010403d6040321040132d618061940021d070132d4516e0304038c071801400502039318011030050233ae21060c0264180e231e07120c0034843b040201ca0501018001011b02d10189200402101040030120010310023e03012001031004020202023c03011b03d129030320010310010331e601e01f033e033d0f08090202060202040438030132f91b3708213037070132c51b02ce7c1020050b3009012e338006127705023392023b400402202002023392026b0303339867020333b54a1020110500,431)))) else (if page<16 then (if page<15 then (0x61241d02011b060336fc010801be0108241d020109120109080101c0201e010504060132d42501b221040360019807120f201807080201c0201803040316070001800101600101080102044002012801012401011e010110010103e01637090401380802014001030402060301308601e01c157205023c0102380802020404020140020203014201b607122906012101150a0001872d0187019e2d5b2fce01af490722730c0103871c09030436e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007011206050711032d0701018830b0018037090f080924090136e437020432fc7d03340414060202d73e3802020212070201872d34e248030203300f090336e3010603a5010603a00106039c0106039901060395010603903802050703021c04060705020107121c04060e0a0236960a3e050c270a0e080302eb308503f30c2711070510090132ac245c5f081a070107100a024c3303020202020608040c3303020406020c040c0a012ed802b201803f102a0602318a018708022f21180b0801038c0441060e07060236fc1d020109120309080136e33903140907060101c01b21030401c0201c030432e14e01fc020a387e02010912030306140f00,464) else (0x31db047c030201c0201f030204060131d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f0600201200102080102024002011030020104a82802012d32cf01f8071110202108014040020278010338082003010180010340010308041c030104c001020180010340010308100202040c100301200103081808030130a102d82a281009600c050901400103200103020404030101c03807114f3e06022d31aa02d423180601500803201e02023808020201c03e01050c0187060338010318010334af01860c021b1102020107020104030603130a0c380617160302060217040036e1010603a20106039f0106039a01060397010603920106038f1806011130060136a136072101190707020180350b350405012108014001883601051c1e060418600b0501804038030535901b7e070708120706019907120f1a0601051c090102eb33f60e01260a090513090101804038030501a907030e2a06060401c03b0301110502018040380704040180403e0305018078020601c0380601050c10070104b23287431d020a04020c0a0a0101a320020501c1021d030432e102c901881e1a031e0109160a00,433)) else (if page<17 then (0x2d32cf01f80711012f070201f803041107291f07012d01b733c609060c0223410720180302050f02021e020102d32f851b13750190260830020a05031f2e281811013298710b04012057070201c31c20030e17060101872d31bc03a6483818070210010236960a3e12260a0e1008012ff001e01f03020c01af070233ac019f02022f8503ea400302083802022f85048a02032020020220180803012fe101a95c0c1015331721090231b85a020c101533170804318a018d330f080a060301f631b2018d020826230708032c33fd02402006092001170a0202be2e32cb437a160707015b30fd02cc0185201b02011c09020180403509010513070232d401851a18380a0602081801c003034001032002020232d4254a680a050460019807031529011701060a010a08781f23050201b334c41f201b261f071c09022eef03bb4f2003050601400103200402022f34af05320520041803090202010301c020011701020419080030a201a21001c0012e01910701328a010231e101022d31df02022eef02f04303022eef03902303022eac03ad0204018005012ed702f4407f04012f8501b301c01709220579080133a5200e127105012ed701b3019f22371806022f8501b301c01709220e700801308a01c020180316060231b0180202021c18030c0a6f0b0101e0180703023c060101e0180711040201e01f020501f80703020c3006012ffa1001c0171803100f4609022eea1c01b27c442030012c1a290b0133942807030718472808012f85028b43250b370c02083f030608180e0103903807030e1006012f8503b4790604013288047c04180500,596) else (if page<18 then (0x31df407d03030180403c0303018060020401c0201c02011b060004b1010101c0201c03040201c0201e030301c03c020401e01c02010181050136dd0106039e0106039b010603920106038f0106038b1c02011130060136dd0106039f0106039a01060396010603920106038f0106038b3c0201091806012cd6067a061a050001800101028e2f32f5306f050230f501ff0303090a37232d090234f901032d34ce020334817a2003022d34e6020334810192020334997a02032f34b43203031808020235b20509100180050334c6126e0303358f320703035d33e767190601400701338701f80a023c5f060320010308023e030101ff030e130402338701f80d3b5f050320010308043c03010233cf019e0105050233cf060e0401860103023b090101f807030f1e0502359901032d34ee02032f34b43a03032001030801035b34ef02045b34ed01100402020e0202040c3003010a0851271f28060132f9033047201b25070132ac01b0103f03020221080133ae06126f040203b2524103024001020820190300,390) else (0x31b60401830303039d0106039801060394010603900106038d010603883c03030e10060131b7186806120c06011a0109090c0506012f8504ad0202328f01044331b6200183040231f920087b040231d2021c220205170d75090231d9401003033299080873040231d03f050507100a060a680a022eac03e0020302f0704d021c050003af0102202002023c01031c0402023e01031e010302020180030120010201fe010908130502040102024002010180601f06030835070110300201338f6007050c0c0402060c290b0101f731b7061e015b25070101fc0309191f21060140010201fc0309182105024020020204010202200201081802014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02040301018040201c030501403e020220200202600103201e02023c01031c0402027c01033c01031c0202030102fe2d31a10239413e07022d01ca31dc610403018040201e0402018931bc206f1005025a31cb040d610e040c08024331dc7d02011b0600,380)))))) else (if page<29 then (if page<24 then (if page<21 then (if page<20 then (0x2f02bb2eef02eb255b42070101e01e01050438060101e01f020501fe0105040830060102e9019e2ee903bf070e322307190a0101c03e01050418060101c03e01050c050201c03f020501fe010504081006012eef03b3372020031e07000180010133af01fc0d375b050333af01fc0c0f384c06031c0440030120010304023e03015b34e6040739050134af01ff12160402200103040838030120010304100202020e020208083003014001020420020102010236d70321011d02011e080135bb0704282a1a3b070802018633ac28083820011a080135af135658040335ab040b03073011132e04260a140d0101c01f20030608060206050c07200a0713080110100201202004030133b301f807030e0829371f033e0b022f02a5328a05161c250418090201b501b633d4053209200117030a0104ac010201c03f14680402038d023f020104180702338d03ca251d0e050301c03f030608110602400103200202026003031903061a02011b01021d0d003286010231dd01022d31db0180030131a218270306080703060105040203750f0130861001a12f1c060604740901308601e01c030531a24206081006060870090131a23f0306081001050402040a6a0d0159328101a30455030c1420410a0101e01c0303063806010909101a22025031080101e01c03030e050201e01c0309040301e01f020501fc0303060830060101f731b70180240401319c1b0180061e1c0600,530) else (0x1e01032c012c30eb02b2085d030f0f06080902400f0101b502d231d008100824050a0403060d353f0f0120010302043c030101f8318a5030053b390701200103020838030120010302100202040c0202080830030135ad01930a200402318a220c04022a02010502020511112f172211013e022003012d31ab727e0f090731012f01090f290e0234e8437e0a080d060332e102c90188030534ad018001850e0a23060201fe0102071b1d060232e102cc01850e2a031f07010204020235b2024037031c23070335f7661f1a03031c07014001030208020234e8437e0f040635ab027c040b0a0623080301fe010608221107070204b531aa0e4111050a0908172302050d0201fe010216062303041809012c01895b02a52ed801ae019e021b251c0c14420e0501091b1d02010913080103812ef202b0020804082905020309050908112f1a0d1302018934a4021c4d2e2a0a08022d02a52fe612019d411801070106083003070f03018701fa2ef202b20804080a061905020309050908060b2f1a04030612190140010302100202080810030120200202021e0203012d01f9309230443c30030d0f0901071f090c101c120232e14e01fc020a14243c0718091a06180e0201895b33c97e07211a07075b32cf7a060e6a071f020f08030201030117110204b531ca190304010e09070e500406110e02019d31910180403f0908070301c31c200a0710060235ab601e22072006020f011f0b0032b201023287010217328501800301338201bd062417037f070130b201c01d0a1706047808012fb3029f1e2207170d75080130b201bd062421087007010283111e0f010905096a090130b201bd0624170613070230b201c3242604032f861902b13f0a0710040b090330b201c31d28050a06022f8601a101e80a0710040b0901690b012f02bb432eac02eb0180421e0800,680)) else (if page<22 then (0x180601f030204380701018732f304180a08027c08020180601f03020c060203db30b201a01e221e060c0e1f090b030180601f030605030180601f05040401807f020601e01f030204083007012d32e90180601f030e07032d01f92fd6026a740c061633111f0903050710020180601f0307080607020180601f0c080429070135901d019b030204080f21090133e701f00f0908303001091503061a1e0e0131aa0e4e0405181a05031d0a0235ec10102638051c070131b2018d020826061d0703018731cd501e5f373c0e01020715091a030f0201b55b33e760031c08100b02011b0c0132ac018047083505032f02a532860405161c2508030180403f030204060232ac01c7083003020202180901018040013e04040180411e20050506025801f82f850285720e0a06012f17090c0302bf338b21101109050917350401170d0135f760031c060b12020109120b0160010905080803061a0d0a02019d2f3286040503173b07060a0235f760030c10061d02010901110c0130e701a52024291320401f09080f110d020180403f030e050235aa01082d34e93f0818217f070430a1028b01c03f0404018040033c0905032d34e93f08380180060535b03b450a30050534b07d0207359815019b030601c31c20030501c7041c18030606030180403f05040401807f020601c03f0302040503028a6060450308060210043d15130e340205090332ac0180403f09050432e15201ff050c313942080535aa08380180040633b301ff2120013610070701c10e30050401071008010180403f0504090f0701019d31910180403f05040c0c090130851c02d85b5718060201c10e300504010e070235ad7c071226030707070902028b01c03f030f0609070132ac0180403f0908090708011801b70a0620030608070306200c002ed70390019c03010180010132810808721f0500,682) else (if page<23 then (0x40020225040037040c04080703020c640a0136de0d0703040394090c03180425070134e04d0190030536e3010603a4010603a00106039d0106039901060395010603900804032120060136d703090804031019180901028f2d328b01e0100f030617350c03090d0102cd3e050309270a0e080234a908067211050501c00130070705060101c030080703022407000180010131e40718050c2d4007010180010320023e0301018001032001032f8501cd01ff140a04060202023c030101800103200802020206020204043803010180010320100202020e0202040c0202080830030132860104329c020457040231f81c010307111009460902404002022f8503ea020332880c2f0303328018081708090126080320202003010180010340021e0301018001034004020202021c03010180010340081803010180010340100202020e0202040c0202080810030130b858681709180f0a262009080f210e0032fb02af0302040a020c171907291f0d031b01eb0180600f10063b08012d31ab0190600f0306083030031c090d0232aa3c0180240f0d03091409052d328b300180040b32e8750b3010030c0a080632e8760a26020802050306030c0703071f030612025f3070050438200700,458) else (0x339801047132a97a0303338110091763050333c6010532a96e0c030301c0300f0302042807000180010103f05002013c1a9802023c1a970202100102080102024002012020020140400202780103380810030104b401020180010340010308040c0301041ad00202041acf0202400102100102300802020208020143329235018d04023b1a9602043d1a95043c040230100202300e02023808020238010308060202019d329b7c0e0302060101c030080601270600432ce70180030136e1050901180623070136e1010603a20106039e0106039b010603970106038f0806012120060133c4070e5408110601018040380601050c07012f048530a03835542f070401c0032d0807032607000180010150010135af7c1546040108010204400201202002011801011401010e0101400102380102040802013c0102380802020404250300,323)))) else (if page<26 then (if page<25 then (0x36a03707142d01070708014330e570503807051b1424120b0201af14240a080502400103100206030140010310040429040033c4010232d40102019d01032d32a902023293010201b430a302f5022c05023383311203027132a3020433b40c02040180050133bb010332cf40020332ff1020030231ac01c03f03021c0f690801018101d0140d200f21070231c401c32d030531ab01cf082111050532ec030c0c092004080a1e600b0131c401b70c240a30060231c401f1070c1c050330d002c4210717050433942001070c04071108033288380401050203190c015f0b0133c60103339801030390133d03021d2043030102d3329010043d050302d33290102021093f070101f0080703023c06015a33a026182f1029070101f0080721040201f00f020501f80703021c200601140d02151810124619090130a202ca3f05050710010302040f4c130e0133ab070977040231e6436e030233c6160c4c040233c63d31030234c43822262612060132cf30100183040230a102e307182d0b03600802339701046f32aa20590605014531fa0204328d01052f31e030100185050231e643020332d201042f32a5047c04022f3290102065050230d601f0080406021c5c080232ff10463f04023291186814040232ff0105713290020532d1301001830204280700,485) else (0x1f00c030938050101f00c0321040201f00f020401fc030918200501019d32900401830e050134ab0104019d339002080b050133842b06070705115d0a09013592051a40050501349001026f33a302020187338d02027131e601bd0302713296018d03027131e0301001830502019d2e2ed803ad700502338f0818630402318001c03f0505170f5112090234b20103019d339702033381010332910180060c04023285018008022c0500018001012f34bd026b10050234dd018202032f34bd02730403080840030110010308023e03015b34b3771004030233d5020a027a060433d706710f01033d070110010308043c03015b32d101f80712060731080110010308200202021e0202041c20030140010208100201018834a7126a07071a17090f0a01018834a5146a07070c250a090202010201f80102043011010e080101803d122907050907010838020233fd010333eb4002033010020233fb37020334ab0104019d3390020433de4f07090402300808030104b52ebb03cb04056306025b31bc020d5b0230e001ef083018380671130520110e0236d70106038d01065001a807123005035001af1206200a060301852f34bd022d370741010707290c00,447)) else (if page<27 then (0x33ac01801103013001023e021003010c010140010302080803013e0102301002020e022f03003390010232d301024332d102024332cf0180030132bf0e28200a18060232d8300107070907050d590a0101f00e010938050101f00e0121040201f00f020401fe01091820050134ab040f030132be02081c610c0601338a010432c901044532c7087804023397022051040201c03e010504082e070033d401010180010131bc3e02246e050132b05e02010c044003013e010132c2140202100103040838030101f0030c03061823070110010304200202081820030131fb018013030101891ac60202018b1ac50202400102300102041002012e33d301840602066a030308082e0f0d010e01012f97640a01b60a460a660a090a012c1ad802052c1ad70e023e05023c0102301002022c1ad802052c1ad73e020e05020c0402015b01b531c43801800a2e080a0224030f3e0e0201f0030c031f0619030801022d02002fb30390018f030133ab040f0182040132d001022d32a5020245328f018003010309030c0920020a0222025e2c0d00,400) else (if page<28 then (0x4043803012fa002ba043105050e0907073a0b022fa002ba043105050e090e0c2e270c0110200202021e0202041c0202081820030101ea01807f0603081f070101ca319e1907010e09070e4a0a02404002023392023b03033398370203103010030101800103400103018701e332bb0e161a020e0801018001034004020202020c03012f33a7019602640102030902330b0231f201d42801020c0c24050b0a0101e32d31bb647c1f0938200f110f080e0a0f0133fb0104019d32e0020433c63730070905010180010340080803012d34a0090e0920070c02340608290a0e0202eb019c32af080655070702018834a21709204838090106310b003299170d6304012d2d2e31d902d10e340e28510a0101f00f0302043806015b01872f31f5080187043c29071206310d015b33b301866a070806042f33b301866a090501031e090201f00f03021c0502019101020b0109060301f00f020501f106080306050301f00f05030401ff0302041820060101f00f062204022c5b2d5b2d30d14c061801e710080920182f11171913011b01db762b4f0f030621170a0101811e213f040201ff060a030401ff05040718081107012f86028a019f08191f2009080230e201a404183f0504018041023c0404048931e1045c20030607020180403f03020408070132e15201ff21200136103a09022d33ab0801f0010608210f0a07300c00018001010e024003013c0101100103020838030110010302200202081820030101f00c03211d2f0600,552) else (0x33842b060e0505032a07070703021107020f331707065d060101b12a070e03100e52080101c0380601052b060201a33e0107071012070201b718290601210f07022e213e0801b603070215190604020201090107080805090151180171329b4b35040101f806011130050131a06a78170b1c19020305070709030c0a2f22120101f8060121040201f807020401fe011110200501010d180613050401070a1004520d02070f0227030204010707220b030a3503020505121908030a350307170b0e470a090104872fa002b00a04112003020507100703040c480201051401712fb203957c040201b430a302f520601c04360800018001014201014001010a010101a5010240010204080201060101404002027801033808020204010201c1370721200104070103d3010302e7010402e2010402de010402d7010402d378040333050002f7010402f2010402ee010402eb010402e7010402e304030181040103ad041d03040232e129255e019e0c0234021c010207040433100536d703041e0405038c0309191d0201090801452d99067a0605012e35ab027c040835aa4041071e1d060559015a33c609374107090f081b020104053211000180010102d22fa002ba3504072fa002ba15200505062fa002ba350302050e090e610a0133b51a40030110023e03011004020202023c030110080202020638310400,505))))) else (if page<34 then (if page<31 then (if page<30 then (0x1990707080210060301885b32cf018078180e0217090234ad01807e1514050335ad01930a0a1605023485018006731e0c14070201ff0809110e080a070103db31d0060c0d410d540802400103083802025b2d31d902c9177404082b09023e0208030134e8437e06040501fe0105090a29060201fe010e0a0920060235aa2020500a0c1d07080136d70102041e1d060301895b33c6404107190a021602050c0104010201fe01020c0a2906032d5b34a0202041070809010f1a030d0235901b027c0e01072c080436d701061e1d020104080140010208010278060203012d2e2d34a22020410741090235ad027c071130060234a20f0107294128070333af01847802040e303c07090401f801020421050334a21007294116122008022d33a901f803062f33a90192026407210f11090201883488184041071110080434a5146a07130e170908025b31f302b006080722080504080703061809271808130201805f100c04032d012e595b33c90204067207140409170510045c33c6170a1f4110171b09052d5934d202116b0708161a0a062e01875b33c9027c0712060917030201030137110004b1010133b601023388010232cb01024332c902024332c701800301019d329b077904017132c30408780501338a010433b404080276050101b430bd02ca3b030271070101c0380601050c70070132f91b1e0a071063070101c0380601051c060231b601c3390212050301c0380711040301c03e020601f80601050c050301c80f2c060107070310600a0131b601c03828015f060131b601cf290625050230cf02b32c030401cf2907245d360600,596) else (0x1d201ff050c010f060201ff030e030d05025b32cf7a027c07110e02200a0101f807050c111f060101f807030e131d060101f807140418050201990707080111060301f807140d0f1106015b2d33e0450183030507032d33ab01ff03020330070201b533a97c0183040501fb04111004030199070f02020e0603018834a7126a07070e0c17090201ff0503091105030199070f0207090116080201ff1404180809060101a001fa0206010302080404080414080e0133cb040e094e130606021125040c012d018834a3027c0708090a06090e03030e0234a302040602066a0e021817050103380f0003af01023808020206020180030140010308047c030102a311030d2001070772090140010308100202040c700301029c07050c30010707056d0a0140010308010302200202041c020210106003010802071811010707090703025d0d01048731ef400e04020c0c2c05070705040d5c0a01200107070907080302550a010711101705050710010d0c4f0c0101b72d33e810560503060240030108010302103003012d01b431f70187086919062a0901018834a20f0130422707022d35a302062f34bd02640106081908023484018e0140161a050a12090201f801061110050201f80711010f05025b32cf01f807110e02210801080103022002021010020201ff050c070a050201f80711100120060101e2349e36110b1f060134ad018001850e2a05022d33a50601f8010608131d090234a21729410711060433d801857a0809050434b96a070f0210170a370900,566)) else (if page<32 then (0x32ff102003022eef02ea40105605017132c650030131b001d9070907030c03074c0a017c0402027e010302024003013001012f02bb2eef02eb018025060104010302202003013c01023e0204030101fe0102071820060201fe011110031d030701040202012f33ff018406720311111f090234a302040602066a0e020a0e17050d02015a30fd02c90f0809204110171b02013b0f00338901022d338702022d338501800301019d329002080b1161070101807c020141050132c62031030101807c03030301807e020401fc020121040201807f06081320060135af027a0212060a0219070a013383010431e62b0180030233ac01043381067a060401019d329b08016c02053a08000180010171329b0e2f4005013c010135aa08385632050108100202020e30030108200202021e200301404002023808020101800206030104390200018834bb031c11080710061307073a0d0135af7c07030e050201f80703020c30060132fe20044d07142d07015b32d101f807050c070722090130d002b1183907410721080201f80703021c050201f807061b040230fd02b11809063141070f090334a50406020604660e0206120b0201f80705030401ff03020c040301ff060b030302b1184041070f060433ab018e6a070703050210090201f807050d040332fa01f807080a0f20380800,494) else (if page<33 then (0x32e15201f80711031c12780901019d31d8112b060e0511080204872eea03c50e0402338b010510060920220c0602048732af080654050102043c030103f001020404380301040c02020808300301048732af09052111220701028d173085028b33210601041c020208180202101020030140400202023e023f0400592dd90180030101fe0105040830060134ad019d02401f15060201fe01090b2d050101fe01050418050201fe010c15040201fe01050c040301fe0109030401ff05040810050201fe0114030334ad018001880b0d2006010601f80106120504010608090109061a080101fe0111150219060101fe01020f130c113e0800019c309201c03e010182060101800101308601c736144e050104023e0301380101020e3003015b31d902c91771030c2d080132df02ce0183030e2b06011010200301404002023c040201018001034002023d04002f33ff0184067203030e080201fc030306083006012d5b5b2d31ab01f0010e070203152030071825110101fc03030618050201fc0309030401ff0306081020060101fc01020918011f070134af018001910f0719060101fc03090310050301fc0318041411060136d701020702191d023c0900348301012f850102432eac049003010180010132cf301076040133920271030132ff10086e3b0500,487) else (0x80802022d33a901ff03020330070135af7c070e040235af7c0c092a050101ff03050c24050135ab027b200402021e0202041c020208180202101020030135af7c0d1704020389030b0602040a070201fc0311030401ff040d07091b060101fc030c0c0a1a06012f2d32fc0185730711070301f807050c04032f33ab01f8070a05021017090134ad01800184010b100716080101ff03150c14050135af018912140c050101f708061b070806010b030c040b081810123f0403410d00048a0101338301022d33810202019d329102022f2ff4038b018004012eac038b057b040101c03f020601df200302040870070131fb146c0301030306082b0306070301c03f030204180602030306082b030717080201c03f030e040302a4070f1019070a0703030603052b09060401c03f05030501ff030204040402a4161019070208070306051c170a0710070201fd16290502110960080133cb080202030306082b031e07033f0505070709070702018a019a161019070a1502590a0130f301f9261907050501991629050202180f510901019c2f8502cb30140c0718034e0a015d01c0110529090810164a0a0131ad01d009010707030618090232ec490e1011050231d20201be02201f070a08023f03020408040c040b0306480c0130a202d30803061801030b0903308e02af030804080a061905050702010409030b010a47150101ff030204083006013291552b030101ff03020418050201ff03020c040301ff0306030401ff050408102040070001803f0200,563)))) else (if page<36 then (if page<35 then (0x100e020218010308080202180103080103020602030101e010080601470600018060100e0105044608000180010110010208010204200201200102080102041002016020020270010310100202100802027c01031c01030c0408030101800206030110100202100c020218010308080202180103080103040404030101d127020301e0100804030501200103100103080202450400070708120f1907051d430a012d32cf0180600b0c05060802018060100c030306070101d709100108050301d70a0f08010605070101e01008070302440700038a0180020140027e03014004020202027c030140080202020678030140100202020e0202040c0202080870030140200202021e0202041c02020818020210106003010e01cf2101050405050401460b012d018834a5047740060135b2185f04040202023c0301020602020404380301020e0202040c30410400,333) else (0x8041c030101f708060a040201f807030f06180601308a01d92c1a2005021010020231d101fb0735095706032f34b4320303180802022eea1c01b27c73222c0208025b34d002045b34ce1f03035b34e6070110050120010308020e030101e2349e361c0d050120010308040c03010818020232b601f00f0504012607031b03d1190303101002021001030808080301200103100206030120010310040202020204030130891b5101f94050200503490a0033d2010233a701022f33a5018003012e32f306122a6f06012e32f3063c1e510601050304030e1f030e40090132f91b213f040232f91b32030332f91b2f032e05020e22351b30050101f0080703040602060103021c070107050508060524400802070309050304291828180a0101e0180703020c060131fe01e0030d50012610090901018a308d02d0072a10050a0306013b0c0233fc054039040301e0100f0302044807000180010110010208010202200201200102080102021002016020020270010310100202100802027e02080301018001032001031004040301101002470400,404)) else (if page<37 then (0x4080803012d31cd01e010143c1d200802600103041c020210100202700103100103040c040301200103100202020180600304180a0701024d0a00181b02d101ae040133fa010233d101022d33cf018003012d31cf01e0100c06060301e0100c03030678070101e00b060b0309294f08012d31cf01db150c061d1c080231fa0201de100216270c0802120f0c032d0304084509012d31cf4001a01c0606181c440a0101e0100c03033e060231fa0201de10021606030201de10020d050401e0100c0309050301e0100f030501e01c020601f00c03030638060201e7090c03041c21070202af0c0a0c03091f1940090101e0100f09393f06010f0c031d100f05053b0901181b03d12e040101f00c03091805011802ec019a14040101e01c0303060806012d33ba100183040233fa010433cd027e024c050001800101181b02d1018d2205012001012001020401020210020160200403010180700c03040160200202700103101002020c020203010180700e030201807c02014b050001f00c03030201f00e020301fc020101814a0500018001012d35a81003022f34bd02730403080820030110010308021e030110041c490400,435) else (if page<38 then (0x10047c0301200103100103020878030120010310010302404003010e022003011001030208180301600103101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e01050478070101e0100e01053c060201e0100e0109050301e0100f030501e01e020601f00e01050438060201ed0a080504350340080102b5010a01b20d0f17180703020d090201f00e0105410239070101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e030120010310010304087803012001031001030440020208384003012e52020201ad4f032e04010c042003011001030408180301600103101002021c0410030120010304020e03012008084d0400,318) else (0x1808020204010233c80187020d0f0304070102550200349e01022d33f502022d33f301800301180708042907030e34090118070804111f030f3309012d33e808612405017804030b0103120701039c0105039801050394010503910105038d01050388040311100501359c01022d34f102023481019d02023499018502022f33ce180801830502349e01042f33f302042f33f1027e04022f319702b10d010205020702070f43300e0201e134e40f03025b34ef02035b34ed020331d902e015027a0503358f3902035d33e70180030434c44d330604025407000180010130b71b02d12e5b050230b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133f83e2f0302602002021001031b03d109101005010180010320020e0301181b03d11d0402018001032004020202020c030101800103200802020206020204040851040001f00f03020418060130f0018048180718030e08010180601f0302040850080003af0102101002021e01030e020180030120047c4f0400,390))))))) else (if page<58 then (if page<48 then (if page<43 then (if page<41 then (if page<40 then (0x804020202021c030108100202020e0202040c1003016020020234817a02032f34b40204308a01e0180d1a05030818080301018001032002060301018001032004020202020403015b34ce1807015906002d2ec5018003012f8602b277103905012e2360030201f807030e040233d701800806571f020802100a012f2ec1047c04050135ec1c3c030435ec23350237050235ec5802290e025807000180010106022003011c01d201f906051d06011c0101080103021010030134ad01807e06010b0d070201f8071101060a06011801021e020803010401011e0102180802020602570300349c01022d33f302022d33f101800301018933e1731d040101e233eb69030201e233e638030301e2348618361c050101e333cf0180060814060101f806011110050132f37c150a0b05010235c80632420c04070135b20e573207010356080035cd0186020101800101080102042002011e01011010020135aa0838560a0c06011801021c04080301060101018219d60209018219d52002085806021e09021c04550300,391) else (0x34c45a1313040132eb0e3249040301ff0302040810060134c45a1b0b040135a90f0829490602060a090134e806045a1c0402046009000180010102041c0301040418030102100202040c0202080810030160200202021e025f040001fe01050408105e07000180010104021e030104080202020618030104100202020e02020808100301602002022d31ff01e01c030903140803041c0403011c03eb0202018001032002025d040032e102c9087f061806011257130d17050135af7c06030301fc03030e10050135af7c150f5c05002d34ee02012f8503f00201018001012f33f1027904012eef039060030130a302da40084e05012f33ce20403e05017c04020202022003011801011c01021e020403011e01021c04020202025b0300022d5a34c704022d349d02022d349b02022d34990180030135ee5639030101d001fc020401807c02012105012f35831e621e0501358f20190301022d3589187405022e35a2670d0c05012f349502042f3493067a040234f0066713065a06000180010108021e590400,390)) else (if page<42 then (0x20027e03012004020202027c03012008020202060202040478030120100202020e0202040c02020808700301023e0202043c020208380202103040030120031f0204063207012a01b607090f05061f090f260b012d2d338401f80712302412200a0102021c030135ab027b080402020602020404180301020e0202040c020208010303ac30aa01ba0711060d130708100b01048931e1043d0403028e33ac04402d150a6108001c03ea020134c001022d349702022d349502025b33e902025b33e70202338f01025b30fc02eb030234af01035d33d4130180040101e01f030204087007015b33e607011069060101e01f03020438060201e01f0206030105080b03020c080301e01f0306040401e01f05030501ff030204083006021404060b070809184009010191019c0c130903080c051f3d0b0101e01f06030835060201e01f03060833060301e00f1009010832023b090134c201035d33e74d33040101e01f0903082d0f31080101a91f060b141c03112c090146019a1f07020902131a05112a0c01030905030403261808021b6b1801ce12070302130326070c0305050731061128070134c20103090a5a2604011b6b01e01f05043813131a0a0130fc02d30e0a6818060134c201035d33e76d13600500,467) else (0x6026703005935bb02012d01b634e103015e01f632eb030101e333d4018d030134e601022d34bf02022d34bd02022d34bb018003015b34b207012063060134ab0e6f060f05015b2d32ab01ff101117094704070b0101e433e25229040203ac31d90e720e05022f35aa020434b971040b040234a9080672060206046609000180010132aa2001c01c030a130318090108010245339501fc06021c2040070902041002010e0101048931c5080854080c07012d31ab01f00f0a0631331009020801020c040803010601016f19e802077119e7086806020e07020c010208080202040402010201015b32b301f0153b37100301650a005935c1020134e801021734c102022d34bf02022d34bd018003012d34b640310a0e0601029230bc02c7053b16230c080103860d01020b0501339e427d06040135e601022d35bd02022d35bb02023384018502022f34bd02042f34bb027e04022f34b0084043050231d90180120302028f348502032f34b90140310e060303a6010403a20104039f0104039b010403970104039301042f34b9780304080402720804026408000386010202ea0180610300,420))) else (if page<45 then (if page<44 then (0x40c0403011002026d04003481010133d30101019d32e6020132d001012f34b0018803010180010133d010205e04017132a30241040132ff10083e040133e320020133dc0c1b030110010108010104b431f014070401040101026b02005935b702012d34e702022d34e502022d34e30180030134ab0e720e040134ab0e72030334b10107018934af0801400504018932a901f80a0408122f3106080b01358a010434e101042f34df02042f34dd020434b3067a03025d34b701202039060234b30678030334b108012057050334a9080672040434b10801710602066a08000180010108020e03010804020202020c030101b533800204020216050f020a020c07060209160913012d35aa02032f34bd026b04030808080301100206030110040202020204030101e433d70b521a0f0602038c070107016906006f2ee50202592ee3018068040001b733d4018c03010180010106021003010c01015b33d90180030234a9080672080906012d31ab01f00f090731311009020801020e020803010401010e0102080802670400,395) else (0x2060277040001ad01bc040803040313130703760c000180010134fe023e030234fe10304c04012f3583067508050104020603015b2d31f702c331251a0702040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135d9010135ad010134ff01015b34d6020101e301025b01022d01020234d4020133fc01010180010103dd2ed80391460401358f01025d34b420030108010104010102730200018735af020101e134d50201358d01022d358b02022d35890180030102983f0402142404081e09012f358301800302358501042f3583067a04022d34ba40310402338101fc0608064f210406720a000180010102020c0301020602020404020235b07a06020871060034e301022d34e102022d34df02025b34b302025b34b1018003015b34b9014039050132eb0e12204908060101b732eb404906027007000180010102040c0301040408030101e32d33ba02402e0602020e026f04000180010104020e030104080202020608030101e32d31ff01bb41030a22046d0a00,392)) else (if page<46 then (0x3930103038f0103038b0804030101c020100f040201c02018030301c030020401e01008070301860600018001012c35aa0841170d1201810800308101800180030001807f020035ad01022d35ab01807e04000180010101fc0201413b027d070035af01022d35ad018003012d33ad01fc0c092f060233af01fc0d1720050233af01fc0d261140060133af01fc0d0244050201fc03090f092f31070133af01fc0d12251f210701338702a40d261f131f070109090d031f1f031e080133af70018c0d0210252f110901029c0312131c041f0704338f029c0d262d07030e0c090135ab0d12251c0303140a090135ab0104453593027e027c06000384010202ec010202cf010202020180030102206003010240400301018119d60205018319d504027c0406017c01030202027b040001fc020121600501181b02ff52040101fc020141040201fc03020401fe012120407a0600018001012d5b3286029d1633170d12080a010202047904001735990202358701022d35850202018934a90180030134ab067a030134ab060e6c040133b201f80d1b20400601338701f80d12482106013585010431d90e57030230f912073c15050231d049170d1b050134ff0d12291807050d0f780a000180010132c401b11e01c017181011010e02770c00,477) else (if page<47 then (0x8020e0208071907031e0a0201c0310e051c05022202af11010f3f06035b32af01b7072317060402c9310e09040401b338060111060707030703021a040803020c0e021e1a070502d7021e0218050211080201e11707050c050201e010090638050330a201b101dc1d040401af121f03052f8501bb019f2404062f8501bb01c0031d050502bc09100f1910060433ab04060e040519010809100f03070d0803041907090f0803028809100f191306041103110408070306030c0a03018d0401a229040d1004080402ca3f0703071001030b0903308d02d70a201005050a01b60a20030d050a080302e120070907080907020f0504010f08071b08080806080d0212200601060b0603011e19071305045602eb0e010910060411190e07030601090804029f1e170b180601020708060b0205170303010d040101870900359a010103ac318b65030101e0100807040201e0100e030301f008060141050101c0300807040201c0300e030301c038020401f0080601210501038215020101c0201807040201c0201e030301c038020401e018060111050133da01023f050507100109040c09011c110803062d34da110107070907041e190703060e010b080102f9080703020c08070202df100e01050406070202bb2019080706030a080101c020100f040201c0201e030301c030020401e0100e0109050131be0102039f0103039b01030397080401860400,522) else (0x185019f071822180705020b0a011b01830401ca22040807040401ec0405030338070232c503020c102f060301c0013703042eea1b01bb0196193106042fd81b4f01fc01020903090c200c07180e0202ac03300f0915060202bc09100f191006036001900f09182006056001900f091f19030d08030f05041f1907090f080201c31a0a17010e0602043401ac0c0404071910030c0b022d02dc0703170505038907030707030601030b0a020c0804030c0a1507030a01b60d040f0a10050a0902510291100f30050302ca4603071103030808020f300302041801050409031a1e010501030507022d01e332be070718022f17010a0b0138010220200202180102300103101002020801023e01031e01030e020803010e2306070b05020191010b018d01a63003070907030c03070b0101c0201003041c140c0309040f0703028908300708050507010401013e0102221ab60203221ab50203202002021e0102300103101002020e01022d1ac602042f1ac5040c0402380103180103080802020602020101b7010901a70802040c040b07032d2f2d31ff01e010060501b70a030b02080741080201e10f08072005037501a8070708021007050106120f28050402bd10080719050401910e0121160a06042d32fb01c030080706032601ca0f071008071b05210101870c00,490))))) else (if page<53 then (if page<50 then (if page<49 then (0x1e01032419d202052419d1041c04030e0103060240030101e0100807053d060102aa110601210f30070101cf10190601052b070102af05090121172807012d32fb01df030501c31c11080722060120010201e0100f051d05023010020238010308080202221ab60203221ab502033e01030e010306022003012d32f901df1904042d34ad0806011e110807031f0b0101c0300807051d060102ba1509011127060201b001c3320304010c12200a18060201c0350901050c0718080101c007191e010513070101f0010707050b060209130903110c18070301c00f12170403339417020503050602ed0107070404121e0201070205090709025c01c2271a060117010609020a07070507040602041724030112060130010220200202100102380103180802023e01031e0103060210030101b7182903060711010f1a0601051c090201b001c33c03044902b304022d0e060301b001c03f0509050301f9070f02101a06010707130b02029e152c06010e040f0802010c15270e0a06037f01a8150901191e010909020609060b1e0106030f090101b201bf1029040401c0200205019f221f0305019f241d030507050a2111180705080202a937040c0c0703020d09010c01010185019f0718041e1807070b01870b00,468) else (0x401d10b100f050301cf1103100c05030198070812040501e0100807040301e70c0804040301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e30070131f002be18020807110703061b0f030e0f060202a501075001a807111028060307140d20080503018801b608023001070721090101a708120807031f1f080101c0380204060b10030503110d280404061b0f19040407060b300805042d34a107111020010707031e0b0101c030080705050201c0300f030401f0080703021c0601182703020408070504180a013209080304030a0410090131df0907090f032d070301a201b20e310e030d070301c038020407061b20180504029c3f030e10050402be0802102001070709070a0301d72404030302e9411f0301030e070101c020180705050201c0201f030401e0180703020c06010201de020e0f05310702030d0f0d04080716080201e01807060b050102af030804020201030a061103190403140a1101019101ac142803050f070201e71803022b0806022c040803040903030603090b0101c0010601020b01091820070501c31d100f040302ec01070291040c040b050301d6070d130a150a0306090101c020100f05050201c0201f030401c030020501e0100f030204060101a701073011031c070201e0010f0f05140717080201880b00018419d40201018419d302011010020218010308084001870400,534)) else (if page<51 then (0x2ba2902080b050202c7010502c2010502bf010502ba010502b7010502b3300c0222050102bb010602ac0730030402ba29070908050201e130be02e81108071f070107062a110807060301cd022e02080205031c090101b001c0201e0111060101051923040c020c0105040c0c0102bd011e1904040289180705140717070202c91f19070314060202c93008070512060201e92018030407060201e9201807050208070102b329070920070601070c02ab08010526040a0406180c0202ca0711101703011d01090a032d02df041a01030608080202b329030d11010207050304018a0c0010100202180103080840030108023e03012001031001030804020202023c030120200202380820030140010308021e03014001030804020202021c03011030020220100202380810030140020e03014004020202020c030108380202202002022001030818020230010310100202300103100808030101c02010080705014001032001031002060301400103200402020202040189040002b00f0504010f080741090102b20b100f033e01880700,402) else (if page<52 then (0x2b13c060510050304020e0301400802020206080301043c020220200202201c020230100202300103100103040c04030101a11f3c030201c0201c030201c030020301e010020301e7090c030401400103200103100202030102bf040913040d1205050301018d0c0001e0100c03030638070102a50705071d100c0321090102c5010602c0010602bd010602b8010602b5010602b0300c030918060101c007191c0311060101c0201c03040d2c040807030603030e0a0101c020020501c11f1c0309050201c0201f030401c03c020501e01c03030608060101c020010f010e05070101c007190718050301c020100f040301e0070907080302018c080033e10101019d32c6020101fc0201700401600101400101300101240101220101019f1e2a030301bd03271814050101bb05201f12050110010101e01e01090b050101c0201f09090501080101019f1031030401c020020401af1819100f05020807030607030506080104010102018b020002bb072907092706012d01f00f09011703130a260a0102b329040f24018a0600,398) else (0x2d820020501a018281008070603019009001e01030e0240030120010310010302043c03012008380301400102100102022002010818020120200202201010030140010320010302040c0301200802020404080301023e020220200202201e020230010310100202300103100e02030101c020100e01018f060001b001e01e030501e0100e01050438070102b20e33030502c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060101c0201e030401bd0a160a170109070201c0201f030401c03e020501e01e0105040806010183019f0d1e161e01090404018e0b00101002021c01030c0440030120010310023e03012001031001030408020202063803014001021001020420020101c00b10081c05010818020110300202201002023c0410030101c020100f040140010320020e018d0400,328)))) else (if page<55 then (if page<54 then (0x1004020202023c03012001031008020202060202040438030101ff060a203005012020020232fd0103301020030101f0030c091b1d1f070140010310021e03014001031004020201f0030c091f19031c08014001031008020202060202040418030102b10d020820191707012e31c1400302103002022f85038a02032020020220010310101003010f05040720030204180f0a0140010320020e0301400103200402021c0308042905031c030809081c030c080132af010340010320080202020602020404020202ed030309010303070201c02019060208060102b32c011d010c060201cf2d020401e00f0d030a050201ef010531eb2d0f030531e60111210e0907060201910a0001e0100f03023c060101e0100f0306050201e0100f05040301e01f020501f00f03020438060101c0300f03021c060101c0300f0306050201c0300f05040301c03f020501f00f0302041806012c02be32f91b3711060101c0201f03020c060101c0201f09040201c03f020501e01f0302040806011c0103071101020408031c040711030301030601900a00,403) else (0x2c7022b060e160601040e430302029030e03b0f02b301201110150a0101b718301104027301c00c32010b0613080102a4182d14040202a5043c0513110601029d01020c07020130080331eb2e17030232ec030c0702010622080e090b020a380205070a0607020c360204080c040d0801019f1e231f04024001a01e221e050302b32903040911060301030b1023040b0f080302df0d0809010c06010f090304111206080c070a02019f1c020503120a25040402a51c241c04031001d00b0809050302a9172a030502a02129030502bd38050f08030a070108010101c00f110f100502019f1841030311030429040402ad01064001a01828040401c020020401b7181118040302a00f290a0204100808031f110807050407060801040101221a02010306120703030a0102019302002d31b7020102a407110701470601040308040c0444070102be010502bb010502b6010502b3010502af010502ab18040242050102b7071801103706012d32fa01a907070a0e0220090202b007070a0707041e080202b70302020a0e11112609012e308d02c91f19050330bb02c91f12070717070102a20d130b350d0601232001de01051a06040216200c0c0101f903090208040c0429100b0b0102af1801103007019207002f856b01e00f1005044708011b02cc020c20050210010301f00f0302031040070120010310023e030120043c01910400,516)) else (if page<56 then (0x103002012801012401011e01011001013801023c0408030140010304020603013c0102380802020404020102c841020302dd010402d9010402d4010402d1010402cd010402c83804030202c83306030305014001030802020301524201bd030e3111100101950a0002bc010602b9010602b4010602b1010602ad010602a81804031130060102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e10060160019c03091f19060501bb14110f0d0309070101c020020501cf111c030306060101c0201807030201940700358d01015b34b6020101e301025b34b402012d029133d9030101fc020168040160010133df57020148010144010142010133ce0f012036050101fe014127040102b80429030302a103180920042507012e010202a9112b082405012001010103030503092a0403081c0b0102c72d0f1b040101020c090329040f0802029e1533030303040f0201300e1601930900,355) else (if page<57 then (0x8200201021e020110010202b00703040809290f10090131ef40020208380202202002022018020233ab101008040140010320020603014001032004040199040001e0180703023c060101e0180711040201e01f020501f80703020c30060102b93807030e10060101c0201f030204019807002001020801020240020110300201380820030140010308041c030140010308100202040c1003012020020233b50103200103081802023e02080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806010197060002ba010602b7010602b2010602af010602aa010602a718020507030e0a06011130080101050418060111082809014201b607031e1a060111090201c0380601050c06020807080105260601050903100c0102b3042806010e03010f090102a705090107060201112008080c0101050c0d23050501c0201e010504060102cb2817030618030703221a02010306120102040301960c00600101080102044001950300,381) else (0x200202019d040001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a8010602a53c03030e1006012eae03ad02019c040020010201fc03111104020401020240020110010202af1c020930050101fe01180c1d230601400102040102022002010818020101b90719071906060120200202201c02023e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc030903350c0309070a0201fc030a5204033c01031c0402023c01031c0103020202030101c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c02011130060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d020109180701221d030608110203019a0900180840030120010308023e030120010308043c03013499010320010308100202020e0202040c020234c601050b300501402001990300,350)))))) else (if page<68 then (if page<63 then (if page<60 then (if page<59 then (0x40100202020e0202040c020208081001a1040001e01f03020408300701018b01c31c2003060602018b01c03f0302040602018b01c03f060318060101c0011f1f05050401c03f02060703021c04070411101703020408100901040708012805072d34a604211703020408070901a00c001e0240030120010302043c0301200103020838030120010302100202040c0202080830030101e01108060504290701202002023e022003010390010202041c0301400103020818030140010302100202080810030133ab02130d040120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe0105040830060101e31c0504080f21070101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e070001fc03120a4405011c0440030120010304023e0301200103040838030120010304100202020e020208083003014001020420020101fc0303061f191f070103901e020101fc03090f1028060210100201202004030103ac02019d0300,388) else (0x2b6010602b3010602af010602aa010602a708060121050202a609050a1e0320070102ba0e0118061a09070102a3030e102005040711101b050807070201c0300803040301a607005001010801020440020101fb0411071824060120010201f00c032004011801011401010e010102b00d23100c0501400102380102040802010c1ad802020c1ad702023c0102380802020404020102cd010402c8010402c5010402c1010402bd010402b8380403040140010308020201a5040002bc010602b8010602b5010602b1010602ad010602a80804032120060102b0030c090304190c18090102cc010602bc0c041904060e070102b00c030504030c10190c0a01010e09181801070106050a0101c0300807030201a4070002be32f952030120023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c020208083003012f8502ea0203202020030140021e03014004020202021c01a10400,356)) else (if page<61 then (0x801032f34b1020502be010502b70801200402021e0202041c020201f8070315040301ff03020c0718060202c007100c20050101f00708062a05020c03050403150c031809012e30c1028a02091f0f11080133b301024001020810020102b007030202083207022d32ab01f8030421060301f807140d200f0601020e02016f31e04003020838020232fd01036f329002033010020233ab07090302300808030101f00f062204030c03050718041907080101f00f0302073606027d19d202037f19d10203400103100206030101f00f0302053a06027d19d202037f19d1020340010310040401a9040001f0080703023c060101f00807031e050201f0080705040301f00f020501f80703021c20060101c0300f03020401a807001001020801020240020120200201380810030140010308040c0301400102100102300802020208020130100202300e02023801030808020231990103380103080602030101c03008060101a7060002ba080601212001a60700,371) else (if page<62 then (0x1f00e0121040201f00f020401fe010918200501019d3290040f04016f32c30c030101c03e0105040801ae07006f32d202016f32d002010c044003013e0101100103040838030101fc030903152f060101fc03090310062e07015001fc03212d050101f00f03061823060110010304200202081820030101f00e011e04014001023001020410020101fc030315290f06010e01013c010237199202053919910208360502301002020c0402010201ad020001f00c030938050101fc03090731050101f00c020401f9030321040201f00f020401fc03091820050102a1030a0334100601339001026f32a3020202d90804020e0226070233b20103019d32970c0201ac05002d34aa02032d34a81003022d34b00203080802025b34aa0f030334aa070803035b34b2020402be010502ab01070140050110010308023e03014519d202034719d1020310010308043c03012d2f2d31cf01f80706032d32ab01f8010621060201ff03020c102f06012d34ba02032d34b8020310202001a90400,381) else (0x1f806011130050101f8060121040201f807020401fe0111102001b606004201014001010a01014001020408020106010138080202040401b3030010023e03011004020202023c03011008020202060202040438030110200202021e0202041c0202081820030132cd0103103010030140020e03014004020202020c030102060801b1040001f00f030204050201f00f060338050101f1060805040137070101f00f03021c050201f00f061b040201f00f0306040301f00f05030401ff03020404035b32b301f001020c060502a901020b01070218080201f00f0505172006010c060a1103050201ff05040118021d070101f00f0302071c060201f00f0a1701061901b00800441a940202441a9302020e024003013c01011001030208380301100103022002020818200301300102551a820204571a814003033e021003010c01014001030208020201fe0105010833070808013e0102301002020e0201af030001f00e01093801ae0600,363)))) else (if page<65 then (if page<64 then (0x3c04020140020201bd040001fc0303060830060101fc03030e0729060101fc03030618050201fc0309030401ff0306081020060101fc031216040201fc0303190c19060101fc03090310141101bc08002f850102432eac03900301020240030130010102f001020401030220020201fc03110b0620060102f520080e04013c01023e02040301040201bb0300018501056d01fc03030301fc0201212005014e0201fa0201040d2b050201ba0b003c0101020e300301021e02021010200301380802010401b9020001f80703020c30060101f80703021c050201f807061b04022d2f2d31cf01f80711070301f80705030401ff03020c10050201f80711030d20060101f90605130a1f060101f80711070c1d060101f80703022b050201f80714041811060101fb04031e170901b80700060240030101f80304030e31060108010302103003010801030220020210102003010304030b03270a0701083802023e0208030101fe0105011b20060202040b10061a060201fe01051c07190707014001030204040301400102080202012d32ab01f807111020070201ff11030e0e110101b7080003b101b60200,426) else (0x100802021c01030c0408030101e00711030201e01008070401200103100206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c504007e01e0100c030306070101e0100807030201c4070002023c0301020602020404380301020e0202040c0202080830030101fc03040e2a0501021e0202041c020208180202101020030101f50a11050b15060101dd041e0504080d01c10800038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c0202081802021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a080101fe011414040201fe010504150a1901be080004023e0301380101020e300301021e2001bd0400,368)) else (if page<66 then (0xc010302020201cb040034d301032d34aa1003022d34b20203080802022f34aa0708040302ab01070120050110010308021e030110010308041c03012d33ce20030210100202180810030120010308020e030120010308040c030102ec09200302081802021b02d119030310100202100103080808030120010310020603012001031004020202020401c9040001f0080703021c060101d00d0502080514070101e0180703020c060101e0100f03020401c807001001020801020220020101ed120603071806012001020801020210020110100202100802021e01030e02080301200103100404030110100202100e020218010308080202180103080103020602030101e01008060101c706001001020801020420020120010208010204100201181b02d129040201d31008080c050110100801c50400,311) else (if page<67 then (0x2d33f102025b33ef02035b33ed040201d405000390010210021e03011004020202021c030110080202020602020404180301101010030103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f030204050201f00f06031801d006000e022003011001030208180301101002021e0210030120010302040c03012001030208080301021e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c04200301100103040818030101fc03030e0b140601101002021c0410030120010304020e03012001030408080301041c020210100202100103040c04030101f00f05040118060220010310020201cd0400181b02d12e040101f00c030918050102a4030a070c14060101e01c0303060801cc0700200101200102040102021002011010040301101002021c040201cb0400,331) else (0x40c02020808100301021e0201df040001fe010504081001de070004021e0301020618030104100202020e100301041c04030120020201dd040001fc03030e1001dc060001e101022d33ec02012f8502f0020102022003011801011c01021e020403011e01021c040202020201db030008021e03010804020202021c030108100202020e0202040c100301081808030120020603012004020202020403015b33ce18070101d9060001f807030e1005015201ff050c010f01d8070006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d7030001f80601111001d60600080102042002011e0101101002011801021c040803010601011c010218080202040402010201d5020002b4010502b0010502ac010502a9010502a5010502a00403111005012d33f30201d40400,323))))) else (if page<73 then (if page<70 then (if page<69 then (0x34ba01013381010132d3010132960101019d31e6020131d001011001010801010401010201eb020034e901015b34b00901ea040008020e03010804020202020c0301080808030110020603011004020202020403015b34aa08030302a40701070101e9060006021003010c01010801020e020803010401010e010208080202060201e703005b34b6040301e60500080102041002010e01010801020c040803010601010c010208080202040402010201e50200018933d40f030134e601022d34bd02022d34bb02025b34b902032f34b1020402be010402ba010402b7010402b3010402af010402ab08040201e4050002021c0301020602020404180301020e0202040c020208081001e104001c02ea020101ff030204081001e0070002041c030102080202040418030102101001df0400,305) else (0x1f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d020002900101028801010284010101ff010101fb0289020002020201fb040002020401f90400020404030102060201f7040004020603010404020108020201f5040034db010134ad010133ff010133d601015b01022d2e02022d33d402010801010401010201f302002d01b633d501f2040002020c03010206020204040801f1040002040c0301020802020404080301121ac60203121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed0400,304)) else (if page<71 then (0x1cb010101c7010101c302c1020001da010101d5010101d1010101cd010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101f1010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc02990200,278) else (if page<72 then (0x1b9010101b1010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b9010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d0010101cc010101c8010101c4010101bf02c502003596010101d8010101d3010101cf02c10200,278) else (0x19901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a9010101a5010101a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e10200,276)))) else (if page<75 then (if page<74 then (0x1870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a010101910101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c01010197010101940101018f038d020001a8010101a4010101a00101019c0101019701010193038902000197010101930101018f0101018b01010187010101830381020034d802ff0200,276) else (0x5401014f03cd02006501016201015e01015901015601015203cb02006701016401016001015c01015701015303c902006901016601016201015e01015901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501016101015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c03a10200,225)) else (if page<76 then (0x2603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501013101012e03ef02004301013f01013c01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005101014e01014901014501014101013e03df02005301015001014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015301014b03d102006101015e01015a01015501015101014e03cf02006301016001015c01015703cd0200,216) else (if page<77 then (0x5901012b35c902005901012b01015c0235c703002b359d02002b359b020002bb0101029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d1020001b301014301011533bb02001533a502002d33a302002b32f902002b32f702002b2ff10200152df702001804e702003504ca02002f01012701012301011f01011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012903f70200,251) else (0x2b37ab0200379001002b36ff02002b36fd02002b36d302002b36d102002b36cf020036bd01002b36a50200018701015901012b01010236a302002b36a102002b35f902002b35f702002b35f502005f35f20200,83)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank12020 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank12020).symm
def seedValue (i : Nat) : Nat := bankIn (if i<4946 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<4946, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank12020) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨1307,0x36479a211803d81e40e006d030417e0bc05b82a4140098049021c0c005801d00dc06201f,59,0x384c61e0d961d3443405da8d8d1b203d005a5078f161c1e445bc075c269a2c7c520133911c04cd089f11262238146c110830501a606b47f4008907b610f03cf87aa256e4b8098813261f861c244200fc51f0a3a885ba0fca185822581be00cc003a105c8c1135126904ce85301345⟩,
⟨1884,0x36fdb2308083a81b40bc05d02c015c0a9053028013a09b048822010e070,15,0x339885d0cf61dc82e9892e8cb924d44a28946128818da2c305870bd9⟩,
⟨3156,0x6a704601a908083f81ec0f207803a81c00da06082f01740b705802b81520a004e8248122088043812008003a,19,0x3dfc62a08e017c42fa03f50ce6188e211c67b0ee424ba32e4945128c25104be05ec8c2c⟩,
⟨4946,0xdbf6c8f53997611804041fc0f607903a81c00da06082f01740b705802b81520a004e826c12408702000e8032009,16,0x11c03d5879e8ee418da319462a0b160eb80c1402f805a04423f0c00e8c2c⟩,
⟨4947,0x3757ac8d2065d81ec0ea07402f01740b805b82b81520a004e822410e08003a01c40b003c01d00d806202400f806c032008,20,0x620f68160066d03540cd419c034406140c145e68bd50e12460891c935117b230b0066001d⟩,
⟨986,0x6eaf591a9b07b03a81d00bc05d02e016e0ae05682a414c0a004e822810007403901c40d405a02c00f0074036018809003e0190090044010005,16,0x6e24c41b283da07b808e40d5033806141c248c1123926a201a006606a4⟩,
⟨986,0x6c8f591a9bcbb08c02020fe07b03c81d40e006d03041780ba05b82b81520a004e824811008703901680b003a01b00c403e019,52,0x20bc3db45f10a9919cc0114094090619ec2e9862a030507b44b381b90fc316f01f442e387da16e0409c56f102415d81f64945126a24ba4a307720cb9251031b46160f4f169411040d69352163e4ce844b0e5a0e120df0066001d23044d449a40bd9⟩,
⟨986,0xd91eb2348197611804041ec0f207503801b40c105f82f016e0a9050027412408703901680b003a01b00c403e019,44,0x6700c14336873526680f68352125d19724a309440c6d26a62b783ec8f4f20482d2822087da0b8e1f440d69352163e4c407e187091f8a3f287c28bd9185811ec72d089606f8033000e918226a24d2099d0b78⟩,
⟨986,0x6c8f34423007b03c81d40e006d030417e0bc05b82a4140098049021c0c005a02c00e806201f,33,0x7ea0d6c4cd035c9339105829005920b2307b42de028f132610803e145ba0fca2480134026c037c0198007420b918226a24d2053013450fd629787e2851b⟩,
⟨4947,0x6c8f53824b0f804001e40f107583041600a902c007c032005,12,0x35a017c22088e016943c9479b118226a24d20066113e⟩,
⟨4947,0xdbf6c8f591a40cbb092c46010007b03c81d60c105e02dc15c0a9050021c0fe05801b00c403e019,48,0x162a261c4bc094812d024c4845099e189c31405b80be31ffa1d1877a8eed15b431946368bcd060a0d10587135324ba4a2894a12a425444a8042c92fe262c3f0c384921f26a24d2000e8c2c112c4ce83ab0f76226c44e499a113e⟩,
⟨4948,0x3647a9cd3689984961f008083e81e40f107703b01820b002c007c032005,19,0x41b07ce08e015b4017c3e301ad166e11045b80b4a204a40908c1122c26a24d200660b78⟩,
⟨4949,0xda96c8f5e9ac7073039010007903881a80b0019,8,0x156210fc3e30ad4088248b09a89348⟩,
⟨4950,0x9984962300cd06401f40f907b03c81d00da06482e81700b00500248122087,8,0x17fc43406c80bee1b1a4aac95b8e5a⟩,
⟨4951,0x6c9358e17e0a4038010007f03701a00ce06002d012407c01f00d806402e005,6,0x46700f2104c26801f203dc⟩,
⟨4951,0x1b52d91eb1c4cc24b07d03981c80e004001fc0fa07103001680b004901f007c032005,21,0x126134023384f10826092206a89ab8ac3151e2410094005f268a46088ea924026a24d20066047b⟩,
⟨986,0x36479a211803d81e40e006d030417e0bc05b82a4140098049021c0c005a02c00e806201f,60,0x24ba4d58946126a18da3be07a00d9011c04d5c5b8102716944d545e6830506882c389aa0b7826a64d3458f8a4026724cd089f1139226e44d8893111c1eec2be01ed07560a364ce83f58a0414c0297897f13261f861c244200fc51f0a4d145ba0fca18580df0066001d082e46089a89348⟩,
⟨1307,0x36fdb23cbb092c2020f207503681820bc05d02c015c0a9053028013a087038016003e019,15,0xc143ae005a044206b42208b4a20482c388c113512690033000e8e5a⟩,
⟨1307,0x6c8f34423007f03d81e40ea07003681820bc05d02dc15c0a9050026010e06102c00f806201f,41,0xab00f8c20882208b4a204e3f9c49a09680df225b028d8938163e15fc2bd882410502de028f1310264c1c24903122c248030b026804d806f814fc5ba075606f61090066001d23044d449a40417⟩,
⟨1310,0xd9189984961f008003c81d60e005802000fe06102f016007c020,16,0x12d825a058709341f3e24e04cf0b1f0afe15ec414120624804d449a41139⟩,
⟨1310,0xd91899849623008003c81d60e006082c00fe06102f016007c020,9,0x102316942dc05360a6e0a3c4bf898b1348⟩,
⟨986,0xce808c01ec0f206082f016e0a905002480b0031,61,0xc4013ae05241ee03fa17c416085e682a3060a0b5c1a8909e12d024d049c099e0afe15ec5bc051e2272146c3ab037b084814fc1ed04d0141c13608790a1d100a0df006604170dfc007c616001d0dfa4c98994070910803f147c2850d1d441c1c9a28b741f941c188c11196240c4d449a40708⟩,
⟨1307,0xd91e5204600fe07b03cc1c00c105f82f0170092043016006201f,41,0x103112463f584988ae9127028c04cf05140afe15ec44a86e60dec16344340e5a0a7e4cd06698cc3199829105c78b8325564b0c985131610802dd090313512690433c88f914e22a82be489a9138⟩,
⟨1310,0x364623008003d81e60f105c02b415208003f8160070037,14,0x7a88fdf15d21d885b5930a262c48b09a89348229c2be489a9138⟩,
⟨1789,0x6eac4941fc08003f81e80e005e00f807803b010007c03a014,3,0xe002430726⟩,
⟨1310,0x1b23cd109284600f607983801820bf05e02dc1520a0043816006201f,48,0x9e815fc29f8a5b26724cd037486fd15bc147806684d018363b9065d8c1e0eac14c844a86e60dde1bd82c6910510d04c587e1870910803f147c2934516e83f288c1120626a24d20594111f225245387dd0af9226a44e05ec801d⟩,
⟨1330,0x1d40c105f82dc1600a90500274132087,8,0x1dc832ec60d8c1e1f863f147c28bd9⟩,
⟨1790,0x92c23010007b03a81b40c105e02e816e0b205802b81520a0043816003e019,19,0x10f03a301ad17a208846328ee419724a2894b12a010ae21647e18bd918582258066001d⟩,
⟨137,0x3647a9ad1f65d84961ec08083a81cc0e406082f016e0b005682a414009d04381fc0e406a02c00dc03e019,32,0x211235e8672902717b84a24574884c18ca33d83c788e204420c1456f00d3035a02241ed876108783f0c8c11351269044d46160896019800745bc0ee4⟩,
⟨2782,0x3535a3ecbb07e823010107b03681820bf05e02dc1600a9050027410e05802000d8032009,8,0xe6a0c14426005a04423f0c00e8c2c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨137,0x1b23cbb092c4600f607983801820bf05e02dc1520a004e821c0c005801d00c403e019,41,0x84c0e6a2f341828338147c11040d68ade01121ad83f50f5626684ce452d92f226203f0c9a28b741f942ca088f912915f244d461608960198007437f0fba21e044e08c1135126903e147e28709⟩,
⟨137,0x67404600f606082f016e0a905002480b0031,50,0x4b4093406a224e03ab03050afe15ec1bd8581084814fc0448b780dfc033020b853209a01360402851e185800745ec851b22a83ee88a810f022700f687e187091b324c989940fc51f0a1434751070716e83f283831182240c4d449a40708⟩,
⟨986,0xd91e68846010007b03c81c00bf05e02e81700b7054828013208b02c80c404001f,29,0x8f811c22d2864a90df18ba2c3052f1337067e1fac18286f70a22331498513260e124d449a40a0119a821a03d1879f0eac441472d0ccc⟩,
⟨1307,0xd9187e02000f207503601700b705481e00e406a,5,0xfc215ce2d285760b1f⟩,
⟨1310,0xd91eb1c3f010007903a81c00b805b82a410c08003f81800b203e01b808003e019,15,0x20a41e1053c08b41e5428d8a3f14784d148cb124026a24d2050083db⟩,
⟨986,0x1b23cd108c01ec0f2070030417e0bc05b82a4140092043016406201f,33,0x51b10501178299853f0a3c105c1ed0756112a1bd82c6910510d04ce472d1334199833505c78b8326143f0c6cc932610803f145ba0fca24804d449a40a01⟩,
⟨1307,0x1b230fc04001fc0f207503801820b7054821c0b204101f00c403e019,13,0x51b10501178299853f088c1bd87e18b7424804d449a40a01⟩,
⟨1083,0xd91e74046010007f03c81d40e006082f01740b705702a414008702c80f806201f,18,0x945043b25444a8042c88680a364c288c11351269030b020b8c1d14021c247e19328⟩,
⟨1307,0x6d436460ea04001fc0f20710350198070037,7,0x1f3856a8ab00f2a48b09a89348⟩,
⟨1310,0x3647a9ccbb08c02020fe07b03c81d40e006d03041780ba05b82c015c0a9050027412409104381c808003e01d00dc03e019,35,0x4a062a0b701782409c5738b4a0a362a0c57607721048124458b01a90eb84d4858f8fc316e846089201351269030b089a80cc003a2de023d8e5a10d010f01ed8bcd⟩,
⟨1330,0xd9205f81c00ba05702000fe07303000f8074031,9,0x7ea0d6c4cd035c9339105829005920b23⟩,
⟨1310,0xd91ea7334423008083f81ec0f207503801b40c105e02e816e0b005702a414009204381c808003e01d00dc03e019,11,0xc1428f008a264c46089a89348003a134026c0868⟩,
⟨115,0x36fdb23d7a65d846010107f03d81e40ea07003681820bc05d02dc1600ae054828013a09204381e40b204001d007c032008,35,0x640039830a25140c144cf0bc1108e2bb05df8f3e17aa1fa87ab0afd11c44cd00cf9339088211902260fc322ea46089a8934814022f6461611350198007423d8868⟩,
⟨115,0x6c8f34423008083f81ec0f207503801b40c105e02e816e0ae054828012408703001680b204001f00e806201f,36,0x183036583a310d01f763d0c6598f4f169401cc28f1352163e14c899d0a0414c04c28993134516e849009a8934817b230b020b8c1d14021c247e18b781cb4134026c0868⟩,
⟨115,0xce808c01ec0f207503041780b70548280124031,51,0x30606cb074621a03eec28f0f4319664ce857389a416942090414045308bc115c29f807321e428744028868112a2de021d8417183a4c287e1870910803f147c2934516e83f289201351269028045ec8c2c07b4022438407070a1a3a883831328⟩,
⟨1083,0x364624a11804001fc0fa07b03c81d80d805e02e016e0b005482801320960438200070037,16,0xeca2d287fe8fde15b43bd46308c222516499c6300bd226144c589a40c2c⟩,
⟨1310,0x6c8c46010007903ac1c00bc05d02b815208003f818009004101f00f00700370188090028005,30,0x1ca8b3d0e4c3ff43f58b700dea03185870f2511c04ce85300a5e25fc4c5838493451eec4470893113622724ce499a113e163e0e649a89348⟩,
⟨178,0x6c8f34424a11804001ec0f207583801820bf05e02dc1520a0043816406201f,46,0x5b800b220463cd85a5045308bc115c28f039900c006f01c380cc082e10ec3cf87560dcc1bbc37b110510d04bf8985131606e44c987e1870910803f147c28b741f9446089a893481402007457c0f762238449889b1139⟩,
⟨1083,0x1b23d3687e02000f607903801b40a903001680b2019,13,0xf4021be23802270b4a2674281022d0a60268a280499c9334⟩,
⟨178,0xce808c02000f607903041780b70548280124031,31,0x23807a0133a21be26905a5045308bc112c22b843b082e21488790a1d112c02c89850709268a28041ed00890e101c1c2868ea20e0c4ca089f0073⟩,
⟨1083,0x3757af4d6387f01fc0fa07a03b017809d04001e40d0037,10,0x74689b91ff21eec3b287950ed22dd09161351⟩,
⟨1083,0xd91e9b443a1fc08083f81f40f607a03c81d80e907303901c00da06082f015209d04b021c0c005a02c80f806e01f,35,0x3838620096513ac14dc4ec8a390ee42a3c09408e0161c2dc07a01024204e2d2821d934d163e4ce85020a4014c04d145ba124026a24d20500801d26724cd05bc0ada⟩,
⟨1310,0x5f82f00fa04001fc0f206803081780b405901f00e806e012,11,0x1f949178b3710520d943e7079513b426fc3b48828⟩,
⟨1083,0xd91e9b73a024b0fe04041fc0fa07b03c81d80e607203801820bc05d02dc15c0ac054828013208702c80f806201f,64,0x1abc0c144dd034412644ce83f588b1116e040447008e102382a940940aac151e1dc85870b701e8040908138b4a0a3c4d3458f88280a7e10ec56d0c6d25161ce893392640b9c3bd42068c1b17a4304c2340372264c3f0c3848b74245849009a89348140200746160b78100a283850e934521e4134026c1328⟩,
⟨1330,0x1b23d36e5d846010107f03d81e40e006d03041740b705702b015209e049021c0c005a02c80e8062019,36,0x1c1c30f060c0e9a1b2c2ed486803051df03d0c1a20f4017aa2c384701024089c2d2858f933a0fd6281022d0a4014c0297895b92e026143f0c3849345140230b099c9334⟩,
⟨115,0x67404600f607903041780b70548280124031,71,0x383861e0c181d3436585da90d0060a3be07a183441e802f543f58b0e11c04cd8812133a163e2d284d2082808a6117822584570a7e14c820b843b21e428744028868112a2de0059113e227244d8893111c1eec01cc61603da256e4b809851316264c4ca07e1870910803f147c2850d1d441c1c9a28b741f941c18920135126901c205008089⟩,
⟨178,0x1bd7dbfe68b2901f807983801820bf05e02dc1520a0043016406201f,22,0x3f586f70a22105c22f0b4d1fba1d5844a858d220a21a072d0ccc14882e0c9930fc31f8a280489c1337⟩,
⟨986,0xdbfec933a01f808003d81e60e005c021c0b2019,16,0x143a21a0502044608bc26a45a6845508b23f745009138219e43c086e114e⟩,
⟨1083,0x1b2407983801520a603001680b2019,11,0x26b0224044711b44cd023193391408296c50090f0⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨115,0x33a023007b03041780b70548280124031,42,0x99c9334134e2368229845e0896115c21d8a0e143a21a044a83da082e307461600b22268437087810cf227001cc500808926a24d209a287080e0e14347510f851f8a1c186cc930a264c4ca07e18709⟩,
⟨137,0x34d997607b03a81c20c105f02f016e0a9053028013209303901980b0031,24,0xfdc0cf019f83051aa649a094c10222042407c8100e0a1b6a3f0c3848d9c1b8a37406eb06f60dde21a072d0da6⟩,
⟨178,0x1b22ce808c01b00bc05c02dc15a0a9050026412608003c8160070031,34,0x58f0b0d26a20cfc91603050f8c3d346a88ada1dec2cf49458ddd24ce49946d007091b3437146eb08681cb436985930f0722222e706009326265037406db8ee4⟩,
⟨986,0x1babdbf6c843f810007f03e81d40bc05682000f206a02c0124070037,11,0x2b884818f7716e01d803c687630ec448b05ba1351⟩,
⟨1109,0xdbe6c8b2ec23008003e01d00e407082fc1780b805b82a41480a004c824c06e031,24,0x60a0cfc6a98b0d24d036d894610c61da01e643848dcc1bac21a072d0da626684ce46e98f0722222e706008dd0⟩,
⟨1113,0xb805802a414c0a40500264126091,5,0x128b18ca499c6448d53⟩,
⟨986,0xd9165d846010007f03e01c80e105f82f01700b705682a414009904982000f205802480e006e031,29,0xf4d161a115458f03da262c375858f8b2615fa4cd099c8dd31ee23738988033f060a11647720f0722222e706008dd00e1221a072d0da6⟩,
⟨137,0x1b22ce808c01ec0e106082f016e0a905002640b0031,53,0x1351245837483d78b0d152c3d346598a640e8c1d581ed033f060a11644710e4401643b9071e0b431eac22547c28fca1f8a02247e18709199236706e28dd60dec1b984340e5a1b4c2c7c59313342672374c5650f0722222e706009326265037406db8073⟩,
⟨986,0xdd583f81f808003c8160070037,5,0x76224582dc05ba1351⟩,
⟨559,0x35359a211806a01fc0fc07803a81520a604c024c100079039016007c03c01c00dc062020,21,0xc6d1e7a0884471018e045e1dac3748b0d163c0f683848dd010d039686d30b211bac2bf41289334⟩,
⟨1109,0x6c874d80fe07e03e01e40f007503901000780390104078031,15,0x20405528aac15301fe491c86e915d62dc05ba135115b82c685a58afd⟩,
⟨1297,0xdd583f011406102c010407002000e806402400a,8,0x603680b784f223042dc09a883a8⟩,
⟨559,0x1b22ce808c01ec0e106082f81780b705482800b0031,69,0x4f2070446285b78486244e48b03748a67161a2bac58f0511075013402848dd914fe29f85320756045e115493d128b24e24a6094b92952044408480f90201c1436d41b90fc30e1233246cd0d9c1b8a163437b06ef0dcc1bc84340e5a1b4c2c845930dd61e0e44445ce0c01264c37406db8afd04a24cd099c8dd300e6105c0449328⟩,
⟨1330,0x1b22cd108c01fc0bc05c02dc1600ad054828013009304001e40b003e01c00dc04001f,28,0x18a23cf418282210a740c240c704d0079a0ea01d8837a07b636986cd0dd0173830049930b21164c375857e825126684ce46e98417⟩,
⟨137,0xd9167404600f607083041780b705482800b0031,43,0x14e83d98f3d15b432cc3a30532168614347ab08951d443e147e50fc5045e02247e18709199236706e2858d0dec1b9837908681cb436985650f0722222e706009326265037406db8afd26684ce46e98073⟩,
⟨559,0x1a6cce808c033c19808083801820be05b82a414009904981840b0031,26,0x6e90319161a143419e033f1b640c1481210281aa6368496a12e0264c4ca07e18dd60b1a1bd837908680eac441472d0da6⟩,
⟨1783,0xdbdec8b34422108083fc1c00c105e02dc14009804981e40b0031,40,0xe4c0e343748b0d16742c785b7851109b20ea02e704d01b7236ac813102906e44c986648dd00b1a1bd837786e610d02c845930dd615fa094499a13391ba629343ab11051cb4369820b8b51⟩,
⟨1783,0x6c8b3a023011086a033c101070030417c0bc05b82a414009804981e40b0031,42,0x6368f3d044214e80c703cd07620de81ed850d1b641bdc97007090b1a1bd837306f210d02c845930f0715fa094499a13391ba62af85651111173830049930dd01b6e37583ab11051cb4369820b9328⟩,
⟨1790,0xcd108842020ff07003041780a004981e00c205801c008003200a,13,0x51109a02d2c6d5902820520dc89930cc91bac21a072d0da6⟩,
⟨1798,0x6eaf6459a20ce03f81c00bc050026012608002c00e004001f,18,0x5180dd90afe134029f84d9240c2dd09a88d9a26684ce46e98a4d0eac441472d0da6⟩,
⟨559,0xd9167404600f606082f81780b705482800b0031,60,0x60a323819f8e2f161a31b477c102415cc2d2c58f07060a1a36c837f06f7082e08bc934127a251649c494a1298252e4a547050db525a84b807e187091b9837346ce0dc51bac163437b06e610d039686d30b261e0e44445ce0c01264c4ca06e80db715fa094499a13391ba629340448073⟩,
⟨137,0x6c8b3a023007b03041780b705482800b0031,40,0x1b3a3cf482f80b216a214c87720b430a1a3d5844a8ea21f0a3f287e2822f0eac4414044933426722e706e992d4264c4ca07e187091b9830046e68dd00b1a1bd837306f210d039686d30073⟩,
⟨178,0xdd5e74046010007b030417c0bc05b82c01520a004982000b0038,22,0x3b1900b227244dc89b074922224a5078392a01b6a2d0c75b131626383f0c6ce0dc51ba036dc9161351⟩,
⟨559,0x1b2308083d81c20c105f02dc14009904982000b0038,19,0x36809340a7c253029903a4875607b42d28811102120403f0c6ce0dc51ba039686d31348⟩,
⟨1330,0x6dfb64610107f83981c80c103c8160082038,10,0x56a07b4161c2dc0813102924584d449a4134d⟩,
⟨1783,0xd9187602020f6072030417c0b7054828013209304001e40b0038,27,0x2c383c7879116e814c87838e0a25284d349320b1f1b421f245a88fc31b3837146e8086824584d449a40756220a08bc72d0da6⟩,
⟨1790,0x1b23cbb08c01fc0f007203801700b7054829c14009904982000fa05801f00f0062020,37,0xad613d227a050589e70ac21c9864487eb060a1bd419f8b0e163e2c945261339266844f889b0ff21eec3e008888f021e0e4be06e808681cb436989a89348266c4ce86ea9345⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨559,0xd91e5d846010107b03901820be05e02dc1520a004c824c0b0031,61,0x92810d628fc5928b1f161c3d80678033f1dec3774818830521ce43a464a8d531b40315473f1268251636ac9271298252e4a5470506fe16e04090814102716941bdc11792ab257a4b0c96a12da25e43f0c3848dcc180237386cd0d9c1b8a37402c686f60dde1b9837908681cb436989a29348⟩,
⟨1783,0x364610107903901c20c10400160082038,18,0x576112615aa2b50587134d163e1ed03e48b7010fa2d28810901f204048b09a89348⟩,
⟨1330,0x6dfb64610107f839018208003c8160082038,13,0xaec15aa1ed08930b0e16e021f42991026205248b09a89348⟩,
⟨1330,0x6c8c2020f2072030410007902c0104070037,17,0xac015622c383e507910f1a1e543c20b740a644d3458f87c9245849009a89348⟩,
⟨1790,0xda96c8c4600f907b03c81d40e407003581a80be05c02dc1640b0054826012c091,12,0x191c38bc6378ef825164a5094b8e0a1e0e3d3c88912d4⟩,
⟨1790,0x1b7ed91e7404600fe07e03e41ec0f007002f81780b805b82a414009804982000b003e01e00e0062020,47,0x14fc25908270a221bb052607f926721fac99a024e0dea44f88930ff21f223dd837f0305067e2c389a68372264c1c246e60dcd199236706e28dd01b6e21a072d0da6247249009a89336267437549a2841726502dc05ba1348⟩,
⟨178,0x67404600f606082f81780b705482800b0031,41,0x4b209e414fc43a8828147e2c7c37f0b7416e040908141027169414c83ab11050dee08bc059132626503f0c3848c011ba036dc2c686f60dde1b9837908681cb43698039934524804d449a40089⟩,
⟨559,0xd9188c02000fe07903901b40bc05d02dc1000790350160070037,18,0x8890aca226c2ac43b187ca1fd01e543d51310262c2dd09a68b1f0f9248b09a89348⟩,
⟨1790,0x1b52d9183d81e40ea07403901740b805b82c81600ae0548258114036,4,0x19661d187839112⟩,
⟨137,0x33a023007b03041780b705482800b0031,46,0x5478a9d224c1bf856d086f1562208829f8a640eac08bc9a68b1f0f9214ac5a1850d16e822547510f851f943f14059124024584d449a4008925fc3f0c3848dce199236706e28dd01b6e1bd837306f210d039686d30073⟩,
⟨178,0x674046010007b030417c0bc05b82a4140031,65,0x7eb0dea1da85870a0e163e3c9499b09a7164a23809a8933a26722dd0226045808a84d206ea93342016105c5ce113f227c44e489b8ff21eec36803a4911124cc4a507810f0725444a806da8b431d6c4bf898e132626503f0c3848dcc180237386e68d9c1b8a37406db86f60dde1bc84340e5a1b4c01cc5008089⟩,
⟨1790,0x36459a211806a033010106082dc1520a004981e40b2031,39,0x1c2c6e9071f161a0cf019f8305191c31bc79e8756203e23884d08a64148a113022c045413ee1c246e80dd60dec1bbc37908681cb436985ce0c01264c4cd099c8dd3082e36805008fc3⟩,
⟨1798,0x3757b22cd108842020ff06082f014009303c0164062019,30,0x1c1048b07501ba450884d008b62b705b80dab149a40a08131029204437582c688681cb436985930b9c18024c9857e93342672374c8c79351⟩,
⟨1799,0x1b21d3604041fc0f207503901c20c103c01c8082031,6,0x22a9021203e408037b06ef⟩,
⟨1314,0xdd5ec8b3a023007b030417c0bc05b82a4140031,53,0x52218de3be079e88e20a1a1d582258db2220a2934383870626a24b803848dd60dec1bbc37908681cb4369859313342672374c94a929424f4105c6d00a010dfc49a094c128b252e38287839111173830049930dd01b6e37146ce0fc3016402240399328⟩,
⟨1314,0x6c8b3a023007b030417c0bc05b82a4140031,33,0xef815cc2d2c29106fe24d04a2c94a1298252e382857e8f072668444499c8b9c164c374c99313281f861c246008d9c1b8a37406eb0db700e6280404480b2⟩,
⟨1790,0x1b23cd103fc1e00ea07203801700b7054828012608003e81e40d4059,24,0x133e21c422c04541474105c4fb8da024c82b285700dc1222444d46008dd010d039686d30a01268a48e49a89348⟩,
⟨1790,0x36479a208083fc1c80c105e02dc1520a004981e40b2031,41,0x7eb09c8134037a8a111b562c385071265163e27e04fb8b2514984ce499a113e1fe43e447bb06fe16e021f4813102920443f0c6e70dd00dec1bbc37908681cb436989a89348266c4ce86ea9345⟩,
⟨1798,0x6c8f34410107b03a81c80c105f02dc1520a004981e40b2031,35,0xf001ed842014081b884d4875608b01150532041713ee368093412981c143c1c88911351f8637306e70dcd1b3837146e8058d0dcc1bc84340e5a1b4c28049a29348⟩,
⟨1800,0xdbf6c8f4dc24a08083f81cc0e407083041740ae05601e40b2031,23,0x27cc4070a640ff21d583f58765166e1bd456a0b70161c408480f86f60dde1b98434123926a22dd09a4134d⟩,
⟨1415,0xd91e68846010107b03901820be05e02dc1520a004981e40b2031,45,0x6f5161c1fac812876a0b0e283847009f811f01d5852611050e102c7c5929339266844f889b9136224c3fc87c88f760e0c2dd037f0b510e1237386e8058d0dec1bbc37908681cb436989a89348266c4ce86ea9345⟩,
⟨1790,0x36460f907b03c81d40e406c02f81700b705902c0152096,7,0x4a507050ef81e0e3d3c8891135⟩,
⟨178,0x33a023007b030417c0bc05b82a4140031,56,0x10202a945560a8f0ff21db43f586f5161c4d3458f8b2526724cd089f11261fe43e447bb06fe0eac2dd08828b70204840a081010271694161c99b124024724ce89a88dd526904d1429100b226503f0c3848d9c1b8a37406db86f60dde1bc84340e5a1b4c01cc5008089⟩,
⟨1314,0x1a6c11804001f00f107503901c20bf05e02dc1600a90520280126037,7,0x43186db07991e9a37308888dd0⟩,
⟨1415,0x6f5f6459a211806702000e407082f01700b705802a41480a004981e40d205901f00dc04001f,32,0x90e0e081e089a107500f6c22c045409a0105c6d6879b218c23883cc88fb15b437306cd0d9c1ba021a072d0da616a22e7060093262672374c8c79196⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨1415,0x1bd7d91668846010007203841780b805b82b41520a004982000fe07902c80f807803801b80c404001f,29,0x6e90ed42a58505879915542cf43e7058724e42cf83ca870910d039686d30b1f164c4cd099c8dd31e0e44445ce0c01264c3740772122c⟩,
⟨1790,0x33440f605c02dc14c0a004981e40b2036,10,0x93409f7253029903a307561b38371472d0da6⟩,
⟨1341,0x3757b22ce808c02000fe05e02e016e0ad054828012608002c80f807803801b80c404001f,21,0xf3d0a7a238829f88f8149a161c5ba135116a22d0c99c8dd31e0e44445ce0c01264c4ca06e80db7⟩,
⟨1113,0x36459a207f02e01520a60520280126079038816407c03c01b80c404001f,24,0x16e60ef81de09a107b6116022a041708b21c7c18286e9067e4c9838488681cb436985908b261bac4cd099c8dd3⟩,
⟨1113,0x6c8b3a023008003f81ec0bf05e02e81700b705702a4140093040016407c03c01c00c404001f,30,0x93409f72518293477b05221e9a2c3422c8b1e0a7a1bf87720f561e0e4cd0888933917382c986e9932626501c246008dd01bac36dc5a88b43⟩,
⟨1341,0x1b24d4e69b734417e08f03c81d40e807083681ac0d405c02dc1600a9050025812808003f81e40b204801f00dc04001f,14,0x41483c20a7828384d383db08b0115020b879b2672238099a0795⟩,
⟨1415,0xd9183a810007f03c81d80e206a034819807c031,9,0xb2410582a0c3800aa024804d449a41135⟩,
⟨1314,0x36499a211805f823c10007883a81d00e407082fc1780ba05c02dc1600ae054828012608003f81e40b204801f00dc04001f,13,0xee40a443d5829e8dcc1b9c37346cd0d9c1ba02d4499d0dd5⟩,
⟨1341,0x6c934db9a207883a81c00ba05c02a414c0a004981e40b2048,13,0xc95188c105c4fb845e14984ce447013341992374099d0dd5⟩,
⟨1314,0x1b23cd108c02000fe07b03a81c80bf05e02e81700b705702a414009304001e40b203e01c00c404001f,60,0x126609e045a0a9f1a2228c04cf029d1474293087a8f9919cc27dc7bb9268218c4a303cc8ef6167c3b907ab053d0a442b802c388fb15b41f387f407950f541bf85588f071594444889a92fe26204c583848dcc180237386e80b51268a2dd029588681cb436988cb11e2245849009a89348⟩,
⟨1341,0xdebe9bb2ec1f008003c41d60e106082e815c09303f81e406e031,15,0x1fac3b5034214160c147d10d790e121bd837786f210d039686d30f76⟩,
⟨1341,0xd91e5d846010007f03ac1c80e106082f01740ae04981e406e031,33,0xb3d1ffa1f383b28ad4161c14f43ca92fe262c1bd837308681cb436985ba122c26a24d2099b133a1baa449889b1139269a2c7c5929339266844f89a28dd0⟩,
⟨1341,0xd91e68846010007f03ac1c80e106082f01740b805702a414009303c816406201f,48,0x54a0b6c2490c501af81fac18286f5067e2c38792925c192a28384701267082e27e047c09f708bc27d453207560a7a4bf899307091b9c163437908681cb436988cb135126904cd899d0dd51eec2c7c5929339266844f89a28dd0⟩,
⟨115,0x19d011803d81820bc05b82a4140031,59,0x3bd47fe8c6516e04a2c64a852c141c238093384170f2a1e8c4fc08f813ee11783ab0a4c220a14f499c9334227c44e489b052224804ce85ba13511baa4d209a284591686143444a8ea21f0a3f287e280b201121bc837306ef0dec16344340e5a1b6e37386d30073262c4ca07e18709⟩,
⟨137,0x33441f008c04001e20ec07403841820be05e02e01600a004b023411003801b808003e005,13,0xc5c19e4027084803051f3a35909931266254449389508eb6⟩,
⟨137,0xdebec8b4db9a20f804001e20ea07283841820be05e02e816e0b005702a014e0a004001e40b004101c00dc04001f,33,0xbbc01fa2870470078b20f02b680448ce51ee83ba865e0bd4003a2f645cb079c25424a8c94112a024cc4a8875b0fc326744cfc88c111f230448b099c9334⟩,
⟨178,0x1a6ecbb07041e20ea07082e815c0ac0540280082031,9,0x305065c33203180cb90e124a8092e92a4⟩,
⟨1113,0x1ac8d36e5d83e011008003fc1e20ec07403841820be05e02e01600a0010007c018005,12,0xb80648470096520d20c148558f9d1ac83e8c99d1334⟩,
⟨1314,0x3757b22d36e68b29023008003fc1e20ea07283841820be05e02e81700ae05402800f205802080dc06201f,38,0x74804d016d409785b803b60f161ed03e3111b15b4116414e8ce5003c3dd07750cd001644bf898b132625423ad8384933626744cfc2c686f60dde1b988ba918f24584d4499c9334⟩,
⟨1341,0x1b7ed4e69b72ec1c10bc03c01d40e105d02b81580a805002000f205802080e006e031,18,0x4700760198c2b88182864d065c2bd03180cb90e124a8092e92a4266c4cf499c9334⟩,
⟨1790,0xdd5ec841f80f007503941000790380160082038,8,0xf8e21f45a89118223e1f249161351⟩,
⟨1798,0x3645ac711288843f810007f83f41ca0e105e02e016e0b20568280110087,11,0x37cc7480bbc1bba3fe887891211eea3da09330eea⟩,
⟨1845,0x33442210fe04702000fd07283841780b005680f0040005,11,0x97c06684d01d2028c014e8ffa19ca44847ba8eea⟩,
⟨1314,0x1babd9169b734594811804001fe0ea07283841820be05e02e816e0ae05402800f205802080dc06201f,44,0x1f02f306098417060a037019f86e7166e1bf85b80735003c2e0c668053d0a444c5899312a124cc4a8892e92a41d6c1c247e1933626744cfc2c686ef231e1c7858f87c924584d4437306f6223e4cf499c9334⟩,
⟨1790,0x33a194812508c023810007f83d81d40e5070830417c0bc05d02dc1600ae05000f004001e,23,0x39d82848b520e6a30545af0cbc003c2e0c8050ccf1d621434988131626384ca095092a324ec4a8075b0fc3⟩,
⟨1314,0x6eaf6459d011804001fe0f607503941c20c105f02f01740b7057028012407902c010406e031,41,0xc581798304c1db8417072a03bc59b8b700e6a0c14081001e06823d5831c0b8f19ae4cc829106fe262c01cc6cc932626504a8493312a21d6c1c247e188960b1a1bbc8c7871e24584d4437b06e6⟩,
⟨1884,0x6c8b58f9a210e87f833011808003fc1ec0f107082f816e0b0057828010e03801b808003e005,12,0x177802708778bcb060a40208058d1c17f03e489930c30⟩,
⟨1945,0xdbf6a734db9760e085e01ec0f007502f81700b7054029814009904382000f205802080e006e031,21,0xae20c441d80197033f11c00c145e98bcc18b037f07050c1325284a8093312a2266c4cf499c9334⟩,
⟨1947,0x4600b0037010007c032005,2,0x66037b⟩,
⟨2030,0x6dfb5399760e085e01fe0f607502f81700b705782a014009904382000f205802080e006e031,19,0x4cc83cc83411f240c1468f8bcc179631606fe0e0a18261c249519294254049989510c30⟩,
⟨2119,0x1b7ed4e67432901c10bc04601fe0f6075038417c0b805b82bc1500a004001e40b004101c00dc062020,19,0x34647588be107f4143418283760f36023c06604170fdc00785c18cd1264c4ca093b12a0⟩,
⟨2130,0x69bb2ec0a80480104074031,5,0x5fc066e0cd03248305⟩,
⟨2266,0xe083d81820be05b82c81600ac0500264122087,11,0x31305f30c5c1c142f306098fc325284a8093312a2⟩,
⟨1314,0x1babd91674046010007f83d81d40e5070830417c0bc05b828012407902c010406e031,40,0x1a322f8075883fa0a1a0dd83cd80cc082e2368429001e17063ed06690f67100614884238b1f0f9248b08c1135100e63664993132824ec4a8075b07091f864cd899d133f0b1a1bd8373111f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨137,0xdebec8b4db9a2ca407c02000ff07b03c41d40e5070830417c0bc05d02dc15c0a805002640f205802080dc06201f,43,0x21481df0bcc07e431603c589ec1bf82b68705045918260a7400f0b8319ca3ba86680f740164022499312a125284a8093312a21d6c1c247e1933626744cfc2c686ef0de445d438f122c0dec1b9899c9334⟩,
⟨137,0x1bd7dbf6df3645a6dcd165203e010007f83d81d40e5070830417c0bc05d02dc15c0a805002640f205802080dc06201f,31,0x3e05e60c13060a00785c1833f0dce3340586853d01124cf499c9334264c4998951125d25483ad83848fc3266c4ce899f858d0dec1b988c7922c⟩,
⟨137,0xdebedfb6f9b22cd107c02000ff07b03a81ca0e106082f81780ba05b82b81500a004c82480f205802080dc06201f,39,0x4cf43b000bc11c4134072203b718b8318062c00f817980c143258c1315d600781a08638171e2bf466b9332011236649931266254449749520eb60e123f0c99f858d0dec1b988c7922c⟩,
⟨137,0x37afbaad9166883e010007f83d81d40e5070830417c0bc05d02dc15c0a805002480f205802080dc06201f,19,0x783cd842e082e022458f07c9245846086cc93261d6c1c247e1858d0dec1b9888f934f⟩,
⟨1113,0x3755a6ecbb07041e40ea07082e815c0a8050022c082031,13,0x114d15c24ce43269344266802c83180b9d15e8335c6680bd9⟩,
⟨2119,0x6601c20c905b8280132087,2,0x6100e44⟩,
⟨2535,0x1b7cd916b1f2ec1980bc03a81c20b7054028013208704001e40b004902080e006e031,14,0x50e0bbc0f162f3032d88520c241fe05758760266c4ce899f933d⟩,
⟨2536,0xd646a6f3441ce0e084702200ff07883841820b80540280132096048021c092041018807c018005,21,0x9622142429c8558bd81796259407c019200b8214818293260e124998951125d25484cd899d058d⟩,
⟨2537,0x3591a9bcd1073838211c08803fc1e20e507083041780b805682a014009904b021c0fa04902080c403e005,20,0x9d6097c1db893109a0316067c8cf6179827a014e8ce51ee81c249509266254416343778eea⟩,
⟨248,0x6f5b755b22d36e6884601c108003fc1d40e507083041780b705682a014009904381e40b004101b80c403e005,41,0xbcc060a03e019f86e7161a27a45b7873522e44628914922713ce23808a68b2016584cf499c933425924c589930fc30e124a8492e92a4266c4ce899f858d0dec1bbc373111f1826211c93312a2⟩,
⟨248,0x6f5b755b22cd108c02000ff07b03a81ca0e106082f81780b705682a014009904381e40b004101b80c403e005,45,0xd840f8e31403830b2c267a2f9805d8e0a09a037f01db8c5c18b02f30182864b0de80d0431c0afd266403e04238c13262c4c98950929425404998951125d25483ad83848fc316a2163437b06ef0dcc1bc888c111f⟩,
⟨137,0x1baad91668846010007f83d81d40e5070830417c0bc05d02dc15c0a805002480f205802080dc06201f,49,0xb6f166e2c801c8133902044cd03090afd0ff02a101e6071e0f921cd4915118a230045f48be00cc07b61e6c20b80f8197800785c1845901124bf898b0d99264c4a849518eb60e123f0c99b133a267e163437b06ef0dcc1bc8557111f⟩,
⟨248,0x36fdb7cd916b1f3441fe0e084001fe0f6075038417c0b805b82bc1500a004c821c10007902c0104070037018808003e005,22,0x182833f17982c3462c075c1bf84600705122a18261fb8993070925284a8093312a226744cfc618133d⟩,
⟨248,0x3755b22d63e6883fc1c108003fc1ec0ea072838417c0b805b82bc1500a004382000f205802080f8070037018808003e005,28,0x1f242fe058688520dce1fe054203cc0e3c48a88c0117c07b61e6c20b80f8229a2cb099e932625404cd899d133f155c447c9a78c30⟩,
⟨137,0xdd56c8b34423008003fc1ec0ea07283841820be05e02e816e0a805002480f205802080dc06201f,53,0x8e21178211c2e98417244c1e6c3c6077f0f2617803318a9315c22c78599096715c43e387c90b091a3e2f8418286f4068218e057e933226684ce407c0c30003c2e0c66880892638366499312a324cc4a8875b07091f86163437b06e60de42ab888f934f⟩,
⟨137,0x1b22ce808c02000ff07b03a81ca0e106082f81780ba05b828012407902c010406e031,43,0x39887dd8eed16a411e47be8cbc184839d82560be417ca2f987028d19182a2d785c190082014333c758850d01124be09881316263801cc6cc932626504a8c93b129424d44a8075b07091f86225888c0522⟩,
⟨248,0x3755a6e0fe04001fe0e505e02ec16e0a804001e40e005801f00f0070037010007c032005,30,0x7fe0ff3223a2dbc5868b3716404cf41c8133902044cd03090afd15080f3058f071e0f9248a88c0117d22f846081ed879b155c447c40180cc⟩,
⟨137,0xd91674046010007f83d81d40e5070830417c0bc05b828012407902c010406e031,36,0x1a3230545f00eb10a1a03e020b88da003c2e0c42906e71f6833487b388030112148898b00731b324c98994127625403ad83848fc3266c4ce899f858d0dec1bbc37306f2⟩,
⟨248,0xdbf6c8b3441c10bc04702000f607503981c20be05d02e016e0a8050022c100079030816008203801b00c404001f,39,0x12181c103b60fd613bc3e089df0cc61acc2650ab70d0637f099c8ae20c9a18e431d874b266802c83180b96173a2bd066b8cc319a033445ec8ccc264c1c2494a128225404cd899d133f⟩,
⟨1314,0x1c107b02f816e0a004c825010e036,8,0x17a81d1c5db0c1325284a8093312a2⟩,
⟨1798,0xd4e668b2901c108c03d81c20be05c02dc1600a805002280c205802080e006c020,23,0x2f983a38c5007f435f01828376044202e404780cc00a2105c2910dfc0e7600785c1932625284a8092e92a4⟩,
⟨1790,0x37afb22ce8652046010007f83d81d40e5070830417c0bc05d02dc14007902c010406c031,25,0x6fe01f033443830b1f0f9248b08c79182265001cc75b07091f864ce899f858d0dec1bbc3731118223e29903ab0896⟩,
⟨1113,0x1baad3765d83820f207503841740a8050022c082031,2,0x22c8cd1⟩,
⟨1884,0x34dc21410282a010007903a01900b003c01c00c8028005,8,0xc241fe00810a8407261f043e4922a⟩,
⟨2537,0x1a6c10285e02500a804001e40c805801c0090032005,8,0x13d80768331805e150818e057e87c9⟩,
⟨1790,0x1b22ce8652046010007f83d81d40e5070830417c0bc05d02dc14007902c010406c031,80,0x1ff42c1053b898718a02b38182862212d80cfc3268965161a3e387c90b091a3e2f445f18747186032e439a8b6f16404cf499c933413d22cdc2e6875c01982c7820b87c90a4448a890e11a623141ca87dd8dfc230045fc8be917c0e761c1800f0b8308b24d4437f1316264c4ca003992a125464a50950125d25483ad83848fc3266c4ce899f858d0dec1bbc3730aae223e29903ab0896⟩,
⟨137,0x6c8b3a023008003fc1ec0ea07283841820be05e02dc14009203c8160082031,14,0x39d8b831f68334837f00891b324c98994129425403ad83848fc3⟩,
⟨1790,0xd3765d83820fe07903a81c20a8050022c10007902c010406e031,16,0xcbe198c3c6922c26722dd09a89334016418c022c8af419ae33406690cd1⟩,
⟨2663,0xd4e65d84601c10bc04001fa0f607503a01ca0e105f02f01700b7054029814009904382000f205802080e006e031,19,0xd04182933217981e645db0ed51bf83bb47050c13108e4a50950126625442c7c3e4911f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨2663,0x1babd4e66884601c108003f81ec0ea072838417c0bc05d02e016e0a8050021c10007902c010407803801b80c4040005,34,0x6be08e018a02f8431c030500bc088404780fd00a2105c5338c3019722b6839a878d2458463c8c103da16e84d4498b070925404a8492e92a40dfc447c99b1326⟩,
⟨2535,0xdbe6c8b4db9760cc05e01d40e105b82a014009904382000f205802080e006e031,7,0x279c99c88e026684ce899f8847⟩,
⟨186,0x3645a6cce808c043a1980c804001fc0ea07083041780ba05b82a01480a004c821c0f205802080dc062005,30,0x28680ba17e213407248df61c040edc62e0c6018b02f30182864b068218e0999132626503f0c3848b51112c163437b06ef0dcc1bc84238c13⟩,
⟨2710,0x3755b7bd3765d82f816c07c039415009004001fc0fa07402080f006202c,10,0x4a2067c101c20443fc833f10a40c14557111f⟩,
⟨1308,0x3591a9bcbb06402fc13008f038416e0a0044021c10007f03c81b809e04101f00dc06202c014008003e010,4,0x5940a9c177051c⟩,
⟨1308,0x1baad91674046010007f03a81ca0e106082f81780ba05b82b41500a004c821c0f205802080dc062005,66,0x281051c12ee25945de0bb317980d5454b010e166e2a105768b6f10541cd43ca91ad234c483891a118a232048e85b99229244e489891609e7229a2c80596133d2672238099a00ba1826211c98b132626504a8493b12a024cc4a8892e92a41d6c1c247e1933626744cfc5a8858d0dec1bbc37306f2155c447c3520eea⟩,
⟨2710,0xd4e69b734419008c03841600a004f826010e05802080e0040005,11,0x31405f00d7c060a2380110808f01fa01449930417⟩,
⟨2774,0xd4e69b73a02210fe06402f010007f03941c20bc05b82c015a0a004c021c10007902c010407c03c01c00dc040005,17,0xb6f0e6a1d888c50b7322fa460854b050d06f42c8099c93340198105c99407c9⟩,
⟨2774,0xd4e67404421fc0c805e02000fe07283841780b705802b41500a004c021c10007902c010407c03c01c00dc040005,13,0x11a613d245fc8be01be00bc040831c0ad6155c033020b9328⟩,
⟨1308,0xdd56c8b3a023008003f81d40e5070830417c0bc05d02dc15a0a8050021c0f205802080dc062005,26,0x54b06380a1a01783cd8051230048a856b04170a384c5899412a124ba4a9075b07091f864ce899f858d0dec1bbc37306f2⟩,
⟨2774,0x1b22ce808c02000f607503941c20c105f02f01740b7050026412407902c010406e031,66,0x15d02a7232048e85b98965244c48b07c689e7161a141c19f8b09229a2c80596133d1b2c0c1468f93391c92391c5e60bcb266832ac5db00ba1bf83bb47050c13254649d894a12662544497495206f2186032e428e0a670dcc1bbc2c6801e25402e0c37f0089223e1bd899b133a267e3ad83848fc300e636649931328⟩,
⟨2782,0x6a734db9d00e083f81c20be05b82c015e0a004c021c100079039016008203e01c00dc040005,27,0x20983ca923a16e62c2451c917c2304347c68c8a9617c83054286837a16404ce499a12a324ec4a8092e92a41860033020b9328⟩,
⟨2782,0xd4e674038217807f038417c0b705802bc1500a004c021c100079032016008203e01c00dc040005,13,0x11a613d245fc8be01be00bc040831c0ade0f92033020b9328⟩,
⟨1308,0xd91674046010007b03a81ca0e106082f81780ba05b828012407902c010406e031,38,0x54b06380a1a01783cd8051230048a856f041715ac32e428e0a6725404974952058d0dde1b983790aae1706007837f0089223e1bd899b133a267e3ad83848fc300e636649931328⟩,
⟨2663,0xd4e674032011807082c01500a004c021c0b004101c00dc040005,8,0x152c18e0286805e0f36014420b9328⟩,
⟨1308,0x6c8b3a023008003d81d40e5070830417c0bc05b828012407902c010406e031,57,0xada1ac81e3488e8b6f16e62c34590133d26724cd04f48b370b9a1d7058f071e0f9248a88d31351230045fc8be118214ce033020b88da10a41b9c7da0f671006147000f0b830dfc01cc6cc9326265049749520eb60e123f0c99b133a267e163437b06ef0dcc2ab888f8089⟩,
⟨248,0x1b22ce807042000f607903a81cc0e105f02f01700b7054028011608003c81840b004101c00d8062020,29,0x50d1c2c03e020b8b1f085c2cb0916118f23044ce43a3935126682e5822c8cd719a433445ec932626501c2494a128225404cd899d133f⟩,
⟨137,0x36459d011804001ec0ea07283841820be05e02dc14009203c8160082031,67,0x2a1041108240a7e143460a8747186032e439a8b6f16e62c8099c933413d22cdc2e6875c0198105c3e48522245446988c5123a1f681ca86fe118022fe45f48be11820e761c1800f0b8301f029903ab051c0112447c88c0aae262c01cc6cc932626504a8494a12a01d6c1c247e1933626744cfc44b058d0dec1bbc37306f2⟩,
⟨248,0x6c8b2ec1c107503841500a004582000f205802080e006e031,22,0x916053d26a22c7c8a68b2c22a62c3499c864d266802c83180b9d19ae33406690cd117b24cd899d133f⟩,
⟨1308,0x3645a6dcbb08c038217808003fc1ec0ea072038417c0b805b82a014009904902000f205802080e006e031,28,0x1b2c43bc7248e472010402c65591271bf81e646088c32163e44388a9933926684c70951129425404ce899f87c918262e0c07c0d99⟩,
⟨1341,0x6f5f6459d011807042000ff07b03a81c80e106082f81740b7054028012407902c010406e031,45,0x1153017644442868c1117e213406fe03b718b831605e603050c960d0431c13320a383f0c94a12a0112c1bbc379122c108e49989510c1314ce460800f058d26744cfc92e92a40e122e0c07c06e60dec36649931328⟩,
⟨1790,0x1bd7d9169b72ec1fc0db06602000fd07b03d01d40e407082f81780b805b828013208703c81c80d40690320090028005,27,0x1c8182802a1798088408e8bb6126237f07fb0e0a15c430c858f8a911504454c99e890212064ce4470133426744cfc4238c13⟩,
⟨1790,0xdd5ec8b3a023008003d81d40e106082f81780ba05b828012407902c010406e031,48,0x17982ed81828dfb068202e899906fe15542cf42e683b60f941e543c6878407b42dd029e87c914ce4900916118226a24c5894a12a024cc4a8892e92a426744cfc2c680891706007807c06e60dec3ad83848fc300e636649931328⟩,
⟨1308,0x37adb7cd9169b73a02300e085e02000ff07b03a81c80e105f02e81700b7054028012408003c816008203c01c00dc062020,47,0x32f07bb8bf81f32449c6c20b0d16de21483738b370ff01d7054400c7230045f00660a67082e147038f12fe0e124a80951925d25484cd899d133f003c4cf45900b2c159430c8887115326724cd09510b8301f036649931328⟩,
⟨1308,0x1bd6dd56c8b4db9d011807042000ff07b03a81c80e105f02e81700b7054028012408003c816008203c01c00dc062020,41,0x112720102c34877033f217a0c147248e47179832ac5db0dfc1822304c533918024541470887114d22a64cf499c933426381c2494a12a024cc4a8892e92a426744cfc5c1801e01f036649931328⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨187,0xd9167404942300e083fc1d40e4070830417c0ba05b82c0140099048821c10007902c00f807803b01c00dc040005,23,0x454c05d91110a1a30445f884d01bf80edc62e0c581798304c423932626503f0c94a12a024cc4a8892e92a4⟩,
⟨2710,0x23208003c81c80d406402c010406e029,4,0xcc62a203bf9180⟩,
⟨187,0x6eab6459d011807042000ff07b03a81c80e106082f81740b7054028012407902c010406e031,38,0x5910a96018e0e408c0117d0198299c20b80bb0e3e0c14081064b068218e057e93320a3814f47e1870924ba4a9099d133f112c163437786f21706007807c06e60dec36649931328⟩,
⟨1308,0x1b7cd9169b72ec1f00db06602000fe07b03a81ce0e105f02e016e0a8050026410e08003c816008203e01c00dc062005,44,0x69019f855381eb0b6e2c3408f81051554241419a033f15082bac182882a179808843ca8bb623a4483891d0b731bf848a491392262458382847009e71826211c384933a267e4cf45900b2c26724cd05650c32⟩,
⟨1308,0x6eab645a6dce808943e01b60c804001fc0f607503901c20be05c02dc1500a004382000f205802080f807803801b80c4040005,30,0x54480c710541c783ca922a24742dcc8c0918022f846080660a67082e1470565110e229a2c80596115326724cd099313280e12499899d133f⟩,
⟨186,0x1b22d36674046021d0cc06402000fe07503841820bc05d02dc1500a004c821c0f205802080dc062005,11,0x31606fd8bcc0174304c7e1830506824cc89931328⟩,
⟨186,0x6c8b3a023008003d81d40e106082f81780ba05b828012407902c010406e031,43,0x27a4063922a234c46008bf917c0198299c20b80ba0e3e040832586380a3802ec37f12fe25284a8093312a224ba4a9099d133f0b1a1bbc37900891706007807c06e60dec3ad83848fc300e636649931328⟩,
⟨186,0x36459d011804001ec0ea070830417c0bc05b828012407902c010406e031,63,0x402c8938ff3161a2dbc887114d1640454c99e93390a384cd04f48b370b9a1d70063871e0f9248a88d31351230045fc8be11820198299c20b88da10a41b9c7da0f67100602e800f0b8301f04bf898e00731b324c9899412a225284a8092e92a41d6c1c247e1933626744cfc2c686f60dde1b983790089⟩,
⟨178,0x6c8b2ec1c107503901c20a8050024810c0790308104070031,33,0x7af153048b04700ae226a2331858f914d060a2cb08a98b0d0c9a0cb899c80b20c604cd06680cd219a22bcc5c78b7e173a1c24950925d25484cd899d133f⟩,
⟨137,0x1b22ce808c02000f607503841820be05e02dc14009203c8160082031,60,0x161a4cf46c2133918a04cd042906e715fa1fe054200c717a22f8c58f00cc0e8e1f2420b8c32159448a89a88522221c46008be11820e5437f07dd07060e7600745ec80b214c81d5805d008900e63664993132825444a50950125d25483ad83848fc3266c4ce899f88960b1a1bd837786e6⟩,
⟨178,0xdebec8b58e24a07002000f206803081600a0031,6,0x3c586f8245848183ab1105⟩,
⟨186,0x1b22cbb09283820ea07002a014009204302000f205802080e0062020,53,0x9a311761be00f60574240847484988965245448a46c00d820ec02b84575914d26a202c832d88e0192008844cf0c47198e0c148a9864d065c4ce431813341988330c6680cd219a24d105228af3171e2df85ce870925424974952133626744cfc3ab1105⟩,
⟨187,0x6f5f645a6d12508c038210007b03c41d80e507002f81700b70520280132092046822410e08003c8160062011,28,0x205e410c6860ed91f3a2b680590cab06963eec6fe08e01c142f4c5ea12ab25fc1c24951929425404ce899f8bd914be4ce499a0c13⟩,
⟨248,0x1babcd107f033010007283041700ad050026412c0880308104022005,8,0x12e13cc2680e0218b831608c79351⟩,
⟨187,0xdd5ec8b4db9a211804001ec0ea07283801820be05e02dc15a0a8050026412407902c0104062011,34,0x5d8ce51ee81e645ea00f8262c4a8493312a226744cfc3ab1105003a297c58f8b2c22a64ce499a122c26a2304c05d06e60dec163444b0eb60e123f0c9930eea⟩,
⟨187,0x6eaf645a6dcd108c02000f607503941c00c105f02f016e0ad054028013209203c8160082031,33,0xe0a17cc37f06238c5801f82f3018280bb25284a8093312a224ba4a9099f86ef003a297c99c9334231e4d4460980ba0dcc1bd82c688961d6c1c247e19326⟩,
⟨187,0x6eaf645a6dcd108c02000f607503941c00c105f02f01740b7054028013209203c8160082031,39,0x43b47f40ffa1ff844747dd83da1c141e643f70c30197202ec6099310262c4a50950133a267e1d588828bd901741b9837b058d112c3ad83848fc3264c2c7c596115326724cd09161351⟩,
⟨248,0xdebeb235379d00e083801820be05d02dc1600a004382000c205802080e0040019,24,0x1472160c68c8bf117c00fe8286830506ec1e6c04780cc264c4ca093b12a024ba4a903ab1105112c00748c11206⟩,
⟨178,0x6eaf645a6dce808c02000f6075030417c0bc05d02dc14009203c8160082031,60,0x7b4449c7b98f0014602b682bd00b2069632f047003051a362f4c5e60bd817962ed87dd8dfc1c141e64619110e0176304c20b80f8245848189a8931625464a50950126625444ce899f8756220a2f6405d06e60dec163444b0eb60e123f0c03993262650297c0448b1f1658454c99c9334⟩,
⟨187,0xdbe6a734db97611806602f0100075039416e0ad054028013209004382000f205802080e006e031,23,0x3b4859e907418401f044700a910ec03dd05758ae10ff00cfc42903050e124cd89a2133d26724cd05570eea⟩,
⟨1308,0xdbe6b234db9a211806d83301900bc04702000f6075039417c0b805b82b41500a004c821c100079030816008203c01c00dc062020,14,0x7050be61bf8311c62c00fc179802ec99307092674007499a0c13⟩,
⟨1341,0x1b7cd4e69b72ec17807502a013208904382000f205802080e006e031,11,0x2bac3b007f811c021485e98bcc266c4cf499c9334⟩,
⟨187,0xdbe6b234db9a211808a436c1980c805e02000f607503941c00c105f02e816e0a8050026410e0790308160082031,33,0x57a09d448044cf093123143140627051c017632f05f30c301c1413406fe0c5c18b014f49930fc30e124ce82c686f60dde1b983ab1105112c2f6499a0c13⟩,
⟨1308,0xe083fc1ec0f105f02e016e0b00578280132087,12,0x176c2f2c6fe0d1c1c143e486181294254049989510c13⟩,
⟨1790,0x6d3b539a6d12508142c0148070026411208703c81c80ce06102c00c4024011,14,0x1b1811e00ae1be00f50905069623805e98221003a4cf499c9334⟩,
⟨1790,0xdbe6a734db9d010287042c014808e03d81d40e006082f81740b7054028013209004381e40e40640308160082031,29,0xca70a1a2f9804a0e0a09a037f062e0c580dfc2a1057587f810a40c141b9132626503f0c94a12a024cc4a8899b08960b1a2f6400e8c13⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨187,0x1b7cd6469b73a02300e084001ec0ea07283801820be05d02dc1500a004c821c0f20720308160082031,39,0x145428680be11b42fc42680dfc076e317062c0bcc0dfc48108e9118a245448a491392260176304c9940fc30e124a8c94a12a024cc4a8892e92a4267422582c686f60dde007499a0aae⟩,
⟨1301,0x6f5b753b7cda6e9bb2ec24a0f804001d40e507002a012008003c81c80c205802080f807803801900c4032005,30,0x4cf0f9d0df044741b18b6f07be2cdc4e483cc15b448083ae0a840efe45f88c0117c15c21fe0047833f10a40c141b907090eac441455700cc⟩,
⟨1945,0xdbe6a734db9a20bc03a816e0a804c024411208704001e40c805801e00e006e020,26,0x2f881d013d8196c30907f80b9a2bac3ae11a60ec046008bf917c11c001445e70221266c4cf499c93340198105c00e871e⟩,
⟨2030,0x36f9b21d3705e01d40a804001e40e206402c010406e031,6,0x3c60ac015222bac311064d⟩,
⟨2535,0x22907f83c417c0b705802bc122087,4,0x1f24347c5f08c30⟩,
⟨2774,0x6b235379d012507041e20e506082f01740b705802b414009104381840b003c01c00dc040019,15,0x143420c917e17e213408c58cf601f833947ba0eea26504a80950801d⟩,
⟨1301,0x1b7cd6469b73a02300bc04001d40e5070030417c0bc05d02dc1500a004c021c0f20720308160082031,54,0x7fe0fe816de14103b110b906f42dcc62809e71a3e2f846180cb915ac2c343f707990a2a1c7897f1310262c4c98951927625404974952133626741bbc3790756220a22585ec8b2026884cf499c8aae0198007407c041726504cd037306f60b1a3ad87e18709⟩,
⟨187,0x6df3591a6dce808c02000f607503941c00c105f02f01740b7050021c0f20720308160082031,36,0x1472160c68c8bf117c00fe8286830506ec1e6c0479180240848a828a80cc082e02ec993132800e649d8950125d25483ad83848fc30b1a1bd83730756220a225800e9334⟩,
⟨1301,0x6df3539a6dcbb07042f00f607502f81700b7054029814009904382000f205802080e006e031,9,0xdfc18b0382829e8c1325284a8093312a2⟩,
⟨1341,0x69bb2ec0a804801e40e406602c010407803801900c4032005,9,0xc7150846008be07f8011e214818280cc⟩,
⟨1945,0x6df3539a6dcd105e01d40b7054026012208904382000f205801e00e006e020,4,0xf7023803cc8bce⟩,
⟨2030,0x1b7cd90e9bb34423011485e02000ff07b03a81ce0e407002f81780ba05b82a013009104382000f2064030816008203c01c00dc062020,36,0x14603fe82bf8b3d1eee48081c80b5222fc45f48778a3900a240208058cbc00bc040889389e70c242bc83fc0b0d15d61fb854c1310262c4c703848bd90e3c033020b801d⟩,
⟨2774,0xbc02dc100079032816007803801b8080032005,8,0x6ec0fc88c007ca018e2aa838f00cc⟩,
⟨1301,0xdbe6b234db9d011805e02000f6075039c1c00c105f02f01740b7050021c0f20720308160082031,49,0xb9f11c02fc45f00c150cb614343c686120ff00de85b98aeb0fdc2a6056b07990a7a03e006604170a2a1c78993132800e64a809518eb60e123f0c99b133a0b1a1bd837786e60de41d588828896003a4cf45901339266802ec5650c32⟩,
⟨1341,0x6df3539a6dce808143821600a404701ec0ea070030417c0ba05b82a014c0a004c821c0f20720308160082031,22,0xf5834b023e240047006fe060a2f4c5e60221176c37f07050c13264c4ca07e1929425404998951001d⟩,
⟨178,0x3645a6dce808c02000f6075030417c0bc05d02dc14009203c8160082031,54,0x5f0014a07f414341828c3f04420dd83cd808f0172033002884170a7a460090211d2231448a89149227244c1454619110e0176453405912a025444ce899f8756220a007c00e80ba0dcc1bd82c688961d6c1c247e18073264c4ca08a98b2c14be4ce499a0089⟩,
⟨187,0x37afb22d63e740494190070028013009104381e40b003c01c00c8062020,21,0xc50133c2f8037c050d0442268c1be879b00a2038090311820e121d588828a5f0198105c994001d⟩,
⟨1301,0x1ac8d3686401e20b0054028012208e04402000f2064030816008203c01c00c8032005,20,0xb9a1d70013918022fe45f008e805f017223806be8931053a31406270c47266c4ce899a00cc⟩,
⟨1341,0xdb03d817c0b805b82c811e087,3,0x38285f30be3⟩,
⟨187,0xd9169b73a024a0c805e01d40e005b82a0140098048823810e08003c81c00b004101e00e0062020,21,0x5150f322c348a6935101762b5838f070926744cfc3ab1105003a4cf48a98a5f26724cd020b9328⟩,
⟨178,0x1b22d36e74046010007b03a81820be05e02dc14009203c8160082031,48,0x18a035f41108b0d017201448a6918026a248a891600bb0a7a033020b88da10a41b9c7da0f67100602c852f9153267a4ce499a129425404974952133626744cfc377801d0174022437306f60b1a225875b07091f8601cc9931328⟩,
⟨187,0x5e0100079033816006e029,2,0x3c60663⟩,
⟨1301,0x19d012507041ec0c105f02dc1600a004c824410e07903901a80cc03c01d80e0064020,28,0x18e2a108c6918904b60a742430c470a1a14f45f884d01bf80edc62e0c581798304c9940fc325284a8093312a224ba4a9000e8803⟩,
⟨1301,0x674038217807b030417c0b7058028012208704001e40d405802080f007603801b80c8052020,11,0x2a580288ad600bc105c28a80bb0f924ca044b001d⟩,
⟨1790,0x67404941c108e03d81820be05b82c0140099048821c076020,23,0x96c14e8486188e143429e8bf109a037f01db8c5c18b02f3060993281f864a509501266254449749520803⟩,
⟨137,0xd91674046010007b03a81820be05e02dc14009203c8160082031,33,0x5e00a2105c37f1180231448a891385150e4c0c1432583410c702bf499900b2003a02e83ab110501124c9899400731d6c1c247e188960b1a1bd837786e6⟩,
⟨178,0x37af9d012507041ec0c105f02dc1600a0048821c0b003b01c00a4040005,7,0x17802884170dfc463c8c11328⟩,
⟨137,0x6c8b3a023008003d81820be05e02dc14009203c8160082031,48,0x1e2c35f47cf8fa2161a2c789a880b20fd61acc596133d060a1a0c99c864d065c18e431d9334003c2e70319113e2270449888e0cd41fe43e447bb00890dcc163444b12ec25fc01cc6cc932626503ad83848fc3266c4ce899f8b51⟩,
⟨186,0x3645ac70e083d81c20da05f02e016e0a004c8248114087,14,0x6c88e491c8e32ac6fe0e0a17a82ef06099294254049989511153⟩,
⟨1301,0x1b7cd90e9bb34422110e87f023810007e83b41d40e507082f01740a804501a407803a0188080022005,9,0x5fc066a19403640b0d1972447439a8709⟩,
⟨1301,0x1bd6dd4edf35e9a9cd36e6884ce230114888443a21410284702000f207503841b40bc05d02a011408003c81a40b003c01d00e00640310100050022005,29,0x10691f342380586865b0cc818485758a980a2a3fa07fd0ff721982dbc4dc8b3713922cf43ae00c726204c583849336267a4ce499a0ada⟩,
⟨1301,0x6f5b645a6dcd108c045222110e886042820c10488142f010007b03a81c20da05f02f01740b7054028010007902d016008003a01c00dc06202000a0044010005,48,0x14b22380604811e1cb600ec27a84bb16e42d485af9004183027585b987890f2a0d783e506891034172028a878b0e3c1ea8988131c06e44c9893b126a26744cfc6660b941cb428345900a8010d0462858f13511658454c99c9334⟩,
⟨1945,0xdbe6c874dd9a211088743f811c08003f41da0ea07283841780ba054022807803a0188080022005,9,0x5fc066a0cbc3640b0d1972447439a8709⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨2030,0x1bd6dd4edf35e9ac7d37668844a22110e885040a1fc08e04001ec0f407903a81c20da05f02f01740b7054028013609404802000f205801e00e80700360188080028005,34,0x6798ff61bb633805868e5b065e3054309074715d630c854c110e0f323fe88660b6f13722cdc4e4875c018e4a50935124e24e233305ca133d060a0d741b91326⟩,
⟨2782,0x36f9b22d3688c040a10007283841b40a804381e40d206603000e8062011,23,0x411c61d0f9d20d229644700b0d0cb60cbc3090a84155c4adc97f0709266c4ce899f933d16584ce499a0ada⟩,
⟨1301,0x6f5b645a6dce808c0430214106082440a17808003d81d40e106082f81780b7050024010007902c01000700310100050010005,67,0xad015d06f912ca2c34855112716e6277846589e5161214344eb0f00182a306060c87471864443856f0ada0f941f183e0881a0fdc3eec397072f0a2a4c5803992a225424a8c94a133626744cfc4028ff5172839689500eb60e123f0c5068a1d21e44cf45900a8010d00c14993132823c6462858f13511658454c99c9334⟩,
⟨2030,0x37adba9d2067f734423011488842f011c08804001e20ea07283841780ba05702280f207602c00f00700310100044010005,18,0x7ce899e15b406403e2829d166e33945b782ca1ee81cd477506b319784bf898b0709⟩,
⟨3156,0x6f5b753ac8d4de74038211e07b03c41820be05b82c81600af04380dc040011,19,0xa90293853705742dcc28683fa12ca3e486120e0a1f1a347c29e8fc325464a509500c30⟩,
⟨3165,0x1bd6dbe6bd3591a9bce808c04282050e085e023811008003d81e20ea07283841820be05e02e816e0a8045021c0f207202c00f007403801b80c405002000a0044010005,33,0xffa21981e645b789b9166e27241c9872a1f7631502e185fc0d901fb83c98a840c4418dc98b13280e124a8095092a30fd64cd899d133d16404ce48c80aae⟩,
⟨3409,0x1bd6d916bd34db9a2118088443a21410488142f012808003a81ca0e106d02f01740b7054022810e07903000f007403801b80c405202000c8044014005,34,0x7fd10cc0f322dbc4dc8b37167a11580d285f103a02b78561023706560408196131606e44c9899b133a267e4cf459000cc00b4462858f13511658454c99c9334⟩,
⟨3165,0xdeb6c8b5e9a6dce808c042820910287042f012808804001ec0ea07283841b40c105f02f01740b7054024011408703c81800b003c01d00e006e0310100064014005,27,0x17f019a835b161a31746a8837225404a8499807eb266c4ce899f933d0198016818293262650462858f13511658454c99c9334⟩,
⟨3409,0x3645ac710a084438217807b039c1c20da06082f81780ba05b8280136079032816007803801b8050010005,22,0x14e802719c63a3045a0e5b217a1ef86120c380e441ca806381051f864a509351271254230c85ca12a0⟩,
⟨3156,0x37adb22d36e7404121f008f04001ec0f1075039c1c20da06082f81780ba05b82c81600a004d80dc04802000a0044010005,35,0x2380834811d1f3200944988d0a053a37686718dfa1d18396c65e10bd1848315061c12a3252849a893892a126744cfc6660b2016584ce499a0c3217284a8075b0fc3⟩,
⟨3156,0xdeb6c8b4db9d0118085041211e08003d81e20ea07383841820be05e02dc1600a004081e408003c01c00dc04802000a0044010005,28,0x1fd03fdc5ba8b6f108626e459b89c907261ca862a0b1625fc4c4098b0e5a1fea283450e90f216402cb099c9334150021a092287aa⟩,
⟨3156,0xdeb6c8b4db9d0118085042220910285e02000f607503841820be05e02dc14009004081e40b004001e00e006e0310100064014005,44,0x161a0cbc62a01020c242a106a88aca221c317403992a2266c4ce899f88051fea33305ca0e5a25403ad83848fc3141a2874879133d150021a0066005a060a4c989941190234c45c858f13511658454c99c9334⟩,
⟨2030,0x6f5b539a6dd20668846022911088744301780a4047022010007903c41d40e507082f01740a804502040f207203381680b003c01c00c40500250100064022005,28,0x20f023807ce80f206d0267846709e115b206403f70f7405941b2030405ff00f4040c97f0372264c1c249980b2026724cd002d0637⟩,
⟨1945,0xdeb6ea76f9af4d63e9bb34422110e87f023810007a03a81ca0e105e02e815008a03c81d407803a0188080022005,8,0x1ff443303cc8b6f13722cdc4e4933d⟩,
⟨2030,0x6f5b539a6dd20668846022911088744302050bc052023811008003c81d40e507082f01740a804502040f207203201680b003c01c00c40500250100064022005,13,0x338161a17fc3f70a840c444cd899e933926682c789a88103⟩,
⟨2030,0x37ada9cd36e903344230114888443a21810285e029011c08804001e40ea07283841780ba054022810207903901900b405801e00e00620250100064022005,2,0x8107ee⟩,
⟨1945,0xdeb6bd3539a6dcd108c045222110e88604282050bc052023811008003d01e40ea07283841780ba054022810207903901680b003c01d00e00640310100064022005,13,0x7ee07261e6498b07eb266c2c8099c9334163c4d4406380cc⟩,
⟨1945,0xdeb6c8b4db9d0118086042821110488142f010007b03a81c20c105f02f016e0a004802040f205802000f00700310100064014005,56,0x15b00e4c0e80102028818483630aeb15942a608870799018e3eec1ae872f18a80dc803992a225424a8c99b133a267e20147fa8ccc172839689500eb60e123f0c5068a1d21e421a000f933d019801681829326265046748c511a623a445c858f13511658454c99c9334⟩,
⟨2030,0x6df35e9a9cd36e9033a021d10287c02f010007b03a81ca0e105f02a014008703c81d00e405801c00dc06403101600a0032011,33,0x1067181223807ce89d60a1a241456d0f7407be0f6c1fd07c5161a0f103c983380bca1adc5420aeb0c1017fc311070924ec4cd8998133d26724cd08d80aae⟩,
⟨2030,0x1b7cd916bd34dba40ce808c043a2050bc04a02000f607503941c20da05f02dc1500a004381e40e806002c00e807003701900c405802400c8044014008,14,0x2f887c503a02b78561023706581fb897f133a267e2cb099c9334⟩,
⟨3156,0xdbe6a734dba4011808604122050e085e01e80f207503941780a805201e40e807202d016007003101600a00480140090044010005,28,0x6d004784f088e00f8a41e056d0edb116e009414e8ce51ee82c3419c0a840c1017fc311070925404a8499b1330267a4ce499a0aae⟩,
⟨2030,0x1b7cd9169b73a023010c082440a17809404001ec0ea07283841820be05e02dc14007903a016008003801900c405802400c8044014005,40,0x3a0051056f0ac2046e0cb062a0fbb1dda1cbc3f70372264c4ca00398b941cb44a8075b07091f861fac4028ff5266c4ce899f8a0d143a43c800f915316584ce499a0a8010d0033002d119d⟩,
⟨2782,0x19d0125882426c08103c81a40ca03e01c00dc0640260120064022005,7,0x12d81ed803b078822d056c805a⟩,
⟨3165,0x36f9ac8d4de74043021110488143e01800bc04001ce0e105402040f207202c010007003701900c40580280120064022005,31,0x3fc553836810861e243ca87be15bc2c3419c05e50d6e2a102ff862206e44c989940709143a1fac4028ff5266c4ce899e9339150021a08d80aca⟩,
⟨3510,0x6c8b4da23010e84001e20e707203841b40ba058028011408703c81a40c0029,17,0x103c198230e852a106914b2238032d8ada25564adc97312fe26744cfc99c9334⟩,
⟨3165,0x1b7cd9169b73a023010e886042220910286002f010007383901c20b7054028010207903a016008003801b80c806202c0120064022005,23,0x17c43e281d01b6c2c341978c5d25fc1c2499f90f21fea33305ca0e5a267a2cb099c9334150021a002d11a6⟩,
⟨1301,0x6f5b645a6dce808c043021410888304122050bc04001ec0ea070830417c0bc05b828012007902c01000700310100064014005,54,0x893900b161a2dcc5a9081b16262d3c5b904bb09b0143460a874718ba30c888707ee0d1220682e407270f321454988131c00e64a8894a080521e43fd45ca0e5a10d04a8075b07091f864cf459000cc00b40c149931328234c491458f13511658454c99c9334⟩,
⟨1301,0x37adb22d36e74046021810a084441820910284001ec0ea070830417c0bc05b828012007902c01000700310100064014005,2,0x9150515⟩,
⟨1301,0x6c8b4db9d011804001ec0ea070830417c0bc05b828013009003c81600800380188080014005,14,0x28a918122fc46008bf917d22f84608028805a060a4c9820b9328⟩,
⟨1945,0x1b22d36e7404961e00cd064031811808003841600a004c024410e07902c00e0040005,21,0xd0205fa2e985ee0a591af80c08470022101c4014499d133f1cb443c899c93341500105c9940355⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨2030,0xdeb6c8b5e9ac710a08143f817808003941c20bc05b82a010007902d016007803801b80c4028005,25,0x622159c1940586911d1ff443305b789b9166e272459e875c0f161c7899b133a267e4cf45900b1e26a22cb08a98aae⟩,
⟨3165,0x1a9cd36e68844221d0fe064023210007503941c20bc05d02a014009104081e40e405a02c01000780310140080010005,32,0x18a02f846be0bce1972238039a804016de1bf05670b1305e218881b913260e124cd86660b941cb421a0590133926680d548c1117c231445f48d6917f⟩,
⟨3510,0x6df3645a6d11683841b40b0050024410e08103c81a40c0029,12,0x14b22fdc4700b0d0cb62b4c56d133a267e4cf499c9334⟩,
⟨2030,0x6c8b4db9a211808b445222110e85e023210007503941c20da05f02f01740b7054028012207902d016008003c01d00e006e0310100064010005,70,0xf5811d11c041b452c10ff1262347c5f0909a19723fe87f406fc0e6a43307fb82f416de26e43500b37167a115854201a50be217802f285f903a036d80810c5d0fdc2ab89731310262c0dc8993070924ba4ce899f8ccc172839685068b20150021a0066035522f846008c5117d234c47488d6917f163c4d448c10b2c22a64ce499a07aa⟩,
⟨3644,0x6b234da2290f405201fe0f807b03c01ce0e406402a014c06802c015c0a0005,10,0x85509651dfc22ec46781251e2e238099d1334⟩,
⟨2030,0xd9169b73442300bc04642000f607503841b40c105f02f01740b7054028012207902d016008003c01d00e006e0310100064010005,62,0x52a0a591af838f086609a3137211585b98b6f0be21bf058a0b1303a01e2c3280b1602040bd030906c60d402a106a88c32159444383f712e625d84a8895092a425464cd899d133f16a22e5072d12a01d6c1c247e18a0d22a62c80596133926682a0043400cc06aa46088be1180234c47488d6917f⟩,
⟨3409,0xdeb6ea76f9af4d6469b7344229112888443a21410287f02e011c08003d01d40e507082f81780ba05b82c0150094048822810e08003c81600780380190080028005,31,0x261c473090311c041b45848b0d1262379468f8be11860447484d1047160832e47fd073521982dbc4dc8b3713921d7099b133a267a4ce499a00c7⟩,
⟨3165,0x3645a6dce808b445222511088743f811908003d81e80ea072838417c0bc05b82a014009404881e40b004001e00e006c0310100050010005,58,0x29a09650a1a2ecc1e90c1517a20fe84d185f20e8e2cd44e481440bca17e41c981d0020436d862e8d510e124a5092e933a267e3fd46660b941cb4283450e90f2003e2c80540119d22f846288be91a6243845fc58f135123042cb08a9933926680d74402886806e44c989941180⟩,
⟨2030,0x3645a6dce808c02f011908003d81d40e106082f81780b705002440f205802000f00700310100064010005,59,0x740328010202880bd030906c60d402bac5650a98221c31740638fbb06ba1cb839787ee262c0dc8993132800e64a8895092a425464cd899d133f100a28748790ff51728396843412a01d6c1c247e1801f267a03301aa9180233a45f08d311ad22fe2c789a891821658454c99c9334⟩,
⟨3165,0x1b22d36e7404961e00cd064031810007082c01400910438064012005,18,0x68102fd174c2f7052c8d7c11c00c0802f822126744cfc72d10f226724cd05400355⟩,
⟨3409,0x6c8b58e2050bc04c015008003c81d00c805a02c010007403801b80c4058010,11,0x194017a06120d8c2a103e0878b266c4ce899f8b2c⟩,
⟨3644,0x1a6e10285e02600a804081e40e8072032016008003801b80c4050010,6,0x3e2879315a62a101788622⟩,
⟨3409,0xdbe6c8b4da22d10285e0260128070836816e0a8050024410e07903a01900b405802000e807003701880b0048008,16,0xbe207403e28db61c783544384933626744cfc596133926682a004340355⟩,
⟨3409,0x36f9b22d3688b443021110285e01c20da05b82a014009104381e40e805a02c010007403801b80c40580240090028010005,19,0xda007f87890e061f143e30aa005e2014c2f2823715483544596133926680d548d311ad⟩,
⟨3644,0x34dc13005401ac0d204001d00c4058010,4,0xca00bd030906c6⟩,
⟨4100,0xd3708142f013005402000f2074039016008003a01c00c4058010,7,0xbc432f0ace150838f03e087c6⟩,
⟨4946,0x3539a6dcff07042320e106d02a014009104081e40e405a02c010006202c0140048010005,22,0x5d30d7c179c238002006fc15a6182017886220e1249a892e92a4266c2e5072d086825400d548d6917f⟩,
⟨2030,0x1b22d36e74046017808c84001ec0ea070830417c0bc05b828012207902c01000700310100064014005,56,0x28817940ed01d00f8a36d89a910041aa21a2440d05c80fdc0dc8993132800e6287487913300fd620147fa933626744cfc00f8a8006aa46048ce917c234c46b48bf8b1e26a24608596115326724cd062e8b941cb421a092e92a4249c4a8493512a01d6c3f0c38492e6⟩,
⟨1301,0x6c8b4db9d011804001ec0ea070830417c0bc05b828012407902c00e0062020,30,0x91507ee23001e6428a841701744b98935024c249c4a8492e92a421e42e509500eb60e123f0c00f0ccc1cb421a00448d99264c4ca099c9334⟩,
⟨1945,0x35e9ac7d2008102f00a804001e40e8069030816007803801b80c80620280100044010005,17,0x34b0c30064019c02ca0bfe01e80828103071e033c4d687890f941f048b79207⟩,
⟨2030,0x3645af4d36e74038216007002f816e0a004c821c10005a02c0150040011,23,0x143468c8538147215ec1a588e017a62f2c5db0df6134626e493b12a024cc4a8899d133f14be4ce499a0c13⟩,
⟨3409,0x38210007b030417c0b70500264080036,6,0x291072e1728396843412a0⟩,
⟨1945,0x6c8b5e9a6dd2067404081c10bc038017c0b7054028013208704001e40b405801e00e006e0310100044010005,12,0x2041e641c789c9019e1e2c38f07ee14be4ce499a1200⟩,
⟨3510,0x1c107903681920b70500264124087,5,0xd8718404a8493312a2⟩,
⟨4100,0xdbf6b1f4819fd118070422010007b03c81d40be05e02e81700b7050026411408703f01f00f207003501a40a00490188080022008,24,0x1dd43394888829d224e06407d182ca1eee1acc65e051c16e02dd08a68ae215d6241456d12fe0e124a84951933d⟩,
⟨4947,0x1b22d4de9004601c10a404402000f607502f81780ba05c02dc1500a004c822810e07e03e01e40e005a02c01400920310140080022005,29,0xf8d12ca2b8845d80571a3e30c04d186b3023c0b2816d81ec03d600c880206220c6e1c24951933626744cfc99e8b1f1658454c99c805c⟩,
⟨1945,0xd9169b74819d0118081038217808003d81d40e006d02f81780ba05c02dc1500a004d826412407902d016007803801b80c4040011,66,0x7fd8a6d1fd03ab068c8e5b09ea130c864057912ca32ac46508bb1f7637f04d189b91c14047816d85f903d807ac01900ad03a0196c081135314d629a0536079922de468c8e7920023ea4c4098b1276252849a85068b201658304c3d5034b14be01704700db622a64ce499a0b9425404ce899f801e199836649931328⟩,
⟨4947,0x1b22d6388142f00a804001e40c205a02c0124070037,10,0x54206221204196c3dd078b266c4ce899f8b2c⟩,
⟨4948,0x40a07903901a80d2049,3,0x2a104810900⟩,
⟨4950,0x35e9ac710285e016e07903a01c80d406102c014009203c01c00dc010005,12,0x23a6031c0f58a84023c033c3910793135a1f143c39354⟩,
⟨4950,0x3645af4d6388c040a1c10bc04001d40bc05c02dc14009904902280f807903801a80c205a02c014009203c01c00dc010005,27,0x44745868ffa163c2dbc9a891d5219004948888cab117e2b286fb0a84134626e455509c9167a4d589aa1316267a454c5900b2c⟩,
⟨4951,0x6bd358e17805b81e40e8068030816007803801b80a4010005,10,0x8d3039203a0033c39105f1135a1f143c38102⟩,
⟨4952,0x1bd6dd4ec843f810007a03c81ca0dc05e01f00e4070,6,0x88e8b0d1ff42c785b79351⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨4953,0x1ba913388c02000fe07a03701b40bc05d02040f2061,5,0xffb14da3fa09881316⟩,
⟨4954,0x37adba9d9088a444a21d0fe04001e80f2075037017c0bc05d02c014c08e04501f00e4070,10,0x65c8d1b1eee2c348870ffa163c4d605b79351⟩,
⟨1945,0x6c8b4db9d011807042f010007b03a81c00da05f02f01740b805b82a014009b04c82480f205a02c00f007403801b80c4040011,70,0x7c70d1f197234106718e5b0a8204e04b288bb126207b0056803323aa4d689ac90c817a82f2c6558bb61bec268c4dc89c9167a4d5c32d86120d8c4d585358a6826a645a43cc93160e124a8c9351266254449c495087eb266c283400f933d16402cb03d5034b14be01704700db622a64ce499a0b9425404ce899f801e199836649931328⟩,
⟨4950,0x69bb3a02040ce04601c00bc05402800f2072030816009204001e80e006e0310140080022005,29,0x57a146029ac670009d0976134025b0a8600e00a744810900032000c816505ff0c444ca03f588051fea21a01a5805c0d1248008e7916f⟩,
⟨4950,0xd37674040819c0bc04601c00bc05b82a014007903901840b004902000f40700370188080022005,9,0x5f103a01f1432d9356234601702e4081a⟩,
⟨4955,0xd7a6b1c2f007c03c81a00c2058024810007a03a01b80b0022005,11,0xec25d11d003d604784d68787069601702e4081a⟩,
⟨4950,0x6c8b4db9d011807042f011808003d81d40e005f02f01700b7054028013209203c816008003801b80c4040011,35,0x18889aa065b26b629ac9a993560d121e6493892a1266c20147fa8a0d143a00786660d99264c4ca05960a5f11c036d88a9933926682e5072d12a021e421a099d133f⟩,
⟨4956,0x36f9af4d6388142900ea03c81c80d40580280124010005,7,0x26b408f005703d62bac9aa133d⟩,
⟨4950,0x1b22d36e74046011808003d81d40c105f02f016e0a004c82480f205801c00c4040011,72,0x26b429ac8640cab1f7637f03f709b91c140b6c08f05f9006407ac0e8065b020423f8309135c163c48108b911d2243846989a8922a24524898916135600b80d2c4700db61aa2304c98b007325444a8c94a133626744cfc4028ff517284a8075b07091f86283450e90f2003c333072d0868011236649931328267a454c5900b2c14be145499c9334⟩,
⟨4950,0xd9169b73a023008c04001ec0ea06082f81780b705002480f205801c00c4040011,12,0xb4014420b9356003c333072d0868011236649931328⟩,
⟨1945,0xd9169b73a023008003d81d40c105f02f016e0a004c82480f205801c00c4040011,50,0x32d935b0c2429ac9ae135300b80d2c34488e00f3236d86a88073266c4ce899f88051fea2e509500eb60e123f0c5068a1d21e400786660e5a10d002246cc93262650297c28a917c23a445fc9151180163c4d448c113561658454c99c9334⟩,
⟨4947,0x1bd6da76bd358fa6ecd108504122050fe04001e40bc05b82a010007903901c00c205802400f00700370100064022005,20,0x1d1a13405b7803513724d6059b89c9167a173454c075c15ac1c7899e8b20238a48a8066005a⟩,
⟨4947,0x6f5b69daf4d646a6f3a024b11488504122050fe04402000f207503a01920bc05b82c015007903901c00c205802400f00700370100064022005,28,0x57412d80c800be00e42594498906620c826787cd0b6f16e629ac536135326504cd899d0b202314033002d0b0d163c4d4499e9339⟩,
⟨4955,0xdd4ed3b64222508c83d81e20c905b821c10007903a0160070037,11,0x3be85b98c3f18641e5455b87ca0f8246089151180⟩,
⟨2782,0xd7a6b234db9d012588c038211908003d81e40ea05e02dc15007903901a40c205801c00dc0620280100064022005,58,0x7750c5422422a605b78ade14d64d6c2f286b70c1017fc344881a0b901c9c9a9931606e44c98994070925444a8c50e8b941cb44a8099807eb100a3fd4590117d230246c08b9117f24544600066005a15b423804828aeb161a2b383111336267445f058f135123044cf499c9334⟩,
⟨4955,0xdeb6bd358f9a210487f02000f4079039417807903a81c80e0064030812007802000a0044010005,12,0x1d1a13409ac0b6f006a26e459b89c90b9a4cf459011c5⟩,
⟨4957,0x6f5b5e9ac7d37690334422910a082440a1fc08804001e80f207503a01780a803c81c80e006102c012007803801900c405002000a0044010005,24,0x133c06407cd02ca16de2dcc2ff8a6b14d801e8081875c07204d6c54c00c70e122c805758622161a2c789a8933d⟩,
⟨2782,0xd7a6b234db9d011804642000f607903a81820be05e02dc14007903901a40c205802000e00620280100064022005,70,0x4ee82a413ac2dcc60a8c1807f43be83a38c3f1864443816506b718a817fc344881a0b904d747dd8eed06ba1cbc56f0b0d11c02b384828ada262c0dc8993132825444a8c94a0a1d172839689500eb60e123f0c3f588051fea21a099e8b2026724cd08be9181232045f08b9117f24544600066005a15d61888039933626742c789a89182⟩,
⟨1535,0x6f5b645a9bce808a443a21410488143f811008003a81920bc05b82a00f2068030816009004001c00dc0620280100064022005,39,0x64016500700bfe267825d06891f344d4c83c0b6f161a2dcc5358a6814d81e2c38487eb100a3fd45068a1d21e421a099e8b20245401685758622266c4ce899f8b1e26a22cb08a99339⟩,
⟨4947,0x6f5b5e9ac7d37690334422910e88504122050fe04402000f407903a81920bc05401e40e4068030816009003c01c00c80620280100064022005,14,0x83c135d161a29a021f8a84018e4cf49150b1e26a2033002d0622⟩,
⟨1535,0xd9169b73a023008c84001ec0ea06082f81780b705001e40c205802000e00620280100064022005,64,0x1df430fc6190b0d16e644385340a6c18a81f18344881a0b904d4c7dd8eed06ba1cbc2ff88e001022b78311131606e44c98994007325444a8c5ca0e5a25403ad83848fc30fd620147fa933626744cfc5068a1d21e421a099e8b2022f845f48c0917222fe48a88c00b1e26a24608596115326724cd0066005a⟩,
⟨53,0x1bd6dbdebd358fa6ecd108c044a21410488142000f607903a81b40c905e02e816e0a804382000f407903901c00d8064030816009003c01c00dc04802000a0044010005,28,0x1fd03be87428c3f18641340887003513722dbc9ad89c9167a20443ae071e26204c585a88b20246847149150b0d163c4d4499e87aa⟩,
⟨53,0x1bd6dbdebd3591a6dce8092c460229112885041220508804001ec0f207502f016e0b0054021c0f407903901c00d806903201840b003c01c00dc05202000a0044010005,33,0x2ba096c064005f007212ca24c48331064133c3e685b78b7314d629b001a88e00cb62b689941336267443c87fa8b20231404085868b1e26a24cf499c9334⟩,
⟨2782,0x6f5b591a9b114889443a1fc0a404402000f407903a81aa0be05e02e81600a604501f00e407003401840b00490100044010005,11,0x424c9ad093105b602b4019034b267a2dbc5901339⟩,
⟨53,0xdeb6def645a6dce8092c4602291128874428209102852025011008003d81d40be05e02dc1600a803d01e40e006c03201840b003c01c00dc05202000a0044010005,41,0x11271dfc30fc887107826b6238056f0b73137229b02fc8b3713922cf43c581d026ae00d498b132826744cfc7fa8ccc172839685068a1d21e42c809150102161a2c789a88b2c22a64cf499c9334⟩,
⟨2782,0x11808742000f207883a81d00cd06482e816008a,6,0x84c91111f3a330483212fe⟩,
⟨175,0xd646a6c43020906601e40d806102d016009404001e80e80700370160048022005,13,0x4ba091a289c1af027c015e0d3c039093108f621a08ee881a⟩,
⟨3156,0x6a734da23010e84001e40f107503341740b004501e40d2029,4,0x11c02b7832d8ada⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨53,0x37adb7bd9169b73a0230114889443a21810a082440a14809404402000f607502f81780b705802a00f407903801b00c806102c012808003801b80b005202000a0044010005,28,0xbe21f140e80c54015e206801a8372264c4ca099d133f100a28747fa8ccc1cb421a09150102161a2c789a88b2c22a64cf499c9334⟩,
⟨53,0x6c8b4db9d011804001ec0ea06082f81780b705002480f205801c00c4040011,74,0x15d04b6032025a0275034f00e42d54094893118a807400a20756006a2af848a8af215dc2b08552023b161a0cac081032f065817fc02d00cc082e1e6458f117223a446988ee919d26a246048c0117f22fa45f08c1135600e64a88951824c25403ad83848fc326744cfc4028ff5003e00786660e5a10d002246cc932626504cf48a98b2c14be145499c9334⟩,
⟨175,0x3645a6dce808103820e005b8280124079034816008003801880a0040010,43,0xf7025b09a306ec0330275093f082e24c46db0bee0af4238037c890314d00bc48d5117c24001c24935125d25484ce899f8a1d21e43fd45ca12a0003c333072d08681b32454c52f933926680c149931328⟩,
⟨297,0x3645ac7ce8092c42a11803c81840b003801b8080032005,13,0x3a1139213bc4d684b606fa1e6c5068a1d21e401900da00cc⟩,
⟨175,0x3645a6dce808c03820f6075038017c0b705002480f206a034816008003801880a0040010,70,0x13c067f09d40e144cf06a4155c13406280cbc22222f785f30c3018641d1c1ae012907f4018002c806406ec06d0066117e241c477420b8931235a46b88d611ab1b6c2fb85e702f111c02b389aa00af06e41c2495092a3252849a892e92a426744cfc40290f21fea2e50950001e199839684340d9922a62cb052f933926680c149931328⟩,
⟨860,0x6c8b5e9ac7cd1081038210007b030417c0b705001e40d006102d016008003801880a0040010,12,0x82e0dd81db0d5107e61f183c58a6805e246a88be1226⟩,
⟨1535,0xce8092c3820f6079030417c0b70500248122018,25,0x10d31a32364429e8e5b1bec37f062e0c58081a2f30609841726503f0c93b129424d4499895110f21fea2e5072d12a0⟩,
⟨297,0x6c8b58f9d0125846016e07903401840b003801b8080032005,11,0x11584d6922a07e40df40948376141a287487900cc⟩,
⟨297,0x1b22d63e74016e07903401840b004001c00dc0620280100064020005,10,0x534078b05e248a88d6918022fe04a450e8868⟩,
⟨1945,0x1ac8d36e9033fb9a212588c040a1c108c03d81e40ea06d02f81740b705002440f207203501600700360188080032005,46,0x46282b4027a259451c8a8409b035ec4cf0cec0d720b2855704d018a0311c3598cbc22222f785f30c3018641d1c1fd022111c00dd80da00e20e124a84951929424ba4a9099d0ccc17283968950001f266803308f19176⟩,
⟨175,0x6c8b4db9d011807042000f607503801820be05b82a014009203c816008003801880a0040010,39,0x2a10555043f0f8c29a0178922a235a46008bf879902520d7005786220c6e1fac4028ff5266c4ce899f8a0d143a43c800f0ccc1cb436645960a5f0bfe0c14993132822a64ce499a0868⟩,
⟨297,0xd3708142600a803c81c80d204001d00c4052010,5,0xe3c0d402a10331865e⟩,
⟨860,0x3645ac710285e02600b703c81a00c205a02c010007003701880a404e010,10,0x3500a8405e81ef853405f10bc01e2c59605e5⟩,
⟨53,0x3645a6dce808c02000f6075030417c0bc05b828012407902c00e0062020,73,0xe8d16de396c85e935a14d629a060a8c1817c610fc7dd874702881cbc1ae05e50bf20740094922a235a46748c0117f22f8460802880de0204083805784680bfe0c1401a8a5f0a2a4c5803992a225464a50935133626744cfc5a888051fea2e509500eb60e123f0c5068a1d21e4007c00f0ccc1cb421a00448d99264c4ca099e915316402cb099c9334⟩,
⟨175,0x1b22d63e7404961c107b02f81700b70500248042011,11,0x2e820b8a5f061e0ca099410f219982e5072d12a0⟩,
⟨1301,0x6bd358f9d011804602000f607903a81c20c105f02f016e0b0050016008003800c8050020008,44,0x16d42dc88588fe718a00c0065e11111f762f506180c320e5e1d581f083df1d62275868c8d1817c014341fd01ad03564c4098b12a324ec4a5092e92a421e43fd46660b941cb421a09500eb61f860c149931328⟩,
⟨1945,0x3539a6dd2007042320e106d02a014009104081e40e407102d01600800310140048010005,23,0x31406be0bce17c2238035980400d0c1bf09a9070924ba4a905ca0e5a10d04a809980637159c188899b117c⟩,
⟨1945,0xd7a6a734dba400e084641c20da054028012207903901680b004001c00c40500190090040010005,16,0x15082aa821f87c60f322b381788622266c4ce499a117c235a45fc9151180⟩,
⟨1077,0x3591a9bce8078029010007f83841b806802c015c0a00490108064010005,8,0x86a429c48d0965023a22ec0f58125⟩,
⟨1077,0x6f5b645a6dce808c040a1780a404c02000bc05b82800f206802c010007003701880a404e02100c8040010005,43,0x295052c8d7c11c010d437e0fe805e843307fb8b6f0d40268c4dc8b37150811583e287be0be217803c587aa25cc4c4098b133a267e3fd45068a1d21e42c805960305264c4ca052f843310d04ce499a05e5⟩,
⟨53,0x1b22d36e74046010007b03a81820be05e02dc14009203c8160070031,76,0xa6825941eb850d13ac2ecc2f901da182a30605e883fa02881d1c21a85e50bf2074008101290f3248a88d691d2234c46748c0918022fe45f08c1051518ba297c21980cc0bfe0c1405780351658454c99c933425cc0dc8039929424d44938950925d25482e509500eb60e123f0c3f588051fea4cd899d133f141a2874879001f003c333072d0868011236649931328⟩,
⟨1077,0x3645ac7ce808c02000f6075030417c0bc05b828012407902c00e0062020,73,0x4d004be3a345180b6f13724d6059b89c9167a44440d28d1b17c21a2414906b60cda17942fc81d0161a04a458f11ad234c46289a8918022fe45f48be11820368083806605ff16402cb08a9933d262c0dc8951933626744cfc5ca12a01d6c1c247e18a0d143a43c83260102003c333072d0d99060a0cc03f508051fea21a00448638006a01cc9931328⟩,
⟨1945,0x67404962300e084001f00f606082f816e0b00500248122018,42,0x805909c1efa35ec6be905f215e34645d30f611cb614f446d0c5c081a3ee88a8112921b8433c5e60c130bfe105c96a12e025f04c709940fc324ec4a5093512662544497495210f21fea2e5072d12a0⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨3156,0x3820ea07083681920ba0580280136091,12,0x19722f845d30c501af82f38935125d254833305ca12a0⟩,
⟨3644,0x34d9a3e0e084641ec0be05b828012208703c81680b004901d00e006202900a0048010005,30,0x2f0074715082f4408f8c5000582f8414906b60cda26782f285f9008007403e2065b0e124a50950125d25482bf4081117c234c45fc9151180⟩,
⟨2510,0x37adb22d3608a440a17809804a02000ea07003681920a804881e40d205a02c01000740380188064020005,27,0x3e686be8b6f16e62b884e70a6b14d829045990b2813c627a409486630cbc2b68384933626744cfc57e864c020418e09a79351⟩,
⟨1077,0x1b22ce808c02000f6075030417c0bc05b828012407902c00e0062020,77,0x3d20be40f844f0853412ce2a101b184b61af6048809004f518a000b06260be105241a9035b066d0bca17e40e807c4139c24cc62a0bee179c238871e122a235a46988c0117f22f846080da1339086a0dc8951929424d449749520a1d21e42e509500afd0204033000f0ccc1cb436641070799060a0cc03f508051fea4c989940b511d6c3f0c3848868011218e001a8073⟩,
⟨2510,0x1b22d63e8fb3a023008003d81d40c105f02f016e0a003c81c00d406002c01000700310148090032014,51,0x1d1c2f00bd1156e314068d8be10d6c17942fc8d8403a02c345758129229a46b48d3135122fe45f08c1051514be2cb08a9933d00e64a8c94a125d25484cd899d133f100a2e5072d12a01d6c1c247e18a0d143a43c81828330264c4ca01070868⟩,
⟨4946,0x36c0f605f02dc04e017,4,0xe8e0fac2fc83fa⟩,
⟨4947,0x358da6cce8092c3820f6075038417c0b705001e40b003801880a4032005,43,0x2f501f0830206c624cc3e2011e023a48a401291a62348468c0e81352033606ac71e065b11c431501b90709252849749520a1d21e42e5072d12a002040c1419807ea100a3fd4993132808d003301071339⟩,
⟨4950,0x1b7ed90ea6b3a024b0c803a81600a0048821c0f207203801a80d205801c00a4032014,15,0x2f80628050d1afa06b4571117c179c2a4454208e20cc6197832d820e⟩,
⟨4951,0xd7905e016e07903400dc032017,4,0x8ac26b81f903df⟩,
⟨4951,0xd90ebcb47c24b0db04601ec0f207502f816e08703c81c80d406802c00e00620290120064028006,26,0x35c85d70d6c2adc1fa83f8186030c809e874726ae2bac58f122922ec4d448d411a6234646a40e8135207f406b40d5820e⟩,
⟨53,0xd91674046010007b03a81820be05e02dc14009203c8160070031,62,0x5f08c500d6c35f42f28b0d179c074058f08e2234c4d4471e117f23044d5c9ab0b1f1406290452e0a6326a64ce44e70433086a08380660799060a0cc0081064c0fd418e057e803506e401cc94a125d25482d444028a1d21e43fd45ca12a01d6c1c247e1801f003c333072d0868011236649931328⟩,
⟨1077,0x34800ae05600c4052011,4,0xd061acc195832c⟩,
⟨2510,0xdbf07c02000eb03c81a4062029,14,0x5880a8e1f441940331865e15b41c2488e1126267a4ce499a113e⟩,
⟨2121,0x1af4d63e74023010007b03841820be05e02dc1600ac05002440b004001c0064028008,20,0x7c22f504eb08491a302f8027a850d096c0fe80d681ab24ec4a505ca0e5a10d04a8075b0fc3⟩,
⟨3644,0x36459d00e404001f00f607583841820be05e02dc1600a805001a00b004001c0064028010,32,0x5fc29645e709ed10922a006b592a324ba4a905ca0e5a25403ad87e18a0d143a43c87bb1339266844f8182932626500838319133626744cfc7fa8868⟩,
⟨53,0x6c8b3a023008003d81820be05e02dc14009203c8160070031,68,0x28810fc1ae0a6c245446b48ce8b730bca46008bf917c2304074002880de0866297c71e09ce041c03302340799060a10d458f8b2016584cf499c81022668402c319113e227244dc89c0f911eec00d495b92fe263801cc75b07091f862d443f588051fea4cd899d133f141a2874879001f003c333072d0868011236649931328⟩,
⟨53,0x36459d011804001ec0c105f02f016e0a004901e40b0031,10,0x6a884170ed2110401a808926503ad83848fc3⟩,
⟨137,0x1a6e05d02a0116028,3,0x18c06680cd1⟩,
⟨860,0x7041ec0d805f02e016e0a004c8248114087,10,0x5ea0e0a18c037f06098cab25284a8093312a2⟩,
⟨2510,0x334423011688101e40ea07083601aa0c903a01c00d205b02400f00700320140080028005,15,0x379c86710371bf43a3088884d01594097830c007a020a0e3c9039189⟩,
⟨3644,0x3591a9b11808141e40ea07403841b00d5064821c0e4070035016c04a005,27,0x47889a88274229a24304b28b0d12622c10832906920c6267876d8c3a219c40dc8888aca1508041003d01050b9c4adc99e9339⟩,
⟨2510,0xd646a6f34423011684001e40ea07083601aa0c9050021c10007403901c00d4069030016c09003e01e00ec0700320140080028005,17,0x106914a82c34866114d16de4d443870395072238f04e712e6267a2c8099c8ada⟩,
⟨1064,0x6c8b58f9d012507041ec0e106b832417c0b7050021c0f205901f00f0076019,11,0x14342140c0921ae384861e0c18254849d89500a01⟩,
⟨2510,0xd646a6f34423011684001e40ea07083541920a004382000f207203801a80d206002d816409003e01e00ec0700320140080028005,3,0x27384fd8a01⟩,
⟨4947,0xdbf6d3f58e1e008003c81d40e106c03541920a004001e40ec07003501a00c0038,7,0x433052a07cf20d245345710aeb⟩,
⟨4950,0xd646a6f34424a11087f033c11c08804001e80f207083441920be05e028013e09604901c00b603e01e00ec06402000a0044010005,14,0x38802db09a0064012f114d00e42c34498906920c6267899e9339⟩,
⟨177,0xda76b235379a212508c044221d10204001e40ea07083601aa0c905f02f014009f04b024810e08003c81d80e407003401800b605602a00f807803b01c00b805802000a0044010005,28,0x16241e08660eb11874295052a9356206e2a605550b3d0f9c45bc9131189256e4b9898b0372264c49d8434133d26721c7c3ab0a64⟩,
⟨3644,0x3591a9b118087440a0f207503841b00d5064821c10007903b01d00e407003501a00b603c01c00c8028005,11,0x41e05868e3c229a0e409a8922724581f3899e9339⟩,
⟨4951,0x43a1c807903c41d40e106c0324188087,3,0x30e88349078⟩,
⟨177,0x6b235379d012508c044221d08c04001e40ea06c03541920be05e028013009204382000f207203801a80d006002d81580a803e01e00ec07002e0160080022005,38,0x52a13562198463c8ba87cf26a245345869357206e2a605550b3d1c7802c49a9850d07f20fe80de01a9256e4b9898b1276267a4ce458f80cc088c21a002d041726501c7c3ab0a64⟩,
⟨177,0x1b22ce809284601c108003d81d40be05e02e016e0a8050024810007902c80f807803801880a0040011,57,0x103726ae44445868aca229a2a2006393512300460805889ce217a10a038f8a1c0eac23804d18a64088c0330226045808a8117820b835c003c2e0c044880310a40cdc19a033f06aa4adc6cc932626504a8095092a4140221a0311133626744cfc99e915316584ce499a0638⟩,
⟨137,0xd3702a0116028,2,0x448cd2⟩,
⟨177,0xd9167404942300e084001ec0ea05f02f01700b7054028012408003c816407c03c01c00c4050020,37,0xd0d207641108230c7617d0314017f0a5417b82f386be08e0088c113022f041706b82e0c0448305016218e095592b725cc1c246cc932626504974952133626744cfc5008868⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨1064,0x1b22ce809283820f607502f816e0a8050024810c08003c816407c03c01c00c4052020,59,0x430004135202ec0ef82868ccf16e81da88d4871f15c44d443ab0cc808b2299052288f511f02c7c47007eb1658454c64806b32672311c3419334198e33106618cd019a433445798b8f16fc2e7438492a124ec4a50950125d25484cd899d133f0c7618e43268305065c21a09931328⟩,
⟨2510,0x11806402000e106c03241600a0048821c0c0010,14,0x81e0d0d208c31d85f40a5417b8314017f0d7c179c4aac95b92e6⟩,
⟨3644,0x1e40e406a034816407803801900a4048014,5,0xa84071e198c32f09fb⟩,
⟨4947,0x102030416e0a8034010406e0290120064028008,3,0x6dc8d1917c⟩,
⟨4950,0xd916b1f3a024a0fe04602000f607503841b40d806082f81780ba05b82c01500a004c024410e07903801a007803801b80c8052020,38,0x746135a166e2cf485e8bde072030245f88be007f446908d4850d035206dc0de12a225424a8c93b12a024ba4a9075b0fc310d02f6408100cc00bc105c994001d267a454c5900b2c⟩,
⟨177,0xd91674049423008003d81d40c105f02f016e0a004901e4070031,57,0x5e003a02a2006391a6230045fc9ab0e3c1438268c596071f10064ce43258afd11c423804e7075614c8017822300cc0898116022a045e082e04081ae001d17b210a0182864d065c02c498b1326265001cc92e92a41d6c1c247e1933a267e280401a858d0dec1bbc3790868⟩,
⟨177,0x6c8b3a024a11804001ec0c105f02f016e0a004901e4070031,31,0x27384700a5f089811781829339082e0cb899a035c173818c889f0cd41fe402c44341326265001cc92e92a41d6c1c247e1933626744cfc5008035⟩,
⟨1064,0x36459d012587041ec0be05c02dc1500a004901e40b2031,29,0x305066031503f50638227c238899a133914061190232844c08bc105c1ae0a0d172833307fa90f2143a201472d132626501c249500a01⟩,
⟨53,0x1b22ce808c02000f606082f81780b705002480f2031,9,0x6e6016221a0214003500e63ad83848fc3⟩,
⟨177,0x3591a9b1020780290100070836c1900a003c01c00d206002c01540920280128050022005,14,0x852896514ae0d244cf01ea146018701ce81050b9a017008f1207⟩,
⟨1064,0x1babd646a6c3f8100078838417805501e00e006402400a0044010005,8,0x1fec2dc049889ca167a00dc1ca9351⟩,
⟨177,0x6eaf591a9b11804001e20e106d83201780a003c01c80e006a03481800b005502480f00700320140050022005,19,0x42944b28a57069226780f50a3015080e8c05881050b9a10a008f12e6262c47549a8805c⟩,
⟨4950,0x6d3b591a9b0f805202000f107403201600580248094022005,13,0x109912623e741a4099e03d42a605488104020a4cf499c805c⟩,
⟨177,0xdd5ed3b5edac8d4de74046019e08003d81e20e106d83581a80c805f02f016e0a004382000f007203801a80d206002c012407c03c01d80e006e0280120050022005,25,0x100a16e839d875788260a0a14341fb83e707902b0455f85f315222a841ca89a701624c7099e9339236c49009a8871f⟩,
⟨1312,0xdd5ec8b5379d012508c02000f607883841b60c105f02f016e0a004c824010e04901900c402a005,44,0x1ff6148073b0fbb13d0376470505071d1c2f505e584d0176c01d806683b725924c5893b129425404998951127125423ad83848fc326721bd837786f2182645d48c7935110a421a099b133a267e01cc9931328⟩,
⟨177,0xdd5ed3b5edac8d4de74046019e08003d81e20e106d83581a80c805f02f016e0b0050021c10007803901c00d4069030016009203e01e00ec0700370140050022005,6,0x9ab00b115b44bf88ea9351⟩,
⟨2536,0x6d3b591a9bcd108c029011c08003c41b60c805801a00b00490208094022005,19,0x41fc49880ab12ca0d204cf1046223207a40f58a9826ac041008292c325fc4cf499c805c⟩,
⟨177,0x36459d012508c02000f807b03a81b60d606a030417c0bc05b828013208703c01800b003801880a0022005,59,0x295c852909412ca00c41a482be133c015c4d3842813d002c4290071f15b8214802e033f06aa4b9898b1326265049d895013420b1a1bd837786f210d01d5853208e0108e297c93312a21d6c1c247e18aeb1634454c5960622266c4ce899f918f23aa4d445a5933d26724cd031c0073⟩,
⟨177,0x6c8b3a024a11804001ec0ea06082f81780b7050026412406002c00e0062028,49,0xc501b0814f456e0dfc0dce316037f0bcc060a02c48c79351169639247238e4b0174297c94a12a024cc4a8892e92a4006a188800f133d16584ce499a06380b1a21a01ae0eb60e123f0c6098b8301124cd899d133f00e636649931328⟩,
⟨1064,0x1c107b02f81700b7050026410e036,5,0xdfc0a441cec94a12a0⟩,
⟨1312,0x3c01c80e006a03481980c8028,3,0x481c30e0a84⟩,
⟨2536,0x3820f907903681b20b80500264124087,5,0xe4a18004a8093312a2⟩,
⟨4954,0xd9169b73a024a0f807042000ea07403801b40d906402f81700b7050026412408704001e00d406102c00f00700320188080022005,28,0x72a271406787ee141a15e837c1356240c4754575935115b82c685a589e80e124cf48a98b2c26724cd019f88680696238099d133f⟩,
⟨4954,0x6c8b4db9d012508c038210007b03a81d00d906402f81700b7050026412408704001e00d406102c00f00700320188080022005,23,0x30c88870e0a22403eec7ef905f21ac432c9ad12d425fc4c2895112942540454c99c933418262a043d50428⟩,
⟨4955,0xd916b1c4940f807503800f006a03401840b005002480c4010005,14,0x8f09a30df007ac02b920623aa2bac9a88b1a16964cf48a98b2c⟩,
⟨4954,0x3645a6dce809284601c108003d81d40d906402f81700b7050026412408704001e00d406102c00f00700320188080022005,32,0x1346047802b81eb23aa4d448a68ae2161a2860895935b15b44d6802e034b11c04a809a1133a267e4cf458f8b2c22a64ce499a0a810f5410a019f8868⟩,
⟨4954,0x36459d012508c038210007b03a81820be05b82a014009904901e00c205801c00c4050011,48,0x17c24c48c784d015bc41e09a883b718b82b705a58c07192c39149ad071f1006214819f83550e124a8093312a20c44007899e915316584ce499a06380b1a1bd8377886806b8304c2140b8301124cd899d133f1b324c989940fc3⟩,
⟨177,0x36459d012508c02000f6075030417c0bc05b828013209202c00e0062028,50,0x900857a231413a807e0931133c311c6270c500a7a23682680dfc18b831605e6030526b42a043d504280162304c94a12a024cc4a8892e92a41d6c1c247e18035266818e05c1801e01124cd899d133f00e6366499313280b1a1bd83778868⟩,
⟨4954,0x6ea76f9b21118087423210007c83d81e40ea05c02dc0e406a02080f00700370188050022005,6,0x89580c5161a0cdc19a033f⟩,
⟨4957,0x37adba9dbe6d3b64221d10487e02000f907b03c81d40d806082e0092005,14,0x55285b5023e04145868a9822562b688900b3d16de437c7ef0fd4⟩,
⟨4958,0x44a21d0fc06402000f907b03c81e20ea07082f81700b70580280122087,12,0x1c142f446190c50221c14f48900fbb1fbe36108959294⟩,
⟨4959,0x1ac8d4de74043a1f80c804642000f907b03c81d40e106082dc1600a004c024812208703901c40d406802c012407c03b01c00dc040005,29,0xcf712622f70473099e0080134005b03db0a0828706cc135d00be0dc89930fc324ec4cf459000cc082e4ca08be8aeb229a4d448c11339⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨2663,0x6c8b3a024a118089443a19008003d81d40c105f02dc1500a004c02480f006002c00e0062028,47,0x273883888e026be2b6806286b80dce1a30586935e060a4d688a68b4b26a24608533875614be29909850fc30e1218885c1933d22a62c805961339266818e02c686ef0de421a00660417003c022499b133a267e36649931328⟩,
⟨1798,0x6a734db9a20fc04001ec0f207503841820be05e02dc1600a8050024811407803901a80c205802080e0040019,33,0x8eb00802c3402f8a1c22562b684700d981fbe3f5875a914d16964d448c10fbb0e0c1cec3d50a8106e44a509500eb61f862e0c00f0d99264c4cf499c9334⟩,
⟨4954,0x1ac711808742000f607903a81700b703c01c80d405802080f00700370188064022005,9,0x135a229a2d2c9a89182011e4cf459000cc⟩,
⟨248,0xdebeb235379d00e083d81c00c105f02dc1600a8050024410e080030816008203801b8080032005,20,0x1cba313068a853d07f414345e70fb41ece0dd83cd80b901f046087e1927625284a8099d00cc⟩,
⟨4959,0x3b01c107c83d41e40ea07003641900be05c02dc130087,9,0xc381c5e443886811201f764a8894a12a0⟩,
⟨4960,0xdeb6a734da24a11807042000f907b03c81d40e0064030417c0b7054026010e07203501840b00380188064024005,28,0xdf001004758b0d22562b687ef935f24044d748bf117d00be02e447012d426143f0c950133d164021a00660aeb229a4d4499c9334⟩,
⟨177,0x1b22ce8092846010007b03a81820be05e02dc14009202c00e0062028,66,0x8bf0376246a0fe84040e0a126230c86270b6f1530443829e915922403eec7eb0bce26c02bac8a68b4b26a203e0182935a0eac44143830a670198105c058930a06e44a8894a12a024ba4a9075b07091f8600d43110b83003c022499b133a267e36649931328267a454c5900b2c26724cd031c00730b1a1bd83778868⟩,
⟨248,0xd3703ac150028,2,0x3190ff2⟩,
⟨1586,0x6ea7539a6d11288743f011908003d81e40ea07083681820b804901e00d4005,17,0x1077221c2380890135d21be3f785758d98229a2d2c9a8917d23044cf499c9334⟩,
⟨1798,0x1b22d63e7404961c108c03d817c0b805b828013009202c00e0022005,5,0x5100b402bc20b9328⟩,
⟨1586,0x1b22d36e74049623008003d81d40e106082f81780b7058028012408a03c01a80b0038,35,0x317428a83050e0c18c8066041701744b9898512a224d44a8092712a124ba4a9075b0fc326744cfc5c1801e1b324c98994115316402cb099c9334112c283450e90f2⟩,
⟨2663,0xda76c844602290a403d01e40f107503a01900ba05b829c11408702c0140092008,10,0x45b8ed91dd407a87ba0cbc156e44446180c32⟩,
⟨3165,0x6f5f69dac8d4d88c03820f607a03c81e20ea074032017c0ba05c02dc12c08a04381e00e407003501a40b005002480f00700280120050010005,20,0x213224c476d811d116e07a854c052015420e543950eed1c14299c951929425404cf499c91d5⟩,
⟨4954,0x1c107b03d417c0b805b8280132087,10,0x5ea0bb61c1438087dd9294254049989510c13⟩,
⟨4960,0x1b4ed7a6b1c1f007803901a80d005802801240620240100050022005,9,0x2b04fc015c019805c23aa4d445a5933d⟩,
⟨3165,0xd7a6b204601c108003e01ec0f407903a01900be05e02e81700b7054025810e07803901c00b005001d00e00620280100050022005,41,0xce51edc0a740188190059418202fe068918ba4d807768e0a14ce4d5897f070925424a8c94a12a001124cc03f5805c11c02bac31100f8266c4ce88ba91d526a22d2c5868b1a267a4ce499a0638⟩,
⟨4950,0xda76bd358e0f803c01c80d406802c01400920310100050022005,8,0x2084d800f5805c23aa4d445a5933d⟩,
⟨4960,0x34dd9fe05402400e203a01880a0024011,4,0xbf80cd41ad8089⟩,
⟨3165,0x6bd35902300e084001f00f607a03c81900be05e02e81700b7054025810e07803901c00b005001d00e00620280100050022005,13,0xada18ba4d5899c933411c018e05758b1a0c4403e099b133a⟩,
⟨3165,0xd91674046010007b030417c0bc05b828013209202c00e0062028,70,0x68d86b3156e0b285ea0bcb03d406405db00ce00ec0edc62e8b0d26c04d688ea917515d64d44057834b00b82c685a5830511c027a02ff8db618260d702340372254649989510eb61f8618dc5c1801e1b324c98994133d22a62cb05068a1d21e44cc03f588051fea297c31900b101f00224311133626744cfc01a870926724cd031c0073⟩,
⟨4961,0x1b22ce8092c4601c108003d81c00be05c02dc1500a004c02480f005801c00c4050011,37,0x135f1b203f7c86f912b161a45345a5935123044d80383035525a84c281b912a0170600780448d99264c4ca099e915326724cd031c00f821e44cc03f588051fea4cd899d133f⟩,
⟨4962,0x3539a6d11807042000f607903a81c00c806082f816e09804381e00e406a03081680b004001c00c405002000c8048020005,27,0x3f7c56d135f00804d744758aeb05e245345a591ad26a245fc8be91820368017c47012d426143f0c950133d16404ce499a00cc⟩,
⟨4963,0x43a1f00c804001e40f107503241740b00500244114087,7,0x2f8465c8c5017ea35f483c0bce⟩,
⟨4964,0x674049616007002000c20580280134040017,6,0x25b03e409d415ec2bd047b⟩,
⟨4965,0x1b22d63e7404960f807803a81c00cc04c01e00d405802680e0062005,27,0x3dc4d184b6127e13a813c070326c824ec56e005900c80dd80da120623c446089a88b4b267a2cb050e80cc0866105c9940a5f⟩,
⟨177,0x6c8b3a023008003d81820be05e02dc14009202c00e0062028,53,0x1077221c437c8900d901fac4d949b1893117dc4d8818293610866105c62e8a5f0c643fd48790a1d112c396805892fe26140dc8951126a254049749520eb60e123f0c01a8622170600780448d99264c4ca08a98b2c26724cd031c00f8266c4ce899f8073⟩,
⟨1586,0x6f5c09a0490120050022005,4,0x540474039005c⟩,
⟨3165,0x1b4ed9088c01e80f106682900d2045,6,0x84c8edb153022d045b8ada⟩,
⟨2663,0x6c8b3a024b11807041ec0c105f02f016e0a004c82480f005801880a0048014,67,0x33947b7060805240a740150c5d126218c87768e0a14ce2b688ea8adc26ac2bac9a89360015e0d2c02e0b1a16960c144700a5f13d017fc9ad0db60174304c1ae046806e43f0c38492a125464a509500622170600780448d99264c4ca099e915316584ce499a063801f001cc5068a1d21e44cc03f588051fea4cd899d133f⟩,
⟨4950,0x35e9a9cd36e9033fa230114888443a10007c03d81e40ea05f02f01740b7052022810e07803901c00d405801b00c404802000c8050022005,40,0xbb00fe044e802b11c041e056d0f9d133c008c0c8029d19ca1ae41650f740d6632f055b9111186030c83a3935207f406a88c1117515d64d4456e0b1a16964bf83849294267a4ce499a005a⟩,
⟨4950,0x6c8b3a023008003d81820be05e02dc14009202c00c4050011,70,0x4d1811e00ae07ac8ea93510696453452f8ae2161a36608958ada11c03ad47ef8fd626ac4d8002d00af06aa4c281b912a025424a8c31b8622003c4cf458f8b2c22a64ce499a063801f0283450e90f226601fac4028ff51dda3eec397843c082e299c43405c7076400d475b07091f861b980588b8301124cd899d133f00e636649931328⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨4961,0x6d81ec0be05b822410e036,3,0x1d1c5ea0bd1⟩,
⟨4962,0xda76b235379d012586401f00ea07083201600a0044021c0f0072035016009202400a0040010005,23,0x2b706c208ff17b82a4414e81ea03d600a8472011d12ca24c45d98302060a4c9899411d526a22d2c99e9339⟩,
⟨4962,0x1b22d36e7404961c107c03d81d40c805f02dc1600a0045021c0f006a02c00f006c02400c8050020005,36,0x1f8311c65e0be618601d1c1fd01aa0866297c9b1005f11c04a8c92e92a426744cfc7fa8305264c4ca09b0929425402bac58d1153165846088c7935116964cf499c9334⟩,
⟨4966,0xdeb81d00c205802a8134028005,2,0x1ce0120⟩,
⟨1411,0x3645a6dce8092c4601c108003e01ec0f407502f81780b7058028012808a04381e00d405801c8064020005,67,0x314085e0d1f17c230c02210cb916ba376c7fd8b7416e028c05350a690af2160c29c09a313724d9826804b6017c24ec2198adc14be24c49b18c5417dc4d88903118f26a22d2c97f1316254649a893892a124ba4a9099f933d22a62cb099c933407641f442e387da1cb43fd45068a1d21e40c14993132826c210f094a12a0⟩,
⟨4962,0xdebeb235379a20e083d81d40be05d02dc1600a0048822810e06102c00f006c02000c8050010005,16,0x1f8311c65e0be618601d1c1fd01aa231e4608951925d25484d8494a12a0⟩,
⟨177,0x36459d011804001ec0c105f02f016e0a00490160062028,74,0x8e804b126213406270bde17cc1d1c1fd01aa008023ac586914d26a24d882198a5f00be36608958ada11c03ad47ef8fd60b064d8418293561f761cb8397843c082e299c7fa90f2143a21a037305c70fa20ec805880f81658454c99e9339003c2e0c99a00890c4418e0985037200e63664993132825424a50950125d25483ad83848fc3266c4ce899f8035⟩,
⟨1411,0x3645b21d6389283200f8075028012208b03c01a80b004901c00c4052005,24,0x218177c3ab135b14be44148d48cc815d64d4456e0b1a16961934434099e198e08846238cc40e12330c8a98b2c⟩,
⟨2663,0x1ac8d4de5d83f01c108003e41ec0f207503841500a004c82441160580248104062005,23,0x7a408e8ada23aa259449890df26a236046bf8e4b08b24cd899d0cd2198e08846238cc40e1249749520cc3⟩,
⟨4950,0xd916b1f3a01c10b0038017c0bc050026811c08c04001600a0020,16,0xa7013bc28684d01a34338851c8a300af615e89941276254049c49508a5f⟩,
⟨1411,0x6c8b643a9bce809283f01c108003d81d40be05e02a014009a04c822c100078035016009203801880a4040005,32,0x3d6047c32c0a84021c47448d2920224004d583ab110514ce160c99f899e198e08846238cc40e1249749520305065c21a099313281986454c5961339⟩,
⟨2663,0xd916c8758f9d00e083e01d40be05e02c014009a048822c10007803801a80b0020,13,0x1356240c33209a88adc1696330c662099e198e49749520b2c⟩,
⟨1113,0x1ac8d4de5d83f01c108003e41ec0f207503841500a004c82441160580248104062007,22,0xf6018715b447544b290df26a236047258459266c4ce8669099e198e08846238cc40e1249749520cc3⟩,
⟨1113,0x6c8b3a024a0fc07042000f605f02f01700b7054028012408604001e00b003c01c00c4052020,58,0x4040a9816de44804988fd21fbe36008958b0d15d6453491a1351240248189ab0a5f08b2299c005058316f823805900b2c22a6324099c899e188e4cd06638cc419862bcc5ce0b94171e2df85ce87091b324a80950924925444974952133626744cfc3268305065c21a09931328⟩,
⟨1411,0x7041ec0d005f02e016e0b00500264122087,12,0xa7a37f06280c581798304c94a12a024cc4a8892e92a4⟩,
⟨2663,0xcd1046013005801c00a4040005,3,0x1780288417⟩,
⟨4950,0xd916b1f3a024a0e083e01ec0c105f02dc14008703c0160062029,40,0x17c24c452f84d0076e36006c20c5c18b0160c5e60c1314ce4cd032580b2231e4608586935116342d2c7e1870924cc4a8899f858d0dde1b983268305065c21a09931328003a4cf48a98b2c⟩,
⟨4955,0x6b1f3441f80e084001f20f607903a81c20be05c02dc1600a0049024410e07002c00e0052020,15,0x392c1ae0a6723044d448a68b0d26bc4a80951125d25482f6400e933d⟩,
⟨4962,0x1ac7cd108c038210007c83d81e40ea06082f816e0b005002641220870380184078020,33,0x25f09e6463c888829d26a230c8623914d1c1414f446d0b0d09a037f01db912b18b831607ef8bcc26b4304c98513161f864a50950126625444974952133d⟩,
⟨4955,0x6c8b58f9a212508c038210007c83d81d40c105f02dc1600a0049024410e080038016007803801700b0052020,31,0x20405790aee16de2cf40628fd21fbe44ac586914d24684d448be91820198299c20b93620eac297c882935b26143f0c950001d267a454c5900b2c⟩,
⟨4950,0x3645ac7ce809284601c108003d81820be05b828012408703c0160062029,45,0xdfc18b023685e60c1314ce27b483d0ada1f442c348a6935101641fac35986831fe43e447bb135b26ac454c99e92fe1f861c2493312a2266c4ce899f858d0dec1bbc373063b0c721934182832e10d04c98994001d⟩,
⟨4955,0x6ea81d40e106c834413209103c01c80e006a,4,0x16362b907258d84⟩,
⟨4962,0x6f582c00fc07c038010007802c014004001d,8,0xaf413c85318b6f16962d389a89350⟩,
⟨4955,0x35359d012508c02000f606082f81780b70580280132092048821c100078038016007c03c01d80e0052020,61,0x1d000c22b684710fdf1c8a4d889ad8ffd16bc11b868504860bf2311c591050d1c1414f446d0393240246945f884d01bf80edc8c5118d2316267862e0c580e3e1bf82c18bcc26b410a0609835c26144c58994129425404998951125d25482f64081113e15fa4cd040193510164007475b0fc3⟩,
⟨4962,0x1baad63674049421d10488143e019009404001f00f6070830417c0b7058028012208703c01c00760380148080028008,34,0x28680bc17e213409b08cf7021c24cc542011d023e009414e8bdc11c436109b18ae4163645585980b4b264c4ca094a0bd90204007489f0afd26684ce4401918a⟩,
⟨4967,0xdd56d374d822510e87e032010007c83d81e40e105f02e016e0b0050024410e07001e00e0048014,6,0x58f0ae107304d7889f0afd⟩,
⟨4968,0x6eab643a9a11288743f019008c84001f20f607082f81700b705802a014009104381c008203c01c00a4028008,21,0x4315b4361039d8fdf03ca237c7dd114e2252447c9b393442528040800e8aec269e44f857e9334⟩,
⟨197,0x1ba9da608c043a19008c84001f20f607903a81c20be05c02dc1600a0049024411208703901a80b004901e00e005c02c0148050024008,22,0x5ee029d133c009c020011f14382b685498d98018a0438705936117a82f449851294020400748d3117f⟩,
⟨4969,0x6d3358c148070834419009102c00a4010005,10,0x549865803d407ac08e89331afe26784711339⟩,
⟨197,0x6ea7699ac6118087432011908003e41ec0f2070832017c0b805b82c0140092048821c0e405801e00e005c02c0148050024008,25,0xa84021c047c3a3802517cc2f8c14e8c5017b84da406288e22528040800e913e15fa4cd099c917c22fa46988e9117f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨197,0x1baad636740494230112887432011908003d81c20c105f02dc1600a8050024810e078038016007803b01c00b80580290100050020008,31,0xbfc5e7107d018a2c74572136726bc4558598136826c44adc97f130a06e43f0c4340305264c4ca0081001d227c2bf499a133922f845f48d3117f⟩,
⟨4958,0x3755a9a10e88443e019008003e01740b0050024410e07803901c00b003801b80a4028008,24,0x17b80a744cf002703d6047c32c0a93021c23889b18ae415d4455858d8b4b17b2040800e913e15fa4cd08d311d2⟩,
⟨197,0x36459d012508c02000f606082f81780b705002480b0031,66,0x5ee029d133c009c0f5811f150804384710ada1fac3f7c9af0b3d16440e4c3ab0726220a03148e911a6230045fc8be005e0198299c20b935b26a202c8401864b15fa4cd099c93560204007422c83050c9a0cb831c863b0de41b9837786f60b1a21a097f130a264c4ca003992a0254449749520eb60e123f0c01a80b1⟩,
⟨186,0xd9166883f01c108003d81c20da05f02e016e0a0049022810e078038016007403801700b0052020,23,0x437c89590e0161a2be05a5914d046e4d448be118214ce02e812612a0003c3664993133d22a64ce499a066d⟩,
⟨1113,0xa401940b005002480a4010005,3,0x7ac08f8658⟩,
⟨2030,0x1babd916bd34db9d00fe07042000f4078838017c0bc05b828013208704001ac0b40580248080022005,19,0x3fe884d8b7011362710518011e0af41fb899f91e2240c4d441a58a5f26724cd05770915⟩,
⟨2203,0xd7a6b1c29c0ce03581a40c2050027812408a005,7,0x25bc45c09ad113e04785778915⟩,
⟨4950,0xce8092c29c0ce03581840a004f018804401a005,7,0x14d825b02b600e009f85778915⟩,
⟨2203,0x37afb22d4de7404960ce03581840b004901e00c404802000a0044010005,20,0x117607b0277825f113612d8015019226ac259499f8a0d143a43c899c9175231e47548f4834b⟩,
⟨4955,0x11808742000f207883a81d00d006682e816008a,5,0x1111213233047ce92fe⟩,
⟨2203,0x37afb22ce8092c46021d08003c41d40e005b82040f006b02c012408003c01c00dc0620290100050022005,50,0x92109b0108c289c4128579119426b41ca811e0be017b82fc01eb03d8074056d135b2118226c49886320e124cfc7fa8ccc1cb4283450e90f202040cbc8a991a9240c49003d504590696297c99c93340cda0cac196080523aa080c5778af2⟩,
⟨4967,0x1af4ce8092c29013608801600a004901c00dc0620290100054022005,23,0xf1046585df058c0b000f301eb032026b425b00ce00ec033c06683b108f6080c99c93340cda0cac1960805⟩,
⟨4950,0x6b235379d012586782c014e088038019c0be05002580d606102c012407a0310100044010005,13,0xa390af2346424682db0a1a12d80c8019226ac259423d834b⟩,
⟨2030,0x6eaf6f9b22ce8092c4601c108003d01d40e005f02f016e0a004c81e00b004902000e006e0310148080022005,68,0x248412e8423048d144e20942bc88ca135a04782f805f803d607b00e80ada26b642309ab089b0fdc2bc85778aeb262c1c2493b047b1fea33308a98b0d065e47a49031240066646085ca0e5a25401ea85488459040604388d4933d126218c89b3834b14be4ce48ea91b622ea283450e90f226a2040899f93340cda0cac1960805⟩,
⟨1798,0xd91674046010007c03d81820be05e02dc14009202c00e0062011,52,0x151208f057c07ee08b20d2c08708e01b6c4d686a8870623aa46a48c1135116342d2c126133a267e225800f0d99264c080c99e91531658297c05d00af065e2e509500ccc1cb443c801a8eb60e123f0c994130a26724cd0336832b065802c440280c5⟩,
⟨2030,0x1c107c83d81e40da05f02e016e0a004c8248114087,2,0x4f4035c⟩,
⟨175,0x6c8b3a023008003d81820be05e02dc14009202c00e0062011,44,0x26be36407ef90df22562c3457c114d046e4d448be118214ce1fb838300ba015e454c99e9339266819b4197832b06584b50985024c006a02c440290f217284a8075b07091f8600786660e5a018a36649931328⟩,
⟨186,0xd916b1f3a024b11804602000f606082f81780b705802800b00380148064020005,17,0xf760a2a212452f843314ce22585068a1d21e40c14993132822a611a0066020e⟩,
⟨1301,0x3645ac712588c044a1b60c804642000f907b03841b40be05c02dc1600a0048821c0b0010,15,0x443861c09ed217a2b6886811201f76273886f8fde21c02a009851153⟩,
⟨1798,0xdd4edf3643a9cd3688c038211908003e41ec0f207503801900c105f02dc13008703901a80c205a02c0048010005,17,0x8eb15c201008958ada1fbe4d7c9ae88e025a84c287e192a0268846088be8aeb⟩,
⟨2121,0x8c044a10007c83d81e40ea06d0324170092,7,0x41dc88710df224036407eb130a⟩,
⟨2203,0x8c038210007c83d81e40ea07403801900be05c02dc130087,5,0x135f1fbe437c96a130a⟩,
⟨1798,0x1af4d63ea704601c108c84001ec0f207503801b40c105f02dc12408703c01c80c205a02c010007403801880a404001b00c8048010005,52,0x91a12e82bc81b2119426d04d68a69023c261c0f581ec028823ac5778aee15842a9047007060c7419302f28b0d03a044ac56d089b10923f0c95012a2003e04085900468019845f48c0919d22f8469890e11d222fe48088bf114d16964d448c1133d⟩,
⟨4950,0xdbe6c843e010007581a4062029,5,0xb0d1f44194056d0709⟩,
⟨186,0x6c8b58f9d011804001ec0c105f02f016e0a00490160070031,58,0x60c10bd1c1643402fc8d901fac07404f693560e0c10cc52f8515169645348d3135122fe460805d020e0bfe2cb08a9933d25fc4c281b912a225284974952133a267e00d423d8896100a2e509500eb60e123f0c5068a1d21e4040800f0ccc1cb403146cc80b1060a02bc9931328⟩,
⟨1301,0xdebeb1b3a024b11808742000f607903841820be05b82c014009204881e00e005802480e0052019,48,0x15c24d6c58d0d7f1b1c24cc54983990cb22b6808e811f1a302f8024481d00054143425b135207f4066c0d681ab14ce46a48c10fc324ec4a5023d90f21fea2e50081113e15fa4cd099c806108d0033000f0ccc1cb436649931328⟩,
⟨1798,0x1baad63674049621d0f8064023210007c03d817c0b7058028012207803801600920380148050018005,24,0x176424cc9b0811d26bc00948bf917d25283fd45ca0e5a020401845980b4b15c828208790a1d15fa44f899a1339⟩,
⟨4959,0x1baad63674049621d0f806402000f807b03841820be05b82c014009103c01c00b004901c00a4032005,30,0x1ef936113b0314068c0be00a1a0fe80d681ab0e0c0a745ee0d8415c828305040b4b24ec4a5050e90f21728396889f0afd26684ce403080cc⟩,
⟨1301,0x1ac6ce8092c4601c108003d81e40e106082f816e0b005002481220780380160070029,34,0x61c0d91221c43408900fbb1fbc36609af93510a2a17fc97f130a1f864a8894a125d25482e50950001e19983664993132811c4315089f13341cb43fd48791339⟩,
⟨4959,0x6f5f6439d012588c038210007c03d81d40e6072030417c0b7058028012409103c01a80cc05802480e0048008,16,0x54047c0cd8a8e019811a05760799169a00786660e5a1b324c989941182⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨4959,0x6f5f3a024b11807042000f607983a81c20c105f02dc1600a004902440f006a02c0124070029,32,0x26a406ac06601d0082e2b687258fdf1fba4d7c08711a923044c280810061003c33306cc93262650447c894914e22ac1cec7dd0fc325282e5072d12a0⟩,
⟨1301,0xd6367404962300e084001ec0e106082f816e0b005002481220780380160070029,28,0x1c142f505e88c501b082b889a7935126be14f48ab8fba0a2a238862a0fc32528497495210f21fea2e5072d12a0227c2bf499a1339⟩,
⟨4959,0xd90ea6843a1f00c804001f00f205d02c0140091045021c0f007203801a40c8029,10,0x32c88e215224d8c5758adc163444f857e9334⟩,
⟨4967,0xdebec8b5359d012588c038210007b03c81c00be05c02dc1600a004902440f007002c00e0052019,37,0x89b10924d7c56d08b403a02904531802a26a410cc0cd81ab14ce46a48c112fe25444a5092e92a421e43fd45ca12a0020444f899a0468019800786660e5a1b324c98994020e⟩,
⟨1798,0xdd56b1b3a024b10e87c032010007c03d81e40e005f02dc1600a004881e00e005801c00a4032005,36,0x152611640f508ed26c201f414e935e23a41c188bf88e214ce4d8c2198ae415d4298c5980a0816964ca094a0a1d21e43fd46660b941cb444f857e9334267211a0066020e⟩,
⟨1535,0xd916b1b3a024b11807042000f6079030417c0b7050024812207802c00e0062029,67,0x2ae80870f8c1a3e4d8435b0c4e17c417942fc893312ce074047288e7234c01008bf8a670866298c5708b0d163c2cc8571112b15b4238844d88490e0c4d3c9a89367041c11a02ff92fe06e43f0c95112a3252849749520a1d21e42e509500102003c333072d0d99264c4ca089f0afd0fd43fd428a864c26684ce44028709⟩,
⟨1798,0x19d012584600c205801c00a4032005,4,0x14ce10cc2341328⟩,
⟨4958,0xdebea6b3a024b11807042000f6079830417c0b705802801240910308160070029,28,0x3a017e456d00611c143f7c46f0c130f32105c38311a923044c287e1929417284a80081001e199839686cc932626504cd08a70fba⟩,
⟨175,0x36459d011804001ec0c105f02f016e0a00490160070031,59,0x402c84e0cec216e360862388da0b062f306098e2f1fbe3f585710b4b16904d3c9a8935e0a7a29708ab11571f7445408a710dc219e17fc28a864c15fa44f899a133901740c1405792d425c04c2898e132626504a5092e92a4006a02c440290f21fea2e5072d00c525403ad83848fc3⟩,
⟨175,0x1b22ce808c02000f606082f81780b705002480b0031,12,0x1aa2105c3298437015e225806280b126503ad83848fc3⟩,
⟨177,0x1bd7dd5ec8b58f9d012508743c019c08003d81c20be05e0280130096043816409203e01e00ec040014,26,0x3fb047016e812b07588dd914b03a306fd04d0070842f438f8c090eac14345320a1c070e112c22492761402105c9941182⟩,
⟨186,0x6f5f645a6dce8092846021d0ce04001f00f6075038417c0bc0580280130096045021c0f0070035016407c03c01d8080022005,34,0x82802a153001c88238931116e3e7456f135720d241e047000b115d62b7058d0b4b256e4b9897f133a267e280499e915316584ce499a00cc00b4105c9940803⟩,
⟨186,0x37afb22d36e74049423008003d81d40e106082f81780b7058028013008a04381e00e006a02c80f807803b01c0080022005,25,0x110e186444807058eb501740fe80d4918226144a8894a12a024e24a8475b0fc31402454c99c93340198016820b9328⟩,
⟨197,0x6eab58e21d0fc04001ec0f207503600f0070,6,0x89590df161a2d2c8a6933d⟩,
⟨186,0x6c8b3a024a11804001ec0c105f02f016e0a004900c4050011,74,0x68c8a3905b615f40c80941069e01c84988ade20f02b704248a1c0a1a268c470009c08a6112c3ab03fa14be44140d48050017448188c1117526a20314401885200b40cfc1aa930a254449d895000350b1a1bd837786e60de421a031100f8267a454c5961339266818e0066041706b82e0c50080af1d6c1c247e1801e01124cd899d133f00e636649931328⟩,
⟨1301,0xdebec8b58f9d012507802000f1070830417c0bc05c0280130091046821c0b204901e00e0040014,19,0x34045f583fa09a0143452a01a904bc0e1c22582100892280420b93282304463c6c2029d⟩,
⟨1301,0xdebec8b4db9d012507802000f107503841820be05e02e01600a004c024410e05901e00e0040014,16,0x20f02fdc470051517b83610950125d25483ad899d133f1402454c99c9334⟩,
⟨177,0x1bd7dd5ec8b58f9d012508743c019c08003d81c20be05e028013008702c812407c03c01d80e0040014,7,0xfe80d480b10420105c9941182⟩,
⟨177,0x6f5f645a6dce8092846021d0ce06402000f807b03c01d40e105f02f01500a004c021c0f006a02c80f80780380188080028010,29,0x9a30ade114c22b8c50139c35f05e708e001621b9c56e0b4b25cc1c2499b133a267e28044340417267a2cb099c9334060a4c989941196⟩,
⟨1535,0xd9169b43f010007c83d81d40c105f02f016e0b0050021c0b2019,23,0x112450d88e0187041dc88710d022403eec86f8eb525444a509500eb61f864d0899d133f1402454c99c9334⟩,
⟨177,0xd9169b73a024a11804001f00f607503841820be05e02e01500a004c021c0f006a02c80c4028010,23,0x2c428a92e6254049c4950925d25483ad8384858d0dde1b983790868060a4c98994135116964cf499c9334⟩,
⟨2266,0x3820f207883a81b00c90580280122087,4,0x20f02fdc95012a4⟩,
⟨177,0x36459d012508c02000f606082f81780b70500248062028,62,0x2be8971128225944988d7b133c3138628056f0dce2b7046d0bce1346238022984570896297c0589206232c4d445a585ff060a02e80660b2c22a64cf420b933906b800785c1933401f002243110638261401cc6cc9326265049749520eb60e123f0c99b133a267e00d450080af0b1a1bd83790868⟩,
⟨186,0x1b22d4d86402c00f1058028012208b0400164092020,14,0x2be8971128223d04b2893114be36086c00cc8267e26786639339⟩,
⟨186,0x1b22cd108c02000f606082f81780b705802a01400920488218100078038016407803801700b0052020,64,0x19a00201ca817f0e3e07403a585c21e222a602650f1515b444807010b3d1f76437c75a8ae215b802e890311a926a22c7c06288e00fd62cb08a98c9004421acc99c8c470d064cd06638cc4198633406690cd115e62e705ca0b8f16fc2e74976130a264c4a8494a12a024ba4a9075b0fc3266c4ce899f8a01⟩,
⟨1301,0x37afbabd916b1f3a024a11804001ec0f107503841820be05e02dc1400980438164062029,54,0x41607f607e4268c5ba07471162279c618002a10022c2414e864b26642fd87cf0bdc0a2a361097312fe2546497495206f60dde1bc8182832e264c490002803fa15b407409a901a923041634066129425403ad83848fc30dcc21a002f04172650040800e91a9⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨1301,0xdebec8b58f9d012508c02000f807b030417c0bc05b8280124031,76,0xe2032c84018b3d17d615bc32580ef0a0814344d188e007de06f0229844b0eac297c882851517ee4d585868b1a1696454c99e92fe262c4a84952127624d44ce899f86f2232c0e6402803fa15b407409a901a92304033094a12a000bc105c1ae0bd914023ad87e18102003a02e8182832e264c193431c863b0dcc1bbc37b058d10d002bc01a80730e124ca08d480b1⟩,
⟨4958,0x37afa9a11683c41c20b0050024410e06902c8090028008,11,0xa814e88a817b823886c20bf724ba280400e8ada⟩,
⟨4967,0xda601a4092029,3,0x2a4c32c8658⟩,
⟨4958,0x6f5f53422d0e403e01c20b0050024410e07803901c00d20590148050020008,17,0x2fe179c23889b38ae11634455856e135e24ba2804081001d15b444f857e9334⟩,
⟨1301,0x6f5f6459d012508c02000f807b030417c0bc05b8280124031,78,0x58d871015c828305f8935f11b414102868aa1167a26b847108dc037803bc215845308961d5839300f1220a4d78401864b15fa44f899a13390a2a07409a903fa00a006a41cc91a9232c460895b92fe262c4a8493b12942540497495206f20204033002f041706b82f645008eb61f86007405d0305065c4c9832686390c761b9837786f60b1a21a0057803500e61c2499400b1⟩,
⟨4958,0x6eab3a024a10e88143e019008c84001f00f6070830417c0b7058028012208703c01c00760380148080028008,6,0x8d3136222fe45f499e8b4b⟩,
⟨1301,0x36459d012508c02000f807b030417c0bc05b8280124031,68,0x1a022fc45f5850d07f40e1c0d4935e14a82f709a98d840eac03c453213670896238846d080315c82ba83258afd227c4cd058d933916604cf45a58b4826a2145497312fe26144a8092e92a40204033002f041706b82f645008eb61f86007405d0305065c4c9832686390c761b9837786f60b1a21a0057803500e61c2499400b1⟩,
⟨177,0x1b22ce8092846010007b030417c0bc05b8280124031,46,0xd483ef23000e408d391a403a006c839d8ada167a3eec86f8eb50a2a0178066041702040d7000e8bd901740c14326832e0c7218ec05886e60dde1bd82c6886826144c98994007325284a8075b07091f8600d450080af⟩,
⟨186,0x1b22cbb08c02000f606d030417c0bc05d02dc1500a004d81e00b405901d00c4050019,44,0x207829508238f9d20d24d5c56f107815b84d801828c5414be238023104491658454c99e93390bfe4cd007c06220c704aac95b92e625fc4c281b90a0119982e509500eb60e123f0c50693300fd64cd899d133f⟩,
⟨1301,0x36459d012588c043a10007c02600f005901880a4022005,44,0x126200dc56f107813463e7c028106923042c349a88a5f11c02c685a5846208922cb08a9933d26724cd0336830f065e0cac19612fe0e124ce899f88051fea333072d0a0d143a43c80660102086e083820b9328⟩,
⟨1535,0x3645ac7ce8092c4601b60cd064031810007c03d81c20c805f02dc1600a0048821c0f007002c80a4032005,50,0xe805e015b42a445fb01221a0424c49b08a4b18a026e45f008b11cb600a8680829d17b82bac6c20d8615fa44f858688e211c02c682248b2c22a64b9897f133a267e280472d0ff5141a03300810437041c2a008d493511696117050e90f2⟩,
⟨3051,0x6f5f58d9d012588c043a19008003d81e40f1070836017c0b705802801240910248090028008,26,0x5258d961266302460a811d1cb600a8680829d17b836106c312e624ec49a88790ff5172800786660e5a1b324c989940a80⟩,
⟨1535,0x36459d012588c043a1900c604001f00f607082f816e0b005002480f007002c80a4032010,36,0x16642b8856e0beb135811202238afd227c238899a13390bfe4d445a5845c139c2a0094a126a14022e505068a1d21e40330081001e199839686cc820e169a0c149931328⟩,
⟨2476,0x3645af4d6383800b2019,2,0x52f8462⟩,
⟨3051,0x6c881c00da02d0164092019,3,0x280c225844f⟩,
⟨1535,0x6c8b3a024b11807042000f807b02f816e0b005002480f007002c80a4032010,33,0x9ae08a6115c5318a0c15b82cc857108da11c423705f58afd227c4cd099c89ac0bfe4938950925d254828045ca0e5a2540283450e90f2169a0c149931328⟩,
⟨1301,0x1b22ce8092c4601c108003e01ec0be05b828013009203c0164062029,30,0x4e708e0135811882249339266819302ff83050a2a1c2492e92a426744cfc500880517284a805068a1d21e400786660e5a1b324c9820b9328⟩,
⟨53,0xd91674046010007b030417c0bc05b8280124031,55,0x23806be09ac0892314099c8305266810d489f0f7617a830c08888e0b187030606c8853d21a044807dd8eb51fba145405d041706b828343f58b9419983fd48790a1d100a39680588a01015e00d499b133a267e4c28993132800e64a50950125d25483ad83848fc3⟩,
⟨175,0xcd106701780a004d026411801c,3,0x37d026584d0⟩,
⟨177,0x67817c0b7050027c13208b,2,0x70b0ccb⟩,
⟨186,0x19d011804001ec0e106082f81780b7050026412408602080c4050011,45,0x72d02ec0fe815001620014121804a07ec0d68182019b83341b324c988c7919626a24d202c686ef0de433446690cd022684cdc044807319a800d40578cc3172849c4994050d01622df8950927625403ad83848fc3⟩,
⟨1301,0x19d011804001ec0e106082f81780b7050024810c07902c0104062028,46,0x45e01ec15162b543dc096615c023846c0899e044233206630cc7188e0c1405d0aec082e4cdc99b061f085c02246620cc319a82df8993132800e64a8492e92a41d6c1c247e1918223aa48b09a89348006a163437b06e6⟩,
⟨1535,0x6c8c1d408003c81c80d406402c0124082037,4,0x12042a0c3c01135⟩,
⟨1837,0x1b2311804001e80ea07083581a80bc04902000f20580248104070037,16,0x1ff643c48760d960f082be42ff87b2226a4c5892007c90f7048b09a89348⟩,
⟨2266,0xdd588c02000f607582f817808003c8160070037,9,0x100b0ec644e489b9136262c4c709161351⟩,
⟨4958,0x674033c19c08e03841b60bc05b828013409904380ec040011,8,0x1d1c37646fa04d001281414994001d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨4958,0xd91e9b73a02300e084001ec0e105f02f01700b7054028012408704001e40b004101c00c4040011,40,0x7b440287fd8e741ce639d89af10be10a44ce847088e00e5a23687248e47108e4d68214035c082e023c1aa931626384c98994127625404998951127125424d148c1118f26a24d205ec801d⟩,
⟨1790,0x19d012508c02000f6070830417c0bc05b828013209203c8160062028,36,0x15c01b9c31108e10e5a361046d0e491c8e160c42386fe26b410a01ae12662544463c9a8934817b20c149af05150dcc1bd82c688680c7000d475b070900e63f0c9931328⟩,
⟨1837,0x19d00db04601ec0be05b825812208f0438160040019,7,0xdec3a3850d17cc2f80066001d⟩,
⟨1845,0x1b7ed91e9bb3442210fe06d82000f607803a81c20be05e02dc15009604382000f206a02c013408203c01c00c4050020,20,0x18601d1c31807800e6a2b5454c87b210062bb009506e715c01c248c787c924584d449a4001d⟩,
⟨1845,0xdbf6c8f4dd9a211087f036c10007b03c01c20be05e02dc15009604382000f206a02c013408203c01c00c4050020,2,0x7c0735⟩,
⟨1301,0xce8092846010007b03841820be05e02dc14009203c8160062028,52,0xe6a2c7c8aa027a12644ce847088e01af836104cf0c50189c1cb41fd005900c808841bb00cc01fa014420b86fe060a4d7800e8515262c4c9899412a125284a8092e92a41d6c1c247e191820c7001cc2c686ef0f921b989161351269000d437b0868⟩,
⟨1535,0x36460ea04001e40d40580248104070037,6,0x2ff87b80f9248b09a89348⟩,
⟨1790,0x6f5f2900ba05702b015004101f00dc062028010007c03a011,13,0x2a002ec0588005048601281fb035a0608066e0cd08c79196⟩,
⟨1845,0x1b23ce807041d40be05e02dc1500a0049021810007902c010407c03801b80c4050020,32,0x1914313018286fe11c217fc27a850d015e02c420b861f085c02246620cc319a033486688b9416fc1c246cc9326265049d89501271254246089a89348⟩,
⟨4958,0x10e87f02000ff07e83d01e20ea06e02f015c08a,4,0x19723fcc7b98ffb⟩,
⟨4959,0x36479760fe07042000f6075038017c0bc05c02dc1600a8050026410e08003c816009204101c00dc050020,27,0xc142c1834b133c15e8518135e0a382c3847f0a5e266e1e1031107b20bfe1ee09501206243e49003e4922c26a24d205ec935a⟩,
⟨1300,0xdd5ea7449423008003d81e80f1070034417c0bc04001e40c205801f00e004001f,12,0x2144259880405360a284c5898e0a390af626789031351⟩,
⟨4962,0x1c107b02f81700b7050026411e087,8,0x1bf82ed829e8bcb25284a8093312a2⟩,
⟨1300,0xdd5ea773a024a11806782000f607a03c41c00d105f02f014009604702000f206102c00f8070020,8,0x1a3228e4286857b0a2826789031351⟩,
⟨4968,0x6eaf649a6dce8092846021d08003d81e80f107403801900be05e02a0140096047022810007902c012007c0380188080022005,30,0x2868d190a7028e44d2057b0df00d3c499012c26b614504018a6022a8214899d08e111c04c98994070924ec48189a8886811b41d588828355⟩,
⟨4968,0x3647a6dce8092846010007b03801b20c105f02f016e0a004c821c0f206a02c0120062011,59,0x31dc8238ed20a28444c52f1337266c214804a050d1a2a30d0619025600e038282680dfb1bf80edc62e0c0717a64da056d0ae00f004adc993132800e649d894a12a024cc4a889a2918f26a2163437908da0eac441437306f626902f6400e8c1326b44d8875b07091f860d5419f8868⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<78 then (if page<39 then (if page<19 then (if page<9 then (if page<4 then (if page<2 then (if page<1 then 0x8000fc01f003d007800ec01d0039007000dc01b0034006600c80188030005e00b8016802c005600a80148028004e00980128024004600880108020003e007800e801c0036006800c8018002e005800a8014002600480088010001e0038006800c001600280048008000e00180028004000600080008000 else 0xfc01f403e007b00f401e403c007700ec01d403a007200e201c0037806e00da01b0035806a00d201a0033806600ca0190031806200c2018002f805e00ba017002d805a00b201609ae005700ac01549b4805408b2014c029005100a0013c027004d0098012c02500490090011c02300450088010c0210041) else (if page<3 then 0x186030806080c0017e02f805e80bc017202e005b80b6016a02d005980b0015c02b405600ab015402a405400a7014c029405200a301440284050009f013c027404e009b0134026404c0097012c025404a009301240244048008f011c0234046008b011402200438086010a021004180820c640204040007f else 0x1fa03f007d80fa14ce02c807c80f701ec03d407a00f301e403c4078070601de03b807680ec01d603a807480e801ce03984f480e501c8038c07100e115ac038006f80de01ba1e6c06e00db01b4036406c00d701ac035406a00d301a4034406800cf019c033406600cb26cc032806480c8018e1d7006300c4)) else (if page<6 then (if page<5 then 0x27804ec09d0139027004dc09b0135026804cc0990131026004bc097012d025804ac095135d0250049c09301250248048c09101210240047c08f011d0238046c08d01190230045c08b011502284d94089811202220440087810e021a0430085810a021204200838106020a041008181020202040007f80fe else 0x2f805ec0bd017902f005dc0bb017502e805cc0b9017102e005bc0b7016d02d805ac0b5016902d0059c0b3016502c8058c0b1016102c0057c0af015d02b8056c0ad015902b0055c0ab015502a8054c0a9015102a0053c0a7014d0298052c0a501490290051c0a301450288050c0a10141028004fc09f013d) else (if page<7 then 0x37406e40dc1353036e06d80da81b4036606c80d881b0035e06b80d681ac035606a80d481a8034e06980d281a4034640100d101a10340067c0cf019d0338066c0cd01990330065c0cb01950328064c0c901910320063c0c7018d0318062c0c501890310061c0c301850308060c0c10181030005fc0bf017d else (if page<8 then 0x3f407e40fc01f703ec07d40fa01f303e407c40f801ef03dc07b40f601eb03d407a40f401e703cc07940f201e303c407840f001df03bc07740ee01db03b407640ec01d703ac07540ea01d303a407440e801cf039c07340e601cb039407240e401c7038c07140e201c3038407040e001bf037c06f40de01bb else 0x47408e411c0237046c08d411a0233046408c4118022e045a08b0115822a045208a011382260a220894112022304440884110021f043c087410e021b0434086410c0217042c085410a021304240844108020f041c0834106020b041408241040207040c081410202030404080410001ff03fc07f40fe01fb)))) else (if page<14 then (if page<11 then (if page<10 then 0x4f409e413c027704ec09d413a027304e409c4138026f04dc09b4136026b04d409a4134026704cc0994132026304c40984130025f04bc097412e025b04b4096412c025704ac095412a025304a40944128024f049c0934126024b049409241240247048c0914122024304840904120023f047c08f411e023b else 0x5740ae415c02b7056c0ad415a02b305640ac415802af055c0ab415602ab05540aa415402a7054c0a9415202a305440a84150029f053c0a7414e029b05340a6414c0297052c0a5414a029305240a44148028f051c0a34146028b05140a241440287050c0a14142028305040a04140027f04fc09f413e027b) else (if page<12 then 0x5f20be017b82f605ea0bd009482f305e40bc417802ef05dc0bb417602eb05d40ba417402e705cc0b9417202e305c40b8417002df05bc0b7416e02db05b40b6416c02d705ac0b5416a02d305a40b4416802cf059c0b3416602cb05940b2416402c7058c0b1416202c305840b0416002bf057c0af415e02bb else (if page<13 then 0x6680ccc1990331066010d4197832e065a0cb0195832a01740ca41940327064c0c94192032306440c84190031f063c0c7418e031b06340c6418c0317062c0c5418a03130dfc0c481888310061e0c38186830c06160c281848308060e0c189b0030506080c0c181030106000bfc17f09ce05fa0bf017d82fa else 0x6e60dc81b8837006de0db81b6836c06d60da81b4836806ce0d981b2836406c60d881b083600a3c0d7c1af035d06b60d681ac835806ae0d581aa835406a60d481a88350069e0d381a6834c06960d281a48348068e0d181a2834406864da01a1034106800cfc19f033d06780cec19d033906700cdc19b0335))) else (if page<16 then (if page<15 then 0x7620ec01d783ae075a0eb01d583aa07520ea01d383a6074a0e901d183a207420e801cf839e073a0e701cd839a07320e601cb8396072a0e501c9839207220e401c7838e071a0e3071e038b07140e241c40387070c0e141c206fd07060e081c0838006fe0df81be837c06f60de81bc837806ee0dd81ba8374 else 0x7e00fbc1f703ed07d84d481f583ea07d20fa09b203e707cc0f941f203e307c40f841f003df07bc0f741ee03db07b20f601eb83d607aa0f501e983d207a20f401e783ce079a0f301e583ca07920f201e383c6078a0f101e183c207820f001df83be077a0ef01dd83ba07720ee01db83b6076a0ed01d983b2) else (if page<17 then 0x85e1cb4217042d085810ac2150429084e10982128424084610882108420083e107820e841c0836106820c8418082e105820a84140826104820884100f32103c207040d0818102c20504090810101c20304050808100c201040108000ffc1ff03fd07f80fec1fd03f907f00fdc1fb03f507e80fcc1f903f1 else (if page<18 then 0x8de11b8236846c08d611a823484681358119c233046508c8118c231046108c0117c22f045d08b8116c21d845a26aa116022b845608a8114c229045108a0113c227044d0898112c225044917d611202238446088a111022184420882110021f843e087a10f021d0439087010dc21b0434086610c82188430 else 0x95e12b825684ac095612a825484a8094e129825284a40946128825084a0093e127824e849c0936126824c8498092e125824a8494092612482488490091e1238246848c091612282448488090e1218242848409061208240848008fe11f823e847c08f611e823c847808ee11d823a847408e611c82388470))))) else (if page<29 then (if page<24 then (if page<21 then (if page<20 then 0x9dc13b427604eb09d413a427404e709cc139427204e309c4138427004df09bc137426e04db09b4136426c04d709ac135426a04d309a4134426804cf099c133426600af0996132826484c8098e131826284c40986130826084c0097e12f825e84bc097612e825c84b8096e12d825a84b4096612c825884b0 else 0xa6e14d829a85340a6614c4298052f0a5c14b4296052b0a5414a429405270a4c149429205230a42147c28e851a0a32146028b85160a261448288050f0a1c1434286050b0a14142428405070a0c141428205030a04140428004ff09fc13f427e04fb09f413e427c04f709ec13d427a04f309e413c427804ef) else (if page<22 then 0xaea15d02b985720ae215c02b7856e0ada14502b6056b0ad415a42b405670acc15942b205630ac415842b0055f0abc15742ae055b0ab415642ac05570aac15542aa05530aa415442a8054f0a9c15342a6054b0a9415242a405470a8c15149af87350a88150c2a105410a8014fc29f053c0a7614e829c8538 else (if page<23 then 0xb6e16d82da85b40b6616c82d885b00b5e16b82d685ac0b5616a82d485a80b4e16982d285a40b4616882d085a00b3e16782ce859c0b3616682cc85980b2e16582ca85940b2616482c885900b1e16382c6858c0b1616282c485880b0c16142c205820b0216002bf857e0afa15f02bd857a0af215e02bb8576 else 0xbee17d82fa85f40be617c82f885f00bde17b82f685ec0bd617a82f485e80bce17982f285e40bc617882f085e00bbe17782ee85dc0bb617682ec85d80bae17582ea85d40ba617482e885d00b9e17382e685cc0b9617282e485c80b8e17182e285c40b8617082e085c00b7e16f82de85bc0b7616e82dc85b8))) else (if page<26 then (if page<25 then 0xc6a18d007c06330c6218c0317862e0c5a18b0044862b0c5418a431406270c4c189431206230c441884310061f0c3c187430e05200c36186830c86180c2e185830a86140c26184830885150c20183c307060d0c18182c30506090c10181c30306050c08180c30106010c0017f82fe85fc0bf617e82fc85f8 else 0xce219c0337866e0cda19b0335866a0cd219a033386660cca199033186620cc2198032f865e0cba19709b3865b0cb4196432c06570cac195405d8654152c194c329065126ac1940327864e0c9a1930325864a0c92192032386460c8a191032186420c82190031f863e0c7a18f031d863a0c7218e031b8636) else (if page<27 then 0xd621ac035786ae0d5a1ab035586aa0d521aa035386a60d4a1a9035186a20d421a8034f869e0d3a1a7034d869a0d321a6034b86960d2a1a5034986920d221a40347868e0d1a1a30345868a0d121a2034386860d0a1a1034186820d021a0033f867e0cfa19f033d867a0cf219e033b86760cea19d03398672 else (if page<28 then 0xdde1bb837686ec08aa1bac37508520dd21ba037386e60dca1b9037186e20dc21b8036f86de0dba1b7036d86da0db21b6036b86d60daa1b5036986d20da21b4036786ce0d9a1b3036586ca0d921b2036386c60d8a1b1036186c20d821b0035f86be0d7a1af035d86ba0d721ae035b86b60d6a1ad035986b2 else 0xe621cc0397872e0e581cac39507290e501c9c39307250e481c8c39107210e401c7c38f071d0e381c6c38d07190e301c5c38b07150e281c4c38907110e201c3c387070d0e181c2c385070900e600d438287040e061c0838087000dfe1c2037e06fb0df41be437c06f60e0e1bd437a06f30de41bc43780587)))) else (if page<34 then (if page<31 then (if page<30 then 0xed21da03b387660eca146c3b203da0ec623683b10761045e1d803af85320ebc1d742ff875b0eb41d643ac07570eac1d543aa07530ea41d443a8074f0e9c1d343a6074b0e941d243a407470e8c1d143a207430e841d043a0073f0e7c1cf439e073b0e7410a039c852226c21ce039b87360e681ccc3990d51 else 0xf561ea83d487a80f4e1e983d287a40f461e883d087a00f3e1e783ce879c0f341e603cb87960f2a1e503c987920f221e403c7878e0f1a1e303c5878a0f121e203c387860f0a1e103c187820f021e003bf877e0efa1df03bd877a0ef21de03bb87760eea1dd03b987720ee21dc03b7876e0eda1db03b5876a) else (if page<32 then 0xfd41fa43f407e70fcc1f943f207e30fc41f843f007df0fbc1f743ee07db0fb41f643ec07d70fac1f543ea07d30fa41f443e807cf0f9c1f343e607cb0f941f243e407c70f8c1f143e207c30f841f043e007bf0f7c1ef43de07bb0f741ee43dc07b70f6c1bdc3da87b40f661ec83d887b00f5e1eb83d687ac else (if page<33 then 0x105620a84148828104e20984128824104620884108820103e207840e881c1036206840c8818102e205840a8814102620484088810101e2038406880c101620284048808100e201840288041006200840088000ffe1ff83fe87fc0ff61fe83fc87f80fee1fd83fa87f40fe61fc83f887f00fde1fb43f607eb else 0x10dc21b4436086b10d421a4434086710cc2194432086310c42184430085f10bc217442e085b10b4216442c085710ac215442a085310a22140427884e109a2130425884a109021184228844108621084208840107e20f841e883c107620e841c8838106e20d841a8834106620c84188830105e20b8416882c))) else (if page<36 then (if page<35 then 0x115e22b845688ac115622a845488a8114e229845288a41146228845088a0113e227844e889c1134226444c0897112c225444a089311242244448088f111c2234446088b111422244440887110c2214442088311042204440087f10fc21f443e087b10f421e443c087710ec21d443a087310e421c4438086f else 0x11de23b847688ec11d623a847488e811ce239847288e411c6238847088e011be237846e88dc11b6236446c08d711ac235446a08d311a4234446808cf119c233446608cb1194232446408c7118c231446208c31184230446008bf117c22f445e08bb117422e445c08b718ba22d845a88b4116622c845888b0) else (if page<37 then 0x125c24b4496092b125424a44940927124c2494492092312442484490091f123c247448e091b1234246448c0917122c245448a091312242444488090f121c2434486090b121424244840907120c2414482090326a82408480890011fe23f847e88fc11f623e847c88f811ee23d847a88f411e623c847888f0 else (if page<38 then 0x12dc25b44b6096b12d425a44b4096712cc25944b2096312c425844b0095f12bc25744ae095b12b425644ac095712ac25544aa095312a425444a8094f129c25344a6094b129425244a40947128c25144a20943128425044a0093f127c24f449e093b127424e449c0937126c24d449a0933126424c4498092f else 0x135e26b84d689ab135426a44d409a7134c26944d209a3134426844d0099f133c26744ce099b133426644cc0997132c26544ca0993132426444c8098f131c26344c6098b131426244c40987130c26144c20983130426044c0097f12fc25f44be097b12f425e44bc097712ec25d44ba097312e425c44b8096f)))))) else (if page<58 then (if page<48 then (if page<43 then (if page<41 then (if page<40 then 0x13e627c84f889f013de27b84f689ec13d627a84f309e513c8278c4f109e113c0277c4ef09dd13b8276c4ed09d913b0275c4eb09d513a8274c4e909d113a0273c4e689cc139627284e489c8138e27184e289c4138627084e089c0137e26f84de89bc137626e84dc89b8136e26d84da89b4136626c84d889b0 else 0x146628c85188a30145e28b85168a2c145628a85148a28144e28985128a24144628885108a20143e287850e8a1c1436286850c8a18142e285850a8a14142628485088a10141e28385068a0c141628285048a08140e28185028a04140628085008a0013fe27f84fe89fc13f627e84fc89f813ee27d84fa89f4) else (if page<42 then 0x14e629c85388a7014de29b8536935914d829ac5350a6914d029985328a6414c629885308a6014be297852e8a5c14b6296852c8a5814ae295852a8a5414a629485288a50149e29385268a4c149629285248a48148e29185228a44148629085208a40147e28f851e8a3c147628e851c8a38146e28d851a8a34 else 0x15682acc5590ab115602abc5570aad15582aac5550aa915502a9c5530aa515482a8c5510aa115402a7c54f0a9d15382a6c54d0a9915302a5c54a8a9415262a485488a90151e2a385468a8c15162a285448a88150e2a185428a8415062a085408a8014fe29f853e8a7c14f629e853c8a7814ee29d853a8a74)) else (if page<45 then (if page<44 then 0x15ec2bd457a0af315e42bc45780aef15dc2bb45760aeb15d42ba45740ae715cc2b945720ae315c42b845700adf15ba2b7056d8ada15b22b6056b8ad515a82b4c5690ad115a02b3c5670acd15982b2c5650ac915902b1c5630ac515882b0c5610ac115802afc55f0abd15782aec55d0ab915702adc55b0ab5 else 0x16682ccc5990b3116602cbc5970b2d16582cac5950b2916502c9c5930b2516482c8c5910b2116402c7c58f0b1d16382c6c58d0b1916302c5c58b0b1516282c4c5890b1116202c3c5870b0d16180314585935816142c245840b07160c2c145820b0316042c045800aff15fc2bf457e0afb15f42be457c0af7) else (if page<46 then 0x16e82dcc5b90b7116e02dbc5b70b6d16d82dac5b50b6916d02d9c5b30b6516c82d8c5b10b6116c02d7c5af0b5d16b82d6c5ad0b5916b02d5c5ab0b5516a82d4c5a90b5116a02d3c5a70b4d16982d2c5a50b4916902d1c5a30b4516882d0c5a10b4116802cfc59f0b3d16782cec59d0b3916702cdc59b0b35 else (if page<47 then 0x17682ecc5d90bb117602ebc5d70bad17582eac5d50ba917502e9c5d30ba517482e8c5d10ba117402e7c5cf0b9d17382e6c5cd0b9917302e5c5cb0b9517282e4c5c90b9117202e3c5c70b8d17182e2c5c50b8917102e1c5c30b8517082e0c5c10b8117002dfc5bf0b7d16f82dec5bd0b7916f02ddc5bb0b75 else 0x17de2fb85f6858317d82fa85f48be80a7a2f9c5f30be517c84d885f18be217c22f805ef8bde17ba2f705ed8bda17b21fb81ae136317b02f5c5eb0bd517a82f4c5e90bd117a02f3c5e70bcd17982f2c5e50bc917902f1c5e30bc517882f0c5e10bc117802efc5df0bbd17782eec5dd0bb917702edc5db0bb5)))) else (if page<53 then (if page<50 then (if page<49 then 0x1850309c6130c251848308c6110c21108e30809ad051c183e307860e8c1c1836306844d8c191830305c60b0c151828304c6090c111820303c6070c0d1818302c6050c091810301c6030c051808300c6010c0113d030006db0bff17fc2ff44f38bfc17f62fe85fc8bf817ee2fd85fa8bf417e62fc85f88bf0 else 0x18d231a06338c6618ca31906318c6218c2318062f8c5e18b8316c62d0c5918b0315c62b0c5518a631486288c50189e31386268c4c189631286248c48188e31186228c44188631086208c40187e30f861e8c3c18764d5c61d0c39187030dc61b0c35186830cc6190c31186030bc6170c2d185830ac6150c29) else (if page<51 then 0x195232a06538ca6194a32906518ca21942328064f8c9e193a327064d8c9a1932326064b8c96192a32506498c92192232406478c8e191a32306458c8a191232206438c86190a32106418c821902320063f8c7e18fa31f063d8c7a18f231e063b8c7618ea31d06398c7218e231c06378c6e18da31b06358c6a else (if page<52 then 0x19ca33906718ce219c2338066f8cde19ba337066d8cda19b2336066b8cd619aa33506698cd219a233406678cce199a33300588ccb199433246640cc7198c33146620cc319844d6c6608ade19804d7865f8cbe197a32f065d8cba197232e065b8cb6196a32d06598cb2196232c06578cae195a32b06558caa else 0x1a4a34906918d221a42348068f8d1e1a3a347068d8d1a1a32346068b8d161a2a34506898d121a2234406878d0e1a1a34306858d0a1a1234206838d061a0a34106818d021a02340067f8cfe19fa33f067d8cfa19f233e067b8cf619ea33d06798cf219e233c06778cee19da33b06758cea19d233a06738ce6))) else (if page<55 then (if page<54 then 0x1aca35906b18d621ac235806af8d5e18a835746ae0d5b1ab435646ac0d571aac35546aa0d531aa435406a78d4e1a9a35306a58d4a1a9235206a38d461a8a35106a18d421a82350069f8d3e1a7a34f069d8d3a1a7234e069b8d361a6a34d06998d321a6234c06978d2e1a5a34b06958d2a1a5234a06938d26 else 0x1b48368c6d10da11b40367c6cf0d9d1b38366c6cd0d991b30365c6cb0d951b28364c6c90d911b20363c6c708491b1a36306c58d8a1b1236206c38d861b0a36106c18d821b0236006bf8d7e1afa35f06bd8d7a1af235e06bb8d761aea35d06b98d721ae235c06b78d6e1ada35b06b58d6a1ad235a06b38d66) else (if page<56 then 0x1bca37906f18de21bc237806ef8dde1bba37706ed8dda1bb237606eb8dd61baa37506e98dd21ba237406e78dce1b9a37306e58dca1b9237206e38dc61b8a37106e18dc21b8237006df8dbe1b7a36f06dd8dba1b7236e06db8db51b6836cc6d90db11b6036bc6d70dad1b5836ac6d50da91b50369c6d30da5 else (if page<57 then 0x1c4a38907118e221c42388070f8e1e1c3a387070d8e1a1c32386070b8e161c2a38507098e121c2238407078e0e1c1a38307058e0a1c1238207038e061c0a38107018e021c0238006ff8dfe1bfa37f06fd8dfa1bf237e06fb8df61bea37d06f98df21be237c06f78dee1bda37b06f58dea1bd237a06f38de6 else 0x1ccc39947320e631cc439847300e5f1cbc397472e0e5b1cb4396472c0e571cac395472a0e531ca439447280e4f1c9c39347260e4b1c9439247240e471c8c39147220e431c8439047200e3f1c7c38f471d8e3a1c7238e071b8e361c6a38d07198e321c6238c07178e2e1c5a38b07158e2a1c5238a07138e26))))) else (if page<68 then (if page<63 then (if page<60 then (if page<59 then 0x1d4c3a947520ea31d443a847500e9f1d3c3a7474e0e9b1d343a6474c0e971d2c3a5474a0e931d243a447480e8f1d1c3a347460e8b1d143a247440e871d0c3a147420e831d043a047400e7f1cfc39f473e0e7b1cf439e473c0e771cec39d473a0e731ce439c47380e6f1cdc39b47360e6b1cd439a47340e67 else 0x1dcc3b947720ee31dc43b847700edf1dbc3b7476e0edb1db43b6476c0ed71dac3b5476a0ed31da43b447680ecf1d9c3b347660ecb1d943b247640ec71d8c3b147620ec31d843b047600ebf1d7c3af475e0ebb1d743ae475c0eb71d6c3ad475a0eb31d643ac47580eaf1d5c3ab47560eab1d543aa47540ea7) else (if page<61 then 0x1e4c3c947920f231e443c847900f1f1e3c3c7478e0f1b1e343c6478c0f171e2c3c5478a0f131e243c447880f0f1e1c3c347860f0b1e143c247840f071e0c3c147820f031e043c047800eff1dfc3bf477e0efb1df43be477c0ef71dec3bd477a0ef31de43bc47780eef1ddc3bb47760eeb1dd43ba47740ee7 else (if page<62 then 0x1ecc3d947b20f631ec43d847b00f5f1ebc3d747ae0f5b1eb43d647ac0f571eac3d547aa0f531ea43d447a80f4f1e9c3d347a60f4b1e943d247a40f471e8c3d147a20f431e843d047a00f3f1e7c3cf479e0f3b1e743ce479c0f371e6c3cd479a0f331e643cc47980f2f1e5c3cb47960f2b1e543ca47940f27 else 0x1f4c3e947d20fa31f443e847d00f9f1f3c3e747ce0f9b1f343e647cc0f971f2c3e547ca0f931f243e447c80f8f1f1c3e347c60f8b1f143e247c40f871f0c3e147c20f831f043e047c00f7f1efc3df47be0f7b1ef43de47bc0f771eec3dd47ba0f731ee43dc47b80f6f1edc3db47b60f6b1ed43da47b40f67))) else (if page<65 then (if page<64 then 0x1fcc3f947f20fe31fc43f847f00fdf1fbc3f747ee0fdb1fb43f647ec0fd71fac3f547ea0fd31fa43f447e80fcf1f9c3f347e60fcb1f943f247e40fc71f8c3f147e20fc31f843f047e00fbf1f7c3ef47de0fbb1f743ee47dc0fb71f6c3ed47da0fb31f643ec47d80faf1f5c3eb47d60fab1f543ea47d40fa7 else 0x204e40988129024204640888109020203e407880e901c2036406880c9018202e405880a9014202640488089010201e4038806900c201640288049008200e40188029003200440048000fff1ffc3ff47fe0ffb1ff43fe47fc0ff71fec3fd47fa0ff31fe43fc47f80fef1fdc3fb47f60feb1fd43fa47f40fe7) else (if page<66 then 0x20ce4198832906420c64188830906020be417882e905c20b6416882c905820ae415882a905420a641488289050209e4138826904c209641288249048208e41188229044208641088209040207e40f881e903c207640e881c9038206e40d881a9034206640c88189030205e40b8816902c205640a88149028 else (if page<67 then 0x214e429885290a42146428885090a0213e427884e909c2136426884c9098212e425884a9094212642488489090211e4238846908c211642288449088210e4218842908421064208840908020fe41f883e907c20f641e883c907820ee41d883a907420e641c8838907020de41b8836906c20d641a88349068 else 0x21ce439887290e421c6438887090e021be437886e90dc21b6436886c90d821ae435886a90d421a6434886890d0219e433886690cc2196432886490c8218e431886290c42186430886090c0217e42f885e90bc217642e885c90b8216e42d885a90b4216642c885890b0215e42b885690ac215642a885490a8)))) else (if page<73 then (if page<70 then (if page<69 then 0x224e44988929124224644888909120223e447888e911c2236446888c9118222e445888a9114222644488889110221e4438886910c221644288849108220e4418882910422064408880910021fe43f887e90fc21f643e887c90f821ee43d887a90f421e643c887890f021de43b887690ec21d643a887490e8 else 0x22ce45988b2916422c645888b0916022be45788ae915c22b645688ac915822ae45588aa915422a645488a89150229e45388a6914c229645288a49148228e45188a29144228645088a09140227e44f889e913c227644e889c9138226e44d889a9134226644c88989130225e44b8896912c225644a88949128) else (if page<71 then 0x234e46988d291a4234646888d091a0233e46788ce919c233646688cc9198232e46588ca9194232646488c89190231e46388c6918c231646288c49188230e46188c29184230646088c0918022fe45f88be917c22f645e88bc917822ee45d88ba917422e645c88b8917022de45b88b6916c22d645a88b49168 else (if page<72 then 0x23ce47988f291e423c647888f091e023be47788ee91dc23b647688ec91d823ae47588ea91d423a647488e891d0239e47388e691cc239647288e491c8238e47188e291c4238647088e091c0237e46f88de91bc237646e88dc91b8236e46d88da91b4236646c88d891b0235e46b88d691ac235646a88d491a8 else 0x244e48989129224244648889109220243e487890e921c2436486890c9218242e485890a9214242648489089210241e4838906920c241648289049208240e4818902920424064808900920023fe47f88fe91fc23f647e88fc91f823ee47d88fa91f423e647c88f891f023de47b88f691ec23d647a88f491e8))) else (if page<75 then (if page<74 then 0x24ce4998932926424c64988930926024be497892e925c24b6496892c925824ae495892a925424a649489289250249e4938926924c249649289249248248e49189229244248649089209240247e48f891e923c247648e891c9238246e48d891a9234246648c89189230245e48b8916922c245648a89149228 else 0x254e4a9895292a425464a8895092a0253e4a7894e929c25364a6894c9298252e4a5894a929425264a489489290251e4a38946928c25164a289449288250e4a18942928425064a08940928024fe49f893e927c24f649e893c927824ee49d893a927424e649c8938927024de49b8936926c24d649a89349268) else (if page<76 then 0x25ce4b9897292e425c64b8897092e025be4b7896e92dc25b64b6896c92d825ae4b5896a92d425a64b4896892d0259e4b3896692cc25964b2896492c8258e4b1896292c425864b0896092c0257e4af895e92bc25764ae895c92b8256e4ad895a92b425664ac895892b0255e4ab895692ac25564aa895492a8 else (if page<77 then 0x264e4c98992932426464c889909320263e4c7898e931c26364c6898c9318262e4c5898a931426264c489889310261e4c38986930c26164c289849308260e4c18982930426064c08980930025fe4bf897e92fc25f64be897c92f825ee4bd897a92f425e64bc897892f025de4bb897692ec25d64ba897492e8 else 0x9a89350269e4d389a6934c26964d289a49348268e4d189a2934426864d089a09340267e4cf899e933c26764ce899c9338266e4cd899a933426664cc89989330265e4cb8996932c26564ca89949328))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank12616) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank12616]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank12616]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank12616]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank12616]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank12616]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank12616]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank12616]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank12616]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank12616]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank12616]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank12616]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank12616]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank12616]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank12616]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank12616]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank12616]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank12616]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank12616]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank12616]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank12616]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank12616]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank12616]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank12616]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank12616]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank12616]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank12616]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank12616]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank12616]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank12616]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank12616]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank12616]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank12616]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank12616]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank12616]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank12616]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank12616]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank12616]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank12616]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank12616]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank12616]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank12616]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank12616]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank12616]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank12616]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank12616]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank12616]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank12616]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank12616]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank12616]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank12616]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank12616]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank12616]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank12616]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank12616]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank12616]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank12616]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank12616]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank12616]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank12616]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank12616]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank12616]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank12616]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank12616]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank12616]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank12616]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank12616]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank12616]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank12616]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank12616]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank12616]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank12616]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank12616]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank12616]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank12616]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank12616]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank12616]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank12616]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 42, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank12616]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<4970) : wantedMask i=outRhs i := by
  by_cases hh39 : i<2496
  · by_cases hh19 : i<1216
    · by_cases hh9 : i<576
      · by_cases hh4 : i<256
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
            · have h := outPg192 ⟨i-192,by omega⟩
              rw [show 192+(i-192)=i by omega] at h
              exact h
        · by_cases hh6 : i<384
          · by_cases hh5 : i<320
            · have h := outPg256 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
            · have h := outPg320 ⟨i-320,by omega⟩
              rw [show 320+(i-320)=i by omega] at h
              exact h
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
      · by_cases hh14 : i<896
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
            · by_cases hh13 : i<832
              · have h := outPg768 ⟨i-768,by omega⟩
                rw [show 768+(i-768)=i by omega] at h
                exact h
              · have h := outPg832 ⟨i-832,by omega⟩
                rw [show 832+(i-832)=i by omega] at h
                exact h
        · by_cases hh16 : i<1024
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
    · by_cases hh29 : i<1856
      · by_cases hh24 : i<1536
        · by_cases hh21 : i<1344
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
        · by_cases hh26 : i<1664
          · by_cases hh25 : i<1600
            · have h := outPg1536 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
            · have h := outPg1600 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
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
      · by_cases hh34 : i<2176
        · by_cases hh31 : i<1984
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
            · by_cases hh38 : i<2432
              · have h := outPg2368 ⟨i-2368,by omega⟩
                rw [show 2368+(i-2368)=i by omega] at h
                exact h
              · have h := outPg2432 ⟨i-2432,by omega⟩
                rw [show 2432+(i-2432)=i by omega] at h
                exact h
  · by_cases hh58 : i<3712
    · by_cases hh48 : i<3072
      · by_cases hh43 : i<2752
        · by_cases hh41 : i<2624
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
            · have h := outPg2688 ⟨i-2688,by omega⟩
              rw [show 2688+(i-2688)=i by omega] at h
              exact h
        · by_cases hh45 : i<2880
          · by_cases hh44 : i<2816
            · have h := outPg2752 ⟨i-2752,by omega⟩
              rw [show 2752+(i-2752)=i by omega] at h
              exact h
            · have h := outPg2816 ⟨i-2816,by omega⟩
              rw [show 2816+(i-2816)=i by omega] at h
              exact h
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
      · by_cases hh53 : i<3392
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
            · by_cases hh52 : i<3328
              · have h := outPg3264 ⟨i-3264,by omega⟩
                rw [show 3264+(i-3264)=i by omega] at h
                exact h
              · have h := outPg3328 ⟨i-3328,by omega⟩
                rw [show 3328+(i-3328)=i by omega] at h
                exact h
        · by_cases hh55 : i<3520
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
    · by_cases hh68 : i<4352
      · by_cases hh63 : i<4032
        · by_cases hh60 : i<3840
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
        · by_cases hh65 : i<4160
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
            · by_cases hh77 : i<4928
              · have h := outPg4864 ⟨i-4864,by omega⟩
                rw [show 4864+(i-4864)=i by omega] at h
                exact h
              · have h := outPg4928 ⟨i-4928,by omega⟩
                rw [show 4928+(i-4928)=i by omega] at h
                exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<4946, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank12020) j)) : ∀ i<4970, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  exact U25CarryPilot.exactCore
