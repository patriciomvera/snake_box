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
    let pair : Nat × Nat := if page<78 then (if page<39 then (if page<19 then (if page<9 then (if page<4 then (if page<2 then (if page<1 then (0x1a708020e020807370a090230e001fc4f20510f0729080332dc01c0160a10010e07030f1c0d040615060401af220705020a020110090403c520070c04031b02a201994020010f040b090332dc01cf02051a01040a080301872d02a52d32a8045c3508043782082910040418031d07090309070203cd08180808080408080236ef01093801a8100807290f07045b33a10401a404070425040c030306070236ee043503091806032f8d02b449082f29081014090303bc08111404070d070301af260a0c1a05042d33cf01800608140d2508053793010603d5010603d1010603cd010603c9010603c5010603c02010030436ff1424070508060332dc507f070a10010608090401c4110c0c030d0c070503120b050b0305040309010205020031be018602010183010101e0100807040201f008040341050104b43284380c0228060103ad010503a9010503a038040321050131cc201805057a0414080103c5010503b038040311050101952b3906180d060101c020100f040201c0201c0309050136b84402210705011001d70a0e10080706080101c020100807050231e847300f01050601338c04852010080604070130fa105720600a0e09070f03030c0132c2010204c501020185010236e33c0b091e050233dc0201800a040232ec010334c45a2656040378010408010331e801800604040201c02018070302040700,509) else (0x33e5040801c8040238010220010333b1040c04080601290f0a3f1b200d021801023001031010020204872f8503ef04033c0c070208010233e5091728030185060333e50642030e7706033c01031c01030c010333d21c030c0d1c01840b04080a0133982c400c04030c3d080203db2fb103a310542018070234af01f807033d045108080204b5328a431d14040f0703260a0905031506040c0807031203050708010601012f853f02fc260918191016050a01061ad20202061ad102023c01022ed903b3086704032f31dd019f41100f03650803202002021c0102300103101002020c0102380103180103080802020404020132d2018060070c0548070201882d31c201bd5e71070812080a042d33d901e003071b028301ce12100107074109023192740c2f1819280702018632fe67100937392f08032d5b2d32d357200937390f0a0401e30d08072021060201af143c031e050232860408340417210703318a018040200404318a0180411f18050302fe31c8043e2e060a19110709180c0230dd59304f050408030d02160b02713402082603070208070c0b032eab028b30027e4f090810090414090818040315070204872f8503d61d033c06032d33fb01b7301805042d33fb01b33d080710070304a80f07090705032d34887136082e020208070c04110d0201872d5b2d328b01c818100f0306300f350e0335db7c032404281907032f339177330214300f0a1f1f11010e150f03077501e01c0309201c031120100c03019d0c340c030d03090c03050b00,563)) else (if page<3 then (0x5b33ae1b027c0e0110230204010902180f026e2f8502af01c01b020305080404b531eb1f241c1c04011709036e2f853f01f0019b152b02030513040c0d0236da21040335050401bb14111c040432a55940241b05041803090302d02fe6743b3110184d1b0102090c0233845020470917091f080332f004af0807090705070230b50395330203040120030902328a5a03030117010207090301db100e01020304020f09010e010133ac095d190302020a0710070d0c012f30871b028301804e121001460a0201e001100a040401e01008030438060233d43003040c1406032d01f92fd601b0301c0606780b300b020199070f09090f080927090231b8372020690126070201c027020431c61b213807180818080302ea6018072612060302a301af1237040401c130070718050201f00807030401f009060315050236e605300f091306025b02ff31b80a481801061803061a0d110e0301c3041910040360019007080c0431010f0f0a02318a7b085d01180603318a01806001170504349e085c1804020420080532dc01af180f0a10010e080232d05c643e0d050233af01fc0d375b20060401c01b24030337241b0a0e0c0603348601893a031a1c03070301e11b020532d001db100306338c601f030617030d1101020c0c0204b52ebc1c03a90188050335aa08385030050401c01728030332c202e901bd0226050302a72801980f040602a728019f08300523070302eb308503bf6721070603318a01e118030402d12f8502b31a04020602700e1a1a0d120e04318a01e1170106050301e535b1020533b10280240304338d03d8310703190104080301b55b33e760260227120402080b02710180070712060602378a04251003050201a708020707020f37010c0a0101c020100304019f2127090f0309050800,660) else (0x318a0180400f082106022d01f931866f1c042c251c090231850185241802021c0401170a0230a102bb01802f1819100702318a01804020040404872f86018901cb35030707100f0a2f1d030f091b1101318a0180410e08220602318a0180370a1f18011a080133d16116380402318a0180410e082418070102e81f0243061203031509013001cf12120c30060201e0130c032d0502160a08781f28060232d45806620f0f2107022f8502b301b709200f060302eb33ab0a43330a0509080301c137020407091711040433f93006087801073208090436a05f20010707060332c401e7070308050401f1070106040301c126140304713e03231601041008025729040f05030d070230e7018d5001802807150c20140b0b0202d001072d02a5318a01cf0821060332d520304f1f01210704019f301118040301e302a42f8502d801922009070501c13707140d1c040117090336de2419040612060333ac303817070d0d070302ff30f9310197380906030a430a290a0702050306070b0201c02117030404b532ae380505120106080204872f8503ea0c38050336fb0417030436f60c1424040302d2318a2501aa0821060401e535910917040720401f07020b0c0901170304140d012f9002f8041f14240f1a130901318a01801f22162209070201c00f111f0311060101b11ac6020201b31ac50202328804018303024001023001020801020410020133cd0411076e08100202420a0236e31309030839060201852f34bd026401020c3302010301230e0236da0107038c180206039b1429030530da0f02dd280705100c1c04061e0c0201b35d33d5020a0204260c022c01021d1f03020401061d1502019c0b08042a04010902180f050c00,631))) else (if page<6 then (if page<5 then (0x1c0201e030301c038020401e018060111050130030606150c060101c020100f040201c0201e030301c030020401e0100e01090501042c040802051d070202b1396c0a410203100a040a0101c0201008070306013796020f070504050205090301b2101707110c0202030c0a0230b630024e304f050408100212040d0202ea6c0a4102030407050a0202060d00018701e132f6106c0c0b61080101b3018733bd145324500701018933a31812025a180408490a0136de080c184805012d2d2e2d3284141101f8070304081217096f100236da0c0c030336e30305071c4406011b02834e01890910030c080301e0100807040301d709100b04034107011010020218010308040c04090503080802021c01030c0103040440030136e308040321050203a41804031105021b02834e018909100f03023f0a0132b20608380801020c080231b87710390f083c070132d458062208381e35080132a420018040010f0f050c090231ef4041250333060136da0c09032409062d08015b01f72f8502d308060a1434200e120b15072c100101f730cf01801031372b070132f003a641071424060301b7091f030414040b0d0818060232f003e7071818110f070201c11e11010e0502338d03ca0f09010e29072409012d33f901df11010e060301af1138030430fc0190084f11050430fc01900858040501c03008070321060101b11ab6020201b31ab502024001022001020801020420020136da1104031829060233e5040874182506020c03840802050602151e131f0b0131917926181108211b050900,576) else (0x1807807050905032d33ed0e01ea060105020710120b0130010220200202100102380103180802023e01031e0103060210030132f103f00e300107071308025d33af380180061111180709030601da030318010204030f0a0101c02018030401e0010e0907050d07010c0101082f01802908100106080331e6094e3222220408080201e001170705030a0701380102180102300103101002020801023e01031e01030e020803010401013e0102202002021e0102300103101002020e010238010318010308080202060202012f33fb42027c3008072109021001e0010707090711080236d1010703930107038b01070387010702ff40201008060107080002eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f008060141050101c0300807040201c0300e030301c038020401f008060121050131f5150f111509016918090132ac2a56402a15090810090a0201bb25020401c020180711060600,385)) else (if page<7 then (0x31b841401046050401b718082804031e625f1906010519080302c3010b10570a0f40270a0e050b0a0334a9780a021c172107042d33af01bb25040501c02018030436d60841080705060543380401100306052f12063803020407080331d702d9020601093739060a08390c0401b70a3803044601ed01a61129050502b301c0201906050301d90719040205060201c0201f030401c038020501e01807030401d7091b0403020c0701018a45181e04011307060945181903020401070c0a060b02d2433802021103040705020a0d0101e0011806053306022d31d301b81f09100f3a0701670b0301b70187432fcd6f01b1100a04082c0202020117070f03090203090601190718111d036001970809073106056001900f091f19010f0f090202d030e61f1010416010030c090b0101e019040205050707010a290609060516070201c02010030401c00f18090f030607012f8502b301804020240705080130e6018040201014060233b62f0208018e08111f080301b828100f3a0701670804019f28082104042d31fd018e11411e010925410a0501c02010030432ac30507f050202090f0f0a0301cf1210030401c10629010e05060201c0201f030401c030020501e0100f0302040601318a0180053b20011716080201952b013707100f07020a764019120f050a050202080c0010100202180802021e01030e0103060240030136ef100807110806032c32c56801fe060c0186012f01050207220e0120010230100202380103080802023e01030e0103060220030102b201c0030c111f12070800,577) else (if page<8 then (0x211ab20204231ab11e02060501400103200402020202040301308a01e0180d6a05034a201f03022e30ce019005035116031c09026a100f03024a3802037a010401853b3f08070109070061480c0305071d1807420f0b032d32d357101069030d0f410a0101e0100807033e060101e01002050180610f0807050301e010090605050201e0100f030401e018020501f0080703023c060132d32603486739060102e931c3113f7828060101e502a4308601a0401c0d131b0425040105090f023d582b38040301af1435030335ed571a111028060302a301c0012f0805033e572b310707060202339f38018a2e0b0421080101c0300807031e0601329702a80402019720060201b1102f03042f050309101709070435ad7e12070920060f08030e724f2906010509080301c02711030401c001060f03020430050534a83501aa11040501c126020601a708062309080705080201c0300f030401c038020501f0080703021c0601318a0180370c14210602318a7b083d20180602192603020408060502eb33b5373f0a050632db01913f030707070504180a01318a01800d3339170601328a183f030707110703318a018060011701021508015001a807120f0f110f10090232f004aa0508070907070232d401853b38040402b301c02018010611070101c0201807030e060101c11e1907140d060131b80180370c1d240602318a01804020180c06022ed802b201803828190603318a0180570901180b07022f33a5353248050c080800,552) else (0x3a7010503a20105039f0105039b0105300c022220300c0222090136a0241a142e05043e5722091f1206040e2807050c2c04252b01290707071f0f0104b5328a052209100f111809022f01cb318a1f1808465c0803318a4f36020831210703318a0180053218120603318a0180053b0f110117160901318a0180053b0f2a15070131a237400e1a184314080101952c28120410060232f003d463030536c42b380709070602029034b4322302010306090903040f0d01318a0180053b0f11180c0a090135af722909170918030407080b0160010e1003061a0409110f0b02318a0180053b380c03070801318a770e5c0e0a0f060a0900339a0711032d1015018a0801018001011010020218010308084003012001035919fa02045b19f91e030308023e030120043c0301048220020238082003011e1ab802031e1ab7020340010308021e03010804020202021c0301103002022020020204a2010320100202380103180810030140010308020e03014004020202020c0301420103083802022020020204a201032018020230010310100202018d333f03033001031008080301400103200206090400,425))))) else (if page<14 then (if page<11 then (if page<10 then (0x33d1611b0c0402027e6010020d0603018060100c03050301fe01eb060b01020907022d32cf7b083825220703018060100f04040180601c030502b301f0020601807002065101801f030601e0100c03030638070130e3039d2b070a020a0702038c0c35030536eb010603ad010603a8010603a5010603a00106039d01060398300c030918060133af02a0071504403b0908030904140d0101c0201c03030e0601048931e1045c410c06025b651b101405032d358d5b045c0505019f1c41030401c11a21030401c020020501c11f1c03040302fb5e021a020109070201c0201f030401fc0303060402048731e304253741080408090101cf1c02181c050501eb021804140403070402ae01aa1c0218021a02010902060c0102ae01817e03043a03d4020802b101dd021a0201090305090101c020100f040301e00709070803020c080034e10101019d33c602017132c30c01a3040133b40c0201a1040102a531b70202038b018702010180010160010140010130010124010122010133c601801d030110010101fc030909040108010101c020100f060501040101020b020001f00e0141040103211904030c24070103af010503aa300c02220a0600,443) else (0x30010310010302010332ac01c03f0a0710010e020f0a00018060100e01053c070130b71b01fd542c5d0310180902018060100e010906020180600d120404018060100f04040180601e0305018070020601e0100e01050438070136e9010603ab010603a6010603a30106039e01060397300e010918060160673701111020070560673701111f060601c7081107170111070101c0201e01050c060131b2018040201e0a060201c0201e010905022f864503c7041a010306080201c03e020501e01e01050408060101c00f140d030c060230b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e030120083803014001021001020420020102a432a302020818020110300202201010030132880a02065d0c06070240010320010304020e0301400802020206080301043c020220200202201c020230010310100202300103100c04030101c020100c0305014001032001031002020d0400018060100c03033e07012d32cf0180610f18380c0800,384)) else (if page<12 then (0x1f00f03020438060134c4500a26262a060102d431b870070e332f21080131907f20211f20090107200a01318a1c03110c03090416025c0b0201c0300f03021c060130e901d501882f070929060908190b0133811076130402019e2f85038a107712060201c0300f0303020a02290a0906023381100183030401c03f020501f00f030204180601328f200183030230a2038907030710041559060a0e0c0131e1010431c320200185040231f9200183030301c0201f03020c06012eef02ea40090180050232810e7b030202a52dfe03a22071050230a302f32f090c0e6e070201c0201f0306050201c0201f05040301c03f020501e01f02051a06190302040807012f31b7027e040231802017097106021008000180010160200202700103101002027e01031e01030e024003010180010320010310043c0301018001032001031001030208020204043803014001021001020220020108180201103002022020020208180202201010030140010320010302040c0301200802020404080301023e0202202002022d31fd019f411e0109670803201e02021010020f0400,413) else (if page<13 then (0x10041c03012f8502b36120105e060230861b02d8018230180602028a60601f26120602348d01033392027b0303400103100103019d339709080402020602020404020233f801ee02010704031808012fa002b00a15200302051707070c45100917100136f018110e010915070132ef400202103002022f85048a020330b801c03f0355050320200202200103101010030133c42807122603020517090230b61801a83f0a070106090f0a0132dc7d32180f0a06030180403f0a071106020180403f030f100602400103200202025b33c9140a60010618090f08030201030117110335ad1e29371f091a03040611010e0d0103db2f8502af5b045c44070201c00f300302041b07020180403f090b1006024001032004020232ce020189371e0706110804058f318e0c020467030706090801020c0e0130b6027c043e021d031805144f0117060910012f8602ac7d043c1236070201e007090f032d06022f8504aa02034001032008020232ac0180403f05021a0703018d33170a1707060202010332d401853b38010606020401030e52051b172a170304080a0130a1426101e709311e041c35030b017032d6181f3709091601110a0031e601022d31b9018003012f851a02c739081f7a07012f8501bb01af141d05042ed2181b516a018f031d20111018780d012eea1b01bb0196193128070338019711071805073801a807090f19100f0901770b0101a001901f090f19100f08045001901f090f1913020a0a27500c012eea0198340a01960c0d110303100a2927140f0201e0100f03023c060101e01f03020438100700,586) else (0x35e1010132e30101018001016001014801014401014201012001010801010401010213020003a6010503a30105039e0105039b0105039701050393010518040242201804024209010612060103020c3608010308040c0411330701067e7a010611070304011b04030d02039803041f0406039807051a02041c0125090103da040321040132d618061940021d070132d4516e0304038c071801400502039318011030050233ae21060c0264180e231e07120c0034843b040201ca0501018001011b02d10189200402101040030120010310023e03012001031004020202023c03011b03d129030320010310010331e601e01f033e033d0f08090202060202040438030132f91b3708213037070132c51b02ce7c1020050b3009012e338006127705023392023b4004022020020201b6019d2f861a02b00a1607180302051707120e0f12101714023392026b0303339867020333b54a0203301002026551020332914f37030334ab0104019d3390070920050101ff060a201105024330b70180403f0a071f080140010310021e03011b01db767a0f05043b080240041c110400,415)))) else (if page<16 then (if page<15 then (0x1e010110010103e01637090401380802014001030402060301308601e01c157205023c0102380802020404020140020203014201b607122906012101150a0001872d0187019e2d5b2fce01af490722730c0103871c09030436e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007011206050711032d0701018830b0018037090f080924090136e437020432fc7d03340414060202d73e3802020212070201872d34e248030203300f090336e3010603a5010603a00106039c0106039901060395010603903802050703021c04060705020107121c04060e0a0236960a3e050c270a0e0803070801101d040609080302eb308503f30c2711070510090132ac245c5f081a070107100a024c3303020202020608040c3303020406020c040c0a012ed802b201803f102a0602318a018708022f21180b0801038c0441060e07060236fc1d0201091203070232e14e01fc020a14247e02011b0102090e0136e33903140907060101c01b21030401c0201c030432e14e01fc020a387e020109120303060e012d31c2018d6001980707010712380b0330c078183f050507100e0c450a0c04019f221f011707060202b2381f692712060301c021020535ab473707071a1a060806402817050401170106050a01318a0180370a1f180a070201be1d021c010207070201c0201803040707080210170a17070302140c00368f130200,529) else (0x38082003010180010340010308041c030104c0010201c03807019004020180010340010308100202040c1003012f8501eb0180601f0908032d090a01200103081808030130a102d82a281009600c050901400103200103020404030101c03807114f3e06022d31aa02d423180601500803201e02023808020201c03e01050c0187060338010318010302060217040036e1010603a20106039f0106039a01060397010603920106038f1806011130060136a136072101190707020180350b350405012108014001883601051c1e060418600b0501804038030535901b7e070708120706019907120f1a0601051c090102eb33f60e01260a090513090101804038030501a907030e2a06060401c03b0301110502018040380704040180403e0305018078020601c0380601050c10070104b23287431d020a04020c0a0a0101a320020501c1021d030432e102c901881e1a031e070361241d02011b060336fc010801be0108241d020109120109080101c0201e010504060132d42501b221040360019807120f201807080201c02018030403160700018001016001010801020440020128010124150200,425)) else (if page<17 then (0x2018080301309a019e223807210502082f380b022fe101a95c0c1015331721090231b85a020c101533170804318a018d330f080a060301f631b2018d020826230708032c33fd02402006092001170a0202be2e32cb437a160707010180403509010513070232d401851a18380a0602081801c003034001032002020232d4254a680a050460019807031529011701060a010a08781f23050201b334c41f201b261f071c09022eef03bb4f2003050601400103200402022f34af05320520041803090202010301c020011701020419080030a201a21001c0012e01910701328a010231e101022d31df02022eef02f04303022eef03902303022eac03ad0204018005012ed702f4407f04012f8501b301c01709220507022f851b6f01c1080235030707100e01790e0133a5200e127105012ed701b3019f22371806022f8501b301c01709220e700801308a01c020180316060231b0180202021c18030c0a6f0b0101e0180703023c060101e0180711040201e01f020501f80703020c3006012ffa1001c0171803100f4609022eea1c01b27c442030012c1a290b0133942807030718472808012f85028b43250b370c02083f030608180e0103903807030e1006012f8503b4790604013288010431db047c030201c0201f030204060131d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f0600201200102080102024002011030020104a82802012d32cf01f80711102021080140400202780820170400,550) else (if page<18 then (0x39f0106039a01060396010603920106038f0106038b3c0201091806012cd6067a061a0500018001012e2d33e701870402028e2f32f5306f050230f501ff0303090a37232d090234f901032d34ce020334817a2003022d34e6020334810192020334997a02032f34b43203031808020235b20509100180050334c6126e0303358f3207030334b11337034605045d33e7671906014007012f2f2d33e10264070807123f0b0120010308023e030101ff030e13040220010308043c03010233cf019e0105050233cf060e0401860103023b090101f807030f1e0502359901032d34ee02032f34b43a03032001030801035b34ef02045b34ed020434c206018001100502020e0202040c3003010a0851271f28060132f9033047201b25070132ac01b0103f03020221080133ae06126f040203b252410302400102082002012d32cf01f80711012f070201f803041107291f07012d01b733c609060c0223410720180302050f02021e02013298710b04012057070201c31c20030e17060101872d31bc03a6483818070210010236960a3e12260a0e10080133ac019f02022f8503ea400302083802022f85048a0203202008190400,435) else (0x31d03f050507100a060a680a022eac03e0020302f0704d021c050003af0102202002023c01031c0402023e01031e010302020180030120010201fe010908130502040102024002010180601f06030835070110300201338f6007050c0c0402060c290b0101f731b7061e015b25070101fc0309191f21060140010201fc0309182105024020020204010202200201081802014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02040301018040201c030501403e020220200202600103201e02023c01031c0402027c01033c01031c0202030102fe2d31a10239413e07022d01ca31dc610403018040201e0402018931bc206f1005025a31cb040d610e040c08024331dc020431df407d03030180403c0303018060020401c0201c02011b060004b1010101c0201c03040201c0201e030301c03c020401e01c02010181050136dd0106039e0106039b010603920106038f0106038b1c02011130060136dd3c020109181a0700,369)))))) else (if page<29 then (if page<24 then (if page<21 then (if page<20 then (0x34af01ff12160402200103040838030120010304100202020e020208083003014001020420020102010236d70321011d02011e080135bb0704282a1a3b070802018633ac28083820011a080135af135658040335ab040b03073011132e04260a140d0101c01f20030608060206050c07200a0713080110100201202004030133b301f807030e0829371f033e0b022f02a5328a05161c250418090201b501b633d4053209200117030a0104ac010201c03f14680402038d023f020104180702338d03ca251d0e050301c03f030608110602400103200202026003031903061a02011b01021d0d003286010231dd01022d31db0180030131a218270306080703060105040203750f0130861001a12f1c060604740901308601e01c06010d0602308601e01c030531a24206081006060870090131a23f0306081001050402040a6a0d0159328101a30455030c1420410a0101e01c0303063806010909101a22025031080101e01c03030e050201e01c0309040301e01f020501fc0303060830060101f731b70180240401319c1b0180061e050131b60401830303039d0106039801060394010603900106038d010603883c03030e10060131b7186806120c06011a0109090c0506012f8504ad0202328f01044331b6200183040231f920087b040231d2021c220205170d75090231d9401003033299080873021c0600,507) else (0x20010302100202040c0202080830030135ad01930a202205013e022003012d31ab727e0f090731012f01090f290e0234e8437e0a080d060332e102c90188030534ad018001850e0a23060201fe0102071b1d060232e102cc01850e2a031f07010204020235b2024037031c23070335f7661f1a03031c07014001030208020234e8437e0f040635ab027c040b0a0623080301fe010608221107070201fe0102160623030418090101091b1d020109130801018934a4021c4d2e2a0a12090140010302100202080810030120200202021e02030101895b33c97e07211a07075b32cf7a060e6a071f020f080302010301171102019d31910180403f0908070301c31c200a0710060235ab601e22072006020f011f0b0032b201023287010217328501800301338201bd062417037f070130b201c01d0a1706047808012fb3029f1e2207170d75080130b201bd062421087007010283111e0f010905096a090130b201bd0624170613070230b201c3242604032f861902b13f0a0710040b090330b201c31d28050a06022f8601a101e80a0710040b0901690b012f02bb432eac02eb018006022f02bb2eef02eb255b42070101e01e01050438060101e01f020501fe0105040830060102e9019e2ee903bf070e322307190a0101c03e01050418060101c03e01050c050201c03f020501fe010504081006012eef03b3372020031e07000180010133af01fc0d375b050333af01fc0c0f384c06031c0440030120010304023e03015b34e60407391d0600,558)) else (if page<22 then (0x180601f0307080607020180601f0c080429070135901d019b030204080f21090133e701f00f0908303001091503061a1e0e0131aa0e4e0405181a05031d0a0235ec10102638051c070131b2018d020826061d0703018731cd501e5f373c0e01020715091a030f0201b55b33e760031c08100b02011b0c01028e01cd2f861a0192019e0a0203110f13021c0a080e0718091a06160232ac018047083505032f02a532860405161c2508030180403f030204060232ac01c7083003020202180901018040013e04040180411e20050506025801f82f850285720e0a06012f17090c0302bf338b21101109050917350401170d0135f760031c060b12020109120b0160010905080803061a0d0a02019d2f3286040503173b07060a0235f760030c10061d02010901110c0130e701a52024291320401f09080f110d020180403f030e050235aa01082d34e93f0818217f070430a1028b01c03f0404018040033c0905032d34e93f08380180060535b03b450a30050534b07d0207359815019b030601c31c20030501c7041c18030606030180403f05040401807f020601c03f0302040503028a6060450308060210043d15130e340205090332ac0180403f09050432e15201ff050c313942080535aa08380180040633b301ff2120013610070701c10e30050401071008010180403f0504090f0701019d31910180403f05040c0c090130851c02d85b5718060201c10e300504010e070235ad7c071226030707070902028b01c03f030f0609070103ad2efa3b01c10a0c0a2202040107080807120707210f0809010f180202d3308f01d72c02050f080e0c06072117030601060908140132ac0180403f0908090708011801b70a0620030608070306200c002ed70390019c030101800101328108087204011e01032c012c30eb02b2085d030f0f06080902400f0120010302043c030101f8318a5030053b3907012001030208381f0400,706) else (if page<23 then (0x39d0106039901060395010603900804032120060136d703090804031019180901028f2d328b01e0100f030617350c03090d0102cd3e050309270a0e080234a908067211050501c00130070705060101c030080703022407000180010131e40718050c2d4007010180010320023e0301018001032001032f8501cd01ff140a04060202023c030101800103200802020206020204043803010180010320100202020e0202040c0202080830030132860104329c020457040231f81c010307111009460902404002022f8503ea020332880c2f0303328018081708090126080320202003010180010340021e0301018001034004020202021c03010180010340081803010180010340100202020e0202040c0202080810030130b858681709180f0a262009080f210e001b01eb0180600f10063b08012d31ab0190600f0306083030031c090d0232aa3c0180240f0d030914090532e8750b3010030c0a080632e8760a26020802050306030c0703071f030612025f30700504030180601f030204380701018732f304180a08027c08020180601f03020c060203db30b201a01e221e060c0e1f090b030180601f030605030180601f05040401807f020601e01f030204083007012d32e90180601f030e07032d01f92fd6026a740c061633111f0903050729201200,487) else (0x3c1a9802023c1a970202100102080102024002012020020140400202780103380810030104b401020180010340010308040c0301041ad00202041acf0202400102100102300802020208020143329235018d04023b1a9602043d1a95043c040230100202300e02023808020238010308060202019d329b7c0e0302060101c030080601270600432ce70180030136e1050901180623070136e1010603a20106039e0106039b010603970106038f0806012120060133c4070e5408110601018040380601050c07012f048530a03835542f070401c0032d0807032607000180010150010135af7c1546040108010204400201202002011801011401010e0101400102380102040802013c0102380802020404020140020225040037040c04080703020c640a0136de0d0703040394090c03180425070134e04d0190030536e3010603a4010603a00804032120240700,334)))) else (if page<26 then (if page<25 then (0x2d32a9020232930102338343020201b430a302f5022c05027132a3020433b40c02040180050133bb010332cf40020332ff1020030231ac01c03f03021c0f69080133c61d630301018101d0140d200f21070231c401c32d030531ab01cf082111050532ec030c0c092004080a1e600b0131c401b70c240a30060231c401f1070c1c050330d002c4210717050433942001070c04071108033288380401050203190c015f0b0133c60103339801030390133d03021d2043030102d3329010043d050302d33290102021093f070101f0080703040602060103023c07015a33a026182f1029070101f0080721040201f00f020501f80703021c200601140d02151810124619090130a202ca3f05050710010302040f4c130e0133ab070977040231e6436e030233c6160c4c040233c63d31030234c4382226261206012f861a02b00a1520030205170e192127090f0132cf30100183040230a102e307182d0b03600802339701046f32aa20590605014531fa0204328d01052f31e030100185050231e643020332d201042f32a5047c04022f3290102065050230d601f0080406021c5c080232ff10463f04023291186814040232ff0105713290020532d13010018304037132a97a0303338110091763050333c6010532a96e0c030301c0300f0302042807000180010103f050270300,494) else (0x7131e0301001830502019d2e2ed803ad700502338f0818630402318001c03f0505170f5112090234b20103019d339702033381010332910180060c04023285018008022c0500018001012f34bd026b10050234dd018202032f34bd02730403080840030110010308023e03015b34b3771004030233d5020a027a060433d706710f01033d070110010308043c03015b32d101f80712060731080135e3010310010308200202021e0202041c20030140010208100201018834a7126a07071a17090f0a0101f807120f210502018834a5146a07070c2508030199070708060c170a080202010201f80102043011010e080101803d122907050907015b32b101f015018205030838020233fd010333eb4002033010020233fb37020334ab0104019d3390020433de4f07090402300808030104b52ebb03cb04056306025b31bc020d5b0230e001ef083018380671130520110e0236d70106038d01065001a807123005035001af1206200a060301852f34bd022d370741080436a03707142d01070708014330e570503807051b1424120b0201af14240a080502400103100206030140010310040429040033c4010232d40102019d32a90180280400,442)) else (if page<27 then (0x32d8300107070907050d590a0101f00e010938050101f00e0121040201f00f020401fe01091820050134ab040f030132be02081c610c0601338a010432c901044532c7087804023397022051040201c03e010504082e070033d401010180010131bc3e02246e050132b05e02010c044003013e010132c2140202100103040838030101f0030c03061823070110010304200202081820030131fb018013030101891ac60202018b1ac50202400102300102041002012e33d301840602066a030308082e0f0d010e01012f97640a01b60a460a660a090a012c1ad802052c1ad70e023e05023c0102301002022c1ad802052c1ad73e020e05020c0402015b01b531c43801800a2e080a0224030f3e0e0201f0030c031f0619030801022d02002fb30390018f030133ab040f0182040132d001022d32a5020245328f018003010309030c0920020a0222025e0c0101f00c030938050101f00c0321040201f00f020401fc030918200501019d32900401830e050134ab0104019d339002080b050133842b06070705115d0a09013592051a40050501349001026f33a302020187338d02027131e601bd0302713296018d022c0500,434) else (if page<28 then (0x18001034004020202020c03012f33a7019602640102030902330b0201b532ee020406020606640806310c0331f201d42801020c0c24050b0a0101e32d31bb647c1f0938200f110f080e0a0f0101f831ce184f040333fb0104019d32e0020433c63730070905010180010340080803012d34a0090e0920070c02340608290a0e0202eb019c32af080655070702018834a21709204838090106310b003299170d6304012d2d2e31d902d10e340e28510a0101f00f0302043806015b01872f31f5080187043c29071206310d015b33b301866a070806042f33b301866a090501031e090201f00f03021c0502019101020b0109060301f00f020501f106080306050301f00f05030401ff0302041820060101f00f062204022c5b2d5b2d30d14c061801e710080920182f11171913011b01db762b4f0f030621170a0101811e213f040201ff060a030401ff05040718081107012f86028a019f08191f2009080230e201a404183f0504018041023c0404048931e1045c20030607020180403f03020408070132e15201ff21200136103a09022d33ab0801f0010608210f0a07300c00018001010e024003013c0101100103020838030110010302200202081820030101f00c03211d050133ac01801103013001023e021003010c010140010302080803013e0102301002020e022f03003390010232d301024332d102024332cf0180030132bf0e28200a18592e0800,526) else (0x10d180613050401070a1004520d02070f0227030204010707220b030a3503020505121908030a350307170b0e470a0901712fb203957c040201b430a302f520601c04360800018001014201014001010a010101a5010240010204080201060101404002027801033808020204010201c1370721200104070103d3010302e7010402e2010402de010402d7010402d378040333050002f7010402f2010402ee010402eb010402e7010402e304030181040103ad041d03040232e129255e019e0c0234021c010207040433100536d703041e0405038c0309191d0201090801452d99067a0605012e35ab027c040835aa4041071e1d060559015a33c609374107090f081b02010405321100018001012fa002ba3505050e096f080102d22fa002b00a35030205170e610b0133b51a40030110023e03011004020202023c0301100802020206020204043803015b01b530a402c90318020320070c023320280f0110200202021e0202041c0202081820030101ea01807f0603081f07014040020201b532eb030c080603204906310b023392023b03033398370203103010030101800103400103018701e332bb0e161a020e080134b96a01060305070103280d310c00,449))))) else (if page<34 then (if page<31 then (if page<30 then (0x40010208010278060203012d2e2d34a22020410741090235ad027c07113006022d34b96a01060807042e090234a20f0107294128070335ad027c030533af01847802040e30070632fb02b00a0b2d023c07080401f801020421050334a21007294116060431f302b0020c0e0a1e020337070f12200e022d33a901f803062f33a90192026407210f11090234a20f0e23410721070401883488184041071110080434a5146a07130e17070334b96a070f120f0809080201805f100c04032d012e595b33c90204067207140409170510045c33c6170a1f4110171b09052d5934d202116b0708161a0a062e01875b33c9027c0712060917030201030137110004b1010133b601023388010232cb01024332c902024332c701800301019d329b077904017132c30408780501338a010433b404080276050101b430bd02ca3b030271070101c0380601050c70070132f91b1e0a071063070101c0380601051c060231b601c3390212050301c0380711040301c03e020601f80601050c050301c80f2c060107070310600a0131b601c03828015f060131b601cf290625050230cf02b32c030401cf290724040233842b060e0505032a07070703021107020f331707065d060101b12a070e03100e52080101c0380601052b060201a33e01070710060301cb380601170712070201b718290601210f070201cb38071707050d070201c038072e0205022e213e0801b603070215190604020201090107080805090151180171329b4b35040101f806011130050101f8060121040201f807020401fe01111020050101c10a3503071707590a360a00,592) else (0x34a302040602066a0e021817050103380f0003af01023808020206020180030140010308047c030102a311030d2001070772090140010308100202040c700301029c07050c30010707056d0a0140010308010302200202041c02021010600301048731ef400e5c0501200107070907080302550a010711101705050710010d0c4f0c0101b72d33e810560503060240030108010302103003012d01b431f70187086919062a0901018834a20f0130422707022d35a302062f34bd02640106081908023484018e0140161a050a12090201f801061110050201f80711010f05025b32cf01f807110e02210801080103022002021010020201ff050c070a050201f80711100120060101e2349e36110b1f060134ad018001850e2a05022d33a50601f8010608131d090234a21729410711060433d801857a0809050434b96a070f040501990707080210060301885b32cf018078180e0217090234ad01807e1514050335ad01930a0a1605023485018006731e0c14070201ff0809110e080a070103db31d0060c0d410d540802400103083802025b2d31d902c9177404082b09023e0208030134e8437e06040501fe0105090a29060201fe010e0a0920060235aa2020500a0c1d07080136d70102041e1d060301895b33c6404107190a021602050c0104010201fe01020c0a2906032d5b34a0202041070809010f1a030d0235901b027c0e01072c080436d701061e1d020104370900,532)) else (if page<32 then (0x2d338501800301019d329002080b1161070101807c020141050132c62031030101807c03030301807e020401fc020121040201807f06081320060135af027a0212060a0219070a013383010431e62b0180030233ac01043381067a060401019d329b08016c02053a08000180010171329b0e2f4005013c010135aa08385632050108100202020e30030108200202021e200301404002023808020101800206030104390200018834bb031c11080710061307073a0d0135af7c07030e050201f80703020c30060132fe20044d07142d07015b32d101f807050c070722090130d002b1183907410721080201f80703021c050201f807061b040230fd02b11809063141070f090334a50406020604660e0206120b0201f80705030401ff03020c040301ff060b030302b1184041070f060433ab018e6a070703050210090201f807050d040332fa01f807080a050301d201ff050c010f060201ff030e030d05025b32cf7a027c07110e02200a0101f807050c111f060101f807030e131d060101f807140418050201990707080111060301f807140d0f1106015b2d33e0450183030507032d33ab01ff03020330070234a20f0e03204128070301b533a97c0183040501fb04111004030199070f02020e0603018834a7126a07070e0c17090201ff0503091105030199070f0207090116080201ff1404180809060101a001fa0206010302080404080414080e0133cb040e094e130606021125040c012d018834a3027c0708090a06090e030303381000,559) else (if page<33 then (0x34ad019d02401f15060201fe01090b2d050101fe01050418050201fe010c15040201fe01050c040301fe0109030401ff05040810050201fe0114030334ad018001880b0d2006010601f80106120504010608090109061a080101fe0111150219060101fe01020f130c113e0800019c309201c03e010182060101800101308601c736144e050104023e0301380101020e3003015b31d902c91771030c2d080132df02ce0183030e2b06011010200301404002023c040201018001034002023d04002f33ff0184067203030e080201fc030306083006012d5b5b2d31ab01f0010e070203152030071825110101fc03030618050201fc0309030401ff0306081020060101fc01020918011f070134af018001910f0719060101fc03090310050301fc0318041411060136d701020702191d023c0900348301012f850102432eac049003010180010132cf301076040133920271030132ff10086e040132ff102003022eef02ea40105605017132c650030131b001d9070907030c03074c0a017c0402027e010302024003013001012f02bb2eef02eb018025060104010302202003013c01023e0204030101fe0102071820060201fe011110031d030701040202012f33ff018406720311111f0902015a30fd02c90f0809204110171b02013b0f00338901022d338701803a0400,492) else (0x2f33ab01f8070a05021017090134ad01800184010b100716080101ff03150c14050135af018912140c050101f708061b070806010b030c040b081810123f0403410d00048a0101338301022d33810202019d329102022f2ff4038b018004012eac038b057b040101c03f020601df200302040870070131fb146c0301030306082b0306070301c03f030204180602030306082b030717080201c03f030e040302a4070f1019070a0703030603052b09060401c03f05030501ff030204040402a4161019070208070306051c170a0710070201fd16290502110960080133cb080202030306082b031e070802018a019a161019070a1502590a0130f301f9261907050501991629050202180f510901019c2f8502cb30140c0718034e0a015d01c0110529090810164a0a0131ad01d009010707030618090232ec490e1011050231d20201be02201f070a48090130a202d30803061801030b0a470b0101ff030204083006013291552b030101ff03020418050201ff03020c040301ff0306030401ff05040810204007000180010132e15201f80711031c12780901019d31d8112b060e0511080204872eea03c50e0402338b010510060920220c0602048732af080654050102043c030103f001020404380301040c02020808300301048732af09052111220701028d173085028b33210601041c020208180202101020030140400202023e023f0400592dd90180030101fe01050408303e0700,537)))) else (if page<36 then (if page<35 then (0x70010310100202100802027c01031c01030c0408030101800206030110100202100c020218010308080202180103080103040404030101d127020301e0100804030501200103100103080202450400070708120f1907051d430a01018060100c030306070101d709100108050301d70a0f08010605070101e01008070302440700038a0180020140027e03014004020202027c030140080202020678030140100202020e0202040c0202080870030140200202021e0202041c02020818020210106003010e01cf2101050405050401460b012d018834a5047740060135b2185f04040202023c0301020602020404380301020e0202040c0202080802022d33a901ff03020330070135af7c070e040235af7c0c092a050101ff03050c24050135ab027b200402021e0202041c020208180202101020030135af7c0d1704020389030b0602040a070201fc0311030401ff040d07091b060101fc030c0c0a1a06012f2d32fc0185730711070301f807050c1017410700,373) else (0x8040c03010818020232b601f00f0504012607031b03d1190303101002021001030808080301200103100206030120010310040202020204030130891b5101f94050200503490a0033d2010233a701022f33a5018003012e32f306122a6f06012e32f3063c1e510601050304030e1f030e40090132f91b213f040232f91b322e04020e22351b30050101f0080703040602060103021c070107050508060524400802070309050304291828180a0101e0180703020c060131fe01e0030d50012610090901018a308d02d0072a10050a0306013b0c0233fc054039040301e0100f0302044807000180010110010208010202200201200102080102021002016020020270010310100202100802027e0208030101800103200103100404030110100202100e020218010308080202180103080103020602030101e010080601470600018060100e010504460800018001012d31f102bc0324293b2408011001020801020420020120010208010204100201602008450400,374)) else (if page<37 then (0x1e00b060b0309294f08012d31cf01db150c061d1c080231fa0201de100216270c0802120f0c032d0304084509012d31cf4001a01c0606181c440a0101e0100c03033e060231fa0201de10021606030201de10020d050401e0100c0309050301e0100f030501e01c020601f00c03030638060201e7090c03041c21070202af0c0a0c03091f1940090101e0100f09393f06010f0c031d100f05053b0901181b03d12e040101f00c03091805011802ec019a14040101e01c0303060806012d33ba100183040233fa010433cd027e024c050001800101181b02d1018d2205012001012001020401020210020160200403010180700c03040160200202700103101002020c020203010180700e030201807c02014b050001f00c03030201f00e020301fc020101814a0500018001012d35a81003022f34bd0273040308080202038c07080120050110010308021e030110010308041c030101f708060a040201f807030f06180601308a01d92c1a2005021010020231d101fb0735095706032f34b4320303180802022eea1c01b27c73222c0208025b34d002045b34ce1f03035b34e6070110050120010308020e030101e2349e361c0d050120040c490400,445) else (if page<38 then (0x600103021e020210100202700103100103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e01050478070101e0100e01053c060201e0100e0109050301e0100f030501e01e020601f00e01050438060201ed0a080504350340080102b5010a01b20d0f17180703020d090201f00e0105410239070101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e030120010310010304087803012001031001030440020208384003012e52020201ad4f032e04010c042003011001030408180301600103101002021c0410030120010304020e030120010304080803012d31cd01e010143c1d200802600103041c020210100202700103100103040c040301200103100202020180600304180a0701024d0a00181b02d101ae040133fa010233d101022d33cf018003012d31cf01e0100c06060301e0100c030306784c0800,350) else (0x388040311100501359c01022d34f102023499018502022f33ce180801830502349e01042f33f302042f33f1027e04022f319702b10d010205020702070f43300e0201e134e40f03025b34ef02035b34ed020331d902e015027a0503358f3902035d33e70180030434c44d330604025407000180010130b71b02d12e5b050230b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133f83e2f0302602002021001031b03d109101005010180010320020e0301181b03d11d0402018001032004020202020c030101800103200802020206020204040851040001f00f03020418060130f0018048180718030e08010180601f0302040850080003af0102101002021e01030e020180030120010310047c0301200103100103020878030120010310010302404003010e022003011001030208180301600103101002021e0210030120010302040c03012001030208084f0400,353))))))) else (if page<58 then (if page<48 then (if page<43 then (if page<41 then (if page<40 then (0x18001032004020202020403015b34ce1807015906002d2ec5018003012f8602b277103905012e2360030201f807030e040233d701800806571f020802100a012f2ec1047c045806000180010106022003011c01d201f906051d06011c0101080103021010030134ad01807e06010b0d070201f8071101060a06011801021e020803010401011e0102180802020602570300349c01022d33f302022d33f101800301018933e1731d040101e233eb69030201e233e638030301e2348618361c050101e333cf0180060814060101f806011110050132f37c150a0b050135b20e573207010356080035cd0186020101800101080102042002011e01011010020135aa0838560a0c06011801021c04080301060101018219d60209018219d52002085806021e09021c01021808020204010233c80187020d0f0304070102550200349e01022d33f502022d33f301800301180708042907030e34090118070804111f030f3309012d33e808612405017804030b0103120701039c0105039801050394010503910105038d04031110540600,399) else (0x60200202021e025f040001fe01050408105e07000180010104021e030104080202020618030104100202020e02020808100301602002022d31ff01e01c030903140803041c0403011c03eb0202018001032002025d040032e102c9087f061806011257130d17050135af7c06030301fc03030e10050135af7c150f5c05002d34ee02012f8503f00201018001012f33f1027904012eef039060030130a302da40084e05012f33ce20403e05017c04020202022003011801011c01021e020403011e01021c04020202025b0300022d5a34c704022d349d02022d349b02022d34990180030135ee5639030101d001fc020401807c02012105012f35831e621e0501358f20190301022d3589187405022e35a2670d0c05012f349502042f3493067a040234f0066713065a06000180010108021e03010804020202021c030108100202020e0202040c1003016020020234817a02032f34b40204308a01e0180d1a0503081808030101800103200206590400,368)) else (if page<42 then (0x8380202103040030120031f0204063207012a01b607090f05061f090f260b012d2d338401f80712302412200a0102021c030135ab027b030332c23702b0020a18021e0239080b02020602020404180301020e0202040c02020808100301048931e1043d0403028e33ac04402d150a6108001c03ea020134c001022d349702022d349502025b33e902025b33e70202338f01025b30fc02eb030234af01035d33d4130180040101e01f030204087007015b33e607011069060101e01f03020438060201e01f0206030105080b03020c080301e01f0306040401e01f05030501ff030204083006021404060b070809184009010191019c0c130903080c051f3d0b0101e01f06030835060201e01f03060833060301e00f1009010832023b090134c201035d33e74d33040101e01f0903082d0f31080101a91f060b141c03112c090146019a1f07020902131a05112a0c01030905030403261808021b6b1801ce12070302130326070c0305050731061128070134c20103090a5a2604011b6b01e01f05043813131a0a0130fc02d30e0a6818060134c201035d33e76d030234c45a1313040132eb0e3249040301ff0302040810060134c45a1b0b040135a90f0829490602060a090134e806045a1c0402046009000180010102041c0301040418030102100202040c02020808105f0400,495) else (0x5b2d32ab01ff101117094704070b0101e433e25229040203ac31d90e720e05022f35aa020434b971040b040234a9080672060206046609000180010132aa2001c01c030a130318090108010245339501fc06021c2040070902041002010e0101048931c5080854080c07012d31ab01f00f0a0631331009020801020c040803010601016f19e802077119e7086806020e07020c010208080202040402010201015b32b301f0153b37100301650a005935c1020134e801021734c102022d34bf02022d34bd018003012d34b640310a0e060103860d01020b0501339e427d06040135e601022d35bd02022d35bb02023384018502022f34bd02042f34bb027e04022f34b0084043050231d90180120302028f348502032f34b90140310e060303a6010403a20104039f0104039b010403970104039301042f34b9780304080402720804026408000386010202ea0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c02020808700301023e0202043c40610400,390))) else (if page<45 then (if page<44 then (0x7132a30241040132ff10083e040133e320020133dc0c1b030110010108010104b431f014070401040101026b02005935b702012d34e702022d34e502022d34e30180030134ab0e720e040134ab0e72030334b10107018934af0801400504018932a901f80a0408122f3106080b01358a010434e101042f34df02042f34dd020434b3067a03025d34b701202039060234b108012057050334a9080672040434b10801710602066a08000180010108020e03010804020202020c03012d35aa02032f34bd026b04030808080301100206030110040202020204030101e433d70b521a0f0602038c070107016906006f2ee50202592ee3018068040001b733d4018c03010180010106021003010c01015b33d90180030234a9080672080906012d31ab01f00f090731311009020801020e020803010401010e01020808020206026703005935bb02012d01b634e103015e01f632eb030101e333d4018d030134e601022d34bf02022d34bd02022d34bb018003015b34b207012063060134ab0e6f060f660600,388) else (0x432fc9018003015b2fab067a0674060035db010135d9010135ad010134ff01015b34d6020101e301025b01022d01020234d4020133fc01010180010103dd2ed80391460401358f01025d34b420030108010104010102730200018735af020101e134d50201358d01022d358b02022d35890180030102983f0402142404081e09012f358301800302358501042f3583067a04022d34ba40310402338101fc0608064f210406720a000180010102020c0301020602020404020235b07a06020871060034e301022d34e102022d34df02025b34b302025b34b1018003015b34b9014039050101e331aa2501f80a04081260090232eb0e1220490806012d018832a501fc0c020d0920400a0b0201b732eb404906027007000180010102040c0301040408030101e32d33ba02402e0602020e026f04000180010104020e030104080202020608030101e32d31ff01bb41030a220802040c0403011002026d04003481010133d30101019d32e6020132d001012f34b0018803010180010133d010205e6b0500,387)) else (if page<46 then (0x35ad01022d35ab01807e04000180010101fc0201413b027d070035af01022d35ad018003012d33ad01fc0c092f060233af01fc0d1720050233af01fc0d261140060133af01fc0d0244050201fc03090f092f31070133af01fc0d12251f210701338702a40d261f131f070109090d031f1f031e080133af70018c0d0210252f110901029c0312131c041f0704338f029c0d262d07030e0c090135ab0d12251c0303140a090135ab0104453593027e027c06000384010202ec010202cf010202020180030102206003010240400301018119d60205018319d504027c0406017c01030202027b040001fc020121600501181b02ff52040101fc020141040201fc03020401fe012120407a0600018001012d5b3286029d1633170d12080a010202047904001735990202358701022d35850202018934a90180030134ab067a030134ab060e6c040133b201f80d1b20400601338701f80d12482106013585010431d90e57030230f912073c15050231d049170d1b050134ff0d12291807050d0f780a000180010132c401b11e01c017181011010e0a0202060277040001ad01bc040803040313130703760c000180010134fe023e030234fe10304c04012f3583067508050104020603015b2d31f702c331251a0702040102023e3c020402040701080202750400,485) else (if page<47 then (0x30a201b101dc1d040401af121f03052f8501bb019f2404062f8501bb01c0031d050502bc09100f1910060433ab04060e040519010809100f03070d0803041907090f0803028809100f191306041103110408070306030c0a03018d0401a229040d1004080402ca3f0703071001030b0903308d02d70a201005050a01b60a20030d050a080302e120070907080907020f0504010f08071b08080806080d0212200601060b0603011e19071305045602eb0e010910060411190e07030601090804029f1e170b180601020708060b0205170303010d040101870900359a010103ac318b65030101e0100807040201e0100e030301f008060141050101c0300807040201c0300e030301c038020401f0080601210501038215020101c0201807040201c0201e030301c038020401e018060111050133da01023f050507100109040c09011c110803062d34da110107070907041e190703060e010b080102f9080703020c08070202df100e01050406070202bb2019080706030a080101c020100f040201c0201e030301c030020401e0100e0109050131be0102039f0103039b01030397010303930103038f0103038b0804030101c020100f040201c02018030301c030020401e01008070301860600018001012c35aa0841170d1201810800308101800180030001807f0200,491) else (0xc0804030c0a1507030a01b60d040f0a10050a0902510291100f30050301cb26120601071007080302ca4603071103030808021a1e010501030507022d01e332be070718022f17010a0b0138010201c038060105230602202002021801023001031010020201cb38060117070a07020801023e01031e01030e020803010e2306070b05020191010b018d01a63003070907030c03070b0101c0201003041c140c0309040f07030289083007080505070104010101c80304181c050801cb1e1a06011707070809022d6001900e0107210f0a100f07030d013e0102221ab60203221ab50203202002021e0102300103101002020e01022d1ac602042f1ac5040c0402380103180103080802020602020101b7010901a70802040c040b07032d2f2d31ff01e010060501b70a030b02080741080201e10f08072005037501a8070708021007050106120f28050402bd10080719050401910e0121160a06042d32fb01c030080706032601ca0f071008071b05210a0208020e0208071907031e0a0201c0310e051c05022202af11010f3f06035b32af01b7072317060402c9310e09040401b338060111060707030703021a040803020c0e021e1a070502d7021e0218050211080201e11707050c050201e010090638090101870800,473))))) else (if page<53 then (if page<50 then (if page<49 then (0x1c0300807051d060102ba1509011127060201b001c3320304010c12200a18060201c0350901050c0718080101c007191e010513070101f0010707050b060209130903110c18070301b718020501c00f12030401cb0137060117060301c2090533060107010f0903339417020503050602ed0107070404121e0201070205090709025c01c2271a060117010609020a0707050704060204172403011206016f01c1070304080208180a06011f110e0130010220200202100102380103180802023e01031e0103060210030101b7182903060711010f1a0601051c090201b001c33c03044902b304022d0e060301b001c03f0509050301f9070f02101a06010707130b02029e152c06010e040f0802010c15270e0a06037f01a8150901191e010909020609060b1e0106030f090101b201bf1029040401c0200205019f221f0305019f241d030507050a2111180705080202a937040c0c0703020d09010c010101c80718012105050185019f0718041e18070401cf18111217070707020185019f071822180705020b0a011b01830401ca22040807040401ec0405030338070202aa0e330707011e070232c503020c102f060301c0013703042eea1b01bb0196193106042fd81b4f01fc01020903090c200c07180e0202ac03300f0915060202bc09100f191006036001900f09182006056001900f091f19030d08030f05041f1907090f080201c31a0a17010e0602043401ac0c0404071910030c0b022d02dc0703170505038907030707030601030b0a01870c00,564) else (0x7060b300805042d34a107111020010707031e0b0101c030080705050201c0300f030401f0080703021c0601182703020408070504180a013209080304030a0410090131df0907090f032d070301a201b20e310e030d070301c038020407061b20180504029c3f030e1007060301d72404030302e9411f0301030e070101c020180705050201c0201f030401e0180703020c06010201de020e0f05310702030d0f0d04080716080201e01807060b0501019101ac142803050f070201e71803022b0806022c040803040903030603090b0101c0010601020b01091820070501c31d100f040302ec01070291040c040b050301d6070d130a150a0306090101c020100f05050201c0201f030401c030020501e0100f030204060101a701073011031c070201e0010f0f05140717080201880b00018419d40201018419d3020110100202180103080802021e01032419d202052419d1041c04030e010306024003015501d6010709090f070301e0100807053d060102aa110601210f30070101cf10190601052b070102af05090121172807012d32fb01df030501c31c11080722060120010201e0100f051d05023010020238010308080202221ab60203221ab502033e01030e010306022003012d32f901df1904042d34ad0806011e110807031f01870c00,484)) else (if page<51 then (0x70c02ab08010526040a0406180c0202ca0711101703011d01090a032d02df041a01030608080202b329030d11010207050304018a0c0010100202180103080840030108023e03012001031001030804020202023c030120200202380820030140010308021e03014001030804020202021c03011030020220100202380810030140020e03014004020202020c030108380202202002022001030818020230010310100202300103100808030101c02010080705014001032001031002060301400103200402020202040189040002b00f0504010f080741090102b201060401d10b100f050301cf1103100c05030198070812040501e0100807040301e70c0804040301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e30070131f002be18020807110703061b0f030e0f060202a501075001a807111028060307140d20080503018801b608023001070721090101a708120807031f1f080101c0380204060b10030503110d280404061b0f1907031e01880800,397) else (if page<52 then (0x2b5010602b0300c030918060101c007191c0311060101c0201c03040d2c040807030603030e0a0101c020020501c11f1c0309050201c0201f030401c03c020501e01c03030608060101c020010f010e05070101c007190718050301c020100f040301e0070907080302018c080033e10101019d32c6020101fc0201700401600101400101300101240101220101019f1e2a030301bd03271814050101bb05201f12050110010101e0071701060e060101e01e01090b050101c0201f09090501080101019f1031030401c020020401af1819100f05020807030607030506080104010102018b020002bb0729070927060113029d0e0107021807052d01f00f0901170313080313029d0e0107021b040f0a260b0102b329040f04022101fc01020903070e200e240b0102ba2902080b050202c7010502c2010502bf010502ba010502b7010502b3300c0222050102bb010602ac0730030402ba29070908050201e130be02e81108071f070107062a110807060301cd022e02080205031c090101b001c0201e0111060101051923040c020c0105040c0c0102bd011e1904040289180705140717070202c91f19070314060202c93008070512060201e92018030407060201e9201807050208070102b32907092007018a0700,472) else (0x1c020100e01018f060001b001e01e030501e0100e01050438070102b20e33030502c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060101c0201e030401bd0a160a170109070201c0201f030401c03e020501e01e0105040806010183019f0d1e161e01090404018e0b00101002021c01030c0440030120010310023e03012001031001030408020202063803014001021001020420020101c00b10081c05010818020110300202201002023c0410030101c020100f040140010320010302b13c060510050304020e0301400802020206080301043c020220200202201c020230100202300103100103040c04030101a11f3c030201c0201c030201c030020301e010020301e7090c030401400103200103100202030102bf040913040d1205050301018d0c0001e0100c03030638070102a50705071d100c0321090102c5010602c0010602bd010602b8300c030918018c0700,362)))) else (if page<55 then (if page<54 then (0x10101003010f05040720030204180f0a0140010320020e0301400103200402021c0308042905031c030809081c030c080101d70907110f0a10050a090132af010340010320080202020602020404020202ed030309010303070201c02019060208060102b32c011d010c060201cf2d020401e00f0d030a050201ef010531eb2d0f090706020191080001e0100f03023c060101e0100f0306050201e0100f05040301e01f020501f00f03020438060101c0300f03021c060101c0300f0306050201c0300f05040301c03f020501f00f0302041806012c02be32f91b3711060101c0201f03020c060101c0201f09040201c03f020501e01f0302040806011c0103071101020408031c0407110303010306090102d820020501a018281008070603019009001e01030e0240030120010310010302043c03012008380301400102100102022002010818020120200202201010030140010320010302040c0301200802020404080301023e020220200202201e020230010310100202300103100e02018f0400,388) else (0x19f1841030311030429040402ad01064001a01828040401c020020401b7181118040302a00f290a0204100808031f110807050407060801040101221a02010306120703030a0102019302002d31b7020102a407110701470601040308040c0444070102be010502bb010502b6010502b3010502af010502ab18040242050102b7071801103706012d32fa01a907070a0e0220090202b007070a0707041e08020b02a50703040810070402b70302020a0e11112609012e308d02c91f19050330bb02c91f12070717070102a20d130b350d0601232001de01051a06040216200c0c0101f903090208040c0429100b0b0102af1801103007019207002f856b01e00f1005044708011b02cc020c20050210010301f00f0302031040070120010310023e03012001031004020202023c03012001031008020202060202040438030101ff060a203005012020020232fd0103301020030101f0030c091b1d1f070140010310021e03014001031004020201f0030c091f19031c08014001031008020202060202040418030102b10d020820191707012e31c1400302103002022f85038a02032020020220101001910400,430)) else (if page<56 then (0x2b1010602ad010602a81804031130060102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e10060160019c03091f19060501bb14110f0d0309070101c020020501cf111c030306060101c0201807030201940700358d01015b34b6020101e301025b34b402012d029133d9030101fc020168040160010133df57020148010144010142010133ce0f012036050101fe014127040102b80429030302a103180920042507012e010202a9112b082405012001010103030503092a0403081c0b0102c72d0f1b040101020c090329040f0802029e1533030303040f020130060302c7022b060e160601040e430302029030e03b0f02b301201110150a0101b718301104027301c00c32010b0613080102a4182d14040202a5043c0513110601029d01020c07020130080331eb2e1703020a380205070a0607020c360204080c040d0801019f1e231f04024001a01e221e050302b32903040911060301030b1023040b0f080302df0d0809010c06010f090304111206080c070a02019f1c020503120a25040402a51c241c04031001d00b0809050302a9172a030502a02129030502bd38050f08030a070108010101c00f110f100601930700,451) else (if page<57 then (0x40010308100202040c1003012020020233b50103200103081802023e02080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806010197060002ba010602b7010602b2010602af010602aa010602a718020507030e0a06011130080101050418060111082809014201b607031e1a060111090201c0380601050c06020807080105260601050903100c0102b3042806010e03010f090102a705090107060201112008080c0101050c0d23050501c0201e010504060102cb2817030618030703221a02010306120102040301960c0060010108010204400201103002012801012401011e01011001013801023c0408030140010304020603013c0102380802020404020102c841020302dd010402d9010402d4010402d1010402cd010402c83804030202c83306030305014001030802020301524201bd030e3111100101950a0002bc010602b9010602b4180403113001940700,360) else (0x1b001c01b21040201b001c0201c03050120200202201e02022d01fc030903350c0309070a0201fc030a5204033c01031c0402023c01031c0103020202030101c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c02011130060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d020109180701221d030608110203019a0900180840030120010308023e030120010308043c03013499010320010308100202020e0202040c020234c601050b30050140010208200201021e02011010020131ef40020208380202202002022018020233ab101008040140010320020603014001032004040199040001e0180703023c060101e0180711040201e01f020501f80703020c30060102b93807030e10060101c0201f030204019807002001020801020240020110300201380820030140010308041c01970400,337)))))) else (if page<68 then (if page<63 then (if page<60 then (if page<59 then (0x3e022003010390010202041c0301400103020818030140010302100202080810030133ab02130d040120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe0105040830060101e31c0504080f21070101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e070001fc03120a4405011c0440030120010304023e0301200103040838030120010304100202020e020208083003014001020420020101fc0303061f191f070103901e020101fc03090f1028060210100201202004030103ac0102200202019d040001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a8010602a53c03030e1006012eae03ad02019c040020010201fc03111104020401020240020110010202af1c020930050101fe01180c1d230601400102040102022002010818020101b90719071906060120200202201c02023e01031e0204019b0400,367) else (0x3c0102380802020404020102cd010402c8010402c5010402c1010402bd010402b8380403040140010308020201a5040002bc010602b8010602b5010602b1010602ad010602a80804032120060102b0030c090304190c18090102cc010602bc0c041904060e070102b00c030504030c10190c0a01010e09181801070106050a0101c0300807030201a4070002be32f952030120023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c020208083003012f8502ea0203202020030140021e03014004020202021c030140100202020e0202040c020208081001a1040001e01f03020408300701018b01c31c2003060602018b01c03f0302040602018b01c03f060318060101c0011f1f05050401c03f02060703021c04070411101703020408100901040708012805072d34a604211703020408070901a00c001e0240030120010302043c0301200103020838030120010302100202040c0202080830030101e01108060504290701202020019f0400,382)) else (if page<61 then (0x300808030101f00f062204030c03050718041907080101f00f0302073606027d19d202037f19d10203400103100206030101f00f0302053a06027d19d202037f19d1020340010310040401a9040001f0080703023c060101f00807031e050201f0080705040301f00f020501f80703021c20060101c0300f03020401a807001001020801020240020120200201380810030140010308040c0301400102100102300802020208020130100202300e02023801030808020231990103380103080602030101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a609050a1e0320070102ba0e0118061a09070102a3030e102005040711101b050807070201c0300803040301a607005001010801020440020101fb0411071824060120010201f00c032004011801011401010e010102b00d23100c0501400102380102040802010c1ad802020c1ad70401a50400,350) else (if page<62 then (0x3c010237199202053919910208360502301002020c0402010201ad020001f00c030938050101fc03090731050101f00c020401f9030321040201f00f020401fc03091820050102a1030a0334100601339001026f32a3020202d90804020e0226070233b20103019d32970c0201ac05002d34aa02032d34a81003022d34b00203080802025b34aa0f030334aa070803035b34b2020402be010502ab01070140050110010308023e03014519d202034719d1020310010308043c03012d2f2d31cf01f80706032d32ab01f8010621060201ff03020c102f06012d34ba02032d34b802031001030801032f34b1020502be010502b70801200402021e0202041c020201f8070315040301ff03020c0718060202c007100c20050101f00708062a05020c03050403150c031809012e30c1028a02091f0f11080133b301024001020810020102b007030202083207022d32ab01f8030421060301f807140d200f0601020e02016f31e04003020838020232fd01036f329002033010020233ab07090801a90500,387) else (0x4004020202020c030102060801b1040001f00f030204050201f00f060338050101f1060805040137070101f00f03021c050201f00f061b040201f00f0306040301f00f05030401ff03020404035b32b301f001020c060502a901020b01070218080201f00f0505172006010c060a1103050201ff05040118021d070101f00f0302071c060201f00f0a1701061901b00800441a940202441a9302020e024003013c01011001030208380301100103022002020818200301300102551a820204571a814003033e021003010c01014001030208020201fe0105010833070808013e0102301002020e0201af030001f00e010938050101f00e0121040201f00f020401fe010918200501019d3290040f04016f32c30c030101c03e0105040801ae07006f32d202016f32d002010c044003013e0101100103040838030101fc030903152f060101fc03090310062e07015001fc03212d050101f00f03061823060110010304200202081820030101f00e011e04014001023001020410020101fc030315290f06010e01ad0200,394)))) else (if page<65 then (if page<64 then (0x4e0201fa0201040d2b050201ba0b003c0101020e300301021e02021010200301380802010401b9020001f80703020c30060101f80703021c050201f807061b04022d2f2d31cf01f80711070301f80705030401ff03020c10050201f80711030d20060101f90605130a1f060101f80711070c1d060101f80703022b050201f80714041811060101fb04031e170901b80700060240030101f80304030e31060108010302103003010801030220020210102003010304030b03270a0701083802023e0208030101fe0105011b20060202040b10061a060201fe01051c07190707014001030204040301400102080202012d32ab01f807111020070201ff11030e0e110101b7080003b1010101f806011130050101f8060121040201f807020401fe0111102001b606004201014001010a01014001020408020106010138080202040401b3030010023e03011004020202023c03011008020202060202040438030110200202021e0202041c0202081820030132cd0103103010030140020e01b10400,385) else (0x404380301020e0202040c0202080830030101fc03040e2a0501021e0202041c020208180202101020030101f50a11050b15060101dd041e0504080d01c10800038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c0202081802021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a080101fe0114141901be060004023e0301380101020e300301021e2003013c04020140020201bd040001fc0303060830060101fc03030e0729060101fc03030618050201fc0309030401ff0306081020060101fc031216040201fc0303190c19060101fc03090310141101bc08002f850102432eac03900301020240030130010102f001020401030220020201fc03110b0620060102f520080e04013c01023e02040301040201bb0300018501056d01fc03030301fc0201212001ba0600,397)) else (if page<66 then (0x80808030120010310020603012001031004020202020401c9040001f0080703021c060101d00d0502080514070101e0180703020c060101e0100f03020401c807001001020801020220020101ed120603071806012001020801020210020110100202100802021e01030e02080301200103100404030110100202100e020218010308080202180103080103020602030101e01008060101c706001001020801020420020120010208010204100201181b02d129040201d31008080c050110100202100802021c01030c0408030101e00711030201e01008070401200103100206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c504007e01e0100c030306070101e0100807030201c4070002023c030102063801c10400,317) else (if page<67 then (0x1e0210030120010302040c03012001030208080301021e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c04200301100103040818030101fc03030e0b140601101002021c0410030120010304020e03012001030408080301041c020210100202100103040c04030101f00f05040118060220010310020201cd0400181b02d12e040101f00c030918050102a4030a070c14060101e01c0303060801cc0700200101200102040102021002011010040301101002021c0402020c010302020201cb040034d301032d34aa1003022d34b20203080802022f34aa0708040302ab01070120050110010308021e030110010308041c03012d33ce20030210100202180810030120010308020e030120010308040c030102ec09200302081802021b02d11903031010020210080801c90400,323) else (0x8100202020e0202040c100301081808030120020603012004020202020403015b33ce18070101d9060001f807030e1005015201ff050c010f01d8070006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d7030001f80601111001d60600080102042002011e0101101002011801021c040803010601011c010218080202040402010201d5020002b4010502b0010502ac010502a9010502a5010502a00403111005012d33f302022d33f102025b33ef02035b33ed040201d405000390010210021e03011004020202021c030110080202020602020404180301101010030103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f030204050201f00f06031801d006000e02200301100103020818030110101001cf0400,320))))) else (if page<73 then (if page<70 then (if page<69 then (0xe020803010401010e010208080202060201e703005b34b6040301e60500080102041002010e01010801020c040803010601010c010208080202040402010201e50200018933d40f030134e601022d34bd02022d34bb02025b34b902032f34b1020402be010402ba010402b7010402b3010402af010402ab08040201e4050002021c0301020602020404180301020e0202040c020208081001e104001c02ea020101ff030204081001e0070002041c030102080202040418030102100202040c02020808100301021e0201df040001fe010504081001de070004021e0301020618030104100202020e100301041c04030120020201dd040001fc03030e1001dc060001e101022d33ec02012f8502f0020102022003011801011c01021e020403011e01021c040202020201db030008021e03010804020202021c01d90400,318) else (0x284010101ff010101fc010101f7028d020002900101028801010284010101ff010101fb0289020002020201fb040002020401f90400020404030102060201f7040004020603010404020108020201f5040034db010134ad010133ff010133d601015b01022d2e02022d33d402010801010401010201f302002d01b633d501f2040002020c03010206020204040801f1040002040c0301020802020404080301121ac60203121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed040034ba01013381010132d3010132960101019d31e6020131d001011001010801010401010201eb020034e901015b34b00901ea040008020e03010804020202020c0301080808030110020603011004020202020403015b34aa08030302a40701070101e9060006021003010c0101080801e70300,315)) else (if page<71 then (0x1eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101f1010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c028d0200,278) else (if page<72 then (0x1c6010101c2010101bd010101b9010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d0010101cc010101c8010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001da010101d5010101d1010101cd010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f002a90200,278) else (0x18f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a9010101a5010101a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101b1010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c902cf0200,280)))) else (if page<75 then (if page<74 then (0x18f0101018c010101870101018303990200019a010101910101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c01010197010101940101018f038d020001a8010101a4010101a00101019c0101019701010193038902000197010101930101018f0101018b01010187010101830381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b010101970101019402f90200,278) else (0x5c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501016101015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b020001980101019403990200,245)) else (if page<76 then (0x3303e902004f01014c01014701014301013f01013b03e102005101014e01014901014501014101013e03df02005301015001014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015301014b03d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015e01015901015601015203cb02006701016401016001015c01015701015303c902006901016601016201015e01015901015603c702006b01016801016401016003c50200,216) else (if page<77 then (0x2b32f902002b32f702002b2ff10200152df702001804e702003504ca02002f01012701012301011f01011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501013101012e03ef02004301013f01013c01013701013401012f03ed02004701014301014001013c01013703e90200,224) else (0x2b37ab0200379001002b36ff02002b36fd02002b36d302002b36d102002b36cf020036bd01002b36a50200018701015901012b01010236a302002b36a102002b35f902002b35f702002b35f502005f35f202005901012b35c902005901012b01015c0235c703002b359d02002b359b020002bb0101029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d1020001b301014301011533bb02001533a502002d33a30200,190)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank12616 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank12616).symm
def seedValue (i : Nat) : Nat := bankIn (if i<4970 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<4970, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank12616) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨846,0xd91e74049423008003d81c00d906082f81780b7050026410e07902c00c4050011,44,0x1f6642402bb0b1b11e229a89a7934e153c22383cd0b020c562b34557834e06944aec94712b824b04da43210703229a309861a854d0eec4d803b3911d0de81c202ca88790e2e4cf89a0132e17e43b3c38c0fdc⟩,
⟨846,0xce8092846010007b030417c0bc05b828013209203c8160062028,52,0x18a2dec3e310131478349013402a218c813841e28c5f18e62f045eb830c069c2fc861a8c2617ca4cb899f134024fc4ae893a92bc234e1bfc3ef072d24884da45f3801d0a981dd89b00767223a186038186f40e10165443c87161d9e1c607ee0717⟩,
⟨846,0x674049423008003d81820be05e02dc14009203c8160062028,80,0x16322f9037a8b2a1c961c7c73b0a6a14ce03c850804e1132e09804d78a45097831a06998d2f18062fb85a409bd0618102428f00bd0712016c11300de01200e081c400c900a0109c1a7001d17ce15303bb072d0ece447430c07de0e061bd037f87080b2a21e49761316265c4cf89a012b9251c4ae093a92bc1d9e1c607ee135d2334469c90f124426d24d8038b13512698190838b8b5c⟩,
⟨1356,0x36479d012588c038210007c03d81c20c105f02dc1500a004c8248062028,54,0x7db8f97218e2ba461e0ec41a660c3473a134818e620005ef8c4716044d3c7120f2f229a45307e99141226e45406d6030c1cc4398020f8bf2186e30985f2847826084c4098b037e267c4d007ee0718251c4ab0941127e25742064885100e19cc2e7c73992b8⟩,
⟨1357,0xce8092c23009802c00e0022005,5,0x5000b80c5c2139340⟩,
⟨1398,0x1b23d6482000f206803381680b0038,9,0x9b513e027644fc07db26ba49109b49360⟩,
⟨1560,0x1b23ce8092c3f81c108003d81d40e105f02f016e0a805002600f205801880a0040005,69,0xda098c1d9c2830b6018c82c745ba9014147844e413e8b7b0e262c782bb0a9e15482b800968af515d22ca86cf09af166a45b063410b60c56250c9a9043e06122ef847888f00812016c033022601c20e0802812ac24ea4af08fd1351269819085148b9f257003246bb830c0a9a113c213919a26d24d8099f1340221439cc8070718⟩,
⟨1823,0x5e010007f03c819c092019,2,0x56a045f⟩,
⟨4970,0x1b23ce8092c46021d08003a81c20c105f02f016e0a0049024410007902c0124042019,42,0x8080dac16bc28ac5810afb151e1c7c5bf8eca1a6634c85f7049a0a3c131820481b10f9a03400309328265c4a388cd048b221440385cf80c9003c33987398db4267c4d008a687de24884da49b0044f⟩,
⟨4971,0xd7b6b273a01b60cf06402300f607083401820be05b82c0140096048823810e05801c00dc032014,10,0x69909e60a3c0fb80d7839317be08986341340⟩,
⟨4972,0xd3707041b40d005d02c01500a004d824411e028,9,0x63a17622fbc5eb128224ea4af05cf92b8⟩,
⟨4971,0xd7b6b274dd9d00e084601ec0e106d03401820be05d02dc1600a8050026c12205801c00a0032014,11,0x4dac3a38bdc18d04db094712ac24ea4af05cf92b8⟩,
⟨4970,0x6c8f3a024b11804001ec0ea070830417c0bc05b82c01500a0049024410007902c00a0042019,41,0x576151e2b80096894315d236646cf136b15ea2ca88b6062b26a423c4478136a0fbc4ae08cd124426d24d803210a1a14524d7422780c9003c33986da133e268045346bb910a1ce640387678fdc⟩,
⟨2929,0x6eac46021d0c806302000fe07b03c41c20da06b02f81780ba05b82c0140092048823810e07c,13,0x100120201ef86d6074716e231a05f50d9e26504cb89560b7b⟩,
⟨4972,0x6c8f3a024b11804001ec0ea070830417c0bc05b82c01500a0049024410207902c0124050019,39,0x4d3c3158b1915d22dc45ad0b1f16fe3b286998d3217dc147820481b101a001849471266257249d495e119a26d24d80885100e173e4ae07678fdc089e032400f0ce61ce636d099f1340⟩,
⟨4973,0x37afb24d7b6b244521c6067032012c08e04381e40dc06803381680b004f01b8064028006,17,0x1500c0208982f001af20c223581f610df136a272823207a9233449102278ad5⟩,
⟨4974,0x37579d013f092c36c19007b03841980be05b82c010e08103c81c406c010,5,0xb1d16c00c1c3a38767⟩,
⟨4975,0x3820f606e03681a20be05e02e81700b7050026c12208f,12,0x19f4385873a0d0917ee2fb8956128225124ae45cf92b8⟩,
⟨1560,0xce808c02000f607503841820be05e02dc14009203c8160062028,82,0x28f0c2809424db41f3136f11ac0fb087209b5139411903d4936e16f62a3c38a0b1e15c004b44bb90b612862ba457a8d9b1b323678595136b166a45b0315935211e223c09b6136a0c3035dc8a692c9265c4aec9561275257849109a8934c0c84122c8070b9f25702868514935d2214007c064830c0a9a113c213854c16b83b3c38c0fdc0e2e00786730e731b680d388cd136926c01c5899f1340⟩,
⟨1356,0x674046010007b03841820be05e02dc14009203c8160062028,45,0xabc0aec1f6c58f8adf26ca4d485bf8b19269e4d388118d930c7a45448a7913e22682c0430c030c0a9a113c213854c262c4cd038b8ecf0e303f708cd124426d24d8038b0b5c145200786730e73069c36d099f1340⟩,
⟨1560,0xd9183a81000790350160092037,10,0x3d10912151e1f348a687de24884da49b0077f⟩,
⟨2869,0x37afb24d4ee74033c0f1070034417c0a004b023810007902d0160040005,14,0x852012f12ee26d429f05400a3c34cc5228585135e48785361352⟩,
⟨4970,0x36a1b230f804001e20ea06802c010007903501900b0037,15,0x44d47db0b7b15c82d083d107d615482a3c8a687de24884da49b0077f⟩,
⟨4970,0x6c8f3a0230114889433c10007883a81c00da06402f81780ba05b82c01500a004b023810e08003c81a80b405801b80a0040005,29,0xf890c742b9089f8d3518921f843b99126156a2ae49b50b3515ea2ca8536116c26a423c0478931626ba19083ef124426d24d803bf8618⟩,
⟨4970,0xd91e74046010007883a81c00da06082f81780ba05b82c01500a004d826412408e04001e40d405a02c00dc050020,34,0x52285891a66141473a04e114ce31cc6088bde26d44cb895d928e250449f895d135d243c4da49b013512698190800f0ce61b684cf89a00c26173e4ae07678fdc⟩,
⟨4971,0xd9269b43820e006d02dc140099049021c0c0048,7,0x23c09a90c1114d8299c9a8934c⟩,
⟨1560,0xd91e74046010007503801b40c105f02f01740b70540280136099049023810007903501680b003a01b80c4050011,19,0x30448a608f1269e18101a0034315d24da8198936b0c304d743210b9f25703b3c38c0fdc⟩,
⟨4970,0x6b2353614807883440f206702c0124022005,9,0x976214823344a101f1015c244802f09af⟩,
⟨4972,0xa401e40ca0580280124010005,3,0x7c00910910⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨4973,0x6eaf649ac7d2067f73a01fc0e084001ec0f1075038017c0bc05c02dc140099049022810e08103c81cc0b005001b80c404001b,32,0x7e214781e90d2e0b0617b436290e014781b0466b0c3416fe2dec53b8a7614981cdc5970b330e304ae494712b8239c48789b48be5184c30d45f9077f⟩,
⟨4970,0x1b23d4de9033fb9d00fe07042000f607883a81c00d105f02f01700b7050026412408a04382040f206a02d01600920370188080036011,23,0x26d4468012103e24da80f78912151e4db49b609af26ba47b49b4936026a2453448b805e003c36d099f1340⟩,
⟨4974,0x3757ac8d4d899c4602210cf06682000f407883681b20be05e02e814009b04b024811c07903a8124022005,18,0x73a0d2e20023a908701016202642cc5bb894216f6020c5a105d507884ca09971369⟩,
⟨4975,0x1babd646a6c3e0100078834016008103c81d00ca05802480e0010005,15,0x430c7dc8b7f12ec2c345a501ee0b841f4c0838122122047b49221369⟩,
⟨4976,0x5e00f20740338160092037,4,0xfb41ea4489077f⟩,
⟨4973,0xdd5ec9358fa40cfee7403f81c108003d81e20ea07002f81780b805b8280132092045021c10207903981600920370188080036011,3,0xd5c9b68a4c⟩,
⟨4975,0x1b23d646a6c4ce230110867833410007a03c41d40da06c834017c0bc05d02c014009b04b024811c08103c81c80d405802480dc022005,11,0x2a3c9b8136f26dc4c58922136926c01dfc8a6805e⟩,
⟨422,0x1b23d4de9033fb9d011807042000f607503801b40be05e02e81700b7050026c13209204081e40e006a02d01600920370188080036011,39,0xb3c3608033186806985bf8a7714ec0d5c5950a6c22d84dbc9b6936a265c1c6095c928e25044d748c6936926c04d445f28c26186a2fc85cf92b80f7c017800f0ce61b684cf89a00ae9⟩,
⟨4970,0xdd5ebdb4de1fc0e084001ec0f107503801b20be05e02e016e0b0050026411408704081e40d405802480dc022005,23,0x27284ec90e026e0335861a0a9716fe2dec9b60a7714ec0d5c9a90a6a269e4d3895c11ed24884da461a805e⟩,
⟨422,0xd91ea6f3fb9d011807042000f607503801b40be05e02e81700b7050026c13209204081e40e006a02d016009203a01b80c4036011,38,0x9b80a8f26dc4db05360a4c06580cc40d3080026d42ba4997071825724a3894111ed24884da49b0135114344d745f28c26186a2fc85cf92b80f7c453402f001e19cc36d099f1340⟩,
⟨4970,0xe005402040f207101d00c4050011,5,0x60414d40d001a18a73⟩,
⟨422,0x19d011804001ec0ea06082f81780b705002641240790350160062028,64,0x139404bc9a90ea411e039d06088d2e16ec43806690cd618682dfc5bd8a7714ec4dac0d30ae926d4186099712b925764a38941136926c019049a606420e2e122c40c900e143428a49ae8716221400786da054c0e80229c5f28ce6184c30d45f90b9f1ce64ae0186041f08f02d701a70ecf1fb81c6099f1340⟩,
⟨1560,0xdd5e9bf3a01fc0e084001ec0f1075038017c0bc05c02dc1600a004c822810e08003581600a0020,20,0x19ac30d05bf89de0a8c150028f0d33148a28f02c28584251c4ae090f1369184c30d45f90a6a⟩,
⟨422,0xce808c02000f6075030417c0bc05b828013209203c8160062028,58,0x1d8812113b203304e510e01478335861a0b7f16f629dc53b061816320d5c48708f106624d486088a6a269c2ca8581062b15f406988a6932e0e2e48dc9b49360143428a49ae8716221400786da054c17ca339861a8b9f1ce64ae0186041f08f02d701a70ecf1fb81c6099f1340⟩,
⟨422,0x674046010007b030417c0bc05b828013209203c8160062028,24,0x16f629d8535086e0eec18f48a8914e034c1dfc61a87400e2e4d8038b08a7173e39cc1a712b81d9e1c607ee054c⟩,
⟨1560,0x1b23d63e7404960ea07002000f206a02c0124032005,17,0x44d1224284054784430f9a03849ae919a145244288a687de24884da49b0044f⟩,
⟨4970,0xdeb881416e08003c81680b00370100064028012,10,0x4ec87df06de10041c4838223341f78922044f⟩,
⟨4973,0x1b24d3688743e019008003c41d40e005d02c0140091045021c0c0048,7,0x23c09a90be414d8299c9a8934c⟩,
⟨4970,0xdebec934db9d012587c02000f607883a81c00c105f02f016e0a004c02000f205802400c4050005,40,0x11e02cd45f20c681fa610f839e8409044c4da81c1005008864db48e102f616420df894712ac24ea4af04538a29201c33985cf8e7325703b3c38c0fdc01920c302a6844f084e466899f1340⟩,
⟨4975,0x1b52d9182000f207603881a80b0038,7,0x2af056587df13f049109b49360⟩,
⟨4977,0x1b2307502000f207103501980b0038,9,0xaab0fb62a3c55e114d0fbc49109b49360⟩,
⟨1560,0x3647a6dce8092c3e010007b03a81c00c105f02f016e0a004c02000f206a02c00c4050005,58,0x1fa89a312841fe45ff0382248e23c0221837126a428403b38b4213b215d822687a90fac2b504f80acc26e24dbc574936a0c301f781bf128224ea4af09ae921e24884d449a60819145244288070b9f1ce64ae076787181fb80324186054d089e109c8cd136926c04cf89a0114d⟩,
⟨1006,0x1b23d4de7404961b60c803d81d40e005f02dc1600a0048821c0f206a02c0124032005,31,0xec409089d913620fb85ef804415ea2fb824d0b2a0a3c13185360a4c14ce06c422180d000c2038448b935d23344da49b01351091628a422780c9⟩,
⟨2467,0x6eaf649a6dce8092c45221d0f806402000f607883a81c00be05b828013008103c816009004001b80c4050005,57,0x27d093a1a3455a0942135e03f8359036f136a31a062f8cd201b010f85de8c0d098c102402d8066044c48985bf838901b40e0802811c3238429dc53b044305ec4db4590837e0e304ab08d391fa2698122c514900e19cc2e7c73980c906181534227842723344da499f1340⟩,
⟨2467,0x1b23d36e74049622910e87c032010007b03a81c00be05b828013008103c81a80b004001b80c4050005,59,0x17e81f303d209421280263049a04fa016c03301af07d80e2439c09b10fb411903d48a8f025a25085ff08f026a429b0526070d0e262b785398ae913464a089ae91ce23f449109a8848b1452442880700c9229a0fb8186054d089e46689b49360267c109c9a00b9f1ce64d309560718⟩,
⟨4970,0x3757b24d36e7404cc24b10e87c032010007b03c41d40e005f02dc1600a0048822010207902c0120032014,19,0x31a021f0d9f08122dfc5bd838214ee29d8221936d255846689b4900e19cc2e7c739844f⟩,
⟨4978,0xdd589f84cc24b06602040f2071,3,0x2c745b010a2⟩,
⟨1006,0x1b23d36e7404961f008003d81d40e006082f81780b705002600f206a02c00c4050005,43,0x31a05f80d95216c4dc85ff08f026a429b05398ae926d41d1c3b389a307dc186095d92ac250449d495e135d2698229c885100e173e39cc95c0ecf0e303f70064830c0a9a113c213919a26d24d8099f1340⟩,
⟨1560,0xce8092c36c19a0c804601ec0e005f02dc1600a8050026010e0790358160050005,27,0x26bc13f8c6817fc10f8478840900b6019811300e1070401402218a6a269c18ac739910a201c0324186054d089e109c99f1340⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨422,0x33a023008003d81820be05e02dc14009203c8160062028,57,0x3f5135e250c6340bfe087c23c4204822601c20e080280a7708862dfc535134e204618f48a8914f07dc1860186054d0192113c21381a60a9800785cf8ce6201c4428739834e262c4cd06da133e26804ab094112b824ea4af076787181fb8466890f136926c01c583210717⟩,
⟨846,0x6c8c3f010007c83d81d40e106082f81780b705802a014009904901a80b0028,39,0x22d04a181f01b3226bc54788f116684d386798ad5170c089831a8cdd19b844986388cc121222b9061a91381c3843dc7670ff61cc849f893092ba24ea4af07678fdc23da4da49b0114d⟩,
⟨1006,0x37afb24ce8092844221d0c8038017c0bc05b82a0140099049021810005801f00c4050020,33,0x9b50a8013f42c285840e1226bc670030c06364d4828f0a6a269c1370672863519b833a86760ceb173e2e2438c0db4267c4d009471289243c21e43b3911d⟩,
⟨1356,0x3647ac7cd108743f819808003e41ec0ea07483801820be05e02dc1320870350104062011,16,0x18e613845ef80991c48299c7e9914315d20d287ee12ac26ba4d8000e8c26⟩,
⟨1006,0x19d012508c02000f6075030417c0bc05b82801320920350160062028,55,0x250853604fc0a062dec8098a3c1a4809901510c6409c20f146330c5f18e62f045eb830c0a983fe05f90c35184c0fb838186ff0e10165443c932e267c4d0095c12b924fc4ae893a92bc1d9e3f709ae91a726d24d809a8934c0c840d3857901a60e2c1c5c38c1322⟩,
⟨1356,0x19d00e085801ec0e005f02e016e0b0050026410e08003081780b8058,8,0x17f80c304d78331132c162499f1340⟩,
⟨846,0xce808c02000f6075030417c0bc05b82801320920350160062028,73,0x3310b060c3047b8bfc12ec433c762902316fe29e82a60a451a66140c73a04e116ec31cc66908f017be311c9a90e241e5c3fe072f0a6722d83f4c8b41141226e2fc861a8c2617ca2f985cf8ce6201c442873983ee069c2bc89821322265c4cd099f134025764a389561282257049f895d0ecf0e303f709ae921e26d24d8038b13512698190838b81a6⟩,
⟨846,0x674046010007b03a81820be05e02dc1400990490160062028,42,0x4cc08fb16321c208a18ae410f223c45350ff8221439787320c3517cc2c945f28b8e16542c08315862815f02bdc57d034e229a4c8838b8db4267c4d0095c0ecf0e303f709af923726d24d8038b01a6⟩,
⟨846,0x33a023008003d81820be05e02dc1400990490160062028,54,0x4da89ec13a816142c209af1f7016547970a7a10f22dec5350ff826a42dfc8850a28207639787320c35269c408c5f30b5417ca2e3831e9151229e454089f113419dc0d38982131626444cb899a07171b684cf89a00ecf0e303f709ae921e26d24d8038b01a6⟩,
⟨1006,0xdebe74043a1f808003e41ec0f207082e016e09804902380b003c01c00dc040005,13,0xff71b662d2028c00bd070e4a382048382019246682139340⟩,
⟨1006,0xd91e7404941f808003d81d40e106082f81780b7054028013009203c0160062028,46,0x7fb8a821fa829c03a6076707dc45b057913520c5623c04788d9618d010f8204822606180e080280090019203fc00f0b8e087a1bd037f859510f236d099f12ac257049d495e0ecf0e303f708cd136926c019082139340⟩,
⟨1356,0x43a1f808003e41ec0e106d02e0166092,4,0x1fee36cc7ea0fd3⟩,
⟨1560,0x1b24d6484001f20f607503841b40c105f02f016e0b20580280124087,13,0xc4f21ac449887411381d9c36cc8b612ba25584ae07678fdc⟩,
⟨2467,0x1b23d36e7f73a024b0fc04001ec0ea070830417c0bc05b828013009203c01a80b0031,63,0x2cbc5950ff610722bd486386c716fe011063406c11d9429145ef8c471a66389028f0401080010240d880d000c22000478134e26a418606bb830c0a9a11285fb874c0a982bc894712ac24ea4af09ae919a24b04da49b0134c103244288070b9f25703b3c38c0fdc019200786730e731b684cf82139340⟩,
⟨1006,0x6c8f3a01f808003d81d40e106082f81780b7054028013009203c0160062028,22,0x30c054c26a42c949a70b020c562be84d18b9f221439cc1f712b81d9e1c607ee135f26ba1908320914d⟩,
⟨1560,0x674049423008003d81d40c105f02f016e0a00490160062028,62,0x47813521b502c945360a670b0a26bc5228c681a662fb82048b2d044c145428f030c070402f402800da0120032407f801e171c10f43b386f40dfe1c202ca911d10f236d099f12ba251c4ae093a92bc1d9e1c607ee135f26ba466890f136926c04d449a60642084e4d001f7034e034c1c5838b9322⟩,
⟨2467,0x36479d012588c02000f907b03a81c00c105f02f016e0a004c01a80b00490188044014005,47,0x50020202c5231e04a0019823d069e0d0c57486b222862b906690c2d188e3f4c3ac073d081211280d7054d062e4aec956119a23da4da49b0048b114e20648070ce6173e39cc95c0ecf0e303f7000f80c9122e01842139340⟩,
⟨35,0x37afaf6d4de74046010007c83d81d40e006d030417c0bc05d02dc1600a004d82601220580248100040005,48,0x1284279820201201d823418094002322862b9073a0cd2135e0a886168bec188e31986340c5f1fa610f83ac07470e7a102422501ae00a04b9895c92bb25584a0893a92bc233447b46730b9f25703b3c7ee00c9122e01842139340⟩,
⟨4970,0x6c8f58f9d012583800b004901b8084032005,19,0xec40908049093426c426303ec03620340225135d23344da49b0048b145203240308443⟩,
⟨2467,0x3647a9bce8092c46010007c83d81d40e006082f81780b705002600d405802480c4014005,39,0x1d605fa8bf100881d1c9b50af5165429b05260a670886008c18609a300c2245c99f12ac24ea4af09b4936026a2229c8070b9f1ce64ae076787181fb82868514935d221403242139340⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨4979,0xce808c02000f6075030417c0bc05b82801240900350160062028,55,0xc345748f92228623c46690c2d1b50311c7e987580e7a102422501ae0a9a017018b830c06fc4ae895d92ac23344da49b008a7103244288070b9f0192109c4d18af2003c33987398db4267c4d0030c03ee034c4c881a7134c0c841c5c38b025125703b3c38c0fdc⟩,
⟨4980,0x11804001f20f60798380170098,8,0x1fde39247fb116621e8439c9761322⟩,
⟨4981,0x3647ac9ce8092c0c205801b8080032005,13,0x9b501b00fb0263038201b411289ae919a26d24d8051480c9⟩,
⟨4982,0x1a9dce808a444221d0c805802300f607503801b40be05d02dc1600a004d825812206102c00d8040019,20,0x148a160c68304fb09c233484a189af17d8311c6330c6818be1d6021f134019cc1d1c5cf92ac⟩,
⟨4982,0x6c8f53ba6ece8092c45222110e87403200f607803a81c00c805f02dc1600a805002440e20580140080032005,38,0x7d38b7f1a7229d431d05851a20150083b09af1ce814784f30c6618d0317c6140c2b18542fc49bb074726ea4ab0941119a243c4da49b0100e173e39cc50d0a29221429b09a9135d⟩,
⟨2467,0x674046010007b03a81820be05e02dc1400920350160062028,44,0x8864dd85360ae926a4450c47808f1185a36a09ba137313462bc897312ba25724aec128927525784d749a60642084e0fb81a701a60e2c1c5c991110a173e4ae076787181fb800786730e730c3036d099f1340⟩,
⟨35,0x33a023008003d81d40c105f02f016e0a00490160062028,60,0x24226d40f80057069e1d9c1860b1900c24dd4011914315c823c42219352185a36a05928a6a269c2ca8581062b15f62be84d1801e14342e7c673100e221428a44538e730c300fb88a693221b684cf895c12ba1d9e1c607ee135f26ba47b49b493600e2c4d303210717034c109c1a71340⟩,
⟨1006,0x1a6fce806d832011807b03841820be05b828013008702c0104062005,18,0x634043e1b2c1024113030c11e20e08028009001fe1bd02ca933e0e3003242139340⟩,
⟨1006,0xd37e74046021d0c804602000f907b03ac1c20c105f02dc1500a004c02480b0031,30,0x79703041b260c302a6844a0e9843dc2a60db31518442843c83ee26084c589910fdc0e304ab02139134227c45405c7001e19dc36d099f1340⟩,
⟨1086,0x6f5f4df9a212507e02000f907b03801820b704c0160062005,15,0x3fbc5a408f1017a1d9c07f86f40dfe165488e88791fb846680648427⟩,
⟨35,0x19d011804001ec0c105f02f016e0a00490160062028,64,0x216c42904a2894307ea26bc0d70fb800c23cb84788ff81fde3f5039e876726ea110c453843e14f429a81f70b7b26a42dfc81d80c9269c408c5aa001e171c18f48a8914f22a044f889a0cee0046109c1a701a626084c58991132e26681c5c6da133e26804ae093a92bc1d9e1c607ee119a243c4da49b00716⟩,
⟨422,0x1b2311086402000fd07082f01600a0048822c0e4070,5,0xb2a16323dcc6708cea⟩,
⟨422,0xd91e5203f81c108003d81d40e105f02f01700b7058028013209204882000f207002c0104070029,18,0x5950b1916f036788630bfc17ca2e380d30b7d0cc41f7895c9275257849109b49360⟩,
⟨846,0x6c8c44219007503841600a0049024410c070,6,0x9a78afc16322ba46708b89⟩,
⟨422,0x6c8f2901fc0e084001ec0ea07082f81780b805b82c0140099049024410007002c0104070029,12,0x16b02c647320d9e17ca2ff00d30be7069c49d495e12b9⟩,
⟨422,0x1b23cd107f02000f607503841820be05e02dc14009202c0104062029,21,0xfb034c00741a7030c0cae0ce037a07080b2a36d099f12b924ea4af076787181fb846689b49360⟩,
⟨1006,0x1b23ce808c038210007b03a81c20c105f02dc1600a004c8248080029,38,0xea86750c022d60712020822983f4c8a09137061836c420f8e621cc0399032f0c2617ca1d0023c0fdc255847049b49360229a44285cf92b8020800786730e7310f236d099f1340⟩,
⟨1086,0x1b23118087432018c08003f81ec0ea07083681ac0be05e02e816e0b0050024812208e04381e40e407003481900b8029,17,0xb5a14562dc48080b191b582ca85af0b0215f62a3c3389328265c45345bf9360⟩,
⟨1560,0xdbe88c02000f207403841b40d605c02480f0072,2,0x6d48b25⟩,
⟨422,0x33a023008003d81d40e106082f81780b705002480b0031,65,0xb581ff045308b30618087c231032d0ae41d940e9c0ea8d331a642fb824d049900540fe8204851e098c0c300cf01af036203ec2a680c90426111821383ee020800785cf8ce6201c4428739848b10f20698991132e1b684cf89a0128e25584ae093312b924ea4af076787181fb84d7c8cd11c126d24d8038b0023⟩,
⟨1006,0xd91899c1d40e0064030412408604001e40e406602080e0052005,10,0x8888f114902bf0547811426ba4da49b0114d⟩,
⟨1086,0x36460ea04001e40e406a02c010406e029,8,0xcd82a3c3cb114d0cc249109b49360⟩,
⟨2467,0x1b23ca409281d40e0064030416e09204301e40b005001880a403e01d,31,0x26d427e93520e1216109a70a4815f810f83cf83d202f2060800503ee0e5a19843ef135d239c4878922136926c0165438406f40e0621e43b3911d⟩,
⟨2900,0xd9188c044a1b608003d81e40ea06882f81700b705802b013209104481e00e4070,20,0x1f783cac7ba91261c4832a489c0fd41fd643dc7fc0d9a22882c645950b2526144c58991135f⟩,
⟨2936,0x6eaf3a023011086782000f3075038017c0a004f026812408604001600a0020,11,0x16186d18a5022d043d088410e725f04cd066e8b89⟩,
⟨1085,0x674049423008003d81d40c105f02f016e0a004902180b0031,57,0x4960900200059a0737165e2d505bc09a30a3c13706728ca60d8226bc2138c5f0d22338021e8cdd19b833a86760ceb173e2e246da12ba251c4ab095c1289257249d495e0ecf0e303f708cd136926c01c580d305950e101bfc38186450c86195c186033810f2008c99f1340⟩,
⟨250,0x33a024a11804001ec0ea06082f81780b705002480b0031,50,0x4a10a6c09f8140c5bd9013147809a069202a218c813841e28c6618be31cc5e0934c17ae2fc861a8c260caa03ec07d001d087a0c3019c06f40b2a21e4997133e268049f895d127525783b3c38c0fdc26ba46688d3936926c01c5801181a6⟩,
⟨1085,0x1b2307502000f207203501980b0029,9,0x66c0fb62a3c55e124426d24d808a68664⟩,
⟨2467,0x37ae0b704001e40d005801b80a4048008,6,0x2fc89f803aa47049220664⟩,
⟨2467,0xd91e9b73a02300e084001ec0f207883a81c00da05f02e81700b70580280132096049022810e08003c81c80b405801b80a4040008,34,0x4f78c34136a333c0978a7119b43ed859a935211e04dac3340ae413462bec57c043d0cc24c5894712b826ba491092c136926c0041000f0db4267c4d005f90c11⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨2543,0xdd5ec935eda6d0fe07042000f607903c41d40e006d02f81780ba05c02dc1600a004d826412c09204081e4090005,26,0x7520e74025e34b84e510e019ac30d05bd8b7f26a429d853b88f026d64ae4947128226d22f946730c3517e430445cf92b8⟩,
⟨2467,0xd91e9b73a02300e084001ec0f207503801b40be05e02e81700b7058028013609904b02480f207203801680b00370148080022008,45,0xc34199e29e07c610e014d82dec4e5136e168427643ed05f903aa19a04f789a316322ca899712b9251c4a089b3135f238249109b4936014344d74082001e1b684cf89a0066417ca339861a8bf2173e4ae09a607be⟩,
⟨2467,0x6c8f4db9d011807042000f607903a81c00da05f02f01740b805b82c014009b04c825812407903801680b00370148080022008,19,0x19a04f78ae90fb21f7857d09a3265c49109b4936014344d7400f0ce61b684cf89a00664⟩,
⟨2543,0x1b52d9186d81ec0f305f02e016e09603c80a4048008,11,0x18040ea8e240cea3f4c8a0913723824da49b00664⟩,
⟨2467,0x674046010007b03a81820be05e02dc14009203c8160062011,60,0xfb417e49b701d5163219a0595136b14d8293019889a313de4d443df134c17e430d45f287400cf6153419f0339066a082019b12b9251c4ab0941135d23344704922136926c01c588a681a6114e2064514910a201c2e7c95c0ecf0e303f70082001e19cc39cc07d0db4267c4d003320023⟩,
⟨1055,0x33a023008003d81d40c105f02f016e0a004901e40b0031,56,0x26da2c1858c8a8f165419c4334065a074e075402909ef09320fe820484c601f606bc0d880c9042603c023c041f0618268c3320b5c262c4ab093a92bc26ba46688e0936926c01c588a681a6091640385cf92b81d9e1c607ee0104003c339873980fa1b684cf89a00023⟩,
⟨2467,0x6c8c3820f206d03641700a004c824810e078,2,0x6098b55⟩,
⟨1856,0x364797611807042000f607503801b40c105f02e816e0b0054028013609904901e0080029,51,0x408c85a10cf1b382ff0186005d1a66075473a0f2e15c831cc7fc0e5e17be18045ac0e2422983f4c8b41141226e43d04d1865e17e430d46130be50e804be0982132226683f7094712ac250449f895d11c126d24d805cf92b8020800786730db4⟩,
⟨2467,0x1b2311807042000f607903a81d00e006d02f81700b704c024810e078,4,0x185a36a05aa92ba⟩,
⟨2467,0xd9188c038210007b03a81d00e006d02f81700b704c024810e078,4,0x16b04dd08a609a3⟩,
⟨250,0x19d011804001ec0ea06082f81780b705002480b0031,36,0x13462b900ea83fa035e03241098446084e1d0020f8104003c2e7c673100e2214229c73980fa034c1c5c6da133e26804ab095c0ecf0e303f708cd11c126d24d8038b0023⟩,
⟨422,0xdd588c038210007b03ac17c0bc05c02dc14009904381e40b0038,13,0xb7b16b440583bb0c350e944cb88a70b7f2046453c99a1151⟩,
⟨422,0x36479a211807042000f607582f81780b805b828010e07902c00c4052005,24,0x16383eec33a865a15c807541fd01af0192018021381a60cc84c5838c12ac257046688e0936926c044d089f0104⟩,
⟨1055,0x33a01f80e084a02000f907b03c81820be05b82c01580a004c8248114029,21,0xc6418e62f5c18600a910f22b908850ff817cc2fc861a8c261fb849f895d0b8e003c36d099f1340⟩,
⟨35,0xce808c02000f606082f81780b705002480b0031,46,0x59503a7163212647dd84c609161968572087903aa16541fd03e701f606bc0648060088c109c20f8b55034c041000f0b8e22a033b87c780fa00464c589910db4267c4d0095612b81d9e1c607ee119a23824da49b00716⟩,
⟨250,0x19d011804001ec0ea070830417c0bc05b828013209204301e4062028,58,0x3e583c408100e381e48a7009f414f424b8908120c25dc4a188f11b36366466f8ce0069c0c30199933e24ea4af09ae91a7235c49109b493600e2c008c9a9134e15ea4d3c31a86280e2e138c28f0ce5251c137066e0b8925124ae49a006f40e0621e47398b9f25703b3c38c0fdc⟩,
⟨250,0xce808c02000f6075030417c0bc05b828013209204301e4062028,42,0x6500c5f06180c6c47887671210447453500fa0e06138c43c851e09b839cc672863519ba33706750cec19d62e7c5c487171b684cf89a0128e25704a2495c927525783b3c38c0fdc26d24d8038b0023⟩,
⟨422,0x3820f606c02f81700b70500264124087,2,0x5f28be7⟩,
⟨795,0x6c8c4ce0ea070032018209204302000f20410148074010005,13,0x1d50bd019c41f703a7019404108e0936926c0199027b8767⟩,
⟨1006,0x690426c0c805d01e40d205901c00dc04c016,5,0x80011e20f584858a08⟩,
⟨250,0x33a023008003d81d40c105f02f016e0a004c82480f2031,68,0x121023c45240afc151e1ea459707e30b9417540ea83ee02f20608005031b0ece3298113111d18be33801a706c106181a4432b83380c86191438408790a3c13703320e7319ca337466e0cea19d833ac07d0b9f171206986da133e26804a3895c1289257249d495e0ecf0e303f709ae91c1239c49109b493600e2c2834011914d⟩,
⟨422,0x674044221d0c804602000c105e02dc1400920430180062019,12,0xece0e282ca8a7010f239cc1dc8b9f17124d0038c1289⟩,
⟨795,0xdd5e7404ce23010e84001ec0e106b030417c0bc05b8280134096049021c10007903b01580a803e01e00b805801e,32,0x6e408fc3c3080616f640408008dac10783f347e98b7f17ee20fc7650a451a5e146828b1328265c0df899f13401fb84a38956025124b04da43b3851e⟩,
⟨906,0x6c8f34424a10e87802000f207503841ac0a004f826c12408003c81d80d206002c80f80780380190050022005,24,0x151e2b2841e083a16fe20fc7650a4514c83a946d60e7709c2096c03d81070746281c8d3925826d24d80506914d⟩,
⟨1006,0xce8099c46021d0cc047023010007e83c81c20d806b02f81780b805b8280136096049023810e0380100078034011,13,0x100120203b286d6031a1a661460994132e251c4a083b3851e⟩,
⟨906,0x1b23ce8092846021d0cc04001e40ea070835817c0bc05c02dc14009b04b024810e08003c81d80c005901f00f00700320100078028011,19,0x36b0872110414c8352c1f707e407144bf89a0119a234e4da49b00a0d003a29c028f04bc⟩,
⟨795,0xd63e74049423008003d81d40c105f02f016e0a004902400f2031,65,0x71e0df02dd050d134f09120c684dc114c2210439c1c504bc063630701ff0408081214780d6809d00b80d0819f830c265c4cf838b928e250449f895d135d234e118c233044f019200742ca87080dfe1c0c22a0879034c46689b493600e2c49d495e12b925703b3c38c0fdc141a1d9c538046d084e03e89a00023⟩,
⟨906,0x1b23d4ee9b83200ea07082a014009104702200d405b027811008203e01e00dc06200c,17,0x4800e5c287825906f504ee2ba448e8d9e135e250c6340c660e3047e89b49360⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨906,0x3647a9dd3767403200ea07082a014009104381a80b605902080f80780370188080032009,17,0x53d0a3c0aa45f702e0071425dc5df005b00cc083c1130718235c4da49b0001d⟩,
⟨795,0x674049423008003d81d40c105f02f016e0a004901e4062028,68,0x20202da45bd883d0f0c2dfc7650a45137234cc5f70c1c0a3c102020481c2035a0e289a9062b11e023c4071030406c20c6c3b384540e061bfc384059514e021e4997128e26b64d7492c0a0d16b8118c233045b089e032400e81a608da008c8cd136926c01c5893a92bc25724ae076787181fb8109c07d134026a24d303210717⟩,
⟨906,0x43a1c807883a81c20dd06c0354192087,3,0x314882e10e7⟩,
⟨795,0x33a023008003d81d40c105f02f016e0a004901e4062028,64,0x20a8417c66c0fb618a4424087a09b8071429808408ae9061a0c309a40d77100018ac478134e26a428682308468201c442851488191ce60c6c9a8934c0c844b0c96792fe262c0df899f071726ba28345ae046308cc116c5f381a608da008c21380fa268046689b493600e2c49d495e12b925703b3c38c0fdc⟩,
⟨906,0xd91e74049419e07503601820be05b828013008703c8180062029,28,0xcc03b286998bee1850111418603a70a3c1d9c22a03380dfe1c200e10a7010f24cf88cd136926c0113c064810400c000742139340⟩,
⟨1006,0x6eaf5edac7ce8092c46021d08003d81c20d805f02f016e0a004b021c0e806002b0150070037012006402e011,26,0x7650a64200243908080b7b137013e060e03a3098c14781ff008b0f7c4bf8994132e26804a388cd136901920074885100e⟩,
⟨1006,0x6c8f3a023008003d81d40e106082f81780b7050026010e07902c80c4052011,68,0x54433fc037905f11901b04667912a1894311c6248f060eb01cf41f70a0715c807549a883fa269803880d689ef0cf60c5c19f0335066c4b3c38b92b9255846688e0936926c045345ae044f17ce03240820060003a229c50d110a10004d389a909b5145211989ae8463201c20641c5046d084e4d00506928e25703b3c38c0fdc⟩,
⟨1006,0x33a023008003d81d40e106082f81780b705002480f2031,71,0x2b90603077b1a382d683a390e414ae2dc45bf8c6813703b285f70c1c185039d068d8a6117d436806cf0ae90cac2c189a888f011e40c1018603ee25fc4c5899f12ac2504499822d844f1ce620648070a1a22144d484da8a2907140c6c0d3119a26d24d8093a92bc257211b4506928e25703b3c38c0fdc08cc4d7438b0463084e03e89a00023⟩,
⟨250,0x19d011804001ec0ea06082f81780b705002480f2031,46,0x1860be406762ba432b07ff160c23c89a6135108e426c450803ee201c4428514881907140c6c5f381a608b61198231846d084e03e898b133e26804ae494712b824ea4af076787181fb84d748cd136926c01c585068023⟩,
⟨422,0x674046010007b03841820be05e02dc1400990490218062011,9,0x333067021e47398b9f25703b3c38c0fdc⟩,
⟨422,0x674046010007b03a81c20c105f02f016e0a004c824810c031,45,0x959104213f05bd8b481fda3b384a18af2269c18a031a8d990cae33801a7030c034c4c8899f071724ea4af0928936926c01c58506802301f41c2037f88791ce6137066e0b89173e4ae094492b91d9e1c607ee1340⟩,
⟨795,0x1b2311804001ec0ea070030417c0bc05b82c01500a004c824411608003c0164082028,40,0x1548220889c0b7b136a2d50767090a120423fc57a914c26a42bc84788a6a269e2cd09a706280c6a4c8895d12ac25704d74928936926c028346750ca618be337466e0ce024ea4af07678fdc⟩,
⟨819,0x6c941c8064,2,0x5529362⟩,
⟨906,0x6ea01f0078,2,0x5ac9368⟩,
⟨1006,0x1bd607f03f00fc07c,2,0x5b61368⟩,
⟨1055,0x37ac1fc08003e81f00dc05e01f00ea065,2,0x55b1368⟩,
⟨1093,0x1b230fc04001ec0f207503601820be05e02e01600a004001e00e0041,11,0x2ba48a1888d169043dc7f68ece16aa4ae07679360⟩,
⟨1856,0xd9187e02000f30750360170078,5,0xaf11fec2c08599914d⟩,
⟨422,0x19d011804001ec0ea06082f81780b7050024810c031,37,0x31b034c2e1c62f830c0694195c222870810f239cc66e8cdc173e2e2499f13400e2e4ae095c9261257449d495e0ecf0e30424487b8b550e8003e850680230e2c3f70991114d⟩,
⟨250,0xce808c02000f6075030417c0bc05b8280124031,50,0x39706f5088a036447886ff0e1016541ca087901924428213851e1b62309800e8c3b189e06983ae0e251e54449884890e822702d207ea10f71d9c2d543a000fa229a4c889a0071725744ab095c0ecf0e303f708cd136926c01c585068023⟩,
⟨422,0x7041ec0d805f02e016e0a004c8248114087,10,0x5ef8e2418ec38586130cc125584ae093f12ba⟩,
⟨795,0x1babd37e7403f810007583040fe07902c80c4032005,32,0xf4098c4a184e121603aa85bd87860ece1c0c37f87080b2a29c043c8a2908c24d48535134e2680469c9b4914e22a24d449a6115601922d702368463⟩,
⟨1093,0x37ae0c105b82a00f206a02c81040620290120064028008,14,0x1cc81bb07fc1d9c1d381ad14e01bfc2ca88a723344704236844f⟩,
⟨795,0x3757b24ce808c0320100075830416e0a8050021c0fe07902c80c4032005,34,0x234030411e00c309a9033a08c22000514881910f2111408200600c7a0c6c22d846308da2d70997133e26801c609b48a0d16023e3c7d5100b26a24d308ab00c9⟩,
⟨139,0xce808c043a11807b03c81c20d806a02f816e0a0049023810e0370100064022005,12,0x1b62146060e04090a3c06b4045805c26804a38064844a⟩,
⟨139,0x674046021d0c804602000f607583a41c20d806a030417c0b705802a014009204700dc040019,18,0x7970d9306080c300458a8d26084c5889a113e22a02e3800f0cee1b684cf89a007be⟩,
⟨1866,0xd9269bf3a023010e86402f811808003d81d60e906a030417c0b7054028012408e03f81f40e805902080dc062019,14,0x40f8a1d136a11882328a6a01161bfc38405950e3028349a9134e⟩,
⟨139,0xd9269bf3a0230112887432017c08c04001ec0eb07483501820be05b82a014009204701fc0fa07402c80dc062019,33,0x30c06060c5c73a008b1d8c29a8715046218a830ac47889ca21ac116450d110a145239cc43c874a26a44d3897f0718250428348058b8e19dc36d099f1340⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨35,0x674046010007b030417c0bc05b8280124031,61,0xc2b1b583894885060110f207540dd810400c018f4045844a17ee1d3057210e816903f505bd90f71d9c40ec5aa831b0192109c0d30b7f204600785c71151229e454067700fa141a008c92891c123344da49b0135d0e2c49d495612bc25744ae07679322265c4cd07ee07180e2e36d099f1340⟩,
⟨139,0x364210107c03c81d40e106081c80e005802080f0076038,5,0x7bf207440e481b8b83⟩,
⟨250,0x6f5f645ac7125038010007903401600a0031,7,0x1e843849244243c29ac3b3911d⟩,
⟨795,0x1babd916b1c2f010107503040f206a02c00f807803b01c00dc064029,8,0xef040f481f066d0f421c683308b83⟩,
⟨795,0x37afb22d90eb1c2020ea06081e40e006a02c010407c03c01d80e006e029,19,0x1dac54e903d207c2bd058c1165063619849220b8316582bd8535873501162cdc8b58b5c⟩,
⟨1814,0xd9107382020ea06082a012408b04301e40b0031,51,0x15e090e1252248448f83ba87ab16f42df881e903e163045949b4831b0ece4474535808b10001b0434886570c86191457e0635269c2cb09a90b3722d64d5c5c18ba819d633b06750cdd19da4d449a60b9a0b2a1bfc37a070310f239cc6730b5c⟩,
⟨1866,0x364610107903a81c20c103c8160082038,9,0xab90f8c1f2881c87de24884da49b00b83⟩,
⟨1866,0x3646101075030415008b03c8160070028,16,0x15c02ba43cc07790ece44743a5114c15ea4d3c3140635170621e47398ce6⟩,
⟨1634,0x7382020ea06082a012408b04301e40b0031,21,0x79a0ece2ba488e903d208240e433106570e941f7892c124426d24d8038b0b830de821e47398ce6⟩,
⟨139,0x1b2108083c81d40e106081c80e005802080f0076038,2,0x459038⟩,
⟨1814,0xdd5ec8b643a9b0e704041f00ea065030411c07803801a80c205801f00f007603801b80c8052020,28,0x13680f0c256882207462adc2e50a9d0f401ea82400578101a2dec5bf903d207c2bd05730b25170645ac59b9351243c494492c1369⟩,
⟨1400,0x6eaf645b21d4d87382020ea065030411c07803801a80c205801f00f007603801b80c8052020,29,0x9b4078612b441103a3156e172854e87a00f5412002bc080d15d62dfc5bd903c208040fc38b125824a248789b48b83165445ac59b9351⟩,
⟨1400,0x6c8839c101075030415009204582180b0031,40,0x163040f08b28b560af01d9c39a911d14d6022c40006c10d22195c321864515f818d49a71352166e45ac9ab8ba819d633b06750cdd19da4d449a60b9a0b2a1bfc37a070310f239cc6730662⟩,
⟨1814,0xd9183e01d4078,3,0x45305ac0b55⟩,
⟨1866,0x1b2307803a815008b04001fc0fa03e01e00dc062028,26,0x4120ab0156e2a3c3c1880d10021b0830786c60d342ba459a06280c6a45346758cec19d421e47398ce624a249609b49360⟩,
⟨1400,0x39c101075030415009204582180b0031,24,0x15f84d3c5748b190cae1d283b38b7f223a2dec81e1040207040fc38b13600af019885c186ff0e0621e47398ce6⟩,
⟨1634,0x6def645b21d63840418207903801840b203e01e00ec06e032,3,0x1c645ae0b83⟩,
⟨1817,0x6c8b643a6dce804041f00ea06082f81780b7058028013209104581c00d405901f00f0076020,40,0x92c147826e0ce525124a38939127118be328024008f0101a15dc5bd8b7f207a40f89b48ae616ac4d0066e0cdd166e4d489ab86620ece44745358735100445ac5c18e7319cc2bd89a8934c⟩,
⟨1817,0x6c8b3a0101075030417c0bc05b82a014009904902180b2031,62,0x24b051e09b83394944928e24e449c462f8ca0090023c0406857716fe2dec9b4916515d440f0820103f0e3229ac39a880210001b0418606910cae0ce0321864515f818d49a7135222d64d5c38c0b8326b82ea06758cec19d4337066e935126982e682ca86ff0e0621e47398ce6171c36d099f1340⟩,
⟨1910,0x1b2308083a81c20c1054022c0b2031,33,0x9b526a4207c9a709cf13fe18d44f98a700cae1d9c5a10ae90de02dfc5bd888e0e2c40e881c903720702e0c37f86f410f239cc673135d248849449b49360⟩,
⟨2467,0x1bab08083c418207902d80f8078037,7,0x1e185bd8b7f207a40f85c19369⟩,
⟨2543,0x3647ac908083a81c00c105d02b81580a803c81a80c205902080dc062028,17,0x71a0e6a2004361060f0d8c1a6857489a3136a27a44e78b830dfe1c0c9ae9360⟩,
⟨1866,0x1b2308083a81820a80458164062028,26,0x3a50b7f16f640f0820103f0e2c27bc9a90a6a269c18a031a8b8319d633b067506ff0e0621e49b00767223a1dd87398ce6⟩,
⟨1817,0x33a01ce08083a81820be05e02dc1500a004c824810c031,51,0x26d44f487860f222dec38b0b7f207a40f081f0b1922984d48535134f269c2000360876a0d22195c32186450e941d9c88e877624884da49b0135d26be1c642bc07030de81bfc43c8e7326a233a86760ceb19cc4d305c70b9a1b684cf89a00b83⟩,
⟨1910,0xdd5ea734db9760e404041e40ea070830415009904381e40e40700350160082031,32,0x18ae32484780bd7122c1be03ee0aeb01164d3881c10370dfe4d549a8934c16542b903e40b7b24884da45428a8814e01d9c3bc103920742e0c37a08a7⟩,
⟨1910,0x6eaf539a6dcbb07202020f207503841820a804c821c0f20720350160082031,18,0x412080d0e1e1bd43bb07c8168449449220b7f16f64da45c1934e207240e837f86f4⟩,
⟨2543,0x1b4ed9081e40e2069,3,0x2a745558acb⟩,
⟨2680,0x3753a6e07f03f015008003c81c40d006502c0104078031,8,0xdf449305bf0b7a247e49104400ab5⟩,
⟨1910,0x6c8b2ec1c808083d81d40e106082f816e0a8050026410e07902c0104062028,44,0x17ea31a03ac1274255849fc93e0c7615102a1453807670f042a7453c09ef17ae0c3037a834a15e82c608b2877616582cdc8b5935526a24d3031586420e302e0c613134e26a44d5c81b90392074229c37f8703⟩,
⟨2725,0x1bab12507202020fe07e03c01d40e10580280132096048821c0f205802080e0052010,22,0x93a030524fe23c863b1351151019b43340ae414e01f583e4076716844910447077816f64da45c18bd7⟩,
⟨2742,0x6f5f69826706082000f205802080dc052005,4,0x153e198408a1244⟩,
⟨2801,0x375426707f03f01f00f0075030410007903501800b004101b80c4052005,40,0x12aa134841284ab0e3a4930907047a01980328920123f247c0e703ba87ab101a2d085bf0b7a156c1cb832a934c26a24d545750b1816502ca48b78b3d15d62bb437f86f40e06195c0821367⟩,
⟨2802,0x1baad916b1c1e0070,4,0x163045948b59355⟩,
⟨2869,0x37540fe07e03e01e00ea070830416e08003c81a80b004101b80c4052005,3,0x2bc454687be⟩,
⟨1910,0x36459760e404041ec0ea070830417c0b7054028013208703c8160082031,33,0xbf518d01d6093a12ac24fe49f063b0a88150a29c03b38b35160c4d309a88af2154a2f5c186065706701dd838c0b83003a309881c1037207240e845386f4⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨2725,0xd9109281fc0fc07c03c01d40e105402000f004101f00f0062028,34,0x4ed09b41044287c4f60a3114e020ec3b38ace0f122a7437d080d24b0494457a06f516fe2dec9b48b2515cc2d5859b916b26aa4d449a6062b0c844d389a91357⟩,
⟨2869,0x37afac6cd102f016e0a004d026412208704001f40f407401e00e0064024,12,0x1a222ea44a204e112aa03284110824074600745eb9251⟩,
⟨2900,0x1bd7ce809281f00f0075038417c0bc05b828013208704001fc0fa078035010407c03c01c00dc062029,39,0x14785fd03f11cba0f4841e88f20bd01ea80880a9f156e2cd425e04800e5c203432a934c26a24d545750ae6164a45bc59e8aeb184c2d6032b8104003a0c3019c133e268047048e71258⟩,
⟨2900,0x1babd9167404940fe07e03e01e00ea07082f81780b7050026410e08003c010407c03c01c00dc062029,15,0x26d09a88a1c13b44d3041c0793111a28ac5830b5416f62dfc92c1369⟩,
⟨2905,0x12504041ec0e105f02dc1600a004c824410e036,14,0x5fa8c680eb049d0956127f24f831d85440a8514e01d9c6130bd7⟩,
⟨1910,0x36459d00e404041ec0ea070830417c0bc05b82a01400990438160082031,29,0xb062698291c9a8916e16762bc85ab0a8d16a81ef85ac830c0cae0ce055287760e061bd037f88a7267c4d0038c0b83207040dc81c903a⟩,
⟨1910,0x6c8b3a023007b03a81c20c105f02f016e0a004c82480b0031,40,0x26ce2bac3bc077f162a1958583074c269845bc7e993511b6218f086a8e621cc04ab00d312b82214206443488790eec40e881c9037259e3f7038c0b8317ce1c64011871725c24d389a91357⟩,
⟨2924,0xdd584041e20c103c8160070037,4,0xef040f481f0b83⟩,
⟨2929,0x37afb22d6382000fa06903281840ac04101e00e0064005,7,0x26d050e80cc110803145551251⟩,
⟨2936,0x1bd7d9103c01d40e005402000fa07902c010407c03c01c00dc0640310140080024005,29,0x9d410420dc8387856a0dea2bac54e8a9316e21e7c3eb07df0f902d08315934e26a44d5c9aa8a6b165445ac59b9351269819089221251⟩,
⟨3045,0x3645ac703f81840be054,3,0x26d050f89ec⟩,
⟨1388,0x6eaf64410107503801820b705401e40b004101880a0024005,39,0x2bac54e856c106c2f9455a887d0fbe1eac3d18b7f20822dec5bc0b6c0e5a496092213691706165437f86f40e061d9c88e88a70c564d389a9135726aa29ac595116b166e4d449a60642⟩,
⟨2936,0x6f5f69db22d6382000fa079030816008203c01c00dc064005,9,0xb71153a1e7c3eb07df0f902d089aa9244⟩,
⟨3046,0x1bd7da76c8b58e0fe07e02dc100079030816008203e01e00e006e005,15,0x20d854e8be5156a21f43ef87ab16da2de0396925824884d545958b37⟩,
⟨3058,0x1b22d3688c041217e0b705801ec0e7070029810e08003f81f40ec07403801980ca05801f00c4040015,24,0x18ae3c644780ae411ee16f435d86c7162428dc41d083d0b1216145f280cb01984d489ab8a6b26a24d30083801d⟩,
⟨3058,0x1b4ed9169b734423010c88242fc16e0b003d81e20e006082f816e0a8050026410e08003f81f40ec0740330160082031,45,0x26609c20a886398c62250049d06cd0bd725604abc37c0e240e5c1ce41d10bf21284312440e010715842a7499f0fdc0e300074613134e26a44d5c2ca86ff0de81c0c3b3911d114e4d54535935126982c848d1124c⟩,
⟨3068,0x1b22d6385f82f808003f81f40ec07403080f807803b,5,0x9d417ca2088403080d⟩,
⟨3100,0x86441207d03a01840b005501e00e0064005,5,0x10607580e884ea00cc⟩,
⟨3117,0xd646a6f3442300bf05801e20e507002c012208003f81f40ec06102f016007c020,17,0x105e126e3ed468890b109c225085890503147825244d7883a0b12161496d9316⟩,
⟨3058,0x1b4ed9169b734423008083f01ec0f1070030417c0b7054028013208703c8160082031,52,0xd141a6c45d83ac104216104ea00cc17ca30b437c0bfc15462aa45f9121c244c493091592522486490891f923e0f561dd45a10b7e16f42f9881f0b21267c1c605c1801d269c4d489ab85950dfe1bd03818767223a229c9aa8b2b166e29ac9a8934c⟩,
⟨3124,0x1b4ed9085e01000790340160082037,4,0x153a2ad43d10880⟩,
⟨3125,0x41207d03a01c40d006501e00e0064005,5,0xcb0b7a03105580107⟩,
⟨3488,0x17c0b0038010007d03a01c40c205c02c00f0062020,3,0x1c2c4108584⟩,
⟨3058,0x3755b4ed9169b734423008083f01ec0e006082f81780b7054028013208703c8160082031,37,0x128924fa28d06398e0e09c2140c6d00b42243849305bd1242247e491061a0bd7061827bc1a50af217e44cf85c18c2626ae165437f8767223a229c9aa8b2b166e29ac9a8934c⟩,
⟨4962,0xd916b1c41216007002000fe07903a01c40d4068032816007803801900c4040005,10,0x38585850b7a2f9406580cc0736041c59b8a6b⟩,
⟨4968,0xda76c8b4db9d010c88242c014809b04581c00be050025812208804382000fe07903a01c40d405801f00f007603801b80c4040018,36,0x11e0314c0f6814f020c01882fd060125200e881eb0d3317dc033009f09760a3c2f944f609840a8c291441a8a9d26c4007c00e935226ae29ac4f7935526a24d3039a87ab⟩,
⟨3058,0x6c8b3a023008083d81d40e006082f81780b7050026410e07902c0104062028,58,0x3c40a9d17ca2ad44ec9368243847a88c711c824a42df89219242248248fc91f124417ae30d018609ef0dea0d28579103d20822fc857a11650ad829ac5958b3722d64d549a8934c0c5619081bf133e26801c5c5c18478003a30989a7135226ae165437f86f40e061d9c88e88a7⟩,
⟨2936,0x1babd916b1c2020fc075030416e07903801840b004101e00e006e005,12,0xe5a2de0575924416f62db0447136917062ca88b58b37⟩,
⟨4968,0x37afbaad916b1c1fc0fc07502dc100079030816008203e01e00e006e005,16,0x107c1eac5b6882515f62bdc57a136317cc49609288b5c16562cdc8b2916b⟩,
⟨4971,0x3645ac708083f01d40e006082dc0f207002c010407c03c01c00b8058005,24,0x4782ff041f124c24a448fc91f07ab0eea2d085bf0b7a26d040f85790b7814d62cac59b8b8300d41d9c88e88a7⟩,
⟨4973,0x1bab13384041f80c103c81a80b004101f00f007603801900a4024005,17,0x37201981e7c54983a30fbe19843ef0b420228491038d0b7b26d22e0c3b38104⟩,
⟨4974,0x1baad9103a81c007203501980c8060,5,0xaf4153a2ca45378a68⟩,
⟨4979,0xda803cc0cc064,4,0x153445b88a09137⟩,
⟨4980,0x37ae21504001e40e805a02c00f00700370190090024005,7,0xdcc066079f07461f7c3ef1244⟩,
⟨4982,0x6f5f7539d010a88402b810107e03c41c00c906082dc14008804381e40c205802080ec062029,52,0x18c049c45f702a218021478130050607e812b0269894907a420f42c485850bce27b03d0079c16da0dc85a109d907884dd038d8d97207c0df82ca86ff0e061d9c88e88a7020800741860338267c4d0040b8735234e473890f12580fbc49105c186f4⟩,
⟨4982,0x1bd7d9167402020fc07503801820b7050022010e07902c0104062029,41,0xaea26ec2ca4594137311e404449b7120f15262bcc54a0a920cc21f7855b011424882e0c3b38af526ce4db439a8655223a229c1bf133e26802c189a6135126d6195c32186450e061bd037f801d⟩,
⟨4983,0x37adba90bc03f81f808003c8160070037,3,0x1dd45bf0b7a⟩,
⟨4984,0xdd46b182f00ea07002a0100079039016006e029,12,0x15e62a7c594066c22dc1e7059609e2160c4d309a88661⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨4985,0xdeb6eab58c17808083f01d40e006082a00f207002c0104070029,21,0xb2915d44dcc54f866c207c1f209bb8b7a26f019843ef0b830ece44744538af526ce2c189a61351⟩,
⟨4986,0x37ac20c0be05701fc0fc07002000e807203681940c005401f00f007601c,10,0x41104d2101a256038e8b7e16f42cb05378735⟩,
⟨4987,0x37adba910a88302fc0fe07e02000ec07403901840a803e01e00ec064012,6,0x4f60373100c1c745bf0b7a⟩,
⟨4988,0xc803c419a0b00500274122087,3,0x2fa86888d9a⟩,
⟨4986,0x6f5b58d9a210a883041217e09403f81f80f107002dc1600a8050026412208704001e40e406502c00f807803b01c00dc052020,35,0x25242c4858513d80fb840e094426f827889bd937a24e817e493f85bd03aa13845e080cb00be033006503c5073c19b055a837e267c041000e8bd70e6a4838926121c⟩,
⟨4986,0x1bd6d636688432215106082440a15009403f81f80f107002dc1600a8050026410e08003c81c80e005801f00f007603801b80a4040010,35,0xc004a489880b1216142ed8a6f080c101059609e207dc2de85a103a200be07541e905e80f5204403388a9026f4041000e830c267c2c189a613510e6a49488e4121c⟩,
⟨4986,0x37adb22d63668849421910a88304122050a804a02020fc07883a81c00c105b82c01500a004c821c0f207002c00f807803b01c00a4040010,30,0x403054616fc2de824713660978032857a047a073c293459e8b2f165c2cb4510937a207c2e0c3b3911d02080074583134c26a21cd4929119b⟩,
⟨4987,0x9401e40ce03801b80a4048008,3,0x7542f40671⟩,
⟨4973,0x36459d008083f01d40e006082f016e0a8050026410e07902c0104062029,73,0xbee1cfc33e46330df21a22251040e0a9026f649d0944928224fe49f493e04e11782017c06503c5073c29bc5a10b1816f42ca4594116f167a2bac576937a240a46f8926124024864908920923f247c4de49bb136726da1cd440b8655160c4d309a8936b06fc1c605c185950dfe1bd03818767223a229c32286430cae041000e8bd706180ce099f1340⟩,
⟨4980,0x6f5f3a010107f03c01d40e006082dc14008804381f00f206a02c0104062029,64,0x180249c42830c6809a62fb84a489af0a3c16242c283f413d80f481b985e713b229bc3d587a326e82a745bf871a15d6205c5948b2a241e09049b98aea15282a4854a8aec06fc1c6003505950dfe1c0c32286430cae04101860338267c4d008e7121e02282ad800e87de0e5a1bd033092440ece44744538b83⟩,
⟨4980,0x6f5f6459d008083f81e00ea070030416e0a0044021c0f807902c0104062029,11,0x4d44579134c0f342c189ba12580ece44744538657⟩,
⟨4982,0xda605e010007f03c816006e029,4,0xcd82a7c3d18661⟩,
⟨4985,0x2150bf047010007f03b01c80c205401f00f007602000e805002400c,6,0x41e89ec09580dcc1300263⟩,
⟨4986,0x4580fe06102f806002e006,3,0x4f84f60546⟩,
⟨4985,0x86442a17e0ae04d825011c08b038010007f03e01e40e4067030816007c03c01d80e006e0290100060024005,20,0x9a6252450f083d0b1216149bd137913b20e8802f805b07a44dec2f4001f02081cd43d5921c⟩,
⟨4989,0x8140fe072030817c0a8012,3,0xdbc50f89ec⟩,
⟨3058,0x36459d011804041ec0ea070030417c0bc05b828013208703c8160082031,71,0x25242c4858526fa1a302de80cb01980e783360ab5153e4de490e11be244c4688907118e239049489219242248248fc91f137614de2df85750b1816502ca48b78b3d0e6a2bac5768655160c4d309a88af226ce4da49ba103d20822df49b68bd70618041032b83380c862fc81bf133e26801c5c5c18478003a165437f86f40e061d9c88e88a7⟩,
⟨4980,0x1bd7d916a6f3440f107003341780a8050021c10007f03e816008203e01b80c4040015,25,0x128924e428d09be06f8100c1e804da0a1d0b122f9427080cc01940f1499f0718003a4d389a9135714d64d4490f1258⟩,
⟨4980,0xdebed3b645a9bcd103d81e20e005f02f01700b7054028012c08704001fc0fa06602c010407c03c01c00dc062020,31,0x99028182a209c22fa89be12741b344abc37c0e240e5c1ce406293741284312440e0ac2153a4cf838c001d269c4d489ab935514d64d448d39251⟩,
⟨3068,0xd916b1c2fc17c04001fc0fa07603080f807803b,4,0x17ca27684030bfc⟩,
⟨3117,0x1bd7d91674046010107e03d81e20ea070030417c0bc05b828013208702c0104062028,55,0x4a389388d3318d036705f709760a3c26102a30a45185a2f5c37c0bfc15461ea8554937415e82dfc5bd8b2516ac40f081f133e26803f7038c0b83184c165437f86f40e061d9c88e88a717e418ac9a7135226ae4d548b58b3714d64d449a606420e2e48789289258⟩,
⟨4982,0x6f5f69db22d36e7404600e005c02dc13209204382000fa071033016008203c01c00c8062020,35,0x50c2a00db111da16144fa8d9418ae25083850b7111e0312440e011702562b0854e8c26003e00749a9135726aa45ac5359351269848789288bd706180d2899f1340⟩,
⟨4990,0x1ac8d4de6881820bc050026412c09104401f40c205d,7,0x4a2493e8a3418e638382708503⟩,
⟨4991,0x6f5f6459d011804041f00f007503801820bc05b82a0140099049021c0fa07802c0104062028,57,0x3d60c0210182c4814c0f3c2fc062989b412ec23c04ed097d11f636802c2058a26fc4dd82b50bd70e6a0c3057a06f506942c94573133e26803f7038c0b83184c007c00e85950dfe1bd03818767223a229c315934e26a44d5c9aa916b166e29ac9a8934c0c84473890f1251⟩,
⟨4992,0x1bd7d916b1c49410107f03e41e00ea03e81c00d406603080f807803b01c00dc064005,20,0x136828740660a2f0f40031455b880d17f82a745bf8aeb15e42e0c9aa8b2a22d62cdc9289258⟩,
⟨4982,0xdebec8b4db9d011804041f20f007503801820bc05b828013209204381f40d406602c0104076031,35,0x27685f28da00b122dfc9bf116517ae2bd0186137606944e0099f13401fb82e0c00e8c2626ae165437f86f40e061d9c88e88a722d629ac9a8934c243c49448200735⟩,
⟨4993,0xdebec8b58e08003f81f40ce06101f00f0076037,4,0xf542ff09289258⟩,
⟨4982,0x6f5f645a6dce808c02020f907803a81c00c105e02dc140099049021c0fa06a02c0104076031,39,0x3144826108d1cbc2508478094c11f616102c5137e17ae0c301a50af216fe4e048948ad526ec4b3c99f1340170630989a913570b2a1bfc3818767223a229c8b58a6b26a24d3090f1040⟩,
⟨4982,0x37afb22ce808c02020f007503801820be05e02dc1500a004c82480fa07802c0104062028,39,0x49d09488c681a662fc028f09760a8c29144bd05890b0816285bf937e15e42f5c37a86f826ec41009bf933e26801c605c18c260e324b842ca862b269c4d489ab8a6b26a24d30321121e⟩,
⟨4991,0xdebec8b58e0e004001fc0e8071032816007803801900c4040005,11,0x47c385070b0b0a2f9406580cc074629ac90f0107⟩,
⟨4994,0x6c8b58e17e0b0038010007f03881600a803e01d80dc062020,8,0x13681e80402883a0e1816145f28a6b⟩,
⟨4995,0xdebec8b58e0e004001fc0e206502c015407803801900c4040005,2,0x4eb937f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨3117,0x37afb22ce808c01f80f6075030417c0bc05b828013209202c0104062028,66,0x7f0c6518be31cc93a127e251c4a449480d3317dc291428f07880a5a2a749c1938217ae1cd41860b6d15e81bd41a5104022ca2bc85ab0b7b26ec30b492c121e234e4cf89a007181706007461305950dfe1bd03818767223a229c5f9071925c2008c315934e26a44d5c9aa916b16562cdc53593512698190838b8776⟩,
⟨4982,0x3645ac707002a010007f03e81c40ca05802080f807803801b80c4040005,16,0x1984e0890e039f24a4493c926924b0df4041c55b87350dea4d389a91357⟩,
⟨3117,0x1b22ce808c01f80f6075030417c0bc05b828013209202c0104062028,56,0xe161610516121c249849589298783153a4dd89bf0bd70618203437a834a16fc2bd058c103c208045945ab0b7a26d230b499f13401706007461305950dfe1bd03818767223a229c5f9071925c2008c315934e26a44d5c9aa916b16562cdc53593512698190838b8776⟩,
⟨3117,0xd9167404600f6075030417c0bc05b828013209202c0104062028,66,0x7f0c6518be31cc93a127e251c4a449480d3317dc14782a30a450f102a749c18bd727041cd41861258243c469c57a06f506942dfc9b48b2515cc2d5881f903d208230b45358b3722d64d549a8934c0c56190899f13400e302e0c00e8c26269c4d489ab85950dfe1bd03818767223a229c5f907760e321c5c9708023⟩,
⟨4996,0x1bd7d91668849410107883a81c00c105e02dc140099048821c0fa07803801a80c003e01e00ec070029,35,0x283c4de09be0966101840303d20f5417a054e8ab713b42cd425e0480101a2bd05bf8b25148e29bc5268a6d14d029ac5c18767223a041000e91ce24b040f881e0735⟩,
⟨4997,0x1bd7d916b1c1fc0f807502dc10007d03c01a80c204101f00f007603801b80c8052005,20,0x3aa017c5b880c50f4017e454e8bfc27022bd05bf8b2516ac2cdc8b59355020847049289258⟩,
⟨4998,0x1bd7d6366881e20b7058028013209104382000fa06503080f0070032,13,0x127426f849fc2708bc101940f144a200c5103800745eb9251⟩,
⟨4999,0xdeb81f40aa03c01c00c8048005,3,0xe8c4ed00cc⟩,
⟨5000,0x66881d40d005d02dc1600a004c824410e015,15,0x333c6880bef17d431a093a127f24f813845e080ca078a2f9c00e8bd7⟩,
⟨5001,0xdeb81f40be05b01f00f0076032,3,0x12002598809⟩,
⟨5002,0xd9001680ac054,4,0x143026f04df1359⟩,
⟨5003,0x1bd7d9001f40ce05f02a00f807803b01c00dc064026,6,0x1e904060f3c4e289c491ce⟩,
⟨5004,0x1bd7dd56b1b3441cc07c03c41d40e004882000fa07803501900c205801f00f007603801b80a4040005,27,0x24dc688904c2162251027089540a0628f02c4938b1b2e23c82f40110154c2a7c5798b2616762d588e0921e26a24e1c39a8104⟩,
⟨5005,0x8400fe072030817c0a8012,3,0xdc850f89ec⟩,
⟨5006,0xdeb83e01d40e004001fc0fa07803901a80cc06403081600a803e01d80dc040012,15,0x4e283d00a1d100c16249c68a9d15e82c945499373243c496057a8b58⟩,
⟨4986,0xdebec8b3441cc08083c41d40e006082f016e0b0050026412208703e81e00e006a02c010407c03c01d80e0052020,36,0x23260dd09bd0a1f13d80f4840307aa0bd04e385968b35097812004068b7f27184e1c9c3138527081cd41bf133e170611e000f8767223a229c082001d239c496081f103c⟩,
⟨4986,0xdebec8b3441cc08083d81e20ea070030417c0bc05b82a014009904381f40f006a02c0104062029,50,0x63830013b403300880be512f44dd02c4858415e82dfc9bf0b2516ac29ac59b916b26aa4d44903134c048019549bd0fdc0e302e0c613006a003a4d5c2ca86ff0de81c0c3b3911d114e1914321865717ae0c3019c133e2382487881f103c⟩,
⟨5004,0xdeb81940aa03c01c00c8048005,3,0xe8c4eb80cc⟩,
⟨5006,0x1b2003f81840be054,3,0x4e2850f89ec⟩,
⟨5007,0xdeb81fc0ba05b01f00f0076032,3,0x1200259080a⟩,
⟨5008,0x11803d81e20ee073832414c087,3,0x3c6462b908e⟩,
⟨5009,0x37afb4cd9066884600f607883a81c00b7058028013209104382000fe06602c00f807803b01c00dc052020,39,0x5305f808e012f007b447b806311e44e40589083a0f404e289c788c615580e8c9c409af0b1216149c7138c18922b1454f8c26003e041000e8bd723da487892c0a6f26a24d5440b8735⟩,
⟨5010,0x1b20ce807202c00e807283801a00b7058028013209104382000fe07502c0154090020,19,0x49d09488c680a2a2fc072d09780a8c23904bd05890b0827544ed8bd714de23c89a89355⟩,
⟨4986,0x1bd7d91674046010107b03c41d40e006082f81780b7050026410e06a02c0104062029,61,0x30013102524903083a0b1216144e1938e27240e8c9c40d97211823c855307aa02202aa49c88735102e1954579934c164c4d445378b3b26aa2d585b68b7b26f44b3c96d87180e2e2e0c2ca86ff0de81c0c3b3911d114e195c082001d06180ce099f13402382487892c103e207a0e2881e0bf2⟩,
⟨4986,0xdebec8b3a023008083d81e20ea070030417c0bc05b828013208702c0104062029,21,0x137e14562dec5ab0a6b26aa4d449a60b0626f440f481e0b83184c4d5c5f90bd706180ce099f1340⟩,
⟨5009,0x37afb22cd109283f010107b03c01d40e006082f016e0a004c824410e07d03c01c00c003e01e00ec070029,33,0xff3211a3978479011015462a7455b8b48166a12f0240080d16fe41005758ae6148e2ca89a88a6f149a29a05358fdc17061d9c88e8104003a47044060735⟩,
⟨5010,0xdebeb1b3440ea05d02dc1600a004c824410e08003e81940c205801e00e0064029,13,0x8f200a636504d7938800be2510062881c003a47b49289351⟩,
⟨5011,0x6f5f3440f807803a81c00c105e02dc1600a004c824410e08003e81e00e006102c00f807803b01c00dc052020,33,0x128919f449f46888c731c1c251027089540a0628f02c4938b0bd02a7c9c90aea26aa2c94573116f167a2bac5ac0c2617ae48784060817270e1cd4082001d⟩,
⟨5003,0x6f5f755b22cd107201f20f0075038016e0b0050026412208704001f40e006102c00f807803b01c00dc052020,29,0x8e40b0a425472f138b11e417a00880aa6153e2ba858c0b2922de2cf49c9135115d62bc89b38bd7238248784060817270e1cd4082001d⟩,
⟨2869,0x1bd7d91668849410107f03e41e00ea07002f016e0b0050026412208703f81f40e0066030816007c03c01d80e0052020,32,0x27141e8050e88060b122a749c68aeb15262ca85969373166a4e489c0037e267c2e0c3b3911d243c496040b8aec10184e1c082001d097812004068735⟩,
⟨2869,0x1bd7d91674049423008083d81e00ea070030417c0bc05b82c0140099048821c0fa078038016007c03c01d80e0052020,28,0x1cbc2fe8479051e26a214ac9c08110166a12f0240080d16fe4e2c820139327221cd4967932226802e0c00e8c260ece44748e09258⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨2869,0xdebec8b3a023008083d81d40e006082f81780b7050026410e07d02c0104062029,52,0x600048406383af13b403309c6920616fe25e811f8240208016242c20a2b164a4df858c0af214d62cdc8b5935526a24d3032a8b3516fa0df838c0b83184c01a800e9357114e165437f86f40e062fc832286430cae2f5c1860338267c4d0090f137a⟩,
⟨5003,0x6c882020f0075038018207c03c01c00d4060,7,0x40fc5bd8ae6148e29bc5268a68⟩,
⟨5010,0xdebed336419a212507f01fa0ea07002f81780b7058028013209104382000fe066030816007c03c01d80e0048020,39,0x49d469d0c6817de3dbc7c4101216d22c4841e883a16901e801d1938a12884e209c78949147826bc2c48585271c31249c60ac5153e00743b3911d17ae487892c08170e6a4d309a89355⟩,
⟨5011,0x1ac6ce805802020e005f02c0140096048822010e07f03081700b0020,14,0x93a129118d034cc5f8051e12f01518522897a0b1216102c50b83⟩,
⟨5012,0xdeb81740aa03c01c00c8048005,3,0xe8c4ea80cc⟩,
⟨5010,0x1bd7ce809283f810107c03c01d40e006082f81780b7058028013209104381f00f0070030816007c03c01d80e0048020,40,0x216440484a20b69129220f42c2938e272828f09c99139154c1ea8554939216fe4104575135516f62c945730b2622de2cf45758b5826802e0c00e8c260ece44745eb921e24b01cd4576880c⟩,
⟨5013,0xd6305201600a6050025812208804381a00c20580288124088029,10,0xa60bf011c025e00f688f700c6007c00e89af⟩,
⟨5013,0xda66b182900f907903a81b80cd05b82c0140099048821c0f807803a81a80cc06102c01500a2029,17,0xbd418ec272084a8e5e11e44e5462488c6157227145628a9f184c2f5c9a88b48⟩,
⟨5010,0xdebec8b3a024a0fe04041e00ea070030417c0bc05b82c014009904381f00f007002c00f807803b01c00a4040010,54,0x9030300138626200880aa9272a0e8c4a21388107425244d787a00b0a4e289c71394271e28f09c98aea16302db45948b2822de2cf45758af226ce2dec820103f27244e2c5768735102e20305c18c260ece4474082001d17ae0c3099f1340238247b490f1258⟩,
⟨2869,0x6f5f6459d011804041ec0ea070030417c0bc05b828013208702c0104062029,24,0x207e2c945bd8b1815e42cdc8b5935526a24d3032a9392166a4de89970718114e165437f86f40e062fc819c0657⟩,
⟨4986,0x1ac6ce804041c00be058028012c091044021c0fe07d03081600aa03c01c00c8048020,7,0x48649c9839e13a82768066001d⟩,
⟨5010,0x1ac6cd103c41820b0050026412c09104381f40c205d,9,0x127424fe4df0639894409c225502818bd7⟩,
⟨5013,0x1bd6ce804041e20ea070030417c0a004c825810e07802c0104062029,48,0x153e1ea855b880610444948926121924304e4c9c9138e26f4203439a8af30caa2c189a60b2626a229bc59d935516fc2de85ab038a207a40f081f07181706165437f86f40e061d9c88e88a7020800745eb830c06704cf89a01369⟩,
⟨5014,0xd6366881820bc050026412c09104401f40c205d,11,0x4a2467d127d1a2231cc707094409c225502818a3c⟩,
⟨2869,0x6c8b3a023007b03a81820be05e02dc1400990490160082031,63,0x2a7c55b87aa104420189261252243248609c99396271c4de84068b7a15d42c605bf1040207e2ca45238b28164c45bc59e873515d62bb432a8b0626984d44579139526ce4da459a8bd70618041032b8338185a2fc83b3911d0e061bd037f8595114e4cf89a0071817060074613071900461c5c9708776⟩,
⟨1864,0x1c107b02f81700b7050026410e036,5,0xe160e981d2095612b8⟩,
⟨3058,0xd6385e02020f207883a81820790350160092037,7,0x2bd08b2877216d81dfc5c19355⟩,
⟨3117,0x6c8b58f9d00b0038010007f03e8160092011,7,0x27505f285840b0a0d5c1988a6b⟩,
⟨4986,0x6c884961b60cf06683300f606d03641820be05d02dc1500a004c822010e028,15,0x43ac699863c17ee39d07080e1618e62f047ee0c26269c4d489ab8e73⟩,
⟨5011,0x37af9d00cf06703340e006d02f81780ba050026c12c09404702000c2058028006c022008,14,0x151019319f40b2473a051e1a6628f052285840b0a48788c68331⟩,
⟨4986,0xd9167404961c108083d81d40e006082f81780b705402801320920438160062028,60,0x23d40164920923e17e445945790a1426d24e4c1868357061832a05eb8bd6044c4de84780c1118262bd85358b3722d64d549a8934c0c5619081bf133e26802e0c00e8c26091639cc0d30be714324428514928e25584a0895c127e25744a2495c93481000403840c934e26a44d5c3a40fdc⟩,
⟨5015,0x3bc1b60cf066833019007f03d81e20e006d03641820be05d02dc1600a004d8264122087,13,0xd9c216843ac6340d3317ee39d070b0c7317822f5c7ee0c26⟩,
⟨5016,0x6f5f6459d00ef07042020f607883801b40c105f02e816e0a004d826412408702c00e8062029,51,0x27505f28b7f16f616102c28b2615920d5c088811011e00cc46088a6b166e45ac9aa9351269819ec19a833606184e5c81e903c207c4cf89a00718170600749a91357034c2f9c94712ac25044ae093f12ba24ea4af03df065e0e903f708e0921e⟩,
⟨5017,0x6f5f645ac70e083c01d40e006d02dc140099049021c10007902d016006e029,15,0x2c18478066d022230443d08a6b22d600749a913570f7c19783309244⟩,
⟨5018,0xd916b1b3442300db06783341980c805801ec0e006d03641820be05d02dc14009b04c824810e08002c00e8062029,28,0x132c13ec5340db1128826bc8758a4518cc31a06998bf71ce813847080e1618e62f045eb830c06761ffc9a61351267c3f7038c0c26⟩,
⟨5016,0xdebec8b3a02300e084041ec0ea07003681820be05d02dc14009b04c824810e05a02c00e8062029,46,0x71206011c2c07545e0806317ae23c0186065a0cac0ce458c0b251822304c9cc8b3722d64d549cd1398243c470497c133e26802e0c613135226ae06985f3928e25584a0895c127e257449d495e065e0e903f70082001d⟩,
⟨5015,0x6f5b6459d00ef07042020f607883801b40c105f02e816e0a004d826412408702c00e8062029,43,0x48709210c2d11e04ddc5bd0b7e18222d585958b3722d64d549a8934c0cf60cd419b030c272e40f481e103e267c4d0038c0b8326a44d5c0d30be7251c4ab094112b824fc4ae893a92bc0cbc1d207ee1369⟩,
⟨5017,0xdd56c8b58e1c107803801b40b7050026412408704001e40b405801d00dc062029,19,0x243891a023c248248f83d088f00cb41910323065618222bc8535916b00d400749a91357⟩,
⟨5017,0x3755b22cd108c03820f607803801b40c105f02e816e0a8050026412408704001e40b405802000e8062029,36,0x156a1f6c54802f90fbc198419d91c524801ffc583121b243448609a6139a26a24e649a7135226ae39cc43c81a617ce4a389561282257049f895d1275257819783a40fdc⟩,
⟨5018,0xdd56c8b58e1c106d03641700a004c824810e078,4,0x18262d588b59355⟩,
⟨1910,0x36459d011803d81d40c105f02f016e0a004c82480b0031,36,0x182645bc50a0aeb15da1958583134c26a24e689cc939726ce4da49cc137a034c40388850a29103239cc4348879166a1dd897c13401fb81c605c18be70e32008c38b92e1⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨2869,0xdd584041e20c103c8160082031,6,0x3b38b6c223a1bd04539037⟩,
⟨1912,0x6eac1fc0fc04001e40b0037,2,0x3bf8778⟩,
⟨4986,0x364610107b03c41d40c105f02f016e0a004c821c0b0031,12,0xef01d204348b350e2c40f481e103e1fb81c605c19360⟩,
⟨5015,0x1b2307e03c01d408003c8160082038,10,0x5558ae90f901f184470b7b0fbc49109b49360⟩,
⟨5016,0x1b2308083c01d40c103c8160082031,16,0x15d22b2c3cd076e0f301d9c88e904120724e5c37a08a7170649609b49360⟩,
⟨5017,0x6eac2020e106081e40b0037,4,0xef040e881c8b83⟩,
⟨5019,0xd9183c01d408003c81a80b0037,6,0x3d4937126de2ba48a6877f⟩,
⟨5020,0x36479d008083d81d40c105f02f016e0a8050026412408703c8160062028,26,0x478890e16363044535134f153c2c083158acd155e4e6c9cc8748221421a443c93981fb81c605c1914d246e4da49b0137a⟩,
⟨5021,0xd91eb1c1d40e005402000fe07d03881a80c004101f00f006e031,12,0x151e1e0c37d06f5149829a88a6935d24a249609b49360⟩,
⟨5022,0x5f010007d03d01c40ca03c,3,0x20905580ab7⟩,
⟨5023,0x6c8f5379a207e03041780a004c825812208804001cc0c2041,6,0x9bf088616724d745bd9360⟩,
⟨5024,0xd9183a810007f03e81c80e206a01f00f0076037,9,0xa8f273c1e0c406914d24a249609b49360⟩,
⟨5025,0x1b50d91e9bc3900f9075026412208704001f40e407103501980c203c,18,0x6490d9418ae39784a188f1103804ac0980ac3151e453400e925126d24d805eb934e⟩,
⟨5026,0xbe05801c008003e81c40c205802a80f0062020,3,0x36804ea09da⟩,
⟨5027,0x3647a9bcd107201f80f907803a81c00c105e02a014009904b021c10007f0350160082031,34,0x9d0878815ea4e349a793a2047e1bd49d0139f273a2f5c186034a0d8c1a68574837e267c01a800e921e24a249609b4935116f64d802ca86ff0e061d9c88e88a7⟩,
⟨5027,0x1b23cd107201fc0fc07c83c01d40e006082f01500a004c825810e08002c0104062028,14,0x4ef0a6a0f2618ac9d18767223a229c92c1369269819085bf9360⟩,
⟨5020,0x36479d00e404041ec0ea06082f81780b705402801320920438160062028,66,0x5228d330f1039d03628a8f18e61b04095880017be311c4780ae9269e2fdc7121352160445307e98b3321b0304c72f0e611cc649f894112ac251c28683a401a625744ae0807110a14522064739886910f24e8c5bf8b7b208040e081f87162738190432113401fb81c605c1914d17ce0074613135d24b04da49b0137a⟩,
⟨2793,0xd9183c01d4070,6,0x5950b0215f42c64574914d⟩,
⟨1910,0x19d011803d81d40c105f02f016e0a004c82480b0031,67,0x265827d894214ce43606d889af21d643ec5228c6618d034cc5fb93511ce813847080e16269831cc5e0927524fc4a08956128e14341ffc5eb81a625784ae895c100e221428a440c8e730d080c3043488790c88191819c865715d24e709bd121e26d24d809ae8776259e4cf89a00fdc0e302e0c5f38c260e32008c38b92e1⟩,
⟨4986,0x3645ac707001e40b4059,2,0x4fe0a6b⟩,
⟨5020,0x3757b22cd103f81f80f1075038016e0a8050026410e08003c816408203e01e00e006e031,25,0x13881b2e0e8c1860735102e04101a606550c844d28479134c26a24de84858b420f0c1dec99f0718003a4da45bf8b7b⟩,
⟨5027,0x6f5f69db22d63838010007f03e816407c03c01d80e006e005,16,0x136812b49c60107156e12004f50a9d101a2ff09c0873524a249609aa8a6b⟩,
⟨5028,0x6f5f69dac8d4de68836c0f607883a817c0b805b82c0140099048821c10007d0330184078038,16,0x18a4e207e687391b3438904a10c4910382b0854e801d184c49449aa9351⟩,
⟨5029,0x7203200f107283601920b00500244110087,5,0xbf818d032486cb908c⟩,
⟨5030,0x1bd7d9166883900f807b03c41d40e006082f81780b7054028013208704001fc0fa07802c8104062028,45,0xa1f0b0e241047c88f0274a2a8c55493a424e84ab093f927c26fc31d85eb86f827462bd05928a6b166e45ac9aa9351269818ac321133e1fb81c6000e8c26141a165437f86f40e064d389a913570ece4474453921e⟩,
⟨5028,0x6f5f69db22d63e6883900f607883a81c00be05c02dc14009904382000fe07d02c810407c03c01c00dc062029,27,0x4e944780aa302202aa49d2134c0caa4e8c38c001d26a44d5c8e092ac24f849d093f8c7617ae0c3019c133e184c28349aa8a6b⟩,
⟨5028,0xdd5ec8b58f9a20e403f01f00f607883a81c00be05c02dc14009904382000fe07802c810407c03c01c00dc062029,12,0x13fa20e05158af427482c945358b3722d62dec92c1369⟩,
⟨4996,0x6eaf6459d00e404041ec0f1075030417c0bc05b82a01400990438164082031,52,0x6e427a854988060a5614c42a3051e17f412f04430480270e4e489c3080d0e6a4e1032a8b0626984d449d2030c067004109d3139c24b02dec5bf936906fc4cf89a00fdc0e302e0c00e8c26141a1bfc37a0703164240f881e103d0ece447481b88a7⟩,
⟨4998,0x7203200f107403601920b00500244110087,4,0x17f032486340d97⟩,
⟨5020,0x1b22cbb07202020f1075030416e0a8050026410e07902c8104062028,32,0xcc41cd437c138624e8424093f927c186c2f78478090815ec29ac8b5935526a24d3031586420e30283437f8703269c4d489ab8b210ece447481b88a7⟩,
⟨5028,0x21d0e406401e40f107503601920b00500244110087,2,0x9c31090⟩,
⟨5029,0x3645ac710e872032010107883a81820a0048822010e07902c8104062029,22,0x331073515ec195458308f027482420535916b26aa1c6050686ff0e064d489ab8b210ece447481b88a7⟩,
⟨1629,0x6eab645a9a10e87203200fe07e03e01e20ea07002c0140091044021c100079030016407c03c01d80e006e029,24,0x24801c7432e8b4516f42df838d8a0f137826f8481890011e42bd859613a414de29345368a68141a2c189a60735⟩,
⟨1629,0x6eab6459760e404041ec0f1075030417c0b7054028013208703c8164082031,36,0x17ee3f4c63413a41b2e23c8484065d0caa4d309a893a524e84ab093f927c18ec2f5c186033827383f7038c0b83184c283437f86f40e0640f881e103d0ece447481b88a7⟩,
⟨5020,0xdebeea41fc0fc07002dc100068030816c0a003e01e00ec0700370148090040008,10,0x41e880a143e17e45b681d50ada49608e08735⟩,
⟨5020,0x6ea41fc0fc07002dc100068030816c0a003e01e00ec0700370148090040008,13,0x5f903aa20188de9252243448602c38a1d143e2de85bf139c⟩,
⟨1629,0x36459d00e404041ec0f1075030417c0bc05b82a01400990438164082031,51,0x4e709c5090211fe23e4334806311e44e9093a127f24f831d85eb830c02082bcc1a606550c842c189a5134c164c4d44537916e16764d541c50b560cba4e103b3911d207a40f081f1037267c4d0038c0b83003a309850688a70b2a1bfc37a0703⟩,
⟨4996,0x37560fe07e02000f207102780f8076037,8,0x1080262440687ab24b02dec5bf9369⟩,
⟨5029,0x1bd7da76c8b4db9d00e406401fc0fc07082c014009904382000f207102c810407c03c01d80e006e010,33,0x11715462db482f052c18d414785fc0bee18d00c146cb08f0120a1c6c92c001d141a4d485958b370e5c25d85df0bd706184cf89a0135713de4d549a8934c⟩,
⟨4996,0x6c8b4db9d00e404041d40e1060828013209604381e40d405902080ec06e031,43,0x490092a088f10802d144c4880d0f562de85bf13a515e845949c20976177c49d093f8c7617ae0c301a50802267c4d0038c0b83141a229c37f86f40e064d5c81c1039207445ac5958b3715ec4d549a8934c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨5029,0x36459d00e404041e00ea07083041500a004c825810e05902080dc062028,34,0x182927411e049fc4858ae418ec1dec5eb836115e41be037a9384267c4d0038c0a0d0de818ac9a7135226ae2a9438186ff114e40e881c903817064d449a60642⟩,
⟨5029,0x6c8b3a01c808083d81e00ea070830417c0b7054028013208702c8104062028,22,0x401034a0df00c305ac93a522d64d549a8934c0c844cf89a007181706309845386ff0e064d389a91357⟩,
⟨2050,0xd916b1c494101075038418207002c80f807803b,4,0x100445ac9aa8b83⟩,
⟨5030,0x1a9a0e406401c20b0050024411008703c81a40b2010,5,0x8f2060a242c5720a0d⟩,
⟨5031,0x37afba9da66c834d826707f03f018208003c81a00b204101f00f007603801b80b8052005,10,0x9c504050fa00f643d48a9f0e360450922072e⟩,
⟨4996,0xd9167404ce1c808083c01d40e1060828013209604381e40b204101d80dc062029,50,0x4c28840100c494891f07e3168a20343d58b7a16fc4e9c5750b1816522ca08b78b3d15d64d9c3bd93a627082e0c00e86f4207040e481d064515da20309a889781004195c38186ff114e2ef893a127f18ec28345eb830c06704cf89a00718⟩,
⟨4996,0xd91674039010107803a81c20c105f02f016e0a004c821c0b204101d80dc062029,19,0x2cf45758b2616a82d609c20aed10182e0c61308a70dfe1bd03819038207240e832b87be⟩,
⟨2900,0x36459d00e404041ec0ea070830417c0bc05b82a01400990438164082031,27,0x19b4338877b111c2d505791351269819549c20b590618195c19c13a5207440e481c133e26801c605c188a70dfe1bd0381865d⟩,
⟨4996,0x37afac8d4de7403200e006482c0140091044021c10006102d80f8076020,12,0xb0e26084a90976128436544d78c6618d015e490f11ae⟩,
⟨5029,0xce809281b00be050026412c091043816c07601b,4,0xa3c2fe825104bc⟩,
⟨5030,0x1baadbd83e01e408003e81840b603e01e00ec06401a,6,0x928047f1044202450e8b45⟩,
⟨4996,0x1b7bd9169b73a0101070030417c0b7050026410e07902c8104076031,46,0x92b847f107a202850f87ab16fc41045bd13a6274a4e1093a127f061830d85ef034a11e01c68331090826f42d7099f13400e302e0c6130a0d0b2a1bfc381935226ae1d9c88e88a726aa45ac5958b3714d64d449a60735⟩,
⟨5027,0x1b22d6384041e00ea07003040f0070035016407c03c01d80e006e005,14,0x9d18b7f16f6410081f936915cc2bac5790b8326aa2ca88b58b37⟩,
⟨5031,0x7203200e506c03341920b00500244110087,5,0xc8c17f041306330d94⟩,
⟨5032,0x1bd7d916b1c1c008003e81c40b805a02c8134078020,9,0x9e81368161c4e8094c103a29ac90f1251⟩,
⟨5032,0x37afb22cd103801820bc0540280132096048821c10007d038816407c03c01d80c4050020,29,0x63a01fc2fbc5f50c661b2825089d408f026fc15a82bb8718003a4d389a9135714d64d449a60642102e1cd493a127f18ec2f5c50691a7⟩,
⟨5033,0x1ac8d4de7401b00c905f028013209604381fc0c205f,6,0x60d851e12ec15184c20a45⟩,
⟨5034,0x6b23536190058028012208804381c40c2051,5,0xbf012ec31a04be89af⟩,
⟨5035,0xdebe7404940d805f0280132096048821c0fe05b01f00f0076032,3,0x120040513a5⟩,
⟨5036,0x1babd91674049410107503801820be05e02dc1500a004c824410e078038816407c03c01d80c4050020,53,0x97617e026240a6883418ae31244da0ac2139c1e202c393a911e024109d58af4164a2dfc81f904116f64ea092c121e26d24d005c1801f003a1d9c88e862b269c4d489aa916b166e1cd493e13aa24e849fc63b0c26141a2f5c5359351269819089ab8718⟩,
⟨5032,0xdebed3b6459d012503f81f80f907b03801820be05e02dc1500a004c824410e080038816407c03c01d80c4050020,41,0xb121e2820d08478c57189226d056109ce0f10161c9d488f012084eac5b693a824b048789a013520ece44749aa8b2b166e1cd493e13aa24e849fc63b0c26141a2f5c5359351269819089ab8718⟩,
⟨5035,0x19d012503801b00be050026412c09104382000fe07a03081700b605001f00f0076020,6,0x90e858708fe287c9d28735⟩,
⟨4996,0xd9167402020f607803a81c00c105f02f016e0a8050026410e05902080ec062028,59,0x2a7437d07832498494890c92180b0e4ea44780904275620349bf0b7e16f44ea0820103f15e82d588b293ac275449d093f8c7617ae0c301a513a327084cf89a00718170600746130a0d0b2a1bfc37a07030ece4474453916b16562cdc5358af626aa4d449a606420c564d389a91357⟩,
⟨5032,0x35919d00c805f02c011e07003041780a8050026412c09104382000fa079030816c07c03c01d00c4050020,22,0x28f0bee055431a016789af0c08161c34d8a2010422088256937e16844d0038c134e26a44d303210bd7⟩,
⟨5032,0x3757b22ce804041c00c105e02a014009904b024410e07902c80f807803a01b80c4050020,34,0x28f02aa17dc0b8063409af0b0e287825a883d143e1eac5bf904116f64ea09bd071817064d5c5359351269819088d7121e24a249609b4927424fe31d85eb8a0d⟩,
⟨5036,0x1ac8d4de6884481b60c804701ec0ea06802f81700b705802801220880438184078020,9,0xfcd19a203f85fb8bef17d431a05f3801d⟩,
⟨4996,0x6c8b3a010107b03c01d40e006082f81780b7054028013208702c8104062028,51,0x23c048213a9143e161c4d793ac26fc2dfc5bd9040207e2b989d41274255849f893f927c243c469c63b136917ae2bc837c06f5270829ac59b935526a24d303158642267c4d007ee07181706309850685950dfe1c0c9a7135226ae1d9c88e88a7⟩,
⟨5027,0x6c8b58e10107803a81c00c1038016407c03c01d80e006e005,7,0x19889d18a6b26aa1cd4576880c⟩,
⟨5032,0x3757b4ed9169b02020e006081e40c005902080f807803b01c00b8052005,20,0x141e26f04df04050fa00f643d48671153a045038d0b830ece4474453873514da29bc9221369⟩,
⟨5003,0x1b22cd107e02020f607803a81c00c105e02dc140099048821c0e006002c810407c03c01d80e005c029,19,0x4e449c593a826d22ca45758b18165429bc5268a6810184d309a893a30ece4474453801d⟩,
⟨5009,0x3757ac6cd103f01820bc050026412c09104402000f206a03201840b405602a010407803801b80c8052005,14,0x54a137b06e6017c44303a3272c2d085bd837e267c04108e09369⟩,
⟨5032,0xd6367401b00c905f028013209604381fc0c205f,6,0x60d851e12f015184c20a45⟩,
⟨985,0xdd5eb1b3a026708083601920c105f02f014009904b021c0f206102b015008203e01e00ec07003201700a4040010,39,0xaa809f013a13100f64338919323082a50256037406e40dcc41d083d10784ea03d58b7f20824e4408a1258235c1c689b4837e170611e000f801d0ece2f5c186133e268020309a61351⟩,
⟨5009,0x1bd7ce806401c00b0050024411008704001840b603e01e00ec04001a,10,0x4d7858718d0288050f0579090048788d70735⟩,
⟨985,0xd6367402020f007503801820be05e02c01500a004c825810e07903801840b204101f00f007603801700a4040010,42,0x92b883d08fe4ea040507ab16fc41045bd1391274c4e949c50b18165227888b78b3d15d64d9c1ec88f2121027a44e78b5c17061d9c88e88a724e849fc63b0bd706184cf89a00a0d0e6a2bb44061351⟩,
⟨5032,0x375624a08083c01d40c103e81e00e407002e01680b205602a00ec0700370148060024005,16,0x156e28bc549880d02202dfc20b9040240e2b981b78372271420308e09369⟩,
⟨5037,0xdebe7403200e0058028012208804382000c205c02c815c07c020,10,0x1548bee05c031a04d78587080a27a08d7121e⟩,
⟨5009,0x6f5f3a024a070036017c0b0050026412c09104382000c205b01f00f0076020,6,0x9c893a524e849fc63b0bd7⟩,
⟨5032,0xdd5eb1b3a010107e03c01d40e006082f01600a004c825812208703c01c00c205a02c810407c03c01d80e0052020,23,0x4ea09d68886270e4e585bd837e267c4d005c184780ece44744538104003a49d093f8c7617ae283439a9369⟩,
⟨5037,0x6f5c0b205501e00e0064024,3,0xe8c4e803c2⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨5032,0x6eaf58d9d008083c01d40e006082f81780b0050026412c09104381e00e006102c810407c03c01d80e0052020,45,0xbae17dc315c28f0ac5079217a030084ac11e40f5841e8902080a27a89c7138a275a2ba85928ae622de2cf45758b5816fe40fc82093a8272249608e711ae26d22e0c5068767223a229c082001d17ae203039a9351⟩,
⟨5009,0x6f5f699b20d4d67404941f807c83d81c00be05c02dc1600a004c824410e080030816407c03c01d80e0048020,23,0x3f507f98e24212a180447903d6120410144f5138a275a4e448e70767223a4ab093e0c7617ae30985068735⟩,
⟨5038,0x10007d03d01700b205501e00e0064024,5,0x124d10440e7c4e803c2⟩,
⟨5039,0x1b4cd4d07e01f20f605c02000fe07d03d01840bc05c02c815c07c03c,11,0x2d204110ff32498425492988f2107a24084f50a0d⟩,
⟨985,0xd9167403f010107b03c01d40e006082f81780b705802a014009904381c00b204101f00f007603801700a4040010,48,0x82e482c47c847e27564e949c513af271c4eb8406939616fc2de89c88aea1630410081f8b2916502c988b78b3d15d64d9c9d403d927164d449d18aed0e6a20307ee0b8308f030985068767223a229c082001d17ae0c3099f1340⟩,
⟨5003,0x3645a6d0b003801a209104001e40b2020,16,0xb0e26084a90976128436546ca08f012104de89a9135714d64d449a609af⟩,
⟨985,0xd91674046010107b03a81820be05e02dc1400990438164082031,57,0x8f012084ea450f858726fc2dfc5bd9040207e2c949c589af275848788d3936916302bc85358b3722d64d549a8934c0caa0f6493a12ac24fc49fc93e0c7617ae0c3032b83380c8a4e105aa065d26a44d5c9679322267c4d007ee07180e2e2e0c6130a0d0b2a1bfc37a0703⟩,
⟨1629,0x364797608083d81d40e106082f816e0a004c821c082031,12,0x6182d641a506f015d21c5881b90380e30229c37a1360⟩,
⟨2900,0x36461f008083c41d40e006082c00b203e01e00ec070037,30,0x85209441f6a25e04aa8b0d130a2c48412084010442018406876a24a249609b48b210f562dfc5a10b7b15c81dec38b103c207c2e0c81e9360⟩,
⟨2905,0xcbb038015009003c81a80b405902080e806200a,11,0xdc44f489cf047c29a859a0342067e1be0186037e⟩,
⟨4996,0x1a6c0540104074031,2,0x32a8642⟩,
⟨2900,0xd91e5d846010107883a81c00c105402801320960438164082031,41,0x9b513d2273c536135211e04e109c3127424fe31d85eb8b5916a8242c572077b0f0c22385bd871616fe40f481e103e259e4c5838c0b8300d4007450686ff0de81c0c9ae936926c01d9c88e88a7⟩,
⟨2905,0x36460fc07502000f207203881a80d004101c00dc064005,8,0x151e1ea408b87e416f645349b49360⟩,
⟨2905,0x6c8f58e101075038018207903881800b405902080ec070005,24,0x136227a03e807990f562dfc8208b5915c02bd45950a4c14ce2e0c9ae924424b04da49b00767223a229c4060735⟩,
⟨5009,0xbe02000fa079038818409a03c,2,0x40e8b42⟩,
⟨2905,0xd91e9b73a010107b03a81c00c105f02dc1600a004c824410e079038816408203e01e00ec070020,46,0x41d098927521eac5bf904116f64e444bb09421b2a365047813ac26a426d448409e9139e2d6438d13401fb82e0c00e935d234e494492c136926c01d9c88e88a726a24d3093f12ac24f849d093f8c7617ae30985068735⟩,
⟨2905,0x36479d008083d81d40c105f02f016e0a8050026410e07102c8104076031,31,0x4e7c9d0139d16fe2dec820103f0e2c2d644060718170630982ca86ff0de81c0c9b00767223a19744538bd706180d2899f134026a24d303210657⟩,
⟨5023,0x1b7ed91ea7439019007e03a81b00c9058028012208804382000f2071030816c08203c,11,0x4e9c552094315ea22089c8888e16f649449b49360⟩,
⟨1946,0x6c8f4de1c80c804041d40c1058028012208804381e40e206102c8104078037,22,0x3cc8af5143e1e685bf9041273e23c44da890813d2273c5c18a0d26ba491092c136926c04d3c9a9134e⟩,
⟨5023,0x6a773a019e05f028012c09104381fc0c205f,7,0x34cc5f8051e12ee15184c20a45⟩,
⟨985,0xce808c01ec0ea06082f81780b70500264124031,53,0x13a115ea1e2041c139f16fe2dec820103f0e2c1e68535134f16684d3837a8b5924e84a3893f927c18ec2f5c186034a15d22d503b3911d0cba49609b4936007b21c0c37f88a710d206985068776184c2f9c38c92cf25c24cf89a00fdc0e301c5c5c18023⟩,
⟨1629,0x6c8b643ac708083c41d40c103c01a80c205b01f00f0076037,21,0xab1153a2088516138124a228744048af416fe4da45bd8b25164c40f481e103e17062bd88b58b37⟩,
⟨1400,0xd91652039c10107503041500920430104062019,51,0x207c50e83c416fe2dec0b892512334410081f800a26d22b989d18af20cba26d03b3846208ca11b488e8a51100420003608691166e195c321864526a218d42bc0cea19d833ac9a60afc171c2e685d40b83114e165437f86f40e064d389a91357⟩,
⟨1817,0x1b2208083a81c20c105401e40c005802080ec062005,30,0x54e878214f027bc57a116515e42cac59b916b26aa4d449a6064215e21de05c186ff0e064d389a91357207040dc81c903a10181d9c53808a7⟩,
⟨1910,0x36459a212503f81f80f807803a81c20a804c02000f006a02c010407c03c01c00c4040005,10,0x5931369167a46685758aed01f6195c5528b58⟩,
⟨1922,0xdd5e6881fc0fc04c02000f206102c010407803b01c00c4040005,18,0x17a8aaa0e1e20903eb07de012003ec4068b4208984944922119a16fe2dec9b48427⟩,
⟨1946,0x1a6ccd109282020c105402600f206a02c00e0040005,13,0xe50cd849088df07d82330465c8ca010401f619085c18427⟩,
⟨2801,0xdd485e01fc0fc04001e40d00670308160070019,4,0x15a82db44fc044c⟩,
⟨1817,0x1b22cd104041d40e106082a013005802080ec062005,41,0xad417f849309290b7e16f448fc91f124415e22a7453c09ef15e845945790b2b166e45ac9aa935126981e683c107190eec20305c18427114e165437f86f40e064d389a91357207040dc81c903a⟩,
⟨2680,0x1b22cd107202020ea07083041500980438160082031,45,0xc921510365862b8a7015c823c011307dc0ece1f2007f8050111c1dd4922119a164a2dfc5bd936916302bc859b916b26aa4d449a606f827081bd438c933e1706229c2ca86f4269c4d489ab801d207040dc81c903a⟩,
⟨2900,0xd9104041d40e106082dc150079038016408203b0188064024005,34,0x38e839f16842de8594116f06ca2bac0de136707324da41d3044502080180321134c26a22bb44010b830dfe1bd038180c9206e40e4406072e0ece29c023688a7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨2900,0x6c882020ea070830416e0a803c816408203b0188064024005,36,0x24801c743f187ab168427bc5bf0b7a15e81c6c594878513682cac59b916b26aa4d449a606420cae2d50397076714e01198231846d1706229c37f86f40e0640e481d080c⟩,
⟨2905,0x6f5f6980c105b82a010007f03e81e00e406002c815808203e01e00ec07002900c805c024005,18,0x1b693890cd24e1c41e81bb0e5c10203b38a70114e032403001042334470492c080d⟩,
⟨2900,0x36459a208083a81c20c105b82a013005902080ec062005,46,0x54f8ab703be208840309ff14022d640d6804f101a496092891c123342ba85bf8b7b26d22c94592116f167a2bac576810400c0195c5528b5816a820301bf133e1706229c2ca86ff0de81c0c0648427207040dc81c903a⟩,
⟨1925,0x1b22cd107202020ea070830416e0a804c021c082031,29,0x76714e01e14233046308da2c9458c0af2166e45ac9aa935126984e1037a8b5414f040dc81c0b83084e229c37f8703269c4d489ab801d⟩,
⟨2680,0xd916b1c2020f107503801820b703c816008203e01e00ec070005,5,0x136b207a2c8434f86ca⟩,
⟨2900,0x6c8b34410107503801820b705402600f205802080ec062005,47,0x2df89c11041243849485bd1242247c491061a09ef15e429e05a109d915e80e708b2840800c415b01c1005001f61f745958b3722d64d549a8934c0f342d701bf133e1706165437f86f40e0603242138767223a229c4060735⟩,
⟨2905,0x6eaf34426707f03f016e09804001c00b004101f00f007603801900c4040005,25,0x138906de20188e1040807d80bcc4ed0b2d0704024007d80bd24b046685bf8b7b26d20df899f00c9084e1d9c34f86ca⟩,
⟨5025,0x334410107883801820b705402600f005802080ec062005,42,0x403138e03be27688df0a9101880e789290b7e16f4465c8ca91942334041003000fb0c844d309a88a6f16764d545ab0b59071440f481e103e16422e0c2ca86ff0de81c0c0648427223a229c4060735⟩,
⟨5032,0x6eaf34426708083f01e00ea06082dc15009803c01c00b004101d80c8062005,21,0x135126aa4d305730642165a03ec82000bd23342d649b48b830b2a1bfc37a07030192109c3b3880c⟩,
⟨5032,0x6c8b34426708083f01e00ea06082dc15009803c01c00b004101d80c8062005,43,0x4e3841e81df13b420348df0a9101880e789290b7e16f4465c8ca91942334041003000fb163041003210b291650291c593134c22de2cf49a88aeb15e44d9c9d40b830b2a1bfc37a07030192109c576880c⟩,
⟨5032,0x36459a213384041e00ea06082dc15009803c01c00b004101d80c8062005,18,0x321134c01f64d448cd135526d22b985930b3d15d62d6081f93a815da165437a080c⟩,
⟨5035,0x1babd916b1c1f80e004001c40b003e01e00ec0700370188080032014,12,0x7d826d01c113a20ad4494490f119a16f64da439a8a6b⟩,
⟨5038,0x37afb22d63838010007d03881600ac03e01e00ec062020,7,0x26d09d1056a0e6a29ac90f1251⟩,
⟨5039,0x6f5f69db22d4de68849423008083f81f80f907b03801920b805b828013e09804902380e205802080f807803b01c00c4040005,54,0x7368e771d44425c4a1127112ec369c5b4894c18d02610522908d0f1216102c5058915462a7427089d5270603589c10b6d275c2d2005e9258243c1c609ab873506180d2899f135522d629ac113005007d80e083c08b2b10182cdc9a88b830192109c3b3911d⟩,
⟨5039,0x1b22ce808c02020fc07b03a81820b7054028013009202c0104076031,68,0x91c12f01330a2808f646708d10da724a6423489c078915462a749bb080d16fc2de89d78bee0a3c016c05b838800a01e0457a104022ca2d589d58fdc1706165437f86f40e064d489ab80c90ece2030186034a26aa45ac5958b3714d64d449a606420cae4ea09d08b540e6a4474453801d0f0a15e02138db4267c4b849a012cf⟩,
⟨5039,0x1b22ce808c02020f6075030417c0b7054028013009202c0104076031,57,0x128e24e234cc6340a450b1416245f709d508121478113138207040e2002800bd24b048788cd0b7f26d22d5881f9041275e29ac9aa935126980c30321034a0cae4ea09d08b540e6a1c605c185950dfe1bd038180c9003a1d9c88e87850af0109c6da133e25c24d0096788a7⟩,
⟨5040,0x3645ac708083c41d40c105b81e40c205802080f807803801b8080032005,23,0xe781ff0062070406e88cc07ab1684490891f8b7e16f44ddc9b40b6c207a40f85c180c926aa2cac59b8b5c⟩,
⟨5041,0xd916b1f34410107503801820b705402600f207002c0104062005,17,0xfb233415b09b48af227600df899f04270b2a1bfc37a07030ece44744538a6b⟩,
⟨5042,0xd916b1f34410107883801820b704c01e00b003c01c00dc040005,22,0x2c48a1d17ca26d01f609da070402f490f119a16fe4da45bd8b56207a40f081f0b830192109c9aa8a6b⟩,
⟨5039,0xd91674046010107b03a81820be05b82a01400980490160082031,51,0x162450e8be513684e1c1f60b7f16f6175439c0382208040fc05e921e23342c949b48b1815e44ec89d88a6b166e45ac9aa935126984e1037a93af1706165437f86f4269c4d489ab80c9003a1d9c88e87850af0109c6da133e25c24d0096788a7⟩,
⟨5041,0x3645ac708083c41d40c103c01840ac05401f00f0076037,4,0xcba26d09aa880c⟩,
⟨5043,0xdd583f81f80c105b82a0100078038012008203e01e00ec07003701900a4032005,18,0x4200acc159423a01d381bb018a203492c11c123342dec5bf9369019220300300104⟩,
⟨5044,0x37afac6ce807201fc0e006c03401920c105f02dc1600a80500260122087030816c08203e01e00ec070020,31,0x312c5d50c9224e22b90634051e081213840dd843a038206b41c891c1235c46680648767223a229c39a8060084e4d00082064226984d4400e8bd9⟩,
⟨5045,0x6d3358c1c80bf83801b00c105b82a011008704001f40c205e02e012008203c01c00c8040019,20,0x11c82b902c38aa603784870062125224ac494c0648767223a229c03001040c844d309a8801d⟩,
⟨5041,0x1b22ce807202020f107503601820be05b82a014009804381e00ac0540240104076031,53,0xc0035a1ea82008806276a4e3850e8b7e16f44ed05798b2617b2365c9c50b3b06182d581a613b300c019089a508f226984d449d8838a207a40f081f0b21267c1c605c185950dfe1bd038180c9003a1d9c88e88a708a8109c34f86ca10181cd43c29340⟩,
⟨5043,0xdd5ec8b58e10107803a81c00c103081640ac05402080ec062005,23,0x1c302c38805271e287c5bf904116f615a84da13a31706165437f86f40e061d9c88e88a70e6a487892c1369⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨5043,0x3757b22cbb08c02020f607803a81c00c105b82a010e05902080ec062019,58,0x5bd856d208223900ee912913044e285650ad512f02b984740bc01fe62f645560ae416900e9818601bb01de04100300705011823b0321134a11e44d309a893b3238246689b492cf26443f705c185950dfe1bd038180c9003a1d9c88e88a708da1168232846208a828344060735⟩,
⟨5044,0x37afbaad916b1c2020f0075038018207803081640ac05402080ec062005,26,0x3860587100a4e3c50f8b6d208040fc2b50b5613684e8c5958b3726aa2e0c2ca86ff0de81c0c3b3911d114e1cd490f1258⟩,
⟨5044,0x6f5f755b220fc04041ec0f007503801820b705401840b204101d80c4032005,31,0x3fcc5930ae416900e9857681bb01de041003007050c844d289a61351276847048cd0fdc0dfe1bd00648767223a229c506846d08ca11884060735⟩,
⟨5045,0x369db2111805f81f20f606482dc10e08003f81f40e205e02d80f8076037,8,0x1e32423c62b8c4916242b084028783⟩,
⟨5027,0x6f5b755b22d6388c02020f607803a81c00c105b82a010e07803081640ac0540240104076031,39,0x1c2c2c38a2c2438493092b1253276a287c50e880911e02df85bd0642208040fc57a065716ac45944da13a316562cdc8b593551706165437f86f40e064d489ab801d0ece4474453880c⟩,
⟨5027,0x1b22ce808c02020f6075030417c0b7054028013008702c8104076031,48,0xe3a0e7c5a40ff3212a4e285bd0aea163040fc5948b2616500e9857681040e0a23b0321134a11e44d309a893a327684ecc9d8873510184c8899f0fdc17061bfc37a070301920074236845a08ca118822a0a0d0f0a4b3c2139340⟩,
⟨5041,0x1b2108083c81e20ea06081e00e406102d80f8078037,22,0x54e87aa15622bd041e8822145a28ac5110a1f24b0494450e8b7f26d22dec5ab0b25207a40f081f0b83⟩,
⟨1400,0x6c8b3a023008083d81d40c105f02dc1500a004c0248082031,53,0xa9d0f542adc575883d145e28ac5110a1f143a2dfc5bd9040207e4960592936916302bc89d88b2a13682cdc8b5935526a24d309c206f527461188232846d08a828349d78767223a1e142bc134e26a44d5c96792e11b684cf85c184272680229c37f8703⟩,
⟨5027,0xd9184041d40e10608104062019,11,0x1d9c53806f008da4e6038b10372070229c37a1360⟩,
⟨5016,0xd9184041d40c103c8160082031,3,0x2cd49cc1360⟩,
⟨5021,0x6c8f3a194808083a81820be05e02dc1500a004c0160082031,50,0x9c68788047e4e749d00a8f0d8c1a6841f0ab713b42ba45bf8b7b2078410081f871627304d449a604080c842cb41c100fb017a0324035001e08780df899f0718170645342ca86ff0de81c0c8cd125826d24d803b3911d2746109c9a008a7⟩,
⟨5039,0x6c8f2900ea070030415009203c8164082019,17,0xaf5088e2ca831a8a4b14a02bf05c7045414d411b49ae936926c044744538a0d⟩,
⟨5043,0x1bab07e02000fe073030816408203e,5,0x9fd1078221892c1369⟩,
⟨5044,0x6c8c1d408003f81f40e407101f00f0076037,2,0x9d0080c⟩,
⟨1400,0xce808c01ec0ea06082f81780b70500248082031,54,0x547878811044e344da823f26a427789a706f527684ecc231046500d4115000f0b8e0e941b1834d065715d22dfc5bd903c208040fc38b13af141a4e743b3911d27464960928936926c04d742bc07030dfe229c1bf07171b684cf85c18023229a109c1ec9340⟩,
⟨1866,0x6eaf3a024b0db06401fc0fc07d03d81c20be05b82c013008704001e40b0005,10,0x18387470ece15343bc044f084e4d008cd1369⟩,
⟨5021,0x13384a02300f807803a81900a803c01c80e006a02c00e0032005,15,0xfec0ea810401a019a4031864215d423c89a60b2526a245b89aa8ae6⟩,
⟨5021,0x99c25011807c03c01d40c805401e00e006a02c00e0032005,4,0x167a4e745758b58⟩,
⟨5039,0x1af4d63e74033c0e106082dc14009104380dc032017,7,0x34c85f7051e13ca0fa01f60409⟩,
⟨5045,0x353824b08c032015005801c006402c005,6,0x32108f0042603400d780c9⟩,
⟨5021,0x6c8b3a024b0e085f825011807c03c01d40e106082dc1500a004c02000fe07802c00dc062005,30,0x9ce883e08001958321134c26a24ebc20413b51aee0c302a6844a0f7c4cf838c042726802064807128e173e4ae07398a19221428a49a91357⟩,
⟨5021,0x6eaf6459d012587041fc0fc07d03e01ec0f007503841820be05b82a01400980400160062005,41,0xae626aa2cf49a88aeb26980c343158642088c15341b083070e8e1d9c9ce8b580e9449608e0919a16fe4da41bf133e0e30109c9a012ac173e4ae0739927525784d20400134e26a44d5c40c900e⟩,
⟨5046,0x37afb22ce8092c3820ea070830416e0b0054028013008003c816006e005,29,0x6680c8423c89a6135113f04ebc20413b51aee0c302a6924423344cf8807128e173e4ae07398a19221428a49a913570f7c11282139340⟩,
⟨5047,0x1bd6dd56c8b2ec26712587041fc0fc07803a81c20da05d02a014008003c81c00b003a01b80c4032005,31,0xfec0d781d5233046f83341242248223c89bb8d7716500c308b78b3d067604101098aeb15da1ffc3210b0626984d4457907181ce603249b3844a⟩,
⟨5039,0xd916b1f3a024b0e083f81f80ea070830416e0b0054028013008003c816006e005,25,0x13b5275e35dc186054d233049089bb8b2b166e4cf8807128e173e4ae07398a19221428a49a913570894109c9a013b6⟩,
⟨5039,0x1baad9167404961c107f03f01e00ea070830416e0a8050026010007902c00dc062005,15,0x1958321134c26a24ebc9db93b6267c1c6021393401032442880707be⟩,
⟨5046,0x37540f807803a81b40a803c0168074031,9,0x65615da1908583134c26a24d545ab0a14⟩,
⟨5047,0xd3767f815007101d00c4024011,3,0xc3419c8361⟩,
⟨5021,0x36459d012587e838210107b03a81c20c105f02dc1500a004c0160062005,38,0x19d87ff0c844d309a88af2276e0c1c3a38767275e4ed89ce9000207440e481b903806fc4cf89a00718170628a488512ac173e4ae0739927525784d20400134e26a44d5c40c900e⟩,
⟨5039,0x6c8b3a024b08c038015005801c006402c014,8,0x26984d443210a6b0426110c0d78382⟩,
⟨5048,0x37afb22d63e7404960e002b0074032005,4,0x1b026d05358a29⟩,
⟨5049,0x6f5f6459d0125838016e0a804c016006e005,32,0x118626f81d1806f141e12640cf134701e003ec08202130ffe19089a6135127700ff826303e807d84ebc8cd048b103228a4885100e019211282139340⟩,
⟨5050,0x6c8b58f9d012585e4130079030816006e005,18,0x1d609d90a0026d02630066071203680281198248448fc51480c90894110c2139340⟩,
⟨5051,0x37adba90bc04041e20c103c8160070037,4,0x26ee40f481f0b83⟩,
⟨5050,0xdeb6c8b58f9d012584041d40e006082a013007902c00dc062005,23,0x2bd031589ef0cb42c609dd87a1277445945358b2b166e45ac9aa8b8314524d389a913570894109c9a01369⟩,
⟨5052,0xdeb6c8b3a026708083c41c00c105401e40c005802000dc0620290120064028010,21,0x3fb03aa4ebc17c9198238a46f89211241247c4eec5960a6f149a20649a7135226ae11281098879⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨4984,0x37adb22d6367404ce10107883a81c00c105401e40b004001b80c4032005,19,0x4de09dd87de2484466007813bc17060324225010406761ffc40c900e10f219089a61351⟩,
⟨4984,0xdeb6c8b3a026708083a81c00c105402600f205802000dc062005,39,0x1f6c55a82f901ca49088e291be2330465c8ca00f014de2c60594916f167a2bac9bc033b0cac04103ff8642160c4d309a893ba170620648070879269c4d489ab844a084e4d009b39369⟩,
⟨5050,0xd916b1f3a024b08c038015009803e816006e005,19,0x3f44ed026609f014004da04c600b60fb006d0050275e28a4064844a088629ac2139340⟩,
⟨5052,0x33a024b0be05801c008003f81f40e206102c0154062020,6,0x263054609f016249d109d4⟩,
⟨5053,0x3591a6d0c802c014009104381c40c2051,6,0x5ec88f027544d309a908fb⟩,
⟨5050,0x6f5b645ac7ce8092c2020e006082a013007802c00dc062005,35,0x14c0263083a0a061c302c485850f402f944da13bc243449309291196232a46509dd0af216fc2de881e1040207e110c5ab0a6b16562cdc9aa8b83084e4d005149369⟩,
⟨5052,0x8242c015007002000fe07d03801840b00550100050020005,9,0x3001308048409185840b120eb04ea09da⟩,
⟨5054,0xdeb6b1b3a024b0c804041e20e006082c014008703c01c00b00380148064020005,32,0x1a2213844a20bea0a0625244d785890b0a4e389de121a240a46588cb919501e0110c5378b7e16f42d581c5103d207840f85c180c926d20c3099f1340⟩,
⟨4984,0x1b22ce806402020ea070030416e0a8050026010e05802000dc062005,58,0x68884e112882fa82818949135e16242c2938e277848689029196232e46545bd0b7e163003c02218b281652291c8b78b3d208040fc5758aed276c4ef8186033b0cac1ffc3210b0626984d449dd137826ce4da49dc844a0f7c4cf838c0b83103228a4885100e10f203242139340⟩,
⟨5055,0x37afb22ce8092c36c19a0c803d81c00be05b82c01500a004c021c100079030816006c005,30,0x1fa89af128431a05ff0bf511e04d303ac064208120c3007813af0a9a0384227933e1ce6442880700c926a44d5c3a3919a243c110c2139340⟩,
⟨5056,0x6f5f6459d0125888436c19007b03a81c00be05b82c01500a004c021c0fa06102c00e006c005,19,0x13845f60bf504cc1d6002d8409061801409d7854d267c4038064919a234e110c2139340⟩,
⟨5057,0x1bd7d916b1f3a024b07002000fa0580188064022005,10,0x1330072098c02142458a290192469c2218a6b⟩,
⟨5058,0x1bd7dd5ec8b58f9d0125888436c19008083d81e20ea070030417c0b7054028013008702c00d8062005,28,0xb122f944aa00c712842ef418613c12698190822307ef27802dec5bf903d207c4cf838c0b8301924d5c3a3921e088629ac2139340⟩,
⟨278,0x37afbabd916b1f3a024b11086d833419008083d81d40e006082f816e0a8050026010e05801c00d8062005,31,0x250808b0bfe207e23c09a60b7b00c218ac321030c27800140078054d267c39cc885100e269c4d489ab919a0886109c9a013bf14d62e0c38c13c2⟩,
⟨5059,0x6b235379a20ce02f014009404881f40c205d,3,0x138451a0503⟩,
⟨5060,0x37afb22d63e74049619c0cd06402020e005e02a0140094044021c0fa05801880a0032005,23,0x18e85f78bb118d016289e1830c27824cf89a00718170639cc885100e269c4d489ab921e088629ac9a60642⟩,
⟨278,0x37afbabd916b1f3a024b11086d833419008083d81d40e006082f81780b7054028013008702c00d8062005,43,0x13189dc054613d816149de830c276e2b985bf903f20822dec9e2062b0c84111808b13c206fc4cf8944934810004d389a91357103240383a38e160e983f7090f1355166e110c2139340277e29ac5c18718⟩,
⟨5056,0xdebec8b58f9d0125888436c19007f03f01ec0ea07002f816e0b0054028013009104382000e205801c00d8064005,30,0x9ca049d17ca13842c2058517d82fd49de875816da018832104092780014007813af091640380649357233448785958b37088629ac2139340⟩,
⟨278,0x1bd7d916b1f3a024b11086d833419008083d81d40e006082f81780b7054028013008702c00d8062005,47,0x13189dc054613d816145b693bd2788190822313c006184edc58c103c208040fc5948b56022c4efc2218a6b16562cdc9aa837e267c1c605c1842726804a249a40800269c4d489ab8819201c1d1c7e98e160e721d307ee121e⟩,
⟨278,0x6f5f6459d012588c038210107b03a81820be05e02dc14009802c00d8062005,56,0x1de834908948c5f18c82b906248bee1d3207543ac08c80a3c0fe8204830c00de06780d893af06764d1c0820213088c1ffc321134c26a204588e0919a267c1c6040c900e25724a0893a92bc0192109c9a0139d0e2e4ca03a38fd31e0c3f503a60fdc25582e7c95c0e73⟩,
⟨414,0x1bd6dbded3b645ac7ce8092c2020c105402600c205801c00c4022005,41,0x3ac13a823104da0a9d13e81f583ef8b420fa42de850a0b7e207a40f081f124215e446608ca93b70a9a0df899f0b8314524428064842726804d20400134e26a44d5c40c900e26d24d545958b37⟩,
⟨5055,0x37adba9ce809983f419008083f01e20e0060828011008703081700b004001880a0040010,20,0xb12261090e0979238c42888000b7e05ec2ef481f0b210e302e0c885100e10f20c3099f1340⟩,
⟨5055,0x37adb22d63e7403f410107e03d81d40c105f02f016e0a805002600b004001c00c4050005,61,0x4e117d82fd4133075800b6102402813af232c468890d12190b084ef457913bf27862de85c1900e25124ae406487670e8e38585958b370886109c9a606420618067857a11651fa61d309bc127525784ab05cf92b81ce64da457b062b269c4d489ab935514d64e7443487181fb821e499f1340⟩,
⟨5056,0x3645ac7d36e74049619a0c804601c00b0054028012208704001e40d005802800e0032005,20,0x7ea250890e0bfe248423c020100e1275e39cc80700c914324428514935226ae110c535934c⟩,
⟨5055,0x1bd6d916b1f3a01fa08083d81d40c105f02f016e0a805002600b004001c00c4050005,49,0xab5153a1f6c226924223304f004f793bd14282bc881f903d277e0c300cf0af415ec18ac321133e1706109c9a0128214324428514934e26a44d5c9aa8a6b22ca3f4c3a61378273a49d495e12ac173e4ae043487181fb839cc43c9369⟩,
⟨5056,0xdeb6c8b58f9fe10285f02f010106082a00c205a02c00e8070031014804802200a,27,0x27d04da07df13a82d085160b7a16ac2df857d8af7207a40f081f023c15e40cd419b13b717064d389a9135726d24d545958b37⟩,
⟨5058,0x6eab645ac710285e026010107e03c41820a802d016008003a01c00c4052010,11,0x1f4817c8b56207840f85c1934e26a44d5c9aa8b37⟩,
⟨5060,0xdeb6c8b58f9a210286703201780b004c02020fc07003041780a8050025010e05a02c010007403801880a4040010,17,0x13c30b084d309de865615e44f085bd071817064d5c9b48b2b166e29ac186133e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨5055,0xdeb6c8b58f9d00fd04041ec0ea06082f81780b7054028013005802000e0062005,64,0x28e11340ea86460cb42d58579103f207a4f109e0121a248447148df124c236a46588cc1197232a4650078010404264efc1bf133e1706092424592892572007c50c910a14524d20400134e26a44d5c40c900e1c2c1d309bc127525784ab05cf92b81ce64da49aa844314d64e7443487181fb8109c9a00879⟩,
⟨5055,0x6f5b645ac7ce807e82020f6075030417c0bc05b82a014009802c0100062005,64,0x1b302ef085b0942128a207492612190b084ef49e1830c276e2bc88000b7a269840f0820103f0c842d58223044f0fde1f989df844314d62cac59b935506fc4cf85c184272680442894492b9269020009a7135226ae206480707670e8e38583a61378273a49d495e12ac173e4ae043487181fb839cc43c9369⟩,
⟨5060,0x19d0133092c3f419008083c41820b00500244110087,11,0x31a05f80d9c216c42888000bbd207a40f8885100e⟩,
⟨5061,0xd3708142f013005402000fa079039018408003a01880a4032010,3,0x113017c8446⟩,
⟨5006,0x37adba9dbdec8358da6ece806402020e006082a014008804381f40e405802000c4032005,41,0x944177825504d785890b0a4e389de0b7e20802c989e28718170603249b4865606180cec3ff8819201c4cf89a00443232846548e29205232e49088cc121a232c03c05378879088c19089a61351⟩,
⟨278,0xd91674046010107b03a81820be05e02dc14009802c0100062005,66,0x55a87db01ca0be49db103f16f44e3892111c5237c46608cb919401e029bc58c0b2816522cf45758aed27880c3019d8104088c19583ff8642160c4d309a893bf26ce4da408b0fd30e8e1d303b39378273a4ca099f07171706109c9a008191452442880712ac173e4ae0739887924ea4af043487181fb84d389a91357⟩,
⟨5006,0x36459760e083e01e00ea07083681740a8050026c0b405901d00c4050019,21,0x30c1aee4edc4780ae608b011cc59b935526a24d30315864206fc1c6050c934810004d389a91357⟩,
⟨5021,0x1b22d90ebd358e0f807803200b405901d00c4052019,10,0x32b0b1811e02c9422c0473166e45ac9a91357⟩,
⟨2790,0x6c841f00f007501e00e006a,4,0x15d62cf45ac0ae6⟩,
⟨5021,0xd9103e01e00ea06d03200b405901d00c4052019,10,0x573045b0cac2c18479134c26a24e742358a19⟩,
⟨5006,0x1b22cbb07042020ea07083681820ba054028013605a02c80e8062019,26,0x5928b1808e62cdc8b5935526a24d3033d8335066c4edc1860d77273a4e3881b903806fc1c6050c934810004d389a91357⟩,
⟨5021,0x3645af407983800b2019,2,0x5340470⟩,
⟨5055,0xdebe7f049623010e86401fc0f607903801b40cc06482dc1600a8050026012409102c8154048005,19,0x352c7598c5f1c500a8862a0c2b00de30386d888c113b64b0c96792f8141a2f645cf8e73⟩,
⟨5055,0x36459fc12588c043a19008083d81d40e006d03301820b705802a014009804902440e006002d0164032005,33,0x1129211e42347f990e813964efc8201369164a2ca423a0b18141e29bc52693221fb80410321134c27484e745ec8a0d11e44d4423b8a1908ae2e7c73992cf⟩,
⟨5061,0x6f5f58d9d012586783200e005f02dc1600a0048822010e08003081340700370100064028008,16,0xb0e29144d784fb1a6631a0263051e08740fa02000409035a48788d7119a⟩,
⟨5062,0x6eab6fa0f207803a80e006a,4,0x167a2bac5949367⟩,
⟨278,0xd9167404600f6075030417c0bc05b8280124031,74,0x5720ff303aa3f501fd074c035a4f148e0919a26d24f185730b1827141108231046508da4efc9d2139d12882ff85ec830c06764d1c0820213088c19583ff8642160c23c89a6135108ee115c9c70a0d022c286496793220e2e2e0c011881914524428807128e25584a085cf92b824ea4af043487181fb8032400f0ce61ce621e42bc0db4267c109c1ec9340⟩,
⟨1866,0x36479d012587e836c19008083d81d40e106082f816e0b004c021c0b0005,10,0x800074a0e2c40e881c9038170644288071360⟩,
⟨5006,0x6c8f3a024b0fd06d832010107b03c41d40c105f02dc1600a004c021c0b0005,15,0x4f1018607470ece15345b6044f0e2c40f099f0427268046689b49360⟩,
⟨5011,0xdebe7404961b60cf06703340f607002f81780b805b82a014009804382000e205801880a0022005,25,0xbf5272638583ac0a6a0e981024302044a035c0d001a78343062e153402e048b1ce62064885100e0192109c9a0119a⟩,
⟨5021,0xdebebd358f9d012582dc13007d02c00dc040005,15,0x4e1c4de84f807fc0fb003104c60704014006d00c9233411282139340⟩,
⟨4970,0x1b23ce8092c3f01b608083d81e00ea070030417c0b7054026010e06002c00dc050005,35,0x313c86b912a21d044e07ea0ff321164244478136a273a2dec81f871627364d483158a67142029b05350fdc170645342139340145244289ae936926c04d449a60642⟩,
⟨4970,0x1b23ce8092c3f01b60cf06402020f607803a81c00c105f02dc1600a8050026012208702c00dc050005,23,0x29146998bee0b0a102428f13bd070403689ba844326d411285c180c9084e4d008cd121e26d24d805748642⟩,
⟨5021,0xda86c8f5e9ac707502000f20710350160070019,6,0x2268ae026e249109b49360⟩,
⟨5055,0x364623007c83d81d40da06482e0166092,5,0xda7212245347e98fd4⟩,
⟨5021,0x1b50d91ebd3591a6d12588c036c19007b03a81b40be05c02dc1600a8050024812208704001c40d405801c00d8032005,19,0x2fd4022075800c2102447813b5277e1c589ce80c923344da49b0135126981d303a39352⟩,
⟨5045,0x6d81ec0be05b823c10e036,3,0x1d605fa8bf1⟩,
⟨68,0x6c8c4962300db06401ec0ea070036817c0b805b82c01500a0049024410e08003881800b405801b00a0032005,26,0x30804411e04efc38b044f273a2bd459513520c5629305080a6c14d403249ae936926c04d449a606420e8e3f4c3a613b5⟩,
⟨5021,0xce8067817c0a0047017c036017,5,0x51e1a660fc42048a45⟩,
⟨68,0x19d011803d81d40c105f02f016e0a00490160062028,65,0x94312a823c05bd93bf207e1c58030844f035c0e089ce85850b14110c02209af18d031989da87470e984da818613930c844c8838b8b83091628a4885128e25044a2495c80c9084e466890f136926c01d28574938e003c33986da133e268049d495e0b9f1ce64ab095c08691fb821e42bc03d900461c609940116⟩,
⟨35,0xce808c01ec0ea06082f81780b705002480b0031,36,0x7f406bc0ea81040426111832d004415d24e38994002325582e7c95c1275257821a438c0fdc019200786730e7310f215e06da133e084e0f649a0119a23824da49b00116⟩,
⟨68,0x7903901a80d006601e00e00640290130074010005,8,0x156a0e7854811bc237607540650104⟩,
⟨278,0xf804001e20ee074038415a091,2,0x7c48d9e⟩,
⟨985,0x36fda9ace807c02000f6075039c1820be05e02e816e0b0050026412609104001c00b0038,26,0x9b492441bd81dc858c0aeb022c23c86dd0f6f1b7a49f83a90f2b1e543c8c5ae12ba257037405a70ecf1fb837c0583134c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨1866,0x6b1b34423008083d81e20e707203801820be05e02dc1600a8050026412609103080f0040005,40,0x4c468c0fc807a024002e847909441b2e36687da80ca1e563ca82708e241e083bec6e192ac1bf44a0093e927c21bc36f081e903c25d84c587ee0de61b6a36dc6ef8256020819089a61351⟩,
⟨1866,0xd91674046010107b03a81c00c105f02f016e0a004c824c062005,45,0xca098403142948b7b208040fc592811426d237b05518b1815d61d2838c0df0225237442ca87080dfe1bd05950b311bd42c18321070506180d309a5133e2680296488e873527084d309a88ded10f239cc6e08717⟩,
⟨4970,0x6b1b3a023008083d81e20e7070030417c0bc05b82c01500a004c824c1220800308160040007,53,0x121d02ac16100b5018a03f213ec4bc08f2128836706cb8d9a135e3ed47958f2a09c205e47120f041df6370c28c92ac1bf44a0093e927c21bc36f081e903c207c4bb098b13401fb8379860a0db51b6e377c6e88256030419089a613510ece44747398dc1⟩,
⟨5006,0x369db210bc02000f206502c010406e029,2,0x61a066c⟩,
⟨985,0x1b22ce808c01ec0ea06082f81780b705002640b0031,60,0x1044140c40684c2156e2dfc2948b7b208040fc592938e24a249109b48dec15462c60575936a00061d283b3911d14b2022c1ec931606fc1c606710df0225237442ca87080dfe1bd05950b311bd42c1812b06420e0a205c9c2030c06984d289a613511bda21e47398dc100461c5c99f1340⟩,
⟨1631,0x34d99d008003a81820be05e02dc1600a004c024c10007202c00e0052020,17,0x66c0cbe1e540c8875225702d387678fdc10f239cc6e08b0603ee109c9a00256⟩,
⟨985,0xd9167404600f6075030417c0bc05b82800b0031,44,0x16ac4eec81e0b181bd849089b49198233406443b3911d0116197c0fb842707b21c149c2064204ac4d289a60b2826a22cc46f693400e301c5c2ca87080dfe1bd043c8e731b822b2456a91291ba237a86f80023⟩,
⟨1631,0x6c8f4dc0f007502a010007902c010406e031,4,0x10181bd49cd8ae9⟩,
⟨1631,0xce808c02000f6075030417c0bc05b82800b0031,39,0x3e006f20f75215237487de0fb70cbe408c3b7075125583cac79512b81ba02d38767930a262c4ca099a0fdc0e301c5c56a91291ba237a89a713521bd21c2037a08791ce6370401183d9⟩,
⟨35,0x67404600f6075030417c0bc05b82800b0031,37,0x135116604d309d0062b0c841bd432b8ae916fe2dec3b3903c208040fc88e87160f944e6032f936026ba0f6438186f40dfe1c209a7087926a439cc6f48dd11bd437040118717⟩,
⟨985,0x1b4ed4e69b73a02300bc04001fc0f107082c015c09904b021c10007902c0104070037,17,0xf9718ae314c7db8c7821022f7872e8ae411e030d03b91310262c4d549a8934c⟩,
⟨1631,0x3755b7b0be05b01f00f204001fc0fa07003200f007602c,6,0x4aa868a104420904068b45⟩,
⟨1866,0x6f5b755ba9dbd87f02f816c08003e01e40e507082b413a08003f81c007803b,7,0x2dd489c8ea916f4197c55c86b2⟩,
⟨3192,0xd91674046010007f03c41d40e105702b415009904b024010e08003c816008203e01e00e006e031014008003e005,52,0x13680fd006603d6073c051455a810715aa2a8c894874a09c214a804a87ab244c49308d111c8236a2df891f923e24880f6457a11650a461cb81a106f806184cb899f13400e302c8400f916b16562cdc57b135526a24d30321062b269c4d489ab8b5c⟩,
⟨4970,0x1b22d36e74046010007f03c41d40e1057026412c08704001e40d405802080f807803b01c00dc06202c014008003e010,15,0xf649200af42388459417985230d941c609a91357164245ac9a8934c⟩,
⟨5011,0xdd587c02000fe07883401600ad04001e40b0037,8,0x1f6c2b907c807a324881de05bf9369⟩,
⟨985,0xd91674046010007f03c41d40e105d02dc15c0a8050026410e08003c816008203e01e00e006e031014008003e005,50,0x9088f00758276451e0e5d1368298c53085410a88291415691a824a42df891f923e24880f6457a116527261b1c167860426d44e206cf036118f04bf898b13400e3018ac359063a269c4d489ab8c2622d62cac59b93512698190854687be⟩,
⟨3192,0x6f5c10007f03e819c07c03c01d80e006e01f,11,0xf482fe03f110801200403080d0e5c473892c07aa⟩,
⟨4970,0x6eaf69db2111804001e40ea073038415a09d04001fc07c03c01d80e006e01f,9,0xb7522723aa45bd8c78158444a49971369⟩,
⟨5021,0x6b235361f00be04001e20e707082c010007f03e819407803b,4,0x10482ac855b880d⟩,
⟨5024,0x3757b4ed916a6c4ce23008003f81e20ea07082f01740b0056827410003e01e00ec070037010007c022005,33,0x2ab057e26e0877097621d2400485c9013221a3ec87548f9016f64e749c60107154644c09b5131626504cb89ad135726aa45ac9a8872e16fe46b89289369⟩,
⟨5055,0xdd5ec8b5379a213388c02000fe07b03c41d40e105e02e81700b0056828013209604001e00d403e01e00ec070037010007c022005,17,0x114324f843dc6f88e64164a2bd09d00e0e09c202548d39369264445ac59b9351⟩,
⟨5061,0xdd56def58e1f808003d81e40ea07082e014009904381e00e4070,7,0x306470e127c1fee2c587320b26⟩,
⟨5055,0x1babd916a6f34426711804001fc0f607883a81c20bc05d02e015a0a8050026412c09004001e00d404101f00f0070037018808003e005,8,0x277e1be0186133e0e304d389a91357⟩,
⟨5063,0x3757b4ed90e68849423008003f81e40f107503981c20d005e02c015a08001f00f007603801b808003e014,12,0x71844cc24b0fb609c23e349b51129262c4cb85bf872e⟩,
⟨5063,0x3757b4ed646a6f34424a11804001fc0f207883a81c20d005e02c015a08001f00f007603801b808003e014,13,0xb7b273a3e405518fb222604f1c98b135526a22dfc9289369⟩,
⟨5064,0xfc04001f20f607903c41d40e1050026412c088,5,0x127c228631d887b8e64⟩,
⟨985,0x36459d012508c02000fe07b03c41d40e105e02e81700b705702a014009904902000b004101f00f007003701880a004001f,65,0x9da16f60ec488201211b5e23c093a0a3c1cc4398072e8bbe1368298c53089760a82151052282ac055a1b1c1678604278e2bd059293c827102f5c6cf13bf24b046b85bf9369278a0f6454687be25fc4c8838c0b210d6418e800f0c26171c18d46da133e268045ac59b8af626aa4d449a606420c564d389a91357⟩,
⟨5055,0x3e017e0be05e02000f105802000fe07d03c81780b004101f00f0076038,9,0xb121f782c3441d8ae4104820343e40b42⟩,
⟨5063,0xdd5e68846010007f03c81e20ea07083041780b0056826410e08003c81840b004101f00f0076038010007c022005,26,0x7d90a82225230b889c8e8f1f14404c8868ea91f202dec9df84e1012a151892c12512488469c5bf9369262c4ca099708a7⟩,
⟨5065,0x3755b7bda76a734da1c80bc03c81e20e104c821c10007d03c8160082038,16,0x1924315c8408bde1cba23c0561091615c81f583e40b4526aa4d449a60b5c⟩,
⟨5066,0x369da9cd3687202f00f1070826410e08003c81980c2038,13,0xc9218ae42048470bde1cba23c03e78a9d15844d549a8934c⟩,
⟨5067,0xfe04001fa0f4076038417809d,2,0x8098ea9⟩,
⟨5068,0x37afbaadd4edef69da9cd36e68846010007f03c81e20e105e02b413208704001e40c205802080f8076038010007c022005,21,0x8360a8c2db49e58f8d16902a8c3eb0aa927944f24270809524b049108d392cf265c4d549a8934c⟩,
⟨5065,0x1baadbded3b539a6d0e403c81e20e104c821c10007f03e81e40e406102f016008203e01e00ec070012,14,0x1b789d4143a27d041108062498494891f923e279220345a28b5c⟩,
⟨5069,0xda76a734da24a11805e02000fe07e83c41c20bc056826410e08003c81840b0038,14,0x7c50f8b1f022d2055187d615524f289679328265c4d549a8934c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨5063,0x6a734db9a211804001fc0f207883a81c20c105e02b4150099048021c0f207203501840b004101f00c403e005,47,0x30b85410e8f1f143ec888691291d521d282708095244c49308d1123f279a3e405bd13c90a8c2df89e60af422ca4f1c37c030c259e4c58994132e06fc4cf838c134e1642229c2ca87080dfe1bd05958af626aa4d449a60b5c⟩,
⟨5068,0xd646a6f34411c07883401820bc05b82c015a0a004c824410e06101e0080028005,14,0x4a10f8701742fa42708e1518e62f0493f127317d403f86130bd7⟩,
⟨5063,0x1ac8d36e68846010007f03c81e20ea07083041780ba05b82b41500a004c821c0f207203501840b004101f00c403e005,26,0x9e50af4106c15188b2924024a42df89b491a32342469c9e613881b3c4f1c967871826a4165438406ff0de82cac9a8934c⟩,
⟨5069,0x33441f808003e41ec0f207883a81c20b80500274132087,6,0x93e1143083643dc7320478⟩,
⟨5070,0x369db22d4d87c02fc17c08003c41c20b004001fc0fa06102f00f807803b,10,0x9ce8a9d15842b3c41d8bfc101a4d5c9aa9351⟩,
⟨5069,0x6c8b5379a211804001fc0f607883a81c20c105e02e015a0a8050026412008703c01a80c204101f00c403e005,46,0x5410fb2185c44a47478f8a227244349e58ea91f202dec9e70af4164a4f3427080950df00c3098b1328265c4cf838c134e26a44d5c45385950e101bfc8d3925124b04da42a30b7f278a2bd89aa8b3722d64d445909322⟩,
⟨985,0x36459d011804001ec0f107503841820bc05b828013209202c0104062028,46,0x9e613881b3c4f348d39369278a4f1c538076707b22bd859b916b26aa4d4400f0b8e269818d431d062b0c844c887ee07180e2e21507ef0fe31f3c147875d80231b684cf89a0134e26a44d5c59088a70b2a1c2037f86f4⟩,
⟨5069,0x3757b22d6387c02000fe07883401740b005702000f205801f00f007003701700b004001f,8,0xd822000348852327264d389a91357⟩,
⟨5071,0x1babd646a6f34423008003c41c20bc05d02c015c0a004c824411608003f81e40c205802080f807803801700b004001f,37,0x93a216628f04a1038e01740328004016805540f245bd8496277e137040012890d8249c83488ce119da33706750ce625b64c589a713521b3c469c8d7124424a249609b48546⟩,
⟨5071,0xdd5eb234db9a2ca408c02000f607903c41d40e106082fc1780b7054028013209103c816008203601880b805801f,36,0xeae2fd470b0c68178249c4957127e199e33549e38bd7184c00785c713cf26983f7038c0fde1f3c165437f8d9e16fe14d042a0fe30fbc49109b487080de829c03b388a7⟩,
⟨5071,0x6eaf5919a2ca408c02000f607903c41d40e106082fc1780b7054028013209103c816008203601880b805801f,33,0xb691f0220ec8948b121f643ee47c80b7b277e3dbc9c213cf0a8c29c03b39316265c1c6042a0fde1f3c229c38406ff0de836785bf8fe32488494492c1369⟩,
⟨5069,0x1babd9107c02000fe07883401740b005702000f205801f00f007003701700b004001f,5,0x134c26a23dbc9e69393⟩,
⟨5069,0x1babd91668b29023008003d81e20ea070830417e0bc05b82a014009904881e40b004101880b805801f,31,0x2dd89df8f6f27084d309a8854622d629c09e78767279a4960928924416fe4da498b132e0e3021507ef0fe31f3c4d5c45385950e101bfc37a0d9e⟩,
⟨5071,0xdebed3b64226706082000f205802080dc052005,4,0x153a198408a1244⟩,
⟨5072,0x3755ba9dbded3b64226711804001fc0f207883041780ba04001e40e405802080f007003701900a403a005,20,0x220a400458a1015226a2de85518b45156a2d201ce07ab16fc4f3c065010426504cb85908b5c⟩,
⟨5006,0x1b4ed9085e010007902c010406e029,3,0x2a749c70661⟩,
⟨5073,0x13603b00f807003701900a403e007,3,0xf480bc8182⟩,
⟨5074,0x33440f107082f01600a004c824411601c,6,0x944927209b8338466e0ce6⟩,
⟨5075,0x3755ba9dbe6c874dd9a2ca408c02000f207883a81c20c105f82f016e0b0056028013209104001e40e405802080f007003701700b005201f,31,0x31cc93f0bd719aa2e389e904e127a000149e887ab23902df891f1244271c2bd057b072e10182000360869104a64cf842a0fde1fc63e783df07b3⟩,
⟨5076,0x1baadd4edf36439a213388c02000fe07903c41d40e106082f01740ad04001e40e405802080f007603801b80a4028005,20,0x15462ad43a5039e244c49302708b7e247e4f409e7938e15e82bd8397080c265c2c845ae0104⟩,
⟨5077,0x36f9b2107502000f206a02c010407403701700b005200a,4,0x247c4e3811e0af4⟩,
⟨5078,0xdd56ea76f624a11804001fc0f207883841780b705682000fc07a03c81b00b003c01c00dc048014,15,0x3e2880b0f8b1f202d205b683a3104a1cb4928924416fc4ca09970b5c⟩,
⟨5075,0x1baad916b1f34594811804001e20ea070830417e0bc05b82c014009904882000f205802080f007003701700b005201f,39,0x3ed85720f900f464ddc920125424b020f83d593d615922bec57b8acd27aa4f50082006a271000785c70cea27a645945958b3722d64d5498b08541fbc3f8c9a7135226ae229c6cf07be⟩,
⟨2742,0x6f5f75426711804001fc0f207883a81c20c105e02b410007e03c81c80d405802080f007003701900a4028005,16,0x1f1440587c58f9016da2ca05a28b4815e60e8c55b1328265c229c5ae0104⟩,
⟨5076,0xda605e010007902c010406e029,5,0x8800cd82ad454f8661⟩,
⟨2742,0x6ea84ce23008003f81e40f107503841820bc05d02b410007e03c81c80d405802080f007003701900a4028005,18,0x8008f8b1f020fb85530b42156a2d201cf123f27a82bcc5940b7e156c4ca09970104⟩,
⟨5076,0x6d382f008003f81e40e406a03201680b005402080f807003701900c405201f,10,0x1fa03d223924e282f38a91271c1e8c33087ab⟩,
⟨2742,0x6ea84ce23008003f81e40f107503841820bc05d02b40f2072035016008203e01d80dc06202900f8050024005,21,0x3d207e817a01b78a90239048f89ea09d9156a0e7029507ab156c2bd059487080dfe1bd03970104⟩,
⟨5078,0x8003c81cc0b003c01c00c8048014,3,0xe705970b2d⟩,
⟨5079,0xdebed404ce0f306082000f205802080dc052005,4,0x26e6198408a1244⟩,
⟨5075,0x6eab6459a211804001e20ea070830417e0bc05b82a014009904901e40b004101b80c405201f,46,0x80b0f9016f42d081ce07ab16fc4f5c596116e22d0459855b13d602081cb89c40af5003c3dbc9c20b9a160c33c49a6135127a61ef8997037e0e3021507ef0fe31f3c36d038406ff0de819143218d9e06180ce099f1367⟩,
⟨5079,0x1ba9d646a6c3980fe078834019408c03f018408203c0100074034005,11,0x42cc5b6893a0a0628f04a1038e0174469c5bf00ca⟩,
⟨5080,0x1bd7da76c8b58e26612502000fe07902f016008203e0100074034014,11,0x2ad44f98a9d0a0020d81c712582488469c5381355⟩,
⟨5081,0x369db210bc02000f207402c0104070029,4,0x153a19b03eb0880⟩,
⟨5082,0x37adb4ed63892846010007f03c81e20bc05d01e40ea072,16,0x16bc44145b48b14202a44d45bd0aa316842ad45a41328265c2c849aa8b2b⟩,
⟨5079,0xda76c8b5379a212508c02000fe07903c41c20bc05d02c0140099048822c100079039016008203e01e00ec070036014808003e005,32,0x13e820f409f873407920e788c711a824a448fc91f13d927b44f602a313d7019412589e90ced19b84b6c9ab84781b3c29c03b3801f02084d545959351⟩,
⟨5079,0x1b4ed91668b29023008003d81e40f107503841820bf05e02dc1600ac050026412208003c81c80b004101e00ec070036014808003e005,23,0x1d5c5fa8e1618d031bc93892ae24fc2f5c6130ccf19aa2e389eb934c1ede3f7042a0fde1fc63e784538d9e⟩,
⟨5080,0x369dac712508c02000fe07883841780ad04001f80f207202c0104070029,15,0x3e287c58f8116da2a8c5a10ab516904f649220b7e16564d54994132e⟩,
⟨5083,0x6a683e0100078838416e0b0056828013209104381e40d2029,8,0x24fc30dc93988f2180c19a05720d9e⟩,
⟨3979,0x49423008003f81fa0f407883841780ad,6,0x7c510161f163e40994132e⟩,
⟨5084,0x1ac612508c02f010007f03c81e20ea07083401780b005682a010007e03c81c80d40680308160082038,18,0x84608f21f6c24047c689ee154c2a7c5798b2816da3e2c55a8b480f90220098b1351⟩,
⟨5085,0x1ac6cd105f01e20c10580280132096048821c10007d03d01d00c203c,2,0x4111392⟩,
⟨5086,0x24a11804001fc0fd07903c41d40e106802f01600ad,6,0x89491391f643e2c7c81316⟩,
⟨5084,0x1b4ecd108c02000fe07903c41d40e106082f016e0b005682a0140099048821c10007e03c81c80d406102c010407803b01c00a4048014,17,0x734073c4f745a103ee249848fc92213dc27b64d449ec1316184c4f786cf08a7⟩,
⟨5087,0x1b4ed63892846017808003f81e40f105e02e810007f03c81c80bc05802080f8070029,7,0x20d892c0a9d27b42ad49ec9355⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨5088,0x369c24a11805e02000fe07903c41c20bc05d02dc1600ad050026412208704001fc0f2072035016008203e01e00ec070036014808003e006,21,0x13f079446489c50a94153a2b504fa09d9156a1ce04fc088027b64d449ef931608f015185380767⟩,
⟨5089,0x6f5b69db22d63892846017e0be04001fc0fc07903c41780ba04001fc0f207203080f807803b,10,0x4da0a1d13a827d04110bfc101a2de89ed0b2b⟩,
⟨5090,0x5f823c11604001fc0f205e01f00ec06c033010007c030006,6,0x9f89f4079220f42538734⟩,
⟨5079,0x369db22cd1652046010007b03c81e20ea070830417e0bc05b82c01500a004c824410007903901a80b004101e00ec070036014808003e005,34,0x7dc8b121f1a20e88948ad415aa2a4055a839e27c446388d41252247e48f89f0054627b84e205c70cea27ae041000f931610a83f787f184781b3c29c03b388a7⟩,
⟨5084,0x6f5f69db22d90eb1c1000790308160082038014808003a01a,10,0x4f706710a002a741c70ab507884f6492211a7⟩,
⟨5079,0x1b4ed91668846010007b03c81e20ea070830417e0bc05b82c01500a004c824812208003c81c80d405802080f007603801b00a404001f,29,0x16807920aa88d4123e27b215189ed0b7e27b84d4424b134c16584f485cd0ba8003c002800e93d710a83f787f18db4267c29c03b388a7⟩,
⟨5063,0x1b22cd108c02000f607903c41d40e106082fc1780b7054028013209203c81c80d405802080c405201f,34,0x5c713c719d41a44360801a10004e109eb8af416521c6042a0fde1fc63e789a7135226ae165438406ff0de829c03b393d3279a0c3019c06430c8a36d099f08a7⟩,
⟨2108,0xd91668846010007b03c81e20ea070830417e0bc05b82a014009904901e40d405802080c405201f,26,0x2a3083c24a42df89b3123e24882bd03ef0b3d278e21507f187080de829c03b393d3279a0c3019c06430c8a36d099f08a7⟩,
⟨5063,0x1baad6466881fc0f107503401820bc05d02dc1600ae0500264122080035818407c03c01700b004001f,24,0x107615189290b7e2342469c9e60b2b0d224d443609388269800684000af9160c2bec57c0afa10184cf89a71352⟩,
⟨5079,0x1ba907f03f00fc0790340160082038,4,0xf9049105b68b7e⟩,
⟨5084,0x1b500bc03cc10007f03c81a00b0041,5,0x137315a82ad44fc0880⟩,
⟨2108,0x36459a211804001ec0f107503841820bf05e02dc1500a004c82480f205802080c405201f,49,0x13dd101a2d089260b7a247e49109ee13d71f164f6c6130f6f27082e689a61351165845ac8b71166166620f057a93c714e01d9c9e99367279a4c5838c08541fbc3f8c7cf0db426ae229c2ca87080dfe1bd032286431b3c0c3019c133e⟩,
⟨5063,0x3755ac7ca407e02000f607903c41d40e105c02c014009904881e00e406a,10,0x9388ce1162c2e3873213c516ac2bd89aa8b21⟩,
⟨5069,0x1a9a11804001fc0fc07b03c81e20ea070834017e0b705802b414009904401f80f007203500f007603801b80a4028005,20,0x21183ed84790f8d02202a9854f80c523822bcc5b68b7e164c0e289e4072e0f664c589910b7f⟩,
⟨5075,0xdebeb1b3440f106082c014009904b024410e08003e81d00c203c01d80e0048014,4,0xe680e8c9ee9251⟩,
⟨5069,0x668846010007b03c81e20ea070830417e0bc05b82a014009904901f80f00720350104062029,52,0x9c202e8688094417d20bec7c68f03154c2adc9e991a715e62db45bf0a70164c0e283b393c8184c4f3408213de27102f5c00f0f6f27082e68678934c26a24f1c9910fdc0e303f787cf0db4114e165438406ff0de8190c6cf030c06704cf85bf8fe3⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<80 then (if page<40 then (if page<20 then (if page<10 then (if page<5 then (if page<2 then (if page<1 then 0x8000fc01f003d007800ec01d0039007000dc01b0035006800cc0190031006000bc017002d005800ac01500290050009c0130025004800880108020003e007800e801c0036006800c8018002e005800a8014002600480088010001e0038006800c001600280048008000e00180028004000600080008000 else 0xfe01f803e807c00f601e803c807800ee01d803a807400e601c8038807000de01b8036806c00d601a8034806800ce0198032806400c60188030806000be017802e805c00b6016802c936c00b0015c02b005500a8014c029005100a0013c027004d00980110025804a009201200238046008a010c0210041) else (if page<3 then 0x16e02d805a80b4016602c82b600b126f22ad805800af015c02b4056054d015602a80cf00a90150029c05300a50148028c05100a10140027c04f009d2740027004d809a0132026004b8096012a0250049809201220240047808e011a4f04046008a011202200438086010a02100418082277c4ef00408080 else (if page<4 then 0x1e603c807880f001de03b807680ec01d603a807480e801ce039807280e401c60388070937501c0037c9d800de01ba037006d80da01b24ee006c00d701ac035406a00d301a4034406800cf019c033406600cb0194032406400c7018c031406200c30184030406000bf279802f805e80bc017602e805c80b8 else 0x27722de05f31368022e30d460e0b7127001c645aa13a127744de09d4011526d60450089811202224f3c0881385021e0438086810c021604280848108020e0418082810402060408080938727184e5008000ff01fc1e689d900fd0eec1e089bb137f26c44e0c5ac80fc01f603e407c00f701ec4f4007a80f4))) else (if page<7 then (if page<6 then 0x2aa05500a9815202a205400a7814e029a05300a5814a029205200a38146028a05100a193e2028405040a0013f027c04f409e013b027404e409c0137026c04d409a0133026404c4098012f025c04b4096012b025404a40940127024c0494092012302440484090011f023c047408e011b0234046408c0a78 else 0x328064c0c901910320063c0c7018d0318062c0c501890310061c0c301850308060c0c1018127a206000bf817e02fa05f00bd817a02f205e00bb817602ea05d00b9817202e205c00b7816e02da05b00b5816a02d205a00b3816602ca05900b1816202c205800af815e02ba05700ad815a02b205600ab8156) else (if page<8 then 0x3a8074c0e901d1273807400e781ce039a07300e581ca039207200e381c6038a07100e181c2038207000df81be037a06f00dd8445037406e40dc01b7036c06d40da01b3036406c40d801af035c06b40d601ab035406a40d401a7034a06900d181a2034206800cf819d0338066c0cd01990330065c0cb0195 else (if page<9 then 0x42608481088210041e0838106820c041608281048208040e0818102820404060808100820003fe07f80fe81fc03f607e80fc81f803ee07d80fa81f403e607c80f881f003de07b80f681ec03d607a80f481e803ce07980f281e403c607880f081e003be07780ee937b03b8076c0ed01d903b0075c0eb01d5 else 0x4a20940127824e049a0930125824a049209201238246048a091012182420482090011f823e047a08f011d823a047208e09ea8237046c08d411a0233046408c4118022f045c08b4116022b045408a49e00228044e08981128224044608881108220043e087810e821c0436086810c8218042e085810a8214)))) else (if page<15 then (if page<12 then (if page<11 then 0x5220a40147828e051a0a30145828a05120a201438286050a0a10141828205020a0013f827e04fa09f013d827a04f209e013b827604ea09d0139827204e209c0137826e04da09b0135826a04d209a0133826604ca0990131826204c2098012f825e04ba097012d825a04b2096012b825604aa09501298252 else 0x5a20b4016782ce059a0b3016582ca05920b2016382c6058a0b1016182c205820b0015f82be057a0af015d82ba05720ae015b82b6056a0ad015982b205620ac015782ae055a0ab015582aa05520aa015382a6054a0a9015182a205420a8014f829e053a0a7014d829a05320a6014b8296052a0a501498292) else (if page<13 then 0x61e0c389db830d06180c2c185030906100c1c183030506080c0c181030106000bfc17f02fd05f80bec17d02f927840be017b82f605ea0bd017982f205e20bc017782ee05da0bb017582ea05d20ba017382e605ca0b9017182e205c20b8016f82de05ba0b7016d82da05b20b6016b82d605aa0b5016982d2 else (if page<14 then 0x6a40d441a8034f069a0d301a5834a06920d201a38346068a0d101a1834206820d0019f833e067a0cf019d833a06720ce019b8336066a0cd0199033106600cbc197032d06580cac195032906500c9c193032506480c8c191032106400c7c18f031d06380c6818c8318062e0c5818a831406260c481888310 else 0x71a0e301c5838927560e201c38386070a0e101c193af07040e041c0037f06fc0df41be037b06f40de41bc037706ec0dd49c6937d06e80dcc1b9037106e00dbc1b7036d06d84f241b5836a06d20da01b3836606ca0d901b1836206c20d801af835e06ba0d701ad835a185a0d641ac035706ac0d541aa0353))) else (if page<17 then (if page<16 then 0x7960f281e483c8078e0f181e2938807880f0c1e103c107800efc1df03bd07780eec1dd03b907700edc1db03b507680ecc1d903b107600ebc1d703ad07580eac1d503a907500e9c1d303a507480e8c1d103a107400e7c1cf039d07384f581cd839a07320e601cb8396072a0e501c9839207220e401c7838e else 0x81a1030205840a081210202038406080a10102018402080210001ff83fe07fa0ff01fd83fa07f20fe01fb83f607ea0fd01f983f207e20fc01f783ed07d80fac1f503e907d00f9c1f303e507c80f8c1f103e107c00f7c1ef03dd07b80f6c1ed03d807ae0f581ea83d407a60f481e883d0079e0f381e683cc) else (if page<18 then 0x89e1138226844c15e2112c22513a30892112022384460888110c2210441088010fc21e043b087410e421c0437086c10d421a0433086410c4218042f085c10b4216042b085410a42140427084c1094212042308441084210041e083a107020d841a0832106020b8416082a1050209841208221040207840e else (if page<19 then 0x91a1230245848a091212202438486090a121024184820902120023f847e08fa11f023d847a274c11e423c047708ec11d423a047308e411c4238046f08dc11b4236046b08d411a4234046708cc1194232046308c41184230071f08be117822e845c08b6116822c845808ae115822a845408a611482288450 else 0x998132c26504c90990131c26304c50988130c26104c1098012fc25f04bd097812ec25d04b9097012dc25b04b5096812cc25904b1096012bc25704ad095812ac25513a5095212a025384a6094a129025184a20942128024f849e093a127024d849a0932126024b8496092a1250249849209221240247848e))))) else (if page<30 then (if page<25 then (if page<22 then (if page<21 then 0xa16142828485080a0e141828285040a061408280850009fe13f827e84fc09f613e827c84f809ee13d827a84f409e613c827884f009de13b827684ec09d613a827484e809ce139827284e409c6138827084e009be137826e84dc09b613689e904d909b0135c26b04d509a8134c26904d109a0133c26704cd else 0xa8e15182a285440a8615082a085400a7e14f829e853c0a7614e829c85380a6e14d829a85340a6614c829885300a5e14b8296852c0a564da863c052a0a5214a0293852610784f5029285240a46148829085200a3e147828e851c0a36146828c85180a2e145828a85140a26144828885100a1e1438286850c) else (if page<23 then 0xb0c16142c205830b0416042c0057f0afc15f42be13ac0af615e82bc85770aea15d02b985720ae215c02b7856e0ada36809d113ae0ad64e089ba056a0ad215a02b385660aca15902b185620ac215802af855e0aba15702ad855a0ab215602ab85560aaa15502a985520aa215402a7854e0a9615282a48548 else (if page<24 then 0xb88170c2e105c10b8016fc2df05bd0b7816ec9d685ba0b7216e02db85b60b6a16d02d985b20b6216c02d785ae0b5a16b02d585aa0b5216a02d385a60b4a16902d185a20b4216802cf859e0b3a16702cd859a0b3216602cb85960b2a16502c985920b2216402c7938b0b1c16342c6058b0b1416242c40587 else 0xc08180c30106010c0017fc2ff05fd0bf817ec2fd05f90bf017dc2fb05f50be817cc2f905f10be017bc2f705ed0bd817ac2f505e90bd0179c2f305e50bc8178c2f105e10bc0177c2ef05dd0bb8176c2ed05d90bb0175c2eb05d50ba8174c2e905d10ba0173c2e705cd0b98172c2e505c90b90171c2e305c5))) else (if page<27 then (if page<26 then 0xc86190832086400c7e18f831e863c0c7618e831c86380c6e18d831a86340c6618c831886300c5e18b8316862c0c5618a831486280c4e189831286240c46188831086200c3e187830e861c0c36186830c83d9154a185c30b06150c28184c30906110c20183c307060d0c18182c30506090c10181c3030605 else 0xcf819ec33d06790cf019dc33b06750ce819cc33906710ce019bc337066d0cd819ac335043d0cd219a033386660cca199033193d927b04f7c3308660271c10f832f031b0cb8196c32d06590cb0195c9e6936d272a195832a86540ca6194832886500c9e1938326864c0c96192832486480c8e19183228644) else (if page<28 then 0xd761ae835c86b80d6e1ad835a86b40d661ac835886b00d5e1ab835686ac0d561aa835486a80d4e1a9835286a40d461a8835086a00d3e1a7834e869c0d361a6834c86980d2e1a5834a86940d261a4834886900d1e1a38346868c0d161a2832f86890d101a1c34306850d081a0c34106810d0019fc33f067d else (if page<29 then 0xdf24ed89c206f80dee1bd837a86f40de61bc837886f00dde1bb837686ec0dd61ba837486e80dce1b9837286e40dc61b8837086e00dbe1b7836e86dc0db61b6836c86d80dae1b5836a86d40da61b4836886d00d9e1b3836686cc0d961b2836486c80d8e1b1836286c40d861b0836086c00d7e1af835e86bc else 0xe661cc839887300e5e1cb8396872c0e561ca839487280e4e1c9839287240e461c8839087200e3c1c749c4938f0e381c6c38d06620e301c5c38a87140e261c4838887100e1e1c38011870d0e181c2c38500fa0e1215e03c287080e0e1c183828704166a4e6038187020e021c0037f86fe0dfa1bf037d86fa)))) else (if page<35 then (if page<32 then (if page<31 then 0xee81dcc3b907710ee01dbc3b7076d0ed81dac3b507690ed01d9c3b307650ec81d8c3b107610ec01d7c3af075d0eb81d6c3ad07590eb01d5c3ab07550ea81d4c3a907510ea01d3c3a7074d0e981d2c3a40749276a1d1c3a307450e881d0c3a107410e7e1cf839e873c0e761ce839c87380e6e1cd839a8734 else 0xf541ea43d407a727321de09c987a60f4a4e6c3d207a30f441e843d0079f0f3c1e743ce079b17e44dc03cc8c340f301e5c3cb07950f281e4c3c907910f201e3c3c7078d0f181e2c3c507890f101e1c4d1878627621e103c193b40f024e043c0065d0efe1df83be877c0ef61de83bc8b6c27764ddc3bb8775) else (if page<33 then 0xfc44f283f087e00fbe1f783ee936f0fb81f6c3ed07d90fb01f5c3eb07d50fa84dc43e987d20aec1f443e807cf0f9c1f343e607cb0f944e5c3e493d70f901f1c3e307c50f881f0c3e107c10f80022c3df93bf0f7c1ef43de07bb0f741ee43dc07b70f6c1ed43da07b30f641ec43d807af0f5c1eb43d607ab else (if page<34 then 0x103a207040d881a1032206040b8816102a2050409881210222040407880e101a2030405880a101220204038806100a20103a5139d10062ff09f093ce1004200440007ff0ffc1ff43fe07fb0ff41fe43fc07f70fec1fd43fa07f30fe41fc43f807ef0fdc1fb43f607eb0fd41fa43f407e70fcc1f943f207e3 else 0x10b4216442c085710ac215442a085310a42144428084f109c2134426084b109421244240847108c2114422084310842104420083f107c20f441d883a107220e041b8836106a20d041993b3106420c4418082f105c20b4416082b105420a44140827104c2094412139e10464f7441108211040207c40f1391))) else (if page<37 then (if page<36 then 0x1132226044b8896112a2250449889211222240447888e111a2230445888a111222204438886110a2210441888211024f70440087f10fc21f443e087b10f421e443c087710ec21d443a087310e421c4438086f10dc21b4436086b10d421a4434086710cc2194432086310c42184430085f10bc217442e085b else 0x11b2236046b88d611aa235046988d211a2234046788ce119a233046588ca1192232046388c6118a231046188c21182230045f88be117a22f045d88ba117222e045b88b6116a22d045988b2116222c045788ae115a22b045588aa115222a045388a6114a229045188a21142228044f889e113a227044d889a) else (if page<38 then 0x1232246048b8916122a2450489891212222440487890e121a2430485890a121224204838906120a241048189021202240047f88fe11fa23f047d88fa11f223e047b88f611ea23d047988f211e223c047788ee11da23b047588ea11d223a047388e611ca239047188e211c2238046f88de11ba237046d88da else (if page<39 then 0x12b225604ab895612aa25504a9895212a225404a7894e129a25304a5894a129225204a38946128a25104a189421282250049f893e127a24f049d893a127224e049b8936126a24d04998932126224c0497892e125a24b0495892a125224a04938926124a249049189221242248048f891e123a247048d891a else 0x133226604cb8996132a26504c98992132226404c7898e131a26304c5898a131226204c38986130a26104c18982130226004bf897e12fa25f04bd897a12f225e04bb897612ea25d04b9897212e225c04b7896e12da25b04b5896a12d225a04b3896612ca25904b1896212c225804af895e12ba25704ad895a)))))) else (if page<60 then (if page<50 then (if page<45 then (if page<42 then (if page<41 then 0x13ac27544ea09d313a427444e809cf139c27344e609cb139427244e409c7138c27144e209c3138427044e009bf17ca26f84de89bc137626e84dc89b8136e26d89c509b5136826cc4d909b1136026bc4d709ad135826ac4d509a91350269c4d309a5277a4ea84d209a2134226804cf899e133a26704cd899a else 0x142c285450a0a13142428445080a0f141c28345060a0b141428245040a07140c28145020a031404280450009ff13fc27f49bd09fc13f627e84fc89f813ee27d84fa89f413e627c84f889f013dc27b44f609eb13d427a44f409e713cc27944f209e313c427844f009df13bc27744ee09db13b427644ec09d7) else (if page<43 then 0x149e29385268a4c149629285248a48148e29189b70a451488290c5210a41148028fc9d4939f147c28f451e0a3b147428e451c0a37146c28d49e18a34272c4df89c90a33146428c45180a2f145c28b45160a2b145428a45140a27144c28945120a23144428845100a1f143c287450e0a1b1434286450c0a17 else (if page<44 then 0x15202a3c5470a8d15182a2c5450a8915102a1c5430a8515082a0c5410a81150029fc53f0a7d14f829ec53d0a7914ee29d853a8a7414e629c85388a7014de29b85368a6c14d629a85348a6814ce29985328a6414c629885308a6014be297852e8a5c14b6296852c8a5814ae295852a8a5414a629485288a50 else 0x159e2b385668acc15962b285648ac8158e2b185628ac415862b085608ac0157e2af855e8abc15762ae855c8ab8156e107c55a8ab415662ac85588ab0155e2ab85568aac15562aa85548aa8154e2a981998aa415462a885508aa0153e2a7854e937315382a6c54d0a9915302a5c54b0a9515282a4c5490a91))) else (if page<47 then (if page<46 then 0x161e2c385868b0c16162c285848b08160e2c185828b0416062c085808b0015fe2bf857e8afc15f62be857c8af815ee2bd857a8af415e62bc05778aee278e2bb45760aeb15d44f185740ae615ce2b945720ae315c42b8457009ef15be2b7856e8adc15b62b6856c8ad815ae2b5856a8ad415a62b485688ad0 else 0x16922d205a38b46168a2d105a18b4216822d0059f8b3e167a2cf059d8b3a16722ce059b8b3616682ccc5990b3116602cbc5970b2d16582cac5950b2916502c9c5930b2516482c8c30c0b2227b42c845901372163e2c7858e8b1c16362c6858c8b1815e42ba458b834e162c2c5458a0b13278a2c485888b10) else (if page<48 then 0x17122e205c38b86170a2e105c18b8217022e005bf8b7e16fa2df05bd8b7a16f22ddc5bb0b7516e82dcc5b90b7016de2db81f70b6d16d62da85b48b6816ce2d985b28b6416c62d885b08b6016be2d785ae8b5c16b62d681c50b5816ae2d585aa871616a61d005a90b5116a02d3c5a70b4d27342d305a58b4a else (if page<49 then 0x178a2f105e18bc217822f005df8bbe177a2ef09d20bbb270c4e9c9e20bba17722ee05db8bb6176a2ed05d98bb217622ec05d78bae175a2eb05d58baa17522ea05d38ba6174a2e905d18ba217422e805cf8b9e173a2e705cd8b9a17322e605cb8b96172a2e505c98b9217222e405c78b8e171a2e305c58b8a else 0x180e30186028c0418064df06010c0118002ffc5ff0bfd17f62fe85fc8bf817ee2fd85fa8bf417e62fc45f80bef17dc2fb45f60beb17d42fa45f40be7034c2f905f18be217c22f805ef8bde17ba2f705ed8bda17b22f605eb8bd617aa2f505e98bd217a22f405e78bce179a2f305e58bca17922f205e38bc6)))) else (if page<55 then (if page<52 then (if page<51 then 0x189431246240c47188c31146220c4318844e406208c40187e30f861e8c3c187630e861c8c38186e30d86198c32186230c06178c2e185830ac6150c291850309c6130c251848308c6110c211840307c60f0c1d1836306860c8c18182e305860a8c14182630486088c10181e30386068c0c181630286048c08 else 0x191432246440c87190c32146420c83190432046400c7f18fc31f463e0c7b18f431e463b93c818ec31d463a0c7318e431c46380c6f18dc31b46360c6b18d431a46340c6718cc31946320c6318c431846300c5f18bc317462e0c5b18b4316462c0c5718ac315462a0c5318a431446280c4f189c31346260c4b) else (if page<53 then 0x199433246640cc7198c33146620cc3198433046600cbf197c32f465e0cbb197432e465c0cb7196c32d465a0cb3196432c46580caf195c32b46560cab195432a46540ca7194c32946520ca3194432846500c9f193c327464e0c9b1934326464c0c97192c325464a0c93192432446480c8f191c32346460c8b else (if page<54 then 0x1a1434246840d071a0c34146820d031a0434046800cff19fc33f467e0cfb19f433e467c0cf719ec33d467a0cf319e433c46780cef19dc33b46760ceb19d433a46740ce719cc33946720ce319c433846700cdf19bc337466e0cdb19b4336466c0cd719ac335466a0cd319a433446680ccf199c33346660ccb else 0x1a9435246a40d471a8c35146a20d431a8435046a00d3f1a7c34f469e0d3b1a7434e469c0d371a6c34d469a0d331a6434c46980d2f1a5c34b46960d2b1a5434a46940d271a4c34946920d231a4434846900d1f1a3c347468e0d1b1a34346468c0d171a2c345468a0d131a2434446880d0f1a1c34346860d0b))) else (if page<57 then (if page<56 then 0x1b1436246c40d871b0c36146c20d831b0436046c00d7f1afc35f46be0d7b1af435e46bc0d771aec35d46ba0d731ae435c46b80d6f1adc35b46b60d6b1ad435a46b40d671acc35946b20d631ac435846b00d5f1abc35746ae0d5b1ab435646ac0d571aac35546aa0d531aa435446a80d4f1a9c35346a60d4b else 0x1b9237206e38dc61b8a37106e18dc21b8237006df8dbe1b7a36f06dd8dba1b7236e06db8db61b6a36d06d98db21b6236c06d78dae1b5a36b06d58daa1b5236a06d3854c1b4c36946d20da31b4436846cf8d9e1b3a36706cd8d9a1b3236606cb8d961b2a36506c98d921b2236406c78d8e1b1a04586c60d8b) else (if page<58 then 0x1c1238207038e061c0a38107018e021c0238006ff8dfe1bfa37f06fd8dfa1bf237e06fb8df61bea37d06f98df21be237c06f78dee1bda37b06f58dea1bd237a06f38de61bca37906f18de21bc237806ef8dde1bba37706ed8dda1bb237606eb8dd61baa37506e98dd21ba237406e78dce1b9a37306e58dca else (if page<59 then 0x1c9239207238e461c8a39107218e421c82390071f8e3e1c7a38f071d8e3a1c7238e071b8e361c6a38d07198e321c6238c07178e2e1c5a38b07158e2a1c5238a07138e261c4a38907118e221c42388070f8e1e1c3a387070d8e1a1c32386070b8e161c2a38507098e121c2238407078e0e1c1a38307058e0a else 0x1d123a207438e861d0a3a107418e821d023a0073f8e7e1cfa39f073d8e7a1cf239e073b8e761cea39d07398e721ce239c07378e6e1cda39b07358e6a1cd239a07338e661cca39907318e621cc2398072f8e5e1cba397072d8e5a1cb2396072b8e561caa39507298e521ca239407278e4e1c9a39307258e4a))))) else (if page<70 then (if page<65 then (if page<62 then (if page<61 then 0x1d903b1c7630ec51d883b0c7610ec11d803afc75f0ebd1d783aec75d0eb91d703adc75b0eb51d683acc7590eb11d603abc7570ead1d583aac7550ea91d503a9c7530ea51d483a8c7510ea11d403a7c9e58e9e1d3a3a7074d8e9a1d323a6074b8e961d2a3a507498e921d223a407478e8e1d1a3a307458e8a else 0x1e103c1c7830f051e083c0c7810f011e003bfc77f0efd1df83bec77d0ef91df03bdc77b0ef51de83bcc7790ef11de03bbc7770eed1dd83bac7750ee91dd03b9c7730ee51dc83b8c7710ee11dc03b7c76f0edd1db83b6c76d0ed91db03b5c76b0ed51da83b4c7690ed11da03b3c7670ecd1d983b2c7650ec9) else (if page<63 then 0x1e903d1c7a30f451e883d0c7a10f411e803cfc79f0f3d1e783cec79d0f391e703cdc79b0f351e683ccc7990f311e603cbc7970f2d1e583cac7950f291e503c9c7930f251e483c8c7910f211e403c7c78f0f1d1e383c6c78d0f191e303c5c78b0f151e283c4c7890f111e203c3c7870f0d1e183c2c7850f09 else (if page<64 then 0x1f0c3e147c20f831f043e047c58f801efe3df87be8f7c1ef64f787bd0f791ef03ddc7bb0f751ee83dcc7b90f711ee03dbc7b70f6d1ed83dac7b50f691ed03d9c7b30f651ec83d8c7b10f611ec03d7c7af0f5d1eb83d6c7ad0f591eb03d5c7ab0f551ea83d4c7a90f511ea03d3c7a70f4d1e983d2c7a50f49 else 0x1f8e3f187e28fc41f863f087e08fc01f7e3ef87de8fbc1f763ee87dc8fb81f6e3ed87da8fb41f663ec87d88fb01f5e3eb87d68fac1f563ea87d48fa81f4e3e987d28fa41f463e887d08fa01f3e3e787ce8f9c1f363e687cc8f981f2e3e587ca8f941f263e487c88f901f1e3e387c68f8c1f143e247c40f87))) else (if page<67 then (if page<66 then 0x200e401880290042006400880090001ffe3ff87fe8ffc1ff63fe87fc8ff81fee3fd87fa8ff41fe63fc87f88ff01fde3fb87f68fec1fd63fa87f48fe81fce3f987f28fe41fc63f887f08fe01fbe3f787ee8fdc1fb63f687ec8fd81fae3f587ea8fd41fa63f487e88fd01f9e3f387e68fcc1f963f287e48fc8 else 0x208e41188229044208641088209040207e40f881e903c207640e881c9038206e40d881a9034206640c88189030205e40b8816902c205640a88149028204e40988129024204640888109020203e407880e901c2036406880c9018202e405880a9014202640488089010201e4038806900c201640288049008) else (if page<68 then 0x210e4218842908421064208840908020fe41f883e907c20f641e883c907820ee41d883a907420e641c8838907020de41b8836906c20d641a8834906820ce4198832906420c64188830906020be417882e905c20b6416882c905820ae415882a905420a641488289050209e4138826904c209641288249048 else (if page<69 then 0x218e431886290c42186430886090c0217e42f885e90bc217642e885c90b8216e42d885a90b4216642c885890b0215e42b885690ac215642a885490a8214e429885290a42146428885090a0213e427884e909c2136426884c9098212e425884a9094212642488489090211e4238846908c211642288449088 else 0x220e4418882910422064408880910021fe43f887e90fc21f643e887c90f821ee43d887a90f421e643c887890f021de43b887690ec21d643a887490e821ce439887290e421c6438887090e021be437886e90dc21b6436886c90d821ae435886a90d421a6434886890d0219e433886690cc2196432886490c8)))) else (if page<75 then (if page<72 then (if page<71 then 0x228e45188a29144228645088a09140227e44f889e913c227644e889c9138226e44d889a9134226644c88989130225e44b8896912c225644a88949128224e44988929124224644888909120223e447888e911c2236446888c9118222e445888a9114222644488889110221e4438886910c221644288849108 else 0x230e46188c29184230646088c0918022fe45f88be917c22f645e88bc917822ee45d88ba917422e645c88b8917022de45b88b6916c22d645a88b4916822ce45988b2916422c645888b0916022be45788ae915c22b645688ac915822ae45588aa915422a645488a89150229e45388a6914c229645288a49148) else (if page<73 then 0x238e47188e291c4238647088e091c0237e46f88de91bc237646e88dc91b8236e46d88da91b4236646c88d891b0235e46b88d691ac235646a88d491a8234e46988d291a4234646888d091a0233e46788ce919c233646688cc9198232e46588ca9194232646488c89190231e46388c6918c231646288c49188 else (if page<74 then 0x240e4818902920424064808900920023fe47f88fe91fc23f647e88fc91f823ee47d88fa91f423e647c88f891f023de47b88f691ec23d647a88f491e823ce47988f291e423c647888f091e023be47788ee91dc23b647688ec91d823ae47588ea91d423a647488e891d0239e47388e691cc239647288e491c8 else 0x248e49189229244248649089209240247e48f891e923c247648e891c9238246e48d891a9234246648c89189230245e48b8916922c245648a89149228244e48989129224244648889109220243e487890e921c2436486890c9218242e485890a9214242648489089210241e4838906920c241648289049208))) else (if page<77 then (if page<76 then 0x250e4a18942928425064a08940928024fe49f893e927c24f649e893c927824ee49d893a927424e649c8938927024de49b8936926c24d649a8934926824ce4998932926424c64988930926024be497892e925c24b6496892c925824ae495892a925424a649489289250249e4938926924c249649289249248 else 0x258e4b1896292c425864b0896092c0257e4af895e92bc25764ae895c92b8256e4ad895a92b425664ac895892b0255e4ab895692ac25564aa895492a8254e4a9895292a425464a8895092a0253e4a7894e929c25364a6894c9298252e4a5894a929425264a489489290251e4a38946928c25164a289449288) else (if page<78 then 0x260e4c18982930426064c08980930025fe4bf897e92fc25f64be897c92f825ee4bd897a92f425e64bc897892f025de4bb897692ec25d64ba897492e825ce4b9897292e425c64b8897092e025be4b7896e92dc25b64b6896c92d825ae4b5896a92d425a64b4896892d0259e4b3896692cc25964b2896492c8 else (if page<79 then 0x268e4d189a2934426864d089a09340267e4cf899e933c26764ce899c9338266e4cd899a933426664cc89989330265e4cb8996932c26564ca89949328264e4c98992932426464c889909320263e4c7898e931c26364c6898c9318262e4c5898a931426264c489889310261e4c38986930c26164c289849308 else 0x26d24d9c9b3136526c84d8c9b0936026be4d789ae935c26b64d689ac935826ae4d589aa935426a64d489a89350269e4d389a6934c26964d289a49348))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.u25Bank13279) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.u25Bank13279]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.u25Bank13279]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.u25Bank13279]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.u25Bank13279]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.u25Bank13279]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.u25Bank13279]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.u25Bank13279]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.u25Bank13279]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.u25Bank13279]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.u25Bank13279]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.u25Bank13279]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.u25Bank13279]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.u25Bank13279]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.u25Bank13279]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.u25Bank13279]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.u25Bank13279]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.u25Bank13279]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.u25Bank13279]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.u25Bank13279]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.u25Bank13279]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.u25Bank13279]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.u25Bank13279]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.u25Bank13279]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.u25Bank13279]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.u25Bank13279]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.u25Bank13279]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.u25Bank13279]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.u25Bank13279]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.u25Bank13279]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.u25Bank13279]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.u25Bank13279]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.u25Bank13279]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.u25Bank13279]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.u25Bank13279]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.u25Bank13279]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.u25Bank13279]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.u25Bank13279]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.u25Bank13279]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.u25Bank13279]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.u25Bank13279]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.u25Bank13279]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.u25Bank13279]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.u25Bank13279]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.u25Bank13279]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.u25Bank13279]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.u25Bank13279]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.u25Bank13279]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.u25Bank13279]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.u25Bank13279]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.u25Bank13279]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.u25Bank13279]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.u25Bank13279]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.u25Bank13279]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.u25Bank13279]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.u25Bank13279]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.u25Bank13279]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.u25Bank13279]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.u25Bank13279]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.u25Bank13279]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.u25Bank13279]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.u25Bank13279]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.u25Bank13279]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.u25Bank13279]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.u25Bank13279]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.u25Bank13279]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.u25Bank13279]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.u25Bank13279]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.u25Bank13279]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.u25Bank13279]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.u25Bank13279]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.u25Bank13279]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.u25Bank13279]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.u25Bank13279]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.u25Bank13279]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.u25Bank13279]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.u25Bank13279]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.u25Bank13279]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.u25Bank13279]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.u25Bank13279]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 32, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.u25Bank13279]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<5088) : wantedMask i=outRhs i := by
  by_cases hh40 : i<2560
  · by_cases hh20 : i<1280
    · by_cases hh10 : i<640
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
        · by_cases hh7 : i<448
          · by_cases hh6 : i<384
            · have h := outPg320 ⟨i-320,by omega⟩
              rw [show 320+(i-320)=i by omega] at h
              exact h
            · have h := outPg384 ⟨i-384,by omega⟩
              rw [show 384+(i-384)=i by omega] at h
              exact h
          · by_cases hh8 : i<512
            · have h := outPg448 ⟨i-448,by omega⟩
              rw [show 448+(i-448)=i by omega] at h
              exact h
            · by_cases hh9 : i<576
              · have h := outPg512 ⟨i-512,by omega⟩
                rw [show 512+(i-512)=i by omega] at h
                exact h
              · have h := outPg576 ⟨i-576,by omega⟩
                rw [show 576+(i-576)=i by omega] at h
                exact h
      · by_cases hh15 : i<960
        · by_cases hh12 : i<768
          · by_cases hh11 : i<704
            · have h := outPg640 ⟨i-640,by omega⟩
              rw [show 640+(i-640)=i by omega] at h
              exact h
            · have h := outPg704 ⟨i-704,by omega⟩
              rw [show 704+(i-704)=i by omega] at h
              exact h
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
        · by_cases hh17 : i<1088
          · by_cases hh16 : i<1024
            · have h := outPg960 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
            · have h := outPg1024 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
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
    · by_cases hh30 : i<1920
      · by_cases hh25 : i<1600
        · by_cases hh22 : i<1408
          · by_cases hh21 : i<1344
            · have h := outPg1280 ⟨i-1280,by omega⟩
              rw [show 1280+(i-1280)=i by omega] at h
              exact h
            · have h := outPg1344 ⟨i-1344,by omega⟩
              rw [show 1344+(i-1344)=i by omega] at h
              exact h
          · by_cases hh23 : i<1472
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
        · by_cases hh27 : i<1728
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
      · by_cases hh35 : i<2240
        · by_cases hh32 : i<2048
          · by_cases hh31 : i<1984
            · have h := outPg1920 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
            · have h := outPg1984 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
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
            · by_cases hh39 : i<2496
              · have h := outPg2432 ⟨i-2432,by omega⟩
                rw [show 2432+(i-2432)=i by omega] at h
                exact h
              · have h := outPg2496 ⟨i-2496,by omega⟩
                rw [show 2496+(i-2496)=i by omega] at h
                exact h
  · by_cases hh60 : i<3840
    · by_cases hh50 : i<3200
      · by_cases hh45 : i<2880
        · by_cases hh42 : i<2688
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
      · by_cases hh55 : i<3520
        · by_cases hh52 : i<3328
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
        · by_cases hh57 : i<3648
          · by_cases hh56 : i<3584
            · have h := outPg3520 ⟨i-3520,by omega⟩
              rw [show 3520+(i-3520)=i by omega] at h
              exact h
            · have h := outPg3584 ⟨i-3584,by omega⟩
              rw [show 3584+(i-3584)=i by omega] at h
              exact h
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
    · by_cases hh70 : i<4480
      · by_cases hh65 : i<4160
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
            · by_cases hh64 : i<4096
              · have h := outPg4032 ⟨i-4032,by omega⟩
                rw [show 4032+(i-4032)=i by omega] at h
                exact h
              · have h := outPg4096 ⟨i-4096,by omega⟩
                rw [show 4096+(i-4096)=i by omega] at h
                exact h
        · by_cases hh67 : i<4288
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
      · by_cases hh75 : i<4800
        · by_cases hh72 : i<4608
          · by_cases hh71 : i<4544
            · have h := outPg4480 ⟨i-4480,by omega⟩
              rw [show 4480+(i-4480)=i by omega] at h
              exact h
            · have h := outPg4544 ⟨i-4544,by omega⟩
              rw [show 4544+(i-4544)=i by omega] at h
              exact h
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
        · by_cases hh77 : i<4928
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<4970, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Bank12616) j)) : ∀ i<5088, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  exact U25CarryPilot.exactCore
