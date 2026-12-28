import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
    let pair : Nat × Nat := if page<86 then (if page<43 then (if page<21 then (if page<10 then (if page<5 then (if page<2 then (if page<1 then (0x318a0180411f1818060230dd59304f0908030d02160a02070802022a0a09030909032eab028b30027e4f0908100904019d0c40030d031507025a33841202083e031a1f0606300c0301c0201807040302b301c02019040402b1397601043c090106110a0201e01807030e050203c4041c1904032ed802b237493b3409010b0c0a02161c1c05050e0407070a0a0230e002cb20510f072907033782082913040332d00c2f20204020210f090332dc01c0160a10010e070301af220711020110070403c520020518031d070c05031b02a201d920010f040b080332dc01cf0220040a09070203cd08180808080408080214111c030c05045b33a10401a4040c030306090236ee04350321050336f22d0803041d06032f8d02b449082f2908101409032ed802a148496f09010211090302bd33d2205b39050401af260a0c1a05042d33cf01800e140d2507053793010603d5010603d1010603cd010603c9010603c5010603c0010610080705201008070301b333990f1119074f312107080b0433fa0c250702080c04010603050c0403120b050b0305040309010205020031be018602010183010101e0100807040201f008040341050104b43284380c0228060103ad010503a9010503a038040321050131cc201805057a0414080101952b3906180d06011001d0010f0c010209040c0a0101c020100f040201c0201c030905011001d70a0e10080706080101c02010080705060132c201023698018c0202018501020804020201c02018070302040700,558) else (0x1872d02a52d32a8045c350803378a042510030502180d04081d0b07010c090101a9107061020d0f090335100b0c01071c0d0709031f0a080136ef01083801a80208349910102510080729080401c020100304019f2127090f050333c4360c251d050608042511070504030c09030425040c030309070133e5040801c80402380102202002021801023001031010020208010233d21c030c0d1c018f070333e5091728030185060333e50642030e7706033c01031c01030c0408030103db2fb103a310542018070203bc08111404070d070234af01f807033d0451070330a402e1018021120e1508080204b5328a431d14040f070332dc507f071a050630fa01b60804360705040106080b03260a09081505040c080703120305070801060101318c7c043718082512050901061ad20202061ad102023c01022ed903b308670403202002021c0102300103101002020c01023801031801030808020204040201339e4029010f0f060301cf140d0305018732ff01e0030701a708020e020806042d33d901e003071b028301ce1210010707410902328604083404173907023192740c2f181928070236d70324042825060230ff01f00708063b582008043485120807110f060304872f8603b240280721070201af143c031e0502318a01804020181803050800,486)) else (if page<3 then (0x410020133cd0411076e08100202420a0233f20c0a080302020807350a0201852f34bd0265020c35010301230c0236da0107038c180206039b142904061e060201b35d33d5020a0204260c022c01021d1f030205061d1402019c0b08042a05075b33ae1b027c0f10230204010902180e020f0385070f121c04010509150b0204b531eb1f241c1c0401170c0a0230b503953302030520030f0901328a0e1808060c17110705040e0c02018e320f121707070d08012f30871b028301804e121001460a0201a708020707020f070301e0100b030401e001100a0438060201d709100f0533060231863b0410018c050333d43003040c1406032d01f92fd601b0301c0606780b0a030199070f0918050433ef0f07120f083007022f8502b301804020050332b102b121780e0802100f11270b0231b8372020690126070236da0c35030436e605300f1c050201c027020431c61b213807180818080302ea6018072612060302a301af1237040401c130070718050201f008070315050201c30419100403600197080c04320f070333b62f09172803462007090f0b02318a7b085d0118060332dc01af180f0a110603318a0180600117010e070232d05c643e0d050233af01fc0d375b20060401c01b0204019f300c24040337241b0a0e0c06031008070520070603348601893a031a1c03070332d001db1012040401e101061c0e1b01020c060204b52ebc1c03a90188050302eb308503bf67040435aa08385030050401c01728030332c202e901bd0226050302a72801980f040602a728019f083005230703318a01e11806040301e535b1020533b10280240304338d03d83803190104080802710180070712060c050800,623) else (if page<4 then (0x318a0180370a16210603318a0180370a1f18011a080133d16116380402318a0180410e0824060236da250335040301bb140c21040301bb14111c040332a55940241b091803080232e14e01fc0242018103011701020b0202a101ed0f0d020118070101f82fda018c13120a25140807094020100417100103953804061203031508010189018734c8020606171108033001cf12120c30060201e0130c032d0502160a08781f050332d37128072105043384502047091728070201f92f8503ea0921050301e302a42f8502d80192200a1e080233ac303817141406022f8502b301b7092f05032d33fb01b73018050333ac095d1903020211080302eb33ab0a43330a050908032d33fb01b345040401c137020436a05f210707050332c401e70a08040401f1070106040371412317040401c126140410050232d5504f1f01390603019f3029030302d001072d02a5318a01cf0821060301c0012017040336de24190a12050302ff30f9310197380504018e32200f040432f004b7020504a80f0709070502019901020b3601030109020d0b0301c02117030404b532ae380505120106080201b55b01f72f8502eb018a39070304872f8503ea0c38050336fb0417030436f60c14030402d2318a2501aa082406032d3488713e2e020208070c0a0330a1028b30027e4f210304140a012f9002f8041f14240f1a1309010601900a060107010612210a02318a01801f221622090702328a5d030117010207080201db100e01020304070201c00f111f0311060101b11ac6020201b31ac50202328804018303024001023001020810050300,590) else (0x3a4180403113f0601318a1f0e12413720070202d22f8502e00a0701413808032eeb1b02e0110168111f080231865b20083d1b0602318a01800838040302a72ed802d10e0b0a020c2f3809170c0232b20608380801020c08022f8502b3018040040431b87710390f083c070132d458062208381e35080131ef4041250333060102cb0f06121818090305610a0231b87a06085905020511013b06381f070331b87a0640170a32070136da0c090324090603038c0c090329050436f210020510038c1c09031904062d090101f730cf01801031372b0701123c056f040232f003e707181805032d5b2d32d357204039080433e701f00f0a373c0f0d0f090301e30d080720050232f003a641071424060301b728020414040b0d0818060201b530a502f16011012f070331b87a064017050433844e210410100f08090f0a0201c11e020401ef010801bd2001b608120807120e0902338d03ca0f0a0e29060330a403e10207070a071907240a012d33f901df120e050301af1138030430fc0190084f11050430fc01900858040501c03008070321060101b11ab6020201b31ab502024001022d33a901f807213306022d33d901f0080724060220010232a96e0c090402080102042002010c038408020b02151e13090236da28020636fa081904060e1f07013191792618110504318a0180400f082106022d01f931866f1c042c251c09024330df7a064021060302a631a90e0b051a0a1a04080a071f090f12100331850185241802021c0401170a0230a102bb01802f04052f853f02fc26091819100802318a018040200f0503600e080903060807120e091b050d00,602)))) else (if page<7 then (if page<6 then (0x2ff402010080601070800021e0a07070709010e0a0a0202d21920070413060302eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f008060141050101c0300807040230030606040201c0300e030301c038020401f008060121050131f5150f111509016918090132ac2a56402a15090810090a0201c0201807040201c0201e030301c038020401e018060111050102d75028060105040612100a011001d0100e010504060a090101c020100f040201c0201e030301c030020401e0100e01090501042c040802051d070201b45b01f72fcb01a5621e421e281a0d050c0a0c04110101c0201008070306013796020f0705040502050c0a0230b630024e304f0504081002120402060f00123a02050193050101e132f6040b0f23180712166c0b01018701e132f6106c0c0b61080106123003051218180c05385b0701018631ac01a8480f061a40300703520c0101b3018733bd145324500701018933a31812025a180408490a0136de080c030336da150318040232d45d233828100b070236e3130903084806012d2d2e2d3284141101f807030c1217780e0236da0c0c030336e30305071c050233a34c030c10180602028e33bc0408550f15010b07440b0130ff02851f040730291012090201e0100807040301d709100b04034107011010020218010308040c04090503080802021c01030c0103040440030136e3080403213f050700,554) else (0xa764019120f050a05090201c0201f030401c030020501e0100f0302040601318a0180053b200117160802018e322117070504018e3220180106070802080a0010100202180802021e01030e0103060240030132c56801fe060c01860130050207220c0120010230100202380103080802023e01030e0103060220030101c0380705090a1807015b33e76001271d03010e090102160d0102b201c30c111f05020180780705091006021001e10707090706020601da030319020412080130010220200202100102380103180802023e01031e0103060210030101bd12020601c30c111e01090f070101c02018030401e10e0907050d0601082f018029081106070331e6094e3222220408080201e1170705030a0601380102180102300103101002020801023e01031e01030e020803010401013e01021e0102300103101002020e010238010318010308080202060202012f33fb42027c30080721090236d1010703930107038b01070387402010080601070800,372)) else (if page<8 then (0x34a6019d1a3a0e050334a6019d1a3a070710070232f004aa0d070907060235f6562a2a18050332d401853b38040402b301c02018040431a702b301cf20090106110801338d03944f1e120e13070201b22c03010e050e070201c0201807040301d72404030e050101c11e1907140d060131b80180370c1d2406022f339177330214300f0a1f1f120e150e02318a01804020180503329302ad48086007090c08022ed802b2018038280504318a01804020190503318a0180570a180b06022f33a5353248050331b841401046050401b718082804031e625f19070519070310570a4f270a0e050b090334a9780a021c172107042d33af01bb25040501c020020501c11f18030436d608490705050543380510030407070301b70a3803044601ed01a61129050502b301c0020602cf040806105a1006020e0220190d04517f050c100106070301d90719040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c0601018a45181e0513040705020a0b015a019f2ed13402e012023f0187090201e001180605050301d7190f03023306022d31d301b81f09100f3a08670a036001970809073206046001900f091f1a0f0f080202d030e61f101001a110030c090a0101e019040205050707010a290609060516070201c02010030401c00f18090f0306070130e60180402010050303d730dd2702065a1e0809340d140c023487320631070185060433f701c31d251008060201b828100f3a08670704019f28082104042d31fd018e11411e010925410a0501c020020501c11f10030432ac3050018404090f0f0803080e0a0711050401c10629010e0504080800,612) else (if page<9 then (0x7a08070109050061480c0305073507420f0f410c0101e0100807040301bd01d60107120906033e090133fe0712030501e010020501e10f0807040301e010090605050201e0100f030401e018020501f0080703023c060132d32603486739060102e931c3113f78050233ef0f020734b96a0e010712060536d70f0a0f080719280801348701bf02080720060201e1170106051b060201af1435030335ed571a111028060302a301c0012f08050301952b310707050202339f38018a2e0b060332ff01b808030421060101c0300807031e0601329702a8040201972006027131e601832718050301b1102f03040503191709050435ad7e12070920060535ad7e1909150b060f080301af12300e04030e724f29070509070301c027020501c126020533df01dd0206348301b90206348f01ad020601a7080623040501af300206348f01b011070811060401c001060f03020430050501c12f0205348701b52c030534a83501aa110405180703020c0806042e34fd061e5a180e051e07070b0301e70a080605050201c0300f030401c038020501f0080703021c0601338e610f070918190f190901318a0180370c14210602318a7b083d2018060235ab021c29371807060b1401040e0d04192603020c050502eb33b5373f0a050632db01913f030707070504180a01318a01800d3339050234880180570a180502348801804f200901170701328a183f0a07110603318a0180600117010215080900,538) else (0x35af7229091724040708090101f008070302130602318a0180053b380c03070801318a770e5c0e0a0f060a0900339a0711032d1015018a0801018001011010020218010308084003012001035919fa02045b19f91e023e050120043c030134ef71370301048220020238010320085810040331bc02fd29283f1906040608200b011e1ab802031e1ab7020340010308021e03010804020202021c0301103002022020020204a2010320100202380103180810030140010308020e030136cc4d1f0203040d07014004020202020c030101cb2fa1018801b608320107019707090b01420103083802022020020204a201032018020230010310100202018d333f03033001031008080301400103200103211ab20204231ab11e0206050120100e01077d0602400103200402020202040301308a01e0180d6a05034a0104201f02022e30ce019005035116031c090231e84702043001036a0104100f02026110070804024a380701090500,361))))) else (if page<15 then (if page<12 then (if page<11 then (0x1e11b020532d07477110102060302fb5e021a020109070201c0201f030401fc0303060402048731e304253741080408090101cf1c02181c050501eb021804140403070402ae01aa1c0218021a02010902060c0135cb0c080a0e0513070233ad323707170b154e040106080c0202ae01817e03043a03d4020802b101dd021a0201090305090101c020100f040301e00709070803020c080034e10101019d33c6020133b001017132c30c01a3040133b40c0201a1040133dc0102038b018702010180010160010140010130010124010136b84423030122010133c601801d030110010101fc030909040101c020100f060501040101020b020001cb30f7010b091102013c1f0437370d01032119040f24060103af010503aa010503a7010503a20105039f0105039b0105300c0222203006040385012120040c0222080136ef1008071108060336a0241a142e05043e5722281205040e2807050c2c04252b01290707071f0f0104b5328a052209100f111809022f01cb318a1f1808465c0803318a4f36020831210703318a0180053218120603318a0180053b0f110117160901318a0180053b0f2a15070131a237400e1a184314080101952b01370710060232f003d463030536c42b380709050301c0330507040201e233cd11018a071924040f0901318a0180053b0f11180c0a0901018e32210e09010607080a0a00,509) else (0x20023e030120083803012f8502b3018040202b060133b1040c04080601290f0a5a0b024001021001020420020102a432a3020208180201318a6120105e0913070110300202201010030132880a02065d0c06070240010320010304020e0301400802020206080301043c020220200202201c020230010310100202300103100c04030101c020100c0305014001032001031002020d0400018060100c03033e07012d32cf0180610f18060233d1611b0c0402027e6010020d0603018060100c03050301fe01eb060c020906022d32cf7b08382522070332d16b10086d120603018060100f04040180601c030502b301f0020601807002065101801f030601e0100c03030638070134b00f15036410080102040517210d0130e3039d2b070a020a0702038c0c41030436eb010603ad010603a8010603a5010603a00106039d01060398300c030918060133af02a0071504403b0908030904140d01348401bb0b15210311070101c0201c03030e0601048931e1045c41050331b47e02611b0c06025b651b101405032d358d5b045c0505019f1c41030401c13b020401c11a21030401c0201c0309080c0700,426)) else (if page<13 then (0x20010310043c0301018001032001031001030208020204043803014001021001020220020108180201103002022020020208180202201010030140010320010302040c0301200802020404080301202002022d31fd019f411e0109670803201e02021010020230010332ac01c03f0a07110603100103020e020f040030ff01f00f0504384c0614090233a16a060e060502018060100e01053c070130b71b01fd542c5d0310180902018060100e010906020180600d120404018060100f04040180601e0305018070020601e0100e01050438070136e60a290f061b060136e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a19071712080160673701111027070460673701111f18070435ad4737120d23060501c7081107170111070101c0201e01050c060101c0201e010905022f864503c7041a010306080201c03e020501e01e01050408060101c00f14100c050230b801c020100906030e080001800101700103101002027c01031c01030c044003010180023e0d0400,391) else (if page<14 then (0x2f8504aa02034001032008020232d401853b39040335e6030704030a0603020602020e571b172a1a06030401030201914d030a12020408090101bd12111e0109060236cc4d031c0207050701018d33201807050307017032d63737091f0111080031e601022f31b702018004012f851a02c739081f7a07012ed2181b516a018f202011280a022f8501bb01af141d100603318a1c03110c03090418780a012eea1b01bb0196193128017709012eea0198340a01960c0d110303100a2927140f0201e0100f03023c060101e01f020501f00f03020438060134c4500a26262a060131907f20211f200a0720090101c0300f03021c060130e901d501b7070929060908190a01019e2f85038a10018905023381107613040201c0300f0303020a02290a0906023381100183030401c03f020501f00f030204180601328f200183030230a20390030710041559060a0e0b0131e1010431c320200185040231f9200183030301c0201f03020c06011731c2202066200b07012eef02ea40090180050232810e7b030202a52dfe03a22071050230a302f32f090c0e6e070201c0201f0306050220200185030331b11041030531b1210f051c156f070301c0201f05040301c03f020501e01f02051a061903020408070131e120018c05040131802017097106021008000180010160200202700103101002027e01031e01030e024003010180043c0f0400,518) else (0x32f91b3708213037070101ff060a20040231860553281817060232c51b02ce7c10201030080133c401032e338006127705023392023b400402202002023392026b0303339867020333b54a02033010020233b2126e030332914f37030334ab0104019d339007092005014330b70180403f0a071f080140010310021e03011b01db767a0f05043b080240010310041c03012f8502b36120105e060230861b02d8018230180602028a60601f26120602348d01033392027b0303400103100103019d3397020408783e0908050233d701e52d07070502020602020404020233f8482a0186040433f801ee0307040318070136f018110e010915070132ef010331d9023b400402103002022f85048a020330b801c03f0355050320200202200103101010030133c42807122603020517090230b61801a83f0a0806090f090132e002cd02027a07180939090232dc7d32180f0a06030180403f0a071106020180403f1210050240010320020e030103db2f8502af5b045c44070201c00f3003061b06020180403f090b100602348f69671d0705024001032004020232ce020189371e07061101020c0b012f8602ac7d043c1236070201e00718032d050232ac0180403f0502210702018d33170a1e08110700,464)))) else (if page<18 then (if page<16 then (0x703021c040607050307121c04060e090236960a3e050c270a0e0803070801101d0a09070302eb308503f30c2711070510090132ac245c5f081a070107100a024c3303020202020608040c3303020406020c040c0a012ed802b201803f102a0602318a018708022f21180b0801038c0441060e07060236fc1d03030533a40287018c1c021602010912030b0233af01fc020a14247e031b0102090c0136e339031409070601601f0302041724070301c01b21030401c0201c0303060601018d2a183004022d31c2018d6001980708074a090301e32d34c70711480603019f222017070502402817050518060301c021020535ab473707071a1a07170106050c01318a0180370a1f180a070201be1d021c010207070201c020180703021407001301000391010603860d11020b050203a6010503a30105039e0105039b0105039701050393010518040242201804024209010612060103020c3608010b040c0411330601039803041f0405039807051a02041d0702067e7b06110703041c0403250c01011a020b1a1b0d070133af01fc024232113b0201030105090901020b110132d4516e0304038c071801400502039318011030050233ae21060c0264180e231e07120c0034843b040201ca0501018001011b02d10189200402101040030120010310023e03012001031004020202023c03015b01f730f00180600102250f09021b03d12903032001031008020202060202040438110400,536) else (if page<17 then (0x18040380704040180403e0305018078020601c0380601050c10070136f0290601050207050e090101a320020532e102c901881e040501c1021d1e040361241d02011b060336fc010801be0108241d0201091201090801038e2316020109120102070a0101c0201e010504060134c612640a230e10070260019807120f38060332d42501b22107050201c02018030403018e301d1f0204031608000180010131b81a1603071007080a720a016001010801020440020128010124010135ad7e0711312206011e010110010103e01637090401380802010402060301308601e01c157205023c0102380802020404020140020203014201b607122907210115090001872d0187019e2d5b2fce01af490722730c0103871c09030436e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007011206050711032d0701018830b0018037090f080908023585064d2d3c0424070136e4010534d437020432fc7d0334040407061b1c0414060203953802020212060201872d34e248030203300f090336e3010603a5010603a00106039c0106039901060395010603903804060e10140700,435) else (0x308601052fdb01fc156f040201c0201f0302040601329f035d20040231d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f0010201b201cf29071111600701200102080102024002011030020104a82802012d32cf01f8071110202108014331d9066104024040020278010338082003010180010340010308041c030104c0010201c03807019004020180010340010308100202040c1003012f8501eb01e01f0908032d08022e2ed7028b01c03f090810090901200103081808030130a102d82a281009600c05090140010320010302040403012d31aa02d423180601500803201e02023808020201c03e01050c0187060338010318010302060217040036e1010603a20106039f0106039a01060397010603920106038f1806011130060102d332882710062a230622090136a136072101190707020180350b35040621070135901b7e070708120705019907120f1a0706034001883601051c1e060418600b05018040380601051c070132f11b03d21230070713080132b6018078030312060201804137030401a907030e2a0706030180403806040401c03b03011110160700,426))) else (if page<19 then (0x2d01b733c60f0c02234820180302050d02021e020134a21709200180101807013298710b052057060201c31c20030e1706015001a807120f0f20070201872d31bc03a6483818070210010201952c28120410060133ac019f020232ef01032f8503ea400302083802022f85048a02032eef03bb4f0303202002022018080301348859104e21200602318a018d330f080a17070202be2e32cb437a160707016001980703152a060332d4254a680a180602018040350a0513060232d401851a18380a0602081801c0030340010320020603010a08781f23050201b334c41f201b261f071c050a012f34b4320520041b070240010320040202358f022e200a170603029034b432230303060909030a0201c021180204050101bd120e0a1701050119090030a201a21001c0012e01910701338801b71811180301850701328a010231e101022d31df02022eef02f04303022eef03902303022eac03ad0204018005012ed702f4407f04012f8501b301c01709220579080133a5200e127105012ed701b3019f22371806022f8501b301c01709220e700801308a01c020180316060231b0180202021c18030c0a6f0b012eef03b33d43040101e0180703023c060101e0180711040201e01f020501f80703020c3006012ffa1001c0171803100f460902308a7c4420180a0f2b1b09022eea01ce7c442030012c1a290a012f85028b43250b370c02083f030608180e0130a303a3170861050203903807030e1006013288010431db047c04180500,554) else (if page<20 then (0x38b1c02011130060136dd0106039f0106039a01060396010603920106038f0106038b3c02052f35830672031c061d020109180c012cd6067a06040101bd0a020601c007160a170105070102831e1e031b03031a0800018001012f2f2d33e10264070807510a012d32cf01f80711014e070101fb0411074805012e2d33e701870402028e2f32f5306f05025a3385014050050230f501ff061337232d070234f901032d34ce020334817a2003022d34e602033481019202032d32ab01f803544806032f34b43203031808020235b2050199030334c6126e03035d33e7671f040335bf01045b34e80204358f3207030334b113370346060140080120010308023e030101ff030e13040220010308043c03010233cf019e0105050233cf060e0401860103023b090101f8010612040301f807030f1e0502359901032d34ee02032f34b43a03032001030801035b34ef02045b34ed020434c206018001100502020e0202040c30030134b80a087804030a0851271f28060132f9033047201b25070132ac01b0103f03020221080133ae06126f040203b2524103024001020820020134b3770e19194107110e231e190c00,431) else (0x31d03f0505071a060a6809022eac03e0020302f0704d03023e02b13c021f023e030914021c0c0003af01020102040e101b250702202002023c01031c0402023e01031e010302020180030120010201fe010908130502040102024002010180601f06030835070110300201338f6007050c0c0402060c290b0101f731b724015b25060101fc0309191f21060140010201fc03091821050240010331f81a2503050a2c200802042002010818020131df403a20200606014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02040301018040201c030501403e020220200202600103201e02023285432d020f05023c01031c0402027c01033c01031c020203012d01ca31dc610403018040201e0402018931bc206f1005025a31cb040d610e040c08024331dc020431df407d03030180403c0303018060020401c0201c02011b060004b1010101c0201c03040201c0201e030301c03c02010181050136dd0106039e0106039b010603920106038f1c020111301a0700,384)))))) else (if page<32 then (if page<26 then (if page<23 then (if page<22 then (0x5b34e6040739050134af01ff12160402200103040838030120010304100202020e020208083003014001020420020136d703221d031e060135bb0704282a1a3b070802018633ac28083820011a080135af135658040335ab040b03073011132e04260a140d0101c01f20030608060206050c07200a071308011010020101cf102003060f0c0701202004030133b301f807030e0829371f033e0b022f02a5328a05161c2918080201b501b633d4053209200117090234885828086c0403070104ac010201c03f1468040233c20180550b1f09083108026003031903061a031c0902038d02420418050236d7251d0e040301c03f0306081106024001032002021d04003286010231dd01022d31db0180030131a21827031503060105040203750d0130861001a12f1c060604740901308601e01c06010d060231a24206081006060870090131a23f0306081001050402040a6a0d0101e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060101f731b70180240401319c1b0180061e050131b60401830303039d0106039801060394010603900106038d010603883c03030e10060131b7186806120c06011a0109090c050601328f01044331b62001830402309001c0013e0908100182080231f920087b040231d2021c220205170d75090231d9401003033299080873021c0600,508) else (0x20010302100202040c0202080830030135ad01930a20220501318a02880206010f5507033e0220030132e102cc01850e2d05022d31ab727e0f090731012f01090f290e0234e8437e0a080d060332e102c901880e0a231f070135f7661f1a0605020204020235b2024037031c23031c090101ff0608221805024001030208020234e8437e0f040635ab027c040b0a0623080335ad01840c171907060201ff0216062604060236d70102162b01030118090101091b1d020109130801018934a4021c4d2e2a0a12090101c31c200a0711060140010302100202080810030131d902cc146a07211a150a090120200203010180601f090906290702019d3191018040480810011f090032b20102328701021732850180030130b201c01d0a1706047808012fb3029f1e2207170d750801338201be054a73050130b201bd0624210870070130b201bd0624170613070230b201c3242604032f861902b1490710040b080330b201c31d28050a06022f8601a101f20710040b09080330c001cf111f0504016908012f02bb432eac02eb018006022f02bb2eef02eb255b42070101e01e01050438060101e01f020501fe0105040830060102e9019e2ee903bf070e322320090101c03e01050418060101c03e01050c050201c03f020501fe01050408101e07000180010102bb01f830f603040e0f02053604021b610e0133af01fc0d375b05032d33ad01fc0c0344060433af01fc0c0f384c06031c0440030103f0010220010304023e1d0400,552)) else (if page<24 then (0x2d01f92fd6026a740c061633111f0c05070f020180601f0a080606020180601f0c08042907012c5c01ca2ef901ed100807060f020515091a020258120235901d019b030204080f21090131aa0e4e0405181a05031d0a0235ec10102638051c070131b2018d020826061d03080235f760031c060b12070401b55b33e7600324100b02011b0b0132ac01c708300302021a080135f7630c100903140306090232ac018047083505032f02a532860405161c2508030180403f030204180701018040013e04040180411e200505060202bf338b21101109050917350a0433b301ff2121361030050401170b011c01806309031005041c09031c0180630c100903190b090235f7630c10061d02010a0902019d2f3286040503173b0706110b0130e701a52024291320401f09080f110d020180403f030401c7041c18030e060235aa01072d34e93f081801a0060430a1028b01c003052ed7028b655b3f0504018040033c0905032d34e93f08380180060535b03b450a30050535af010734b07d0207359815019b030601c31c20030605030180403f05040401807f020601c03f0302040503028a6060450308060232ac0180403f0a050335aa08380180040501c10e30050404100452130e340205080301c03f0604040332e15201ff050c313942040107100c010180403f0504090f0701019d319101804044040c0c080130851c02d85b5718060201c10e3005050e060235ad7c071226030707070902028b01c03f030f0609070132ac0180403f0908090708011801b70a062003150306200a0001800101328108087204012ebc0391081d0b0507080306690b011e0240030120010302043c030101f8318a5030053b3907012001030208381f0400,633) else (if page<25 then (0x6a010131e40718050c2d06022f8501b301d70a1a16264008010180010320023e0301018001032001032f8501cd01ff140a04060202023c030101800103200802020206020204043803010180010320100202020e0202040c0202080830030132b206020332860104329c020457040232b20e0203328a084f0302404002022f8503ea02032e2ed802df0b0a023b3808032eef03b337030332880c2f03033280180817080a26070320202003010180010340021e0301018001034004020202021c03010180010340081803010180010340100202020e0202040c0202080810030130b858681709270a2620110f210c0001f831c010010608061103030b37720d012e02b10f142b04092f080232e12e02b10b0703021d1a041226410d0102860180600f10063b070101b5328d01800f401107203909015b32e75f210f52022508022d31ab0190600f0306083030031c090d0232e8750b3010030c0a071f03060c025f30700504030180601f030204380701018732f304180a08027c080232e12e02b10b0a021d1a04092f110c020180601f03020c060203db30b201a01e221e060c0e1f090b030180601f030605030180601f05040401807f020601e01f0302040806020180601f0505073007010180601f060b01022d08012d32e90180601f030e0729200a00,485) else (0x208020143329235018d04023b1a9602043d1a95043c040230100202300e02023808020238010308060202019d329b7c0e0302270700432ce70180030136e1050a180623060136e1010603a20106039e0106039b010603970106038f0806012120060133c4070e54081106010180403803055b339301c11b011b0601050c0a012f048530a03835542f070401c0032d0807032607000180010150010135af7c1546040108010204400201202002011801011401010e010132936e0c090401400102380102040802013c0102380802020404020140020225040037040c04080703020c640a0136de0d07030403941503180425060101892d32d901f0080741010a0c0b220c0235ba044045040434e04d0190030536e3010603a4010603a00106039d0106039901060395010603900804032120060136d703110403101918080101b532c601801805190e2a03130a0136fe041904060e0601028f2d328b01e0100f030617350c03090d01338d03ca0711132c060202cd3e0503300a0e070234a908067211050501c00130070705060101c030080703022407000180010101f83197053d027b210700,423)))) else (if page<29 then (if page<27 then (0x32ec030c0c092004080a1e600b0131c401b70c240a30060231c401f1070c1c050330d002c42107170504339421070c04071107033288380401050203190c015f0b0132ff1046030233c60103339801030390133d03021d2043030102d3329010043d050302d33290102021093f070101f0080703040602060103023c07015a33a026182f1029070101f0080721040201f00f020501f80703021c20060132ec3f05050710010302134c130c0133ab070977040231fa10100265050233c6160c4c040234c43822262612060132cf3010018304022e319601c01f19290603339701046f32aa20590605014531fa0204328d01052f31e030100185050232d201042f32a5047c04022f3290102065050230d601f0080406021c5c08023291186814040232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f0302042807000180010103f05002013c1a9802023c1a970202100102080102024002012020020140400202780103380810030104b401020180010340010308040c0301041ad00202041acf0202400102100102300808270400,422) else (if page<28 then (0x810020133cb0408066406101820090234b86b07051c17090f080133a538065404022d33a901f80721050301f807120f21050201f80106210f12060234a5146a07070c25070334a5146a0721050434b96a07070812170a0802020e020101803d1229070509070133b55a02027131e67a4004020838020233fd010333eb4002033010020234a7112a0180040434a7112a2957060a070233fb010432ca37020302fa2130030334ab0104019d3390020433de4f07090402300808030104b52ebb03cb04056306025b31bc020d0230e001ef083018380671130520110d0201852f34bd022d370742080336d70106038d01065001a8071230050336a03707142e05035001af1206200a070708014330e570503807051b1424120b0201af14240a0805024001031002060301400103100404290400018731fa100189040133c4010232d40102019d01032d32a90202329301023383010331e643020201b430a302f5022c05027132a3020433b40c02040180050133bb010332cf40020332ff1020030231ac01c03f03021c0f690801339001c00f210f0366070133c61d020232a020020330c101f007080663060132ee070404063b1e0862090131c401c335030431ab01cf2911080a1e60280900,459) else (0x1f00c030938050101f00c0321040201f00f020401fc030918200501019d3290040183040232857502050e050134ab0104019d3390020432fa02080b040133842b0d07165d060232857c040a04013592051a40050501349001020187338d02027131e601bd03027131e030100183050201cb2ed803ad700402338f0818630402318001c03f0505170f5112090234b20103019d339702033381010333e351020332910180060c040271329b02043285018008022c0500018001015b34b377030334e57202032f34bd026b10050234dd018202032f34bd027304030808020233a75e020333d70671030401b63383224f0f050333fe070140040110010308023e03010233d70a027a01033d080110010308043c030101b432bb0718040301b432c20810040332ee1007295709060333ef070f020705035b32d101f8071206073108012e237003022d5b34a2160a6821070234af0206066407070206120a0234b96a070708040e2f080135e3010302be32f4020431d9018f020334a80801870303100103080103348501200302021e0202041c020236d30c2003012d33a901f807051c1718080130cb01f00f050418161108014010290300,438))) else (if page<30 then (0x2200202081820030101f00c03211d05013001023e021003010c010140010302080803013e0102301002020e022f03003390010232d301024332d102024332cf0180030132bf0e28200a18060232d83107070907050d59090101f00e010938050101f00e0121040201f00f020401fe01091820050134ab040f0301338a010432c901044532c7087804023397022051040201c03e010504082e070033d40101018001012e33d301840602066a030308450b0131ba021e7404020c044003013e010132c2140202100103040838030101f0030c03061823070110010304200202081820030101891ac60202018b1ac50202400102300102041002010e010132c9018002022f976e01b60a460a660a0909012c1ad802052c1ad70e023e05023c0102301002022c1ad802052c1ad73e020e05020c0402015b01b531c43801800a2e080a0224030f3e0e0201f0030c031f0619030801022d02002fb30390018f030133ab040f0182040132d001022d32a5020245328f01800301030c0c0920020a0222025e2c0c00,389) else (if page<31 then (0x31f201d429020c0c24070234ac0c2905051748070335aa1030030534a2172948211710070101800103400103018701e332bb0e161a020e080134b96b06030507012b0d0901018001034004020202020c03012f33a70196026502030902330a0201b532ee020406020c64080631050b0d01012e2d2d34a02020501917060a0c0135b208061032301e20080233c467020301f831ce184f040333fb0104019d32e0020433c63730070905010180010340080803012fa002f40517090c54070234a217092048380a070202eb33cb08065507063108003299170d6304012d2e31d902d10e340e2851090101f00f0302043806015b01872f31f5080187043c29071206310d01338509104011070f112909015b33b301866a0708060433b301866a0906031e070201f00f03021c05020192020b0109050301f00f020501f106080306050301f00f05030401ff0302041820060135ad7e0f0918011f070101f00f090315031d070101f00f06221905011b01db762b4f0f030621090231ff01f00f070218030617090101811e213f040201ff060a030401ff050407180811070132f10e061c4e220e12080201b432f10e061c4e1f030f090333856a010e130e01110e09012f86028a019f08191f29070230e201a404183f0504018041023c0404048931e1045c20030607021c028a01c12e1305040180403f03020408070132e15201ff212136103a08022d33ab0801f10608210f0a090201b50c1e250507300700018001010e024003013c010110010302083803011020202f0400,567) else (0x7a01c0043b0a080f0f080201c038072808050201c038072e0205022e213e0801b6030702151906040401090107080805090151170102a72d31d0154b0d1b42080171329b4b35040101f8060121040201f807020401fe011110200501010d1806130505070a1004520c02070f02270302050707220a030a3503020505121908030a350307170b0e470a0901712fb203957c040201b430a302f520601c04360800018001014201014001010a010101a50102400102040802010601014040020201c1370721210502780103380802020404020103df010303da010303d6010303d3010303cf010303cb040333040003ad041d03040236d703041e0405038c030919040536da1e04030536d822021d0201090701452d99067a060501595b33c64048090f081d010405320d000180010133be02047704012fa002ba3505050e096f080131de01f00708061a40070110023e03011004020202023c0301100802020206020204043803015b01b530a402c91b0203270c023320280d0102d231da0c290505174827090110200202021e0202041c0202081820030101ea01807f0603081f07012fa002ba0c29030205170e510a02404002023392023b030333983702032f8a02c930080c330603103010310400,463))))) else (if page<37 then (if page<34 then (if page<33 then (0x1fe0105090a29060201fe010e0a0920060235aa2020500a0c1d07080135aa103048040536d802041e040434a00f0107294917061d02050b0101ff020c0a2c050204010235901b027c0e050534b96b020b0135060301b55b34c80216062507032e35ab027c040635aa404107040536d701061e1f05035934d202116b0708161a030201040d01400102080102780602030133ad02820b062a0a370711300a0201b533a9771030050434a20f01072969060334a2100729571220070201805f100c04035c33c6170a1f51171d010301370c0004b1010133b601023388010232cb01024332c902024332c70202019d32970401800401019d329b077904017132c30408780501338a010433b404080276050101b430bd02ca3b030271070101c0380601050c70070132f91b1e0a071063070101c0380601051c060231b601c3390212050301c0380711040301c03e020601f80601050c050302bb0e31030601c80f2c0707070310080231b601f51209040431b601f5150305318a01f8100206010f60080131b601c03828015f060130cf02df2b030231b601cf290625050201cf290724040233842b141604022a07070703021107020f331707065d060101b12a070e03100e52080101c0380601052b060201c03b03011c14060201a33f070710050302b803152a040501cb38071704041e21070704053f070304090712070201b718290601210f51360900,521) else (0x60240030134b306090840191633080135ad027c071131060108010302103003012d34b96b060807042f080135aa01062d34b1771030050435aa202048040335ad01062d34b17a027c050433af01847802040e303c07090301f902042104023383190f062a05050e03060e201a0d022d35a402052f34bd0265060819070234ab086521040334b3066a030531f302b0020c0e0a1e0203370a0533a73d0b070f05033484018e0140161a050a12090201f801061110050201f80711010f05025b32cf01f807110e02210801080103022002021010020201f80711030401ff050c070a050201f8030421040301f807111001200601368036110b1f050134b201802202490b0c1c041d0a015b32cf01f80708171107022d33a901f803052f33a9019202640721070301ff050d0f0f12060135ad01850e2a04022e121058111f06022d33a50601f90608131d080234a20f0e23482106032d33a901ff0819050334a20f31480f12060334a217294804052d33a901f80711050433d801857a080905042f33ab01f8030734b96a070f0405019907070804052f33ab01ff08070210070334a5146a07130e060301e332cf018078180e0217080234ad01807e1514050335ad01930a0a1605023485018006731e0c14070234b96a070f120f060301ff081a0e080a060103db31d0060c0d410d5408027132f24c0302400103083802022d31d902c9177404082b08023e0208030134e8437e06090a2907370900,538)) else (if page<35 then (0x35af7c07030e050201f80703020c30060132fe20044d07142d07015b32d101f807050c070722090130d002b118394f21060201f80703021c050201f807061b040230fd02b11809060188060330fd02b1180f72070f07032f35a30703050706035b30fd02b1180191050434a50406020604660e0206120b0201f80705030401ff03020c040301ff060b030333ab018e6a070a07060302b11801880f0210060201f807050d040332fa01f807080a050301d201ff050c010f060234b96a070807040e070201ff030e030d05025b32cf7a027c07110e080334c90711010d0220070101f807050c111f060101f807030e131d060101990707080120060201f807140418050201f807140d0f110601018832a702910a0810082435270a0234a20f0e03206917070201a00f02070a16090701039a02060105080404080414080c0134b96b0608070c0604010605060709061a06090133cb040e094e130606021125040c0134a00f0809204f021817060a025a33e8610304050c0725090301b630871c0382480304110f1d0103380d0003af01023808020206020180030140010308047c030102a3140d21070772070140010308100202040c700301029c07050c310707056d090140010308010302200202041c02021010600301048731ef400e5c0501348d402056040233a538020332fc5110030332fc5a070654050102a62020210806015008012e2d34a2202041490701018834aa0e2a0a071304120b450b0101b633c906067b050201b72d33e810560240370800,563) else (if page<36 then (0x1fc0309030401ff03060810050233a7018a08010564030506080e0b0201fc030c0c0920060101fc01020918011f070135af01910f0719050101ff0408030401ff090310040301fc0318041411060136d701020702191d023c090034830101432eac049003010180010132cf301076040132ff10086e040132ff102003022eef02ea40105605017132c650030131b001d9070907030c0a4c09017c0402027e010302024003013001012f02bb2eef02eb0180250601040103022020030101cd01fe01020c13070b1109013c01023e0204030101fe0102071820060201fe011110031d0307010201012f33ff018406720311111f090201b331ab72027c0f103131021c0b045b32c90201fd0207152308035b30fd02c9170971171b02013b0b00338901022d338702022d338501800301019d329002080b1161070101807c020141050101807c03030301807e020401fc020121040201807f06081320060135af027a0212060a0219070a013383010431e62b0180030233ac01043381067a060401019d329b096c02053a07000180010171329b0e2f4005013c010135aa08385632050108100202020e30030108200202021e20030140400202380802010180020603010439020034be1c11080710061307073a380c00,469) else (0x32ec490e1011050231d20201be02201f070a48090130a202d308030619030b0a470a0101ff030204083006013291552b0301180504080f050c1040090201ff03020418050201ff03020c040301ff0306030401ff05040810204007000180010132e15201f807141c12780801019d31d8112b060e16070204872eea03c50e0402338b010510060920220c0602048732af080654050102043c030103f001020404380301040c02020808300301048732af0e2111220601028d173085028b3321060133ad01fe061329430603041c020208180202101020030130a103a20266040240400202023e023f0400592dd90180030101fe0105040830060134ad019d02401f15060201fe01090b2d050101fe01050418050201fe01050c040301fe0109030401ff05040810050201fe0114030335ad01880b0d2005010601f8010612050406080a09061a060101fe0111150219060101fe01020f130c11070135af7d0c120818033e080031ae01c03e0101820501018001015a3291041040050104023e0301380101020e3003015b31d902c91771030c2d080132df02ce0183030e2b06011010200301404002023c040201018001034002023d04002f33ff0184067203030e080201fc0303060830060101fc0303090c2906015b5b2d31ab01f0010e09031520300718250f0101fc03030618203c0700,498)))) else (if page<40 then (if page<38 then (0x8180202101020030135af7c0d17040201fc0309081005020389030b0602040a070201fc0311030401ff040d07091b060101ff0c0c0a1a050134a30f060a200a0e0c0b01390b0234a70c066a0721060201b533a97c018304045c32fc0185730705042d33a901f9030533d801857406040435ab027e05040401fb0411030301f807050c04032f33ab01f8070a071007020199070f02020e060234a7126a07070e0c17080101ff05030911050234ad01800184010b100716080101ff03150c14050103880c11030d13060135af018912140c050101ff140418040201f708061b0708060133ef070f02101106410800048a0101338301022d338102022f32ff0202019d3291020231fb010231e60103318c2b0180030131b7057b030101c03f020601df200302040870070131fb146c0301030306082b0306070301c03f030204050301fd0f0729050202180802030306082b030717080201c03f030e040302a4070f1019070a0703030603052b05052d3001c00f0504270908042f30ff01c044040501c03f05030501ff030204040402a4161019070208070306051c170a071007020301050a0e1b07070401fd16290502110960080133cb080202030306082b031e07080202a4161019070a150259090130f301f9261907050501991629050202180f080230fe01c03f1c080c51070132ec30140c0718034e08015d01c0112e090810164a090131ad01d00a0e03061848400900,531) else (if page<39 then (0x10100202100802027c01031c01030c0408030101800206030110100202100c020218010308080202180103080103040404030101d127020301e0100804030501200103100103080202450400070708120f1907051d430a01018060100c030306070101d70a0f09040301d7091001080605070101e01008070302440700038a0180020140027e03014004020202027c030140080202020678030140100202020e0202040c0202080870030140200202021e0202041c0202081802021010600301140d021518101207020e01cf22050405050401460a012d018834a50477050233d410644004015b34b60864023e060135b2185f04040202023c030102060202040438030131d2403302330501020e0202040c0202080802025b2d33e0450183030507022d33ab02062d33a901ff03020330070135af7c070e040235af01052ff602cf7c0c092a060101ff03050c24050135ab027b030302df01046a010302df3436200402021e0202041c20410400,366) else (0x31fc01e10f1853050330891b5101f94050200702081802021b03d119030310100202100103080808030120010310020603012001031004020202020449040033d2010233a701022f33a50180030133a106122a6f050133a1063c1e51050132f91b213f040232f91b322e0402338c08402104020e22351b30050101f0080703040602060103021c070101e0180703020c060131fe01e0030d50012610090901018a308d02d0072a10050a0306013b0c0233fc054039040301e0100f0302044807000180010110010208010202200201200102080102021002016020020270010310100202100802027e0208030101800103200103100404030110100202100e020231cf01e35d3d040318010308080202180103080103020602030101e010080601470600018060100e010504460800018001012d31f102bc0324293b24080134b9063107440502100102080102042002012001020801020410020160200202701008450400,357))) else (if page<41 then (0x201de10020d050401e0100c0309050301e0100f030501e01c020601f00c03030638060201e7090c03041c21070202af0c0a0c03091f1940090102c5080403053d060201e0100f09393f06010f0c031d100f05053b0901181b03d12e040101f00c03091805011802ec019a14040101e01c0303060806012d33ba100183040233fa010433cd027e024c050001800101181b02d1018d22050120010120010204010202100201602004030101f00c03030160200202700103101002020c0202030101f00e020201fc02014b0400018001012d35a810030234e57a02032f34bd027304030808020233f60f0203038c07080120050133c8160a08711f060110010308021e030110010308041c030101f708060a040201f807030f06180601308a01d92c1a2005021010020231d101fb0735095706032f34b43203031808020231cd02912a60040406022eea01ce7c73222c02070233d413018603035b34d002045b34ce1f03035b34e60204348e070110040102d32e901b02e05b28100f080120010308020e03013680361c0d040120010308040c03011b02d101892008490600,414) else (if page<42 then (0x1e01e020601f00e0105043806020f03060a0e01051a22400a0101cf0e10110144060202bf080601073d3d070101b20d0f17180703020d090201f00e01054102060233bc061103080e01050416100f0901390a011a043c2122050101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e030120010310010304087803012001031001030440020208384003012e52020201ad4f032e04010c0420030110010304081803016001031010020233af01fc0f0c295b06031c0410030120010304020e030120010304080803012d31cd01e010143c1d200802600103041c020210100202700103100103040c04030101806304180a0806022001031002024d0400181b02d101ae040133fa010233d101022d33cf0180030102c50f080403057c07012d31cf01e0100c06060301e0100c03030678070101e00b060b030929070201e11b030927024f07012d31cf01db150c061d1c080231fa0201de100216270c0802121b033004084507012d31cf4001a01c0606181c440a0101e0100c03033e060231fa0201de10021638404c0900,421) else (0x10021e03011004020202021c03011008020202060202040418030133a30467030233f83e2f0302602002021b02d1018903035b31dd01e0100f0a16070310101003010180010320020e0301181b03d11d0402018001032004020202020c030101800103200802020206020204040851040001f00f03020418060130f0018048180718030e08010180601f0302040850080003af0102101002021e01030e020180030120010310047c0301200103100103020878030120010310010302404003010e022003011001030208180301600103101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e01050478070101e0100e01053c060231a902af100414050331f801e0100e0a050301e0100e0109050301ed060b010207060301e0100f050438404e0800,340))))))) else (if page<64 then (if page<53 then (if page<48 then (if page<45 then (if page<44 then (0x401011e0102180802020602570300349c01022d33f302022d33f10180030135cd69020235c838020335e818361c040101e333cf01800e14050101f806011110050132f37c150a0b05015b34cc1c0407050135b20e573207010356080001800101080102042002011e01011010020135aa0838560a0c06011801021c04080301060101018219d60209018219d52002085806021e09021c010233c801890d120402180802020404020102550200349e01022d33f502022d33f3018003012d33e8086124050104030b0103120601039c0105039801050394010503910105038d010503880403111005015b34c81e020b0501359c01022d34f102023499018502022f33ce180801830502349e01045b33f302042f33f1027e04022f319702b10d0102070702070f43300d0201e134e40f0302329401e01f0908032d013f0a0a0235c601035b34ef02035b34ed020302e015027a0403358f01045d34b43903035d33e70180030434c44d330604025407000180010130b71b02d12e5b050230b71b02fd540920510700,391) else (0x2f8503f00201018001012eef039060030130a302da40084e05012f33ce20403e05017c04020202022003011801011c01021e020403011e01021c04020202025b0300022d5a34c704022d349d02022d349b02022d34990180030135ee5639030101d001fc020401807c02012105012f35831e621e0501022d358918740c06012d43328f0629110709070f0307070f090710012f349502042f3493067a065a06000180010108021e03010804020202021c030108100202020e0202040c10030101b52eef0383303705026020020234817a02032f34b40204308a01e0180d1a05030818080301018001032002060301018001032004020202020403015b33e7671f04025b34ce020433f61807015905002d2ec5018003012f8602b2771039050133832e23571905012d5b34a22068040b1208012e2360030201f807030e040233d701800806571f020802100a012f2ec1047c040232f3710b071d045807000180010106022003011c01d201f906051d06011c0101080103021010030101f8071101060a06011801021e0208570400,397)) else (if page<46 then (0x1ff030204083006020705050806052407021404060b0708214008015b31e901e01f09040430013f0a0102ad0c130903080c243d090101e01f06030835060246019a1f07020902131a050a0201e01f03060833060301e00f1009010832023b09015d33e74d33040102a80e11090404300905320a0101e01f0903082d0f31080101ff03063803020a02022d0a015b31e920281001971009201803040e2b0e0107030908042918070205050731061128070101a001901f090f19100f08035001901f090f1913020a0a270b0134c20103135a26030130fc02d30e0a6818060134c201035d33e76d030234f00667030234c45a1313040132eb0e3249040301ff0302040810060134c45a1b0b040135a90f0829490602060a090106045a1c040435c00a6e080402046008000180010102041c0301040418030102100202040c02020808100301602002022d01cb31f80f0b1e07030f090401cd30b201e01e0a050a080803021e025f040001fe01050408105e07000180010159328101a30455030c1420090104021e030104080202020618030104100202020e02020808100301602002022d01f9308601e01c0c06052d31ff01e01c0309031408032d01f931e105230305090b0903041c0403011c03eb0202018001032002025d040032e102c9087f061806011257130d17050135af7c06030301fc03030e10050135af7c150f5c05002d34ee5b0300,519) else (if page<47 then (0x33d409018003035b34bf7a030334b90140310e050303a6010403a20104039f0104039b0104039701040393010434b9780204080402720805035d34b10c740604026408000386010202ea0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c02020808700301023e0202043c02020838020210304003011c193401fd01020c063b1205380c016c01d00b08090304020734330b0120031f02040632070132e02e02b10b0a021d1a04090a0230fe02d10e120c300403062f0a012a01b607090f05061f090f260b012d2d338401ff1230241220090102021c030135ab027b08040202060202040418030130a402d11e1b050408101f100a02020e0202040c02020808100301048931e1043d0403028e33ac04402d150a070108650a17096106001c03ea020134c001022d349702022d349502025b33e902025b33e70202338f010234af01035d33d413018004012905110179050101e01f030204087007015b33ef02045b33ed011069050101e01f03020438060201e01f020603010d0b03020c070301e01f0306040401e01f0504083040600800,423) else (0x35be0101018735ba020101b733d4018c03010180010106021003010c01015b33d90180030234a9080672080906010801020e020803010401010e01020808020206026703005935bb02012d01b634e1030101e333d4018d030134e601022d34bf02022d34bd02022d34bb018003015b34b207012063060134ab0e6f060f05012d32ab01ff101117500407090133e25229030203ac31d90e720e05022f35aa020434b971040b046606000180010132aa2001c01c030a130318090133da01fc06021c20470702080102041002010e0101048931c5080854080c07012d31ab01f00f0a0631331009020801020c040803010601015b32b301f0153b371007026f19e802077119e7086806020e07020c010208080202040402010265020034e8010234c101022d34bf02022d34bd018003012d34b640310a0e060103860d01020b0501339e427d06040135e601022d35bd02022d35bb020234dd018d02023384018502022f34bd02042f34bb027e04022f34b00840430502318b075e20040231d9018012030234850402640400,394)))) else (if page<50 then (if page<49 then (0x52a0a39020408070101b532a501fc0c0f0920400a090201b732eb404906027007000180010102040c0301040408030101e32d33ba02402e0602020e026f04000180010104020e030104080202020608030101e32d31ff01bb41030a220802040c0403011002026d04003481010133d30101019d32e6020132d001012f34b0018803010180010133d010205e04017132a30241040132ff10083e040133e3010232c620020104b431f0020233dc0c1b0301100101080101040101026b02005935b702012d34e702022d34e502022d34e30180030134b10107018934af0801403106080801358a010434e101042f34df02042f34dd02042d358b02067a05025d34b701202039060234a908067204035d31f102be0801403108080234b108012057050334b10801710602066a08000180010108020e03010804020202020c03012d35aa02032d35a802032f34bd026b04030808080301100206030110040202020204030133d70b521a0f0502038c070107016906006f2ee50202592ee30180030130a302a33d350e0a0e28680900,397) else (0x32a702912a45040234b8010633de2a0a3902047807000180010132c401b11e01c0171810120e090202060277040001ad01bc040803040313130703760c000180010134fe023e030234fe10304c04012f3583067508050104020603012d31f702c331251a0602040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135d9010135ad010134ff010134d6010101e301025b01022d34d4020133fc0101018001012f34b8780301018933e17303012e35a267030103dd2ed80391460401358f01025d34b42003010801010401010273020001e134d50201358d01022d358b02022d35890180030102983f0402142404081e09012f3583018003023585067a03022d34ba4031040232cd02b00e0a0707041e261a0a02338101fc0608064f21070332d902a401090b11033c1f090334fd0106050911033c021d0406720d000180010102020c030132ad181b02ff4b080602020602020404020235b07a0602087106002d34e102022d34df02025b34b302025b34b1020201e333d70180030134b3057b030134b3067a03015b34b9014039050132eb0e12204908700700,426)) else (if page<51 then (0x1c020100f040201c02018030301c030020401e0100807030501020d23080709020302110201860c000180010135de41170d1205012d35ab066d0a01810600308101800180030001807f020035ad01022d35ab01807e04000180010101ff413b027d050035af01022d35ad018003012d33ad01fc0c092f060233af01fc0d261140060133af01fc0d024431060133af01fc0d12251f210701338702a40d261f131f0701338f029c0d262d07030e0c090135d8010435ab027e027c05000384010202ec010202cf01020202018003010240400301018119d60205018319d504027c0406017c01030202027b040001fc020121600501181b02ff52040101fc020141040201fc03020401fe01212040050102ff330d103505011b6b01e01f05043813137a0a00018001011c03c902025b328602b333170d1208080102020479040035b00102358701022d3585020234ab0102018934a90180030101e3319702b00a02030732080233b2010632ab01f80d1b2040060134a301021211051e1b01230a01338701f80d12482106013585010431d90e57030230f9124315040231d049170d1b050132822901f80a1c02021e261a0a0134a30e08120f12070721100a0132b101980102120a200325090301e3328601e70121180712080234ff0d12291807050d0f090134a30312110614041e0c1406780c00,499) else (if page<52 then (0x106120f28050401910e0121160a06042d32fb01c0300405319601e704050807060301f107030421050201c0310e051c05020a3505040107070901170a022202af11010f3f06035b32af01b70723170707030703021a040803020c0e021e1a070502d7021e0218050211080201e11707050c050201e019060533050330a201b101dc1d040401af121f03052f8501bb019f2404062f8501bb01c0031d05052eea1b516a018f1030110805018d0401a229040d100f0803141104080703090c080302ca4603071001030b0803308d02d70208319501cf0a201005050a01b60a20030d050a08031001d010080a0706032e07090b020f05050f08071b08080806080c02319601f00807180207070211190e0703060111080312200601060b06035602eb0e0109100604029f1e170b180601020708060b0205170303010d040101870900359a010103ac318b65030101e0100807040201e0100e030301f008060141050101c0300807040201c0300e030301c038020401f0080601210501038215020101c0201807040201c0201e030301c038020401e01806011105013f050507100109040c09011c110803062d34da1207070906041e190703060e010b080102f9080703020c08070202df100e0109060a070101c020100f040201c0201e030301c030020401e0100e0109050131be0102039f0103039b01030397010303930103038f0103038b080401860400,523) else (0x18d01a63003070907030c09022d02e303180404038907030e0901030b08020c0804030c0a1507030a01b60d040f0a10050a0902510291100f30050301af121f17040302d90820030508060a201110060402e120070907050302ca3f0502030710010609030185019f07180439060401d70a1a04040302ca46030711030307031a1f050108050202e02902030517030403050a0b0138010201c03806010523060220200202180102300103101002020801023e01031e01030e0208030101c0200717011106020b029d07050c140e0a04060c02080e0e020e2306070b05021e190713040302b62611070c040308080201af181910040401c02007090f05030c2808030507080703200b020702b63707040507030503070a013801a81b04050330070301c020020501af18191004041c140c0309040f07030c018f20310b05030c08030289083007080505070104010102b30806015e05023e0102221ab60203221ab50203202002021e0102300103101002020e01022d1ac602042f1ac5040c0402380103180103080802020602020101b7010901a70802040c040b07032d2f2d31ff01e010060501c1030b020807060301e0100801064106027501a807070802102807210101870c00,457))))) else (if page<58 then (if page<55 then (if page<54 then (0x2ee010633941702080406380707070404121e0307020509070301b71824050705020609060b1e050401c227200117010607020a07070507040602041724030112060130010220200202100102380103180802023e01031e010306021003010711010f1a07060401b718290601051c070201b001c33c03044902b304022d0e060301b001c03f0509050301f9070f02101a070707130a02029e152c070e040f070218070804111f06030804240804030f07010185019f07183a0504019f2237030407111335040407050a21040501b201bf1029040401c02018030401e10e090705050202a937040c0c0703020d09010c010131c401b60a1f120707170b090101e010090604031b01830401ca22040807040401ec0405030338070202aa0e3a080403029e18290e011e060232c503020c1005042d01e332be071f022f07032fd81b4f01fd020903090c20130b0301c0013707040301f10a0418040202ac03300f09150602380197110718050502bc010838019f091004063801a807090f05053801ab0d0b04191007030f05230305190f20030433ab04060e0404190f02060d0b041907090f070201c31a0a18040301c0200709010e0602028809100f19130603019f10341004031b5b6001900f063b0705019f241d0305043401ac0c0404071910030c0a01870d00,488) else (0x210612060e03060101a701073011031c0702318e0d1a0a0e0a0e070201880a00018419d40201018419d3020110100202180103080802021e01032419d202052419d1041c04030e010306024003015501d6010709090f070301e0100807053d060102aa110601210f30070101cf10190601052b070102b6010702af050901211728070102bd1008071905032001c01807051406032d32fb01df03052d34ad08071e050501c31c110804030e11011012070707022601ca0f071008071b0509022d32f901b7390b0422070120010201e0100f051d05023010020238010308080202221ab60203221ab502033e01030e0103060220030102ba0503071e2306022d32f901df030508020e0208071907031f0a0101c0300807051d060102ba1509011127060201b001c33203040c12200a180502010c15270e0a060201c0350a050c07060201c00f1107170118070101c020020501c007191e0105130701019f180c1428050201f107030410050201f10707050b050201c80718013905030185019f071804360603019f243503036001980711102006041c0c110c180503019f30020501b718020501cf1811030501c00f1203041e01a201370717060302c9310e030402fa070709071201870700,459)) else (if page<56 then (0x18101d0140d2f0502061b0f031d050231f002d6020807110f070202a501075001a8071110050407140d280403018801b60802310504019f082112070721070101a708120807031f1f080101c0010507060b380404060b10030503110d280404061b0f1904042d34a10721210707031e090101c030080705050201c0300f030401f0080703021c0601182703020c07050418090101d9080106050913070132d801e00e0b06052b070201e1061206031d1007021b6b1801ce120703021303260b03019801a60a0e020807111807110b01321404030a04100701050304030e0504029c0312131c041f070301a201b20e310e030d070301c0010507061b38040418070804290504029c3f030e1007060301d72404030302e9600301030e060138060107070310010d090101c020180705050201c0201f030401e0180703020c06010201de020e0f053107020d0f0d04080716070201f807060b04010198019f05020a0e112907070a0b0101e007090f040401b1040c040b03350702019101ac142803050f070231d527074d40018f21090f0702130c0a0e030283111e0f0109050702300b040903030603090901019f2808210404019f1031030501c00106020b01091820060501c31d100f04030401ab02020829060602ec01070291040c040b050301d6070d130a150a0306090101c020100f04031907100502050305080201c0201f030401c030020501e0100f03042c0b05030c05040c141c03090303020401880a00,547) else (if page<57 then (0x2c9300206080403210407090c0318090c080705120a0202bc1d3807040301e92018030407060201e9010701c5201807050208070102b329070920050202d9081808100708070801070c02ab08010526040a0406180c0202ca0711101a011d010909032d02df041a01030608080202b329030d120207050304018a0b0010100202180103080840030108023e03012001031001030804020202023c030120200202380820030140010308021e03014001030804020202021c03011030020220100202380810030140020e03014004020202020c030108380202202002022001030818020230010310100202300103100808030102b30806011f2018070201c02010080705012001031002060301400103200402020202040301019710102026020189070002b00f05050f080741080102b201060401d10b100f050301cf14100c04030198070812040501e0100807040301e70c08030401e010090204050301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e3001880800,400) else (0x1c0201f030401e01c03030608060101c020010f010e05070101c007190718050301c020100f040301e0070907080302018c080033e10101019d32c6020132b0010101fc02017004016001014001010105041802011d330801300101240101220101019f1e2a030301bd0327030334a307180a20180602019f1e301214050101bb05201f0402019f340205061d1e01021206011001010105041b2418060301be40020401e0071701060e060102bc23081601070d070101e01e01090b050101c0201f09090501080101019f10410303019f1031030401c020020401c7010501af1819100f050234c12a071001020c070201cf0828080706060104010102018b020002bb0729070927060113029d0e0107021807052d01f00f0901170313080313029d0e01071d040f0a260a0102b329040f04022101fd020903070e200e240a0102ba2902080b0502210c01f0010209030502022c0c040d0202c7010502c2010502bf010502ba010502b7010502b3300c0222050101e130f6028f210807020f080202bb010602ac07300908050201e130be02e81108071f070107062a1907050301cd022e02080205031c090101051923040c020c0105040c0c0102be1e1903040289180705140717070202c91f1907031408018a0800,470)))) else (if page<61 then (if page<59 then (0x1c0201e010905022d02bf043a010306070201c0201f030401c03e020501e01e0105040806010183019f0d1e161e010904040a01141d0b05030c03018e0800101002021b02d1092004031c01030c0440030120010310023e030120010310010304080202020638030170018c030c060a312308014001021001020420020101c00b10081c05010818020110300202201002023c0410030101c020100f040101bb0c2406040240010320010302b13c060510050304020e0301400802020206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101a11f3c030201c0201c030201c030020301e010020301e7090c030401400103200103100202018d04007e01e0110b0309060201e0100c03030638070102c5010602c0010602bd010602b8010602b5010602b0300c030918060101c007191c03050201ae0201e01505020111080101c0201c03040d3807030603030e080101c020020501c11f1c030908018c0700,373) else (if page<60 then (0x1c020190602080601328302ec12020705060101b7181118070503070102b32c011d010c060201cf2d020401ef0d030a040231eb3c10030301ef090706020191060001e0100f03023c060101e0100f0306050201e0100f05040301e01f020501f00f03020438060101c0300f03021c060101c0300f0306050201c0300f05040301c03f020501f00f03020418060102ea32f91b3711050101c0201f03020c060101c0201f09040201c03f020501e01f0302040806011c0103071101020408031c0407110303010306090102e0100c03030604070102bb20190f040302d82008070603019007001e01030e0240030120010310010302043c03012008380301400102100102022002010818020120200202201010030140010320010302040c0301200802020404080301023e020220200202201e020230010310100202300103100e02030101c020100e01018f060001b001e01e030501e0100e01050438070102b20e33030502c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c018e0700,403) else (0x232001de01051a06040216200c0c0101f90309020c0c0429100b0a0102b707180140050202be010602af180110300706010f02ab041404060b032d03040b0101c80e113a070502019208001b02cc020c2005021b02d119030310010301f00f03020310060202b8050a100840060120010310023e03012001031004020202023c030102ee050a1008053b0701200103100802020206020204043803017e0201de10020d030633090101ff060a20300501050407200302042708012020020232fd0103018731fa0203301020030101f0030c091b1d1f070140010310021e030101f00f03060734060201f0030c091f1c060240010310041c03014001031008020202060202040418030102b10d0208201917070131ef400202103002022f85038a020320200202200103101010030140010320020e0301400103200402021c0308042905031c030809081c030c080101d70907110f0a10050a090101e71803022b050201c00f300302041f070201fb04030d040232af0103400103200802020206020204010301ae0201db120f0104070202ed060a03030801910700,411))) else (if page<62 then (0x2a103180920042507012e010202a93c0824040120010103030503092a07081c090102c72d0f1b0401020c0c29040f0602029e1533030303041230040302c7022b060e160601040e430302029030e03b0f02b301201110150a0101b718301104027301c00c32010b0613080102a4182d14040202a5043c0513110601029e020c0901301707020a380205070a0607020c360204080c040d0801019f1e231f04024001a01e221e050302b329030409110603030b10230f0f060302df0d0809010c06010f090304111206080c070a02019f1c020403120a41040302a51c241c04031001d00b0809050302a9172a030502a02129030502bd38050f08030a070108010101c00f20100402019f18020411030441040302ad01064001a01828040401c020020401b718110304221a02010318060302a00f290a0204100808031f190705040706070104010102019302002d31b7020102a407110701470601040b040c0444060102be010502bb010502b6010502b3010502af010502ab18040242050102b7071801103706012d32fa01a907070a0e0220090202b007070a0707041e08020b02a50703040810070402b70302020a0e11112609012e308d02c91f19050330bb02c91f12070717070102a20d130b0403029d01060e110635070202d10806121d1309010d01920a00,489) else (if page<63 then (0x2a7050901070801112008080b0101050c0d23050501c0201e010504060102b7031807112d06020711133507050202cb281703210503221a02010306120102040301960c0060010108010204400201103002012801012401011e01011001013801023c0408030140010304020603013c0102380802020404020102c841020302dd010402d9010402d4010402d1010402cd010402c83804030202c83306030305014001030802020301524201bd030e3111100101950a0002bc010602b9010602b4010602b1010602ad010602a81804031130060102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e1006016a4402019a1f0504081103021a0c0301bb14200d0309060101c020020501cf111c030306060101c0201807030201940700358d01015b34b6020101e334b402012d029133d9030101fc020168040160010133df57020148010144010142010133ce0f012036050101fe014127040102b80429042501930600,368) else (0x1ff0305280828060140010208200201021e02010201f6020104180b150b1d0a01070503062211081708011010020131ef40020208380202202002022018020233ab1010080401400103200206030131d902cd041820240602018b0201c03d0502040602110a02400103200404030101b90720190602060101bb061f1f03010199070001e0180703023c060101e0180711040201e01f020501f80703020c30060102b93807030e10060102ae37041408050201c0201f030204019807002001020801020240020110300201380820030140010308041c030140010308100202040c1003012020020233b50103200103081802023e02080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806010197060002ba010602b7010602b2010602af010602aa010602a718020507030e0a06011130080101050418060111082809014201b607031e1a0711080201c0380601050c0602080708012b07050903100a0102b30428070e03010f01960900,385)))))) else (if page<75 then (if page<69 then (if page<66 then (if page<65 then (0x1fc030c0c0a05020401020240020110010202af1c020930050101fe01091b040301fe01180c1d230601400102040102022002010818020101b90719071906060120200202201c020201fe01144a04033e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a5204033c01031c0402023c01031c0202030101b001c0201e040201b001e0020401c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c02011130060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d020109180701221d030608110203019a090001f807030213050202b7030401070948070134910103180802025b33e6070140050120010308023e030120010308043c030101f80703052805023499010320010308010334c601045b33ef01100402020e0202040c30030132d801e00e0a07052b070101fb040315202801990700,361) else (0x1e0110806050429070102ea2102023e0220030102041c030101fe01060e3405024001030208180301018b01c03f05040811070140010302100202080810030133ab02130d040120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe0105040830060101e31c09080f210601083801be01070d15160a090201c03e01050418060101c03e01050c050201c03f020501fe0105040810019e070001fc0309080b050201fc03120a4405011c0440030101fc030c0c093f060102f0010220010304023e03015b33e8040739050101fc0303250402200103040838030101fc03121e040220010304100202020e020208083003014001020420020103901e020101fc03181028050210100201202004030160019c03091f280d070201bb06200304018101c11d03160503070103ac01022001030202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a8010602a53c03030e1006012eae03ad02019c04006d01fe0160040120010201fc03111140019b0600,411)) else (if page<67 then (0x2c5010402c1010402bd010402b8380403040140010308020201a5040002bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c18080102cc010602bc0c041904060e070102b00c0305070c10190c0901010e09181908060301c0300107010605070101c0300807030201a4070002be32f952030120023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c020208083003012f8502ea0203202020030140021e03014004020202021c030140100202020e0202040c020208081001a1040001e01f03020408300701018b01c31c2003060602018b01c03f0302040602018b01c03f060318060104111017030e06020703021c1703020c0802018b01c03f03051b02da060a20050501c0011f1f05050401c03f02060f060327030204080802060e13170a07100701040708012805052d34a6042117030e070909011a02b1010b1f14050202140401a00c001e0240030102f0010220010302043c0301200103020838030120010302100202040c0202080830019f0400,403) else (if page<68 then (0x7f19d1020340010310040401a9040001f0080703023c060101f00807031e050201f0080705040301f00f020501f80703021c20060101c0300f03020401a807001001020801020240020120200201380810030140010308040c0301400102100102300802020208020130100202300e02023801030808020231990103380103080602030101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a609050a1e0320070102ba0e0118061a09070102a3030e102805030711101b0d07060201b70a2f0b040301c0300803040301a6070034fb01015001010801020440020120010201f00c020301f8040320040101ff110709171c060118010114010101f8010611311206010e010102b00d23100c0501400102380102040802010c1ad802020c1ad702023c0102380802020404020102b445020202cd010402c838040301a50500,337) else (0x6f32a302022f851a02c73c040202d90804020e0226070233b20103019d32970c0201ac050002b007030202084107012d34aa02032d34a81003022d34b00203080802025b34aa0f030334aa070803035b34b2020402be010502ab01070140050110010308023e03014519d202034719d1020310010308043c030101e5020809073006012d2f2d31cf01f80706032d32ab01f8010605032d32ab01f8030421060201ff03020c10050201f807140d2f050131d101f8070f12012e07012d34ba02032d34b8020310010308010334b1010502be010502b70801200402021e0202041c020201f8070315040301ff03021318050202c007100c20050101f708062a04020c030507150c031808012e30c1028a02280f11070133b301024001020810020101fd070f040e200f070132ab01f807070812210702020e02016f31e0400302083802026f329002033010020233ab07090302300808030101f00f062204030c030c18041907070101f00f0302073606027d19d202037f19d10203400103100206030101f00f0302053a06027d19d2040401a90500,404)))) else (if page<72 then (if page<70 then (0x1f00f0302071c060201f00f0a1806050201f00f0c18041901b00700441a940202441a9302020e024003013c01011001030208380301100103022002020818200301300102551a820204571a814003033e021003010c010101ff050108040301fe010504053a060240010302080803013e0102301002020e0201af030001f00e010938050101f00e0121040201f00f020401fe010918200501019d3290040f04016f32c30c030101c03e0105040801ae07006f32d202010c044003013e010101fc0303150402100103040838030101fc030903152f060101f00f030618230601100103042002020818200301400102300102041002010e01013c010237199202053919910208360502301002020c04020101f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101f00c020401f9030321040201f00f020401fc03091820050102a1030a0334050202b30a17101010060133ab02080b040133900201ac0300,369) else (if page<71 then (0x4030b032705020106050913170a0701083802023e0208030101fe0105011b20060202040b10061a060201fe01051c0719060201fe0105012a1107070140010302040403014c0401fb030b0a26070309014001020802020101f80705130a1f0101b7080003b1010101f806011130050101f8060121040201f807020401fe0111102001b606004201014001012501f8070315072707010a010140010204080201380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040010023e03011004020202023c03011008020202060202040438030110200202021e0202041c0202081820030132cd0103018731ca0203103010030140020e03014004020202020c030102060801b1040001f00f030204050201f00f060338050101f10608050537060101f00f03021c050201f00f061b04025b32b301f1020c09060301f00f0306040301f00f05030401ff030204040302aa010832b301f001020b01070218090201f00f0505172006010c060a14040201ff05040118021d01b00800,390) else (0x20e300301021e2003013c04020140020201bd040001fc0303060830060101fc03030e0729060101fc0303011d050201fc03030618050201fc0309030401ff03060810050201ff040d030401ff0405080b0520070101fc031216040201fc0303190c19060101ff090310141106011401eb0a0a0d03110c01bc09002f850102432eac03900301020240030130010102f001020401030220020201fc03110b0620060102f520080e04013c01023e02040301040201bb03006d01fc03030301fc0201212005014e0201fc01040d2b0701ba09003c0101020e300301021e02021010200301380802010401b902002501f807030202010732090101f80703020c30060101f80703021c050201f807061b04022d2f2d31cf01f80711070301f80705030401ff03020c040331d101f801060f0210070201f80711030d20060101f90605130a1f060101f80711070c050201f807031e031d060101f80703022b050202b00703040809060301f8071404181101b80700060240030101f80304030e31060108010302103003012d32ab01f80711050332ab01f8070708021021080108010302200202101020030101ff140e0e12050101ff06020402040e2a0a01b70600,447))) else (if page<73 then (0x1c01030c0408030101e00711030201e01008070401200103100206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c504007e01e0100c030306070101e0100807030201c4070002023c0301020602020404380301020e0202040c0202080830030101ff040e2a0401021e0202041c020208180202101020030101fc030315091b060101fb04031e17050101f50a11050b15060101dd041e0504080d01c10800038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff0504081020060101fd07050306130f0901c0090002043c030102080202040438030102100202040c0202080830030102200202041c0202081802021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a080101fe01141419050132a401fe01140a0d1601be080004023e03013801bd0200,383) else (if page<74 then (0x2d34b202030808020234aa0708030302ab01070120050110010308021e030110010308041c030101ff0305101805012d33ce20030210100202180802025b33d01f03035b33e8070110050120010308020e030120010308040c030102ec09200302081802021b02d119030310100202100103080808030120010310020603012001031004020202020401c9040001f0080703021c060101d00d0502080514070101e0180703020c060101e0100f03020401c807001001020801020220020101ed12060a1805012001020801020210020110100202100802021e01030e02080301200103100404030110100202100e020218010308080202180103080103020602030101e01008060101c706001001020801020420020120010208010204100201181b02d129040201d31008080c05011010020210080801c50400,314) else (0x1004020202021c030110080202020602020404180301101010030103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f030204050201f00f06031801d006000e0220030110010302081803011e0210030120010302040c03012001030208080301021e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c04200301100103040818030101fc03030e0b140601101002021c0410030120010304020e03012001030408080301041c020210100202100103040c04030101f00f05040118060220010310020201cd0400181b02d12e040101f00c030918050102a4030a070c14060101e01c0303060801cc070020010120010204010202100201101004030101f00c030301101002020c0103020202030101f00e020201fc020101cb040034d301032d34aa102001c90500,332))))) else (if page<80 then (if page<77 then (if page<76 then (0x20e100301041c04030120020201dd040001fc03030e1001dc060001e133ec020131a901022f85010203ab0103432eac02f0030102022003011801011c01021e020403011e01021c040202020201db030030f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c100301081808030120020603012004020202020403015b33d018070101d9060001f807030e1005015201ff050c010f01d8070006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d7030001f80601111001d60600080102042002011e0101101002011801021c040803010601011c010218080202040402010201d5020002b4010502b0010502ac010502a9010502a5010502a00403111005012d33f302025b33ef02035b33ed040201d405000390010210021e01d10400,327) else (0x401010201eb020034e901ea020008020e03010804020202020c0301080808030110020603011004020202020403015b34aa08030302b7010502a40701070101e9060006021003010c01010801020e020803010401010e010208080202060201e703005b34b6040301e60500080102041002010e01010801020c040803010601010c010208080202040402010201e5020034a40d01020b050134e601022d34bd02022d34bb02022d5c01b532fa0c05025b34b9020334b1010402be010402ba010402b7010402b3010402af010402ab08040201e4050002021c0301020602020404180301020e0202040c020208081001e104001c02ea020101ff030204081001e0070002041c030102080202040418030102100202040c02020808100301021e0201df040001fe010504081001de070004021e0301020618030104101001dd0400,321)) else (if page<78 then (0x2880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d020002900101028801010284010101ff010101fb0289020002020201fb040002020401f90400020404030102060201f7040004020603010404020108020201f5040035b5010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f302002d01b633d501f2040002020c03010206020204040801f1040002040c0301020802020404080301121ac60203121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed040034ba01013381010132d3010132960101019d31e6020131d001015b03db30de03011001010801eb0200,306) else (if page<79 then (0x1dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101f1010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c602910200,278) else (0x1bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b9010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d0010101cc010101c8010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001da010101d5010101d1010101cd010101c9010101c602bf020035a0010101e202b70200,278)))) else (if page<83 then (if page<81 then (0x18c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a9010101a5010101a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101b1010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd0200,278) else (if page<82 then (0x1900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a010101910101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c01010197010101940101018f038d020001a8010101a4010101a00101019c0101019701010193038902000197010101930101018f0101018b01010187010101830381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f02fd0200,277) else (0x5c01015701015303c902006901016601016201015e01015901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501016101015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194039d0200,233))) else (if page<84 then (0x3101012e03ef02004301013f01013c01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005101014e01014901014501014101013e03df02005301015001014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015301014b03d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015e01015901015601015203cb02006701016401016003c90200,216) else (if page<85 then (0x41348102004133ff02004133fd02000382010102d40101019b01012b33d1020001b301014301011533bb02001533a502002d33a302002b32f902002b32f702002b2ff10200152df702001804e702002d2ff404cb03003504ca02002f01012701012301011f01011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013503ef0200,242) else (0x2b37ab02002b36ff02002b36fd02002b36d302002b36d102002b36cf02002b36a50200018701015901012b01010236a302002b36a102002b35f702002b35f502005f35f2020001e101015901012b35c902005901012b35c702002b359d02002b359b020002bb0101029001012d01012b34ef02002d34ed02002b34c302002b34c10200,131)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085).symm
def seedValue (i : Nat) : Nat := bankIn (if i<5469 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<5469, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨5469,0x35920eb06d03640e206002d0158082038,20,0x116630244c69559286e2bb86480c592ab82b249720b8d18d25534aa61324265c4d009a40b26⟩,
⟨316,0x13304601d60da06c830013c0980388180082005,45,0xc8024de32c46480910131e26384c68cba0bb211849e7155c2aaa1f0c5c288da13e25510aa4155d08b811581f204c1017e148024c8137167e18b42cf9534027845788bc91ec2a8e55089a38b260a103d7c810921b⟩,
⟨305,0x1e00eb06d036418009e04c0180082005,15,0x4d10aa2013d2a902e30aa60c430278209c09895472a844d1c90d8b88⟩,
⟨305,0x3ac1b20a904e82600c0005,28,0x3be13081220c9013e402fc97212722a981264aa4059f2a682e2caa2095d12c004c45c410622436055c0ac134626900170593015b⟩,
⟨316,0x3649a6f12583841b209d00f806402800a,15,0x77c2610244192027c8972127220c42c98aa615482a884e34aae1546⟩,
⟨305,0x1d60d904e82600c0005,21,0x82702602e444b1813c271a02fcaae0499171655182cf95340d9e1b38098934800b82c98095015b⟩,
⟨316,0x1a6fce809281d60d904e8260082005,53,0xf23146c310c74c8c09149822f00a80aee159e2cf85d6127024dc49a0939130c13e42c404138c90198c042007f813a026004f87a91437271a3e2caa615592ab85520aa295462a8839d4992132e26902c984c181310b3e18b40ad953209821264a9a121b⟩,
⟨317,0x1babd6485e02000f807583841bc0c105b82a413a0910308160082019,30,0x90391bc2a4432d4a8e0bfb20ca2f94658896f09de22d86049559188631644bb8c901f1631a4aa60c2b26484cb89a0133f26824d204c184c1⟩,
⟨343,0xdd5ec8c2f010007583841bc0d9064830413a08003c81c4082038,21,0x1303196a54885fd951c17ca31f0451096f116c30246159324265c4cfc9a0955918b222e45931340⟩,
⟨344,0xdd5ec8c2f010007c03ac1c20de06e03641920c105b82a414009d0488200082038,12,0x1f1e52007a98f5f2a1225dc7940c4302ae32405931055⟩,
⟨317,0x6f5f75797607c03ac1c20d906082dc1520a004e824411006102b0120088041010007c032014,49,0xa8719e016f8a3486032a4229548328c47196231505778aee14b210405258ceb1a9636705670cdd18ce55400ac127024dc27c4aa4013d26804cf898e154a2a8e55089a3932e26482c984c184c120aa444878d0bad17582eb8a089437⟩,
⟨317,0x37af97607c03ac1c20d906082dc1520a004e824411006102b0120088041010007c032014,24,0x15dc10405670a4b24e049b867589f11b38552066e9550191e5534aaa813d2a94551caa11347164c41548890f1a⟩,
⟨317,0x19d012504601d60d904e8260082005,65,0x8b3180650c8208841215dc29646220ace1496352c938126e19d627c46ce154819ba55406478c682a9a5554aae013d175c4c3002c027a1e342c4040e882703e2042007f813a026004f8615915e22f247b099f154a2a8e55089a38b26130604c42cf862d02b654c805f84c1093254d082a91120d9e04f0095121b⟩,
⟨344,0x2320eb06b03500f20680308160082038,15,0x2b3857708a012de30acaa39542268e260ca1a938b2aa05554aae138d⟩,
⟨344,0x19a212504641d60e106c832415209d04c01e4082005,48,0x60c00687420668139438fca40147a009e3904a84837222164ac46a58c441806303c0ac127024dc30ac8f60e75267c2c980ad80bf09821264889121b270e4e207c50c682a8e55089a38cdd2aaa55709c69532174a2ea05d70131⟩,
⟨344,0xcd109282320eb070836415209d04c01e4082005,15,0x286858689f102b030ac593138718d0551caa113472a905534aae138d⟩,
⟨344,0x668849411907583841b20a904e8260082005,53,0x1410038292418310d21d0819a0a6514b31c7e5200a3d15052a0c542488592b1181e31101220b0d161e27c49669274191e05605d70bac17502e948f60e75267c4a30aa5005c164c056c09880bf0932444890d938a1f14551caa113472a905534aae138d⟩,
⟨2162,0x1a6ece809282320f907583801900bc0308160082038014008003e01c,49,0x3c5196832bc8dc151d2a4426741ad15052a0821c888b86c222162a1c45a8c440b422c3c4f88e752682260c90d940d27123e28aa4154d18ae31a060f954a2a8e55089a38c2b2680209c6ce11b126181b3c66e95552ab84e34a991534⟩,
⟨2208,0xf907883ac1d00c906082a414c092,5,0x15091c80445c8858e75⟩,
⟨351,0x1bd6ce808c040a1600a003e41d60e006082dc13c071030816008203e01c008002c005,22,0xaf874c0bb632c08e092242a4e548400a005c1306555462b8c682ab8307caa515472a844d1c6159340⟩,
⟨351,0x19d012503e41d60d904e8260082005,61,0x1cb0796013c18303721d083c684cd07d61bde3900a4c148028f4057c62208a024ea344043911ec1cea162059301310c5a130482a911224364e1c9be938a27984e2ca0693891f14551caa113470b5e115441384990b3e056c6ce11b126180560367813c02543374aaa955c271a04f4a991534⟩,
⟨316,0xce809281d60d904e8260082005,52,0x2a124420720110b188827c46018c0f10b8213c64788b802be36708d8882726180560aac154819ba4d586340f8a2a9a5554a1a955c27164e1c9c6813d0d9e04f090d8c2b1cea4c9099713402a94551caa11347164c04a84c181312a64130424c9534⟩,
⟨317,0xd646a6c2c00f10700344192080030816004001f,5,0x5be150e18189338ac2⟩,
⟨344,0x1a6e09b03ac1800a9053821c100058020807c032014,12,0xfda10f41f484550b5e20746ce069322bc45e48f604c1⟩,
⟨351,0x7883ac1a00c905802a414c092,7,0x542472011851cea4cf899f9120⟩,
⟨2162,0x4641800800350104074038018008003e00a,8,0x5281d4c2d285da0bce4e1c9e6138b⟩,
⟨2210,0x375411907583801920c0054824810e06102c010407402000f806402800a,23,0x57c09e8c440f861f584390158281a4eec9c49387185645788bc95472a844d1c4c184c12a9a2368aa311ec⟩,
⟨2423,0x7883ac1920b00548298124091,2,0x796815f⟩,
⟨5469,0x1a40ce809984960eb03881840bc05802080e0040017,12,0x279a504023086060f862ad88af11792682260ca9a0bb2⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨2210,0xdd567404960eb06482a413c0980308160082005,37,0x9771e363110aae8d9c08ba207441383e4027404c0451115e22f2551caa1134700b818b405f84c1093226a05d90cc61ea43d7ca9915341cea2368aa311ec0a404084284059f⟩,
⟨1038,0x6eab3a024b075827813006102c0104050005,56,0x2a0c52548c28df61e66342054383720b4205606078c44076e1f58a0693bb161a2c3c4391389270e10384f888a22a902368367954d2a8c30ac8af117923d84cf899f95472a844d1c02e09830c5a02fc260849913502ec829005080b3e33187a90f5f204254c8a9a0e75⟩,
⟨2210,0x6bdb4da0f807003641900a604c025811c0880438158090006,7,0x49600be0afa29be55207f509f1⟩,
⟨5469,0x35eda6e09b03e01d60e006e03641a00cf06002c013a09804b024812208804382000e0056026012008202800f8064028006,19,0x290452594cb1d2e55300bc8176188636cc4bb88a202b01b3c99f128c2a844d1c5930d28⟩,
⟨316,0x67401d60d904e8260082005,65,0x1469299c37105208e9914985510aae8d28254829385aa8ab614a42b0830586060fac117423c027a104e11841f201f1021003fc09d0130027c50449e713c1271a55702070cc61ea42cc47af8bb2167e26a083110210a1004f026080bf093254c8316859f2a6839d499f134125184d2000a0b260254056c4c18131⟩,
⟨1038,0x19d112583ac1b20c905482740c204101c00d803e017,50,0x66015041b3846140af8823181e310c3a108b3156c2b083eb0753121a324046d86060bce17c4939852008ba11705d909a820c44084284115e23d839d499f133f26822c984c1954c1f165520aa21348279c5044a1b955c2a8c4d102d10827⟩,
⟨1038,0x33a20eb06c82a413a061020807c032005,43,0x32c48c08ae91498442c20b815018862bb80ab8acf192049c09371274175c2eb4986121b081c27c822b024400b0209c1f2003901a8130405f934800b82c984c1954c2a9055109c694372ab855189a205a2⟩,
⟨5469,0x6eaf64610007583841bc0d906803241820b0054828013c09d049021c100041,28,0x260646b483415222a1452a8a821509211c3670958912002be310c0ab88c3192049c093a117923d84cb899f9341286e557082a9112⟩,
⟨5470,0x34de0eb07083201600790308160082005,19,0x46046218ab913f60524658896412e0286c61589832a985520aa213e0286e5570aa309f2⟩,
⟨5471,0x12504001f20f107583701a80d006402c01520a004f0274124087,28,0x1a5837d868f8d081d2848b08690e84299452cc71f945d29305200a3d14692a0a5418a8492b1226c45788f60e75267c4a30889121b⟩,
⟨5469,0x4940eb070836416009d04c010403e005,61,0xa361d32293052c8ac90c0627382df0a781a10278c1b90149014e27ec50e8c432abe2cf897212cd192055784f9155d18564c90997128c164c056c4c1953c2a984f80a08955c2a8c16886630f52092e1038367012a2a6a4d0c7c595482a884d1009e13481cea486c5d28bad17502eb05d70131⟩,
⟨343,0x24a07583841b209d04c010403e005,32,0x2ae230c648127413e4029c621837222163c68aae8bae175a30ac59309832a985520aa214372ab855189a20497081c1b38095013c026254d49a1921b⟩,
⟨5469,0x67472ec24a075838016206102080a003e005,30,0x192869a00ee0f2c3a988db18860dc82ec05d722163c683eb11ec13061b38aa615482a884e009e7155c2a8c4d102d1121b105e16bc413930c⟩,
⟨5470,0x33a224a07583800e2061020807c022005,21,0x7310ea6236c19285d80bae01dc1e583b423d8260c9c013ce2ab855189a205a2105e16bc413930c⟩,
⟨5471,0x1b52d9185e01d60790388160082037,5,0x84e181230ac992132e⟩,
⟨5472,0x1a9d0b003ac1c00c105b82c013a09104382000f8078030816004001f,15,0x3a645260d1a14a42b08a34860b0c0c54842e28c7f18fc5530aa40f0d⟩,
⟨5473,0x1bd703381780b005701d80e006e016,5,0x4400d18114c43293c1⟩,
⟨5474,0x33a397612503ac1c00b004e81c40c2058020807c028005,44,0x178002ecab084600b802b242f507ec11b61cc43a607760bb617d048395602abe0dc8aaf0c2b23d8260ca9e154c279c5044a1b955c2a8c16886630f521f165520aa21344269039d490d91b1105e16bc413930c⟩,
⟨5475,0x69bf2ec0f107583801820b0054829813a08003081780b0020,23,0x28d874c8f0d06e40f084f90a4c02be2d545290ac20c161818a08955c2a8c33187a90f8b2a9055109a40e75⟩,
⟨5475,0xd37e5d81e20eb07003641820b705802a413a098040018404001f,26,0x7f51108222e541ca6e15252a48481c8de1227196a17145b01563267e4d0459315461b3833187a90f8b2a9055109a40e75⟩,
⟨343,0x12503ac1b209d04c010403e005,56,0x1584181851b05c01d322bc85aa8a4c0bd823e02ed8f0d0854109cab003722ac4557caaf0c432ac655742d7882f2362209c986015724362c984c1953c2a984f38a08943728885570aa305a2198c3d4824b840e0d9c04a8098953526863e2caa41544268804f09a40e75⟩,
⟨5469,0x36a5a6f12583ac1b40d903881840a2041,16,0x192049ccaaf89f2104e27ec55b134126902c98aa615482a8850dcaae1546⟩,
⟨5470,0xd2167472ec26707883ac1c00d0066830015209d030816008201f,43,0x37106940cfe15104d5474c8d080b420c3c1b909f2066c1ddc1d6815f0e6232c43eb0753120e179c2f88d9c0b5e20bc8d8882723d84d004c193ce28225570aa305a2198c3d487c595482a884d109a40e75⟩,
⟨5469,0x67472ec24b075836415209d030817808201f,50,0xa3494ce1cf829046940f1b1d3227c81b909f707924a905450a4e2abc310caae8a4c16aa2948561060b0c0c4cf89a0928c164c260ca9e154c28225570aa305a2198c3d487c595482a884d109a40e7520c426a05d908db0a40408428411ec⟩,
⟨5472,0x50018008003a810407c020,3,0x17c4465090d⟩,
⟨5470,0xd2167472ec26707883ac1c00cf066830015209d030816008201f,2,0xaaf1292⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨343,0x3ac1b209d04c010403e005,46,0x398874c0eec310caaf0a4e14980540ab005e715102a2856485210b7c1700aae88db0a4012305d909a8204214200ab8497081c16888f61341269054d49a18b26130604c4367012a2a985520aa213ce2ab855189a2013c⟩,
⟨1038,0xf107583341920a904e8248122087,12,0x28d239f0a848d2c230a057c7950e99267c4cfc78d9120⟩,
⟨1038,0xf107583641920a904e8248122087,14,0x91e124429663904a8311851e5a10388900f1b1cea4c9099f133f⟩,
⟨343,0x1d60d904e8260082005,51,0x49c83088b3e15922bb823a847712de22d86048c43081c27c81f20108198c324026084b0017e3d4809d013e093254c82ce8157286e50449c68f8b2a985570aa415462a881b389a2153c0278260c6158e7526484cb89a19348164c04a80ad8131⟩,
⟨5469,0xce8892c1d607903881840b0038,24,0x156c14bc41388a810d22f944598c2b268214205d91411286e5570aa30b9518124cb8a9e154c2a9055109a21324⟩,
⟨5470,0x69bc4cc24b07583241600a004e824410e08003c81d00c205802a814003e005,17,0xaa70b7c2d545450a36149c3ca874c815002aa4d049a40bb22a885044aae1546⟩,
⟨5470,0x1a6f13303ac1b20c9058028013a098048821c0e8071034016803e005,30,0x51b0f2a1d3229300a98bc025982c0856f8ac92abc30ac59314372ab855185ca8c9024e65530aa41544156c4d040988b31269041884b18157⟩,
⟨5470,0x19d1075836419209d04c02440e2005,39,0x557878d0f0d0d9c04a84ae8c09265c54f099208ca104e20c023d05080b1012306630f52092e1308aae8131164c3240939906226905530aa41544268854d49a18f5f2042258c0ab8e75⟩,
⟨5470,0xce883ac1b20c904e82600e2005,42,0x527015015142b242df05c00c0c0e301b9155e156c123023d0497104e130841808ca2aba2e54648127326824d20a9a93430b102c98284102120c42ec84b1815702625530aa4154428225570aa31344⟩,
⟨5474,0x1a6fcbb83ac13609803881840b40580248070036005,19,0x508564823b03c2091005f850d092e30ac9a4153526860170aa41544271a5570aa309fb⟩,
⟨5476,0x34de0eb03881840b4058024807c032005,15,0x508564823b03c2091005f8c2b26900170aa41544271a5570aa309fb⟩,
⟨5477,0xdebea744cc24b07582c014009d048821c0e806102c0154092005,12,0x1e5e28d85aa92a41d32105c5270a4c028405400611341⟩,
⟨5478,0xd37e5d84cc24b075830415209d03a01c40d006102d0160092005,27,0x29840a68a4e17802a284e989ce1592559478d0f0d140c30ac9a093482a9055100a489fb27c05570aa30cc61ea43d7c8108e75⟩,
⟨5479,0x67472ec24b075830413a07403881840b005702480dc050005,37,0x14b021243c3434f152124500dc83ae0c7f196202b00a6814e028632405e0086313a630ac9a2905522241b38a1b8149143a5530aa4154426484cb8a9e09fb27c05570aa31344⟩,
⟨5478,0x33a224b075830413a09803a01c40c205a02c0124050005,80,0x1060229063f091b11aa50f09f28a2206421dfc398875c029a0cb828e8bc00b42273c2df0a881e5e28d85cc08db1d323c68786847c08f40dc81220af216aa02b011d8a4c082e05080a800c21592559c8d888272acc33187a91562185647b073a934126864d202c4005c0a102ec87af902120aa444836713f4282250dca258149143a5530aa4154426484cb8a9e09fb27c05570aa31344⟩,
⟨5479,0xd37892c1d609d04c01c40d006102d8160092005,43,0x291802694cc14982f001b9151f0282050c4e5037e18a208ec302050d172c2e5465d02440a6014c4291852f091830ac9a0133e26824d0c2c4005c0a1040845d90c6528225570aa315542a985520aa209fb⟩,
⟨5480,0x1af6d4e83ac1b20c1048821c0f00750338168092047,18,0xa69151f150031fc69412d715de2a2057d0ac9139e274c99f928c26905530aa409e3⟩,
⟨5480,0xd3783ac1b20c1054827412208703c01d40e205a024811c080005,24,0x29602538a90922818fe32c40a70bc02ad03c687868c2b20aa4448aae154616624d20831096319205530aa41544⟩,
⟨5470,0x67441d60d904e82600e2005,44,0x13a62b245e00142028602b01b915682aba33184650f522acc5588ab3814913f628744f9155e27c05530aae15482a8c55104ae86ce268854f06158e7526484cb89a40588164c04a809885081ebe40844b18157⟩,
⟨5474,0x34de0eb06401c40c205a02c007c032005,2,0x4f91564⟩,
⟨5476,0x1a4008c04401d607102c014004001f00d8064022005,8,0x658076403b804f077245788bc80bf⟩,
⟨5478,0x36479a20b004601d60e006082dc13007103081600a002000f806c028008,9,0xc7e172e2e58303045d098407640f70499⟩,
⟨5479,0x6c8c1d60c105b82040e2061,4,0x18fc2e5c5cb0b95⟩,
⟨5480,0x3593a6ece803ac1b40d905e01c40c2040014007c032005,52,0xfec48a86588fe215e032d45790afa159217142e006060c0a559c1b195641b382ad8a08938d27002074413955c01da5534aa6115e22f24d009a08b2617642cc459f9348096833187a915322a683d7c73a86cf12c04d1846d11ec0a4014208108963⟩,
⟨5478,0x1b23cd104601d60e006082dc13007103081600a002000f806c028008,4,0x28225570ab31555⟩,
⟨5481,0xb083ac0e20580280124088008,12,0x143c556011d135627b85570a0694112680551caa11347⟩,
⟨5482,0xdeb6ea41d60c105b81f80f8078,9,0x11c0191e32d0658155c2a94551caa11347⟩,
⟨5474,0x3ac1b20c804e82600e2005,80,0x146c3cbc1b1835a06e40c18ab2001f270055a89520a4b149c29645aa8b97172c181030315690284315c5640c672acc117440e882703b2078414180d401bc09104fd8b0f13e25520ab4105511b42580ab1115e22f247b09a01341268c307caa515472a844d1c615858800b82c98095106217642cfc290059f02b6142005f84b4093204c46630f522a6454d0aaf0f5f2042258c0ab8e75⟩,
⟨5483,0x34dc0f807582f01600a9053028011008103e01c40c2040,21,0x10d623f637b8a8e9495196252b0a568c8f129e2e5465d133e26825528aa39542268e44484b01346⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨5484,0x6b201d60c9058028012208804381840be01f,9,0xa771b663cac54385be16c04a30aa11347⟩,
⟨5476,0xdebe9b81d60d904e82600e2005,51,0x55ac5cb06062ad8369c1b1835a06e455a06ce156420aa344040e88da12c01b3c8af117923d84d182c4012a20c42ec82900508198c3d48a990f5f204239d4ab1138028222ad841380d4271a2c9825a059f02b61264a9a155e268204c44b18157⟩,
⟨5476,0x6f5c1d60d904e82600e2005,29,0xbe5116622a02610c09172a3240939954c2ab25520aa295442ac850dc6159324265c4d20593013120c42cfc4b18157093254d0aaf1562⟩,
⟨5480,0x6d43645af4cd103ac13008003c81d40d006102d008003e005,16,0x286c4e3027800fe17882b205ef8aee26484cb8aa515472a844d1c2610499⟩,
⟨5483,0xd6469bb3a024b10a83ac18209d04c02000c205801c00a003e005,22,0x306845d06c60d681b903e4014c4e2ca0785880a102ec805f84b4093233187a915322a683d7c8108e75⟩,
⟨5485,0x1af4d6469bb3a024b08c03ac18209d04c01e40e206102c00a003e005,30,0x306940b08ba0d8c1ad037207d80f900530c2b2a8e55089a385880a102ec805f84b4198c3d48a990f5f204239d4a1a956b09841264a9a0b95⟩,
⟨5470,0x1d60d904e82600e2005,42,0x459956818064e1cab694352ad613085ca8c8f24ec5560598096026ac31a0aa695552a8c5570ab215620968126459f859f2a6855786159340268c5528aa39542268e2c98095015b026241884b18157⟩,
⟨5474,0x1b50d916bd3344178075826010007903401840b405801c008003e005,2,0x4599568⟩,
⟨5474,0x334417808c83ac1b209d04c02000f205a01c008003e005,71,0x2ba409f8aee195e2b7886b082c24882728a8e8e3f103a3904a8295091b3846140af813d13e2286860795622224415488595582a902cc04b006cf18884d58aa695552a8c5034aae138c27124e1c9c6915e22f247b099f133f268c04a88310bb20262557862b88b9164c307caa515472a844d1c6159340198c3d48a990f5f2042258c0ab8e75⟩,
⟨5476,0x37540eb06c827412409104381c0090028,10,0x4f8840e2a901b3c622154d2a8c551caa11347⟩,
⟨2210,0xd7b69bb3a00f807583801b20d0067826012c08802b01200800360140070020006,24,0x1b6605d84510d9c06c60d6840e89600d9e45788bc91ec268e4d186940372198c3d48a9915341ebe40844b18e75⟩,
⟨5474,0x33a0178075836413a09804001e4032005,67,0x533ca648ec914824b5c74c8afa1b662930aa409f22a88228869412a4149c29485610b550c0c182ca08955c2ac8117423c027a06e4209c06f00fe07c807b805300d42ac433187a90b312a6412d059f859f2a6839d499f133f26824a309a4058800282c98095015b0a1041885d901311ebe40844b181572abc02fc64b84c2⟩,
⟨5476,0x33a20eb06c827413008703c8080032005,60,0x1d92533c95215041a5829388c2815f24b04b5c0a80aee24da2be85648b31104e115829181060a1a0dc8207133e267e4d049461343269016200ad81310a1041887af902112c6442c4ae815707c802fc027803909842c9889009f201bc4e34aae15460d9c04a8621954c2a9055109a2155e⟩,
⟨5476,0x19d1075836413a09803c8080032005,37,0x11851e5a54101b88cc0198c559089009f2009e037801c8e75267c4cfca99953526862c987af902112c613089c6955c2a8c442c621954c2a9055109a2155e12ba055c367012a⟩,
⟨5474,0x178075836413a09804001e4032005,47,0x5284f10d4117802c30a8394691146286ca6e94df13e43fa82070cc606e43d48286837e094c1904ab2110b18865530aa4154412ba1b389a21562185639d49a18588164c04a82840bb202623d7c810896302ae557864b84c2⟩,
⟨5474,0x75836413a09804001e4032005,18,0xab5859f12c04d10aa695462ab850d4a1b956209844d18593012a02b604c44b18157⟩,
⟨5480,0x1baad4e69bb3440eb06d036417808003c01c00c205a02000a004001f00e006402800a,41,0x1410271818180f085c015f20f0896c835a23b225381221512296027c4a8315090d8449d888b9136244a442c5980c8f1888555473a954a2a8e55089a38b2617643d7c8108963222425809a306cf⟩,
⟨5483,0x4cc24b0b004601f4080030816009202000f806402800a,12,0x14a8182c3031290149c117454501d90b4209102840bb2⟩,
⟨2210,0x1a6ece805802300eb06d0364192098040018409004001b00a003e01c00c8050010006,40,0x1b4e22881b183c925482a285270a521584182c303045d08f007640f09341164c14205d904b416622cfc9a40960268c209c40e917923d8457868806cf198c3d48a9915341ebe40844b18e75⟩,
⟨2210,0x3591a6ece803ac1b209d04c0200032005,47,0x55b0306837206b40d8c02788a21a2027c4ab5882701a850449c6955c2ad055209a093470b10005002e0b2620c42ec8aaf00bf2ac4167c0ad8b3f096804c46630f522a6454d07af902112c639d4367812a20aa25800ab9346⟩,
⟨2210,0x1a6ece803ac1b209d04c0200032005,53,0xafa03c24b6413d11d91bec5448a4c15062a121b086ce138d2216445c89b1225103a55706218c9001da5534aa608a222242580367915e22f247b09a30b26025404c4aaf00bf2ac4167c0ad8b31167e4d208310cc61ea454c8a9a0f5f2042258c0ab8e75⟩,
⟨2210,0xce803ac1b209d04c0200032005,27,0x27c8ab59273104e3240a08938d01da5530aae15482a8c551045104b40b3e4d049a4005c164c056c098906212c6055c05f9562⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨2210,0x3ac1b209d04c0200032005,73,0x606078411d01ac0ac90a5655ac57808ca1182209c7a501d903ca02c496c864118fe476486b094e2a3a544871f94b004885414a8315042a1227c88859225222e44d89398c4319205110a08938d2a985570aa4111220aa5518aa2095d0d9c4d104511562017e39d49a0134126864d202c4005c164c04a82841062176404c47af902112c6055caaf03e3⟩,
⟨5474,0x1a42ce883ac16c036,7,0x1d083a308230ece45788bc9539⟩,
⟨5480,0x3e41e20eb06082a414c088,6,0xa4c15091bec445c89b110b⟩,
⟨330,0x3ac1b20b704e8260100005,58,0x4ef8ac9029405546a0950728d22c30a6e94df14363fa8648156813e41038684037207181904ab18d9c18564d205930bb2026211e82c4048c198c3d4824b95351ebe39d4a1b955c2a8c442c621954c2a9055109a2155e11a011f09a185082042258c0ab86ce2a681264451012a⟩,
⟨5475,0xd37e5d84cc24b0f804001e20eb05802a4120058,7,0x28184f90c0f22104630aa41544⟩,
⟨5483,0x75836413a09804001e4028005,65,0x41715e42b244e5086218e436ac658926d22404bf07f5151d29b852fca4c15052a0c5424ab190281e1a04cc43c8c97267c4d049a40b26176404c42460cc61ea4125ca9a8f5f1cea50dcaae15462216310caa615482a884d10aaf08d00d9c04a88d895620294236c23e13430a1040844b1815723d854d024c88a2⟩,
⟨5483,0x3ac1b209d04c0200028005,58,0x527007e15140dc82d086681e1a190471f81332a1227c89129117226c49cc648156b1cea4d049a40b2620c42ec80988f5f092e54d423d058822245044aae15462216310caa615482a884d10aaf08d00d9c04a88d895620294236c23e13430a1040844b1815723d854d024c88a2⟩,
⟨5485,0x3e41d60d904e8260100005,48,0x7840dc83030f0d0c8204cc4f9122524e62c988310bb2092e54d446806ce02545044aae154618865530aaf15620294236c23e11ec0b802b24061156b26905520aa213442a681264246047a11444d0c810850812c6055c2c40131⟩,
⟨330,0x1d60d904e8260100005,32,0x10cc22e8648156d1592030821504262ad655880a514372a985570aa415462a884d1046d953408f8123024c88a223d84d0c9a40b260a1040844b18157⟩,
⟨2210,0xd64e740496098030816006e005,3,0x12640769534⟩,
⟨5483,0xd3783ac1b209d04c01e406e005,33,0x11081fd4541ca6e151f2a3c4bf0814110b0266257436708a21886553065895482a8c551099f1341164c04a88108bb212c6055caaf0cba192e2e64098814a⟩,
⟨307,0x3ac1b209d04c01e406e005,48,0x22103fa8a8394dc2a3e547897e10281960442c0998b32188855709c680d4094c126459f859f2a68258036793442ad64cf89a09346183e5528aa39542268e30ac593012a02b640848310bb212c6055caaf0cba192e2e64098814a⟩,
⟨5483,0xd4e07c02000f107582c015207902c0080032005,7,0x37858689f1181e44208c61347⟩,
⟨5483,0x6ea82000eb070036415209804381e40e004001b0080032005,28,0x2be49b47f514dc2a0c55ac6ce110b2a9020744b00c442a9a55188af117923d84d049a315472a844d1c5930f5f2042258c64b8827⟩,
⟨1038,0x99849610007f83f41f00f107583801b20a904e8260122087,9,0x150729ba46247f50f38081c3c6c7af9021⟩,
⟨5483,0xce803ac1b20a904e82600f2005,60,0xfec36701b1881d12c05510578154815905530621840e08f00dc807f03e4014c41589c68cb1196a5570ab5915e22f247b09a013462a8e55089a38b26025441885d9155e1974325c5cd0b990294209c0998b3f094c167c0ad8131017e130824c8cc61ea454c8a9a0f5f2042258c0ab8e75⟩,
⟨5483,0x67401d60d904e82600f2005,40,0x2a445470981905b25b24b5c0aa8afa159203f89c68cb1196a5570aa415462a881b3cab584c21662129824c8b3f0b3e54d099f9341269004a80ad90621764258c0ab8cba17342e64098814a⟩,
⟨5476,0x3ac1b209d04c01e4032005,41,0xcd5081c52ac1b9050d129c0df825306412ac84d0c2c4050820422ec84b18cba192e209c0999055222432d45cd0cb12a8c2e64098814a2216310caa615482a884d10aaf095d02ae1b38ab5812a⟩,
⟨307,0x1d60d904e82600f2005,48,0x296054244ad156323781038ab10cc611b63d4823e04972ac8442c621954c196232d4aa4111220aa5518aa2095d0d9c4d10ab5882702662e645cd0c9723d839d4a9a9343164c04a82840bb202623d7c810896302ae557865d014a⟩,
⟨1038,0x7582a413007c03c01c0080018,18,0xa83951f222e31fc6480c432a985520aa2134411a054d023e0499268614208108963⟩,
⟨2256,0x67441d60a903e01e00e0040,11,0x541ca8f911718fe3240621954c2a9055104ae9344⟩,
⟨5475,0xcd103f41e00eb06c827413005a010007c032005,56,0x60c28f482d001f149648c80a1015025962b2057c88ca03c207b812214cc29660a0c4f8951f2a3c4e3493b0c542a903144aae0b3018ce55306238c4418864d0099f134125184c70aa515472a844d1c997132400b82c98098906212c6055caaf0cba029404cc65980bf⟩,
⟨5476,0xcbb04001fa0f907883ac1b40d905e02a40c205a020007c032005,35,0x7849c68ac9009e5570aa40af006e45518aa20f4a1e36258096c918c222e4764a8395122a3e5478a8e11fb26c844d88899340267c4d049a313481ebe40844b180bf⟩,
⟨5483,0x3fa10007c03c41d60e006c82c0152098,6,0x8840fea2a0e5370a8f951e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨5475,0x3f41d60d90548274130005,46,0xa80a4b15bc31e082d905e23f655ac88589602a885520598154c2ab8324064795642ac654c825a0b3f0b3e54d0468040e20ac32cc99f1341268c5528aa39542268e2c980ad90621764258c0ab81312abc32e80a50133⟩,
⟨5476,0x7c03c41d60d90548274130005,51,0x44207f5150729b852b8a56895a2378207806a08da094c148024c910b222441542cf953412c04d10aa20cb52a902e709c6954c196255706480c8f22bc45e48f613462a94551caa11347164c056c28410211764258c0ab8131197405280999563⟩,
⟨5483,0x1ac80e607281d60dc06d031011804c,5,0xa3f14964cf8aa11347⟩,
⟨5485,0x35901cc0e503ac1b80da064031011805801d009004001f00d8064022005,14,0xec802106580c940340073028255ac4f8954818564d1c05f804f⟩,
⟨5485,0xcd103c41d60d906082a413a098010007c032005,51,0x4e340f0955c15f45534ab6926f24883d2c02792d906b43a8081411d90cd0435884914ca2a24530c71f94b02a0a5418a821509222e442c82a8e752680162059301311ebe32e80a51113226c559005f85201662148c8108508269041884b18157⟩,
⟨5485,0x66881e20eb06c82a413a098010007c032005,33,0x41702842b2446501e103dc09104f90b49271a49cc658955c2a905518aa209602ada4d189a4005c164c04c4831014a2ac6559005f8523204214204b18157⟩,
⟨2256,0x1e20eb06c82a413a098010007c032005,29,0x156223820350a91138d196a5410aae0b9c222e5518468095d268854d0ab688db0a4047b059301310a1040844b181572abc05280999564⟩,
⟨2256,0xf1075836415209d04c0080032005,52,0x25484a485270a41149801f81ad0ea02050209c84900b1050627c8a6514b0271a49cca8295092ab8552088b910b20aa5518aa2095d2688167c2ce88d01cea4cf89a0928c26864d202c4005c164c056c810906212c6055c65d014a2226559005f83e3⟩,
⟨2256,0x7883ac1b20a904e8260032005,16,0x296054244a71117221641544ae84b50c8223400988157197405288899564⟩,
⟨1038,0x3c41d60d90548274130005,58,0x2e0060415f40f0896c837223b23c3432090d6212427c8a890e3f2960504493995062a125570aa4111722164154aa3154412ba4d105a48b312a681038246047a092e126446811362226559073a93482a6a4d0c2c40b260a1041885d901311ebe40844b181572abc32e80a50133⟩,
⟨1038,0x1d60d90548274130005,62,0x40b847829480764a938244239646f08e08d9c13e2207493b00d4017e337459804a6093254c859f859f2a6825809a20cb52a882e709c68c542a9032c4aae0c672a98311c6220c43081c558c8af117923d84d009a3131c2a94551caa11347265c4c9002e0b2602b604c4831096302ae55780a50133⟩,
⟨58,0xeb06c8274130005,51,0x34a001d037203ac4a905450a4e02a02be856488ca03c207b812209f224e6209c6480cc6271a2288aa600bf1ea45570aa40b31093254c8aa31544167e167ca9a06cf0d9c10380998f5f20c440844b181570262056c0950e7526824d2002e0b26⟩,
⟨298,0x1babce8092c3fc19807c83ac1c00c105b827413208703e81840b0049,15,0x18181e10b9c0b8a0dc865a8d33238218f4a08955c0b3e4134a991534⟩,
⟨307,0x4960eb06b03500e605a,3,0x2b1c5828aed⟩,
⟨343,0x3ac1c00da06b03500fa05a02c0158092005,16,0x82e2ba40a10aef01842ca05670af92ab8555496115472a844d1c5989348⟩,
⟨298,0x3e41d60d90540274080005,63,0x29185258ac202a404983820bbe023e20740950b2815bc2b840ab8c59026631fc59f89600d9e4d109f013b4246427c4aa2155c2a485470a6494b12a90555466294741e983d2896192c21e7a3d7c831102112c630ac8af117923d839d49921340268c4d20aa39542268e2c9864b9007201a402c807803a⟩,
⟨470,0x35919d012587302c00eb07003681a80c402c015c08201f,19,0x29245aa8a521584182c3030627130617005940ade15c24cf894613482a8e55089a38b3f⟩,
⟨1038,0x19d012583e41d60e006b03501900a804e8160082005,39,0x4d4c6288cb102ae075862181240d9e50449da123213e25510aae151c299252c4aa415552aa83d2809992c32584167c7af8b3f20c44134810932426804cf89a093482a8e55089a38c97⟩,
⟨2256,0xf907583801b40d606a03201820a802d01600ac005,17,0xf4a2a383dd463f8cb102ae27c4aa4155525864b089a013482a8e55089a38c97⟩,
⟨3957,0xd9184a01f20eb06082dc15009d04c821c0f803801b80a4048008,19,0x46fc44a8c0f1f2e085886087d62a424d904410c7f196245789920faa192e3ff882a9555⟩,
⟨4543,0x37af9d012503ac1c00d606a026410007d02d015808203e01800a4010005,18,0x562010b0c4c1a202ec020c2690551caa113472a6820bc413930c27684f380868907⟩,
⟨4543,0xdebec8f4dd9d012503f81f20eb07003581a80a804e826410e05a02b0104010005,24,0xee223683a186ed0dac46fc4c98cb31eea210465a955522bc45e48f6121b236220bc107810d0d9e4ed0413930c⟩,
⟨5470,0x3645ac8ce809282c00f9075836c1b209d02d0158082005,30,0x5258b9f0bfa0414313098315902e30aa39542164c4034805921b104e35c06630f521f0a54c8a9a0e7523624c3080789f12a90401c01d1347⟩,
⟨4543,0x6f5f5919d007c83ac1b20a804e81680ac005,48,0x181e02848ec83721b0434cca8914a428e85490a9391cb2378470491291bf1886557809202470d9e27c4aa21548268e01707ff0fee23624c306630f521f0a234090d840e0254403c805900d200e00e859315322a6839d49da1411⟩,
⟨313,0x1ac9cd109281f20eb07003581a80c804c8160082005,3,0x4e45c69348⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨2256,0x19d007c83ac1b20a804e81680ac005,43,0xf1c5258372023c2e7c0828626130655785c60c682aaa55708df8d70198c3d487c288d0185639d4aa395422a64486c41391b1261827c49a386cf2a88552009c840e2a6804a8807900b201a401c01d0b26⟩,
⟨2976,0xdeb67404940f9075836413a05a02b8104052005,42,0x5800cb4020047041e1152206e42e800828626130633745980b8c2aaa5570a99121b104e46c498609f12a9004e4a9a100f201a2c988038c57160a307caa50c2b26802b78570900b0074551caa11347⟩,
⟨4543,0x6b232ec24a08803e41d60d904e825812006102080a4040005,11,0x292c04d83a3173e0dc8aa109f12a90401c01d1347⟩,
⟨4543,0x19a212504401f20eb06c827410e06102080a4040005,24,0x28e83cf46998105237e35c06ae93402a64486c41391b1261827c4aa40139201e402c8068b26200e00e89a38983⟩,
⟨5470,0xce803e41d60c105b828010c070,10,0x9128c8618863d4866e8cc61cea325ca991534⟩,
⟨4543,0x6f5f3a024a07c83ac1b209d0308104052005,21,0x11bf0c4c4e00aaf0124276827c4aa401392a68402c8068b26200e4d1c8d8930c201e3fb801d121b⟩,
⟨2256,0xce803e41d60d905402740b4005,58,0x9fc82980dda0da83a68152042c08e00508140024c050c3820be019662ef87ba8b8c237e557808f820f02484f809da0ba018b22c144680c2b26484d00aa395421fdc486c8d8882f104e4c3012389f1268e017008686cf2a88552009c840e2a6804a8807900b201a401c01d0b26⟩,
⟨1038,0x67401f20eb06c82a013a005,25,0x155c237e55545c792c216762cf846806cf2a88552009c840e2a684d20aa39542268e2c98803900d2016403c01d012a⟩,
⟨288,0x1f20eb06c82a013a005,34,0x376921b042c418865988db27684b0caa60120044a091caae15480dfe1c7808689f22a8c55103671344081c04a861591ec269001705930c97200e4034805803a⟩,
⟨298,0x69bc49421c07c83ac1c00d606a02a413a09903e8124040005,24,0x1d3218240a609fb1886445c740150428f63ea882a8fee243646c4986154613062e2c4b1954c25865520aa21348⟩,
⟨298,0x1a6f12503e41d60d904e81f4062005,42,0x5800ac90c0c17ac4fd8c432ad032d46ce0d0d23823300a91012a1cea2c9809011b1261827c880389831716403caa60f8b28225110aae1546167c4b0caa415442016403401d13480f6e18684b1921b⟩,
⟨298,0xd3789281f20eb06c8274062005,20,0x198054704410c7f02541f5873a8c972436209c8d8930c201e00e8aa3154c1f165520aa21348⟩,
⟨1038,0x11882dc1520a004c825012408a,3,0x357c6629474⟩,
⟨298,0x67444940f9075836413a005,44,0x13c22f000a4879d029c28744fd8c4318fe445ca909509081c04a8a1513e01f1655304c1955c2a9027c85c595462a884d10a9e0c2b1cea4c909971348164c3ea864b90070240258c7f7121b23624c30807803a⟩,
⟨1545,0x1ac80e603ac18809d04681c40a2049,6,0x7540a4b13fe27d8aa11347⟩,
⟨2178,0xd91e7404940eb07003581a809904001fc0e20640280124078030,25,0x79d17ec28745df155918b22da431305d418564c9099713402690551caa1134712c6209c9861534279c50a8aae1555⟩,
⟨2256,0x19d011806a01f20d906082f016e0a90530280110031,4,0x25d437d83ea07d6⟩,
⟨2178,0xd91eb233a024a0fe07301fc0f007583801ac0d4062027413208d03c0124060005,12,0x110418240a7098e120e32d4aae0c4318fe55544b1921b⟩,
⟨261,0x9281f20eb06c8274124005,58,0x74a8b9f020a18984c18b8c11042340740149628f85164a3914701b38357c6b80d0d2382445c9190cc61e7a549ca909509299c52d87a9040e1cea4c909a015472a843ea864b812020aa3fb890d882723624c30a9909f12a9004e4a9a012a12c6403c805900d164c401c01d1347⟩,
⟨261,0x4940f9075836413a005,41,0x5c50c0c150865a941113f648a091489a70c4c260caae155e190c2dd87c50d5d020a27c4aa401392a6804a88d88fee20aa4c3090d89632690551caa113470b102c9864b9007201a402c807803a⟩,
⟨298,0x26612583e41d60e006d03581a80c10548160092005,37,0x9d302922ef850e8a00029c055c6218c7f222e30ac992132e2682325ca82151c1e943d7c81093e02ab8555496115472a844d1caac8c5902662cfc9a215442a904b0c9a41340⟩,
⟨1346,0x3e41d60d90500274100005,71,0x1f586fb05e725d6189c6288b2802ae2be42d781d612c004a86ba081d23623768207115e22f247b099f1341268c2c987d50c971ffc403c79e955428de524ca64951c13e248c8a588f4a2648401c6868cc31e9a4d007af90211cea04809e714112ab8555496115472a844d1c2cf904d02662cfc9a215442a904b0c8311348020a402c806803a⟩,
⟨2178,0x6b234801cc0e504401d60da062028413a09b04c812403e005,18,0x4d83b72ad60dc84b00ea02050171c7f7064122bc45e49a315322a684d10aa21548⟩,
⟨261,0xf9075836413a005,60,0x3ac055c4b00c51025432e88d88542081c220846d05200266167c59f934428224e0091909f12a885570a62951c299252c4aa415552aa83cf47a60f4a25864b087af9062209a408428401050240403c805900d200e325c8f60e7526484d0099f1341268c4d20aa39542268e2c987d5003a⟩,
⟨288,0xdd587f01d60e104e82040f2041,4,0x196241944c88cba⟩,
⟨298,0x36fdb230fe03ac1c209d03c8160092041,17,0x106619622c3863c0970115c28605df08a30240230c6159324267c50dcaae1555⟩,
⟨343,0x3f80fd075838418209d,2,0x9111065⟩,
⟨470,0x6dfb647a6e11887a02020f807583841900c1050026410e058,14,0x6c0881d0d9e498843b870f244045788bc91ec26484cb8aaa8c90⟩,
⟨1346,0x6d4b647a6e11886601d60b7050026412809204381e4060005,14,0x10b07220e00043413d06cf19e6103873a9324265c4ed0aae1555⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨470,0x12583ac1b20d606a0274092005,82,0x5248152142c4ad09728bbe2606216c83411ad103a15083eb1092212c07586390cb102ae3ff482a89600254556462c8133167e4d10a1b8fed24c048c8aa2155c1986542ca9214a728ee5470a7914da299252c4a55946f2a903240aaa8f4f1e9a3d2c7a60f4a25864b08615915e22f247b073a9324265c4d0099f133f26824a309a313482a8e55089a38b261f5400e8082904d20c43d7c8108a20⟩,
⟨1346,0x36a5b230fe03ac1b80790340160082037,11,0x4bf06588cba12e02144615933e268250dcaae1555⟩,
⟨2256,0x36fdb2307581e40d2049,5,0xbbe143028586159324⟩,
⟨1346,0x6d4b647a6e0fe03d01d60e006e02740f206802d01600a8037,22,0x5620866173222c84598c72196247d882a89600a8420c099f1341268c4d20aa39542268e50dcaae1555⟩,
⟨2559,0x1a6ed2006602500eb05b828013209404381e40d0005,15,0xe941b902160e000434683827a0d9e33cc6af915e22f254c8a9a1344⟩,
⟨2975,0x36fdb23d3769004380eb06c835413a09b03c8168092005,37,0xcb112e047d84b010271fdc27fc40e854211a055648af117923d84cf89a09346164c3ea857812cc259c402801d0cc61ea454c8a9a13441ebe39d4a37951c276850dcaae1555⟩,
⟨2976,0x5e01d607903981840b0041,3,0x22e44c188c3⟩,
⟨2975,0x1b23d3769004380eb06c835413a09b03c8168092005,45,0xd5f103a1b3c418070011722e6465891f61fdc41544b00ba016d231645cf94372ab855548af117923d84d0099f1341268c4d20aa39542268e2c987d512cc259c402801d0cc61ea454c8a9a13441ebe39d4a37951c⟩,
⟨3957,0x1a6e0cc03ac14009904a021c0f2039,8,0x1abe207436788300e0045788bc91ec⟩,
⟨4543,0xd37092c3300eb06082dc13a09903c8184092005,33,0x13b002040858384010d074a09e8367837219e6357c31e8d33185645788bc88da0a40167c826850823d83dd47f70cc61ea454c8a9a13441ebe408473a8faa⟩,
⟨5475,0xdd4ec8b58e24b0e005e01f80c105e02e014007903081780b405802b81240700370148058018005,17,0x9ae08a60a443eb001f196042482150b991974218c4340708048e043402e0866⟩,
⟨5476,0xd63892c3800fc06082f01700a905002040f2061,7,0x31108858cb121242e545cc8cba⟩,
⟨5475,0x3645a6e12588702f00fc07583041780a004c82500f206102f01600ae04901b8058018005,40,0x1bec442c6078bb410bc228c4320a132ac835d06ed0d0d0d9e558c9920b3f292652ac62c8c5718ce307caa515472a844d1c61593401ffa3dd4a378cc61ea454c8a9a13441ebe408473a8866⟩,
⟨5475,0x69b849621c07583641aa0c104e81e4092005,60,0xcaa044c5270bb71514274c4e70a1a089a32c0a1a1431286e558c2300866103a46c48df83061d0a47d87f7105522bc45e499f1341164c3ea896612ce28de51eca8e0c5718ce307caa50c2b268017005c6100a00742b205cf88da0a40167c826850823d8408459f934415e0551caa11347⟩,
⟨5476,0x1b22d63e7401c00c004f02000f206802d01600ae04902080dc040006,22,0x19b01630656179c30309ce06244f34a07844d26e84e6ca1b1435286221a023008660b5e17005c6059f⟩,
⟨5483,0x1b22d37092c3300eb070030014009e04c82500f206802c015c092005,36,0x2041b989d80d070d9e27fc6798d5f103a5590615915e22f2005059f88da0a40167c28411ec198c3d48a9915341ebe408473a89830c4e25809a313441718551caa11347⟩,
⟨5483,0x1b22d37092c3300eb070030014009e04c82500f205802a0124038005,39,0x21882a989f5103a182c3030d5f2862502ca0006cf14341c20ab58c2b22bc45e48f60cc61ea454c8a9a0f5f204239d463385c00b3e2b2059f89830c4e25809a313441718551caa11347⟩,
⟨2975,0x34dc24b10e03ac1b20d504e81e4092005,54,0x50d097528165044a19860602040f081db91f606e4409c2e3956b0c4e260c4b015630b802b205c60c67173e30ac8af1179267c4d049a3154a2a8e55089a38588164c3ea857812cc259c402801d0b3f2a6454d046d05200b3e4d108268508204247b0a37951c⟩,
⟨5475,0xd6407301d60dc06201840a2049,7,0x29244fa8ac2267c4a30aa11347⟩,
⟨5483,0x1babd6469b84961fc0ce03d01d60e006e027412808003081780b0050,21,0xcb1169847d882a837212c00e683138641154e181899f1341268c55089a395322a684d10a08955c⟩,
⟨2975,0x1a6e12588701d60d906a8274092005,56,0x6e43c8c1cd0c450c082e585a490921fdc3ff482a8cb112c04bf04c18cba2ad6558c2e00c5428222b205c60c672a9855706480c8f173e5470a6494ab28f64d0099f1341268c5528aa39542268e2c987d5010515e04b3092212ce201400e859f859f209a54c8a9a1344⟩,
⟨5485,0x6c8849614808003c41d60c105e02e014009103081680ae005,10,0x8c501562a0e52b88490f23267c4cfcaa4154c⟩,
⟨5486,0x1b22d37092c1d60d906a82741020780308124042005,48,0x21240d8ca5801262a422f1082f09d3196205245cb0a1e188e55b49f015582ab83150647934026824c70aa5132e26482c980828c6715902cfc57815472a844d1c65d10551ffa3fb84b00983268c00e83188372073454c8a9a1344⟩,
⟨5487,0x1bab12584001e80eb06a83041700a004e82440fc07c,14,0x78d10c121244228a58152120bc32c465a915e23d84c909a09055⟩,
⟨5485,0xd9169b84960eb06c835413a0810308124042005,39,0x32c09f009512ada3c8c622156f172a2e645cd156e06e40e6899f1341259c54c8a9a0ac8167e4d105780c5718ce307caa515472a844d1c6159340197441547fe8fee12c0260c9a3003a⟩,
⟨5486,0x49621d08003e01d60d906a83201820b004e8264122087,29,0xdf6217a49888590d421ae8467c8d88dda1a66541ca3414f4292a51c4a5714af295852b4849115e23d84c909970faa20aa3ff47f70d07⟩,
⟨5488,0x44a21d07a03ac1820a804e8264122087,11,0x467c7ca0d33217c51c48af11ec26483ea882a8ffd⟩,
⟨5489,0x1a6e12587f01e80eb07003301780b604081c80c205e02c015c0a004902200a4040005,26,0x9f00caf046a2d244e7060415140478948081d236245788bc91ec2682315c60f954a2a8e55089a38c2b268032e8123805c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨5489,0xd9169b84960eb06c835413a0910408184092005,66,0x5ce0cb1196a323c5cd91bc2ae205045258e9925f8558c84b0e852a3c532ca56947d2ae03c681b1956e079a4cf89a08b26020a28809661244259c40286630f522a6454d07af90211cea2e7caa60c5718ce307caa50c2b268017005640b3f15e0551caa113470b3e4d108268cba20aa3ff47f7096013064d1801d156d⟩,
⟨5490,0x6ea449622407c03ac1b80d506082e016e0a004e82040c20500180080022008,21,0x155c191e4e005cd81c423780c1897e10961d0a5478a56947d267c4d04aa515472a844d1c65d1055⟩,
⟨5490,0xd37092c2900eb06c835416e09d04081c80c20490180080022005,45,0x71047207105e21380024c5560aae06cf18a8323c6af91bf28e255c8992132e164c3ea808292cc198c3d48a99153426883d7c8108e7518ae307caa515472a844d1c61593401ffa3fb84b00983268c00e802883c2⟩,
⟨5491,0x14807c03c01d607803901600a00490180080022005,16,0xe207100560a1e27003114aac155c18a8323c9a0154a2a8e55089a38051⟩,
⟨5491,0x20d07c03c01d608103901840bc05802b812406e0300100058022005,18,0x4e9844f176801304330b952ae630ac992154a2a8e55089a38c59268001441e113dc⟩,
⟨5490,0xd9169b84960eb06c835416209d0408184092005,39,0x2ee404e81260d9e442cab98460103a55c89ee13b002041f58615915e22f247b0593010518ce17005640b3f15e0551caa113470b3e41344b00983268c55b41e103722ae254c8a9a1344⟩,
⟨5491,0x6f5b753b2107e03e0102061,4,0x1732323c658155c⟩,
⟨5485,0x6c8b4dc24b07583641aa09d0408184092005,71,0x4a488c50c4419622d2454383b90c0807000e21411270055cc74a830625f83a14a83951d28f85164a5714ac212455c81e1005106e455c4ab68fee1ffa41544b00983197445788bc933e267e4d049a30b26020a4b30805003a2a6454d046d05200a1040848f6154c18ae319c60f954a18564d002e00ac8167e2bc0aa39542268e167c9a2104d⟩,
⟨5489,0x5e010007903381840ae049,2,0x5810a18⟩,
⟨5490,0xdebeeab645a6e12583ac1b20d504e8184092005,42,0xa65156328e026a48df89df12c02c304b30143142c2f10ab8881d10b850dc9f0115e22f247b0992132e268c2c9801d12cc248855305640b3f26882bc0ab68c8f2a940414aac13562680551caa11347⟩,
⟨5492,0xdeb6ea76a1a6e0db05e01d609904382000f206503081600ae049,26,0x40b91bc1b3832d03678d70160e31f03800960103a2c30452096610b845788bc91ec26484cb89a3154a2a8e55089a38a16⟩,
⟨5493,0x6f5b753ac8ce808842c00f407583801b80c405e028012808003081780b0049,17,0x37216980e686580aa70c0c47d8ab1951d299451f099f13412a844d1ca991534⟩,
⟨5494,0x34dc24b10a83ac1c00b604001e40da06102c015c09201f,18,0x5538a6013ea29389480a8a139c11444330460103a46c48af117923d84d042e0140f⟩,
⟨5493,0x1baad9169b84960eb06c835418209d0328184092005,54,0xa381575237e3fb882a8faa25984910967154c0b80503cabb064c2864050c5ef8a16022650d4aba15722ab04d5862b8c67183e30ac9a0149f173e33187a915322a683d7c8108e75191e5528082956d15902cfc57815472a844d1c2cf9344209a402801d0b26⟩,
⟨5476,0xdd56c8b4dc24b07583641aa09d0328184092005,51,0x293854509f5104e17f830315640c4e2580aba940f286a55d050b1341268c0050593100a007433187a915322a683d7c8108e75293e2e7c62b8c67183e30ac2e00ac8167e2bc02cf9344209a55b4647954a020a55609ab13402a8e55089a39572⟩,
⟨5476,0x6eab645a6e12583ac1b20d504e8184092005,44,0x149c2a284fa88270bfc0524230045b281e4f742269435286850c4ab88b0313a628605e215642ab0323c9ab1324265c4d009a0954a164c0414284100a007417005640b3f15e0551caa113470b3e4d10826956d⟩,
⟨5490,0x6b233a00eb06e031013a09904381840a2049,19,0x370ca348d281d32341c78314ce150e0dc8525956313ee0f084fa8ac22a844d1ca991534⟩,
⟨5492,0x37afa6e07582d810007902c015c07c016,5,0x44b103a45788bc91ec⟩,
⟨5493,0x3757ac8cd103d01d60dc06082dc13a099048821c0c205d,13,0x11f62a3a32c4a380b4a1a6635c099f13412a844d1c82a8d07⟩,
⟨5494,0xdd5eb234dc24b11083d01d60e006e027412808003081780b0050,3,0x55aca8e947c⟩,
⟨1478,0x6eaf591a6e12588743f80eb06c835413a09904001840bc050,50,0x2e30f1a149642c8ab80a5d28fa32c4ab591f6267c4d04aa113470b3e413482a91b1233e55d455391ec1a523768a381576259c4b303208faa1a0e0dc81cd0ffd12c0189c30314112ab840285931346198c3d48a99153426883d7c8108e75⟩,
⟨1478,0x3645a6e12583ac1b20d504e8184092005,58,0x9150ff0212432c478d0b4c2ae05200a8f15210b8c52b0abb15751ffa41541b909600734189c3208aa70c0c55c8a08955c2ac855b42e00ac82a9845e48f613462a8e55089a38b261f542bc09661244259c402801d0b3f0b3e41346630f522a6454d09a20f5f204239d4a528b9f⟩,
⟨5476,0xd91e9b836c0eb04c821c10007903081600ae049,30,0x40b91bc1b3832d46b806cf160e31f040e870012c02c3043208a412cc23405df0c592ae22c14615915e22f247b09921340268c50dcaae1555⟩,
⟨5483,0x1a6e12583ac1b20d506082dc15209d0400184092005,57,0x1bd00a20dc85a60605060c32c4198051e1d0a47d8abb147c2a4251c02070cf3267c4d04aa113471f541420967100a0b3e41349c014112ab85554ab90ac92ac8324008285c6293e2e7c593134815e02cfc92212cc20aa3fb86868cc61ea454c8a9a13441ebe408473a803a⟩,
⟨5485,0xd9183ac1000790308160092037,13,0x86911a02ef862c88a4117220c06159324268050dcaae1555⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨5483,0x69b84960eb06c835418209d0400184092005,29,0xc72196222cc8fb07080e00547436794702ad646fc82a933e268200e896612ce286e5570aaa881d2ada324008285c6164c45e48f6115e⟩,
⟨5476,0x34dc24b07583641aa09d0400184092005,45,0x8b32ac023402908c590c0c2e8031388c312c055acab90ac92ac84d009a31348164c142057812cc2488402801d0b3f0b3e41346630f522a6454d09a20f5f204239d4a4f8b9f192004149e71411286e5570aaa85c6⟩,
⟨1478,0x1a6e12583ac1b20d504e8184092005,33,0x10be2114442ca8f152112a247d87f70ffd20aa310c6588cb512c02e545cc8b9a130632e8ab20c902aaa17188af11ec26484cf89a093460074041496612ce⟩,
⟨5476,0x69b849610007583641aa0c104e8124052005,44,0x6e455b81d287d6042c1c00123810d22bc45e402e0a2011b414802cf904d0a1047b06630f522a6454d09a20f5f204239d45cf88d018b22da49a41340192004149da155c2aaa2e302e315472a844d1c805003a⟩,
⟨1346,0x36a5b23d37092c2000f407583801b80c105802a413a09903c81a00b0054,22,0x2a1081d2a3a35fca5614ad212445788bc91ec167e33187a915322a684d107af90211cea41547fe8fee⟩,
⟨1346,0x34dc24b08003ac1b20d50608274092005,39,0x274c5df014902860f0c0560c4306c6442c2a106cf2ac830ac9920b2625984b385620af0167e4d10aac88d018b22da49a41340192004149f0155c2aaa2e302e315472a844d1c805003a⟩,
⟨1532,0x1a6e12583ac1b20d604e8204092005,63,0x27fc32094740bf8548483591f620ac32d46588c43132426444c689600a8432e899f1341268c3ea883112cc259c2368290059f209a14208f60cc61ea454c8a9a13441ebe408473a94a52a1454885cf9548171a234062c8b6926904d00648010527004ed0aae155517181718aa39542268e40280eb003a⟩,
⟨1346,0xd37092c1d60d906b0274092005,44,0x244e15086218960140025bc65a814917ca2c1c4ef8b03104e2c3043085fc286e4f8046815592ab83164648155515882da45c605c6167e4d10615934026824d189a415472a844d1c593010515e040280eb003a⟩,
⟨1478,0xdd5ec93592101078830410007903401600a801b,14,0x460852b11662b246390b07196232d4913122728882c30a1b955c⟩,
⟨1532,0x6c935921600a4038010007703401840b00540280124036005,4,0x13be2b240a4852f⟩,
⟨2975,0x6b244961780b005201d60e004001e40d006102c0150092005,12,0x151429384fb89f50bf8209c586156d26824d20284154c⟩,
⟨5476,0xd3787301d60dc06201840a2049,7,0x292055c89f515844cf89460a20⟩,
⟨5483,0xdd5eb2449610007a03ac1aa09d04c81f80f806802d8160092040,19,0x28188d8956f2378251c7fe850d0a8625742918b3f267c4d049a185880a10408465a8cb1⟩,
⟨470,0x92c1d60d906b0274092005,63,0x443487c918a25624a48948082710c62f945440a8a13a62738564956b02925590a8394cc29e8547ca8f11f620ac310c6588b9517322e684c18cba173e2340648143728224f80aa615592ab855205c595452a8c55102a1100a259c49109660af003ac30ac992132e267c4cfc9a09348164c00e80828a20⟩,
⟨1346,0xd37892c1d60d904e8150092005,55,0x46c450311bc1a0e42586ef94b028e8549c66313031ea43ff482a8cb50a1a150c4ae8b9a130632e82918b3f173e2b2473a933f26824d0c9a40588164c14207af902116104b5c96c8fe2171640300eb003a27c05044a1b955c2a8c2340aa28c902a985520aa20105⟩,
⟨2975,0xd37892c2000fd07b03ac1bc0dc06a033413a09904b01e40e806102c0130092044,39,0x23306ed08b304f42e6811d0ea0196a559051f923226065330a599522298651d0a8f951e2a38548482d9324267c4cfc9a08faa2042418851013e0286e5570aa308d02a985520aa21545⟩,
⟨1294,0x69bc4960eb06c8274092005,94,0x40295620a1c1f5846d95340eb81e5847a15321886281875b8f2f1d022928a3e0cc028e851c0a378dda0c8205003000bc013b627704f1027a029208e04fb92a415142938466082711661c48586156d19742e7c82b0cb115e42d5420b8b3102a005080aa8aee01842ba02a108d0192050dca15141127c05530aae154817165514aa31544185645788f60e7526824d0c9a40588164c3ea8082850820c43d7c8108a2025962c20806003a25ae4b647f101d6⟩,
⟨1346,0x12585e02020eb06c82740f20740340184092005,37,0x7fe293e05dc8c8946f1b3820148df8d0d103a1b3c4b008300e0025bc459915e22f247b09a30014164c00e896c92581fc407586630f522a6454d09a2050e1ebe408473a8cba⟩,
⟨2975,0x6eac496101075836413a0790308154092005,57,0x76b0eee179c2d0891b0b72189c2e288d512c032d4a1d141f244c4d545dc8bb81768286050b0a1c0a8432c45748c2b26484d049a3154a2a8e55089a3900c03ac00e859f85200b3e4d10287104d0a10408462c8aed268032e89e71411286e512c20b955c164c050857700c2⟩,
⟨2975,0x375624b08083ac1b209d03c8154092005,58,0x3ff149f02ee4644a378d9c100a27fc6868fee103a1b3c4b008300e0025bc45988d017182e7ca1b93b42ab845788bc93462a8e55089a38014164c3ea8806003a25b249607f101d611b414802cf904d0a1047b06630f522a6454d09a2050e1ebe408473a8aee18b22bb49a00cba⟩,
⟨5483,0x1bd6dd56ea758e17e0b0052028c10107e838018207a03c81a00b0056024807c036005,17,0x1751534245448d851d0c0c05244fd85c5188832d0913122a002832e85c61555⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨5483,0x496101075836413a0790340154092005,73,0xa4325240dc862203b70f86179c2d78827149c2a1c54505a10c4e2580ab58a4b11aa32c052c8ae9279a503c9ee841228704f50a229436286a50d0a191431286e15088af117926824d185930b08167e54c8a9a08da0a40167c9a2104d0a1040848f6050e01842bb80a10c5715da307caa50c2b268032e8aa68b8c2aaa2e7caa39542268e40300eb003a⟩,
⟨2975,0x24b08083ac1b209d03c8154092005,14,0x5e20a18142c55acaac1356173e4c9099713402a94551caa11347⟩,
⟨5483,0x24b075836413a0790348154092005,69,0x88224643768a6614b3298651d0a8f951e2a38548482d8cb117e0292caac0a5915d234347fc8b8c2a982f10208937a0d9e234050c0a1614341c206159324265c5528aa39542268e2c987d5106214404b2c806003a1fc4075846d05200b3e413428411ec198c3d48a991534268814387af90211cea0308577014218b22bb49a00b9f⟩,
⟨1048,0x6eac4960eb06c82740f20660320154092005,72,0x103a21a85cd09ff196a22089191303299852cca9114c328e8547ca8f151c2a42416c5258cb1082010605c6154c176e2ef8615915e22f24c9099f93412a8e55089a38b261f54418851012cb201800e896b92d903ac2368290059f209a14208f60cc61ea454c8a9a13440a1c3d7c8108e7501842bb80a10c5915da4d005cf956b27004ed0a1b955c⟩,
⟨5487,0xdd5e9b8496100075827413209603c81a00ca06102e8154092005,28,0x1800343468391bf1bbe51d0a9092fc12c032c44b30ae9267c4d049a3104d198c3d48a99153426883d7c8108e75276850dcaae0b55⟩,
⟨5490,0x6f5c4961fd075836413a0790300154092005,62,0x44088b2103a3dd44ff888224644c0ca6614b32a44530ca3a151f2a3c5470a90915e22f24c909a0133f26822c987d5010520c4288096592d725b22368290059f209a14208f60cc61ea454c8a9a13440a1c3d7c8108e7515dc2e7cab59380276850dc5c693482aa82e30aa39542268e40300eb003a⟩,
⟨1698,0x375624b075836413a0790328154092005,61,0x805103a1a883678f7510601c007f708b3188625803ae8b50029c25c065892fc2ae42e30ab7814022bc45e499f1341268c551caa113471f54403001d12d91fc407586630f522a6454d07af8e752a7c2368290059f26884134284102123d814385cf956b286e2d5420b955c164c050857700c2⟩,
⟨3394,0x375624b075836413a0790300154092005,66,0x6a1036306e4541ca338c4300a20158a3909ab047027fc5450fee1466258052d097019624bf0ab90b8c267c4d049a315472a844d1c7d5100c03ac00e846d05200b3e41342840cc61ea454c8a9a13441ebe408473a8b9f2ad64ed09f00b55082e05080610827103a216c20c06a2164c50dcaae0aee0a1c45e48f6115e⟩,
⟨1048,0x1bab12583ac1b209d03c8154092005,20,0x292273c4fb8a8a149c10406a1082710b61060351143727c055709a08b2601842bb80a1156b⟩,
⟨1698,0x24b0bc05201f407903a01a00ce06102c0130092005,7,0x5244e789f715142938413885b⟩,
⟨3394,0x69bb3a024b0a404001820bc050026412c09403401940c20580278124088005,11,0x52bc849147306c63768028827a024c08e04fb8ffd⟩,
⟨5487,0x37ae24b0bc03ac1b209d03c8154092005,58,0x288372003e3a641830e8114f42a1c6a10fee1ffa41544b0096602262f103510a4b16aa104020b93e026484cb89a093462a942c987d512d71fc433187a915322a684d102870f5f204239d40610aee02842e7cab5954d1718555480601d6007455609ab04182680551caa11347⟩,
⟨5490,0xa401e40ca06102c0124022005,3,0x1301e10051⟩,
⟨5494,0x75837819e0c605c028013209604a024410e04e,8,0x29a451c85400dda1a50341c99f928c⟩,
⟨2682,0xd6465d81d60de06c83181780b8050027412c08703c81a00ca06102a8138092005,22,0x5aa8e8108240c189ed80182ae40f0802883722aec29e85439542268e2c987d5003a01842bb80a10113⟩,
⟨2682,0x496178075836413a0790328154092005,67,0x41a09819096237e5488a5814aa28e85470a9092fc19602ba45aa841227b6350853d0fee1ffa41544b0096622f247b099f133f26824d185930faa209a4b5c96c92581fc433187a915322a684d102870f5f204239d40610aee0284315c5768c1f2a9430ac9a00b9f2ad655345c615550830551caa113472018075801d156f⟩,
⟨2178,0x4961780a483ac1b209d03c8154092005,74,0x441123213fe5330a5994c328e8547ca8f151c2a424bf06580ae916aa4dfc9d9841227be4f6c99f13411f54418851012cb11b414802cf904d0a1033187a915322a684d107af90211cea03080a10c5715da307c6158b9f2ad655345c615552018075801d156f103a216c5e20a7a2ab04d5820c134026484cb8aa515472a844d1c5930aee0a1c45e48f6115e⟩,
⟨2178,0x24b0bc03ac1b209d03c8154092005,52,0x2aec2a1c4e78f06029205444fa86a211043ff040e885b178829e88af117923d84c9099713412a942c987d50a2025ae49607f10cc61ea454c8a9a13440a1c3d7c8108e7515dc55ac5c615552018075801d15482a9a55609ab04182680551caa11347⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨1048,0x12583ac1b209d03c8154092005,57,0x5106e408e874c9563147e48c8a6614b32986547ca8f151c25f8292c6580a5915d22d549ee8412286850c8a1b888217185534aaa84182ad62e7c62b814215dc0308576932426804cf89a08c1f2a94551caa1134718562c988310a20259640300eb003a2a6454d09a2050e⟩,
⟨1698,0x1a9cce8092c1d60e004801e40e806802c01580a8050024807c038005,33,0x55328022e649ea86060c0805d419803270d4401e81cd015106e44d0400a0508144054c8a9a0ac426905044a1b814927c05570aaa8ac8167e551caa11347⟩,
⟨2178,0x6b234dc178075827413209604882200fa07903401840ba058,9,0xb4a20aa25804b813462a844d1ca9a1344⟩,
⟨2178,0xdd5eb234dc1000758274132096048823011007903401840ba058,15,0x5200a908e8125f84158658888216aa4cf89a08faa286e55707831344⟩,
⟨2682,0x8003f41d60cd050027412808c,8,0x2900548474092fc20b4415899f1341⟩,
⟨2178,0x6eaf591a6e08003ac1c00cd04e826412c09104401e40d006102c014003e01b,13,0x51e154e18145cc8cb114f4220874c8faa282255707831344⟩,
⟨1346,0x4960eb06c82740f20740340140092005,69,0x363100a258040e896f10d42e6865a93032a4451bc6ed0ff90d9e015811d0141149622086838f06079a1a888af117923d84cfc9a093460b102c987d5050825ae4b647f1059f209a33187a915322a683d7c8108e752a902b7c9658b3120c44f802a10ac42690403001d14372ab855545640418167e4d102870b0803ac551caa11347⟩,
⟨1698,0x6b233a00eb06f031813a09904381840a2049,21,0x14691b8653506940d071e0c3a645430a8706e4292c4fb83c213ea2b0899f928c2a844d1ca991534⟩,
⟨1346,0x12583ac1b209d03c81a0092005,59,0x5488981951c196a47ec5cd0cba1426278882b0bbe196231646390bdf18f0316c2a1014918564c909a0133e267e4d0459312d927c050dcaae155515901a8856f92cb16624188562041826902c20aa39542268e2cfc8060cc61ea454c8a9a0f5f204239d49a2050e24b04b5c0eb003a⟩,
⟨1048,0x92c1d60d904e81e4092005,60,0x20d0489c6ce094d231837d8a579507292c5294a39947228de377c8858fee20aa25805d00d0d1ff2316462186cf11a028703840c0f0a8450dcaae155515902b1020c117923d84d009a313482a8e55089a38b26209a2c20806003a1fc4075859f8cc61ea454c8a9a13440a1c3d7c8108e75⟩,
⟨1346,0x1babd3768ff3a024b08083c41c006102f01600aa050,10,0x91309601962189c5748606154e5044aae0cba⟩,
⟨1346,0x1babd3768ff3a024b08083c41c006102c01540a001f,12,0x19622ba49aa8605196a14782e2854219741420a08955c⟩,
⟨2178,0xce807c02c011008003c41d60e807002000c2058028007c036005,11,0xcc0303007707340dc879307d625624630a991534⟩,
⟨2975,0x1babce804001ec0f107583a01c00de04001840b0055028007c036005,19,0x32c497e0ae916aa2a9c2e28cb526065474a9115052a08220899f133f26824e00a08955c⟩,
⟨3394,0xda869b82900eb04c822410e0580280124088005,12,0x24c2f1036782391a1a09e8992132e2a94551caa11347⟩,
⟨4543,0x92c1d60d904e81a4092005,62,0x5e20705024c1b3c885918c2a0e51c86ef896013062e7c2a10c47143c303c9a3131c265c4c9028412d91fc4167c8268d422ab03150633934002842b2059f8b080d4455305c60c902018496096b81d627c0557064784182a94551caa11347020a33187a915322a684d107af90211cea143801d0b26⟩,
⟨5483,0x3757a6e12587a03801be0d403e01d60e006403041700a004e82200c205802a8140050010,27,0x37d86ce126220d048282a1094d21240d8c4d4105522f247b0992132e268c167c8268cc61ea454c8a9a13441ebe408473a86cf⟩,
⟨1048,0x4960eb06c8274092005,72,0xbfe189c4c189602ad648c8a5794f5292c5328a5914c3294a51cca39147028de37687830ff906e41b3c0288056047446fc6a1155802843150351141127c02b205c60c672a9855706480c8f083033187a91532167e54d09a2050e1fc4496096b900c16104b2c0eb0a201cea4c909a0133e268c5528aa39542268e2c987d5003a020a41887af9021⟩,
⟨1294,0x6c8b4da0da06c8350132048,7,0x27c4801954825845530aa39542⟩,
⟨2975,0x1b23d37092c1d60de03c81840b0055028010403e005,24,0x173e15086218c7c1812303c45d08b31186260c992132e268c14205d9155918b22bb49a00aee286e5570aaa9344⟩,
⟨1346,0x6c8f4dc24b07583041780b805001e40d206102c01540a001f,21,0x14b02a1242488c605422216310c3678c090e44303c992132e268c2ec8aac8c5915da4d00aaa9344⟩,
⟨4543,0xd37092c2f011007583041780a004c825010007903a01a00c2058028013003e005,30,0x3b839a064e0d8c54507d4100a2938a3a081d104e1b3c63e0f7510601c0058608b322bc45e48f61341198c3d48a99153426883d7c8108e75⟩,
⟨5483,0x21d08003fc1d60de06d03641a8092,7,0x4b649818f4a2a444d0099f9341⟩,
⟨1346,0x34dc24b07583781b209d03081540a0005,52,0x18003c8c885909213fe52aca37956b188632d45ca8b9a197446fc2a10fee1ffa41544b00b9f268c3ea89c013b4286e05405770c90020a5570aaa850e15e01060831003a268e2c9846d05200b3e413428411ec198c3d48a99153426883d7c8108e75⟩,
⟨1346,0x1a6e12583ac1b209d03081540a0005,54,0x303039a19740dc882d8e99196229045748b55082e2728523126320da27c4a74151c2992292caa40f4c1e944b0c96b8b600a844d0099f128c269055088268f5f20422ec8061141102a02bb864801052ab855542870af00830418801d1347164c54c8a9a1344⟩,
⟨2975,0x1b23d37092c2020eb04001e40c2058028813003e011,22,0x1db838e12c021e44138a4e1514310c1e483cb22bc45e49a09346279c5570aaa88da0a40142081091ec⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨5487,0x36a5b23d3708701d60d004c825012208704001e40e8058,20,0x230a3c6c62186cf18121c8860788b31eea5410a379324265c4cf899f94372ab855547831344⟩,
⟨5487,0x34dc24b075836413a09104001840aa005,54,0x7ba9474115c53385df0a46028e272820b8af21962290c0aa954813e2400c7a5156f1e0c30ac99213481f542ec857080c22ab231645769340286e05405770c90020a5570aaa850e15e01060831003a268e2c986630f522a6454d09a20f5f204239d45610542⟩,
⟨5487,0x1a6e12583ac1b209d04001840aa005,47,0x4b5cab58f4a2a084ac44408c0f117422cc4180827149c2a286218b9f07920f2c1b9156f26804d04aa395421ebe4084aaa143702a02bb864801052ab855542870af00830418801d1347164c167c82695322a684d105610542⟩,
⟨5490,0x34dc2670bc04a02000ff07883ac1820bc05c02800f20740338160048008,11,0x4238607910b11641b3c8de087b044020c08d88827⟩,
⟨1346,0xd37092c1d60d904e81840aa005,57,0x1507295c46288490f2306e40f245450a4e2ae42ef80a3811000b03fb87fe9055082e310c65a8960155e2e545cd0983197455bc56105422a6454d09a20c2b26484cf899f9341268c030862c8aed26804ed0a1b815015dc3240082955c2aaa1438578041820c400e89a38b26⟩,
⟨5487,0x3649a6f06d0364132048,4,0x200855204f91544⟩,
⟨5490,0xdd5ec8f4dc24b07a03ac1aa09d04c82040f2061,24,0x21824228885952112a241787f70ffd20aa310c6588cb512c02e545cc8b9a130632e88af11ec26484cf89a09346⟩,
⟨5494,0x6d4b647a6e12584a01e20eb06082c40f2005,15,0x858391070004b004341b906cf1e46442c992132e2a6454d09a207d6⟩,
⟨5495,0x36a5b23d37092c28012807883ac16208003c818403e005,20,0xe861dc43a985a50bb4179c461862712c055d83eb115e22f24d189a208da0a40142081091ec⟩,
⟨5496,0x6c8f4dc24b0bc05802000f107582c014009904001e40e806102f01600ae041,26,0xa830d7f103a4ac436788661584303c37e88ba0c0c25bc461862722bc45e48f60cc61ea454c8a9a13441ebe408473a8bb2⟩,
⟨5486,0x3757b23d37092c2000f807883ac1b20d506402c014009d04c81d00c2057,42,0x75b8e95104e462474288622a0e51f0a2c956e196252b8a5614ab12a225387fe905512c055e099f1341268c2c986630f522a6454d07af90211cea17002cf9344209a4b30a0894372ab855c89670c90⟩,
⟨5486,0x3757b23d4ee9b849610007c03c41d60d906a832016009d04c81d00c2057,28,0x2994541451e0a4c23142948561060b0c0c3a80320956e267c4cfc9460b2620422ec82e0059f2688413492214112ab855c89670c90⟩,
⟨5496,0x3647a6e12585802020eb050826410007903081780b001f,11,0x2e7c52903720c1618182e386412a6454d09a20bb2⟩,
⟨2975,0x1b23d4ee9b849616008083ac1b80b0050027410007903081780b0020,20,0x146c3a641b90a4c173e2948561060b0c0c167c8268cc61ea454c8a9a13441ebe408473a8bb2⟩,
⟨1478,0x1ac912583c41d60d904e81d00c2005,65,0xdf61b38525836794720e44303c31e8d070b8c55d01b9096008b614741cd0627173e55e0ab7157726484cb89a30b260a1033187a915322a683d7c8108e7513e240109a385c01592167c82692cc27684f38a08955c2ab2316463493402ae44b38648010515be2cc459f93440a845534aa6156f083041889a4003a⟩,
⟨1478,0xd64892c1d60d904e81d00c2005,48,0x237e054c55b0fee20aa2ef84138960160421844b58c09189017186159341268c2c987d5059f209a2b2498e932e26484e00a1b955c2ab2316463493402ae44b38648010515be2cc459f93440a845534aa6156f083041889a4003a⟩,
⟨1478,0x6b244960eb06c82740c2005,59,0x2b088c286062a0e55dc22d951f1886114c8fb10561812303c4f00b03196222a05f28c7211941718ab9155928224f389da12ce2598170062c955c19202b7c5648c692a9a55306159324265c4d0099f133f26822c9808285080b3e41345988b3f26882ec82a1156f0830418801d1348⟩,
⟨1597,0x6d4b647a6e0fe03c41d609d04001e40ea06102c015c03e01b,26,0x2f8896008b8116c913045323f641584f00b02160632c45f28c7218f023284868c2b267c4d049a305c0279c50dcaae1555⟩,
⟨317,0xd646a6f3a016007883801a20c904001840b001f,6,0x1cd0372027a3cb4a991534⟩,
⟨1597,0x12583c41d60d904e82000c2005,59,0x22cc7ba8c0f2af046148c5013d0c7a55dc99f133f2a842c987d50508198c3d48a9915341cea2ec8a3815051e763240082951c1e943d7c81085c0158e15082cf904d2ab231640999003167e4d10ab7934826804ed09e71411286e5570aaa850e200427c4aa405c60830418801d1347⟩,
⟨1597,0x92c1e20eb06c82740c2005,37,0x94e2aec3fb87fe905512c0260c65d063d268c52b079d8f5f20423240082955918b204cc8018b3f268855bc9a4134027685570aaa850e200427c4aa405c60830418801d1347⟩,
⟨1346,0x4960eb06c82740c2005,63,0x190430309ff156c20744138861172a3024624063d286e50449da15592ab831642e00c90263a55540998ac728e014388018f3b200427c4aa405c60a842ec88af117926484cb89a01341268e2c987d50105167e2368290059f209a14208f60cc61ea454c8a9a13442ade1060831003a26903d7c8108e75⟩,
⟨1478,0x1d60d904c81cc0c0048,9,0x9f1200c55205b48c692690551caa11347⟩,
⟨1597,0x3645ac706d0364132060,2,0x8070b8c⟩,
⟨2559,0x7583801b40d904c81800b4048,13,0xae115f22b78801900213e255205940b8d2690551caa11347⟩,
⟨1346,0x24b075836413a005,16,0x2a9027c49619006201840284ff8542167e4d10ab7841820c44d1c9a4003a⟩,
⟨2742,0x2000fd07583841b40d606a030414009d,5,0x15201e9c055c7b29340⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨2975,0xf807583841b40d90608274132041,28,0x18b2234045c8970132232c455b08a1286e27c4461955c2a903240aaa92c3201c4c909a013482a8e55089a38b261fdc40288061006⟩,
⟨3957,0xd9184001f80f8075832018209d04c82480b0041,37,0xd741bec377c686949828e83318a848f52231854c888595340d9e4d1062189f218122340aac8c59181e22e437e8970132231c8a1b88c31962557064815551cea4c909971340⟩,
⟨4543,0xdbf69b82f0100075830413a09904382000fa07902c0124082038,25,0xd741bec377ca4c14742a124630686910b18901b3c5e20a1c0e10303c457097018e4228c992132e2a94551caa11347⟩,
⟨5486,0x33010007883ac1d00c10548274132087,8,0x1bec52606ba15091bbe4630686910b⟩,
⟨5490,0x1b5007581a4092029,9,0xbc40e081c14992132e2a94551caa11347⟩,
⟨5486,0x36f9a6e08003ac18209d04c821c0d2049,18,0xa839472231855b888586cf2ae4311c50f0c0f26385528aa39542268e4cb89921558⟩,
⟨5492,0x6642000f107583841b60c1058028013a094,11,0x4a5874a91891e503a00a83947c28b251c8a381055⟩,
⟨5492,0x6c8829010007883ac1c20d905482740d0005,48,0x24642908a6514b328ba0544a8295062a12373467f118a17502e4469491b11bbe357caba110b22bc47b09921340267c4cfc9461542268e2c987d50fee201440185cf921b12c615080828d0d19ba54c8a9a13442a885520aa6003a⟩,
⟨1698,0x1b220cc052026c0eb070836415209d034019c070005,37,0x4410d1827880a485af0d442eb42cf8b911ade35d823c081d2362377c6af915e22f247b05930faa12c63fb890d854213e240189a38d0d19ba54c8a9a13442a885520aa6003a⟩,
⟨5495,0xdebec882000eb070836415209d04001f4070005,64,0x1462298c5430aa9150e27844e789e30292182481f12321d003fb0a6514b228f8533ca38146f0d442f100a70c452ae84c90997133f251855287d510551fdc40285cf93c127c050a8aac156e18a846fca1b8c5912c62c98082934018ce551caa10cdd2a6454d09a209f1200c4d1caa215482a98486c2a1003a⟩,
⟨4543,0x375610007e03ac1c20d904e8200070005,47,0x4b1cab815062a083ca01b90c470142049036795772adc31508df9437276832c4aae131c2a944cb8992100a18b2319caa39542268027c49a38cdd2a6454d09a215442a9055307ba8f85173e401890d89630a84041401d0b26⟩,
⟨5495,0x6f5f6a1af612503ac1ac0d404001e40d005802480e0052024,13,0xb0317882b3858608a30c8c50dc992132e2a94551caa11347⟩,
⟨4807,0x6eab5eda6e07e03ac1c20d9054027410e0800340124070005,43,0x4b1cab815062a083ca01b90c440142088c9d88c75286832c04ba9577048e04343679324183e30ac02e0b262014403097d8b9f2436258c2a1003a2a6454d09a20c8f2a940414aac13562680551caa11347⟩,
⟨5495,0x20903e81d00e20680328124048005,3,0x2f683260143⟩,
⟨1698,0xd9105c029013607583841b20a904e82000fa071034019c070005,41,0xa8629a428c45318aa9150e27844e789e30292182481f12321d003fb0a6514b228f851c8a3806a226484cfc9461542164c3ea882a8fee20142e7c90d89630a8404144f895482a98401801d1347⟩,
⟨5496,0x37ac10007e03ac1c20d904e8200070005,52,0x17b419300a1811317881a88622957427ba509c9dd8c75286850c8a188cb012ea4c909970c1f18564bec647954a2ab04b1cab713562680551caa111bf19ba54c8a9a134413e24d1caa215482a9855407ba8f85173e401890d89630a84041401d0b26⟩,
⟨4543,0x10007e03ac1c20d904e8200070005,40,0x15902bb85818bc412de2c3045194372af055b8aac0c8f26ac46fc992132e26805528aa39542167c27c49a38cdd2a6454d09a215442a9055307ba8f85173e401890d89630a84041401d0b26⟩,
⟨5496,0x4a00d004902080c0052005,4,0x43c091c086805c⟩,
⟨5497,0x36420fc07c02040e2041,4,0x1962323c4c7098d⟩,
⟨5498,0xd91052025010007583841b209d04081c00d0005,37,0xc540240311c6221521081c55d036795781cea4d0098e154a265c4c907d50fee1f0a2e7c0828c672a8e5508aa209f12a905530803003a268e1f1090d91b1172226104b18542⟩,
⟨5498,0x8003f01d60e106c8274102005,35,0x26446588c5426ac55b8abd157927c04ed04cb93402a944bec63395472a8427c49a38cdd2a6454d09a215442a9055307ba8f85173e401890d89630a84041401d0b26⟩,
⟨3957,0x4001f80eb070836413a005,71,0x3aa87400df624585258a3e145924c448c8aba0ba828e451c0a7b94ce296c4f805c88d5f081c3670686956e2ab8207441386cf18a8323c41786ff118646fcabd0cdd2a6454d09a209f12a885520633954c1eea45788bc91ec1cea4c909971340267c4a30aa515472a844d1c5930faa20aa3fb880510061f0a41805cf921b12c61508082803a⟩,
⟨4543,0x1a6e11883ac14009904a0248082039,9,0x40e103a1b3c41786ff22bc45e48f60e75⟩,
⟨5492,0x1b7c0a404001d60e106c82a413a005,52,0x24583aa85d40df6172235d093111b11bbe55d02070d0d265c4cf8946106028e85260a2e94f42998547c74014801f5441547f7123229665478992100a2adc27c48031347198a54840ab8f751f0a2e7c4b181051cea5510aa4154c2aa8486c2a1003a⟩,
⟨5498,0xdebedf02000eb070836413a005,41,0x118d0fac3114abc012421f21b3caba13e027684c90997133e267e5528aa3954229e85478a83951f2adc27c48031347198a54840ab8f751f0a2e7c4b181051cea5510aa4154c2aa8486c2a1003a⟩,
⟨5499,0x1f00c604001e20eb074038418208d,6,0x74a92961e504ac899f133f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨245,0xdbe04001d60e106c82a013a005,67,0x3d4315157026fc31e09d906090ddc088c0920c442af6091c08690f90d9e4cb82c4005c164c5470a2e8cc51cea53d0a6615072a3e3a0091914b32a3c4c9080510261fd8520082a89f1200c54c8a9a1344237e5510aa4154c2aa854840ab8f751f0a2e7c7f7121b12c615087d5003a191e5570abd154a2a8e55089a38105⟩,
⟨547,0xdbe04001d60e106c8274100005,40,0x286a21a09ef081d2ae8103807a8c8f2ab855e8ab709f12a885520aa6155422bc45e48f6154a2a8e55089a38b261f543fb88030b3e198a54840ab8f751f0a2e7c90d89630a84041401d0e75⟩,
⟨1545,0x24a11887f83ec1cc08003e01d60e106f03701b20c405e02a414009e04c825012408d,24,0x1d54423c916106817504c0c5c891ad236210388bc91ec1cea4cb899f133f26824a307fe921b201852a8a2e94b0⟩,
⟨5486,0x34dc11e07582d813c07f0308104034016,10,0x21905c50b4416bc2cf881d268845788bc91ec⟩,
⟨5486,0x36fa24a11288743981980c604001f00eb07083781b20b6052027813a099046821c10001a,52,0x12de286c62a09f218ca55b823c0ddf1a0e3a509160cb518f02ea09818f94172246b48cf91b1185645788f6132e267c4cfc9a0928c164c3ea882a8ffd201841805cf921b12c65428a91123229664c908051006274250dcaae13562680551caa11347⟩,
⟨547,0x4001d60e106c8274100005,77,0xc6718a8324045d0c781f282250440882f104e2e448de0ba8211e48b07778e951a6655b8a1b955c26ac088c8bc9340267c4a30aa39542268e2c987fe9474293c52c06628e750a7643048af157b21f21824813103e1fd848c8a59900a29985488a85151c20c03e14a7a151e264840189970e8029002e7c4b181051f5441547f7003a2a0e547ca2e952102ae3dd490d8542⟩,
⟨245,0x2000eb070836413a005,66,0x2189f20d9c4d10a9a1532039609e86998cf327002b088d8955c17062e449ab06280f8823104c200f5044618241831026207c48c87400fec29e05330a5995222a143314a4014742a40547ca8f151c2a42055c7ba8c2b1cea4c909a015472a844d1c5930faa20aa3fb880510061f0a41805cf921b12c61508082803a⟩,
⟨547,0x37560eb070836413a005,45,0x6a217881b3c0a70124143c311caac0c5428544f809e093b410ee32c4aae131c2a944cb80828cba2440488863395472a8455104f895482a982284417882717222eb84b1921b0a842c989a0132401ea401801d1347⟩,
⟨245,0xeb070836413a005,50,0x90e950f1afa10389638a1c1888323c1118cdd2a6454d09a209f12a885520aa61550114220bc8d888271722269c4d1122224402eb865d00f51f0a2e7c803100c1cea4c9099713402a94551caa11347164c3ea808289631fdc486c2a1003a⟩,
⟨547,0x6ea849410107c03ac1b20b70548274132061,64,0x20b0292452588f9287e32c091c92691e7650c8a1b890a24c43110586122a244e303c96b12d918f837d86be89a713444c90997133e25182c98aa68c8f18ae31a060f954a18564d004c189631a1a3670a6714f72a1e10387c515472a844d1c73a9470292c51c86af8faa1fdc486c66e95322a684d10aa31555⟩,
⟨1545,0xdd4ec8b591a9bce806701f80db05e028013a09404001e40e20680308160082037,22,0x2d383b40b3e0dc88130e991f1c292c47c8907279a50fc6581436286450dc4340e80167c551ca991534⟩,
⟨1545,0x1baa07e03c01d60d905482740d0005,68,0x178827845ed01490f3a1e6c9ee942719601f58a1a14371bec27ec42e126213e23cf03049324265c2c9882a8827191e0414aa4154d18ae31a060f954a185655609ab134013062e304b18d0d1b3853dc2070f8a1cea51f0a38149628e4357c7d511b1261803d47f7121b0a8400e866e95322a684d10aa315551888551caa11347⟩,
⟨1545,0xdd503f01e00eb06c82a413a005,16,0x17882fcc5ea060918884c909970c8f2a940414aac13562680551caa11347⟩,
⟨1545,0x6ea81f80eb06c82a413a005,61,0x5dd0b441f502cf885c112e41f849a89f1211e44808c6110b0c124c909970b2620aa3ff44178827191e5520aa68c5718d0307caa50c2b2ab04d589a0098312c654242070f8a1cea52bca398d5f1f543fb890d8cdd2a6454d09a2154604462e30aaa95472a844d1c8d8930c01ea1508082803a⟩,
⟨547,0x37540eb06c82a413a005,47,0x49888858cfa1bdc3cf086b106123f64bf03048223292c51c8a9094f71b38357c2070d0d1cea4c909971340267c4d047d5010520aa3ff47f7121b007446c498605421f142e30aa39542268e03d466e95322a684d10aa31555⟩,
⟨1545,0x6d401d608003c81c40b004902080dc052005,10,0x9d9943602482170992132e2a94551caa11347⟩,
⟨1698,0x6ea81fa0eb06c82740e2005,66,0x3498fc2022c4b589d891ac2454269ca1a11f625f821a0a8e950a293e418459f147028de14386b09003200427c430486ee265c4cf89a08b261f5441547fe8fee243620bc41395482a9a260c5c609631ae03374a991534268855548d8930c01ea150801d07230d9e088caa30c8f2a940414aac13562680551caa11347⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨2975,0x1baa12504001fa0eb06c832413a099,20,0x25f8547483094700a1c35848010a20267c4d049a38faa1fdc486c66e95322a684d10aa31555⟩,
⟨1698,0x37540fd075836413a005,54,0x3260bdf02861cf84fa8bc40dac047408f957827ba4ec4a0c9434286450c442e09f1173e489862286a2196630ac992132e164c00e890d8827261831a0aa4154d13062e30aaa80f512c6150808687230d9e088caa30c8f2a940414aac13562680551caa11347⟩,
⟨2975,0x37540eb06c8274092005,52,0x13bc08dc09181430c1a2f101b9061a0fac047c0509578281e4f749d894352868091c42e1324265c01705930fee243600e8413930c2a9a260c5c600f512c6150866e95322a684d10aaa87230d9e088caa30c8f2a940414aac13562680551caa11347⟩,
⟨547,0x1baa075836413a005,78,0x30585c00b2e2d28564037202580284483940f276232c03f81436286a50d0a1914371f2621a096310bd29022cf8a38146f0a1c18986b08e23200640084f88b9f0d441c8c36782231ae03374a9909832a68556062b954817184d10647935618d05534aaa954622bc4c909a00c1f2a94551caa1134718562c987d5010520aa3ff47f7121b007446c44178827261803d44b18542⟩,
⟨1698,0x6eaf34424a07c03ac1d00e006c832415209d04c821c0c2020,38,0x81f055a240e268878d12d6112e37d86f2149628f85164a91150a28e451c07a50d9c0c2435846b80d5d265c4d0099f93410b103ea84b190551fdc486c41391b1261840088018e23⟩,
⟨2975,0xda967402f00f807583a01c00c105b828013208603c8160082037,19,0x46343eb150618861e987ad88552abe3d4866e8cc6185639d49a0133e267e3ff4a991534⟩,
⟨3957,0xdd5e7404940f807583a01c00d906482f01520a004c8250100079,34,0x6390cb1117447ec4d10c7c21ac37d86f20cfa292c5484a390d811b3835846b80b9f267c4d0490d91b11c46556462c88b9286e5570593082f104e4c304b19340⟩,
⟨4637,0x2f00eb06c832413208003c81a0082037,16,0x167c143843408511856551caa1134714404008aac8c5911722c984179340⟩,
⟨3957,0xd3703ac1b20c904e82000f2005,57,0xe9524ca3c8c958918d10f23a005da150728f851647a5071f0df40494a39147028de1b3c6b08d5d1eea2e7c9a20c2b26484cf899f954a2a8e55089a38faa020a41547f7121b23624008801955918b222e4593082f2680303c90e94372ab8088c413930c01ea258c2a1003a⟩,
⟨4807,0x6642000f107583a01b60c905e028013a094,10,0x74a92651e5a4ac4740150728f85164a391470⟩,
⟨2975,0x3ac1b20c904e82000f2005,47,0x442c84706ce111a2e7c6ef8cf3258e310c42a87222abe5530aa4156f2a883dd4607921d2ab2316445c8c2b26484cb89a01348164c3ea808290551ffa3fb890d91b1105e209c98600f512c61508a1b955c04462880711803a⟩,
⟨2975,0x1d60d906482740f2005,37,0x12fc20c254747a5147028de35846630f522a6454d09a20cb116ec2e2c4c8898419742e7c73a9340267c4d049a415472a844d1c7d509631fdc486c2a100f504464008801803a⟩,
⟨3957,0x3f810007e83ac1b609d,4,0x25f8418499f1341⟩,
⟨317,0x6f5f6f9b2212507c02000eb070036c19209d04d81f40b0020,30,0x8c4813d188a17d03eb0ac80b4e13d42d7859f204c14ecaa5082f104e4c309d093ce2822260c5c615472a844d1c4b18b3e26885510aa4154c⟩,
⟨317,0x6eaf6f9b2212507f03e019e0ce06302000eb070036c19209d04c82200b0020,35,0x1f58ab605a70c16165c5a5055a027a32c47ba85881f5441547f7121b104e4f38a08955c13062e30aa39542268e258c6b80cdd2a6454d09a215442a9055308d8930c⟩,
⟨3957,0x359019e0b003ac1c00db06482dc1600a004e824411008704001840b0020,6,0x306956c0b2e4d10aa21548⟩,
⟨1698,0x6eaf6f9a6e12503e01d60e006c832413a0990438184062011,16,0x22401a8862286cf07680e8caa515472a844d1c31315342688400c8010963⟩,
⟨317,0xeb06c832413a005,71,0x18182e283cb196a311c91512260bbc16bc351059f204c0dc82ad0f75134404f4a83951d28f85164a40947228e018486b08cdd2a641898a9a13442a88260c62a15480a1c2e30633954c19202e7c7119003200428809a0131c2a94551caa11347265c4c902c40b261f54041482a8fee243600e88d8882f104e4c3007a89630a845044aae0223⟩,
⟨1554,0x1b50d9103ac1b80d904e814001a005,30,0xa388cf328fa35087408071060c2c987d510551fdc486c01d11b1261803d42a113e02ab8088c4f8813d268e3374a99153426885510aa4154c⟩,
⟨1554,0xdbe6c881d60d904e8240040005,60,0x244e423ca5692d6112e4b646bf87d4081c1b3c1d187d6188a072c0e306122ab039d4997154a1f54041482a8ffd1fdc486c41391b126184e006ae8cdd00a254283098b550c0a0f081b915322a684d10aa209f12a905530a08955c04462c984c189630a842e30aa39542268e03d409e803a⟩,
⟨1554,0x6c881d60d904e8240040005,57,0x149628e437d86af8d9c221634346240c0f0d9e2178434012910b831503090b330c0c18141e1037226484cb8aa50b261f5404147f7121b0074209c8d8930c282250dcaae022318b2319c9a009831718551caa100f512c615084f8813d268e3374a99153426885510aa4154c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨1555,0x6c881d60d904e82440f2005,53,0x11fb10f220b486b1262181e35e06fb0f1a1b381b3c0949324265c4cf89a08b26020a415441788272ab8088c4c18b8c2a8e55084b189f1027a4d1c683952228de5474a38149629ea51c869991b1261803d466e95322a684d10aa215482a9800e890d8542⟩,
⟨1698,0xdd5ec883fc19007883ac1c00c105b828013a0910400160092020,26,0x90391bc244e32d456a85fd16c0292c3068d411e464cfc9a094112ab82e30aa39542268e3374a99153426885510aa4154c⟩,
⟨1554,0x36440eb06c8274040005,52,0x1bec3c686ce06cf0248498862386a218a8184ca7a949628ce5488a39146f1a66341c3091340263855289971324164c04147f7121b007446c498613b42ab8088c63389831718551caa100f512c615084f8813d268e3374a99153426885510aa4154c⟩,
⟨1554,0x1b22075836413a005,52,0x154e55d4ab192ce24884b3093012d716c03afca6f94ca290251d0a38146f1a4c41f8699859f06e416881cd06121ae03374a991534268827c4aa209832a902e30aa615472a844d1c593010512c63fb890d803a23624c3007a854228225570111813d⟩,
⟨1555,0x6c8c2f00eb07003201820b7050026412807902c0120082037,29,0x118d2a12442c20706cf0e44303c62188512abe55644c18c59171a3e2c634954813e227c873a9324265c4cf899f9347269021546159340⟩,
⟨1698,0x1b230bc03ac10007902c0124070037,9,0x86911a02ef862c88a3117230ac9921340⟩,
⟨261,0x75836413a005,55,0x52bc84814732216357c66306cf1ea455e0a9908d02a6831649a20c43196a2da45bb0b8b131a26483e209840d44184c42a8c900c2404f4a1b93b42ab8088c41791b1104e4c3007a8fee1ffa415490d89630a8404147d5003a164c30ac73a93402690551caa11347⟩,
⟨317,0x2000f107583801b00c105f02f01700a004c82500c0028,11,0x423c8858e3a0d9e2dd85c58e752690551caa11347⟩,
⟨298,0x36fdb2308003f41e20eb06082f817009d04c81e40c00580248104060005,17,0xd60198a51d0a908f65025404f4abc08d01cea04147d513b42ab8555482a8fee⟩,
⟨298,0xd9183ac1820b704e826410207902c0124082005,31,0x5474a3810651ac02da46630c59268404a88de0cb1188632d44c8898d132439d49a013482a8e55089a381051f5455547fe0fee197426104d407c4⟩,
⟨317,0x6c8c1f20eb07083601820b704e8264102041,20,0x1c783b94a9115271e46442c8df11c1211a32d46218993131c32c47f88e752aaa3fb865d09a8⟩,
⟨298,0x6c8c1d60c105b827413208102c0124082005,30,0x5df0704023e55e036787a518b22da45c5813d192004a84138b910f8826104d40c2b26804d20aa39542268e041498e932e26484ed0aae1555⟩,
⟨317,0x36fdb2307581a4092029,5,0xbbe0e081c146159324⟩,
⟨1554,0x6c8c4960eb07003601820b805882a014009904a02040fe0780300160092005,52,0x177c273c093014915140f1052708270dea08580a8813d06e43c8c6218c4d193e31fca8e94701ac033187a91532048e0434a9a0c592a901b3c9a20b69171a2e2c6158e7526484d009a093482a8e55089a3805c27684f80aae155514403d7c81087d6⟩,
⟨1555,0xfe83e41d60da0500264128092,7,0x359466294742a38548473a9340⟩,
⟨1554,0x364624b07c83ac1c00da06c03041700b1050026412808103f8160092005,10,0x8858c430c2431345ce0c7f0c26325c7af9021⟩,
⟨1554,0x1b2312583ac1c00da06c03041700b1050026412808103f8160092005,18,0xaac957618b2310c5b48b8b18962e68648061226804d20aa39542268e4ed0aae1555⟩,
⟨2975,0x11883601700a004c825012408a,3,0x35806629474⟩,
⟨3394,0xd4e89984961e00cd04001d60e106d036014004c,8,0x25482de45270a4c23d84d048108bb2⟩,
⟨3394,0x37afa6f125878033410007583841b40d805001f40d005802480c0052005,17,0x68c178008dc0a901411a84209c37a8216041a091c0868c2b00b84ed09f01544⟩,
⟨3394,0x6f5f4de24b11806682000f907883ac1c20bf05c02dc1500a004e82400fa06802c0124060005,22,0x52511cf20b24a5844b8a4c104e02b850303722a6454d03670d42020a4f80510106229e25454aa41544⟩,
⟨3957,0x8c02000f907903a01c20da06c02e016e092,4,0x23883d1c9719515⟩,
⟨3394,0x1bd712584001f20f107583841a80bf05b82a014009d04c824010e07d02c0124060005,31,0x20588d506f523881a4c10b0f4a041a091c08686cf1a8451d4a4f946f1ae0358002e13b42a2a303c7ba8b9f1f5439d47af902120c43ff00829340⟩,
⟨298,0x36460eb06082dc13a0990408160092005,44,0x1f1a51bc7e88cc01e9e350882e0b80232a3dd4791910b188632406268c941962055ca9094f1173e2ec83090cb50fac46f084910961c743d7c831102112c604a865d0e75268004147d5155c2aaa3ff082a8fee⟩,
⟨1554,0x37ae24b0f404001f20eb07483841ae0c105b82a013a09903e8160092005,23,0x3c8c6a110f826484cb851010960fac424882a8e3a25963300a378f8d1fa23ea87fe01051fdc39d47af9021⟩,
⟨3394,0x2290c703841be0d7057029813c096048022010e006,4,0x1d9605e89549259⟩,
⟨1554,0xdeb892c46010007c83ac1c20d706082dc13a09903e8160092005,38,0xa489e315843ef05c08d421e343670686861219805178a39146f1f1a3f448e2117900284f80a7894f7209a2ec884910551c7439d47d50fee181e3dd47af902120c43ff00829340⟩,
⟨5453,0x49623008003f81e40e106c035814009d,13,0x12a520dc2e005c2105c1e9e53aca78904d20c43d7c8108bb2⟩,
⟨5475,0x99849619c07d03841be0d105e028013a094,6,0x5339290149c3a0495c92b6⟩,
⟨2935,0xd9189984961e00ce04001fc0eb07083601ae0d105e028013a09404001e4092030,15,0x1e6450e0c4316ee4a90545129020b22e10ab18ac2268255548108bb2⟩,
⟨1554,0x1b2312588c02000eb070830416e09d04c8160092005,36,0x25484a40954905916f02e005bb882710ec3240309154d0fac46f0849109626804d04aae1055025453c471c8e3a1ebe408473a8faa1ff83fb80828bb21962055ca909555⟩,
⟨1554,0xd91892c4600eb070830416e09d04c8160092005,24,0x177c31645fd8c5c1618053850e0cb51920310c911922124401848658815718564c909a014372ab855540951521⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨2935,0x6c8c49623007c03c41d60d805b82c014009904a02000fe07d0340160092005,47,0x29309491544230a1b3c87c8805198051bc6ee027a04704a905450a4e02a4050c5df0c590e002fec63e0c5c11662c306158e7526484cb89a0133e267e4d049f00a201ff853dca848f5f204231c84138873192050dcaae1555⟩,
⟨2935,0x1b2312588c02020fe07c03ac1c00d806082f016e0a004f026412808003e8160092005,34,0x2e2891c0b3e2da462e8c5c2688316450d88d016ee24d44a69192261632cc61593402690551caa1134728965570a9609a81c743d7c8108e751ff8324065a9555⟩,
⟨1532,0x364624b11804041fc0f8075830416e09d04c8160092005,64,0x6e45594a9905fc2a9054d05c595440d9c1b3c4010cc00fac51bc3cc8ddc151409e852700ac009804980a9814317ca2ef8aac8c5914002fec63e0c5c104e2c304350a1c188648986588b77196a30ac73a932426804d049a401051f544f80a0894372ab855547fe10551fdc04a8284104d1ebe40843090c90⟩,
⟨1532,0x1b2312588c02020f8075830416e09d04c8160092005,28,0x29227885000bbe104e31644180c5c11662c30639014e143832c4621922a244e17f06480c2b26484d009a093e0286e5570aaa812a⟩,
⟨2935,0x92c2900fa03f81dc0e20680338160092005,5,0xa000292209c4f1087c⟩,
⟨5453,0x1bd7133092c1f408003e81c40dc0680338160092005,9,0xa4e1514298c4e78aa9029228009f0142a⟩,
⟨2935,0x6f5c49623007c83ac1820b704e826410007f03e81c40d006702c0140092005,57,0xeb01f343a045431057150e292c96a0afa1e9e3ef0a380b601f1a20f844b888d126a253453187d613a6273c4f18aa90f3a05249a0133f251855089a3942a20aa53504d40e391c743d7c8108e751f543ff07f70105166214c85bb93e00a10512c9a41062104e55345fb1341⟩,
⟨2935,0x6f5c49623007c83ac1c00c105b827413208003f81f40e20680338160092005,32,0x19dc0dc8a3315321afe34341b1953414960d483679344171a2e2c1e189f613f62b085bb811f104e55345fb1341269055089a3810509e43ea89da0fee⟩,
⟨5453,0xd9183ac1c009e04001fc0e2066032016009201b,25,0x51d0c0c24702e289fb0b3e2da462e8c5c2a7831645e28bbe18564c9099713402690551caa113472822512caae1555⟩,
⟨1532,0xd91892c460101075830416e09d04c8160092005,19,0x2ddc50b954d029c310c65a8c7f244a470464b85fc2ab8555409515212a4e14208268612⟩,
⟨2157,0xd91892c2000fe07883ac1b00c806082dc13a09904001f00d0058,43,0x3f2c54f12b91fa24a9054512b11e9e4a4063e082721f2417882d8b0c10da325c6588c7f185647b0992132e26804d04a1b955c2aaa4188a7b95092a422e7c885909220aa38e87fe8e751f543d7c8108fee⟩,
⟨2178,0xdeb88c02000f107583801900a804f02000fa0790340160036005,19,0x22082cf8b8b0d9c1b3c5610700256222cc87c8c72192e4c909971380282250dca7b9509⟩,
⟨2935,0x46010007c83c81d00da06c02e016e092,6,0x7a791c425a84b8c8ea9515⟩,
⟨5453,0x1f20f707883a41c80d806082fc1780b70588280132094,8,0x1f26432ca380f8d1fc04ce88d30ffd⟩,
⟨5475,0x6f5c4600f607003601ae09604001a00c205c02c0140092005,7,0x3f2c5b009e3154e05249f01411⟩,
⟨5477,0x3b819c0c603f01c00da06a03301780ac0500274128090,3,0x3a0474a128d⟩,
⟨337,0x1b2308003c41d60e006d030417e0b7058827413609903c0160092005,47,0x558c4fa8af2171a55200a88a462aca5164a380f8d1fa22c207a79232239e55348ca8c0f16ee489063f8c9022bc4c909a0134814404f80aae155520aa38e4a5b14ce29ca5454a908b9f1fdc3d7c7fe8faa020a39d40950f23⟩,
⟨2630,0xce034419a0bc050027412804d,3,0x3a045370a67⟩,
⟨5453,0x99849619c07d03c41a20cd05e028013a094,4,0x149c4a905231292⟩,
⟨5475,0xeb05401e40d2049,4,0xd9e286c3840c2b⟩,
⟨298,0x6c8c4960f1075830416e09d04c8160092005,27,0x2208436956302a2442c8de1092212c17f0309012a0a102880aae1555209a418882a8e3a173e3fb87af90211ffa3ea80828e75⟩,
⟨337,0x12584a01d60b6054027812006802c0124060005,19,0x85837a8247021a1b38ab108db2a6823d0a990a062a90551060011ec26860a8028411b1⟩,
⟨337,0x6c8c49610007883ac18209d04c8160092005,39,0x51c4a538f8d20d03f909708f4f25a84b8c8ea8c902ac6303c0a88f2322161f58849109622f247b09a013b42ab85554826906220aa38e8a8a8b9f1fdc3d7c8108ffd1f54041473a812a⟩,
⟨298,0x364624b07883ac18209d04c8160092005,20,0x1ac03308a3894a71fe0489c8c90151025438e87f70ffd20aa45e48f60e751ebe40840828faa⟩,
⟨337,0x12587e03ec1f00ee067031810107f03e41e20eb06c02f01700b6058028013a094,20,0x23a846b896a12cb2aca3ccc95212902a9a461499c9353261a4578997133e267e4d0483111b1⟩,
⟨986,0xf206d03581a809203901680ac054,2,0x1ed03e3⟩,
⟨990,0x21003901680ac054,2,0x1ef03e3⟩,
⟨992,0x21803901680ac054,2,0x1f003e3⟩,
⟨1,0x2800c004,2,0x83e3⟩,
⟨987,0x20503901680ac054,2,0x1ed83e3⟩,
⟨988,0x20903901680ac054,2,0x1ee03e3⟩,
⟨991,0x21503901680ac054,2,0x1ef83e3⟩,
⟨989,0x20d03901680ac054,2,0x1ee83e3⟩,
⟨977,0x40a07903901680b2019,2,0x1e883e3⟩,
⟨697,0x14103901580a803c010007402800c,2,0x15c83e3⟩,
⟨985,0x3c01c80c005a02c81580a8048,2,0x1ec83e3⟩,
⟨976,0x40a07202d0164092019,2,0x1e803e3⟩,
⟨840,0x65241920a90490224030010,2,0x1a403e3⟩,
⟨695,0x12504700e405602a00f007402000f007402800c,2,0x15b83e3⟩,
⟨983,0x10c02000fa07902d01600a8037,2,0x1eb83e3⟩,
⟨982,0x10c02000f207402d01600a8037,2,0x1eb03e3⟩,
⟨696,0x28205602a00f0070024010007402800c,2,0x15c03e3⟩,
⟨984,0xea06a03301680ac045,2,0x1ec03e3⟩,
⟨471,0x50416e07202d00f006e0240100064028008,2,0xeb83e3⟩,
⟨639,0x1bab07e02280c2058020807403200a,2,0x13f83e3⟩,
⟨981,0xbf05e01f407f03c81a00c205e02d00f8074037,2,0x1ea83e3⟩,
⟨978,0x34da11906401680b2019,2,0x1e903e3⟩,
⟨975,0x6b1c2320f807903981c8080034016806e019,2,0x1e783e3⟩,
⟨125,0x7202d01340920410120064022005,2,0x3e83e3⟩,
⟨441,0x118045016007002000f8064014008,2,0xdc83e3⟩,
⟨177,0x8c02280b004901b8080032005,2,0x5883e3⟩,
⟨640,0x118045016006e029010007c03200a,2,0x14003e3⟩,
⟨442,0x8c02280b00370100064014008,2,0xdd03e3⟩,
⟨980,0x1f00f606102f815007401f,2,0x1ea03e3⟩,
⟨994,0x42007f03901840be054,2,0x1f103e3⟩,
⟨993,0x40a07f03901840be054,2,0x1f083e3⟩,
⟨883,0x69bb3fc0a803880e8062011,2,0x1b983e3⟩,
⟨51,0x2280e805801e00dc0640240100064010005,2,0x1983e3⟩,
⟨178,0x19a204c02280e406a03201600820300148090040005,2,0x5903e3⟩,
⟨604,0x6a733a22300d403c81d40b805b82c0032009,2,0x12e03e3⟩,
⟨577,0x8a0148064014009,2,0x12083e3⟩,
⟨979,0x1bab0fe04001fc0bc04501e407c03c01d80e006e032014808003e01d,2,0x1e983e3⟩,
⟨995,0x3f80fd075835417809d,5,0x11f625aa417499f1341⟩,
⟨1532,0x1a41075830013c040,8,0xa40167c467095d23d81420810921b⟩,
⟨1554,0x3ec0fe07c03dc1cc0df,2,0x96e12d6⟩,
⟨2157,0xd3783f81f80f80758320100037,9,0x87d11a03240aa6154813e45514aa31544⟩,
⟨2178,0x34dc0eb06002a0062011,4,0x7461b3c4b01346⟩,
⟨3072,0x69bc1fc0fc07c02000d0037,6,0x648154c10fa5520aa31544⟩,
⟨5453,0x32ec0c90490228112010,4,0x1a1233181b90f52⟩,
⟨2178,0xd3705001d60c00540200078011,9,0x5da0dfe0e5c44106cf12c04d109a3121b⟩,
⟨5477,0x35939d012585802300eb070032413c08904001fc0fa061,22,0x57901e10c1602fc26f04991a1c0e6866300132a9a3d482e295320b3e2cfca9a0e7526903d7c810827a⟩,
⟨5486,0x33a39760a003ac1920c004482000c203c,14,0x2ed03a30dfe1b386880395198c55347a90e751ebe408490d895d⟩,
⟨5492,0x1a6fce8e5d81d60c904902240e2041,13,0x71b01421b386880cc6002655347a90c2b1cea4ed0aae1546⟩,
⟨5493,0x67472ee0eb0648224082039,7,0x388836704970dfe1304a9a9343⟩,
⟨5498,0x34859d10a003ac18008003880f0070020,5,0x7310e9817402ed095d⟩,
⟨5499,0x34859d107581c4082031,3,0x1cc43bb074c⟩,
⟨5500,0x3757b2308083c418004101e00c004001f,10,0x9aa0cb5192016e446185e70bb432e89e7155c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨5501,0xd3784041e20c002080f006001f,17,0xc90261a230c5c587890b441474abe0cba0a10486caa615482a884f38aae1546⟩,
⟨5502,0x69bc1d607d03c8168092041,10,0x4b80a0a143630ac9a415482a8850dcaae1546⟩,
⟨1519,0x69bc2020fa07c83c4180058024810407801f,19,0x2938545082713ea16842f786060b44171465a8b8b26a84c3465d121b279c5044aae1546⟩,
⟨5503,0xd926b242c00e004001fc0fa06102c0124082011,6,0x5800af20c0c18141ca83c2⟩,
⟨5504,0x1b24d64e74049611804c0124082005,5,0x4cd026e1264a9a0b3f⟩,
⟨5505,0x69bb3a0140075830013c090044820008203c,23,0x130424c85da1a1a0edc44103720c5445788bc8cc61ea454c8a9a0f5f1cea23688f605200b3e1420810921b⟩,
⟨5506,0x37afa6ece803ac18009e044820008203c,24,0x3b817c405f84c4093218b46840d072b024f389c691ec0a1009e82cf8013198c3d48a9915341ebe408490d8e75⟩,
⟨5507,0x329000b,3,0x4c154005c⟩,
⟨5508,0x3755a6ece8092c1d60c804f0244112041,33,0xb0d01b81330ab9062d09321b2c6838d0822bc45e48f60013198c3d487af90212a6454d073a8b30167e4be4aac13562680551caa109f12a905530aaa9347⟩,
⟨5505,0x34dd9d0075832018009e044820008203c,40,0x2ae402843658d0d093203709c493b02794560431503722b0827c4aa41558166055309ab15552ab856088af117923d84d00aa39542268e4be459f8013198c3d487af9021243654c8a9a0e75⟩,
⟨5506,0x37ada6ece804041d60c80600278112041,56,0x261c311c59383c3078401dc9be93cb13e20c941db838d2a9018a81b90cb02a98561059913562aaa55709a01549183e30ac98e154a2a8e55089a3932e26484be459f80131ea43d7ca9915341cea241c3b887430ea6560465d115e22f22368290059f0a10408490d91ec⟩,
⟨1483,0x1a6ece804041d60c80600278112041,30,0x2e5862d0d96341c6840372071a4f38ac105a50ee21d0c3a9958111b414802cf915e22f247b02840cc61ea43d7c810921b2a6454d073a8cba⟩,
⟨5505,0x34dd9a20a003ac18009c0488224100041,25,0x7430dac1dc42ed05d00dfe18b03658d071a1045788bc8cc61ea43d7ca990e750aec236828c855e2042142090d91ec⟩,
⟨5505,0x1a6ecd105001d60c004e0224100041,24,0x932130468685da11040edc1c283722b0245788bc8cc61ea43d7ca990e750aec236828c855e2042142090d91ec⟩,
⟨5506,0xd7a69bb4819a2ca404a023011008703ac112049020807803a011,24,0x1381bfc3658d0d066a059024c81bc0386037003303b7070a45788bc91ec2a8e55089a38cc60028004c73a827a⟩,
⟨1483,0xd3767402020eb0640300112041,44,0x1b818b024c8d0706e456084f8954816605530aaa937d27124ec09ba155c27964f289e413ce2b02236828c855e0a6817202e591ec2a8e55089a3850825f22cfc0098cc61ea43d7c810921b2a6454d073a8cba⟩,
⟨5505,0x36459a208083ac1b40c80600168092041010007403200a,46,0x161806d164e32c014a130d26a617406478c4427984e54aae08a5161e4e2c9c41387271a2c3406e0c5a2a9013305980c672a9830acaa4954a2a8e55089a38cba0a32142006000131ea43d7c810921b2a6439d42bb04c1⟩,
⟨5505,0x34819a208083ac1b40c80600168092041010007403200a,32,0x18864c343e18b28192017680f500dc01bc4f389c6955c2aaa560402a115e22f24d20aa39542268e32e806000131ea43d7c810921b2a6439d42bb04c1⟩,
⟨5506,0xdd5edf42020f10758384190072036016807e03c01c0080032005,18,0x49608ba1206037c6390cb118a832d4987130d261e4d009a38cba271a50dca22155c⟩,
⟨5506,0x69bb3a01010758320180091020808003a019,73,0x14982a1237d88c28c0f1618315079884750ecc4d4c5260ac901da0f9013f80f901a2137859415820d961b583a68c430e861f0c3eb07710bb417402f89437279c4e689c6955c2aaa5550634954c2a9655204f8958109824d0099f133f268e4d20155915e22f24be459f8cc61974172c06000131ea43d7ca9915341cea15d846d05192042142090d91ec⟩,
⟨5508,0xdd5ebdb593a400fb04041f00f107583801be0c005802a414009904b022010e05d02080b804001d,21,0x769100a17c06ed0612196a3eb09aa8adf196215f02c18b8d22f24cb89a40cba0aec4f38aae0ff9⟩,
⟨5509,0x6eaf4801f607f03e01d60df06002f81600a9050026410e08002080f005c020,9,0x7691afa17c03090cb522f24cb89e7155c⟩,
⟨5508,0x6c8f5eda400fb04041f00eb070037c1900c0054828013e099044021c0e405d02080e004001d,35,0x2938496857b254822fc658908326aa561446809f12a90561062a1341268e486c6b795540ba024d42f887d618861f0c2ed13ce2ab855542bb0cba22f2457862c9340⟩,
⟨5510,0xdd5e9002020f907883ac1900c005f02c01520a004f824410e04101e00b8040006,11,0x17c03b48cb502fc4d5099c9179265c32e89e7155c⟩,
⟨5508,0x3647af6d3704041d60c8060027c138099048822010e04101c008003a005,45,0x130f2b085614ac30ebf0d960b00205950a29021b58036810e188637243a187c30fac1dc449a85da0ba017c48af11792a8e55089a38014197403002bb08da0a324084284121b23d834987818d6f27344f38aae1555⟩,
⟨5509,0xd2004041f20f2078836816e0a9050026412c092048822010e028,9,0x14731bc6525c79e8df61b004ce43648d9c⟩,
⟨5510,0x10107c83981900be05b82c015209f04c824410e006,4,0x267835f40bf0f03⟩,
⟨5511,0x4041f20e905f02dc14c0a004c8258110036,6,0xa3994a31bc6205c975933c⟩,
⟨5508,0x3647af6d3704041d60da064030013e09c04c8244110087020808003a005,34,0x79e8de31b022020ac389350bce1f0c62195851b3820783658c90105e1bfc4619584279c5570aaa915e22f24d007af8cba11b414648108508243647b07818d6f⟩,
⟨5512,0x69001f20f007583a01b40c0054827c132091044021c100072024810406c020,44,0xeb81cb85e607840f361e745000a1e2ab031109ab1427196855709e593c8279c179c3eb0df620f424d4a4b080828e4378c79e8d8126804d047af902124363c0c6b78c5a2a8e55089a388271b3820788af1179⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨5512,0x1a4008083e41d60da06002a413e099048822010e072024810406c020,43,0x1d703970bcc0f081e6c3ce8a001888509c65a155c27964f209e705e70fac41e849a88022b0e4bac99e0c0f2b1056146ce081e104e45788bc934026823d7c810921b19743c0c6b78c5a2a8e55089a38725⟩,
⟨5513,0x6ea42820fe07582000e205a01f00f007403701800b403a005,24,0x10802f1046a875c05a40b38036810e26484cb89a0954a27924f2ca1c13c82ab04d58aae13ce2680551caa11347⟩,
⟨5514,0x1ba9d64690039c0f0075830017e0b704f823810006802d01240820370100074014005,34,0x5428a8713f02b083ce8784052856243e18c44284e32d0aae13cb27904f382f8903320f424d4615915e22f24cfc94615472a844d1c28c90210a10486c2bb082f⟩,
⟨5510,0x1ba9d7a6b2348010107c83ac1d20da064030016e0a904f826412208804381680820370100074014005,57,0x8d5123832cc4338841243050e0a228cb4210642089e413ce15f249282ed125916c01f5875f95862b145204a9614d4297851bc67a0de319c44bac60791ec265c4d04aa39542002832e828c85080aec34984f89548268e3ff84178d9c2b0a1c946b78f031ebe408490d9340⟩,
⟨5510,0xdd4ebd3591a4008083e41d60da064030016e0a904f826412208804381680820370100074014005,54,0x46a8cb3123848604208b60210450e0a228cb41d7e49289e413ce112e4d988e20c7c0bb433d43eb10d61bec37bca4b148128e451bc6f18ce21e7a54b0a5e0d812b0c56146ce11ec265c4d009a08f5f197414648108508243615d86930f031ade3ff8392882f⟩,
⟨5513,0xdd485041fc0eb04001c40de05a01f00f00740370180074014005,7,0xa503c21589196830ac9e713c8⟩,
⟨5514,0x6c8b48026612585042020f907583680e205a024810407c0370100074014005,35,0x18142c18a0819602c9c9b413112b121e745000a1e0f8645788bc93412a9232e828c90210a1015d862d0c67284e4f2ca0793cc2ab04d58aae13ce2680551caa11347⟩,
⟨5514,0x3645a4013304041f20eb06d03000b404902080f806e02000e8040014005,31,0x2b54305807c0b0628205938cb019684c349a9935418885628a0793f82ab84f309e593c9279c17c4aa4921b197415d862d0c672a8e55089a3882f⟩,
⟨5515,0x1ba9d916bcc2020f907883680fc05a010007402800c,8,0x5864e685938ca819684c349a99354⟩,
⟨5516,0xdd4e9001fc0f0075830010007e02080f0070020,11,0x1f0c2ed0c44279c32d465a115e22f2551caa11347⟩,
⟨5517,0x37afb22133092c1d60e0040018409203c0100074018005,13,0xa8a0bfc29382bf80f9058050449cd13412a8e55089a380c0⟩,
⟨5510,0xd9169002020f907583681900c0054827c132091044021c0b40410100074014005,42,0x16713970f860b0c3b00c4419605570ac68b2726d04c44ac6158b00da04383a187710ef02104ac511b12b0c20bcac4115e22f2552490d8cba018015d81e68b3018b4319caa3954213e25520aa61347⟩,
⟨5512,0xc004001c409204101e00a4040005,6,0x9e593b10bb4049037706ff⟩,
⟨5512,0xdbf69001e00eb060020009204101e00a4040005,18,0x3a187710dac1740abc13ce276855c8aae0c48188845788bc95472a844d1c37f9588⟩,
⟨5514,0xdd5ec8b58e0fe07e038010006102c008003a005,8,0x15aa182c07d8583282232c465a955c⟩,
⟨5515,0x1a400758104062029,6,0x3a187710dac1b608af1179⟩,
⟨5510,0x3645a6e08083e41d60da064030013e099048822010e05a020808003a005,39,0x4ec49e595780bb4562cab9155826ac56285040b27261a4d4c9aa15880dfe1b2cac31549055645788bc8cba0aec236828c90210a10486c8f60c5918ce551caa1134013e25520aa61347⟩,
⟨5512,0x6c841f00c0040012408203c01800a4040005,10,0x10c0c8f276055709e513ce0bb4015808686ff⟩,
⟨5516,0xd9103e01d60c0040016809204101e00e0060020,27,0x2b205818aee17882c3045988a314342824aac0c8f26ac50ccaae13ca27904f382ed0c2b26484cb89a0154a18ce551caa11347⟩,
⟨5518,0x1a6ed2004041f00eb06402f813e09904a02481220880438104072028,22,0x6a286c9257a4988a3394f7101051c88df8dda26484cb87818d6f1ff2367040f082f0d9645788f61179⟩,
⟨5512,0xd9169bb48010107c03ac1b40c8060027c132091044021c0b404101e00c0040005,42,0x75f9259290a05e8a5194a2258420547d60fb22b1c24d42f393ce1b38557040f0c8f105e230cac60ff90d9656208af117923d85528aa395421ebe408490d8014197434987818d6f13e25520aa61347⟩,
⟨5518,0x69033a024b07c03ac1600a904e026412208803901c0082039,34,0x7528e7a19de5168a330d7f188e207862a082f118645788bc934026385528aa39542268e4cb89920d26198c3d487af95321cea3c0c2cf85140abc54d08108508⟩,
⟨5519,0x4480b005602a414009c04c824411c088,5,0xea51b9639e8a2d1466⟩,
⟨5506,0x34dd9d008083ac1900c004e0244082020,92,0x281e4f302ff85f1149e2938a670935150e4a9069b0ebf1d924af496b8da424c448c856f12c21bdc365c7d60fb10c7a40388d88dda1bc635fca7a14b3292a51c4ac7958e1ff2533ca6194810d963724ac587c30fac5620ac309f12a902cc0633954c2b0835bc78184992b0445788bc9324265c4cf899f93412518551caa1134716622cfc9a412f9002632e82e5857611b414648f60d26198c3d487af95321cea167c28a055e2a684084284121b⟩,
⟨5508,0x34dda4008083ac1b409c04c8258124091047022010e06002d0104062021,38,0x35109ff192050dc80613392ab83d286cb8c432aaa3eb07d8863d164c20786ed0de31afe5254a38958f1ff21b2c6e486162b161f0c3eb115e22f247b09a015472a844d1c65d0641⟩,
⟨5510,0x2020eb06d02c01520a004e026412c09204882381100870300168070037,27,0x1a884ff8c90286e4030975955c1e94365caaa8fac1f6218f45930dda1bc65254a38958f1b9245789a015472a844d1c65d0ff9⟩,
⟨5512,0x44a0eb06d02e014009904b02481100800300168070037,19,0x1a884ff8c90286e4030806955c1e9855547d6063d164c37686f194712680551caa11347⟩,
⟨5518,0xd91e9004cc19e07583001620a9050027c12c091047020008203c01b80c0018005,21,0xa4e0eb24a90168810e210632d43970ebf10821de049a8789279c557062195552682486c4178f1b⟩,
⟨5520,0x1bab0cf03841800a004f825811c08002080f006e030,9,0x1089196a3afc42089350f124f38aae082f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨5521,0x6d43645a4007583001620a904882000f207102d014009204101e00dc060005,24,0xeb82f1039709e10ef81e240a4879d0f364f349ee9427286c50d042f0a1c14124c90997154a2a8e55089a3882f⟩,
⟨5510,0x348010107583681900c005b02a414009f04e026412208804381800b404101e00c0018005,62,0x85d8f9319c433d496a0fac249446b8961108221083afc8b0904426224c4064795911400556062213562b20467ca8794bc28e051bc4f88cf41bc6552031e8b272a985638a5394832b103c6cac3082f103c46c48af117923d84cb89a013412a925528aa39542268e3d7c810921b197434986b78ff9⟩,
⟨5518,0x7181cc0e106f832018e09f,3,0x49288411084⟩,
⟨5521,0xd6407381d60de04701c40a2049,8,0x150a2a1c4fc0ac2267e4a30aa11347⟩,
⟨5513,0xdd4eb2039c19e0a083f81e00eb07083781800a004f825811c08002d01240820370180074014005,21,0x79d2b12564450f155818884d58ac813402a8e55089a385192042142090d8576126a3afca1393cb⟩,
⟨5513,0x6c881d60da064030016e0a9050027c138099048822010e08003001680820380180074014005,64,0x1514293854d0a681d4a1e745bf8dc314002878aac0f3718884d58413955c2b1232d083d142727964f383c489351d7e563878d958f28ce5164a4094f129a852f0a38947228e051bc4f88ce219e833dc62d15480c7a2c9c633954c22bc47b0997134026825524aa39542268e408490d85761a4c35bc7fc8d9c⟩,
⟨5512,0x11283ac1b40be05c02dc14c0a004c825812408804001800b4038,6,0x7d908151bb45620a509471⟩,
⟨5522,0x3300f206f836817c0b805b829814009904b0248110036,8,0x29483d3c40a8fac1f644b5c6ed0de3⟩,
⟨5522,0x8083c01d60df06d032017c0b7054829814009904b0248110036,10,0x931158729ea2020a39159226484cb89a00ff9⟩,
⟨5512,0x69002020eb06d03201800a9050027c138099048822010e06002d010407003000e8030014005,57,0xa980ce6274c50e8a8715f22f14aac89f1210642143ae02d1021c3164aa40cb50e5c2da45c68b280d14211042087782b2056486218f1b1d7e563ca419588126a1e249e7155c2aaa56248af1324265c4d009a415472a844d1c7af9021243632e86930d6f1ff23670ac30576⟩,
⟨5513,0x2dc1600ac05482801380990488238110087,2,0x6bf958f⟩,
⟨5523,0x22507903681700a6050026412c092047022010e006,7,0x3d307d612581bb4378c0bc9471⟩,
⟨5524,0x8083ac1b40d905b82a4140099049021c0f0060,9,0xd811e7a4bac648063d2680551caa11347⟩,
⟨5525,0xd9189984001fc08083f81e80f007583801aa0c806002f00c0030,27,0x2a283cc9290143a280094c955913e247d862c954824302da45c69324265c4d0099f13412690551caa11347243632e8aaa8c43⟩,
⟨5526,0x364626610e88003f81e00c806302020fe07c83c01d60de06d03601900c005b82a414a0a004e025812208e044021c0c0030,19,0x4a607528b7f1b863cdcaca8f4a238835a886790d6219845789a013411ebe408490d949f⟩,
⟨5525,0x1b2313308003f81e00c806302020fe07a03c01d60de06c03541900c005e028013809104702200c0030,9,0x12981d4a2dfc6e18f372b2a45789a0921b⟩,
⟨5527,0x4fc26612587803200fa07083781b00a00488238110060,6,0x5340b7f1b863cdc5271290⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<87 then (if page<43 then (if page<21 then (if page<10 then (if page<5 then (if page<2 then (if page<1 then 0x8000fc01f003d007800ec01c8033007000dc01b0035006800c80188030005e00b8016802c005600a80148028004e00980128024004600880108020003e007800e801c0036006800c8018002e005800a8014002600480088010001e0038006800c001600280048008000e00180028004000600080008000 else 0xfc01f003d807a00f201e003b807600ea01d0039807200e201c0037806e00da01b0035806a00d201a003380662b0c0194ac6806400c60188030806000be017802e805c00b6562002d005900b0015c02b005500a8014c029005100a0013c027004d0098012c02500490090011c02300450088010c0210041) else (if page<3 then 0x17e02f805e80bc017602e805c80b8016e02d805a80b4016602c005780ae015a02b005580aa015202a005380a6014a029005180a20142028004f809e013a027004d809a0132026004b8096012a0250049809201220240047808e011a0230045808a011202200438086010a01f4042008301040204040007f else (if page<4 then 0x1fc03f407e158a01f603e807c80f801ee03d807a00f301e403c407800ef01dc03b407600eb01d403a407400e701cc039407200e301c4038407000df01bc037406e00db0162036806c80d801ae035806a80d401a6034806880d0019e033806680cc0196032806480c8018e031806280c40186030806080c0 else 0x27804f809d8139027404e0ac00137026c04d409a0132114404c0097812e025a04b009581290250049c09301250248048c0910121023e047808e86090238046cabc011a0232046008b8116022a0450089811202220440087810e021a55dc086010b021404240840107020c041008181020202040005900ff))) else (if page<7 then (if page<6 then 0x2ee564c0bb017502e805cc0b9017102e005bc0b7016d02d805ac0b5016902d0059c0b3016502c8058c0b1016102c005780ae815c0446150808280f50074056c0a5157602b40564098815602aa05500a9815202a0053c20c01d6029c05340a6012a029605240a40147028c05140a20143028405040a0013f else 0x36c06d40da01b3036406c40d801af035c06b40d601ab035406a40d401a7034c06940d201a3034406840d0019f033c06740ce019b033406640cc0197032c06540ca0193032406440c8018f031c06340c6018b031406240c40187030c06140c20183030406040c0017f02fc05f46a1017c02f605e80bc8178) else (if page<8 then 0x3ec07d40fa01f303e407c40f801ef03dc07b4ab301ec03d607a80f481e803ce07980f281e403ae078c0f101e103c0077c0ef01dd03b8076c0ed01d903b007540ea01d303a407440e801cf039c07340e601cb039407240e401c7038c07140e201c3038407040e001bf037c06f40de01bb037406e40dc01b7 else (if page<9 then 0x46e08d811a8234046608c81188230045e08b8116822c045608a81148228044e0898112822404440884110021f043c087410e021b0434086410c0217042c085410a021304240844108020f041c0834106020b041408241040207040c081410202030404080410001ff03fc07f40fe01fb03f407e40fc01f7 else 0x4ec09d413a027304e409c4138026f04dc09b4136026b04d409a4134025c04ce0998132826404c60988130826004be097812e825b04b4096412c025704ac095412a025304a40944128024f049c0934126024b049409241240247048c0914122024304820908120023f047c08f411e1569047608e811c8238)))) else (if page<15 then (if page<12 then (if page<11 then 0x5660ac815882b0055e0ab8156958305580aac15502a905500a9c15302a505480a8c15102a105400a7c14f029d05380a6c14d029905300a5c14b029505280a4c149029105200a3c147028d05180a2c1450289051021c81438286050a0a101418280050409fcac0828104fc09f413e027b04f409e413c0277 else 0x5e60bc817882f005de0bb817682ec05d60ba817482e805ce0b9817282e405c60b8817082e005be0b7816e82dc05b60b6816c82d805ae0b5816a82d405a60b4816882d0059e0b3816682cc05960b2816482c8058e0b1816282c405860b0816082c005720ae015f82be057a0adc15e02bb05740ad815a82b4) else (if page<13 then 0x6660cc81988330065e0cb8196832c06560ca81948328064e0c98192832406460c881908320063e0c7818e831c06360c6818c8318062e0c5818a831406260c481888310061e0c38186830c06160c281848308060e0c18182830406060c08180830005fe0bf817e82fc05f60be817c82f805ee0bd817a82f4 else (if page<14 then 0x6e40dc41b8154d06de0db81b6836c06d60da81b4836806ce0d981b2836406c60d881b0836006be0d781ae835c06b60d681ac835806ae0d581aa835406a60d201a9035106a00d3c1a7034d06980d2c1a50349068e0d181a2834406860d081a08340067e0cf819e833c06760ce819c8338066e0cd819a8334 else 0x7640dcc1d883b0075e0eb81d683ac07560ea81d483a8074e0e981d283a407460e881d083a0073e0e781ce839c07360e681cc8398072e0e581ca839407260e481c88390071e0e381c6838c07160e281c48388070e0e181c2838407060e081c0838006fe0df81be837c06f60de81bc837806ee0dd81ba8374))) else (if page<18 then (if page<16 then 0x808100c201040108000ffc1ff03fd07f80fec1fd03f907f00fdc1fb03f507e80fcc1f903f107e00fbc1f703ed07d80fac1f5015807d20fa01f383e607ca0f901e703cd07980f2c1e503c907900f1c1e303c507880f0c1e103c107800efc1df03bd077855fc44103bb07740ee41dc03b7076c0ed41da03b3 else (if page<17 then 0x88c1114222044308841104220043f087c10f421e043b087410e421c0437086c10d421a0433086410c4218042f085c10b4216042b085410a42140427084c1094212042308441084210041f083c107420e041b0834106420b8416082a1050209841208221040207840d0818102c20504090810101c2030405 else 0x90a121024184820902120023f847e08fa11f023d847a08f211e023b847608ea11d0239847208e211c0237846e08da11b0235846a08d211a0233846608ca1190231846208c2118022f845e08ba117022d845a08b2116022b845608aa1150229845208a21140227844e089a1130225844a2ac211242240447)) else (if page<19 then 0x988130c26104c1079e130025f84be097a12f025d84ba097212e025b84b6096a12d025984b2096212c025784ae095a12b025584aa095212a025384a6094a129025184a20942128024f849e093a127024d849a0932126024b8496092a1250249849209221240247848e091a1230245848a091212202438486 else (if page<20 then 0xa02140027f84fe09fa13f027d84fa09f213e027b84f609ea13d027984f209e213c027784ee09da13b027584ea09d213a027384e609ca139027184e207a4138427003d109be137826e84dc09b6136826c84d809ae135826a84d409a6134826884d0099e133826684cc09960f4026504c90990131c26304c5 else 0xa8615042a0053f0a7c14f429e053b0a7414e429c05370a6c14d429a05330a6414c4298052f0a5c14b4296052b0a5414a429405270a4c149429205230a441484290051f0a3c147428e051b0a34146428c05170a2c145428a05130a241444288050f0a1a1430285850a0a12142028385060a0a14102818502))))) else (if page<32 then (if page<26 then (if page<23 then (if page<22 then 0xb0416042c0057f0afc15f42be057b0af415e42bc05770aec15d42ba05730ae415c42b8056f0adc15b42b6056b0ad415a42b405670acc15942b205630ac415842b0055f07a615782ae855c0ab615682ac85580aae15582aa85540aa615482a885500a9e15382a6854c0a9615282a485480a8e15182a28544 else 0xb7c16f42de05bb0b7416e42dc05b70b6c16d42f785b40b6616c81ea05b10b6016bc2d705ad0b5816ac2d505a90b5055f42d385a60b4a16902d185a20b4255f02d0059f0b3c16742ce059b0b3416642cc05970b2c16542ca05930b2416442c8058f0b1c16342c6058b0b1416242c405870b0c16142c20583) else (if page<24 then 0xbfa56082fd95600bf417e42fc05f70bec17d42fa157a0be617c82f885f00bdc17b42f605eb0bd417a42f405e70bcc17942f205e30bc417842f005df0bbc17742ee05db0bb456302ec85d80bae17582ea85d40ba617482e885d00b9e17382e685cc0b9417242e405c72ad817142e205c30b8417042e005bf else (if page<25 then 0xc8018fc31f063c0c7618e831c86380c6e18d831a86340c6618c831886300c5e18b8316862c0c5618a831486280c4e189831286240c46188831086200c3e187830e861c0c36186830c95840c30185c30b06150c281844308060f0c1c1834306060b0c14182030386060c0a181030186020c0218002ff85fe else 0xd0019fc33f067d0cf819ec33d06790cf019dc33b06750ce819cc33906710ce019bc337066d0cd819ac33506690cd0199c33306650cc8198c33106610cc0197c32f065d0cb8196c32d06590cb0195c32b06550ca8194c32906510ca0193c327064d0c98192c32506490c90191c32306450c88190c3210641))) else (if page<29 then (if page<27 then 0xd801afc35f06bd0d781aec35d15850d721ae035b86b60d6a1ad035986b20d621ac035786ae0d5a1ab035586aa0d521aa035386a60d4a1a9035186a10d401a7c34f069d0d381a6c34d06990d301a5c34b06950d281a4c34906910d201a3c347068d0d181a2c34506890d101a1c34306850d081a0c3410681 else (if page<28 then 0xdfe1bf837e86fc0df61be837c86f80dee1bd837a86f40de61bc837886f02b161bbc37706ed0dd81bac37506e90dd01b9c37306e50dc81b8c37106e10dc01b7c36f06dd0db81b6c36d06d90db01b5c36b06d50da81b4c36906d10da01b3c36706cd0d981b2c36506c90d901b1c36306c50d881b0c36106c1 else 0xe7a1cf039d873a0e721ce039b87360e6a1cd039987320e621cc0397872e0e5a1cb0395872a0e521ca039387260e4a1c9039187220e421c8038f871e0e3a1c7038d871a0e321c6038b87160e2a1c5038987120e221c40387870e0e1a1c30385870a0e1255c809e87080e0e1c1838287040e061c083808700)) else (if page<30 then 0xefa1df03bd877a0ef21de03bb87760eea1dd03b987720ee21dc03b7876e0eda1db03b5876a0ed21da03b387660eca1d903b187620ec21d803af875e0eba1d703ad875a0eb21d603ab87560eaa1d503a987520ea21d403a7874e0e9a1d303a5874a0e921d203a387460e8a1d103a187420e821d0039f873e else (if page<31 then 0xf741ee43dc07b70f6c1ed43da07b30f641ec43d807af0f5c1eb43d607ab0f541ea43d407a70f4c1e943d207a32b2a56583d107a10f401e7c3cf079d0f381e6c3cd07990f301e5c3cb07950f281e4c3c907910f201e3c3c7078d0f181e2c3c507890f101e1c3c315900f0a1e103c187820f021e003bf877e else 0xff21fe03fb87f60fea1fd03f987f20fe21fc03f787ee0fda1fb03f587ea0fd21fa03f387e60fca1f903f187e20fc21f803ef87de0fba1f703ed87da0fb21f603eb87d60faa1f503e987d20fa21f403e787ce0f9a1f303e587ca0f921f203e387c60f8a1f10abd87c30f841f043e007bf0f7c1ef43de07bb)))) else (if page<37 then (if page<34 then (if page<33 then 0x106820cc419083107aa20c0417882e105a20b0415882a0d4420a44140827104c20944120823104455884108820103e207840e881c1036206840c8818102e205840a8814102620484088810101e2038406880c1016202840488082b0e56484038806100a20104018802100220003ff87fe0ffa1ff03fd87fa else 0x10e021bc437086c10d621a8434886810ce2198432886410c62188430886010be0f5c1eb085e10ba217042d956d10b4487442c885810ae2158aaf885510a8214c429085110a0213c427084d1098212c42508491090211c42308451088210c4210841108020fc41f083d107820ec41d0839107020dc41b0835) else (if page<35 then 0x116222c045788ae115a22b045588aa2aba22a445408a7114c229445208a31142227c44f089d1138226c44d08991130225c44b08951128224c44908911120223c447088d1118222c44508891110221c4430885110821b44418881110021fc43f0c0010fa21f043d887a10f221e043b887610ea21d04398871 else (if page<36 then 0x11e023bc47708ed11d823ac47508e911d0239c47308e511c8238c47108e111c0237c46f08dd11b8236c46d08d911b0235c46b08d511a8234c46908d1119e233846688cc1196232846488c8118e231846291bf2aea231046188c21182230045f88be117a22f045d88ba117222e045b88b6116a22d045988b2 else 0x125e24b8496892c125624a84948928124e24984928924124624884908920123e247848e891c1236246848c8918122e245848a8914122624484888910121e2438486890c121624284848908120e2418482890412062408ab70901120023fc47f08fd11f823ec47d08f911f023dc47b08f511e823cc47908f1))) else (if page<40 then (if page<38 then 0x12d82e804b5896a12d225a04b389662afc25944b2096312c425844b0095f12bc25744ae095b12b425644ac095712ac25544aa095312a425444a8094f129c25344a6094b129425242fe0948128e25184a28944128625084a08940127e24f849e893c127624e849c8938126e24d849a8934126624c84988930 else (if page<39 then 0x135226a04d389a6134a26904d189a2134226804cf899e133a26704cd899a0b9626644cc0997132c26544ca0993024026484c889902ae855e44c7898e131a26304c5898a131226204c38986130a26104c18982130226004bf897e12fa25f04bd897a12f225e04bb097512e825cc4b9097112e025bc4b7096d else 0x7b2279c4f309e513c8278c4f109e113c0277c4ef09dd13b8276c4ed09d913b0275c4eb09d513a8274c4e909d113a0273c4e709cd1398272c4e509c91390271c4e309c507b027104e189c2138227004df89be137a26f04dd89ba137226e04db89b6136a26d04d989b2136226c04d789ae135a26b04d589aa)) else (if page<41 then 0x143e2340ab18a1e143a287050d8a1a1432286050b8a16142a28505098a12142228405078a0e141a28305058a0a141228205038a062ae228145020a031404280450009fe2b2227f4ab209fc13f627e84fc89f813ee27d84fa89f413e627c84f889f02ade14384f789ee13da27b04f589ea13d217184ff89e8 else (if page<42 then 0x14c0297c52f0a5d14b8296c52d0a5914b0295c52b0a5514a8294c5290a5114a0293c5270a4d1498292c5250a491490291c5228a44148629085208a40147e28f851e8a3c147628e851c8a38146e28d851a8a34146628c85188a30145e28b85168a2c145628a85148a28144e28985128a24144628885108a20 else 0x15402a7c54f0a9d15382a6c54d0a9915302a5c54b0a9515282a4c5490a9115202a3c5470a8d15182a2c5450a8915102a1c5430a8515082a0c5410a81150029fc53f0a7d14f829ec53c8a7814ee29d853a8a7414e629c85388a7014de29b85368a6c14d629a85230a6914d0299c5330a6514c8298c5310a61)))))) else (if page<65 then (if page<54 then (if page<48 then (if page<45 then (if page<44 then 0x15b02b5c56b0ad507c40f8456a0ad315a42b445680acf159c2b345660acb15942b245640ac7158c2b141f003df07bc0f741ee03db07b42b105618ac215822b0055f8abe157a2af055d8aba15722ae055b8ab515682acc5590ab115602abc5570aad15582aac5550aa915502a9c5530aa515482a8c5510aa1 else 0x16302c5c58b0b1516282c4c5890b1116202c3c5870b0d16182c2c5850b0916102c1c5830b0516082c0c5810b0116002bfc57f0afd15f82bec57d0af915f02bdc57b0af515e82bcc5790af115e02bbc5770aed15d82bac5750ae915d02b9c5730ae515c82b8c5710ae115c02b7c56f0add15b82b6c56d0ad9) else (if page<46 then 0x16ae2d585aa8b5416a62d485a88b50169e2d385a68b4c16962d285a48b48168e2d185a28b4416862d085a08b40167e2cf859e8b3c16762ce859c8b38166e2cd859a8b3416662cc85988b30165e2cb85968b2c165604cc5950b2916502c9c5930b2516482c8c5910b2116402c7c58f0b1d16382c6c58d0b19 else (if page<47 then 0x172a2e505c98b9217222e405c78b8e171a2e305c58b8a17122e205c38b86170a2e105c18b8217022e005bf8b7e16fa2df05bd8b7a16f22de031e8b7616ea2dd05b98b7216e22dc0acb8b6f16dc2db45b60b6b2b282da85b48b6816ce2d985b28b6416c62d885b08b6016be2d785ae8b5c16b62d685ac8b58 else 0x17a82f4c5e90bd117a02f3c5e70bcd17982f2c5e50bc917902f1c5e30bc517882f0c5e10bc117802efc5df0bbd17782eec5dd0bb917702edc5db0bb517682ecc5d90bb117602ebc5d70bad17582eac5d50ba917502e9c5d30ba517482e8c5d10ba1173c55cc5ce8b9c2aca2e6c5cd0b992ace2e605cb8b96))) else (if page<51 then (if page<49 then 0x182a30506098c12182230406078c0e181a30306058c0a181230206038c06180a30106018c0218022ffc5ff0bfd17f82fec5fd0bf917f02fdc5fb0bf517e82fcc5f90bf117e02fbc5f70bed17d82fac5f50be917d02f9c5f30be517c82f8c5f10be117c02f7c5ef0bdd17b82f6c5ed0bd917b02f5c5eb0bd5 else (if page<50 then 0x18a8314c6290c5118a0313c6270c4d1898312c6250c491890311c6230c451888310c6210c412abc310061f8c3e187a30f061d8c3a187230e061b8c36186a30d06198c32186230c06178c2e185a30b06158c2a185230a06138c26184a30906118c221842308060f8c1e183a307060d8c1a1832306060b8c16 else 0x192632486488c90191e32386468c8c191632286448c88190e32186428c84190632086408c8018fe55a863f0c7d18f831ec63d0c7918f031dc63b0c7518e831cc6390c7118e031bc6370c6d18d831ac6350c6918d0319c6330c6518c8318c6310c6118c0317c62f0c5d18b8316c62d0c5918b0315c62b0c55)) else (if page<52 then 0x19a633486688cd0199e33386668ccc199633286648cc8198e33186628cc4198633086608cc0197e32f865e8cbc197632e865c8cb8196e32d865a8cb4196632c86588cb0195e32b86568cac195632a86548ca8194e32986528ca4194632886508ca0193e327864e8c9c1936326864c8c98192e325864a8c94 else (if page<53 then 0x1a2434446880d0f1a1c34346860d0b1a1434246840d071a0c34146820d031a0434046800cff19fc33f467e0cfb19f433e467c0cf719ec33d467a0cf319e433c46780cef19dc33b46760ceb19d433a46740ce719cc33946720ce319c43384670158919be337866e8cdc19b6336866c8cd819ae335866a8cd4 else 0x1aa435446a80d4f1a9c35346a60d4b1a9435246a40d471a8c35146a20d431a82350069f8d3e1a7a34f069d8d3a1a7234e069b8d361a6a34d069995701a6434c46980d2f1a5c34b46960d2b1a5434a46940d271a4c34946920d231a4434846900d1f1a3c347468e0d1b1a34346468c0d171a2c345468a0d13)))) else (if page<59 then (if page<56 then (if page<55 then 0x1b2436446c80d8f1b1c36346c60d8b1b1436246c40d871b0c36146c20d831b0436046c00d7f1afc35f46be0d7b1af435e46bc0d771aec35d46ba0d731ae435c46b80d6f1adc35b46b60d6b1ad435a46b40d671acc35946b20d631ac435846b00d5f1abc35746ae0d5b1ab435646ac0d571aac35546aa0d53 else 0x1ba237406e78dce1b9a37306e58dca1b9237206e3958f1b8c37146e20dc31b8437046e00dbf1b7c36f46de0dbb1b7436e46dc0db71b6c36d46da0db31b6436c46d80daf1b5c36b46d60dab1b5436a46d40da71b4c36946d20da31b4436846d00d9f1b3c36746ce0d9b1b3436646cc0d971b2c36546ca0d93) else (if page<57 then 0x1c20383c7070e0d1c18382c7050e091c10381c7030e051c08380c7010e011c0037fc6ff0dfd1bf837ec6fd0df91bf037dcab40df61bea37d06f98df21be237c06f78dee1bda37b06f58dea1bd237a06f38de61bca37906f18de21bc237806ef8dde1bba37706ed8dda1bb237606eb8dd61baa37506e98dd2 else (if page<58 then 0x1c9c39347260e4b1c9439247240e471c8c39147220e431c8439047200e3f1c7c38f471e0e3b173e38e871c840e1c7038dc71b0e351c6838cc7190e311c6038bc7170e2d1c5838ac7150e291c50389c7130e251c48388c7110e211c40387c70f0e1d1c38386c70d0e191c30385c70b0e151c28384c7090e11 else 0x1d1a3a307458e8a1d123a207438e861d0a3a107418e8214f43a047400e7f1cfc39f473e0e7b1cf439e473c0e771cec39d473a0e731ce439c47380e6f1cdc39b47360e6b1cd439a47340e671ccc39947320e631cc439847300e5f1cbc397472e0e5b1cb4396472c0e571cac395472a0e531ca439447280e4f))) else (if page<62 then (if page<60 then 0x1d9a3b307658eca1d923b207638ec61d8a3b107618ec21d823b0075f8ebe1d7a3af075d8eba1d723ae075b8eb61d6a3ad07598eb21d623ac07578eae1d5a3ab07558eaa1d523aa07538ea61d4a3a907518ea21d423a8074f8e9e1d3a3a7074d8e9a1d323a6074b8e961d2a3a507498e921d223a407478e8e else (if page<61 then 0x1e183c2c7850f091e103c1c7830f051e083c0c7810f011e003bfc77f0efd1df83bec77d0ef91df025dc77b8ef61dea3bd07798ef21de23bc07778eee1dda3bb07758eea1dd23ba07738ee61dca3b907718ee21dc23b8076f8ede1dba3b7076d8eda1db23b6076b8ed61daa3b507698ed21da23b407678ece else 0x1e8e3d187a28b771eea3d107a188a002be3d087a08f401e7e3cf879e8f3c1e763ce83098f391e703cdc79b0f351e683ccc7990f311e603cbc7970f2d1e583cac7950f291e503c9c7930f251e483c8c7910f211e403c7c78f0f1d1e383c6c78d0f191e303c5c78b0f151e283c4c7890f111e203c3c7870f0d)) else (if page<63 then 0x1f0e3e187c28f841f063e087c08f801efe3df87be8f7c1ef63de87bc8f781eee3dd87ba0f731ee43dc47b80f6f1edc3db47b60f6b1ed43da47b40f671ecc3d947b20f631ec43d847b00f5f1ebc3d747ae0f5b1eb43d647ac0f571eac3d547aa0f531ea43d447a8156b1e9e3d387a68f4c1e963d287a48f48 else (if page<64 then 0x1f8a3f107e18fc21f823f007df8fbe1f7a3ef07dd8fba1f723ee07db8fb61f6a3ed07d98fb21f623ec07d78fae1f5a3eb07d58faa1f523ea07d38fa61f4a3e907d18fa21f423e807cf8f9e1f3a3e707cd8f9a1f323e607cb8f961f2a3e507c98f92258e3e440a88f901f1e3e387c68f8c1f163e287c48f88 else 0x200a40108019002200240007ff8ffe1ffa3ff07fd8ffa1ff23fe07fb8ff61fea3fd07f98ff21fe23fc07f78fee1fda3fb07f58fea1fd23fa07f38fe61fca3f907f18fe21fc23f807ef8fde1fba3f707ed8fda1fb23f607eb8fd61faa3f507e98fd21fa23f407e78fce1f9a3f307e58fca1f923f207e38fc6))))) else (if page<76 then (if page<70 then (if page<67 then (if page<66 then 0x208a411082190422082410081f903e207a40f081d903a207240e081b9036206a40d08199032206240c0817902e205a40b0815902a205240a08139026204a409081190222042408080f901e203a407080d901a2032406080b9016202a4050809901220224040807900e201a4030805900a201240208039006 else 0x2102420083f958e20fc41f483e107b20f441e483c107720ec41d483a107320e441c4838106f20dc41b4836106b20d441a4834106720cc4194832106320c44184830105f20bc417482e105b20b4416482c105702ae415882a83e320a8414c8291051156c4140827904e209a4130825904a209241208239046) else (if page<68 then 0x2182430085f90be217a42f085d90ba217242e085b90b6216a42d085990b2216242c085790ae215a42b085590aa215242a085390a6214a429085190a22142428084f909e213a427084d909a2132426084b9096212a4250849909221224240847908e211a4230845908a211242208439086210a42108419082 else (if page<69 then 0x2202440087f90fe21fa43f087d90fa21f243e087b90f621ea43d087990f221e243c087790ee21da43b087590ea21d243a087390e621ca439087190e221c2438086f90de21ba437086d90da21b2436086b90d621aa435086990d221a2434086790ce219a433086590ca2192432086390c6218a431086190c2 else 0x2282450089f913e227a44f089d913a227244e089b9136226a44d08999132226244c0897912e225a44b0895912a225244a08939126224a449089191222242448088f911e223a447088d911a2232446088b9116222a4450889911222224440887910e221a4430885910a221244208839106220a44108819102))) else (if page<73 then (if page<71 then 0x230246008bf917e22fa45f08bd917a22f245e08bb917622ea45d08b9917222e245c08b7916e22da45b08b5916a22d245a08b3916622ca45908b1916222c245808af915e22ba45708ad915a22b245608ab915622aa45508a9915222a245408a7914e229a45308a5914a229245208a39146228a45108a19142 else (if page<72 then 0x238447048e011be237a46f08dd91ba237246e08db91b6236a46d08d991b2236246c08d791ae235a46b08d591aa235246a08d391a6234a46908d191a2234246808cf919e233a46708cd919a233246608cb9196232a46508c99192232246408c7918e231a46308c5918a231246208c39186230a46108c19182 else 0x2404480490011ff23fc47f48fe11fb23f447e48fc11f723ec47d48fa11f323e447c48f811ef23dc47b48f611eb23d447a48f411e723cc47948f211e323c447848f011df23bc47748ee11db23b447648ec11d723ac47548ea11d323a447448e811cf239c47348e611cb239447248e411c7238c47148e211c3)) else (if page<74 then 0x248649089209240247e48f891e923c247648e891c9238246e48d891a9234246648c89189230245e48b8916922c245648a89149228244e48989129224244648889109220243e487890e121b2434486490c1217242c485490a121324244844908120f241c4834906120b241448249041207240c48149021203 else (if page<75 then 0x25064a08940928024fe49f893e927c24f649e893c927824ee49d893a927424e649c8938927024de49b8936926c24d649a8934926824ce4998932926424c64988930926024be497892e925c24b6496892c925824ae495892a925424a649489289250249e4938926924c249649289249248248e49189229244 else 0x25864b0896092c0257e4af895e92bc25764ae895c92b8256e4ad895a92b425664ac895892b0255e4ab895692ac25564aa895492a8254e4a9895292a425464a8895092a0253e4a7894e929c25364a6894c9298252e4a5894a929425264a489489290251e4a38946928c25164a289449288250e4a189429284)))) else (if page<81 then (if page<78 then (if page<77 then 0x26084c0c981130126004bfc97f12fd25f84bec97d12f925f04bdc97b12f525e84bcc97912f125e04bbc97712ed25d84bac97512e925d04b9c97312e525c84b8c97112e125c04b7c96f12dd25b84b6c96d12d925b04b5c96b12d525a84b4c96912d125a04b3c96712cd25984b2c96512c925904b1896292c4 else 0x26864d089a09340267e4cf899e933c26764ce899c9338266e4cd899a933426664cc89989330265e4cb8996932c26564ca89949328264e4c98992932426464c889909320263e4c7898e931c26364c6898c9318262e4c5898a931426264c489889310261e4c38986930c26164c289849308260e4c189828612) else (if page<79 then 0x27064e089c0938026fe4df89be937c26f64de89bc937826ee4dd89ba937426e64dc89b8937026de4db89b6936c26d64da89b4936826ce4d989b2936426c64d889b0936026be4d789ae935c26b64d689ac935826ae4d589aa935426a64d489a89350269e4d389a6934c26964d289a49348268e4d189a29344 else (if page<80 then 0x27864f089e093c0277e4ef89de93bc27764ee89dc93b8276e4ed89da93b427664ec89d893b0275e4eb89d693ac27564ea89d493a8274e4e989d293a427464e889d093a0273e4e789ce939c27364e689cc9398272e4e589ca939427264e489c89390271e4e389c6938c27164e289c49388270e4e189c29384 else 0x28065008a00940027fe4ff89fe93fc27f64fe89fc93f827ee4fd89fa93f427e64fc89f893f027de4fb89f693ec27d64fa89f493e827ce4f989f293e427c64f889f093e027be4f789ee93dc27b64f689ec93d827ae4f589ea93d427a64f489e893d0279e4f389e693cc27964f289e493c8278e4f189e293c4))) else (if page<84 then (if page<82 then 0x28865108a209440287e50f8a1e943c287650e8a1c9438286e50d8a1a9434286650c8a189430285e50b8a16942c285650a8a149428284e5098a12942428465088a109420283e5078a0e941c28365068a0c9418282e5058a0a941428265048a089410281e5038a06940c28165028a049408280e5018a029404 else (if page<83 then 0x29065208a40948028fe51f8a3e947c28f651e8a3c947828ee51d8a3a947428e651c8a38947028de51b8a36946c28d651a8a34946828ce5198a32946428c65188a30946028be5178a2e945c28b65168a2c945828ae5158a2a945428a65148a289450289e5138a26944c28965128a249448288e5118a229444 else 0x29865308a6094c0297e52f8a5e94bc297652e8a5c94b8296e52d8a5a94b4296652c8a5894b0295e52b8a5694ac295652a8a5494a8294e5298a5294a429465288a5094a0293e5278a4e949c29365268a4c9498292e5258a4a949429265248a489490291e5238a46948c29165228a449488290e5218a429484)) else (if page<85 then 0x2a065408a80950029fe53f8a7e94fc29f653e8a7c94f829ee53d8a7a94f429e653c8a7894f029de53b8a7694ec29d653a8a7494e829ce5398a7294e429c65388a7094e029be5378a6e94dc29b65368a6c94d829ae5358a6a94d429a65348a6894d0299e5338a6694cc29965328a6494c8298e5318a6294c4 else (if page<86 then 0x2a865508aa095402a7e54f8a9e953c2a7654e8a9c95382a6e54d8a9a95342a6654c8a9895302a5e54b8a96952c2a5654a8a9495282a4e5498a9295242a465488a9095202a3e5478a8e951c2a365468a8c95182a2e5458a8a95142a265448a8895102a1e5438a86950c2a165428a8495082a0e5418a829504 else 0x2ab8556caad15592ab0555caab15552aa8554caa915512aa0553caa7154c2a965528aa495482a8e5518aa29544))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 24, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<5528) : wantedMask i=outRhs i := by
  by_cases hh43 : i<2752
  · by_cases hh21 : i<1344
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
        · by_cases hh18 : i<1152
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
    · by_cases hh32 : i<2048
      · by_cases hh26 : i<1664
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
            · by_cases hh25 : i<1600
              · have h := outPg1536 ⟨i-1536,by omega⟩
                rw [show 1536+(i-1536)=i by omega] at h
                exact h
              · have h := outPg1600 ⟨i-1600,by omega⟩
                rw [show 1600+(i-1600)=i by omega] at h
                exact h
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
      · by_cases hh37 : i<2368
        · by_cases hh34 : i<2176
          · by_cases hh33 : i<2112
            · have h := outPg2048 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
            · have h := outPg2112 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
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
        · by_cases hh40 : i<2560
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
  · by_cases hh65 : i<4160
    · by_cases hh54 : i<3456
      · by_cases hh48 : i<3072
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
        · by_cases hh51 : i<3264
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
      · by_cases hh59 : i<3776
        · by_cases hh56 : i<3584
          · by_cases hh55 : i<3520
            · have h := outPg3456 ⟨i-3456,by omega⟩
              rw [show 3456+(i-3456)=i by omega] at h
              exact h
            · have h := outPg3520 ⟨i-3520,by omega⟩
              rw [show 3520+(i-3520)=i by omega] at h
              exact h
          · by_cases hh57 : i<3648
            · have h := outPg3584 ⟨i-3584,by omega⟩
              rw [show 3584+(i-3584)=i by omega] at h
              exact h
            · by_cases hh58 : i<3712
              · have h := outPg3648 ⟨i-3648,by omega⟩
                rw [show 3648+(i-3648)=i by omega] at h
                exact h
              · have h := outPg3712 ⟨i-3712,by omega⟩
                rw [show 3712+(i-3712)=i by omega] at h
                exact h
        · by_cases hh62 : i<3968
          · by_cases hh60 : i<3840
            · have h := outPg3776 ⟨i-3776,by omega⟩
              rw [show 3776+(i-3776)=i by omega] at h
              exact h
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
    · by_cases hh76 : i<4864
      · by_cases hh70 : i<4480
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
      · by_cases hh81 : i<5184
        · by_cases hh78 : i<4992
          · by_cases hh77 : i<4928
            · have h := outPg4864 ⟨i-4864,by omega⟩
              rw [show 4864+(i-4864)=i by omega] at h
              exact h
            · have h := outPg4928 ⟨i-4928,by omega⟩
              rw [show 4928+(i-4928)=i by omega] at h
              exact h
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
        · by_cases hh84 : i<5376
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<5469, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085) j)) : ∀ i<5528, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  exact U25CarryPilot.exactCore
