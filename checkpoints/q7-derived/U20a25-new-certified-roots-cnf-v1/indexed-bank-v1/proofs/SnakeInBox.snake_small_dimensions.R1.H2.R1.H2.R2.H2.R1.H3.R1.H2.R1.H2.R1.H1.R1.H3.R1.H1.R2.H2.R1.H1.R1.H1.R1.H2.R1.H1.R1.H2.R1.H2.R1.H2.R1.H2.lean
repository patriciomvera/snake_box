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
    let pair : Nat × Nat := if page<87 then (if page<43 then (if page<21 then (if page<10 then (if page<5 then (if page<2 then (if page<1 then (0x318a018040200404318a0180411f1818060230dd59304f0908030d02160a02070802022a0a09030909032eab028b30027e4f0908100904019d0c40030d0315070201c020180304161c1c05050e0407080302b301c02019040402b1397601043c090106110a0201e01807030e050203c4041c1904032ed802b237493b3409010b0c0a0230e002cb20510f072907033782082913040332d00c2f20204020210f090332dc01c0160a10010e070301af220711020110070403c520020518031d070c05031b02a201d920010f040b080332dc01cf0220040a09070203cd08180808080408080214111c030c05045b33a10401a4040c030306090236ee04350321050336f22d0803041d06032f8d02b449082f2908101409032ed802a148496f09010211090302bd33d2205b39050401af260a0c1a05042d33cf01800e140d2507053793010603d5010603d1010603cd010603c9010603c5010603c0010610080705201008070301b333990f1119074f312107080b0433fa0c250702080c04010603050c0403120b050b0305040309010205020031be018602010183010101e0100807040201f008040341050104b43284380c0228060103ad010503a9010503a038040321050131cc201805057a0414080101952b3906180d06011001d0010f0c010209040c0a0101c020100f040201c0201c030905011001d70a0e10080706080101c02010080705060132c201023698018c02020185010204010201c02018070302040700,547) else (0x378a042510030c060101a9107061020d0f090335100b0c01071c0d0709031f0a080136ef01083801a80208349910102510080729080401c020100304019f2127090f050333c4360c251d050608042511070504030c09030425040c030309070133e5040801c80402380102202002021801023001031010020208010233d21c030c0d1c018f070333e5091728030185060333e50642030e7706033c01031c01030c0408030132bf161112080a0d09010303080901270619050c24140203db2fb103a310542018070201b531bc1b02e00b601f180d1c03110c0203bc08111404070d070234af01f807033d0451070330a402e1018021120e1508080204b5328a431d14040f070332dc507f071a050630fa01b60804360705040106080b03260a09081505040c080703120305070801060101318c7c043718082512080232bf1611120817090103030809012706190908131102051601061ad20202061ad102023c01022ed903b308670403202002021c0102300103101002020c01023801031801030808020204040201339e4029010f0f060301cf140d0305018732ff01e0030701a708020e020806042d33d901e003071b028301ce1210010707410902328604083404173907023192740c2f181928070236d70324042825060230ff01f00708063b582008043485120807110f060304872f8603b240280721070201af143c031e03050700,517)) else (if page<3 then (0x410020133cd0411076e08100202420a0233f20c0a080302020807350a0201852f34bd0265020c35010301230c0236da0107038c180206039b142904061e060201b35d33d5020a0204260c022c01021d1f030205061d1402019c0b08042a05075b33ae1b027c0f10230204010902180e020f0385070f121c04010509150b0204b531eb1f241c1c0401170c0a0230b503953302030520030f09012f30871b028301804e121001460a0201a708020707020f070301e0100b030401e001100a0438060201d709100f0533060231863b0410018c050333d43003040c1406032d01f92fd601b0301c0606780b0a030199070f0918050433ef0f07120f083007022f8502b301804020050332b102b121780e0802100f11270b0231b8372020690126070236da0c35030436e605300f1c050201c027020431c61b213807180818080302ea6018072612060302a301af1237040401c130070718050201f008070315050201c30419100403600197080c04320f070333b62f09172803462007090f0b02318a7b085d0118060332dc01af180f0a110603318a0180600117010e070232d05c643e0d050233af01fc0d375b20060401c01b0204019f300c24040337241b0a0e0c06031008070520070603348601893a031a1c03070332d001db1012040401e101061c0e1b01020c060204b52ebc1c03a90188050302eb308503bf67040435aa08385030050401c01728030332c202e901bd0226050302a72801980f040602a728019f083005230703180d04081d0b0603318a01e11806040301e535b1020533b10280240304338d03d8380319010408080271018007071206060201872d02a52d32a8045c35030c050b00,619) else (if page<4 then (0x318a0180370a1f18011a080133d16116380402318a0180410e0824060201895b33c9021c601f0938090336da250335040301bb140c21040301bb14111c040332a55940241b091803080232e14e01fc0242018103011701020b0202a101ed0f0d020118070103953804061203031508010189018734c8020606171108033001cf12120c30060201e0130c032d0502160a08781f050332d37128072105043384502047091728070201f92f8503ea0921050301e302a42f8502d80192200a1e080233ac303817141406022f8502b301b7092f05032d33fb01b73018050333ac095d1903020211080302eb33ab0a43330a050908032d33fb01b345040401c137020436a05f210707050332c401e70a08040401f1070106040371412317040401c126140410050232d5504f1f01390603019f3029030302d001072d02a5318a01cf0821060301c001200304018e320f1217050336de24190a12050302ff30f9310197380504018e32200f040432f004b7020504a80f0709070502019901020b3601030109020d0b0301c02117030404b532ae380505120106080201b55b01f72f8502eb018a39070304872f8503ea0c38050336fb0417030436f60c14030402d2318a2501aa082406032d3488713e2e020208070c0a0330a1028b30027e4f210304140a012f9002f8041f14240f1a1309010601900a060107010612210a02318a01801f221622090702328a5d030117010207080201db100e01020304070201c00f111f0311060101b11ac6020201b31ac50202328804018303024001023001020810050300,579) else (0x31e5123c05570502318a1f0e12413720070231865b20083d1b060202a72ed802d10e0b0a020c2f410a03318a0180083817050232b20608380801020c08025b01f92f8502b301804f06032f8502b3018040040431b87710390f083c070132d458062208381e35080131ef4041250333060131b87a060859050201f92f8503b3370921060231b87a0640170a32070136da0c090324090603038c0c090329050436f210020510038c1c09031904062d090101f730cf01801031372b070132f003e707181805032d5b2d32d357204039080433e701f00f0a373c0f0d0f090301e30d080720050232f003a641071424060301b728020414040b0d0818060201b530a502f16011012f070331b87a064017090f070201c11e020401ef010801bd2001b60812080712080334e56b0708190f080a0e0902338d03ca0f0a0e29060330a403e10207070a0719080301c01f0811072406012d33f901df120e050301af1138030430fc0190084f11050430fc01900858040501c03008070321060101b11ab6020201b31ab502024001022d33a901f807213306022d33d901f0080724060220010232a96e0c09040208010204200201038c090309031c2507020c038408020b02151e13090236da28020636fa081904060e1f07013191792618110504318a0180400f082106022d01f931866f1c042c251c09024330df7a064021060331850185241802021c0401170a0230a102bb01802f04052f853f02fc26091819100802318a018040200f0503600e080903060807120e090b02328a0e1808060c17110705041b0c01318a0180370a1621011a050900,593)))) else (if page<7 then (if page<6 then (0x2d7201008040402b3182212060703040409040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f008060141050101c0300807040230030606040201c0300e030301c038020401f008060121050131f5150f111509016918090132ac2a56402a15090810090a0201c0201807040201c0201e030301c038020401e018060111050102d75028060105040612100a011001d0100e010504060a090101c020100f040201c0201e030301c030020401e0100e01090501042c040802051d04080101c0201008070306013796020f0705040502050c0a0230b630024e304f0504081002120402060f0035bf010402e001041201030a083c01980401123c0203123a020501930501123c05187b05012f01b530a302a337062a1038740a0101e132f6040b0f23180712166c0b01018701e132f6106c0c0b610801123c05385b0501018631ac01a8480f061a40300703520c0101b3018733bd145324500701018933a31812025a180408490a0136de080c030336da150318040236e3130903084806012d2d2e2d3284141101f807030c1217780e0202e0123c030302e012033954050236da0c0c030336e30305071c050233a34c030c1018060231d802da062a2404410f0802028e33bc0408550f15010b07440b0101e0100807040301d709100b04034107011010020218010308040c04090503080802021c01030c0103040440030136e308040321050203a4180403113f050700,540) else (0x1e01030e0103060240030132c56801fe060c01860130050207220c0120010230100202380103080802023e01030e0103060220030101c0380705090a1807015b33e76001271d03010e090102160d0102b201c30c111f05020180780705091006021001e10707090706020601da030319020412080130010220200202100102380103180802023e01031e0103060210030101bd12020601c30c111e01090f070101c02018030401e10e0907050d0601082f018029081106070331e6094e3222220408080201e1170705030a0601380102180102300103101002020801023e01031e01030e020803010401013e01021e0102300103101002020e010238010318010308080202060202012f33fb42027c30080721090236d1010703930107038b01070387010702ff402010080601070800021e0a07070709010e0a0a0202d219200704130603019b01ad02082908080806080a0302eb010702e7010702e3010702df010702da20100806010181060800,367)) else (if page<8 then (0x1c0201807040301d72404030e050101c11e1907140d060131b80180370c1d2406022f339177330214300f0a1f1f120e150e02318a01804020180503329302ad48086007090c08022ed802b2018038280504318a01804020190503318a0180570a180b06020381318a2d0b1f0a1f27100908300104070f022f33a5353248050331b841401046050401b718082804031e625f19070519070310570a4f270a0e050b090334a9780a021c172107042d33af01bb25040501c020020501c11f180304018a45181e0513060536d608490705050543380510030407070301b70a3803044601ed01a61129050502b301c0020602cf040806105a1006020e0220190d04517f050c100106070301d90719040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c060101e001180605050301d7190f03023306022d31d301b81f09100f3a08670a036001970809073206046001900f091f1a0f0f080202d030e61f101001a110030c090a0101e019040205050707010a290609060516070201c02010030401c00f18090f0306070130e60180402010050303d730dd2702065a1e0809340d140c023487320631070185060433f701c31d251008060201b828100f3a08670704019f28082104042d31fd018e11411e010925410a0501c020020501c11f10030432ac3050018404090f0f0803080e0a0711050401c10629010e05030a764019120f050a05090201c0201f030401c030020501e0100f0302040601318a0180053b200117160802018e322117070503018e32201801060f0208090010100202180840070400,593) else (if page<9 then (0x1e0100f030401e018020501f0080703023c060132d32603486739060102e931c3113f78050233ef0f020734b96a0e010712060536d70f0a0f080719280801348701bf02080720060201e1170106051b060201af1435030335ed571a111028060302a301c0012f08050301952b310707050202339f38018a2e0b060332ff01b808030421060101c0300807031e0601329702a8040201972006027131e601832718050301b1102f030435ad7e12070920060535ad7e1909150b060f080301af12300e04030e724f29070509070301c027020501c126020533df01dd0206348301b90206348f01ad020601a7080623040501af300206348f01b011070811060401c001060f03020430050501c12f0205348701b52c030534a83501aa110405180703020c0806042e34fd061e5a180e051e07070b0301e70a080605050201c0300f030401c038020501f0080703021c0601338e610f070918190f190901318a0180370c14210602318a7b083d2018060235ab021c29371807060b1401040e0d04192603020c050502eb33b5373f0a050632db01913f030707070504180a01318a01800d3339050234880180570a180502348801804f200901170701328a183f0a07110603318a0180600117010215080134a6019d1a3a0e050334a6019d1a3a070710070232f004aa0d070907060235f6562a2a18050332d401853b38040402b301c02018040431a702b301cf20090106110801338d03944f1e120e13070201b22c03010e050e0e080900,553) else (0x2001035919fa02045b19f91e023e050120043c030134ef71370301048220020238010320085810040331bc02fd29283f1906040608200b011e1ab802031e1ab7020340010308021e03010804020202021c030101cb2fa1018801b60832010701970902103002022020020204a2010320100202380103180810030140010308020e030136cc4d1f0203040d07014004020202020c0301420103083802022020020204a201032018020230010310100202018d333f03033001031008080301400103200103211ab20204231ab11e0206050120100e01077d0602400103200402020202040301308a01e0180d6a05034a0104201f02022e30ce019005035116031c090231e84702043001036a0104610104100f02024a3802037a08070109050061480c0305073507420f0f410c0101e0100807040301bd01d60107120906033e0901767a19030533fe0712030501e010020501e10f0807040301e0100906053c080700,354))))) else (if page<15 then (if page<12 then (if page<11 then (0x3a03d4020802b101dd021a0201090305090101c020100f040301e00709070803020c080034e10101019d33c6020133b0010132bd01017132c30c01a3040133b40c0201a1040133dc0102038b018702010180010160010140010130010124010136b84423030122010133c601801d030110010101fc030909040101c020100f060501040101020b020001cb30f7010b091102013c1f0437370d01032119040f24060103af010503aa010503a7010503a20105039f0105039b0105300c0222203006040385012120040c0222080136ef1008071108060336a0241a142e05043e5722281205040e2807050c2c04252b01290707071f0f0104b5328a052209100f111809022f01cb318a1f1808465c0803318a4f36020831210703318a0180053218120603318a0180053b0f110117160901318a0180053b0f2a0602594016290702081001150a0131a237400e1a184314080101952b01370710060232f003d463030536c42b380709050301c03305070402018e32210e090106070201e233cd11018a0719060435af72290917240603019e31a1161112086611082103040f0d01318a0180053b0f11180c0a090101f008070302130602318a0180053b380c03070801318a770e5c0e0a0f060a0900339a0711032d1015018a08010180010110100202180103080840090400,490) else (0x32880a02065d0c06070240010320010304020e0301400802020206080301043c020220200202201c020230010310100202300103100c04030101c020100c0305014001032001031002020d0400018060100c03033e07012d32cf0180610f18060233d1611b0c0402027e6010020d0603018060100c03050301fe01eb060c020906022d32cf7b08382522070332d16b10086d120603018060100f04040180601c030502b301f0020601807002065101801f030601e0100c03030638070134b00f15036410080102040517210d0130e3039d2b070a020a0702038c0c41030436eb010603ad010603a8010603a5010603a00106039d01060398300c030918060133af02a0071504403b0908030904140d01348401bb0b15210311070101c0201c03030e0601048931e1045c41050331b47e02611b0c06025b651b101405032d358d5b045c0505019f1c41030401c13b020401c11a21030401c020020501cf1c02181c050401eb021804140403070301e11b020532d07477110102060302fb5e020702ae01aa1c0218021a0201090a0201c0201f030401fc0303060402048731e304253741080408090135cb0c080a0e0513070233ad323707170b154e040106080c0202ae01817e0903050c0700,460)) else (if page<13 then (0x2020020208180202201010030140010320010302040c0301200802020404080301202002022d31fd019f411e0109670803201e02021010020230010332ac01c03f0a07110603100103020e020f040030ff01f00f0504384c0614090233a16a060e060502018060100e01053c070130b71b01fd542c5d0310180902018060100e010906020180600d120404018060100f04040180601e0305018070020601e0100e01050438070136e60a290f061b060136e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a19071712080160673701111027070460673701111f18070435ad4737120d23060501c7081107170111070101c0201e01050c060101c0201e010905022f864503c7041a010306080201c03e020501e01e01050408060101c00f14100c050230b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e030120083803012f8502b3018040202b060133b1040c04080601290f0a5a0b024001021001020420020102a432a3020208180201318a6120105e09130701103002022010100d0400,418) else (if page<14 then (0x31e601022f31b702018004012f851a02c739081f7a070131ad3708017905012ed2181b516a018f202011280a022f8501bb01af141d100603318a1c03110c03090418780a012eea1b01bb0196193128017709012eea0198340a01960c0d110303100a2927140f0201e0100f03023c060101e01f020501f00f03020438060134c4500a26262a060131907f20211f200a0720090101c0300f03021c060130e901d501b7070929060908190a01019e2f85038a10018905023381107613040201c0300f0303020a02290a0906023381100183030401c03f020501f00f030204180601328f200183030230a20390030710041559060a0e0b0131e1010431c320200185040231f9200183030301c0201f03020c06011731c2202066200b07012eef02ea40090180050232810e7b030202a52dfe03a2200403318020170971050230a302f32f090c0e6e070201c0201f0306050220200185030331b11041030531b1210f051c156f070301c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010160200202700103101002027e01031e01030e024003010180010320010310043c03010180010320010310010302080202040438030140010210010202200201081802011030100f0400,470) else (0x32914f02047032d63737040334ab0104019d339007092005014330b70180403f0a071f080140010310021e03011b01db767a0f05043b080240010310041c03012f8502b36120105e060230861b02d8018230180602028a60601f26120602348d01033392027b0303400103100103019d3397020408783e0908050233d701e52d07070502020602020404020233f8482a0186040433f801ee0307040318070136f018110e010915070132ef010331d9023b400402103002022f85048a020330b801c03f0355050320200202200103101010030133c42807122603020517090230b61801a83f0a0806090f090132e002cd02027a07180939090232dc7d32180f0a06030180403f0a071106020180403f1210050240010320020e030103db2f8502af5b045c44070201c00f3003061b06020180403f090b100602348f69671d0705024001032004020232ce020189371e07061101020c0b012f8602ac7d043c1236070201e00718032d050232ac0180403f0502210702018d33170a1e05022f8504aa02034001032008020232d401853b39040335e6030704030a0603020602020e571b172a1a06030401030201914d030a12020408090101bd12111e0109060236cc4d031c0207050701018d332018070503110800,468)))) else (if page<18 then (if page<16 then (0x3a00106039c0106039901060395010603903802050703021c040607050307121c04060e090236960a3e050c270a0e0803070801101d0a09070302eb308503f30c2711070510090132ac245c5f081a070107100a024c3303020202020608040c3303020406020c040c0a012ed802b201803f102a0602318a018708022f21180b0801038c0441060e07060236fc1d03030533a40287018c1c021602010912030b0233af01fc020a14247e031b0102090c0136e339031409070601601f0302041724070301c01b21030401c0201c0303060601018d2a183004022d31c2018d6001980708074a090301e32d34c70711480603019f22201707050232b84b2b170220072817220a03402817050518060301c021020535ab473707071a1a07170106050c01318a0180370a1f180a070201be1d021c010207070201c0201807030214070034843b040201ca0501018001011b02d10189200402101040030120010310023e03012001031004020202023c03015b01f730f00180600102250f09021b03d12903032001031008020202060202040438030132f91b3708213037070101ff060a20040231860553281817060232c51b02ce7c10201007025b32e901806001021c090f08300b0132ae552b1828442b070133c401032e338006127705023392023b400402202002023392026b0303339867020333b54a02033010020233b2126e0920110600,517) else (if page<17 then (0x18040380601051c070132f11b03d21230070713080132b6018078030312060201804137030401a907030e2a0706030180403806040401c03b0301110502018040380704040180403e0305018078020601c0380601050c10070136f0290601050207050e090101a320020532e102c901881e040501c1021d1e040361241d02011b060336fc010801be0108241d0201091201090801038e2316020109120102070a0101c0201e010504060134c612640a230e10070260019807120f38060332d42501b22107050201c02018030403018e301d1f0204031608000180010131b81a1603071007080a720a016001010801020440020128010124010135ad7e0711312206011e010110010103e01637090401380802010402060301308601e01c157205023c0102380802020404020140020203014201b607122907210115090001872d0187019e2d5b2fce01af490722730c0136e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007011206050711032d07013585064d2d3c0424070136e4010534d437020432fc7d0334040407061b1c0414060203953802020212060201872d34e248030203300f090336e3010603a53804060e10140700,458) else (0x2eea01ce7c442030012c1a290a012f85028b43250b370c02083f030608180e0130a303a3170861050203903807030e1006013288010431db047c0302308601052fdb01fc156f040201c0201f0302040601329f035d20040231d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f0010201b201cf29071111600701200102080102024002011030020104a82802012d32cf01f8071110202108014331d9066104024040020278010338082003010180010340010308041c030104c0010201c03807019004020180010340010308100202040c1003012f8501eb01e01f0908032d08022e2ed7028b01c03f090810090901200103081808030130a102d82a281009600c05090140010320010302040403012d31aa02d423180601500803201e02023808020201c03e01050c0187060338010318010302060217040036e1010603a20106039f0106039a01060397010603920106038f1806011130060102d332882710062a230622090136a136072101190707020180350b350406060236f00906011c030121080135901b7e070708120705019907120f1a0706034001883601051c1e060418600601051c161000,437))) else (if page<19 then (0x33ae06126f040203b2524103024001020820020133ae21060c026418070434b3770e19194107110e230a022d01b733c60f0c02234820180302050d02021e020134a21709200180101807013298710b052057060201c31c20030e1706015001a807120f0f20070201872d31bc03a6483818070210010201952c28120410060133ac019f020232ef01032f8503ea400302083802022f85048a02032eef03bb4f0303202002022018080301348859104e21200602318a018d330f080a17070202be2e32cb437a160707016001980703152a060332d4254a680a180602018040350a0513060232d401851a18380a0602081801c0030340010320020603010a08781f23050201b334c41f201b261f071c050a012f34b4320520041b070240010320040202358f022e200a170603029034b432230303060909030a0201c021180204050101bd120e0a1701050119090030a201a21001c0012e01910701338801b71811180301850701328a010231e101022d31df02022eef02f04303022eef03902303022eac03ad0204018005012ed702f4407f04012f8501b301c01709220579080133a5200e127105012ed701b3019f22371806022f8501b301c01709220e700801308a01c020180316060231b0180202021c18030c0a6f0b012eef03b33d43040101e0180703023c060101e0180711040201e01f020501f80703020c3006012ffa1001c0171803100f460902308a7c4420180a0f2b1b29180b00,537) else (if page<20 then (0x3920106038f0106038b1c02011130060136dd0106039f0106039a01060396010603920106038f0106038b3c02052f35830672031c061d020109180c012cd6067a06040101bd0a020601c007160a170105070102831e1e031b03031a0800018001012f2f2d33e10264070807510a012d32cf01f80711014e070101fb0411074805012e2d33e701870402028e2f32f5306f05025a3385014050050230f501ff061337232d070234f901032d34ce020334817a2003022d34e602033481019202032d32ab01f803544806032f34b43203031808020235b2050199030332d451020434c6126e03035d33e7671f0403038c0718030335bf01045b34e80204358f3207030334b113370346060140080120010308023e030101ff030e13040220010308043c03010233cf019e0105050233cf060e0401860103023b090101f8010612040301f807030f1e0502359901032d34ee02032f34b43a03032001030801035b34ef02045b34ed020434c2060180030403931801100402020e0202040c30030134b80a087804030a0851271f28060132f9033047201b25070132ac01b0103f03020221190900,421) else (0x31f920087b040231d9401003033299080873040231d03f0505071a060a6809022eac03e0020302f0704d03023e02b13c021f023e030914021c0c0003af01020102040e101b250702202002023c01031c0402023e01031e010302020180030120010201fe010908130502040102024002010180601f06030835070110300201338f6007050c0c0402060c290b0101f731b724015b25060101fc0309191f21060140010201fc03091821050240010331f81a2503050a2c200802042002010818020131df403a20200606014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02040301018040201c030501403e020220200202600103201e02023285432d020f05023c01031c0402027c01033c01031c020203012d01ca31dc610403018040201e0402018931bc206f1005024331dc020431df407d03030180403c0303018060020401c0201c02011b060004b1010101c0201c03040201c0201e030301c03c02010181050136dd0106039e0106039b1c020111301a0700,385)))))) else (if page<32 then (if page<26 then (if page<23 then (if page<22 then (0x3f0010220010304023e03015b34e6040739050134af01ff12160402200103040838030120010304100202020e020208083003014001020420020136d703221d031e060135bb0704282a1a3b070802018633ac28083820011a080135af135658040335ab040b03073011132e04260a140d0101c01f20030608060206050c07200a071308011010020101cf102003060f0c0701202004030133b301f807030e0829371f033e0b022f02a5328a05161c2918080201b501b633d4053209200117090234885828086c0403070104ac010201c03f1468040233c20180550b1f09083108026003031903061a031c0902038d02420418050236d7251d0e040301c03f0306081106024001032002020233af01fc024232113b0201030105090901021d11003286010231dd01022d31db0180030131a21827031503060105040203750d0130861001a12f1c060604740901308601e01c06010d060231a24206081006060870090131a23f0306081001050402040a6a0d0101e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060101f731b70180240401319c1b0180061e050131b60401830303039d0106039801060394010603900106038d010603883c03030e10060131b7186806120c06011a0109090c050601328f01044331b62001830402309001c0013e0908100182021c0a00,507) else (0x2100202040c0202080830030135ad01930a20220501318a02880206010f5507033e0220030132e102cc01850e2d05022d31ab727e0f090731012f01090f290e0234e8437e0a080d060332e102c901880e0a231f070132ee07010831680f08051d0a0135f7661f1a0605020204020235b2024037031c23031c0901011a020b1a1b060101ff0608221805024001030208020234e8437e0f040635ab027c040b0a0623080335ad01840c171907060201ff0216062604060236d70102162b01030118090101091b1d020109130801018934a4021c4d2e2a0a12090132ee10317f050c060201c31c200a0711060140010302100202080810030131d902cc146a07211a150a090120200203010180601f090906290702018834a210317f050c0703019d3191018040480810011f090032b20102328701021732850180030130b201c01d0a1706047808012fb3029f1e2207170d750801338201be054a73050130b201bd0624210870070130b201bd0624170613070230b201c3242604032f861902b1490710040b080330b201c31d28050a06022f8601a101f20710040b09080330c001cf111f0504016908012f02bb432eac02eb018006022f02bb2eef02eb255b42070101e01e01050438060101e01f020501fe0105040830060102e9019e2ee903bf070e322320090101c03e01050418060101c03e01050c050201c03f020501fe01050408101e07000180010102bb01f830f603040e0f02053604021b610e0133af01fc0d375b05032d33ad01fc0c0344060433af01fc0c0f384c06031c04401d0400,578)) else (if page<24 then (0x180601f0c0804290701019e31cf162308240b50080235901d019b030204080f2109010180400b34031e060131aa0e4e0405181a05031d0a0235ec10102638051c070131b2018d020826061d03080235f760031c060b12070401b55b33e7600324100b02011b0b0132ac01c708300302021a080135f7630c1009031403060902713191552b400f060432ac018047083505032f02a532860405161c2508030180403f030204180701018040013e0505060202bf338b21101109050917350a0433b301ff2121361030050401170b011c01806309031005041c09031c0180630c100903190b090235f7630c10061d02010a0902019d2f3286040503173b0706110b0130e701a52024291320401f09080f110d020180403f030401c7041c18030e060235aa01072d34e93f081801a0060430a1028b01c003052ed7028b655b3f0504018040033c0905032d34e93f08380180060535b03b450a30050535af010734b07d0207359815019b030601c31c20030605030180403f030534aa0d2b4026110805080401807f020601c03f0302040503028a6060450308060232ac0180403f0a050335aa08380180040501c10e30050404100452130e340205080301c03f0604040332e15201ff050c313942040107100c010180403f0504090f0701019d319101804044040c0c080130851c02d85b5718060201c10e3005050e060235ad7c07122603070707090a0132ac0180403f0908090708011801b70a062003150306200a00018001013281080872040133dd2219100f09012608031e0240030120010302043c030101f8318a5030053b39070120010302083803012010301f0400,606) else (if page<25 then (0x1f83197053d027b06016a010131e40718050c2d4007010180010320023e0301018001032001032f8501cd01ff140a04060202023c030101800103200802020206020204043803010180010320100202020e0202040c0202080830030132b206020332860104329c020457040232b20e0203328a084f0302404002022f8503ea02032e2ed802df0b0a023b3808032eef03b337030332880c2f03033280180817080a26070320202003010180010340021e0301018001034004020202021c0301018001034008180301018001034001032e32bf16113e03030401030601270619101002020e0202040c0202080810030130b858681709270a2620110f210c0001f831c010010608061103030b37720d0102860180600f10063b070101b5328d01800f401107203909015b32e75f210f52022508022d31ab0190600f0306083030031c090d0232e8750b3010030c0a071f03060c025f30700504030180601f030204380701018732f304180a08027c08020180601f03020c060203db30b201a01e221e060c0e1f090b030180601f030605030180601f05040401807f020601e01f0302040806020180601f0505073007010180601f060b01022d08012d32e90180601f030e07032d01f92fd6026a740c061633111f0c05070f020180601f0a080629200800,484) else (0x300802020208020143329235018d04023b1a9602043d1a95043c040230100202300e02023808020238010308060202019d329b7c0e0302270700432ce70180030136e1050a180623060136e1010603a20106039e0106039b010603970106038f0806012120060133c4070e54081106010180403803055b339301c11b011b0601050c0a012f048530a03835542f070401c0032d0807032607000180010150010135af7c1546040108010204400201202002011801011401010e010132936e0c090401400102380102040802013c0102380802020404020140020225040037040c04080703020c640a0136de0d07030403941503180425060101892d32d901f0080741010a0c0b220c0235ba044045040434e04d0190030536e3010603a4010603a00106039d0106039901060395010603900804032120060136d703110403101918080101b532c601801805190e2a03130a0136fe041904060e0601028f2d328b01e0100f030617350c03090d01338d03ca0711132c060202cd3e0503300a0e070234a908067211050501c00130070705060101c030080703022407000180210200,417)))) else (if page<29 then (if page<27 then (0x31ab01cf2911040532ec030c0c092004080a1e600b0131c401b70c240a30060231c401f1070c1c050330d002c42107170504339421070c04071107033288380401050203190c090332bf08070117230e090703040109015f0f0132ff1046030233c60103339801030390133d03021d2043030102d3329010043d050302d33290102021093f070101f0080703040602060103023c07015a33a026182f1029070101f0080721040201f00f020501f80703021c20060132ec3f05050710010302134c130c0133ab070977040231fa10100265050233c6160c4c040234c43822262612060132cf3010018304022e319601c01f19290603339701046f32aa20590605014531fa02042f31e030100185050232d201042f32a5047c04022f3290102065050230d601f0080406021c5c08023291186814040232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f0302042807000180010103f05002013c1a9802023c1a970202100102080102024002012020020140400202780103380810030104b401020180010340010308040c0301041ad00202041acf02024001021008270300,438) else (if page<28 then (0x810020133cb0408066406101820090234b86b07051c17090f080133a538065404022d33a901f80721050301f807120f21050201f80106210f12060234a5146a07070c25070334a5146a0721050434b96a07070812170a0802020e020101803d1229070509070133b55a02027131e67a4004020838020233fd010332d501aa020333eb4002033010020234a7112a0180040434a7112a2957060a070233fb010432ca37020302fa2130030334ab0104019d3390020433de4f07090402300808030104b52ebb03cb04056306025b31bc020d0230e001ef083018380671130520110d0201852f34bd022d370742080336d70106038d01065001a8071230050336a03707142e05035001af1206200a070708014330e570503807051b1424120b0201af14240a0805024001031002060301400103100404290400018731fa100189040133c4010232d40102019d01032d32a90202329301023383010331e643020201b430a302f5022c05027132a3020433b40c02040180050133bb010332cf40020332ff1020030231ac01c03f03021c0f690801339001c00f210f0366070133c61d020232a020020330c101f007080663060132ee070404063b1e0862090131c401c3350a1e60280700,456) else (0x1f00f020401fc030918200501019d3290040183040232857502050e050134ab0104019d3390020432fa02080b040133842b0d07165d060232857c040a04013592051a40050501349001020187338d02027131e601bd03027131e030100183050201cb2ed803ad700402338f0818630402318001c03f0505170f5112090234b20103019d339702033381010333e351020332910180060c040271329b02043285018008022c0500018001015b34b377030334e57202032f34bd026b10050234dd018202032f34bd027304030808020233a75e020333d70671030401b63383224f0f050333fe070140040110010308023e03010233d70a027a01033d080110010308043c030101b432bb0718040301b432c20810040332ee1007295709060333ef070f020705035b32d101f8071206073108012e237003022d5b34a2160a6821070234af0206066407070206120a0234b96a070708040e2f080135e3010302be32f4020431d9018f020334a8080187030334e501045b34b801820303100103080103348501200302021e0202041c020236d30c2003012d33a901f807051c1718080130cb01f00f050418161108014010290300,434))) else (if page<30 then (0x1f00c03211d05013001023e021003010c010140010302080803013e0102301002020e022f03003390010232d301024332d102024332cf0180030132bf0e28200a18060232d83107070907050d59090101f00e010938050101f00e0121040201f00f020401fe01091820050134ab040f0301338a010432c901044532c7087804023397022051040201c03e010504082e070033d40101018001012e33d301840602066a030308450b0131ba021e7404020c044003013e010132c2140202100103040838030101f0030c03061823070110010304200202081820030101891ac60202018b1ac50202400102300102041002010e010132c9018002022f976e01b60a460a660a0909012c1ad802052c1ad70e023e05023c0102301002022c1ad802052c1ad73e020e05020c0402015b01b531c43801800a2e080a0224030f3e0e0201f0030c031f0619030801022d02002fb30390018f030133ab040f0182040132d001022d32a5020245328f01800301030c0c0920020a0222025e0b0101f00c030938050101f00c0321202c0600,396) else (if page<31 then (0x400103018701e332bb0e161a020e080134b96b06030507012b0d0901018001034004020202020c03012f33a70196026502030902330a0201b532ee020406020c64080631050b0d01012e2d2d34a02020501917060a0c0135b208061032301e20080233c467020301f831ce184f040333fb0104019d32e0020433c63730070905010180010340080803012fa002f40517090c54070234a217092048380a070202eb33cb08065507063108003299170d6304012d2e31d902d10e340e2851090101f00f0302043806015b01872f31f5080187043c29071206310d0131bd66041c5004018b030a04050d06030d08041c040b030628170231bd491d041c5004018b030509050d04021008090e040504060503060127301d01338509104011070f112909015b33b301866a0708060433b301866a0906031e070201f00f03021c05020192020b0109050301f00f020501f106080306050301f00f05030401ff0302041820060135ad7e0f0918011f070101f00f090315031d070101f00f06221905011b01db762b4f0f030621090231ff01f00f070218030617090101811e213f040201ff060a030401ff050407180811070132f10e061c4e220e12080201b432f10e061c4e1f030f090333856a010e130e01110e09012f86028a019f08191f29070230e201a404183f0504018041023c0404048931e1045c20030607021c028a01c12e1305040180403f03020408070132e15201ff212136103a08022d33ab0801f10608210f0a090201b50c1e250403348d01bd21200109080e3f050507300d00018001010e024003013c01011001030208380301100103022002020818202f0400,607) else (0x1f8060121040201f807020401fe011110200501010d1806130505070a1004520c02070f02270302050707220a030a3503020505121908030a350307170b0e470a0901712fb203957c040201b430a302f520601c04360800018001014201014001010a010101a50102400102040802010601014040020201c1370721210502780103380802020404020103df010303da010303d6010303d3010303cf010303cb040333040003ad041d03040236d703041e0405038c030919040536da1e04030536d822021d0201090701452d99067a060501595b33c64048090f081d010405320d000180010133be02047704012fa002ba3505050e096f080131de01f00708061a40070110023e03011004020202023c0301100802020206020204043803015b01b530a402c91b0203270c023320280d0102d231da0c290505174827090110200202021e0202041c0202081820030101ea01807f0603081f07012fa002ba0c29030205170e510a02404002027131e67a03033392023b030333983702032f8a02c930080c3306031030020231f201d429020c0c24070234ac0c2905051748070335aa1030030534a217294821171007010180020e310400,439))))) else (if page<37 then (if page<34 then (if page<33 then (0x2e35ab027c040635aa404107040536d701061e1f05035934d202116b0708161a030201040d01067e7b06110703041c04030b01400102080102780602030133ad02820b062a0a370711300a0201b533a9771030050434a20f01072969060334a2100729571220070233ab018d6b07210f11070201805f100c04035c33c6170a1f51171d010301370c0004b1010133b601023388010232cb01024332c902024332c702027131e6350302019d32970401800401019d329b077904017132c30408780501338a010433b404080276050101b430bd02ca3b030271070101c0380601050c70070132f91b1e0a071063070101c0380601051c060231b601c3390212050301c0380711040301c03e020601f80601050c050302bb0e31030601c80f2c0707070310080231b601f51209040431b601f5150305318a01f8100206010f60080131b601c03828015f060130cf02df2b030231b601cf290625050201cf290724040233842b141604022a07070703021107020f331707065d060101b12a070e0310060308102b07110607030e090211050c05120a070e03060703040a520f0101c0380601052b060201c03b03011c14060201a33f070710050302b803152a040501cb38071704041e21070704053f070304090712070201b7182906012106037a01c0043b0a080f0f080201c038072808050201c038072e0205022e213e0801b6030702151906040401090107080805090151170102a72d31d0154b0d1b42080171329b4b35360500,551) else (0x2f34bd0265060819070234ab086521040334b3066a030533a73d0b070f05033484018e0140161a050a12090201f801061110050201f80711010f05025b32cf01f807110e02210801080103022002021010020201f80711030401ff050c070a050201f8030421040301f807111001200601368036110b1f050134b201802202490b0c1c0803039803041f0404039807051a02041d07015b32cf01f80708171107022d33a901f803052f33a9019202640721070301ff050d0f040334b86b0718090f12070135ad01850e2a0402018d1210301907112708022e121058111f06022d33a50601f90608131d080234a20f0e23482106032d33a901ff03052f33ab018d720819060334a20f31480f12060334a217294804052d33a901f80711050433d801857a080905042f33ab01f8030734b96a070f0405019907070804052f33ab01ff08070210070334a5146a07130e060301e332cf018078180e0217080234ad01807e1514050335ad01930a0a1605023485018006731e0c14070234b96a070f120f060301ff081a0e080a060103db31d0060c0d410d5408027132f24c0302400103083802022d31d902c9177404082b08023e0208030134e8437e06040501fe0105090a29060201fe010e0a0920060235aa2020500a0c1d07080135aa103048040536d802041e040434a00f0107294917061d02050b0101ff020c0a2c050204010235901b027c0e050534b96b020b0135060301b55b34c8021606250104370a00,544)) else (if page<35 then (0x1ff060b030333ab018e6a070a07060302b11801880f0210060201f807050d040332fa01f807080a050301d201ff050c010f060234b96a070807040e070201ff030e030d05022f8602e07208100906025b32cf7a027c07110e080334c90711010d0220070101f807050c111f060101f807030e131d060101990707080120060201f807140418050201f807140d0f11060134a20f0e03206917090801039a02060105080404080414080c0134b96b0608070c0604010605060709061a06090133cb040e094e130606021125040c0134a00f0809204f021817060a025a33e8610304050c0725090301b630871c0382480304110f1d0103380d0003af01023808020206020180030140010308047c030102a3140d21070772070140010308100202040c700301029c07050c310707056d090140010308010302200202041c02021010600301048731ef400e5c0501348d402056040233a538020332fc5110030332fc5a070654050102a620202108060150080132f102040d234806022e2d34a220204149070101b633c906067b050201b72d33e810560503060240030134b306090840191633080132f102047818050235ad027c071131060108010302103003012d34b96b060807042f080135aa01062d34b1771030050435aa202048040335ad01062d34b17a027c050433af01847802040e303c07090301f902042104022d35a406081921370700,520) else (if page<36 then (0x32ff102003022eef02ea40105605017132c650030131b001d9070907030c0a4c09017c0402027e010302024003013001012f02bb2eef02eb0180250601040103022020030101cd01fe01020c13070b1109013c01023e0204030101fe0102071820060201fe011110031d0307010201012f33ff018406720311111f090201b331ab72027c0f103131021c0b045b32c90201fd0207152308035b30fd02c9170971171b02013b0b00338901022d338702022d338501800301019d329002080b1161070101807c020141050101807c03030301807e020401fc020121040201807f06081320060135af027a0212060a0219070a0133832b0180030233ac01043381067a060401019d329b096c02053a07000180010171329b0e2f4005013c010135aa08385632050108100202020e30030108200202021e20030130bd02c64b0705025107025a318c224048050240400202380802010180020603010439020034be1c11080710061307073a0b0135af7c07030e050201f80703020c30060132fe20044d07142d07015b32d101f807050c070722090130d002b118394f21060201f80703021c050201f807061b040230fd02b11809060188060330fd02b1180f72070f07032f35a30703050706035b30fd02b1180191050434a50406020604660e0206120b0201f80705030401ff03020c1020380700,499) else (0x48732af080654050102043c030103f001020404380301040c02020808300301048732af0e2111220601028d173085028b3321060133ad01fe061329430603041c020208180202101020030130a103a20266040240400202023e023f0400592dd90180030101fe0105040830060134ad019d02401f15060201fe01090b2d050101fe01050418050201fe01050c040301fe0109030401ff05040810050201fe0114030335ad01880b0d2005010601f8010612050406080a09061a060101fe0111150219060101fe01020f130c11070135af7d0c120818033e080031ae01c03e0101820501018001015a3291041040050104023e0301380101020e3003015b31d902c91771030c2d080132df02ce0183030e2b06011010200301404002023c040201018001034002023d04002f33ff0184067203030e080201fc0303060830060101fc0303090c2906015b30b655220937091f08025b5b2d31ab01f0010e09031520300718250f0101fc03030618050201fc0309030401ff03060810050233a7018a08010564030506080e0b0201fc030c0c0920060101fc01020918011f070135af01910f0719050101ff0408030401ff090310040301fc0318041411060136d701020702191d023c090034830101432eac049003010180010132cf301076040132ff10086e3b0500,488)))) else (if page<40 then (if page<38 then (0x34a7126a07070e0c0702018d7206120917060101ff05030911050234ad01800184010b100716080101ff03150c14050103880c11030d13060135af018912140c050101ff140418040233846e041f11050201f708061b0708060133ef070f02101106410800048a0101338301022d338102022f32ff0202019d3291020231fb010231e60103318c2b0180030131b7057b030101c03f020601df200302040870070131fb146c0301030306082b0306070301c03f030204050301fd0f0729050202180802030306082b030717080201c03f030e040302a4070f1019070a0703030603052b05052d3001c00f0504270908042f30ff01c044040501c03f05030501ff030204040402a4161019070208070306051c170a071007020301050a0e1b07070401fd16290502110960080132d62b225e040133cb080202030306082b031e07080202a4161019070a150259090130f301f9261907050501991629050202180f080230fe01c03f1c080c51070132ec30140c0718034e08015d01c0112e090810164a090131ad01d00a0e030618070232ec490e1011050231d20201be02201f070a48090130a202d308030619030b0a470a0101ff030204083006013291552b0301180504080f050c1040090201ff03020418050201ff03020c040301ff0306030401ff05040810204007000180010132e15201f807141c12780801019d31d8112b060e16070204872eea03c50e0402338b010510060920220c543f0800,541) else (if page<39 then (0x1e01008070302440700038a0180020140027e03014004020202027c030140080202020678030140100202020e0202040c0202080870030140200202021e0202041c0202081802021010600301019e31cf16230837480701140d021518101207020e01cf22050405050401460a012d018834a50477050233d410644004015b34b60864023e060135b2185f04040202023c030133af02910a441c08060202060202040438030131d2403302330501019e5b318b22370918070234a50477100402020e0202040c0202080802025b2d33e0450183030507022d33ab02062d33a901ff03020330070135af7c070e040235af01052ff602cf7c0c092a060101ff03050c24050135ab027b030302df01046a010302df3436200402021e0202041c020208180202101020030135af7c0d17040201fc0309081005020389030b0602040a070201fc0311030401ff040d07091b060101ff0c0c0a1a050134a70c066a0721060201b533a97c018304045c32fc0185730705042d33a901f9030533d801857406040435ab027e05040401fb0411030301f807050c04032f33ab01f8070a071007020199070f02020e17410800,429) else (0x612060103020c070131fe01e0030d50012610090901018a308d02d0072a10050a0306013b0c0233fc054039040301e0100f0302044807000180010110010208010202200201200102080102021002016020020270010310100202100802027e0208030101800103200103100404030110100202100e020231cf01e35d3d040318010308080202180103080103020602030101e010080601470600018060100e010504460800018001012d31f102bc0324293b24080134b9063107440502100102080102042002010b040c04110501200102080102041002016020020270010310100202100802027c01031c01030c0408030101800206030110100202100c020218010308080202180103080103040404030101d127020301e0100804030501200103100103080202450400070708120f1907051d430a01018060100c030306070101d70a0f09040301d7091001080605440800,340))) else (if page<41 then (0x2d35a802035b34b8720303432f10030234e57a02032f34bd027304030808020233f60f0203038c07080120050133c8160a08711f060110010308021e030110010308041c030101f708060a040201f807030f06180601308a01d92c1a2005021010020231d101fb0735095706032f34b43203031808020231cd02912a60040406022eea01ce7c73222c02070233d413018603035b34d002045b34ce1f03035b34e60204348e070110040102d32e901b02e05b28100f080101f80712060a050220010308020e03013680361c0d040120010308040c03011b02d10189030330891b5101f94050060331fa01e30d501d2006020818020231a301e10f186305031b03d119030310100202100103080808030120010310020603012001031004020202020449040033d2010233a701022f33a50180030133a106122a6f050101b533950140040201b5339301053b050233a1063c1e51050132f91b213f040232f91b322e0402338c08402104020e22351b30050101f0080703040602060103021c0701124026131805010b060140390612070101e0180703020c480700,410) else (if page<42 then (0x6001031010020233af01fc0f0c295b06031c0410030120010304020e030120010304080803012d31cd01e010143c1d200802600103041c020210100202700103100103040c04030101806304180a0806022001031002024d0400181b02d101ae040133fa010233d101022d33cf0180030102c50f080403057c07012d31cf01e0100c06060301e0100c03030678070101e00b060b0309294f08012d31cf01db150c061d1c080231fa0201de100216270c0802121b033004084507012d31cf4001a01c0606181c440a0101e0100c03033e060231fa0201de10021606030201de10020d050401e0100c0309050301e0100f030501e01c020601f00c03030638060201e7090c03041c21070202af0c0a0c03091f1940090102c5080403053d060201e0100f09393f06010f0c031d100f05053b0901181b03d12e040101f00c03091805011802ec019a14040101e01c0303060806012d33ba100183040233fa010433cd027e024c050001800101181b02d1018d22050120010120010204010202100201602004030101f00c03030160200202700103101002020c0202030101f00e020201fc02014b04000180490200,429) else (0x200103100103020878030120010310010302404003010e022003011001030208180301600103101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e01050478070101e0100e01053c060231a902af100414050331f801e0100e0a050301e0100e0109050301ed060b010207060301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22400a0101cf0e10110144060202bf080601073d3d070101f00e01054102060233bc061103080e01050416100f0901390a011a043c2122050101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e0301200103100103040878030101cb04111c03094707012001031001030440020208384003012e52020201ad4f032e04010c042003011001030408184d0400,353))))))) else (if page<65 then (if page<54 then (if page<48 then (if page<45 then (if page<44 then (0x3910105038d010503880403111005015b34c81e03030391010503860d11020b0501359c01022d34f102023499018502022f33ce180801830502349e01045b33f302042f33f1027e04022f319702b10d0102070702070f43300d0201e134e40f0302329401e01f0908032d013f0a0a0235c601035b34ef02035b34ed020302e015027a0403358f01045d34b439030303a6010403a30104039e0104039b0104039701040393010418040242201806035d33e70180030434c44d330604025407000180010130b71b02d12e5b050230b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a30467030233f83e2f0302602002025b31dd01e0100f0a16070310101003010180010320020e0301181b03d11d0402018001032004020202020c030101800103200802020206020204040851040001f00f03020418060130f0018048180718030e08010180601f0302040850080003af0102101002021e01030e020180030120010310047c4f0400,379) else (0x2002060301018001032004020202020403015b33e7671f04025b34ce020433f61807015905002d2ec5018003012f8602b2771039050133832e23571905012d5b34a22068040b1208012e2360030201f807030e040233d701800806571f020802100a012f2ec1047c040232f3710b071d045807000180010106022003011c01d201f906051d06011c0101080103021010030101f8071101060a06011801021e020803010401011e0102180802020602570300349c01022d33f302022d33f10180030135cd69020235c838020335e818361c040101e333cf01800e14050101f806011110050132f37c150a0b05015b34cc1c0407050135b20e573207010356080001800101080102042002011e01011010020135aa0838560a0c06011801021c04080301060101018219d60209018219d52002085806021e09021c010233c801890d120402180802020404020102550200349e01022d33f502022d33f3018003012d33e8086124050104030b0103120601039c010503980105039404031110540600,385)) else (if page<46 then (0x21e025f040001fe01050408105e07000180010159328101a30455030c1420090104021e030104080202020618030104100202020e02020808100301602002022d01f9308601e01c0c06052d31ff01e01c0309031408032d01f931e105230305090b0903041c0403011c03eb0202018001032002025d040032e102c9087f061806011257130d17050135af7c06030301fc03030e10050135af7c150f5c05002d34ee02012f8503f00201018001012eef039060030130a302da40084e05012f33ce20403e05017c04020202022003011801011c01021e020403011e01021c04020202025b0300022d5a34c704022d349d02022d349b02022d34990180030135ee5639030101d001fc020401807c02012105012f35831e621e050102e0150261190501022d358918740c06012d43328f0629110709070f0307070f090710012f349502042f3493067a065a06000180010108021e03010804020202021c030108100202020e0202040c10030101b52eef0383303705026020020234817a02032f34b40204308a01e0180d1a0503081808030101800206590400,408) else (if page<47 then (0x808100301048931e1043d0403028e33ac04402d150a070108650a17096106001c03ea020134c001022d349702022d349502025b33e902025b33e70202338f010234af01035d33d413018004012905110179050101e01f030204087007015b33ef02045b33ed011069050101e01f03020438060201e01f020603010d0b03020c070301e01f0306040401e01f05030501ff030204083006020705050806052407021404060b0708214008015b31e901e01f09040430013f0a0102ad0c130903080c243d090101e01f06030835060246019a1f07020902131a050a0201e01f03060833023b08015b33ed01403905015d33e74d33040102a80e11090404300905320a0101e01f0903082d0f31080101ff03063803020a02022d0a015b31e920281001971009201803040e2b0e010703090804291807020505073106110602181b6b500196190306380f0306280d0101a001901f090f19100f08035001901f090f1913020a0a270b0134c20103135a26030130fc02d30e0a680502161101220e0907070b0f180b0134c201035d33e76d030234f00667030234c45a1313040132eb0e3249040301ff0302040810060134c45a1b0b040135a90f0829490602060a090106045a1c040435c00a6e080402046008000180010102041c0301040418030102100202040c02020808100301602002022d01cb31f80f0b1e07030f090401cd30b201e01e0a050a081e025f0b00,525) else (0x8080202040402010265020034e8010234c101022d34bf02022d34bd018003012d34b640310a0e060103860d01020b0501339e427d06040135e601022d35bd02022d35bb020234dd018d02023384018502022f34bd02042f34bb027e04022f34b00840430502318b075e20040231d901801203023485010333d409018003035b34bf7a030334b90140310e050303a6010403a20104039f0104039b0104039701040393010434b9780204080402720805035d34b10c740604026408000386010202ea0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c02020808700301023e0202043c02020838020210304003011c193401fd01020c063b1205380c016c01d00b08090304020734330b0120031f0204063207012a01b607090f05061f090f260b012d018834a5047705022d2d338401ff1230241220090102010301f92f8501eb482d0b172b150901021c0d0135ab027b08040202060202040418030134b82a0a36040330a402d11e1b050408101f100a02020e0202040c10610400,401)))) else (if page<51 then (if page<49 then (0x2d358b02067a05025d34b701202039060234a908067204035d31f102be0801403108080234b108012057050334b10801710602066a08000180010108020e03010804020202020c03012d35aa02032d35a802032f34bd026b04030808080301100206030110040202020204030133d70b521a0f0502038c070107016906006f2ee50202592ee3018068040035be0101018735ba020101b733d4018c03010180010106021003010c01015b33d90180030234a9080672080906010801020e020803010401010e01020808020206026703005935bb02012d01b634e1030101e333d4018d030134e601022d34bf02022d34bd02022d34bb018003015b34b207012063060134ab0e6f060f05012d32ab01ff101117500407090133e25229030203ac31d90e720e05022f35aa020434b971040b046606000180010132aa2001c01c030a130318090133da01fc06021c20470702080102041002010e0101048931c5080854080c07012d31ab01f00f0a0631331009020801020c040803010601015b32b301f0153b371007026f19e802077119e7086806020e07020c04650300,412) else (if page<50 then (0x3585067a03022d34ba4031040232cd02b00e0a0707041e261a0a02338101fc0608064f21070332d902a401090b11033c1f090334fd0106050911033c021d0406720d000180010102020c030132ad181b02ff4b080602020602020404020235b07a0602087106002d34e102022d34df02025b34b302025b34b1020201e333d70180030134b3057b030134b3067a03015b34b9014039050131d70e2a0a171a16070132eb0e1220490502052a0a39020408070101b532a501fc0c0f0920400a090201b732eb404906027007000180010102040c0301040408030101e32d33ba02402e0602020e026f04000180010104020e030104080202020608030101e32d31ff01bb41030a220802040c0403011002026d04003481010133d30101019d32e6020132d001012f34b0018803010180010133d010205e04017132a30241040132ff10083e040133e3010232c620020104b431f0020233dc0c1b0301100101080101040101026b02005935b702012d34e702022d34e502022d34e30180030134b10107018934af0801403106080801358a010434e101042f34df02042f34dd067a066a0600,419) else (0x35b00102358701022d3585020234ab0102018934a90180030101e3319702b00a02030732080233b2010632ab01f80d1b2040060134a301021211051e1b01230a01338701f80d12482106013585010431d90e57030230f9124315040231d049170d1b050132822901f80a1c02021e261a0a0134a30e08120f12070721100a0132b101980102120a200325090301e3328601e70121180712080234ff0d12291807050d0f090134a30312110614041e0c14060b0132a702912a4504022d35be020634b8010633de2a0a3902047807000180010132c401b11e01c0171810120e090202060277040001ad01bc040803040313130703760c000180010134fe023e030234fe10304c04012f3583067508050104020603012d31f702c331251a0602040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135d9010135ad010134ff010134d6010101e301025b01022d34d4020133fc0101018001012f34b8780301018933e17303012e35a267030103dd2ed80391460401358f01025d34b42003010801010401010273020001e134d50201358d01022d358b02022d35890180030102983f0402142404081e09012f3583018006720500,451))) else (if page<52 then (0x1c0201e030301c038020401e01806011105013f050507100109040c09011c110803062d34da1207070906041e190703060e010b080102f9080703020c08070202df100e0109060a070101c020100f040201c0201e030301c030020401e0100e0109050131be0102039f0103039b01030397010303930103038f0103038b0804030101c020100f040201c02018030301c030020401e0100807030501020d23080709020302110201860c000180010135de41170d1205012d35ab066d0a01810600308101800180030001807f020035ad01022d35ab01807e04000180010101ff413b027d050035af01022d35ad018003012d33ad01fc0c092f060233af01fc0d261140060133af01fc0d024431060133af01fc0d12251f210701338702a40d261f131f0701338f029c0d262d07030e0c090135d8010435ab027e027c05000384010202ec010202cf01020202018003010240400301018119d60205018319d504027c0406017c01030202027b040001fc020121600501181b02ff52040101fc020141040201fc03020401fe01212040050102ff330d103505011b6b01e01f05043813137a0a00018001011c03c902025b328602b333170d12080801020204790400,449) else (if page<53 then (0x221ab60203221ab50203202002021e0102300103101002020e01022d1ac602042f1ac5040c0402380103180103080802020602020101b7010901a70802040c040b07032d2f2d31ff01e010060501c1030b020807060301e0100801064106027501a8070708021007050106120f28050401910e0121160a06042d32fb01c0300405319601e704050807060301f107030421050201c0310e051c05020a3505040107070901170a022202af11010f3f06035b32af01b70723170707030703021a040803020c0e021e1a070502d7021e0218050211080201e11707050c050201e019060533050330a201b101dc1d040401af121f03052f8501bb019f2404062f8501bb01c0031d05052eea1b516a018f1030110805018d0401a229040d100f0803141104080703090c080302ca4603071001030b0803308d02d70208319501cf0a201005050a01b60a20030d050a08031001d010080a0706032e07090b020f05050f08071b08080806080c02319601f00807180207070211190e0703060111080312200601060b06035602eb0e0109100604029f1e170b1806010207080a03070403090403080306090205170303010d040101870900359a010103ac318b65030101e0100807040201e0100e030301f008060141050101c0300807040201c0300e030301c038020401f0080601210501038215020101c02018071101860600,509) else (0x1f10a0418040202ac03300f09150602380197110718050502bc010838019f091004063801a807090f05053801ab0d0b04191007030f05230305190f20030433ab04060e0404190f02060d0b041907090f070201c31a0a18040301c0200709010e0602028809100f19130603019f1034100403019f241d0305043401ac0c04040719100904018d01a63003070907030c09022d02e303180404038907030e0901030b08020c0804030c0a1507030a01b60d040f0a10050a0902510291100f30050301af121f17040302d90820030508060a201110060402e120070907050302ca3f0502030710010609030185019f07180439060401d70a1a03040802a9092a190b04070302ca46030711030307031a1f050108050202e02902030517030403050a0b0138010201c03806010523060220200202180102300103101002020801023e01031e01030e0208030101c0200717011106020b029d07050c140e0a04060c02080e0e020e2306070b05021e190713040302b62611070c040308080201af181910040401c02007090f05030c2808030507080703200b020702b63707040507030503070a013801a81b04050330070301c020020501af18191004041c140c0309040f07030c018f20310b05030c08030289083007080505070104010102b30806015e05023e0201870300,491))))) else (if page<59 then (if page<56 then (if page<55 then (0x1c0350a050c07060201c00f1107170118070101c020020501c007191e0105130701019f180c1428050201f107030410050201f10707050b050201c80718013905030185019f071804360603019f243503036001980711102006041c0c110c180503019f30020501b718020501cf1811030501c00f1203041e01a201370717060302c9310e030402fa010602ee010633941702080406380707070404121e0307020509070301b71824050705020609060b1e050401c227200117010607020a07070507040602041724030112060130010220200202100102380103180802023e01031e010306021003010711010f1a07060401b718290601051c070201b001c33c03044902b304022d0e060301b001c03f0509050301f9070f02101a070707130a02029e152c070e040f070218070804111f06030804240804030f07010185019f07183a0504019f2237030407111335040407050a21040501b201bf1029040401c02018030401e10e090705050202a937040c0c0703020d09010c010131c401b60a1f120707170b090101e010090604031b01830401ca22040807040401ec0405030338070202aa0e3a080403029e18290e011e060232c503020c1005042d01e332be071f022f07032fd81b4f01fd020903090c20130b0301c0013707180a01870700,483) else (0x283111e0f0109050702300b040903030603090901019f2808210404019f1031030501c00106020b01091820060501c31d100f04030401ab02020829060602ec01070291040c040b050301d6070d130a150a070302f40403090403080306090101c020100f04031907100502050305080201c0201f030401c030020501e0100f03042c0b05030c05040c141c0309030302040901210612060e03060101a701073011031c0702318e0d1a0a0e0a0e070201880a00018419d40201018419d3020110100202180103080802021e01032419d202052419d1041c04030e010306024003015501d6010709090f070301e0100807053d060102aa110601210f30070101cf10190601052b070102b6010702af050901211728070102bd1008071905032001c01807051406032d32fb01df03052d34ad08071e050501c31c110804030e11011012070707022601ca0f071008071b0509022d32f901b7390b0422070120010201e0100f051d05023010020238010308080202221ab60203221ab502033e01030e0103060220030102ba0503071e2306022d32f901df030508020e0208071907031f0a0101c0300807051d060102ba1509011127060201b001c33203040c12200a180502010c15270e0a1801870800,464)) else (if page<57 then (0x200402020202040301019710102026020189070002b00f05050f080741080102b201060401d10b100f050301cf14100c04030198070812040501e0100807040301e70c08030401e010090204050301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e300701018101d0140d2f0502061b0f031d050231f002d6020807110f070202a501075001a8071110050407140d280403018801b60802310504019f082112070721070101a708120807031f1f080108062a18040301c0010507060b380404060b10030503110d280404061b0f1904042d34a10721210707031e090101c030080705050201c0300f030401f0080703021c0601182703020c07050418090101d9080106050913070132d801e00e0b06052b070201e1061206031d1007021b6b1801ce120703021303260b03019801a60a0e020807111807110b01321404030a04100701050304030e0504029c0312131c041f070301a201b20e310e030d070301c0010507061b38040418070804290504029c3f030e1007060301d72404030302e9600301030e060138060107070310010d090101c020180705050201c0201f030401e0180703020c06010201de020e0f053107020d0f0d04080716070201f807060b04010198019f05020a0e112907070a0b0101e007090f040401b1040c040b03350702019101ac142803050f070231d527074d40018f21090f0702130c0a050901881100,543) else (if page<58 then (0x2c2010502bf010502ba010502b7010502b3300c0222050101e130f6028f210807020f080202bb010602ac07300908050201e130be02e81108071f070107062a1907050301cd022e02080205031c090101051923040c020c0105040c0c0102be1e1903040289180705140717070202c91f19070314060202c9300206080403210407090c0318090c080705120a0202bc1d3807040301e92018030407060202d9010701e9010701c52018030502fa0e0907050208070102b329070920050202d9081808100708070801070c02ab08010526040a0406180c0202ca0711101a011d010909032d02df041a01030608080202b329030d120207050304018a0b0010100202180103080840030108023e03012001031001030804020202023c030120200202380820030140010308021e03014001030804020202021c03011030020220100202380810030140020e03014004020202020c030108380202202002022001030818020230010310100202300103100808030102b30806011f2018070201c0201008070501200103100206030140040401890400,405) else (0x7e01e0110b0309060201e0100c03030638070102c5010602c0010602bd010602b8010602b5010602b0300c030918060101c007191c03050201ae0201e01505020111080101c0201c03040d3807030603030e080103121e2d040401c020020501c11f1c0309050201c0201f030401e01c03030608060101c020010f010e05070101c007190718050301c020100f040301e0070907080302018c080033e10101019d32c6020132b0010101fc02017004016001014001010105041802011d330801300101240101220101019f1e2a030301bd0327030334a307180a20180602019f1e301214050101bb05201f0402019f340205061d1e01021206011001010105041b2418060301be40020401e0071701060e060102bc23081601070d070101e01e01090b050101c0201f09090501080101019f10410303019f1031030401c020020401c7010501af1819100f050234c12a071001020c070201cf0828080706060104010102018b020002bb0729070927060113029d0e0107021807052d01f00f0901170313080313029d0e01071d040f0a260a0102b329040f04022101fd020903070e200e240a0102ba2902080b0502210c01f0010209030502022c0c040d0202c7300c0222018a0600,457)))) else (if page<62 then (if page<60 then (0x300103100e02030101c020100e01018f060001b001e01e030501e0100e01050438070102b20e33030502c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060101c0201e010905022d02bf043a010306070201c0201f030401c03e020501e01e0105040806010183019f0d1e161e010904040a01141d0b05030c03018e0800101002021b02d1092004031c01030c0440030120010310023e030120010310010304080202020638030170018c030c060a312308014001021001020420020101c00b10081c05010818020110300202201002023c0410030101c020100f040101bb0c2406040240010320010302b13c060510050304020e0301400802020206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101a11f3c030201c0201c030201c030020301e010020301e7090c030401400103200103100202018d0400,358) else (if page<61 then (0x1c0308042905031c030809081c030c080101d70907110f0a10050a090101e71803022b050201c00f300302041f070201fb04030d040232af0103400103200802020206020204010301ae0201db120f0104070202ed060a0303050201c020190602080601328302ec12020705060101b7181118070503070102b32c011d010c060201cf2d020401ef0d030a040231eb3c10030301ef090706020501062219070314010191080001e0100f03023c060101e0100f0306050201e0100f05040301e01f020501f00f03020438060101c0300f03021c060101c0300f0306050201c0300f05040301c03f020501f00f03020418060102ea32f91b3711050101c0201f03020c060101c0201f09040201c03f020501e01f0302040806011c0103071101020408031c0407110303010306090102e0100c03030604070102bb20190f040302d82008070603019007001e01030e0240030120010310010302043c03012008380301400102100102022002010818020120200202201010030140010320010302040c0301200802020404080301023e020220200202201e0202300103101002018f0400,419) else (0x2b007070a0707041e08020b02a50703040810070402b70302020a0e111126090102b007070a0e050502b007070a0707022001250a012e308d02c91f19050330bb02c91f1207071707010806031f08180603061b0719070314070102a20d130b0403029d01060e110635070202d10806121d1309010d0901232001de01051a06040216200c0c0101f90309020c0c0429100b0a0102b707180140050202be010602af180110300706010f02ab041404060b032d03040b010284010701c80e113a070502019208001b02cc020c2005021b02d119030310010301f00f03020310060202b8050a100840060120010310023e03012001031004020202023c030102ee050a1008053b0701200103100802020206020204043803017e0201de10020d030633090101ff060a20300501050407200302042708012020020232fd0103018731fa0203301020030101f0030c091b1d1f070140010310021e030101f00f03060734060201f0030c091f1c060240010310041c03014001031008020202060202040418030102b10d0208201917070131ef400202103002022f85038a020320200202200103101010030140010320020e030140010320040c01910400,444))) else (if page<63 then (0x60010133df57020148010144010142010133ce0f012036050101fe014127040102b80429030302a103180920042507012e010202a93c0824040120010103030503092a07081c090102c72d0f1b0401020c0c29040f0602029e1533030303041230040302c7022b060e160601029030e03b0f02b301201110150a0101b718301104027301c00c32010b0613080102a4182d14040202a5043c0513110601029e020c0901301707020a380205070a0607020c360204080c040d0801019f1e231f04024001a01e221e050302b329030409110603030b10230f0f060302df0d0809010c06010f090304111206080c070a02019f1c020403120a41040302a51c241c04031001d00b0809050302a9172a030502a02129030502bd38050f08030a070108010101c00f20100402019f18020411030441040302ad01064001a01828040401c020020401b718110304221a02010318060302a00f290a0204100808031f190705040706070104010102019302002d31b7020102a407110701470601040b040c04440601029d01140d040105070202be010502bb010502b6010502b3010502af010502ab18040242050102b7071801103706012d32fa01a907070a0e02202601920b00,451) else (if page<64 then (0x7030e0a06011130080101050418060111082809014201b607031e1a0711080201c0380601050c0602080708012b07050903100a0102b30428070e03010f080102a7050901070801112008080b0101050c0d23050501c0201e010504060102b7031807112d06020711133507050202cb281703210503221a02010306120102040301960c0060010108010204400201103002012801012401011e01011001013801023c0408030140010304020603013c0102380802020404020102c841020302dd010402d9010402d4010402d1010402cd010402c83804030202c83306030305014001030802020301524201bd030e3111100101950a0002bc010602b9010602b4010602b1010602ad010602a81804031130060102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e10060101990f06030d120d1c08036a4402019a1f0504081103021a0c03530206144010018b03050806131c04020610110301bb14200d0309060101c020020501cf111c030306060101c0201807030201940700358d01015b34b6020101e334b402012d029133d9030101fc02016801930500,423) else (0x34c601045b33ef01100402020e0202040c30030132d801e00e0a07052b070101fb04031520050201ff0305280828060140010208200201021e02010201f6020104180b150b1d0a01070503062211081708011010020131ef40020208380202202002022018020233ab1010080401400103200206030131d902cd041820240602018b0201c03d0502040602110a02400103200404030101b90720190602060101bb061f1f03010199070001e0180703023c060101e0180711040201e01f020501f80703020c30060102b93807030e10060102ae37041408050201c0201f030204019807002001020801020240020110300201380820030140010308041c030140010308100202040c1003012020020233b50103200103081802023e02080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806010197060002ba010602b7010602b2010602af010602aa010602a7180601113001960700,364)))))) else (if page<76 then (if page<70 then (if page<67 then (if page<66 then (0x2a8010602a53c03030e1006012eae03ad02019c04006d01fe0160040120010201fc031111040201fc030c0c0a05020401020240020110010202af1c020930050101fe01091b040301fe01180c1d230601400102040102022002010818020101b90719071906060120200202201c020201fe01144a04033e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a5204033c01031c0402023c01031c0202030101b001c0201e040201b001e0020401c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c02011130060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d020109180701221d030608110203019a090001f807030213050202b7030401070948070134910103180802025b33e6070140050120010308023e030120010308043c030101f80703052805023499010320010308103001990400,362) else (0x40c0202080830030101e0110806050429070101e00502170128060102ea2102023e0220030102041c030101fe01060e3405024001030208180301018b01c03f05040811070140010302100202080810030133ab02130d040120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe0105040830060101e31c09080f210601083801be01070d15160a090201c03e01050418060101c03e01050c050201c03f020501fe0105040810019e070001fc0309080b050201fc03120a4405011c0440030101fc030c0c093f060102f0010220010304023e03015b33e8040739050101fc0303250402200103040838030101fc03121e040220010304100202020e0202080830030101ff120a202405014001020420020101ff1216191f050103901e020101fc03181028050210100201202004030103120a0704021321080260019c03091f280d070201bb06200304018101c11d03160503070103ac01022001030202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830019c0700,415)) else (if page<68 then (0x2cd010402c8010402c5010402c1010402bd010402b8380403040140010308020201a5040002bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c18080102cc010602bc0c041904060e070102b00c0305070c10190c0901010e09181908060301c0300107010605070101c0300807030201a4070002be32f952030120023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c020208083003012f8502ea0203202020030140021e03014004020202021c030140100202020e0202040c020208081001a1040001e01f03020408300701018b01c31c2003060602018b01c03f0302040602018b01c03f060318060104111017030e06020703021c1703020c0802018b01c03f03051b02da060a20050501c0011f1f05050401c03f02060f060327030204080802060e13170a07100701040708012805052d34a6042117030e070909011a02b1010b1f14050202140401a00c001e0240030102f0010220010302043c03012001030208380301200103021030019f0400,403) else (if page<69 then (0x1f00f0302053a06027d19d202037f19d1020340010310040401a9040001f0080703023c060101f00807031e050201f0080705040301f00f020501f80703021c20060101c0300f03020401a807001001020801020240020120200201380810030140010308040c0301400102100102300802020208020130100202300e02023801030808020231990103380103080602030101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a609050a1e0320070102ba0e0118061a09070102a3030e102805030711101b0d07060201b70a2f0b040301c0300803040301a6070034fb01015001010801020440020120010201f00c020301f8040320040101ff110709171c060118010114010101f8010611311206010e010102b00d23100c0501400102380102040802010c1ad802020c1ad702023c0102380802020404020102b4450301a50400,341) else (0x33ab02080b0401339001026f32a302022f851a02c73c040202d90804020e0226070233b20103019d32970c0201ac050002b007030202084107012d34aa02032d34a81003022d34b00203080802025b34aa0f030334aa070803035b34b2020402be010502ab01070140050110010308023e03014519d202034719d1020310010308043c030101e5020809073006012d2f2d31cf01f80706032d32ab01f8010605032d32ab01f8030421060201ff03020c10050201f807140d2f050131d101f8070f12012e07012d34ba02032d34b8020310010308010334b1010502be010502b70801200402021e0202041c020201f8070315040301ff03021318050202c007100c20050101f708062a04020c030507150c031808012e30c1028a02280f11070133b301024001020810020101fd070f040e200f070132ab01f807070812210702020e02016f31e0400302083802026f329002033010020233ab07090302300808030101f00f062204030c030c18041907070101f00f0302073606027d19d202037f19d1020340010310020601a90400,399)))) else (if page<73 then (if page<71 then (0xc060a14040201ff05040118021d070101f00f0302071c060201f00f0a1806050201f00f0c18041901b00700441a940202441a9302020e024003013c01011001030208380301100103022002020818200301300102551a820204571a814003033e021003010c010101ff050108040301fe010504053a060240010302080803013e0102301002020e0201af030001f00e010938050101f00e0121040201f00f020401fe010918200501019d3290040f04016f32c30c030101c03e0105040801ae07006f32d202010c044003013e010101fc0303150402100103040838030101fc030903152f060101f00f030618230601100103042002020818200301400102300102041002010e01013c010237199202053919910208360502301002020c04020101f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101f00c020401f9030321040201f00f020401fc03091820050102a1030a0334050202b30a1710101001ac0700,373) else (if page<72 then (0x1ff140e0e12050101ff06020402040e2a04020106050913170a0701083802023e0208030101fe0105011b20060202040b10061a060201fe01051c0719060201fe0105012a1107070140010302040403014c0401fb030b0a26070309014001020802020101f80705130a1f0101b7080003b1010101f806011130050101f8060121040201f807020401fe0111102001b606004201014001012501f8070315072707010a010140010204080201380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040010023e03011004020202023c03011008020202060202040438030110200202021e0202041c0202081820030132cd0103018731ca0203103010030140020e03014004020202020c030102060801b1040001f00f030204050201f00f060338050101f10608050537060101f00f03021c050201f00f061b04025b32b301f1020c09060301f00f0306040301f00f05030401ff030204040302aa010832b301f001020b01070218090201f00f0505172001b00700,386) else (0x32a401fe01140a0d1601be080004023e0301380101020e300301021e2003013c04020140020201bd040001fc0303060830060101fc03030e0729060101fc0303011d050201fc03030618050201fc0309030401ff03060810050201ff040d030401ff0405080b0520070101fc031216040201fc0303190c19060101ff090310141106011401eb0a0a0d03110c01bc09002f850102432eac03900301020240030130010102f001020401030220020201fc03110b0620060102f520080e04013c01023e02040301040201bb03006d01fc03030301fc0201212005014e0201fc01040d2b0701ba09003c0101020e300301021e02021010200301380802010401b902002501f807030202010732090101f80703020c30060101f80703021c050201f807061b04022d2f2d31cf01f80711070301f80705030401ff03020c040331d101f801060f0210070201f80711030d20060101f90605130a1f060101f80711070c050201f807031e031d060101f80703022b050202b00703040809060301f8071404181101b80700060240030101f80304030e31060108010302103003012d32ab01f80711050332ab01f807070802102108010801030220020210102001b70400,448))) else (if page<74 then (0x181b02d129040201d31008080c050110100202100802021c01030c0408030101e00711030201e01008070401200103100206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c504007e01e0100c030306070101e0100807030201c4070002023c0301020602020404380301020e0202040c0202080830030101ff040e2a0401021e0202041c020208180202101020030101fc030315091b060101fb04031e17050101dd041e0504080d01c10800038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff0504081020060101fd07050306130f0901c0090002043c030102080202040438030102100202040c0202080830030102200202041c0202081802021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a080101fe0114141901be0600,376) else (if page<75 then (0x1f00e020201fc020101cb040034d301032d34aa1003022d34b202030808020234aa0708030302ab01070120050110010308021e030110010308041c030101ff0305101805012d33ce20030210100202180802025b33d01f03035b33e8070110050120010308020e030120010308040c030102ec09200302081802021b02d119030310100202100103080808030120010310020603012001031004020202020401c9040001f0080703021c060101d00d0502080514070101e0180703020c060101e0100f03020401c807001001020801020220020101ed12060a1805012001020801020210020110100202100802021e01030e02080301200103100404030110100202100e020218010308080202180103080103020602030101e01008060101c7060010010208010204200201200102080102041001c50300,313) else (0x5b33ef02035b33ed040201d405000390010210021e03011004020202021c030110080202020602020404180301101010030103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f030204050201f00f06031801d006000e0220030110010302081803011e0210030120010302040c03012001030208080301021e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c04200301100103040818030101fc03030e0b140601101002021c0410030120010304020e03012001030408080301041c020210100202100103040c04030101f00f05040118060220010310020201cd0400181b02d12e040101f00c030918050102a4030a070c14060101e01c0303060801cc070020010120010204010202100201101004030101f00c030301101002020c010302020201cb0400,331))))) else (if page<81 then (if page<78 then (if page<77 then (0x21e0201df040001fe010504081001de070004021e0301020618030104100202020e100301041c04030120020201dd040001fc03030e1001dc060001e133ec020131a901022f85010203ab0103432eac02f0030102022003011801011c01021e020403011e01021c040202020201db030030f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c100301081808030120020603012004020202020403015b33d018070101d9060001f807030e1005015201ff050c010f01d8070006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d7030001f80601111001d60600080102042002011e0101101002011801021c040803010601011c010218080202040402010201d5020002b4010502b0010502ac010502a5010502a00403111005012d33f30201d40400,333) else (0x31d001015b03db30de03011001010801010401010201eb020034e901ea020008020e03010804020202020c0301080808030110020603011004020202020403015b34aa08030302b7010502a40701070101e9060006021003010c01010801020e020803010401010e010208080202060201e703005b34b6040301e60500080102041002010e01010801020c040803010601010c010208080202040402010201e5020034a40d01020b050134e601022d34bd02022d34bb02022d5c01b532fa0c05025b34b9020334b1010402be010402ba010402b7010402b3010402af010402ab08040201e4050002021c0301020602020404180301020e0202040c020208081001e104001c02ea020101ff030204081001e0070002041c030102080202040418030102100202040c0202080810030101f80601110701df0600,313)) else (if page<79 then (0x1f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d020002900101028801010284010101ff010101fb0289020002020201fb040002020401f90400020404030102060201f7040004020603010404020108020201f5040035b5010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f302002d01b633d501f2040002020c03010206020204040801f1040002040c0301020802020404080301121ac60203121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed040034ba01013381010132d3010132960101019d31e601eb0300,307) else (if page<80 then (0x1c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101f1010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f902970200,278) else (0x1b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b9010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d0010101cc010101c8010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001da010101d5010101d1010101cd02bf0200,278)))) else (if page<84 then (if page<82 then (0x19b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a9010101a5010101a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101b1010101ad010101a9010101a602df020001bb010101b802dd0200,278) else (if page<83 then (0x1850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a010101910101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c01010197010101940101018f038d020001a8010101a4010101a00101019c0101019701010193038902000197010101930101018f0101018b01010187010101830381020034d80101019901010195010101910101018d010101890101018602ff020034da02fd0200,278) else (0x5203cb02006701016401016001015c01015701015303c902006901016601016201015e01015901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501016101015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189039f0200,230))) else (if page<85 then (0x4101013d01013a01013501013101012e03ef02004301013f01013c01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005101014e01014901014501014101013e03df02005301015001014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015301014b03d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015e01015901015603cb0200,214) else (if page<86 then (0x2b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd02000382010102d40101019b01012b33d1020001b301014301011533bb02001533a502002d33a302002b32f902002b32f702002b2ff10200152df702001804e702002d2ff404cb03003504ca02002f01012701012301011f01011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f10200,248) else (0x2b37ab02002b36ff02002b36fd02002b36d302002b36d102002b36cf02002b36a50200018701015901012b01010236a302002b36a102002b35f702002b35f502005f35f202005901012b35c902005901012b35c702002b359d02002b359b020002bb0101029001012d34ef0200,109)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663).symm
def seedValue (i : Nat) : Nat := bankIn (if i<5528 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<5528, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨1958,0x1b2313308c043a2000fe078039c1a80c806302020fe07803ac1bc0da06c032018e0c005b82a414009c04b024411c08804381e00c0030,32,0xf3829dc5530bb7173229b49700de51f0e1e9c8f38d9726ee4de061c8d270f4c31b865e159026f84dec9be92c8270855f89c18f9820b6496067314db⟩,
⟨1958,0x13308c043a2000fe078039c1a80c806302020f007583681b00c8063830017e0b7054828013e09c04b024411008703c01800b4030,22,0x97f12d41bca3b5c9700ba91be02e647b50b4e0f4c41b485b919c26fa5614ac1957e2706416c92c0d53⟩,
⟨90,0x348010107583681900c0054828013e09c04c8244110087030016808203000e8030014005,37,0xef1297e20383d314d2295c52ac6878d211c222e4cab3155a2a545434a4b14a202fc3d3868608301072234402d0dc900ce40cc8ce122926f83e6082d9258002815cc6a98d9c⟩,
⟨103,0x6df81d60e006d03200c005a02080c0052005,14,0x8e870927e02834acb95842b202edc5a713842b0a560cabf1383⟩,
⟨1958,0x1b52d9183e01d603801800a404c005,8,0x2304fc03921597197856409b0136a⟩,
⟨1959,0x36a422408083ac1c20df06d03201800b8054028013e099048822010e05a02080c0052005,40,0x13101c205138cbb28e0565c9f693f0042a015450695842b101e983490d0f26924d2885e113529f037ec69092f4264446708db922926d45618ac1957e2706416c92c0d530dfe043ca5114d7⟩,
⟨2062,0x5041d60c802080c0052005,16,0xe14047450695842b2656209c9159027d8565ca03140a26f8560cabf1383⟩,
⟨1959,0x36a419908083ac1c20da064030017c0b8054028013e099048822010e05a02080c0052005,7,0x3bc43d394bd295a52ac6a98d9c⟩,
⟨1959,0x1b7e08083ac1c20da064030017c0b7054028013e099048822010e05a02080c0052005,14,0x3888cbc2b204c8c5a68d241c221e9c81b15832afc4e0c6ce1594⟩,
⟨1928,0x375610107583841800a8050027c138096048823811007e02080f006e030,11,0x44d46fb94d8269652f4a600ce10f1046708db8ce6⟩,
⟨90,0x1a6ece804041d60c80600270122041,63,0x343c85e11221de253cca6494bd295638445d095900f10213041307a7128a1e3040700671908101808786ff0d94016830c0d9c0c580bf02b486400bfc354c9b5137c2b0655f89c182b6233846dc99a0b6719e433984d780c000263e2c7cc156e1d4c15cc474851624521670288855a2ae0416c2831258⟩,
⟨103,0x69b81d60c806002a010004101e00c0022005,6,0x40703c90d9446708db9229⟩,
⟨1534,0x1ac8cbb07302820eb048023009203c018008003a005,19,0x29845700a6a16fa075004e82cc27724f44a03940526f44b20abf1383018001a0028037f⟩,
⟨1534,0xd9169032ec0eb06d03201800a904f82701320960480238110080030016808201d,42,0x6878dc9217820987788839128a176c2f405fe1d885418a4a94f3297a52b0a558a0d1c2240b4ac20ba1169c56209b515852b0655f89c1801319e43e2c7cc105b24b03a982b9839107880dfc8db919c⟩,
⟨1560,0x4cc24b08803e80920300100044018005,5,0xaa914da073004e8050⟩,
⟨1534,0x69032ec10107583681900c0054827c13809904b024011c088030016808201d,41,0x8101c22203c991902d176e561050686181b9220984180cbc107223444a285db0bd050289de15972b2017f89be9383270833c8673057307220f108db919c00d00dfc0098f8b1f30416c92c0ea6⟩,
⟨1928,0xd7b6b27480101075830015209904b022010e0610208074022005,46,0x3d00c3915720f684080aa919c231b87048dc914da4e909c790451fcc20984180cbc160c20e4468894519ba15e42ed85e8059e0b3007c946628144f58acb95902b104df492c0ce6018015cc1c883c4236e46700341033⟩,
⟨1534,0x1a40cd104041d60da064030015209f04e026412c09004702200b4041,49,0xa6d155220c030008390af8176c16600f92b205128a0413d12b2e4ee49dd13b7277801140280a0d2b081e205ee85fe26fa560cabf138316b24e106790ce6018015cc1c883c4236e4670034037f00263e2c7cc105b24b055b8753055a⟩,
⟨649,0x34819a208083ac1b40c80600168082030010007403200a,12,0x2b205620acb9584281428342ed828909784e0c6730573⟩,
⟨1928,0xd4e83e819c0c00400104078030010004401c005,15,0x20c0536883907aa176c03c940a2778565cac81588154e561092c12e0⟩,
⟨90,0xd3767402020eb0640300138041,52,0x14da20c003a88390cc0176ca0413ba038a0140506878825c035601a985fe1b38124c144806700d00f101c8837f00b4167047485110ae6030028b055a26fa4e0c15b119c236e48a4283133416ce004c6790f8b1f30416c92c156e2ae03a9867309af⟩,
⟨649,0x690334414008083ac1800a904e822008203c018007c022008,45,0x13781976207cacb94db27782040a5581c51c1201a47f20d9d0e8a124c41307680ee612f046888dc067625141cd03990bb617a08ce11b72b0c560cabf13830a0c33c8673016100263e2c7cc105b24b055b87530397⟩,
⟨1534,0x88013c092030010007c022005,3,0x1e41e80333⟩,
⟨1928,0x35901cc0e206302200eb06401300600200088038010005,16,0x250249b85308a6215c00c4803c81c523384d809bd12c807b829a8abf1383⟩,
⟨103,0xd3766882020eb06d032018009d044016809204101e00c003e011,66,0x5a7134907a231bc0ea01cf00d20a7c19887882a0c53b8a4a94ac1c1217686ce883923de20c05368aa90bfc40cc7f2049301ba2d60ac4009d2b204ee49e29597280e5018a02140a0512019c62a937d2b0a560cabf1383056c46708db8cf219cc0584474851d0a0c48a41ee039700a0004c7c58f9820b64960ab70ea6⟩,
⟨103,0x69bb34410107583681900c004e82200b404902080c003e011,42,0x9a50c6f169c0f481e88cdc00f22d68ac813b92b2e501ca05033107321dcc3a289170eaa019c8ce11b72b0a3124ac315832afc4e0c62a80131f163e60ab70ea619cc23a428e850620b649609148397⟩,
⟨103,0x34dd9a208083ac1b40c8060027411005a02080c003e011,37,0x59e18dc1d541ed874500f220c03b9833b07340e642f4140a2778565cac815882b0828340338397233846dc9be938300263e2c7cc156e1d4c3398474851d0a0c416c92c1229⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨649,0x1b23d3766881d60c004e824411008002080c004001f,43,0x52bca6f8e11103e367479a87682410124c3650cbc09781bfc46885db0eaa1d1467088260ee616e82d705a3128a17a0a0515972b2046708db8cf202c2004c7c58f982adc3a98474851d0a0c416c92c1229⟩,
⟨1438,0xd37668828010107583681900c004e824411004101e00c004001f,45,0x6c81b724a782dd880f29a4536ca998810295c52ac6908e111b3a3cd43b404930d94209825e06ff11b816b82d189450bb617a08ce11b726c04da86790ce602c2004c7c58f982adc3a98474851d0a0c416c92c1229⟩,
⟨1498,0xdd56c881f00eb06002000b404902080f0060020,7,0x23442ed0cbb2b0c560cabf1383⟩,
⟨1928,0xdeb6ea440a17008083e40e4071034014006002d,9,0x13a419c033705fb87620ebc1e783d00ce6⟩,
⟨1928,0x37adac810286402e010107c83ac14009d048822010e072038812406002d,18,0x6f80d551d962a985350a1414242b803c40a3c190a564c9c9159726f8560cabf1383⟩,
⟨1959,0xdeb6c8b4801f00b004041f20f1075836812205a02480a004001f,20,0xc1028982e30ae019c02d388e1939026924dd4364137a26f656146730c851924560cabf1383⟩,
⟨2963,0x6f5b75217008083e41d6071034014006002f,20,0x19b830149d20bef19c01e0c3c3079e0f404d809b5158619cc564c9c9159726f8560cabf1383⟩,
⟨1438,0x69bb34410107583681900c004e82200b404101e00c004001f,70,0x6f80d551d962a985350a1414242b805c9829f0f1028f063787a70bb4528caa294ae1a4236348198f351fc8124cac980dd27241b28a259463278a565c4071408280e5018a02140a0b3c31549be02b6233846dc679016100263e2c7cc0ea611d21474283105b24b048a45ac0c851924560cabf0a0d2b085620144837f00ce55b86731383⟩,
⟨1498,0xdeb6c8b4801f00b004041fa0f9075836812205a02480a004001f,18,0x3040a17144c17185a70ce018de4d309d207a72b0a33986428c922b0655f89c19597⟩,
⟨649,0x34dd9a208083ac1b40c8060027411005a02080c004001f,62,0x4c10a38144e32ec2ed15451a4240cc365144b28de3370acb880e28105018a02140a0bd03cd42d184930ee603743a28292122e1d5448e88cf0b3c2834642958416b03248ac4028918aa5618ac1957e27060ad88ce11b719e433980b080131f163e6075308e90a3a141882d925824520dfc033956e⟩,
⟨1438,0x37ac14108083ac1c20790390160092041,25,0xc2619c02fbc9a708b013102ccca378a38280c501062a936026d456186730c852b264e48acb937c2b0655f89c188d1⟩,
⟨1438,0x6f5b645a4008083e01d60e106001780b404902080f8074030,37,0x8e4125651d0a40946d13041e1851e0ce018de4d389a5077319b81d1448b8755123a1e302cf0a2711a2564c65d93922b2e46708db937c26fa56186730c851924560cabf1383⟩,
⟨1498,0x1baad9105e02800f8075830010005a024810407c030,17,0x8bc123a2fbc3c608b0144e2344ac98cbb27244d809b5137c2b0c560cabf1383⟩,
⟨1928,0x36fc17807803ac10007903a0160092038,11,0x2f7c51d08bc118222c062a93602b0c560cabf1383⟩,
⟨1959,0x1bd7dd5e9002020f8075838418007202f016009204101f00e006000e,39,0x1a4450e832412541e803c30a3c18e4564c63f878819c24d389a5077319ba1d1448b8755123a1e308ce11b726fa4d60ac315832afc4e0c9b5136024b03398642137c28145198a399487⟩,
⟨2260,0xd3767401f00eb07083601900c005002781320940440104072010,45,0xd9723f6429888508101c3a4a787a7037829a4528ca7094db1b3a3724a5714ab2a66209841806ca1b1a235041c86ff11b846708db936026d44df46790f8b1f303a98474851d0b38141882d925824520dfcab71570⟩,
⟨1438,0x3645a6ece804041f00eb0640300082030,74,0x3488a1d064824a83d00786147833846391593269c4d283b98c7f19ba1d1451389170eaa1e9c3c608d40bb4521ca399466281416785069584169c3248ac4119c236e4df09be958526b05618ac1957e27064da89b00ce602c2004c7c58f982adc3a98474851d20b648a403386400b40146828d833a0a0c3f9031682890b3826bc5b393342ae0421c92c005a⟩,
⟨1498,0x364624b08083f41f00eb03a01800b405902480e006002f,27,0x1e7c50e8786106033846370890269c4d284660ae2145e287c511137c26fa4e10ac1957e27063398ac78cbc28cc51ccacb9590⟩,
⟨1498,0x1b2312584041fa0f807581d00c005a02480e006002f,14,0x5f48c84117822c046385da18aa4d809be0ce6197851ccacb9590⟩,
⟨1150,0x1a6ece804041f00eb0640300082030,70,0x535847e14ea36783cf87a916421e184be8c3319c231b8aca134e269432105db8c942b0828342ed077319ba1d1448b8755123a1e30a39946628142344acb8cbc2b2016788ce11b726c04da89be138316b24e106790ce602c2004c7c58f982adc3a98474851d20b648a424f85a00a34141831682890b3826bc5b393342ae0421c02d1258⟩,
⟨1438,0x1ac9d37690033210107c83ac1800a004f0264110087030010407c030,25,0x80f102036746e488260d9420e437f878f281442986708cdd2b2e4d349a61590176e56208ce11b724524e10a7094ab⟩,
⟨1498,0xcc84041f20be05b82a414c0a004c8258110036,2,0x4078810⟩,
⟨1959,0x1b7ed91e9001d60b105482440fa07103781b4092005,9,0x7300ec41e0c5f4814f18aa4d80acb9590⟩,
⟨1959,0xdbf6c8f48026612583f01e00eb05882a41220800340124060005,10,0x66e87a70f3c1e80a330a1d2b2e31b8ac8137d⟩,
⟨2260,0x1a6ed2006642020f907583681800a004f026412208804381800b404902080e4060005,40,0x169c1e9c9d20c391a4e32108850b911016365c9a691fb214c176835c0d9d1b92209841806ca10721bfc8ce11b724524df09c215852b0655f89c18f9820b6496067314db29c252aca6914ae⟩,
⟨1959,0x1a6ed2006642020f907583681800a004f026412208804381800b404901b00c0050005,38,0x61c87a71a4e32108850b91169c202c6cb934d274847ec85305da1b921ae0365122926f84e10ac295832afc4e0c7cc105b24b03398a6d94e129565348a5708301b3a20988ce11b7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨2963,0x1b2308083e41d607c0248104052005,7,0x31b8093938f27e03374acb9590⟩,
⟨1959,0x1a6ece804041d60c8060010406c030,57,0x113506f04d245a70b93122e1e3040707270f4e20c08ce11b726fa5614ac1957e19cc528ca6c14ae11a82834ac2059e0a344e0c6c6903802c23f9023f062d0b401900144837f00ce23a428e859c0a0c48a4843805a135e33c80098f8b1f30416cab715701d4c2d9c99a1258⟩,
⟨2963,0x6b203980eb070827412204c,9,0xa61212c3d8c7658a6a26f44b20abf1383⟩,
⟨2969,0x6ea41fc0fc07582000e206d02f013407c037,17,0xbef2b2621249c9148719a8337466e0a8015044d809b5137c2b0c560cabf1383⟩,
⟨3340,0x6ea41fc0fc07582000f8071032017807c037,15,0x2fbcac988492724521c66a0cdd19b84d809b5137c2b0c560cabf1383⟩,
⟨3946,0x1fc0fc075830010007203881900bc04101f00e006e030,14,0x4248be229023380a02140a0f18245c6860c55190a560cabf1383⟩,
⟨3946,0x7f03f01d60c004001c80e205e026812408203e01c00dc060005,16,0x1816192c66e146128cc1e7808a8a331ed42e645090c852b0655f89c18142⟩,
⟨3946,0xd916b2039810107c83ac1b40c004e82440c005e02d012408203e01c00dc060005,18,0x3c7940a19c23374acb8c6f1ed42e4c9a4934d26982d3864915852b0655f89c18ce6⟩,
⟨103,0xd3767402020eb0640300082030,75,0x5385400a6a17d2425c642084918dc48cc5c88ce1271e4e809a613a419ba245c490091d0f18521ca0515972b203da83d388d4141a56102cf150a1a4236347b6903808fc3f90316851b0a341680320028906fe019c62a936026f84de89be93842b0655f89c1933416ce33c867309af02c2004c7c58f982adc55c075308e90a3a1670843805a0a0c416c92c1229⟩,
⟨649,0x19d012584041fa0f907583801900b004e82440e0041,34,0x3070137144c2834a2693c90b8c1680ac20ce12b2e2d38ac40c6f18dc4e3c9d215852b0655f89c1933416ce004c6790f8b1f30416cab715701d4c33982ce1087⟩,
⟨1150,0x19d012584041f20eb070032016009d04881f00e0041,39,0x183809b8a260b8c283466a144d27921680ac2139019b82d38ac40c6f16b4564066e958518925618ac1957e2706315499a0b67002633c87c58f9820b655b8ab80ea619cc16708438289⟩,
⟨1438,0x19d012584041f20eb07002c015209d04401c0082021,44,0x1f9244346e48dc41c484e409ba94d2292a39a463714ae29585544aa595452a423f905a704881a4218b42d0049f0c8048a4ac295832afc4e0c99a0b6719e405840098f8b1f30416cab715701d4c16708439151⟩,
⟨1959,0x33a024b0a084041f20eb070032016009d04881c0082020,39,0x183809b8a260b8c2834670158427202d38ac40c6f16b45640a2593c52b2e5020a03140a2b0a3124ac315832afc4e0c62a933416ce004c6790f8b1f30416cab715701d4c33982ce1087⟩,
⟨1720,0x1a40cd104041f80f907583801b40c005802a413a0910440104072028,25,0x1255274455a035c08081cd0367479a8fe4104c124c41c84bc233846dc9be0cf202c2004c7c58f9820b64960ab70ea6⟩,
⟨2260,0x33a024b07f03ac1c00c8058027412208003f0178082020,30,0x3070137144c2834a2693c92b0833805a7158816b45640670958518925618ac1957e2706315499a0b67002633c87c58f9820b655b8ab80ea6⟩,
⟨311,0xd2067402020f907583801900c005802a413a09104401c0082028,42,0x3070137144c2834a2693c92b08565c5a7158818de31b89c808d40b7414782f886b80f4e167848b847e05125614ac1957e2706141899a0b67002633c87c58f9820b655b8ab80ea619cc16708439258⟩,
⟨649,0x35e99d00a004601d60e106002e016009d04402000fe04902080f0040010,23,0x528ca570378091020c006e85f026fa560cabf138319e405840098f8b1f30416c92c0ea61e820dfcab71570⟩,
⟨311,0x69033a010107c83ac1900c005802a413a0880380104050010,56,0x26f038906d50dc923de0de085314d229465384a5714ab091018b424f8289141a245ca0513c92b08338466e959716b056206378c6e26924d349a60f41026e45448db922926fa560cabf138326682d9c6790ce602c2004c7c58f9820b63a982ce108724b00dfcab71570⟩,
⟨649,0x19d008083e01d60e106403001600a904e8264110010,50,0x9a00d5b214c2ea46fe134b1daa3da094f0d44221438906dc8dc923de0de0a6914a329c2536ca5714ab2a9654cca968e691b1a34848198fe4236e48a49b0136a26fa4cd0679108702c2004c7c58f9820b63a985ee92581e820dfcab71570⟩,
⟨1150,0xce8092c4520f807583841900b00548260110080020808003e010,35,0x5610ac40a0d197809bc07001f607c412ec61c8e241b9247bc418037829a4528c9b0136a26f84df4ac1957e27062d9c67900bf0926004c7c58f9820b655b8ab80ea6⟩,
⟨1438,0xd36e6882300f806402600b404101b808003e005,10,0xac21588141a32f013780e003ec0f8805f8493⟩,
⟨993,0x334426707f03e01d60da064026010005a020808003e005,19,0xf8465d8b5a1926565c26f93c90b3c16b88f7883018925618ac1957e2706315405f8493⟩,
⟨996,0xd3706a02320eb06403001600a9044021c10005a020807c032014,8,0x1c4830e41f20b3427ee137c9e19383⟩,
⟨1720,0x1a4011406a01fc0f807582f81700b0054822010e036,13,0x13111b44208c40c110a1c384da8a6f15491b9220988ce11b7⟩,
⟨993,0xd3767401fc0f807583841900c005802a413c0980440200082010,35,0x453435c08260b3c0f90a6894a206f00f84853119c236e4df49c1933416ce33c8474851d0a0c48a405f849300263e2c7cc105b2adc55c075314e408fc18b42ce1258⟩,
⟨649,0xd3767402020eb0708320180041,50,0x6f8a0d279231fcac21597192456206390c6f18dc4d2c1f0862d09260a249be13582b0c560cabf138326d44d800098f8b1f3055b8ab80ea619cc04dc36506ef0f900f108db919c0fb8019c474851d0b38421c283105b24b048a402d09af⟩,
⟨993,0x6c8b4db9a208c036819005a0208080032005,7,0x283406e958416b05620ac1957e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨996,0x69033a011807c03ac1c00c806002c0152098040010404001f,58,0x40e0a691872329c5be8ae00814055c98308c1119018305638aee164217f05db845008ae115823900572b080f780f68a0d28e65134a0500e001be565c65e159007c23724413059e233846dc9c1850616b22d9c9c2133419e402fc0098f8b1f30416c92c156e1d4c12f02499570⟩,
⟨996,0x1a40ce803e01d60e006403001600a904f0260100041,24,0x2b082834ac40a381976324cac80b342b2e137c9e193c907c818b42498c552b0c560cabf13832ae02d9c92c059c⟩,
⟨1150,0x2320f8075838019005a,17,0xa38141a2cd0ac20b3b2b1032ec64995902b2e4f0c9e48c552b0c560cabf1383⟩,
⟨1438,0x1b5007581e40d2049,9,0xbef146828d89b0136a2b0c560cabf1383⟩,
⟨1033,0x3c819c0c20550268110082005,3,0x102453c00c2⟩,
⟨1033,0x36440eb07002c014009d048821c10007903381840b404d024810403e005,14,0xa2594710c1c288c2e08aed0812562059d95832afc4e0c2d00142⟩,
⟨1033,0x1baad91674049619007583801600a004e824411008003c81c0092041,47,0x5f02e0859f0c1c0528a259419282051c4a38146d11622fbc204859e142229a868e159318de4e489b0136a26f85618679001400263e2c7cc105b2adc55c075308d12b102cec2d00b4e26685614ac1957e27062d9c2ce1087⟩,
⟨1033,0x1b22ce8092c39c19007583801900b0050027412208804001e40e0041,36,0x153e37946aa8b20154c17045c4059f0c1c5134acb8409141a1680ac20b3b169c2d60ac4137b25905614ac1957e27064cd05b38cf21f163e6082d956e2ae03a982ce1087⟩,
⟨1720,0x6c8c4960eb0700330100079030812408201f,13,0x12cc10602aa4419859f145816809be88d1289a51ccacb9590⟩,
⟨1959,0x3647a400cc83ac1600a904c821c1000790340160092038,10,0x653880b104c2ccc419919c236e51ccacb9590⟩,
⟨1720,0x1b23d20092c3320eb07003301600a904c821c10007902d012408201f,14,0x5710a1f14441e9c51f0c8417221ae09be13842b0655f89c188d1⟩,
⟨1033,0xd2067404960eb07003201600a904e826412208804001e40e0041,43,0x29c4304060c164817042d00aee176e29ac0ab9584141a1ae0a268d1c2b2e31b8ac8040927064e105b3859c210e544069093342452528ca570d8d1fc805840098cf21f163e6082d956e2ae03a988198f35⟩,
⟨90,0x69bb3a01010758320180041,68,0x15da17fc2e08a6a0c1c34705130c72141a51342d00c7f2b08565c5a70c922b1032ec65e0409294652b86c690331e6a3f901f20289026e1b281bf86ef0f900f103ee006711d214742ce0161210e01684d7919c236e48a49be158526b05618ac1957e27064da89b0050626682d9c0098cf21f163e6082d92582adc55c07530ce6⟩,
⟨311,0x2020f907883ac1b00c90580280122087,7,0x55108e18d7c1ec04dd49bd137b⟩,
⟨649,0x2c20c00400140082030010007c022005,9,0x33b0bd001e4a0493b9289851282831258⟩,
⟨649,0x70030010006102c0140082030010007c022005,10,0x9dc940700f217a019e051e0c100a242831258⟩,
⟨996,0xdebec8b58f9d012583800b00370100074032005,3,0x37006913c9⟩,
⟨1033,0x3645a6d06d0364192099,3,0x282881e0a40⟩,
⟨1720,0x3a01b00be05b82c01520a604c8258110036,8,0x103a536c7f614cf1c1238904081033⟩,
⟨1959,0x1babd7a6b235360c905c026412c087030810407802000e8050022005,14,0x9880d94160a3374535057916fa0b3c07c809500d0560c9eb1597⟩,
⟨2260,0x14007d03801800800308160082030010007c022005,8,0x14da2aa441803d607b00e681449258⟩,
⟨2479,0xc803341920a004e824411c088,3,0x37c07658f5d⟩,
⟨3946,0x43a0e505d02b814a08a,3,0x39ec8839360⟩,
⟨4041,0x1ec0eb06f03601ae0d0067831812c04e,5,0x10022a1a2a949bd92c8⟩,
⟨5528,0x73c1d60d0066832011804c,11,0x4a049370a6114b85418a77950c2a1a4d809bd12c8⟩,
⟨5529,0x92c2c0080030816c0a0020,5,0x60a0a5a14b82830bdd⟩,
⟨5530,0x34df9a212583ac1aa0c904e8258110087030813c082011,39,0x42408490cdd14f8556453594ac1b2838249879038092631fc26b0b390c102df4558060415dc56641d0899526f84e100b0801217ba32401ec144d2b2e5608ac795882b08560058b8fea⟩,
⟨5531,0x69bf34424b07583541920c104e825810e080030814009e020,33,0xa7c195629ac7b68d9420504c3c90c849318fe135859c860816fa2ac03020aee2b324df09c20d8a213e2f74648144d2b2e5608ac795882b08560058b8fea⟩,
⟨5532,0x1babd9183ac1aa0c9060827413209604402040e4061,16,0x1fea4ae863f8c6e17882f0066e90902ab252b08140e0d26f8563c8488ce6⟩,
⟨5533,0x6eaf6460f907a03ac1b00c906082040fa061,15,0x4bb4aa192a92a9e47bc90911fc257433846370bc817804df46731219⟩,
⟨5533,0xdd5ec8c1f20eb06c03541920c70608274102061,15,0x4848935954e1fae5570aad109a19563374ace930f2432330c7f50ce6⟩,
⟨5531,0x4960eb064831c13a087030808003c011,38,0xfd04e1097a32f0ace804e017e11d0ace159b0b0a0584009050620b63240ac403d82792565cac1096e2b344bfcac2109f1bc24e1055395801bc04e002cd137f1b4635002ce1087⟩,
⟨5534,0x359227e12585e02c00eb04001f40f206102c01500a004f,10,0x4180a6d10e429c0577052c26fa4e102830bdd⟩,
⟨5534,0xce8892c1d60ce04001f40f206102a0118042011,27,0x1ccc19a8757064e23a8294052b0a4a18d059c959e193a48a4970050620b656101ec0aa72b0050c0a2694732900565cac11380⟩,
⟨5535,0xf406a83341920b804e826412c087,2,0x6ca1094⟩,
⟨5536,0x49614e0a6033819807d03c01a80bc05c02d81640a8050027813409004600c004401800a,12,0x5441d7019a943905dc0c9c241852b0a4a2c98283105b⟩,
⟨5537,0x37afb2310e88503e01c007c83ac1920c105c02800fa04d02000b4022005,12,0xfb8258493092ba05b631b83ae00a502201d5c9bd006a⟩,
⟨5538,0xbf02000fe05902b813c06e02f,3,0x24903c1077b⟩,
⟨5539,0xbf02000fe07d03b017807601b,2,0x4788523⟩,
⟨5536,0x674449621d0f807001d60ce066032417008003f81f40c205902a011808002100f0070022005,43,0x56849e707330a0e23a8ad195a2164a2bb8ad006330c683154914938400b8290028303d8154e50a4a1814872b2e56084b70640071431fcacf158f2b1056109be0c9010604b309be92e000d429acac01380⟩,
⟨5530,0x24b075832418e09d048021c0c201e,71,0x2b1855a0a7c2b4033848ff11ef14d64b30acf930f18fe567866e90902ac05568aa114ab1cd805f8ace10371c1a124c1c506402b3642444b7159a162e563ca2683d825fe5620acb8aa72b083240ac1158027000dfc2ce050b0b343a989be137d26fe4e104fd05851b1435706a00da31ba200500b080121bc24b806f0050620b6427c8438bdd⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨5531,0x1bd7dbe89f84960eb06b03541920b804e826412c09004381fc0e406102c011804201f,26,0xacf92cc261e20c063f8877165c113459095842b004e00ab8156e06fe0e6022a937c26fa2d64290050620b64e1084f85c6⟩,
⟨5534,0x6bdb5360d606701840be01f,4,0x16422a982e085bf⟩,
⟨5536,0xe603ac1b80d5068033419204c,4,0x14ce49c09bd12c8⟩,
⟨5537,0x3ac19c0cc04801840a204c,10,0xab7157006fe4e001ec1580149e29acabf1383⟩,
⟨5540,0x67403300f807582e014009e04e826012008704001a00b4037,12,0x976122009a157026c04da89be15832afc4e0c0b08012⟩,
⟨5540,0x92c2c00eb06b035419c0c9050027412c090044021c10006102f01680b0020,41,0x871197851cc59095882b2e5610ac115802700569061c930f243a37787088fd529f652c0a83950a2b4049c0ad0883014da2b805388b7d0c1018309be816100244b808438bdd16b24e1084f8fea⟩,
⟨5541,0xb083ac1b40ce064829812409004401840b405801d008003e005,50,0x44311cb106032ecaa292a91c4a39c47bb915e0d9431bc4b883b1078c0f103ee007906660f601bf956e154c55c0ac408e922f22d68ac81582277251bcacb944a289251348ce11b724523a989bd137b26fa4e0862495862b0655f89c18c55⟩,
⟨5542,0x33a024b0cc03e01d60d806082e013c09804b0240110080034016806e005,9,0x4bb091204d09b0136a26f8560cabf1383⟩,
⟨5540,0x49616007583581aa0ce064827412c090044021c10006102f01680b0020,50,0x65e087228e62c84ac40cdd2b2e5610ac115802700569878e8e0918724c3c988121d1bbc3f54a7d94c82960541ca85127010602984ad08a6d1da42b805388b7d2b481820306137a26fa4b200b0801225c0416c8438bdd16b24e1084f8fea⟩,
⟨5533,0x19d107583601aa0c90638274102061,29,0x12ed24d649a4aa18fd52ab65568988109a213631b866e8bbf178831fcace958f2b10561064815822b0025b89c0137c26fa3fa86730995⟩,
⟨5542,0x1af6d37e6881f00eb06b03541920c104e8258110081030808003e005,13,0x4bd092603fc65e159c27922c84ac415972b083240ac11580⟩,
⟨5532,0xd7b6b273440eb06b03541920c104e8258110081030807c022005,11,0x7a002700bf2792124cacb959c2b202c8464a1588⟩,
⟨5543,0x1babd3769002000eb07403541920a604e82480f8050010004401c005,15,0x1b2873883b10fb8557403c909b27783374acb919c236e48a4753137d⟩,
⟨5544,0x69bb48010007883ac1d00c90530248062011,12,0x1ce2551436511cb07621f708ce11b724523a989bd137b⟩,
⟨5545,0x6f5b75210007a03c41d60e806e03601aa0c906382f012807c,7,0x4bb493495431faa556caad0cdb⟩,
⟨5543,0xb003e01d60e807003681aa0c9063830413a08704081840b405801d008003e011,43,0x4c40ad48bca277801e4ad40c6f177e32ec5ad15a716e22df4303033307b02a98ace08e92b4c42449148c492b0c560c62a8d8a1a80368c6e8959e16b24e106f00de12afc4e0c7f50ce62ae056740b08012⟩,
⟨5543,0x5801f00eb07403801b40d5064831c13a08704081840b405801d008003e011,30,0xaac95412136472c6370cdd0fb82efc5e2007919784ef019983d82b10565c55395842b0456004b895a726f44dec9be9382002437806730995⟩,
⟨2393,0xf8075834019c0c9060029813c09204081840bc046010007c022005,27,0x1b483b98f7718dc1de41d887dc177e0cac03c8cbc28604ef019983d82b10565c55395842b0456004b88959233846dc9c10995⟩,
⟨5544,0x8003f41f40dc06c035418809d,5,0xfd52ab44c4084d8fea⟩,
⟨2393,0x5801f00eb07003681aa0c9063827813a08704081840b405801d008003e011,50,0x36703b122bc01e463793bc177e2f2865d8b5a19ba56a05b88b7d0c0c0ccc1ec0aa611d25670ad30959251649acad3919c236e48a49be8c492b0c560c62a89fa1b1435006d18dd12b3c2d649c20de01bc255f89c18ce62ae056740b08012⟩,
⟨5542,0x1baadd484001f20eb07483701aa0c906382740f8050010004401c005,15,0x4ef066e00782b5031bc367126b2574457c9be95832afc4e0c0b09582⟩,
⟨5542,0x6ea849616007583541920c704e821c10206102c008003e011,55,0x7a09e4804e017e336c244955929605534aa892122b4c2dc45be860606660f60553121921222bb4ac4097116b45640ac1138218925618ac18c551a80368cacf0b59270837806f0957e27062c5c67309952b3a0584009130f12b2148028e905b0a0c2f74843909f⟩,
⟨5543,0x9f849610007e83e81f20e806c035419209d,11,0x47c88f7921225985538938155a2b50426884d930f⟩,
⟨5537,0x3d01d60d806a833819209d04801840a2011,9,0x15081fac568093810942b420f585700fea⟩,
⟨2393,0x92c1d60d5064831c13a09004381840b0020,41,0x126b2b4e56a066e8b7116fa1818ad095a6261e25641bf956e2ae0567467315a42b4a4df46c50d401b4637440b0801225c0421c5ee851d2b3c2d64290050620b64e1084f959a1bc03784abf1383⟩,
⟨2393,0x4960eb06a832418e09d048021c0c2058,57,0x1247267c49086708ca72b361134ac78b212b1042a8acb95842abc548864815822b0052ac9c010371c2255c0248896d2adc0dfc250039808aa1680320095926f64df4ab8937f13f435006d1816100244b808438bdd2b3c2d64290050620b64e1084f959a1bc03784abf1383⟩,
⟨5531,0x12583ac1ac0d5067032413a096048022010e06102c811804201f,70,0x3ab89060e662fc0ad10ab819c247f88f7883014d64b30acf930f065632f066e9487290050c059095882120565c55395842ab2557859c95822b0052b0a5593802af040dc70890912ae012444b6956e06fe18d4250062e07300ce82d0064026c04da89be957126fe058400912e011d41474914959e16b21480283105b2708427cabf1383⟩,
⟨5533,0x1af6cbb83ac1c00d5064831c13a08703081680b2020,39,0x42408490cdd14f81810aac8a6e295829ac704959f20704c3c2488cbc289a136859095882b2e2a9cac20b392b045600ace93802ae055b89c2157126fe35006d18161002437846f00fea⟩,
⟨5540,0xdebe90b3a20eb067029811006102f01680b2046010007c022005,22,0x71286cd18dc25b81d503b7076c1ccc3bc832b00f232f019983d82b102a9cac20b392b004e009de1430⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨5541,0x3757a6fcd1092c1d60d606a833819209d04b022010e06102c808003e011,47,0x49089040ce10b5e42a88f788302abc548896614ab2b3e38244a29038261e0c60249846d19780ccc26d0b212b102a9cac20b392b004dec9be816100244b808438bdd2b3c2d64290050620b64e1084f957e27063fa89ee9597⟩,
⟨5542,0x1a6ed1f870023c11005c0274132061028013c06e02000f8058022005,10,0x4af1028212225c43ee05ae128a01e41c10333⟩,
⟨5543,0x1a6ed1f870023c11005c027413205e02800dc04001f00b004401c005,9,0x95e205042444b887dc0b5c251403c8318⟩,
⟨5532,0x35edac9cd107f02c00eb07003581aa0c9060827412c08803c01840a004d010007c022005,6,0x53e060419565670ac40b21⟩,
⟨5532,0x6b274dd9a2125858028011e08803ac1ac0d5067032413a096048022010e06102c808003e011,51,0xf102f4099512e2567019d95a7149e569841814eb2ab24b30a5794ac2b42567c704930f207031fc249846d1648563c26d0b21192856208ce11b726f84df49c1016100244b805ee959e16b214809c2109f2afc4e0c7f508e92452147482d8506⟩,
⟨5532,0x375624b07583581aa0ce064829813a096048022010e06102c811803e011,68,0x268e45788af8e242120491cab314d22ab225804af0e6c295a52b8a5610280912124c02701c6060a45403a290910d941dcc4b883b10ef20f103ee007906560ccc1ec0aa62b3823a4ad295702b485134a18140a27ba4ef0acb919c236e3a989c10d8a02c200485ee88ea0a3a48a4acf0b590a40141882d9384213e55f89c1959b⟩,
⟨5537,0x6f5f4dda3f0e002e013a099030813c06e02000f8058022005,4,0x2b4c4f749de03d8⟩,
⟨5540,0x37adba9d3707f81f20eb05b80fc06e01f,6,0x8ff0ce012e216bc2d71382⟩,
⟨2393,0x24b07583541920c704e824010e061,78,0x71286ca18de25c41d883c6078801e49dc93da06305690ad091ef106053acaaf12cc295e52acacf8e0920704c3c249833307b032ec23684ec154c55c059d0aed16b05620474917916b45640ac1159c06fe5674acd89591fd42c5c8ce11b724524df49c10c492b0c560c62a89fa1a80368c6e8816100244b805ee851d2b3c2d64290050620b64e1084f959a1bc03784abf1383⟩,
⟨2393,0x12583ac1920c704e824010e061,46,0x712115e0d9431b81d883c60fb801e419983d8074c0dfcab71570277823a48bc95972b005640a678aa62b084bf87c112ff12b21474acd109f20b614188ce11b724524df09c215832afc4e0c6c500121a8037446f08de0⟩,
⟨508,0xd63e74049421c08c03601920b0054829813a096044021c0c205a01c007c02e011,18,0x65e0aed03f8457c27084500114013805f8e241c1a1204a6794ab002425d092c1570⟩,
⟨5530,0x36479d012505801d60c905802a414c09d04d022010e07003081780a0020,15,0x36905be8ac70c1432f09530e251eee31b86c50161002449604cb0974⟩,
⟨5531,0x6f5f645ac7cd103601aa0c104e826810e08003081780b4050020808003e017,10,0x84c8da40c1004002368aed162e00489e4944d⟩,
⟨5532,0x16006e836c13a08003081780a0020,3,0x182884e8b7d⟩,
⟨508,0x1bd7d3709281d60d606482c014c09d04d025812008804381c00c205e02d0140070028010007c02e011,29,0x4d315da04ec07f84931b4856707c1159b2b3407f0ab806ca22f246708db922926f8560cabf13831b1405840091258132c25d09e4944d⟩,
⟨5530,0x3649ac9cd104601300900308168082005,3,0x136809d8493⟩,
⟨5531,0xd3789282c00f107583241600a9053024811006102f01680a0020,12,0x1672182065e12a61c4a3ddc92c099612e85620ac21580⟩,
⟨508,0x37ae24a075835819c0c9053027412c090044021c0c204f023008003e011,39,0x182884e0b7d1b485668ab806cd2b3631b8ac415842b0007f0295853806320c603e007b0075e0f043ee032700f20ccc1ec05bf270836280b0801224b026584ba13bc27924f74a18144d⟩,
⟨5531,0x66881d60d8060827413409904b0248120088,11,0x1558a4a8e69295840a070490371fc83a982c29091⟩,
⟨5532,0x1ac9d370928230110075827412c09204802200c202000f806c022005,27,0x1e456603c403b04d2047484bc009c02fc418051c0276124c09a159a2b3614e09c2016112e849602e4957022f248a48db919c⟩,
⟨5533,0x37afac9d3703ac1b40c9063827813a09a048021c0c2011,41,0x126b1efe3f54a5e14b91f8e4c3c92e909c197847c49a4008d09c22094418013b092604d0acd937c1b1435006d18161002425d0848925812b24f24ac4157022f248a48db919c1fd44bfc6f09384⟩,
⟨5533,0x1bd7d64e9b81d60da064831c13c09d048021c0c2011,40,0x24d63f4c906930f24ba427065e11f12690138441288300276124c09a0e0d2a9c52b4a5894b320ce56747f512ff270835006d18161002437844ba125812b24f24ac4157022f248a48db919c⟩,
⟨5537,0x1b52d91e9b84941e00e606a02500eb07083781b80d8066832418e0a60500220022005,19,0x28c61986ce197831b8712125d24b826e093590d624d04a809b0136a26f44b204ba1258⟩,
⟨5540,0x364624a0ff05e01f00eb06f01840aa037,16,0x267c329c4300ce112f62c2842a0cbc18aa4df09bd937d12e84960ac79590⟩,
⟨508,0x6f5c1d60c90638274120087030808003e011,86,0x47488f90788243c58b0b19122e177c6708cab24c047f866195a415dc13cc2d7083923de20c09a415a11d8c3ac4a9514d22ab25418a4a955e20f041dc73494ad295c52b0a55959b2050382481b8fe42b342d98ace959c2b2855c0642159022f23250ac41580154c2a9c0fe148028e64fc09ee93c9277846708db92291d4c4df09c2157e270627e86c50d401b4637440b080121bc237804cb0974212249604ac85c9⟩,
⟨5532,0x19d012503ac1b60ce05c027412c09204802200bc050027811806e02000f8068022005,31,0x3b187589495152239a4a560a4220503824193809a026850b49e2941e27b44f649ec03190b5c20e48ce0ea602c225d084892580b9255c01998b66⟩,
⟨5533,0x10007583841bc0dc06d83601920bc05c028013a09904b0248120088,13,0x12a01d8c4358a4a8eb12a5a52b07348e6b1c123f908ce0ea6⟩,
⟨5537,0x6bdb58e0d606a01840b2019,3,0x2bcc26b04d3⟩,
⟨5532,0x35ed9d012503e41d60db06b033819209d04d8258124090044018409e046010007c022005,33,0xa42064e5074a1513c302740228ad084932b3a497484613481060567083c107716cc4c28ac1816112e842442e495702b3c55f89c183d8066614e090c9258⟩,
⟨5541,0x8941e80d806a833419209d,4,0x1faa49c084a0fea⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨5532,0xd9167404940f9075835819c0c904e826c12c09204802200c2046010007c022005,35,0xc9c521942a16b04ed827281c6027401a853515a5009c124c70694ad29664c3c83392fe2b3848a4ac1816112e849602e495702b3c562c1ec0333154c5620abf1383⟩,
⟨1533,0xdeb09281d60da06b033813c09d04d825812008803c81840bc046010004401c005,39,0x29081938b5c283a50a82fe93c3027402282708cdc09264240706955c295a52d4a59906725fc25d08489258190a324cac1957022f2560891491b723380f6055315882b20565cabf1383⟩,
⟨5542,0x20506701780b4050027813008c00e,4,0x14840c9ca0e942a⟩,
⟨5543,0x6ea84080eb06f03701b60c9060827412c092048022010006102f01600a0041010004401c005,23,0x31bc92e03c12b3a40dc8460079027618209db13c3288e560cabf138302c24244ab811792b0448a48db919c⟩,
⟨1533,0x37ac24a075835819c0c904e826c12c09204802200c2046010007c022005,47,0x497cace8ce0269040a081b85ba08d604e818c83162b4c4f5cad38b3a20f041dc5b305fd1976567029c158602c226584ba109124b017248bc9582245246dc8ce0c851926560cacf158b07b00ccc55315882b20565cabf1383⟩,
⟨2454,0x1af6d63e7401b60d6067027813009003081780a004f023010401c005,9,0x15a6278604e809d95a116cc4c282499570⟩,
⟨5532,0x3645ac7cd1033813006102f01680a8050027813008c041010007c01c005,4,0x27860400ad30aed⟩,
⟨5533,0x6ea84080eb060829813009004401840a0041010004401c005,23,0x38946378cbb0d940f0427081d500f204ec9db13c32b0c560cabf1383009c124cab811792b0448a48db919c⟩,
⟨5532,0x36459a212504781d60d5067032414009d04d02600c205e0280130096046010007c01c005,26,0x95012682690542023594ba062c0c647e3852b2b3849c084a0a6a26f44b20ac189742122496055315882afc4e0c58b8fea⟩,
⟨508,0x1d60c90638274120087030808003e011,46,0x2728b580274290cace038f064e4f5ca15159d25fc2658249959b0bfa0ccc1ec0aa62b3c55c0ac4158b22f25640ac1159703f817248ce11b72452560cabf138313f436286a00da31ba205840090de11bc025d092c0959⟩,
⟨1533,0xfc03e41e20d806a83241820b8,4,0x2424498495d130f⟩,
⟨2454,0x6a01e20c906082a414c088,3,0x38908af1149⟩,
⟨5532,0x6601c20c9050027c132087,4,0x1c22410069d8d9c⟩,
⟨5533,0x8841e40e106d0364192092,3,0x3e0c95612aa⟩,
⟨5543,0x69081d60a803880c4050011,6,0x3ba069f07740edc8ce11b7⟩,
⟨5545,0x6eaf3441c908003841b40d806a83401920ba050021c0c0011,25,0x159c20b8124c82d838412e80b302ba009500d0030066e855a261642645be8baa2a5652d8a5814fc29fc00489eb1597⟩,
⟨5543,0x1d60a803880c4050011,14,0x843859c0ab4147428b105b0a0c25d047503c12b4e48a4ab806cd⟩,
⟨5546,0xf004001c20db06c0340140060,3,0x4cac5d50bab⟩,
⟨5547,0x43a0f207503a41920a9,3,0x4d3c8ac915a⟩,
⟨5548,0xd6384641e006802080a4048008,7,0x1bb41138c6f27da565c9e313c9⟩,
⟨5549,0xd6383a412605a,3,0x565c5ab0fc2⟩,
⟨2278,0x49417a03f01f00f603a,2,0x4730cd1⟩,
⟨5550,0x10007e83e41d00e1064830413a093,8,0x297855447cf921221184ac090c93a0⟩,
⟨1763,0x1b2313383041500a104981c403200b,23,0x16141b306e3057855c03d882ac05740aa015382b012e8416c7cc13bc2b2e5640ac015841f86563432004f0⟩,
⟨5551,0x8f0178082037010007c03200e,3,0xc6022785ae⟩,
⟨5552,0x1bd702e010406e02000e806402200a,6,0x81a0012a4f249eb0415⟩,
⟨5553,0xdeb899c126071014808003200a,5,0x28f0dda25d082d8f98⟩,
⟨5554,0xcd1047823009801f00ec070037010007c03a00a,5,0x1019006bc2278493⟩,
⟨1702,0xea070036015006002080e8050019,7,0x1a98ac684c2176c560cabf06d3⟩,
⟨5555,0x69bb34411806082a014209804881c408203a01b80a003e019,29,0x3ea0a2015f0576959027a2565ca02940a06e4264026983e00d4c1ec432004b81e8c0d502278b4d092e0d981ee06d10d9c560cabf06d3⟩,
⟨5555,0x34dd9a208c03041500a104c02440e204101b807c03200a,22,0x7e115971f164f7400995b2019056ccac1957e0d881b4c12501f6089e16b832004b82adc0d981aa03dc⟩,
⟨5555,0x1a6ecd104601820a8050826012207102080dc03200a,28,0x280e4fb42b5021501e2043c231046b169a00040ff01fa0346092837686d127000da0ad98640097026d01b3035407b84d207a309be⟩,
⟨1763,0xd3766882300c10540284130091038810406e019,13,0x12fe2b061b8c7de0fbd1f7655f815a82bb2b664d207a309be⟩,
⟨5555,0x1a6e010007402800b,8,0x1f84565cac193d62afc0ad415502bb⟩,
⟨992,0x1ac7cd1046013009303080f006e02000f8074032014,17,0x3e90afa144057504d307c0125c22784b82b1a4bf87de8fbb1f784f58acb8fc2⟩,
⟨5556,0xd63e7442000ea05b82c01520a604401840b405902b0150090019,11,0x38806580a0d2b0832f026d0aed2aec55dc5a684e1⟩,
⟨5557,0xd9184001fe0ea06c02c01520a6044021c0f0070,7,0x38889aa91741a5838a46368cbc⟩,
⟨5558,0x6eaf58fa6ece885f82c010007003681b00c105802a411008703d01e00e406102f017009004101d00c4040017,24,0x187c37145068c842b084e5cac415b515c03384305092c0f641f28ac3157608d611c49c00c581b9247bc9a409be⟩,
⟨5557,0x6f5f757ac7d37674734411808003801820b0054826012208703081580a804c02080e006402000e806402e008,44,0x187c37147ae8a0d190829a8ac213972b1056d4670899313201760adb052e0a600fa82be83ef16cc2d80ada04e1169a07c80fd1586082a15ccabf157608d64e0062c13d628145134a438d351b9247bc9a409be⟩,
⟨5558,0x6c8c428100075032416e0b0054829812408a03e01e00ea054,10,0x902917826aa39c46070e7622be2c0465e0ca3⟩,
⟨5558,0xdebe9bb3a39a208c04001c00c105802a413009103081040760370100074032017,58,0x1b5056d183c21e44c88c102b6c4fd05740ae7080e0b3c05a0a0d00a80134134824d1b9256d467915842b203e2c5770aed15d40fbc3be0754097055b8229940a28e6033c07c93d6000256cc20a81a80ae61c9c1ee15782aee3aa49c00c5808d611948f79348137c560cabf1576⟩,
⟨5559,0x37ae24a08c02280b005401e00e806e02000e806402e00a,12,0x58c013420381c3051a12e020a8453089e00040d413d6⟩,
⟨5556,0xce8e5d849411c08003a81600a904501840b2041010007403200c,23,0x56d069e8dc9141a33c88f795841f164d205770aea167c0b3416604150ae655dcac1957e2aec134c26b04ca⟩,
⟨5557,0x1bd7d37674734410007003041600a904c024410e06102c8130082038019008003a008,25,0xc472724387c9cb8cbb2b2034d4ada8dc927003160ac315832afc55d85a684e109a613580ff13c9092647bc9a409be⟩,
⟨5556,0x37afa6ece8e6881820a905082600c205902080dc03a005,48,0x1ff8538090291282aa24d548a712fe19683ed87df8fb41f783ef47dd8f8b19e456d423291ef26903d18239037f03fc01a002680f9097026c44d985732792560cabf1576169a1384ada13801d524f584d809b4137c124cab70640⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨5556,0x1bd7d3767473440c1054828413006102c810406e01d,39,0x32c08f78a0d2690561097f02831e8c3f0c7df8fbc1f7a3eec0ff037f1f1606a00d00013000256d026504e1169a55b84df09b4136056cc20a84930c804f24abb8ea92700560cabf1576⟩,
⟨5556,0xdebe9bb3a39a206082a4142098030810406e01d,20,0x2b6c3d18adb813b019e00040d204272b683aa425c09be136826c02b995b3082a124c32013c9⟩,
⟨5557,0x33a19a2125046014209802c010402800a,7,0x409d81a4166e190025e0493⟩,
⟨5558,0x19d008c030414204100e8064022007,11,0x167085801a7269007f8418018f0340190020a89be⟩,
⟨5560,0x19a208c040016e0b0054826012608803081680b203c01b808003e01d,15,0x32c09c18a0f2afc560c1f00aeb1f7e10545a684e109a613582650493⟩,
⟨1252,0xdebe9bb3a19a206082a4142098030810403a004,38,0x5ac044609c84cc044b089519e43e2cadc0510062a16b80c7028323de20c00ff1348034e3d181b4037f2b6c0004009156e136826c025e057327ba56d49e495b30c8026f820a8493⟩,
⟨725,0x37afb22ce866881820a905082600c204101b8074020009,64,0x24e234c8719930a29fc37147bc8e24187c37246420cf20f66129062d0eaa27063d74507957e1f1629b0ac183722b7015f059e82d5059a0b30203804d00a803e427215802b0856204da09b00ae650285a68283049a56c82d713dd09780da08f793481e8c0dfcab704d62b6a4f2415513d60c8026f820a8493⟩,
⟨882,0x1b23ca404702000f206c03241820b705802a40f00610100074028009,11,0xb3c655804d2ab4004c7158ea622be32c01418cbc⟩,
⟨882,0xdebec8f3a19a2ca403c81820a9050826012206102080f803a009,45,0x14d41b0055448b91356229c4e0c506958415dc32101668407009a015067904e4088c28381b904bc0ae6093413491ef26903d1826984d62b1a38a465e04e1050626c05a695b527920aa89eb0640137c105424989b4⟩,
⟨1094,0x8e01840b603c010007c03a014,3,0xfa42be8510⟩,
⟨725,0x1bd7ce866881820a905082600c204101b8074020009,33,0x15832b4255f85ac84a426364cc098703721f1656e0ac682d5136826c0ada93c905540a0c2d711ef26903d181bf956e137c11181b413d60ae610542498640⟩,
⟨725,0xdebe7433440c105082600c204101b8074020009,52,0x2a9c55089090f55274033741678a6a009a03e495d001318da1b1036706e3141a5600ac20aee19785640ac68f8b15da0f80ac1957e0da60b5422304d609a613844d889b4136015cc5a695b5279226f8126824a05544f58320041509260dfcab70368⟩,
⟨882,0x70036015006002080e8050019,3,0x1b383530bb5⟩,
⟨1188,0x37af97612503ac1c00b004881800b204802080f807402000f8074032009,44,0xabc1ea83e40cbc18dc137479502cd1b920134679001319083e2c9ac8a0d17222e805db15842b062edcabf08e927084e0c9be136a26c03a9891491b7233812f0a0511ef26902ed41b9024a05544f5820a8b4d⟩,
⟨725,0x37af9d0cd1030414209802080dc03a010,50,0x5078cb02b0613505d00ae11f162c8c28800132b5e0c5444a018e172a563400084c2098603c42520372176a47bc16a824a050656c89a401f60b5c113c1f90f4606d00dfcab709b4136012f09ee8b4d2b6a4f2415513d60c8026f820a8493⟩,
⟨1188,0x1b230fe84001e80f10750360170078,7,0x4dbc9090cb82a9c5568aac0cbc⟩,
⟨1404,0x3649ac8d6389282fc10007503601780b805b82c010007803b01c00c205e02e81680ac05402400f805001d,29,0xf7d1ef21b4c9989205256e283cabf0ce126aa29a8496136125ba334491a12360b0612909d00cdd18da32f0ac80aea0af82df42c00577⟩,
⟨1411,0x364610007903a81b00cd06482dc1600a903f01f00f0070,10,0x8e1154f254245386708cdd22ba31b465e1590⟩,
⟨1702,0x1a6c08003e41e40ea07303601920b705802a4124088,4,0x26a83de4714915f⟩,
⟨145,0x1bd7d90eb1b3440ea06082840c20590208074032011,67,0x533c7438f79132c4a8461f0c3d197c1a9869e8d4f1b9233c87c580910b0624b0293890206a6130050401c6011011c8536046b08e247bc1620ac91678160059e81fe011803e40468068012a013800095b618b43aa8abb0a0f2afc560cab709be136826c02b993bc27925028a4382aa27ac190020a83dc169a138426b04ca⟩,
⟨1411,0xdebec934d81f907c83a81d00c105b82840b204100e8064022005,34,0x575009119e212786cb00a601300230418008d2ae03aa8abb09be136826cc4d804f0169a11c80ff0aef059a01a0584809527ac07b09e486400978013820a9551⟩,
⟨1702,0x37afb2413387e41f20ea074030416e0a905081e00b204100e8064022005,45,0x57c01102cf059e84ca01e202987548cf11b2c1c9c4df09b1136826cc4d809b20ae62d34a05148708e45600ac20aee2aa22ba8ac1957e0b060b3403401ec0c8012f020a8b09012a4f58418047108d607f89e4804e⟩,
⟨5554,0xdeb899c0820290100064022005,2,0x6b83af⟩,
⟨1411,0x1bd7d92099c3f20f907503a01820b705081e00b204100e8064022005,40,0xaf8022059e0b3d099403c405306d12b641a982358471106026f84d889b4136026c82b98b4d2814521c0ff15802b082bb81668068161202549eb01ec2792190025e004e082a560cabf0583⟩,
⟨1702,0x13309280ba059,3,0x2cf85dd9348⟩,
⟨5555,0x37afb25075030414206102d01640ac0540208074032011,6,0x48957015da55dcac68aef⟩,
⟨1404,0xdeb83a81820a103c01840b204100e8064022005,39,0x55d8ab8157e0122560c2be0aee2b66022059e0b3d099426c44da09b0136415cc5a6940a290e2bbc1668068161207b025e041508e211ac0ff13c9009c56c832011ef0d4c02549eb09be⟩,
⟨5555,0x6a734da10007502dc1600a904381e00c005a02c81580a8048,9,0xd3d1960323c50689ff169a2bb4ac1957e⟩,
⟨1404,0x6f5c1d40c105081e00b204100e8064022005,51,0x480c90a058322e831b40e795b3197833c87c584690da23aa4aba158015d42bb4ac2158315dc55f8abb9576014c42c024f057c136226d04d804f0169a4ef00f604bc059a10540340b092b641900227883003fc4f2402711ef0d4c02549eb09be⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨1404,0x37ae0ea06082840b204100e8064022005,72,0x20403fe89aa8d4f250837780e811c429a0533ca7f15421c4839c46ec8d3d1b9233c87c5846922bc4a983688ea92ae831b4ac00aea15da5610ac18aee01c055f8abb9576014c42c024f008709c215f08f7844f2b6420c03530b0908e40b3404a81ec03fc50289eb13c9277819002c289be136226d04d989b0136415cc278041509782d340270068⟩,
⟨1411,0x3c81d40e806d03601a00c905b82c0152087,2,0x6e28dc9⟩,
⟨46,0x69b33a00e1050818009004101b807c03a005,22,0x1702a0066207149dc83bd278c4f10034013501300138320083918b40aec249903206fe3d24ab71570⟩,
⟨5554,0x1a6cce8099c1d40e10608284082004,56,0x152a2aac5c28add064206e015102f3038a075861384c0077a4d602878c472b5e0c547e09408277251689eb95971f6c4f1c9e313c327923e2c0cc018f2b6c34280098001002419008f78eaa18b40aec1bf8f492adc15cc2ad108c089e124c81915700b5c16708580830⟩,
⟨46,0x1a6cce8099c1d40e106082840b2041,31,0x8419889cc038a4ee401903bd278a4f180170068026a026002715b2082a0dfc249859c0ab43d2481910b021182f783200839106055b8ab80c5a⟩,
⟨5555,0x22010e01800b804001e0088030010006,3,0x5ac0e601c5⟩,
⟨5560,0x5e00f2074033812406e019,2,0x43484cb⟩,
⟨5561,0x1d00d8068032811006002d0120030010005,5,0x42005b80074327864e⟩,
⟨5561,0xd8068032811006002d0120030010005,5,0x2d90036247421195b9⟩,
⟨5562,0xa003000f207102080f0060020,3,0x176c468899f⟩,
⟨5563,0x46019807903681b00a90500264124087,7,0x3e1c6cf0fe61c22363469d1033⟩,
⟨5564,0x6c842920f80328184092041,6,0x4bc0cbb28e2565ca0d141c⟩,
⟨5565,0xe703b81b20d7068033c19408e,3,0x3bec9891294⟩,
⟨5566,0x19d012585000f206102080e006001d,5,0x5db0c4e26442b989be⟩,
⟨5567,0x6d484ce0eb06d036419209901c00c0052005,17,0xbf0117051cc39206790d22565c65e07a62b2041042048b4d26c04da89c18830⟩,
⟨5568,0x6d4b64624a07582dc0f203701800a4048014,12,0x18200fe0321072418aa4d809b5097424b04fc0acb9590⟩,
⟨5568,0x6c8c4940eb06d03641a80c805b82640e403701800a4028005,19,0x1c2408e8a0d2b084bfc8238c7f2b804fc0acb95902b1e4e0c9c20974021e5650642137c⟩,
⟨5568,0xd3709281d60e006d03641a809901800a403a005,36,0x1ec1d1410a877311d216b8344877a0bae15b402a8569132a28285d095c0233846dc91491ef101c56fcaca0c84080c043c06005732b0655f89c1937c107220c09a40974⟩,
⟨5567,0x1b2213389282520eb06d036413203701800a403a005,31,0x32ec822886a2b8026545069048174256fc9b0136a2b0c1bfc4ba15802b085620aca0c8428e04fb4ac98c832b2e4fc09be0c922b0655f89c18b4d⟩,
⟨5568,0x364424a09483ac1c003801b80c003a005,19,0x3d814f85ae0ef4175c2b68569132a2ed862a95832afc4e0c02e057312e84fa8a0313ec⟩,
⟨5569,0x1bd6d9105e02000f807583841b60be0340160082037,21,0x155e2ab048fc99b8ce0265826984c4085726f44df46428c9226142d9865d95862b0655f89c19597⟩,
⟨5567,0xd91099c494129075836416209901b80a403a005,25,0x7252b8232ec82495bf169a56184dc09b724b051c09f695931906565c9f8137c1924560cabf13832b801bfc4ba07dc⟩,
⟨5546,0x1bd6d9109282f00eb070836c1b00b104c81e406e029,41,0xf21254c3d7cad5152a29b052b4a570db223de2eec5068b3a144e57043928cc3233846dc4d809b8136e25d092c07271a1255b8ab813802b005610ac415931906565c9be0c922b0655f89c18b66⟩,
⟨5569,0x1b2212506642520f9075836c16e0b104b00e006e01d,36,0x6fe16481c8855e0bb026a04260cdc19c049808ff15592abc52f4a5614ab0fb826dc92c0c851924560cabf13831a1255b8ab813802b005610ac4057312e84fc0a0313ec⟩,
⟨5569,0x6c884ce24a09483e41d60db06c02c413203801b809003a005,51,0x26a052905d802860508506884c005a0a0c6d80ce0072247f01bf8ff21a683f142400e112b8236745ef11ef136026e04da9258190a3248ac1957e27063424ab7157027005600ac215880ae625d09f8143d27a24faca0313ec2b801f702780b66⟩,
⟨5570,0x24a09483ac0c203801b80c003a005,15,0x3d814f85ae0ef417482b68569132a315402e057312e84fa8a0313ec⟩,
⟨246,0x92825208003500e006e0300100074014005,11,0x3d814f85ae0ef417482ec057312e84fa8a0313ec⟩,
⟨5546,0x24a09483ac1b60b104c80dc05201d,26,0x65d95c12b545618ac1957e270651c09f6810f2b8056fc5dd95c20dfe25d03ee00121a1255b8ab813802b045640acb93f0⟩,
⟨5569,0x125084007402000f0074022005,5,0x2bf00d015cc4ba00c0⟩,
⟨5571,0x6f5849414007582dc10207101e00dc052020,12,0x195426802e6899f12e849606428c932b2e560cabf1383⟩,
⟨5572,0x92842011008700c004001e00e8044010005,5,0x77c2b66570400a0068⟩,
⟨51,0x12504a41d60b101b80a404001d,67,0x5420a9580ab175456fc4e889e115c000ccae2001a039a2df40278068012a0dfc7ab0c702b8603d862a937a259056184d809b824b015cc9f693b027d44f449f593c727744fb8a0313ec2724560cabf138326f80ad88ce1229236e562008780c02b8047bc5dd95c200243424ab7157027005608ac8159727e01bfc4ba07dc⟩,
⟨51,0x9282520eb05880dc05201d,34,0xa558d241ad8167069a15aa06fe15703160391006647bc5dd95c02b840048684956e2ae04e00ac815822b2e4fc091495832afc4e0c3ee09b024b01bfc4ba0585⟩,
⟨5546,0x1b7e09403c01d604902080c0052005,4,0x18e61c28093811d⟩,
⟨5567,0x6c8c4ce24a07502000f207203500c0052005,8,0x17c21b7c094097424b020c0acb9590⟩,
⟨5568,0x4a00e206701b80c0052024,2,0x321071b⟩,
⟨5570,0x6c8b58e093,4,0x25fc3ef07de8fbb⟩,
⟨5571,0x3647ac7d4d84001f20ee07503901b00c905b829812604e,10,0x88e154c251248149018aa626aa3ee87df0fbf⟩,
⟨5572,0xd9184001f20f207703a81c80d806482dc14c087,7,0x4470aa60de4240a480c9aa92b9⟩,
⟨5573,0x364610007e83cc1e00d805e02e0158078,3,0x55348c08cb8⟩,
⟨5574,0x8741f20ee073832416e087,5,0x111c256e37909028dcf⟩,
⟨5575,0x37afb4ed90899c49408003c80c0052005,6,0x5f981280dbe25d092c0830⟩,
⟨5576,0x5f825008003f819c0bc03e01b80c0052024,4,0x125430744450642⟩,
⟨5567,0x364626712504a02020ea04001c80e206a01c00c0052005,16,0x2621a1c66e811824c81c6065e0be12b7e25d092c15c0021e20c0acb9590⟩,
⟨5577,0xd9184001f20f207503a01b00b7050026412c088,4,0x296055447089203⟩,
⟨5578,0x1b2313384a01d407203500f00700300148090028008,9,0x40118001a1c5f0821f042a0874acb9590⟩,
⟨5579,0x2000f907b03c41d40e1064830417c0b8050027c126091,8,0x1e5e4334aa614ec256648287ab0fbf⟩,
⟨5580,0x337597704f0270082021,5,0x55c0b341560ab71571⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨4408,0x3d00f807803a41900a8,3,0x4d7089c9138⟩,
⟨5581,0x8741e40e106d0364132092,3,0x3e088221046⟩,
⟨5582,0x19d107f03f01f00f305d02d8150080,17,0x88b0e4832f0ac813972b0655f841486d12aec4d8c9b6937926f85600ac21399⟩,
⟨5583,0x3320d006603041520a0048823811a087,6,0x6a60edc292a52b0a5194ae⟩,
⟨5584,0x4941fa07f03f01f60da,2,0x6650cd1⟩,
⟨5585,0x13f07381bc0d0067832818c08e,2,0x54e8ac5⟩,
⟨5586,0x11808941fe0fb07203781b40d806a031812c092,6,0x98d100226a83e109ca937d⟩,
⟨5587,0x1a6e12503ac1620ae05602a013806801c00dc04c005,8,0x66156808c15700d9445e43ee1229⟩,
⟨5588,0xf807581f40ea066,13,0x159318fe2fbc64e8c0b26c04da89be15862b0655f89c18c86⟩,
⟨5589,0x8003a81b00c105f02dc1600a004c8244110087,12,0x219a3464a7594a3292a52bca5714ac1c2238386ce91f1⟩,
⟨5590,0x6eab751b21,12,0x2afc4e0cac18c47192632606260c82183830a49cf1595⟩,
⟨5591,0xbe05b010007d03981c0078031,8,0xe7c1d3c53f0913121e30246430c88⟩,
⟨946,0x34dc0c00480100062029,6,0x1bf956e076455c04b88970⟩,
⟨5592,0xd1f01c4062029,3,0x1cd436c06d6⟩,
⟨5593,0x4500f706f83681a8092,3,0x3e1498b9394⟩,
⟨5594,0xd360300174040,4,0x1208237cab50974⟩,
⟨5595,0x36480c002b015008003b,9,0x15842b002bb84b885251208141882d8974⟩,
⟨5596,0x36480c005d81580a8040,8,0x2b085600577097016ca48b04ba096f⟩,
⟨5597,0x3200d00500244116088,3,0x37c07450e89⟩,
⟨5598,0x3d81c20de06e03601ae0d0063028012c060,3,0x54a88010ba9⟩,
⟨5599,0x9282020b1,3,0x26e092c0974⟩,
⟨5600,0x1a42ce883ac0d00410148064014005,3,0x8b4125010f⟩,
⟨5601,0x1a6f06701e40e205e026812801c005,7,0xcb85378155154e5600acb9582⟩,
⟨5602,0xdbf6c8c1f80f003d01e40b804d,8,0x15042da8a400c7519ba565c6389590⟩,
⟨5603,0xd9269bf37424b06c83240c0018,6,0x248104017602ed4ac21580⟩,
⟨5604,0x12603580d804e006,3,0x5e06100785⟩,
⟨5605,0x5e00f20740338160052027,4,0x11801a3838e0700⟩,
⟨5606,0x3649ac9cdd036419209b00f0070036018,3,0x40f823a050a⟩,
⟨5607,0x3649ac906e83641ac09b,3,0x4bfc9839077⟩,
⟨5608,0x337424b06082c415203a01700b0050010,5,0x122b06fe23a87a6836b⟩,
⟨5609,0x375626612503f80d601f,3,0x16f05dd8974⟩,
⟨5610,0x6eac1fc08103c81ac0bc03e,3,0x32944938ce1⟩,
⟨5611,0x13f85300de06c027813408800c,5,0x2e514902abc54992e0⟩,
⟨5612,0x69bb3a210006802f011c0400140078038010,21,0x14eb12c052908a80d4c1e9a0d90abc86d112e055d41bf8cf21f16142c28315741f303a6482d8974⟩,
⟨5613,0xce8092c03c01c,4,0x210e15682ce1570⟩,
⟨5614,0x69b84960ac048823c03c01c,15,0x423c2ad11790b3435506a98cf21f16142c28315741f303a6482d95ed⟩,
⟨5615,0x1a6e08003401780b0050024411c0400148078038009,16,0x12c053ac81b94a408e837ec13682830a0c416caba09702af255d4af68974⟩,
⟨5616,0x1a6ed1f84001a00c105e02c0140099048823810e040,6,0xa5194ea1bf6258069a1037⟩,
⟨5617,0x1baad36e5d81d40da068030414009b047019809a03d01680a4020008,36,0x1f02529471c0dfd1bc80df065d8c6f141a1c6438c07042b72051c5f98c162b08311cac40c1a183656403b08661060c1d583a58cf200263e2c7cc0e992b0c560cabf037f⟩,
⟨5618,0x3757a6ece887002000bc05802bc14008103301900c2040,10,0x5e28ce117d846b890c896412c025c0abc9575⟩,
⟨5619,0x1baad37674438013608002e81600a0033810007a029,17,0x8290de832ec4a291f1243225904b007f3124025c0abc95752b0c560cabf1576⟩,
⟨5620,0x69b82000d0058019c09804001e80b403c010,75,0x3bb082e11ae1a724b5484b8cc71bf648d091b94a42ab25548a5894bd29d653a0a7395f325b84d945fc8c4722f229a89c90b650a60562061405072b2056589e513f719b8565c9f513f001cc30a45fe87540ec21d2c3ab850a2700004cac315832afc55d8af604742be057b83b2836406fe55e4aba8cf21f16142c7cc0e9912e057b449015740a0c416c4ba056b⟩,
⟨5621,0x19409203d01680a4010005,7,0x56e438201440cc20c183ab074b⟩,
⟨5622,0x6f5b4dc10006802c00cc04001e80b403c010,68,0x87e223823913f719c006049f511ae1b9c08d48bc8829197641c44a291f1243225904b014eb294852886fd8de406f82834afa8bf3182c5610623958818365758ac815970ec21fcc467874b270033c8abc95750028004c7c58f981d325618ac1957e2aec57bcaf615ee0eca0d904b815ed06fe142c283105b12e855d02b58920⟩,
⟨5623,0xd3767472ec10007e83681a00c906202f01600a004701a80d20660320100052010,35,0x4d8438f90f417d84d3c90e910c1f0237904b00dde1c6253aca7d94a529485288a500dfb06f833c87c58f981d32416c4ba15792aea0dfc5f513802b0655f8abb0c39⟩,
⟨5624,0x1ac907501a80cc064,3,0x2f8464a1588⟩,
⟨5622,0x34dc10006802c00cc04001e80b403c010,63,0x32486420c6d18823d54aa194ea12c0486453507070e18050850695842bf057dc66e9392188e30e44f08bf317d4087c00f802527e057d83b08420119e1984183074b0eae14289c000131f163e6074c95792aea5618ac1957e2aec57bcaf615ee0eca0d904b815ed06fe142c283105b12e855d02b58920⟩,
⟨5612,0x1a6e080034016004001e80b403c010,52,0x1bf652901be14eb141a57ccac20b652b100508283959000344f289fb959727d64fa89f815f401cc57d823a15f02bde1d502100661060c1d2cabb0cf200263e2c7cc0e992af255d41b209702bd857b4af7037f0a16141882d957412e81d942b58920⟩,
⟨5615,0x19ba12582ec03c01c,6,0x2cd055a0a68423c283105b⟩,
⟨5616,0x6b1c2020c103e01b00ce03801800a4048008,17,0x21e17ee1c6c6700c6f24cc498866e159727d44fc010e8ce6184a2ff46149586⟩,
⟨5620,0x66e81820be05e02c01580a004e024411c0400148078038009,9,0x103712bc11d06fb026d0506141882d8974⟩,
⟨5622,0xdeb6b1c43a10107c03a81820be05802bc11c08703e01b00d403801800a4048008,17,0xc661de808786e7071f18de30589310c4719b832ec60d95d62b2e561867315f0⟩,
⟨5623,0x6f5f3a210107c03a818203d01680a4010005,23,0x33749c91262188e1c7c5f60bf317d4087c01293f00ec20c18ac315f02b0655f8abb07570e961d5833088cf⟩,
⟨5622,0x19d108083e01d40c105f02bc14009c048823810e03d01680a4010005,26,0xafa8a0d17e6561069b0c472b1037dc60d95902bec565cafb87610eca56187a995f02b0655f8abb07570e961d5833088cf⟩,
⟨5622,0x3374101075030415e0a004e024411c04001e80b405201e,39,0x2fcc0128c4719b8306caeb0cdd24c857d8af815f40ec21d94467866112400c183ab074b0eae33c80098f8b0a1614187cc0e9920b65618ac1957e2aec57b44ba0f53216616682ad056b⟩,
⟨5622,0xd37040413804001e80b403c010,30,0x6fb095e1a6a454036895f6216616682ad0920270033c87c58f981d320d90af70f5322f257bc3b2837f0a16141882d957412e057b42b58974⟩,
⟨5625,0xdebeeab4da21d07503a415207403601a80cc005,15,0x5385068c6f17e656108b795ab188e562060d0c1b2b205618ac1957e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨5626,0x6d3b4da0e9054819808a005,10,0x5069584028856208b00bf32b1c5618ac1957e⟩,
⟨5627,0x1bd7ce888742020fe07503a41820a903e01d00d806a03300e006e02400a0030010005,14,0x44708cc1822311cafd126419c23374afc801f28e655d86730c39⟩,
⟨5627,0x33a221d08083f81d40e906082a40cc03d01b80b4010005,21,0x15b92bf42fcc6238c1b2b2e57ec3b08420119e198448e83060eac1d2c3ab95862b0655f8abb0c39⟩,
⟨5628,0x6f5b58e0fe07503a415208003a01b00d406602200e006e024,15,0x51c0466064d111c2fcc6220c4719c0306860d95d61926565cac30c39⟩,
⟨5625,0x19d110e84041fc0ea074830415206601e80dc05a005,26,0x4660890182249906238cdd17e62fa8afc814128e657f002b95fb0ec2233c330891d0eac1d5cac315832afc55d86730c39⟩,
⟨5625,0xd37034008003d01680a003c010,65,0x8cc19782228932147319c23374acb9590272e4d4061395f91052239c9238c3912bc3890a7594d122065290a5114a12940386869a91501a981a883688748119e24744900757270033c80098f8b1f303a64ac1957e2aec23a43aa03642bdc3398af60f5322f257bc3b2837f0a16141882d957412e057b42b58974⟩,
⟨3113,0x1a6e0e006602020bc058028013a08803e01d00d806702000e0064030014809003c01c,45,0x146d1190190c9fb888a24c8498821b0ce019b819e421a1247128a2d34414847212bc36346900e081fc840dc23a026d2be030a49c0097019e43e2c28585061f303a6482d95862b0655f8abb15ed2bde55d04ba0ce6⟩,
⟨5627,0x2f207403601a00ca03801800a4048005,6,0x10f805727da192ca38146e⟩,
⟨5628,0xdeb66e849619808083a81820a004e81f00e806c0350198070030014809003c01c,35,0x40dc244047409c22d3446095fb0e322ed865d8bf324bc49906238cdc18365758ac8159719e4004c7c5850b0a0c3e6074c905b2b0c560cabf15762bda33982cd1087⟩,
⟨5629,0x1a6e06802200f204001e80b403c010,60,0x4e8230421b0b4d128a20a42390e0a12bc34807040fe4206e11d013695f7198633c80098f8b1f303a6467313fd28e657f061494eb294824803f994ad294437ecaf715f92bec57b07a991792bde1d941bf850b0a0c416c1b20970270057b4aba056b0eae1d2c3ab091d0cc2233c4ba0761⟩,
⟨5630,0x67442020f807503040f807803501a40cc029,11,0x31c0931071819ba30445f60cbb2b0c560cabf1576⟩,
⟨5630,0x33a210107503040f807803501a40cc029,13,0xbf3188e1c6060d8c6f19ba498493215fe2b0c560cabf1576⟩,
⟨3113,0xd37034011004001e80b403c010,57,0xd921fc82fb05f50474028209b402b821f2bfc57f49f815fc185253aca5694a4294452806fd87610fe6233c330891d12401d583a587570a144e0067900131f163e6074c95832afc55d81b215ee2bec57b07a991792bde1d941bf850b0a0c416caba09702bda15ac4ba15f9⟩,
⟨5629,0x19d108083a818207c03c01a80cc03801800a4048008,12,0x24c8337065d95d62b2e4fc010f95fe2b0c560cabf1576⟩,
⟨3113,0x69b81a004001e80b403c010,50,0x7560ecb294629a8ac414ae2be25640afe15972bee330cafe95f0050630a4afc95f62bd81d844678661123a1d583a587570a144e000098f8b1f303a64ac1957e2aec0d90af70f5322f257bc3b2837f0a16141882d957412e057b42b58974⟩,
⟨5612,0x3755a6d07503200cc03d01680a4010005,12,0x2bea28345f99584188e562060d95900ec25618ac1957e⟩,
⟨5617,0x34da0ea06401e40cc03d01680a4010005,14,0x50695840e1057e010f802527e0565caf60761119e1984183074b⟩,
⟨5621,0x337424b075024411207901e80b405201e,44,0x2e20784adc04eb141a561059315880a0e5640a3813c727944ef4acb93ed27dc4fa89f802330e3857c423a0d341a6c0a0c3aa0420119e24743a595762bda33c800a00131f16142c283056b1f303a6482d8cc3⟩,
⟨5625,0x1baad3702c014009104702200f806c034019c0a004001e80e806002900f0070018008,29,0xa6a05dc37e4a52052b0a5a53ac28395f328484f289fb93eb27d408ccaf80506119e19844b815832afc55d8af695ef2ae825d0ac41590⟩,
⟨5628,0x6eab4dc0d1058023811007c03c81b00ce04001e80e806002900f007002000c,40,0x6ac180c28393e228964f28a3214600f3a2efc55b8a6a176c2a986378f5d1ebe3d787b00a0d04f409b4afc95842b105640ac1957e2aec0dfc285850620b60d90aba09702bda25d0570071c⟩,
⟨5620,0x1a6e03c819c08003d01680a403c010,53,0xce61fe857d05a688cc1b3a239caf2868e0ff011d0320864201cc0874a3993f02b2e57f038e0754119e198448e8920060c1d583a587572aea33c80098f8b1f303a641b215ee1ea645e4af7876512e030a4afa837f0a16141882d93802bda15acaba0974⟩,
⟨5621,0xdebec934da0ea06882440f2068033012008803d0168078036005,28,0x177e31b44660b911924321c5f293cd0a0e14ac1740f5f1ec02834ac215f802821d503b088cf123a0c183ab056b2b0655f8a149473⟩,
⟨5621,0x1bd712583a81a209103c819807a02d0148078012005,17,0xa0d2b083d80afc071f0e3257d413d00570ec21418abb95832afc55d8af6856b⟩,
⟨5621,0xdeb892c1d40d104881e40cc03d01680a403c005,15,0x3d8038f95f1043e57d49f80761119e19843a595832afc55d8af6856b⟩,
⟨5628,0x1ac8d3683a81a209103c81980ca03d01680a4010005,11,0x29a80a38f5d2b7257c433083060eac1d2cabf0719⟩,
⟨5620,0xd3701e408003d01680a403c010,48,0xa5a0ba853505071eba50949e68a0d0c98193413d00572bf81c645f99584188e562060d95902b2e57d4afa07540ec2198448e83060eac4e000098f8b1f303a64ac315832afc55d8af6837f0a16141882d89740ad655d05700c29⟩,
⟨5621,0x19807403601a00ca050026811007402400f007003600c,7,0x14b41750507284a4f34326064d⟩,
⟨5628,0x69bb3a20c9058028013209104702200f0066032010007a02d,28,0x1cd837d84b0126419ba4e488208c4717d82fcc5f507610eca3a647cc105b12e824803ab93802af255d4ac315832afc55d881b8970⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨5628,0x1a6e0648264110078034019808804001e80b403c010,36,0x2b10564053515972bea0504afe0f5d0ea8198448e83060eac004c7c58f981d3255f8abb03642bdc3d4c8bc95ef0eca0dfc285850620b655d04b815ed0ad625d05700c29⟩,
⟨5628,0x1a6e04c82200f0068033012008804001e80b403c010,24,0x2b2e0504ac815f82b10561050695fc0ec224743ab1576270057b40098f8b0a1614182b595741f303a6482d8974⟩,
⟨5628,0x1a6e033010007a02d0148078020009,57,0x15842b10283465e0f701b70460066e8ed5195c37bc6fc8e6c294837d8a7614eb12c057f8afe103708e809e8136805705061d8449007570a144e0067900131f163e6074c95792aea560cabf157606c857b87a991792bde1d941bf850b0a0c416caba09702bda15ac4ba15f4⟩,
⟨5631,0xd3683a81a20c804881a40cc03d01680a4010005,25,0xc84192431046368f6414d41c1c0a10a0d2b0857e05f98bea003e0098acb95ec0ec2108033083060e965618ac1957e⟩,
⟨5632,0xd3767442000e806d03241780ba05802800f807803501980c8040,25,0x12121f024e80a760cdd2a9c25809c909632432311c5f60bf317d43e6082d8974270025c0abc95752b0c560cabf1576⟩,
⟨5631,0x1a6e034819808003d01680a403c010,42,0x63795970e300098b000f602bfe30e449003060a14004c7c58f981d32560cabf157606c83d4c8bc95ef0eca0dfc285850620b655d061495fd2bf857d04b813802bda15ac4ba07570e9619844678761⟩,
⟨5628,0xd37019808003d01680a403c010,39,0x51c5350f5d17c45620af60c932b200068acb93eb27d44fc010f95ff2bf81d8421008cf0cc20c183a5938000263e2c7cc0e992b0655f8abb15ed06fe142c283105b12e815acaba0c29⟩,
⟨5625,0x69b81a20b0050024411c07c03601a00ce04001e80e806002900f0070018008,39,0x2adc3ce8aa618de3d887b20a6a0284283469b15f919e4560cabf15762bda2b8000d13eb0840004c7c5850b0a0c55d07cc0e9920b625d0a3113ec2b085620ac8159727e0087433088cf⟩,
⟨5625,0x69b81a20b0050024411c07c03c01b00ce04001e80e806002900f0070018008,42,0x7c08a0d241e1c1461c95f92a9c56109a814ec29d0258c90c9588185057cc65d95902b2c4fdcacb93ea27e00874af80f98119e1984285105b0a0c4e004b815862b0655f8abb15ed2bde55d04ba0c27⟩,
⟨5631,0x6b1c1d40e806d03441920c105e02e8140099048822010e07c03c01c00ce040,17,0x9541c084e809320d21272e33748208c6d18de308c7b00f9820b625d0ac31037⟩,
⟨5631,0x6c934da0ea06d03441820bc05d0280132091044021c0f807803601a40ce048022010005200c,26,0x1750a7d12cc50a45358bb724c2565c7b20f6926aa32f0ac80c2427325620ac20a0d2bfe1c6c61c95832afc2b806139037⟩,
⟨5633,0x1ac9d3768fc1b40c105e02c01580a004c824411c08804381f00f0040,15,0x39b06dc0df612c0499066e8cbc2b204e64ac40e991f30416c4ba1037⟩,
⟨5634,0x34dd9d113f03681980c905e02c0140099043810006c02d,14,0x6d8895e272a239c96607f810601d503b2905b12e855d481b8970⟩,
⟨5620,0x69b808003d01680a403c010,63,0x2adc3ce8c6f28c4565c9f613f00c84580855312e01eba3d787b00a0d2b085804aff847404f409b402b82832bf257f0afa07540cc2248018307560e961d5c2851577270033c80098f8b1f303a64abc95752b0655f8abb03642bdc3d4c8bc95ef0eca0dfc285850620b655d04b815ed0ad625d05700c29⟩,
⟨5625,0x6c8b4da0ea06d03241740b805802a414c0a004d8264110087,11,0x534871214ae22b856ec6908409272e3e60ac1957e⟩,
⟨5628,0x34dda6dd1f83a81b40d106483041780ba05782a414c0a004c824411c08703601a0080030,22,0x77a11ae29ce33844b00c6218cc33983ce879e28cc565cac80c6d2bf23d8082d89741ea62b808a80d35⟩,
⟨5631,0x1babd3768fc1820bc05c02c015e0a605002380e206c0340140080030,12,0x1de846b8a738ce112c031886330ce60f3a1e78a331597⟩,
⟨5633,0x6c8f4dda3f07503681a20c105e02e815e0ac0548298140099048823811007c03601a0080030,23,0x3d9c8ba116f1cd838906fb14ec29ce53444b0095624c431b4aff8cdd2b203a647cc105b12e83d4c5701150⟩,
⟨5634,0x1a6ed1f83f41e40f107503681820bc05d02c01520a60500264110040,10,0x8b78e2429ce53444b0095624c4416c4ba1150⟩,
⟨5635,0x1bd7dbf6d3b591a9b0e083c81d40b805802a414c0a0048823811007003601a8092024,15,0x2fe432a8a6a220630f06fc8e1c1c485290a6894ec29d653a4ac31583⟩,
⟨5634,0x3757a6e04c81a009204001e80b403c010,69,0xa2c10f420a463f8bb619c2239c932125e24cc33984af09602c0631c0620960228e657fc66e95970ec21984ac30f5315c04540ac40c84272e3248b008d350d441d206790f8b1f303a6447487540da257d061495ee06c80dfc28591792bde55e4aba89702700142882d95740a0c1d5c3a5875612401d94ac1957e2aec57b42b58974⟩,
⟨5635,0x6c882020c103e01c40d8068028010007403000f0070030010,22,0xacc8bb606ac141c92f13e228964f2866e146428c051983cf0ce60a0c321464915832afc55d8af68974⟩,
⟨5621,0x6d3b591a6e08002f01600a9053028013209104701d00d8068028012408003a012007803800c,35,0x57d40a20a6a17f237e488194a41c3853aca68896012ac14289c000132af255d4ac315832afc55d8af7915012e057b469a8cf21f16142c28315741f303a6482d8974⟩,
⟨5621,0x1a9cd3701a008003d0168078030010,73,0x8c128e62d3465d8cdc091049846f592620b3431bc84396032bec3398afa8c4727245808642939719245620b008a0d2bf81d844678661123a248018307560e961d5c28513802af255d4ac315832afc55d81b215ee1ea645e43b28ae018521a883a408e92bde1d508a809701a6a1b44afa15ed19e43e2c7cc0e9906fe142c23a15740a0c416c4ba056b⟩,
⟨5628,0x6c8b58e23011408743300fe07703a81d00da06b03181780b805b02c81520a60500264128087,11,0x4d3c88191211f9e47b49848d9225fc4e5caa30d8d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨5628,0xd3703a013204001e80b403c010,66,0x65e126410fa337441a15902bf82d346c691b1248e47744148d9e1b463f90673095e1ac238346fa095629d452bca6a14d129a4534ca678e240ec2233c49007570a144e00ac1957e2aec0d90af70f5322f21d94351074811d257bc3aa115012e034d436895f42bda33c87c58f981d320dfc285850620b625d02b59574⟩,
⟨5621,0x69b808003d0168078030010,41,0x15842b1057d4b008c392bf811d049007560e961d5c28513802af255d48bc836412e057b83b28c290d441d2047495ef0ea834d436895f42bda33c87c58f981d320dfc285850620b625d02b59574⟩,
⟨24,0x1a00b0050026812404801900a0030014005,3,0x600a1024d⟩,
⟨5628,0x1b22d63e9bb47e0ea07483241820bc05802bc1520a605002380d806a0340140080030,10,0x9c915ff188e30f88b0158622a032109cb8c92⟩,
⟨24,0x1a9cd3683e0190068028013404801900a0030014005,7,0x565c275801f003005081268a0d⟩,
⟨5633,0xd6469b42020f807803441900c105e02bc1520a004e824411c088034010004801900a0030014005,22,0x9a39247212e25786f7156729d63868a5194a41bf23b3c7b18a6a0030416c4ba157e1ea62b808a81584⟩,
⟨5633,0x3645a6e08083a40d004001e80b403c010,57,0xcdd18884990661960125f257d815684200cc20c183ab80132b0c34d4afa958819244e5cafe06a20e9033c87c58f981d3223a43aa06d12be82b806148f532bdc0dfc285850620b60d908bc95ef2ae81d94ac1957e2aec55e4aba8970270057b42b589740e961d584900761⟩,
⟨5628,0x1b22d3703a40d004001e80b403c010,64,0x22dc00609aa0a6a220637e470e14a429a253b0a75895d12c05804afe02ad0ec210803308920060c1d583a5850a2700004cabc957506c857b87a991790eca2b8061486a20e9023a4af7875422a025c069a86d12be833c87c58f981d320dfc285850620b655d0afa93972b0655f8abb15ed0ad625d0ac21588⟩,
⟨24,0x6c8b4da10106403040f8068028013404801900a0030014005,13,0xcdc003e49900a1024d00302834ac21588190a3248ac1957e⟩,
⟨24,0xd9169b80d004001e80b403c010,87,0x309c9aa016d220611509e60fcf16b0141c9d0921f0a604b3066492e01ebc00608ee882923de239c92389451da029a8afb095e1bde37e44ae94ea29485548a6a14d129a4534ca678e242bf80ab421007f3119e198449003060eae14289c0001400260d90af70f5322f21d945700c290d441d2047495ef0ea845404b80d350da257d06790f8b1f303a641bf850b0a0c416caba15f52b104e5cac1957e2aec57b42b58974⟩,
⟨5628,0x1b2212588c045021d08083f81d40da06883301920ba05c02d81520a604a024411c08701f00f406e02d0140078032006,32,0x184e4d500b6910308a84f307e78b580a0e4e8490f8530259833249700f5e0ea81d2028307f3119e248069a93972b0655f8abb15ed0ad655488f791dd⟩,
⟨24,0x6c8b4dc04001e80b403c010,80,0x1976499051c0cdc2b2e006400f8142049a2834afe082911ce491c4a28ed014d457d84af0def1bf22574a7514a429a85344a6914d3299e389061c8018190a56106491588055a1d84210066112400c183ab850a2700005000995862b0655f8abb03642bdc3d4c8bc876518521a883a408e92bde1d508a809701a6a1b44afa15ed19e43e2c7cc0e9906fe142c283105b12e815acaba15f5⟩,
⟨5621,0x1b23d3769b747e10107e83a81900c105e02e01600af053028011c06c0350140080030,12,0x2b0857e05068c1e17fe28e8aff8c6d197849889321590⟩,
⟨5622,0x3647a6ed1f84001fa0ea06d03041780ba05782b01520a6050024411c0880360140080030,22,0x8b78c6d230057fc76a8c391bde37e471214a429a237d8a7614eb29ce25744b0105b12e83d4c8a81590⟩,
⟨24,0x34dc04001e80b403c010,62,0x55315f8157230785ff87a22bfe3d786368cbc19c257d4931126424cc3398afb146619ba565cac800181a6a454035106d12be82b806148f532bdc0d901bf87480ec224803ab074b0eae14289c0097019e43e2c28585061f303a6482d95792aea55f8abb08e90ea845e4af795742bda15ac4ba0765⟩,
⟨3113,0x3647a6ed20674449610106883241820b0057821c07a02d,47,0x239c8f78ef41992356894f94cf19102a987120d3d15522f84afc06a20da22ae46330c1e17fe1c8461c87a20f3c2b803aa07480ec21d9482d87560e9655f8abb14662b2e3398670926619784990636926219ba56403ab9380⟩,
⟨5620,0xd91eb1c1d40da06803241600a9053021c10007903881a80d2038,7,0x2d346e288b917d430785ff8c39⟩,
⟨5622,0x4cc24b03d01c40a2011,4,0x14aa2aa41eb83d9⟩,
⟨5628,0xdeb892c10007f03c81d00e206c03400e0060011,9,0x79e2bec20c0632088e0f522330a331473⟩,
⟨3113,0x6c8f4dda40ce8892c2020da06483041600af04381a407a02d,20,0x2be830a43b088cf2b0655f8abb0ce60da21a883908cbc24c831b49310cdd2b201d5c9c00748⟩,
⟨3113,0x3647a6ed20674449610106d03241820af04380f405a011,21,0x114a18521b4439095fc18da32f0670926224c8499867308cf123a1d583a593802b2e3374ac80757⟩,
⟨5620,0xd91e7fb3a210007503681920c105882bc14004001e80b4022005,38,0x9090f812a9c53b0a7489672740486465e072118722fa8013021f043a013c63686d0234c469c8a007611f30416c4ba08cf0cc22480183074b2b0655f8abb0cdd0eae4fc0acb9590⟩,
⟨5633,0x69bb3a210006d03241780ba05802800f807103501a4080029,5,0x16000e301c6c3908c39⟩,
⟨5634,0x34dda40ce884001d00da06482e81600a0043810005c028,9,0x14d112ba389069e91500d441b449c00970⟩,
⟨5635,0x66e849621d0e406601e40f107503a01b00c906202801100730108078038011,19,0x11d0708838a1b462e447190ddf2aee33c87c5850b0a0c3e6074c905b2b0655f8abb15ed⟩,
⟨5636,0x66e849622107903641920730108078038011,14,0x1c50b9108e856747b78f980a14416c28315772b0655f8abb15ed⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨5635,0x1a6e08003c81e20e806483101780b805802800e60400108078038011,33,0x474071434ec5c896031bbe5810a7d94ad29d0539c4ae89600a1455dc9c0097019e43e2c28585061f303a6482d95792aea560cabf15762bda57bcaba0974⟩,
⟨5636,0x39210007883a01a00c105802bc140040,7,0x46c48e289642a8853b0a7e94fe⟩,
⟨5635,0x1b23d37032414006902000f405a01e,72,0x15e64ab09550dde2c084a985c8838a08e840dcb0195b327664f345ac850716c02cb058a09e117c22fa86368026003e0874b00804f2c0430e43a407610840233c3308920060c1d2c3ab95770028560cabf157627784fc0acb95902be830a467900182af423a43aa11792bde1d940098f8b0a163e6074c8970270057b4285105b2ae815ac2830974⟩,
⟨5637,0x9401a00700300148090022005,2,0x10f804f⟩,
⟨5620,0xd91e9b81920a002000f405a01e,46,0xa74118112c045788ae91502c041b44b0296032be81d20467866112401d2c9c000132af255d4abd0cdd0eae4fc0acb9590185200608bc876511d257bc3aa0cf21f16142c7cc0e9912e057b4285105b2ae815ac2830974⟩,
⟨5635,0x6c8f4dda40ce884001d20c904b023810e04e01e80b4022005,27,0x37800c00aa623024e648af115d1a7a1a88368960518721d203b288cf0cc224803a593802afc55d800a0cdd0eae4fc0acb9590⟩,
⟨5638,0x34dda40ce886a01d00c9060821c05c028,5,0xe241a7a452835106d1⟩,
⟨3113,0x6c8f4dc0c902000f405a01e,64,0x17c20094073160629a853f86ef160316c0141c9e58353169a2b809d889e108e4071401c81cd039856cc00f81df009c11d029f86402be830a49f813c92778565cac807480ec210804678661060c1d2c285138012e033c800a00131f16142c2830f981d32416c474875422f257bcaba15ed0ad625d03b28018⟩,
⟨5620,0x41a07203501a40cc02400a0030010005,3,0x27705f2001b⟩,
⟨5635,0x6ea758e1500a603841b00c105782800d206503001700a204e025012008003d01680a4010005,20,0x234e25286378cbb25b03370acb82e613f600984ee07180e32248018307560e961d5cac30ae0⟩,
⟨5635,0x1b22d6384001d40e806d03241820af050021c0d206603001700a8051027012808003d01680a4022005,30,0xb0211a718820f5c6ef09c713c2503c00f0bf317cc2f9cb018baf176c56185200c8519084e5ca1294332be8013c64903060cc210803b08ae0⟩,
⟨5635,0x364412808003a81d00da064830415e087027010007a02d0148078022005,34,0x1d21603038e05ac32015b327701d2000a13b2161e14b42958507279857d010e821f0e96233c0278c922b0655f8abb15ed060c198421007610ea815ac2830974⟩,
⟨5639,0x3901a80cc06402a013009002400a0030010005,5,0x9c7281e00785f30be7⟩,
⟨5640,0x3645a9b06d03241820af03481980a8051027810007a02d0148084022005,32,0x234e252896c0c6f19763370acb80260e32581c5350baf176c0f541d203d915c01d84210066112400c183a587572b0c2900ac40c851924560c0278640⟩,
⟨5641,0x69b825010007403240ca04001e80b405201e,75,0x550ca7511c412c04b748d39219254231bc65d8a6a19b8565c170802613b81c6038c89200eac1d5cabc95752b0c562064294250c8014b429596082c0633c89c00b0f0a0e4f303aa15b327701d2000a13b22be83248ac1830608401d8410e821f0e96233c330804f185200608bc95ef0eca55f8abb00131f16142c7cc0e9912e057b4285105b2ae815ac2830974⟩,
⟨5618,0xd3704a02000e8068032416004001e80b405201e,95,0x57c846414ec175e2d34aa28dde111c4714b02077018825800b00891d12401d5c642145c0c8051b80bc13e5013c278400f0be72724311c5f99586272e31984f10ac515260bb8a1287560a5a581cb040b0f2b664ee03a413b22c0645e4af7876519e425c09c0050a285814b80bd941117c6582400a0b26148014ac28393cc2be8087410f874b119e013c00c0c921852560cabf15762bda004c7c5850b2ae83e6074c905b060c198421007610ea815ac2830974⟩,
⟨5618,0x69b8250100074034019204001e80b405201e,58,0x6ef0f8129f653b0a7490d424322fb038f91a6234e57c8490050a270025c067911792bde1d949cb86402b664ee03a40014276457d010f89e1003c2f9cb048761043a233c3a58c921852560cabf15762bda013c00c00131f16142c283056b2ae83e6074c905b12e810801830661⟩,
⟨5618,0x34dc12808003a019204001e80b405201e,78,0x241838a0a5830c45db071f18824a8095095f213c42b14549817b05dc50dca08960717e62f8cb0496082c0614b8295852d164c2c3c28395b327984ec89dc142528585124afa021d043e1d503a407610840233c33083060eac1d2c285138012e033c800a158622f257bc3b28a4019084e5c6490c292b0655f8abb15ed009e00600098f8b0a1614182b595741f303a6482d8974⟩,
⟨5632,0xdd56b1f4dda3f08003d01e40ea07403681920c105e02e815e0a0034819c080029,16,0x24243e04aa714ec12ba25808d3921918de32ec38d871c1f30416c4ba1586⟩,
⟨5633,0x3755a6ece884d82000fd07883a01ca0da05d02b014007a033810007a029,20,0x198e3a0491c15432ab25548a7514e829ce57cc9b091a71d32416c4ba0920270025c08bc9365⟩,
⟨5632,0x34dc10007403240c804001e80b405201e,75,0x2adc0b5879d038e0f5c63796012c004d945fc89c717c624803ab050a12e055e4aba958622f257bc3b28a4019b81d5c6428c9227ee503000d13eb08401984a3113ec188e4e48acb93f0272e30a4ac1957e2aec1d849c015ed161e14c028393ca0ea81900ad993ba27dc0c183a400140e964ec09f515f2009e00600098f8b0a1614182b595741f303a6482d8974⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨5633,0xdeb6ea449617008804382000e807383181820bc057821c0f407103781b00d005002600c005c01e0088030010006,17,0x14ea21a837748f891ef14aa46b89700ce006a405ac63101c70f3c1900ad98c66⟩,
⟨5635,0x1b22d6384001fa0e806d03341920c40438144042011,10,0xa9594fc1754377896c0baf176c0e905700640⟩,
⟨5633,0x6f5b75224b0b8044021c100074039c18c0c105e02bc10e07a03881b00d005002600c005c01e0088030010006,2,0xb00879d⟩,
⟨5618,0x1a6e08003a019204001e80b405201e,79,0xe2823a0baf1a76499c71896042542469c63796012c0637905351358028e277060716000c8014c062395b313c2141c9c91462277400689e513b019b8565c9f613ee27d64fa89f815f2009e1d503a407610840198449003060eac1d2c3ab850a270025c0679001400263e2c28585061f303a6482d958622f257bcaba0765003056209cb8c85192430a4ac1957e2aec57b42b58974⟩,
⟨5632,0x2660f804001f40f107703a01920b0,2,0x95491c5⟩,
⟨5633,0x7f035210007e83e81e40ea07403701b00c90608274110087,3,0x34c892d909b⟩,
⟨5633,0x6ea769b97613307f03e01a908003e81e40ee07503a01b80da06483041600a90530274120087039018407a02d0100064010005,16,0x3a84ef05700cdc1b8a58045a6803903a658003b088cf060c1d2c3ab8d3d⟩,
⟨5618,0xd3704001d00c902000f405a01e,78,0x1ef13c509ca11509e60b580a0e14c06639601105247bc831004e235c46c478708e720b82ed823a096b216a41b8320095629d452c4aae95572a8a5808a6894d2299e39c469e914a22a0581835106d12be41d2021008cf124014289c0097019e4004c7c5850b0a0c3e6074c905b2b185618474875422f257bcaba076507b800609cb8c85192430a4ac1957e2aec57b42b58974⟩,
⟨5633,0x66e8496211060828406002e00f007002200c,15,0x13823a15b30a7e190000a00131f16142c2830f981d32416c9dc93b3⟩,
⟨5634,0x21103080c005c01e00c8044018005,6,0xad9838a009c00509dc93b3⟩,
⟨5635,0xd916b1c4600f407403701b40d80648310132087,7,0x3f607f312fe1bc238c869d94fe⟩,
⟨5636,0x3645a6ed2067441b40c906082e814009b04c821c05c028,8,0x2bf2452835106d12aec4e0081b8d3b⟩,
⟨5639,0xd63846c2020c103e01c80d806a01c00c005202400a0044018005,7,0x57d010f95f0009e4f309f693cd⟩,
⟨5640,0xd9169b8496101074032418207b01e80b403c011,50,0x92f0b4e243e5808aab84741ce24528b0206a20da2581cb008ce211c8238ca3c13ce279a141c29807480ec210804678661060c1d583a587570a1433c80098f8b0a1614187cc0e9920b6561447495ef2ae81d5064915832afc55d8af6856b⟩,
⟨4775,0x3645ac7133092c1f40ea07403681920b0054829810e060,5,0xdc5254e2ebc5db1397⟩,
⟨4775,0x34dc0e8064828008003d01680a003c019,60,0x15c03714acc8b4d0a0e00e49e693c628940e28b0112a723de331c473924712bc53a8aab94d21ce245288a816060d441b443a40765119e2480183074b0a144e0067908e92bde1d509cb95832afc55d867316082be430a44b815ed009c004c7c5850b0a0c15acaba0f981d32416c4ba0018⟩,
⟨5639,0xd91092c2020ea06080f405a02900f0064022005,40,0x289456641c5160207b42ed8638126224bc4e4866e15972bee330c28395fd2c0e57c03aa07480ec2141821008cf0cc20c183ab074b0eae56189cb8c851924560cabf15762bda15ac673004e⟩,
⟨4775,0xd3703a019204001e80b403c019,49,0xae01b8a56645a6850700724f349e3144a176c580486f064022944a9c35106d12c0e01383a408cf060c1d2c285138012e033c80098f8b0a1614187cc0e9920b623a4af795740ea800609cb8c292b0655f8abb15ed0ad625d067315f2⟩,
⟨4775,0x69b81d00c902000f405a01e,58,0xa3293ef0f3c58141ed071f176c31c0931125e27243370acb95f7198657f4af8004f2c0814fc23a12a719cc57c83a40761119e19843ab074b0eae14289c0097019e4004c7c5850b0a0c3e6074c905b2b0c23a4af795740ea800609cb8c85192430a4ac1957e2aec57b42b58974⟩,
⟨5618,0x3755ac70b804041fa0c103601a00a0030,4,0x18de1e789310ce6⟩,
⟨5636,0x4600f207883a81d20c9,3,0x4d5095a12b6⟩,
⟨5640,0x3755b4ed9166e82e012008804381d40e906483040d804001800b803c01c00c0044018008,39,0x4adc60b0cbb156e2efc3ce879e18de58100b581c7074834842048d3b206e11dc23a050a19e45618af793972b0655f8abb15ed18721900ad9801400263e2c28585061f303a6482d8974⟩,
⟨5641,0x1ac8d4d87202520e7070836019208804381a808a005,8,0x254029a871801471bc82fd8ac189e1⟩,
⟨5642,0x3f814c0a204001fa0e9072838417807103601700a804a024011402200c,8,0x5dc4b601eb9234138e4d749b28c0e⟩,
⟨5641,0x1b4ed646a6c46012908003f41d20e106c03241780a004381c40d806a03001700a804a0228044018005,18,0x5d512d81cc029a8b04814726b02fe4b05155d2a5a53f8ac3158314805090a0613eb⟩,
⟨5642,0x1a6ece887002000bc05b828008002d,8,0x12ce239c8f887540eca416c4ba0970⟩,
⟨5639,0xd3703240e204001e80b405201e,81,0x14714aa2f889700ab706a405ac3ce81c72bec47bcb0514ec2c122480679158819b81d5c6428c9200344fac2100b0f0a5a14ac298050727941d503201607176c2ebc1c51608188e4e489cb876128c44fb09f1159727e025c09c007562b664ee89f703060e9000509d813ea2c0a30e4953874b0cc2233c027801800263e2c2858f981d32142882d95740a0c560cabf15762bda15ac4ba0c29⟩,
⟨5639,0x69b819204001e80b405201e,35,0x4d6095a12b618de581c62393922b2e4fc0b028761119e19843a5938000263e2c28585062ae83e6074c905b2b0c00609cb8c292b0655f8abb15ed0ad625d061c92a7⟩,
⟨5640,0x69b82000c902000f405a01e,56,0x178223305db0ce1112020a483711ae11ce25804b588cf123a2480285105b0a0c55e4aba91790eca30e48a8114a11d257bcaba075412e030f864214b429d4456c63f8c9222be51ccacb9392188e45803689607254e56183b09380272e30a4ac1957e2aec57b42b58974⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨3113,0x34dc0c902000f405a01e,37,0xce12bf84998673160819ba565c63f9392188e30f88b0115f0da2581c61c92a719084e5c6490c290ec2233c48e87560e961d5c9c009702b0c560cabf15762bda15ac4ba0018⟩,
⟨4775,0x3757ac712584041fa0ea06081d00e206c03400e0060011,11,0x2e50afe03da19c21e78932125e24cc3398a331597⟩,
⟨2378,0xda86c9359210007e83e41b80da06803041780ba05802a40c0040,10,0xa5b155120dc45944a5131f20b625d0ac40bb7⟩,
⟨5628,0x3757b24d3683f41e40ea06d03201820bc05d02c015e0a9053021c10007403881b00d406802000e0060011,39,0x543c5508ef81bcc4ba48d70c1719c23088afe08cc197825286240c841ab44b605db8c942b102a9c5359584141a31981ed03d707a40f6457007a90f3c5198a399597254e560cabf0974⟩,
⟨5639,0xd3687802000ff07e83841900a003881800a2011,10,0x5d692e925b02a9c5358a0d07ae0f481ec8ae0⟩,
⟨5639,0x3757a6e08003fc1fa0e106402f01700b005782980e206c034018008003000f007002200c,39,0x11d0706804e20b8071c6ab8d561a660d4caff960720dc1428abb0cf200263e2c28585061f303a6482d95792aea57bcaba13bc2b2e52c4a7394ad29d254b0a75896b235c25c0af68974⟩,
⟨5640,0x3757a6ed1fe5d81820bc05c02c015e0a603881b00d004902000c002200c,16,0x2bfe0d4c32001c703a80f4802800131f163e6074c905b12e80f709de1597⟩,
⟨5641,0xdd5e6e82000c105e02e01600af05302040e206c034014008003000f007002200c,34,0x23a0e0d009c41700e38d571aac34cc1a994ad1de852c4a7494e712d646b86708c6218cc1e742850cf200263e2c28585061f303a6482d95ef12e84ef0a331597⟩,
⟨2378,0x3757a6e07e83c81900bc05802bc1520a603a01c40d806a034010007003000f007002200c,42,0x63b0cbc19c22528b0392d8176e29ac1ed03d715c058246240c842bf81428abb8cf21f163e6074c95ef254e560cabf13802b103250ac20a0d2c104540abc957512e0142c283105b2ae855d8af68974⟩,
⟨2378,0xdd5e9b80e206802000f405a01e,46,0x9cc894a2b082834b04114a22a01a8836896050e901d844678661123a248018307560e9655d84b80cf200263e2c28585061f303a6482d95792aea23a43aa11792bde55d0af6856b12e81d9400c0c2919ba1d5c9f81597⟩,
⟨4775,0x36a5a6d07983200e2069,9,0xa0d2b0828ec9cb939926da4d8cac1957e⟩,
⟨5628,0x37af9ba07e83c81d40c105e02c01520a603a01c40d806a034812408003000f007002200c,44,0x17c22e445db038a08e83e2869d12121c485538a6894e712ba43409d012640c802fb00ea0a351474053850d00500a1455dc67900131f16142c2830f981d32416cac1957e2aec57b4af7897407b84ef061c9150⟩,
⟨5639,0xdebed436461a805c02c01520a60348050018005,5,0x110317f443ac0318c39⟩,
⟨5628,0xdd5e9b80e204001e80b405001e,62,0x2701ed08e819005a6895612c63e00a68960724c832f061a8c4819083250ac41584141a57f08a511500d441b443a407610840233c48e8920060c1d583a5850a270025c067900131f16142c2830f981d32416c47495ef2ae81d5000c0cdd0eae4f24acb8c39254e252861495782aec57b42b58974⟩,
⟨2378,0x6eaf4dc07102000f405a01e,31,0x561050695f80e0e0874012804f2bf825283b088cf0cc20c183a59576270057b40098f8b0a1614182b595741f303a6482d8974003030a49f81597⟩,
⟨5628,0x6c8c2000fd07a03a81d00da06683041780ba05c02bc140070033019008002d,19,0x3a0466395432aa453a8a73896221a04b744b311a7191031b45f087610eca3a6482d8974⟩,
⟨3713,0x1bd7cbb03f41d40da06403041740af03801a408003d01680a403c011,65,0xe81198e550caa914ea29ce14c04b110d00a0e4b744b311a7279831045f20c84192457f032001d414d4273403f8a0d27404864ac20bea17d82fccafe95f8003e57c410e8025009e1d503b087650a0c1080467866112400c183a5875700263e2c7cc0e9920b65618ac1957e2aec57b42b5897407b84ef09f80c39⟩,
⟨5640,0x49614e07e83a81d00cd06082e81700b005001c80e0066032014008c03d016807801e006,36,0x18cc27888e592ce2a863a1ca7614ea29ce14b829590d00a0e05ac96e926227984ec86208be419081d503a405061d32416c4900bf32b0c2fa83b095832afc55d8af6856b⟩,
⟨5628,0x1babd6469b80d206602000f405a01e,70,0x875911429a257f04ae95f5192458203b089200eac55e4aba80142b0650c061c86a20e9033c88a8114a0da23a044a50cdd0eae45e43b293800a1423a4af7875412e00098535007f2afc271832001d407b80d4c0e389cd003e1080330874b060c4ef0acb8050141a561061495762bda00600098f8b0a1614182b595741f303a6482d8974⟩,
⟨5621,0x6eaf647a6ed36e8fc1d40e8073036819a0c806082f01740b005782a414c0a004701f00e006c0350140080030,11,0x440c875935129a233684ae89662bea31b466e9150⟩,
⟨5640,0x22507903a81d00e605c02c01520a6,4,0x220643ac9a894d1⟩,
⟨5621,0xdd5eb234dc06902000f405a01e,69,0xc3d24c449904ae9608272e57d451b0c272bf80d4c32001c703a82734535001f00fe014050695840ec210803308920060c1d583a580132af255d4ac315832afc55d81ee13bc18721a883a40cf21f163e6074c915022941b44740894a19ba1d5cacb8c29003045e43b293800a16142882d850611d257bcaba075412e057b42b58974⟩,
⟨3713,0x6eaf4dc06902000f405a01e,61,0x4e303da01385db847420dc19004ab095d2a9e52c4a6894d2299e581c6241262190831b464a13992b1057d48a511500d441b4474087480ec2108046783060a1455dc9c0097019e4004c7c5850b0a0c3e6074c905b11d21d508bc95ef2ae857b42b589740eca00606148cdd0eae4f24acb894a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨5495,0x1bd7d91e6e84960fd07503201820b005782a414207001e80b403c011,55,0x2edc271906e2a9c52d8aa11545238a31b06240c8423664e645539584141a27305700b600398073400f850703da01389e684742c0214fc32007540e901d8421008cf0cc20c183a5850a2aec55dcaf680131f16142c2830f981d32416caf7856b27784f249310c6d⟩,
⟨5621,0x6c8f4dc24b11285e026c11007e83c81e20c1054829814009003400f405a01e,69,0x13191f0832f084d08c01d64114876301d4087e417041492dd15c0329c85988e7128a472c8e2912108e83bcc8da8feb1a8034e869982832c1043ac712116f0fe6233c48e83060e9614289c00cf21f16142c2830f981d32416c8bc876529d85344a5894e7292a52e0a74154329d44340931115012404528af688e92bde55d02b58754⟩,
⟨5495,0x6eaf647a6e02000f405a01e,57,0x7f141a29a8ac20cda273257d44ae89662aee49886368420124014289c0157e2aec45e43b283dc185233743ab93bc27fa51cc4a506a20e9033c88a8114a0da2581474093f02b2e00600098f8b0a1614187cc0e9920b61d2c33088cf11d257bcaba075412e057b42b58974⟩,
⟨5621,0x44a21d0f804001fa0f207883a819a0b805802bc1520a6,5,0x11b52c10472c8b792dd⟩,
⟨5621,0x36459ba08c04001fa0ea06683041780b005782a414c0a003801a80c80490200078038011,46,0x6f838a08e82ed869d12d81878387091a160825b8440c9b28c2717f22fcc62095f52a865344a7614ea29ce2574868095a0a1433c80098f8b0a1614187cc0e9920b65618af79150190832489cb95832afc55d8af68974⟩,
⟨100,0x337424b088030414204901c00c005c02400f007002200c,16,0x2764019023a15b3039a14fc320001400a0004c7c5850b0a0c3e6074c905b⟩,
⟨2378,0x3757a6e02000f405a01e,66,0x4608a2c187a2ed8931126424bc3398afa8064028829a800f807f00a02834ac215882aee452835106d12c0a3a044a5147327e04f249de0cdd2b2e1d203b08420119e198448e8920060c1d2c3ab938012e033c80098f8b0a1614187cc0e9920b65618ac1957e2aec23a43aa11792bde55d0af6856b12e81d9400c0c29⟩,
⟨3713,0xdd56d3b58e10107e83040e806c02480e0060011,16,0x28de5188460879e186828b01ed0c6f19762ed8931126424bc5618ac80ce6⟩,
⟨5495,0xb802000e206c0338124060011,3,0x1e7851a83d2⟩,
⟨3713,0xdd56d3b58e10106081f00e806c02480e006002400a0044018005,21,0x8c1146c28b065d8bb624c24970637957717e6051000f947328cc33707408ce62b205758ac30050⟩,
⟨5621,0xdebed3b4dda4008003c81e20b0034012408003801800b804801e00e005002200c,34,0xb04095d184e45d48a80bf30d441b440a2160500c8007c9f813bc0a144e004b80cf22b0c560cabf15762bda57bc02800131f16142c28315741f303a6482d8974⟩,
⟨5628,0x6d3b6420f407883b01ca0c406082c015209b,6,0x737910322ea454074c8f98⟩,
⟨5633,0x1a00ca04901e80b4010005,6,0xadc81440cc20c183ab074b⟩,
⟨5639,0xda769bb48020808003c81e20e605801a009204001c00c005c02400f007002200c,29,0x160812ba45d48a806a20da20190b0293b727d614289c0097019e4004c7c5850b0a0c3e6074c905b2b0c560cabf15762bda57bcaba0974⟩,
⟨3176,0xd3702c00e006802000f405a01e,94,0x7788da01aae3dd88d712fe20b8331c96a9097247031a0aac9552296252f4a7414e72be601909dd13f727dc4fa8b0286d014d457f0298014213c2141c00d13cb2c0e4d849b28c2717f22fccb008cdc2bea1d20490050a19e445e43b2957a11d257bc3aa0c932bac56180280e81188e4e489cb876127002834ac215882b2030a400c00131f16142c28315741f303a6482d89700eae1d2c3ab0306123a1984467842018de560cabf15762bda15ac4ba094a⟩,
⟨5619,0x1b4ed6469bb3a20f9078830416009b034812408a005,15,0x57f036892db26c81c145350bf917e605080a209e12b0c560cabf1576⟩,
⟨3176,0x69b816007002000f405a01e,70,0x1c50bb608e83e286dc121229ce55388680963274056cc0320cdc27624edc00f801a2be6486465d8a3f187231a063787481240142867900142bde5758ac300501d02311c9c913970ec24e0050695842b105640614894a0030560cabf157600263e2c28585062ae83e6074c905b12e057b42b589740eae1d2c3ab0306123a19844678420⟩,
⟨5619,0x1b4ed9081c40d2049,3,0x2fcc5198a35⟩,
⟨5621,0x7103601a00ce050024811006002400a0030010005,6,0x4fc023e0f3a505ca30801a⟩,
⟨5628,0x20803881b00d006702800c005c01e0088030010006,7,0x5ac55b81c70f3a4ec49db9461⟩,
⟨5639,0x6b234dd9d108002f01600af04381e80e206f033813008002d,20,0x29d43bdc4b588e723e237348f78d5a14aa2a985548ab718cc1d503b2905b12e825c0abf1576⟩,
⟨100,0x34dc0b002000f405a01e,91,0x28b05db0c4425b00914737123413cc440c4ad115002d61b440e380642c0a4b709b293ba28304fb09d80cdc28c85188a3014660f3a581c2980507279657f0535014213c257d45fc8bf32c0257cc1e90c680ea81d204900cf2002845e4af7876519265758ac300501d02311c9c913970ec24e0050695842b105640614894a0030560cabf157600263e2c28585062ae83e6074c905b12e057b42b589740eae1d2c3ab0306123a19844678420⟩,
⟨100,0x1a6e02000f405a01e,56,0x156e05ac3ce81c728c44ee89d813ec27dc4fa8b0283d22bd81c1c63786d0234e45000320050141a5610ac41590129430a400c157a22f223a4af79583002855f80098970270055d87c595ed0a161d503a407650a0c3a647cc105b12e8233c33083060eac1d2c2b59574⟩,
⟨2378,0x88014006001f00d8044018008,3,0xce80e381cd⟩,
⟨3176,0x69b84960c10588244050010,3,0x1b447a6836f⟩,
⟨3713,0x6c8b58e0fd06d03581880b8050026410e060,3,0x36d097f0bb6⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨3181,0x6c8c1e0070,2,0x6370c6d⟩,
⟨3182,0x6eab58e0f007501a80d2049,8,0x188e320caf99397192631bcac81586⟩,
⟨5612,0x1b4ed9081a4092029,3,0x2fcc3820705⟩,
⟨5621,0x6b1c1e007003501a4092029,9,0x70a188231cc64215ec272e3248ac30c6d⟩,
⟨5628,0x1a6ecbb892c15c0ac,5,0x11792ae048acab71574⟩,
⟨5639,0x3755ac703501a4092029,7,0x1c286239593183657b0ac30705⟩,
⟨5641,0x1a6c07882c408003a,6,0x46f91d2245855a8abb0974⟩,
⟨5642,0x1baad6381c00d40690330190090029,8,0xe4a311cac98a031836324c5f99586⟩,
⟨5643,0x8c0440070030014807c03601900a0044018008,3,0xaf00ec0386⟩,
⟨5644,0x34dc24b05702b0150028,3,0x48b036506d1⟩,
⟨5645,0x1b4ed9083c41d20c9,3,0x4d6095a12b6⟩,
⟨5620,0x8340e406a01c00c005202400a0044018005,5,0x15f42c0a08749f6004f⟩,
⟨5646,0x3e20f207403681a00c90620264124087,5,0xdde1ede53ecaa09542⟩,
⟨5647,0xce803a01b40d806783241740b804d8264122087,5,0xd2129fc3ce46c40d3b⟩,
⟨5648,0x1b7dd6383e01e4078,3,0x324865e0c7f⟩,
⟨5649,0x34da0e7063821c09c048,4,0x154e28346f30de4⟩,
⟨5650,0x34dd9d106082e81620a9,3,0x45e489d9140⟩,
⟨5651,0xdd583f018008002080e0060020,4,0xbc4502866e9597⟩,
⟨5652,0xdd583f010007103401940a0030,5,0x79e180a519866e9597⟩,
⟨5653,0x6eab58e0ea07482a40f0065,6,0x62213972b0c56406048c04⟩,
⟨5654,0x8003e81c40d00650280124060005,6,0xa30879e021c30146058115⟩,
⟨5655,0xbf02000fe06e02f016c08203b,2,0x47808f2⟩,
⟨5656,0xb801c40dc0680308140082030,2,0x3d00990⟩,
⟨5657,0x5f00fa06c03281840b6041,3,0x26305ae0992⟩,
⟨5658,0x3e20ec07203701a80d0066832011804c,6,0x52f126e2a0c53bcaa09542⟩,
⟨3301,0x33440f8050026012607903501a00cc04901b8080014008,12,0x23de339466109802792071026584bc092625d082d8f98⟩,
⟨5659,0x3755a6c07c024c0d2049,7,0x311c51f8fc119763f109c18c5a⟩,
⟨5660,0xce8024c042019,10,0x8f787ab17761868257864012e8496082d8f98⟩,
⟨5661,0xd3604601f00a104c024c092037,19,0x2e580170cbc1776132c14a82941b1449609c182bb097825d082d8f982c38124cab81576⟩,
⟨5661,0x34d826708c03f4142098049812406e008,34,0x306d327e00d987d7959704124d54ac800f1093c2e58b0e82951b143efc25e09b4169a00b80e182bb1d2458702499570270649604ba105b1f3055d87db11ef⟩,
⟨5662,0xd91899c1e0093014808003200a,4,0x2b62565c6369590⟩,
⟨5663,0x6f5f4d826708c02a014209303080f806e019,16,0x50a0ebc2c5028f12e8416c7cc02bb2ae05600ac20fbe27065870abb06d3⟩,
⟨1644,0x69b04ce11807e83e41ce0a104c024c06e008,81,0x60a28960f689f7037f043e26403e386e30e302fcc6380c471f82565cb0f8b962c3c2e208fc121e16fa472c3361190246844cc899069221f644003338ffc2a865564aa90fd129c0553caa6954c2aa2496836992051f5e309c6c50f8c1f1a3ed07e2157c18b455b8ac015841f7c12f04da09b2136226c04d98b4d005c070c15d8e922c38124cab8138324b025d082d8f982aec3ed88f793a0⟩,
⟨1644,0x34d826708c03f41f20a104c024c06e008,41,0x161f1272457cacb8a0f19064848ac18c472a9e2e5864515c226b04d489aa866c274036287df8fc418b426d04d88b4d005c070c15d8e922c38124cab8138324b025d082d8f982aec3ed88f7961d⟩,
⟨645,0x69b02300a104980dc052010,8,0x50a0da092c105b1f300aecab81576⟩,
⟨1763,0x6eaf6459d013384001600a8050024c10005901f00f0076019,30,0x1f784150ab43e6ca7410cd247447e866e8ce10fc420f45758b9609ae13502708cc319643628ab8161c23e247bc92c105b1f30565c3f50830⟩,
⟨5661,0xd9169b02020fd04981c00b2019,13,0x4e1187a2e58931126424bc36287e2125820b63e609c18c5a⟩,
⟨2117,0xd9169b02020f804981c00c205901f00f006e019,11,0x30f442284d909c23efc7e2125820b63e609c18c5a⟩,
⟨5664,0x6eaf64410104982000f205901e00ec06e019,7,0x2bac41f04d709a8496082d8f98⟩,
⟨5665,0xd9169b02020f804981e00e005901f00f006e019,11,0x49705cb0c3d108a36287e2125820b63e609c18c5a⟩,
⟨645,0x6eaf645a6c13382a0126019,50,0x4850c0b0fbe13645fc8ce1172c3104932925d24c25884b100cdd2c3a1b8c14287ea0dce0ebc3e007bc0f941f700e195b1051e09283698d8a1d243f104ba125820b63e609c18c5a05765870abb08301f6c47bc6420c8a1f7e4f24a401597⟩,
⟨1763,0xdebec884ce09303f81f40c20310100064014008,23,0x77c23884231258243c5af0b6116b813640e18e92097820c09e49480290e1f283de07c012e8496082d8f98⟩,
⟨5553,0x1bd7dbf6c841e00e407002000fe07d03501840b603e01e00dc062020,14,0x5ef888a0f9c302c4960b6a0c14243c5af0b6116b85134a401487⟩,
⟨1763,0x1babd9169b04ce10107c8280130093,50,0xa6a0e2426a8228490287c309b256c414186e322be283c14a8ce1172c3374932925d24c849846c50fc42706316815d961c10603ed8ac195c2190832287df93c92b2e0a1424995700fb81f283de07c00f5655d88f789bc12e8496082d8f98⟩,
⟨5553,0xf807b83a81d00e407003241780b0054829814009d04c024c122088,20,0x1c6449e48128f2e1f8e4a68a8d14fd29dc52e09a794d329a0533c7120fbb1f303ef07c60fbf⟩,
⟨5661,0x34d817807c03a41920a904982000ec058,8,0x196a311c599916018723f109c18c5a⟩,
⟨5553,0x3757b22d36099c2020e00500260126058,41,0x55a0acc56c45cb0d8a1f6c1f7014188a106fe09200e2156e2c3a329c3e193831378283c14a04bc106058709e482bb2b06570837187ca0f5647bc92c097420b63e6014284932ae055d8a399597⟩,
⟨5553,0x1babd9169b04ce1010500260126058,45,0x7b8110a497092f15b11f60533c712161d1142329c50782830f860a500e20fbf1f884e0c15d84bc2c3820c07db0c8a2b0657089e494732b2e0a1424995700fb81f283de07ab2aec47bc4de097424b0416c7cc06e3⟩,
⟨5661,0x6eaf645a6c13384041f00e10498164062019,24,0x15d6211826b84d419c21ee066e925f24b849787df8fc410603ed88f78c8a2b2e1f283de07c012e8496082d8f98⟩,
⟨1763,0xdd5ec8b4d82670808280130093,54,0x2da08f60b303384a6792661c4844a066e8e4a22c04d602f5837f188e1ecc1e08a0f196a1364422829509c22e58b0e95b10dc626f46c50fc42706316815d956e2c3820c07db15832b844f24acb8285092655c03ee07bc0f801eacabb11ef12e8496082d8f98⟩,
⟨2117,0x69b04ce10007403241780a90530280126088,17,0x7da114c53508668e240d7e3efc41811f124b0416c7cc07270fb81eacabb11ef⟩,
⟨5553,0x26708003a81780b0054829c140093,13,0x14e9219a4d4445011281f7e20c08f8925820b63e607db11ef⟩,
⟨5661,0x10007f83a81780b705802a4140093,8,0x29ce43347d811fa23e2496082d8f98⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨5664,0xdd5edfb4d826708003241780a9050024c0b6019,28,0x108a392861f04c00bec20f4670961d2b623f109c18c5a2c3820c0a0515970fb81f283de07c00f5625d092c105b1f3032c8abb11ef⟩,
⟨5665,0x1babd9169b04ce100050024c0b2019,36,0xa500fa82bf0415193a156866e9091247458805758a0f09ae135026595702c38560cae10c8419143efc9eb14802b2e0a143e507bc0f5649604ba105b1f3032c8abb11ef⟩,
⟨5666,0x1bab13384001f80ea05802a414009304402000f2058,17,0xe281f5c533c61c961d1f60260c4420cdd1f7e25d082d8f98106047bca399597⟩,
⟨645,0x6eaf645a6c1338280130093,37,0xb56108a5880ad8923a2c44283c14182940388588465906e30f941f703d5925827060aec25e097420b63e60b0e083023de560cae10c8419143efc9e49597050a124cab81576⟩,
⟨660,0x69b02300a104c024c0b0037,14,0x1aa02482b6a071092c02bb097825d082d8f982c38124cab81576⟩,
⟨725,0x6f5f3a024a050826006e010,5,0x2d506cc25d092c1570⟩,
⟨145,0x3757b22d36099c130093,30,0xcc15af00021710042854201220b5426c8294172c226014293dd2792565c6c50fc412e8496082d8f9827060aecb0e04932ae055d841815c2⟩,
⟨645,0x6eab5340e705b828413009304801840b2019,36,0x24de49e07190e3719d044c48940ffc29f853b8a4994e02a9e5534aa8931e256e48145078cbb099413845a68fbb1b143e347da0fc423e23ed84da09b312e8496082d8f98⟩,
⟨54,0xd3609282320e0054019406e02000f8064022008,15,0x401b01b6043e085432d03c30da655f062d02bb097825d09f693c6⟩,
⟨1763,0xdd569b016e0a9050824c0f0072,29,0x111421d645e0a6914e029bc3ff0622120519763e347da0fbf23e226d04d809b312e8496082d8f9822504d606238fc118b44e0c7db0fc4⟩,
⟨54,0xd9169b04ce0a104c024c038011,60,0x223e537894492eb1f58481843d8a0f08841fb4605097813221b8c894003615500e3ca3893d7278e4f0c0e20285172c423022785ae0ab415086c51258097825d082d8f982c3820c0ac195c2190432286248fbf17f24d606238fc1012231689c18fb623de3f101ee0248092655c0abb02bb⟩,
⟨911,0x13384640f207203501940c205802080f0070014,10,0x33183ff10b41fb46050991106047bca3893c7⟩,
⟨2171,0xd9169b04ce0a104c024c0c2011,42,0x60001e9043e085432d03c30da61b8c1c793ed278c0710142957c097858704180c8a2b0657085fc9358188e3f040488c5a27063ed88f78fc407b8092015d857312e8416c7cc0415006c124cab81576⟩,
⟨22,0x6c8b4d82670508260126011,36,0x2c0ef42278068026a04542ce15b221602e5843d80360490362892c02bb097825d082d8f982c38124cab81576106032285fe8bf9188e3f040488c5a27063ed88f78fc4⟩,
⟨54,0x99c25006501e00e00600290100064028008,7,0x30000f4821f042a20c08f7865a⟩,
⟨309,0x6c8b4d82670508260126008,48,0x12032036a86e7006c1b4c371838f09b24fb49d613d107be4f189e20209097858706450bf9188e3f040488c5a27063ed88f78fc406a816b82278368092620c02b9836612e82e587a3037f002c55b8ab8157624b0416c7cc0d8a⟩,
⟨22,0x3645a6c1338284130093,35,0xe3cada84e10dc61b4c1260135172c15cc7a3036606a80dfc00b0d8a24b00aecab704bc092655c0abb097420b63e606450bf9188e3f040488c5a27063ed88f78fc4⟩,
⟨309,0x99c23207903901a80ca06102080f0032014,3,0xe3c27084bc⟩,
⟨911,0x1baace806d81ce0b70530280126078,13,0xffc137a48146590cbb1f1a3ed07e2097423e2496082d8f98⟩,
⟨309,0xd36099c10007903901940c204101e0080032014,13,0x3fa08ca11c414683de026a138462d02bb097820c08f78c0a⟩,
⟨1018,0x133846010007903a0160078038010006402800a,7,0xfe82328471051a0f7841811ef⟩,
⟨2171,0x19d011806d81ec0b70548298140093,11,0x26ec3ed0ffc1f1a3ed04ba11f124b0416c7cc07ab⟩,
⟨5553,0x1b22d36099c3900e8064831812609104402000f207603280f0032014,18,0xa3913c811900fe85a68e03172c04d46c502bb097825d082d8f982c3855d86450c0a⟩,
⟨614,0xdd56c8b4d8267050024c032009,57,0x13f7086a51b40ca88c8000209941330051083a56c494d0ca710f630281c794fd29b65350a6994cf1c4845688940a0f0da60dfc126824c04900a0c15d956e2ae012f041815832b842fe49ac0c471f8231689c18fb61f881f703e507bc0f801eacabb11ef12e8496082d8f98⟩,
⟨5553,0xd3603f813009304001e40e405801f00dc02a008,20,0x884071025e097420b63e60b0e0c82189231687e20fbf083a06a000080bf0576124cab81576⟩,
⟨5554,0x3c41dc0e807083241820be05e02e01600a0,6,0xaa194ea238a4334953125c⟩,
⟨5664,0x1b22d36099c1fc0f704c024c0f2015,60,0x11ec24b0a408ce00fc651bca3694730f66266063815b2141e2bac5cb04cb09ae1384ad890910ab4105c20a841d1b1447c4ac195c2190432286248fbf17f21f703e507c00f5625d092c105b1f30099800b04932ae055d865388a610604db09b49358188e3f040488c5a27063ed88f78fc4⟩,
⟨5665,0x1ba9d3603f810007903b01c40ca05b02080f806e031,11,0x23d8496148119c01f8c3f5146f28da51cc3d98998⟩,
⟨5665,0x1b22d36099c1fc0f70548260126079,57,0x15451f5c4714ad912a624b831c0b108a0f15d6132c26b84d4172c07bc09a962026d24db04530ca71b14587041811f12b0657086410c8a18923efc9ac07dc0f941ef03e007ab12e8496082d8f9804cc005824995702aec330c6050bf9188e3f040488c5a27063ed88f78fc4⟩,
⟨2608,0xd9169b04ce1b60548298130093,37,0x115a141e445851807c329a852c08bf89bb10f63ff0b108f8d1f6825d0ab811f124b0416c7cc15832b841f703d58fac071e00589ac0c471f8231689c18fb61f8802448f79576⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨5666,0xd9169b04ce1b607f03d814c0a004981e4076019,34,0x670042d085e2bac22784d709a816703e190b613763ff07c68fb4270658708f88c821914312462d0fc41f7e1ef03e007ab2aec47bc4ba125820b63e603f50830⟩,
⟨2608,0x6c8b4d82670db0298130093,38,0xa3904001198588065396220fd4196838c87b50da628c0605038f1f5812f0249957010602fe49ac0c471f82024462d13831f6c3f103e507bc0f560058abb11ef24b025d082d8f98⟩,
⟨309,0x6c8b4d82670f803dc130093,44,0x238a49707b48c7006fe2e583e383c3026a5884b100c8026d24db090312051b1455f0624956e2c38124cab80c8a17f24d606238fc1012231689c18fb61f881f703e507bc0f560058abb11ef24b025d082d8f98⟩,
⟨5664,0x13381d00d003c01c00c80520240100064028008,6,0x9f5821707f807a441811ef⟩,
⟨5664,0x1b22d36099c4420fe0540260126079,41,0xb961f3613842ad15b1082a58803f5065a0e321ed43698d8a097858704180c8a0f941ef03e007ab12e8496082d8f9804cc005824995702aec330c6050bf9188e3f040488c5a27063ed88f78fc4⟩,
⟨614,0xd9169b04ce0a90530260126079,41,0xa0f19ca456861c90eb221a1f6815d961c106047c492c105b1f30560cae1135817fa2fe46238fc118b44e0c7db0fc40fb81eac8f78266002c024424995702aec5380a6901352a8653785180cc3⟩,
⟨614,0x6c8b4d82670530260126079,37,0x123a219a47cc93191fa18e02408b1007c70f6a09984ba157c23e2496082d8f9826b0311c7e0809118b44e0c7db0fc40fb81eac00b157623de554ca6e14e729b65580a6e8a30⟩,
⟨309,0x3645a6c1338298130093,25,0x7c70fb431c04de1261196432ec13301352a865380a6f0a301f8825d092c105b1f3055f07e080910f560058abb11ef⟩,
⟨614,0x6eab3a00f105b8280126078,7,0x49846590cbb1f88496082d8f98⟩,
⟨22,0x1b22d36099c130093,43,0x56c85078b960996138413307c318e046443e387db226644d04501128225644c809a87dc0f5600589ac0c471f820244ac195c21b143f104ba157c2706316824995702aec20c08f8925820b63e607db11ef⟩,
⟨145,0xd91e9b04ce0a804981e4062019,32,0x86a06d80d40c87000232100740c480fd412cc3da86d3057612f041813fd2b2e56406080c5a26f2309c9aa8fbf1f6c47bc9c187c012e8496082d8f98⟩,
⟨232,0xdd5ec901e20ea05b82a414009303c81d00e607003300c405c019,44,0xeda2ad4497892c19c2587491d0cdd2bae5168a2a944e289e49703558b4f099613844660af5118e32206438c0916c02cb058a0fbb1f7a3ef025e14732900521cacb87dc0f941ef03e0097424b0416c7cc0727⟩,
⟨309,0x6eaf4d810005b82a414009303c81d80e4070033016407603700e006402c00e,41,0x92f0eda149c2e003152b5e14f01ee036a28bc4fc457404dc107a3384b0e8d8a1f1a4e0cb0e13dd290e565c3ee07ca0f781f003d589740e4e1d503be04d409ae42442ad15702aec496082d8f98⟩,
⟨232,0xd91e9b016e0a9050024c0f207603800ec06e019,46,0x57088470f5a04d40cf04350002105020a80bf0802135c26a04e10cc6232046602bb09784ff4a3995970f941ef03e0097424b0416c7cc07ea17c203a03be0c6d0f5655d860813792b20563461393551f7e3ed89c18c5a⟩,
⟨309,0x1bab07883a81d00b705802a414c0a004981e40ee037,14,0x875910d299e3e9c9318fb023f433844470ca723e2496082d8f98⟩,
⟨2608,0x34d8100078839c17a0b705802a4126091,18,0x8c18f64239647148da95452a7245e87d71221232248e892c105b1f304e0c7db116d⟩,
⟨2117,0x69b04ce10007403241780a90530280126091,2,0x7250845⟩,
⟨3301,0xd3607c42f010005e02dc1520a6050024c0f2076,15,0x45fc8668ca429d85508aa291f10fb81f283d5957624b025d082d8f98⟩,
⟨2608,0x1babd9269b04ce100078839c1520a004982440f207403001580a8048,36,0x22fe3e9c8ce936c238047146728cdd1ed224145d00aea2b06283c4228ce12c3a28c0a3995970f941ef03e0097424b0416c7cc013522da44a03ee07ab2aec47bc4181383⟩,
⟨232,0xd91e9b04ce0a004981e40e0019,43,0x2b8442387ad1460130026b84d409c228bc07408c8119804d48b68c6d097820c0ac6940a28e6565cac80c1018b44de461387dc0f941ef03e0097424b0416c7cc112801221eacabb13551f7e3ed89c191ef⟩,
⟨2608,0x6c8c2020ea04981e40c005602a00ec06e031,11,0x2b8441f07ad2b1a56403e507bc24b025d082d8f98⟩,
⟨3301,0x6f5f6480ea070036012606002b015007c03c01d80dc040019,8,0x85e113c570849e12e8416c7cc07ea⟩,
⟨5664,0x6eac2000ea05b82c01520a004982000f205b01f00f0076037,11,0x48e8b0e8cdd19c21f8841e925820b63e60acb87ea⟩,
⟨145,0x6c8f4d8267050024c0f2019,59,0x10541690efe0ab40c483a310911be637ec71388451ebe3928507958315d42d58b100ce514600dfc26584d709a813845a687b30e9c0f0445c80e8225002443e007bc0f941f703d5925818b455b8ab804bc12e8416c7cc161c2aec20c0ac68c2726aa3efc7db11ef27064f58acb9590⟩,
⟨145,0x1a6c1338260126079,36,0xa5c0c54ad781980002113c2d700f115c2127826b84d409c22d3414a02d5113026d0048897424b0416c7cc13830576587024995702aec20c0ac693c927ba565cac80016⟩,
⟨232,0xd36099c20009804981800b603e,55,0x4eac0040317038a0ef43af8a81033016d04868c0b122e000410484310866113c66e80f1093c19b05a6824805280b5444c0cb2057612f04ba105b1f30587024995702aec20c09de13c927ba5200acb9590197802445f08b60184e4d547df8fb623de00589c18c5a⟩,
⟨2117,0x6c8f4d824a08081e00ca05b,11,0x33744c5126418ce25d092c14802b2e564065e0b60⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨232,0x34d826704c024c0c005b,30,0x24e85ae108603a06c5097424b0124cab8158d113032c84228be116c0309c9aa8fbf1f6c4e0c62d105b1f3002448f788302b2e564000b1576⟩,
⟨232,0x1a6c133826012605b,42,0x47a83bd121e2d706058992122e177c66e89390cd803a012402d5196421145f08b6018b40aec25e097420b63e60b0e04932ae055d84180c2726aa3efc7db11ef27064f24a4015972b2032f00488016⟩,
⟨1181,0x69b04ce10004c024c0c203e,33,0x14e01ff85544894114e169a587c14a09b319643e347da0974092655c0abb083023e2496082d8f982792565cac81205197802449aa80161f7e3ed89c191ef⟩,
⟨1644,0x6c8f4d826708083e4126019,27,0x53807fe07da22501b4cb0f07ab24c226f04de89b41f1a3ed04ba02bb2c3855d88f8925820b63e6090293551f7e3ed89c191ef⟩,
⟨2117,0xce8099c49411805080fc032008,7,0x7f82a1046b0b5c25d092c0830⟩,
⟨22,0xd36099c130093,45,0x11280da63ff000314e001e2554424e931e113021145a6824805280b544d98cb20cd82d580741205197802449f813c92b2e4d54ac800161f6c47c48f788301f1a3ed07df897424b0416c7cc13830576124cab81576⟩,
⟨145,0x37afa6c1330928142019,15,0x4adb008d279225d015d855a21180dfc7a31258269055b8ab81576⟩,
⟨145,0x69b016e0a104c024c0f003e,50,0x9e29406040817601428bc907864d60371954c102c3ed8453957c097858705dd89b30b3842c02b9855a211825d0124037f1e8c49609a4156e0576575864515902b063f086238fc118b44e0c65d95970122005824995702aec416c7cc0fc4⟩,
⟨232,0x34d80a104c024c07c037,36,0x4140e405c10b6f2b5e0660000803027724f449eb93c627884f0c10484bc12e858705dd855a21181670858024806fe3d1892c1348002c416c7cc156e092655c0abb02bb⟩,
⟨48,0x1a6c050826012603e,42,0x18a81a70330143c00084c0006050209dc93d127ae4f1c9e313c4278608102708cc2012220bc07402480ae60dfc2ce055a1e8c42c0846097424b00aecab7161c092655c0abb0bbb2690005882d8f98⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<89 then (if page<44 then (if page<22 then (if page<11 then (if page<5 then (if page<2 then (if page<1 then 0x8257dcaf88040007e00f801e803c007600e801c8038006e00d401a0032006200bc016802c005600a80148028004e009801295b90048008c01100210040007c00f001d0038006c00d0019002e005400a001300240044008000f001c003400604e4001600280048008000e00180028004000600080008000 else 0xfa578403e007b00f401e403c007700ec01d403a007300e401c4038006f00dc01b4036006b00d401a4034006600ca018c031061800c2018002f960200bc0174afa005c01ec016caf0005900b0015c02b005500a8014c029005100a0013c027004d0098012c02500490090011c0230045008858040218042) else (if page<3 then 0x16e02d805a80b4016602c805880b0015e02b805680ac015602a805480a8014e029805280a40146028805080a0013e0278b02809d0138026c04d0099013017f846a0289012e025804a809401260248048008f011c5704046808c011602280448088010e02180428084010615f00410081010001fc3d3807e else (if page<4 then 0x1ee03d407a00f301e403c407800ef01dc03b407600eb01d403a407380e601ca039007180e201c2038006f83e101bc037406e00db01b4036406c00d701ac035406a00d301a4034406800cf019c033406603e40196032806480c8018e031806280c40186030806080c0017e02f805e80bc017602e805c80b8 else 0x25e04b80969616025804ac09501290250049c09301250248048c09101210240571c08f811e101c56a808e95bf2ba6047008d811a0f4c046408c0117022c045408a011302240444088010f021c0434086010b2bf604280848108020e0418082810402060408080810001fe03f807e80fc01f603e807c80f8))) else (if page<8 then (if page<6 then 0x2dc05b40b6016b02d405a40b4016702cc05940b215b302c605880b0816002be05780ae815c02b605680ac815802ae05580aa815402a605480a88150029e05380a6814c029605280a495fa0290051c0a301450288050c0a10141028004fc09f013d2b3404f009d813a027204e009b0134026604c80988130 else (if page<7 then 0x35806ac0d501a90350069c0d301a50348068c0d115b6034206800cf819e033a06700cd819a033206600cb8196032a06500c98192032206400c7818e031a06300c5818a031206200c38186030a06100c18182030206000bf817e02fa05f00bd817a02f257900bc017702ec05d40ba017302e405c40b8016f else 0x3d407a40f401e703cc07940f201e303c407840f001df03bc07740ee01db03b407640ec01d703ac07540ea01d303a407440e801cf039c07340e601cb039407240e4094a2c16071c0e301c50388070c0e101c1038006fc0df01bd037806ec0dd01b9037006dc0db01b5036806cc0d901b1036006bc0d701ad)) else (if page<9 then 0x44a089011182220442088010f821e043a57c0afe821c0436086810c8218042e085810a8214042608481088210041e0838106820c0416082810488450410081c10302050408080c1010201040007fc0ff15b103fa07ecae501fa03f207e00fb81f603ea07d00f981f203e207c00f781ee03da07b001b01eb else (if page<10 then 0x4c8098c131026104c0097c12f025d04b8096c12d025904b0095c12b025504a8094c129025104a0093c127024d0498092c12502490490091c12302450488090c1210241048008fc11f023d047808ec11d0239047008dc11b0235046808cc1190231046008bc11715ac045a08b0115822a045208a01138226 else 0x5460a8815082a0053e0a7814e829c05360a6814c8298052e0a5814a829305240a44148161e051e0a38146828c05160a28adb95b505100fe814395b0050c0a10141828205020a0013f827e04fa09f013d827a04f209e013b827604ea09d0139827204e209c0137826e04da09b0135826a04d209a01338265)))) else (if page<16 then (if page<13 then (if page<12 then 0x5c80b8c17102e105c00b7c16f02dd05b80b6c16d02d905b00b5c16b02d405a60b4816882d0059e0b3816682cc05960b2816482c8058e0b1816282c405860b0816082c0057e0af815e82bc05760ae815c82b8056e0ad815a82b405660ac815882b0055e0ab815682ac05560aa815482a8054e0a9815282a4 else 0x6440c84190031f063c0c7418e031b06340c64ad78318062e0c5818a831406260c481888310061e0c38186830c06160c281848308060e0c18182830406060c08180830005fe0bf817e82fc05f60be817c82f805ee0bd817a82f405e60bc817882f005de0bb817682ec05d60ba8af582e905d00b9c17302e5) else (if page<14 then 0x6c20d801af835e06ba0d701ad835a06b20d601ab835606aa0d501a9835206a20d401a7834e069a0d301a5834a06920d201a38346068a0d101a1834206820d0019f833e067a0cf019d833a06720ce019b8336066a0cd0199833206620cc0197832e065a0cb019595a606540ca41940327064c0c941920323 else (if page<15 then 0x73e0e781ce839c07360e681cc8398072e07f01cb039507280e4c1c90391071c0e341c6038b07140e241c40387070c0e141c2038307040e041c0037f06fc0df41be037b06f40de41bc037706ec0dd41ba037305aa0dc41b8036f18d00db81b6836c06d657a01b5036906d000601b3836606ca0d901b18362 else 0x7b856a41ed95f607b40f641ec03d707ac0f541ea03d307a40f441e803cf079c0f341e603cb07940f241e403c7078c0f141e203c307840f041e003bf077c0ef41de157707760ee81dc83b8076e0ed81da83b407660ec41d803af075c0eb41d603ab07540ea41d415a7074e0e981d283a407460e881d083a0))) else (if page<19 then (if page<17 then 0x83e107820e841c0836106820c8418082e105820a8414082610482088410081e1038206840c081610282040407080c101420204030804100420003ff07fc0ff41fe03fb07f20fe01fb83f607ea0fd01f983f207e20fc01f783ee088c0fb41f603eb07d40fa41f403e707cc0f941f183e207c00f7c1ef03dd else (if page<18 then 0x8c0117c22f045d08b8116c22d045908b0115c22b045508a8114c229045108a0113c227044d0898112c22504490890111c2228444088611082208440087e10f821e843c087610e821c8438086e10d821a8434086610c82188430085e10b8216842c085610a82148428084e10982128424084610882108420 else 0x940127c24f049c0936126824c8498092e125824a8494092612482488490091e1238246848c091612282448488090e578c24304850908120c2410481090011fc23e847c08f611e823c847808ee11d8af3047508e811cc239047108e011bc237046d08d811ac235046908d0119c233046508c8118c2310461)) else (if page<20 then 0x9bc137426e04db09b4136426c04d709ac135426a04d309a4134426804cf099c133426604cb0994132426404c7098c131426204c30984130426004bf097c12f425e04bb097456e025c84b8096e12d825a84b4096612c825883720960587025784ae095a12b025584aa095212a025384a6094a128c25104a1 else (if page<21 then 0xa3c147428e051b0a34146428c05170a2c145428a05130a241444288050f0a1c1434286050b0a14142428405070a0c141428205030a04140428004ff09fc13f427e04fb09f413e427c04f709ec13d427a04f309e413c427804ef09dc13b427604eb09d413a427404e709cc1394ad084e309c4138427004df else 0xab415642ac05570aac15542aa05530aa415442a8054f0a9c15342a6054b0a9415242a405470a8c15142a205432bda57bc2a105410a8014fc29f053d2bdc14f029d853a0a7214e029b85360a6a14d029985320a6214c0297852e0a5a14b0295852a0a5214a029395a30a4c149429205230a441484290051f))))) else (if page<33 then (if page<27 then (if page<24 then (if page<23 then 0xb2e16582ca85940b2616482c885900b1e16382c6858c0b1616282c485880b0e16180320c290b0a16102c105810b0015fc2bf057d0af615e82bc85780aee15d82ba85740ae615c8ada05710ae015bc2b715be0ada15b02b5856a006615a42b405670acc15942b205630ac415842b0055f0abc15742ae055b else 0xbac17542ea05d30ba417442e805cf0b9c17342e605cb0b9417242e415e92b3c171c2e305c50b88170c2e105c10b8016fc2df05bd0b7816ec2dd05b90b7016dc2db05b50b6816cc2d905b10b6016bc2d705ad0b5816ac2d505a90b50169c2d305a50b48168c2d105a10b40167c2ce859c0b3616682cc8598) else (if page<25 then 0xc2c185430a06130c241844308060f0c1c1834306060b0c14566430486080c0e181830286040c06180830086000bfe17f02fd85fa0bf217e02fb85f60bea17d02f985f20be217c02f785ee0bda17b02f585ea0bd217a02f395ba0bcc17942f205e32c2617882f085e00bbe17782ee85dc0bb617642ec05d7 else (if page<26 then 0xca8194c32906510ca0193c327064d0c98192c32506490c90191c32306450c88190cae006422b901904320063f0c7c18f431e063b0c7418e431c06370c6c18d431a06330c6418c4318062f0c5c5730316862c0c5618a831486280c4e189831286240c46188831086200c3e187830e861c0c36186830c8617 else 0xd281a4c34906910d201a3c347068d0d181a2c34506890d101a1c34306850d081a0c34106810d0019fc33f067d0cf819ecaf2867a0cf219e033b86760cea19d033986720ce219c0337866e0cda19ac33506690cd0199c33306650cc8198c33106610cc0197c32f065d0cb8196c32d06590cb0195c32b0655))) else (if page<30 then (if page<28 then 0xda81b4c36906d10da01b3c36706cd0d981b2cb0606ca0d921b2036386c60d8a1b1036186c20d821b0035f86be0d7a1af035d86ba0d721adc35b06b50d681acc35906b10d601abc35706ad0d581aac35506a90d501a9c35296060d481a8c35106a10d401a7c34f069d0d381a6c34d06990d301a5c34b0695 else (if page<29 then 0xe1e1c38af6070d0e181c2c38507090e101c1cb0387062bea1c1438207032c141c0838087000dfe1bf837e86fc0df61be837c86f80dee1bd837a86f40de6576037906f10de01bbc37706ed07641bb037586ea0dd21ba037386e60dca1b9037106e10dc01b7c36f06dd0db81b6c36d06d90db01b5c36b06d5 else 0xe9c1d343a6074b0e941d243a407470e8c1d143a207430e841d043a0073f0e7c1cf439e073b0e741ce439c07370e6c1cd439a07330e641cc4398072f0e5c1cb4396072b0e541ca439407270e4c1c9439207230e441c84390071f0e3c1c7438e071b0e3457f838c87180e2e1c5838a87140e261c483888710)) else (if page<31 then 0xf1c1e343c6078b0f141e243c387860f0a1e103c187820f021e003bf877e0efa1df0ad1077b0ef41de43bc07770eec1dd43ba07730ee41dc43b8076f0edc1db43b6076b0ed41da43b407670ecc1d943b207630ec41d843b0075f0ebc1d743ae075b0eb41d643ac07570eac1d543aa07530ea41d443a8074f else (if page<32 then 0xf941f243e407c70f8c1f143e207c30f841f043e007bf0f7c1ef43de07bb0f74575c3dc87b80f6e1ed83da87b40f661ec83d887b00f5e1eb83d687ac0f561ea83d487a80f4a1e903d187a20f421e803cf95f20f3c1e74b0a079c0f361e683cc879800ce1e5cb0c07960f2a57fc3ca07930f241e443c8078f else 0x101420244040807100c201440208031004200440007ff0ffc1ff43fe07fb0ff41fe43fc07f70fec1fd43fa07f30fe41fc43f807ef0fdc1fb43f607eb0fd41fa43f407e70fcc1f943f207e30fc41f843f007df0fbc1f743ee07db0fb41f643ec07d70fac1f543ea07d30fa41f443e807cf0f9c1f343e607cb)))) else (if page<38 then (if page<35 then (if page<34 then 0x10902e6442388461088210c4210841108020fc41f083d2c4020f041d883a107220e041b8836106a20d04198832106220c0417882e105a20b0415882a105220a04138826104a209041188221042208040f881e103a207040d881a1032206040b8816102a205040988121022204035c080f0bb42034406080b else 0x110e2218442888411062208440888010fe21f843e887c10f421e443c087710ec21d443a087310e421c443815a410de21b8436886c10d621a8434886810ce2198432886410c62188430886010be217842e885c10b6216842c885810ae215842a885410a621484288850109e2138426884c109621284248d0c) else (if page<36 then 0x118a231046188c21182230045f88be117a22f045d88ba117222e045b88b6116a22d045988b211621e2045808af115c22b445608ab115422a445408a7114c229445208a311442284450089f113c227444e089b1134226444c0897112c225444a089311242244448088f026a2238446888c111622284448888 else (if page<37 then 0x12062408480890011fe23f847e88fc11f623e847c88f811ee23d847a88f42c2e576c47988f211e223c047788ee11da23b047588ea11d223a047388e611ca239047188e211c2238046f88de2c12237446e08db11b4236446c08d711ac235446988d211a2234046788ce119a233046588ca1192232046388c6 else 0x1282250049f893e127a24f049d893a127224e049b8936126a24d04998932126224c0018092f125c24b4496092b125424a449415ea124e24984928924124624884908920123e247848e891c1236246848c8918122e245848a8914122624484888910121e2438486890c121624284848908120e24184828904))) else (if page<41 then (if page<39 then 0x130025fc4bf097d12f825ec4bd09792b7825e04bb897612ea25d04b9897212e225c04b7896e12da25b0aed096b12d425a44b4096712cc25944b2096312c425844b0095f12bc25744ae095b12b425604ab895612aa25504a9895212a225404a7894e129a25304a589491290251c4a315dc128a25104a18942 else (if page<40 then 0x137e26f802d09bd137826ec4dd09b9137026dc4db09b5136826cc4d909b1136026b84d689ac135626a84d489a8134e26984d289a4134626884d089a0133e26784ce899c133626684cc8998132e26544ca0993132426444c8098f131c26344c6098b1314586401709891310261c4c309851308260c4c10981 else 0x13fc58444fe89fc13f627e84fc89f813ee27d84fa89f413e627c84f889f013de27b84f689ec13d627a84f489e813ce27984f289e413c627884f089e013be27784ee89dc13b627684ec89d813ae27584ea89d413a627484e889d0139e27384e689cc139627284e489c8138e27184e289c4138627084e089c0)) else (if page<42 then 0x147a57cc51e0a3b147431b851c8a38146e28d851a8a34146628c85188a2f145c28b45160a2b145428a45140a27144c28945120a23144428845100a1f143c287450e0a1b1434286450c0a17142c285450a0a13142428445080a0f141c28345060a0b141428245040a07140c28145020a031404280450009ff else (if page<43 then 0x14ee29d853a8a7414e629c85388a7014de29b85368a6c14d629a8ad00a6914d0299c5330a65172629905318a6214c25660b0d0a6014be297852e8a5c14b6296852c8a5814ae295852a8a5414a629485288a50149e29385268a4c149629285248a48148e29185228a44148629085208a402c3628fc2cf0a3e else 0x15682acc5590ab115602abc5570aad15582aac5550aa915502a9c5530aa51f92570c5520aa315442a845500a9f153c2a7454e0a9b15342a6454c0a97152c2a5454a0a9315242a445480a8f151c2a345460a8b15142a245440a87150c2a145420a8315042a045400a7f14fc29f453e15e214f629e853c8a78)))))) else (if page<66 then (if page<55 then (if page<49 then (if page<46 then (if page<45 then 0x15ea2bd05798af215e22bc05778aee15da2bb05758aea15d22ba05738ae615ca2b905718ae215c02b7c56f0add15b82b6c56d0ad915b02b5c56b0ad515a82b4c5690ad115a02b3c5670acd15982b2c5650ac915902b1c5630ac515882b0c5610ac115802afc55f0abd15782aec55d0ab915702adc55b0ab5 else 0x166a2cd05998b3216622cc05978b2e165a2cb05958b2a16522ca05938b26164a2c905918b2216422c8058f8b1e163a2c7058d8b1a16322c6058b8b16162a2c505898b1216222c405878b0e161a2c305858b0a16122c205838b06160a2c105818b0216022c0057f8afe15fa2bf057d8afa15f22be057b8af6) else (if page<47 then 0x16e42dc45b80b6f16dc2db45b60b6b16d42da45b40b6716cc2d945b20b6316c42d845b00b5f16bc2d745ae0b5b16b42d645ac0b5708fc2d58ad68b5516a82d4c5a90b5116a02d3c5a70b4d16982d2c5a50b4916902d1c5a30b4516882d0c5a10b4116802cfc3530b3e167a2cf059d8b3a16722ce059b8b36 else (if page<48 then 0x17642ec45d80baf175c2eb45d60bab17542ea45d40ba7174c2e945d20ba317442e84aef0ba0173e2e785ce8b9c17362e687408b98172e2e585ca8b9417242e445c80b8f171c2e345c60b8b17142e245c40b87170c2e145c20b8317042e045c00b7f16fc2df45be0b7b16f42de45bc0b7716ec2dd45ba0b73 else 0x17e22fc05f78bee17da2fb05f595f817d42fa45f40be717cc2f945f20be317c42f845f00bdf17bc2f745ee0bdb17b42f645ec0bd717ac2f545ea0bd317a42f445e80bcf179c2f345e60bcb12b22f285e40bc7178c2f145e20bc317842f045e00bbf177c2ef45de0bbb17742ee45dc0bb7176c2ed45da0bb3))) else (if page<52 then (if page<50 then 0x186030bc6170c2d185830ac6150c28184e30986128c24184630886108c20183e307860e8c1c1836306860c8c18182e305860a95d41828304c6090c111820303c6070c0d2c2a30306058c0a181230206038c06180a30106018c02180230005ff8bfe17fa2ff05fd8bfa17f22fe05fb8bf617ea2fd05f98bf2 else (if page<51 then 0x18e231b46380c6f18d831ac6350c6918ce31986328c6418c631886308c6018be317862e8c5c18b6316862c8c5818ae315862a8c5418a631486288c50189e31386268c4c189631286248c48188e31186228c44188631086208c40187e30f861e8c3c187630e861c8c38186e30d89538c35186830cc6190c31 else 0x196032bc6570cad195832ac6550ca91950329c6530ca51948328c6510ca11940327c64f0c9d1938326c64d0c991930325c64b0c951928324c6490c911920323c6470c8d1918322c6450c891910321c6430c851908320c6410c81190031fc63f06e318fa31f063d8c7a18f231e063b8c7618ea31d06398c72)) else (if page<53 then 0x19d633a86748ce819ce33986720ce32b9c33886708ce019be337866e8cdc19b6336866c8cd819ae335866a8cd419a633486688cd0199e33386668ccc199633286648cc8198e33186628cc4198633086608cc0197e32f865e8cbc1976584065d0cb919701290ae28cb7196c32d465a0cb3196409981c78cb1 else (if page<54 then 0x1a5434a46940d271a4c34946920d231a443484afc8d201a3e347868e8d1c1a36346868c8d181a2e345868a8d142baa344c6890d111a20343c6870d0d1a1634286848d081a0e34186828d041a0634086808d0019fe33f867e8cfc19f633e867c8cf819ee33d867a8cf419e633c86788cf019de33b86768cec else 0x1ad0359c6b30d651ac8358c6b10d611ac0357cb078d5e1aba35706ad8d5a1ab235606ab8d561aaa35506a98d521aa235406a78d4e1a9a35306a58d4a1a92573c6a40d471a8c35146a20d431a8435046a00d3f1a7c34f469e0d3b1a7434e469c0d371a6c34d469a0d331a6434c46980d2f1a5c34b46960d2b)))) else (if page<60 then (if page<57 then (if page<56 then 0x1b48368c6d10da11b40367c6cf0d9d1b38366c6cd0d991b30365c6cb0d951b28567c6c98d921b2236406c78d8e1b1a36306c58d8a1b125838add8d881b0e36186c28d841b0636086c08d801afe35f86be81371af835ec6bd0d791af035dc6bb0d751ae835cc6b90d711ae035bc6b70d6d1ad835ac6b50d69 else 0x1bbe3778ae30ddd1bb8376c6ed0dd91bb0375c6eb0dd51ba8160c6e98dd21ba237406e78dce1b9a37306e58dca1b9237206e395c41b8c37146e20dc31b8437046e00dbf1b7c36f46de16031b7636e86dc8db81b6e36d86da8db41b6636c86d88db01b5e36b86d68dac1b5636a86d48da82b38369c6d30da5) else (if page<58 then 0x1c36386870c8e181c2e385870a8e141c2638487088e101c1e57247070e0d1c18382c7050e091c10381c7030e051c08380c7010e011c0037fc6ff159b1bfa37f06fd8dfa1bf226bc6fc0df71bec37d46fa0df31be437c46f80def1bdc37b46f615dd1bd637a86f48de81bce37986f28de41bc637886f08de0 else (if page<59 then 0x1cb4396472c0e571cac395472a0e531ca439447280e4f1c9c39347260e4b1c9439247240e471c8c39147220e431c8439047200e3f1c7c38f471e0e3b1c7438e471c0e371c6c38d471a0e331c6438c47180e2f1c5c38b47160e2b1c5438a47140e271c4c38944cb0e241c4638887108e201c3e387870e8e1c else 0x1d343a6474c0e971d2c3a5474a0e931d243a447480e8f1d1c3a347460e8b1d143a247440e871d0c3a147420e831d043a0073f8e7e1cfa39f073d8e7a1cf239e073b8e761cea3da873a0e731ce439c47380e6f1cdc39b47360e6b1cd439a47340e671ccc39947320e631cc439847300e5f1cbc397472e0e5b))) else (if page<63 then (if page<61 then 0x1db43b6476c0ed71dac3b5476a0ed31da43b447680ecf1d9c3b347660ecb1d943b247640ec71d8c3b147620ec31d843b047600ebf1d7c3af475e0ebb1d743ae475c0eb71d6c3ad475a0eb31d643ac47580eaf1d5c3ab47560eab1d543aa47540ea71d4c3a947520ea31d443a847500e9f1d3c3a7474e0e9b else (if page<62 then 0x1e303c5c78b0f151e283c4c7890f111e203c3c7870f0d1e183c2c7850f091e103c1c7830f051e083c0c7810f011e003bfc77f0efd2b7a3bf0ae88efb1df43be477c0ef71dec3bd477a0ef31de43bc47780eef1ddc3bb47760eeb1dd43ba47740ee71dcc3b947720ee31dc43b847700edf1dbc3b7476e0edb else 0x1eae3d587aa8f541ea63d487a88f501e9e3d387a68f4c1e963d287a48f481e8e3d187a28f441e863d087a08f401e7e3cf879e8f3c1e763ce879c8f381e6e3cd879a8f341e663cc87988f301e5e572c7970f2d1e583cac7950f291e503c9c7930f251e483c8c7910f211e403c7c78f0f1d1e383c6c78d0f19)) else (if page<64 then 0x1f263e487c88f901f1e3e3800b0f8d1f183e2c7c50f892bb23e207c38f861f0a3e107c18f821f0256747c00f7f1efc3df47be0f7b1ef43de47bc0f771eec3dd47ba0f731ee43dc4ae68f701ede57487b70f6d1ed83dac7b48f681ece3d987b28f641ec63d887b08f601ebe3d787ae8f5c1eb63d687ac8f58 else (if page<65 then 0x1fa03f3c7e70fcd1f983f2c7e50fc81f8e3f187e28fc41f863f08ae10fc11f803efc7df0fbd1f783eec7dd0fb91f703edc7db0fb51f683ecc7d90fb11f603ebc7d70fad1f583eac7d50fa91f5058747d3887b1f4c3e947d20fa31f443e84ad70fa01f3e3e787ce8f9c1f363e687cc8f981f2e3e587ca8f94 else 0x2020403c807100d2018402c80510092010401c80310052008400c801100120003ffc7ff0ffd1ff83fec7fd0ff91ff03fdc7fb0ff51fe83fcc7f90ff11fe03fbc7f70fed1fd83fac7f50fe91fd03f9c7f30fe51fc83f8c7f10fe11fc03f7c7ef0fdd1fb83f6c7ed0fd91fb03f5c7eb0fd51fa83f4c7e90fd1))))) else (if page<77 then (if page<71 then (if page<68 then (if page<67 then 0x209e4138826904c209641288249048208e41188229044208641088209040207e40f8204903d207840ec81d1039207040dc81b1035206840cc8191031206040bc817102d205840ac81510292050409c81310252048408c81110212040407c80f101d2038406c80d10192030405c80b10152028404c8091011 else 0x211c4234846108b211442248441087210c4214842108321044204840107f20fc41f483e107b20f441e483c10772bce41d883a907420e641c8838907020de41b8836906c20d641a8834906820ce4198832906420c64188830906020be417882e905c20b6416882c905820ae415882a905420a641488289050) else (if page<69 then 0x2b64432c86510c92190431c86310c52188430c86110c1218042fc85f10bd217842ec85d10b9217042dc85b10b5216842cc85910b1216042bc85710ad215842ac85510a92150429c85310a52148428c85110a12140427c84f109d2138426c84d10992130425c84b109521285694ad4109321244244848108f else (if page<70 then 0x221644288849108220e4418882910422064408880910021fe43f887e90fc21f643e887c90f821ee43d887a90f421e643c887890f021de43b887690ec21d643a887490e821ce439887290e421c6438887090e021be437886e90dc21b6436886c90d821ae435886a90d421a6434886890d0219e433886690cc else 0x22924520b091147228c45148a21143228445048a0113f227c44f489e113b227444e089c9137226c44d489a1133226444c4898112f225c44b4896112b225444a48941127224c4494892112322444484890111f223c447488e111b2234446488c1608222e445888a9114222644488889110221e4438886910c))) else (if page<74 then (if page<72 then 0x230e46188c29184230646088c0918022fe45f88be95fc22f845ec8bd117922f045dc8bb117522e845cc8b9117122e045bc8b7116d22d845ac8b5116922d0459c8b3116522c8458c8b1116122c0457c8af115d22b8456cad5915a22b245608ab915622aa45508a9915222a245408a7914e229a45308a5914a else (if page<73 then 0x238c47148e211c3238447048e011bf237c58008de91bc237646e88dc91b8236e46d88da91b4236646c88d891b0235e46b88d691ac235646a88d491a8234e46988d291a4234646888d091a0233e46788ce919c233646688cc9198232e46588ca9194232646488c89190231e46388c6918c231646288c49188 else 0x240a48109019202240248008ff91fe23fa47f08fd91fa23f247e08fb91f623ea47d08f991f223e247c08f791ee23da47b08f591ea23d247a08f391e623ca47908f191e223c247808ef91de23ba577c8ee11db23b447648ec11d723ac47548ea11d323a447448e811cf239c47348e611cb239447248e411c7)) else (if page<75 then 0x2488490c9211241248048fc91f123d247848ec91d1239247048dc91b1235246848cc9191231246048bc917122d245848ac91512292450489c91312252448488c91112212440487c90f121d2438486c90d12192430485c90b12152428484c90912112420483c907120d2418482c90512090bfa48209039206 else (if page<76 then 0x25084a0c9411281250049fc93f127d24f849ec93d127924f049dc93b127524e849cc939127124e049bc937126d24d849ac935126924d0499c933126524c8498c931126124c0497c92f125d24b8496c92d125924b0495c92b125524a8494c929125124a0493c927124d2498492c92512492490491c9231245 else 0x25864b0896092c0257e4af895e92bc2576583495d12b92c084ae095b92b6256a4ad095992b225624ac095792ae255a4ab095592aa25524aa095312a525484a8c95112a125404a7c94f129d25384a6c94d129925304a5c94b129525284a4c949129125204a3c947128d25184a2c945128925104a1c9431285)))) else (if page<83 then (if page<80 then (if page<78 then 0x26064c08980930025fe4bf897e92fc25f64be897c92f825ee4bd897a92f425e64bc897892f025de4bb897692ec25d64ba897492e825ce4b9897292e425c64b8897092e025be4b7896e92dc25b64b6896c92d825ae4b5896a92d425a64b4896892d0259e4b3896692cc25964b2896492c8258e4b1896292c4 else (if page<79 then 0x26844d049a0133f267c4cf499e133b26744ce499c1337266c4cd499a133326644cc4998132f265c4cb4996132b2ba04ca89949328264e4c98992932426464c889909320263e4c7898e931c26364c6898c9318262e4c5898a931426264c489889310261e4c38986930c26164c289849308260e4c189829304 else 0x27044e049c0137f26fc4df49be137b26f44de49bc137726ec4dd49ba137326e44dc49b8136f26dc4db49b6136b26d44da49b4136726cc4d949b2136326c44d849b0135f26bc4d749ae135b26b44d649ac135726ac4d549aa135326a44d449a8134f269c4d349a6134b26944d249a41347268c4d149a21343)) else (if page<81 then 0x27844f049e013bf277c4ef49de13bb27744ee49dc13b7276c4ed49da13b327644ec49d813af275c4eb49d613ab27544ea49d413a7274c4e949d213a327444e849d0139f273c4e749ce139b27344e649cc1397272c4e549ca139327244e449c8138f271c4e349c6138b27144e249c41387270c4e149c21383 else (if page<82 then 0x28045004a0013ff27fc4ff49fe13fb27f44fe49fc13f727ec4fd49fa13f327e44fc49f813ef27dc4fb49f613eb27d44fa49f413e727cc4f949f213e327c44f849f013df27bc4f749ee13db27b44f649ec13d727ac4f549ea13d327a44f449e813cf279c4f349e613cb27944f249e413c7278c4f149e213c3 else 0x28845104a20143f287c50f4a1e143b287450e4a1c1437286c50d4a1a1433286450c4a18142f285c50b4a16142b285450a4a141427284c5094a12142328445084a10141f283c5074a0e141b28345064a0c1417282c5054a0a141328245044a08140f281c5034a06140b28145024a041407280c5014a021403))) else (if page<86 then (if page<84 then 0x29045204a40147f28fc51f4a3e147b28f451e4a3c147728ec51d4a3a147328e451c4a38146f28dc51b4a36146b28d451a4a34146728cc5194a32146328c45184a30145f28bc5174a2e145b28b45164a2c145728ac5154a2a145328a45144a28144f289c5134a26144b28945124a241447288c5114a221443 else (if page<85 then 0x29845304a6014bf297c52f4a5e14bb297452e4a5c14b7296c52d4a5a14b3296452c4a5814af295c52b4a5614ab295452a4a5414a7294c5294a5214a329445284a50149f293c5274a4e149b29345264a4c1497292c5254a4a149329245244a48148f291c5234a46148b29145224a441487290c5214a421483 else 0x2a045404a8014ff29fc53f4a7e14fb29f453e4a7c14f729ec53d4a7a14f329e453c4a7814ef29dc53b4a7614eb29d453a4a7414e729cc5394a7214e329c45384a7014df29bc5374a6e14db29b45364a6c14d729ac5354a6a14d329a45344a6814cf299c5334a6614cb29945324a6414c7298c5314a6214c3)) else (if page<87 then 0x2a845504aa0153f2a7c54f4a9e153b2a7454e4a9c15372a6c54d4a9a15332a6454c4a98152f2a5c54b4a96152b2a5454a4a9415272a4c5494a9215232a445484a90151f2a3c5474a8e151b2a345464a8c15172a2c5454a8a15132a245444a88150f2a1c5434a86150b2a145424a8415072a0c5414a821503 else (if page<88 then 0x2b065608ac095802afe55f8abe957c2af655e8abc95782aec55d4aba15732ae455c4ab8156f2adc55b4ab6156b2ad455a4ab415672acc5594ab215632ac45584ab0155f2abc5574aae155b2ab45564aac15572aac5554aaa15532aa45544aa8154f2a9c5534aa6154b2a945524aa415472a8c5514aa21543 else 0x15972b2c5654aca15932b245644ac8158f2b1c5634aeb158c2b165628ac495882b0e5618ac29584))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 21, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<5653) : wantedMask i=outRhs i := by
  by_cases hh44 : i<2816
  · by_cases hh22 : i<1408
    · by_cases hh11 : i<704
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
        · by_cases hh8 : i<512
          · by_cases hh6 : i<384
            · have h := outPg320 ⟨i-320,by omega⟩
              rw [show 320+(i-320)=i by omega] at h
              exact h
            · by_cases hh7 : i<448
              · have h := outPg384 ⟨i-384,by omega⟩
                rw [show 384+(i-384)=i by omega] at h
                exact h
              · have h := outPg448 ⟨i-448,by omega⟩
                rw [show 448+(i-448)=i by omega] at h
                exact h
          · by_cases hh9 : i<576
            · have h := outPg512 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
            · by_cases hh10 : i<640
              · have h := outPg576 ⟨i-576,by omega⟩
                rw [show 576+(i-576)=i by omega] at h
                exact h
              · have h := outPg640 ⟨i-640,by omega⟩
                rw [show 640+(i-640)=i by omega] at h
                exact h
      · by_cases hh16 : i<1024
        · by_cases hh13 : i<832
          · by_cases hh12 : i<768
            · have h := outPg704 ⟨i-704,by omega⟩
              rw [show 704+(i-704)=i by omega] at h
              exact h
            · have h := outPg768 ⟨i-768,by omega⟩
              rw [show 768+(i-768)=i by omega] at h
              exact h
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
        · by_cases hh19 : i<1216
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
    · by_cases hh33 : i<2112
      · by_cases hh27 : i<1728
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
            · by_cases hh26 : i<1664
              · have h := outPg1600 ⟨i-1600,by omega⟩
                rw [show 1600+(i-1600)=i by omega] at h
                exact h
              · have h := outPg1664 ⟨i-1664,by omega⟩
                rw [show 1664+(i-1664)=i by omega] at h
                exact h
        · by_cases hh30 : i<1920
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
      · by_cases hh38 : i<2432
        · by_cases hh35 : i<2240
          · by_cases hh34 : i<2176
            · have h := outPg2112 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
            · have h := outPg2176 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
          · by_cases hh36 : i<2304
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
  · by_cases hh66 : i<4224
    · by_cases hh55 : i<3520
      · by_cases hh49 : i<3136
        · by_cases hh46 : i<2944
          · by_cases hh45 : i<2880
            · have h := outPg2816 ⟨i-2816,by omega⟩
              rw [show 2816+(i-2816)=i by omega] at h
              exact h
            · have h := outPg2880 ⟨i-2880,by omega⟩
              rw [show 2880+(i-2880)=i by omega] at h
              exact h
          · by_cases hh47 : i<3008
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
      · by_cases hh60 : i<3840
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
        · by_cases hh63 : i<4032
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
    · by_cases hh77 : i<4928
      · by_cases hh71 : i<4544
        · by_cases hh68 : i<4352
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
          · by_cases hh75 : i<4800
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
          · by_cases hh87 : i<5568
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<5528, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank18663) j)) : ∀ i<5653, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  exact U25CarryPilot.exactCore
