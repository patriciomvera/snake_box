import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
    let pair : Nat × Nat := if page<63 then (if page<31 then (if page<15 then (if page<7 then (if page<3 then (if page<1 then (0x80802020404020132d2018060070c054807021b028301ce12100107074109023192740c2f18192807022d5b2d32d357200937390f20210c0201af143c031e0502318a0180402018180602713402082608020208070c0b031409081804031507022d33fb01b7301805042d33fb01b33d08071007032d34887136082e020208070c04110d0201872d5b2d328b01c818100f0306300f350e0335db7c03240428190c08021b02a201994020010f040b090332dc01cf02051a01040a080301872d02a52d32a8045c35080433ac4c3303020202020610010b0c0418031d07090309070203cd08180808080408080201af260a0c1a05043793010603d5010603d1010603cd010603c9010603c5010603c02010030436ff1424070508060303120b050b0305040309010205020031be018602010183010101e0100807040201f008040341050104b43284380c0228060132ff70071411270425080103ad010503a9010503a5010503a038040321050131cc201805057a0414080103c5010503b038040311050101c020100f040201c0201c030905011001d70a0e10080706080101c020100807050601338c04852010080604070130fa105720600a0e09070f03030c0132c2010204c501020185010236e33c0b091e050215010233dc0201800a040232ec01030189010334c45a2656040378010408010331e801800604040201c02018070302040700,518) else (if page<2 then (0x410020136da180206039b142904061e060204b531eb1f241c1c0401170c0a0233845020470917091f080332f004af08070907060336bf3c0417210304050802328a5a03030117010207090301db100e01020304020f09010e01012f30871b028301804e121001460a0201e00b0c080339060233d43003040c1430070202ea6018072612060302a301af1237040401c130070718050201f00807030401f009060315050260019007080c0431010f0f0a02318a7b085d01180603318a0180600117010e070232d05c643e0d050201c01b24030337241b0a0e0c0c070201c01728030332c202e901bd0226050302a72801980f040602a728019f08300523070302eb308503bf672107060301c0211806040301e535b1020533b1028024030433d804420201930a1a0704338d03d831070319010408090201d72803050c050133e5040801c804023801022001032d33b1040c04080601290f0a3f1b200e021801023001031010020208010233e5091728030185060333e50642030e7706033c01031c01030c010333d21c030c0d1c01840b04080a0133982c400c04030c3d080234af01f807033d045108080204b5328a431d14040f05070901060101061ad20202061ad102023c01022f31dd019f41100f03650803202002021c0102300103101002020c0102380103180804050400,494) else (0x1c02010080703060101b2101707110c0202030c0a0230b630024e304f050408100212040d0202ea6c0a4102030407050a0202060d00018701865b32f6106c0c0b61090136de080c18040236de180c084805012d30b51b01ff0180520e0b0512450b0136da0c0c030336e30305071c44060110100202180103080802021c01030c0103040440030131b87710390f083c070132a420018040010f0f050c330a0132f003a641071424060301b7091f0818050232f003e7071818110f070201c11e11010e2406012d33f901df11010e0321080101b11ab6020201b31ab502024001022001020801020420020133e504087418251f0701318a0180400f08211b0701318a0180410e08220602318a0180370a1f18011a08012d32cf018060170b2d0702318a0180410e082418070102e81f02430612030315090101e0130c032d0502160a08781f28060202eb33ab0a43330a0509080301c137020433f93006087801073208090402eb30f401f80721170a0f670a0a0536a05f20010707060332c401e7070308050401f1070106040301c126140304713e032316010410080201f80702045729040f05030d070202d001072d02a5318a01cf08210603019f301118040336de2419040612060302ff30f9310197380906030a430a290a0702050306070b0204b532ae380505120106080202d2318a2501aa0821060436a01f3c071905170304140a01318a01801f2216220911080101b11ac6020201b31ac502024001023001020810050300,553))) else (if page<5 then (if page<4 then (0x100102380103180802023e01031e010306021003015d33af380180061111180709030601da030318010204030f0a0101c02018030401e0010e0907050d07010c010101e001170705030a0701380102180102300103101002020801023e01031e01030e020803010401013e0102202002021e0102300103101002020e010238010318010308080202060202011001e0010707090711080236d1010703930107038b01070387010702ff40201008060107080002eb010702e7010702e3010702df010702da010702d720100806010181070101e0100807040201e0100e030301e018020401f008060141050101c0300807040201c0300e030301c038020401f008060121050131f5150f111509016918090101bb25020401c0201807040201c0201e030301c038020401e018060111050130030606150c060101c020100f040201c0201e030301c030020401e0100e01090501042c040802051d070202b1396c0a410203100a04060b00,361) else (0x1c038020501f0080703021c0601318a7b083d2018060202eb33b5373f0a050632db01913f030707070504180a0132f004aa0508070907070202b301c02018010611070101c0201807030e060101c11e1907140d060131b80180370c1d2406022d01e330aa0301a5363601020c290a0e071b06010b0309180f080910141a02318a01804020180c0602318a0180600117010b070201b71808091f05031e625f1906010519080310570a0f40270a0e050b0a032d33af01bb25040501c020180304018a6219040113060536d6084108070506052f1206380302040708034601ed01a6112919060401b70a370106050301d90719040205060201c0201f030401c038020501e0180703020c060101e0011806053306022d31d301b81f09100f3a0701670b036001970809073106056001900f091f19010f0f090a0101e019040205050707010a290609060516070201c02010030401c00f18090f030607012f8502b301804020240705080130e6018040201014060233b62f0208018e08111f080301b828100f3a0701670804019f28082104042d31fd018e11411e010925410a0501c02010030432ac30507f050202090f0f0a0301cf12100e05050201c0201f030401c030020501e0100f03020406010a764019120f050a050202080c0010100202180802021e01030e0103060240030120010230100202380103080802023e01030e0103060220030101807807050905032d33ed0e01ea060105020710120b01300102202010070400,552)) else (if page<6 then (0x39b0105300c022220300c02220a0a00018001011010020218010308084003012001035919fa02045b19f91e030308023e030120010310043c030138082003011e1ab802031e1ab7020340010308021e03010804020202021c0301103002022020020204a2010320100202380103180802025c5a33940f12300e14050a021a0e04080710110140010308020e03014004020202020c0301083802022020020204a2010320180202300103101002023001031008080301400103200103211ab20204231ab11e020605014001032004020202020409040061480c0305071d1807420f0f410d0101e0100807033e060101e01002050180610f080705060201e0100f030401e018020501f0080703023c060101af1435030302a301c0012f0807060202339f38018a2e0b0421080101c0300807031e060101b1102f03042f050309101709070435ad7e12070920060535ad7e19090719060f08030e724f2906010509080301c001060f03020430080705080201c0300f03021c080700,378) else (0x20200202201c020230010310100202300103100c04030101c020100c0305014001032001031002020d0400018060100c03033e07012d32cf0180610f18060233d1611b0c0402018060100c030906022d32cf7b083825220703018060100f04040180601c030502b301f0020601807002065101801f030601e0100c030306380701038c0c35030536eb010603ad010603a8010603a5010603a00106039d01060398300c030918060133af02a0071504403b0908030904140d0101c708111c0311060101c0201c03030e0601358f5b045c41050401c020020501c11f1c03040302fb5e021a020109070201c0201f030401fc03030608050101cf1c02181c03060402ae01aa1c0218021a02010902060c0102ae01817e03043a03d4020802b101dd021a0201090305090101c020100f03020c070002a531b70202038b0187020101800101600101400101300101240101220101100101080101040101020b020001f00c03030201f00e0141040103211904030c24070103af010503aa010503a7010503a20105039f300c02220a0600,398)))) else (if page<11 then (if page<9 then (if page<8 then (0x8180202201002023e0210030140010320010302040c0301200802020404080301023e0202202002022d31fd019f411e0109670803201e020230010310100202300103100103020e02030101c020100e010f0600018060100e01053c07012d30b71b01fd542c5d0310180a02018060100e010906020180600d120404018060100f04040180601e0305018070020601e0100e01050438070136e9010603ab010603a6010603a30106039e01060397300e010918060101c7081107170111070101c0201e01050c060131b2018040201e0a060201c0201e010905022f864503c7041a010306080201c03e020501e01e01050408060101c00f140d030c030e080001800101700103101002027c01031c01030c044003010180010320023e030120083803014001021001020420020102a432a302020818020110300202201002023c0410030132880a02065d0c06070240010320010304020e0301400802020206080301043c040d0400,360) else (0x3db2f8502af5b045c4407020180403f090b1006022f8502bb019f1031070c070240010320040c03012f8602ac7d043c123607024001032008020232ac0180403f05021a0708020206020204040811040031e601022d31b9018003012f851a02c739081f7a07012f8501bb01af141d101878080138019711071805073801a807090f19100f0901770b015001901f090f1913020a0a27500c0101e0100f03023c060101e01f020501f00f03020438060134c4500a26262a0601318a1c03110c03090416025c0b0201c0300f03021c060133811076130402019e2f85038a107712060201c0300f0306050201c0300f0504033381100183030401c03f020501f00f030204180601328f200183030230a2038907030710041559060a0e0c0131e1200185030231f9200183030301c0201f03020c060102a52dfe03a22071050230a302f32f090c0e6e070201c0201f0306050201c0201f05040301c03f020501e01f0302040806012f31b7027e021006000180010160200202700103101002027e01031e01030e024003010180010320010310043c0301018001032001031001030208020204043803014001021001020220020108180201103002022020100f0400,448)) else (if page<10 then (0x32e30101018001016001014801014401014201012001010801010401010213020003a6010503a30105039e0105039b0105039701050393010518040242201804024209010612060103020c36080101910705020a07072226090103da010403d6040321040132d618061940021d0701038c071801400712070001800101101040030120010310023e03012001031004020202023c03011b03d12903032001031008020202060202040438030132c51b02ce7c1020050b3009012020020233986702033010020234ab0104019d339007092005014001031002020201f70809010631011e080140010310041c0301028a60601f26120602348d0103400103100103019d339709080402020602020404020233f801ee020107040318080136f018110e01091507011030020230b801c03f0355050320200202200103101010030130b61801a83f0a070106090f0a010180403f030f10060240010320020e110400,351) else (0x1a907030e2a0601110802018040380704040180403e0305018078020601c0380601050c10070101a320020532e101cc601d0401841e070501c1021d030432e102c901881e1a031e070336fc010801be0108241d020109120109080101c0201e0105041607000180010160010108010204400201103002012801012401011e010110010130ff03e016370905013801023c0408030140010304020603013c0102380802020404020140020215040001872d0187019e2d5b2fce01af490722730c0103871c09030436e3010603a4010603a10106039c010603990106039501060390180403113006015b1206050711030924090101872d34e24803020330080436964803020c270f070336e3010603a5010603a00106039c0106039901060395010603903804060e050236960a3e050c270a0e05100a012c33aa1c031809131903041815400d0333aa6f1c0438191c07024c3303020202020608040c3303020406020c040c0a01318a018708022f21180b080136fc1d020109120309080101c0201c0303060601019f221f011707050701318a0180370a1f180a070201be1d021c010207070201c02018070302140700368f010135e1130200,440))) else (if page<13 then (if page<12 then (0x33a5200e127105012ed701b3019f22371806022f8501b301c01709220e700801308a01c020030631b0180202021c18030c0a6f0b0101e0180703023c060101e01807030e050201e0180705040301e01f020501f80703020c3006012ffa1001c0171803100f4609022eea1c01b27c442030012c1a290b012f85028b43250b370c02083f030608180e0103903807030e1006012f8503b479060401328801047331db047c040201c0201f030204060131d90c0804030c1f7d0804329f01067331dc037a0201031808000180010103f0600201200102080102024002011030020104a82802012d32cf01f8071110202108014040020278010338082003010180010340010308041c030104c001020180010340010308100202040c100301200103081802023e0208030140010320010302040403012d31aa02d423180601500803201e02023808020238010318010302060217040036e1010603a20106039f0106039a01060397010603920106038f1806011130060136a13607210119072108014001883601051c1e060418600b05018040380305019907120f1a0601051c09010180403806011110160800,426) else (0x3920106038f0106038b1c02011130060136dd0106039f0106039a01060396010603920106038f0106038b3c0201091806012cd6067a061a05000180010134f901032d34ce020334817a200302180802025d33e767190601400701338701f80a023c5f060320010308023e0301338701f80d3b5f050320010308043c030101f807050c1f050201f807030f1e05022d34ee02032001030801035b34ef02045b34ed01100402020e0202040c3003010a0851271f28060132ac01b0103f030202210801400102082002012d32cf01f80711012f1f0801021e02013298710b0401205717080101872d31bc03a6483818070210010236960a3e12260a0e070232c40195220a2d02010707100a0133ac019f020232ef40020208380202202002022018080301081801c0030340010320020603010a08781f23050201b334c41f201b261f071c09022eef03bb4f20030506014001032004020202020419040030a201a21001c0012e01910701328a01027131e102022d31df02022eef02f043018004012ed702f4407f0401308a01c0192c7b180600,402)) else (if page<14 then (0x2d331b7186806120c07011a0109090c0506012f8504ad02022eef0390019d0302328f01044331b6200183040231f920087b040231d9401003033299080873040231d03f050507100a060a680a0202d32eac03e0030330ff02f0704d021c060003af0102202002023c01031c0402023e01031e010302020180030120010201fe010908130502040102024002011030020101f731b7061e015b250701400102402002020401020220020108180201403c020220200202600103201c02023e01031e02040301018040201c030501403e020220200202600103201e02023c01031c0402027c01033c01031c0202030102fe2d31a10239413e07022d01ca31dc610403018040201e0402018931bc206f10050201f95a31cb040d610e040c09024331dc020431df407d03030180403c0303018060020401c0201c02011b060004b1010101c0201c03040201c0201e030301c03c020401e01c02010181050136dd0106039e0106039b1c020111301a0700,366) else (0x30b201bd0624170613070230b201c32426040330a701bf0a1f0a0e09030c09032f861902b13f0a0710040b090330b201c31d28050a06022f8601a101e80a0710040b0901690b0132ed41020e020c030d0a680a012f02bb432eac02eb018006022f02bb2eef02eb255b42070101e01e01050438060101e01f020501fe0105040830060101c03e01050418060101c03e01050c050201c03f020501fe01050408101e07000180010133af01fc0d375b050333af01fc0c0f384c06031c0440030120010304023e030134af01ff12160402200103040838030120010304100202020e0202080830030140010204200201021e020101c01f2003060813070110100201202004030104ac010201c03f146804024001032002021d0400328601027131dd02022d31db0180030131a21827030608070306090731a218270306080705040105040203750f01308601e01c030531a24206081006060870090131a23f0306081001050402040a6a0d0104892ed802ca0d1225021a02050f0e600d0159328101a30455030c1420410a0101e01c0303063806010909101a22025031080101e01c03030e050201e01c0309040301e01f020501fc0303060830060101f731b7018024040102d3319c1b0180061e060102d331b60401830403039d0106039801060394010603900106038d010603883c03030e101c0700,501))))) else (if page<23 then (if page<19 then (if page<17 then (if page<16 then (0x1e01f030204083007012d32e90180601f030e0708020180601f0c080429070135901d019b030204080f21090135ec10102638051c070131b2018d020826061d031b090132ac018047083003041a08010180403f030204060201b72e32c506091218080f0c02144603040f0332ac01c7083003020202180901018040013e05051707010180403f030e0502018040033c09050335b03b450a30050501c31c20030605030180403f05040401807f020601c03f0302040503028a6060450308060235aa08380180040633b301ff2120013610070701c10e3005040535b0404a300302040107100a010180403f0504090f0701019d31910180403f05040c0c090101c10e300504010e0702028b01c03f030f060907011801b70a0620030608070306200c002ed70390019c030101800101328108087204011e0240030133ad01fe0d355f050320010302043c0301200103020838030120010302100202040c020208083003013e0220030134e8437e0a080d060334ad018001850e0a23060201fe0102071b1d1f07010204020235f7661f1a03031c0701400103020818030140010302100202080810030120200202021e02030134eb3f040401b80504070332ac01804708300702180802019d31910180403f090810080235ab601e22072006020f011f0b0032b2010245328702021732850180030130b201c01d0a17060478080130b201bd062421087007010283111e0f010905096a1e0a00,536) else (0x1801011401010e0101400102380102040802013c0102380802020404020140020225040037040c04080703020c640a0136de0d07180425060136da0c09030436e3010603a4010603a00106039d0106039901060395010603900804032120060136d703090804031019180901028f2d328b01e0100f030617350c03090d0102cd3e050309270a0e080234a908067211050501c00130070705060101c0300807030224070001800101308401e00718050c2d4008010180010320023e0301018001032001032f8501cd01ff140a04060202023c030101800103200802020206020204043803010180010320100202020e0202040c02020808300301404002022f8503ea020320202003010180010340021e0301018001034004020202021c03010180010340081803010180010340100202020e0202040c02020808102104005f30700504030180601f0302043807010180601f03020c06020180601f030605030180601f05040401807f0302040830200800,369)) else (if page<18 then (0x328d01052f31e030100185050232d201042f32a5047c04022f3290102065050230d601f0080406021c5c080232ff10463f040201f932911868060e060232ff0105713290020532d1301001830403339801047132a97a0303338110091763050333c6010501f932a96e0c040301c0300f0302042807000180010103f05002013c1a9802023c1a970202100102080102024002012020020140400202780103380810030104b401020180010340010308040c0301041ad00202041acf0202400102100102300802020208020143329235018d04023b1a9602043d1a95043c040230100202300e02023808020238010308060202019d329b7c0e0302060101c030080601270600432ce70180030136e1010603a20106039e0106039b010603970106038f08060121200601018040380601050c07012c32e102cd3f02010912010504160a08300e010912012f048530a03835542f080703260b000180010150010135af7c15460401080102044002012020250300,370) else (0x8200202021e0202041c20030140010208100201020e020101803d122907050907010838020233fd01033010020234ab0104019d3390020433de4f0709040230080803015b31bc020d5b0230e001ef083018380671130520110e025001a807123005035001af1206200a070708014330e570503807051b1424120b0201af14240a080502400103100206030131ca781438040240010310040429040033c4010232d40102019d01032d32a902022f3293020201b430a302f5022c0180060133bb010332ff1020030232cf4009176905012d01b731ab01cf0821110107280a02018101d0140d200f21070231c401c32d030531ab01cf082111050532ec030c0c092004080a1e600b0131c401b70c240a30060231c401f001070c1c060330d002c42107171106033288380401050203190c015f0b013398010330ff0390133d43050102d3329010043d050302d33290102021093f070101f0080703023c060101f00807031e050201f0080705040301f00f020501f80703021c200601140d02151810124619090130a202ca3f05050710010302040f0c032d01b531cd01ae300306010722074c130d0133ab070977040233c6160c4c040233c63d31030234c43822262612060132cf301001830402339701046f32aa2059040233840e110f0a1004010a03074d0c060e014531fa10018504280600,499))) else (if page<21 then (if page<20 then (0x4083803011001030420020232c2140203081820030131fb018013030101891ac60202018b1ac50202400102300102041002010e01012ef002cc090806011e0b030b075d160d022f976401c0163a026e07032f97640a01b60a460a660a090a012c1ad802052c1ad70e023e05023c0102301002022c1ad802052c1ad73e020e05020c040201022d0200028f31d001bf03012fb30390018f030133ab040f0182040132d0010201df32bf02022d32a5020245328f018003010309030c0920020a0222025e0c0101f00c030938050101f00c0321040201f00f020401fc030918200501019d32900401830e0501712fb203957c040a06013592051a40050501349001026f33a302020187338d02027131e601bd0302713296018d03027131e0301001830502019d2e2ed803ad700502338f0818630402318001c03f0505170f5112090234b20103019d33970203028f3381020301f932910180060c0502028f3285018008022c0600018001012f34bd026b100502080840030110010308023e03015b34b3771004030233d5020a027a060433d706710f01033d070110010308043c03015b32d101f807120607310801102020290400,435) else (0x18701e332bb0e161a020e0801018001034004020202020c030133fb0104019d32e0020433c63730070905010180010340080831040001f00f03020438060101f00f03021c050201f00f020501f106080306050301f00f05030401ff0302041820060101f00f0622190501048931e1045c20030607020180403f0302040807012d33ab0801f0010608210f0a07300c00018001010e024003013c0101100103020838030110010302200202081820030101f00c03211d050133ac01801103013001023e021003010c010140010302080803013e0102301002020e022f03003390010201c932d302024332d102024332cf0180030132bf0e28200a18060232d8300107070907050d590a0101f00e010938050101f00e0121040201f00f020401fe01091820050131ca40086912050134ab040f030101cb32be02081c610c0701338a010401cb32c902044532c7087804023397022051040201c03e010504082e070001c933d4020131d001be02010180010132b05e02010c044003013e010131ca4137030331ca70081404021008382d0400,401)) else (if page<22 then (0x8010278060237040004b101013388010201c932cb02024332c902024332c70180030101c0380601050c70070101c0380601051c060201c0380711040301c03e020601f80601050c050301c80f2c060107070310600a0101c0380601052b060201b718290601210f07022e213e0801b603070215190604020201090107080805090151180101f806011130050101f8060121040201f807020401fe0111102005010a3503020505121908030a350307170b0e470a360a00018001014201014001010a010101a501024001020408020106010140400202780103380802020404020103d3010302e7010402e2010402de010402d7010402d378040333050002f7010402f2010402ee010402eb010402e7010402e304030181040103ad041d0201090601452d99067a063206000180010110023e03011004020202023c03011008020202060202040438030110200202021e0202041c0202081820030140400202339837020310301003010180010340020e310400,371) else (0x189338102042f32ff067a063a0600018001013c010135aa08385632050108100202020e30030108200202021e20030140400202380802010180020603010439020001f80703020c30060132fe20044d07142d07015b32d101f807050c070722090101f80703021c050201f80705030401ff03020c10050201f807050d040332fa01f807080a0f20070101f807050c111f060101f807031e031d060101f807140418050201f807140d0f1106015b2d33e0450183030507032d33ab01ff03020330070201ff03150c1409060101a001fa020601030208040408041408380f0003af01023808020206020180030140010308047c030102a311030d2001070772090140010308100202040c70030140010308010302200202041c0202101060030111030d1c0401050207155d0b010711101705050710010d0c4f0c01060240030134a30f07121703020507100a1e0608330f010801030210300301080103022002021010020201ff050c070a20060101e2349e36110b1f060134ad018001850e2a05022d33a50601f8010608131d090234ad01807e1514160a0701400103083802023e0208030101fe0105090a29060201fe010e0a092007070102040403014002370300,451)))) else (if page<27 then (if page<25 then (if page<24 then (0x8180202101020030140400202023e023f0400592dd90180030101fe0105040830060134ad019d02401f152d070101fe01050418050201fe010c15040201fe01050c040301fe0109030401ff05040810050234ad018001880b0d20060101fe0111150219060101fe01020f130c113e080001800101308601c736144e050104023e0301380101020e3003011010200301404002023c040201018001034002023d040001fc0303060830060101fc03030618050201fc0309030401ff0306081020060134af018001910f07193c070001df33b002012f850102432eac049003010180010132cf301076040133920271030132ff10086e040132ff102003022eef02ea40105605017132c650030131b001d9070907030c03074c0a017c0402027e010302024003013001012f02bb2eef02eb018025060103f0010204010302202003013c01023e0204030104023b03000187338902022d338702022d338501800301019d32c651030101807c020141050101807c03030301807e020401fc020121040201807f0608132006013383010401f931e62b0180040233ac067a063a0500,415) else (0x40200202021e0202041c02020818020210106003010e01cf2101050405050401460b0102023c0301020602020404380301020e0202040c0202080802022d33a901ff03020330070101ff03050c24050135ab027b200402021e0202041c020208180202101020030135af7c060618050201ff09090f040201fc0311030401ff040d07091b060101ff0503091017060134ad01800184010b100716080135af018912140c05010b030c040b081810123f0403410d00048a01010187338302022d33810202019d32910180030101c03f03020408700701030306082b0306070301c03f030204180602030306082b030717080201c03f030e040302a4070f1019070a0703030603052b09060401c03f05030501ff030204040402a4161019070208070306051c170a071060080133cb080202030306082b031e070802018a019a161019070a1502590a0131d301993f090a0e060301ff03060b0d0f5107015d01c0110529090810164a0a0132ec490e1011050231d20201be02201f070a4809013f03020c07050d1008020a0c29050203051905030703470d0101ff0302040830060101f93291552b040101ff03020418050201ff03020c040301ff0306030401ff05040810204007000180010102043c03010404380301040c02020808300301041c203f0400,484)) else (if page<26 then (0x2200201200102080102021002016020020270010310100202100802027e01030e0208030101800103200103100404030110100202100e020218010308080202180103080103020602030101e010080601470600018060100e0105044608000180010110010208010204200201200102080102041002016020020270010310100202100802027c01031c01030c0408030101800206030110100202100c020218010308080202180103080103040404030101d127020301e0100804030501200103100103080202450400070708120f1907051d430a012d32cf0180600b0c05060802018060100c030306070101d7091001080605070101e01008070302440700038a0180020140027e03014004020202027c030140080202020678030140100202020e0202040c0202080870410400,303) else (0x2f33cd027e024c060001800101181b02d1018d2205012001012001020401020210020160200403010180700c03040160200202700103101002020c010302020203010180700e030201807c02014b050001f00c03030201f00e020301fc020101814a0500018001012f34bd02730403080820030110010308021e030110010308041c030101f708060a040201f807030f0618060110100202180802022eea1c01b27c73222c0210090120010308020e030101e2349e361c0d05013585060199030320010308040c03010818020232b601f00f0504012607031b03d119030310100202100103080808030120010310020603012001031004020202020449040033d201025b33a702022f33a501800301050304030e1f030e40090101f0080703040602060103021c07012a01b607090f05061e01090f26190d0107050508060524400802070309050304291828180a0101e0180703020c060131fe01e0030d5001261009090133fc054039040301e0100f030204480700018001011001020820470300,386))) else (if page<29 then (if page<28 then (0x33f801022d33cf02022d33cd0180030101e0100e01050478070101e0100e01053c060201e0100e0109050301e0100f030501e01e020601f00e01050438060201ed0a080504350340080102b5010a01b20d0f17180703020d390a0101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e030120010310010304087803012001031001030440020208384003012e522e03010c042003011001030408180301600103101002021c0410030120010304020e03012001030408080301600103041c020210100202700103100103040c0403012001031002024d0400181b02d101ae040133fa01022d33d102022d33cf0180030101e0100c0303067807012d31cf01db150c061d1c45090101e0100c03033e060201e0100c0309050301e0100f030501e01c020601f00c0303063840070101e0100f09393f0601181b03d12e040101f00c030918050101e01c0303060806012d33ba100183040233fa027e024c0500,376) else (0x3499018502022f33ce180801830502349e01042f33f302042f33f1027e040201e134e40f03025b34ef02035b34ed020331d902e015027a0503358f3902035d33e70180030434c44d33060402540700018001012d30b71b02d12e5b06022d30b71b02fd540920070110021e03011004020202021c030110080202020602020404180301602002021001031b03d109101005010180010320020e0301018001032004020202020c030101800103200802020206020204040851040001f00f0302041806010180601f0302040850080003af0102101002021e01030e020180030120010310047c0301200103100103020878030120010310010302404003010e022003011001030208180301600103101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f040004b14e0200,322)) else (if page<30 then (0x200206030101800103200402020202045904002d2ec50180030101f807030e1005012f2ec1047c045806000180010106022003011c01d201f906051d06011c0101080103021010030134ad01807e06010b0d070201f8071101060a06011801021e020803010401011e0102338701f80a023c57060318080202060257030035c8010134ad019d0201349c01022d33f302022d33f101800301018933e1731d040101e233eb69030201e233e638030301e2348618361c050101e333cf0180060814060101f80601111056060035cd0186020101800101080102042002011e0101101002011801021c04080301060101018219d60209018219d52002085806021e09021c01021808020204010233c80187020d0f0304070102550200349e01022d33f502022d33f301800301180708042907030e34090118070804111f030f3309017804030b0103120701039c0105039801050394010503910105038d01050388040311100501359c01022d34f102023481019d02540400,374) else (0x34c201035d33e76d030234c45a1313040101ff0302040810060134c45a1b0b6005000180010102041c0301040418030102100202040c0202080810030160200202021e025f040001fe010504081006010201fd050705020529023e025e0c000180010104021e030104080202020618030104100202020e0202080810030160200202041c0403011c03eb0202018001032002025d040032e102c9087f0618060101fc03030e10050135af7c150f5c05002d34ee02012f8503f00201348101980201018001012f33f1027904012f33ce20403e05017c04020202022003011801011c01021e020403011e01021c04020202025b03002d349d02022d349b02022d34990180030101807c02012105012f35831e62110d06012f35831e621205022e35a2670d0c05012f349502042f3493067a040234f0066713065a06000180010108021e03010804020202021c030108100202020e0202040c10030160200202081808030101800206590400,362)))))) else (if page<47 then (if page<39 then (if page<35 then (if page<33 then (if page<32 then (0x2d35b9020201b234bb04018004022f34bd02042f34bb027e040231d9018012030203a6010403a20104039f0104039b01040397010403930104080402720804026408000386010202ea0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c02020808700301023e0202043c020208380202103040030102021c0301020602020404180301020e0202040c02020808106104001c03ea020134c001022d349702022d349502025b33e902025b33e70202338f01025b30fc02eb030234af01035d33d4130180040101e01f0302040870070101e01f03020438060201e01f0206030105080b03020c080301e01f0306040401e01f05030501ff030204083006021404060b0708091840090101e01f03060833060301e00f1009010832023b090134c201035d33e74d33040101a91f060b141c03112c090146019a1f07020902131a05112a0c01030905030403261808021b6b1801ce120703021303260711280e0134c20103090a5a2604011b6b01e01f05043813131a0a0130fc02d30e0a6818600700,405) else (0x34b30678030334a90806720602066a08000180010108020e03010804020202020c030108080803011002060301100402020202046904006f2ee50202592ee301800301018731fa02102f07050c680900018635be0201018735bc02012d5a35ba030101b733d4018c03010180010106021003010c01015b33d90180030234a9080672080906010801020e020803010401010e01020808020206026703005935bb02012d01b634e103015e01f632eb030101e333d4018d030134d701022d34bf02022d34bd02022d34bb02022d34b9018003015b34b904027e050134ab060c026c12060103ac31d90e720e050234a90806720602060466090001800101080102041002010e0101048931c5080854080c07010801020c040803010601016f19e802077119e7086806020e07020c010208080202040402010201015b32b301f0153b37100301650a005935c102011734c102022d34bf02022d34bd02022d34bb01800301339e427d0604012d35bd02022d35bb02640400,373)) else (if page<34 then (0x3dd2ed803914604015d34b420030108010104010102730200018735b10201018735af020101e134d7020101e134d50201358d01022d358b02022d358902024334db0180030101e334b42103012d34ab01800302358501042f3583067a0402338101fc0608064f210406720a000180010102020c0301020602020404020235b07a06020871060034e301022d34e102022d34df02025b34b302025b34b101807004000180010102040c03010404080301020e026f04000180010104020e0301040802020206080301040c0403011002026d04003481010133d30101019d32e60201028f32d002010180010133d010205e040132ff10083e040133e320020133dc0c1b030110010108010104b431f014070401040101026b02005935b7020134e901022d34e702022d34e502022d34e3018003017134ad08780402018934af080140310608080134e101042f34df02042f34dd02045b34af067a04025d34b701202039066a0800,358) else (0x2d35ab01807e04000180010101fc0201413b027d070035af01022d35ad018003012d33ad01fc0c092f060233af01fc0d1720050233af01fc0d261140060101fc03090f092f060233af01fc0d02350f31070133af01fc0d12251f210701338702a40d261f131f070109090d031f1f031e0801029c0312131c041f0704338f029c0d262d07030e0c090135ab0d12251c0303140a090135ab0104453593027e027c06000384010202ec010202cf010202020180030102206003010240400301018119d60205018319d504027c0406017c01030202027b040001fc020121600501181b02ff52040101fc020141040201fc03020401fe012120407a0600018001010202047904001735990202358701022d35850202018934a9020233d101800201338701f80d124821060134ff0d12291807030e10090134ff0d12291807050d0f780a000180010132c401b11e01c017181011010e0a020206027704000180010134fe023e030234fe10304c04010402060301040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035d901012d35b2020134ff01015b34d6020101e301025b01022d01020234d402010180730200,441))) else (if page<37 then (if page<36 then (0x2bd1008071905042d32fb01c030080706032601ca0f071008071b05210a0208020e0208071907031e0a0201c0310e051c05022202af11010f3f11070201e11707050c050201e010090638050330a201b101dc1d040401af121f03052f8501bb019f2404062f8501bb01c0031d050502bc09100f1910060419010809100f03070d0803041907090f0803028809100f19130c0703018d0401a229040d1004080402ca3f0703071001030b09030a01b60a20030d050a0909020f0504010f08071b08080806080d02011e1907130504029f1e170b1806010207080a0301cf110f0a040c04010a03060b0205170303010d040101870900359a010103ac318b65030101e0100807040201e0100e030301f008060141050101c0300807040201c0300e030301c038020401f0080601210501038215020101c0201807040201c0201e030301c038020401e018060111050133da01023f050507100109040c09011c110803062d34da110107070907041e190703060e010b0801029e41100e010504060a090101c020100f040201c0201e030301c030020401e0100e0109050131be0102039f0103039b01030397010303930103038f0103038b0804030101c020100f040201c02018030301c030020401e01008070301860600018001810200308101800180030001807f020035ad01807e0300,496) else (0x20200202100102380103180802023e01031e0103060210030101b7182903060711010f1a0601051c090201b001c03f0509050301f9070f02101a06010707130b02029e152c06010e040f0802010c15270e0a0907020609060b1e0106030f090101c020020507050a2111180705080202a937040c0c0703020d09010c010132c503020c102f18070202bc09100f191006030f05041f1907090f080201c31a0a17040409012b060107070405010e0b022d02dc0703170505038907030707030601030b0a020c0804030c0a1507030a01b60d040f0a10050a0902510291100f300806020f300302041801050409031a1e010501030507022d01e332be070718022f17010a0b0138010220200202180102300103101002020801023e01031e01030e020803010191010b018d01a63003070907030c03070b0101c020100f0403028908300708050507010401013e0102221ab60203221ab50203202002021e0102300103101002020e01022d1ac602042f1ac5040c040238010318010308080202060202012d2f2d31ff01e010060501b70a030b02080741080201e10f08072005037501a8070708021007050106120f2807210101870900,438)) else (if page<38 then (0x1e010080705050201e0100f030401e018020501f0080703023c06015001a807111028060307140d20080721070101a708120807031f1f080101c038020403110d2804042d34a107111020010707031e0b0101c030080705050201c0300f030401f0080703021c060131df0907090f032d070301a201b20e310e030d070301c038020407061b201807060301d72404030e050101c020180705050201c0201f030401e0180703020c060101e01807060b05012c040803040903030603090b010e280b0e01060318080201c020020501c31d100f040302ec040c040b050301d6070d130a150a0306090101c020100f05050201c0201f030401c030020501e0100f030204060102b1162907030710030c03040201880d00018419d40201018419d3020110100202180103080802021e01032419d202052419d1041c04030e010306024003012d32fb01df030501c31c1108072206012001023010020238010308080202221ab60203221ab502033e01030e010306022003012d32f901df1904042d34ad0806011e110807031f0b0101c0300807051d060101b001c3320304010c12200a1818070101c007191e010513070101f0010707050b060201c00f12170705025c01c2271a0601170106120a01301001870300,468) else (0x1e01e01090b050101c0201f0909050108010104010102018b020002bb072907092706012d01f00f09011703130a260a0102b329040f24050102c7010502c2010502bf010502ba010502b7010502b3300c0222050102bb010602ac0730030402ba290709081f060101b001c0201e0111060102bd011e190717060202c91f1907031408070102b3290709200706012d02df041a01030608080202b329030d11010207050304018a0c0010100202180103080840030108023e03012001031001030804020202023c030120200202380820030140010308021e03014001030804020202021c03011030020220100202380810030140020e03014004020202020c030108380202202002022001030818020230010310100202300103100808030101c02010080705014001032001031002060301400103200402020202040189040002b00f0504010f08074109010198070812040501e0100807040301e70c0804040301b1040c040803033e01880900,366)))) else (if page<43 then (if page<41 then (if page<40 then (0x1c03e020501e01e0105040806010183019f0d1e161e01090404018e0b00101002021c01030c0440030120010310023e0301200103100103040802020206380301400102100102042002010818020110300202201002023c0410030101c020100f040140010320010304020e0301400802020206080301043c020220200202201c020230100202300103100103040c04030101a11f3c030201c0201c030201c030020301e0100c030401400103200103100202018d040001e0100c03030638070102c5010602c0010602bd010602b8010602b5010602b0300c030918060101c0201c03040d2c040807030603030e0a0101c020020501c11f1c0309050201c0201f030401c03c020501e01c03030608060101c007190718050301c020100f0302018c070033e1010160010140010130010124010122010101bd03271814050101bb05201f12050110018b0200,332) else (0x101010030140010320020e030140010320040c030132af010340010320080202020602020404020202ed030309010303080191090001e0100f03023c060101e0100f0306050201e0100f05040301e01f020501f00f03020438060101c0300f03021c060101c0300f0306050201c0300f05040301c03f020501f00f03020418060101c0201f03020c060101c0201f09040201c03f020501e01f0302040806011c0103071101020408031c040711030301030601900a001e01030e0240030120010310010302043c0301200838030140010210010202200201081802011030020220200202201010030140010320010302040c0301200802020404080301023e020220200202201e020230010310100202300103100e02030101c020100e01018f060001e0100e01050438070102c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060101c0201e0109050201c0201f050408018e0700,363)) else (if page<42 then (0x2b1010602ad010602a81804031130060102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e10060101c0201c030306060101c0201807030201940700358d010134df01015b34b602015b34b4020160010148010144010142010120010101c31029031015060108010101c01b24030201c0201807060501040101221a02010306120703030a0102019302002d31b7020102be010502bb010502b6010502b3010502af010502ab1804024205012d32fa01a907070a0e0220260a0102a20d130b350d0601232001de01051a06040216200c01920d00101040030120010310023e03012001031004020202023c03012001031008020202060202040438030101ff060a2030050120200202301020030140010310021e03014001031004020201f0030c091f19031c080140010310080202020602020404180301103002022f85038a02032020020220101001910400,346) else (0x240020110300201380820030140010308041c030140010308100202040c10030120200202200103081802023e02080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806010197060002ba010602b7010602b2010602af010602aa010602a7180601113006014201b607031e1a060111090201c0380601050c06020807080105260601050903100c0102b3042806010e03010f090102a705090107060201112008080c0101c0201e010504060102cb2817030618030703221a02010306120102040301960c0060010108010204400201103002012801012401011e01011001013801023c0408030140010304020603013c0102380802020404020102c841020302dd010402d9010402d4010402d1010402cd010402c838040304014001030802020301524201bd030e3111100101950a0002bc010602b9010602b4180403113001940700,346))) else (if page<45 then (if page<44 then (0x1030020101fe01180c1d230601400102040102022002010818020101b90719071906060120200202201c02023e01031e0204030120200202201e02023c01031c0402023c01031c0103020202030101c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c0201113006010207083003050302b7010602b2010602ae010602aa010602a7010602a33c0205029e241d02010918019a0800180840030120010308023e030120010308043c030120010308100202020e0202040c30030140010208200201021e02011010020131ef4002020838020220200202201808030140010320020603014001032004040199040001e0180703023c060101e01807030e050201e0180705040301e01f020501f80703020c30060102b93807030e10060101c0201f03020401980700200102084001970300,320) else (0x1c0011f1f05050401c03f02060703021c04070411101703020408100901040708012805072d34a604211703020408070901a00c001e0240030120010302043c0301200103020838030120010302100202040c02020808300301202002023e022003010390010202041c0301400103020818030140010302100202080810030120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe0105040830060101c03e01050418060101c03e01050c050201c03f020501fe0105040810060101c03f09090f019e06001c0440030120010304023e0301200103040838030120010304100202020e020208083003014001020420020103901e020110100201202004030103ac0102200202019d040001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a8010602a53c03030e100601712eae03ad02019c050020010201fc03111104020401020240019b0300,367)) else (if page<46 then (0x8080202380103080602030101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a609050a1e0320070102a3030e102005040711101b050807070201c0300803040301a6070050010108010204400201202002011801011401010e0101400102380102040802010c1ad802020c1ad702023c0102380802020404020102cd010402c8010402c5010402c1010402bd010402b8380403040140010308020201a5040002bc010602b8010602b5010602b1010602ad010602a80804032120060101c0300807030201a4070020023e030102023c03012008020202060202040438030120100202020e0202040c02020808300301202020030140021e03014004020202021c030140100202020e0202040c020208081001a1040001e01f03020408300701018b01c03f0302040602018b01c03f06031801a00700,329) else (0x1f00c020401f9030321040201f00f020401fc030918200501339001026f32a3020202d90804020e02260201ac09002d34aa02032d34a8100302080840030110010308023e03014519d202034719d1020310010308043c03012d2f2d31cf01f80706032d32ab01f80106212f07012d34ba02032d34b8020310010308200202021e0202041c020202b8080403100c200701400102081002012d32ab01f8030421200f0801020e02010838020232fd01033010020230080803010c03050718041907080101f00f0302073606027d19d202037f19d10203400103100206030101f00f0302053a06027d19d202037f19d1020340010310040401a9040001f0080703023c060101f00807031e050201f0080705040301f00f020501f80703021c20060101c0300f03020401a807001001020801020240020120200201380810030140010308040c0301400102100102300802020208020130100202300e020238080201a70400,356))))) else (if page<55 then (if page<51 then (if page<49 then (if page<48 then (0x4004020202020c030102060801b1040001f00f030204050201f00f060338050101f1060805040137070101f00f03021c050201f00f0306040301f00f05030401ff03020418050201f00f05051720060101ff05040118021d070101f00f0302071c060201f00f0a1701061901b00800441a940202441a9302020e024003013c0101100103020838030110010302200202081820030130010201f00f0504290502551a820204571a814003033e021003010c010140010302080803013e0102301002020e0201af030001f00e010938050101f00e0121040201f00f020401fe0109182005016f32c30c030101c03e0105040801ae07006f32d202016f32d002010c044003013e010101f00e010939050110010304083803015001fc03212d050110010304200202081820030101f00e011e0401400102300102041002010e01013c010237199202053919910208360502301002020c0402010201ad020001f00c030938050101fc0309073101ac0600,366) else (0x300101040103022020030102f520080e04013c01023e02040301040201bb0300018501fc03030301fc0201212005014e0201fa0201040d2b050201ba0b003c0101020e300301021e02021010200301380802010401b9020001f80703020c30060101f80703021c050201f807061b04022d2f2d31cf01f80711070301f80705030401ff03020c1005025201ff050c010f20070101f80703022b1101b80700060240030101f80304030e3106010801030210300301080103022002021010200301083802023e020803014001030204040301400102080202012d32ab01f807111020070201ff11030e0e110101b7080003b1010101f806011130050101f8060121040201f807020401fe0111102001b606004201014001010a01014001020408020106010138080202040401b3030010023e03011004020202023c03011008020202060202040438030110200202021e0202041c02020818200301103010030140020e01b10400,358)) else (if page<50 then (0x1e00711030201e01008070401200103100206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c5040001e0100807030201c4070002023c0301020602020404380301020e0202040c02020808300301021e0202041c02020818020210102001c10400038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c0202081802021010200301023e0201bf040001fe0105040830060101fe01050418050201fe010c15040201fe01050c040301fe0109030401ff0504081020060101fe0114141901be060004023e0301380101020e300301021e2003013c04020140020201bd040001fc0303060830060101fc03030618050201fc0309030401ff030608102001bc07002f850390020102024001bb0400,363) else (0x21002011010040301101002021c0402020c010302020201cb04002d34aa02032d34a61003022d34b202030808020202ab01070120050110010308021e030110010308041c03012d33ce20030210100202180810030120010308020e030120010308040c03010818020210100202100103080808030120010310020603012001031004020202020401c9040001f0080703021c060101e0180703020c060101e0100f03020401c80700100102080102022002012001020801020210020110100202100802021e01030e02080301200103100404030110100202100e020218010308080202180103080103020602030101e01008060101c70600100102080102042002012001020801020410020110100202100802021c01030c040801c50400,287))) else (if page<53 then (if page<52 then (0x18080202040402010201d5020002b4010502b0010502ac010502a9010502a5010502a00403111005012d33f302022d33f102025b33ed040201d4050010021e03011004020202021c030110080202020602020404180301101010030120020e03012004020202020c0301200802020206020204040801d1040001f00f0302041801d007000e022003011001030208180301101002021e0210030120010302040c03012001030208080301021e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c042003011001030408180301101002021c0410030120010304020e03012001030408080301041c020210100202100103040c04030120010310020201cd0400181b02d12e040101f00c030918050102a4030a070c14060101e01c0303060801cc0700200101200102041001cb0300,322) else (0x404180301020e0202040c020208081001e104001c02ea020101ff030204081001e0070002041c030102080202040418030102100202040c02020808100301021e0201df040001fe010504081001de070004021e030104080202020618030104100202020e100301041c04030120020201dd040001fc03030e1001dc060001e101022d33ec02012f8502f0020102022003011801011c01021e020403011e01021c040202020201db030034c401da020008021e03010804020202021c030108100202020e0202040c100301081808030120020603012004020202020403015b33ce18070101d9060001f807030e1001d8060006022003011c010108010302101003011801021e020803010401011e010218080202060201d7030001f80601111001d60600080102042002011e0101101002011801021c040803010601011c0401d50300,323)) else (if page<54 then (0x201f3020002020c03010206020204040801f1040002040c0301020802020404080301121ac60203121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed04000234b802013381010132d3010101c932960201019d31e602011001010801010401010201eb02002c5834e90301018701020234b901ea030008020e03010804020202020c03012d34aa0203080808030110020603011004020202020401e9040006021003010c01010801020e020803010401010e010208080202060201e703005934c00201080102041002010e01010801020c040803010601010c010208080202040402010201e50200018933d40f03012d34bd02022d34bb020202be010402ba010402b7010402b3010402af010402ab08040201e4050002021c030102061801e10400,303) else (0x35ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d020002900101028801010284010101ff010101fb0289020002020201fb040002020401f90400020404030102060201f7040004020603010404020108020201f504002d34ae020133ff01015b33d602015b01022d2e02022d33d402010801010401f30200,288)))) else (if page<59 then (if page<57 then (if page<56 then (0x1d1010101ce010101ca010101c6010101c1010101be02c7020001d3010101d0010101cc010101c8010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001da010101d5010101d1010101cd010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101f1010101ed010101e9010101e6029f0200,276) else (0x19c0101019702ed020001af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101b1010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b9010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c90200,278)) else (if page<58 then (0x1940101018f038d020001a8010101a4010101a00101019c0101019701010193038902000197010101930101018f0101018b01010187010101830381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a9010101a5010101a20101019d010101990101019602ef020001ab010101a7010101a40101019f02ed0200,278) else (0x6b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a010101910101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c01010197038d0200,269))) else (if page<61 then (if page<60 then (0x5c01015801015301014f01014b03d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015e01015901015601015203cb02006701016401016001015c01015701015303c902006901016601016201015e01015901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501016101015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f03b10200,215) else (0x2901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501013101012e03ef02004301013f01013c01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005101014e01014901014501014101013e03df02005301015001014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f03d10200,216)) else (if page<62 then (0x2b36d102002b36cf02001536bd02002b36a502005901012b36a302002b36a102002b35f902002b35f702002b35f502002b35f302005f35f202005901012b35cb02005901012b35c902005901012b01015c0235c703002b359d02002b359b020002bb01012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd02001533eb0200019b01012b33d1020001b301014301011533bb02001533a502002d33a302002b32f902002b32f702002b2ff10200152df702001804e702003504ca02002f01012701012301011f01011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d03fb0200,272) else (0x2b37ab02002b36ff02002b36fd02001536fb02002b36d30200,25))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534).symm
def seedValue (i : Nat) : Nat := bankIn (if i<3973 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<3973, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨3973,0x334809c0480184082021,4,0x72c08d01ce8246⟩,
⟨1193,0x19bb07881e40ca02d,63,0x3c5c7a387ce1a54334469e87d91f0a1e2445e05ae0a00202842f81a9038c16c41e2035c084a2bf45880b2e0a5c0fc057603470b9616d427a8c630a3014405238ba01734153c2810501094412a47ae8df31cba3e107b50a7109e813a47b085080a0a205021d86ce09f83dcc7b68f6b1ed03db07b48f5e⟩,
⟨1281,0x36a1a6f07382a411408003881b00d0059022810405a024,30,0x7740c6e119a32345d6801e0dfc1a3802d87050cae1ccc0d485360a6413b427a8f711ca03e107b50f7314e23db47b58f681ed83da43348789⟩,
⟨1282,0x6d434df94807b039c1b00c4054822810007403881b00d0065,27,0x14d8431854f16ec26b07718ee812fc243c4ac8bad0d1c02d84a6001f119c3dc47280f841ed43dcc5388f6d1ed63da07b60f69⟩,
⟨1296,0x6d434de24b07b039c15208003d01c40d806802c813008a030,29,0xb761dc62e046370c18191a1b105d686fe0e001a3843187050cae1ccc29b05321ee239407c20f6a1ee63db47b58f681ed83da43348789⟩,
⟨3974,0xda869bc4620c905c02c015208a,10,0x4aa08cd1d7c3dc45388f6d1ed63da07b60f69⟩,
⟨3975,0xd37e7ab2ee1c807403341920c606202a413607902c807803801b,8,0x6600bac3eb8998194425f86370789⟩,
⟨3975,0xda869bf3d597707e83a01ce0cd06483101700b0054826c11407902c81580a801b,25,0xa9415042d506838cce1d721cf04640c90171425647c38ee81f0c3de0538878906c20d6839c8f6d1ed63da07b60f69⟩,
⟨808,0x34df9eacbb83f41820b8058022810007903881b00ca04902000e003c01c,26,0x30c8ed118cc2b3846407d905d600782d40328016c39747c20f6a14e23db47b58f681ed83da440a080b068e2bb03120c47⟩,
⟨808,0x66ec15208003c819407002d,62,0x7c38bad0d1c0ca02a7851014c6140845e07a306b40d841b60369174a2bb01a384fa0c4814047350a711ec21420282884910ac20682838809102c1b3827e0f730cd21e2444a05b20e72198c2d70432087613fc2d50814101621942548f7110ec36144408e5d1f083da87b68f6b1ed03db07b48f5e⟩,
⟨26,0x337608003c819407002d,32,0x9000680a484a20650198c2d70dd91cba3d842840f73101210c84058f841ed4205021d84ff10ca12a47b888761b0a3db44408f6b1ed03db07b48f5e⟩,
⟨808,0x19eaca483241520920448060024010,4,0x42a0c104c88998⟩,
⟨1281,0x7201d00e706c03241880b00548248114088,6,0x75c897811902e284ac897e⟩,
⟨1282,0xda869bc1ce0d805c02a4114074038819408a03c0168060024005,28,0x119c0ca048785011dd03e185d682530a9e1a380d480b600b63e107b50f7114e23d842840f731eda3dac7b40f6c1ed210ec27f8669⟩,
⟨1296,0xcf565243900e807383601920c4054824811407101880b4030012,4,0x6501404129854f⟩,
⟨1296,0x1b50d37e5243900e706c03241880a904502000e206c03400b4030012,22,0x64686fe18dc1c1439985360a6414405d68f711ca03e107b50a711ec214207b98f6d1ed63da07b60f69⟩,
⟨1282,0xda869bc1ce0c105c02a411408003c81c40ca05902000f005a018,52,0xc3231986238ace11780bac2f2054f06b40d841b485320e721f6432b86a00d441a382880ed11dd0298c46408cd003e007828106630f1239407350a711ec214207b98f6d1ed63da07b60f690cd210c84058f841ed4205021d84ff15d809e01a38624⟩,
⟨1296,0xcdd83f416009904301c40de05b026010006c02d,29,0xbe30c2613c863688c00e201c00362036c0f3c3da828384fa0afa0d1c57606241da2232074e88ca14e23db47b58f681ed83da47af0505⟩,
⟨3975,0x337610007b039c1600a9043010006c02d,17,0xb7e09e213c828388ca1da2232076308c90a0a29c47b68f6b1ed03db07b48f5e⟩,
⟨1296,0x33760fd0580264100079037819409202d,52,0xeee230039c8c6d0a2013f032c843208763e1c00f00b609fe205044a077a0a0413e818e85bd0b66212442b0505101621942548e5d1f083da825104bc1ec214207b985800b6a006840d050710123dc443b0d851eda22047b58f681ed83da47af0816⟩,
⟨3976,0x2d010007402100f0070030010,6,0x6da0dc8069008581a38624⟩,
⟨3977,0x33760d80580264100079032814009202d,77,0xa9712da1860212840202fa1f5c0a88c5318ce19f83b808c00e7221841b485e60bc822f02880e061c6e39a81a386240cb210c821d8e951da223205388f87003c02d840a08940ef4140827d031d0b7a16cc42488560a0a397425104bc1ec214207b985800b6a006840d05071012205838f04ff101639407c20f6a10ca12a47b888761b0a3db44408f6b1ed03db07b48f5e⟩,
⟨3978,0xd37e7ab2ee1c008083041700b004c02000f207703a01b00b00570280100078018,19,0x1860588842505de10081d605e40fae22f06298c6718da23003b807771c6e39a87c20f6a⟩,
⟨3977,0x19bb06c02c0100079032814009202d,60,0x5d60d681b087391f143e241a38aec0c481964219043b14c6007c76888c814e23e1c00f00b609fe205044a077a0a0413e818e85bd0b66212442b0505101621942548e5d1f083da825104bc1ec214207b985800b6a006840d050710123dc443b0d851eda22047b58f681ed83da47af0816⟩,
⟨3978,0x34de26612587e82020c10388144098049,16,0x186e2c0c57e8c6718cc1b403ec87000d2e1a507b68f6b1ed03db07b48aec⟩,
⟨3979,0x3756101070830410007703a01bc0d803c,8,0x10c2179846008bc18ce31987350f84⟩,
⟨3980,0x69bc4001d80e006682020fc07c03c01c00d906403041700b004001dc0e806c02c01500a004001e00e8030010,32,0x15da30e458883e20c303e202128d010804327c3b807780e720eb01b48c530bc834e845e0f6d1ed63da07b60f691c6e39a87c20f6a068e2bb031207d7⟩,
⟨2758,0x3b00f80700364190098,3,0x33f45630ac7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨1296,0x66ec100079032812406202d,71,0x2b182880f8c1f163e2438f0f8a1f0e094c2a78e50113c13d027e06240afa160044a077a0a04128825e0f610a1013e82da831d0b7a16cc00d081a10122058424850710ac3dcc72e86ac0cb210c8405843b1e0c3d087a988cd1da2232074e88ca003c02d827f886509523dc443b0d8511023e107b5081414e23db47b58f681ed83da47af0505⟩,
⟨1296,0x337608003c819409202d,60,0x15fa26bc3680f870e003e2834a05320a203d0846508cd003c02d87280a71102813f027f857d0b002bb031208940ef4140825104bc1ec2142027d05b5063a16f42d9801a1034202440b08490a0e21587b98505101621942548f7110ec36147b688811ed63da07b60f691cba3e107b50f5e⟩,
⟨2759,0x19bb133092c1820b105482000e206c034014409802d,23,0x1b4057e87000b961c1428c05361732153c7ae8e501f083da87b98f6d1ed63da07b60f691ebc13d02748aec⟩,
⟨3975,0x11803d81d00e7067832415e0a6,3,0x2dec5f48c8d⟩,
⟨2099,0x66ec17408003c81940a202d,72,0x186e319c633061c15f21f6458187040da01bf866c0f8710662df84da05cb09e8141840a0aec11281de8281031d0b6639747c20f6a1f0c16f474e8ed31e7e26b4563857d0b0013e831205b5101613fc43284a909f82eb43470510094412f000d0f610a10212442b0f731034141c4048f7110ec361444088160a0a29c47b68f6b1ed03db07b48f5e⟩,
⟨1266,0x337608003c81940a202d,54,0x38207d70e002d28368061809e42bf057e8c3917c620cc76989ad158e29c4282881a1012205827e04ff1016219425485bd09f415f42c00aec0c4816d45d6868e0a20128825e001a1ec214207b888490a0e21587b988761b0a3db44408f6b1ed03db07b48f5e⟩,
⟨1267,0x19bb12583d81ce0c905d82c0152071037813006c02d,26,0x38808c00e0013cc3680afc15fa3da82be8aec175a3dc4424850710ac3dcc43b0d851eda22047b58f681ed83da47af0863⟩,
⟨26,0x19bb04001e40ca02d,65,0x97806503ae446708c812902df84da04f3135a218c129854f0e3c14c82790bad0d1c144044a077a0a0409e01a384a209f4189025e05800b6a0c742de85b30034394072e8f841ed429c42830f610a10141442488561ee620682838809102c13f027f880b10ca12a47b888761b0a3db44408f6b1ed03db07b48f5e⟩,
⟨1266,0x6d434de1c105c02c015208a03a01c40d8065,18,0x34700b612a8007875d88c81da63b447c20f6a1ee23dcc5388f6d1ed63da07b60f69⟩,
⟨1267,0x33760ff06082fc13602d,14,0x28c05cb17c82bf07ae8f731eda3dac7b40f6c1ed23d7827a04e9⟩,
⟨1266,0x33760b805801e40ca02d,50,0x2401490978007825108c809e43b443100dd914e23d8428405051092141c42b0f73101210c84058f84102810ec27f88c3188e22f043504f315d81890460086b1ed413e831a001a10ca12a47b888761b0a3db44408f6b1ed03db07b48f5e⟩,
⟨1282,0x33760f006082e40e8068033011405a024,26,0x740009084c0120254014909442e942de8dd91f083da87b085081ee621947b888761b0a3db44408f6b1ed03db07b48f5e⟩,
⟨1296,0x69bc1e007903a01a00cc04501800b4052024,13,0x901d00120213014909783db07b48f6b1ed037647c20f6a⟩,
⟨2099,0xd3788c02000ff07e83e81ce0e106e036817c0bc,15,0x31446868d1014c4341c6220f4e1e9036145388f6d1ed63da07b60f69⟩,
⟨26,0xcdd81e40ca02d,79,0x31107a20b711dc825d04be890f12b232885d6868e016c253000f08cd1d7c20cc1b90afd0b9614605cc84a20a20153c279050209e633446238aec068e1f6446008bc09f418903ef086b10d418d0461801a0cd210c840584ff10ca12a436704fc103410ec40a0809102c3d747c20f6a1ee229c427a04e91ec2142028288490a0e21587b988761b0a3db44408f6b1ed03db07b48f5e⟩,
⟨1193,0x1cc0e503b01b80da066831011804c,5,0x6af19741af836486c8⟩,
⟨1266,0xff04001fe0fa06f035c17c0b7,2,0x6118c51⟩,
⟨1276,0x7e02000f9074039c1c20d7,3,0x344c6878d0a⟩,
⟨1282,0x7e02000f907403841aa0b8,3,0x30ac67f8d06⟩,
⟨1296,0xff04001fe0fa07b03841ae0be,2,0x6868c51⟩,
⟨2099,0x99849617007d033c10007103701a008e030,6,0x38006d00cee1b5c29a0536⟩,
⟨2759,0x7f02000fd07d03841aa0bc,3,0x31106838d02⟩,
⟨3977,0x1b50d9181e40e2069,3,0x2004412880b⟩,
⟨3979,0x7f02000fd07d03b01c20cd,2,0x6688d2a⟩,
⟨3980,0xd37838010007903a01a00b805802b014008801b,16,0x53c1ce4156036a0b5c1c747b68f6c1ed23dac7b40e371cba3e107b507d7⟩,
⟨3981,0xe083601700a004c825012408a,5,0x9311d2e23207698ed1⟩,
⟨3982,0xff04001fe0fa07c837817c0b7,2,0x6288c27⟩,
⟨1252,0x6b2b3d60ac,3,0x14202720f61⟩,
⟨3983,0x4a00d004101800a4048008,2,0xa104bb⟩,
⟨3984,0x8c02000f407883b01d00e506c83241600a4,4,0x18f02fdc5ad0f30⟩,
⟨1166,0x2d007803801a4090028,3,0x2024247848e⟩,
⟨1167,0x16007002000c205e02b813c092020,3,0x100834f8693⟩,
⟨3985,0x19a404e026002a005,3,0xbc003f8080⟩,
⟨3986,0x19ba12582ec130018,7,0xe701e182f0060a2cb85880f5b⟩,
⟨3987,0x6c8b58e0da06c8358192060,3,0x32a83ec0cf4⟩,
⟨3988,0x43a0f207883a81d20a9,3,0x35085da0bb0⟩,
⟨3989,0x11686702000f407083601aa0cd06082f013a060,8,0x13ea2a043e709cf15262c386668f17⟩,
⟨3990,0x334821404e02600f206502080c8030005,5,0x3a100fa0bc07c885b5⟩,
⟨3991,0x3180cc06082c415208d,3,0x277852309f1⟩,
⟨3992,0x7c03dc1d008003f81d80e8073034419c0cc06402c015c090,3,0x2ff05ed8a31⟩,
⟨3993,0x3640073,7,0x1cfc3c88f760eb41dd43cc8886⟩,
⟨3994,0x69b01b00b805b82c01480a004c822010e028,5,0xe991d7a25c024b893a⟩,
⟨3995,0xe803c01be0d7068833019009f,3,0x327859a8b31⟩,
⟨3996,0xd36092c2300a10488160092005,6,0x2e000af148417806208f60⟩,
⟨3997,0x1a6c08c030017405802480e8032005,6,0x5085c006280cd07ad0f60⟩,
⟨3998,0x69b33a024b08003401780b0054824411c040,17,0xed41d1a18644b38ba5148417002f00c41120e23385318f581eb429a44e00aec⟩,
⟨3999,0xbc05200f206702a8124032005,7,0x1a042d6809b063a1d6c3548320⟩,
⟨4000,0x68f83220c105c02dc1600a90530280110040,10,0x5f08bbb0c302d8c5b689731da83aec7468e8c⟩,
⟨4001,0x33a027e133092c3f419008083f81c20c10580280110010,6,0x6630c37046231986208d27⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨1553,0x1a6c133092c2300c105c02dc1600a904882300b0049,44,0xda030dc3768bcf193c3e846298cf20c22185c7698eff13a63cf475d8ebd1d743ae44b98b63179233605dd891a123225804b18fa0120e3e701340d701a4e00782e485e018823d803560649129623605348aec⟩,
⟨3996,0x1af4d6383e00f0072035015809202400a0030010005,5,0x291f0802c43b00741⟩,
⟨4002,0x4d02480900400140088038010005,6,0x6d001120048097402900b0⟩,
⟨4003,0x88013c09202000f8044018008,3,0x4480f8825e⟩,
⟨4004,0x8140e405a02c8124032012,3,0x9c01908320⟩,
⟨4005,0xdd56c7c2020f807903a818207803901c00d4060,5,0xc6410821f704378899⟩,
⟨4005,0x6eab63e10107903a818207803901c00d4060,6,0x43207dc18d031947d28875⟩,
⟨4006,0x4001fe0f206d03501820bc05c02dc1600a604b0248080036,7,0x308c2bb0a5d1d8a3b443100c1f⟩,
⟨548,0x26007002000c4050010,3,0x13a41128224⟩,
⟨549,0x2000f907503a01820be05e02e016e0b0054821c080036,7,0x25e04858ebb0ae63b4c310094b⟩,
⟨4007,0x1a40ce883041620a9,3,0x2ee85cc8b94⟩,
⟨4008,0x35edac907083640f0054,3,0x33fc44c074d⟩,
⟨4009,0x99836c0f305b82a412c087,3,0x24d86090d80⟩,
⟨4010,0x33480e10608284038010,4,0x72c08d05870a41⟩,
⟨1243,0x34dd9fd12582d8074036,7,0x142c5f184e90b94136c2bc8f66⟩,
⟨4011,0x36a1b2307482a40f0072,2,0x5dc0871⟩,
⟨4012,0x4600c205700f8064028008,2,0x94830e⟩,
⟨4013,0xe003841820be05e02e0160040,3,0x2d2830c0620⟩,
⟨4014,0xd3767441820bf05b82b013603a,4,0x177417285f08afc⟩,
⟨4015,0x1a6ece8830417a0ae,9,0x51809c6148027a05ca17742f2461c8f66⟩,
⟨4016,0x7d82020f707303841ac0c1,3,0x34206338c65⟩,
⟨4017,0xe082c01580a004e024411c088,7,0x27b04b009661cfe3b487470ed5⟩,
⟨4018,0x10481f40f2038019009003a014,3,0xa3c1d1088d⟩,
⟨4019,0x1e008003841b00d50668280122060,3,0x1f386668a55⟩,
⟨4020,0x6b2758e0f802d01640a8019,4,0x65a226039c8f6d⟩,
⟨4021,0x3901c406c03501a00cf0660324122087,6,0x63f0c8711f025f04840955⟩,
⟨4022,0x36479d107c03a80f006a,6,0x416081810e2212444d8f7b⟩,
⟨4023,0x36460f807501e00e406a,3,0x2124438889b⟩,
⟨4024,0x7c032010007883a01a00b00568280122087,3,0x27cc5fb8915⟩,
⟨4025,0x334411804c024c0b003801b8080014008,5,0xfb000a04e001c0305⟩,
⟨2162,0x6eab58e093,2,0x4420872⟩,
⟨4026,0x8600e805c02c0154088005,2,0x14e8082⟩,
⟨4027,0x1bd7cfe092c1500980220090018005,7,0xa40b5007f060a3d682528f5f⟩,
⟨1470,0x1a6ed1f8300174040,4,0xbc016f83108624⟩,
⟨1580,0x37560fc04001cc0b8041,3,0x18b043e887b⟩,
⟨4028,0x11883a01700b0054829012408a,3,0x251c4668ebe⟩,
⟨4029,0x7e01f20f607a03a01b00a9,2,0x6150ba6⟩,
⟨4030,0xd3783ac0cc064,13,0x7fd1ab2353c7b88f8010ec36147b688811ed83da47b58f68⟩,
⟨4031,0x34de0fc04001ac0c2056,11,0x1ce43ca87570f4422f07b50f6d1ed63da07b60f69⟩,
⟨4032,0x1f107403401920c405802a412408a,8,0x12a425f448789ac119a3cc07728f2d⟩,
⟨4033,0xfe04001fa0f4078838419a0bc,3,0x310c6688cd5⟩,
⟨4034,0x4420f107203041620a5,3,0x2d785e20ba0⟩,
⟨4035,0x1c406a032018a0a5,2,0x63a0b6e⟩,
⟨4036,0x4420f207303701a00cd062029411804c,6,0x6a18b7019841b243630ef0⟩,
⟨4037,0x18c052827012008d,2,0x4ee09f0⟩,
⟨4038,0x4420f206b035019609b,3,0x297857f8a69⟩,
⟨4039,0x6b241d4093,3,0x35985388f71⟩,
⟨1444,0x1b7d0bc03e01e407f0308154082037,5,0x5920b4821c03ad057f⟩,
⟨4040,0x1a4005b02b8158036,4,0x9d213942868579⟩,
⟨4041,0xd9169b84620e705602a414e036,16,0xa16139429004f40b9427144668a701ed63d9c7b28fc817022df84a60f66⟩,
⟨4042,0xdeb81c40d803c0168090022005,3,0x6a41298051⟩,
⟨4043,0xb801c40d80680308124082030,3,0x14c834b862d⟩,
⟨4044,0x7e01fa0f907403841920a5,5,0xc2b195c34fc5b60b71⟩,
⟨4045,0x2800bf0508200082030,4,0x7e818f83028425⟩,
⟨4046,0x1a6ece882d815e036,9,0x5ca09e815e42718f5f17842f8c2bd0f66⟩,
⟨4047,0xd8063029814009f04c8238110087,6,0x74c00d812e024e4010001e⟩,
⟨4048,0x26612585801c008003881840b6020,6,0x201872806d40da41b60347⟩,
⟨4049,0x66e8496098030810404201e,5,0x2ec073a0c441a38aec⟩,
⟨4050,0xfc03e41ec0f407403841920a9,2,0x6570fbd⟩,
⟨4051,0x1bd7d6567ab34a09e02d80f807803201700b0040016,4,0x56c13381e20f5b⟩,
⟨4052,0xca402bc1520a7,3,0x23384a509c4⟩,
⟨4053,0xdeb81d80e2068033813c092026,3,0x1138337070e⟩,
⟨1409,0xfc076037,4,0x68e18901b20581⟩,
⟨4054,0x4a00d003801800a404c005,2,0x21300a3⟩,
⟨4055,0x1b7ed9183b41d20e6,6,0x4138849103435246a60d69⟩,
⟨4056,0x1b7ed9183a81cc0e4,4,0x104e212440d0d49⟩,
⟨4057,0x6d43647acad3785e01e20e9040019c0c2037,8,0xd48163c3470898196e35887b60f69⟩,
⟨4058,0x1cc07603841b60d0066831013604c,3,0x1b3057f8ccf⟩,
⟨4059,0x5f010007d03a016c07801b,3,0x17941b4836c⟩,
⟨1144,0x6b2b3a20c00540100058028,4,0x8e614803118478⟩,
⟨4060,0x1b7ed3781a80cc064,6,0x4248fbe10023dc47b60f69⟩,
⟨4061,0x19d107582a0058028,11,0x11f06b70bd41ee63db47b60f6909483dac7b38f60⟩,
⟨4062,0x5f010007d03a017007601b,3,0x17941b18366⟩,
⟨892,0xcdd092c17605b,5,0x37c06b40d841a38aec⟩,
⟨4063,0x10007f83e81f20f607403781b00be,4,0x1e723d2c6898c51⟩,
⟨4064,0x4cc24b07d03841a20c9,4,0x19b033186520ca2⟩,
⟨4065,0x6b2b3a20c003880e8062011,4,0x99a094c12c8256⟩,
⟨4066,0x40a07f03901c40de064,3,0x1fd4414084d⟩,
⟨4067,0x4cc24b07d01c40a2011,4,0xe001b401330264⟩,
⟨4068,0x1a00cdd8300158040,2,0x27104fa⟩,
⟨4069,0xcdd65dc4960bb,7,0xe701cb03c31eb63d605880b2e⟩,
⟨4070,0x3649ac903c81680b2049,3,0x1ce4350069c⟩,
⟨4071,0xa401c40d0058026812408c005,3,0x192834900b0⟩,
⟨4072,0x99849614807d01c40d00580248118088005,5,0x7000d281b403250fe7⟩,
⟨4073,0x5200d0058028012408c005,3,0x1200a8864a⟩,
⟨4074,0x10006082f81780b805802b014009c0488238110040,2,0x7d88620⟩,
⟨4075,0xce80184042011,5,0x37d0c4808f01208246⟩,
⟨4076,0x7083701ae0d004f8264110060,8,0xf9a3c5474b8970155a2cd456d8acc⟩,
⟨4077,0x33210007503041780ba05c0280122040,8,0xc3226ac76a8e991d2a27005760624⟩,
⟨4078,0x1fd08003a81820bc05d02a4140040,11,0x26c85ca0b990c323b587a18f4813802bb03120ba5⟩,
⟨4079,0x10006f030417c0b8058027c13a09a,12,0x1194246c4de0a6614042a787538ed31da22cf85860b11⟩,
⟨4080,0x3701b00c104e8268132087,8,0x14ea3a8874b0931151a2b245888ad3⟩,
⟨1075,0x1bd703e81c40d006502080e0064005,5,0x81086601f805305e9⟩,
⟨4081,0x37560fc04001d00d6041,7,0x17982f488bc1cd43e10428084c⟩,
⟨4082,0x17a06681f80f604d,6,0x2e3036c06cc1b8c1a386ef⟩,
⟨4083,0x8003881a00ca0550280134060024,6,0x2990e4b085a197c3ac86e0⟩,
⟨4084,0xf406c035419a0c405e028013a091,6,0x53f8ea3139e2c4c54989e2⟩,
⟨4085,0x7a03601aa0cd064828013a091,20,0x124025f04b08908119a27005760c6316223b987468a8215003fd063b0b13152629b04f10a50⟩,
⟨4086,0x19907402f816e0a90530258110036,8,0x12e82dac2ba0ebc1d8a3a6074a8ba3⟩,
⟨4087,0x7f83f41f20ee06f036017c0b7,8,0x189c3d2479b8c2e1b1a36246138c1c⟩,
⟨1673,0xe406781d00e106c03241880be04f825810e061,5,0x689164e1ab063187f2⟩,
⟨306,0x66881b80c105001a00c204902080a4022005,34,0x463093112da39e874b8ea3139e2a345698b11060a0e603c481500264014002d805503ae04586d18e041b60375c7c780a302bc093825d84cb04be1ab01230268⟩,
⟨4088,0x37560fe035818408201f,9,0x5f607ac0f8031808c01ce23e10428084d⟩,
⟨4089,0x2f007903b01840aa041,4,0xb521d482da862e⟩,
⟨4090,0x6f5c0c20550208074032005,6,0x3c83a7065201fc1888334⟩,
⟨4091,0x6eac1fc06b030815c082037,5,0x6300b0e23007388f84⟩,
⟨4092,0x4600c20490208064028008,4,0x25c0c9018e0311⟩,
⟨4093,0x3c81940c20560248104052005,17,0xd40cd805400a70e031bf4396872b85a701642024023002009801a882da862e⟩,
⟨4094,0x7f02000fd07d03b01ca0bc,2,0x6228d54⟩,
⟨4068,0x1acacdd8300158040,3,0x3d907f20623⟩,
⟨4095,0x67ab2ee24b04f0270130018,4,0x7380f101778303⟩,
⟨4096,0x11083941b20d505e02e01640a4,3,0x29dc54c8d04⟩,
⟨4097,0x99849614807d01c40d005802a812408c005,2,0x7f400b1⟩,
⟨4098,0x2f007903b01a00aa019,4,0xb5a0c74195075b⟩,
⟨4099,0x2000ff07d03d81bc0d806b831817c096,3,0x3d345540c51⟩,
⟨4100,0x6f5c0e806c0340194088005,2,0x530432⟩,
⟨4101,0x4fc26612581e80ba051,3,0x1b5445106c4⟩,
⟨4102,0xdebec9353a0e006601e40aa005,5,0xb90fb21b387b60f73⟩,
⟨4103,0x27e06601e8072019,5,0x8a20c4815f418e031a⟩,
⟨4104,0x19a2125046013006001c007c028008,6,0x99857d061a1f743120305⟩,
⟨4105,0x353a0cc035815403a005,17,0x1b000ae0e8c42606bc1c263e1043c084f01661b387b98f6d1ed83dac7b38859⟩,
⟨4106,0x6eac2020f906081ac0c2055,5,0x7570f4422f063588c3⟩,
⟨4107,0xdd5e6881820bd030808002800c,5,0x398033e2c446df8f84⟩,
⟨4108,0x19d012586601b00c105c0258122018,10,0x48302fd060a23385318f581eb429a44e00aec⟩,
⟨4109,0x7e01fa0f907b03601820b8,3,0x30b86358d89⟩,
⟨4110,0x1bd703e81700b00550100074028005,6,0x2d819e053c0e883ae0dbf⟩,
⟨4111,0x1bd7ce8092c0b805802a806401a005,8,0xb780a7808e003e00b60cd003f8db2⟩,
⟨4112,0xdebe74049606102a8074032005,13,0x48053c04b82f685b3033c403c1d3832900fe0c4c6d90dbf⟩,
⟨4113,0x8003fc1fa0f207883a01a00b0050024411c088,10,0x6a20d501ab42fec5fb8bf81e5e3a387460967⟩,
⟨1182,0x1a4007882c4122028,2,0x523849e⟩,
⟨4114,0x3e010007883ac1a00b0,3,0x2fe46b50d69⟩,
⟨4115,0x32210007903c41a00ba05802a4110087,16,0x17a235184d90b8c12942fe05fb89781f2840484898e8a1d763a307978e8e⟩,
⟨4116,0x4fc26612583e81a20c5,3,0x1ba03680cc6⟩,
⟨4117,0x10e83781b40d105f02e815a09b04b024411c08d,6,0x5768a0113c2278c7538e9b⟩,
⟨4118,0x364a0eb,14,0x40f08321f0021d443b08831efe35c47be0d591ad63dac7b38d70⟩,
⟨4119,0x19d00b0038013008003c81840bc050,5,0x40206600c4c1828f5a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨4120,0x9fc1be0d1,3,0x1c6466c0700⟩,
⟨4121,0xdd5ebd358e0df06781e40ee037,5,0xcde0eca23002c68592⟩,
⟨4122,0x6d4b6460ea03901a80cc064,6,0x3fe8d5c1aa421d84248801⟩,
⟨4123,0x19907903c41d40ba0548298114088,6,0x4bc0f9413603a5475e0e98⟩,
⟨4124,0x8801c40a0029010004401c005,3,0x4781278040⟩,
⟨4125,0x4400a0030010004401c005,3,0xf80ca011e⟩,
⟨4126,0x9402dc06e030014805c022005,3,0x1bc25d02db⟩,
⟨4127,0x1a6c06082c4142099,2,0x30a863b⟩,
⟨4128,0x12587001fa0e106082f81700a0,3,0x2d046330c47⟩,
⟨4129,0x69b007400b,3,0x13400c6818c⟩,
⟨4130,0x21d05f02b814009f04d0258120086,6,0x50d08d1153c27f87420ea7⟩,
⟨4131,0x21c07083041500a004c824c120086,7,0x231856b896a14ce2b4c73c0e95⟩,
⟨4132,0xcd106601700a00498044012007,4,0x60a25a8071017d⟩,
⟨4133,0x6601c20c905c0280132093,2,0x56b8a67⟩,
⟨4134,0x119035012008203c01d00c005c02d00e8044010005,13,0x6520cc8199c3300069034837d46dd002a1b5a020002800a4⟩,
⟨4135,0x364411c04981640ac03c0100074022005,9,0x7360ea20674034862415d829a40400050⟩,
⟨4136,0x8e816409003c01800b40400140088030010005,12,0xca4197433381160cc606986d100251bec36f06dd80a4⟩,
⟨3430,0x364bb23,2,0x6b30d71⟩,
⟨3441,0x23105c02c01520a60520260120086,6,0x4d008c516a825cc73e8ebe⟩,
⟨4137,0x1ac60e607281d80dc06d031011804c,2,0x25486cf⟩,
⟨4138,0x6eab750093,13,0x78d0f3220c043a0f8214dc29bc42588591ece3dac4390a73⟩,
⟨4139,0xa401a00ce0570268124022005,5,0x14d0ce202c012e8041⟩,
⟨4140,0x1a6c09402a01260680338044010004,15,0x6382680005086e114c0830142029012ec12d04a60c482bb05348f65⟩,
⟨4141,0x668833017805c024c11008003c81a00ce057,8,0x60a25b019687890ef41dcc5320a66⟩,
⟨4142,0x5e010007903b01a00aa038,3,0x1d4c2d9077a⟩,
⟨4143,0x37afaf4d3603a41920930338044010004,40,0xfba1d482be86280b1e1d6c817073d205a18d02da88701d3221206a3084017582ea05d589a0174a40b043b082e105829b05368a6f14e618906318aec14d2376472e883d1ae021647ad0f60⟩,
⟨4144,0xdebec8b4d80e9064824c0f207102d0154060008,33,0xd4217502ea42530e95029040942368ad015a61e2c3ee83050ea40ca8314102e0eb618d02da8a6e14de29c83120c6315d829a46ec8e5d107a35c07ad0f60⟩,
⟨4144,0x1bd7dbeec8b4d80e9064824c0e206602d0154022008,20,0x872050825d87f4094c32c865a0bab10e040c012c8a6f0c482bb05348dd9107a35c042c875a⟩,
⟨4145,0x34d812807483241260720380198022008,21,0x7f4196232cc42188000872050825d825a094c2100539862415d829a441e8f651ae0216443b0a6f⟩,
⟨4144,0x6f5f645a6c074832412606602d0154022008,19,0x10e40a104bb094c2eb0400084820600964818875a14e618905760a691bb220f46b80859⟩,
⟨4146,0xbc01e40e8071034015c082038,2,0x2d50634⟩,
⟨4147,0xdebe9b01d20c904981c40cc05701c00c0052008,21,0x7f4196432d043810321090200021c8444028429bc539862415d829a46ec8e5d107a35c042c8775⟩,
⟨4147,0x6f5f4d80e9064824c0e206602b80e0060008,21,0x814206421c042407f417582ea05d48bab094c40cc5378a730c482bb05348e5d107a35c042c8775⟩,
⟨4143,0x37afb22d3603a419209302d0044010004,24,0x109021c05d60bab094c16d425d903304b240c43ba8736206040bc5378a730c482bb05348dd91ae021643c90a6e⟩,
⟨4144,0x34d80e9064824c110039,23,0x3a644b60d4615ae2ea05d48d3b094c15f418284bb0afe0c702de8a6414cc29bc3120aec14d235c07ad0f60⟩,
⟨4145,0x6601c20c905c0264126088,4,0x15ae25b05320a66⟩,
⟨4129,0x34d800b,2,0x810818e⟩,
⟨4147,0x36459d00a003a81d20c9054824c0e205a01c0044012007,32,0x7dc0f3c316857d07420f143c58d3b07302b2c568096e084a409074c8d4617502ea45d28a6e14cc29bc5390c6302fa0c140710f5a04b218905760a69⟩,
⟨4143,0x1bd7d9169b01d20c90498168022004,23,0x1cd83ba875a10ec210c8198baa17581298071903002fa40bc5378a731be635c07b00859000640844de827e⟩,
⟨4144,0x6d4b6460f207503a41920a9,7,0x1ff4416081310ec3f605d40ba9⟩,
⟨4140,0xdebe9b01d20c90498168022004,48,0x196a408c4220ad004ce0c1408f01251fd634ec3ee857d100210e4155010501e403fc81601420290038c25d825a094c40c08178003204221287ad08591ec035c07b2892e04fc26f4537862418c62bb05348da51b64376441e8268⟩,
⟨4143,0x37afaf6d63824c0f20710340194060029,18,0x3a907dd0e7611b43141032084c18c840a043914d829b46ec8e5d097618905760a69⟩,
⟨4147,0x37afaf6d6383a81d20c904981a8052011,34,0x81708290e7614d03b882670fba15f4257901a205e18d04388865197232dc4248a6c14da37647280e5d107a3e0043b087e1acc29c0537824e097618905760a69⟩,
⟨4147,0x6f5f5edac707503a41920a804980a4022004,49,0xcb52046219c5680267060a047809282461a761f742be82aa020a03c807f81420290038c7ad08010006215c4138190101e40cc25d824e125c09f84de862418c62bb05348da51b64376441e826810ec21f85378f691ed829c46b30a70⟩,
⟨4148,0xd3702a00d6028,2,0x24305d3⟩,
⟨4149,0x1af6d63e7402f00ea07482a012609003c81c40d4066,44,0x1544307c76288c0204616485680ad3183015f418287c80fba0ca83a9073b0c5040c86ac0b8b0c64205040e901a14d824b85368a6614d6318c41e88721f003d68424887610fc35985380a6f0b6a18905760a69⟩,
⟨4150,0x36a1af6d63e7404ce17807a032414809303c81c40d0067,33,0xe96204a29dc5680c47060a1f2045e032d0ed6223439d877a0b4a40b860d858f183015f45360a6d14c829ac63188721acc29c07ad05b50c6818905760a69⟩,
⟨4147,0x37afaf6d6383a81d20c9054024c022004,41,0x829205c14d039d82670ee21f7481b0d4e16de201440490350c6816d412c887110ca32e465b8849206812908198a6c14da18905760a691ca0397441e826810ec21f85378f691ed829c46b30a70⟩,
⟨4151,0x69b81740ae05602a005c028,7,0x13d023e85ca0a30145c7b304a5⟩,
⟨4151,0x34dc0ba05702b0150028,6,0x7b1847d0b9413a42901037⟩,
⟨4152,0x4a012606801780a4022004,12,0x29004100718003031a09f84de824e097618905760a69⟩,
⟨4153,0x4a012606801680a4022004,12,0x1c605080018437031809f84de824e097618905760a69⟩,
⟨4147,0x1bd7d7b6b1c1d20c9054024c022004,38,0x3fe8439020c05080a400e3000606382e5051709ca40e481c04bb049c40dc6ac8d4f187e2fb85ea103304fc26f43120aec14d2376441e8f691ed829c47c0087610fc35985380a6f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨4154,0x35edac7cd105e01f40ee06482e012608803c81d00e2068,31,0x314860f8c671e92230074a8592206230602be83050f901f74195075211281cec2d90628206429b05368c6310e4359853805b50c6818905760a69⟩,
⟨4140,0x6f5c1d20c90498168022004,56,0x188a31987a207c81d2c1dc4623902d0ffa22f039d8814111a1d6c448903a1eb418d06b68d6c1ad421947eb887020602ea85d40ba9175626805d290331f003da443b0f6c10fc1e4c5388d661ef621c85380f6b1ece40b05360a6e14da29bc3120c6315d829a472e883d⟩,
⟨4147,0xbc01e40e206802b8124082037,4,0xef4163431a06a0⟩,
⟨4155,0x1ac8d4de7402900f9077038416e09303881bc0d006702c015c092011,27,0x3a684b80f4e15ba2b406270305184e307c670815b02fa230037e815110501c383388a6610e43dac7ad026018ca318c5760a69⟩,
⟨4155,0xda96b235379d00a403e41dc0e607203841740b705702b012607103781b40d005802b8124022004,17,0x5170b9406340c7000501c80540272866709fe1ff481d8a701ed63da47b60260⟩,
⟨4156,0x3f810007e83e41d60c1,5,0xc451b12311c6b48d6c⟩,
⟨4155,0xdeb83ac1900b804982000e2068030015c022004,68,0x19c21bf046006c10dfa20a038707fd10201b8845e103c11c63d1077a8edd1d2c3a545338ad0060a0c843c4903b0a6814c84970a6d1c0c39405ea0bee187e353c6ac8d6a198421c87c008761eb435b47b4825904c030606328870206615f43ee868d1ed829c472e862414de21f87bd8a700f903dac7b38d70202c318c5760a69⟩,
⟨4155,0x6f5c1d60c805c024c0e2068030015c022004,37,0xf4918a43d0c6138c1f2078230045e06360c6a40ec6328870206629bc3120c631cba35a86b6087210fc1a347b60a711ef629c03e40f6b1ece35c080b057d18301f745760a69⟩,
⟨4157,0x1bab13389283fa10007d03e41dc0e905c02040e2030,17,0xc52183e346846003eb0c6c10502f50c63183015fc2be86241e923d0c79c8f45⟩,
⟨4158,0x6d81fe0f905c02dc14c093,8,0x1544309c60f8a6614d6318c5760a69⟩,
⟨4083,0x4ce17007e83e41d60e9070832015209303881540a0030,52,0xd98334436086cd1fe61ff44140710118040f829a103d1f862d702228ef21db229ec7650f461e8a3d2081e0d89188e29b05320a6b107a2e946a78d591ad235a86b60cc214e229c04390f8010ec21f87b58f671ae040585378c1818ca318c5760a69⟩,
⟨4083,0xdeb899c1f20eb07483841900a904981c40aa011,62,0x1e10eac048010947a703ee1f1c160460f85ca19c2230028b86fd105014a038707fd09ca204028205340a6418d42f488bc1fe631945330c631be6394041e8bd417dc30fc6a78d591ad829c04390d6d1ed23e0043b087e1ed63d9c537825904c01a347b60a71202c35c060c057f0afa18905760a69⟩,
⟨4155,0x6f5f5ec0eb07483201520930388180022004,29,0x6280eb61a744380ff30e7640ec3e407dd14d829b453786241cba20f45d28c6315d829a443f068d1ed829c480b0f7b14e03dac7b38d70⟩,
⟨4159,0xda96c8c2f00e607202000f206f0340184092041,6,0x41487fd0ef416a035105b5⟩,
⟨4160,0x220050018008002200b,3,0x6500c48188⟩,
⟨4155,0x37afaf607583a41900a904981c4022004,31,0x1cec34f866302a20534079811e01c8000c82002462076098012c8a6c14da09f84de862415d829a46d28e06107a3dac7b3868d1ed829c480b0d70⟩,
⟨4161,0x6d4b5edac70bc03981c809303c81a00c2049,15,0x1cec3b8875b0ffa16b82d3862e0d4429b05368a700b6a18905760a69⟩,
⟨4162,0xdebeeaf3a024a08003e81d80e105c02dc16007903401600ae037,25,0xed6167c3d205680c45060a307c6238285118022f044882b10c7018dc20a05ad0ef416346318db21cba3d682da8624⟩,
⟨4162,0x1bd7d7b6b1f3a00fa07883b81d80e105c02dc16009303c81a00b0037,33,0xb4c17f234a859f0f2e1e883b587a60f4a1e9c314860f8c47118022f044a06380c6e16b42d7075b0e7641085360a6d1cba21c82da862418c8318c5760a69⟩,
⟨4155,0xdeb83ac1d20a90498168022004,46,0x39d869c0d40410860c057d0f901f748208870176c2e80433903b1f0035b443b0d491ef61a347b4887e14e03db07b5879314e23d9c80b0d701ad835a86b48d591a9e29b05370a6d14de397441e902c174a318c5760a69⟩,
⟨4163,0x3757b7ed9185e01d40e9070832015209303c81640ae038,36,0x14ee311c5b788bc100a22344488632206421947ca0e961d2a299c568030510923d6842c8f600d1a0cb43500a6414d629bc312083d174a318c5760a691ed83f1c3c4876d⟩,
⟨4164,0x36fdb2307c83a81d20a9,3,0x3f605d88bb5⟩,
⟨4163,0x6bdb58e2670bc03a81d20e106402a4126059,50,0x5510c1f1716230040e85920b1e22502d288651f283b1474a8a6715a00c144248f5a10b23d80346832a0eb61a7439d90430f1229b05368a6614d62e946318f6c1f8e30602bf857d0c482bb0534887210e0411043b0a6f10fc35987bd8a70⟩,
⟨4165,0x1af6d6385e012607903881a00b0037,11,0x1cec2c6875b0ef418a031a0a6c14da18905760a69⟩,
⟨4163,0x1ac70bc03a81d20c8054824c0c005a,22,0x7ec0bb017682194822904310e0411043b07c810fc1e4c6b30f7b14e029b8537883d0afa1f745760a69⟩,
⟨4166,0x36fdb2307883a81d20a9,3,0x3f605d80bb4⟩,
⟨4167,0x6c8c2f00ea03c81c40d406802c0124082037,9,0x101a0b1e21ec2d3877a0c5015fc4250634⟩,
⟨4168,0x1babda86c8c4580e905c024c0f2075,13,0xa7a16de311c40288bc102822344488a6414d6318c5760a69⟩,
⟨4167,0x37afb7ed91e7401d40e9054824c0f206a0300168092011,45,0xb81103a2a882c788940b4a41207628e991d2a299c56803050e68307c192869c0f122300823852d04c040cc31a025910ca41186b38a6614d6394072e883d174a318c60c057f0afa1f743120aec14d23d687be0849⟩,
⟨4169,0x364409303c81680b2049,3,0x1cd834e06a0⟩,
⟨4170,0xdbf08741ec0ea07482f816e0a904981c00d4066,14,0x5510b8b1038210c7ca0ec514cc29ac5378a73174a318c5760a69⟩,
⟨4170,0xdd5edf82000f607503a416e0a9050026412607e03e01c00d4066,14,0x4cf8b3e12d43b4474a904a183e311c46008bc174a318c5760a69⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨4170,0x1bd7dbf6df73a00ea074838416e0a904981e40e806a02c00dc014008,24,0x10ea41285680fb90b1e225043e06380c6e105046185ad0b5c18a05378c631b64397441e857f0c482bb05348f5a⟩,
⟨4171,0x6f5f6fdb7d07482a41260790300168022004,49,0x7f51be8042400e82bb0ca817f40a8814e0ef40400086058d0e6c20503ad856810f64128824878b208e29b85390c631bcc381841e8c180afe15f43ee862415d829a47b0085901c8000c8108f67137a09f83478f6b208640ec72e902c⟩,
⟨2183,0xdbfe7402f00ea07482a412607903501800b4049,44,0x1da22cf860f8f941740311c56808c0108822f018286380c6818dc46183250b6416b440087360f7a221c43e087b1058204c3ba875a10ec3e0c4970a6f107a2e946318c180afe15f43ee862415d829a47ad084a⟩,
⟨4172,0x6df02f00ea07482a412607903a01a80b0037,14,0x40e0bb40b1e21082d686281ef229cc41e857f0c482bb05348848⟩,
⟨4171,0x1bd707482a41260790300168022004,30,0x4210bb02066201039b08140eb6413042410492096411c4438f7914e6189041e857d0fba2bb0534868f1ec021647b38f6b208640ec8160e5d⟩,
⟨4173,0x1b4ed9083c41d20a9,3,0x35205d80bb4⟩,
⟨4174,0xdbe05201d40e9054824c0d405a02c0124022007,15,0x19644000736021a04300a8015104c0219082688481ef629cc41e80e4⟩,
⟨4175,0xda8024c0e605a,6,0x40087361058204c3ba875a⟩,
⟨4176,0xdebed3b3a02210cf03a41700a0049819008c03700b0044010007,21,0x3c513fc1918076021414ee037c6a70b6f02122010400092e14c829985358a730c48318c5760a69⟩,
⟨4176,0x1bd7dd5ed3b3a00ea07483841700b704981c40b205702480dc022007,38,0x60f88c0154418d86ac0b8b0a643518333881620a03b147538e991d2c3a545338ad0060a0534190867c05cc29985358a6f18c63818728083d1eb403903c482590c482bb05348260⟩,
⟨4174,0x1bd7d6303e01d40e9054824c0f006002d0124022007,55,0x2a785958b331d4e0f1474a824014ce1bfc08f0ad0021603cc182814d0640198c39b105004c009644320789209a1e2c82708481f6e21c082788491132226c5370a6614de29cc53906241b4a381841e8ba518c615f460c07dd15d829a442c8f5a1ec03d9c7b580e4⟩,
⟨4176,0xcd108703f01b60cc03e41d20d805b82a4132093,19,0x358c5518a76133c267031f830012d8299c534033414c829985358624174a318c5760a69⟩,
⟨4177,0x6f5f3440f907503a415209303501800b405902b0124022007,41,0x1d7072604605870b1110881cd01cc0bb81acc0a8839b00f4064008e018290500f1229906318da51b6430602bf857d0fba18905760a6901c82ed86a10e991d4a35187640f3a1a8a2ec45378bb5⟩,
⟨4178,0x19a208c026012605801b8044014008,7,0x8e07dc83050afe18905760a69⟩,
⟨4179,0x7c83a81d20e0054824c0c005a,9,0x8760f7a41106b3078b125c29b85378a72⟩,
⟨4180,0xcd108703f01b60cc03e41d20e105b82a4132093,2,0x56e9050⟩,
⟨4171,0xdeb83a41520930300168022004,38,0x828832120a40c1482a10531e743b2074c8d421a8a35185d88bb5209c412c07200031eb4408442c8f600d1e3d9c7b59043183015f43ee827e137a29bc5760a691b643974816103b⟩,
⟨4174,0x37ae06803081400920410100064010007,7,0x4040a8813806480c706d90e06⟩,
⟨4177,0xbc03a81d20a904982000f207002d01600ac038,10,0x43290460e6c21d83ad887c0b5c1de8537883d⟩,
⟨4181,0x36fdb2307503a4152070,2,0x4329046⟩,
⟨4182,0x7c03a81d20a904981e00e006602d0158092045,14,0x4240859100021c07b386590eb43dac39b0a7020aa226c5378a73⟩,
⟨4183,0x36440ea073039012606602d0158092045,9,0x8590fe83d9c32c875a1ed61cd85380a6f⟩,
⟨4182,0x3a81d20a904981e00e006602d0158092045,10,0x40788440ffa2ee082b886817622ed85da9056⟩,
⟨4177,0xdeb83a81d20a904981680b00500248080022007,20,0x20ac414429c02590a88047808680f3021805400a8862418c62bb05348da51c0c397441e80e4⟩,
⟨4182,0x1b52d9183a81d20a903c01a80cc064,6,0x3fe8bb1176a226c4248801⟩,
⟨4184,0xd9183c81d40e905481e00e406a,3,0x41107db8876⟩,
⟨4185,0x1bd707503a415209303081680b2049,20,0x20ac20b0409905810b23d9c7b5873b1ad01e4c6b38d660e6c1a7c34d86a214d829b85368a6f⟩,
⟨4177,0xdeb83a415209302d0124022004,22,0x43b087e20aa35985380f6b04b23d9c8201021000a414482c825f14de369481d8246209618905760a69⟩,
⟨4186,0x6c8c2f00ea04001e40e406f03501a00b0038,6,0x80d0814105216b83bd084a⟩,
⟨4155,0x6f5c1d20a90498168022004,36,0xe761dac3a9105a0a68099c12c862e0b6a415482c087610fc1e4c6b30a7010b23dac346868f20a2412c7b60fc7207629b05370a6d14de18905760a691ca0397441e902c⟩,
⟨4171,0x1bd7d3602a01260680308164022004,22,0x69d87220afa047408280f20290038c25d800304b412988108f6504fc26f46d28dd9048c18905760a69⟩,
⟨4171,0x6f5f5380c8054024c0d006102d0164022004,13,0xd660f2629c039d869f0d363dac3468f67209629b05370a6d⟩,
⟨4177,0xdebe9b82000d805b82a012606802801240880380180060022007,30,0x5128b1107220e601828b2b1eb40f14252023b048010940a4011e021403cc0a680e4125c299053306241b4a376470302681836318c5760a69⟩,
⟨4177,0xdebe9b82000d805b82a012606802801240880380180060022004,11,0x5780898471031206200c6818c031c00148288da5⟩,
⟨4187,0x36fdb23d3703e41d40e90540104062011,6,0x4248d62206821941270259⟩,
⟨4188,0x6f5f6fdb2307503a41c20b7054024c0b205502480e0022004,22,0x7ec0d571a9a2194130105120b6319419006630d3a29bc3120c6315d829a441e8f691ed83f1c3c48f7b⟩,
⟨4189,0x36fdb2307c83c41d40e9,3,0x3f606ab8d4d⟩,
⟨4190,0x6eaf3a014007c83d01c20d805b829012607101b80c0030011,25,0x3ea118008ec6138398185c2c442f80f3b14ee3a6474b0a6715a00c147ad0a6414d615fc3120c1b18ca318c5760a69⟩,
⟨4191,0x1bd7dd5ec8c1f20ea07483941c20d805b82a012607201b8060022008,25,0x4552034052042b84a420bc35385b788161bb237cc41e857f1ad0416c7b48f6c1f8e18905760a6910ca417443b0a6f⟩,
⟨4192,0x1b52d9184a01d409303901a00cc03701800a4010004,11,0x64080d0005087204140a101480afe18905760a69⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨372,0x1bd7d3683a81d209302d0164022004,65,0x3eb1e7610502f50e990a64299c5680667060a40687ad1034094841804170fd820be05d0828826010ca417482d8c6510e00c84350073b20b821d843f07c80f2635a06b30f7b10e429c07b5868d1ece29b05370a6d14de37647280f690f1215fc2be8624183630603ee904b1ed83f1c81d902c107a318c5760a69⟩,
⟨372,0xdeb83a81d209302d0164022004,24,0x20a0520071800304b412988108f6502e815fc2be87dd209609f84de862415d829a46ec883d205840ec7b60fc7⟩,
⟨4171,0x2500ea04981a007003701800a4010004,15,0x21f880d0d6614e03dac7b3884a20420640002843908aa04140a10148⟩,
⟨4177,0x4a01d40c804981a007003701800a4022004,8,0x2042001434680e302bc412c7b60fc7⟩,
⟨4188,0xd3702a005000b,4,0x8e206340c6018e⟩,
⟨3426,0x37afb2307503a4126072035016009203801b809c022007,25,0x5ad10e011b46b107dd107e097c130066802a2053880d010a02122bb05348e061cba20f44250f7b109221d853780e4⟩,
⟨4192,0x1bd703401840b004902080c0022007,8,0x1e604780a8825f048c369470300e4⟩,
⟨4193,0x8801900a80500264126090,9,0x96a118c3a5873c892e15a6318c5760a69⟩,
⟨4194,0x1bd7da86bdb58e0f907503a41c20b7054026412605802480dc022007,23,0x1cec32c810c02a00544402826020be219456e905d14d829b4703083d10e421d843f0d6614e029bc0720334⟩,
⟨4195,0x6eaf6a1b230db03a41700b704981e40ee037,13,0xaa2183e2e2c460081d0b24163c44a0a6614d6318c5760a69⟩,
⟨3426,0x37ae0ea074824c0b403801b80c0022004,63,0x40039d82bb0bfa1d6c2b4077a0b5a418c43810621d8a408c5680c180f901f748300d6215a64148072000320b8212443b087e0f2635987bd887214e03dac7ad068d1ece40d025204a620a229b04970a6e14da09f84de8a6f0c48318c5760a691b6437646f30e5d107a09a0816103b1ed23db07e38174⟩,
⟨4177,0x36a1af6d6385e012607903401840b0038,13,0x77110021cec40a075b0b5c18b85360a6d0c482bb05348a70⟩,
⟨4194,0x1bd7d4e032015009303401840b005001c00c0022004,17,0xf2023c052007184a60d1a4180001904004fc26f46d28dd9048c18905760a69⟩,
⟨4196,0x6b1c2f00ea074824c0e006a03081680b0038,14,0x828884910e04174432887610fc1e4c6b30f7b14e029b8537883d⟩,
⟨3426,0x1bd707503a412605a01c00c0022004,20,0x1ed6419042c868d0d1e097c13390620fba15f46b10aec14d2397441e902c20763db07e38174⟩,
⟨3426,0xdeb83a81d209302d00c0022004,22,0x83000030d1a1f7482e04a60afa12ec2bf8d6204fc26f43120aec14d220f4816103b1ed23db07e38174⟩,
⟨372,0x6f5c1d40e90498168022004,58,0x8318ec50ef4408c4380ace20b6212460d905210ec30602be887e0f901f746b30f7b20c821c853800e41ed6000c3468f671eb4417081a0f6508e614e0127025a04aa094812c85441ac405d07b30f691ed83f1c497027e137a29bc3120c6315d829a46d90e5d107a09a0816103b⟩,
⟨372,0x37ae0e90498168022004,42,0x2818e020c17283fe8517087213940a10148207240e025d824e1f00057881b88760d1a3da443f0a701ed83dac5388f67202c35c06ac8d4f187e2fb85ea0174207640b0537862415d829a46ec883d⟩,
⟨3426,0x4a00d004101c00a4022005,4,0x2840100051824e⟩,
⟨4140,0x1bd7da8ec935edac7ce803e81dc0ec07482a41260580248118022005,23,0x21c08210bb6174030602be88670f901f74130025f1fd2381841e8f7b14e021d843f0a6f174a318c5760a69⟩,
⟨4192,0x6bdb58e0f804981c80b2049,9,0x73b0d401a744380a6c14da29bc7bd8a70⟩,
⟨4194,0x6f5f6a3b24d7b6b1f3a00fa07703b01d20a9049819c0920300138044010005,24,0x230016c20a014d0a6809804328bb620c040b023384690c48318c5760a691b4a3818728083d14e021d843f0a6f⟩,
⟨4197,0xdebebd81d60e9054824c0ca0590248044010005,47,0x26704b6030514f63a681900f480e7640f06c48c6b188e19f045e014d016e09804328bb620c01e245360a6d14c829985358e06107a29c0439087610fc3dac7b38d7014de3d686b68f691ed829c480b0ba518c62bb053480b2⟩,
⟨4197,0x6f5f5ec0eb07482a41260650248044010005,39,0x21c08210bb6174030602be88670f901f74130025f02a041940590e06107a35a46b50d6c1ef635245380d591a9e21d843f0f6b1ece35c05378d6d1ed23db05389016174a318c5760a69⟩,
⟨4140,0x37afb51d926bdb58f9d007d03b81d80e9054824c0ce0580248044010005,29,0x87020842ed85d00c180afa219c3e407dd04c0097c0a800b10e7619c48160a6c14da381841e8f7b14e021d843f0a6f174a318c5760a69⟩,
⟨4083,0x37ae0f907583a41900a904981640aa011,19,0x3fcc3e407dd0d362bb0534868d1ed829c44328bb614e021d843f0f6b1ece35c080b0a6f⟩,
⟨4198,0x4d80ec03b01c00dc04c016,3,0xaec2c0855e⟩,
⟨4083,0x6f5f5ec0eb07483201520930180044010005,58,0x6290f49184e307c74a88c014ce20a06328ace18300c1422707c80fba0c8433e076d0d3e1cec7f98865176c41803c4902c20c41ff4832868d14d829b441e8d691ad435b04390d4914e035646a78f8010ec21f87b58f671ae029bc7ad0d6d1ed23db05389016174a318c5760a69⟩,
⟨4141,0x3649af6d63e6882f00fa07703b01d20e60720324152093,37,0xc451e88319874b07c8205a311c3b887fd11781cec40a088d0eb6224481d063410ca21c05d50bab134029b05368624107a21c87bd8a701f0021d843f0a6f174a318c5760a69⟩,
⟨4083,0xdebebd81d60e9054824c022005,35,0x2ed88300867205809643fe8ff320ca0104346902d0c482bb05348e5d1ad235a86b60d4914e035646a78f8010ec21f87b58f671ae029bc7ad0d6d1ed23db05389016⟩,
⟨3426,0x25006802080a4022005,2,0x6b104bb⟩,
⟨4140,0x1af6d63e6883300b804982200b2049,10,0x39d832006420c144b6078914d829b45320a66⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨4154,0x1af6d63e6882900f907a03a41900ad05402901260670248044010005,31,0x1cec058867102a0054481608c604c03a5873c886514ee41746188a6c125c29b45320a6b107a09a043b087e1acc29c05378bd41792318c5760a69⟩,
⟨4154,0xdebebd81d20c805682a012606701c0044010005,47,0x29dc8308ad3159c0c143e4006720a24180438103a0d1a29905358db21c0c39741340f7b1eb412905e48c6316de3538402880910922f5081a0f691ed829c443b087e1acc29c07b58f67094c358841e8dd90c482bb05348a6f⟩,
⟨4194,0x36a1af6d63e7402f00e9064824c0ce038,27,0x1d4839d90510ee21f7481b063410e0219465c8cb714d829b43120aec14d220f47bd887610fc35985378b6f1a9c20144048a70⟩,
⟨4154,0x37afaf607482b415009303380e0022005,26,0x20903a0d1a418872e84a410922f5081a0f691ed829c443b087e1acc29c07b58f67094c358841e8dd90c482bb05348a6f⟩,
⟨4197,0x37afaf6d63e7401f00e905682a012606a03301240880380120044010006,34,0x6fe0e4001a8137c33f025e04ba18dc21905ad02a005382d38814206a4180438062415d829a47030e5d107a09a07bd850620343e0043b0a6f17a821f86b30a70⟩,
⟨4197,0x37afaf6074832015a0a804980e0022005,54,0x463102c1cfa3a6879e0c2e1b1231ac3c488bc02a002dc130086520ba30c483280b200821a344970c631c0c09a001008721eb41290053101a1f00356040e903a10922f5081a0f691ed829c443b087e1acc29bc5380f6b1ece12986b1083d1bb218905760a69⟩,
⟨4154,0x1bd7d7b03a415a0a804980e0022005,31,0x40d44380865197232dc832903a1cba09a07bd84a410922f5081a0f691ed829c443b087e1acc29c07b58f67094c358841e8dd90c482bb05348a6f⟩,
⟨4154,0xdebebd81d20ad054024c022005,51,0x75c4e58ea2023000ec020906110ca1a34567105d197234ec3ee88700afa0c142da840c0a7015fc18e103a10922f245ea0a6418c636941340f7b10ec21f853790341eb412907b48f6c14e235985380f6b1ece12986b1083d1bb218905760a69⟩,
⟨4197,0x19a2088032015009302480e4022005,24,0x13963a880eb9061022c2c44567025f007634ec3ee857d060a103029c057f063829903120c6315d829a41340041⟩,
⟨4199,0x668833811005e028012606102480c0022005,12,0x3ae272c08b003b14c809a002082460c482bb0534825f⟩,
⟨4187,0x1ac70bc03a81d20a804981a80c205a02480e0062011,17,0x106020c8416c12c862415d829a43c98a6e10ec21f85378f691ed829c46b30a70⟩,
⟨4196,0xcd104401900a8050026412606102480c0022005,10,0x8308ea220ce2c4401d804104d0318c5760a69⟩,
⟨4187,0x1bd707503a41900a804981840b4011,36,0x159241901828ffc00aa045801d905b04be09186318db21cba09a081a004120ca1a347ad04a41ed23db05388d6614e03dac7b384a61ac420f46ec862415d829a40ba0da5⟩,
⟨4199,0x19d008c03841820a101c00dc022005,6,0x1e2806b164e2b402128f5a⟩,
⟨4178,0x6bdb58f9a208c026012604901b8044014008,7,0x1cec190032120a40c145360a6d⟩,
⟨4200,0x1bd7d7b6b1c1d40e907082f816e0a8050026412605902480dc022008,27,0x2a8c6ac0b8b1e763f6074c905f18ca299c830078914cc21c843b087e1acc29c05378c1b06683b148118c6315d829a44970268⟩,
⟨4191,0x37ae0f907503a41c20b7054026412605802480dc022005,31,0x5400590260100a219482f8add20ba3818439084920683da47b60a7110ec21f86b30a701ed63d9c2530d62107a37643120aec14d229bc0208334⟩,
⟨4201,0xdeb83a41900af054024c0b4011,58,0x463096a1cf83a6482405ad20c621c082f90681d8a408c829106717c2306c60c057d0f901f7482d906500821a344970c631b4a36c872e8268009621c87bd879314dc3d68252084917dc40d07b48f6c14e221d843f0d6614e03dac7b384a61ac405d041e8dd90c482bb05348a6f⟩,
⟨4201,0x6f5c1d20af054024c0b4011,35,0x41882da903510e0219465c8cb720d221245f70e5d04d03dec3c98a6e10ec21f853784a420683da47b60a711acc29c07b58f67094c35880ba083d1bb218905760a69⟩,
⟨4149,0x6bdb58f9d00bc03a81d20c9054024c12006a,17,0x10620b6a40d44380865197232dc3120aec14d23dec424887610fc35985380a6f⟩,
⟨4149,0x37ae0e9054024c0b4011,66,0x62008bc118018dc31c077a20c621c082f8ec515c041a08309023183a306c8291067183015f43e407dd20ca010482d868d206a212461c8c3f206e41a481d0f5a206812907b488761ed821f83c98a711acc3dec4390a701ed63d9c253092e14dc29ac5378c631b4a36c872e8268009635880ba083d1bb218905760a69⟩,
⟨4154,0x6f5f58e0e9064024c0b4011,34,0x39d876b0ea4416842605340a6416d4133863404b221c08219055208821d87f9887e0f2635987bd8a7014d829b85368a6f0c482bb05348e501cba20f40ba1035⟩,
⟨4167,0x1bd7d9183e01d20c804981c80b4011,27,0x416829a105904c0096431710470b6a4154438087614de18905760a691ca0397441e90350d1e35c07b008591ece3dac81d0f7b⟩,
⟨4167,0xdebec8c1f00e9064024c0b4011,26,0x82c85ad110e16d44249056209e21f043d882c1026411c3120aec14d2397441e90350d1e3d8042508591ae03d9c7b5903a⟩,
⟨4178,0xd91024c0e605a,3,0x1cd83ba875a⟩,
⟨4187,0x37afb22074832012607902d0154070011,31,0x41288260c180afa1e2c3ee862e0b5c1d6c8248a6e14e418905760a691cba20f402590351ae03d8042c8f6700821a3c7b5903a02e821d88290a6f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨4191,0x1bd7dbe6c881d20c804981680aa011,47,0x1a004000534014c1050014811b00a80c1419007890f1605340a8003d04c00964432104d109029b85330a7314e418906318aec14d236947030e50107a09a081a8d7010b201047ac0f5a1ec03d9c04100b102e81a3c7b5903a⟩,
⟨4187,0xdeb83e01d20c804981680aa011,10,0x82d85b510e0417c537862415d829a48291047⟩,
⟨4191,0x23108003d01d20be05e02a4140093,10,0x5b20b3e14f63b585320a6b174a318c5760a69⟩,
⟨4194,0x1b7ed3608c01d20e4054824c0e0064,8,0x1768210c6a3880414de29cc6b80859⟩,
⟨4170,0x37afb7d07c03a419009303c81800b4011,59,0xe600348b1b0f60310c6a610621e90417c60f8c47118022f031c08c310282234448877a209416348198ace183015f43c587dd14dc29c86318dbf1cba20f402590351ae0216402088760e6c416c182806720921a3c3120aec14d236c80ba0f5a1ec03d9c7b5903a10ea29bc8291047⟩,
⟨4197,0x37ae07903401840b00570248104022008,7,0x19f83bd01510c5c097c7030e5d⟩,
⟨4170,0xdeb83e01d20c804981e40b4011,27,0x21908269033109015f482507dd20ca4124539862415d829a472e883d206a35c042c8f6700821a3c7b5903a02e81cd882d9047⟩,
⟨4197,0x369db210a401a00b00570280124010005,5,0x8000ce202c80a88150⟩,
⟨4167,0x6f5c1f00e9064024c0b4011,59,0x27f859583c51d4e08501200e950226046c533805b159c3060182814d0f161f74190867c20b21e24832826004b22190826884810e0412839b105b20a4411c5370a6614de29cc53906241b4a381841e8268174a40d46318aec14d235c042c80410d1e05d07ac0f5a1ec03d9c7b5903a⟩,
⟨4170,0x6f5f3440f907503a415209302d01640ae049,17,0x105418300c1482987dd064241645760a691d2a3cdc6a10ec61a862ed45d88a6f⟩,
⟨4170,0x6f5c1d20c804981680ae011,30,0x3fa0671016405440a8104a04c0210c43b077514de381841e8d7010b2010434781741eb43d807b38f6b20742ed45db0bb714e62ec48239035⟩,
⟨4187,0x3a81d20a904981e00d405a02b012408a005,8,0x1058416082b0736016402c4537884a⟩,
⟨4187,0x6f5c1d20c804981680b0011,37,0x10541830414c3ee825f060a0540033862415d829a46d90e06107a01047ad0f601d2a3cdc6a10ec61a862ed45d88a6f20b6412844f104710b235c07b3868f1ed640e881a8174⟩,
⟨4154,0x37ae0e9064024c0b4011,36,0x20ac20b040990580e6c0c8018290541830414c3ee905920b641287630f371d2a350c6a10bb1176a2278823884a1eb421647b00d700d1e3d9c7b5903a14de2bb05349035⟩,
⟨4167,0x5e01d40e906482a412607603501680ac019,12,0x200421c039b1052206021204250a6f107a2eac5d60a73⟩,
⟨4170,0xea073039012606b,9,0xf6b14e03d9c40d087610b2209c4278a6f⟩,
⟨4167,0xdeb83a81d209302d0164032011,27,0x1d483ee88700e6c0ba443e104705cc01743120aec14d236c872e8174175621205d60a73206021288250ba8175240d481d0a6f⟩,
⟨4167,0x6f5c1d40e904981680b2011,26,0x7ad0f60060a3d9c8238f6b14e040c0425104a12d83a546a10a6414cc29bc5d28c6315d829a44d00ba9175040e881a8789⟩,
⟨372,0x37ae0eb074824c0b4011,6,0x3c98ff3202c29b80ba1035⟩,
⟨372,0x1bd7074824c0b4011,32,0xee61fd039b077a10281d6c31a0628108621c043b1052206021204251047209405d05d60ba817522ea85d5903a206a29bc539862415d829a472e883d⟩,
⟨4083,0xbc03a81d20c9054824c0b4058,27,0x1dcc3fa07360ef420503ad86340c50210c438087620a440c0424084a20942eb05d40ba917542eac5378a730c482bb0534883d⟩,
⟨4149,0xbc03a81cc0e404981e40ee07203501600ae049,12,0xc5c1f742d3857d0fe816343b985b514de18905760a69⟩,
⟨4154,0x6eac4620f907503a415209304882040e205a,18,0x82f8c1f1b12311c5208c18118022f082987dd0c6c18d431688c30c48318c5760a69⟩,
⟨4167,0x23107502f415c093,7,0x26dc5e48c39137a318c5760a69⟩,
⟨4187,0x3757b2213388c44381b60b003e41d40e9054824c10007702d01600ae010,40,0x75810103c588bc043c29042128d89167c29d88238b7d16b8307c81f0c6c1180163860c057d14dc29905358a72174a127c11a0f581eb43d807b28f671ed629c02658c6315d829a47688770⟩,
⟨4149,0x1bd7d9103a81d20e607202a412607703501680b0057,51,0xc14073896a000605f47f4815114821a5c69d87dd20b640e84218bb610e040d433f027e137a381871b883d174a318c5760a6910ec1a3c7f98e5d204208d07ac0f5a1ec03d9c7b58a7002e8351c74a8d421d8c350c43a88481a9029cc5379052⟩,
⟨4154,0xcd106602900b8050024c0d005802b8140092007,6,0x182896a01ce05f40a8810c⟩,
⟨4187,0xcd105201d40e607202e014009303901a80d005802b814009200a,14,0x182896a008805f40a800b20fe819c47f4800520743a546a10a6f⟩,
⟨4200,0x4600b004901c006402c005,3,0x49c022007f⟩,
⟨4179,0x37afb4fd91087036c19e07c83a81d20a9050024c0ec06a02d01600ae051,42,0x1e1030d0f7404e016580e70218000c83402d0060a41502bf8c180afa414c3ee869710862ed813f09bd14cc18906318aec14d236c843b105214de1a3c7f98e5d20423d687b00f671ed629c074a8f37⟩,
⟨4149,0x1bd7d9103a81d20e607202a414009303501680b0057,46,0x82f8c1f1830311c46007dd117818e031708c3111a22443bd05ad0b6a21c0829905b0c48381841e8ba518c62bb0534868f1fe639748108f5a1ec03d9c7b58a701a84351c7540ec61a8621d44240d4814e629bc8291035⟩,
⟨4149,0xdebec881d40e9073039015209303501680b0057,32,0x1ce04e0168031c0afa000c1828d3b015e28e85208425206a09f84de862418c62bb05348db20d1e3fcc72e902104683d607ad0f601ece3dac5380174⟩,
⟨4179,0x33a0118050824c0b005502480e002000a,17,0xf700060c1415400af14740878212827e137a18906318aec14d208d07ac0f5a⟩,
⟨4180,0x12504600b005502480e0032007,8,0xafa1f7407d8ffc024e039c1520624⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨4201,0x3300a90500264126091,6,0x4c6096a174a318c5760a69⟩,
⟨4202,0xdebec8833c19807482a412605a02c0154092038,38,0x4ff8b33141a1bfc3c583c50cd8054018982cc013602c483400440142001482a030520d2414c5370a6614e418905760a691b64381841e902104683d607ad0f601ece3dac5380174⟩,
⟨4149,0x6f5f6440ea07483981c80a904981a80b4058,26,0x8348a3a060a0c708350736206a3aa074a8d431a8429bc3120aec14d21a3c7f98e5d04683d607ad0f601ece3dac5380174⟩,
⟨4202,0xd6305c01f00f007503901520a604982440e406a0340198092039,46,0x6218b7119a2319862389730d9e22f075e0f440dc0204042f8e981d2c20107e59069109034ec3ee898c1474205c44c88700afa0c142da85380afe0c705378a730c482e947ad0f60093e3d947b38f6b0996318c5760a69⟩,
⟨4203,0xd3606d81ec0b80560298126036,11,0x172427a0be309ca3f202bc857c0aea29985358f65⟩,
⟨4204,0xb801c40d0065030812408202d,5,0x53209fe13b43168697⟩,
⟨4204,0x1bd707c03c01d409303901a80d0065030812407002d,10,0x2d4062e107c41b0539862415d829a47280e5d⟩,
⟨4205,0x6c8846017807c03a81d20e4054824c0d406603201680b0037,21,0x7360eb640cc3140870109041884000a730c482bb0534883d10ec41485378f670d1e3dac5380ff3⟩,
⟨4206,0x5e00f20650308124082038,2,0x2d4062e⟩,
⟨4207,0x4d816c05702380ec070037,5,0x2c205ca19f82c0855e⟩,
⟨4208,0xdeb82d812606802c014009204601d80e006e00a,12,0x57803a007280031fd2054413f09bd1bcc38182c0855e⟩,
⟨4208,0x6f5f6440b604981a00ca05a02c014009203801b80b8058024,24,0x603a80410150052819643ac873620de41c02af04d00a1e09f84de862415d829a46f30e0620423d9c7b58a70⟩,
⟨4208,0x6f5f757b220ce03841780a004981c40d006503081680b004901c00dc058024,25,0xb1b14ea22f01cc0810073e3f2c28e051e20e016883f98a641be639407ad0f601ece3dac53806970c5a18905760a69⟩,
⟨4209,0x2290db03d81d40b805b82b014c093,10,0x4da8c1d17c22a884de8a6614d6318c5760a69⟩,
⟨4204,0x6f5f6440ea074839015209904981a80b4058,55,0x41c040b889920d841b869d87dd183041c4836906b16c611145b689731d783a887628e9a1d303a5874a9069131828e85398624174a127c7b284cb18c62bb05348d5820d42ed45da0b8b105c40d411a0f581eb43d807b381740d1e3dac7f98e5d20a429c041e8e50⟩,
⟨4205,0x334411804c024c0b004901c00dc04000a,10,0x7380031f72028413f09bd0c482bb05348305⟩,
⟨4208,0xce806d81ec0b8053024c042019,13,0xb2b154430603ee83c506260c345330a6b0c48318c5760a69⟩,
⟨4210,0x1b2208c026012605a02c0124070020,19,0x3f009c073601ce415000180a104fc26f43120aec14d240841828f5a1ec03d9c7b58a70⟩,
⟨4149,0x37afb2207503a41c80a904981a80b4058,59,0x34ac59f03c214ea2cac7688eab1d4430605888ec51d923b183c587dd078a0e608380313061a0c202129072060a41b08350bb51ab02ed05c5882e206a29b85320a6614e418906d90e50107a2e94829068f1fe6397424f82341eb03d687b001741eca3d9c7b58a700996318c5760a69⟩,
⟨4202,0x6c8836e11807a02a414809304881680b0049,24,0x20e40c2018e030520d20e6031e8b111d3229dc7648ec614c829ac3120ba518c62bb05348f5a1ec03d9c7b58a70⟩,
⟨4204,0x6c8836c11807a03981700b0053029013009302d0160092038,33,0xfb0167c3b4c79885a114f029d860c057d16221e2c3ee839820e00c4c184042520e40c145370a6d14c829ac539062418c62bb05348f5a1ec03d9c7b58a70⟩,
⟨4211,0x69b01ca0a90530264126091,14,0x75e0e98093641a44c60a3a174a3d8024f8f650996318c5760a69⟩,
⟨4202,0xd9104601e80e5054829814809304881680b0049,19,0xc70836030520e618905d28f5a1ec0127c7b28f671ed629c02658c6315d829a46a5906a⟩,
⟨4204,0x6b182e00f807a03c01d40b8058029c14809304882200e406a0340190092039,41,0x96714ae286c37f89b80e1c3a3453b853410003a6074b0e950d2e212069d87dd12d428e841f08700afa0c142da85b60a7015fc18e09bd14c829ac5378a730c48318c5760a691eb43d807b38f6b⟩,
⟨4211,0x67401e80ea05c02c014e0a404c824c122088,21,0x9ec12c0259850d89b817922c447468a771cfe3a6074b0e9512d428e84de8a6414d6318c5760a69⟩,
⟨4149,0x1bd7d9103a81d20a904981a80b4058,61,0xd2b14ea2a7859f0ed31d463a9c2cd8a7814ec30602be8b110f161f741e2839806260c34184042520e40c14839906c133c41a85d80bb11a9c2dbc40b1035093e08d07ac0f5a1ec03d943478f671ed641485380a6e14c829985358a720c4836c8728083d02e8132c5d28c6315d829a47f98e5d⟩,
⟨4202,0x33a01c00cf04601d40dd06c02f01700b00538280130093030016009200a,18,0x69583c206182cf8186859b20da30602be87dd14cc318c18e03051eb418905760a69⟩,
⟨4202,0x6f5f7579d00e006783380f807803a81b00bc05c02c014e0a004e826012606a034016009200a,31,0x20f831605ae0d2e1ca858d82b1209c34ec07b80e70afa000c83680a1062641a83d80a7504fc26f45320a731b64397418e03051eb418905760a69⟩,
⟨4202,0x37afbabce8070033c19c07c03c01d40d805e02e01600a7050026012606a034016009200a,16,0x603dc05082a206100e60835027e137a36c818e03051eb418905760a69⟩,
⟨4204,0x6c8f58e17807503a415209303501680b0038,12,0x20a2212482c087610fc410c537883d1fe61e4c6b30a6e⟩,
⟨4212,0x37afb4fce803e01e00ea04c024c0d4068030816009200a,25,0x89b108616b834b872a0562413869d80f701ce15f4001906d01420c4c13f09bd1b64397418e03051eb418905760a69⟩,
⟨4202,0x6f5f3a00ea07483941600a9053828013009303501680b0049,43,0x41a85628ed31d463c187538a7814f629d85888398061041b42be87dd20e840847b38f6b20d80c701828f5a14d829b45320a6b0c4836c841e8ba518c62bb05348ff31cba3de86b3903516de35385d88bb0⟩,
⟨4213,0x6c8f3a217807c03a81d20a904981a80b4058,9,0x106c1ed616d47b38fb61ec018905760a69⟩,
⟨4214,0xce809282300a10488160032010,13,0x2cd050415f41510d3b04400878520842518c63d6818e0624⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨4202,0xdeb83a81d20e5054826012609103501680b0049,51,0x26141c9849b13fc41a883b0a4614cc05d02658b2b078a0c3460c0ea714ec3af053c8ea314f02c441cc030820da15f43ee907417603de841e90211ece3dac836031c1b640c143120f5a20ea2ec481a8e5d14c835385d28c6315d829a45b78a6b⟩,
⟨4202,0x6f5c1d40e907282a413009303501680b0049,9,0x23420d43d607ad1075176239740ba1035⟩,
⟨4215,0xcd1046013009302c012403e00a,13,0x13801f4039c00180a1061a09f84de831c060a18905760a69⟩,
⟨4174,0x37af9a204c024c0d0058028012404000a,15,0x1f7482700e70afa000c83680a104fc26f46d9031c060a18905760a69⟩,
⟨4216,0xa401a00b00500278124032007,3,0x54408580e7⟩,
⟨4216,0x14804981a00b004f026812403200a,6,0xa800b00088001483c0690⟩,
⟨4217,0x1a6c06082fc15809f,6,0x2e485dc17762cb45948f65⟩,
⟨4216,0xdebeb1b3a00ea07483901700a6050027413009304882340b0049,33,0x106d20d641c06ac0ec71a863aa475409fe20f2283437f90780d9e27844f10a6614de318c703083d06380c143120aec14d20f1483b90211ece3dac7ad0db2⟩,
⟨4218,0xdebed3f3a021d07c03a81d20e40548298130093035016009200a,20,0x20da15f483807dd1ab041d06a10f941d8a29bc6d9083d174a318c18e03051eb418905760a69⟩,
⟨4212,0x37afb23ce803e01d40e9054826012606a02c012404000a,26,0x44d90460b5c1ca883a02b11a761f7407b857d0006413883680a104fc26f46d90e5d107a3de818e03051eb418905760a69⟩,
⟨4216,0x37afb4fd6367401f00ea07483901520a6050027413009304881a80b0049,13,0x9cb20f03a8483d0a64174a40847b38f6b1622318c5760a69⟩,
⟨4212,0xdebe7401f00ea07482a413009303501680b0049,30,0x443889b1fb02e0460c10780fba0e60189830820e83de8835107604683d600ba0db220423d9c7b5906c06380c147ad062415d829a481a8e5d⟩,
⟨4216,0xd9183e41e40ea074839015206a,7,0x1ff4416081320b02ed444f084a⟩,
⟨4202,0x37ae0ea07482a413009303501680b0049,7,0x41d083a907820d429bc72e9035⟩,
⟨4212,0x1b2307c03c81d40e905481e00d4066,5,0x81320ac21c04250f7b⟩,
⟨4212,0x6c8c4521b60bc03e01d40e907382c015209304401a80b0049,24,0x10f81de880d062e20dc16d483a07dd183041c45b189731ab02e2c4170a6f0c4820f45d28c6315d829a44250ebc⟩,
⟨4218,0xce803a81d20e50548264126091,14,0x83989731a9c2dbc5d28a4618c62bb0534898c1d783a608348a3a⟩,
⟨4212,0xd91e7402f00ea07482a41320930350160092010,18,0x83a0d4220f041e87628e981d2a41a44c60a3a148c08d07ac0f5a14de318c5760a69⟩,
⟨4216,0x6c8c1f20f207503a415206a,2,0x83c0bb1⟩,
⟨4219,0x36a5b2307903a81cc0e4,5,0x7fd1058204c43b0fd8⟩,
⟨4202,0x1bd707503a415209303501680b0049,8,0x20e841a80ba107520f029bc81a8e5d⟩,
⟨4149,0xdeb83a81d20a904981a80b4058,15,0x16d482c106c10fc3dac347906a1acc40d4537862415d829a47f98e5d⟩,
⟨4083,0x6f5c1d40e9054824c0b4058,20,0xd4a21c082a90441ef6410c5380f6b0d1a3d9c43b0859109e40d47f98a6f1ca039747b60fc7⟩,
⟨4149,0x3a81d20a904981ac0b4059,18,0x830068d208840c05380f6b0f263e007b3880710ec2164407884f14dc29bc7b60fc7⟩,
⟨4202,0xd9185e01d40e9054824c12207203001680b2049,39,0x418c76286321d2a2014533907a14820c1439a03250d404154424905810ec18905d28c630f1235986b3869d20f03dec2be8c180fba2bb05348f5a1ec03d9c7b590432060212881a8a6f⟩,
⟨2183,0xdebec8c1d40e9054824c0b4049,22,0x443884920ac413c416081320d408d07ac0f5a1ec03d9c7b5904320b239740ba1030109440d47f98a6f⟩,
⟨2183,0x6f5f6460ea07482a412605a,20,0xe761dac3a91058208621f87b5868f110e1e4c8180d6614d829b85368a6f1cba212881a8ff3⟩,
⟨4149,0xd9103a81d20c9054824c0b4059,30,0x39b032a065a0c144b608701d2a21206a10bac17502ea45d589a014c829985378a73174a318c5760a690f1240d48290f5a1ec03d9c7b58a70⟩,
⟨4163,0x33a00ea074836016e0a90500264126091,19,0x2d8c83889731ab02e2c75e0d421d8a3a6074a8a6720f426305378ba5148c318c5760a69⟩,
⟨2183,0x37ae0ea07482a412605a,28,0xe6c0c8019083052086290460c078b0fba4164347903504683d607ad0f601ece3dac53808870f123fcc5370a7218c62bb05348174⟩,
⟨4083,0x364409302d0164092019,3,0x1cd81900321⟩,
⟨4149,0xdebe9b33a021d07503a41c80c905c02a012607803900dc032014,27,0xc07b00970a8641c040b8cb41ab02e2c4170d42196a3b1413f09bd14de29cc6d90dd9063818905760a691eca216481084a6⟩,
⟨4185,0xd3604a01d40e9073832415009303c01c806e019,22,0x7300032096025c2a18817196632d0417027e137a29bc539883d063818905760a691eca216481084a6⟩,
⟨150,0x1bd7d3667401d40e907203841b00c905b82a012607803900dc032014,31,0x3988258003012c150c4218cb618ca21c04240d481e6e40d413f09bd14e620f418e06241eca216481084a61836318c5760a6910ec29bc82c8dd9⟩,
⟨4149,0x6f5f4d99d007503a41c20c905b82a012607202c815406e019,26,0x73104b0006025c2a1883e196232c804b032a055e09f84de8a6f14e6376441e8789063818905760a691eca216481084a6⟩,
⟨4202,0x37afa6c07c03a81d20c9054024c0f007603900dc032016,22,0x18a854320cc20a822a8cb110383520424087014de29cc6f3031c0c482bb05348f6510b2129882c8dd9⟩,
⟨150,0x1bd7d9169b33a00ea074838416e09302d016406e019,35,0x5082a181630554210c6a40096196c32c88351059065a0b983b68736206a1a3c7f988761ed641485380a6f14e6376441e8789063818905760a691eca21642530887⟩,
⟨4083,0x1bd7d3602dc12607303400dc052019,21,0x5410576052008280e601f6000c04c856710f821ec13f09bd18c637646f3031c0c482bb05349021⟩,
⟨4149,0xda86c8c2500ea04981c40d003701800a4032008,6,0x8258035063818905760a69⟩,
⟨4185,0x930148064014009,5,0x301cc010c13f09bd⟩,
⟨4083,0x37afb23d3603a81d20b7054024c06e019,22,0x81a8543107e41747db8318109221d87f985a214de18906318aec14d2376441e8f6510b241642531021⟩,
⟨4202,0xdeb824c0d0030014808003200a,16,0x1fe000c09280a3055405080a4027e137a36c86ec831c0c482bb05349059⟩,
⟨4204,0x1b50d9183a81d20c904981e00d405a,3,0x3edc65c904f⟩,
⟨4083,0x37afb23d3603a81d20b704981680b2019,32,0x196c226c422084920d8150c835068f1ed61cec194832c06240cc019207dd0afa3fcc3c98d6614d829b8536862415d829a441e8f6510b240842530887⟩,
⟨4212,0x364409303081680b2019,3,0x1cd8194832c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨150,0x37afa6cce803a81d20b704981680b2019,10,0x4b057d0f161f7483a0ff314dc29c85760a69⟩,
⟨150,0x1bd7d3667401d40e904981680b2019,33,0xcb611362110424906c0d1e3dac39d87930a863598835107406520cb0189033006481f7460c0096094c408442c8f6514d829b8536862415d829a441e8887⟩,
⟨4083,0x35edac704981840b2019,5,0x73b06520cb05360a6d⟩,
⟨4213,0x69b41d40e904981640aa019,19,0x41284248cb4196432e4438068d06540c807b60fc71ef621d843f0d6614e03dac7b38a6f⟩,
⟨4213,0x69b41d40e904981680b2019,25,0x104a109232d06590cb910e01a3419683210e7641d443b087e0f2635987bd8a701ed63d9c5360a6e14da29bc7b60fc7⟩,
⟨150,0x6f5c1d40e904981680b2019,3,0x2587b01075⟩,
⟨4213,0xdebed4b6a1ac70fc03e41d40e9072036017009303880c005200a,24,0x9040100028810102a03a045e04260284403421c8d58100a41ec5378c631bb220f425d862415d829a45380872⟩,
⟨4220,0x37ae24a04001c40d006702c80c0052005,13,0x7221a761f7429a057d08d2109c7eb00a31bb2394025d8624⟩,
⟨4221,0xdebea6f3a022907a03a817c0b0057829013209304881d80e20680338118012007,14,0x50806fd140e1c38431844e01d041cc0be8fc715a6318c5760a69⟩,
⟨4222,0x6f5f58fa6ccd103a81d209303c01680b2057,65,0x68f20fa03a40a40106000641f031a88bc137019043230c4714ee40686a70b6f102c41d42a1883f20ba41b0438027e137a29905358dd9107a3a5474b0e981e763a645338789147008d07ac017415a60c1404b0c631eca3d80810884a09761298443862415d829a43b6867c109221d83ba8a6f10b221c87bd8a70⟩,
⟨4222,0x37afac7d3666881d40e904981680b2057,44,0x167c311c60f8a4d1178230041f86370c70230c60c10320b541f74824076b20fc21c85380e5d107a3b5474c8a670f1228e011a0f5802e82b4c182809618c612ec25308870c482bb0534884910ec1dd45378859⟩,
⟨4223,0x3647a9a10e83c81e20ea07481a80b2057,7,0x1a807db868f20ba32d443b0775⟩,
⟨4224,0xdd5ed4364622c0bc03a417009303c81c40ae038,6,0x81910480c482bb0534883d⟩,
⟨4223,0x37afb23d3666881d40e904981680b2057,46,0x825857d01d21f74001869f01581a3c83610800a8620fc83f8d6704fc26f46ec8e5d107a3a5474c8a670f1228e011a0f5802e82b4c182809618c63d9481084bb094c221c3120aec14d2212443b077514de21647b5907e⟩,
⟨4224,0x4a01d409303881a00b205702480c005200a,13,0x104b0afa03a43ee80030d3e02b013f09bd097618905760a69⟩,
⟨4225,0xdeb88240ec06a034010406e030014809802c00a,10,0x28f02bb030010dc21e9066084c37646f304bb⟩,
⟨4225,0x1bd7dd5e9b33440ea074824c0f007103001680b2057,66,0x63f0cd112f81f3864d8c661a8422f040b04330fea00142318455020a42047100e2114a415f417c078b0fba29b05370a6f14e43a5476c0e961dcc3a6078a8e9714ce1e2451c0ad318c6216425d87750e9e1db4173107f131a1a3c84005430c482bb05348f65094c221c810883d1bb23dac83f02341eb005d01828096⟩,
⟨4226,0x1bd7dd5e9b334426711608841d20b805402801260910400184060005,32,0x16de2d8453b89e111220e4c1cc0294073e14bc287804208ca114823181421fac028c5320a6b18c637646f9883d1d4412ec253062415d829a42be8c18⟩,
⟨4227,0x37afbabd3666884ce22c11083a41700a8050024c12208003b0184060016,22,0x28f04d0057610dc21e9066084c041400190820afa09f84de8dd91bcc20f481084bb094c18905760a69⟩,
⟨4228,0x37ae26603b01a007003701800a402c007,7,0x10f421302bd020a16886ec8de6⟩,
⟨4229,0x1babd3606782800e1050024c10006f01800a404a020,18,0x59c8a9e11800f142e683d209a0148830283ee086e10fc5330f60097618905760a69⟩,
⟨4225,0xdebeeaf4d99a207503a412607803881680b2057,60,0xdc422f03678b1b162a29d41cc019e2016010801f050f000a117407404260284421429a0532083a1c883bf0d3b210618b48408a641b7e37646f98e50107a3a647538e951d443a585338789147008d07ac017415a60c1404b0c63204212ec253076d05cc41f82a1862415d829a44438f65⟩,
⟨4225,0x6f5f4d99a207503a412607803881680b2057,25,0xd48196832c8424089910ea42045378a7310b21dd434790800a8618905760a691eca12984439021107a37647b5907e⟩,
⟨4224,0x37afa6ccd103a81d209303881680b2057,70,0x4be0c9b18fe35086688b6f0f9c29dc6330c47117821d44240800084e29482be888d112211103c587dd0c6440c83b59081131a1a3c840054314dc29905358a6f14e629c86ec8e5d107a3a5476c0e961dcc3a6078a8e9714ce1e2451c02341eb005d05698305012c318c7b28859204212ec25308870c482bb053487750eda3dac83f107f⟩,
⟨4225,0x1babda708742f00ea07483901700b704981e40ae038,20,0x118018e060f85aa154420506ac0b8b100835085330a6b14de29cc3120c6315d829a441e8ec5⟩,
⟨4225,0xdd5ec8b53417807503a413209304881e40e006a02d01640ae038,46,0x4b38a10137019044720a7712f835385b78c871a9642044218a52183032d44c6878b0fba1a3c3b59049125c29b853689bd14c829ac53906241d2c3b7474a8e8d1dcc3a60533878914702b4c6318aec14d221d83ba8a6f⟩,
⟨4230,0x37afa6c03b01a00ce04101b80b8052016,9,0x437084c134025a906608aa37646f304bb⟩,
⟨4231,0x43a0ea074839419209303c01c80e006a,5,0x83e196432d45378a73⟩,
⟨4232,0x6f5f535a6c11088741d40e907282e012607803801640ae029,32,0x1a9a21c04218848100042182be87dd0d3e1a3c843852c137029dc6a70b6f102c26f45320a6b14e618906318aec14d220f442c876d05cc21d83ba8a6f⟩,
⟨4233,0xd916a6846022911088741e20ea074839017009304881680b2057,31,0x33f053b8b6a17aa2f245fa907114b2319060c078b0fba1a7c3478d57196a29345360a6e14c829ac5390c6315d829a47628f2e171635606a10a6f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨4225,0x37afbabd3666881d40e904981680b2057,72,0x8a4109826804b50ba817e031c88c00c0a141881f0aa220e230602be87dd0d3e22f03478439201a32d0400083e108642246ac0b8b105c3508844108114cc29ac5398dd91cba39c441e8e961d303a687628e951e763a645338789147008d07ac017415a60c1404b0c6310b212ec25308870c482bb0534876d0ed421d83ba8a6f1ed641f883f9080⟩,
⟨4222,0x1bd7d3666881d40e904981680b2057,33,0x104921101a3c8448cb510c821d4840908020fe3dac83f077514de29cc74a8e961d303a685338789147008d07ac017415a60c1404b0c6315d829a42530887⟩,
⟨4223,0x3e017808003f01e20ec07502c015e09304881e40d005a02c8158092038,20,0x118016485f785b217f218dc4468a590afa22f039a07dd1ace3598351069c209218905760a69⟩,
⟨4224,0x1ac70bc03f01d409303c81a80d006402d01640ac038,21,0x57d0fba163c3a9102e20341cec31b887e0f2622f06b3087214e029b05370a6d0c482bb0534884a⟩,
⟨4223,0x6a6843a1f00bc04001f80f107603a81d20b0057824c12207902d01640ac038,5,0x68f20fe32d4537883d⟩,
⟨4223,0x22110e87c02f00ea074839417009304881e40e006a02d01640ac038,38,0x2be87dd0b1e40b83a908000c6e1cd842188bc107e21d843a904f10c8211083f8f6b210026e03208647188e29dc6a60d4e16de20584de8a6414d629bc539862418c62bb0534883d⟩,
⟨4224,0x37afb2210e83a81d209303c81c00d406602d01640ac029,25,0x43910000a344218c180afa32d43ee868f0ea41d4c15788761ed6412439b105214e029bc539862418c62bb0534883d⟩,
⟨4225,0xd91ea6843a17807b03a81d20b8053024c0f207203801a80cc038,28,0xc7023002d90c1f20c62a8860c057d0fba41b83478814196a212480d083f10ec29985358a6f0c48318c5760a69107a3b144250d67⟩,
⟨4232,0xdd586d81ec0b8053024c102079,13,0xaa2183e306046007dd0c7018b85330a6b0c48318c5760a69⟩,
⟨4233,0x36460ea03c81d40d4066,4,0x2034205043d884a⟩,
⟨4223,0x37afa6ccd103a81d209303c81c00b4059,58,0x5fa8a5918c8217c3e404320ea4198c39d8f6b08722934840901a107e21f02d9108921101e4c6b38d66210035605c5882e1a8441fc5360a6e14da29bc72e883d1d2c3b1474a8f2e1d30299c3c48a3804683d600ba0ad3060a0258631884a10b212ec25308870c482bb0534907e⟩,
⟨4224,0xd9183c81d40e903c01c80e006a,4,0x20ba3edc41f8876⟩,
⟨4225,0xd9183a81d209303c01c00d405a,10,0x83d8d4d1aae226c4220849209e4200537884a⟩,
⟨4234,0x43a0f907903c41d40e9,3,0x35086ab8d4d⟩,
⟨4235,0x22110e87c02000f107503a41cc0d005c02dc160093,25,0xd0815442e185f789b80c8c2fe453b8d4c1a9c2dbc6a10a6d137a29905330a6b0c48318c5760a691d8a3cc48450a6f⟩,
⟨4235,0x37afa6ccd103c41d40e904981c00b4059,52,0x86410e442f880417ea352c845884810e0422852c8c6418301e2c3ee869b0d1e32d45268a6e14de29cc539083d1d2a3a587970e9814ce1e2451c02341eb005d05698305012c318c5760a69094c221c8290f6b14e0198c3a98736210241fc42c907e⟩,
⟨4236,0x37afbabda76a6b4d81f807c83a41ce0b804981640aa029,28,0x96a10982af04630afa0a503ee85e90d3622f021c868f201a201065a0d581a9629cc6318dd9107a1e2425d862415d829a41578753⟩,
⟨4223,0x1bd7d3666881d40e904981c00b4059,71,0x28304d503c501fa000c05510860afa22503ee852c185c1a6c4dc06460c8e30e4588868f14ee421c6a70b6f1038350884608751086219041f108b10ec3dac39b105214e0420483f827e137a29905330a6b14de29cc6ec883d1d2a3a5879d8e9914ce1e2451c02341eb005d05698305012c318c7b00859204212ec25308870c482bb0534907e⟩,
⟨4235,0x2500ea04981c40d004901b80c005200a,10,0x74904b000602b013f09bd097618905760a69⟩,
⟨4236,0xdebe7404ce19e07e03e41ee0ea064028012607103501a00c803c01800a403a00a,30,0x1e107ba0732160880d03e60b0818d443f08c0117835984390a701ed61a3c8458c27183015f45330c631bb237cc738884a097618905760a69⟩,
⟨4237,0x1bd7d63e9b033c0fc075038414009304001bc0d006402e00c0052020,15,0x11a4213101a210a18b04390a701bb237cc4250859097618905760a69⟩,
⟨4238,0x37afa6ccd103e41d40e9072824c0b4059,66,0x84281421ace03a439b00030d3602b03478f6b211a14d0391077e073a18b469d87dd211830b81cc0647188e2c442f80a77196435385b7881604fc26f45320a6b1bb237cc728083d1d2c3a9c74a8f3b1d32299c3c48a3804683d600ba0ad3060a02586318f6010b2408425d84a620fc150c83f862415d829a44438f65⟩,
⟨4239,0x6f5f4d82660cf03a814009303881a00b405902b0124060029,24,0x210a05086b380e90e6c000c34d80ac04fc26f46ec8df3204212ec20e85340e4434ec728062d0fba18905760a69⟩,
⟨4239,0xdebe9b04cc19e07e03a81900a004981c40d005a02c8158060029,19,0x204045e108d10e43dac347908f0a6814c820e87220efc18b469d87dd0c482bb05348e50⟩,
⟨4238,0x1bd7d3666881f20ea074824c0b4059,45,0x87610fc21246b3107514e03dac347908b0afa423c8068cb41ab035088470a6f1bb220f47538e951e763a645338789147008d07ac017415a60c1404b0c6320421298425085920fc150c83f862415d829a44438f65⟩,
⟨4239,0x6b1c4ce1b60bc03e01d40e905c024c0e206a02d01640ac038,21,0x5a520c621243a98fb710ec1cec43f07931acc21c85380a6c14dc29b4537862415d829a42be8c18⟩,
⟨4240,0x364626711606d82f00f807503a417009303901c40d4038,15,0x16c882410630c6821247db887614de18905760a69107a15f460c0d67⟩,
⟨4241,0x2f00f8075024c0e607103501a00b4038,10,0x2d9063411362124827887c10f618905760a69⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨4242,0x37afa6ccd1099c1d40e904981e40b4059,74,0x4720b8b12f2338455107cf183e319c4600875109020005290592112810e43c585b2051a1d482578634125c29b85368a6614d629bc5398a721dba3c5474b8c18131a1a3c7b5908f211615f42a18f652042376415787530e6c4240848883d211c41fc25d84a6110e189042c8ec51d2a3a645338789147008d07ac017415a60c1404b0c6315d829a472e907e⟩,
⟨4243,0xdd5ed3b3a026711086d82500ea074826412609104401dc060029,28,0x20e62a883208c1f14ee23006a705901008200021c8445084c11b444a0a6414cc29ac539883d15a6318c25d862415d829a42be8c18⟩,
⟨4244,0xce8088436c0f607503a41ca0b704c824c122088,15,0x41cc55106410c8c29dc6a70b6f14c82998535862415a6318c5760a69⟩,
⟨4245,0x37afa6c13381d00d004101800a4048014,8,0xa1e0a502290463084c376425d857d⟩,
⟨4239,0x1bd7d3666884ce0ea074824c0b4059,64,0xa3c0aec84300e501d0200082580030872028c21e909521262120438089921241d4c1578736212026343478f6b211e422c2be827e137a29bc5398dd91bcc3a5874c8ec51d2a299c3c48a3804683d600ba0ad3060a02586318f60204241f82a18f652122423883f84bb094c221c3120aec14d2216441e8e5d⟩,
⟨4242,0xdd503e01d409303081680b2056,5,0x7520e6c22646b38a73⟩,
⟨4243,0x3e01d409303901a80cc06403081680b2056,9,0x8700ea4212039b0800203429bc539884a⟩,
⟨4222,0xdebe9b33440ea074824c0b4059,56,0xac6134014a03ee008413fc408850f000a424c22e80e808d205082131085212414d0299041d0e4418b469d87dd211e4244847054320fe41f825d84a6204221647b286241bb237cc7280e5d107a221c7538e9514ce1e2451c02341eb005d05698305012c318c5760a69⟩,
⟨4223,0x35edac704981e40c2059,5,0x73b0ea41dac5360a6d⟩,
⟨4229,0xdd5ed436461f807c83a41b00c105c01c40da066,6,0x80688bc1ab0204040e8801⟩,
⟨4238,0x35edac704981840b2049,5,0x73b0d361a7c5360a6d⟩,
⟨4239,0x6bdb4da0ea074824c0c2059,19,0x41284248cb4196432e4346908e10e041fc7b60fc71ef621d843f0d6614e03dac7b38a6f⟩,
⟨4246,0x358e0f907503a4192093,10,0x8250849196832c865c887610fc35985380a6f⟩,
⟨4240,0x6f5f58e26711608741d40e906482e0150093,29,0x5360a7218d0426884c0ba621c0848109610ca32d47280e5d107a3da47b60fc71d8a3dec43b087e1acc29c0537857f0afa18905760a69⟩,
⟨4247,0x12807502a012607103581a0092037,11,0x422c29c90340320174c3120aec14d23da47b60fc7⟩,
⟨4248,0x3757b50d91e7402e00f907503a41b00b704c824c12208804001c40a0030,21,0xc27212823004028828101242142990534107a3a587628e951e763a645338a3815a6318c5760a69⟩,
⟨4249,0x6eac4941f807c83601700b704081c406e030,6,0x1f584140bd4318c2bf8624⟩,
⟨4250,0x6eaf6a1b23d646a6c3fc1f80b803e41d20e106c03041700b704001c40a0030,14,0x6708c4e183e309c37e88c00e1c20a084288630a6414d041e8c65⟩,
⟨4251,0xdebeeaf6a1b23d646a6c4941fe0fc07801f20e907083601700a00388180092030,29,0x62a210a20042c10584118022f06708cd10f741ec037e86cd0f9e1f3834a06920e66426884c86241ca039a8738857d18301f746328c63⟩,
⟨4252,0xdd5eb235361e00be04001c20d805002000e20600288124076031,15,0x17503d188c01178338466887b00dfa1b343e787ce0a8c1a503490733⟩,
⟨4253,0x3757b50d91eb2353624a0fc07802f80f907483841b00b8050024410007f03881bc0d8060,15,0x18a845e07b0201a1f386ac0a57103a200437e88280e2018906328c63⟩,
⟨4253,0x1bd7da86b235361fe0fd07e03c00f907483601740b8050024c12208003881b00c0050,25,0x89f115640346290c1f184e230084e88630e3c29b87280e6a107a21c860c07dd18ca1f206b30a701ed6318c5760a69⟩,
⟨150,0x6f5f3440ea074824c0b4059,77,0x5fa0ba8230045e0c271128311c6170a771a9c2dbc40288090a98421484e909c0bbc14e42a085442136212484b886518ca4174830068d212030602be87c80fba423c43b087e0f2635984390a701ed63d9c83f0f151e763d2479e8e971d323a5874a8a6714702b4c18282341eb029b85320a6b14de18906318aec14d237647350e71107a05d07b48f6c1f8e221c3c48096⟩,
⟨4222,0xd7b69b41d40e904981c00d4059,16,0xd1a418065b889e107e42007b60fc7109221d843f0d6614e03dac7b38a6f⟩,
⟨4143,0x37afb50d7b6b1c12607903881a006e029,11,0x200481784af0c68376472e8a70096c18905760a69⟩,
⟨150,0x37ae0ea074824c0b4059,37,0x4cf031a06300c7108b0d1a41b081784b620fc15f442487dd10ec423c43f07931acc29c07b58f6710ae12907b00f5a012c29b8537862415d829a46ec883d1ed23db07e38887⟩,
⟨4143,0x69bb3a200b,4,0x99e06340c6018e⟩,
⟨4222,0x37af9d107502a01260710340160092030,21,0x15102141a5c0a407dd01d215f4002908b205e02b025d84a40c482bb05348dd91c0c3da47b60fc7⟩,
⟨4239,0x1bd703401600a004901c00c0052007,6,0x850151029003a46ec8e06⟩,
⟨4247,0x1b50d9184a00de06801c00c0052008,5,0x801087211a40a10148⟩,
⟨4254,0x37afb50d91ebdb58fa9bcd109981d40e9064024c12207102c0124060029,60,0x142026e037d0a7719c2295c6a70b6f0dfa230047188050e1c20a04170809210a3cec77a8edd1d323a5874a8add12d40c140b4817d212e218c618853410e029047e5869720a218b469d87dd125c29b44de8a6414d629bc6318dd91ca0397441e8fc71ef6359c43f0d66097618905760a69⟩,
⟨4248,0xda86c8f3a017007c83a81d20b704c824c12208804001c40a0030,33,0xc36183a191845e0aa2207c20405c588051a84425042f8d1a1a3614c884c0a6614d629bc312083d1ace3b1479e8e951e883a584b50a381836318c5760a69⟩,
⟨4255,0xdd5ec9358e1f807c82dc13209304081c406e030,9,0xadd0f90426431686241836318c5760a69⟩,
⟨4254,0x1bd7da86c8f5edac7d4de7401d40e9064024c12207102c0124060029,41,0xadd21361f2034b9098213e3c5479d8f491d2e3a6474a896a14700c140b4817d10e0306c8259045183015f484f00ac097629bc3120c6315d829a46ec8e501cba20f47e38f7b1ace21f86b30f5a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨4256,0xdebeeaf6a1b23d646a6c1f20e907082801320930388180092030,15,0x426c78a8f3b1e923a5c74c8e9514ce2b7460d8c180fba318c5760a69⟩,
⟨4257,0x37afbabda86c8f5edac8d63ea6f3a00e904982440e2058028812406000a,41,0xea214ea3aa058a8b1107840e605998308078a41b483b8305214021c0822857f148230602be86fd0d9a1f203ee86940d241a5c5320a6614de18906318aec14d236c872e883d1ef621f86b30f5a⟩,
⟨4258,0x3757ac8d4d86701c20a004e824c0e206d,12,0xdc422f03668b1b13de29d44e58a641622318c5760a69⟩,
⟨4259,0x1bd7dd5ec93591ac7d4de74013009303881a00b005002480c002000a,33,0x71011801bf459c8b3307843a9c75090a218301f203ee83980a6414d0189830808280f1483b104e20ee0c14533062418c62bb05348db21ca008d07ac0f5a⟩,
⟨4256,0xdebeeaf6a1b23d646b1f5360f907482801320930388180092030,3,0x42803e40d66⟩,
⟨4260,0x36a1b23d4d83e41d40e9070832013209304881c40de06d,38,0x50809b80df429dc52b8ce11a9c2dbc37e88c011c620143870828105c20248428f3b1dea3b7474c8e961d2a299c56e892e14da26f45320a6b1f8e359c51c0c3118c62bb05348863⟩,
⟨4256,0x37afb50d91eb1f5379d007c83a81d20c804c824c12207102c0140092030,24,0x1002199c340015002a205f484c0c181a76429029a0fcb0c5a42803120e061ca020f47e38d671470318c5760a69⟩,
⟨4177,0x1b50d7b6b1c2f009303c81c40d0058,8,0xafa1f7482290510b6a18905760a69⟩,
⟨4222,0x6f5f6a1b23d7b6b1f4da0ea07483201500930388160060010,23,0x428085190a120b8427811a0f581eb441f83468f691ed83f1c6b3887020a220f472e8a6f10fc35987bd8f67⟩,
⟨4250,0xdd5ed43647ac8d63ea6c2e00f9074828013209303881800a0030,17,0x109a213e3cec7a48e991d2a299c56e8c180afa1f203ee8d661862318c5760a69⟩,
⟨4248,0xdebed43647ac7d4de7401f20ea07482641260910388140060029,22,0x60c10981a7605f485210970a6414d0316909a1470318c6ec8e50107a3f1c6b38cb9097618905760a69⟩,
⟨4247,0x6f5f6a1b2304981c40d005001800a403200a,12,0xa68425c20a105920d4318c6ec8e50097618905760a69⟩,
⟨4247,0xdebed43647ac7ce803e41d40e904982440e205802800c005200a,15,0x1484780ac0d1e426018290971bb220f465c8f5a097618905760a69⟩,
⟨4248,0x2500ea04981c40d005102480c005200a,6,0x3ee857d0d2e422c5760a69⟩,
⟨4236,0x1bd7da86c8f58f9d007c83a81d20a004c824c0e206a03000c005200a,33,0x108c0730311c58885f014ee30b86a70b6f102c41d479d8ea71d323a5874a8a6715ba31943e407dd14c829ac41e8d661ad0359c6188c6315d829a465c8f5a⟩,
⟨4227,0x37afbabda86b1f4d82670db03e41d40e906c02a013209304881c40c2030,30,0x44a1094210605f407290752096001479d90821d323a585338dd9107a35a061890211eb43d8025d84a61470318c316862415d829a42be8c18⟩,
⟨4226,0x6f5f6a1b23d36099c4582210db03d81d40e905c02a013209304882000c2030,24,0x100a10e484a042602fa03a082580052104376441e8d6720423d687b004bb094c189051c0c6315d829a42be8c18⟩,
⟨4171,0x9403a812606801b80c0052008,7,0x28c8258142097618905760a69⟩,
⟨4226,0xdebed43647ac7d36099c36c0f907503a415009904982440e2030,24,0x210434688418d670c5a423081088591ec0189074b0e9912d405f4825857d094c20f46ec8a381862318c5760a69⟩,
⟨4226,0x6f5f6a1b23d63e9b04ce0f907503a415009904982440e2030,15,0x3b248410e9912d405f4825857d1bb220f461884a61470318c5760a69⟩,
⟨4213,0x6f5f6a1b23d63e9b01f20ea07482a013209304881c40a2030,61,0x3d209a00f1428209aa0a6c2840296108d117814bc4dc0646188e30e45888a771a9c2dbc40b10751e763a9c74c8e961d2a299c392841915ba34ec84106fd0e0818b48460a38137a29905330a6b1ca03f1c6b40d671862318c42c8f5a1ec012ec3120aec14d21a3c84c04a6204220f46ec8cb9⟩,
⟨4149,0x1bd7da86c8f5edac707503a41500930388160060010,28,0xafa1f7481a831320b241a81829075212e08d07ac0f5a094c40847b0107e197221c08288a6f15d829a46ec8e5d107a3dec43f0d66⟩,
⟨4149,0xdebec8f5edac707503a41500930388160060010,28,0x212c1a3443810980c6814c429b103410b221344260190109240d443b087e14de18905760a691bb2394041e8f691ed83f1c7bd8d66⟩,
⟨4177,0x6d4b6460f907903a81d20c9,3,0x41ec65a0cb2⟩,
⟨4213,0x37ae0ea04981c40d005802480c005200a,9,0x108f000a42600560dd9097618905760a69⟩,
⟨4149,0xdebec8c1d40e904981c40b4030,35,0x1098235108908881de8314063410e04244828868f20ea12ec253102110b23d9c7b5903514de18905760a691bb2397441e8174110e02587bd87931acc29b86b40d67⟩,
⟨4213,0xd9183c81d40e906481c80e006a,4,0x196e212441f8876⟩,
⟨4222,0x6c8c2f00ea074832412607003501680b0038,7,0x16b443e087b20ea4204537883d⟩,
⟨4226,0x6c8c1d40e9064824c0e006b,7,0x41286588cb310ca21d84278a6f⟩,
⟨4222,0x1b230bc03a81d20c904981c00b4058,7,0x16d483f1081210418905760a69⟩,
⟨4226,0x2f007903981a00b0038,3,0x16b443e087b⟩,
⟨4227,0xdebec8c1d40e906402a012607903b01a80b0030,65,0xb3e1356418456707c8188041b47b58ffe1eb41a347b38ed31e901290253105c14ec29dc53c0a7b1836109c6a60b6f188e307c60c057d100a22f046007dd2112205044884440c6e18e03170414118616b43bd09bd14c829ac6318db21bb23da47b60fc71acc359c4248876210416d43120aec14d220f472e8a6f⟩,
⟨4236,0xd91ebd82500ea054024c0f207703a81a80d0030,16,0x1ece3dac253073b084c1dcc23510890eb611105360a6d0b6a18905760a69⟩,
⟨4179,0xd37070023010007882f81780b8054024c0b005502480e0050010,11,0x8d05268f58167c3d6882984a420b8318c5760a69⟩,
⟨4237,0x4a00d006501c00c0052026,2,0x21c8426⟩,
⟨4179,0xdebec8c1d40e904981a80b4030,58,0x39d90531ed61a347b384a6211a3b447628801183e418c60d858f0b1a311c2368c180afa22f046007dd0c6e18e031708c30b5c42308418849107e21d884105b5210229b05368a6f0c48318c5760a691b64376441e81741ed23db07e388871ace1e4c6b30a6e20fc40d404b0e5d⟩,
⟨4227,0xce8046014209302c012402000a,9,0x1077147408806318aec14d208d07ac0f5a⟩,
⟨4236,0x1bd7075024c0f206802c00c0052008,13,0x62e0fba16b82be8444209605086ec8e5d097618905760a69⟩,
⟨4149,0x6f5f6460ea074824c0b4030,27,0xc02300e9211821c082e88650d1a21d881a08590320213c829907e206a09f84de8a6f1cba20f47b48f6c1f8e221c04b0f7b⟩,
⟨4179,0x9302480a4014009,5,0x3008c03a413f09bd⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨4244,0x6f5f6460ea074824c0d605a,68,0x1e5c2fe47a30ce51f82335437e86cd0d261a440a8905314b234ec3ee88c00afa31a462387770b1a19f845e073b111a1d6c448877a0b5c21c082e868d1ed6219483f0f6710ec14e4259903410b2064042785d314d829b45378e061cba20f47b48f6c1f8e221c04b0f7b1ace1e4c6b30a6e0a9e151029c10350c48318c5760a69⟩,
⟨4222,0x6f5f6460ea074824c0b4029,33,0x105320421a3c7b38f6b0e761dcc0a390890eb611103bd05ae210241f825b0a6c14da376472e883d012c1e4c6b30a6e0a8814e081a862418c62bb05349094⟩,
⟨4247,0xd91ebdb58e178075024c10007903501a00b0038,8,0xee61cec844875b0ef416b85360a6d⟩,
⟨4248,0x1bab12507e01f20f404c81dc0ce057,11,0x30b856e8c6c1a7623002be87740b1830c46318894⟩,
⟨4248,0x6f5f757b50d91eb1f3440f9050024c11007703a81c40d005802b8124070020,27,0x2b743e4100d0d2e22f032508150cd0200484c0f3b1d3225a8182828205d019f86d90e061acc30c46318aec14d20ac44488894⟩,
⟨4248,0x6f5f647af6d4de6881f20ea074828012608803b81d40e206a02c0124070020,42,0x6688c430d9a1f207a406920d2e29ec3250c6b188e35305b786811178201480d06650eb81d6439d909814d829b45320a6b1c0c20f47e38d681ace212443b087e1ed635985378c3118c62bb05348891⟩,
⟨4250,0x3757b50d91e90b3fb9a208c03e41d20ba058028012608803a81600aa04901c00b804000a,29,0x50b20da307c5f2096a167c30d874b0ed31e903d0853b8a7814f631ac6238d4c16de22f0402875c0eb229905358c3118c62bb05348891⟩,
⟨4254,0xd2167f734411807e83e41e80e907282e81600a004982200b004901c00b804000a,24,0xa1641b460f8be412d42cf861b0e961da63d207a10a7714f029ec6a60b6f14c829ac6188c4718d6318c5760a69⟩,
⟨4255,0x334411804c024c0b004901c008002800a,7,0x1407b80a1060a18905760a69⟩,
⟨4256,0x36a5b23cfee6882300fd07c83a81d20ba05802a014009304401d40b004901c00b804000a,34,0x61b0b6a167e2d7853b8add201a356083d909e18d6311c5320a6b14de3d987b48f6c1f8e224476a8f3d1d2a3cec74c8f441d2c25a884f82b11862318c5760a69⟩,
⟨4221,0x1bd7d91ebdb5379fdce803e41d40e905d02c01500a004982440ea07103501600920380170080014009,57,0xa100dfa259c34a07331fd2000c83e89b80c8c29dc5b78671100a406840a88bc21403a3474c0e961d2a25a884f873b2134426044882b114d829b413f09bd14c829ac3120db21c0c20f47b30f691ed83f1c6b40d671eb4212443b087e1ed635985378c3118c62bb0534817d⟩,
⟨4248,0x1b24d7a85801c00da04001f40e205a02c012404001d,4,0x8020eb034b878c⟩,
⟨4250,0x37afac8d4d86401c20b0050024411008003e81d00e205c01e00ec04001d,10,0x4b18a5503ae1b340d006e21fbc17906df8e6a⟩,
⟨4250,0x6f5f649ac8d4de6881f20bd0580280132093048822010007d03a01c40b405802480f0076020,28,0xf9c2b7452a86cd074c0eb03d8109a21300e603238b1114dc189071b8cf51ed629b45360e8d1d303c5474b896a1862318c5760a69⟩,
⟨4248,0xdebec8c1e80ea074826412608803e81d00b4049,69,0x6cd14aa42601d30963072618a840809f0100a2d785b78a77213429905358e371cd4153c205053e19ea29b453602341eb03d6842488760a7242047510e961d1a3a604b51083094841707b48f6c1f8e05d06d90c3110e0425c84a05380a8840d4312079314dc025841e8e5d14de21f87b58f67094c41f84438d661ef6318c5760a69⟩,
⟨4248,0x6f5f6460f407503a413209304401d00b4049,68,0x167e2b7461b100d16d435605af107b14ee42786358c47117842605320a6b1ecc35a06b3854f081412947ad051c0bbc14e48408f3d1d2a3d1074b0f3b1daa3a644b51083094841707b48f6c1f8e05d06d90c3110e0425c84a05380a8840d4312079314dc025841e8e5d14de21f87b58f67094c41f84438d661ef6318c5760a69⟩,
⟨4221,0x1bd7d9183a81d20990498168092009,75,0xf1459781d91180039407083660ba800142f300b7102022f04028b3e1b1235386b20c4a21303b5474c896a1b8c39a86b385410a7c212443b0c3102fa41f48418db20bbc14e428e108110e0425c2a2083d1cba29bc43f0f6b1ef608d07ac0f5a02e83d9c25304a4094a417083f0f691ed83f1c84a0538081418906318aec14d2153c81a87931acc29b804b0887⟩,
⟨4221,0xdebec8c1d40e90498168092009,21,0x501ce0284182907d1b64025820510350c48318c5760a6920b83d68252107e1ed23db07e38887⟩,
⟨4248,0x6f5f34409804981c40d005802480e004000a,8,0xfba15f434b906d209c2bb05348db2⟩,
⟨4250,0x1bd7dd5ed43647af6d646a6c1f20e9050026412609103881800b004901d80c4014008,37,0xb10e76000c338810d210a42740a8815021383c5479d8f491e7a3a5c74c8e9514ce2b7463287c814d829b413f09bd1c0c39a841e8d660a8818907b58c3118c62bb053485de⟩,
⟨4253,0x6d4b647af6d6383a812606a024811c08a005,9,0x6710e76406805880b214d829b443f0d66⟩,
⟨4149,0x37afb2307503a412605a,60,0xcb21cec400810c021a001484e815102a01a5c84d109820fa420c346906c0a7242044381097109221d811a087e1eb03dac7ad0f670948129882e107e212814e02050544206a35a03c98d671acc3dec5360a6e14da29bc3120c6315d829a46d90e061cba20f40ba0f691ed83f1c4438096⟩,
⟨4204,0xdeb83a81d209302d0140092007,45,0x10571aae35344380843109016b840006650cb21cf42a18544021804348478a6c14da29cc6318e5d0f2429b843b105214de3d9442c84bb0c482bb0534815002a220f47031053094c221c8108f671ed629c081a8096⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨4187,0x6f5c1d40e904981680a0049,52,0x20b6355c6a6887015a6210c424077a20e4419433f040a0a881cd80a100b10158028c001906c02a2054013f09bd14e6318c6ec8e061cba20f443b105214de21647ad04bb0c482bb053490831ec002580ba0db220a6129844390211ece3dac5381035⟩,
⟨4204,0x6f5f7579d007c83a81d20e6072029814009904982000ec05e01f00ec040016,26,0x1598366078a17e059588c0154440f860c0d3b15ba34685338ec61d2a350c6a10a6614d629bc6e30e7115a6318c5760a69⟩,
⟨4221,0x1bab12507f02fc10007a037010007f03b017807c03b,7,0x311062388bc0ba822ac2fc0c63⟩,
⟨4221,0x6eaf4d821c0bf04001f20f407703801b80cf05c02c014c0a0049824410007602f00f807602c,16,0x1420281c2730ec8183e2cfc81f08c020fa3d0c7688c63183034ec5760a69⟩,
⟨4221,0x37afbab07c83a81d20e706c833c1600a6050026412608003b01780b403e01d80b0040016,41,0x2b306cc0f142fc0b2b11802a8881f0ec520fa1ec060c04040f1634ec56e8d191a3629b85330a6b14e4371871b8e71012c08d07ac0f5a1ec03d9c7b58a70206a05d05698c6315d829a46ab0d58⟩,
⟨4222,0xbf02000fe07d03b017807c03b,2,0x2ea05f8⟩,
⟨4221,0x1bd7dd583e41d40e9073833c1600a6050026412608002d015c08e03e01d80b8058020,34,0x5e1106b0a1a41bc81f08c020fc22f08068f3b1d8a3a6474a8a6720fa35606f30e711eca12ec2530f671ed629c081a88870c482b4c6318aec14d219f833e82e5⟩,
⟨4204,0x37afbab07c83a81d20cf058029814009904982000e006602d015c08e03e01d80b8058020,18,0x6a6884320d8207083e8a7310ec41485378f6010b23d9c7b58a70206a19f833e82e5⟩,
⟨4204,0x1bd707c83a81d20cf058029814009904982000e006602d015c08e03e01d80b8058020,14,0x6ab881c10c8212043a906c14de29cc82908591ece3dac5381035⟩,
⟨4221,0x1bd7dd583fc1f80f807b03c41dc0e7068033c1900ba05802801320930340194088005,26,0x44f88ab1a64338464f8a671e063d2479e8e9a1e5a3cac7980bf510be401040a88bc14d829b85368ad318d4318c5760a69⟩,
⟨4225,0x19d010e84782000ff07b03b81bc0d0067831818205e02700f8040016,7,0x77410a0b2f0df4313877a8f49⟩,
⟨4244,0x348013607f830417e05702380ec07002e,4,0xa1a41bc5f20c1f⟩,
⟨4221,0x1bd7dd5e9033a00ff07c03d81e20ee073834019e0c8058028013209303401940ae04e023811007c03b01c00b8040005,25,0xc9f14ce33847818e9721023b4c7688b3e2128311c83e8c6a14d829b46e30de60bbc2b4c6318aec14d21a0833e82e5⟩,
⟨4204,0x1bd707503a412605a02b812408e005,90,0x7538ed113fc2cf8595906f141a03401e28dd218d2311c1598e4911780d98288907e0bf017d4460107d1ab0355840e08001090226441f087020d81de837f82e50cfa19f8233866c0c9e29985378a731b8c379872e8e7120a43d9442c82341eb03d6835610831ec005d0399905b004002b02a785440a8212d425504a708dc05005699072081405080518dd920a6408441e84bb094c3d9c7b58a70110e189081a80961b64318c5760a69⟩,
⟨4221,0x5e01f00ea04982000e406a03401980c805802b80b804e006,10,0x2c6877a01a021c06e908480ff420005378a73⟩,
⟨4225,0x9403f81e00ea04982000e407003501900ae04901f00a4010005,18,0x3ee857d0ede02a84600144100021d4421886414e621d853784bb0c482bb053480a3⟩,
⟨4244,0x37afb4e07f03c41d209303201600ae05102480a4010005,25,0x1440e4e226469d87dd0ef415f46a68147015420104000a731cba15102a081420146376425d883d0c48318c5760a69⟩,
⟨324,0xdd589282500fe040019c0ae04901f00a4010005,9,0x7dd0ede15f40a200aa0976189005188c0⟩,
⟨324,0x6f5c1fc0ea074824c0e406a03201600ae05102480a4010005,29,0x7fc1aae353483e814410ea212084a108114e63974424887614de008005601400a88150463184aa0284028c6ec84bb107a18905760a69⟩,
⟨4221,0x5e01d40e904982000e407003501980c805802b80b804e006,11,0x1ff06ab8d4d108641f44000a73107a212443b0a6f⟩,
⟨324,0xdeb83a81d209302d015c092005,65,0x50d17c8307c1c909e20730067863387251a761f742be80aa20fa0510367805b010202c832a014e20d829906df8e061cba41487b2885904683d607ad10831ec005d082d8020015805002a785440a7c12a85699072081405080518dd920a6408441e84bb094c3d9c7b58a70110e189081a80961b64318c5760a69⟩,
⟨324,0x6f5c1d40e90498168092005,47,0xa502af075901a01fd86e90dfb1bfe0350336014e015c0208058873d028812a825a853e02800508051802014d829b46318dd91c0c20f404b079214dc414842c84bb0c482bb05349053094c221c8108f671ed629c081a905b⟩,
⟨4204,0x1bd7d2003a81d20a804981c80d406602c00a404c008,26,0x3fe0d571a9a21c04218848100016b821c84440a8615100a0014814e6318c6ec8e5d107a212443b0a6f097618905760a69⟩,
⟨4183,0xdeb83a81d209303301680ac049,49,0x10571aae35344380843109016b840006970e54199432c8d3b0fba05382be810a020a41b05398e061cba20f404b087620a429bc7b28859097618905760a6920a61298443905b000a05108108f671ed629c039e8792206a29b85360a6d⟩,
⟨4204,0x6f5f6fb9a207883a81d20a4050026412608003c01d00e405c01e00ec040014,22,0x7ef028611780e606238b1114ec34645338e95211421c043a8a6414d629bc6df8e6a15a6318c5760a69⟩,
⟨4221,0x6f5f757a6c07a03c41d80b8058029014009304001d00b803c01d808003a014,22,0x59f10791da6275053c0c69188e0f1445e03521fbc075c143019e14c829ac6318aec14d236fc7350f60⟩,
⟨4204,0x37afa6c07883a81d20cd0580290140099049824410007803a01c80c805c01e00ec040014,24,0x1d4a29e81c989e216220e6083e88991a9a35306a70804109041b05320a6b14e621647ad0f6015a6318c5760a69⟩,
⟨4221,0x19a207a03341700a4050024c12201c,11,0x3a9453d039313c42c441cc0a6414d6318c5760a69⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨686,0x6f5c1d40e904981680ac049,90,0x59f10791da6275053c0c47078a22f03d203521fbc0d980eb8286033c41f46a60d4e100821d4415084310c841b02d706cf088a150c25a853e081415102a786640cca0ab832a014002900538083010d1012415c569830520a81cf45360a6d14c829ac5398c631b7e37647030e5d1cd420f43c90a6e10ec41485378f6510b212ec3120aec14d208d07ac0f5a21063d8004b01741b64414c253088720b600140a210211ece3dac5381035⟩,
⟨494,0x6f5c2b810e04982000e806c02d015c0a204c02480f007602e013008003a0140080030010007,20,0x20015f406f8d3b03dc1c9434986c20bcc0d481b3019a033c24b85760a691b7e39a83a7810c⟩,
⟨494,0x6f5c1d40e90498168092025,75,0x3a986a383931a9c2788588907d073007b856984dd20e412a82a184b5081415100a40106105c00447148e420fea36786cc0df71bf037d06fc801d086e10e42228444087e0aa85320a6f18c637648290f6510b212ec3120aec14d208d07ac0f5a21063d800ba0db20e9e1b3c32a014e02180ab80028144107a414c253088720423d9c7b580961c0c416c5381035⟩,
⟨324,0x37ae0ea074824c0b4049,66,0x4f209c920d63a347638eaa1d5227fc44a0b33141a0b2c0ee86ff0e4e1a4c69d87dd15a615f483900f201fe041423705410814153c0a0014203dc1b3c32a014e02180ab800281440e66416c829908314cc318c6d90dc61bb2381841e8096204212ec25308870c482bb053482341eb03d687b00f671ed629c081a8174⟩,
⟨494,0xdebec883c00d0050024c0ba05a01f00f0070030010007c02c00e,15,0x1f443c587a50f74230c0ee03ee14dc29c83120aec14d237186f987b0⟩,
⟨686,0x68f836c0be05c0298126036,4,0xaf815d05330a6b⟩,
⟨3577,0xdebec883c01b606802e015e0a0049824411e05d02d00e8070030013808003e01d,27,0x1f741d382dc0e7a07b80ef83cf055c1bfc2e48a10143a2f8c5360a6d1b8c1e485370f671ed629c023703a10c482bb05348214⟩,
⟨494,0xdebec883c00d0050024c0ba05a01f00f0070030013808003e00e,10,0x3d48d3b0fba0b700f703ee0c482bb05348df3⟩,
⟨494,0x6f5f6441e00db03401700a0049824411e05d02d00e0060027010007c03a01b,20,0xae814341e783cd0c0a07b86fc835214cc29ac7b28f671ed629c023703a10c482bb05348214⟩,
⟨3577,0x1bd7d91088443a1e00e006401d40d006682e01600ac050024c12208802e8168070030013808003a01b,32,0x18cc33584518d3911562cf85700a9e137026c883c8a0d14180f140f7096614dc29b44de8a6614d6318c5760a691ec03d9c7b58a701d4e3b147868f3d⟩,
⟨4183,0x37561e00a004001f60e106803241760a004c8174082038018008003e01d,11,0x23001eb0c4007dc22f03d483ac0f9c2b5c1d087b0⟩,
⟨4183,0x6f5c1d40e9066824c11a07002d00c0048020,83,0x356040e1071084e30602be8d3b20ae0f144ff0ae013b426ac32086420c8637e40cd019e07420e604f109e414cc29ac6df8df314a011b801f0042000603a021309bd04fc3a587538ec51d1a3a6076a8e991e2a3a5c421885910ec21d44320a73196a3a544b50a3a04683d600ba0ad3060a41648108f5a1ec0318c0be81421bb212ec2530f67110e18905760a69107a1a3c0a20f6b14e029bc8291035⟩,
⟨494,0xdeb88b044221d0f006401d40e905c028012608c0440168098030013808002800c,62,0x53b8b611ae82f0464386ca0d8c1abc0c30e0a1b6c28341ad83c503dc1ec00cd019e07420e4c57005da149226ac320864212c6258453709bd14c829ac6318dbf1eca408425d84a6110e18905760a6914a01b3c11a0f581eb43d807b381741d8a3ba465a8a6f0d1e05107b58a70206a3a887780f20⟩,
⟨4187,0x4420e907282f0170093,5,0xa771a9c2dbc5320a6b⟩,
⟨4210,0x13f07381dc0d0067832818c08e,2,0x37c071c⟩,
⟨494,0x1bd707503a412605a02600c0048020,84,0x11320fa431403cf112241ac53b8cb41ab02d846a1105b078a27f857009da135619043210df9033406781d0839820ae27884f201ee14c829985358a6f14e636fc72e809614a01b3c347814408dc00f8021000301d010984de827e1d2c3a9c7628e951d1a3a6076a8e991e2a3a5c4b50a3a04683d600ba0ad3060a41648108f5a1ec0318c0be81421bb212ec2530f671ed629c081a88870c482bb0534883d⟩,
⟨3577,0xcd108b045222110e83a81d20c905c02c41500a6050024c122021,30,0x1ce83980fba29d460c0d2f19f041c453b8cb41ab02d846a1105b15c029244d586410c8429b04de8a6414d629bc3120c6315d829a47628ea2⟩,
⟨494,0xdeb83a81d209302d0130060024,69,0xd081aca356059c8b3e137041c454f1079141830601e2878b0fba0e641ce839813c427904b309631bf207b876a8e8d1e623b147538e991d303a5874a896a14742b4c182846e20b205f4213014214dc29b44de8a6614e4318c6ec883d204212ec25308870c482bb05348a500d9e1a3c0a202341eb03d687b00f671ed629c081a8174⟩,
⟨3577,0x1b7ed9085e01d40e9073832410007203801a80b0038,9,0x814100816b8421883e196632d06a5883d⟩,
⟨3577,0xd9105e01d40e9072032412608003801680b0038,23,0x1dcc3fe073610281d6c3bd05ae10e032d842188481a9020f44248df910b23d9c7b58a7010ec29bc8290a73⟩,
⟨3577,0x364417807503a41920a804981680b0031,30,0x3b9873610001d6c3bd05ae108620f86588cb2102c37e42a1854414e6318c41e887620a429bc7b28859097612987b38f6b14e018905760a69⟩,
⟨4183,0x6c8843a1900c605801d40c905e828012609104401680b004d,32,0x8000e741d283d9078a1e2c37f8a0c14a42944399896012c627b01cc09b8179219045888a6e137a29c83120c631eb43d807b38f6b14e01bbc5760a69⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨4203,0xe403841920c60620264122088,3,0x25f056b8a52⟩,
⟨494,0x37ae0ea074824c0b4024,91,0xfb831883cb188a2da81e28bd014f42cac60f8648112217b4551107108ca425460c057d0f1634ec8358c9b1ab031f86a1105b20ae3b987468f441db039fc79e8ec51d323a6074b0e95008425a851d0ad300060c1437780e808dc41640be81ee084c05085360a6e04fc26f45320a6614d629bc5390c631bb237cc71b883d10f241485399021097612983120aec14d208d07ac0f5a1ec03d9c0ba0df90d1e05107b58a70206a02584438e5d⟩,
⟨2674,0xda788742f00ea074839019209303a01c80d4058,13,0x8700c5032d04218d42196a18905760a69107a21d85378848⟩,
⟨4225,0xda785e01d40e9073832412607403901a80b0038,13,0x5ae0c68210c4380cb3196818905760a69107a21d85378848⟩,
⟨2674,0x1bd7ce803a81d20e4064824c12207403901a80c805801800a4014007,26,0x4b50a3a15a60c1482c817d029004183fe10811d2a29c84020a7318c6376472e883d1eb4212443b0a6f097618905760a69⟩,
⟨4244,0x6d3c2f00f807803a812607403901a80d0058,9,0x62810e0210c424062415d829a443b0a6f⟩,
⟨150,0x1bd707503a412605a,75,0x6681a90399078a075c506096312cc294026806cf0a580e6082b89b80c822c44746905b1cfe3a6074b0e9512d628e8569830520b205f40a40106100042506588cb214e4001421b84390146111015501ee1bf21a3c0a202341eb012ec7ad04a6204221647b00f671ed641485381035012c221c4de8a6414cc29cc3120c6315d829a46df8dd91c6e397441e8174⟩,
⟨324,0x12505e00f2074034019c0b0038,7,0x1f742be862e0b1e16b42d70624⟩,
⟨494,0xdd589281f20eb07482040e2030,12,0x207840f445e07dd0c6a18b446186241ad435b06188c63⟩,
⟨2183,0x2000fd07c83ac148093,11,0x3d1453c0d892078311c5320a6b1862318c5760a69⟩,
⟨2674,0x1a6ecfe82e815c00b,4,0xa2e17280c6818e⟩,
⟨3577,0x1bd7dd5e7404ce0f907302b815009304881a00ce03201800a4014007,31,0xaec2c80584118040f846f8eb31d8a3a544b58a3a060a039482c817d0290115460c057d125c29905330dd91bcc3d6825d86241862318c5760a69⟩,
⟨4149,0x6f5f7562660ff04001f40ee034019c07003701900c0052007,13,0xc52118018142c80894057842102d10de601ca05200830dd9⟩,
⟨4157,0x34dd9fd05d02d815c036,5,0x5200b94142c2bc8f66⟩,
⟨4183,0xdebeeaf647a6ece803e81dc0e907303901920ba05702b015009304881c80b0025,57,0xa771ac619182ba8574207a40d446f8f491d663b1474b0e9512d60c1482c817d18ca29040a40d3b020c37e40028a72096c219465b0c3110e0051027287fd086e10e4051843d088a11104970a6414cc29ac6318dd91cba20f47bd8f8010ec29bc7ad04bb206e18905760a69⟩,
⟨4247,0x37af9fd07582dc1500a6050024c06c0320170090012006,39,0x19182ba0a7716bc3b144488e961d2a0a504b585cc060a01082e51059000a145c5390a6414cc29ac6a78f5a1ada12ec81b8bee1ed23db05389016187e2f50312017d1836318c5760a69⟩,
⟨4247,0x1bd707582dc1500a6050024c06c0320170090012006,39,0x191853b857416bc3b1474b0e95112225ac14a03050084416400284f50318139484b8a6414cc29ac6a78f5a1ada12ec81b8bee1ed23db05389016187e2f50312017d1836318c5760a69⟩,
⟨4250,0x37ae0eb07483841920b705402801260670308160060024,61,0x8bc0a0840f02728f440a2e3b182e505740ac618141f704190a6c14d0316886518ca32d843801440ad0159884b8c1b14cc29ac6318df31ca039744390f7b14e021d843f0f6b1ece35c0537846e01d00508213845308d210986ec883d097640dc5f70f691ed829c480b0c3f17a818905760a69⟩,
⟨4250,0x1bd707583a41c20c905402801260670308160060024,24,0x9e813942e5050b1f90426822984271ecc10986ec883d097640dc5f70f691ed829c480b0c3f17a818905760a69⟩,
⟨4253,0x34dc0ba05b02b8158036,5,0x4f409ca172881e8fc8⟩,
⟨4247,0x6f5c1d60a8050024c0cc036016809c048009,14,0x84b80c609d209f823700e8213a3da47b60a71202c30fc5f70bd4⟩,
⟨4247,0xdeb83ac1d20e1054024c12206601b009c048009,44,0x1ac629dc5c98646149e15d42ba0f2e1e382d787628e981d2c3a544b5830520b229c82729097183642745320a6614d618906a78d591eb435b481b8bee1ed23db05389016187e2f505208c6315d829a40be846e⟩,
⟨4254,0x6f5f3fa0eb07082d8140093032818406e030014809c048009,44,0x188a31987a2089111783a58297829400fc25ac56985810abc173018280420b944164002845914e429905330c6317dc30fc6b48d6c10e43dac7b38d701eb435b47b48f6c14e2405825d862415d829a40be80e8⟩,
⟨4247,0x37ae26607583a41920a804982440b0030,60,0x149e3cb84328e9809fe25ac56981a9060a00f882c800509ea0630272909e0b44425c3fe909a01d005f4213014214c829986ec883d1f0021d85378f5a097640dc31210571ada3da47b60a7110fc40584390a701ed63d9c6b80d6c1ad435646a78c3f17dc2f503ee8a411a76318c5760a69⟩,
⟨4250,0xd7b6b1c2f00e907303901920930390160062029,25,0x7730ffa1cec40a075b0ef416b84380cb610ca12d82a20a6c14da318c41e8f7b14e03e0043b0a6f097618905760a69⟩,
⟨4254,0x5e00f207603401940b0038,2,0x40a05ad⟩,
⟨4256,0xfd07c83ac150093,10,0x5b00f46110e40f06358c6315d829a45ea0d4f⟩,
⟨4183,0xdebebd81d60e9064824c122058,58,0x2728a720012000c2198815117842804328cb610e042783fe842708c615f423680e8212e10980a1109a20ae09f84de8dd9107a21c87bd8a701f0021d843f0a6f097640dc8168d6a1ad83d686b68f6b1ece35c06b48d591a9e39745f70f691ed829c480b0c3f17a818905760a69⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨4247,0x6f5f4dc0ba05702b012607d03881a00ca029,20,0x9ca29c80048003009003a021901421020205421c908d04fc26f46ec84bb096c18905760a69⟩,
⟨4250,0x1a6e05d02b815800b,3,0x1394539018c⟩,
⟨3577,0x1bd707c83ac1d20c9054024c122059,72,0xae84274302903511be0fb87a48eb31d8a319420e8e951a761f744b58a3a1bf20c1421e905902fa10980a40106000a41f03fe90970bd207b825b08bc10ca428065b0c31125c29905330a6b18c637646f9883d1a9e35646b50d6c14e021c87c0087610fc3dac7b38d7014de3d686b6909a097640dc5f70f691ed829c480b0c3f17a818905760a69⟩,
⟨4257,0x11483e01d60e90708304150091,6,0x5278b931e5c3c706a78d59⟩,
⟨3577,0x6f5f5ec0eb0748324126091,41,0x73b06540cb418290251d30428460d8a4118301f203ee907f10e037e482b902d14d829b45378c6315d829a472e8d4f1ab235a46b50d6c10fc3dec5380f6b1ece35c07ad0d6d1ed23db05389016⟩,
⟨4141,0x1af60bc03e01d60e906402a0126091,31,0x4114432857d149e1f203ee8f2d20823c6c4380b9020c0318c5760a69107a353c6ac8f7b14e03e0043b087e1ed63d9c537868d1ae03db05389016⟩,
⟨4183,0x6f5f6a5b23d3703981c80ba05702b012607d03881a0092029,14,0x8307fd000a052084b80ac096c376425d862415d829a4829909a⟩,
⟨4260,0x3300f90708280132093,6,0x56e8a671862318c5760a69⟩,
⟨4261,0x37af9a2133826012606802c012405200a,17,0x5020a02540a4040a20da30602be8c631b64376425d862415d829a48298305⟩,
⟨4262,0x6f5c1f20eb07083201500a004982440d0058,52,0x209c1a4c18986fd0fba28348528967078a231c83b8305214839f47478e9a1e602964527892e1b643d686b6909a149a219482b88bc214021c881b868d1f003da47b60a711ab2353c61f8bee17a821d843f101614de29c07b58f671ae0318c5760a69⟩,
⟨4263,0x11883d81e80eb05c02dc150093,19,0x19185510a7b11be2d8875c0eca125c29905330a6b0c48318c5760a6917a82fb86a78d59⟩,
⟨4264,0xd646a6c2900f1068824c12206802c0124014008,10,0x2810b01601b3437e815102a0295852c0733⟩,
⟨4261,0x1bd707c83ac1d20c8054024c0b0010,54,0x8538d191a34299c74d0f3017f242a08528c181a7642988418db21c0c35a46b51053213430c452682341eb03d686b68c6810ca415c45e10a010e440dc3468f801ed23db05388d591a9e30fc5f70bd4107a21d843f101614de29c07b58f671ae0318c5760a69⟩,
⟨4140,0x6f5f5ec0eb07482a0126010,48,0x118e42908160e7d1d343cc05278a410f904238852886520ae22f08500c31205a40dc4970c6315d829a472e883d17a82fb861f8d4f1ab229c04390f8010ec21f87b58f6714de1a346fc82341eb03d686b68f691ae03db05389016⟩,
⟨4141,0x35edac70498164092019,5,0x73b06400c845360a6d⟩,
⟨4183,0x37afb52d646a6f3a01e00e606702000ec07303901c20ca062024c12207d03881800b2055,39,0x2ce446003c50b040e64208819e0f74075c3e786c714aa0e6036687fd21441b8840805e40ea61d441578dbf1cd439c453808721ed63d683c4857d0fba290463185e90c6a18905760a69⟩,
⟨4261,0x1babd646a6c29c0e106f827c12208f0388178092046,8,0x3d61c4034a08c00dfa2ce45068214⟩,
⟨4261,0x6f5f6a5ac8d4de7403c019c0c806382000e607203841b00d005802b812609104401f40e206002f012408c016,35,0x18a885107fd073016081cc88c003b833841e788d2078a429410a07b012ce1f383e7892e1b8c38687350e7114e021c87b58f5a0afa1f745208c630c6a18905760a69⟩,
⟨4183,0xdebebd81d60e9054824c122059,81,0xc52183e309c46007100e3c1b8836686fd14aa295c39990a50cf80b983b5073b20ae18d445e103c18e83c547468f441de03b607510f491d083a5c74c0e961d2a41a44c60305205a31945208c1810ca1f203ee8bb6211c41803c48a6c14da1890728083d17dc353c6ac8d691ad435b06610a7010e43e0043b087e1ed63d9c5378f5a1ada3da43468df91ae03db05389016148c318c5760a69⟩,
⟨4263,0x1bd7da96b235360e607203841a209304881c40d005802b812406e00a,18,0x7ea858c01d01ff400281510cac3f9c336864b0d9a1bf452a8a570e6638185380f6b⟩,
⟨4265,0xdeb83e41d60e105c02c014009304881c40d006002c015c09e049,53,0x10a50f7422f03e7903c1e2a3a347a20ea21d082b7474b8e981d2c3a5418281002074039c002817d1fd2054433686941c0c21c87ad0d6d18ca318c853857d0fba2bb0534909a1ed23db061f8bee17a83e0043b087e1ed629bc53890161ece35c06ac8d4f⟩,
⟨4266,0x1bd707c83ac1c20b8058028012609103881a00c005802b8140092046,51,0x42943dd08bc0f9e40f078a8e8d1e883a887420add1d2e3a6074b0e95060a040081d00e7000a05f47f481511c0c21c87ad0d6d18ca318c853857d0fba2bb0534909a1ed23db061f8bee17a83e0043b087e1ed629bc53890161ece35c06ac8d4f⟩,
⟨4267,0xdeb83e41d60e106802a414009304881c40c00570248118012007,44,0x214a1ee845e07cf20783c547468f441d443a1074b8e981d2c3a5456e9069060a04000738bee1a9e35644390f8010ec21f87b58f671ae029bc7ad0d6d1ed23db05389016148c15f43ee8c6518c62bb0534817d⟩,
⟨4267,0x1bd707c83ac1c20d006783341520a004982440e206002b812408c009,51,0x6781cc83c5073017a43d80a0d13c422f03e7096712c640f078a8e8d1e883a5c74c0e9615ba41a41828042007c011000190ab02fa09f84de86241b7e21c87b58f671ae03d686b6909a1ed23db05389016187e2fb85ea0a4618ca318c5760a69⟩,
⟨4268,0x37af9d0070837c19e07602c015c08c037,5,0x2d7078a0b2c59987ba⟩,
⟨4269,0x43a0ee07303781a00cf065032012604e,6,0x37e08e31dea3b744970a6d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨4270,0xdebe6884380ec070834019a0ca06202a414009304881c40d0058026012407000a,12,0x7300c2058a9098060a1b308348eef1d2a18905760a69⟩,
⟨4263,0x6f5c1f20eb07083201520a004982440e206803001600ae046,49,0x58e118042b067090ad215c19a40a710ab0d9a1a488550e061ad235a866108721eb435b42bf8624214e15f43ee909a1ed230fc5f70bd41f0021d843f0f6b14de35646a786fd215229185d28c6315d829a43468f6c14e240587b38d70⟩,
⟨4263,0x37afaf607583841900a9050024c12207103401800b0057,51,0x3d1074b103c20d222f018280b720d01ff400182e50ce204308538c6510e041142bf857d0fba09f84de862418c62bb05348db21cba353c6ac88721ef629c07c0087610fc3dac7b38a6f1eb435b484d0f69187e2fb85ea068d1ae03db05389016⟩,
⟨4265,0x37ae10007c83ac1520a004982440e205802b812408e038,40,0x1e883a5881e106911780c1405b90680ffa000c1728671021809f84de8c6315d829a46d90d4f1ab229c04390f8010ec21f87b58f671ae029bc7ad0d6d21343da47b60a71202c30fc5f70bd4⟩,
⟨4266,0xdeb89981f20eb07082a414009304881c40d005802b8140092037,50,0x160060511282cf86170b6d16e225cc4708ed51e763af07598add1d323a6074a830501d0040081d00e7000a05f47f48151215216882bf892e0c4837987030d591eb435b484d0f691ed829c480b0c3f17dc2f505d28a4618ca318c5760a69⟩,
⟨4267,0xce8067816e0a004981840be057,7,0xf081ed87ba14cc318c5760a69⟩,
⟨4268,0x6f5f3a00b805b828012606803081600ae050024811806c00a,27,0xf2c1e281dd165618142bb8894059642ac7628ea71d2a0394070903a000a3fa40a88a6614d618906318aec14d237187030f5a⟩,
⟨4263,0x1bd7d7b03ac1c20c8054828012609103881a00b0057,53,0xf441d2c40f083488bc060a02dc18e07fd000642a4338810c215842748550c6510e041043f98697214e09f84de86241cba353c6ac88721ef629c07c0087610fc3dac7b38a6f1eb435b484d0f69187e2fb85ea068d1ae03db05389016174a318c5760a69⟩,
⟨4265,0x1bd707c83ac1520a004982440e205802b812408e038,32,0x117802dc63587fd000642a4338810c04fc26f46318aec14d2353c6ac8a7010e43e0043b087e1ed63d9c6b80a6f21343da47b60a71202c30fc5f70bd4⟩,
⟨4266,0x37ae0e904981c40b4057,72,0xcce1ff4299058c08140b2c20110ab1d4e3a54080103a000a3fa432510a910e015fc31690410d2e30602be878c1a76429c3120e061c6e394072e883d1a9e356467a8a6d14d83dec5380f8010ec21f87b58f6714de2e946318aec14d2420c82b902c213430fc5f70bd40d1a37e411a0f581eb435b47b4879314dc35c07b60a71202c02580ba0db2⟩,
⟨4268,0x1bd7d926bdb58f9d007d03c41dc0ec07483981c80b0054824c0b0049,20,0x208430602be87c80fba41044380bb61cba20f47bd8a701f0021d843f0a6f174a318c5760a69⟩,
⟨4270,0xdebed4b591a9bce807803381900c704001cc0e407083601600ae050024c12208803e81c40c0051024811806e007,10,0x7e90a5078a1ee850686fd0f9e259c34a0733⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<67 then (if page<33 then (if page<16 then (if page<8 then (if page<4 then (if page<2 then (if page<1 then 0x7200e001b8036006a00d0019803200624098018002f005c00b4016002b1f4400a87ce00290050009c01300250048008c01110280042008000f801e003a007000d80190030005c00b00150028004c81d9038207200480088010001e0038006800c001600280048008000e00180028004000600080008000 else 0xe201c0037806e1f9401b4036006b00d401a4034102700ce0198032806400c60188030806000be017880f005d203a407002e005b00b4016402c005700ac403c02a805400a601480288050009e01387dd804d0098012c02500490090011c02300450088010c0210041008000fc01f003d20ca00f001d803a) else (if page<3 then 0x148028c05100a10140027c804809e013a02707cf809b01343e7404c8098012e025404a009301240244048008f011c0234046008b0114022404410101ff4021c0430f96010a41a004200831f220208040808000fe01f803e807c201c01ec03d007900f001dc03b007500e840ac039906720c835880990072 else 0x1b2036006b80d601aa035006980d201a2034006780ce019a033006580ca0192032006380c6018a031006180c20182030005f80be017a02f005d9006017402e405c00b7016c40047f48fe7016a02d005980b2016202c08020fba1fd002bc0570433015a02b07fe80ab015441f00548fd60150029c05300a5)) else (if page<6 then (if page<5 then 0x21503ee4088103a021e0438086810c021642b88479035021404240840107020c0414082105402060408080810001fe03f807e80fc01f603e884200f901f003dc07b00f501e803cc07900f101e003bc07700ed01d803ac07500e901d0039c07300e52048039007180e201c2038006f80de01ba037006d80da else 0x29642300a5104b029205200a38146028a050c7c781420282050009f813e027a04f009d813a027204e009b8136026a04d080401331ff804c4098012f025c04b4096012b1f5804a80948128024e04980928124024604880908120023e047808e811c0236046808c8118022e045808a81141f46044c0890111) else (if page<7 then 0x30206000bf817e2116413884c106d20ee41a884f9083214605f40be017b02f405e40bc017702ec05d40b9817202e205c00b7816e02da05b00b5816a02d205a00b3816602ca05900b1816202c205800af815e02ba05700ad815a02b205600ab815602aa05500a9905320b205480a88150029e05380a6814c else 0x37406e40dc01b7036c06d40da01b3036406c40d801af035c06b40d601ab035406a40d401a7034c06940d201a3034406840d0100b033e06780ce819c033606680cc8198032e06580ca8194204240bc539109a032606480c88190031e06380c6818c20b8062c0c51040031206200c38186030a06100c18182))) else (if page<12 then (if page<10 then (if page<9 then 0x3f607e80fc81f803ee07d80fa81f403e607c80f881f003de07b40f601eb03d407a40f401e703cc07940f201e303c407840f001df03bc07740ee01db03b407640ec01d703ac07540ea01d303a407440e801cf039c07340e601cb039407240e401c7038c07140e201c3038407040e001bf037c06f40de01bb else 0x46a41788160234046608c81188fa1046008bc117022d045808ac11502290450089c1130224044608881108220043e08787d5021d043841d810d821a0432086010b82161f1008541940214042608481088210041e0838106820c041608281048208040e0818102820404060808100820003fe07f80fe81fc) else (if page<11 then 0x4e009bc137026d04d809ac13502691f4809a00ba0fe304ce0998132826404c60988130826004be097812e825c04b6096812c8fe104b0095c12b025504a8094c129025104a0093c127024d0498092c12502491fd609201238246048a091012182420482090011f823e047a08f011d823a047208e011b8236 else 0x55a0ab015582aa05520aa015382a6054a0a9015182a205420a8014f829e053a0a7014d829a05320a6014b8296052a0a50149829205220a40147828e051a4254146028b20d80a2814482881f640a1c143028505080a0c1410281050009fc13f027d04f809ec13d027904f009dc13b027504e809cc1390271)) else (if page<14 then (if page<13 then 0x5d40ba417402e705cc0b9417202e305c40b8417002df05bc0b7416e02db05b40b6416c02d705ac0b5416a02d305a40b4416802cf059c0b3416602cb05940b2416402c7058c0b1485282c405860b08160908605800afc83302be057a0af015d8fd305740ae415c02b7056c0ad415a02b305640ac415802af else 0x64a0c90191832206420c8018f831e200e0c7418e031b06340c6418c0317062c0c5418a107006260c481888310061e0c38186830c06160c281848308060e0c18182830406060c087c90fff06020c0080602ff05fc0bf417e02fb05f40be417c02f705ec0bd417a02f305e40bc417802ef05dc0bb417602eb) else (if page<15 then 0x6c20d801af835e06ba0d701ad835a06b20d601ab835606aa0d501a9835206a20d401a7834e069a0d301a5834a06920d201a38346068a0d101a1834206820d0019f833e067a0cf019d833a06720ce019b8336066a0cd0199833206623fcc1981074065e0cb8196832c20040cac19503291f680c9c193102d else 0x73c0e741ce039b07340e641cc0397072c0e541ca107d07260e481c88390071e0e381c6838c07160e281c48388070e0e181c2838407060e081c0838006fe0df81be837b06f40de41bc037706ec0dd41ba037306e40dc41b8036f06dc0db41b6036b06d40da41b40f8c06ce3f6c1b30fde06ca0d901b18362)))) else (if page<24 then (if page<20 then (if page<18 then (if page<17 then 0x7b80f6c1ed03d907b00f5c7fc03d607aa0f501e983d207a20f401e783ce079a0f301e583ca07920f201e383c6078a0f101e183c207820f001df83be077a0ef01dd83ba07720ee01db83b6076a0ed01d983b207620ec07e883af075c0eb41d603ab07540ea41d403a7074c0e941d203a307440e841d0039f else 0x832106020b8416082a10502098f8508241044208040f081c1034206040b081410242040407080c3f40202840408061008200840007fe0ff824783fd07f80fec1fd03f907f00fdc1fb03f507e80fcc1f903f107e00fbc1f703ed07d80fac1f503e907d00f9c1f303e507c80f8c1f103e107c00f7c1ef03dd) else (if page<19 then 0x8b0115c22b045508a8114c229045108a0113c7ea844e089a1130225844a089211202238446211a1114222044308841104220043f087c10f421e043b087410e421c0437086c10d421a0432086210c0217842e085a10b0215842a085210a02138426084a109021184220842108020f841e083a107020d841a else 0x92c3e6824a90340928124c249049109201238246848c091612282448488090e1218242848409061208240848008fe11f87ee847d08f811ec23d047908f011dc23b047508e811cc239047108e011bc237046d08d811ac235046908d0119c233046508c8118c231046108c0117c22f045d08b8116c22d0459)) else (if page<22 then (if page<21 then 0x9aa135026984d209a2134026784ce099a133026584ca0992132026384c6098a131026184c2212e130426004bf097c12f425e04bb097412e425c04b7096c12d425a04b3096412c425804af095c12b425604ab095412a025384a6094a129025184a2094240dc250049e093e127424e049b0934126424c0497 else 0xa36146828c85180a2e145828a85140a261448288850f0a1c1434286050b0a14142428405070a0c13cc28285040a06006828004ff09fc13f427d84fa09f213e027b84f609ea13d027884f009de13b827684ec09d613a827484e809ce139827284e309c4138427004df09bc137426e04da09b2136026b84d6) else (if page<23 then 0xaa8154c2a905510aa0153c2a7054d0a98152c2a505490a90151c2a305450a88150c2a105410a8014fc29f053d0a78427029d853a0a7214e029b81ee0a6c14d429a05330a6414c4298109b10663f347e5852f0a5c4264296852c0a5614a829485280a4e149829285240a46148829085200a3e147828e851c else 0x1ff6169081985860b0a16102c185820b0216002bf857e20de15f42be057b0af415e47e7103d1f9042747e485780aee15d82ba85740ae60ab87fb05720ae215c02b7856e0ada15b07d302250ad615a826d85690ad0159c2b305650ac8158c2b105610ac0157c2af055d0ab8156c2ad05590ab0155c2ab0555))) else (if page<28 then (if page<26 then (if page<25 then 0xb6e16d82da85b40b6616c82d890910b6016bc84085ae0b5a420882d05ac0b56051084f05aa205c16a42d405a7215216982d2903220dc168c2d105a10b40167c2cf059d0b38166c2cd05990b30165c2cb05950b28164c80c90630b2416442c8058f1fb2413082110450b1c16342c6058b0b1416242c40587 else 0xbec17d42fa05f30be417c42f805ef0bdc17b42f605eb0bd417a42f405e70bcc17942f205e30bc417842f005df0bbc17742ee05db0bb417642ec05d70bac17542ea05d30ba417442e805cf0b9c173483f05cc0b9617282e48fae0b90171c2e305c50b88170c2e105c10b8016fc2de85bc0b7616e82dc85b8) else (if page<27 then 0xc5a18b0315862a0c5218a03138ff90c4c40fc31286240c46188831085be0c403eb47f2061f0c3c187430e061b0c34186430c06170c2c3fb830a86140c263fb43090f9e0c203e80307860e1fd41834306060b0c14182430406070c0c181430206030c04180430005ff0bfc17f42fe05fb0bf417e42fc05f7 else 0xcd819ac33506690cd0199c33306650cc8198c33106610cc0197c32f065d0cb8196c32d06590cb0195c32b06550ca8194c32906510ca0193c327064d0c98192c32506490c90191c32306450c88190c32106410c8018fc31f063d0c7818ec31d06390c7018dc31b06350c6818cc7f886320c6218c0317862e)) else (if page<30 then (if page<29 then 0xd4a410435210600d46423835106a11fcc412485606110d401a7c34f069d0d381a6c34d06990d301a5c34b06950d281a4c34906910d203e28347868e0d1a1a30345868a0d101a1c34306850d081a0c34106810d0019fc33f067d0cf819ec33d06790cf019dc33b06750ce819cc33906710ce019bc337066d else 0xdc21b8036f86de0dba1b7036d86da0db21b6036b86d60daa1b5036986d20da21b4036786ce0d9a1b307ed06cb0d9440a425486c90d901b1c3630fc40d8a1b1036186c20d821b0035f86be0d7a1af035d86ba0d721ae035b86b60d6a1ad035986b20d621ac035786ae0d5a1ab035586aa0d521aa035386a6) else (if page<31 then 0xe3c405c38e871c0e361c6838c87180e2e1c5838a87140e261c4838887100e1e1c38386870c0e161c2838487080e0e1c1838287040e061c0838087000dfe1bf837e86fc215a1bec37d06f90df01bdc37b06f50de81bcc37906f10de01bbc37706ed0dd81bac37506e90dd01b9c37306e50dc81b8c7f906e2 else (if page<32 then 0xeb61d683ac900a0eb01d5c3ab07550ea81d4c3a907510ea01d3c3a7074d0e981d2c3a50fa80e921d203a387460e8a1d103a187420e821d0039f873e0e7a1cf039d873a0e721ce039b87360e6a1cd039987320e621cc0397872e0e5a1cb0395872a0e521ca03938726200a1c9439207230e441c84390071f else 0x209e41483c7878e0f1a1e303c5878a0f12415c3c407870f0c1e143c207830f0441fc3c087800efe1df83be877c0ef642983bd10940ef21de03bb87760eea1dd03b987720ee21dc0855876f0edc42a83b6876c0ed61da885387690ed01d9c3b307650ec81d8c3b107610ec01d7c7df909221261d783ae875c)))))) else (if page<50 then (if page<41 then (if page<37 then (if page<35 then (if page<34 then 0xf941f243e40fb30f8e1f183e287c41fd81f0c3e107c10f801efc3df07bd0f781eec7d287ba0f721ee03db87b60f6a1ed03d987b20f621ec03d787ae0f5a1eb03d587aa0f521ea03d387a60f4a1e903d187a20f421e803cf879e0f3a0df03ce079b0f341e643cc07970f2c1e543ca07930f241e4404b0790 else 0x1fc4200840088000ffe3ef83ff07fd0ff81fec7ee10560ff41fe43fc07f70fec1fd480d07f40fe61fc83f887f00fde1fb83f687ec0fd61fa83f487e80fce1f983f287e40d121f8c3f107e10fc01f7c3ef07dd0fb81f6c3ed07d90fb01f5c3eb07d50fa81f4c7c987d20fa21f403e787ce0f9a1f307ca87cb) else (if page<36 then 0x210e20f441e083b10743e2441c8838106e20d841a8834106420c4418082f105c20b4416082b105420a44140827104c20944121036104620884108820103e207840e881c1036206840c90851030422440b8816102a2050409881210222040407880e101a2030405880a101220204038806100a20104019062 else 0x10e821cc438887010de3eac437086d10d821ac435086910d0219c433086510c84154431886210c2218042f885e10ba2170851085b10b4216442c085710ac215442a0853209421484288850109e2138426884c109621284248848108e41e07db08461f6e41604228844108621084208840107e41d441f1080)) else (if page<39 then (if page<38 then 0x116422c445808af115c22b445608ab115422a445408a7114c229445208a311442284450089f113c422044e889c1136226844c8898112e225844a8894112622484488890111e2238824088d1118222c445088911103e6444308851108220c4410881110021fc43f087d10f821ec43d087910f021dc43b0875 else 0x11dc23b447608eb1f9e23a847488e811ce239847288e411c6238847088e011be237846e88dc11b6236846c88d811ae235846a88d41ae24088469902311a4234446808cf119c233446608cb1194232446408c7118c231446208c31184230446008bf117c22f445e08bb117422e445c08b7116c22d445a08b3) else (if page<40 then 0x12583ee0495892a125224a04938926124a249049189221242248048f891e123a247048d891a1232246048b8916122a2450489891212222440487890e121a2430485890a121224204838906120a241048189021202240047f901311fc23f447e08fb11f423e447c08f711ec23d447a08f311e423c447808ef else 0x12cc25947d8896412c625884b08960203614044af895e12ba25704ad895a12b225604ab895612aa25504a9895212a225404a7894e129a25304a5894a129225204a38946128a25104a1894212823fc04a0093f127c24f449e093b127424e449c09371f5224d849a8934126624c84988930125e24b87da892d))) else (if page<45 then (if page<43 then (if page<42 then 0x134426844d0099f133c26744ce099b133426644cc0997132c26544ca0993132426444c8098f131c26344c6098b131426244c40987130c26144c20983130426044c0097f12fc25f44be097b12f425e44bc097712ec25d44ba097312e425c44b8096f12dc25b44b6096b206225a8835896920e625a04b39011 else 0x13b83f144ed89da13b240544ec09d713ac27544ea09d313a427444e809cf139c27344e609cb139427244e409c7138c27144e209c3138427044e009bf137c26f44de09bb137426e44dc09b7136c26d44da09b3136426c44d809af1f0c26b84d68fc013583ef07c689ab135426a44d409a7134c26944d209a3) else (if page<44 then 0x1434286450c0a17142c285450a0a13142428445080a0f141c28345060a0b20e428285048a08140e28185028a04140628085008a0013fe27f84fe89fc13f627e84fc89f813ee27d84fa89f413e627c84f88f9713e027bc4f709ed13d827ac4f509e913d0279c4f309e513c8278c4f109e113c0277c4ef09dd else 0x14a229405278a4e149a29305258a4a149229205238a46148a29108508a43148429045200a3f147c28f451e0a3b1fea3fd051d0a39147028dc51b0a351bf241e88349043146828cc5190a3114603e605178a2e145a28b05158a2a145228a05138a26144a41845120a23144428845100a1f143c287450e0a1b)) else (if page<47 then (if page<46 then 0x15062a085408a8014fe29f853e8a7c14f629e853c8a7814ee29d853a8a74205429cc538887214e029bc7e38a6e14da29b084b105b14d6411c850109014d440f8838888720be29a453410502148299c8128a6614ca29905318a6214c2298052f8a5e14ba297052d8a5a14b2296052b8a5614aa29505298a52 else 0x15842b045600abf157c2af455e0abb15742ae455c0ab7156c2ad455a0ab315642ac45580aaf155c2ab45560aab15542aa45540aa7154c2a94552100315462a885508aa0153e2a7854e8a9c15362a6854c8a98152e2a5854a8a9415262a485488a90151e2a385468a8c15162a285448a88150e2a185428a84) else (if page<48 then 0x16002bfc7e30afe15fa2bf057d8afa15f22be057b8af615ea2bd05798af215e22bc05778aee15da2bb05758aea15d22ba05738ae615ca2b905718ae215c22b8056f8ade1fde2b7456e0adb15b42b6456c0ad715ac2b5456a0ad315a42b445680acf159c2b3480f8acc15962b285648ac8158c2b145620ac3 else (if page<49 then 0x167c2cf459e0b3b16742ce459c0b37166c2cd459a0b3316642cc47cd8b30165e2cb85968b2c16562ca85948b2820f22c9c5930b2516482c8c5910b2116402c7c58f0b1d16382c6c58d0b1916302c5c58b0b1516282c4c5890b1116202c3c5870b0d16182c2c5850b0916102c1c5830b0516082c0c5810b01 else 0x16ee2dd85ba8f8716e82dcc5b90b7116e02dbc7e60b6e1f862db45b60b6b1f842da85b48b6816ce2d985b28b6416c62d885b08b6016be2d785ae8b5c16b62d685ac8b5816ae2d585aa90001f202d505a98b5216a22d405a78b4e169a2d305a58b4a16922d205a38b46168a2d105a18b4220402d045a00b3f))))) else (if page<58 then (if page<54 then (if page<52 then (if page<51 then 0x17642ec45d80baf175c3ef45d68bac17562ea88180ba917503f485d38ba6174a2e905d18ba217423e9c5d00b9f173c2e745ce0b9b17342e645cc0b97172c2e545ca0b9317242e445c80b8f171c2e345c60b8b17142e245c40b87170c2e145c20b8317042e045c00b7f1fa82df85be8b7c16f62de85bc8b78 else 0x17d82fac5f50be917d02f9c5f30be517c82f8c5f10be117c02f7c5ef0bdd17b82f6c5ed0faf17b22f605eb8bd617aa2f505e98bd217a22f405e78bce179a2f305e58bca17922f205e38bc6178a2f105e18bc209c82f045e00bbf177c2ef45de0bbb17742ee45dc0bb7209a2ed882210461f282ed45da0bb3) else (if page<53 then 0x201a309c6130c251848308c6110c211840307c7c70ff709e4307860e8c1c1836306860c8c18182e305860a8c14182630486088c10181e30386068c0c181630286048c08180e30186028c04180630086008c0017fe2ff85fe8bfc17f62fe85fc901217f02fdc5fb0bf517e82fcc5f90bf117e02fbc5f70bed else 0x18c0317c62f0c5d18b8316c62d0c5918b0315c62b0c5518a8314c6290c5118a0313c6270c4d1fbe31302880c4b189431246240c47188c31147ff0c44188631085638fc118823f946200c3f187c30f461e0c3b187430e461c0c37186c30d461a0c33186430c46180c2f185c30b46160c2b185430a42810c28)) else (if page<56 then (if page<55 then 0x193a327064d8c9a1932326064b8c96192a32506498c92192232406478c8e191a32306458c8a191232206438c86190a321080a0c83190432046400c7f18fc31f463e0c7b18f431e463c0c7718ec31d463a0c7318e431c46380c6f18dc31b46360c6b18d431a4634103c18ce31986328c641f60318c6310c61 else 0x19b4336466c0cd719ac335466a0cd31f1633486688cd0199e33386668ccc199633286648cc8198e33186628cc4198633086608cc0197e32f865e8cbc197632e865c8cb8196e32d88288cb5196832cc6590cb1196032bc6570cad195832ac6550ca91fc032a06538ca6194a32906518ca21942328064f8c9e) else (if page<57 then 0x1a30345c68b0d151a28344c6890d111a20343c27e0d0e1a1a34306858d0a1a1234206838d061a0a34106818d021a02340067f8cfe19fa33f067d8cfa19f233e067b8cf619ea33d06798cf219e233c06778cee19da40606760ceb19d433a46740ce719cc33946720ce319c433846700cdf19bc337466e0cdb else 0x1fae35546aa0d531aa435446a80d4f1a9c35346a60d4b1a9435246a40fd820f6351c6a30d451a88350c6a10d411a8034fc69f0d3d1a7834ec69d0d391a7034dc69b0d351a6834cc6990d311a6034bc6970d2d1a5834ac6950d291a50349c6930d251a48348c6910d211a40347c68f0d1d1a38346c68d0d19))) else (if page<62 then (if page<60 then (if page<59 then 0x1b2a36506c98d921b2236406c78d8e1b1a36306c58d8a1b1236206c38d861b0a36106c18d821b0236006bf8d7e1afa35f06bd8d7a1af235e06bb8d761aea35d06b98d72202c35c06b78d6e1ada35b06b58d6a1ad235a06b38d651ac8358c6b08d601abe357882e908a1aba35706ad8d5a1ab235606ab8d56 else 0x1baa37506e98dd21ba237406e78dce1b9a37306e58dca1b9237206e38dc61b8a37106e18dc21b8237006df8dbe1b7a36f06dd8dba1b7236e06db8db61b6a36d06d98db21b6236c06d78dae1b5a36b06d58daa1b5236a06d38da61b4a36906d18da21b4236806cf8d9e1b3a36706cd8d9a1b3236606cb8d96) else (if page<61 then 0x1c2c385470a0e131c2438447080e0f1c1c38347060e0b1c1438247040e071c0c38147020e031c0438047000dff1bfc37f46fe0dfb1bf437e06fb8df61bea37d06f98df21be237c06f78dee1bda37b06f58dea1bd237a06f38de61bca37906f18de21bc237806ef8dde1bba37706ed8dda1bb237606eb8dd6 else 0x1cac395472a0e531ca439447280e4f1c9c39347260e4b1c9439247240e471c8c39147220e431c8439047200e3f1c7c38f471e0e3b1c7438e471c0e371c6c38d471a0e331c6438c47180e2f1c5c38b47160e2b1c5438a47140e271c4c38947120e231c4438847100e1f1c3c387470e0e1b1c34386470c0e17)) else (if page<64 then (if page<63 then 0x1d2c3a5474a0e931d243a447480e8f1d1c3a347460e8b1d143a247440e871d0c3a147420e831d043a047400e7f1cfc39f473e0e7b1cf439e473c0e771cec39d473a0e731ce439c47380e6f1cdc39b47360e6b1cd439a47340e671ccc39947320e631cc439847300e5f1cbc397472e0e5b1cb4396472c0e57 else 0x1dac3b5476a0ed31da43b447680ecf1d9c3b347660ecb1d943b247640ec71d8c3b147620ec31d843b047600ebf1d7c3af475e0ebb1d743ae475c0eb71d6c3ad475a0eb31d643ac47580eaf1d5c3ab47560eab1d543aa47540ea71d4c3a947520ea31d443a847500e9f1d3c3a7474e0e9b1d343a6474c0e97) else (if page<65 then 0x1e2c3c5478a0f131e243c447880f0f1e1c3c347860f0b1e143c247840f071e0c3c147820f031e043c047800eff1dfc3bf477e0efb1df43be477c0ef71dec3bd477a0ef31de43bc47780eef1ddc3bb47760eeb1dd43ba47740ee71dcc3b947720ee31dc43b847700edf1dbc3b7476e0edb1db43b6476c0ed7 else (if page<66 then 0x1eac3d547aa0f531ea43d447a80f4f1e9c3d347a60f4b1e943d247a40f471e8c3d147a20f431e843d047a00f3f1e7c3cf479e0f3b1e743ce479c0f371e6c3cd479a0f331e643cc47980f2f1e5c3cb47960f2b1e543ca47940f271e4c3c947920f231e443c847900f1f1e3c3c7478e0f1b1e343c6478c0f17 else 0x3e107c18f821f023e007bf8f7e1efa3df07bd8f7a1acc3de47bc0f771eec3dd47ba0f731ee43dc47b80f6f1edc3db47b60f6b1ed43da47b40f671ecc3d947b20f631ec43d847b00f5f1ebc3d747ae0f5b1eb43d647ac0f57))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank7314) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank7314]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank7314]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank7314]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank7314]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank7314]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank7314]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank7314]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank7314]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank7314]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank7314]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank7314]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank7314]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank7314]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank7314]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank7314]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank7314]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank7314]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank7314]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank7314]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank7314]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank7314]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank7314]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank7314]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank7314]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank7314]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank7314]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank7314]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank7314]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank7314]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank7314]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank7314]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank7314]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank7314]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank7314]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank7314]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank7314]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank7314]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank7314]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank7314]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank7314]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank7314]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank7314]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank7314]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank7314]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank7314]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank7314]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank7314]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank7314]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank7314]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank7314]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank7314]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank7314]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank7314]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank7314]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank7314]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank7314]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank7314]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank7314]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank7314]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank7314]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank7314]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank7314]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank7314]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank7314]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank7314]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank7314]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 47, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank7314]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<4271) : wantedMask i=outRhs i := by
  by_cases hh33 : i<2112
  · by_cases hh16 : i<1024
    · by_cases hh8 : i<512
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
            · have h := outPg448 ⟨i-448,by omega⟩
              rw [show 448+(i-448)=i by omega] at h
              exact h
      · by_cases hh12 : i<768
        · by_cases hh10 : i<640
          · by_cases hh9 : i<576
            · have h := outPg512 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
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
        · by_cases hh14 : i<896
          · by_cases hh13 : i<832
            · have h := outPg768 ⟨i-768,by omega⟩
              rw [show 768+(i-768)=i by omega] at h
              exact h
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
    · by_cases hh24 : i<1536
      · by_cases hh20 : i<1280
        · by_cases hh18 : i<1152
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
            · have h := outPg1216 ⟨i-1216,by omega⟩
              rw [show 1216+(i-1216)=i by omega] at h
              exact h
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
            · have h := outPg1472 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
      · by_cases hh28 : i<1792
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
            · have h := outPg1728 ⟨i-1728,by omega⟩
              rw [show 1728+(i-1728)=i by omega] at h
              exact h
        · by_cases hh30 : i<1920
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
  · by_cases hh50 : i<3200
    · by_cases hh41 : i<2624
      · by_cases hh37 : i<2368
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
            · have h := outPg2304 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
        · by_cases hh39 : i<2496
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
            · have h := outPg2560 ⟨i-2560,by omega⟩
              rw [show 2560+(i-2560)=i by omega] at h
              exact h
      · by_cases hh45 : i<2880
        · by_cases hh43 : i<2752
          · by_cases hh42 : i<2688
            · have h := outPg2624 ⟨i-2624,by omega⟩
              rw [show 2624+(i-2624)=i by omega] at h
              exact h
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
    · by_cases hh58 : i<3712
      · by_cases hh54 : i<3456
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
            · have h := outPg3392 ⟨i-3392,by omega⟩
              rw [show 3392+(i-3392)=i by omega] at h
              exact h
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
            · have h := outPg3648 ⟨i-3648,by omega⟩
              rw [show 3648+(i-3648)=i by omega] at h
              exact h
      · by_cases hh62 : i<3968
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
            · have h := outPg3904 ⟨i-3904,by omega⟩
              rw [show 3904+(i-3904)=i by omega] at h
              exact h
        · by_cases hh64 : i<4096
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<3973, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534) j)) : ∀ i<4271, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  exact U25CarryPilot.exactCore
