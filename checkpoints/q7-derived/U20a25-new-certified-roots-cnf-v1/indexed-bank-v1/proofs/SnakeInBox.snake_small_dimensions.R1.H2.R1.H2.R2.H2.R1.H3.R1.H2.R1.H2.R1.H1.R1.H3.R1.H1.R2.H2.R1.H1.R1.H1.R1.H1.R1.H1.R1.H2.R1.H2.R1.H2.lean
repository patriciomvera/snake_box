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
    let pair : Nat × Nat := if page<67 then (if page<33 then (if page<16 then (if page<8 then (if page<4 then (if page<2 then (if page<1 then (0x1af143c031e0502318a0180402018180602713402082608020208070c0b031409081804031507022d33fb01b7301805042d33fb01b33d08071007032d34887136082e020208070c04110d0201872d5b2d328b01c818100f0306300f350e0335db7c03240428190c080201af220705020a0201100c0a031b02a201994020010f040b090332dc01cf02051a01040a080301872d02a52d32a8045c35080433ac4c3303020202020610010b0c0418031d07090309070203cd0818080808040808020425040c030306070201af260a0c1a05042d33cf01800608140d2508053793010603d5010603d1010603cd010603c9010603c5010603c02010030436ff1424070508060301c4110c0c030d0c070503120b050b0305040309010205020031be018602010183010101e0100807040201f008040341050104b43284380c0228060103ad010503a9010503a5010503a038040321050131cc201805057a0414080103c5010503b038040311050135ee40163949050201952b3906040301952b3b04180d060101c020100f040201c0201c030905011001d70a0e10080706080101c020100807050601338c04852010080604070130fa105720600a0e09070f03030c0132c2010204c501020185010236e33c0b091e050215010233dc0201800a040232ec01030189010334c45a2656040378010408010331e801800604040201c02018070302040700,518) else (0x2a301af1237040401c130070718050201f00807030401f009060315050236e605300f0913060260019007080c0431010f0f0a02318a7b085d01180603318a0180600117010e070232d05c643e0d050201c01b24030337241b0a0e0c0603348601893a031a1c030c080201c01728030332c202e901bd0226050302a72801980f040602a728019f08300523070302eb308503bf672107060301c0211806040301e535b1020533b1028024030433d804420201930a1a0704338d03d831070319010408090271018007071206060201d72803050c050101c020100304019f2127090f0309070133e5040801c804023801022001032d33b1040c04080601290f0a3f1b200e021801023001031010020204872f8503ef04033c0c070208010233e5091728030185060333e50642030e7706033c01031c01030c010333d21c030c0d1c01840b04080a0133982c400c04030c3d080203db2fb103a310542018070234af01f807033d045108080204b5328a431d14040f05070901060101061ad20202061ad102023c01022f31dd019f41100f03650803202002021c0102300103101002020c0102380103180103080802020404020132d2018060070c054807022d33d901e003071b028301ce12100107074109023192740c2f18192807022d5b2d32d357200937390f202103050e00,492)) else (if page<3 then (0x801020420020133e504087418251f0701318a0180400f08211b0701318a0180410e08220602318a0180370a1f18011a080133d161163804022d32cf018060170b2d0702318a0180410e082418070102e81f0243061203031509013001cf12120c30060201e0130c032d0502160a08781f28060232d45806620f0f21070202eb33ab0a43330a0509080301c137020433f93006087801073208090436a05f20010707060332c401e7070308050401f1070106040301c126140304713e032316010410080201f80702045729040f05030d070202d001072d02a5318a01cf08210603019f301118040336de2419040612060302ff30f9310197380906030a430a290a0702050306070b0204b532ae380505120106080204872f8503ea0c38050336f60c1424040302d2318a2501aa0821060436a01f3c071905170304140a012f9002f8041f14240f1a130901318a01801f22162209070201c00f111f0311060101b11ac6020201b31ac50202328804018303024001023001020801020410020136da180206039b142904061e060204b531eb1f241c1c0401170c0a0236da210403350309070233845020470917091f080332f004af08070907060336bf3c0417210304050802328a5a03030117010207090301db100e01020304020f09010e01012f30871b028301804e121001460a0201e00b0c080339060201e001100a0438060233d43003040c1430070231b83720206901260702319248200807063218191f0a0201c027020431c61b213807180818080302ea6018072612180c050900,574) else (0x2e7010702e3010702df010702da010702d720100806010181070101e0100807040201e0100e030301e018020401f008060141050101c0300807040201c0300e030301c038020401f008060121050131f5150f111509016918090101bb25020401c0201807040201c0201e030301c038020401e018060111050130030606150c060101c020100f040201c0201e030301c030020401e0100e01090501042c040802051d070202b1396c0a410203100a040a0101c02010080703060101b2101707110c0202030c0a0230b630024e304f050408100212040d0202ea6c0a4102030407050a0202060d00018701865b32f6106c0c0b61090101b3018733bd14532450070136de080c18040236de180c084805012d30b51b01ff0180520e0b0512450b0136da0c0c030336e30305071c4406011b02834e01890910030c080301e0100807040301d709100b040341070110100202180103080802021c01030c0103040440030136e308040321050203a41804031105021b02834e018909100f03023f0a0131b87710390f083c070132a420018040010f0f050c330a0136da0c09032409062d080132f003a641071424060301b7091f030414040b0d0818060232f003e7071818110f070201c11e11010e0502338d03ca0f09010e29072409012d33f901df11010e060301c03008070321060101b11ab6020201b31ab502024001022020050300,515))) else (if page<6 then (if page<5 then (0x2d32d357203e0229100f3f0a02318a0180053b2001171608020a764019120f050a050202080c00308a500190180d2b10010707420b0110100202180802021e01030e010306024003010185018a2d01cb2ff0440c02018e1a02030928020e0d02090b0c110f08030f301b0136ef100807110806032c32c56801fe060c0186012f01050207220e0120010230100202380103080802023e01030e0103060220030102b201c0030c111f060201807807050905032d33ed0e01ea060105020710120b0130010220200202100102380103180802023e01031e0103060210030132f103f00e300107071308025d33af380180061111180709030601da030318010204030f0a0101c02018030401e0010e0907050d07010c010101e001170705030a0701380102180102300103101002020801023e01031e01030e020803010401013e0102202002021e0102300103101002020e0102308a01e0180d0182050338010318010308080202060202011001e0010707090711080236d1010703930107038b01070387010702ff40201008060107080002eb20100806010181060800,412) else (0x1af1435030335ed571a111028060302a301c0012f0805033e572b310707060202339f38018a2e0b0421080101c0300807031e060101b1102f03042f050309101709070435ad7e12070920060f08030e724f2906010509080301c02711030401c001060f03020430080705080201c0300f030401c038020501f0080703021c0601318a7b083d2018060202eb33b5373f0a050632db01913f030707070504180a0132f004aa0508070907070202b301c02018010611070101c0201807030e060101c11e1907140d060131b80180370c1d2406022d01e330aa0301a5363601020c290a0e071b06010b0309180f080910141a02318a01804020180c06022ed802b201803828190603318a0180600117010b070201b718082804031e625f1906010519080310570a0f40270a0e050b0a032d33af01bb25040501c020180304018a6219040113060536d6084108070506052f12063803020407080301b70a3803044601ed01a6112919060401b70a370106050301d90719040205060201c0201f030401c038020501e0180703020c060101e0011806053306022d31d301b81f09100f3a0701670b036001970809073106056001900f091f19010f0f090a0101e019040205050707010a290609060516070201c02010030401c00f18090f030607012f8502b301804020240705080130e6018040201014060233b62f0208018e08111f080301b828100f3a0701670804019f28082104042d31fd018e11411e010925410a0501c02010030432ac30507f050202090f0f0a0301cf1210030401c10629010e05060201c0201f030401c030020501e0100f030204080700,601)) else (if page<7 then (0x3a20105039f0105039b0105300c022220300c022209013e5722091f1207071f090104b5328a052b10080729080204b5328a052209100f11180902318a0180053b0f110117160901318a0180053b0f2a15070136c42b380709070f0701318a0180053b0f11180c0a090131b8770e3b0f3906022c01875c012c01cb32b80522091008071920060a1100018001011010020218010308084003012001035919fa02045b19f91e030308023e030120043c030138082003011e1ab802031e1ab7020340010308021e03010804020202021c0301103002022020020204a2010320100202380103180802025c5a33940f12300e14050a021a0e04080710110140010308020e03014004020202020c0301083802022020020204a2010320180202300103101002023001031008080301400103200103211ab20204231ab11e020605014001032004020202020403014a201f03026a100f0109050061480c0305071d1807420f0f410d0101e0100807033e060101e01002050180610f080705060201e0100f030401e018020501f0080703023c080700,402) else (0x100c04030101c020100c0305014001032001031002020d0400018060100c03033e07012d32cf0180610f18060233d1611b0c0402018060100c030906022d32cf7b083825220703018060100f04040180601c030502b301f0020601807002065101801f030601e0100c030306380701038c0c35030536eb010603ad010603a8010603a5010603a00106039d01060398300c030918060133af02a0071504403b0908030904140d0101c708111c0311060101c0201c03030e0601048931e1045c410c0602358f5b045c41050401c020020501c11f1c03040302fb5e021a020109070201c0201f030401fc03030608050101cf1c02181c03060402ae01aa1c0218021a02010902060c0102ae01817e03043a03d4020802b101dd021a0201090305090101c020100f03020c070034e10101019d33c602017132c30c01a3040133b40c0201a1040102a531b70202038b018702010180010160010140010130010124010122010133c601801d030110010108010101c020100f060501040101020b020001f00c03030201f00e0141040103211904030c24070103af010503aa010503a7300c02220a0600,423)))) else (if page<12 then (if page<10 then (if page<9 then (0x20010302040c0301200802020404080301023e0202202002022d31fd019f411e0109670803201e020230010310100202300103100103020e020f0400018060100e01053c07012d30b71b01fd542c5d0310180a02018060100e010906020180600d120404018060100f04040180601e0305018070020601e0100e01050438070136e9010603ab010603a6010603a30106039e01060397300e010918060101c7081107170111070101c0201e01050c060131b2018040201e0a060201c0201e010905022f864503c7041a010306080201c03e020501e01e01050408060101c00f140d030c030e080001800101700103101002027c01031c01030c044003010180010320023e030120083803014001021001020420020102a432a302020818020110300202201002023c0410030132880a02065d0c06070240010320010304020e0301400802020206080301043c020220200202201c020230010310100202300c040d0400,355) else (0x40408030103db319047051309211311223a071807110f0001e1348b0241150183060131e601022d31b9018003012f851a02c739081f7a07012f8501bb01af141d05042ed2181b516a018f031d20111018780d0138019711071805073801a807090f19100f0901770b015001901f090f1913020a0a27500c0101e0100f03023c060101e01f020501f00f03020438060134c4500a26262a0601318a1c03110c03090416025c0b0201c0300f03021c060133811076130402019e2f85038a107712060201c0300f0904023381100183030401c03f020501f00f030204180601328f200183030230a2038907030710041559060a0e0c0131e1010431c320200185040231f9200183030301c0201f03020c06012f8602b27710393f09070102a52dfe03a22071050230a302f32f090c0e6e070201c0201f0306050201c0201f05040301c03f020501e01f02051a06190302040807012f31b7027e040201a131802017097106021009000180010160200202700103101002027e01031e01030e024003010180010320010310043c0301018001032001031001030208020204043803014001021001020220020108180201103002022020020208180202201002023e0210030140040c0f0400,457)) else (if page<11 then (0x393010518040242201804024209010612060103020c36080101910705020a07072226090103da010403d6040321040132d618061940021d0701038c071801400502039318011030071207000180010135ee56394904011b02d10189200402101040030120010310023e03012001031004020202023c03011b03d12903032001031008020202060202040438030132c51b02ce7c1020050b3009012020020233986702033010020201f932914f37040334ab0104019d339007092005014001031002020201f70809010631011e080140010310041c0301028a60601f26120602348d0103400103100103019d339709080402020602020404020233f801ee020107040318080136f018110e010915070132ef4002021030020230b801c03f0355050320200202200103101010030130b61801a83f0a070106090f0a010180403f030f10060240010320020e030103db2f8502af5b045c4407020180403f090b1006022f8502bb019f1031070c070240010320040c03012f8602ac7d043c123607024001032008020232ac0180403f05021a070802020608110400,410) else (0x2801012401011e010110010130ff03e016370905013801023c0408030140010304020603013c0102380802020404020140020215040001872d0187019e2d5b2fce01af490722730c0103871c09030436e3010603a4010603a10106039c010603990106039501060390180403113006015b1206050711030924090101872d34e24803020330080436964803020c270f070336e3010603a5010603a00106039c0106039901060395010603903804060e050236960a3e050c270a0e080302eb308503f30c271107051009012c33aa1c031809131903041815400d0333aa6f1c0438191c070202eb32fb07011c1d0c04070602110804020e0820011b14024c3303020202020608040c3303020406020c040c0a01318a018708022f21180b0801038c0441060e07060236fc1d020109120309080101c0201c0303060601019f221f011707050701318a0180370a1f180a070201be1d021c010207070201c02018070302140700368f010135e1010132e30101018001016001014801014401014201012001010801010401010213020003a6010503a30105039e0105039b0105039718040242120600,422))) else (if page<14 then (if page<13 then (0x180010103f0600201200102080102024002011030020104a82802012d32cf01f8071110202108014040020278010338082003010180010340010308041c030104c001020180010340010308100202040c100301200103081802023e0208030140010320010302040403012d31aa02d423180601500803201e02023808020238010318010302060217040036e1010603a20106039f0106039a01060397010603920106038f1806011105020185018a2d01cb2ff0440c02018e1a0203090820021b02090b0c11021503301a0136a13607210119072108014001883601051c1e060418600b05018040380305019907120f1a0601051c090102eb33f60e01260a090513090101804038030501a907030e2a06060401c03b0301110502018040380704040180403e0305018078020601c0380601050c100701028d01e0453287431d020a04020c0a0c0101a320020532e101cc601d0401841e070501c1021d030432e102c901881e1a031e070336fc010801be0108241d020109120109080101c0201e010504160700018001016001010801020440150300,406) else (0x2001030801035b34ef02045b34ed01100402020e0202040c3003010a0851271f28060132ac01b0103f03020221080103b252410302400102082002012d32cf01f80711012f1f0801021e02013298710b0401205717080101872d31bc03a6483818070210010236960a3e12260a0e070232c40195220a2d02010707100a0133ac019f0202309a01c03e121372060232ef40020208380202202002022018080301081801c0030340010320020603010a08781f23050201b334c41f201b261f071c09022eef03bb4f20030506014001032004020202020419040030a201a21001c0012e01910701328a01027131e102022d31df02022eef02f04303022eef0390230302732eac03ad0204018006012ed702f4407f0401308a01c0192c7b05012f8501b301c01709220579080133a5200e127105012ed701b3019f22371806022f8501b301c01709220e700801308a01c020030631b0180202021c18030c0a6f0b0101e0180703023c060101e01807030e050201e0180705040301e01f020501f80703020c3006012ffa1001c0171803100f4609022eea1c01b27c442030012c1a290b012f85028b43250b370c02083f030608180e0103903807030e1006012f8503b479060401328801047331db047c040201c0201f030204060131d90c0804030c1f7d0804329f01067331dc037a020103180800,499)) else (if page<15 then (0x403c020220200202600103201c02023e01031e02040301018040201c030501403e020220200202600103201e02023c01031c0402027c01033c01031c0202030102fe2d31a10239413e07022d01ca31dc610403018040201e0402018931bc206f10050201f95a31cb040d610e040c09024331dc020431df407d03030180403c0303018060020401c0201c02011b060004b1010101c0201c03040201c0201e030301c03c020401e01c02010181050136dd0106039e0106039b010603920106038f0106038b1c02011130060136dd0106039f0106039a01060396010603920106038f0106038b3c0201091806012cd6067a061a05000180010134f901032d34ce020334817a2003022f34b432030318080202358f320703035d33e767190601400701338701f80a023c5f060320010308023e030101ff030e130402338701f80d3b5f050320010308043c03010233cf019e01053b060101f807030f1e05022d34ee02032f34b43a1030190600,363) else (0x10100201202004030104ac010201c03f146804024001032002021d0400328601027131dd02022d31db0180030131a21827030608070306090731a2182703060807050401050402030e0231ae271514040d02750801308601e01c030531a24206081006060870090131a23f0306081001050402040a6a0d0104892ed802ca0d1225021a02050f0e600d0159328101a30455030c1420410a0101e01c0303063806010909101a22025031080101e01c03030e050201e01c0309040301e01f020501fc0303060830060101f731b7018024040102d3319c1b0180061e060102d331b60401830403039d0106039801060394010603900106038d010603883c03030e10060102d331b7186806120c07011a0109090c0506012f8504ad0202328f01044331b6200183040231f920087b040231d9401003033299080873040231d03f050507100a060a680a0202d32eac03e0030330ff02f0704d021c060003af0102202002023c01031c0402023e01031e010302020180030120010201fe0109081305020401020240020110300201338f6007050c0c0402060c290b0101f731b7061e015b25070101fc0309191f21060140010201fc030918210502402002020401020220020108181b0300,456))))) else (if page<24 then (if page<20 then (if page<18 then (if page<17 then (0x200103020838030120010302100202040c0202080830030135ad01930a202205013e0220030134e8437e0a080d060334ad018001850e0a23060201fe0102071b1d1f07010204020235f7661f1a03031c0701400103020818030140010302100202080810030120200202021e02030134eb3f040401b80504070332ac01804708300702180802019d31910180403f090810080235ab601e22072006020f011f0b0032b2010245328702021732850180030130b201c01d0a17060478080130b201bd062421087007010283111e0f010905096a090130b201bd0624170613070230b201c32426040330a701bf0a1f0a0e09030c09032f861902b13f0a0710040b090330b201c31d28050a06022f8601a101e80a0710040b0901690b0132ed41020e020c030d0a680a012f02bb432eac02eb018006022f02bb2eef02eb255b42070101e01e01050438060101e01f020501fe0105040830060101c03e01050418060101c03e01050c050201c03f020501fe010504081006012eef03b3372020031e07000180010133af01fc0d375b050333af01fc0c0f384c06031c0440030120010304023e030134af01ff12160402200103040838030120010304100202020e0202080830030140010204200201021e020101c01f20030608131d0800,475) else (0x180010320100202020e0202040c02020808300301404002022f8503ea020332880c2f030320202003010180010340021e0301018001034004020202021c03010180010340081803010180010340100202020e0202040c02020808102104001b01eb0180600f10063b08015f30700504030180601f0302043807010180601f03020c06020180601f030605030180601f05040401807f020601e01f030204083007012d32e90180601f030e0708020180601f0307080607020180601f0c080429070135901d019b030204080f21090135ec10102638051c070131b2018d020826061d031b090132ac018047083003041a08010180403f030204060201b72e32c506091218080f0c02144603040f0332ac01c7083003020202180901018040013e05051707010180403f030e0502018040033c09050335b03b450a30050501c31c20030605030180403f05040401807f020601c03f0302040503028a6060450308060235aa08380180040633b301ff2120013610070701c10e3005040535b0404a300302040107100a010180403f0504090f0701019d31910180403f05040c0c090101c10e300504010e0702028b01c03f030f060907011801b70a0620030608070306200c002ed70390019c030101800101328108087204011e0240030133ad01fe0d355f050320010302043c1f0400,495)) else (if page<19 then (0x3b1a9602043d1a95043c040230100202300e02023808020238010308060202019d329b7c0e0302060101c030080601270600432ce70180030136e1050901180623070136e1010603a20106039e0106039b010603970106038f08060121200601018040380601050c07012c32e102cd3f02010912010504160a08300e010912012f048530a03835542f070401c0032d0807032607000180010150010135af7c1546040108010204400201202002011801011401010e0101400102380102040802013c0102380802020404020140020225040037040c04080703020c640a0136de0d07180425060136e3010603a4010603a00106039d0106039901060395010603900804032120060136d703090804031019180901028f2d328b01e0100f030617350c03090d0102cd3e050309270a0e080234a908067211050501c00130070705060101c0300807030224070001800101308401e00718050c2d4008010180010320023e0301018001032001032f8501cd01ff140a04060202023c0301018001032008020202060202040438210400,398) else (0x30d002c4210717050433942001070c04071108033288380401050203190c015f0b0133c601033398010330ff0390133d43050102d3329010043d050302d33290102021093f070101f0080703023c060101f0080721040201f00f020501f80703021c200601140d02151810124619090130a202ca3f05050710010302040f0c032d01b531cd01ae300306010722074c130d0133ab070977040233c6160c4c040233c63d31030234c43822262612060132cf301001830402339701046f32aa2059040233840e110f0a1004010a03074d0c060e014531fa0204328d01052f31e030100185050231e643020332d201042f32a5047c04022f3290102065050230d601f0080406021c5c080232ff10463f040201f93291186814050232ff0105713290020532d1301001830403339801047132a97a0303338110091763050333c6010501f932a96e0c040301c0300f0302042807000180010103f05002013c1a9802023c1a970202100102080102024002012020020140400202780103380810030104b401020180010340010308040c0301041ad00202041acf0202400102100102300802020208020143329235018d02270600,433))) else (if page<22 then (if page<21 then (0x713296018d03027131e0301001830502019d2e2ed803ad700502338f0818630402318001c03f0505170f5112090234b20103019d33970203028f3381020301f932910180060c0502028f3285018008022c0600018001012f34bd026b100502080840030110010308023e03015b34b3771004030233d5020a027a060433d706710f01033d07011001030804020202e933b40c0219160c09033c0a015b32d101f80712060731080110010308200202021e0202041c20030140010208100201020e020101803d122907050907010838020233fd01033010020234ab0104019d3390020433de4f0709040230080803015b31bc020d5b0230e001ef083018380671130520110e025001a807123005035001af1206200a070708014330e570503807051b1424120b0201af14240a080502400103100206030140010310040429040033c4010232d40102019d01032d32a902022f3293020201b430a302f5022c050233b40c02040180050133bb010332cf40020332ff10206904012d01b731ab01cf0821110107280a02018101d0140d200f21070231c401c32d030531ab01cf082111050532ec030c0c092004080a1e600b0131c401b70c240a30060231c401f001070c1c015f280900,455) else (0xe022f03003390010201c932d302024332d102024332cf0180030132bf0e28200a18060232d8300107070907050d590a0101f00e010938050101f00e0121040201f00f020401fe01091820050134ab040f030101cb32be02081c610c0701338a010401cb32c902044532c7087804023397022051040201c03e010504082e070001c933d4020131d001be02010180010131bc3e02246e050132b05e02010c044003013e010132c2140202100103040838030110010304200202081820030131fb018013030101891ac60202018b1ac50202400102300102041002010e01012f97640a01b60a460a660a090a012c1ad802052c1ad70e023e05023c0102301002022c1ad802052c1ad73e020e05020c040201022d0200028f31d001bf03012fb30390018f030133ab040f0182040132d001022d32a5020245328f018003010309030c0920020a0222025e0c0101f00c030938050101f00c0321040201f00f020401fc030918200501019d32900401830e05013592051a40050501349001026f33a302020187338d02027131e601bd022c0500,401)) else (if page<23 then (0x2eb010402e7010402e304030181040103ad041d0201090601452d99067a063206000180010110023e03011004020202023c03011008020202060202040438030110200202021e0202041c02020818200301404002023398370203103010030101800103400103018701e332bb0e161a020e0801018001034004020202020c030101e32d31bb647c1f0938200f110f080e0a0f0133fb0104019d32e0020433c63730070905010180010340080831040032e102d10e02681041070101f00f03020438060101f00f03021c050201f00f020501f106080306050301f00f05030401ff0302041820060101f00f062204022c5b2d5b2d30d14c061801e710080920182f11171913011b01db762b4f0f030621170a0101811e213f040201ff0504071808110701048931e1045c20030607020180403f03020408070132e15201ff21200136103a09022d33ab0801f0010608210f0a07300c00018001010e024003013c0101100103020838030110010302200202081820030101f00c03211d050133ac01801103013001023e021003010c010140010302080803013e01023010022f0400,417) else (0x35ad01930a0a1605023485018006731e0c14070201ff0809110e080a0701400103083802023e0208030101fe0105090a29060201fe010e0a092007070104040201400102080102780602030101805f100c030137070004b101013388010201c932cb02024332c902024332c701800301019d329b077904017132c30408780501338a010433b404080276050101b430bd02ca3b030271070101c0380601050c70070101c0380601051c060201c0380711040301c03e020601f80601050c050301c80f2c060107070310600a01318801f80612135d060101b12a070e03100e52080101c0380601052b060201b718290601210f07022e213e0801b603070215190604020201090107080805090151180101f806011130050101f8060121040201f807020401fe011110200501010d180613050401070a1004520d02070f0227030204010707220b030a3503020505121908030a350307170b0e470a0901712fb203957c04360600018001014201014001010a010101a501024001020408020106010140400202780103380802020404020103d3010302e7010402e2010402de010402d7010402d378040333050002f7010402f2010402ee04030181320500,445)))) else (if page<28 then (if page<26 then (if page<25 then (0x21e20030140400202380802010180020603010439020001f80703020c30060132fe20044d07142d070101800e57200207020e08025b32d101f807050c070722090101f80703021c050233d7018e01021e361f0208120a0201f80705030401ff03020c040301ff060b030333ab018e6a070703050210090201f807050d040332fa01f807080a050301d201ff050c010f060201ff030e030d20060101f807050c111f060101f807030e13050201f807031e031d060101f807140418050201f807140d0f11060135de0e42090d022019010e020f0c015b2d33e0450183030507032d33ab01ff03020330070201ff0503091116060201ff1404180809060101a001fa020601030208040408041408380f0003af01023808020206020180030140010308047c030102a311030d2001070772090140010308100202040c70030140010308010302200202041c0202101060030111030d1c0401050207155d0b010711101705050710010d0c4f0c0101b72d33e8105605035b2d32ed01cd3101241a0803060240030134a30f07121703020507100a1e0608330f0108010302103003012d595b31f70187086919062a0a013484018e0140161a050a12090201e12f01f731d60903020b2901071d1a110e032f32cf01e51a080910210801080103022002021010020201ff050c070a20060101e2349e36110b1f060134ad018001850e2a05022d33a50601f8010608131d090234ad01807e1514160a370800,539) else (0x1fe01050c040301fe0109030401ff05040810050234ad018001880b0d20060101fe0111150219060101fe01020f130c113e080001800101308601c736144e050104023e0301380101020e3003011010200301404002023c040201018001034002023d040001fc0303060830060101fc03030618050201fc0309030401ff0306081020060134af018001910f07193c070001df33b002012f850102432eac049003010180010132cf301076040133920271030132ff10086e040132ff102003022eef02ea40105605017132c650030131b001d9070907030c03074c0a017c0402027e010302024003013001012f02bb2eef02eb018025060103f0010204010302202003013c01023e0204030101fe010207182003070104023b03000187338902022d338702022d338501800301019d329002080b11610701019d32c651030101807c020141050101807c03030301807e020401fc020121040201807f0608132006013383010401f931e62b0180040233ac010401893381067a063a0600018001013c010135aa08385632050108100202020e300301082020390400,411)) else (if page<27 then (0x101020030135af7c0d17040201ff09090f040201fc0311030401ff040d07091b060101ff0503091017060134ad01800184010b100716080101ff03150c14050135af018912140c05012f33ab01920264070a070718080b010b030c040b081810123f0403410d00048a01010187338302022d33810202019d3291018003012f32ff067a040101c03f020601df2003020408700701028f31fb146c0401030306082b0306070301c03f030204180602030306082b030717080201c03f030e040302a4070f1019070a0703030603052b09060401c03f05030501ff030204040402a4161019070208070306051c170a0710070201fd16290502110960080133cb080202030306082b031e070802018a019a161019070a1502590a010199162905020218070331d301993f090a0e0f510801019c2f8502cb30140c0718034e0a015d01c0110529090810164a0a0131ad01d009010707030618090232ec490e1011050231d20201be02201f070a08023f03020408040c040b0306480c013f03020c07050d1008020a0c29050203051905030703470d0101ff0302040830060101f93291552b040101ff03020418050201ff03020c040301ff0306030401ff05040810204007000180010102043c03010404380301040c02020808300301041c020208180202101020030140400202023e023f0400592dd90180030101fe0105040830060134ad019d02401f152d070101fe01050418050201fe010c15203e0600,541) else (0x20602030101e010080601470600018060100e0105044608000180010110010208010204200201200102080102041002016020020270010310100202100802027c01031c01030c0408030101800206030110100202100c020218010308080202180103080103040404030101d127020301e0100804030501200103100103080202450400070708120f1907051d430a012d32cf0180600b0c05060802018060100c030306070101d7091001080605070101e01008070302440700038a0180020140027e03014004020202027c030140080202020678030140100202020e0202040c0202080870030140200202021e0202041c02020818020210106003010e01cf2101050405050401460b0102023c0301020602020404380301020e0202040c0202080802022d33a901ff03020330070135af7c0c092a050101ff03050c24050135ab027b200402021e0202041c0202081820410400,341))) else (if page<30 then (if page<29 then (0x1f708060a04025c2f32cf019202511a1107090201f807030f061806012f33cf6521190502101002022f34b4320303180802022eea1c01b27c73222c0208025b34d00204358f1a1f0110050101b32e2f01f731d60903020303023407163b0f0230861b02b357090107071805340f0c0120010308020e030101e2349e361c0d05013585060199030320010308040c03010818020232b601f00f0504012607031b03d1190303101002021001030808080301200103100206030120010310040202020204030130891b5101f94050200503490a0033d201025b33a702022f33a501800301050304030e1f030e40090101f0080703040602060103021c070107050508060524400802070309050304291828180a0101e0180703020c060131fe01e0030d5001261009090133fc054039040301e0100f0302044807000180010110010208010202200201200102080102021002016020020270010310100202100802027e01030e0208030101800103200103100404030110100202100e020218010308080202180103080602470400,397) else (0x1001030408180301600103101002021c0410030120010304020e03012001030408080301600103041c020210100202700103100103040c0403012001031002024d0400181b02d101ae040133fa01022d33d102022d33cf0180030101e0100c03030678070101e00b060b0309294f08012d31cf01db150c061d1c45090101e0100c03033e060231fa0201de10021606030201de10020d050401e0100c0309050301e0100f030501e01c020601f00c03030638060202af0c0a0c03091f1940090101e0100f09393f0601181b03d12e040101f00c030918050101e01c0303060806012d33ba100183040233fa01042f33cd027e024c060001800101181b02d1018d2205012001012001020401020210020160200403010180700c03040160200202700103101002020c010302020203010180700e030201807c02014b050001f00c03030201f00e020301fc020101814a0500018001012f34bd02730403080820030110010308021e030110010308041c490400,370)) else (if page<31 then (0x1f00f03020418060130f0018048180718030e08010180601f0302040850080003af0102101002021e01030e020180030120010310047c0301200103100103020878030120010310010302404003010e022003011001030208180301600103101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f040004b1010133f801022d33cf02022d33cd0180030101e0100e01050478070102af08080e0105023545090101e0100e01053c060201e0100e0109050301e0100f030501e01e020601f00e01050438060201ed0a080504350340080102b5010a01b20d0f17180703020d390a0101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e030120010310010304087803012001031001030440020208384003012e52020201ad4f032e04010c04204d0400,341) else (if page<32 then (0x42002011e01011010020135aa0838560a0c06011801021c04080301060101018219d60209018219d52002085806021e09021c01021808020204010233c80187020d0f0304070102550200349e01022d33f502022d33f301800301180708042907030e34090118070804111f030f3309012d33e808612405017804030b0103120701039c0105039801050394010503910105038d01050388040311100501359c01022d34f102023481019d02023499018502022f33ce180801830502349e01042f33f302042f33f1027e040201e134e40f03025b34ef02035b34ed020331d902e015027a0503358f3902035d33e70180030434c44d33060402540700018001012d30b71b02d12e5b06022d30b71b02fd540920070110021e03011004020202021c030110080202020602020404180301602002021001031b03d109101005010180010320020e0301181b03d11d0402018001032004020202020c0301018001032008020202060202040408510400,366) else (0x35bd0103358f201903012f35831e62110d06012f35831e621205022e35a2670d0c05012f349502042f3493067a040234f0066713065a06000180010101e1348b0240160238070108021e03010804020202021c030108100202020e0202040c100301602002022f34b41a0303081808030101800103200206030101800103200402020202045904002d2ec50180030135de0e0a1920080d0229090201f807030e040233d701800806571f020802100a012f2ec1047c045806000180010106022003011c01d201f906051d06011c0101080103021010030134ad01807e06010b0d070201f8071101060a060118010230b201e7170d3205031e0208030104010135ee5622170305011e0102338701f80a023c570603180802020602020101e1348b0a191f090d0220091001570d0035c8010134ad019d0201349c01022d33f302022d33f101800301018933e1731d040101e233eb69030201e233e638030301e2348618361c050101e333cf0180060814060101f806011110050132f37c150a0b050135b20e573204040e572108040203070103560b0035cd01860201018001010820550300,420))))))) else (if page<50 then (if page<41 then (if page<37 then (if page<35 then (if page<34 then (0x1e00f1009010832023b090134c201035d33e74d33040101e01f0903082d0f31080101a91f060b141c03112c090146019a1f07020902131a05112a0c01030905030403261808021b6b1801ce12070302130326070c0305050731061128070134c20103090a5a2604011b6b01e01f05043813131a0a0130fc02d30e0a6818060134c201035d33e76d030234c45a1313040101ff0302040810060134c45a1b0b0401018b349e0f0829490602060a600b000180010102041c0301040418030102100202040c0202080810030160200202021e025f040001fe010504081006010201fd050705020529023e025e0c000180010104021e030104080202020618030104100202020e0202080810030160200202041c0403011c03eb0202018001032002025d040032e102c9087f0618060101fc03030e10050135af7c150f5c05002d34ee02012f8503f00201348101980201018001012f33f1027904012eef03906003012f33ce20403e05017c04020202022003011801011c01021e020403011e01021c04020202025b03002d349d02022d349b02022d34990180030135ed015639040101807c0201215a0600,426) else (0x3860d01020b0501339e427d0604012d35bd02022d35bb02022d35b9020233840185020201b234bb04018004022f34bd02042f34bb027e040231d90180120302028f348502032f34b90140310e060303a6010403a20104039f0104039b010403970104039301042f34b9780304080402720804026408000386010202ea0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c02020808700301023e0202043c02020838020210304003012a01b607090f05061f090f260b0102021c0301020602020404180301020e0202040c02020808106104001c03ea020134c001022d349702022d349502025b33e902025b33e70202338f01025b30fc02eb030234af01035d33d4130180040101e01f030204087007015b33ed01030d69060101e01f03020438060201e01f0206030105080b03020c080301e01f0306040401e01f05030501ff030204083006021404060b070809184009010191019c0c130903080c051f3d0b0101e01f03060833023b600900,387)) else (if page<36 then (0x2b301041c361b0602066a0a000180010108020e03010804020202020c03012d35aa020308080803011002060301100402020202046904006f2ee50202592ee30180680400018635be0201018735bc02012d5a35ba030101b733d4018c03010180010106021003010c01015b33d90180030234a9080672080906010801020e020803010401010e010208080202060202015a2f01f72ee901ef01842b25111a080901670e005935bb02012d01b634e103015e01f632eb030101e333d4018d030134d701022d34bf02022d34bd02022d34bb02022d34b9018003015b34b904027e050134ab060c026c1206015b2d32ab01ff101117094704070b0103ac31d90e720e050234b971040b040234a90806720602060466090001800101080102041002010e0101048931c5080854080c07010801020c040803010601016f19e802077119e7086806020e07020c010208080202040402010201015b32b301f0153b37100301650a005935c102011734c102022d34bf02022d34bd02022d34bb01800301029230bc02c7053b16230c640900,398) else (0x2d358902024334db018003012d34ab01800302358501042f3583067a04022d34ba40310402338101fc0608064f210406720a000180010102020c0301020602020404020235b07a06020871060034e301022d34e102022d34df02025b34b302025b34b1018003015b34b90140397006000180010102040c03010404080301020e026f04000180010104020e030104080202020608030101e32d31ff01bb41030a220802040c0403011002026d04003481010133d30101019d32e60201028f32d002010180010133d010205e040132ff10083e040104025128040133e320020133dc0c1b030110010108010104b431f014070401040101026b02005935b7020134e901022d34e702022d34e502022d34e30180030134aa070801403f060102d231d90e720e05017134ad0878040234ab0e72030334b10107018934af080140310608080134e101042f34df02042f34dd02045b34af067a04025d34b701202039060234b30678030334b108012057050334a9080672040434b10801710602066a0800,385))) else (if page<39 then (if page<38 then (0x29c0312131c041f0704338f029c0d262d07030e0c090135ab0d12251c0303140a090135ab0104453593027e027c06000384010202ec010202cf010202020180030102206003010240400301018119d60205018319d504027c0406017c01030202027b040001fc020121600501181b02ff52040101fc020141040201fc03020401fe012120407a06000180010133f501c03e1213120807010202047904001735990202358701022d35850202018934a9020233d101800201338701f80d124821060134ff0d12291807030e10090134ff0d12291807050d0f780a000180010132c401b11e01c017181011010e0a020206027704000180010134fe023e030234fe10304c040104020603015b2d31f702c331251a0702040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035d9010135ad010134ff01015b34d6020101e301025b01022d01020234d402010180010103dd2ed803914604015d34b420030108010104010102730200018735b10201018735af020101e134d7020101e134d50201358d01022d358b0180720400,408) else (0x18d0401a229040d1004080402ca3f0703071001030b09030a01b60a20030d050a0909020f0504010f08071b08080806080d0212200601060b0603011e1907130504029f1e170b1806010207080a0301cf110f0a040c04010a03060b0205170303010d040101870900359a010103ac318b65030101e0100807040201e0100e030301f008060141050101c0300807040201c0300e030301c038020401f0080601210501038215020101c0201807040201c0201e030301c038020401e018060111050133da01023f050507100109040c09011c110803062d34da110107070907041e190703060e010b080102f9080703020c08070202df0108029e41100e01050406080202bb2019080706030a080101c020100f040201c0201e030301c030020401e0100e0109050131be0102039f0103039b01030397010303930103038f0103038b0804030101c020100f040201c02018030301c030020401e01008070301860600018001810200308101800180030001807f020035ad01022d35ab01807e04000180010101fc0201413b027d070035af01022d35ad018003012d33ad01fc0c092f060233af01fc0d1720050233af01fc0d261140060101fc03090f092f060233af01fc0d02350f31070133af01fc0d12251f210701338702a40d261f131f070109090d031f1f031e7c0900,492)) else (if page<40 then (0x2bc09100f191006036001900f091820030d08030f05041f1907090f080201c31a0a17040409012b060107070405010e0b022d02dc0703170505038907030707030601030b0a020c0804030c0a1507030a01b60d040f0a10050a0902510291100f300806020f300302041801050409031a1e010501030507022d01e332be070718022f17010a0b0138010220200202180102300103101002020801023e01031e01030e020803010191010b018d01a63003070907030c03070b0101c020100f0403028908300708050507010401013e0102221ab60203221ab50203202002021e0102300103101002020e01022d1ac602042f1ac5040c040238010318010308080202060202012d2f2d31ff01e010060501b70a030b02080741080201e10f08072005037501a8070708021007050106120f28050402bd10080719050401910e0121160a06042d32fb01c030080706032601ca0f071008071b05210a0208020e0208071907031e0a0201c0310e051c05022202af11010f3f11070201e11707050c050201e010090638050330a201b101dc1d040401af121f03052f8501bb019f2404062f8501bb01c0031d050502bc09100f1910060419010809100f03070d0803041907090f0803028809100f19130c090101870a00,469) else (0x1c31d100f040302ec01070291040c040b050301d6070d130a150a0306090101c020100f05050201c0201f030401c030020501e0100f030204060101a701073011031c070201e0010f0f0514071708090202b1162907030710030c03040201880d00018419d40201018419d3020110100202180103080802021e01032419d202052419d1041c04030e010306024003012d32fb01df030501c31c1108072206012001023010020238010308080202221ab60203221ab502033e01030e010306022003012d32f901df1904042d34ad0806011e110807031f0b0101c0300807051d060101b001c3320304010c12200a1818070101c007191e010513070101f0010707050b060201c00f12170705025c01c2271a06011701060902041724030112060130010220200202100102380103180802023e01031e0103060210030101b7182903060711010f1a0601051c090201b001c33c0e040301b001c03f0509050301f9070f02101a06010707130b02029e152c06010e040f0802010c15270e0a0907020609060b1e0106030f090101c020020507050a2111180705080202a937040c0c0703020d09010c01010401ec040401030338080232c503020c102f180a01870900,450)))) else (if page<45 then (if page<43 then (if page<42 then (0x804020202023c030120200202380820030140010308021e03014001030804020202021c03011030020220100202380810030140020e03014004020202020c030108380202202002022001030818020230010310100202300103100808030101c02010080705014001032001031002060301400103200402020202040189040002b00f0504010f08074109010198070812040501e0100807040301e70c0804040301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c06015001a807111028060307140d20080721070101a708120807031f1f080101c038020403110d2804042d34a107111020010707031e0b0101c030080705050201c0300f030401f0080703021c060131df0907090f032d070301a201b20e310e030d070301c038020407061b201807060301d72404030e050101c020180705050201c0201f030401e0180703020c060101b718111f040301e01807060b050101e71803022b0806022c0408030409030306030a0231dc0a320809030b0602090a010e280b0e01060318080201c0010601020b01091820100f030601880c00,420) else (0x1e010020301e7090c030401400103200103100202030102bf040913040d1205050301018d0c0001e0100c03030638070102c5010602c0010602bd010602b8010602b5010602b0300c030918060101c0201c03040d2c040807030603030e0a0101c020020501c11f1c0309050201c0201f030401c03c020501e01c03030608060101c007190718050301c020100f0302018c070033e1010160010140010130010124010122010101bd03271814050101bb05201f12050110010101e01e01090b050101c0201f0909050108010104010102018b020002bb072907092706012d01f00f09011703130a260a0102b329040f24050102c7010502c2010502bf010502ba010502b7010502b3300c0222050102bb010602ac0730030402ba29070908050201e130be02e81108071f070101b001c0201e0111060102bd011e1904040289180705140717070202c91f19070314060202c93008070512060201e9201807050208070102b3290709200706012d02df041a01030608080202b329030d11010207050304018a0c0010100202180103080840030108023e030120010310043c01890400,419)) else (if page<44 then (0x1030020220200202201010030140010320010302040c0301200802020404080301023e020220200202201e020230010310100202300103100e02030101c020100e01018f060001b001e01e030501e0100e01050438070102c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060101c0201e0109050201c0201f030401c03e020501e01e0105040806010183019f0d1e161e01090404018e0b00101002021c01030c0440030120010310023e03012001031001030408020202063803014001021001020420020101c00b10081c05010818020110300202201002023c0410030101c020100f040140010320010304020e0301400802020206080301043c020220200202201c020230100202300103100103040c04030101a11f3c030201c0201c030201c0300c03018d0500,320) else (0x2060202040438030101ff060a2030050120200202301020030140010310021e03014001031004020201f0030c091f19031c08014001031008020202060202040418030102b10d02082019170701103002022f85038a020320200202200103101010030140010320020e0301400103200402021c0308042905031c030809081c030c080132af010340010320080202020602020404020202ed03030901030308080101e1348b022036050231e601043c10050301ef010531e60111210e0907060201910a0001e0100f03023c060101e0100f0306050201e0100f05040301e01f020501f00f030204380601021e01d0021204021503020418021e0e0101c0300f03021c060101c0300f0306050201c0300f05040301c03f020501f00f03020418060101c0201f03020c060101c0201f09040201c03f020501e01f0302040806011c0103071101020408031c0407110303010306090102d82008070603019007001e01030e0240030120010310010302043c03012008380301400102100102022002010818018f0300,392))) else (if page<47 then (if page<46 then (0x524201bd030e3111100101950a0002bc010602b9010602b4010602b1010602ad010602a81804031130060102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e10060101c0201c030306060101c02018070302019407000236950201358d01015b34b6020101e301025b34b4020160010133df57020148010144010142010133ce0f012036050102b804290425050120010102c72d0f1b0401040e430302029030e03b0f02b3012011080301c31029031015060101b70641011105027301c00c32010b0613080103040e4711050102b10c0b2b0213090d080108010101c01b2403022f8624421e019f1011210e100a02019f1841030301c020020401b718111807060601040101221a02010306120703030a0102019302002d31b7020102be010502bb010502b6010502b3010502af010502ab1804024205012d32fa01a907070a0e0220260a0102a20d130b350d0601232001de01051a06040216200c01920d00101040030120010310023e03012001031004020202023c030120010310083801910400,400) else (0x1c0201f030204019807002001020801020240020110300201380820030140010308041c030140010308100202040c10030120200202200103081802023e02080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806010197060002ba010602b7010602b2010602af010602aa010602a71806011130060101050418060111082809014201b607031e1a060111090201c0380601050c06020807080105260601050903100c0102b3042806010e03010f090102a705090107060201112008080c0101c0201e010504060102cb2817030618030703221a02010306120102040301960c0060010108010204400201103002012801012401011e01011001013801023c0408030140010304020603013c0102380802020404020102c841020302dd010402d9010402d4010402d1010402cd010402c8380403040140010308020201950400,343)) else (if page<48 then (0x240020110010202af1c020930050101fe01180c1d230601400102040102022002010818020101b90719071906060120200202201c02023e01031e0204030120200202201e02023c01031c0402023c01031c0103020202030101c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c0201113006010207083003050302b7010602b2010602ae010602aa010602a7010602a33c0205029e241d020109180701221d030608110203019a0900180840030120010308023e030120010308043c030120010308100202020e0202040c30030140010208200201021e02011010020131ef40020208380202202002022018020233ab101008040140010320020603014001032004040199040001e0180703023c060101e0180711040201e01f020501f80703020c30060102b93807030e1001980700,321) else (if page<49 then (0x1c03f02060703021c04070411101703020408100901040708012805072d34a604211703020408070901a00c001e0240030120010302043c0301200103020838030120010302100202040c0202080830030101e01108060504290701202002023e022003010390010202041c0301400103020818030140010302100202080810030133ab02130d040120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe0105040830060101c03e01050418060101c03e01050c050201c03f020501fe0105040810060101c03f09090f019e06001c0440030120010304023e0301200103040838030120010304100202020e020208083003014001020420020103901e020110100201202004030103ac0102200202019d040001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a8010602a53c03030e100601712eae03ad02019c050020010201fc03111104020440019b0300,373) else (0x2aa010602a708060121050202a609050a1e0320070102ba0e0118061a09070102a3030e102005040711101b050807070201c0300803040301a607005001010801020440020101fb0411071824060120010201f00c032004011801011401010e010102b00d23100c0501400102380102040802010c1ad802020c1ad702023c0102380802020404020102cd010402c8010402c5010402c1010402bd010402b8380403040140010308020201a5040002bc010602b8010602b5010602b1010602ad010602a80804032120060102bc0c041904060e070102b00c030504030c10190c0a0101c0300807030201a4070020023e030102023c03012008020202060202040438030120100202020e0202040c02020808300301202020030140021e03014004020202021c030140100202020e0202040c020208081001a1040001e01f03020408300701018b01c31c2003060602018b01c03f0302040602018b01c03f060318060101c0011f1f0504081001a00900,368)))))) else (if page<58 then (if page<54 then (if page<52 then (if page<51 then (0x4719d1020310010308043c03012d2f2d31cf01f80706032d32ab01f8010621060201ff03020c102f06012d34ba02032d34b802031001030801032f34b10801200502021e0202041c020201ff03020c0718060202b8080403100c200701400102081002012d32ab01f8030421200f0801020e02010838020232fd01036f329002033010020230080803010c03050718041907080101f00f0302073606027d19d202037f19d10203400103100206030101f00f0302053a06027d19d202037f19d1020340010310040401a9040001f0080703023c060101f00807031e050201f0080705040301f00f020501f80703021c20060101c0300f03020401a807001001020801020240020120200201380810030140010308040c0301400102100102300802020208020130100202300e02023801030808020231990103380103080602030101c03008060101a7060002ba010602b6010602b3010602af080601212001a60700,354) else (0x20838030110010302200202081820030130010201f00f0504290502551a820204571a814003033e021003010c010140010302080803013e0102301002020e0201af030001f00e010938050101f00e0121040201f00f020401fe010918200501019d3290040f04016f32c30c030101c03e0105040801ae07006f32d202016f32d002010c044003013e010101f00e010939050110010304083803015001fc03212d050110010304200202081820030101f00e011e0401400102300102041002010e01013c010237199202053919910208360502301002020c0402010201ad020001df32bf020101f00c030938050101fc03090731050101f00c020401f9030321040201f00f020401fc030918200501339001026f32a3020202d90804020e02260201ac09002d34aa02032d34a81003022d34b00203080802025b34aa0f03035b34b2020402ab01070140050110010308023e03014519d2043c01a90500,349)) else (if page<53 then (0x1fb04031e170901b80700060240030101f80304030e3106010801030210300301080103022002021010200301083802023e0208030101fe0105011b20060202040b10061a060201fe01051c07190707014001030204040301400102080202012d32ab01f807111020070201ff11030e0e110101b7080003b1010101f806011130050101f8060121040201f807020401fe0111102001b606004201014001010a01014001020408020106010138080202040401b3030010023e03011004020202023c03011008020202060202040438030110200202021e0202041c02020818200301103010030140020e03014004020202020c030102060801b1040001f00f030204050201f00f060338050101f1060805040137070101f00f03021c050201f00f061b040201f00f0306040301f00f05030401ff03020418050201f00f05051720060101ff05040118021d070101f00f0302071c060201f00f0a1701061901b00800441a940202441a9302020e024003013c010110083801af0400,379) else (0x1ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c0202081802021010200301023e0201bf040001fe0105040830060101fe01050418050201fe010c15040201fe01050c040301fe0109030401ff05040810200601010501030e0a061a080101fe011414040201fe010504150a1901be080004023e0301380101020e300301021e2003013c04020140020201bd040001fc0303060830060101fc03030e0729060101fc03030618050201fc0309030401ff0306081020060101fc0303190c19060101fc03090310141101bc08002f850102432eac039003010202400301300101040103022020030102f520080e04013c01023e02040301040201bb0300018501fc03030301fc0201212005014e0201fa0201040d2b050201ba0b003c0101020e300301021e02021010200301380802010401b9020001f80703020c30060101f80703021c050201f807061b04022d2f2d31cf01f80711070301f80705030401ff03020c1005025201ff050c010f20070101f80711070c1d060101f80703022b1101b80700,424))) else (if page<56 then (if page<55 then (0x100102080102022002012001020801020210020110100202100802021e01030e02080301200103100404030110100202100e020218010308080202180103080103020602030101e01008060101c706001001020801020420020120010208010204100201181b02d1290c050110100202100802021c01030c0408030101e00711030201e01008070401200103100206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c5040001e0100807030201c4070002023c0301020602020404380301020e0202040c0202080830030101fc03040e2a0501021e0202041c020208180202101020030101f50a11050b1501c10700038a010101ff0302040830060101ff030204182001c00700,300) else (0x100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c04200301100103040818030101fc03030e0b140601101002021c0410030120010304020e03012001030408080301041c020210100202100103040c04030120010310020201cd0400181b02d12e040101f00c030918050102a4030a070c14060101e01c0303060801cc0700200101200102040102021002011010040301101002021c0402020c010302020201cb04002d34aa02032d34a61003022d34b20203080802022f34aa0708040302ab01070120050110010308021e030110010308041c03012d33ce20030210100202180810030120010308020e030120010308040c0301081802021b02d119030310100202100103080808030120010310020603012001031004020202020401c9040001f0080703021c060101e0180703020c060101e0100f03020401c80700,332)) else (if page<57 then (0x81808030120020603012004020202020403015b33ce18070101d9060001f807030e1001d8060006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d7030001f80601111001d60600080102042002011e0101101002011801021c040803010601011c010218080202040402010201d5020002b4010502b0010502ac010502a9010502a5010502a00403111005012d33f302022d33f102025b33ed040201d4050010021e03011004020202021c030110080202020602020404180301101010030103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f0302041801d007000e022003011001030208180301101002021e0210030120010302040c03012001030208080301021e020210100201cf0400,311) else (0x5b34b6040301e605005934c00201080102041002010e01010801020c040803010601010c010208080202040402010201e50200018933d40f03012d34bd02022d34bb02025b34b902032f34b1020402be010402ba010402b7010402b3010402af010402ab08040201e4050002021c0301020602020404180301020e0202040c020208081001e104001c02ea020101ff030204081001e0070002041c030102080202040418030102100202040c02020808100301021e0201df040001fe010504081001de070004021e030104080202020618030104100202020e100301041c04030120020201dd040001fc03030e1001dc060001e101022d33ec02012f8502f0020102022003011801011c01021e020403011e01021c040202020201db030034c401da020008021e03010804020202021c030108100202020e0202040c1001d90400,321)))) else (if page<62 then (if page<60 then (if page<59 then (0x1fc010101f7028d020002900101028801010284010101ff010101fb0289020002020201fb040002020401f90400020404030102060201f7040004020603010404020108020201f504002d34ae020133ff01015b33d602015b01022d2e02022d33d402010801010401010201f3020002020c03010206020204040801f1040002040c0301020802020404080301121ac60203121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed040034ba01013381010132d3010101c932960201019d31e602011001010801010401010201eb02002c5834e90301018734b901ea030008020e03010804020202020c0301080808030110020603011004020202020403015b34aa08030302a40701070101e9060006021003010c01010801020e020803010401010e010208080202060201e70300,314) else (0x1e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101f1010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff028d0200,278)) else (if page<61 then (0x1bd010101b9010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d0010101cc010101c8010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001da010101d5010101d1010101cd010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e802a90200,278) else (0x1a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a9010101a5010101a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101b1010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c202cf0200,278))) else (if page<64 then (if page<63 then (0x1870101018303990200019a010101910101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c01010197010101940101018f038d020001a8010101a4010101a00101019c0101019701010193038902000197010101930101018f0101018b01010187010101830381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f90200,278) else (0x7001016b01016701016301015f01015b03c102007201016d01016901016501016101015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c03990200,245)) else (if page<65 then (0x4701014301013f01013b03e102005101014e01014901014501014101013e03df02005301015001014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015301014f01014b03d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015e01015901015601015203cb02006701016401016001015c01015701015303c902006901016601016201015e01015901015603c702006b01016801016401016001015c01015703c50200,214) else (if page<66 then (0x152df702001804e702003504ca02002f01012701012301011f01011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501013101012e03ef02004301013f01013c01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c03e10200,220) else (0x2b37ab02002b36ff02002b36fd02001536fb02002b36d302002b36d102002b36cf02001536bd02002b36a502005901012b01010236a302002b36a102002b35f902002b35f702002b35f502002b35f302005f35f202005901012b35cb02005901012b35c902005901012b01015c0235c703002b359d02002b359b020002bb01012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd02001533eb0200019b01012b33d1020001b301014301011533bb02001533a502002d33a302002b32f902002b32f702002b2ff10200,217)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank7314 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank7314).symm
def seedValue (i : Nat) : Nat := bankIn (if i<4271 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<4271, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank7314) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨310,0x1bd707c83ac1c20a9050024c12207103401800b0055024811806e007,52,0x10d80c644428b430ed61ba008606dd030a04d84c48d88207c3ed88368fcb1f5a3f007e08fbf1f7c2f6858e8a6906ba04b076e0f2f1a0239e07418b6c215425044a4909421203a685b510831d2e424884a8b6d1d362cd02fa86b41b0a36085f50b5a⟩,
⟨310,0xdeb83e41d60e1054828012609103881a00c005802a812408c037,41,0x2f0100021884c488841b1040f88368fc01f7e2f6858e87d506ba025806c80b401a6000c09b02cd153c3cbc5b6109421203a688418e9703a8424884a8b6d1d3635606808ce61b0a36085f50b5a⟩,
⟨793,0x1bd7cd103e41d80e4070834019a0ca06402a414009904982440e806002c0154098044,20,0x5f40bc01fc8862158a22103b10d95207c40648008fc01f7e2f6858e8b661b0a36085f50b5a⟩,
⟨4271,0xdebe7402000e106782e016e0b004c024c0e206802c012407000a,15,0x2f6c1fc8c3418560d8021381b9036e0d7435a0d8217d42d6876e1083⟩,
⟨4271,0x1bd707c83ac1c20c8054828012609103881a00c005802a814408e038,40,0x1b10262483688001f7e0c6458e90af0ed61e7439287270dc41f5473c0e931bcc2db084a109021063a5c0ea10921ab03404673071f1d3442545b68e9b195e2cd06c28d821a5822505f50b5a⟩,
⟨793,0x37afb52d646a6f3440f907603981c80e106803281900a9050026412609103e81c40c005802a812408e00a,28,0x1a6000c18c81390ed622e03c008ce0cda218844202cd153c3e4c5b590941b0a36085ed103e1f802c7433906c80d682fa85ad0800⟩,
⟨793,0x6f5c1f20eb07083201520a004c824c12207103001600aa047,43,0x19b43c007780ed62d0c18c88000d9019c84c48d8820da3efc58e86b41f2639e07418e931bcc2db08550941129242508480b6a21063a5c0ea10921ab03404673071f1d3442545b68e9b1b0a36085f50b5a⟩,
⟨310,0x37ae0f907583841900a904981c40d006002c015406e010,30,0x23781b303720c6485781361b042db084a109004f8420484181b41d2e07508490d581a02339838f8e9a212a2db474d8edc0bea1ad05f50b5a⟩,
⟨435,0x6f5f3a009804981c40d006102c012407000a,4,0x6d606e41ae9083⟩,
⟨310,0x1bd707c83ac1c20c8054824c0e206802c015406e010,57,0x1e204380be81ff076216860fe43b589250f0019b440007fa0ce426246c40d9520da40648008fcb1f7e2c740d986bf026c36145b30d821dd23e4c73c0e931bcc2db084a109004f8420484181b41d2e07508490d581a02339838f8e9a212a2db474d8edc0bea1ad05f50b5a⟩,
⟨793,0x3591a9bcd1073039416007603801b40c404882000c205802a8140092020,8,0x158a0fe43b2876b081021882300465⟩,
⟨4271,0x1bd7074824c0b4037,84,0xf7a21884360b7108480fe42ca042d07fc11d823783191b2a40648008fcb20243f407df8fbe163a06cc35f872a1a5820e87310136127818202fa8b5216a81ad07b00f8611fc386c5b610a5036807506ac0d0119cc3b703ee881612601cd441b0b341b042fa85ad027d0e3e2c7c13e108121060ad474b9092212a2db474b0e941d263a0c73c094112922da85b58b6716cc211074d8b682128424074d0841⟩,
⟨4272,0xdebeb235379d007082a414009304881c40d006102c012404200a,20,0x1f963efc4928b1d07f2166c0d983fe08de11c46c10f7916d84250841872a0d7e1ad05f50b5a⟩,
⟨637,0xdeb83a412605a,86,0x10e07621686078817d076b07f21e00492866d10001fe833909891b103654836901920023f2c7df8b1d037442c06c2893c0d7e1cf83950e62112817c885787dd102c24c039a81b4106c2cd013e871f163e075013e1081210642a874b8941214a42484a48b6c16d6425484a084416da424074d8e9a1bcc3a5874a0e931d0639e06ac0d0119cc210415a88fe16cc2da05b38b6a0d6836085f50b5a1db83ba47c30f93⟩,
⟨442,0x37afaf6d646a6f3a00e807303901c20a904982440e4071030816009200a,30,0x52c10641fca3f087e08bda163a29a46c281ba127842c039f072a1f0c429484181b4056c3b703a290aa12822da85b59094166836085f50b5a⟩,
⟨310,0x6f5f5ec0eb07403841900a904982440e2058,38,0x49e01360c1017c844a01ba0fba20445b30b6717d42d687c310a503683a5c0ea10921ab0340467302b61db81d14855094112922da873c0e8316d64250848071f1d3442545b68e9b⟩,
⟨442,0x1cc0e506782c00eb070031014009304882000fa06102c01540a0049,23,0x21b021207bd085a1fe818c8b6816a81ad06c10e9321203a688418e97212442545b68e9b1a5839885f50b5a⟩,
⟨310,0x1bd7075832015209304881c40b4058,84,0x218001419000d9030a181c40c86270fba06e84c4898d1b18363461f861a18e429545290d951ffc3f9480c900120243f407e10fc11f7e3ef858e8a69036624f02fa86bf0e7c1ca869605f21074398809b0b34195e1ad06c10bea16b43cbc7b00f8604fa21105b40e1b16ce2d985b610a503683a5c0ea10921ab0340467302b61db81d14855094112922da873c0e8316d64250848071f1d3442545b68e9b⟩,
⟨310,0xdeb83ac19009304881c40b4058,36,0x117004bc24f000502f405d0065051f0310149028501360e8a1ad05f50b5a1e0639e07418b6b03a842486ac0d0119cc42a84a08949212842405b5071f1d3442545b68e9b⟩,
⟨442,0x6d4b64612807303900d003801800a4010007,5,0x8b8025e12780bd0174⟩,
⟨693,0x37ae0eb06402a012609103401940b0007,43,0x17c8731012e104c05c849e049e0c503e1885281b41d2e0ad876e05af0374062038f81d40a4814286809092212a2db46ac0ce6215425044a48e9b16d42dac84a10901d343a0c73c0f031b041ad05f50b5a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨693,0x37ae1dc0e606601d60d0064031015009304881a00b0007,63,0x30285628b6117b41da83b1093c16ac2f403b5862e02cc1b9c25482fc030406140b90139025e22e015a846f03742d985b40d821e063cbc7c30e781d063a4c6f310a516d642a84a08949212842405b5108303683a5c15b0edc0a481ad05f50b5a0310142838f8e9a03a8424884a8b6d1d3635606808ce6⟩,
⟨1575,0x37ae0eb06402a0126091034019c0b0005,40,0x104c24f073108250be413440638b6a1f0c25248528b6b212842400da0e97056c3b700b905af02e802f878185240310142838f8e9a03a8424884a8b6d1d3635606808ce61b041ad05f50b5a⟩,
⟨693,0x37ae0f107583a01900a804982440d0058,88,0x18482d78579079b1a581e5c3ce8e620dfe20980c201821278035031408b80c4e2f4005e046f0b5e05d005f0003056a36544d989af206240648011036203c40187f08ff31f86415482b105420b2342409f8b6614042da05b382cd153c3c0c7978f861cf03a0c7498e941bcc42945b590aa1282252484a109016d4420c0da0e97056c3b7059d8d820a481ad05f50b5a0310142838f8e9a03a8424884a8b6d1d3635606808ce6⟩,
⟨693,0x1bd707883ac1d00c8054024c122058,23,0x22e02938526056a14286730d011ab039e07418b6b212442a84a08949212842405b5071f1d3442545b68e9b⟩,
⟨1575,0x6f5f34419c05002601260580248110048005,16,0x1558304010e03f900580d8004980bc00962d4835a0d8217d42d6876e035d⟩,
⟨1575,0xdebebd81e20eb07402a412609103481940b0049,63,0x2dc4608086207f21af01b0047a02d404903ee812c021c0014313837513120d746c40b1d20da3f3c7e1905520b234406c4893c094c1be43a088c816cc2d9c5a90b6a0d683e4c7498e9416d825248528b6b2128424074d108303683a5c0ea1092212a2db474d8d581a02339815b0edc167636085f50b5a⟩,
⟨1845,0x37afaf6d63867814009f04981d80b00490230098032007,18,0x571886c04b00c8008281240fba04b00870b6614042d9c5aa0edc06ea1ad05f50b5a⟩,
⟨1575,0x6f5f5ec0f107583a015209304881a40b0049,62,0x6158c3f1a58304044a03f906d60d8005e00030e6a109c0db835d163a3ffc7ea8fc320b234406c4893c0e241d0c47384cf1170189c1668a9e0d6839e07418e931d2842945b590aa1282252484a10901d342da884181b41d2e0750849109516da3a6c6ac0d0119cc0ad876e0b3b195e36085f50b5a⟩,
⟨1845,0xdeb83c41d60e805c02601260910340160092005,43,0x30fc7ff8c2b20b236106960c101a1221f444a03f9027e0dac1b00427009602f00db835d0d683cbc7498e942128424074d108303683a5c0ea1092212a2db474d8d581a02339815b0edc167636085f50b5a⟩,
⟨1854,0x3e017807883ac1d009304881a00b4049,29,0x73e127820e86c48b3d1a2039e07418e931d2821105b40e1b16ce2d988528b6b215425044a4909421203a6874d8b6a167636085f50b5a⟩,
⟨310,0x6f5c1d60c804982440b4058,68,0x158a1d881fc876b06c01b9c0b50182024804f009c07dd027e04b0087000506ea1cd41ae8d95163a40648010fc320aa415882c873e0c4e32bc15a8930026c06d038f8b6616ce1ad06c10bea16b43b707978f8604fa0ad873c0e931bcc21105b40b6b1282252484a10901d342da80ea0d581a0233988418e97212442545b68e9b⟩,
⟨316,0x7001e20eb05e02e016e0b0050024c042019,19,0x30fc6c20c2b10fa109c1b583650d6836085f50b5a2128424074d0e97212442545b68e9b⟩,
⟨319,0xfe077038010007a03ac1ba0d906602f01700b7058029c140093,14,0x44a05f2114818686f38c3f1ac42d985b40d8217d42d687498e96⟩,
⟨319,0xdeb83c41d60e806482a414009304881a00b0007,68,0x127818d06c48990027e29706cf8ac516e20fe417a0302023c04f01ba835d163a28ec5b30b5216d41ad076e0f861cf025248528b6b2128424074d10831d2e424884a8b6d1d363f0c7dc0fcf1ffe40088071056206241b482a8c7818e4294865789b114aa3f9c5370a021d0634047f090591a122d0459a0d8217d42d687498e94⟩,
⟨436,0x33a024a08c0284122058,5,0x35d04c42c9415b1083⟩,
⟨610,0x37afaf6d63e7403f01c008003d01d00bc05c02dc1600a705002601260720340160040005,31,0x18d03ff87dd127802e836108941a90109c4c685f2192430ac69b061a187e2d985b38b6a1b043b707c30b6c214a2dac1ba835d21061ad05f50b5a⟩,
⟨319,0x6f5f5ec0f107583a01920a904982440d0058,62,0x4ac0634131224f06c50d891320098809e0375136231c863c035d14aa294858e90621ffe3f847f38fc320ac41640018d09027e2d0450102cd153c2da835a0f861d063a4c74a0b6c129242945b5909421203a680ea0d581a02339884181b41d2e424884a8b6d1d363b706578b341b042fa85ad0a6e⟩,
⟨610,0x35edac70bc024c10007903881a00b0017,10,0x3ee833d0ffe209435d0b6616ce1ad05f50b5a⟩,
⟨693,0x37afaf6d63e6882020b704c024c0e40710340160040005,29,0x8000fba024019286720be426247310d8c1b0a24f013102d116cc2d9c5b50d821db83e185b610a516d60dd435a0bea16b4024c1ae8990⟩,
⟨1575,0x3649af6d6385e020209303881a00c0058,13,0x93c0c1036142f9087d11282da86c10bea16b425248528b6b⟩,
⟨693,0xdebec935edac7ce8040413009303881a00b0005,24,0x1b0a398849e0d2c04c40ad4168836b0c4e26405b50d821db83e184a490a516d60dd435a0bea16b4024c1ae9083⟩,
⟨1845,0x1b7d08003e81f20f207603a01b00b804e81d40e4055,7,0x41b483089391a8820004ae896b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨1845,0xdebedf734410007d03e41d80e806c02f01700a004981c80c205802a8110032005,17,0x10701f9c24e45b887fa10c40bc039a83f9013e2d485b506b417d42d68049896b⟩,
⟨1845,0x1bd7d7b6b1f4dd9d013304001f40f907603a01920ba05802b81580a905002601260880390160040005,35,0x29608310fe41ff830fc61584270bd402e819287dd0e6a37440f20e6211282d985b38b6c214a2dac6578d8205a2024c0278045007c3b701ba835d21061ad05f50b5a⟩,
⟨1854,0x11284001f20e806c02c0152088,3,0x29608310fe4⟩,
⟨157,0x1bd7cd1099c2000f907403841920a9050027c1300930488154040005,25,0x9d07ea21886390679110830fc81f0ffc0e7c22ac6e88b4016a42d506578b3414dc0d742f90c2b1a5836085f50b5a⟩,
⟨157,0xdeb84001f20eb054826012609102d0160040005,60,0x1a90418830d8c781ff80fd81fa8c3f013e079041d009d18561f742138325064434b02f9073516a42d5013e8ce61a0235607498e9610882da070d8b6716cc2db04a4909421203a680da0caf16683608537013605a2024c022803e1db80dd41ae90831d2e424884a8b6d1d361ad05f50b5a⟩,
⟨1845,0x6f5c1d60a904c024c12206802d0160040005,34,0x13106c7127802741688edc1f0c42941ba86b417d42d68049835d21060ad4498013f026c09f44a0894916d42dac74b9092212a2db484a10901d3421105b40e9b⟩,
⟨693,0x37ae0eb054826012609103401680b0005,50,0x39f0ffc1ba230fc49e0c2b0c1034b02f90c1010fa225021383f906d60d941b00735056a1ad07c310a503683b706578b341b042fa85ad0a6e126004fc09b084416d009f44a0894916d42dac84a10901d340d748418e97212442545b68e9b⟩,
⟨1845,0x3649ac7ce804001f20e806482c01520a00498220042019,20,0x1ff830fc39f0c2b1ba234b0608087d1128109c1fc836b06ca0d8035a1083195e36085f50b5a⟩,
⟨1947,0xd646a6c2f810007d03e41d80e807083241600a9050027412608803a01c80e203c,22,0x33686c810c424e45b8892520dc3f3039f0dd116a42da835a0b6c214a2dac84a096b182036085f50b5a⟩,
⟨2065,0xce808902c00e0050027412608003081600ae020,13,0x86208d02dc440c8fcc1fa42d486080d821a5839885f50b5a⟩,
⟨1845,0x6f5f649a9bce804001f40f907603241600a9050024c11007102d0160032007,41,0xd400c3631e052a8a5220c43f9040886bf1a5817c841d0e620f360fe43ee82f405ec0c0817f811e0e6a3b707b00f9304fa2db44220b681c362d9c5b309492128420c6578d8206ea1ad05f50b5a⟩,
⟨610,0x37afaf6d63e74012607903881a00b0019,15,0xdac44a02d10be40c0813106080d8e1ae876e0f8606ea1ad05f50b5a⟩,
⟨693,0x1bd707582a413009304881a00b4058,63,0x181c186810f0fba17e8091813e05ec0bf42f9011e1cc426341b58d851b1a189c39a893c04c4001415a837506ba2d985b386b41e203e187498e9616d842940ea0d581a02339884181b41d2e424884a8b6d1db82cd06c10bea16b429b8498013f026c21105b4027d1282252474d8b6a16d642508480e9a⟩,
⟨1575,0x4941f807c83d01d00c905b82a414e099,9,0x5f21cc4186c6c28cba1a882f546578d82⟩,
⟨319,0xdeb83ac15209304881a00b4058,60,0x103622503ee88b80be41ffc46906080d8e1ae849e0627136231e052a8a5220c83f947ee0fc21f823ef858e82b5126004fc5370b34195e2d985010b670d6836087c3027d1a0239e0741884416d042945b590aa1282252484a10901d342da809b01b41d2e424884a8b6d1d363b705f50b5a⟩,
⟨693,0x1af613307c036c17807582e014c09304881e40d0058,30,0x2f285ea0c1025804980825167a1b00731089416a82d8c35a0d8217d42d686730d011ab02dac849109516da25044a4909421203a6874d8b6a⟩,
⟨693,0x1af60bc03ac1d00c9054028013209304881e40d0058,32,0x1a122d0459d89300c1017c815a89af20ae3f707f70fc11f7c29185350bd0140436085f50b5a1a023a0c7498e9416d625044a4909421203a6874d8b6a⟩,
⟨1544,0xdeb899c1d60b004c024c0f206802d0160070008,39,0x20e81b586091a5e04f869605f21b042fa85ad0edc1d263a5074b0e1b16ce2d980ea0d581a023398498026206ba420c74b9092212a2db44220b681282252474d8b6a16d642508480e9a⟩,
⟨693,0xdeb83ac12609103c81a00b4058,44,0x604059831a036b0d8022503040b3b126009880c3835d056a36087c3027d10882da05b58941129242508480e9a16d40750841813603683a5c76e05240a1404fc6809092212a2db474d8d5819cc1ad05f50b5a⟩,
⟨1544,0xdeb83ac1300930340160052020,25,0x172024e0bf0002816a02cc00f876e0f030a481ad05f50b5a030e0d748418e9703a8424884a8b6d1d3635606808ce6⟩,
⟨1544,0x6f5c1d609804981a00b0029,36,0x602f80dd017408de18200c3835d059a2a786c10f031cf03a0c5b581d41ab0340467310aa1282252484a10901d342da88418e97212442545b68e9b0a481ad05f50b5a⟩,
⟨1545,0x4a01d609303400c0052008,28,0x602f80dd0174059a2a7873c0e8316d60750849109516da35606808ce6215425044a4909421203a6874d8b6a0a481ad05f50b5a⟩,
⟨1575,0x19907403981c80d80660324126088,14,0x6d689b414b829746cf8b6614042d9c8030fbe20023efc8078fc1⟩,
⟨1947,0x3380cd0500274126091,7,0x2b145560c1016a436085f50b5a⟩,
⟨2065,0x1b24d63e74033c0cf050024c04201d,13,0x424186834b0213887d11280fe81ff0b540d6836085f50b5a⟩,
⟨2070,0xf806d82800f9075829812609103000f0052020,24,0x89226344980b5e167a34b02f9087d11282dac5b60941129242508480e9a1d362da829206b41a9436085f50b5a⟩,
⟨2086,0x6eaf3a02670db06782c00f9053028012608003081700b0020,13,0x424088621b04c6846816bc22ac6960b541a9436085f50b5a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨319,0x6f5c1d609304881a00b4058,94,0x25a0586097415ec329054d0cae15a045c04540cdc19b4295851f12c025744980e3a1a882cf46c28e62104c1034360881610220fe43cd89b40e2a297c59f0627135e419082b900f1f9640187ee0fee1fa03f087e08fbf1f7c2f545230a6a0c1019c84c48b611a9424f015a85240a1404fc5010b670d68360878e8f601f2609f46730d011ab039e07418b6c214a2dac8550941129242508480e9a16d4420c09b01b41d2e424884a8b6d1d363b705f50b5a⟩,
⟨693,0x6d4b6460e607201c40d2029,3,0x22e02960531⟩,
⟨1323,0x8c03ac1c20c905c024c12206902c00a404001d,36,0x2cc0bd00c3835d16aa3f0c82c8b3d12600ad429206b41b0439e07418b6b03a835606808ce6215425044a4909421203a685b5108303683a5c849109516da3a6c5f50b5a⟩,
⟨1544,0x6f5f5ec0f907583a01c20cf064824c122069030816004001d,59,0x118c21f07cd0fba19b417d030203c410343640427131224c010e0af21b102cf451d8a4120dc41587da873e14dc2cd0285052b1ba236146a50b6616ce36087748f601f2633986808d5816d62db04a089492128424074d0b6a03683a5c849109516da3a6c76e0b3f08041ad05f50b5a⟩,
⟨2070,0x6d4b6460e607201e40e2069,3,0x22e046488e6⟩,
⟨1544,0x37afaf607583a01c20cf064824c122069030816004001d,59,0x10344c481e21bee0bd0567821c06ba28ec58e906d1f583ee07e1905520b2361059e8930102c29b859a050a0a6824f0304040208201ad06c10ee919cc34046ac0e781d063a4c74b0b6c214a2dac8550941129242508480e9a16d4420c0da0e97212442545b68e9b1db82fa85ad0b3f⟩,
⟨2102,0x33441f107703a01c80e106783281920a004982440c201c,26,0x5310a5c0f34367c45388a40f362dc41f9900e200440787e7905620a841645b30b520f7841f459f8c1007f236085f50b5a⟩,
⟨1544,0x37ae0eb070833c12609103081680b0020,63,0xc04e8735163a0d583138c3f0f363ff07e6073e1ba236145370b34195e24f02850816056a24c059e883618200fe430402cd153c360813e8e781d063a4c74a0e961bcc21105b410a516d607506ac0d0119cc42a84a089492128424074d0b6a210604d80da0e97212442545b68e9b1db82fa85ad013f⟩,
⟨2073,0x1af6d63e7402c00e00500274126071030816009a020,21,0xfd010323f283ee8b710eee218823284660ee82d985b38b521a58398835f86b4182036085f50b5a⟩,
⟨2073,0x1af6d646a6f3a016007003401600a004e824c12208803881840b0020,8,0x1f6c28ec7e68ac50f361dac40c9094⟩,
⟨2102,0xdebebdb58e0e004981c40d206102c008003e01d,19,0x1f74204043e08ca11982d8040008622d985b38f1d1ec017d42f90e620d7e1ad05f50b5a⟩,
⟨2073,0x1bd7da96bdb591a9bce803981c80e006783241740ae056024c12207103481840b0020,28,0x147c2a1c6158af2084e20d81fc881914dc2cd028502b5153c2d506c10f6016d642508491095210606d076e0b3f1a5839885f50b5a⟩,
⟨2102,0x21d06782e816e0a004f8270126091,8,0x150e30ac5790a9e16a836085f50b5a⟩,
⟨2113,0x3344118064824c12208902c00dc04000a,7,0x4f853501b20bea1ad05f50b5a⟩,
⟨2102,0x10e84601d60cf05b824c12205801b808003a019,17,0x2d106440bd02138836082035600da0e97212442545b68e9b0bea1ad05f50b5a⟩,
⟨1544,0x1bd7075833c12609103081680b0020,71,0x362861f8de70c341e6c5b88c1014aa0fe42850836030e04f81ae8a48108240c47ff8fe71f9e3f0c82a905420b2342459d8930103234bc2fa8d2c0be439883040b6616a42d5035a0d8204fa39e07418e931d2821105b40b6b03a835606808ce6215425044a4909421203a685b5108303683a5c849109516da3a6c76e0bea16b404fc59f8136⟩,
⟨2073,0x3e20e807203841a00c905b82a414009d0498244110037,23,0x38f461f8a5c0c34367c52a879b16e240388010fff1fce3f3c82b105916cc2d486978b34182036085f50b5a⟩,
⟨157,0xdeb83ac1c20a904c024c12208803881680b0020,38,0x28735013a361449e08161cf03a0c7498e96214a2dac0ea0d581a0233988550941129242508480e9a16d404d80da0edc027e0d748418e97212442545b68e9b166836085f50b5a⟩,
⟨157,0x1bd7075833c13009304881680b0020,45,0x3f9106c206482a0b3d126002742850187027c0d746c1027d1cf02dac4a0894916d406d059f887d2128424074d0d2c0bea1ad042085f2112818205f50b5a026c420c74b81d4212442545b68e9b1ab034046730edc⟩,
⟨157,0xdeb83ac19e09304881680b0020,58,0x52c0d85166824f028508160a5624c01fc8b3d0f36419082b8fe51f96189c7e10fc11f7e2f50523009d1a5e210469605f210fa22503040d8204fa39e074190a516d607506ac0d0119cc42a84a089492128424074d0b6a210604d80da0e97212442545b68e9b1db82fa85ad013f⟩,
⟨1544,0xd926b1f3a00e807303901c20cf06482e01400990498244110021,11,0xfe43cd88111f963f403138fbf1f7c2f505231083⟩,
⟨1845,0x6c9358f9d007403981c80e106783241520a00498244110021,22,0x7e80fb3084829046960c3415e42250213836b06ca0d743040b34195e2d5035a0d8217d42d688418b3f⟩,
⟨1544,0x3ac1d00e1067832414009304882200d2021,42,0x579042714820d947dc035d20b2182059e8b3b1a9424c049e02b50a68142839a86b41b042fa85ad0ce61a02356073c0e83214a2dac8550941129242508480e9a16d4420c74b9092212a2db474d8b3f⟩,
⟨1162,0x3ac1d00cf064828012609104401a40b4021,32,0x1fa012287df0c2b15e42918213835d1a5e10b41b58d2c107439883040b680d6836085f50b5a1c3642508480e9a16ce2d988418e97212442545b68e9b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨157,0x6f5c1d60cf04982440b4058,53,0xbdb18562cec6c28d4a1a5830d0498093c10fa225021383f9056a14d01b5836506c014281ae8a6e14d4122804e86b41b0409f46730d011ab039e074190a516d642a84a089492128424074d0b6a210604d80da0e97212442545b68e9b1db82fa85ad013f⟩,
⟨316,0x7883ac1c20a00498244042019,22,0x7ff905902782cf459d8c1007f20d8035a10831a5e34b044a036b1d2e424884a8b6d1d3636085f50b5a⟩,
⟨1162,0x1b23d3707c03900ee07603a01cc0e4068032418c0ba05702b013209304882200e4069,16,0x1a122cd0498050a102c14d049e0bd514be36085f50b5a214a42a84a08b6a⟩,
⟨1162,0xd91e9b81dc0ec07403981c80ce06482e81700ae056028013209304882200e4069,21,0x93c17aa20583138930167c2d0424509b420ae403c8030fc11f7c29185010b67214a42a84a08b6a⟩,
⟨1544,0xdeb66881d60d1064026412207103681940ba055,35,0x1d8c6ca901b20043f347e60ab018222e241fc8408111e2b245a1876b13101df84670e781d2637984a289442130250c4a7909421203a684008862164a3a5c84990ae⟩,
⟨1544,0x66882320eb068832012206802d016009e005,44,0xeee1dac4478b44168e24bc304035d0096061006804960ffa030406a02c0116e1c0038080d90faa39e07419098059c420476b8eda1db63cb076c89452152250074a871f212a250c4a7909421203a688570edc⟩,
⟨1845,0x11907883ac1a009103401680b004f0268124024005,51,0x41b482a8e511a1a399044789880eee21883bf8b3501a012583fe850a058022dc026004d0e001c040c200d901a41c8c6730d011ab039e07418e931d283a5876b8eda1db63cb076c9093128a251084c10a912803a544a790ae1db842508480e9a⟩,
⟨2065,0x3f41e20eb070834019a0b0,8,0x20ae41bc6868df71cc83a4c74a0e96⟩,
⟨2073,0x5200d00580278124088008,3,0x1bfc0c20182⟩,
⟨2102,0x1d60dc06803341600a0048823010e04c,6,0x7dc101d13ce1d9c7498de6⟩,
⟨2847,0xce807341e20eb070834019a0b00500244110087,7,0x360859e89c520b03ee080e101d⟩,
⟨4271,0x23106802c01520a004c8244110087,10,0x5c80a50149027c04f68a411fce3ee07e18bce⟩,
⟨4272,0x66882320f107583a41c20d0048821c0fa06802c0124012005,34,0x31a063d13201ac06868b3d20b242bc4ac0965164a331859a835d0a14012c02681b219cc34046ac0e931d283a6484c109421203a687c20eda1d2e424c8570edc⟩,
⟨4273,0x4641e20eb07483841a00cd05802a4122087034019c0b0057,30,0x59782790d601ad04e806ca1320209440e8965198c276415b0d581d2a3a647c20eda1d2e424c4c408111288253c85710982128424074d0edc⟩,
⟨4274,0x19d0cd10384142091,7,0xff41fc84271b042ca45958b2e⟩,
⟨4275,0x27e08c83ac1800670260124052005,14,0x6385f20a481db83580d821ab03a5874c8f001db2424c8570edc⟩,
⟨4273,0x19a213f04641e20eb07483841a00b0048821c0d005a02c013c092005,44,0x1c3437cc6f8876a2032415459e90b30a1442c441102c41162034c06a06fc103242c04c40811123c33986808d581d26379876d8f2c1db2424c4a2894421301dac39a82ce2102250c4a7909421203a688570edc⟩,
⟨4275,0x8c83c41d60b104881a0092005,17,0x175009a02f8358050a16762cd42dd0ce61a02356074c8f001db2424c8570edc⟩,
⟨4273,0x66884fc11907883ac1d20d0048821c0d005a02c013c092005,45,0x836158a2c941fc835d0810218802580d010321ff406a02c0116e1c0038080d90e4c223c85890b30ed61cd473c0e8321300b388408ed71db63cb076c89451d2e424c4a190a912803a544a790ae1db842508480e9a⟩,
⟨4276,0x1fa0eb06e034019a0a004e826412204c,9,0xfcf203a2ac03b38ac518222e247498de6⟩,
⟨4277,0xe683f41e00eb07483841b80c8,11,0x39987288dc220e0411080e101a1cf03a0c7498e96⟩,
⟨4273,0xcd104641d60e9067032012208703401680b0005,69,0xe661b8439448231070200836543b510b5111e10201fc90b4164a0d743b5898810c4012c3bf08ce01a0206440084960ffa030406a02c0116e1c0038080d90e4e24c485886080f3a37f47498e961bcc39c473c0e83059c420476b8eda1db63cb076c89451d2e424c4a210982152250074a871f212a250c4a7909421203a688570edc⟩,
⟨4278,0x2320eb02e01680b004f024811c024005,21,0xd00ffa035016008b70e001c0473c0e8321303b5c76d90a912803a544a790ae1db842508480e9a⟩,
⟨4279,0x19a20e784641d60e90680330190091047021c0d00580280134094005,55,0x39081a88dc21ca22b3c59a8988147229043be0862164a2f380f901f406ba1428022804b009a06c80c20ce61a02356073c0e831d263a5879b8ed71e583b6474b909312884260069071f212a250c4a7909421203a688570edc1f863ee07d6102320884080836901f⟩,
⟨4279,0xcd1073c2320eb074834019e0cc064024410e06802c0134094005,38,0x64c8e6313b234344e390b22166223c49787240e4a42dc82c10441f70408881010231cf03a0c7498e942130250074a89451d2e424c38f90951286253c84a10901d3442b876e09ec⟩,
⟨4272,0x334411907583a41a00c7048823810e06802c0134092005,36,0x1cc827404c40a41216042c8285088f21660134392092f0304036406c09e40e2a33986808d581e583b644a00e95128a3a5c8498944129e42b876e10982128424074d00d2⟩,
⟨4280,0xcd107c03d019008c83ac1d20d00668320122087034014409a005,32,0x1932398c4ec8d0d04f242c8859888f125e1c9039282b61cf03a0c7498e942130250074a89451d2e424c38f90951286253c84a10901d3442b876e078e⟩,
⟨4272,0x66884fc11907583a41a00cf064024410e06802c0134094005,49,0xa0e17d603f45628c8914722904592835d0a14012c02681b2030842e07270bea0f1c41608220fc91f7042dc811102020462bbc85800d219cc34046ac0e941bcc00887960ed91d2e424c38f90951286253c84a10901d3442b876e09ec⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨4279,0x194813f089433419008c83ac1d20d006403181620a004882380d004c,36,0x142234b05f5876e1c9c2fa856280fd1b0428e46448b3414da32608598d581cf03a0c74b099b004400845540e9721261c7c84a876b1286253c84a10901d3442b876e1044⟩,
⟨4280,0x194813f08943e019a0c804641d60e9068032018c0a004882380d004c,22,0x7468d0d193232604ec8a3f216e39e07418e931d28266c554076b1286253c84a10901d3442b876e1044⟩,
⟨4281,0x8c84041e20eb07481a00c205a02c0124032012,22,0x162081b0ffe22c431a062806ec25947468990123c426076c8edb1f083b684a790ae1db842508480e9a⟩,
⟨4282,0x4640e406a03401680b00500248048010005,10,0x38202c41162034c06a018401b23b6c7960ed9⟩,
⟨4283,0xf884641d60e9068032012208903401800b4058,52,0x10f42fa83b58e3b1d1a381083e8735193232605770aef0f2e27644f20d581cf03a0c74a0de6059c1c7c84a89432164223c4a2894f13d842c4010899b16a242048418e9721262db084a10901d3442b876e0aa81f92416480f1054208841588201058⟩,
⟨4283,0x7c42320eb074832012206803001680b0051,57,0xbeb17d42b147020c341b041dac3cd0b340e4a1c9c64c0931216628e452090bb208840787e48fb820ac415082c8d581d28379873890981cf03a0c4a00e950e3e42544a187d52164223c4a2894f13d842c4010899b16a242048418e9721262db084a10901d3442b876e0aa8⟩,
⟨4284,0x1ac7ce807382320ee070833c19408e03501a00b40580270124032005,33,0x81e063e22c419180d410180608421898c084e1c547020e061868380843607970f343b6c7960ed9128842604a287d52174012c16710812106253c8570edc⟩,
⟨4279,0x4641d60e9070832016209103401680b0019,64,0x1be238683b50e4e0df836080c10b3414601c5464c10b7203241107e48fb8203e408081190bc0ed61e803928727126242cc7960ed91d263a506f30e71213039e074189401d2a25143ea90ba00961c7c84a8943059c253c48f10b213d842c4010899b16a242048418e9721262db084a10901d3442b876e0aa8⟩,
⟨4279,0xe784641d60e906402440d006002d01600a204e,53,0xbda149a0d7485b8a411b8428544f20938217009d085801c50f403cc076b0f471db239e074181d41ab0340467307d5056c42c84478945129e42ec4f610b10042266c5a8908121063a5c8498b6c2128424074d10ae1db82aa07e18fb81f92408c8221020⟩,
⟨4279,0x73c2320eb074832012206803001680b0051,48,0x1932276473189c61a1a42cc497876b20fa1c9c39187bc216e41107dc1020204639e07418e931d2842604a00e950e3e42544a187d52164223c4a2894f2162266c0108b5121022db084a10901d342aa08418e97212642b876e10bb⟩,
⟨4280,0x3e0119075838412206802c014409e049,42,0x31a09580c7a25944c406b01cc626404088b3d1a1a42cc497876b0e4e1c8c7c20eda1ab03a4c74a0e99128842604a18940129e3a540108b512102420c74b909316d842508480e9a215c3b7055407d5⟩,
⟨4272,0x2320eb074832012206803001680b0051,75,0xff46c103f916682b1464c0a410ece41147db10191f823efc5268bd61be224e02138e1a04e81dac50a89e41c0830d0701035d21601e5c3cd10bc038a1e8085c10b713d842ec85890b2056c3cc076b0f471db2247873c0e831d263a506f301d41ab03404673002113362d4484090831d2e424c5b60aa80e3e42544a1888f128a253c8570edc2128424074d07d5⟩,
⟨4279,0x4fc11907883ac1d20b10340130022008,29,0x5f20edc148c35a0174017c02082850cac0b743c0076c8ce61a02356074b002116a242048418e9721262db084a10901d3442b876e0aa8⟩,
⟨4283,0x13f04641d606802600a4022008,33,0x1bd052c0a5c0ba05230be41db833486b4017c020876b0f001db2247874b01d41ab03404673002116a242048418e9721262db084a10901d3442b876e0aa8⟩,
⟨4285,0x11903c81d00e406802d016009c04901b8048010005,16,0x304034c07d02c00c18181831985f61dae3c8c76b0f2c1db23e1076d0022⟩,
⟨4272,0x11907583a419006803001680b0051,50,0x3b708940be442f44ac0965198c142885d8988102242dc49787a00ed60ab015502a9009009f08580ce61a02356074b02ce128842604a00e9500422d4484090831d2e424c5b60aa80e3e42544a1888f128a253c8570edc2128424074d07d5⟩,
⟨4279,0x27e13303e80c004c,2,0x3b70894⟩,
⟨4286,0x1af4d6384641f40f107703b01d00e106803340f206802d016009c04901b8048010005,16,0x20ae41bc7058e511cc837c44c407ef12b01ffc85e8944129e42b876e1098⟩,
⟨4286,0x358e11907d03c41dc0ec07403841b40d006682e016e06802d016009c04901b8048010005,17,0xd391c3438e86a0906220ac382c71d8e6312ca42f84219098128a253c8570edc⟩,
⟨4283,0x2320eb06401a00c005a02c014409c011,64,0xed231cc80c900217c82a2882a905620a841647058ca91b0836087020df31c9c389c85f0cad1a5817c885b850a125e42ec3b582ac055201206730d011ab03a4c74a0e961bcc426016709401d2a00845a8908121063a5c8498b6c15501c7c84a888f128a1f5485807a00f3a250c4a79094215c3b708480e9a⟩,
⟨4286,0xda86c842320ee07603981c80dc06a833c19a0ca05c028012208702b814409c04c024811c010005,27,0x25c0138a05158a08706d30b940ece1da880c8fc30182407c81188b70f2e1c1037107151dae42108439093215c3b703ea89ec⟩,
⟨4286,0x36a1ac7ce804641dc0ec07303901c20d506783341940b8048821c0d406802d01600a204e0260124010005,29,0xa0517ac2e2c1ae90bc203c3f0c80c101d0ed41bf00c110be1e583b6484c07d5216427b06f882c41002253c8570edc059c42048418edb⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨4287,0x3645ac710483b81d80e406d03501a00cf066832819008e04381680b004e0260124010005,19,0x12a401382eb043821883b1076a1b2a4064801101f20401e5c518009601a638683f78843⟩,
⟨4286,0x11907583841900b804881a00b40580288138098008,44,0xed4365480c9002203e40803cd0e041be642fc85f0ed7123c39e07418e931d2837984a280212152250074a871f212a1f544f6079d13362d4484090831d2e424c5b60aa80ed6250c4a7909421203a688570edc⟩,
⟨4288,0x11883a016e0a90500264110087,5,0xb90139827287f38fc3⟩,
⟨4289,0x358f9d013384641dc0e8070833c1940ba05702b014008e04381680b00510270124012005,33,0x31f0c0e0cb040608431318109c7020e0618683808436079a204643001ae850a0356012c02681b21db6424c8418944213025144a790ae1db81f542f90d2c⟩,
⟨4290,0x1ce08c83ac1c20c805b82440d005a02c014409c008,34,0x37390be03042f3c38a835d0f2e42f07960ed9123c3a506f300210e3e42543ea89ec0f3a250c4a7899b16a242048418e9721262db084a10901d3442b876e0aa8⟩,
⟨4291,0x23108c83ac1d00d005b828013209104701a006e008,28,0x2e8148c05f05ba0a14290486009d81e003b646730d011ab000844cd8b512102420c74b909316d842508480e9a215c3b705540fb8⟩,
⟨4292,0x36a1b210c804641cc0e4068028012208703401240700370148050010005,12,0x4e087006a09e7116e16e80638174017c3b5c7800ed9⟩,
⟨4286,0x13384641d60e8070832012206802d01600a204e,53,0x9310e4a42cc85f0a41195a276428510c406e6024c1ae90c31f70408c86110c11a5817c86730d011ab03a506f30e71213039e074180212152250074a871f212a1f5485909ec0f3a250c4a7899b16a242048418e9721262db084a10901d3442b876e0aa8⟩,
⟨4283,0x11907583200d006002d01600a204e,48,0x13c81e5c520901e1f70415082c8d09216624bc39290b7217c27b0859027c21761e743d00e931d283a586f3109812803a54010899b16a242048418e9721262db0554071f212a250c4478945129e42b876e109421203a683ea90b0⟩,
⟨4286,0x19d0133073833419007d03b81c20d006683281740b00438180098010,17,0xaee186827904eb8beb1bfa09e47270bea216e225056289e7216409f08409083⟩,
⟨4289,0xda86c8734419008c83981c80d005d02b81580a0048822410e06802480dc028005,10,0x86203730a140d744ec89d80364424c8570edc⟩,
⟨4272,0x8c83ac19006803001680b0051,66,0x862004d0a1417d452a86b413e009e452090c10be442f804a03f9158a279c80f0fe71f923ee082a1059216642e0859092f0ed609f03938723055442ec85807d519cc34046ac0e781d063a5074b0de6213000844cd8b512102420c74b909316d82aa085489401d2a1c7c84a8943111e25144a790ae1db842508480e9a⟩,
⟨4283,0x1ac8d4d87301d80dc068032818804c,2,0x3b5076b⟩,
⟨4273,0x2320eb06803381900b703401800b4058,70,0x498877e0e6a42ec6ca84961002407480287fb10c40b0045b90c0216c1c0038090b10f3a3b5c76d0e931bcc39c484c0e781d06266c85489401d2a03647960ed90364013c026050a009a34046ac0ce606ba012c859027c009042e885802ce123c1c7c84a894300422d445b60aa82102420c74b9093111e25144a790ae1db842508480e9a⟩,
⟨4273,0x26708c83ac1a00c803401800b4058,49,0x102001fa1e5c4f607bc21623a506f300220e2a03647960ed9036409f0024107e144214280268d011ab033985078d2c13360d7402590ba21600b3848f071f212a250c4a7802116a242045b6109421203a6855410831d2e424c8570edc⟩,
⟨4289,0x8c83ac1a20c803401800b4058,28,0xf3a18205a2888f128a09f002410ba21600b3848f071f212a250c4a7802116a22db084a10901d342aa084090831d2e424c8570edc⟩,
⟨4290,0x3645ac8d4d89981f40ee06d03401940c605d0280132091044021c0c004e,23,0x2f5870d0a4d10ee28385f58ac50f0a28e47e48fb81f86408c3cb89ec1bd442dc3ce87a0111e42505f50894⟩,
⟨1845,0x4641d60c803401800b4058,77,0x9310efc1cd485d8d95203240047df8a4d092c2f601ab88010ff6218840602c0116e42d838007012184210c727089421624304859035d04f80130027804b009006c838a90ba01b242c04478ed71db43cb076c891e1ab03a4c74a0e961bcc0b3873890981cf03a0c4a2802113362d4484090831d2e424c5b60aa82152250074a871f212a250c4a79094212042b876e0e9a⟩,
⟨4272,0x2320eb06802440d006102d016009e049,39,0x42d03b583f913102c943bb84080ff40d7443102c0009642d838010ba01b21c9876b8f2c1db2247816709442130250c4a7802116a242048418e9721262db084a10901d3442b876e0aa8⟩,
⟨4273,0x3591a9b0e783b01c80dc06803281900b8050026411004c,11,0x29286d30b941b2a42ec80c90021f86407c8101023⟩,
⟨4273,0x36f9ac80a403ac1c20dc0680320182099048821c0d006102c0138098005,28,0x167a415c4978fc10e54293406c88a5142a1c543cd079721622f404ec0e781d263a506f3109821281c7c84a89ec0f3a424074d0b2e⟩,
⟨4278,0x8c83ac1c20c104881a00c205a02c0138092019,33,0xb3d125e41603951022217442f0025891e1d28379884c02ce12803a5401089ec0f3a250c4a7899b16a242048418e9721262db084a10901d3442b876e0aa8⟩,
⟨4273,0x4cc119075834019009103401680b004c,55,0x20001758049009e26203f790bf108637d46f88df310c442c41ae90b61cc436083b7076b1dae3cb076c8e781d263a5074b0de6128842604a00e95128a00843d009ec0f3a42c039a871f212a250c4a7899b16a242048418e9721262db084a10901d3442b876e0aa8⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨4273,0x26608c83ac1a00c804881a00b4058,70,0x3be84650b2a37a823c88aa0d7e1ac06c10931166842cc2dd10af164a408c1ae850a0f2e012c02681b20e2a42e806c872421623dd87960ed91eb83b6048f0ce61a02356074a0e961bcc3a641670e71213039e074189401d2a00843d009ec0f3a42c039a871f212a250c4a7899b16a242048418e9721262db084a10901d3442b876e0aa8⟩,
⟨4278,0x11907583681a00cf06382dc13209103401840b0049,36,0x1f6c29047e090b3139424bc5c5872a1c34036451807151e583b6484c09401d2a25144a7802113d827604cd8b512102420c5b6109421203a685540b251d2e424c8570edc⟩,
⟨4284,0x8c83ac1a00c005b8264122068030816009c049,39,0x325c8598a4114423fb47dc00fd204640803cb90b61c9c36086730d011d283798011002113d81e744a1894f13b02c94507899b16a242048418e9721262db084a10901d3442b876e0aa8⟩,
⟨4287,0xe784641d60d0064030416e09904882380d0037,36,0x9a430c2850c98166842cc52090441f7040808118ce61a02356073c0e8300421c7c84a8943129e27604cd8b512102420c5b6109421203a685540b251d2e424c8570edc⟩,
⟨4278,0x8c83ac1a00c805b8264122068030816009c037,50,0x85d8d95203240047da0a41216624bc392072a1c4e036472390b60e2a1e683cb90bf21782c944ec0f2c1db239e07498e941bcc42604a00e9500421c7c84a89ec0f3a250c4a7899b16a242048418e9721262db084a10901d3442b876e0aa8⟩,
⟨4284,0x39c119077034019e0ca04701c80d406802d016009c04901b8064024005,17,0x605063422c419280d40588060805a086c0e2a1e683cb8ed61db63cb076c804b⟩,
⟨4272,0x8c83ac1a00c804881a00b4058,46,0x85c8d0d1a12416081110bc216624bc39510ba00960d7485b0d2c0be442c44f6079d216024787498e941bcc426016709401d2a00844cd8b512102420c74b909316d82aa038f90951286253c84a1090215c3b7074d0735⟩,
⟨4273,0x4640e406a03401840b40580248048022005,3,0x42e81558048⟩,
⟨1544,0x2320eb06401a00b4058,59,0x1c1016208b10eee1df80f901f40ed624c45a10b46008a013c0e2879d2174036430407d5216009f085887351db63cc076b0f371dae3cb076c891e03a835606808ce6059c39c484c0e781d06250074a802116a242048418e9721262db0554071f212a250c4a79094212042b876e0e9a⟩,
⟨1845,0x36f9b4fd4d84641a20cf04881840b6058028011008200c,19,0x1d500f907bd0ef21afc3b5893116842d185a28f371dae3d7076c0943129e42508570edc⟩,
⟨4272,0x24a0a601840b6050027813408800c,4,0x3e41d343c70779⟩,
⟨4278,0x358f9d008c831814c099048822010e065030816c092021,20,0x109a26ec4f50965084e188c21684711f083b6884c10a0128a253c8570edc0d6836084290b25⟩,
⟨1845,0xdbe6a6f3a011907303901a20a904c8244110087030816c0b0050024811c08800c,31,0x1afc4988466168842d85108d2c1cc42d0c3b590b0116e1c043d4879d0e6a3cdc76b8f5c1db039c484c0943129e42508570edc21521ad04290715⟩,
⟨4278,0x36f9b210f803b81d80d005802040c2041,4,0x125e343435f8990⟩,
⟨4281,0xdeb03ac1a009904881840ba05b,20,0x216826203b583f9108c1de420588622106251084c0943129e42508480e9a164a3a5c84990ae⟩,
⟨4284,0x67401a00b805802641220880438184082021,13,0xfb61f8229045240a0e13d42e2421383f9085a0ff88418b25⟩,
⟨1845,0x2320eb04881a00c205b02c0140092009,58,0x3ce079d0f5221b023190bc217242d882c9023215e1cd438a80d91e583b647ae0ed81cf03a0c7498e941bcc42604a18940129e3a544cd86b40364013c0228bce166814280268d011ab033986c10852164a0d74025802116a242045b6109421203a6855410831d2e424c8570edc⟩,
⟨1845,0x11907582440d006102d8160092009,55,0x21b03cd0468216c27b059e905920461e7449790bc217242bc393072a0faa1cd45928b34179c0d74285004b009a06c87ae0ed819cc34046ac0e931d28379884c09431280253c74a802113362d44840908316d842508480e9a15501ad06c108521d2e424c8570edc⟩,
⟨4281,0x6f5b7520f107703b01a00cf065030416008e030817c0b604e,8,0x1a1a41606c5902213181e68424086c⟩,
⟨4278,0x3e011907883ac1a00b004881840bc05b,34,0x3078681109617e84c40965131817c86c50d891b1639886868b3d216c3e5076b0e931d28251084c0940129e42508480e9a1d2a1ad06c108521d2e424c8570edc⟩,
⟨4275,0x11907582440d006102d81600a2049,57,0x1e1080409982458064012a29040c109e40e2a2bbc80f0fb820a8416485b10b913d842cc3ce892f0e4c1ca83ea8ee41dae3cb076c8e931d2837984a21098128625004a78e950042266c5a8908121062db084a10901d342aa083e86b41b04214874b9093215c3b7015b0735⟩,
⟨1845,0x8c83ac122068030816c0b0049,52,0x3c20ff820103f915a41d8885d9019203e1e5c5a109ec0f3a1c043b588b101a4019004a80d40df81c540c200d921661cd47720ed71e583b6448f0e931d2837984a1894f0042266c5a8908121062db084a10901d342aa035a08521d2e424c8570edc⟩,
⟨4275,0x6a6c2320ee06803281820ba05702b0140091043815809c04902380e006e005,23,0x29047dc0b3413b2408c2850797018e27b007d079d1e463b587800ed92126250c4a79094215c3b700110715⟩,
⟨4278,0x34018c0b0053028012c091047022010e006,3,0x3ed407e8a41⟩,
⟨4281,0x22505c02dc1600a90500264110087,5,0xb90143227287f20fc0⟩,
⟨4287,0x3645ac70cc03841b40b70500264110087,6,0x70d0bd8171629344e50a0f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨4275,0x8c83ac1a00c804881a00b0047,79,0x188061f8d471b0a21346390c781b84286452a8fe51f8242fc7fe10b9167a419482c9047215e288459a035d0a14012c02681b21032035045b870121663cb076c8ce61a02356073c0e831d28379884c002113362d448408b6c155042a44a00e952140214040b90b2111e251484185f50be41ad06978d2c11281cd438f90951286253c84a10901d34360842906081d2e424c8570edc⟩,
⟨4289,0x4641d60c804881a00b0050,48,0x3e81df802288b710321c043a680d212621e743b58b47168a2d0c85980d91e6e3b5c7960ed91ce2426073c0e8300422d4484090831d2e424c5b60aa82152250074a888f0e6a182038f9095128625144a790ae1db842508480e9a⟩,
⟨4290,0x4641d60e106082dc12206802c0144092009,35,0x1e744e390b81f6a416485c90af16680d74285004b009a06c86730d011ab0250c4a7802113362d448408b6c2128424074d0aa82164420c74b9093215c3b7069787d5⟩,
⟨4291,0x1af6d646a6c1dc0ec07083401940c40580280122088043816c09c04c,14,0x4278df1146042ec3cb9019203c3ed07d989c713d81e7484a076b⟩,
⟨1845,0x2320eb06402440d0058,80,0x7f4078420f03f90ce42b484c407622176204458f8d8420b224bc85c072721862cd04ec850a018e22c43b58064012a035037386fc0304430885987d5218217d469605f22164225044787351dc83b5c7800f2c1db224786730d011ab03a4c74a0de6128842604a00e950042266c5a8908121062db055410a0128a1c7c84a8943129e42508480e9a0d68360842906081d2e424c8570edc⟩,
⟨2847,0x5e00fa0790340160082038,3,0x18d03650958⟩,
⟨4275,0x9282320eb07083681a006802c0144092011,59,0x31e06a20a1d198c38ec4b28b1f20c43f9c4c4105620b2204468685f5195236102f9092f0ed6225015602a905563e1076d0e931d28251084c094312803a544a2894f133632bc285008200422d4484090831d2e2db084a10901d342aa07800ed90d68340484990ae1db835606730d82⟩,
⟨4280,0x6b235361cc0c603b01a00ca06202b012004c,5,0xabf15a41d8885d876b⟩,
⟨4289,0x1ac8d4de68839811c07603401940c40260104022005,7,0xfe403b0ad210c41d8885d876b⟩,
⟨4275,0x49411907583841b40d00340160092011,45,0x28e0282050812c0797203c4060860879d0e0222c4069006401a81bf038a818401b242cc7720ed71e583b3076c891e1d263a506f30943129e1ad0024002116a242048418e9721262db084a10901d3442b876e0aa8⟩,
⟨4275,0x24a08c83ac1c20da0340160092011,28,0xe021d6c45880d201a8061006c87d521663cb076c891e1286253c024002116a242048418e9721262db084a10901d3442b876e0aa8⟩,
⟨1845,0x11907583200d0058,55,0x17242de0466037a16a42d605af05400a740a30064030817c815582931cc4223c859804804f81cd46c106b410a42140304071f212a00844a2894316a2253c5b610812128420c84801d41d2e3a685540d581a02339848f0ed61e583b3076c8f5c1db0424c8570edc⟩,
⟨4275,0x12505801c006102d81600a0031,7,0x2114233046508de16bc35a0d82⟩,
⟨4290,0x5e0100079034019c0b0037,2,0x412860c⟩,
⟨1615,0x69bb3a208b,3,0x1984327908f⟩,
⟨4291,0x2000f407883b01d00e506803101820a9,5,0x10551a1431686548c69⟩,
⟨4293,0x6d436420f107482a40cc064,3,0x22dc65e8cc1⟩,
⟨4294,0x1a40ce883c41620a9,3,0x332c64f0ca3⟩,
⟨1626,0x34dc24b07882c415205b,6,0x32910c60cb421384291087⟩,
⟨4295,0x1a6ed1f892c180040,3,0x356c35806b1⟩,
⟨4296,0xd3765dc2500a804c019c060005,7,0x1438058108306b642048421087⟩,
⟨4297,0x1a6c08c03001740980480160074005,7,0x1cc13e035d2102420c3239089⟩,
⟨4298,0x3880f107083641a20c5,4,0x1b2637bc6e40da6⟩,
⟨4299,0x46211906d03581a80c004e0260120072,37,0xe305460ff0201005806ea0118141027c0c8e0fe41ae90811ab619a484190892120425070d09451e363b3076190ae1db43b6476b0edc1f920088010099a15422d685f50d82⟩,
⟨4300,0xdd587f82000f3070830013e04101e00e0060020,11,0x35c061d098d0d0a1a3822984521d543aac78e90ae⟩,
⟨4301,0xa401c40ce058028013c092044,3,0x1b743808742⟩,
⟨4302,0x5c00f20710358140092041,5,0x7bf0d8e1d1048a0915⟩,
⟨4303,0x66e84960e10508260030010,9,0x3fd068a10945948b2b04f80d741ad9084⟩,
⟨4304,0x99c0ee03f,3,0x17f069605f2⟩,
⟨4305,0x10e83c41dc0be0578298122087,3,0x2ba059d09eb⟩,
⟨4306,0x6701b80d505e028013a08c,2,0x5580b8f⟩,
⟨4307,0x7f02000fd07a03c41b80ad,3,0x357c6738cdd⟩,
⟨4308,0xe503681980cb,2,0x3a40758⟩,
⟨4309,0xef03ec1be0da06b033817e09e,2,0x6108d75⟩,
⟨4310,0x3a81c80d406602d015808a012,4,0x58622c837c06fb⟩,
⟨4311,0x36460f807501ec0ea066,4,0x11ac242c4a40918⟩,
⟨1868,0x14c0a503300d805c02d013408800c,5,0x74c0ea21d600fb81f5⟩,
⟨4312,0x11283d81e20e8073831815e087,3,0x32005130cff⟩,
⟨4313,0xf804001e20ec074039c19e0cd,3,0x382c6f60e08⟩,
⟨4314,0x8842000fd07a03c41c00da06a033015a09c,4,0x21a630188369031⟩,
⟨4315,0x1bd7ce8092c0ea05802a8064010005,6,0x2f002c060412a437c07fb⟩,
⟨4316,0x1a42ce882b815806b,4,0xaf815302c70567⟩,
⟨4317,0x34859d105702b0150028,5,0x57c0aa21434271908d⟩,
⟨4318,0x1a6ece882e815c0ac,7,0x15f02a605840ab419488478ccb⟩,
⟨1360,0x6b2b3760eb,2,0x2b60550⟩,
⟨1388,0x35959d107582a0074028,5,0x65321ba35606808ce6⟩,
⟨4319,0x1d80d005e02c015a0a40500244118087,3,0x3ed04f38ab4⟩,
⟨4320,0xdeb81d00c205802a8134088014,2,0x3bb82f0⟩,
⟨4321,0xdd485241f806c0340194088024,5,0x8d3092626207950f2f⟩,
⟨4322,0x6d436460ed05681f00e4064,4,0x19c826244618945⟩,
⟨4323,0x19e070835c1820b7050027c12c08e,3,0x2b946158c36⟩,
⟨4324,0xdb039c1ae0be05c02dc164087,4,0x173c289c50a0d38⟩,
⟨4325,0x20904001f40e406c03501980b8041,3,0x1af04578f8e⟩,
⟨4326,0x17804001fc0fa07902480e006e029,4,0xc74183c4ac0529⟩,
⟨4327,0x10881f40e80680328134092024,3,0x12543bf86e9⟩,
⟨4328,0x375407201700b0016004,6,0x8409083003a07580e71093⟩,
⟨4329,0x67019a0bc0500274134094,3,0x2b485560b71⟩,
⟨4330,0x1a6e07582e8150028,3,0x14286808ce6⟩,
⟨4331,0x3901c00cc06401d80c4050010,6,0x78488b304d419702c2055a⟩,
⟨4332,0x1acace8822c0d603a,5,0x10dc0ca62a905530aa5⟩,
⟨4333,0x6dfb6461f008003fc1fa0f107503a01a00b0,5,0xe701d0839e46858d0a⟩,
⟨4334,0x3200d0058028012208b,3,0x2aa854e8a9c⟩,
⟨4335,0x11883fc1e20be05802bc14c08e,2,0x6810aed⟩,
⟨4336,0x8e03040b8041018807402800c,3,0x78823785a9⟩,
⟨4337,0x1ac90fc03f41ec0c105c01840b2049,4,0x12c834fc39c8837⟩,
⟨4338,0x5e010007903a01a00b0041,2,0x31e8634⟩,
⟨4339,0x6681b40ba050826c132091,3,0x2fac5910b21⟩,
⟨4340,0x65e012004900c8028012004,3,0x40c8810e⟩,
⟨4341,0x5c00e206b0308124082030,5,0x59e0e541afc48a0915⟩,
⟨4342,0x5c00e206b0308104060011,5,0x59e05661afc48a0915⟩,
⟨4343,0x19bacbb850018008002080dc060020,9,0x3aa080410c42298457074a2fa86c105f5⟩,
⟨4343,0x19bacbb850018008002080dc060011,7,0xea8142828a21ee0e945f50d82⟩,
⟨4344,0xa0030010004101b80c003e011,3,0x115c218828a⟩,
⟨4345,0xdbf6c8c1e60ea,3,0x39c07430e7b⟩,
⟨4346,0xda96c8c1e606b,5,0x8b811d0233473d8e86⟩,
⟨4347,0x19d00f004001c20de06e0340042019,3,0x221c1b5848b⟩,
⟨4348,0x4a00f206801800a404c005,2,0x29280c4⟩,
⟨4349,0x1babd656a741e20ed05682000d6061,6,0x3bd885413121db06738ce0⟩,
⟨2266,0x6dfb6460f107503a4192066,3,0x23686ea0dd6⟩,
⟨4350,0x33a194808c02600c20580248104070014,6,0x6011e01780dac1ae9083⟩,
⟨4351,0x1aca054022c0d6028,9,0x57c09c8194c5520aa6154a19702b3858e⟩,
⟨4352,0x1fa0f407083601aa0c405c0280132087,5,0xfc316fc28147140b8b⟩,
⟨4353,0xb0038010006102d81600a001b,3,0x1ef41e583ca⟩,
⟨4354,0x1a42ce882d80d6036,7,0x153066a05ef0ae0159c2c71088⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨4355,0x1b24d6483681ac0d4,6,0x3ef08170ff2211070e10a1⟩,
⟨4356,0x35959771258300176040,3,0x1ab46ad0cda⟩,
⟨4357,0x1258124052009,3,0x2c0268110⟩,
⟨4358,0x6f5c0e803b01c0090036014,3,0xb981e003c1⟩,
⟨4359,0xf004001c20db06c0340136060,3,0x22285ff8c00⟩,
⟨4360,0x7201d00d80680324188087,3,0x279052e0d8f⟩,
⟨4361,0x11483fc1dc0e8073831816e087,3,0x320469e0a27⟩,
⟨4362,0x26607d03c41a20c9,6,0x6f50dfd1cc4371c6e50dc5⟩,
⟨4363,0x19d01258084032011,3,0xf7413f8280⟩,
⟨4364,0xd37674416c0ae056810407e03a,6,0x2c105ec0a7242202b58cda⟩,
⟨4365,0x34859d105b02a00f2039,4,0xa1a17bc29285f6⟩,
⟨222,0x6c935360f8070033819807202d015809c005,9,0xde215c1f6c448096412861e743ac909c⟩,
⟨4366,0x2c00e004001f40f206102b814009e04d,4,0xf7a1e9c409877b⟩,
⟨4367,0x8841e40da06c8324132092,3,0x2d305e90bd3⟩,
⟨4368,0x11283d01700b2056827413608d,4,0x16e82b4c5650c0e⟩,
⟨4369,0x7c02000f107703a01a00ad,3,0x33646858e0b⟩,
⟨4370,0x8941b20d505e02e01640a4,3,0x2dd07130b95⟩,
⟨4371,0x3901a80cc05a02b013408a005,5,0x2c31164035406b0089⟩,
⟨4372,0xd6483f01f00e707001c80d405a02c0158028005,19,0x1fe817800d7131242b845688d60fb622404b20943213423bc48910a6122225047430e83⟩,
⟨4373,0x33a009e04c02400b00500278134082005,13,0xecc02823b6402d0235008c01cc13e036506ba42042139083⟩,
⟨4374,0x6f5b753b2107e03e0102041,4,0xd9425944c410ae⟩,
⟨4375,0x19a4094026012004101800a404c005,5,0x27c06b601f40548524⟩,
⟨4376,0x1af406b03380e405a02b01500a0030010007c022005,7,0x19c11a8ec90f3e0afc4060089⟩,
⟨4377,0x4401c00c005202600a0044018005,5,0x2a1e02011c03e80be⟩,
⟨4378,0x6bdb595a6f07e03e01c00d606703300a0020,16,0x8c61e9c44c08131ec020344b2077b131242b83cf076c212a22388499092⟩,
⟨4379,0xd404401d00c405802900a0044018005,6,0xde8026052e011c05f0052⟩,
⟨4380,0x19a4094026012003801800a404c005,4,0x4f80d6c03e80a9⟩,
⟨4381,0x669049609804800a4012005,4,0x4f80d6c0ca804a⟩,
⟨4382,0x4380d4050826c130095,2,0x5c10b8c⟩,
⟨4383,0xd6469b819c0a804801840a2028,8,0x4f80ac4840879d210642402870510⟩,
⟨4384,0x37560fc04001e80d805c,4,0x10aa3e4c4c490ae⟩,
⟨4385,0x1ac606702400c2051,8,0x2102420c13e1089056242403cf9094⟩,
⟨4386,0x668813809804801700b004101c0080010005,7,0x3b9003b0ed704f800f81fc9081⟩,
⟨4387,0x6eac1f80fa04001f80d806602e016808203a,10,0x4588f8a0d7819347c9912010a81af84c490ae⟩,
⟨4386,0x334409c04c02400b80580208080010005,3,0xdd4891035d⟩,
⟨4251,0x1acb,4,0x2146428084e109b⟩,
⟨4252,0xd9267ab3760f807382a0060008,17,0x17f115a3c0c4b20950213442b884a89122126424848f850c210e3a0c477909b⟩,
⟨4388,0x4700b80410100074034014,2,0x16a8402⟩,
⟨4389,0x6c841f008003b01d00b00410100064028008,8,0xc6c25947c210ae1db43b700af8375⟩,
⟨4390,0x13605b02040ec04101e80e006e016,3,0xc5833805d1⟩,
⟨4391,0xd9169b84960d605b0158074036,11,0x42504061090108619447270d5b10a442202ea85f1⟩,
⟨4392,0x4640f807001e00c005a02000e8050010005,12,0xeba1bcc37d01eb0052078805f805f1db23b907b40ed7⟩,
⟨4393,0x197608c830012004101e00e006002d0100078010005,10,0x2c80e304f83b0c76b0ecc1db23c6c76d0022⟩,
⟨4394,0x45210007f83f41e40f107503a01a00b0,6,0x7360e841cf2342c6851057⟩,
⟨4395,0xca404400a0030010005c02200e,4,0x21800300a70067⟩,
⟨4396,0x3e010007883ac1d00d0,3,0x382c74a0e93⟩,
⟨4397,0x7201d00d8064831014e087,3,0x296c4f00a28⟩,
⟨4398,0x8901d40c105f82dc15808a,3,0x2a5467a0d31⟩,
⟨4399,0x34dc0c005d02a0072019,5,0x108b0a1e1ac01b80375⟩,
⟨1712,0x69bb4800c005d02a0062011,5,0x50f0536422c35802a6⟩,
⟨4400,0x1cc07283701a00cd06482b411804c,3,0x1d9066f8d98⟩,
⟨4401,0x26610e83a81cc0e405b82a412c087,3,0x282c7348fee⟩,
⟨4402,0xd1f06d81e60a9043810407e02f,7,0x178065685f10b041a387550d26⟩,
⟨4403,0x1af407981e40c2059,5,0x7df10261fd47158e38⟩,
⟨4404,0x36a1b21d7a05041f00f304001a00c2041,16,0x103622dc3ef88d20ffe43c889989651f0442b878c8f1d1c5638e073d8e86⟩,
⟨4405,0x347c23106d03401600a004d8244110087,6,0x66609eb137a29047e48fb8⟩,
⟨4406,0x36a1b21d7a05e01e608003c81a00b0041,11,0x207445b87df11a41ffc87908251c5638e073d8e86⟩,
⟨4407,0x1a6c07983841b00bc054829013a099,11,0x3f085028b7617122f385e68ea91a4c42244d40b6a⟩,
⟨4408,0xdd503e01e60ea06d01680b2019,6,0x1c7884312ca3a444210eb0⟩,
⟨4409,0x1baad3603c81c00b905482740b003d,85,0xc8120de3a108698cc7131824bc365842a1464203888b0965128839c441c889310ae218817580d7057e244040d08d41320250011108ae08ae25804a3824609a2130426a854d062c0c382ad85740cec174449102ce2102353865808521c9c422c7488e9a181810c43238edc1dae3c287750ed61e363b68168832207ba10402f886511ab619a4656836d012600804d40b5a17d43608657835d179c420c8448645⟩,
⟨4410,0x3fa10007f83f41f00f207883a81d00e006c82c0130091,6,0x5a08bc3225440b0837906e⟩,
⟨4411,0x1a3e133092c3f810007f83f41e80f107403701780b0054824410e07a,14,0x6859056168c3f906fe8a5512de28806810dfa1998357c86989d9⟩,
⟨4412,0x3755a6c07903801720a904e81f00c0058,73,0x2ef01aa1ffc3b687f1182a3890431113b2274331c325898c125e24403658940222c25944a2087210720de44478893124435246a70cb01a5821487270e911d343b7076d8f871dac16e82d2899008b609f01518452227210c478d8eda05a20c881ee84100be219446568093004026a05ad0bea0c8a0db41ae8bce0c8e19a46ad8d82195e42048419089⟩,
⟨4413,0x1ac6133092c2c00fd070037413a07a030816004001f,8,0x8c810f03b787a00eda25bc60a8862⟩,
⟨4414,0x6a6b4d811907883a41720a903d01c80c2058,22,0x2590ba0e561c8465b08fe12440b38840835d179c420c6960cad10a4422401009a816b42fa86c10caf⟩,
⟨4409,0x1baad3603c81c00b905482740f8058,72,0x1bfa25bc5a30b44225441bc89d913e227a26304c4090512d024ec486109412a4426032589650d841b0089e027c13200a8c2d285ba08b6114889c8f5c1e363e1c76c0eda1dac3b70168832208620f742080e9a124442043228d491a9c32c0696036d10a4191c7230e4e0be219446ad8669195a024c01009a816b42fa86c10caf06ba2f388419089⟩,
⟨4412,0x9984960ff07e83c41a2091,6,0x4bb896f1bd437f45a30b44⟩,
⟨4413,0xd3607f42000ff07e83c81e20e805c82a40b001d,33,0xecc028c3b6402300580546432413e113c0faa44a85488e9a155242046960cad06da0d745e710830c8e19a46ad9089004026a05ad0bea1b0432bc836106f⟩,
⟨4414,0x1af2d36030013009002c00e006e01d,24,0xa741608894845200d8011815190c904f842041b6835d210600804d40b5a17d40ff420106470cd2356c6c11089⟩,
⟨4415,0xd6368f83fa0fd07a03c81d40e806002f01600a9052024410e07c030816808203801b808003a014,36,0xb701524229044b0e983c6c7b50f391e603b9c7730ee303c410183b68ac704381bf055c0c5c19c823502c105511cd833302758a221440295429a840213b241bc7f39071⟩,
⟨4416,0x4520f207503a41920a9,3,0x39b06598cb4⟩,
⟨4415,0x1ac6d3607f41fa0f205c82a412207c03901840b001d,48,0x8b01b08325872b1e363e1c85d0eda1dac012c05e0721228023f889f906f1d34248816710810c8a35246388d4e1a580db442905f10ca232b4049802013502d685f5035d179c420c20106470cd2356c6c11089195e42502848535⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨4417,0xd36099818009803e01c80d006102c0124078037,27,0x1160361064b0e563c6c7c390ba1db43b5802580bc12440b38840836d06ba420c42906470cd2356c844802013502d685f50d82⟩,
⟨4418,0xda66c7c1cc0e4,3,0x231c46088db⟩,
⟨4419,0xdd56a6b4d80f207482e415207c03901840b003c,50,0x3ff82bf21e40b507c10ed81e323c5c22986bf0b4a24ec483090f228432cc65b0cb40e42450447f0e9a12440b388408645196034b01b688520c8e391872705f10ca2356c3348cad012600804d40b5a17d43608657835d179c420c8448940⟩,
⟨4420,0x3755a6c07903a01cc0e406482e41600a903901840b001d,49,0x40803c40afc02282d402cc3b607720f191e303c5c22586c009d624ec545890f1cdc450874d0aa912440b3884085350c8a32c01b688521c8c39382f88651195a024c01009a816b42fa81ae8bce2106100832386691ab636088448caf⟩,
⟨4421,0x1a6c0a082000f207203201680b003801b8080032014,14,0x15f862a05a818307c10ed8115c3c6478b8922059c42048419089⟩,
⟨4422,0xdd56d374d810007e83c81d00e506482e415209103901840b003c,42,0x68510591cf22d04545890609d616942258453228a1b0049d890f1d342aa4491064519600db442906470be219446ad8669195a024c01009a816b42fa86c10caf06ba2f3884190891280142429a88d4⟩,
⟨4423,0xd796b181920c7043819c0c205801c00dc040019,13,0xed605a20c683d383250c0a20383cf8a2c14561c540498020⟩,
⟨2488,0xf407903a01ca0da06483181740b0054829814809f04e026c122087,20,0x18b42b5c6cd89b814702d385d70a121f6e03ec7f28fe61fc63f8852a8b5a004400804ec89ea⟩,
⟨4314,0x8003f41e80f107403941c00da06482c015a0a904e024812208a,8,0x1b3643685461055194e2d0459b0ce4⟩,
⟨745,0xdd56bcb58da6c07c03c81e00e5064831418007203381840b803e01c008003a014,28,0xb4a11484828f1b12763b9c17481e600c01fc43b68d9b1b301bf074d09221c8c393801009a816b42fa820106470cd2356c6c11089⟩,
⟨745,0x1baad9069b02000fd07903981c00c905c82a40f8058,67,0x38906030a5b158e403455a903318b4316c62e02e921b4218867209840b0433302758a201370451c46d914622882aa46a48c711a9c32c01b68e46012600801ae842707fa27644d40b5a17d4142429a914321281008323913f227c21084290e4e0be219446ad86691b0432b46578bce0c8a224c4a9109807f244e48419089⟩,
⟨745,0xdd56c834d810007e83c81c00c905c82a40f8058,53,0x1e2080c3b9010e076d1dae28e051f82d1175c0cfc7da89ba151a0ba4554836d012600801ae89d913d4109c1fe89a816b42fa8284913e1084214872705f10ca232b45e706450a6a450c84a10981126254820103f92272420c32386691ab636088448caf⟩,
⟨4422,0xdd56b1b4d820508003c81d00e705c82a4122072034818409201d,42,0x54d0b440eda241482b003c12763f907f1074001a81d040608a55115c28884778e9a15522488658036d1c8c393820106470cd2356c4ec85090a6a012c01009a816b42fa86c10caf06ba2f388419089⟩,
⟨4424,0xf804001fa0f10740334160091,3,0x34286fd0b44⟩,
⟨4425,0x1a3e0fe04702000fd07a03c81d40e807303341780b0054824411a08701e008003a014,12,0x1cd23f886fc8a551abe28804310ccc03c42b1c10e09d9⟩,
⟨4426,0xa003000fe06102080f006e020,2,0x22c06c2⟩,
⟨4427,0x8e018409a03c0100074028005,3,0x7882030060⟩,
⟨4425,0x34d81fc08003f41e40e8073033c19a0c805c82a412207202c014009201d,47,0x1bf00c18c5e115c37e446a0e691f703ecc51d0b4222923a684910d4918e235383288093080427644f5042707fa142429a804b1dac3b9076b8f2c1db202f032386691ab600804d40b5a17d436081b6835d210642246578bce⟩,
⟨745,0x6eab641a6c08003f41e40e005c82a40f8058,52,0xeda45246fe875e0e56452c325914a228c3c6c7720f871db43b5c76b114101781c841748d2c06da024c01009a816b42fa81ae914321281008323913f227c21084290e4e0be219446ad86691b0432b46578bce0c8a224c4a9109807f244e48419089⟩,
⟨4417,0x1b20cd10998496205070026010007a02d016009e049020808003a005,13,0x2bf0f4e102023304651eb83b6039580bc059c42044a90893⟩,
⟨4422,0x3755a6c07e83c81d00e6068033c19a0c905c82c015208803901840b001d,14,0x8068a5a18b436606fc9144145631c46a709a816b42fa86c10caf⟩,
⟨4417,0xd9066884cc24b070026010007a02d016009e049020808003a005,3,0x3b588a080bc⟩,
⟨4422,0x3755b20d3603f41e40e807002e415208003d016009801d,47,0x28fc5d70fb513742a348a3072122822d086fe87a00ebc1db45548d2c06da0d748418647004025484499094213027644f5042707fa26a05ad0bea0a1244f842108521c9c17c43288d5b0cd236088448cad195e2f383228535⟩,
⟨4425,0x1c00c004001840b405802681040700370100074032005,21,0x4170ede0c94234046522940b447ad8f1b1db03d547720ee71dca3b8c8a5840601260ff46c10402⟩,
⟨4428,0x47418007c03d81840b404101e00e806e020,6,0x8a5064b1e363e1c7738ee3⟩,
⟨4429,0x46418007c03d81840b404101e00e806e020,6,0x8a5064b1e363e1c76d0ed6⟩,
⟨4428,0xd79668818009803e01ec0c205a02c010407403801b808003a005,12,0x8101f900f10325008a0b440b3114d2298024c1ae8402⟩,
⟨745,0x3755b20d3603f41e40e005c82a40f8058,34,0x8a3114913200ba48a1909421302548201114c1126210872703f9227200804d40b5a17d417c43288cad0c8e356c42906691b040db41ae8caf179c19148419089⟩,
⟨4422,0x1baad7969b01f80f2074032418c0b9054827010007c03901840b0017,50,0x8a2844b12d013ac4c409b811a802808a207e413740c9419f8c711a9c32c01b68852012600801ae84020c8e24304910e461c9c3a684ec89ea084e0ff44d40b5a17d4142489f03f9210617c43288d5b0cd236088448cad195e2f383228535⟩,
⟨4417,0x6eab641a6c13f83c81c00b905482000f8058,58,0x482857a0b4a25ec2258453229424fc78d89881db43b70168914614561c848a08d2c0126109c1fe890c1244391874d1143212842604a904022298224c4210e4e07f244e401009a816b42fa82f88651195a191c6ad88520cd236081b6835d195e2f38322908321120ba43d00dfd⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨4419,0x6f5f5e406102c01040700370100074032005,6,0x19287e405a2027c76e0093⟩,
⟨745,0x1baad9069b01e40e005c82a40f8058,40,0xebc45048a486c012d026208a182e922982430449884212a43a684910645196034b01b6835d179c21483238e461c9c17c43288d5b0cd232b401009a816b42fa86c10caf07f244e48419089⟩,
⟨2289,0x3755ba8dbdec841b405a,4,0x107623c44a210ac⟩,
⟨4417,0x6eab643a6c07e03c81720a903e01840b001d,57,0x92f128015e84a307210c6c425019a85a512f81f6822d844b08a6452816a02d121fc027c7c30f1d1db82620322836d16a242042f88651195a024c01009a816b42fa81ae8bce21063a4474d0402084e0ff447889131244393842906c00c8e19a46ad8d82211232bc4b28cb0⟩,
⟨4420,0xdebeeab4d80fd07902e4152079030816009801d,62,0x62d0d981bf23f8c8a20a551374251847f07210c6c20943b69094066a13ac19f89ea13b214243ed045b08960b5016890c921fc027c7c30f1d1db814d43228c711a9c0db44290b51210217c43288cad012600804d40b5a17d40d745e710831d223a68201042707fa1b0032386691ab636088448caf⟩,
⟨4422,0xdeb6ea76f9b22d90e9b01720a904001c80c205602a012003a00c,36,0x125e15e82d2898c0e42112c229914a212807743ed02ce210219141b688520be219446568093004026a05ad0bea06ba2f3884184020c8e19a46ad842707fa36086579089⟩,
⟨4422,0x37adba9dbe6c8b643a6c08c02e415207903901840b001d,34,0x77402ef03c41ffc2041146008a013c16a016621fc19141b68b51210217c43288cad012600804d40b5a17d40d745e7108308041b0032386691ab636088448caf⟩,
⟨4417,0xdd56c874d80f205c82a40f8072030816009801d,61,0xa551fc8331c575092f13b233f84f6068e09d615f82d285ba131809f06fe845b0896114c8a502810ebc3c6c8a68eda228c24404a010810a6a1914696036d06ba2f3884189a816b42fa82f88651195a3a4474d040211e2244c4910e4e10a41b0032386691ab636088448caf228845044b28cb0⟩,
⟨4417,0x1baad3603c81c00b905481f00c2058,37,0x2e51f0a013031b11250ba4251c4a3114122921b00322836d10a417c43288cad012600804d40b5a17d40d745e7040207f244e484186470cd2356c6c11089195e25941748cb0⟩,
⟨4420,0x21906002000e805802080f00700370120080032014,6,0x199045b05a20b9478e0edb⟩,
⟨4428,0x369db21d7903241800b0054827c11c08804382000f207402c010407803801b8090040019,12,0x142426e840708dc0c0c18c031b0f852288024c0100cb8⟩,
⟨4428,0x3753b7cd90ebcb535a6c05c82c015209f04702201000790390160078009,40,0xaf424bc4c605a51db81160225845305a845143f208d20ffe4530390804c009619141b688520c8e17c43288d5b0cd232b4049802013502d685f50d82195e0d745e710832112244074d0922⟩,
⟨359,0x3753b7cd90ebcb535a6c05c82c015209f047022010007c03c81c80b003c,46,0x39081670af43aa0497868e1318169422d84580896114c78d8f681e14262076d0ed91dae3b5876e015f229814d4322836d0c8e17c43288d5b0cd232b4049802013502d685f50d82195e0d745e710832112244074d0922⟩,
⟨4413,0x3753a6c08c84001e40f107402e415209103f01f00b001d,44,0x438078851d086213a044ec325913c227a3b907c3898c13103b5c76b0edc1a9235386960cad06da2148328809300400d745e710830804191c3348d5b0a1214d44ec89ea084e0ff484489a816b42fa86c10caf⟩,
⟨359,0xdd569b01e40e005c82a40f8058,76,0x1dd2445816e10da199828804dc0a3a1ce2274051609ba16821f90407033f0e420b5016880bc227a331c49786c70d9626400b3891013d427642848940227c42504390839111e4504478896512260ba4213840207fa0fe489c8aa9124414d43228c711a9c32c01b688521c9c191c2f886511ab619a46568093004026a05ad0bea1b0432bc1ae8bce210642247488e9a⟩,
⟨745,0x37540f807002040fa041,4,0x12ca224c36506c1⟩,
⟨4314,0x3755b21d3603c81c00b905481800b001d,59,0xbac06b840911780b10303060c1db63b5c892815f229824404f509d90a12250089f109410e420e444782ce210214d4322836d0be219446568093004026a05ad0bea06ba2f388418e911d3419c817486470cd2356c21383fd11e2244c4910e4e10a43608657908912b025946580167⟩,
⟨4409,0xd1f046418008002e01040780380100074028005,8,0xa86017c22581e21e363b9076d0ed7⟩,
⟨4413,0x6f5b755b7cd90e9b02300b905481840b001d,15,0x20ec47691461d223a684b28cb011e2244c4910e4e10a436086579089⟩,
⟨4314,0x1baad90e9b01e40e005c82a40b001d,36,0x5c41748772894003c444f4026004502cc44e4046040d21b425604b2864506da1944049802013502d685f5035d179c420c33902e902ce191c3348d5b1b0442246578cb0⟩,
⟨4314,0xdd569b01e40e005c82a40b001d,40,0x5d8200077287e403c40c94022804f05a2059889c840d1126210886d064506da214872705f10ca232b4049802013502d685f5035d179c420c33902e902ce191c3348d5b1b0442246578cb0⟩,
⟨359,0x6eab4d80f207002e4152058,31,0x3b6078c82d108b60c8821883dd21b40ba433901670c8a32c01b686470be219446ad8669195a024c01009a816b42fa86c10caf06ba2f388419089⟩,
⟨4314,0x35e7a6c07c03801b407d03a81740b401d,7,0x242c41c8958081a3a684910946⟩,
⟨4413,0x36fdaf3d1f09984960ff07e83e01e80f207503801b80da05e02c0152098048821c0f40700300168082019,7,0x44ec89d0ea8125c24c041c8379⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨4314,0x69b01e40e005c82a4100058,84,0x21281f68390892e1456295407e8fe415d433f86fe875e229244f4325898921b43e2416087e412821fec4a302e606641a384c684eb0afc169422d84580896114c74d02ce210235246a70cb01a58214872700221e3a02f0284853513b201300b3033f064a27a821390c90804218804603dd06440b4476e06450be2194465690ae02ce024c01009a816b42fa81b6835d179c420c32386691ab636088448caf⟩,
⟨4415,0x1a6c07903801720a903e01c80c2058,64,0x2276192c663913f1f1224403ed02c1127824044858e9a12440b388408d491a9c32c06960509219214d41928862011826404c486c0013e1afc86d084222862148727098d22943c7420103dd06440b4476e10ae012600804d40b5a17d419142f88651195a191c3348d5b1b040db41ae8bce210642246578167⟩,
⟨4417,0x37ae07301e00e0048014,3,0xb982e90946⟩,
⟨4413,0x6eaf4d80f207003701720a904882040f807203801800ac054,38,0x89e864b131a1b2c49e8f8910720b043f202ce210235246a70cb006ba2f388418d2c195a214872706470ca2356c334908913502d685f50d82195e142429a89111282248874d0989⟩,
⟨4411,0xd1f09984961fc08003fc1fa0f407883a01b80bc05802a4122087,3,0x25dc6b0113b⟩,
⟨4410,0xdd5ed43647a3e133092c1fa0f807a03c81d40e006e03641780b0054826012208704081c80e0041,9,0x113b22742634365893d125c24c04c80941⟩,
⟨733,0x6bcb58da3e08e04001fa0f407903a01ca0dc06d032418c0ba05802a414809f04e026c12208703e00f0040014,4,0x144033304dc02dd⟩,
⟨733,0x6eaf4d80f207003701720a904f825812208103e01c80e006002b012003a00c,58,0x8a41054120e39a473882dd137424103908dba0eda4250407088f107244e80f3113d1a9231c46a70cb01a5832b41b688521c9c194404980201dd242b8284853513b230304f50402132024444a089221312224c1bc8e9a13502d685f5035d179c420c32386691ab636088448caf⟩,
⟨733,0x69b01e40e005c82a40f8058,55,0x1fec3f202e610720cc848584520d8e169416e913f1d34248865808521c9c3c7405e10c9008a0cfc192842710c4023086d114108040f7419102d10be2194465686470cd2356c02601661db80db48570167012600804d40b5a17d43608657835d179c420c8448645⟩,
⟨359,0x34d80f207002e4152058,44,0x1072242c3f206ca081a102416e914121b4023020103dd064a0c8802602d102cc3b7085701671d3424883228cb006da214872706470be219446ad8669195a024c01009a816b42fa86c10caf06ba2f388419089⟩,
⟨733,0xd90e9b01e40e105c82a412208103e81c80ba04c,29,0x9c713a02d1c6fe89010ebc1b20365086113203a684910cb01a5832b432386691ab6142429a90b2210642244ec89a816b42fa86c10caf⟩,
⟨733,0x6eaf4d80f205c82a40fa058,59,0x3f405728a3e18743350347098d0afc116c22c044b05ba21083f20407081202304f50c0c07ba109c8a0832506440cfc02609d921641424168816621923c7476e10ae0a6a19141b688521c9c17c43288cad012600804d40b5a17d40d745e7108302ce19c832386691ab636088448caf⟩,
⟨2488,0x6f5f7559d007c030013008003e81740b004101c00dc040005,23,0x21084b287e412b0102417303dd06640c94191004c08b60b440b30f1d1db821487270d8201260d748418672⟩,
⟨4314,0x43008003c81d00b405802a00e006e012,5,0x2c40c0c251c31b0f85⟩,
⟨4410,0x19a210c830013008003a016008203c01c00dc040005,6,0x26016622883b6c049835d⟩,
⟨4413,0x30010005802080f0070037010007c032014,6,0x76c0f1905a2116c1910431⟩,
⟨4415,0x43008003e81e40b405802a00e006e012,2,0x86d0958⟩,
⟨4422,0x6f5b4d811907902e415208003e81600a804c,53,0xe6513182740482896804f22d0c49d890c0eda254884c0965227e276485905a50b7409f022c045305023c6c76d8eda1d34248816710810c8a32c01b6835d179c420c4290e461c9c26a05ad0bea0be2194465681670ce4191c3348d5b1b04422465782dd⟩,
⟨2488,0xd3603c81720a904001f40ba058,40,0x227444fc4ac096510841f9019282d1228c101c20483dd227a26e016710810c8a32c01b688521c9c17c43288cad012600804d40b5a17d40d745e710830ce4191c3348d5b1b04422465782dd⟩,
⟨4422,0x1af2d4d69b02300f107082e4152058,31,0x373c40709c3064a276485905090e420b4486480bc0a6a19141b686470be219446ad8669195a024c01009a816b42fa86c10caf06ba2f388419089⟩,
⟨4428,0x1a6c08003c81e20e105c82a40f4031,24,0x12de37f44e289c713a02d1c4ec90b204f80a8c2dd1081210634b065686470cd2356c84489a816b42fa86c10caf⟩,
⟨2488,0x69b01e40b905481f40ba058,53,0x1eb00be02fc1ee854308621608229114c1e363b6876c9146120a24ec84a084212a442604b2885e0d901b28430899013703a68491064519600db41ae8bce210621487230e4e0be21944656802013502d685f501670ce4191c3348d5b1b04422465782dd⟩,
⟨4429,0xd1f674049611c02e010407e03c01b8080028005,6,0xf1005f07ba150c2188582⟩,
⟨4430,0x347d9a20c804701a00b0050024411008702e00f0040014,8,0x15880fe466601e213d608705208a3b⟩,
⟨4431,0x1a6c08c83c81e20e105c82a40b803c,36,0x1320274022d914e168e2764859027c054616e8229114d1e363b9076d0ed7210219141b686470be219446ad8669195a024c01009a816b42fa86c10caf06ba2f388419089⟩,
⟨4431,0x69b01e40f105c82a40fa058,50,0x275844b14aa26407f20cc31e3627407da8fb31dce29040f109ea07ba109c1910045168e2764859050905a20598864914f1d3414d4322836d0be219446568093004026a05ad0bea06ba2f3884181670ce4191c3348d5b1b04422465789b8⟩,
⟨4432,0x3755b7b07c03c80fa075,3,0x24ec4ac0946⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨4433,0xcd1047413007402e01680b003c01c00dc040005,16,0xba40b0417102ef064a013002782d102cc3b607740ee5059c4204049835d⟩,
⟨4434,0x369c073,4,0x1178254847688d1⟩,
⟨4410,0x1baad3603e01e40f006002600fa07002e0160070037,38,0x17580d721b4451478c113a08b61b2849d9152229a45448a80905120e3a6849102ce21020db442906511c8c3938049802013502d685f5035d210619c832386691ab6360884490ad⟩,
⟨733,0x34d80f205c82a40fa058,37,0x4502cc078876c0ee407ba3c6478c113d08a61b202d2913a229e26e016e86720c8a32c01b686470be219446ad8669195a024c01009a816b42fa86c10caf06ba2f388419089⟩,
⟨2488,0x347d9d008e030013005c02c010407803801b80c0040005,14,0x1ee81e20644011416881661db03c64229114d1b04024c1ae9083⟩,
⟨4410,0xd3603c81720a903881700b003c,61,0xae51fa030e851f098c19a827a860609680afc109c36385820d1c0c8819f89d921641424486044d08a6114816890c9128c3c6c76c11511dce3b9477489b81d34248829a864519600db44290e461c9c17c43288cad012600804d40b5a17d40d745e7108302ce169432386691ab636088448caf⟩,
⟨4431,0x334411d06002600ba05a02c010407803801b80c0040005,19,0xb103fd894605c40cc8192804c08a40b440b30f1b1db03ba07738ee5059c4204049835d⟩,
⟨4435,0x6bcb5359a210e846014c098047022010e05802080e006e020,12,0x1458203807d8325067e1c8416880bc0044024c010035d⟩,
⟨4436,0x1baad3605001e40b905481c40b003c,71,0x1d786fe85620c9633f80f48f8713183b5c76b0edc22a62ba051f09d9216414244b4113e1218425042109522130303002f80bf13dc33504b283dd084e13ac2a1857e0d8e10c42c1068e089a114c2290e9a124414d43228cb01a580db41ae8bce210621487230e4e0be21944656802013502d685f5016705ba169432386691ab636088448caf⟩,
⟨4437,0xdd569b347c2090bc03e01e40da050027012409104702200f807103001740b4056024010407803801b80c005c028012005c02800c,31,0x1b18403909821281c84199891014580b844a00b4b0ff61ff8400875c01f6158851f01e919a813ac2a1857e1d342488011002013503d40284833f⟩,
⟨4421,0x6eab5e9ac7d36050410007903881680b003801b8080032014,8,0x1192451419c094f1f040b4476c0f19⟩,
⟨4438,0x44221d07e83d01e40ea06d032418e0ad0548290124087,8,0x18b433906cd8cb31cd22d2c5178a2c⟩,
⟨4438,0x6eab643a6c10e85041e40b905682a40e2058,64,0x169637346e789d1191603ec8ab0fb51f6829045a00721212845144c406c711e22594489892218e23538658002205ba210c7488e9a10a4393878e80bc0c8e142429a90b202ce276419f89ea084e0c88168836d012619141ae90830be2194465690c91db03c645e700200cd2356c84489a816b42fa86c10caf⟩,
⟨4431,0x1baad3608741e40b905481c40b003c,73,0x9c11cd21db45a00a221b9e07983909153101c0b0c84a084212a442608ab0e9a059c42048a78f1b0a120f742a6855122aa27a8606042706440c94026004502cc276485902d1219202f076c036d1f043c6478c11542274169416e88aa02ce024c01009a806ba2f3884185f1195a191c5ad0bea1c9c214865806450a6a422c3288d5b0cd236086579089⟩,
⟨4421,0xdd569b01e40b905481c40b003c,60,0x228a201c36490940c962520390896f168037f451f8a41138e3ecc8a789ea084e0c9419109d92164142416890c901783b607c38f191e2e45504218e911d34248829a8645196034b01b688521c9c191c2f886511ab619a46568093004026a05ad0bea1b0432bc1ae8bce210642240b382dd⟩,
⟨4410,0x69b01e40b905481c40b003c,47,0x1fa416185640ff607b8173054322821b1c1990582064a0130022845308a40b440b30f1d1db842b88a2913a059c4204322836d10a417c43288cad012600804d40b5a17d40d745e7108305ba169432386691ab636088448caf⟩,
⟨4410,0x34d80f205c82a40e2058,44,0x1034088440306c9048c130822b845c062c0c3878d8f7a1dd43c2876d0ed605a20c881ee8582080415d02e8913a0b4a19141b686470be219446ad8669195a024c01009a816b42fa86c10caf06ba2f388419089⟩,
⟨4421,0xdbde9b01f00f407903841800bc05b029013007c02c00f4070028,76,0x15702b102849071222a357c3b9092907d8125817580d718340afc4c407910c0c23f43658990127e0884457083c08ae251c12304c209820c581870f1b1ea03d547750f0a215c3b6876b8ed61db80b441910c0c07ba0fe42a685820804156c2ba06760948174449102ce21020db44290e4e0c8e422c2f886511ab619a4049802013502d685f5035d210642244550d82⟩,
⟨4431,0x6b1b4d821410488142800fd07a03001780b605202040f207202c0154078038017808002c014,42,0x8378ab61abe218849482eb092c035c45704a211fa183016e030e062609f026082a30b7411482a685820aa2248884090830c8e422c2f886511ab619a4844802013502d685f50d821e143b903ff8990⟩,
⟨4436,0x108881410207903b81c80d806a02a80dc048005,6,0x6b8495115c23f430607ff⟩,
⟨4437,0x84440a17805b02040f207203501600aa04101c00dc06202e01680a002c005,12,0x99e03d0319831322a815582d580221dee3c283ff80bf⟩,
⟨2488,0x1ac6d36085042220910285001fa0f406002f016c0a404c02040f807903901c00b005501e00e0050016,37,0x8c80eba07b0202020a0c660f742e50431137011488aa82e4017e150c8a7892206da0e9432385f10ca2356c3348093004026a05ad0bea1b040d7484190891dc83da07c207ff⟩,
⟨4431,0x68f841207402080fc07803801b805c028005,5,0xbf05c2150c1990582⟩,
⟨4437,0xd1f03fc1bc0b0050027c138096048823811002d,7,0x2b947e80c2a147c15f82b58551⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨2488,0x1bd6dd4ebcb58da6c10a08444122050a003841720a904081f00f207203801600ac03c,55,0x1800f3076d19c22ad07da0a3805b815348aa89ea13b242c8284913e18180f742138322067e26e0719898c0d9614d43228d4918e235381b68647211617c43288d5b0cd232b4049802013502d685f5035d179c3b904c402bf10a4360865782ce2102420c844880e⟩,
⟨2488,0xdeb6ea75e5ac6d36085042220910285001c20b905481f00f207203801600ac03c,33,0x91115c1728318062a08b626e03ff82bf12440b38840864506da214832385f10ca2356c3348cad012600804d40b5a17d43608657835d179c420c8448f84⟩,
⟨4438,0x2180bc04d816c08003c81d80e406a02c00e006e016,7,0x133c459830f11a4174c4128636⟩,
⟨4439,0x1b4cd796a6b4d811907082e415208103e01e40ec0750380160078016,45,0xcb309d21c848590509009644f8606112813dc0f7421385430afc10c42c105ab11820c5846905d30a6a19141b686471c8c39382f886511ab619a46568093004026a05ad0bea1b0432bc1ae8bce210642247850ed6⟩,
⟨4440,0x10c085026c0b603c81d80e406a03480f00700370190058028005,4,0x99e22cc1878091⟩,
⟨3249,0x6d33535a6c10c085026c11c07083701aa0b905481e40e406903201600ae03c,53,0x92903d832c4105054307ba2df48a685820b560ef86cd8dcd06260c7c39084cf0e241d0c46088b3172435381b683a50c8e391872711561f0823f825111580c0c0c94049835d179c420c01009a816b42fa82f886511ab619a46c10caf211232b43228922⟩,
⟨4441,0x68fb3a024b106047010206c02080fc0780370120080028005,9,0x1ea04140f742a1914d086216082d583a5⟩,
⟨2488,0xd3605002320f207802e4152058,78,0x7a04c1062611488ac88c8118e32c425111580c66455c8ab0e280fe2181819287f213704250421109813102418497893b127e25008a90907215a3e107720f0a1dee42b876d8ed81db43b6476b8ed61db80db442906470be219446ad86690044024c01009a816b42fa81ae9083228a241489d0e9a1c8c39386c1108912440b740b38caf195a32c05e70d4e18e235243228535⟩,
⟨3249,0xd1f099849621808003841b40b0050027c12208804381f80f807403901680b005602200e803a012,16,0x2082221c89a8c34168a37f43af040410c4034032582c41f182fa801008aa⟩,
⟨4438,0xd6408c02000f207503a01c80e106f03701600a9050025812208e0438180098048,8,0xed61c845a189ba110e39b882089d9⟩,
⟨4439,0x3591a3e11883841b40b0050026c12208e044021c098048,6,0x390876b168028fc89a8fb8⟩,
⟨4438,0x3591a3e08e04001e40ea07403901c20dc06d02c01520a004f826c12c09104381800aa04801e008003a00c,9,0xc3622ac2d408ab81e610022d684ec89ea⟩,
⟨4438,0x369db22d3605e02300f205c82a40f207603901940b003c,65,0x9ba0e42237084a08420fb41f908ab086203c43ba065886cb132023f831b062d11a4231c46a0e9a059c420469608521c9c22a816e80bc0c8e142429a90b202ce2764027804502cc0cfc19283dd13d4109c19102d106da024c322835d210617c43288cad21922f3801006691ab642244d40b5a17d43608657909a⟩,
⟨4440,0x34d814007903c01720a903901900b0054,78,0x4c209900a9a41c42258551226a26242748b40120825004310721118424bc0f1109410843b943ed07e405820b388408852211645144828e461c9c0b746580d4e18e2352405e06470a1214d4859016713b201140b3032507ba30304f5042706440b441b680930c8a0d7484185f10ca232b486489b8179c00803348d5b211226a05ad0bea1b0432bc481890712823a68491113a⟩,
⟨4438,0x69b02f014007903c01720a903c81d80e4058,78,0x390876b16802d0c4438c3616a041048ab886203cc07887740cb10d96264031507ff100245608ab02ce210234b042908aa228a24147230e4e05ba32c06a70c711a9202f032385090a6a42c80b389d9009e01140b3032507ba27a8213832205a20db4049864506ba420c2f88651195a43244dc0bce004019a46ad908913502d685f50d82195e241c4a0909a1206248874d113a⟩,
⟨4440,0x6b2347c17907903c01c20da06002c014009f048822010e07903901c00b405802b012008203c01c00dc04802000e806402400c,31,0x221c5a18c360eda2d4082089902130455c4311144125e07980f107ff1002250077202bf215c3e147c08f801f0c2d685f50093004022a86c109ea⟩,
⟨4438,0x1a6c0a003c81e00b905481e40e4058,64,0x5ca32c44ab099008b6183c199833522ac456084d0903059c42046960852228a241489d0e9a1c8c393849102dd196035386388d490178191c28485352164059c4ec90c9009e01140260166064a109c1ee832205a226e01b68093004026a05ad0bea0c8a0d745e710830be219446ad8669195a36086579089⟩,
⟨4440,0xd3603c00e607001e00e0048014,7,0x42b485709072282454874d0922⟩,
⟨2488,0x69b02800f207802e4152058,73,0x10411106455c6e78b4010c4079861b072101183ba440707e4212842b842110981276240484d1156120645604f503dd084e0c94191004c008a2764859050905a2059886480bc13700db442906470be219446ad8669012600804d40b5a17d40d7484188aa228a241489d0e9a1c8c39386c1108912440b740b38caf195a32c05e70d4e18e235243228535⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨2488,0x34d80f207802e4152058,87,0x373c445099016861c8461b062a0eda42505a81041066642608ab82e110c424bc0f307ff100207884f5093b128007741ee842722a40c94191004c008a276485905092134241c1688166219202f074890ad1f043b6077210ae1e323c6078e89b8228a241474d0922059c420429a86451a9231c46a70cb006da191c7230e4e0be219446ad8669195a024c01009a816b42fa81ae8bce2106422445501671b0432bc16e913a⟩,
⟨4438,0x1a6c0a083c81720a903c81c80b003c,58,0x4c8062a110e0ccc61b086205c22d4082082ee0ffe20042139135057e0c88026004f168e2764859050905a80b440b310c91f043b6078d8f191e303c5c16710810a6a19141b688521c9c17c43288d5b0cd232b4049802013502d685f5035d179c420c84488aa02ce360865789b8⟩,
⟨4442,0x1a3e0c885001e40f107503401800ba05802a411008702080f0070020,10,0x275844b14aa26407f20cc313a03ed47d98535⟩,
⟨4443,0xd3605001e40b90548160078009,37,0x3f907fa2b102138ccc13d427ac4f38a4122b42d1c859050904f801180d90e9a210214d4322836d06ba2f3884186470ca2356c3349089004026a05ad0bea1b0432bc0b389b8⟩,
⟨4444,0xd3605001e40b905482440b003c,52,0x10d60884191044b0b04192c213857e12de27a84f582581bfa271452089c722b42d1c4ec90b20a123a6829a8d2c10a4191c2f886511ab619a4656816705ba26e07750f871dac057c8ad8093004026a05ad0bea1b0419141b6835d179c420c8448caf⟩,
⟨4443,0x69b02800f205c82a40b003c,30,0x89485430862160822902a304f845700af915b210219141b686470be219446ad8669195a024c01009a816b42fa86c10caf06ba2f388419089⟩,
⟨4410,0x69b01e40b905481e40b003c,28,0x9e818c847688d122ac14d4322913a1ec63e0805e0ed81e32456c32386691ab600804d40b5a17d436081b6835d210642246578bce⟩,
⟨4410,0x34d80f205c82a40b003c,19,0x451884a08422130259489d0ed8215c3c6478e915b196021487270d82195e42240b389b8⟩,
⟨4422,0xdeb6e4758c17608003e01e80f1074039c1b80c605682980f807803b81980be01f,11,0x31f8704106c0f3e434c21e8988100c25a04b0081a⟩,
⟨359,0x1a6c07902e4152058,107,0x27404e38b4713b242c86fe911512de1dc83be87910c964550307914607d821881758a3201ae203815f881a13203304111045711b622ec12304c109aa134418703161e363d407c38f7a1eaa3ba87850eda1db23b5c76b0edc12180b44421109822a40c886060c9e121e244c85403dd07f215342c111450804156c2ba06760948174489d09b805ba22a80b38e9a12440b3884085350c8a35246388d4e196034b01b688520c8e3918727108b0be219446ad8669195a024c01009a816b42fa86c10caf06ba2f388419089⟩,
⟨733,0x13605b01d808203801b80c803e019,3,0xc581910431⟩,
⟨2488,0x69b02320f207882e4152079,66,0x22905820af426308a606cb132018e827a09380a6a0db41bc838d1d3420dc4d40b5a17d43d9076c8f1b1f083b684788913124421081c88e4e11a223b44a309480e4242504a790ae1db80dfc213840207ba0b742e909470570059c42902ce21023c2876b05f10ca20d745e71083195a191432386691ab636088448caf⟩,
⟨2488,0x34d811907902e4152079,51,0x160822e002e120e013010800c013700b8420103dd05ba45482e90947128c42b478d82b81e1442b876d0ed71dac3b7074d0922059c19141b688520c8e2d4484085f10ca2356c3348cad012600804d40b5a17d43608657835d179c420c8448167⟩,
⟨4410,0xd36050018007903880f0070020,8,0x8a61b1c2d286470cd2356c6c11089⟩,
⟨4421,0x5040ac05401e00e004802000e805002400c,5,0x2e10ba425180ee8f18⟩,
⟨1257,0x34d824b074038419209c048823805c028,11,0x13a48590509210619a46ad8e4e211226a05ad0bea⟩,
⟨4422,0x69b01e40f005c82a40f203f,65,0xe3008c0a8c13e04e912081c8484a0ec41d921f6816002b8120625048ac09220a6a00881bf8379071a3a6841b88420722214872709ee0afc3030213913a228a017c05f854307ba10c41c2838902ce024c01009a816b42fa816710810ae816082f88651195a191c3348d5b1b040db41ae8bce210642246578645⟩,
⟨4438,0x1b7ed90e9b04960f207883841b00c905802a414c070,11,0x27346e5090413c23a684910e4e211226a05ad0bea⟩,
⟨4422,0x6dfb4d80f205c82a40f203f,80,0x546052c13e01b20faa2cac52a8d0b11103f88431105920822ba08a690ef1a0430e87328ee91d9e2634857092e1d221f6884a072122ac0dfc1bc838d1d3420dc421039110a4393834705fa09d614d44f704272274451402f80bf0a860f7421883850712059c049802013502d685f502ce210215d01b6835d179c420c3228ca3228c15f82c105f1195a191c3288d5b0cd236086579089⟩,
⟨4422,0x34d80f205c82a40f203f,27,0x45048570941215a451805f85740a86160832286470be219446ad8669195a024c01009a816b42fa86c10caf06ba2f388419089⟩,
⟨4438,0xdbfe8fb3a00f206002d808203e01c0080032005,19,0x150c05f84c12282114820103dd05ba12b878e8f100ba4251c8570941215a36082f88093⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨4443,0xdebe9b01e40b905481e407802e,62,0x4e68b4012081c8484a07da126045303258f890582450405f84eb0a862488167053501260e241c2837f06f20e3474d083710840e440b388521c9c45580100651195a11702dd09900d941b2c22d89d904f80a8c2290f1d0c8a45181b6835d179c191c3348d5b2102420c84489a816b42fa86c10caf⟩,
⟨4443,0x6f5f4d80f205c82a40f203c,70,0x7da89d114822d00482072121281f68498114c0c963e244f502c1084e174819104ae062613048ad89d9216409f036588350d94264015185ba08b6114822e0f1d1e20248816710810be20e241c2837f06f20e3474d083710840e440b388521c9c45588a3002013502d685f506510c8e19a46ad8d8206da0d745e71083195e32b43229089⟩,
⟨4428,0x69b01e40b905481e40e403c,44,0xc96453036586ca132024bc22d845208b83e2478b894005820ae016710810c8a0db41c4838506f20e3474d083713502d685f506470cd2356c421039106ba2f38841816710a439386c10caf21124518857115b⟩,
⟨4444,0x36fdb4fd90e9b01c20d80648300152031,21,0x9c2216409f04838904054616942dd0e9a1244420484186470cd2356c84489e113502d685f50d82⟩,
⟨4445,0x69b01e40b905482440f203c,63,0x18e836388fe120e27344e18b4021641424491053513c225187c10f1909aa12b87850f1708a445708a9072121281f6874890ae22b60e241c2837f22ac0080421039110a439381bc838d1d3426a05ad0bea106e059c1b6835d179c420c32385d2128e45308a306450be219446ad86691b0432bc8448cad⟩,
⟨4428,0x34d80f205c82a40f203c,66,0xa0027c048c03d08ae804c042012b876602e11e143bdc78d0f181e2e11488ae11520ba4251c4a308ed22981c8484a07da1d2242b88ad853516a242042f8802201260e241c2837f06f20e3474d083710840e440b388521c9c45588a3002013502d685f506510c8e19a46ad8d8206da0d745e71083195e32b43229089⟩,
⟨4438,0x68f81e40ea07083681b00c905802a414009b0488230110087,10,0x65989d11cd227507da8fb3202228ec89a8b40⟩,
⟨2488,0x1a6c07902e4152079,63,0x115c2608835061c0b7478e8f10215c3a443ed10940e42455856210b20a1209f00d9007802c80c881ee83f90a9a10082ad85740ba245308a309b806f20dfc1c28389071a3a6884085350c8a0db44290e4e0c8e422c2f886511ab619a46568093004026a05ad0bea1b0432bc1ae8bce2106422441b8167⟩,
⟨4422,0x37560e106c03001780b6050027412808c02080f4070037017808003e016,22,0x81e88881f9621b04c80ab00442115c60d02460982262418706720ba222a86c10ef01e203c748570431⟩,
⟨4422,0x6c874d80f207082e415a0a904e8244048016,48,0x147645685a3892f0b4a24f02291141228c14e8562056b1d3419146a48b9206da024c010035d179c20dc0b385090a6a42c884189d913502d685f50f1d215c259465809b808620f7420805f10ca232b432386691ab636088448caf⟩,
⟨4422,0x3643a6c07903841720a904e8244048016,46,0x520915a168e24bc2d2893c08a445042ad89eb0a9a33308a3043107ba104074d064506da191c84585f10ca2356c3348cad012600801ae8bce0a1214d48591083211227644d40b5a17d436086578f1d215c259465809b8⟩,
⟨4428,0x347c14007903c41d40e106002e81600a9050024411c08702080f0070020,4,0x148245685a389d9⟩,
⟨4438,0x1babd646a6c1b80d506002f01600a0048823811007102080f0070030016809004000c,7,0x79c83685681f6807b824810ae⟩,
⟨4422,0xd3603c81c20c805c82a4122009,63,0x14e82c1115608a41694480914c0fde210c48589ea0fe821888a0842703c410081fe83f9228c3c7477490ae12ca426084a072103360130022804b1d3424883228d4906da214872706470be219446ad8669195a024c010035d179c059c4b209b81960142429a90b2210642244ec89a816b42fa86c10caf⟩,
⟨4437,0x3757a6c070830016009f04b024411007101e00e006e020,23,0x45542a18c3a0b042634229044d0b4a191c3288d5b0cd242c884190891e3a42b860609ea13502d685f50d82⟩,
⟨4428,0x1b21d3603c81c20b90548244078008,42,0x8a90901120e45548a609ea084e0cfc0b201551e3a3b7085709651d342488322836d0c8e17c43288d5b0cd232b4049802006ba2f384b389b81960142429a90b2210642244ec89a816b42fa86c10caf⟩,
⟨4438,0x36400da06401680b2019,7,0x1f901bd037b0e4242504211098⟩,
⟨4422,0x69b01e40e106402e4152091,33,0x16407ba10088a611460c8a0db432385f10ca2356c3348cad012600804d40b5a17d43b70857096522ac059c72708521b0432bc1ae8bce2106422465809b8⟩,
⟨4422,0x34d80f207083201720a9,54,0x4a3114f05823b10762845201c6100810507f407ba0c9403b804600f001a0151827c228c3c747748edc1d9e42b84b29156059c42043228cb006da0e944290e4e0c8e17c43288d5b0cd232b40110093004026a05ad0bea1b0432bc1ae8bce210642240b389b8⟩,
⟨4428,0xdebe9b018009803c01800b204801e00e006e011,32,0x228202fc15e85430fe8160803b832508a401e00340f1d1dd23b70167108106da21483288093004026a05ad0bea06ba420c15186470cd2356c6c11089⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨4442,0x35e5a6c06001e00e406002c812007803801b8078032011,32,0x57a1fd0192807700d0009001b05430b041148036005807ba2488167108121060db4429065101260a8c32386691ab64224023002013502d685f50d82⟩,
⟨4428,0xd3603e018009803c01800b204801e00e006e011,28,0x1e363b68229016408624568421095212ca42b88a6036d10a4393804982a30c8e19a46ad8046004026a05ad0bea1b040d748419089⟩,
⟨4428,0x69b01f00c005b02600f006002c8120070011,48,0xe2c10f4364880600b4134440a90f8029c0500110830e05ba3c6c7a38ecc1ef43ba87850eda1db23b5811a016406440f742c104020ae817448a6004605460db432385f10ca2356c3348093004026a05ad0bea1b040d748419089⟩,
⟨4422,0x1a6c07903841720a9,38,0x5140a5f139a32cc73709d4202244d45a010b20a1209f08a609e10e8c45184550e9a2102420c29a8645179c32c06568e4e0ca2356c334908913502d685f50d82195e20dc0b389b8⟩,
⟨4442,0x1a3e07903a81b40d806803241600a9050026c122087,9,0xa2814be27346598e6e13a8404489a89d9⟩,
⟨4442,0x69b01e40c905c82a4140091,57,0x64b0bf4115822a86bf0b4a3e2448082c1129037a84b78dfd167e2cf88ad09c312440b3884086451a580db42f88651195a3c74857096510841f901c4038406f2451874d08370c8e19a46ad816706ba2f3884188521c9c422465809b80a1214d44ec89a816b42fa86c10caf⟩,
⟨4443,0x34d826607c03441920c004881e00c205602a00e006e020,33,0x64b0bf4115822a86bf0b4a3e2448082c1129037a84b78dfd167e2cf85a08e9a12440b3884090830c8e19a46ad8f1d215c259442107e410a439386c11089⟩,
⟨4445,0xd3605002380c0030816407e03801b80c0040014,15,0x20a48a684530ae8160832386511ab619a4844802013502d685f50d82⟩,
⟨4446,0x69b01e40c905c82a4122030,56,0x9aa0c384e6832212080f7435f84020ba2115c229115d1244024c01009671dd23c4078e90ae12ca21083f208521c9c142429a89d922b60e201c20379228c3a6841b816713502d685f50647137017c43288d5b0cd236081b6835d179c420c8448d2c195a32bc6580645⟩,
⟨4442,0x34d80f206482e4152091,60,0x1052112c0f1040207f22b3010e0a3a1f6a13ac4f809d1139a24102d2915e22b6456849106451a580db42f88651195a024c01009671dd23c74857096510841f901c4038406f2451874d08370c8e19a46ad816706ba2f3884188521c9c422465809b80a1214d44ec89a816b42fa86c10caf⟩,
⟨2365,0xda86c8c1f0078,4,0x117a23b4468893d⟩,
⟨359,0xd3603c81720a9,54,0x201045207ba457403c02a304f8456839090940fb424f478e8ee91db842b84b288420fc80e201c2037e06f245184888967137020dc0b38e9a124442043228cb006da214872706470be219446ad8669195a024c01009a816b42fa86c10caf06ba2f388419089⟩,
⟨2488,0x1af407981840b2019,3,0x1f881c40384⟩,
⟨4422,0xdebebd33a024b079818408203801b8080032005,9,0x9f0fc40f74192832205a226e00498edc⟩,
⟨4442,0x34d80d805c82a40f001d,61,0x10cc132041dc2299135216414248ae0b4013c209f0390842700d6027820103fd210214d47158e381d62259c84a0eae1db83ba478e8379228c42b84b288421d60210c48589221960252c4290e4e02ce00802f88651195a0db43228e9a13502d685f5035d179c420c32386691ab636088448caf⟩,
⟨4442,0x1a6c06c02e4152078,64,0x13042640339107108ae114889a915c168042c8284872104f8012c0d9007802c810c41ee83f922b40de484085351a92024c758896721283ab876e0f1d228c42b84b288421d60210c48589221960252c74d08521c9c059c01009a816b42fa82f88651195a191c3348d5b06da3608657835d179c420c3229089⟩,
⟨4442,0xd3602e4152078,68,0x1cc82618483898910c4455483884090118100889a87e207ba109c5a0032506440cfc4ec90b20a121c8416890c9017820dc446115a228c3b7084a10ae10863ab84b2890b12ce3a6849105350c8a3524658036d0c8e17c43288d5b0cd232b4049802013502d685f5035d179c420c4a58eb110843ac04290e4e1b0432bc8448167⟩,
⟨4443,0x3000fa07902e81680b004101c00dc04802000e8064028012,6,0x8a210da081225603650402⟩,
⟨4446,0x3757a3ece803cc1c20dc06483001780b0048822010e07c02080f006e020,16,0x131a11607340990130c41c489a8b402164420c5f50e4e1b043c748570989⟩,
⟨4447,0x1babd36092c1f00f407983801b80d905e02600f807002080e006e020,27,0x4518446084312063a746af098620da40ac5e20e9a12440d7484188521c9c422401009a816b42fa8715894b1c703aac8570989⟩,
⟨4443,0x3757a6c06c82e415201d,55,0x2618707106d226a40ac8178bc222bc42c88af915b10c401304ec8509011805988648837059c420429a8d491a9c32c04290e4e0be219446568093004026a05ad0bea1c5638e00b38edc22743c7485704020c8e19a46ad8d8222b40db41ae8bce210642246578645⟩,
⟨4447,0x1babd3667f03f8100079836817809803e01e40e005a020808003a005,20,0x1206260c421854d071e017c04601e210c4261874d092201260d7484190891296100877490ae⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨4448,0xdd5e9b043a10005c82a40b201d,59,0x270c39090b213b2425013e07dd05462a4442210cc1206428c1bc8843070a0e341c78e9a1552248884088521c9c38ac4a58e3802ce109c1fe80a505a83b702f88651195a024c01009a816b42fa889d0f1d215c100832386691ab636088ad036d06ba2f388419089195e19148ad9072⟩,
⟨4449,0x19d012587802000f107083701b0091,5,0x884168e42c84551083⟩,
⟨4450,0x1babd3608c43c010007883701b00c004882380f203c01c00dc050019,25,0x10ef09d615f8347098d0896116c8a506c006f2458474d036d0c8e19446ad8669211226a05ad0bea1b043c748570509⟩,
⟨4446,0x6eaf4d810005c82a40f801d,61,0x115e06f21c848a31094108639cc481890822c421884f509d90a1202308649160208041c0836107122be3a6849105351a922148727108b0be219446568093129639ec0b3842707fa029476e002013502d685f5113a1e3a42b820106470cd2356c6c1115a06da0d745e71083211232bc322915b⟩,
⟨4447,0x347d9d00be05002380fa06001f40f207202b01040700370100074028005,21,0x64d1f1219bc16085560812150c8a684580896115822d89580d940b3884090830cd221486c10402⟩,
⟨4443,0x1babd3602e415201d,48,0x228c210c1bc89031cd03aa04c68458132045784c4915f22b644e816a0f931e3a3ba476e10ae1d342488322836d10a439382f88651195a024c01009a816b42fa81ae8bce2106252c755816722b4100832386691ab636088448caf⟩,
⟨4420,0x6bd3344118079830013008003c816008203c01c00dc040005,16,0x1e320b8822d8333066a18a87c291440ffe01303f102d102cc0b50049835d⟩,
⟨4420,0x1a6c05c82a410001d,67,0x3f905750a5513d4276468108fe131813ac2bf027c0b741a38483913608b0112c140845308b644e87c20f1b1db43b708a210810a6a19141b685f10ca232b401009a816b42fa8758894410843ac04a5915a0804191c3348d5b084e0ff489c016706ba2f388418cb0122242b449108431d22456c74d08521c9c36086579089⟩,
⟨4446,0xd1f04001fe0f3078837815209f043810407e037,11,0x2bb46810ca313dc41dc275857e1ade16083470535⟩,
⟨4446,0x1a6c08c82e415201d,68,0x199830a86738d6f1ac441dc838913521642d1c4ec827c054616e8229115e18743c6c4c611161db43b7084086451a923538658036d06ba2f3884189a816b42fa82f88651195a3aac4a2094b0804109c1fe89900d96241c36389221d62210875808521c9c42b444606c02288191c3348d5b1b044224657915a1d22456c74d0167⟩,
⟨3249,0xd3602e415201d,78,0x3b68ce003cc15347740551196213a43ff89fd1208011402790b213d4276428487e20e42059886482d4014a457844609070d801b2c36386ca1320451084a08431d5c44e074890ad22b6109c20103fd08203a6849102ce210214d43228cb01a580db4323908b0be219446ad8669195a024c01009a816b42fa81ae8bce2106252c75888421d6021487270d82195e42240b3915a⟩,
⟨4420,0xd3668f823010007c03cc1e20e106d02f016009d04d82600f805a01c00dc04001f,21,0x113520e242c85a3898204f806c889c007802c80b4474d1081012600804d40b5a06440d748419089⟩,
⟨4443,0x68fb3a023107883841b40b0054826c122087,5,0x113521642d1c4ec9083⟩,
⟨4443,0xd3604001e20e105c82c0152081,63,0x8884360234062e15d02e88452054609f08ad90721ff241b08388d6018343c6c7750f0a1318445876d0ed61db8451084086451a923538658036d13502d685f50eab1288210875808521c9c252c0b38c0c07f210c419103dd19620d745e710830be2194465686ca0d96456832386691ab636088448caf⟩,
⟨4446,0x4001e60ea0700180082038010006402c005,8,0x1db842b81688e91106e22300598093⟩,
⟨4443,0x34d810007882e4152081,30,0x6660ca3193c456c8af06c022b40c881ee8cb10be219446568167004026a05ad0bea0c8e19a46ad8d8206da32bc1ae8bce210642243228e9a⟩,
⟨4443,0x1a6c08002e4152081,42,0x1688edc071e42b842190ad1206241c8ad86c71d342488322836d0c8e024c01009a816b42fa84a58eb110843ac04290e4e02ce456819103dd19620d745e710830be219446ad86691b0432bc8448cad⟩,
⟨4446,0xd3603cc1e00c003c816407c019,20,0x8b8240c78b884305700e3c74d0922059c4204841836d10a4393832386691ab63608844894b⟩,
⟨1116,0x1a6c07983c018007901f00e0032016,27,0x241c22e10ad1e3642b876d0edc05a2457874d092206da191c3348d5b012600804d40b5a17d43ac44210eb010a439386c11089⟩,
⟨4447,0x34d811906002d810007903900e003e019,30,0x18704c10ae8174422b913d1e360ae07850eda1dac0b38840908306da2148049802013502d685f504310c8e0c882f886511ab619a46c11089⟩,
⟨4420,0xd3604001720a9,50,0x339114408b6142478b837904f80ae01c6883700f00b448af915b1d340b3884085351a9232c01b688521c9c024c01009a816b42fa84a583f908b80c8821883dd196217c43288cad0c8e19a46ad8d8222b4059c1ae8bce210642246578645⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨359,0x69b01720a9,47,0x19c84c4845b1cc83c5c1bc82b8071a44e041b82d122be26408a2045c064410c41ee8cb122b4252c0b38093004017c44d406510c8e2d687270d5b10a419a45f5036d1b040d746578cad19602f383228e9a059c42048419089⟩,
⟨1405,0x680415c02e,2,0x2be909b⟩,
⟨1900,0x6a7419804c,2,0x3b6109b⟩,
⟨1881,0x1a9b067033009c04c,2,0x3ac909b⟩,
⟨1824,0x69bc190048,2,0x390109b⟩,
⟨1715,0x690c180040,2,0x359909b⟩,
⟨1950,0x6a7419c04e,2,0x3cf109b⟩,
⟨3249,0x34020eb,2,0x74c109b⟩,
⟨981,0x24b06d81ac03c01c,2,0x1ea909b⟩,
⟨1683,0xce883000d6040,2,0x349909b⟩,
⟨1608,0x19d1075830008003a,2,0x324109b⟩,
⟨999,0x32ee0db060010007401c,2,0x1f3909b⟩,
⟨1520,0x680416c036,2,0x2f8109b⟩,
⟨1619,0x690c17403a,2,0x329909b⟩,
⟨1274,0x24b05d82a00d6028,2,0x27d109b⟩,
⟨1606,0x1a4106002e808003a,2,0x323109b⟩,
⟨1247,0x33a20c00540100058028,2,0x26f909b⟩,
⟨991,0x65dc1800a802000e805001c,2,0x1ef909b⟩,
⟨939,0x33a397705602a013603a01600a003801b,2,0x1d5909b⟩,
⟨1393,0x19ff05b02b806c02e,2,0x2b8909b⟩,
⟨763,0x24b035815403c015,2,0x17d909b⟩,
⟨225,0x1bd7da869bc1f20e903e81c40cc005,2,0x70909b⟩,
⟨1642,0x33d603b,2,0x335109b⟩,
⟨982,0x197712581ac03c01c,2,0x1eb109b⟩,
⟨998,0x32ee0c105e80e805801c,2,0x1f3109b⟩,
⟨2335,0x337606b,2,0x48f909b⟩,
⟨1335,0x33a20c002000e805c02c,2,0x29b909b⟩,
⟨2003,0x6a744cc24b06701e80e2051,2,0x3e9909b⟩,
⟨2004,0x6a744cc24b07d03300e2051,2,0x3ea109b⟩,
⟨98,0x6a741d80e806e03601a00ca064828012208702400b401a005,2,0x31109b⟩,
⟨561,0x6a744cc24b0a703e819c071037017808c00e,2,0x118909b⟩,
⟨1395,0x67fc1820bf05b826c07402e,2,0x2b9909b⟩,
⟨1336,0xcdd80e805c02c,2,0x29c109b⟩,
⟨1239,0x33a20a801d00b8058028,2,0x26b909b⟩,
⟨1360,0x33760eb,2,0x2a8109b⟩,
⟨1334,0x19bb05b00d805c02c,2,0x29b109b⟩,
⟨3283,0x33d60ac,2,0x669909b⟩,
⟨1389,0x340202d,2,0x2b6909b⟩,
⟨780,0xdebe7ab34a09e02d80f807803201700b0040016,2,0x186109b⟩,
⟨1547,0x36a1b23d3785e01e20e9040019c0c2037,2,0x305909b⟩,
⟨676,0x33a20c003880e8062011,2,0x152109b⟩,
⟨1709,0xcdd8300158040,2,0x356909b⟩,
⟨1388,0x19d107582a0074028,2,0x2b6109b⟩,
⟨3736,0xce8822c0d603a,2,0x876109b⟩,
⟨4332,0xdd5ea741e20ed05682000d6061,2,0x87e909b⟩,
⟨4349,0x54022c0d6028,2,0x87f909b⟩,
⟨4351,0x19771258300176040,2,0x882109b⟩,
⟨4251,0x35eda6f07e03e01c00d606703300a0020,2,0x88d109b⟩,
⟨1066,0x1a6c079830015209104401e40b204802080e0040019,38,0x20103dd227410a848189c30e4242503ee884421463c5c42182b810a419a46c10922059c4204715894b1c9838e02848535071e0e241c290b206f20e3474d083713502da88419089⟩,
⟨4356,0x3d81cc0e106b03041700b705902c014c0a004f8244110087,14,0x6d60b40138e290407f10091f6c3fc45cf09ea185628440110020⟩,
⟨4378,0x3591a9b0a603841a209102e016c08800c,7,0x1d340f9079d0ed62d145a187d5⟩,
⟨4420,0x1ac8d4de68823c10007303581a00ce06403041700b70580298140091044021c0b603e01b808003e016,19,0x42d830b8dac187e3ff88030c101f6e3ecc1fc8a4107620960182022108761e740110020⟩,
⟨4420,0x1a6c07983841b00c806082e01600a604882200f206002b0150090044020808002c00c,46,0x340860f0d962634703086c110a40fc7db09c722884468184830b1f343cf07780308215c21107578e9121461f7475710940e423a687158e4c0862109c8820d2c2164420c4d40b6a1a4c3aa87430e38211217c844a06dc⟩,
⟨4442,0x334424a0ce03341780a004a016c03e01b,4,0x7f243a41d883d4⟩,
⟨4443,0x1bd7cd107801c20d8068033414006002d810407c02000f806802c014,9,0x883182821b01fc830422480c247780ee9⟩,
⟨4443,0x6ea734424a0f006701fc0fc07083601a00cd05e028012808003c81800b6041010007c02c014,13,0xeef1f320c1021a84410c1e26204c6115b22b410c42f90894⟩,
⟨4443,0x69b01e60cf064830415209104401e40b204101c0080032016,70,0x31d09580c1e3e004c4898d057044e08ad8d861b0e264061f8b9018e423f85008a500c2e40fc7ff09d1201c3f908008fcb216c3ed87db8fb51f6828ac4e389ec059c42047158e4c0044024c010096b1288427c1c7894b0be4109c8820a211a58225036e10b22106142429a8d261d543a1871c016721122d001bc838d1d3420dc4d40b6a⟩,
⟨4447,0x17e04001fc0f207102780f806e01f,4,0xcfc10f430787b0⟩,
⟨4448,0x1c107b034017c0b805b82c81600a60500244110087,7,0x27b45208b9e1f6e3fb87ff0ffa⟩,
⟨4450,0x69b01e60f006803381820b8058029812208803c81680b204101c0080032016,56,0x1160fe422c8c100cf230fc8b00d871a6c26348af879f0fba1b1c4220f951206428c78b82c010860ae089c0922059c4204715894b1c980e48049802012d60e3c1c483850862109c8820d2c2164420c1bc8e9a106e26a05b50d261d543a1871c10890be4225036e038d⟩,
⟨4451,0x1a6c06082f416e0a90500244110087,13,0x9bf1f6e3ea07f30fe31fc414006080c721d34059c2848535⟩,
⟨4452,0x4001ec0d006082f81780b805b82c81600a60500244110087,2,0x61f9160⟩,
⟨4453,0x3753a6c0a003f80f207102d810407803801b808003e016,6,0x4c60307060a172422c8431⟩,
⟨412,0x6d43645b21d3603cc1b00c906082780f207103001780ac054027810407a028010006402c009,24,0x44e130877688b7044406702c502420b5219502ad85741cf63a184d40b6a1a5810c421390890be4225036e0eae⟩,
⟨412,0x6eab643a6c07f03cc1e00d8067032418209e03c81800b605602a0104070028010006402c009,26,0x8af8f9413183c5c78e9165033810ec3cf86c71d5c241c4888e91215a3a684910eb11288252c2188427211217c844a06dc⟩,
⟨412,0x3643a6c07f03cc1e00d8067032418209e03c81800b605602a0104070028010006402c009,16,0xd020c2c220860f0d963e68778098d215c06702188427211217c844a06dc⟩,
⟨412,0xd3603cc15209103c8164082038010006402c009,42,0x61f91601b0e34d80ce116322c4456c5a009c3228844105108d2c11281b7021510b206f2427c1c28389071a0e3c74d10832112059c71c0e861d54349841b81b20096013c022802013502da82848535⟩,
⟨1066,0x3fc1ec0e106483041780b805b82c81600a60500244110087,4,0x22c82d006c38d36⟩,
⟨4420,0x1a6c08083fc1e60f0070033818207803081780b6020,19,0x119c3d208461ec01e7c4c490ae1d5c24044b2890b1b1a36384c80e9a1244252c4078817⟩,
⟨4420,0xd3603fc1e60f006c03381920c105e02e016e0b0053028012208803c016c088041010007c03200c,28,0x21603cf03cf876d215c3ab859f07d512ca242c8b20c3e228811001bc842a1d3424884a58ea91d5434984d40b6a0db8203c40b8d36⟩,
⟨4420,0x34d80ff07983c01b00ce06082dc1520a6050024411007802d8120088041010007c03200c,19,0x30f86c6890b1d5c4250390914422c63a68491016712963aa475509a816d4142429a8d36⟩,
⟨4443,0x1a6c06c030414205b020808003e01900b0040018005,21,0x3041dd410c477185f2088007841d884021cc402cc1330b2e0da43a68049827c2102420c84486dc⟩,
⟨2613,0x69b02000f907983601820bc05c02dc1600a004e824411c088,9,0xa3520ca34c46a38c3e1d342aa47548eaa⟩,
⟨4450,0x6eab643a6c08003cc1b00b005482980f0048,15,0x32dc545872120ca42506a38eae12ca3a4474d0aa902ce2da87548eaa⟩,
⟨4450,0x1a6c08003f81e60f006c03381820b7054829814009104401e00b6048020808003e016,34,0x3d8067f0f3e1b247570901121628d41fc825807620884182030b088210e07cd0ef0131a42b88b10e9a1244420c84481671296142429a880f102e458c4d40b6a⟩,
⟨1067,0x3757b21d3604041fc0f003c01c80b604101c008003e016,25,0x42b224024042ab05a508a215d029d0249077819fc110830406120c2c22084381f343c74778098d215c3a684910990⟩,
⟨4453,0x3755b21d3603cc1b00b005482980f0048,14,0x8328a8b197432dc39090941d5c25947488e9a15522da87548eaa⟩,
⟨4454,0x69b02020f3078036019c0c1054829814009104401e00b6048022010407002000f806402c00c,12,0x1cc434b06c391440856252c36e1165101e205c2848535⟩,
⟨4455,0xe106803341780b805802a414c0a004e8244110087,10,0x5c80a5015603f907e58fb51f68279c5628c14⟩,
⟨4456,0x4700b6041010007402800c,2,0xf08402⟩,
⟨4457,0x1ac612505301c20ce05e02e01600a9053028013a091044021c0c205b028012008800c,7,0x459c3b68b4021601c843cf9094⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨4420,0x69b02000ff07983c019c0c1054829814009104401e00b6059024011008202000f806402c00c,49,0xa38158809607dc0a93044241808328cf71aa61a386a38c3e12163ab88b481e410581f0c73108941a58451074d0aa91244059c4a58ea91d541b707780f3c07f245a077490ae22ca203c40b85090a6a20dc049802013502da88419089⟩,
⟨4420,0x1a6c07983c019c0c1054829811007802d816409004402080e004001f00c805802000c,53,0x4510aaa240c2ba053a1d5c09248b483bc0cfe20bc3e1822106080c2c7310894088210e0696098d22c445108b3115b1d3424880b3894b0db83bc078e8f3c1f3430401fc91681dd242b88b2880f102e142413e10810a6a20dc049802013502da88419089⟩,
⟨4443,0x69b04940f307083381820a9053028013e09d04882200f005b02c812008800c,35,0x29407f38c6720ca309c6a38c3e1b0a242c75711690f86225069611041d3424880b3894b1c703a187548eaa1a4c26a05b50f3c215c459440788170a1214d441b8c10⟩,
⟨2063,0xd3603cc1e00ce06082a414c08803c016c0b2048022010407002000c805802000c,32,0x13f62954528041f185634b0731115b084e09988a203f922d03ba48571165101e205c74d0167012600804d40b6a106e142413e10812106422429a86dc⟩,
⟨4420,0x69b04940f307003041520a604e824411001e,16,0x13f62954528041f185634b07310e9a02ce26a05b505090a6a2ca02139089⟩,
⟨4443,0xd3609282300f306082a414c09d04881e00b40380100078032016,47,0x2a2c65b872120ca42506a387dd1b0a211048590a310860b4c1c209b8112834b08821144084e3a685548922210642240b38e2b1296393071c0e861d523aa86930392106e0b440d9004b02aa024c01009a816d4142429a8b28⟩,
⟨4450,0x1a6c08c03cc1c20c105802a414c07803081680b204801c008003e019,32,0x151632dc39090652128351c3ee8d851088242c851884301740e104dc0e9a15522488841908902ce38ac4a58e4c1c703aa4755002013502da81c90837⟩,
⟨4454,0xd3603cc1d00e106c02a414c0a004401e0090010,26,0x757109412161c846a1827620c640407db8fe51fcc295474d092202ce252c7548eaa13502da8284827c2102420c8448535⟩,
⟨4457,0xdd5ec8f4d80f307483841b00ce06082dc15209d04882200f004801f008003e016,28,0x87a08884c6879d04b034d83908a35187c32dc6c28eaf1216428c74d10891244059c4a58ea91d54142429a8ef0215c30405940445⟩,
⟨4457,0x69b02300f3078038419c0c1054829813a04101c0080032016,68,0x116e1df82fc07bf0ee010f436487b012221db44c6890112ce459c2150cb716801c843cf90941d5c45a447f1166086234b02f9089422c43a684910167129639ec7430eaa1a4c3de47cd10ae22ca21087580e4c0a1214d441b8c101650456c4078045009e012c0d906dc03380554168809304f801a001009a816d442048419089⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<70 then (if page<35 then (if page<17 then (if page<8 then (if page<4 then (if page<2 then (if page<1 then 0x7200e001b90c4225042e885e8036006a00d00198032006200c0017802e005a00b0015802a005200a00138026004a009001180220042008000f801e003a007000d801a0032006000b8016002a00500098012002243a0008000f21e80038006800c001600280048008000e00180028004000600080008000 else 0xe401c4038006f00dc01b4036006b00d401a403410b100ce0198032806400c60188030806000be017802e805c00b6016802c805800ae015802a805400a6446c88c805200a20140027911d009c0134026004b009401240240047008c0114022004300840104020003f224400f8894803d0078436c01d803a) else (if page<3 then 0x150029c05300a5228c029005180a20142028004f809e2286452404e009b0134026404c0097012c025404a009322280248048914d01204564047914b22720238046808c229e022c04500890110021c04300852182021004180820102020003f807e00fa01f003d807a00f201e088c007700ec01d403a0073 else 0x1bc037c06e80dc01b6036806c80d801ae035888980d501a8034c06900d101a0033c88a80ce2192033406610c80196032806480c8018e031806290fc222e447006200c30184030406000bf017c02f48aa00bc22a202ec05d00b9017002dc05b00b5016802cc05900b1016002bc05700ad015802ac05500a9)) else (if page<6 then (if page<5 then 0x23a047008d811a0232046008b8116022a0450089811202220440087810e021a0430085810a0212042008381ba020c041408201030204040408000ff01fc03f407e00fb216c03e807c80f801ee03d807a80f401e603c807880f001de03b807680ec01d603a807480e801ce039807280e401c6038807080e0 else 0x2c0057c0af015d02b8056c0ad015902b0055c0ab015502a8054c0a9015102a0053c0a7014d0298052c0a501490290051c0a301450288050c0a10141028004f809e813b027404e409c0137026a04d00998132026204c0097812e025a04b0095812a025204a00938126024a049009181220242048008f811e) else (if page<7 then 0x33a066c0cd019c033206600cb8196032a06500c98192032206400c7818e031a06300c5818a031206200c38186030a06100c18819030406040c0109c0c1205fc0bf017d02f805ec0bd017902f005dc0bb017502e805cc0b9017102e005bc0b7016d02d805ac0b5016902d005980b2816402c605880b09125 else 0x3b8076c0ed01d9101e07600eb81d603aa07500e981d203a207400e781ce039a07300e581ca039207200e381c6038a07100d981c3038407040e001bf037c06f40de01bb037221040dc01b7036c06d40d901b1036006bc0d701ad035806ac0d51105035206a00d381a6034a06900d181a2034206800cf819e))) else (if page<12 then (if page<10 then (if page<9 then 0x42c085410a021304240844108020f041c0834106020b041408241040207040c081410202030404080410001ff03fc07f40fe01fb03f407e488d01f80e9807dc85801f603ea07d00f981f203e207c00f781ee03da07b00f581ea03d207a00f381e603ca079087801e322d007880f081e003be07780ee9145 else 0x4aa0950129825204a20940127824e049a0930125824a049209201238246048a091012182420482090011f823e047a08f011d823a047208e011b8236046a08d01198232046208c0117822e045a08b0115822a045208a01138226044a089011182220442088010f821e043a44ac10e021b0434086410c0217) else (if page<11 then 0x5220a40147828e051a43e0146028b05140a241440287050c0a14142110b05060a08140828004fe09f813e027b04f409e413c027704ec09d485f027422cc09cc139027104e009bc137026d04d843ac135826a04d209a0133826604ca099013190cf04c2098012f825e04ba097012d825a04b2096012b8256 else 0x5960b2816482c8058e0b1816282c405860b0816082c0057e0af815e90d6057844fc86d02bb05740ae415c02b7056c0ad015982b205620ac015782ae055a0ab015582aa05520aa08a606b0054e0a9815282a405460a8887b10f705420a8014f829e053a0a7014d829a05320a6014b8296052a0a501498292)) else (if page<14 then (if page<13 then 0x22b60c0c181030106000bfc17f02fd05f80bec17d02f905f00bdc17b02f505e80bcc17902f105e00bbc17702ed05d80bac17510e021fc45048ac02e805ce0b9817282e405c60b8817082e005be0b788a702dc05b6457416d02d905b00b5c16b110622480b5416a113d05a60b4816882d0059e0b3816682cc else 0x6800cfc19f033d06780cec19d033906700cdc19b033506680ccc199033106600cbc197032d06580cac195032906500c9c193032506480c8c191032106400c7c18f031d06380c6c18d0318224c0c5c18b031506280c4c189031106200c3c187030d06180c2c1850309061010ac1838306060a0c1022e1169) else (if page<15 then 0x6f245781bc112f06ee0dd81ba837406e60dc81b8837006de0db887d836d06d804f01b5836a06d20da08a382dd06ce0d981b2916206c80d8c1b1036106c00d7c1af035d06b80d6c1ad035906b00d5c1ab035506a80d4c1a9035106a00d3c1a7034d06980d2c1a5034906900d1c1a3034506880d0c1a10341 else (if page<16 then 0x76a0ed01d983b207620ec01d783ae075a0eb01d583aa07520ea01d383a6074a0e901d183a207420e801cf839e073a0e701cd839a07320e601cb8396072a0e501c9839207220e401c789b8071c0e3489c115607180e2c131038a07120e201c38386070a0e101c1838207020e001bf837e06fa0df01bd837a else 0x7e60fc81f883f007de0fb81f683ec07d60fa81f483e807ce0f981f283e407c60f881f083e007be0f781ee83dc07b60f681ec83d807ae0f581ea83d407a60f481e883d0079e0f381e683cc07960f2888083c907900f1c1e303c507880f0c1e103c107800efc8ad03be077a0ef01dd83ba07720ee01db83b6))))) else (if page<26 then (if page<21 then (if page<19 then (if page<18 then 0x862457c218042f085c10b421604290850109c21304250848108c8a204220842108020f841e083a107020d841a0832106020b8416082a1050209841208221040207840e081a1030205840a081210202038406080a10102018402080244f820003ff07fc14ac1fe83fc07f60fe81fc83f807ee0fd81fa83f4 else 0x8d411a441304682136119c233046508c8118c231031908c2118022f845e08ba44e822d845a08b211608a5115322aa115c22b045508a84330229845208a21140227844e089a1130225844a089211202238446088a111022184420882110021f843e087a10f021d843a087210e021b8436086a10d02198432) else (if page<20 then 0x950129c25304a50948128c25104a10940127c24f049d0938126c24d049921ce438424c0497092c125424a049309241244248048f091c1234246048b091212202438486090a121024184820902120023f847e08fa11f023d847a08f211e085e047708ec11d423a047308e411c4238046f08dc11b4236046b else 0x9d0139c27304e509c8138c27104e109c0137c26f04dd09b8136c26d04d909b0135c26b04d509a8134c26904d109a0133c26704cd0998132c26504c90990131c26304c50988130c26104c1098012fc25f04bd097812ec25d04b9097012dc25b04b5096812cc25904b1096012bc25704ad095812ac25504a9)) else (if page<23 then (if page<22 then 0x21cc148829085200a3e147828e851c0a36146828c85180a2e145828a85140a26144828885100a1e1438286850c0a1643a886e850a0a12142028385060a0a141028185020a02140027f84fe09fa13f027d84fa21fa13e427c04f7223e13d827a84f409e613c827884f00ad813bc27704ed09d813a427584ea else 0xac615882b085600abe15782ae855c0ab615682ac85580aae15582aa85540aa615482a8854f0a9c15342a6054b0a9415242a405470a8c15142a205430a8415042a0053f0a7c14f429e053b0a7414e429c05370a6c14d429a02b50a6614c829885300a5e14b8296852c0a5414a429405270a4c14942920523) else (if page<24 then 0xb4416842d0059f0b3c16742ce059b0b3416642cc05970b2c43d42ca85940b2616482c885900b1e16382c6858c0b1616282c485880b0e161889905850b08160c2c105810b0015fc2bf057d0af815ec2bd05790af015dc2bb05750ae815cc2b905710ae015bc2b7056d0ad615a82b485680ace15982b28564 else (if page<25 then 0xbbc44082ee85dc0bb617682ec85d80bae17582ea91270ba8174c2e905d10ba0173c2e705cd0b98172c2e505c90b90171c2e305c50b88170c2e105c10b8016fc2df05bd0b7816ec2dd115c0b7216e02db85b60b6a16d02d985b20b6216c085985af0b5c16b42d605ab0b5416a42d405a70b4c16942d205a3 else 0xc3e187830e861c0c36186830c86180c2e185830a86140c26184830886100c1e1838306860c0c16182886106070c0c181430206030c04180430005ff0bfc17f42fe05fb0bf417e42fc05f70bec17d42fa05f30be417c42f805ef0bdc17b42f605eb0bd417a42f405e70bcc17942f205e30bc417842f005df)))) else (if page<30 then (if page<28 then (if page<27 then 0xcba197032d86590cb0195c32b06550ca8194c32906510ca0193874c064d0c98192c32511230c92192032386462218191488686440c86190832086400c7e18f831e863c0c7618e831c86380c6e18d831a86340c6618c831886300c5e18b8316862c0c5618a831486280c4c189458f86240c4618883108620 else 0xd381a6c34d06990d301a5c34b06950d281a4c34906910d201a3c347068d21a01a30345868a0d121a2034386860d0a1a1034186820d021a0033f867e0cfa19f033d867a0cf219e033b86760cea19d033986720ce219c0337866e0cda19b0335866a0cd219a033386660cca199033186620cc2198032f865e) else (if page<29 then 0xda81b4c36906d10da01b3c36706cd222c0ba436606cb0d941b2436406c70d8c1b1436206c30d841b0436006bf22681af835e90e50d781aec89b10f20d741ae435c06b70d6c433835a86b40d661ac835890c721fe1abc35706ad0d581aac35506a90d501a9c35306a50d481a8c35106a10d401a7c34f069d else 0xe261c4838887100e1e1c38386870c0e161c2838487080e0e1c1838287040e061c0838087000dfe1bf837e86fc0df61be837c86f80dee1bd837a86f40de61bc837886f00dde1bb837686ec0dd61ba837486e80dce1b9837286e40dc61b8837086e00dbe1b7886686dd0db81b6c36d06d90db01b5c36b06d5)) else (if page<32 then (if page<31 then 0xea61d483a887500e9e1d383a6874b0e941d243a407470e8c1d143a207430e841d043a0073f0e7a1cf039d90f10e741ce439c07370e6c1cd039987320e621cc0397872e0e5a1cb0395872a0e521ca039387260e4a1c9039187220e421c8038f871e22ca1c7438e071b0e341c6438c11570e2e1c5838a8714 else 0xf181e2c3c507890f101e1c3c307850f081e0c3c107810f001dfc3bf077d0ef81dec3bd07790ef01ddc3bb07750ee81dcc3b907710ee01dbc887076e0eda1db03b590bb0ed41da43b410b421701d9c3b307650ec81d8c3b1076122601d803af88360ebc1d7485b875c0eb61d683ac87580eae1d583aa8754) else (if page<33 then 0x22421f303e587ca0f921f203e387c60f8a1f103e187c20f821f003df87be0f7a1ef03dd87ba0f721ee03db87b60f6a1ed03d987b20f621ec03d787ae0f5a1eb03d587aa0f521ea03d387a60f4a1e903d187a20f421e803cf879e0f3a1e703cd07990f301e5c3cb07950f281e4c3c907910f201e3c3c7078d else (if page<34 then 0x1018202c40508091010201c40308051008200c401080110001ffc3ff07fd0ff81fec3fd07f90ff01fdc3fb07f50fe81fcc3f907f10fe01fbc3f707ed0fd81fac3f507e90fd01f9c3f307e50fc81f8c3f107e10fc01f7c3ef07dd0fb81f6c3ed07d90fb01f5c3eb07d50fa81f4c3e907d10fa01f3c3e707cd else 0x109421244240847108c211447888441086210813e8840107e20f841e883c107620e841c8838106e20d441a0833106420c4418082f226620b8416882c105620a84148828104e06d039a88251048208c04e81360c1004fc41108211040207c40f081d1038206c40d0818102e205440a081310242040407080d)))))) else (if page<52 then (if page<43 then (if page<39 then (if page<37 then (if page<36 then 0x110e22184428884110622084409107110021fc43f087d10f821ec43d087910f021dc43b087510e821cc439087110e021bc437086d10d821ac435086910d0219c433086510c8218c431086110c0217c42f085d10b8216c42d085910b0215c42b112010aa2150429885210a22140427884e0cb42134426084b else 0x1188230c46108c121c4230045f88be117a22f045d88ba117222e045b90c5116c22d445a08b3116422c445808af115c22b445608ab115422a445408a7114c229445208a311442284450089f113c227444e089b1134226444c0897112c22548760894112622484488890111e2238446888c111622284448888) else (if page<38 then 0x1204240448008ff11fc23f447e08fb091423e840b08f911f023dc47b08f511e823cc47908f011de23b847688ec11d623a847488e811ce239847288e411c6238847088e011be237846e88dc11b6236846c90d711b0235c46b08d511a8234c46908d111a0233c46708cd1198232c46508c91190231c46308c5 else 0x128024fc49f10cb127824ec49d0939127024dc49b0935126824cc4990931126024bc497092d125824ac49509291250249c49309251248248c49109211240247c87d091e123a437048e091b1234246448c0917122c245448a091312242444488090f121c2434486090b121424244840907120c24144820903)) else (if page<41 then (if page<40 then 0x12fa25f04bd897a12f225e04bb897612ea25d04b9897212e225c04b7896e12da25b04b5896a12d225a04b38966127a25944b2096312c425844b0095f12bc25744ae095b22a025684ac895812ae25584aa895422a4254c4a9095112a0253c4a7094d1298252c4a509491290251c4a309451288250c4a10941 else 0x137a42bc4de09bb137426e44db89b6136a26d04d989b2136226c04d789ae135a26b04d589aa135226a04d389a6134a26904d189a2134226804cf899e133a26704cd899a133226604cb8996132a26504c98992132226404c7898e131a26304c5898a131226204c38986130a26104c18982130226004bf897e) else (if page<42 then 0x13e427c44f809ef13dc27b44f609eb13d427a44f409e721be27984f289e413c627884f089e013be27784ee89dc13b627684ec89d813ae27584ea89d413a627484e889d0139e27384e689cc139642fc86010b9139427244e409c7138c27144e21163138627084e091600854459088209c022ce26fc4df1135 else 0x2212439086c0a2a145228a08968a27144c28945120a23144428845100a1f143c287450e0a1b143428648800a18142e285850a8a14142628485088a10141e28385068a0c141644c45050a091410281c5030a051408280c5010a01140044ec86889ff13fc27f44fe09fb13f427e44fc09f713ec27d44fa09f3))) else (if page<47 then (if page<45 then (if page<44 then 0x14ce29985328a6414c629885308a6014be297852e8a5c14b6296852c873e14b0295c52b0a5514a8294c5290a5114a0293c5270a4d1498292c5250a491490189c5238a46148a29105218a421482290051f8a35147c28f451e0a3b147428e451c0a37146c28d05198a32146228c05178a2e145a28b05159108 else 0x154a2a905518aa215422a8054f8a9e21dc2a7454e0a9b15342a648970a98152e2a5854a8a9415262a485488a90151e2a385468a8c15162a285448a88150e2a185428a8415062a085408a8014fe29f853e8a7c14f629e853c8a7814ee29d853a8a7414e629c85388a7014de29b85368a6c14d629a85348a68) else (if page<46 then 0x15c42b845700adf15bc2b7456e0adb15b42b6456c0ad715ac2b5456a0ad315a42b445680acf159c2b348880acc15962b285648ac8158e2b185628ac415862b085608ac0157e2af855e8abc15762ae855c8ab8156e2ad855a8ab4156643485590ab115602abc5570aad15582aac5550aa90c9e2aa05538aa6 else 0x21e61e6c58f0b1d16382c6c58d0b1916302c5c58b0b1516282c4c5890b1116202c3c5870b0d16182c2c5850b0916102c1c5830b0516082c0c5810b0116002bfc57f0afd15f82bec57d0af915f02bdc57b0af515e82bcc5790af115e02bbc57710ef15da2bb05758aea15d22ba05738ae615ca438c5720ae3)) else (if page<49 then (if page<48 then 0x16b42d645ac0b5716ac2d545aa0b5316a42d445a80b4f169c2d345a60b4b16942d245a4110f22c244f05a38b46168a2d105a18b4216822d0059f8b3e167a2cf059d914816742ce459c0b37166c2cd459a0b3316642cc48590b30165e2cb85968b2c16562ca85948b28164e2c985928b2416462c885908b20 else 0x17302e5c5cb0b9517282e4c5c90b9117202e3c5c70b8d17182e2c5c50b8917102e1c5c30b8517082e0c5c1111e17022e005bf8b7e16fa2df05bd8b7a16f22de05bb8b7616ea2dd05b98b7216e243a45b80b6f16dc2db45b60b6b16d42da45b40b6716cc2d945b20b6316c42d845b00b5f16bc2d745ae0b5b) else (if page<50 then 0x17ae2f585ea8bd417a62f485e88bd0179e2f385e68bcc17962f285e48bc8178e44dc5e30bc517882f0c5e10bc117802efc5df0bbd17782eec5dd0bb917702edc5db0bb517682ecc5d90bb117602ebc5d70bad17582eac5d50ba917502e9c5d30ba517482e8c5d10ba117402e7c5cf0b9d17382e6c5cd0b99 else (if page<51 then 0x182e305860a8c14182630486088c10181e30386068c0c181630286048c08180e30186028c04180630086008c0017fe2ff85fe8bfc17f62fe85fc8bf817ee2fd85fa8bf417e62fc85f88bf017de2fb85f68bec17d62fa85f48be817ce2f985f28be417c62f885f08be017be2f785ee8bdc17b62f685ec8bd8 else 0x18ac315462a0c5318a431446280c4f189c31346260c4b189431246240c47188c31146220c43188431046200c3f187c30f461e0c3b187430e461c0c37186c30d461a0c33186430c46180c2f185c30b46160c2b185430a46140c27184c30946120c231844308461010d5183e307860e8c1c1836306860c8c18))))) else (if page<61 then (if page<56 then (if page<54 then (if page<53 then 0x192a32506498c92192232406478c8e191a32306458c8a191232206438c86190a32106418c821902320063f8c7e18fa31f063d8c7a18f231e063b8c7618ea31d06398c7218e231c06378c6e18da31b06358c6a18d231a06338c6618ca31906318c6218c2318062f8c5e18ba317062d8c5a18b2444862c0c57 else 0x19a233406678cce199a33306658cca21bc33246640cc7198c33146620cc3198433046600cbf197c32f465e0cbb197432e465c0cb7196c32d48a00cb4196632c88618167196032bc6570cad218c32b06558caa195232a06538ca6194a32906518ca21942328064f8c9e193a327064d8c9a1932326064b8c96) else (if page<55 then 0x1a18342c6850d0921da44a868408111a0e34186828d041a0634086808d0019fe33f867e8cfc19f633e867c8cf819ee33d867a8cf419e633c86788cf019de33b86768cec19d633a86748ce819ce33986728ce419c6434c671111119c2338066f8cde19ba337066d8cda19b2336066b8cd619aa33506698cd2 else 0x1a98352c6a50d491a90351c6a30d451a88350c6a10d411a8034fc69f0d3d1a7834ec69d0d391a7034dc69b0d351a6834cc6990d311a6034bc6970d2d1a5834ac6950d291a50349c6930d251a48348c6910d211a40347c68f0d1d1a38346c68d0d191a30345c68b0d151a28344c6890d111a20343c6870d0d)) else (if page<58 then (if page<57 then 0x1b18362c6c50d891b10361c6c30d851b08360c6c10d811b0035fc6bf0d7d1af835ec6bd0d791af035dc6bb0d751ae835cc6b90d711ae035bc6b70d6d1ad835ac6b50d691ad0359c6b30d651ac8358c6b10d611ac0357c6af0d5d1ab8356c6ad0d591ab0355c6ab0d551aa8354c6a90d511aa0353c6a70d4d else 0x1b9437246e40dc71b8c37146e20dc31b8442d46e08dc01b7e36f86de8dbc1b7636e86dc8db81b6e36d86da8db41b6636c86d88db01b5e36b86d68dac1b5636a86d48da81b4e36986d290ca1b48368c6d10da11b40367c6cf0d9d1b38366c6cd0d991b30365c6cb0d951b28364c6c90d911b20363c6c70d8d) else (if page<59 then 0x1c0e38187028e041c0638087008e001bfe37f86fe8dfc1bf637e86fc8df81bee37d86fa8df41be637c86f88df01bde37b86f690d91bd837ac6f50de91bd0379c6f30de51bc8378c6f10de11bc0377c6ef10d41bba37706ed8dda1bb237606eb8dd61baa37506e98dd21ba237406e78dce1b9a44286e60dcb else (if page<60 then 0x1c8a39107218e421c82390071f8e3e1c7a38f071d8e3a1c7238e071b8e361c6a38d07198e321c6238c07178e2e1c5a38b07158e2a1c5238a07138e261c4a38907118e221c42388070f8e1e1c3a387070d91031c34386470c0e171c2c385470a0e131c2438447080e0f1c1c38347060e0b225838287048e08 else 0x1d083a0c7410e811d0039fc73f0e7d1cf839ec73d0e791cf039dc73b0e751ce839cc7390e71228439c07378e6e1cda39b07358e6a1cd239a07338e661cca39907318e621cc2398072f8e5e1cba397072d8e5a1cb2396072b8e561caa39507298e521ca239407278e4e1c9a39307258e4a1c9239207238e46)))) else (if page<65 then (if page<63 then (if page<62 then 0x1d843b047600ebf1d7c3af475e0ebb1d743ae475c0eb71d6c3ad475a0eb31d643ac47580eaf1d5c3ab47560eab1d543aa47540ea71d4c3a947520ea31d443a847500e9f1d3c3a7474e0e9b1d343a646588e970aa03a5874a8e941d263a4874890f91d203a3c7470e8d1d183a2c7450e891d103a1c7430e85 else 0x1e043c047800eff1dfc3bf477e0efb1df43be477c0ef71dec3bd477a0ef31de43bc47780eef1ddc3bb47760eeb1dd43ba47740ee71dcc3b947720ee31dc43b847700edf1dbc3b7476e0edb1db43b6476c0ed71dac3b5476a0ed31da43b447680ecf1d9c3b347660ecb1d943b247640ec71d8c3b147620ec3) else (if page<64 then 0x1e843d047a00f3f1e7c3cf479e0f3b1e743ce479c0f371e6c3cd479a0f331e643cc47980f2f1e5c3cb47960f2b1e543ca47940f271e4c3c947920f231e443c847900f1f1e3c3c7478e0f1b1e343c6478c0f171e2c3c5478a0f131e243c447880f0f1e1c3c347860f0b1e143c247840f071e0c3c147820f03 else 0x1f043e047c00f7f1efc3df47be0f7b1ef43de47bc0f771eec3dd47ba0f731ee43dc47b80f6f1edc3db47b60f6b1ed43da47b40f671ecc3d947b20f631ec43d847b00f5f1ebc3d747ae0f5b1eb43d647ac0f571eac3d547aa0f531ea43d447a80f4f1e9c3d347a60f4b1e943d247a40f471e8c3d147a20f43)) else (if page<67 then (if page<66 then 0x1f843f047e00fbf1f7c3ef47de0fbb1f743ee47dc0fb71f6c3ed47da0fb31f643ec47d80faf1f5c3eb47d60fab1f543ea47d40fa71f4c3e947d20fa31f443e847d00f9f1f3c3e747ce0f9b1f343e647cc0f971f2c3e547ca0f931f243e447c80f8f1f1c3e347c60f8b1f143e247c40f871f0c3e147c20f83 else 0x200440048000fff1ffc3ff47fe0ffb1ff43fe47fc0ff71fec3fd47fa0ff31fe43fc47f80fef1fdc3fb47f60feb1fd43fa47f40fe71fcc3f947f20fe31fc43f847f00fdf1fbc3f747ee0fdb1fb43f647ec0fd71fac3f547ea0fd31fa43f447e80fcf1f9c3f347e60fcb1f943f247e40fc71f8c3f147e20fc3) else (if page<68 then 0x20844104820103f207c40f481e103b207440e481c1037206c40d481a1033206440c4818102f205c40b4816102b205440a48141027204c4094812102320444084810101f203c407480e101b2034406480c1017202c405480a101320244044808100f201c4034806100b201440248041007200c40148021003 else (if page<69 then 0x21044204840107f20fc41f483e107b20f441e483c107720ec41d483a107320e441c4838106f20dc41b4836106b20d441a4834106720cc4194832106320c44184830105f20bc417482e105b20b4416482c105720ac415482a105320a44144828104f209c4134826104b209441248241047208c41148221043 else 0x85710ad215842ac85510a92150429c85310a52148428c85110a12140427c84f109d2134426484c1097212c425484a109321244244848108f211c4234846108b211442248441087210c42148421083))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 42, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<4458) : wantedMask i=outRhs i := by
  by_cases hh35 : i<2240
  · by_cases hh17 : i<1088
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
            · by_cases hh16 : i<1024
              · have h := outPg960 ⟨i-960,by omega⟩
                rw [show 960+(i-960)=i by omega] at h
                exact h
              · have h := outPg1024 ⟨i-1024,by omega⟩
                rw [show 1024+(i-1024)=i by omega] at h
                exact h
    · by_cases hh26 : i<1664
      · by_cases hh21 : i<1344
        · by_cases hh19 : i<1216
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
            · by_cases hh25 : i<1600
              · have h := outPg1536 ⟨i-1536,by omega⟩
                rw [show 1536+(i-1536)=i by omega] at h
                exact h
              · have h := outPg1600 ⟨i-1600,by omega⟩
                rw [show 1600+(i-1600)=i by omega] at h
                exact h
      · by_cases hh30 : i<1920
        · by_cases hh28 : i<1792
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
            · have h := outPg1856 ⟨i-1856,by omega⟩
              rw [show 1856+(i-1856)=i by omega] at h
              exact h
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
  · by_cases hh52 : i<3328
    · by_cases hh43 : i<2752
      · by_cases hh39 : i<2496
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
      · by_cases hh47 : i<3008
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
            · by_cases hh51 : i<3264
              · have h := outPg3200 ⟨i-3200,by omega⟩
                rw [show 3200+(i-3200)=i by omega] at h
                exact h
              · have h := outPg3264 ⟨i-3264,by omega⟩
                rw [show 3264+(i-3264)=i by omega] at h
                exact h
    · by_cases hh61 : i<3904
      · by_cases hh56 : i<3584
        · by_cases hh54 : i<3456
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
            · have h := outPg3520 ⟨i-3520,by omega⟩
              rw [show 3520+(i-3520)=i by omega] at h
              exact h
        · by_cases hh58 : i<3712
          · by_cases hh57 : i<3648
            · have h := outPg3584 ⟨i-3584,by omega⟩
              rw [show 3584+(i-3584)=i by omega] at h
              exact h
            · have h := outPg3648 ⟨i-3648,by omega⟩
              rw [show 3648+(i-3648)=i by omega] at h
              exact h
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
      · by_cases hh65 : i<4160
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<4271, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank7314) j)) : ∀ i<4458, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  exact U25CarryPilot.exactCore
