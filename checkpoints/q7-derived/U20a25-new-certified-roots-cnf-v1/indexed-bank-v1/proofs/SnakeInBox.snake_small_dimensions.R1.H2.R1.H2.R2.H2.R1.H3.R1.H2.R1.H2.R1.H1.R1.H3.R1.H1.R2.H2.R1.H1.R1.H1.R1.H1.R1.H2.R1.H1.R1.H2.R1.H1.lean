import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
    let pair : Nat × Nat := if page<73 then (if page<36 then (if page<18 then (if page<9 then (if page<4 then (if page<2 then (if page<1 then (0x1a005020a0e020a0512250a0b0230e001fc4f20510f0729080301af220705020a020110090403c520070c04031b02a201994020010f040b090332dc01cf02051a01040a080301872d02a52d32a8045c35080418031d07040501c501e0030d0c0c1804030903090c0203cd0818080808040808020425040c030306070236ee043503091806032f8d02b449082f29081014090303bc08111404070d070301af260a0c1a05042d33cf01800608140d2508053793010603d5010603d1010603cd010603c9010603c5010603c02010030436ff1424070508060332dc507f070a10010608090401c4110c0c030d0c070503120b050b0305040309010205020031be018602010183010101e0100807040201f008040341050104b43284380c0228060103ad010503a9010503a5010503a038040321050131cc201805057a0414080103c5010503b038040311050135ee40163949050201952b3906040301952b3b04180d060101c020100f040201c0201c0309050136b84402210705011001d70a0e10080706080101c020100807050231e847300f01050601338c04852010080604070130fa105720600a0e09070f03030c0132c2010204c501020185010236e33c0b091e050215010233dc0201800a040232ec01030189010334c45a2656040378010408010331e801800604040201c02018070302040700,502) else (0x71018007071206060201d7280305040201a708020707020f37010c0a0101c020100304019f2127090f0309070133e5040801c8040238010220010333b1040c04080601290f0a3f1b200d021801023001031010020204872f8503ef04033c0c070208010233e5091728030185060333e50642030e7706033c01031c01030c010333d21c030c0d1c01840b04080a0133982c400c04030c3d080203db2fb103a310542018070234af01f807033d045108080204b5328a431d14040f0703260a0905031506040c0807031203050708010601012f853f02fc260918191016050a01061ad20202061ad102023c01022ed903b3086704032f31dd019f41100f03650803202002021c0102300103101002020c0102380103180103080802020404020132d2018060070c054807022d33d901e003071b028301ce12100107074109023192740c2f18192807022d5b2d32d357200937390f20210c0201af143c031e050232860408340417210703318a018040201818060230dd59304f050408030d02160b02713402082603070208070c0b032eab028b30027e4f090810090414090818040315070204872f8503d61d033c06032d33fb01b7301805042d33fb01b33d080710070304a80f07090705032d34887136082e020208070c04110d0201872d5b2d328b01c818100f0306300f350e0335db7c032404281907032f339177330214300f0a1f1f11010e150f03019d0c340c030d03090c090201a708020e020807370a03050b00,548)) else (if page<3 then (0x318a01801f22162209070201c00f111f0311060101b11ac6020201b31ac50202328804018303024001023001020801020410020133cd0411076e08100202420a0236da180206039b142904061e06026e2f8502af01c01b020305080404b531eb1f241c1c04011709036e2f853f01f0019b152b02030513040c0d0236da21040335050401bb14111c040432a55940241b05041803090a0233845020470917091f080332f004af08070907060336bf3c041721030405080230b50395330203040120030902328a5a03030117010207090301db100e01020304020f09010e01012f30871b028301804e121001460a0201e00b0c080339060201e001100a0438060233d43003040c1406032d01f92fd601b0301c0606780b300b0231b83720206901260702319248200807063218191f0a0201c027020431c61b213807180818080302ea6018072612060302a301af1237040401c130070718050201f00807030401f009060315050236e605300f0913060201c3041910040360019007080c0431010f0f0a02318a7b085d01180603318a01806001170504349e085c180402042010010e0b0232d05c643e0d050233af01fc0d375b20060401c01b24030337241b0a0e0c0603348601893a031a1c03070301e11b01020c050204b52ebc1c03a90188050335aa08385030050401c01728030332c202e901bd0226050302a72801980f040602a728019f08300523070302eb308503bf6721070603318a01e1020501c021180304318a01e1170106050301e535b1020533b10280240304338d03d8310703190104080c050b00,585) else (0x32d458062208381e35080132a420018040010f0f050c090231ef4041250333060136da0c09032409062d080101f730cf01801031372b070132f003a641071424060301b7091f030414040b0d0818060232f003e7071818110f070201c11e11010e0502338d03ca0f09010e29072409012d33f901df11010e060301af1138030430fc0190084f11050430fc01900858040501c03008070321060101b11ab6020201b31ab502024001022001020801020420020133e5040874182506020c03840802050602151e131f0b013191792618110504318a0180400f082106022d01f931866f1c042c251c090231850185241802021c0401170a0230a102bb01802f1819101b0801318a0180410e08220602318a0180370a1f18011a080133d161163804022d32cf018060170b2d0702318a0180410e082418070102e81f0243061203031509013001cf12120c30060201e0130c032d0502160a08781f28060232d45806620f0f21070202eb33ab0a43330a0509080301c137020407091711040433f93006087801073208090436a05f20010707060332c401e7070308050401f1070106040301c126140304713e03231601041008025729040f05030d070202d001072d02a5318a01cf08210603019f301118040301e302a42f8502d8019220090117090336de2419040612060333ac303817070d0d070302ff30f9310197380906030a430a290a0702050306070b0204b532ae380505120106080204872f8503ea0c38050336f60c1424040302d2318a2501aa0821060401e535910917040720401f07020b0c0901170304140d012f9002f8041f14240f1a13050a00,601))) else (if page<6 then (if page<5 then (0x8080202060202012f33fb42027c3008072109021001e0010707090711080236d1010703930107038b01070387010702ff40201008060107080002eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f008060141050101c0300807040201c0300e030301c038020401f008060121050131f5150f111509016918090132ac2a56402a15090810090a0201bb25020401c0201807040201c0201e030301c038020401e018060111050130030606150c060101c020100f040201c0201e030301c030020401e0100e01090501042c040802051d070202b1396c0a410203100a040a0101c02010080703060101b2101707110c0202030c0a0230b630024e304f050408100212040d0202ea6c0a4102030407050a0202060d00018701e132f6106c0c0b61080101b3018733bd145324500701018933a31812025a180408490a0136de080c184805012d30b51b01ff0180520e0b0512450b0136da0c0c030336e30305071c4406011b02834e01890910030c080301e0100807040301d709100b04034107011010020218010308040c04090503080802021c01030c0103040440030136e308040321050203a41804031105021b02834e018909100f03023f0a0132b20608380801020c080231b87710390f083c050800,504) else (0x2d31fd018e11411e010925410a0501c02010030432ac30507f050202090f0f0a0301cf1210030401c10629010e05060201c0201f030401c030020501e0100f0302040601318a0180053b200117160802318a01853b1920060f07020a764019120f050a050202080c0010100202180802021e01030e0103060240030136ef100807110806032c32c56801fe060c0186012f01050207220e0120010230100202380103080802023e01030e0103060220030102b201c0030c111f060201807807050905032d33ed0e01ea060105020710120b0130010220200202100102380103180802023e01031e0103060210030132f103f00e300107071308025d33af380180061111180709030601da030318010204030f0a0101c02018030401e0010e0907050d07010c0101082f01802908100106080331e6094e3222220408080201e0011707040435f60180290810010605030a0a01380102180102300103101002020801023e01031e01030e0208030109081001020408050509010401013e0102202002021e0102300103101002020e0102380103180802070400,408)) else (if page<7 then (0x1af1435030335ed571a111028060302a301c0012f0805033e572b310707060202339f38018a2e0b0421080101c0300807031e0601329702a80402019720060201b1102f03042f050309101709070435ad7e12070920060f08030e724f2906010509080301c02711030401c001060f03020430050534a83501aa11040501c12609080705060201c0300f030401c038020501f0080703021c0601318a7b083d2018060202eb33b5373f0a050632db01913f030707070504180a0132f004aa0508070907070202b301c02018010611070101c0201807030e060101c11e1907140d060131b80180370c1d240602318a01804020180c06022ed802b201803828190603318a0180570901180603318a0180600117010b07022f33a5353248050331b841401046050401b718082804031e625f1906010519080310570a0f40270a0e050b0a0334a9780a021c172107042d33af01bb25040501c02018030436d6084108070506052f12063803020407080301b70a3803044601ed01a6112919060401b70a370106050301d90719040205060201c0201f030401c038020501e01807030401d7091b0403020c0701018a45181e04011307060945181903020401070c040705020a0f0101e0011806053306022d31d301b81f09100f3a0701670b036001970809073106056001900f091f19010f0f090a0101e019040205050707010a290609060516070201c02010030401c00f18090f030607012f8502b301804020240705080130e6018040201014060233b62f0208018e08111f080301b828100f3a0701670804019f2808210f0504080800,591) else (if page<8 then (0x318a4f36020831210703318a0180053b0f110117160901318a0180053b0f2a15070101952c28120410060236c42b380709070f0701318a0180053b0f11180c0a0a0a00018001011010020218010308084003012001035919fa02045b19f91e030308023e030120043c0301048220020238082003011e1ab802031e1ab7020340010308021e03010804020202021c030131c401c32d080a137a0702103002022020020204a2010320100202380103180810030140010308020e03014004020202020c0301083802022020020204a2010320180202300103101002023001031008080301400103200103211ab20204231ab11e0206050140010320040202020204030133b2071d0c180706026809034a201f03022e30ce019005035116031c09026a100f0109050061480c0305071d1807420f0f410d0101e0100807033e060101e01002050180610f0807050301e010090605050201e0100f030401e018020501f0080703023c060132d32603486739060102ba2f31c3113f782807013d582b380721080700,389) else (0x1807002065101801f030601e0100c03030638070130e3039d2b070a020a0702038c0c35030536eb010603ad010603a8010603a5010603a00106039d01060398300c030918060133af02a0071504403b0908030904140d0101c708111c0311060101c0201c03030e0601048931e1045c410c06025b651b101405032d358d5b045c0505019f1c41030401c11a21030401c020020501c11f1c03040302fb5e021a020109070201c0201f030401fc0303060402048731e304253741080408090101cf1c02181c050501eb021804140403070402ae01aa1c0218021a02010902060c0102ae01817e03043a03d4020802b101dd021a0201090305090101c020100f040301e00709070803020c080034e10101019d33c602017132c30c01a3040133b40c0201a1040102a531b70202038b018702010180010160010140010130010124010122010133c601801d030110010108010101c020100f060501040101020b020001f00e01410401048732b805220907090f112e0a0103211904030c24070103af010503aa010503a7010503a20105039f0105039b0105300c022220300c022209013e5722091f1207071f090104b5328a052209100f1118160a0b00,444))))) else (if page<13 then (if page<11 then (if page<10 then (0x180600d120404018060100f04040180601e0305018070020601e0100e01050438070136e9010603ab010603a6010603a30106039e01060397300e010918060101c7081107170111070101c0201e01050c060131b2018040201e0a060201c0201e010905022f864503c7041a010306080201c03e020501e01e01050408060101c00f140d030c060230b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e030120083803014001021001020420020102a432a302020818020110300202201002023c0410030132880a02065d0c06070240010320010304020e0301400802020206080301043c020220200202201c020230010310100202300103100c04030101c020100c0305014001032001031002020d0400018060100c03033e07012d32cf0180610f18060233d1611b0c0402027e6010020d0603018060100c03050301fe01eb060b01020907022d32cf7b083825220703018060100f04040180601c030502b301f00c030306380c0800,383) else (0x19e2f85038a107712060201c0300f0303020a02290a0906023381100183030401c03f020501f00f030204180601328f200183030230a2038907030710041559060a0e0c0131e1010431c320200185040231f9200183030301c0201f03020c06012eef02ea40090180050202a52dfe03a22071050230a302f32f090c0e6e070201c0201f0306050201c0201f05040301c03f020501e01f02051a06190302040807012f31b7027e040201a131802017097106021009000180010160200202700103101002027e01031e01030e024003010180010320010310043c0301018001032001031001030208020204043803014001021001020220020108180201103002022020020208180202201002023e0210030140010320010302040c0301200802020404080301023e0202202002022d31fd019f411e0109670803201e02023001031010020230010310010302010332ac01c03f0a0710010e020f0a00018060100e01053c070130b71b01fd542c5d0310180902018060100e0109380e0800,382)) else (if page<12 then (0x19d3390070920050101ff060a201105024330b70180403f0a071f08014001031002020201f70809010631011e08011b01db767a0f05043b080240010310041c03012f8502b36120105e060230861b02d8018230180602028a60601f26120602348d0103400103100103019d339709080402020602020404020233f801ee020107040318080136f018110e010915070132ef400202103002022f85048a020330b801c03f0355050320200202200103101010030130b61801a83f0a070106090f0a010180403f0a071106020180403f030f10060240010320020e030103db2f8502af5b045c4407020180403f090b10060240010320040c030130b6027c043e021d031805144f0117060910012f8602ac7d043c123607022f8504aa02034001032008020232ac0180403f05021a07080202060202040408030103db319047051309211311223a0718070e0130a1426101e709311e041c3503110c0031e601022d31b9018003012f851a02c739081f7a07012f8501bb01af141d05042ed2181b516a018f031d20111018780d012eea1b01bb0196193128070338019711071805073801a807090f19100f0901770b015001901f090f1913020a0a27500c012eea0198340a01960c0d110303100a2927140f0201e0100f03023c060101e01f020501f00f03020438060134c4500a26262a060131907f20211f20090107200a01318a1c03110c03090416025c0b0201c0300f03021c0601338110761318100600,542) else (0x32ac245c5f081a070107100a024c3303020202020608040c3303020406020c040c0a01318a018708022f21180b0801038c0441060e07060236fc1d020109120309080136e33903140907060101c01b21030401c0201c0303060601019f221f0117070602402817050401170106050a01318a0180370a1f180a070201be1d021c010207070201c02018070302140700368f010135e1010132e30101018001016001014801014401014201012001010801010401010213020003a6010503a30105039e0105039b0105039701050393010518040242201804024209010612060103020c3608010308040c0411330701039803041f0406039807051a02041c0125090103da010403d6040321040132d618061940021d0701038c0718014005020393180110300712070034843b040201ca0501018001011b02d10189200402101040030120010310023e03012001031004020202023c03011b03d12903032001031008020202060202040438030132f91b3708213037070132c51b02ce7c1020050b3009012e338006127705022020020233986702033010020232914f37030334ab070920110500,422))) else (if page<15 then (if page<14 then (0x1a907030e2a06060401c03b0301110502018040380704040180403e0305018078020601c0380601050c10070103ed453287431d020a04020c0a0b0101a320020532e101cc601d0401841e070501c1021d030432e102c901881e1a031e070336fc010801be0108241d020109120109080101c0201e010504060101e432d32663100721170302051e0c0232d42501b221040360019807031529060432d4254a68091807070201c0201803040316070001800101600101080102044002012801012401011e010110010103e016370904013801023c0408030140010304020603013c0102380802020404020140020215040001872d0187019e2d5b2fce01af490722730c0103871c09030436e3010603a4010603a10106039c01060399010603950106039018040311050236e31309030809300701018830b0018037090f080924090136e437020432fc7d03340414060202d73e3802020212070201872d34e24803020330080436964803020c270f070336e3010603a5010603a00106039c0106039901060395010603903804060e050236960a3e050c270a0e080302eb308503f30c2711070510090133aa6f1c0438191c070202eb32fb07011c1d0c04070602110804020e0820011b0c141600,461) else (0x31b0180202021c18030c0a6f0b0101e0180703023c060101e0180711040201e01f020501f80703020c3006012ffa1001c0171803100f4609022eea1c01b27c442030012c1a290b0133942807030718472808012f85028b43250b370c02083f030608180e0103903807030e1006012f8503b479060401328801047331db047c040201c0201f030204060131d90c0804030c1f7d0804329f01067331dc037a0201031808000180010103f0600201200102080102024002011030020104a82802012d32cf01f8071110202108014040020278010338082003010180010340010308041c030104c001020180010340010308100202040c100301200103081802023e0208030130a102d82a281009600c05090140010320010302040403012d31aa02d423180601500803201e02023808020238010318010302060217040036e1010603a20106039f0106039a01060397010603920106038f18060111300601048732af090521112208080236a136072101190707020180350b350405012108014001883601051c1e060418600b05018040380305019907120f1a0601051c090102eb33f60e01260a09051309010180403806011110160800,438)) else (if page<16 then (0x20010308023e030101ff030e130402338701f80d3b5f050320010308043c03010233cf019e01053b060101f807030f1e05022d34ee02032f34b43a03032001030801035b34ef02045b34ed01100402020e0202040c3003010a0851271f28060132f9033047201b25070132ac01b0103f03020221080133ae06126f040203b252410302400102082002012d32cf01f80711012f1f0801021e02013298710b0401205717080101872d31bc03a6483818070210010236960a3e12260a0e1008012ff001e01f03020c01af070233ac019f0202309a01c03e1213720602060a410d02700602083802022020020220180803012c33fd02402006092001170a0202be2e32cb437a16060230c702a5040c180c142513060811052c070907110101804035090105130702081801c003034001032002020232d4254a680a17010608010a08781f23050201b334c41f201b261f071c09022eef03bb4f2003050601400103200402022f34af05320520041803090202020419040030a201a21001c0012e01910701328a01027131e102022d31df02022eef02f04303022eef0390230302732eac03ad0204018006012ed702f4407f0401308a01c0192c7b05012f8501b301c01709220579080133a5200e127105012ed701b3019f22371806022f8501b301c01709220e70180900,488) else (if page<17 then (0x4010202200201081802014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02040301018040201c030501403e020220200202600103201e02023c01031c0402027c01033c01031c0202030102fe2d31a10239413e07022d01ca31dc610403018040201e0402018931bc206f1005025a31cb040d610e040c08024331dc020431df407d03030180403c0303018060020401c0201c02011b060004b1010101c0201c03040201c0201e030301c03c020401e01c02010181050136dd0106039e0106039b010603920106038f0106038b1c02011130060136dd0106039f0106039a01060396010603920106038f0106038b3c0201091806012cd6067a061a05000180010134857908053b370e010a06480b0134f901032d34ce020334817a20030234810192020334997a020330a202d74d4504032f34b43203031808020235b20509100180050334c6126e0303358f320703035d33e767190601400701338701f80a023c5f023e190900,371) else (0x2f02a5328a05161c2507042f02a5328a053205200418090201b501b633d405320920070432ee66051a1822070117030a0104ac010201c03f1468040232df02a16c7e120e06024001032002021d0400328601027131dd02022d31db0180030131a21827030608070306090731a2182703060807050401050402030e0231ae271514040d02750801308601e01c030531a24206081006060870090131a23f0306081001050402040a6a0d0159328101a30455030c1420410a0101e01c0303063806010909101a22025031080101e01c03030e050201e01c0309040301e01f020501fc0303060830060101f731b70180240401319c1b0180061e050131b60401830303039d0106039801060394010603900106038d010603883c03030e10060131b7186806120c06011a0109090c0506012f8504ad0202328f01044331b6200183040231f920087b040231d9401003033299080873040231d03f050507100a060a680a022eac03e0020302f0704d021c050003af0102202002023c01031c0402023e01031e010302020180030120010201fe010908130502040102024002010180601f06030835070110300201338f6007050c0c0402060c290b0101f731b7061e015b25070101fc0309191f21060140010201fc0309182105024020201b0400,478)))))) else (if page<27 then (if page<22 then (if page<20 then (if page<19 then (0x35ad01930a202205013e0220030134e8437e0a080d060334ad018001850e0a23060201fe0102071b1d1f07010204020235f7661f1a03031c07014001030208020201fe01060822110718080140010302100202080810030120200202021e020301019d31910180403f0908070301c31c200a0710060235ab601e22072006020f011f0b0032b20102453287020217328501800301338201bd062417037f070130b201c01d0a17060478080130b701991b052202050f080d750b0130b201bd0624210870070130a202d7131f1803090c08030283111e0f010905096a090130b201bd0624170613070230b201c32426040330a701bf0a1f0a0e09030c09032f861902b13f0a0710040b090330b201c31d28050a06022f8601a101e80a0710040b0901690b0132ed41020e020c030d0a680a012f02bb432eac02eb018006022f02bb2eef02eb255b42070101e01e01050438060101e01f020501fe0105040830060101c03e01050418060101c03e01050c050201c03f020501fe010504081006012eef03b3372020031e07000180010133af01fc0d375b050333af01fc0c0f384c06031c0440030120010304023e030134af01ff12160402200103040838030120010304100202020e0202080830030140010204200201021e0201018633ac28083820011a080101c01f20030608130701101002012020041d0400,505) else (0x5f3070030403db2ee901b1183e6753060d131f050c030180601f030204380701018732f304180a08027c08020180601f03020c06020180601f030605030180601f05040401807f020601e01f030204083007012d32e90180601f030e07032d01f92fd6026a740c061633111f0903050710020180601f0307080607020180601f0c080429070135901d019b030204080f21090131aa0e4e0405181a05031d0a0235ec10102638051c070131b2018d020826061d031b090132ac018047083505032f02a532860405161c2508030180403f030204060232ac01c7083003020202180901018040013e04040180411e20050506025801f82f850285720e0a06012f17090c0302bf338b21101109050917350401170d01028d4f03010e100c045504160b0130e701a52024291320401f09080f110d020180403f030e050235aa01082d34e93f0818217f070430a1028b01c03f0404018040033c0905032d34e93f08380180060535b03b450a30050501c31c20030501c7041c18030606030180403f05040401807f020601c03f0302040503028a6060450308060232ac0180403f09050435aa08380180040633b301ff2120013610070701c10e3005040535b0404a300302040107100a010180403f0504090f0701019d31910180403f05040c0c090130851c02d85b5718060201c10e300504010e0702028b01c03f030f0609070132ac0180403f0908090708011801b70a0620030608070306200c002ed70390019c030101800101328108087204011e0240030120010302043c0301200103020838030120010302100202040c02020808301f0400,595)) else (if page<21 then (0x1801011401010e0101400102380102040802013c0102380802020404020140020225040037040c04080703020c640a0136de0d0703040394090c03180425070134e04d0190030536e3010603a4010603a00106039d0106039901060395010603900804032120060136d703090804031019180901028f2d328b01e0100f030617350c03090d0102cd3e050309270a0e080234a908067211050501c00130070705060101c03008070302240700018001010180010320023e0301018001032001032f8501cd01ff140a04060202023c030101800103200802020206020204043803010180010320100202020e0202040c0202080830030131f81c010307111009460902404002022f8503ea020332880c2f0303328018081708090126080320202003010180010340021e0301018001034004020202021c03010180010340081803010180010340100202020e0202040c0202080810030130b858681709180f0a262009080f210e002e5b5b5a702fb201d2681c020d2403010608060901090c0d07045219011b01eb0180600f10063b200900,401) else (0x2f32a5047c04022f3290102065050230d601f0080406021c5c080232ff10463f04023291186814040232ff0105713290020532d1301001830403339801047132a97a0303338110091763050333c6010532a96e0c030301c0300f0302042807000180010103f05002013c1a9802023c1a970202100102080102024002012020020140400202780103380810030104b401020180010340010308040c0301041ad00202041acf0202400102100102300802020208020143329235018d04023b1a9602043d1a95043c040230100202300e02023808020238010308060202019d329b7c0e0302060101c030080601270600432ce70180030136e1050901180623070136e1010603a20106039e0106039b010603970106038f0806012120060133c4070e5408110601018040380601050c07012c32e102cd3f02010912010504160a08300e010912012f048530a03835542f070401c0032d0807032607000180010150010135af7c15460401080102044002012020250300,373))) else (if page<24 then (if page<23 then (0x34ab0104019d3390020433de4f0709040230080803015b31bc020d5b0230e001ef083018380671130520110e025001a807123005035001af1206200a070708014330e570503807051b1424120b0201af14240a080502400103100206030140010310040429040033c4010232d40102019d01032d32a902022f3293020201b430a302f5022c05023383311203027132a3020433b40c02040180050133bb010332cf40020332ff1020030231ac01c03f03021c0f6908012d01b731ab01cf0821110107280a02018101d0140d200f21070231c401c32d030531ab01cf082111050532ec030c0c092004080a1e600b0131c401b70c240a30060230d002c4210717050433942001070c04071108033288380401050203190c015f0b0133c60103339801030390133d03021d2043030102d3329010043d050302d33290102021093f070101f0080703023c06015a33a026182f1029070101f0080721040201f00f020501f80703021c200601140d02151810124619090130a202ca3f05050710010302040f0c032d01b531cd01ae300306010722074c130d0133ab070977040231e6436e030233c6160c4c040233c63d31030234c43822262612060132cf30100183040230a102e307182d0b03600802339701046f32aa20590605014531fa0204328d01052f31e030100185050231e643020332d2047c04280500,504) else (0x301002022c1ad802052c1ad73e020e05020c0402015b01b531c43801800a2e080a0224030f3e0e0201f0030c031f0619030801022d02002fb30390018f030133ab040f0182040132d001022d32a5020245328f018003010309030c0920020a0222025e0c0101f00c030938050101f00c0321040201f00f020401fc030918200501019d32900401830e050134ab0104019d339002080b05013592051a40050501349001026f33a302020187338d02027131e601bd0302713296018d03027131e0301001830502019d2e2ed803ad700502338f0818630402318001c03f0505170f5112090234b20103019d339702033381010332910180060c04023285018008022c0500018001012f34bd026b10050234dd018202032f34bd02730403080840030110010308023e03015b34b3771004030233d5020a027a060433d706710f01033d070110010308043c03015b32d101f80712060731080110010308200202021e0202041c2003012e0f155416050140010208100201018902d2329306245408070202010201f80102043011010e080101803d122907050907010838020233fd010333eb4002033010020233fb370908290500,434)) else (if page<25 then (0x2d33ab0801f0010608210f0a07300c00018001010e024003013c0101100103020838030110010302200202081820030101f00c03211d050133ac01801103013001023e021003010c010140010302080803013e0102301002020e022f03003390010232d301024332d102024332cf0180030132bf0e28200a18060232d8300107070907050d590a0101f00e010938050101f00e0121040201f00f020401fe01091820050134ab040f030132be02081c610c06015b01e131c801b710310703020f24090a0d01338a010432c901044532c7087804023397022051040201c03e010504082e070033d401010180010131bc3e02246e050132b05e02015b2d31ab01f01602073133020e0b020c044003013e010132c2140202100103040838030101f0030c03061823070110010304200202081820030131fb018013030101891ac60202018b1ac50202400102300102041002012e33d301840602066a030308082e0c022d35a103030103020330050f0b010e01012f97640a01b60a460a660a090a012c1ad802052c1ad70e023e05023c042d0300,402) else (if page<26 then (0x780103380802020404020103d3010302e7010402e2010402de010402d7010402d378040333050002f7010402f2010402ee010402eb010402e7010402e304030181040103ad041d0201090601452d99067a063206000180010110023e03011004020202023c03011008020202060202040438030110200202021e0202041c0202081820030101ea01807f0603081f0701404002023398370203103010030101800103400103018701e332bb0e161a020e0801018001034004020202020c030101e32d31bb647c1f0938200f110f080e0a0f0133fb0104019d32e0020433c63730070905010180010340080831040032e102d10e02681041070101f00f0302043806015b33b301866a070806042f33b301866a090501031e090201f00f03021c0502019101020b0109060301f00f020501f106080306050301f00f05030401ff0302041820060101f00f062204022c5b2d5b2d30d14c061801e710080920182f11171913011b01db762b4f0f030621170a0101811e213f040201ff060a030401ff05040718081107012f86028a019f08191f20090802048931e1045c20030607020180403f03020408070132e15201ff21200136103a07300b00,441) else (0x30b201bd2a170d54060203db31e6092505170d02520902400103083802023e0208030101fe0105090a29060201fe010e0a092007070104040201400102080102780602030101805f100c030137070004b1010133b601023388010232cb01024332c902024332c701800301019d329b077904017132c30408780501338a010433b404080276050101b430bd02ca3b030271070101c0380601050c70070132f91b1e0a071063070101c0380601051c060231b601c3390212050301c0380711040301c03e020601f80601050c050301c80f2c060107070310600a0131b601c03828015f060131b601cf29062505020303201b0403060301bd1229060124060202b72807090615060232ec06192003021d070302b728070f09050330f101fd400618010c5d080101991a2802050f080d025b0a0101b12a070e03100e52080101c0380601052b060201b718290601210f07022e213e0801b603070215190604020201090107080805090151180171329b4b35040101f806011130050101f8060121040201f807020401fe011110200501010d180613050401070a1004520d02070f0227030204010707220b030a3503020505121908030a350307170b0e470a0901712fb203957c040201b430a302f520601c04360800018001014201014001010a010101a5010240010204080201060101404004330400,501))))) else (if page<31 then (if page<29 then (if page<28 then (0x1800e57200207020e08025b32d101f807050c070722090101f80703021c050233d7018e01021e361f0208120a0201f80705030401ff03020c040301ff060b030333ab018e6a070703050210090201f807050d040332fa01f807080a050301d201ff050c010f060201ff030e030d05023282207a021209291807061302031a0920100101f807050c111f060101f807030e131d060101f807140418050201f807140d0f1106015b2d33e0450183030507032d33ab01ff03020330070201b533a97c0183040501fb0411100403018834a7126a07070e0c17090201ff0503091116060201ff1404180809060101a001fa0206010302080404080414080e0133cb040e094e13060602112504380d0003af01023808020206020180030140010308047c030102a311030d2001070772090140010308100202040c70030140010308010302200202041c0202101060030111030d1c0401050207155d0b010711101705050710010d0c4f0c0101b72d33e8105605035b2d32ed01cd3101241a0803060240030134a30f07121703020507100a1e0608330f0108010302103003012d01b431f70187086919062a09013484018e0140161a050a12090201f80711010f210601080103022002021010020201ff050c070a20060101e2349e36110b1f060134ad018001850e2a05022d33a50601f8010608131d090233d801857a08091017070234ad01807e1514050335ad01930a0a1605023485018006731e0c14070201ff0809110e080a070101b302d431e6330f070e5408370a00,567) else (0x3c040201018001034002023d040001fc030306083006012d5b5b2d31ab01f0010e070203152030071825110101fc03030618050201fc0309030401ff0306081020060101fc01020918011f07012f32cb7c06100227031e070613030b080905031d130134af018001910f0719060101fc0309031014113c0800348301012f850102432eac049003010180010132cf301076040133920271030132ff10086e040132ff102003022eef02ea40105605017132c650030131b001d9070907030c03074c0a017c0402027e010302024003013001012f02bb2eef02eb018025060104010302202003013c01023e0204030101fe010207182003070104023b0300338901022d338702022d338501800301019d329002080b1161070101807c020141050132c62031030101807c03030301807e020401fc020121040201807f06081320060135af027a0212060a0219070a013383010431e62b0180030233ac01043381067a060401019d329b08016c02053a08000180010171329b0e2f4005013c010135aa08385632050108100202020e30030108200202021e20030140400202380802010180020603010439020001f80703020c30060132fe20044d07142d380800,447)) else (if page<30 then (0x1c03f030e040302a4070f1019070a0703030603052b09060401c03f05030501ff030204040402a4161019070208070306051c170a0710070201fd16290502110960080133cb080202030306082b031e070802018a019a161019070a1502590a0130f301f9261907050501991629050202180f510901019c2f8502cb30140c0718034e0a015d01c0110529090810164a0a0131ad01d009010707030618090232ec490e1011050231d20201be02201f070a08023f03020408040c040b0306480c013f03020c07050d10080230a202d30803061801030b0a470b0101ff030204083006013291552b030101ff03020418050201ff03020c040301ff0306030401ff05040810204007000180010132e15201f80711031c127809012e1212030204872eea03c50e040201061429050f080d0802338b010510060920220c54070120041e0c18050202043c030103f001020404380301040c02020808300301130538151d16210701041c020208180202101020030140400202023e023f0400592dd90180030101fe0105040830060134ad019d02401f152d070101fe01050418050201fe010c15040201fe01050c040301fe0109030401ff05040810050234ad018001880b0d20060101fe0111150219060101fe01020f130c113e080001800101308601c736144e050104023e0301380101020e30030110102003014040043d0400,511) else (0x2d32cf0180600b0c05060802018060100c030306070101d709100108050301d70a0f08010605070101e01008070302440700038a0180020140027e03014004020202027c030140080202020678030140100202020e0202040c0202080870030140200202021e0202041c02020818020210106003010e01cf2101050405050401460b012d018834a5047740060135b2185f04040202023c0301020602020404380301020e0202040c0202080802022d33a901ff03020330070135af7c070e040235af7c0c092a050101ff03050c24050135ab027b200402021e0202041c020208180202101020030135af7c0d17040201ff09090f04020389030b0602040a070201fc0311030401ff040d07091b06012f2d32fc0185730711070301f807050c040301ff0503091017060134ad01800184010b100716080101ff03150c14050135af018912140c05012f33ab01920264070a0707180a0201f708061b070806010b030c040b081810123f0403410d00048a0101338301022d33810202019d329102022f2ff4038b018004012eac038b057b040101c03f020601df200302040870070131fb146c0301030306082b0306070301c03f030204180602030306082b03071760400a00,453))) else (if page<33 then (if page<32 then (0x32f91b32030332f91b2f032e30060101f0080703040602060103021c070107050508060524400802070309050304291828180a0101e0180703020c060131fe01e0030d50012610090901018a308d02d0072a10050a0306013b0c0233fc054039040301e0100f0302044807000180010110010208010202200201200102080102021002016020020270010310100202100802027e01030e0208030101800103200103100404030110100202100e020218010308080202180103080103020602030101e010080601470600018060100e0105044608000180010110010208010204200201200102080102041002016020020270010310100202100802027c01031c01030c0408030101800206030110100202100c020218010308080202180103080103040404030101d127020301e0100804030501200103100103080202450400070708120f1907051d43440b00,333) else (0x1802ec019a14040101e01c0303060806012d33ba100183040233fa010433cd027e024c050001800101181b02d1018d2205012001012001020401020210020160200403010180700c03040160200202700103101002020c020203010180700e030201807c02014b050001f00c03030201f00e020301fc020101814a0500018001012f34bd02730403080820030110010308021e030110010308041c030101f708060a040201f807030f061806012f33cf65211905021010020231d101fb0735095706032f34b4320303180802022eea1c01b27c73222c0208025b34d00204358f1a1f0110050130861b02b357090107071805340f0c0120010308020e030101e2349e361c0d05013585060199030320010308040c03010818020232b601f00f0504012607031b03d1190303101002021001030808080301200103100206030120010310040202020204030130891b5101f94050200503490a0033d2010233a701022f33a5018003012e32f306122a6f0601050304030e1f030e40090132f91b213f30480600,389)) else (if page<34 then (0x2b5010a01b20d0f17180703020d090201f00e0105410239070101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e030120010310010304087803012001031001030440020208384003012e52020201ad4f032e04010c042003011001030408180301600103101002021c0410030120010304020e030120010304080803012d31cd01e010143c1d200802600103041c020210100202700103100103040c040301200103100202020180600304180a0701024d0a00181b02d101ae040133fa010233d101022d33cf018003012d31cf01e0100c06060301e0100c03030678070101e00b060b0309294f08012d31cf01db150c061d1c0802120f0c032d0304084509012d31cf4001a01c0606181c440a0101e0100c03033e060231fa0201de10021606030201de10020d050401e0100c0309050301e0100f030501e01c020601f00c03030638060201e7090c03041c21070202af0c0a0c03091f1940090101e0100f09393f06010f0c031d100f05053b0901181b03d12e040101f00c0309184c0600,410) else (if page<35 then (0x30b71b02d12e5b050230b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133f83e2f0302602002021001031b03d109101005010180010320020e0301181b03d11d0402018001032004020202020c030101800103200802020206020204040851040001f00f03020418060130f0018048180718030e08010180601f0302040850080003af0102101002021e01030e020180030120010310047c0301200103100103020878030120010310010302404003010e022003011001030208180301600103101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e01050478070101e0100e01053c060201e0100e0109050301e0100f030501e01e020601f00e01050438060201ed0a0805043503404e0900,335) else (0x1e020803010401011e0102338701f80a023c570603180802020602570300349c01022d33f302022d33f101800301018933e1731d040101e233eb69030201e233e638030301e2348618361c050101e333cf0180060814060101f806011110050132f37c150a0b050135b20e573204040e572108040203070103560b0035cd0186020101800101080102042002011e01011010020135aa0838560a0c06011801021c04080301060101018219d60209018219d52002085806021e09021c01021808020204010233c80187020d0f0304070102550200349e01022d33f502022d33f301800301180708042907030e34090118070804111f030f3309012d33e808612405017804030b0103120701039c0105039801050394010503910105038d01050388040311100501359c01022d34f102023481019d02023499018502022f33ce180801830502349e01042f33f302042f33f1027e040201e134e40f03025b34ef02035b34ed020331d902e015027a0503358f3902035d33e70180030434c44d330604025407000180510200,394))))))) else (if page<54 then (if page<45 then (if page<40 then (if page<38 then (if page<37 then (0x2d34ee02012f8503f00201018001012f33f1027904012eef039060030130a302da40084e05012f33ce20403e05017c04020202022003011801011c01021e020403011e01021c04020202025b0300022d5a34c704022d349d02022d349b02022d34990180030135ee5639030101d001fc020401807c0201210501358f201903012f35831e62110d06012f35831e621205022e35a2670d0c05012f349502042f3493067a040234f0066713065a06000180010108021e03010804020202021c030108100202020e0202040c1003016020020234817a02032f34b41a0303081808030101800103200206030101800103200402020202045904002d2ec5018003012f8602b277103905012e2360030201f807030e040233d701800806571f020802100a012f2ec1047c04050135ec1c3c030435ec2335023705022e2360030335ec5802290e025807000180010106022003011c01d201f906051d06011c0101080103021010030134ad01807e06010b0d070201f8071101060a06011808570300,382) else (0x5b33e70202338f01025b30fc02eb030234af01035d33d4130180040101e01f030204087007015b33ed01030d69060101e01f03020438060201e01f0206030105080b03020c080301e01f0306040401e01f05030501ff030204083006021404060b070809184009010191019c0c130903080c051f3d0b0101e01f06030835060201e01f03060833060301e00f1009010832023b090134c201035d33e74d33040101e01f0903082d0f31080101a91f060b141c03112c090146019a1f07020902131a05112a0c01030905030403261808021b6b1801ce12070302130326070c0305050731061128070134c20103090a5a2604011b6b01e01f05043813131a0a0130fc02d30e0a6818060134c201035d33e76d030234c45a1313040132eb0e3249040301ff0302040810060134c45a1b0b0401018b349e0f0829490602060a600b000180010102041c0301040418030102100202040c0202080810030160200202021e025f040001fe010504081006010201fd050705020529023e025e0c000180010104021e030104080202020618030104100202020e0202080810030160200202041c0403011c03eb0202018001032002025d040032e102c9087f061806011257130d17050135af7c06030301fc03030e10050135af7c150f5c0500,475)) else (if page<39 then (0x40402010201015b32b301f0153b37100301650a005935c102011734c102022d34bf02022d34bd02022d34bb018003012d34b640310a0e0601029230bc02c7053b16230c080103860d01020b0501339e427d0604012d35bd02022d35bb02022d35b9020233840185020201b234bb04018004022f34bd02042f34bb027e04022f34b0084043050231d90180120302028f348502032f34b90140310e060303a6010403a20104039f0104039b010403970104039301042f34b9780304080402720804026408000386010202ea0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c02020808700301023e0202043c02020838020210304003012f34a307050a09041f020418010c0d0201be25041803050420031f0204063207012a01b607090f05061f090f260b0102021c0301020602020404180301020e0202040c02020808100301048931e1043d0403028e33ac04402d150a6108001c03ea020134c001022d349702022d349502025b33e90180600400,389) else (0x5d34b701202039060234b30678030334b108012057050334a9080672040434b1080171040402b301041c361b0602066a0a000180010108020e03010804020202020c030101b533800204020216050f020a020c07060209160913012d35aa02032f34bd026b040308080803011002060301100402020202046904006f2ee50202592ee30180680400018635be0201018735bc020101b733d4018c03010180010106021003010c01015b33d90180030234a9080672080906010801020e020803010401010e010208080202060202015a2f01f72ee901ef01842b25111a080901670e005935bb02012d01b634e103015e01f632eb030101e333d4018d030134d701022d34bf02022d34bd02022d34bb02022d34b9018003015b34b207012063060134ab060c026c12060134ab0e6f060f05015b2d32ab01ff101117094704070b0103ac31d90e720e05022f35aa020434b971040b040234a9080672060206046609000180010108010245339501fc06021c2040070902041002010e0101048931c5080854080c07010801020c040803010601016f19e802077119e7086806020e07020c0102080804650400,426))) else (if page<42 then (if page<41 then (0x2983f0402142404081e09012f358301800302358501042f3583067a04022d34ba40310402338101fc0608064f210406720a000180010102020c0301020602020404020235b07a06020871060034e301022d34e102022d34df02025b34b302025b34b1018003015b34b9014039050132eb0e12204908060101b732eb404906027007000180010102040c0301040408030101e32d33ba02402e0602020e026f04000180010104020e030104080202020608030101e32d31ff01bb41030a220802040c0403011002026d04003481010133d30101019d32e6020132d001012f34b0018803010180010133d010205e04017132a30241040132ff10083e040104025128040133e320020133dc0c1b030110010108010104b431f014070401040101026b02005935b7020134e901022d34e702022d34e502022d34e30180030134aa070801403f060134ab010402d231d90e720e05017134ad0878040234ab0e72030334b10107018934af080140310608080134e101042f34df02042f34dd02045b34af067a066a0600,391) else (0x384010202ec010202cf010202020180030102206003010240400301018119d60205018319d504027c0406017c01030202027b040001fc020121600501181b02ff52040101fc020141040201fc03020401fe012120407a06000180010133f501c03e1213120807010202047904001735990202358701022d35850202018934a9020233d101800201338701f80d124821060134ff0d12291807050d0f780a000180010132c401b11e01c017181011010e0a020206027704000180010134fe023e030234fe10304c04012f3583067508050104020603015b2d31f702c331251a0702040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135d9010135ad010134ff01015b34d6020101e301025b01022d01020234d402010180010103dd2ed8039146040135bd0102358f01025d34b420030108010104010102730200018735b10201018735af020101e134d7020101e134d50201358d01022d358b02022d358902024334db0180720400,378)) else (if page<43 then (0x11e19071305045602eb0e0109100604029f1e170b180601020708060b0205170303010d040101870900359a010103ac318b65030101e0100807040201e0100e030301f008060141050101c0300807040201c0300e030301c038020401f0080601210501038215020101c0201807040201c0201e030301c038020401e018060111050133da01023f050507100109040c09011c110803062d34da110107070907041e190703060e010b080102f9080703020c08070202df0108029e41100e01050406080202bb2019080706030a080101c020100f040201c0201e030301c030020401e0100e0109050131be0102039f0103039b01030397010303930103038f0103038b0804030101c020100f040201c02018030301c030020401e01008070301860600018001810200308101800180030001807f020035ad01022d35ab01807e04000180010101fc0201413b027d070035af01022d35ad018003012d33ad01fc0c092f060233af01fc0d1720050233af01fc0d261140060101fc03090f092f31070133af01fc0d12251f210701338702a40d261f131f070109090d031f1f031e080133af70018c0d0210252f110901029c0312131c041f0704338f029c0d262d07030e0c090135ab0d12251c0303140a090135ab0104453593027e027c0600,479) else (if page<44 then (0x300103101002020801023e01031e01030e020803010191010b018d01a63003070907030c03070b0101c0201003041c140c0309040f0703028908300708050507010401013e0102221ab60203221ab50203202002021e0102300103101002020e01022d1ac602042f1ac5040c040238010318010308080202060202012d2f2d31ff01e010060501b70a030b02080741080201e10f08072005037501a8070708021007050106120f28050402bd10080719050401910e0121160a06042d32fb01c030080706032601ca0f071008071b05210a0208020e0208071907031e0a0201c0310e051c05022202af11010f3f06035b32af01b7072317060402c9310e030502ed010707090706030703021a040803020c0e021e1a070502d7021e0218050211080201e11707050c050201e010090638050330a201b101dc1d04042f8501bb019f2404062f8501bb01c0031d050502bc09100f1910060433ab04060e040519010809100f03070d080304190709070401cb2612060105020a060f0a03028809100f191306041103110408070306030c0a03018d0401a229040d1004080402ca3f0703071001030b0903308d02d70a201005050a01b60a20030d050a080302e120070907080907020f0504010f08071b08080806080d0212200601060b060101870900,482) else (0x3e01030e010306022003012d32f901df1904042d34ad0806011e110807031f0b0101c0300807051d060102ba1509011127060201b001c3320304010c12200a18060201c0350901050c0718080101c007191e010513070101f0010707050b060209130903110c18070301c00f121704033394170205030707090709025c01c2271a06011701060902041724030112060130010220200202100102380103180802023e01031e0103060210030101b7182903060711010f1a0601051c090201b001c33c03044902b304022d0e060301b001c03f0509050301f9070f02101a06010707130b02029e152c06010e040f0802010c15270e0a0907020609060b1e0106030f090101b201bf1029040401c020020507050a2111180705080202a937040c0c0703020d09010c01011b01830401ca22040807040401ec0405030338070232c503020c102f060301c0013703042eea1b01bb0196193106042fd81b4f01fc01020903090c200c07180e0202ac03300f0915060202bc09100f191006036001900f091820030d08030f05041f1907090f080201c31a0a17040409012b060107070405010e0b02043401ac0c0404071910030c0b022d02dc0703170505038907030707030601030b0a020c0804030c0a1507030a01b60d040f0a10050a0902510291100f30050302ca4603071103030808020f300302041801050409031a1e010501030507022d01e332be070718022f17010a0b0138010220200202180801870300,544))))) else (if page<49 then (if page<47 then (if page<46 then (0x5001a807111028060307140d20080721070101a708120807031f1f080101c0380204060b10030503110d280404061b0f19040407060b300805042d34a107111020010707031e0b0101c030080705050201c0300f030401f0080703021c06013209080304030a0410090131df0907090f032d070301a201b20e310e030d070301c038020407061b20180504029c3f030e1007060301d72404030302e9411f0301030e070101c020180705050201c0201f030401e0180703020c060101b102020c0c0336070201e01807060b0501019101ac142803050f070201e71803022b0806022c0408030409030306030a0231dc0a320809030b0602090a0101c0010601020b01091820070501c31d100f040302ec01070291040c040b050301d6070d130a150a0306090101c020100f05050201c0201f030401c030020501e0100f030204060101a701073011031c070201e0010f0f05140717080201880b00018419d40201018419d3020110100202180103080802021e01032419d202052419d1041c04030e0103060240030101e0100807053d060102aa110601210f30070101cf10190601052b070102af05090121172807012d32fb01df030501c31c11080722060120010201e0100f051d05023010020238010308080202221ab60203221ab5022001870500,484) else (0x7062a110807031c080101b001c0201e0111060101051923040c020c0105040c0c0102bd011e1904040289180705140717070202c91f19070314060202c93008070512060201e92018030407060201e9201807050208070102b32907092007060102ca0711101703011d01090a032d02df041a01030608080202b329030d11010207050304018a0c0010100202180103080840030108023e03012001031001030804020202023c030120200202380820030140010308021e03014001030804020202021c03011030020220100202380810030140020e03014004020202020c030108380202202002022001030818020230010310100202300103100808030101c02010080705014001032001031002060301400103200402020202040189040002b00f0504010f080741090102b201060401d10b100f05030198070812040501e0100807040301e70c0804040301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e30070131f002be18020807110703061b0f030e0f060202a507111028072101880800,412)) else (if page<48 then (0x20200202201c020230100202300103100103040c04030101a11f3c030201c0201c030201c030020301e010020301e7090c030401400103200103100202030102bf040913040d1205050301018d0c0001e0100c03030638070102a50705071d100c0321090102c5010602c0010602bd010602b8010602b5010602b0300c030918060101c007191c0311060101c0201c03040d2c040807030603030e0a0101c020020501c11f1c0309050201c0201f030401c03c020501e01c03030608060101c020010f010e05070101c007190718050301c020100f0302018c070033e10101019d32c6020160010140010130010124010122010101bd03271814050101bb05201f12050110010101e01e01090b050101c0201f0909050108010101c020100f06050104010102018b020002bb072907092706012d01f00f09011703130a260a0102b329040f24050102ba2902080b050202c7010502c2010502bf010502ba010502b7010502b3300c0222050102bb010602ac0730030402ba29070908050201e130be02e81108071f018a0800,396) else (0x2043c0301200838030140010210010202200201081802011030020220200202201010030140010320010302040c0301200802020404080301023e020220200202201e020230010310100202300103100e02030101c020100e01018f060001b001e01e030501e0100e01050438070102b20e33030502c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060101c0201e030401bd0a160a170109070201c0201f030401c03e020501e01e0105040806010183019f0d1e161e01090404018e0b00101002021c01030c0440030120010310023e03012001031001030408020202063803014001021001020420020101c00b10081c05010818020110300202201002023c0410030101c020100f040140010320010302b13c060510050304020e0301400802020206080301043c04018d0400,325))) else (if page<51 then (if page<50 then (0x1ff060a203005012020020232fd0103301020030101f0030c091b1d1f070140010310021e03014001031004020201f0030c091f19031c08014001031008020202060202040418030102b10d020820191707012e31c1400302103002022f85038a02032020020220010310101003010f05040720030204180f0a0140010320020e030123060a060a01de0d0406110713061a0d0f01400103200402021c0308042905031c030809081c030c080132af010340010320080202020602020404020202ed030309010303070201c02019060208060101cf2d030a040231e601043c10050301ef010531e60111210e0907060201910a0001e0100f03023c060101e0100f0306050201e0100f05040301e01f020501f00f030204380601021e01d0021204021503020418021e0e0101c0300f03021c060101c0300f0306050201c0300f05040301c03f020501f00f0302041806012c02be32f91b3711060101c0201f03020c060101c0201f09040201c03f020501e01f0302040806011c0103071101020408031c0407110303010306090102d820020501a018281008070603019009001e01030e0240030120010310043c018f0400,434) else (0x1e301025b34b402012d029133d9030160010133df57020148010144010142010133ce0f01203605010c090304140c2e070101fe014127040101fe020c0903071d070401fe020c0903150f0306090202b80429030302a1031809200425070120010102c72d0f1b0401040e430302029030e03b0f02b301201110090202aa102807090615070101b70641011105027301c00c32010b0613080103040e4711050102b10c0b2b02130907020106050e2802050f04040d0b0101051009200302040c0d0a0202b3290304091106030106050c02062202050f08010c0d0108010101c01b2403022f8624421e019f1011210e100a02019f184103034001a01828040401c020020401b718111807060601040101221a02010306120703030a0102019302002d31b7020102be010502bb010502b6010502b3010502af010502ab18040242050102b7071801103706012d32fa01a907070a0e0220260a012e308d02c91f19050330bb02c91f12070717070102a20d130b350d0601232001de01051a06040216200c0c0102af1801103007019207002f856b01e00f1005044708011b02cc020c200502101040030120010310023e03012001031004020202023c0301200103100802020206020204043801910400,463)) else (if page<52 then (0x180602030101a33d020401c0201806010197060002ba010602b7010602b2010602af010602aa010602a71806011130060101050418060111082809014201b607031e1a060111090201c0380601050c06020807080105260601050903100c0102b3042806010e03010f090102a705090107060201112008080c0101050c0d23050501c0201e010504060102cb2817030618030703221a02010306120102040301960c0060010108010204400201103002012801012401011e01011001013801023c0408030140010304020603013c0102380802020404020102c841020302dd010402d9010402d4010402d1010402cd010402c83804030202c83306030305014001030802020301524201bd030e3111100101950a0002bc010602b9010602b4010602b1010602ad010602a81804031130060102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e10060101c020020501cf111c030306060101c02018070302019407000236950201358d01015b34b601930300,383) else (if page<53 then (0x2aa010602a7010602a31c0201113006010207083003050302b7010602b2010602ae010602aa010602a7010602a33c0205029e241d020109180701221d030608110203019a0900180840030120010308023e030120010308043c03013499010320010308100202020e0202040c020234c601050b30050140010208200201021e02011010020131ef40020208380202202002022018020233ab101008040140010320020603014001032004040199040001e0180703023c060101e0180711040201e01f020501f80703020c30060102b93807030e10060101c0201f030204019807002001020801020240020110300201380820030140010308041c030140010308100202040c1003012020020233b50103200103081802023e02080301400103200103020404030120200202201e02023808020238060201970400,315) else (0x1e01e01050c050201e01e0109040301e01f020501fe0105040830060101e31c0504080f21070101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440030120010304023e0301200103040838030120010304100202020e020208083003014001020420020103901e020110100201202004030103ac0102200202019d040001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a8010602a53c03030e100601712eae03ad02019c050020010201fc03111104020401020240020110010202af1c020930050101fe01180c1d230601400102040102022002010818020101b90719071906060120200202201c02023e01031e0204030101b001c01b21040201b001c0201c03050120200202201e020201fc030a5204033c01031c0402023c01031c0103020202030101c0201c0201019b060003b1010102b6010602b3010602ae1c02011130019a0700,361)))))) else (if page<63 then (if page<58 then (if page<56 then (if page<55 then (0x8020201a5040002bc010602b8010602b5010602b1010602ad010602a80804032120060102cc010602bc0c041904060e070102b00c030504030c10190c0a0101c0300807030201a4070002be32f952030120023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c020208083003012f8502ea0203202020030140021e03014004020202021c030140100202020e0202040c020208081001a1040001e01f03020408300701018b01c31c2003060602018b01c03f0302040602018b01c03f060318060101c0011f1f05050401c03f02060703021c04070411101703020408100901040708012805072d34a604211703020408070901a00c001e0240030120010302043c0301200103020838030120010302100202040c0202080830030101e01108060504290701202002023e022003010390010202041c0301400103020818030140010302100202080810030133ab02130d040120200202021e02019f040001e01e01050438019e0700,377) else (0x7f19d1020340010310040401a9040001f0080703023c060101f00807031e050201f0080705040301f00f020501f80703021c20060101c0300f03020401a807001001020801020240020120200201380810030140010308040c0301400102100102300802020208020130100202300e02023801030808020231990103380103080602030101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a609050a1e0320070102ba0e0118061a09070102a3030e102005040711101b050807070201c0300803040301a607005001010801020440020101fb0411071824060120010201f00c032004011801011401010e010102b00d23100c0501400102380102040802010c1ad802020c1ad702023c0102380802020404020102cd010402c8010402c5010402c1010402bd010402b8380403040140020201a50400,329)) else (if page<57 then (0x3c010237199202053919910208360502301002020c0402010201ad020001f00c030938050101fc03090731050101f00c020401f9030321040201f00f020401fc03091820050102a1030a0334100601339001026f32a3020202d90804020e02260702019d32970c0201ac05002d34aa02032d34a81003022d34b00203080802025b34aa0f03035b34b2020402ab01070140050110010308023e03014519d202034719d1020310010308043c03012d2f2d31cf01f80706032d32ab01f8010621060201ff03020c102f06012d34ba02032d34b802031001030801032f34b1020502b70801200402021e0202041c020201ff03020c07182007010c03050403150c031809012e30c1028a02091f0f11080133b30102400102081002012d32ab01f8030421200f0801020e02016f31e04003020838020232fd01036f329002033010020233ab0709030230080803010c03050718041907080101f00f0302073606027d19d202037f19d10203400103100206030101f00f0302053a06027d19d2040401a90500,387) else (0x4004020202020c030102060801b1040001f00f030204050201f00f060338050101f1060805040137070101f00f03021c050201f00f061b040201f00f0306040301f00f05030401ff03020404035b32b301f001020c060502a901020b01070218080201f00f0505172006010c060a1103050201ff05040118021d070101f00f0302071c060201f00f0a1701061901b00800441a940202441a9302020e024003013c01011001030208380301100103022002020818200301300102551a820204571a814003033e021003010c01014001030208020201fe0105010833070808013e0102301002020e0201af030001f00e010938050101f00e0121040201f00f020401fe010918200501019d3290040f04016f32c30c030101c03e0105040801ae07006f32d202016f32d002010c044003013e010101f00e0109390501100103040838030101fc030903152f06015001fc03212d050101f00f03061823060110010304200202081820030101f00e011e04014001023001020410020101fc030315290f06010e01ad0200,392))) else (if page<60 then (if page<59 then (0x40201bb0300018501fc03030301fc0201212005014e0201fa0201040d2b050201ba0b003c0101020e300301021e02021010200301380802010401b9020001f80703020c30060101f80703021c050201f807061b04022d2f2d31cf01f80711070301f80705030401ff03020c1020060101f80711070c1d060101f80703022b050201f807050f041811070101fb04031e170901b80700060240030101f80304030e3106010801030210300301080103022002021010200301083802023e0208030101fe0105011b20060202040b10061a060201fe01051c07190707014001030204040301400102080202012d32ab01f807111020070201ff11030e0e110101b7080003b1010101f806011130050101f8060121040201f807020401fe0111102001b606004201014001010a01014001020408020106010138080202040401b3030010023e03011004020202023c03011008020202060202040438030110200202021e0202041c0202081820030132cd0103103010030140020e01b10400,381) else (0x1e0100807030201c4070002023c0301020602020404380301020e0202040c0202080830030101fc03040e2a0501021e0202041c020208180202101020030101f50a11050b15060101dd041e0504080d01c10800038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c0202081802021010200301023e0201bf040001fe0105040830060101fe01050418050201fe010c15040201fe01050c040301fe0109030401ff05040810200601010501030e0a061a080101fe011414040201fe010504150a1901be080004023e0301380101020e300301021e2003013c04020140020201bd040001fc0303060830060101fc03030e0729060101fc03030618050201fc0309030401ff0306081020060101fc0303190c19060101fc03090310141101bc08002f850102432eac03900301020240030130010102f001020401030220020201fc03110b0620060102f520080e04013c01023e020401bb0400,402)) else (if page<61 then (0x1b02d119030310100202100103080808030120010310020603012001031004020202020401c9040001f0080703021c060101d00d0502080514070101e0180703020c060101e0100f03020401c807001001020801020220020101ed120603071806012001020801020210020110100202100802021e01030e02080301200103100404030110100202100e020218010308080202180103080103020602030101e01008060101c706001001020801020420020120010208010204100201181b02d129040201d31008080c050110100202100802021c01030c0408030101e00711030201e01008070401200103100206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c504007e01e0100c03030601c40800,309) else (if page<62 then (0x208180301101002021e0210030120010302040c03012001030208080301021e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c04200301100103040818030101fc03030e0b140601101002021c0410030120010304020e03012001030408080301041c020210100202100103040c04030101f00f05040118060220010310020201cd0400181b02d12e040101f00c030918050102a4030a070c14060101e01c0303060801cc0700200101200102040102021002011010040301101002021c0402020c0103020202030101f00e0101cb04002d34aa02032d34a61003022d34b20203080802022f34aa0708040302ab01070120050110010308021e030110010308041c03012d33ce20030210100202180810030120010308020e030120010308040c030102ec0920030208180801c90400,325) else (0x8021e03010804020202021c030108100202020e0202040c100301081808030120020603012004020202020403015b33ce18070101d9060001f807030e1001d8060006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d7030001f80601111001d60600080102042002011e0101101002011801021c040803010601011c010218080202040402010201d5020002b4010502b0010502ac010502a9010502a5010502a00403111005012d33f302022d33f102025b33ef02035b33ed040201d405000390010210021e03011004020202021c030110080202020602020404180301101010030103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f030204050201f00f06031801d006000e0220030110081801cf0400,317))))) else (if page<68 then (if page<65 then (if page<64 then (0x801020e020803010401010e010208080202060201e703005b34b6040301e605005934c00201080102041002010e01010801020c040803010601010c010208080202040402010201e50200018933d40f03012d34bd02022d34bb02022d34b902025b34b902032f34b1020402be010402ba010402b7010402b3010402af010402ab08040201e4050002021c0301020602020404180301020e0202040c020208081001e104001c02ea020101ff030204081001e0070002041c030102080202040418030102100202040c02020808100301021e0201df040001fe010504081001de070004021e030104080202020618030104100202020e100301041c04030120020201dd040001fc03030e1001dc060001e101022d33ec02012f8502f0020102022003011801011c01021e020403011e01021c040202020201db0300,315) else (0x28c01010284010101ff010101fc010101f7028d020002900101028801010284010101ff010101fb0289020002020201fb040002020401f90400020404030102060201f7040004020603010404020108020201f5040034db010134ad010133ff01015b33d602015b01022d2e02022d33d402010801010401010201f3020002020c03010206020204040801f1040002040c0301020802020404080301121ac60203121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed040034ba01013381010132d3010132960101019d31e6020131d001011001010801010401010201eb02002c5834e90301018734b902015b34b00901ea040008020e03010804020202020c0301080808030110020603011004020202020403015b34aa08030302a40701070101e9060006021003010c01e70200,315)) else (if page<66 then (0x1f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101f1010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200,276) else (if page<67 then (0x1c9010101c6010101c2010101bd010101b9010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d0010101cc010101c8010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001da010101d5010101d1010101cd010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae02a90200,278) else (0x1940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a9010101a5010101a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101b1010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d10200358802cf0200,280)))) else (if page<70 then (if page<69 then (0x1940101018f0101018c010101870101018303990200019a010101910101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c01010197010101940101018f038d020001a8010101a4010101a00101019c0101019701010193038902000197010101930101018f0101018b01010187010101830381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b0101019702f90200,278) else (0x6001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501016101015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b0200019803990200,244)) else (if page<71 then (0x3303e902004f01014c01014701014301013f01013b03e102005101014e01014901014501014101013e03df02005301015001014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015301014f01014b03d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015e01015901015601015203cb02006701016401016001015c01015701015303c902006901016601016201015e01015901015603c702006b01016801016403c50200,216) else (if page<72 then (0x2b32f902002b32f702002b2ff10200152df702001804e702003504ca02002f01012701012301011f01011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501013101012e03ef02004301013f01013c01013701013401012f03ed02004701014301014001013c01013703e90200,224) else (0x2b37ab02002b36ff02002b36fd02001536fb02002b36d302002b36d102002b36cf02001536bd02002b36a502005901012b01010236a302002b36a10200369e01002b35f902002b35f702002b35f502005f35f202005901012b35c902005901012b01015c0235c703002b359d02002b359b020002bb01012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd020033eb0100019b01012b33d1020001b301014301011533bb02001533a502002d33a30200,192)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank9152 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank9152).symm
def seedValue (i : Nat) : Nat := bankIn (if i<4650 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<4650, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank9152) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨4650,0x6eaf6a1b2312504041d407603901a807e037,18,0x52e86ed151c27f85048efe1df61358287073e0e06197c778910324522a4835d878b⟩,
⟨4651,0x78039416e0a804981e407e037,53,0x4a81da63278547092207962974487836e0dda27804b609fe0ebc3a703b2050e0ea61c0c778920020b2440c4d109cc141c0e943601229095a12dc3c585af24541af45068a431978292c90f0cbf197c484490685b10b36172c907921219763fc86a18ca3⟩,
⟨4652,0x4001fe0fd078839417c0b8052028013e093,18,0x6528ec81b363b448bc11ee198c331c6658ff31fee3b4c64d0cb01de2350c6518ff2⟩,
⟨4653,0x358f9d0110036016e0a004981e407e037,24,0x6dc0f2c4b60c9e0d7e44f08a70e9c0a1c1d4c381878b1de2350c6519200243c32f882c9103245232fc1d286bd⟩,
⟨1879,0x7c039416e0a8049818007e037,55,0x46e44ba914d1e7c365835f875712441ba840188260e022974547122c245648a85068a43197812b425b8a920d761b002d787620ec83a708819229197e1d4c35e87030f163bc46a18ca314122688525921e197c484490689cc141c166c90785b10b96484865d8ff2⟩,
⟨1879,0x3e01ca0b7054024c07e037,75,0x39bc7358a270f6447505e58739095044f889d8932193c24bc1e5891906dc26803ab8803104c1c044910a5d0dd42a38916122b141232e85e88e9c0ec814383a9873e0e063bc43b1120020b2440c88809a21398283837283a50d8048a454906bb095a12dc3c585af24541af45068a431978292c90f0cbf197c484490685b10b36172c907921219763fc86a18ca3⟩,
⟨4651,0x7e41fe0f905f02e816e0af050027c138093,12,0x187432ac5da117023ba47885e88c9c1d383bc46a18ca3⟩,
⟨1728,0x1ca0b7054024c07e037,69,0x9821a6619100ff06151278200c4fd892c13f224887570eb51d6848ac2d48a8e1d7e35b07698eab0ec03fd85380757245418642ba04ad15241b0035e8630096e1ae035d8cb819723a703b2050e0e06197c3c58ef11a86328c10892000b5e416487b1229197e28345218a4b243c32f8908920d0b6232f02cd85cb241e484865d8ff2⟩,
⟨1879,0x3e41ca0d905b82a012603f,43,0x35b066304760d340d7025681fa03fa0f2c4018d331e8c248864d0cb01d383fb83b2050e0e061e2c7788762042248002d7920f242432ec7f91059245232fc908920d0b62172c7ed86b30d80350c6518ff6⟩,
⟨1888,0x3e41ca0b7054027c12603f,31,0x3a6c7f811dd0ebc1a6874e0fee0ec828345218a4b243c32f8908920d0b6232f02cd85cb241e484865d8ff21dea3bc47ed86b30d80350c6518757⟩,
⟨1879,0x1f20e505b82a012603f,33,0x11dd22d63ad03530eab152412f825687600eae3bd47fb0c9c19601e2c74e0ef10ec816bc907921219763fc865f9211241a16c42e58fdb0d661b006a18ca3⟩,
⟨1888,0x6eaf6479a210e03941b00b8052028012608003c81c80c2038,16,0x198c3fdc76986ea080a0f2c64f113b193432c03c58ef11a86328c7f909cc⟩,
⟨4654,0x10007a02f81780b80580290140093,8,0x22f0366c6638c9a19603bc46a18ca3⟩,
⟨4655,0xd4d87f83f40ff07e03e01dc0e507082e812607903b019c0c203f,38,0x3ee0887106e1fc44ef8f7d125e1b983808edd122e22b448c8a5d196a1ba85470cba139832ec7f907640ea61cf8381878b1496487865f10c0220648a465f92111dee3bc46a18ca3⟩,
⟨4655,0x6a6c3fc1fa07f83e01dc0e507082e81700b0052028012607903b019c0c203f,9,0x122e1fee3b4c9178ef71de2350c6518764⟩,
⟨4655,0x43a0e505b82a012603f,48,0x1f5048bc6f60def14cc398035106a60d3847bc8f191d722d632e464e0cb01d383bc47f707640ec42688525921e139828384c20fdb1a86328c3b086b30d8048a465f85af14121d5c2cd920f242432ec65f1211241a16c42e58ff2⟩,
⟨1483,0xe505b82a012603f,40,0x198c3fdc76986ea12441d809178a090eae1d844c206b30d80292c914921e197e32f89089200241a16bc2cd85b10b9632686580e9c1398483c9090cbb1fe41d4c381878b1de2350c6518762⟩,
⟨1728,0x4380fd07282e0148093,8,0x198c3fdc7698c9a19603bc46a18ca3⟩,
⟨1879,0x6f5f6fdb2312507001fe0ea07082f81780b8054828010007903a01c80d40670308164070030,13,0x9e40ca21bb44ff0e0a1b363bdc456878b1de243d88818a0d⟩,
⟨1879,0x6eaf6fdb2312507001fe0ea05e02e01520a003c81d00e406a03381840b203f,18,0x70509fe1b361bb4915075b0d663f6c3ab87640ea61c0c32f878b1de2440c9148a0d⟩,
⟨4655,0x1babdbf6c8f591a9b13387c02000ff074039416008003c81d00e406a03081780b804101f80f0070020,12,0xe7623004ff04fb0dda26803ad90dd220648a45068ff2⟩,
⟨1558,0x1babd91ea6c4380e807282f01700a904981f40f207203501840b203f,49,0x4b4095617801e586161a4436083b08fdb245e1eb03d80757152424d439087370e721ce8499092f1232484465d1204241e484865d850e0ea61cf8381878b1de2350c651917723a2444090f0a5d148632f04d109cc201a48a47f90405⟩,
⟨1558,0x1babd9188701ca0bc05c02a414809303c81c80c203f,28,0xc860f2c3b01200240c483430b04050cbe42689148a8e0f42248837509cc0d803fc838187531de21e2c6a18ca31fe2331864d0cb0⟩,
⟨1879,0x6a681e20ea06c0344152089030012008201e,8,0x7960f4c9000ba21e7c4818402920d⟩,
⟨1558,0xdd5ec8c4380e505e02e01520a404981e40e403f,54,0x54b8f3e1a4425b0908875717322dd86cd8e761c1427f841306ed0e0248a825b875b0d66261030b0ff11fe8331858c8c9a19601d9088f115f22ee4744881921e14ba2a384d1100d245228345218cbc0f42248837509cc0d803fc838187531de21e2c6a18ca3⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨1879,0x2670d405e01d40d805e82dc1520a404981e40e803f,30,0x908920d245a1c6c5e2862c1caa37946da89f90e0218c035c075b0d662f4474e120f242432ec3a987031c843afc3d707b21de21e2c6a18ca3⟩,
⟨1558,0x1babd9188701ca0b704981e40e403f,36,0x1b6a385c6f288031caa48189000760103826103ab87b20f5c185849106ea1398483c9090cbb1fe41d4c381878b0b96457c881922914ba2a3836007621d383bc46a18ca3⟩,
⟨4653,0x6601b00c905c02a4132093,4,0x17442da864d0c9c⟩,
⟨1558,0xdd5ec8c4380e505b824c0f203f,38,0x25684b70ebe1acc4af8984080a0f2c9169200240c2014906881f1244484438086fd1496292430b0a5d16321d4c381878b0b9644ec8819229151c1b003b10e9c1de2350c651921e⟩,
⟨1558,0xdd5ec8c4380f807282dc12603f,7,0x284c51e8a090c2c488065e0ff2⟩,
⟨4656,0xd91024c0c003f,15,0x12b425b875f0d6625944c20b190f163bc46a18ca3240c48349088cbe⟩,
⟨4657,0x6b1833817c07c03a814009804981f40e806102e016407e02d,19,0x331042a8d6c0c1e13c439c873a193414383a9873e0f163bc46a18ca3240048189069211⟩,
⟨4658,0x37afac613388701f00ea07402e01520a404c024c0fa07203081700b203f,29,0xb760f6407e4663019014c60da891883870bda0ea03598c9a19601438381878b1de2350c651914722be416488803cb240048189069211⟩,
⟨4657,0x37afb2210e03e01ca0d806482e01520a404981f40b203f,41,0x42d066e11d86b60cc614c60da891885e1096812e8256875f0ec23f6c919093208040f2c9168e17193432c07f9050e0e7c1e2c7788d43194644ec8a39066222029309001206241a484465f1230⟩,
⟨4658,0x19d00cc05001b00b804c824c0c203f,9,0x643193c1d4c381865f0f163bc46a18ca3⟩,
⟨903,0xdebe74014209804981c80c203f,4,0x70e0ea03598761⟩,
⟨4657,0x1bd7d9108701f00e506c02e01520a404981f40b203f,13,0x80507e848c41e592322460426889d9200240c48349088cbe⟩,
⟨4659,0x37afb2213387703380fc04c024c0b003f,25,0xf5d198833146b6047608fa26803598cb81974326828707030f163bc46a18ca324000e1c9181206241a484465f0a4c⟩,
⟨4657,0xdebec884380f807283601700a9052024c0fa03f,42,0x2808a02aa0b442d40b761c2e07e4402817603fa12b43af8fdb246648c41e592320a1c1c0c32f878b1de2350c65185dc2276451c8af91ad0d80413082c909a043a47f89001206241a484465f1230⟩,
⟨4658,0x6f5f4d821c07c03941b20b8054829013009303e81c80c203f,41,0x24e045a0d7023b02d1198a16a03d90b7603f217840bb04b4097412b470b875f13320e1c1e58d191a3632e065c8c9a0a1c1e2c7788d43194617708a3915f234e4164833021d23fc48009030922⟩,
⟨1558,0x6eac4380f807282dc12603f,49,0x6e000a17840a504b4097406180bf030a095a201416881f90ebe327462c8b67193e190c9191231246047f8900021d240c48349088a4c197c1858547109a209848a428707530e06197c3c585cb2276469c36007621d383bc46a18ca3⟩,
⟨4657,0xd4d08702f0148080036417c0b0054828013209304001e40ce061,21,0x1c90fe62098410830a100a0b445d181f918b22db864e0ef11a86328c89d91fe240048189068922⟩,
⟨4657,0x1bd7d4d08701f00e506c82f81700a9052024c1000790338184070020,30,0x5bb01f91c2e069068c92310f641eb83dc0cc614c60da837b91032158416465c0cb9193432c03c58ef11a86328c8af91a7240048189068922⟩,
⟨4658,0x1a6c0ec06a033811c08c03e01ca0d905c02a414809804981f40c203f,36,0x49c08b41ae047605a233142d407b216ec07e42f08176096812e82568e170ebe26644c903cb1a32346c65c0cb9193414383c58ef11a86328c2ee021d23fc48009030922⟩,
⟨4657,0x375421c07c03941b20b8054829012603f,67,0x1403c814a038e06180bf030a095a201416881f90ebe327462c8b67193e190c919109920ae412485490612204440488010fe0dee2980546923112441d9028707530e06197c3c58ef11a86328c89d914722be469c3600cc214d448c010e8a0f136428305210a4c201832f07f90a20198227308ff1200240c48349088cbf⟩,
⟨4658,0x67403300d805c026412603f,11,0x12dc35984ad1fb634786920c9e0f163bc46a18ca3⟩,
⟨4660,0x19d010e04601ca0b8054829014209302c00fc03200a,27,0x11681ae017602b007e40018b7601143fc41688cc612221eb83d6032e17a23268658050e0e061e2c7788d431946457c8ff1200⟩,
⟨4661,0x6a684ce1a80ce06302300e505c02a41480a004c024c0b003f,26,0x6060b7619882f846b60e1708ec20140fc836c03fc05dc1d406b319341438381878b1de2350c651821d07964800903120d⟩,
⟨4660,0x375421c07c03941700a9052024c0fa03f,65,0x64b062418544f002d1140216a07050b761c2e07e440285e102ec07f425a04ba095a1d7c7ed92352468415c879910122001bdc530121d0ea61c0c32f878b1de2350c65185dc2248451c8af821d141e26c85060a42149832f051009cc23fc10141e59232246244ec9001206241a484465f923020183fc85350cc1⟩,
⟨1558,0x4380f807282dc12603f,54,0x5bb0e170f6407e44028cc6034807e8531836a0dee440c82c8a8d246810141e59232246226c89000a0c043a28809030a42241a48c0526121114d440306610cbf0c2c1b008af913b193432c065e0cc11d383fc84e6050e0ea61c0c3c58ef11a86328c3b105cb⟩,
⟨4657,0x19a208c02601260580248080014009,9,0x3028803981970bd10f16350c65183cb⟩,
⟨4660,0x1b6074839416e09303c816009003f,32,0xd4c2998366890f1344440c5259229243c283865f8cbe1440484440188051c2e27e464e0cb01d3827309090cbb1fe41d903a9878b1de2350c65185cb⟩,
⟨4661,0x46012605800c8044014009,8,0x604fc045032e17a21e2c6a18ca3⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨4662,0x19a20d404601f00e505b826012608802c00fc014009,31,0x282465f0a202422200c40292341c2e2dd863a02d0246a48c45500bd116323a709090cbb1fe414383c58ef11a86328c3b105cb22d618588ff03cb⟩,
⟨4662,0x19d00d404601f00e505b8260126088030816007e009,47,0x33146bb0fdb08ec0ea08a58227066433281b50ff71da61bdc4d106ea070e440c8330a4b2452282490f0cbf197c48449068a0e043a083010b0210246c32686580e9c1fe4273028707530e061e2c7788d4319461d881e59200⟩,
⟨4663,0x33a00fd07c03d01ca0e105b828012603f,28,0x1d9034d87d40bc10d4c48b835f8ef619722f4464e0ff21fdc1d902e5914d22d6475c30b0cc81da632683b10cb01d383bc46a18ca3⟩,
⟨4663,0x19d008c83e01ca0b7050024c0b003f,45,0xa3024583bf84f004ad15221b3425b86bb0d663f6c91b8e9c0ec81d885210a63151a298037b89a31398414c53507532202415c381878b1de2350c6518a0f142429308060ff2163247f89000cc1197833089149059⟩,
⟨4662,0xce806a01f00e505b8260126088030816007e009,38,0x3530a660d9a243c4fc8b760f5848dc4d18a12149829a880611012452415c8299059246c2c6464e0cb019823a707f909cc0ec81d4c3c58ef11a86328c3b105cb22d618588ff1200⟩,
⟨4664,0x33a022105c029014209304001e40ce05801c0064014009,20,0x5a0244491a905722021bdc5318cc70f5c32686580aa017a22c643c58ef11a86328c8ff1200⟩,
⟨4665,0x8742020e605f02dc126036,13,0xef31fb61a983598cb9193832c074e0ef11a86328c8b591d7⟩,
⟨4666,0x69b33a01a907c03d41d00e506482dc140098049824411003f,33,0xab9170c30e460d0d1b095212b435f84b72472169478e8ed619702c6465c8c9c0f163bc46a18ca31fdc1d902ee05cb229a460c30b118d2356458c8bd1162⟩,
⟨4660,0xdd567403520f807282dc130093044016007e009,54,0x1d286a206d8379423b0bcb1ad8331c91d02d0100a48d091a9231246e48e04d90a0c043a2848521120d14984844535100c197e326864e0cb0197833045500bd116323a707f909cc0ec814383a987030f163bc46a18ca30ec4172c8b5861623fc0f2c9001160⟩,
⟨4664,0x668843a11807502f416e0a9049816007e019,19,0xe94351036c1bca11d85e58d6c17a232706580e9c0ec81438381878b1de2350c651916b⟩,
⟨4666,0x6f5c3b819c07e03e01d40b704c024c0d406102c00fc06e019,15,0x28241b712330d7a0e94372850e0ea61c0c3c58ef11a86328c82c9103⟩,
⟨4660,0x67401f00e505b8260126088030816007e009,51,0xb4491a85a5043a1d849069211197c282437e8a6624721a98359923a0f403fdc5318cc72470440c82c9229246845e88d7114822c4458091b0c9a193832c074e0ff21fdc1d903a987030f163bc46a18ca30ec417702e5916b0c2c47f81e59200⟩,
⟨4662,0x21d08003e01ea0e505f02f01700a9052028012608804001e00b803c,27,0x45e88b10d9b16ec38249068d36242229f465f073a14122a383d00ff71fe2298c658078b1de2350c6518ff2222048a45350cc1⟩,
⟨4664,0xce803e01ca0b704982200c205901f80d8032009,44,0x6083809f805705a231d09171236179624544568de50ec23f6c91c86a20d660cb85e88c9c19603a707f90fee0ec814383a9873e0cbe1e2c7788d4319461d882e5916b0c2c47f8900104c245229a82028cc1⟩,
⟨4666,0x87417c0b1054828013e093,8,0x154e31d07010b1919383bc46a18ca3⟩,
⟨4667,0x674043a0ff07a03941780b7050024c11004801f80e805c01e,29,0x71b1a6c18b04018fd91bca385c9170b7416ec48e82548c9c242432ec7f907640b9645342569160198e32c074e0ef11a86328c3b10c9a⟩,
⟨23,0xdebe74043a0ff07a03941780b704c024c11006102400fc06e009,28,0x2e015c49b0b7605860e1c3d6123b22c0331c64d0cb01d381d4c381865f1de21d882e583cb2400426835c04b70c601e2c6a18ca3⟩,
⟨4668,0xce808741f00ea07002f416e09303c018407e01e,34,0x27d88b7197c256861b8490185628242548bb408ec2a385e589860f5c3afc6b60ed317a232703b2050e0ea61e2c7788d431946453490010dd245229a866084ad⟩,
⟨23,0x33a00f807282dc130093044018407e009,42,0x29e05ed0e7248344991211080432f85048a8e06941e807fb8a63002e48f04d00a920cfe12dc37286bb247044409148a6a03be10141fa123419823fc83a9873e0e061e2c7788d43194618581e59200⟩,
⟨4660,0x67401fe0f807282f016e09304401840b203f01b8078032008,42,0x7ae8cc4198a46b88a4116016ec3fdc7f8923b2474116823b035c032041649148a6a080a0fd065c0cba1934330474e07640a1c1c0c77887620b96185890004ad0d7018c03c58d4319460e944d006e5⟩,
⟨4660,0x33a00ff07c03941780b704982200c203f01b8078032008,34,0x1030a12049c0830526022006b8403022d02c3213048a491b905720ac41640d39234074a18c035c0b191fe414383a9873e0e06197c3c58ef11a86328c8ff1200⟩,
⟨4660,0x19d007f83e01ca0bc05b824c11006101f8078032008,13,0x4a91b2c36087ed86b3246832707788d431946453430b04ad⟩,
⟨4664,0x7d836c0fe07c039816e09303080fc032008,23,0x69c82c8405152229a86610a92074a1aec3530fa8197232706580cc11d381d9028707030f163bc46a18ca3⟩,
⟨4667,0x6eab47f9a210e83fc1f00ea05e024c0ec05801f807c032008,33,0xa600dfa2a348808ec820ae416469b0176141e1c6c10e8a12241a29309088a6a2018330865f8b19196032f066087640ea61c0c77891fe09741e2c6a18ca3⟩,
⟨4667,0x347f9a210e83fc1f00ea05e026012607602c00fc03e008,22,0x65f0a0924221bf4906836a043a08580d2017622064164914923b0a1c1d4c381878b1de2350c65183cb⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨4660,0x33a00f807282f016e09804982200c203f,61,0x9008e00014135820e02aa060c1688c74229648b866512360ec2419882c904c245229a848a88ad080a48ec3160de514cc3f6c91c86a20d4c1acc25a04b72468326864e0cb019823a707f907640a1c1d4c39f07030cbe1e2c7788d4319461d882e591fe2470005c1e5920023ae45ac30b0fee⟩,
⟨23,0x19d007c039416e09804982200c203f,34,0x20292372478064035f83a5096e1a881ae0de508ec2f2c3d70d6c2468005c5e88c9c19603a707f907640a1c1c0c3c58ef11a86328c2e5914d22d618581e59200⟩,
⟨4660,0x33a00f807282f416e09303080fc032008,31,0x101491b923c03201afc1d284b70d440d706f2847617961eb86b60bd1193832c074e0ff20ec81438381878b1de2350c65185cb229a45ac30b1200⟩,
⟨4669,0x19d010e84601fe0bc05b82bc15209301f8078032008,27,0x11546158fd8183412a422d035c03200e9467a06a21bca380858c8c9c19603a703b2050e0e061e2c7788d43194645348b584ad⟩,
⟨4670,0x1f00ea064024c0f0048,8,0x141232f85101211100620149090cbb⟩,
⟨4671,0x674043a0ff07c03a81780b7054824c11206102c80fc03c019,26,0xc8035c075011683b08aa7173648f891e9059245229a820283f41632327066087640a1c1c0c3c58ef11a86328c0fc84ad⟩,
⟨4669,0x37af9d010e83fc1780b7054824c12005801f8078032008,16,0xec22a9c1d4123d034e416458c8c9c0ec81438381878b1de2350c65184ad⟩,
⟨4669,0x33a00f807282dc130093048018407e01e,40,0x44009381ae045a246e17b40bb86b80d663f6c3af821d241a484465f9229247a0b44287073e0e061e2c7788d43194647f8256923f246848e00fc91d722d63fb800b83cb240018582e58ff2⟩,
⟨4663,0x19d007c039416e098049818407e01e,30,0x1d40fdb034e365891b84a918d048f491f84ad19383fc828707030f163bc46a18ca30b96453491c11d722d618587f7123403f2005c1e59200⟩,
⟨23,0xce803e01ca0b704c024c0c203f,59,0x240237800504d608380aa818305a21d84833105920982e6c914923e14d42454456840507e848ec3160ba71bca29987ed92390d441a9835984b4096e48dc91a123803f2005c64d0c9c1960330474e0ff21fdc1d9028707030cbe1e2c7788d431946172c8b591d70c2c47f81e59200⟩,
⟨4660,0x674033c0e105b824c07e037,8,0xd7e360877884ad096e1e2c6a18ca3⟩,
⟨23,0x67401f00e505b826012603f,35,0xda819906fd124428f41e9895f2468440c82c9229096e403090f12200eb60ea035992301308005c1e59200163232f07f9050e0ea61c0c3c58ef11a86328c8a68616⟩,
⟨4663,0x2f011804001e40ce05801c0080032016,3,0xda837b8332⟩,
⟨4664,0x8003c41d00e5070834017c0b8058029013a093,11,0x475073b117a1fe8366c9170d691ad83bc46a18ca3⟩,
⟨4667,0x1bd7d9186782000e5070832417c0b8054829012608003c81d80e406a02c80e005a02600f006402c015,38,0x60d0d82095611d891c02a91e7c382809d89fe0fe21bb4380800903be02dc1ae036a06c82c6464e078b1de2350c6519204241e484865d9103134427305070a0d148632f07f90e17⟩,
⟨4669,0x33c0ff07082f813e093,7,0x33bc6cb0d8219383bc46a18ca3⟩,
⟨4671,0x4001d00c105f02f01700b00548290140088,4,0x22f445886cd8b76⟩,
⟨4672,0x67472ec26707502c415209304000f0032009,28,0x604fc04402d113fc31d0705032e17a21e2c7788d431946087050f120f242432ec525921e197c416484d1229197e48449069206⟩,
⟨4673,0xdd5e6884940bd03c816c07e014,16,0x670123c2218a5d08ec2a386b60ed30a1c1d4c39f078b1de241988881229⟩,
⟨4667,0x19d10cf039416e09303c818007e019,78,0x79f09fe170e1bb478e8a63198e49048c6916322c02dd892011fe095648f40fc8190247624bc46403fb07fe248891b8e1710062a481fc122a0bd815a025b86bb0eb60ea0359896c130832e065d0cb9193432c074e12040ec814383a9873e0e061e2c7788d4319461d882e59059220648a465f89a2139828385068a431496487865f1211241a481865e0a1e241e484865d8ff2⟩,
⟨1037,0x67441f00e505b824c07e019,62,0x5bb0e0a145e27f82068fa803f245803530199198e0e941b50ff71da648dc37b86ea080a48ec65c8c9a193832c074e0fee0ec814383a987030f163bc46a18ca30ec4172c8a6916b23ae18589100a0820b2440c9148cbf148632f04d10a4b243c32f8908920d240c27305070a1e241e484865d8ff2⟩,
⟨4667,0x1c80e303a01cc0d80648310126088,6,0x55c8f1f170c2e1c58c8cb9⟩,
⟨4672,0x34da1c607403941780b805802a414809304401e40ce03f,33,0x75b0e02261040f881c100648ec49106f71e3a298c8c68cc722c645805bb0c9a19603fb89090cbb1fe41d4c381878b1de2350c6519103245232fc908920d⟩,
⟨4673,0x6b1f3759a30cf024c0c003f,15,0x48f42558a92096e1aec359896c13081e2c6a18ca30ec832fc90f0cbe⟩,
⟨4674,0xdeb84001e80e8072831017c0bc05c02c014809804981c80ac05401e00e806002d0100078030011,25,0x3640474088c12703b4144e359c6df122e19960cb864d0cb01de2350c651920120cc12ac902120f242432ec7f903cb⟩,
⟨4655,0x353626710e83d41d00e505e02dc1600ac04c024c12007903501840b603f,45,0xaa81bca47585e2122f1a6c24d453e873a12642a387fb8a6316322f446580e9c19761d9028707530e7c1c0c77887620b964440914922a0eb628345218cbc1496487865f0ff215241aec359878b1a86328c65f9211⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨4655,0x33a226710e83a01ca0bc05b82c013009303c816407e018,79,0x914307030e13fc093824708530e760ed07848bac0fb6359c8e91242245c331c917861909562a4891505ec096e1ae035d875b0d66326865807640a1c1d4c39f065f0f1642e49148cbf141a290c65e08fb11c024bc48c8cba05a22e6c401881c24820f2c8a692401344292c90f0cbe242248344e60a0e143c48188c185cb0ec43a707788d4319460f249009204241e484865d8ff2⟩,
⟨4655,0x1f00e807282f016e0b004c024c0b203f,67,0x1b800285e0029412e8255923d05323ea00c301830d4c22b43728fdb245e0b445cd8803103832e464e0cb01fdc1d90287065f0f1645ac8eb821c209848a465f83c9240249041e5840d229a48100fc92401344292c90f09cc141c282065f1211241a2878907921219763fc89030017230618582e587621d383bc46a18ca3⟩,
⟨4674,0x1a6ece888741fa0bc057024c07e01f,18,0x7640d360e3818a454904b4097412f8658078b1a86328c3b21205197e48449069206⟩,
⟨4675,0x69bb3fa21d07f83f41780ae04f824c07e03a,14,0x7640d360e3818a431806b31fb648f4658078b1a86328c3b2114d⟩,
⟨4676,0x1bab0fb06d81fc0f807302dc12603f,13,0x6bb0d4c2a487d40cb9193832c03c58e9c1de2350c6518764⟩,
⟨4655,0xf807403941780b7058026012603f,53,0x4d8248648f425592421bca36d48b00cc71fee1ba89178c9a19603a704e612040ec814383a987030cbe1e2c7788d4319461d882e5914d240a282050f120f242432ec7f90a4b243c32f884d1229079610349220cbf24224834903001723ae45ac30b0fee⟩,
⟨4675,0x33a221d07282f416e09804981e407e018,53,0x23104c4110c2f60739125e1a88248091914ba37941da06ea151c2f2c6b60ed319742f4464e0cb01d38273090087640a1c1d4c39f07030f163bc46a18ca30b9645ac525921e197c41988881229197e49041e59211241a48188a69204241e484865d8ff2⟩,
⟨4677,0x36fdb23d4e69b42f0170074839415208003c819c0c2030,8,0x13c82084328880e100628bc70b8ff2⟩,
⟨23,0x1f00e505b826012603f,60,0x151c185432592420bcc0be818909e0095638bc16889fe247437f463a0e021c141eb09179245248649041e483cb081a2688521910321ec292c9148a08243c32fc65f1211141c483450f1206002e32f04e6120c24024810907921219763fc83b207530cbe1e2c7788d431946172c8a68616⟩,
⟨762,0x19d110e83fc1f00ea05e02dc1620a904981e40ce03f,45,0x6a614cc17b0380860614ba2a387640a7d1a6c278071789fe1bfa38087050c9c196032f074e07640ea61cf8381878b1de2350c651916b143c483c9090cbb243e4880525921e197c440c8881229197e48449069206⟩,
⟨1037,0x3757b2312503f01ca07903901a009203f,15,0x1d6c4c20701103829743750a8e1fe427303a987030f163bc48819229⟩,
⟨1037,0x1ac707f83941780b8058029013209303c819c09203f,22,0x410875b12d83f6c691122e1dfc3fdc20688260ec81d4c3c58ef11a86328c525921e197c440c9148cbf⟩,
⟨762,0xce883e01ca0bc05b824c0f203f,34,0x9200ba21c2e200c20682fa1344292c922121e197e32f89088a0e241a28789030e9c1de2350c65189cc1fdc483c9090cbb1fe41d882e5916b2306475c30b0017⟩,
⟨1037,0x3fc1f00f405f02f01700b00520280132093,11,0x327c77b91a8227848b86638c9a19603bc46a18ca3⟩,
⟨2568,0x1b2310e84041ca0b704981c80d403f,12,0xd7a48a891c8d4319463fb83b2100c141a3fc85218cbc⟩,
⟨4655,0xbc04001fe0f805f02f01700b0052028013209304001e40ce038,11,0x3278491113d0dee45e45318d9b081a3bc46a18ca3⟩,
⟨4672,0x37af9d0050826412603f,9,0x4b7095a1acc68f07610f163bc46a18ca3⟩,
⟨2568,0x36460f807282f016e0b004981e40e403f,30,0x9178a0813441e807fb8a63081a3a704e607640ea61c0c3c58ef11a86328c3b1100d2488475c8b586161fdc440c920122920183fc817d0017⟩,
⟨2568,0x1b2307c03941780b704981e40e403f,42,0x48a873a14ba3f6c4c206ea151c1acc7640a7d096e34d82568bc4247437f47010a0817a232c04e607640ea61cf8381878b1de2350c65185cb2488475c8b586161fdc4440920122920183fc817d0017⟩,
⟨2568,0xd9183e01ca0bc05b824c0f203f,41,0x123b1e3a46306638ba2227c44f04029232103e248890887010dfa24b05258a49149024d850411032452403090f0c9a19603a707f90fee0ea61c0c3c58ef11a86328c3b105cb2306185800b82fa⟩,
⟨4675,0x35359d00e303941780b8054829013209303c81840b203f,15,0x48ec78e918c198e2e8870b913e22782014919081c124432686580fee⟩,
⟨4678,0x1b605b824c0ee03f,10,0x35306bd14cc32706580e9c1de2350c6518764⟩,
⟨1541,0xf807282f016e09303c81d007e036,72,0x24703d9823b08551c583828248086614601cf039d0605151a3b2053e8d360e36178431604b4097412b43af8de51f503f6c91c86a20d4c1acc65c8c9c19603fb83b2073e23ae48005230cc1221643f85060a422452440c37e8703248c45ac921923005f4005c8c186160b961d8874e07530f163bc46a18ca3197829307f90a20241a484465f0a08⟩,
⟨1541,0x7c03941780b704981e40e803f,59,0x3bec91f8a30172c223845b8ff1111213e82068c3912b448e860d04a9095a2a4491a04b70d7618143218a422132436c91491022202440c37e8c9c19781d9028707530e06197c3c5914d248c45ac5230a4c1982490c9088cbe2460282017d0017230618582e587621d383bc46a18ca3⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨2568,0x33a01d80cf06601f00b704c824c07e037,10,0x68f0c9f095a48d025b878b1d383bc46a18ca3⟩,
⟨762,0x3e01ca0bc05b824c0f203f,31,0x2e9c5b38d9b1b6248e435106b3141048c88d411782278331c531860505f4326864e0cb01d383bc46a18ca31fdc1d903b105cb229a45ac30b0017⟩,
⟨1541,0x33a019808003fc1f00e507082f01700a9053829013209303c018407e01f,38,0x248046f09ee2a3813582951fee05f80c3030a081a0b445d381f9247c248862c8b67193a48c864d0ff20ec814383a9865f0f16413086e922914d433046910ef11a86328c8ff1200⟩,
⟨1541,0x19d010e84001fe0f807283841780b8054829c14809904981e00c203f,31,0x11d8662849012a048d85d38a8e1b363fdc8bd8cc7229044fc89e0605095a480064d0cb00ea61cf83c58a6a198234887788d43194648f48a68764⟩,
⟨2568,0x19d107c03a8126078,9,0xcbe242228249068a1e240c483c9090cbb⟩,
⟨1541,0x10007c03941c20bc05b829c12603f,24,0x13081acc30286bf1d383bc46a18ca30ec4172c8a6924423ae45ac30b0fee248028207f9122914d40be86608017⟩,
⟨1541,0x8003e01ca0bc05b829c12603f,30,0x89e917918b2366c553923a095a12dc3598fdb0c0a379458c8c9c0f163a707788d4319461d902e58616248028207f9122914d40be86608017⟩,
⟨1541,0x4001f00e505e02dc12603f,34,0x8b08db522f23fc46cd840d247412b425b86a20c0a3270658078b1d383bc46a18ca30ec81d882e5924423ae45ac30b0fee248028207f9122914d40be86608017⟩,
⟨762,0x1f00e505e02dc12603f,47,0x1c6c906862c2422379465f0cf41a6c28247ec0fd90f4012a45318630096e1ae020692391dfc1ed03029240141049109148a6a05f432706580cc11d383fc87f707640ea61e2c7788d4319461d882e5914d22d6475c30b0017⟩,
⟨1037,0x67401f00e505b824c0f003f,27,0x28244ae12301ff048f05360b19096e1e2c91a06a21bca2f2c17d0bd11fe4172c74e0ef11a86328c8b58764193832c08a68616⟩,
⟨1541,0x1babce8099c1d40bd05b82a414809904981e40ec03f,18,0x8b1113e0eae48c849106fd14ba440c54712291d381d4c381878b1da63bc46a18ca3⟩,
⟨1037,0x33a00f807282dc12603f,60,0x9f6124086d0a8d2092413013685e1062048349180889242240306610cbf0c0a10341688c2b055230e44ad0c1a08ec47f825484ad2468480028707530ec4453400b92461da635b03d7063e0dca1ae025b86a21bca2f2c17d0bd11fe4172c74e0ef122d618583b20c9c19601e2c6a18ca3⟩,
⟨23,0xf807282dc12603f,43,0x458889f0757194424883750a5d2206292c5471229243c32fc65f1211241a2820903040d0dca1a886f28bcb1da60be800b916b0c2c2f4464e0cb01d383fc84e607640ea61c0c3c58ef11a86328c3b105cb⟩,
⟨762,0x34dd9d107c83a017a0b7054829012603f,24,0xd762a483510cab22d6457c65f8db5242237949068e2f240c32706580e9c0ec8390875f87b21de21e2c6a18ca3⟩,
⟨1037,0x1fe0f907a03a81d00be05e82dc13e093,14,0x657922b23c43ad47558e9c1ad83afc3dc07ae0f163bc46a18ca3⟩,
⟨1281,0x1ca0bd05b824c07e037,46,0x280862c24101c6c5211103209848345260a81152248448060cc2197e2a4820684ad0d7a18c025b86b80d762f4464e0cbc19821d902870ff61da63afc3d7078b1de2350c65182fa1c46005c2e58762241e484865d8ff2⟩,
⟨1541,0xe805f02dc1600a90530290126036,10,0x8b5915f0d4436d464e0cb01d383bc46a18ca3⟩,
⟨1281,0xe505e82dc12603f,51,0x1c6c25d01a009520d704cd01f907963ab47588b76194045408ee915f227638c85e38bcb1bca18147ed89840d66140423b120005f41ec83d707b81d7e35b07210bd119381e2c74e0ef11a86328c907921219763fc83b207621fec388c00b85cb⟩,
⟨1558,0x19d00cf03f81bc0c805b828013809804981840b003f,23,0x678918821d20b220149068a912422330865f8a9206b812f81e584760952480064e050e0f163bc46a18ca3⟩,
⟨4657,0x1ca0b7057024c07e036,65,0x1a003ae0d7016883cb08ec47f825588032484481830b0a7514fa34d85e08c74198a33bc9170999133424887568ca013243aac7588fdb13081a9891c86b319742f4464e0fee2408483c9090cbb1fe41d9071185cb199045348b591e3198c44f08ef0cc7229633282808ff6002e1d8874e0ef11a86328c64d0cb0⟩,
⟨4662,0x1bab12507e01f20f407402dc0fc03c01c00dc060020,7,0x3ad475584d615241e2c74e0ef1⟩,
⟨4668,0x10e866017c0ae054827c132093,8,0x18b22a9c68f0b1919383bc46a18ca3⟩,
⟨4674,0xdd4e74043a1a807c83dc1d00b70548290130093039018407e037,15,0x48e81c38db515221b7c7558e9c1de21d9035d84ad096e1e2c6a18ca3⟩,
⟨4657,0xe505b82b812603f,51,0x29d477e0efd1d6a490891e0a7d1a6c12b438d9206241a48c052612112018330865f92360c5818c025b86b80d7648c465d0ff20ec8143839f07030cbe1e2c71185cb23c6331889e116023bc331c2808ff6002e32c074e0ef11a86328c3b10c9a⟩,
⟨23,0x7282dc12603f,18,0x6da8de51c0448c48b00cc70a02388c7fb00170b961d8864d0cb01d383bc46a18ca3⟩,
⟨1281,0x364412807c039412604901c00c0052024,20,0x147a28302e789d6036806c065e0cc10f16350c6518ff21fdc293051001cd043a48349088cbe⟩,
⟨1483,0x1b2207c039412606102c012407c03a01c00a4040005,26,0x3a184d90dee1e6c5351100212c268c914907d20f841e8840050101d416fc660878b1a86328c4e60a4c144048349088cbe⟩,
⟨1890,0xce803941700a90500264126091,12,0x22c42dd889f0b9618b4316463a0ef11a86328c7f90dc9⟩,
⟨3162,0x34d811002800e806002000f8044010005,5,0x5e100dc0a140bf007c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨1483,0x1b2207283841b20b804c824c0c203e01d00e003e005,41,0x7f3039220843cd882614d442a087f89a324524120823104c18b40164185030005a21d882d885cb100a34b0699892219822730259078b149828808ff1200240c48349088cbe1a443bc46a18ca3⟩,
⟨4657,0x1b220fc04a02000e506c02e012604901c00c0052024,13,0xeb113f23fd80da05010f16350c65181cd043a48349088cbe⟩,
⟨160,0x6c882000e506c032016e099049818407003601800a4040005,49,0xbca1b9a1a606638ff71da62a3416804dd01404258825107c20fc42009188805193432c05500bd116321e2c7f90fee002e29185260cc123fc4800903120d242232f889e113d23c244fc64f0e9c1a443bc47ed86b31a86328c2ee00ea⟩,
⟨1688,0x7e02000f907283841920b8,2,0x7568ff6⟩,
⟨3757,0x8741f00e605b8298126036,13,0xfa81d461a8c3510cb9193832c074e0ef11a86328c8b591d7⟩,
⟨4674,0x32ed9490c804a01c20c9058028011c03801800a404c005,7,0x32085b102d003f202680d680ea⟩,
⟨160,0x3644100072836016e099049818407403801b00a4040005,48,0x9ba2a3484b0ed320f842006cd9242187437b072f0ab40ae23ab434c00a00b7e17705500bd116321e2c7f70017148c293066091fe240048189069211197c456489d9133227c47848bd913f193c3a706910ef11fb61acc6a18ca3⟩,
⟨4674,0x4420fd07282e0148093,8,0x198e3fdc7698c9a19603bc46a18ca3⟩,
⟨4675,0x1ba908883f00c204101f00e0060020,5,0x4dd21302a34825104c⟩,
⟨4679,0x34d81100308124074030010007c022005,3,0x316802c830a⟩,
⟨160,0xd9104001ca0b704c824c0c203a01c00d803e005,47,0x331c78e87b224762dd85d10e17100a491c921924206000b443b10dc90b6202808c61162230644f889e113b193c172c64d0cb01d383fb800b84b20f1629185260cc123fc4800903120d242232f86910ef11fb61acc6a18ca3⟩,
⟨1483,0x6f5f6440f8072838412606102c012407c03801800a4040007,24,0x13641734506016f147a22d83cd84d90a7e140484d1080197833043c58d4319463fc84e60a4c144048349088cbe⟩,
⟨1483,0x36440e50708364132093030812407c03801800a4040007,32,0xe861bdc26c9100212c41f483e01ba02d226c82e7879b141829a852112290b9634cc4910cbc19821e2c6a18ca31fe427305260a20241a484465f0146⟩,
⟨4657,0x1bd7d91088443a1f808003941b00b7049818409203a01c00d8052020,30,0x34e0ea30c7c2a043ce85e12484136429b85450a7e1374918909a21003a707788fee002e29185260cc10bb816fc9069211197c1e2c6a18ca3⟩,
⟨4657,0x364410007282dc132093030812407403801b00a4040007,51,0x1e6c2410a6a08ec3ac46bb0cb219623fdc7698a8d09ba425883e01ba02d217344d90a0c148448a491891e1227e44f089d8c9e0b9605182df8cbc0f163a707f909cc002e29185260cc114404800903120d242232f86910ef11fb61acc6a18ca3⟩,
⟨160,0xd9104001ca0b704c824c0c204901d00e006c01f,52,0x39220984910a6a193c328089e0172248442a04d1922924864120823104c030c0c280a5014106000b443b10dc90b6248c474e09cc002e12c83c58a461498330451011fe240048186910ef11fb61acc6a18ca3000602805e8832e043a48349088cbe⟩,
⟨4657,0x36441c00d304001f00e505b829c14009303080e8070029,42,0x83e0525212c175c24109b20f3628305350a4208ec19086b605371b3617846f60e5e0c7c2ad02df85dc163232f0660878b1d383bc46a18ca31fe427307f70017149828809001206241a484465f0571⟩,
⟨160,0x6c882000e505b826412606101d00e006c01f,40,0x198e3c745e5923b1bca2e8870b8dc90b6248c4756869822f647848c6118322b244fc89f113c227634b064e880501402f4464d0cb01d383fc87f7120d242232f86910ef11fb61acc6a18ca3⟩,
⟨4657,0x1a6c088024c0c204901d00c003e011,13,0x186028205280019247065c2f44259078b1a86328c10e830a⟩,
⟨4680,0x1baad9104001ca0e105c0264126039,24,0x23c244fc7588d3319403fd85020a6a197833047f90a4c1440348877887040b6217243c58d43194648349088cbe⟩,
⟨160,0x364410007282dc13209303080e806c01f,44,0x198e1ec878e8b76247646308b11183227c44f089d8ba21c2e34b064e880524624130914924805a21d886e485b10caa17240500c9a19601e2c74e0fee23fc4800903120d242232f86910ef11fb61acc6a18ca3⟩,
⟨4681,0xdebeeaf4d810007c039416e0b0050024c100067030816009203801b00a4040005,32,0x1d4606d86cd88b322ee08c00e48ead017201e42b5056c0ae203f80d785cd1d383bc47f700171fb61acc6a18ca3240048182ee01cd043a420085600ea⟩,
⟨4682,0xd9104a01f00e5049819809203801b00b8052005,22,0xd785cf025628f483c8a0c1350275865e0cc11fe427307f70a4c1440073410e920d242232f801200ea⟩,
⟨4681,0x1bd7d9104001f00e505b828012606102c012407003601700a4040005,21,0xa6a104249240dc124a0cc419b828080ea19821e2c7788d431946073410e920d242232f88401103⟩,
⟨832,0x37afbabd9104001ca0e106c82dc13209303c018409203b01c00a4040007,73,0xf811dba3a8c37987260e4e47bc8a0073a23a247585470e76196c3dbc444834010aa202845805450a880d903e301c9035e07140b901690b9a26c850609fc147a32f06608e9c1fe427305260a201a441c780e6821d124434cc4cd0995210042b088191100cdc17043310ef105a00bc42e580170f16350c65191fe240048189069211197c2a805e88b19⟩,
⟨832,0xdebeeaf644100072836416e099049818409203b01c00d8052020,42,0x351916c0ae232c476981af14cc2a382a2090f0dd61bec2e78340193832c074e01cd1332420088186620b96000c9248d33124418c86910bd1065c08749069211197c3f6c35980171de21e2c6a18ca3⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨832,0x6f5f644100072836416e099049818409203b01c00d8052020,40,0x37015104d9090f0df6173c5060a6a14840d0033105cb000649248819080065c2f4465e0cc10f163fc84e60017149828806910ef10c64073410e920d242232f84910d331fb61acc6a18ca3⟩,
⟨1779,0x2000ce04101f00f00700300148090040008,4,0x212e41f426c81b0⟩,
⟨4681,0x358c12807c039816e0a004982440f2067030816009203801b00c4052005,37,0xc5b08ec215411788b00172041403c81c901fc451c85490611d5a440087f056a0ae220840d781b81de23f6c3599200240c17700e6821d241a48443cd878b1a86328c2e780ea⟩,
⟨4681,0x36440f8072837016e09303c819c0c205802480ec070036014807c030005,44,0x6e210e02630123118623a848086fb22004134833907d20f4492437982d0013c03a80120aa017a22c647f70017096447f869103cb240048187788fdb0d661c780e6821d241a484465f079b0f16350c65185cf⟩,
⟨4683,0x1bd6d9103941c20b8050024c0f207003401840b004901e00e006202c0128040010004,52,0x1fee2a342388739045e17bc0098855101022c00e490a921ca40f08859061220043f837b85450a880d907788a460f361e2c6a18ca302e4000c197021d136428305211229197829307f90a201982273016811fe240048189069211197c2a805e88b19⟩,
⟨832,0x1b2208003941b20b7049818409203801b00a403e018,61,0x2111d4202037d81c503924400855109c20fa41f883d81af24961704178817202d2172c00192491364173c3cd8a0c14d429089148340133234cc491032e17a232f06608e9c1fe4273000b84b2149828806910ef11fb61acc302071e01400f2c90012060f16350c65181cd043a48349088cbe⟩,
⟨1483,0x11086d82500e907282dc12603801b00a4048008,13,0x6a20ae21edc0d78cb213f23270658078b1d383bc46a18ca3⟩,
⟨4681,0x7e02000f907403941b00b8,2,0x7588ff6⟩,
⟨4682,0xd91088443a1f809404001ca0d805b824c09203801b00b8052005,19,0x6bc2e6857124943ab492485cb01d43a707788d4319463fb80e6821d241a484465f116b⟩,
⟨1483,0x37af9a211086d81d20e505b824c07603801b00a4040008,16,0x67411d829e83641ad8172c659092c1d383bc400b871e0f16350c6519080⟩,
⟨1483,0x6f5f64422110e87e0380100072836016e0a0049812407603801b00a404001f,51,0x5341b8827312b410b076e8476196a35b07698fa81b361a986f78dec1cbc2ad075692490b96000c925108020da2c6465c832e17a232706580e9c1de2350c6518fee002e480090306320e6017700e6821d241a484465f116b22b2475c8f191ef⟩,
⟨4682,0xdeb6ea76f81f808003e41ca0d805b824c0ce06101e00e005201f,21,0x4bd09b2278c2e0879d14602a447f80eab14cc492475a0ff619823a70778801709641e2c6a18ca3⟩,
⟨832,0xd9104001ca0b7049818409203801b00a403e018,71,0xd900d7833720fa41842160490220043f823b0a8d104235b07698a661b361a986f60e5e0f362ad02b88a6a1d5a49282e689b21418290891485cb22f647848ac916b227e44f089d8c9e068007342ee0b19193832c065e0e9c1fe427307f704b2148c29306608a20043a34887788fdb0d661c7805003cb240048189069211197c1e2c6a18ca3⟩,
⟨1483,0x1ac608804001f00e506f03701a00c805b82c01520a004e824c12003b01b008003e008,48,0x110822240bd826b17d839387518e7615421cb86cd8ff11fe8379455c117b23a8332075691cb2336460c895114b229445248a38cc51ad82c6465c8c9a19603a707788d4319463fb8265120b100a372416891fe240048189069211⟩,
⟨3662,0x37afb22133024c0c203e01d807c03a011,24,0x6c4230c19b84c6128e1310139814a00060234216032e17a212c810e920d242232f838f078b1a86328c833106d⟩,
⟨4682,0x930248044014009,5,0x3028201641970bd1⟩,
⟨4683,0x37afb2208003941b20c805b82c0152099049818406c01f,30,0x23b05cb1c9c413000b84b20f16028092502d10ec4348874e0ef123fc48009030805043a48349088cbe1a6626684cc89951fb61acc6a18ca3⟩,
⟨4684,0x358c10007c03941bc0dc068032016e0b00548280126090040018407603801b00c003e005,20,0xa4172c824909709b2005c259071e0f16350c651924a05a247f89001206100a08749069211⟩,
⟨4685,0xdeb69b043a10007c03c41d00e506e034016e0b0054828012606802c00ec070036010007c022005,32,0x20c2023487f04760dd83314921114c23a4475873b0e4c17961cb86f28ead17a232683c58e9c1de2350c6518ff21fdc482c90012061b9229a89148cc1⟩,
⟨4684,0x6f5b6f9ac608003e01ca0de06e03401900b705802a414009304801840b003b01c00d803e005,37,0x72e1c98379473b0db523a2457c9268e2c14600c089260e9c1de212c89058dc905a247f890012060f361e2c6a18ca3104c26c85060ff2144048344e60a6a245233044029211⟩,
⟨1483,0x364410007283641900b705802a413209303080e006c01f,66,0x65b0e2c10aa28c0127847606041bb00bc85cb09b244048259099215442ac0e481720294000c926082613641e6c5060a6a148448a49258995133226686998922065c2f4465e0cc11fe4273000b84b21498288038f00a00f160c2892502d10ec434887ed86b31d383bc46a18ca323fc48009030805043a48349088cbe⟩,
⟨4684,0x7e02000f907283601700a9,2,0x9248e23⟩,
⟨4685,0x37afb22133073839419c06302f0140093047018409203e01d807c02200c,25,0x8811ea626584ce0cc4198a222423b017b1c9c413065d0c9a09641e2c7ed8d4319464800903124a043a48349088cbe⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨832,0x6c882000e506402dc12606101c00d803e018,85,0x11110e3e43f44f406f71364207050604c814d429085488a8d245249341358bec0f3c3fd05318ea3198e366c5508bcb0e5c3794756924c157045ec8f092422290466c8c79183225444fc89f113c227632782e582d10ec437242bd05b10680201458c8cb917a232686580cbc0f163a707f909cc1fdc005c2650a46149833049058a2023fc34887788fdb0d66350c65186040c6402801e59200240c48349088cbe⟩,
⟨1483,0xd9104001ca0c905b826412606101c00d805201f,67,0x6149218286060622dc1688b9703f22df44448ab9132e3df476e8cb51da63ea06cd86a61bde37b072f0ab40bb82c6465c8c9c196032f07f9001709641e2c5230a4c1982482c8ff1200240c48349088cbe0e600280696116b22b2460c8eb91e323de45ec756869823c244fc89d8c9d1a443a707788fdb0d66350c6518fee⟩,
⟨832,0x364410007282dc12606101c00d803e018,28,0x16ec2e8870b8dc90af416c42e59162227c32741a00e9c241634887788fdb0d66350c65186040c6402801e59200240c48349088cbe⟩,
⟨1483,0x3644100072832016e09303080d803e018,46,0x5f0914804d644f00bf0c9e24940c289258805193412c810e86550af418109058632209835b023b0e4e05a21d882d885c90f1634888ff122924900d007ed8e9c01400f2c3598017240048189069211197c3bc46a18ca3⟩,
⟨160,0x1b22080039416e09303080d803e018,30,0x8b10b76227c2e8870b8c9d0b9637242bd05b10b920d003190604014034881e5878b1d383bc47ed86b31a86328c9059200240c48349088cbe⟩,
⟨832,0x12804981a00ce0300148064014008,10,0x1816901ae06e81970bd107d21e2c6a18ca3⟩,
⟨1483,0x6f5b64417c0b6052025011e08703a01ca0e104982000e0067030816009203e01d80e005c02c014807c020005,38,0x1398442023c2504546880a116022cc65b01c90bde21542b50105035e03f807500241de22730259078b1a86328c52305dc039a08749069211197c17345180a42245232f05260cc1⟩,
⟨1137,0x1b2207c83941c20b8050024c0c204901f00a403e019,65,0x471085821541b88808116615140e481af02e405a40ae00030b963fc07fb032e09640fa483390402216439482a10a90b7e198877885b20b680b4017891fe15402f4458c8a300b820d002e681cd20fa41584d19053139828803c58d4319462908914905903fa0fd02071200240c08749069211197c32f05260cc1⟩,
⟨1483,0x5e025008003c819c0b004901c00a4032008,4,0xa8806e037b83f8⟩,
⟨1137,0x6c881ca0e105c024c0c204901f00a403e019,40,0x8e229a863805cb05a0198817883400b9a07346608aa017a22c6477891fe07d21e2c6a18ca3245241644d1905313982880526107d20ac440482b81fd07e810389001206043a48349088cbe⟩,
⟨4680,0x37adb220a004402000f4072837016e0a9050024c0c204901d00e006001f,35,0x2a248f70bca1990332c9170ed318e82a3416804dd246232686580aa017a22c6474e0ef11fe4005c259078b1a86328c5230a4c198247f89001206241a484465f0dc9⟩,
⟨4683,0x8003d01e20e807283401780b70580290140093,15,0x393073b0bca23a433209170cc717a232686580e9c1de2350c6518ff2⟩,
⟨4680,0x1b2208003e41ca0d905b828012606102480e806c01f,48,0x1bca38c8302871b0f6e3afc721124b146019603371248132a266466083e90f16412482b109820ae2908914905903fa0fd02071200240c087465e0a4c1b923fd871185b108e202807ed86b3002e3a707788d43194648349088cbe⟩,
⟨4685,0x4001f20e506c02dc152093,18,0x6f28dda0f6432bc66591e224983268658078b1d383bc46a18ca31fe437247fb0e23⟩,
⟨4686,0x3644119049819c0c205802480f8076031014007c020008,31,0x9cc21c04c60080047800287e002e40724412880e05760cb8259078b1a86328c5260a20043a48349088cbe20ce410082990a9210841583020632⟩,
⟨4687,0x34d80e805e82dc1600a9052024c06c02c,8,0x1bca18142fb87b70f163bc46a18ca3⟩,
⟨4680,0x6c882000f907282dc140093030812406c01f,31,0x37c875a8db523bc45809170cc7249e1cb43021248249a388c7fb0c9a1960482c6e485b108e202807ed86b3002e3a707788d43194648349088cbe⟩,
⟨4688,0x1bd6dd485e01ca0b7052024c0f2067030812406c019,21,0x6a61d4645b0548924213d02998376082607f01e6c64e0cb019823a7077883e90f16350c65183f4⟩,
⟨1137,0x1b22080039416e093030812406c01f,36,0x1b6249209268a6a24a037242d884712202268c914905720a641640fe83f41d383bc44e600171fb61acc6a18ca3148c29306608a20043a4800903120d242232f820700a0⟩,
⟨4680,0xfc84001ca0b70580294140093,13,0xbca1b3637346e90bd11d383bc46a18ca31fe4477c8be11e2⟩,
⟨4688,0x375223111085001f20e505b829012606101c00d8060020,19,0x3aac3cf06a609b21edc3a312421996326864e0cb00f163a707788d431946005c7fb1170⟩,
⟨4689,0xdebeea446222411083e41ca0b7049818407003601800a4040008,18,0x3510571179406b46e6854524a042688400bd1193832c074e0ef11a86328c7f91170⟩,
⟨4690,0x1f9080039416e0a80528280126036,19,0x37b0351069c179449206e68bd1193832c074e0ef11a86328c7f90fee23ba477c8b811e2⟩,
⟨4688,0x1b2211888904420f907282dc14809303080e80700360148080028008,43,0x97837985e1045c41843ce1095151a49404d90a0c148448a492885bf19781e2c4e60017148c29306608a2024841d1823b0d6c240048189069211197c18f86578ccb193432c07fb0e9c1de2350c6518ff2⟩,
⟨4689,0x1bd7070818408202000e8068032008,7,0x245419c019920cc41641f4835c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨4688,0x364410007c839416e0a0049818406c01f,58,0x88890600e3e0cdc264049015222a34928879e085849407558a6606b81a9823b07b71ad81d189210ccb24a4072c8b805b123be47788f1124d0d303d187fb0c9a193832c074e0ef1002e12c87ed86b3148c2930660821d2400481890683e901401e2c6a18ca3100a11c49088cbe⟩,
⟨4688,0x1b2208003e41ca0b7049818406c01f,36,0x2476375054b0cc72318460c8918c6d0f5c47808ef11dd23c4493492806981e943d187fb0b19193432c03c58e9c1de23fb87ed86b31a86328c20700a0100a11c49088cbe⟩,
⟨4691,0xd360460126058010007c032008,14,0xae0003034e01381970bd1043a4800903040e07d21e2c6a18ca3⟩,
⟨4692,0x232072035019008203801800a4048008,5,0x1b020fa268c82b1053⟩,
⟨4693,0x36440f8072824c0c2030014809003e019,26,0xd809b2210028309148a3d14d410149299254197833047f909cc0964293051003e90f16350c65181cb043a48349088cbe⟩,
⟨4694,0x6c882000e505b829414009303080d805201f,58,0x84001af245215c42eb8a4213643ab44fe0a01140445dc6350d9b1cbc1cb816805c10b7e0bc433712551b9a375c6eb05451ba42a805e88b19243a330474e0ef11fe427307f70fdb0d66290c5260cbc241628808ff1200240c0fa43c58d43194649400e5821d241a484465f00a0⟩,
⟨4695,0x36440f8072824c0c203e01d00a403e019,32,0xfe404dc13a89a320a606400a7016702b81784001853701d40d9092a85bf16320cb85e889cc0964293051003e90f16350c65181cb043a48349088cbe⟩,
⟨4696,0x6f5f64410007c03941c20c905b829014009303080a403e019,66,0x38f8a8e15243fdc0dc0ea3249603a891c0f49190400146b609fc05a0053423b09b20b820bc4337037104e6494450604d9087028f4535091b122e10082029253222e4268840106d20b232f06608aa017a22c6474e0ef11fe427302590a4c144047f8900120607d2072c10e920d242232f838f1257002e1e2c6a18ca3⟩,
⟨4694,0x364410007282dc14009303080d805201f,41,0x1b80a88243c37a910120fa415c82b05d724a626c8202879b141829a8521122924b049580e58cbc19823fc84e604b21fb61acc5260a20043a48341f480a00f16350c651880508e2484465f1250⟩,
⟨4696,0x6eaf34414007283841700a4050024c10006101f00e0060020,16,0x229233146640d761fee11d854706420904137464d0cb00f163bc46a18ca3⟩,
⟨4697,0x1b220a004001f00e507083241700a9050024c0c205901f00e8040019,39,0x3c7073b123b23a646348c1916122c6457c5bb0b9b190427f01f686580cb819b892c0a6a123610144910cc11de23fc87f70a4c14404800903120d242232f81f4878b1a86328c6e48e17⟩,
⟨4697,0x6f5f64410007282dc14009303080e806c01f,67,0x8ac244835c090a215423b02c216c818647fa0bca198e16941358bcb16b837948bd11341d5a45848b1116322c0457c5bb0c8218e80b4091a81f924a6496484d106620b232686580aa017a22c6474e0ef11fe43fb800b84b20f163f6c3598d43194608748ff1200240c02809280dc91c2e16c492b120d100a11c49088cbe⟩,
⟨4698,0x1bd6d9108502000e5070832416e0a9050024c10007902c00e8040019,36,0x24963b4c5180c8218e82a3427583ed14ba298c3a186f7220242607788017148c0fa43c58d431946372470b89b2141829089148cbc14983fc8510120d242232f866089cc⟩,
⟨4697,0x364410007282dc14009303080e806c01f,76,0x9d6280484c8e7622043fd037b8cc714c01cfc5e58a8d1bca474c9210ead22c245808af8b76190431d0168123503f2494c82b925a136410143cd8a0c14d429089149259193432c065e0aa017a22c6490e8e9c1de23fc84e60fee002e12c87ed86b3148c293010e8a0f144033048ff1200240c0fa4050078b1a86328c9280dc91c2e16c492b120d100a11c49088cbe⟩,
⟨4698,0x36f9a6c08003d01d40e807083241780b705802a41480a0049818406201c,32,0x60428041688e76132c2e6c6078cc508e02dd85e5114923a445809170cc8198e2f4464d0cb0243a33043c58e9c1de2350c6518a2023fc11d89001206⟩,
⟨4698,0x1bd7d9104001f00e507083241780b7054828012606101d807c032008,38,0x39d0722151c3fdc531925a24a2136421c0a3d14d4246c48a8402080a494c65e0cc11fe4005c2590a4c07d2372470b871e0f161cb47788d431946482c9069211197c416484d1110⟩,
⟨4698,0xdebec882000f807283841920bc05b82a414009303080ec03e019,45,0x22708580d7023b0cc5133209ac91d8bea1e3a3fd08c68cc72290460c5e5116122c645808af923f16ec07e492d106617a232686580e9c1fe43fb8259078b240048186e48e170e5a3bc46a18ca3241648349088cbe⟩,
⟨4699,0xdeb6ea42000e505e02dc1600a4050024c0f2075,22,0x7250e4117943a8c8f711e3151a48b86640ccb198c29745318cba17a232686580e9c1de2350c6518ff2⟩,
⟨4694,0x1b22080039416e0a0049818406c01f,73,0x7260e7412405468476152249085b20bca1d4645848b002d0247e2dd891a81f924a6415c885910121fc1bdc92d89b2080a1e6c5060a6a148448a492d124f0e5a1c7830212591c2e37242d89256193432f05500bd116323a707788ff2139812c87ed86b3148c2930660920b144008748ff1200240c48341f480a00f16350c651880508e2484465f1250⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨4697,0xd9109981f00e5049818407c02900f8074032011,27,0x426082b848202b010143cd800314d403a891492551c9c0bc492b832e17a23304259021d241a484465f03e90f16350c651835c⟩,
⟨338,0x1bd7d91099814209303080f803e019,26,0xa9030000063938046032e17a212c810e83e90f160b4463691fe06b811d86b48fdb1de2350c6519200240c48349088cbe⟩,
⟨3662,0xd360460126058010007c032011,3,0x494c91a821d⟩,
⟨160,0xd9104001ca0b7049818406c01f,72,0xbe609ac5468a30044e2974531830208581cc030206f709040fb4880909820c2415c82a0e4e136410143cd8a0c14d4290891481521bca181470b8dc90b6249641ae048508ec0b444c98d6918da1eb83d607af24ac4940402847107d202805e88cbc1de23fc84e6001709641e2c7ed86b31a86328c5230a4c198228808ff1200240c48349088cbe⟩,
⟨338,0x36440fe07e03e01ca0e104982000c203e014807c03a019,32,0x13d026c80cd8405141829805350a42151a2a4491492510858495c0e58cbc1fe42730259078b1a86328c5230a4c043a283c510120d242232f8660835c⟩,
⟨1137,0x1bd7d91038412606100f8074032008,12,0x80410b4929925120b212c83c58d43194648349088cbe⟩,
⟨160,0x6c881ca0b7049818406c01f,62,0x4f4019b136410145060a6a14842a44914847103f22dd87f88a63198c37242d8815206b80f2c23b0c9e198a457c8a3913b1dec26744cd8ef724723bd43da07b80f721ec054a80a024002880903120d148c48445260cbe193432c065e0cc11d383bc47f909cc1fdc005c259078b1fb61acc6a18ca3⟩,
⟨338,0x6c8f4d810007c83941c20b7050024c0c2018,29,0x5c113fc190849b0cb212583fc02e492490b624784926913f227834cc65003cb24002880903078b1d383bc46a18ca3002e48a48060ff2⟩,
⟨4688,0x8003e41ca0b7052828012606101b00a403e018,50,0x2b601af039a1d2c2e6821c09901e744d11200152412fc1e58eab14cc34cc4018eb524921a609290dd60a8a3a7077889cc241e484865d8017201a420088b922920183fc87fb0a4b242248340a90fdb0d66487805005dc0b921e2c6a18ca3⟩,
⟨4694,0x6c8f34410007c83941c20b8052028012607203080f8052018,26,0x4ff09861fe017043ce12490c842a388f08cc7248444fc89e0d3319400f2c64d0cb01de240307f90ff60b921e2c6a18ca3⟩,
⟨4695,0x10007c83a01ca0bc05b828012606101b00a403e018,63,0x27f873b866e13c628b0241074b09901e741da0a92198a3aac533099513323ad474d92012408426888b85c90f1626884e6100d245240305068a1e2400495800b920f242432ec7f90a43149648449068152243c028065e11d223bc45246640ca02278331c7fb0cb01d383bc49280c9a1fb61acc6a18ca3⟩,
⟨4695,0x8003e41ca0bc05b828012606101b00a403e018,51,0xc0b480f9099817044fd92570b9a200c34c11de198e0cb85e88c9a196032f02591080213429c07fb05c90f1608704d10a1e2400495892800171d383bc490792121976292c908920d02a43f6c3598d43194648784e6100d245240300500ff2⟩,
⟨4697,0xdd5e6901f80f906c82f81740b704e024c0c203c01d80d803e018,21,0x36a0e740cdc393042c09202a481da069e1a6612c87ed86b320cc4440914879c151c1e2c6a18ca3⟩,
⟨4688,0x4001f20e505b828012606101b00a403e018,65,0xc891cee0b406f783c90d4432808ea1170228047808f1124924b227ec4ff05be0b820bc426e8a8e1caa1ec83db8ebf1ad83b4c3a31257143c480092b12500b9232706580cbc15402f4458c8e9c1de24804902120f242432ec00b84b20f164268914900c1fe429c05259211241a05487ed86b31a86328c90f00a0⟩,
⟨4695,0x2000f907282dc14a0a004980d8050018,19,0xf2c69992001d6216bc9290dc91bac3a70778920f242432ec7f90fdb0d66350c6518ff6⟩,
⟨4697,0x8003e41ca0bc05b828012606101c00d803e018,60,0x249627f833709e309041d2c264079d07682a486628eab14cc26544cc8eb5249a388c4d105af143c48001e58ca02292477889e0cc8198e3268658078b1d383bc44e612012408483c9090cbb002e403484d1117245240307f90ff61496484490681521fb61acc6a18ca3243c028092b9250⟩,
⟨4698,0x1bab08003e41ca0be05b828013209304001f406c01f,24,0x9762a484960eab14cc492435311e122d644fc89d8d33194032706580e9c1de2005c7ed86b31a86328c88b9229⟩,
⟨4698,0x4001f20e505e82dc14009303080d803e018,25,0x6051bca388c72a85af24000f2c92d079c151c1ec83db8ed30f163bc46a18ca3241e484865d900c01403fc892b9250⟩,
⟨4688,0x2000f907282dc14009303080d803e018,53,0x124b1c1427f84f1874b09902a487558a66132a3ad49268e23134416bc50f12000796328038291de22784964663925a24ae49405259211241a05487fb0c9a19601e2c74e0ef11398483c9090cbb002e3f6c3598d43194648788069117245240300500ff2⟩,
⟨4695,0x1b2307c03c81d4078,4,0x1426282451e9220⟩,
⟨4697,0xd9184001f00e807283641780b70528280132093039018406c029,43,0x17542eb8e7c1bd806bc6f78ab40ae207e47568b6723d247488ad113c1d9c32c4375099912442c6474e0ef113983fb87ed86b3210048a4806079b24ae3fc82ee05c90f16350c6518dd80a8a375c5218cbc⟩,
⟨4698,0x6642000f807282f016e0ac0540280126036,18,0x6f60d9b15682f288bd8ead22b244f489f913b16322f4474e0ef11a86328c7f90fee⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨4697,0x364610007c03a01ca0bc05b8294140099049818406c029,22,0x37e8a49149049644910c9e24b4373474e0ef1220648a4806079b24ae3fc865e05dc0b921e2c6a18ca3⟩,
⟨4700,0x364610007403941c20bc05b82c01480a004c824c12208003c81c80e0038,21,0xc9e228024888eb06ea1cec3fdc7fa124b191228c45218cbc0f163a707788d43194627308060ff2⟩,
⟨4701,0x6c8f34410007c03a01ca0bc05b828013209303080d8052020,39,0x3fdc92587991912245450186fd149a29245240a1324b80b402e082f10cdc496092c8aa017a22c6474e0ef1002e3f6c359909a220648a4806079b24ae3fc865e05c90f16350c65191fe⟩,
⟨4701,0x36479a208003e01ca0bc05b828012606101b00a4040018,35,0x397855a0d9b0cdc3ab48bc115a24b033186590dd61fe249741e58b19193432c074e0ef11fdc005c7ed86b3213448a4806079b24ae3fc865e05dc0b921e2c6a18ca3⟩,
⟨4702,0x364610007283641780b704981e40e40680338184070036,26,0x7518a920d4c45b04f40a661962243c3750999124432706580e9c1de227307ed86b3220648a48060ff20f361e2c6a18ca3⟩,
⟨4703,0x364797608003b01d00e507082f016e0a004982000f20720350160052020,31,0x31a84ff02d01d4617041788a9209b227a03a1890f0dee2a805e88b191d383bc400b909a220617243c58d431946175c4d109cc201a48a48060ff2⟩,
⟨4704,0x6f5c100079033816408203e01800a4048020,9,0x7010ada137029290802134440c2e485d7⟩,
⟨4697,0x6c8c2000f807403941780b7052828012606101b00a4040018,51,0x39783150c6a0bea27f816805b40b641704178926024be0f2492c8dcd1bae15145500bd116323a70778920c2402481000b8fdb0d661e6c92b8cbc0f16350c65189a2149648449069206243c2878900125d241e484865d89cc201a48a48060ff2⟩,
⟨4698,0x33210007c03941780b70540280126036,8,0x156838e8756915924b444ec58c8fee⟩,
⟨4705,0x364797608003a01ca0bc05b829014009304001e40e406a02c00d8052020,31,0x2f28353116c1990393453312421fee497c48786ea17a2326864e0cb01d383bc47ed86b3220617243c58d431946175c4d109cc201a48a48060ff2⟩,
⟨4704,0x37ae08003c819c0b204101f00c0052020,5,0x53f24c0136484d05c9⟩,
⟨4697,0x364610007c03a01ca0bc05b828012606101b00a4040018,62,0x3910a8e0dcc3fdc531924b190427f816805be0cb81704178866e24c024bc40189191038498492c8cba15402f4458c80171fb61acc3cd83c9193c49682ee0e9c1de249782eb89a2143c273080692292018292c908920d240c480092e921e0b921e2c6a18ca324ae32f09009204241e484865d8ff2⟩,
⟨4697,0x1b2308003e01ca0bc05b828012606101b00a4040018,21,0xd9b1bd8397855a0ead22f045686630cb21bac3fc492c8b19193432c074e0ef11a86328c7f705dc⟩,
⟨4701,0x364610007e03a01ca0be05d02dc1600ac04981e40e407003080f006c029,40,0x1cf839ac8ea0bc522dc45b054906a6144e27a053307390e0224542eb89fe0dd426885e88c9c19603a7077889cc1fb61acc8069103222048a42e487a10f361e2c6a18ca314ba2a388060ff2⟩,
⟨4704,0x2f00fc075038412607903a01cc0c2038,8,0x122a1bf44a18a490f361e2c6a18ca3⟩,
⟨4697,0xd9184001f00e505b828012606101b00a4040018,44,0xb7e1c88401873a12583d2448a881c24ba27f8375126014ba17043d08a8e09b21ec83db8ebf1c843b4c3a312590b923bc44e612121976005c7ed86b32134440c888122920181e6c92b8ff219781e2c6a18ca3⟩,
⟨4701,0x364610007c03941780b7054028012607203080d8050018,30,0x413080324bc327464f03cb2400268892d05af0b3616c474e0ef11398483c9090cbb1fb61acc806922920181c1092b8ff219781e2c6a18ca3⟩,
⟨4702,0x364610007282f016e0a4050024c100079039019c0b0020,33,0xe411c942f28751922e0cdc47b826c91e31990332c3a186c01fee1bdc3750cba17a232686580e9c1de2273000b909a220648a48060ff20e081e2c6a18ca3⟩,
⟨4705,0xdd583941c20d805e02e01480a004982000c203e01c00c0040018,25,0xd76198a0ed064f1149227833209210ff7151c120826e8c9a19601e2c6a18ca324024810907921219763fc884d1229⟩,
⟨4706,0x375619908002f016e0b0052028012608003c819c0bc03e,23,0x277c380874b13d02a487518d9b14c645ec663913f227832686580e9c1de2440c88b92290e081e2c6a18ca3⟩,
⟨4707,0x1babce8e5d82000f807403941c20c905f02f01700a9050024c100072030816c070031,24,0x5fe1c8816886e6151c2e6c7fb8a63247e48b8907921219763fc86e4866e0cb81e2c7788d43194648449069206⟩,
⟨4705,0xd9184001f00e807283841780b705482801260720338184040018,56,0xbc018bc30c87230e961d384f40e2f15243a787518e5e24c624bc464121110064834903120007920f2c64f12620cdc498447d891711c02070491125e197032e865c8e9c1de24804902120f242432ec00b921e222e48a4806079b0e08495c7f90cbc0f16350c6518dc9⟩,
⟨4706,0x8003a01ca0bc05b828012607203080d803e018,39,0x19b891712581fee480075187a1143c12f04d112611b92497474e0ef11398483c9090cbb002e3f6c359900d2134445c914900c0f364964259070424ae49400500ff219781e2c6a18ca3⟩,
⟨4707,0x3757b2408003941c20bc05b82801260790398184050020,32,0xcdc48b892c0ea31b92480054905b1240c1d3490689171fee484437e9260149629245240e9c1de23fc800b909a2206445c914879b0e081e2c6a18ca3⟩,
⟨4701,0x2000e505e02dc14009303080d803e018,47,0x278c3a589e813442a4825e0ea31b3637a47569178098c33185178cb212583fc46e4926224ba290c9318c9a19603a7077889cc1fdc005c7ed86b3243c403488b922920181e6c92b8ff21978496492800a009641e2c6a18ca3⟩,
⟨4706,0xd9269b81740ac054024c0fa07b02b0150058028,12,0x125e1c884640574242218f890685a90b6232e065d0cb9⟩,
⟨4707,0x36460e505e82e015c0a004981e40e4061,21,0x76024002f2c72a8bd1241e484865d8dd212441ba84e60ed31de240307f907040f361e2c6a18ca3⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨4688,0x10007282dc14009303080d803e018,58,0x2758722100628bc4960e170c0a379493192620c001ce839c88fb122a238040e06ea1486498052e8a8e09b21ec83db8ebf1c843b4c6e9074624ba1c1092c879b24ae494065e0e9c1de2273090792121976005c259078b1fb61acc6a18ca3243c42688819110245240300500ff2⟩,
⟨4701,0x36479d108003e41ca0dc06c02f016e09303080f0040011,33,0x11de249232c44fd8a8e0f34137426c82f10b9216bc9268a7019781e2c74e0ef11a86328c00b909a2452403050f120f242432ec7f90a4b24224834903121e⟩,
⟨4688,0x80039416e09303080d803e018,63,0xda837b8338122e251c139814a0006023421602ff09041e6c382125724ba26885259211241a287810e1206090a480016883b407920f2c4c98d6918da36c469107ae24a00cb85e88cbc1de227309009204241e484865d801709641e2c7ed86b31a86328c90f100d20cc41b484d1103245240300500ff2⟩,
⟨4708,0x1b7ed9184001f20e505e02dc1500a004982040c2036,19,0x494875a8ca71d563a8c7f80a9214621e743cd078b1d383bc46a18ca31fdc40307f90ff6⟩,
⟨4709,0x2000f9074039416e0a5050024c10007203080d805201f,40,0x100608740f201cb035e277c2b6074b0990268854904bf1d56299875a869824a4151474e0ef11398484865d80171fb61acc8069080222e48a480600a01fe40fa4928078b1a86328c7fb05dc⟩,
⟨4709,0x10007c83a01ca0bc05b828012607203080d805201f,53,0x66e09ba39dc5470a311d9e278c5160a7d0e961d3826409a2152412fc7558a66132a266475a8eb123dc47788e90ccb198e499464d0cb01d383bc44e6001709643f6c359900d2134445c914900c1fe40fa4928078b1a86328c7fb12640bb8290c65e00a0⟩,
⟨4709,0x8003e41ca0bc05b828012607203080d805201f,33,0x1200043849600fd85c1146237587f809f924ca49902ee0e9c1de2483c9090cbb002e12c87ed86b3213448a480600a01fe40fa4928078b1a86328c5218cbc⟩,
⟨4708,0xdbf6c8c2000f907282f016e0a004982040c2036,17,0x122e1d4638286e48a92146249903ce879a0f163a707788d43194640307f90ff6⟩,
⟨4710,0x8c04001f20e505b829414009804980d805001f,23,0x7f4491120010063ac434c02110b5e16c49290dc91bac3a70778920f242432ec7f90fdb0d66350c6518ff6⟩,
⟨4708,0x8003e41d00e505e02dc140093039018406c01f,53,0x66e09ba492c5470a311d9e278c53e874b0e9c13204d10a92097e3aac533099513323ad475889cc002e12c87ed86b3201a426888b83e90f1649905218cbc23bc331c8f70ccb24cc4994207125020b248a480600a01fe432686580ff61d383bc46a18ca3⟩,
⟨4708,0x4001f20e505e02dc140093039018406c01f,39,0xfd01050803146208442d785b11fe038a84fc92640d304778663926624ca290c64d0cb019783a70778920f242432ec7ed86b320b248a480600a01fe410381f492500f16350c6518ff6⟩,
⟨4709,0x4001f20e505b828012607303080d805201f,32,0x248449488ef07992492246c48a892224a6072c2ee0e9c1de212c83c58fdb0d66350c651905924a024b049b122920183fc810e920d2422292c90f00a0⟩,
⟨4709,0x2000f907282dc140093039818406c01f,25,0x80503fa3d18491124d0b624994900021d240c48349088a4b1fb61acc6a18ca3243c4164914900c01403fc82071250⟩,
⟨4710,0x6eaf5399a206402f41500930308160040019,17,0x304180560056823006b811d81970bd120b248a41f4878b1ad83bc46a18ca3⟩,
⟨1694,0xf9072836417a0b704981c80c205801b00a403e019,41,0x74c13c81c9838f85ee2400499826409a2152412fc34f0f461398483c9090cbb1fb61acc80691171d7e1edc3ce05dc0b6413745470ed31de2005c84d1229201802807f903e909641e2c6a18ca3⟩,
⟨4711,0xfc84001f20f107282f416e09303080d805201f,45,0x5bd0e3e13206448a921cee3aac5330def0d4c1a888ea0caf22e047808f10c9c19603a70907921219763f6c35991170f6e1ec83ce04dd151c3b4c7788017213448a480600a01fe40fa492804b20f16350c6518ff0⟩,
⟨1694,0x4001f20e505e82dc12607203080d805201f,27,0x1a784910eb124ce3fc051885c11d383fd85218cbc09ba2a387698ef1002e4268914900c01403fc81f4925009641e2c6a18ca3⟩,
⟨4711,0xd9269b82380a804e024c0fa06101e00a003e019,19,0x10b419b892f09200d7027684762422480090685af0b6232e8259040e07d21e2c6a18ca3⟩,
⟨4712,0x11807503a01900bd05b82a412605801b008003e019,27,0x494c0fc880316ec07f48af920004342f2c72a8de50c0a2f4474e120f242432ec2070dd21c843afc3db87b21de21e2c6a18ca3⟩,
⟨1694,0x10007c839416e0a0049818406c01f,31,0x388c9340f4612444934933869e151c35b0769874624c84994778920f242432ec259078b1fb61acc6a18ca3243c41648331229201802807f91250⟩,
⟨4708,0x22008003981780b7054029c140093,11,0x366c6f60e5e15682c6474e0ef11a86328c8ad1178⟩,
⟨4709,0x44010007c03981780b70540280126036,14,0x7d40ea30d461a8893211d822d832e464e0cb01d383bc46a18ca3⟩,
⟨4703,0x6c8f34410007603a01ca0e105e02dc14009c04982000f207202c00a4040019,16,0x396069010b035c24be11d88ff1059245240307f9040e07d21e2c6a18ca3⟩,
⟨4712,0x6c8f3a20e504982000f207202c00a4040019,21,0x36a0dee06644d101cb143c08704e6120f242432ec8069059220648a48060ff207d21e2c6a18ca3⟩,
⟨4703,0x6c8c2000f807282f016e0a004982000e405801b00a4040019,25,0x125f240032c89340d761bae32c492112650bb83a707788fee1fb61acc37509cc24ae32f08060ff207d21e2c6a18ca3⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨171,0xd9184001f00e505e02dc1500a004982000e405801b008003e019,40,0xa02ac23b015c06d435d84a812370dee32c490009a224ca08442d7859b1d383bc47f7120f242432ec7ed86b3201a41648819229081c1ba84e61257197840307f903e90f16350c651925f⟩,
⟨171,0x2000e505e02dc140093039018406c01f,40,0xcdc496091712001d46287825e09a224bc37240558ff70dd43a7077889cc241e484865d801709643f6c359900d2134445c914900c07d21e6c3c58d431946101492b869e01403fc865e1250⟩,
⟨4703,0x2f008003c81cc0b0038,3,0x1bf45248a48⟩,
⟨171,0x80039416e0a0049818406c01f,21,0xed301561ba892f84050f36495c34f0cbc1de227308819229201802807f903e924a01e2c6a18ca3⟩,
⟨1694,0x1b7ed9184001f20e506f037017c0bc05c024c102061,17,0xece19683fcc7f80a8e152428c43ce079d0f341e2c7788d43194640307f90ff6⟩,
⟨3252,0x8802000f907282dc12607203080d805201f,39,0x13302e089a2146212fc7f80eab0ae23ac435306a223bc45b064e0cb01d38273000b84b2201a420084d1229201802807f903e924a01ebc778878b1b6202ac6a18ca30d663fd85218cbc⟩,
⟨3252,0x2000f907282dc12607203080d805201f,40,0x146239d82e091d409ba478054712491bae32c46590cc7196832686580e9c002e12c884d1229201802807f903e924a01eb03d7078b1de236c44c8899301563f6c3598d4319463fd85218cbc⟩,
⟨1694,0x10007c839416e093039018406c01f,50,0xac815c0ae8000c17d82f701181208168847623fc480010885af19681a78521832e17a232f074e120f242432ec00b84b220b241b484d1229201802807f903e924a01ebc3d7078b132831b46b48ef113263f6c9268db10156350c65186b3⟩,
⟨1694,0x8003e41ca0b7049818406c01f,40,0x10961e3c6ea0dd717ea32c48cb118f199644a48ef11dd23c449244960a4b126c1a787fb0cba193432c074e121e245240300500ff20f5c1e2c6d88c6d1ad23bc44c980ab1fb61acc6a18ca3⟩,
⟨171,0x4001ca0b7049818406c01f,64,0x240047f850f02d0141a0c084fa0a311ce813644fc8743121e1bf47d40a660d4c47608e9116c19621ba8521925f080a1e6c92b869e132631b44c887ae0f581ebc05583e924a032e464e0cb019782a805e88b191d383bc44e60fee241e484865d801709641e2c7ed86b31a86328c84d1103245240300500ff2⟩,
⟨160,0x1ca0b7049818406c01f,36,0xdda27a050689a213fc290c3a68a5d09901c105470a920978495c77b0ef41dee3bd454a80ab222e440c8069229201802807ed86b319781e2c7788d4319463fc84e60017⟩,
⟨171,0x375610007c83941780b7054028012607e01e00dc060020,25,0xab41bd832a88af1170249047808f112361b9a37586538b191d383fc87f706b60f163fd87518ef11a86328c7558a92⟩,
⟨1694,0x6eac2000f907282f016e0a004982040c201f,20,0x23bc48d86638e231b9202ac33107400f3a32686580e9c1de212c835b00a00f16350c6518ff6⟩,
⟨3252,0x6a682000f907403941700a004c824c052009,10,0x92491e11a5a44fc4028b67039a07e410e920d⟩,
⟨4688,0x1bd7d3604001fa0f907403941780b7052828012608001b80a4040008,25,0xebc23d4478c8bc11771b363aac72f0eb50e5c1cc092405bf0cdc06ac6e68dd70a8a1e2c74e0ef11a86328c7fb120b⟩,
⟨4712,0x6eaf53410007e83e41d00e505e02dc140099049818405201f,38,0x2380482172019b86cd8c450dc834b475a8b67193c45248ef1178227833206639250196832686580e9c1de2005c25906b601401e2c6a18ca31fec4800903120d213448a434f05dc⟩,
⟨4688,0x3757a9a08003f41f20e807282f016e0a0049818405201f,27,0x47789248cc7124449400bb81cb079649a064d0cb01d383bc425906b601401e2c6a18ca31fec08749001206241a4164914869e⟩,
⟨4712,0x37560f907b82dc10007d03080f807601f,7,0x1c7c2640a921d56299888b9229⟩,
⟨4688,0x1babd4d04001f20e807282f016e0a0049818405201f,25,0xccb2490478875a92680b7e19b82578a8e24a032686580e9c1de2005c259078b1a86328c0500ff6241a4268914869e⟩,
⟨4688,0xdd5ea682000f907282f016e0a0049818405201f,31,0x1c8c25c85bf152406f065581cd24c845b04028cb212583d284fc92500bb81e2c74e0ef11a86328c7f90fee002e268037280a0043a48348401229⟩,
⟨4688,0x6eaf53410007c83941780b7050024c0c201f,43,0x11d8662848212a019b827f0d9b0dbe1b9075a914923bc45e08b6114e12443320663924d1c4637242d892500d3c437484d1229193432c074e0ef1002e12c835b078b1a86328c37280a01fec4800903120d⟩,
⟨4713,0x2000f907b03a01ca0b70540294140093,18,0x55a0dec195445788b8124823c0478875a8b191d383bc46a18ca31fe43fb87fb0dcd⟩,
⟨3252,0x353410007c83a01ca0b8050024c052009,7,0xf2c65a01cb043a4800903120d⟩,
⟨4714,0x6ea42000f9074039416e0a5050024c0fc03801800a404c008,7,0x2a448400eab035a49a42a285dc⟩,
⟨4715,0xdd4ea682000f907883941780b7050024c0fc06701b80c0052020,35,0x34b4622817718f841649170a910dc824886558eb51d6249908ef116c198e49a865a05580bb832686580e9c1de23fb835b078b1a86328c7fb021d240048189068ff0⟩,
⟨4716,0x1ba9dbe6a682000f907282f016e0a004982040c201f,31,0x36d436f1160245c331c7050dc90b6249ac7f80a300cc41e743cd0c9a19603a7077884b20f16350c65180a01fec26c85060ff21440483466089cc⟩,
⟨4714,0x1ba9d3604001f20e807282dc14a0a004982000ce06101800a403e008,21,0x74b222218ec83d0622099006b4379926a002e12c835b078b1a86328c2ac00a00a8a299893485dc⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨4714,0x6ea76f9ac608003e41d00e505e02dc14a0a0049818405201f,59,0x436c2a704fa0b9a1f8026108051112320c4600f78145839d873e092223a83ac48bd0a3005a049206cd85c1060619b893506e414cc49a46eb8aa017a22c64259078b13401b947fb120b23fc4800903126c0bb8156005009b214183fc8510120d1982273065a12111d383bc46a18ca3⟩,
⟨4717,0x6f5f4d80b7040010407c03701800a4040008,5,0x53f09b206ac84d06b6⟩,
⟨4718,0x36f9a9a11003e41d40d9058828013209304001fc0ce05e01f00dc052008,19,0x444435c907a140206f063e05cd188a2014696921d19823bc46a18ca3144048342ee066e⟩,
⟨3252,0x1ac608003e41d00e505e02dc140093039018405201f,57,0x37a0a7a421c92a1053072005dc1e5926e09902a44936866e245c1b90533092219563ad4758926423bc45b0663926a196832686580e9c1de23fb800b84b20d6c1e2c6a18ca31fec0874900120624d829182ee0558014026c85060a4224a032f07f90a20241a484466089cc⟩,
⟨3252,0xd6304001f20e505e02dc140093039018405201f,44,0xd7213208888a9120f449b465582010b820734932116c140220146590ff01e9427e465a05dc243a3a707788fee002e12c83c58d431946028010e89b214183fc8510120d139849b05211250197848445230cc1⟩,
⟨4714,0x6f5f4d8080028010406e030010007c022008,4,0x506061884d104c⟩,
⟨3252,0x6b182000f907282f016e0a004981c80c201f,66,0x86d911509f41ae82640a9124d429f41890d36140207e41688bc11c1419b85ba85a5245c1b7c75586e41d6a47788bc1160124433186640cc7249a388c6e485b1196849b04d90a0c148449405e88c9a196032f090e8e9c1de23fc84e6001709641e2c6a18ca313401b940500ff6148c330451011fe240048189069211⟩,
⟨4714,0x3757a9a07c83d01d00b704981f807803701800a4048020,29,0xd2d16d420141e581cd039607e40d68571195645c08a011e2210048d854912291934327074e0ef10d6c1e2c6a18ca3043a4800903120d⟩,
⟨4716,0x1a9a08003e41d00e505c024c052009,16,0x228047885b512491a5a20141e581cd039607e464d0c9c043a4800903120d⟩,
⟨4718,0x1a9a08003e41d00e505b82c014a09303f01c80e003c01b80c0052020,39,0x37bc55a0e7c195647508af117023c0478875a8eab152242000d809b214602830521126a1bae151458c8cbc1fe427307f706b60f163fd85230cc1144048342ee126c1d383bc46a18ca3⟩,
⟨4718,0x1ac608003e41d00e505e02dc126081039018405201f,44,0x1e083c486db0dbc1cec3b387f98a300f3c290875592361d6a3ac48f7118023bc47486658cc9198e49b833107400f3a1e6865c0c9a196032f074e04b20d6c02807fb0a46198248443d60cb41de21e2c6a18ca3⟩,
⟨4719,0xce8092814208003901a80ce06403080f806e030014809003e008,12,0xc8642580d0907c06ce06c092a06f309641ad83c59200⟩,
⟨4718,0x1ac608003e41d00e505e02dc12607203080c005201f,47,0x29981bd0eb5210e057c8ef10940006331c26c80ea0a7a151429f926f0ab026c85060a42245249b41970bd1193432c065e0cc11fe4273000b84b20d6c02803c58ff6240c288010e920d196849b09088e9c1de2350c651926e⟩,
⟨4718,0xd6304001f20e807282f016e093039018405201f,41,0x130912089c19c103c20c24150054818f06b80e401e58c6008580b4015b85bf0b640c0c937126c15402f4458c8e9c1de2005c25906b601401e2c6a18ca3241647f89001206241a484465a05dc⟩,
⟨4720,0x3c01d409304081c80d406803080dc052008,14,0x9149080148406f050086620f3432f090e8cc10f163bc46a18ca3⟩,
⟨4719,0xce803a814209304001c80d4068032018407c03701800a403e008,13,0x53f09b249bc84b09a320f841e80de04b20d6c1e2c6a18ca3⟩,
⟨4718,0x6c882000f907282f016e093039018405201f,46,0x23e83f424520f2c5210c6014020b4015b85c1060649bc93801cd100a3fc07a509f924dc177065e0aa017a22c6490e8cc11de23fc84e6001709641ad8050078b1a86328c9058a20043a47f89001206241a484465a0cbe⟩,
⟨3252,0x364410007c83941780b704981c80c201f,24,0xdbe3ad46da91de22c0331c7118dc90b6249b83d60cb4241a484465f0c9a19601e2c74e0ef11a86328c0500ff6⟩,
⟨4718,0xda96c8c1f20f707502dc100072032018408203e01b80c005201f,18,0x4ef85260e9613204d10a92097e3aac5331080222e14fc26c86b6213448a480604b2⟩,
⟨4719,0x2000f907b03a01ca0bc05b82a0140093,11,0x331c8ef12691d6a32686580e9c1de2350c6518ff6⟩,
⟨4720,0x8003e41d00e505e02dc140093039018405201f,37,0x11d41cf845e86eb8a2c1462366c917074b099017043370a9224dc3aac3720a6624de1a783c58e9c1de2350c65189cc002e02807fb1225148632f088b9229201832d07f905dc⟩,
⟨4721,0x36fdb2308003e41d00e505f02dc1600a804982040c201f,35,0x37bc55a0e7c19e847508af117023c047887558ff3246c2a385490a310cc41d003ce079d0f342c6464e0cb01d383bc47f704b20d6c02803c58d4319463fd88060ff2⟩,
⟨4722,0x1b2308003e41d00e505b828412607203080c005201f,52,0x796075832182c32400178031f01ad156815c467a115e22e0478875a86070a7e49b826c04d9163232706580e9c13983fb890792121976005c25906b613401b940500ff6244a420084d122920183fc893887ac0f5e3bc43c58d43194617705218cbc⟩,
⟨4723,0x1b23d4d04001f20e807282e014209303900dc05c02c014809003e010,32,0x7960e40630037e05a006e02ac11fe134448002f08a20240c49b09068aa017a22c6477889cc0d6c1e2c6a18ca3244a290c65e1080211a48a48060ff2⟩,
⟨4724,0x10007c83d81e80f107603a01cc0be05b82c0150093,17,0xdef156839f067a11d422bc45c08f011e21d6a2c6464e0cb01d383bc46a18ca3⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨4723,0x8003e41d00e505e02dc14a093039018405201f,66,0x2de871f185e2a386108ebc178847a88f18d3b23a447448eb08871cf829f444c8a2c0e9c1d2c26409a2152412fc36f8eab14cc49d09398dcd1bae15145e88cb01d3827307f7120f242432ec00b80a01fec489488b922920183fc893887ac0f5e3bc42ee02f10b6416d051885c124e449c03c58d43194632d05218cbc⟩,
⟨4720,0x4001f20e807282f016e093039018405201f,45,0xe77118028b027d074b09902a487558a6612443ad475891de23a4331c9398a310b8249c893887ac0f5e49c064d0cb01d383bc400b84b20f16350c65189a00dca02807fb0a431978437488b9229201832d07f905dc⟩,
⟨4718,0x2000f907282f016e093039018405201f,45,0x4fd12a024887670eb4151c49b826e91ee0b821e6826311de199628c44960cb21fde37587f81270193432c074e0ef11398005c25906b60f16350c65189a00dca02807fb1225148632f084d10dd2452403065a0ff2⟩,
⟨4720,0x2000f907403941780b7052828012607203080e805801f,26,0x31d874b09902a484d10eab14cc15d02cd92691b92273090792121976005c9128a431978445c914926e0d3c403065a0ff2⟩,
⟨1694,0x8003e41d00e505e02dc140093039018406001f,50,0x2bc0a310c761ae43a584c813442a4825f922e1d561b905330eb523bc331c938060709b0136434f0c9a19603a7077889cc2418483c9090cbb002e12c835b078b1a86328c4d006e501403fd89128a431978426888b9229201832d07f9126e⟩,
⟨4720,0x6dfb64610007c83a01ca0be05e02dc160093040818406001f,20,0x198e47786e4923624e21d003ce8c9a19603a7077884b20d6c02803c58d4319463fd88060ff2⟩,
⟨4721,0x2801180728294142093040018406e03001600a003e014,26,0x1813f034202501e5864305864800108857f1b9237341970bd11de24828906120f242432ec7f904b20d6c1e2c6a18ca3⟩,
⟨1694,0x4001f20e807282f016e093039018406001f,53,0x63b0ae81d2c26409a21b6a2a4825f86df1d56299875a91de22c0331c938860706ce136026c92700f581ebc34f0c9a19603a7077889cc241e484865d801709641ad83c58d431946268037280a01fec48945218cbc20b2426888b9229201832d07f9126e⟩,
⟨4720,0x8003e41d00e505e02dc14a0a004981c80c201f,41,0xe7c146228b035c91d40e9613208bd0a921b36268875586e414cc166c9348dc91bae3a704e6120f242432ec00b80a0244a290c65e11172452403065a0ff224dc19b8331069e1de21e2c6a18ca3⟩,
⟨4720,0x4001f20e807282f016e0a004981c80c201f,16,0x1d6a1b908ef122e198e49c064d0cb01d383bc46a18ca301403fd8337069e⟩,
⟨4711,0xdbf6c8c2000f907b03a01ca0bc05b829414209303080c405001f,49,0xa8e1da2499c53e83cb082c318021604930d080b4015b8656060447a851891de24e83ad45500bd116323a707f7001713401b940500ff61ff04198914900c0cdc19703d78ef10f16350c6518dd723fc48002d78dc9241e484865d8ff2⟩,
⟨4711,0x4001f20e807282f016e0a504981c80c201f,65,0x3030e380b4438f8c2f151c308475e05a923d4478c69d91d223a2475873e0887146229f444c8a2c0d721d383a584c815241b7c7558a6624ce47f890009a2241a16bc2cd85b11b9237346eb8cb01398483c9090cbb002e02809128a431978445c914900c19683fc8937066e0cc41a783d792701de21e2c6a18ca3⟩,
⟨1694,0x2000f907403941780b704981c80c201f,46,0x73b88c0146228b027d06b90e9613204d10a92097e3aac53309221d6a3ac48ef11d2198e499c331066e0d3c32686580e9c1de2273000b84b20f16350c65189a00dca02807fb1225148632f086e91172452403065a0ff2⟩,
⟨1694,0x10007c83941780b704981c80c201f,46,0x75a09221d5613e8549080e0d721e684d10803098c4778518859b0b6224b06590ff01c543d2834f126e222e4374914900c19683a7077889cc241e484865d8ff2002e12c83c58d431946268037280a01fec48945218cbc⟩,
⟨3252,0x1ba9dbe04001f20f407503a017a0b704982040d4061,22,0x65a8e5d23de478c65791dd23c43ad47558a010f3c1e6890e8cc11d383b4c75f87b70f163bc46a18ca3⟩,
⟨4711,0x1a6c08003e41d00e505b824c0e406101800a403e008,41,0x37a13c2057c0de000320f8421c075053d212c425037984d9196815604d90a0c148419081970bd119783bc47f909cc002e12c835b00a00f16350c6518ff6148c33043a3069e144008749001206⟩,
⟨4718,0x375610007c83a01ca0bd05b82bc12608003080ec03e01a,32,0x1bde3b8065511ef22e047808ee91e215243ad453e872624d0105854712291d383fc800b8ff60e8c3b4c72107b70f163bc46a18ca30d08268037280a0⟩,
⟨3234,0x1ac608003e41ec0f1074039417a0b7057824c122080033818405201f,57,0x10a821b2072427d89220fc013082e68ca21112201454c8c88173a23005ac8bde091230e86038855195444a48919170226a45007b791e023c449d075a8b191fe43fb825909a00dca02807fb0e420f6e1eb83d9078b08ec4800903120d1ad8177093612111d383bc46a18ca3⟩,
⟨4720,0x358c1f008003c41d00b004881fc0de067,5,0xc88111239dc44c8a2c⟩,
⟨4721,0xdd4eb183e010007e03c41d00b004882000fe076033818407c03c01d80c803e01a,8,0xe4c10445469112222e1d2c93804c8⟩,
⟨4722,0xdd4ec881fc0fc04981f80ec06101f00f0076037019009803e01d,18,0x461839b06c41c881bd033709201058846906615022a4425906b60f16350c651842c⟩,
⟨4723,0x358c23105f02c015e0a604881fc0de067,5,0xc2f1112309844c8a2c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨3234,0x6c882000f9074039416e093039018405201f,64,0xe4c10445469112222e1d2c93991d624e2132093906df1d5629986510558136428045060a4224dc10b034205f705a016fc2d905c105e21988933926c19782a805e88b19243a3a707f909cc002e268037280a0148c33043a30ed30f6e1ec83c58a2023fc11d89001206241a484465f0d6c0d3c3bc46a18ca3⟩,
⟨4711,0x6c882000f9074039416e093039018406001f,60,0x1b78289c8f007db0e723ad41aa08eb06c43aac4618a91098c131026404fd0920436c8858a8d2130425884a909a09b232d0521064219783a707f9001709641ad83c589a00dca02807fb0a4619821d186e90ed3144011d890012061ad81a787788d431946248892685b1194448349088cbe⟩,
⟨4718,0x2000f907b03d01d40e805e82dc152093,12,0x1bca32a8657917023c0478875a8e9c1c843bc46a18ca3⟩,
⟨4721,0x1babce8099c36c19e07c82f414c09304001840b0020,14,0x27f049021ba2a389148ed30f5c1e2c23b12001ad83bc46a18ca3⟩,
⟨4722,0x6f5c3e010007883a01c00b004001fc0ec06102f016007c020,7,0x39dc51608c00e9613e888b90dd⟩,
⟨4723,0x1ba9d6307c02000fc07883a01c00b004001fc0ec06703081780b004101f00c404001d,16,0x5a20c00938071f0e96444486b84fd09202a3493911fe240048189069211⟩,
⟨4725,0x1ba9dbe6b183e010007e03a01c00b004981fc0ec067030816007c03c01b80c403e01d,21,0x726151a1044889111708581a1035c8658146049cc2640cc10964483490886621de21e2c6a18ca3⟩,
⟨3234,0x364410007c83a01ca0b704981c80c201f,64,0x614201416884f91a5a1d88248047d21ba2a04548927513642830521127123a645ac8a6916122be36d436f8eab14cc49b83311267124449342d88ca208ec47f89000a20240c48349088cbe19783a707f909cc002e12c835b09a00dca02807fb0a4619821d186e90ed31ad81eb83d9069e1de21e2c6a18ca3⟩,
⟨4711,0x2000f907b03a01ca0b704981c80c201f,76,0x80c21541da0865092013ec64f08c012443dbc73b927224e828c449786b909761b4426409a2152412fc7700def196a32a88ea11ef23c632bc8b8114023c047748f1126e1d6a32e874e09cc1fdc4804902120f242432ec00b84b213401b940500ff6244a3fe05218cbc1c8435b075f87b70f5c1ec886e911724521e70547100c19443fc8769869e1de21e2c6a18ca3⟩,
⟨1846,0x6bd82f816008003e81d40e807002f814009c04981f40e406a030817807803a01c00c4052020,18,0x27e8736092013b423b1211240048342df05bf1de2483c9090cbb0f381e2c6a18ca3⟩,
⟨4721,0x6eaf4dd9fe06082f415008003080c4050020,17,0x73906d4124011804760c00098090005800b5e1d187210d6c151c3b4c8881229⟩,
⟨1846,0x10007c83a01ca0b704981c80c201f,65,0x11d324e445844910db5249a49c439b0a31125e29f435c920909761d3826409a20e382a4825f92680dbe3aac533126709ba1e7088b911021ba426854712292018328865d0e9c1398483c9090cbb1fe4005c25906b613401b9405012251ff0290c65e07461ba43b4c6b60ebf0f6e1eb83d9069e1de21e2c6a18ca3⟩,
⟨3234,0x1f80f004982040e4061,10,0x5210a8e14601e703cd0cbc19821e2c6a18ca3⟩,
⟨4711,0xf0075032015009304001c80d003e01e00dc060020,20,0x40216c410e8805241a28c09088a42197e41f091490962134136465e0cc10d6c1e2c6a18ca3⟩,
⟨4725,0x34d80fc07803a81d20e0054027012607201f00f006201f,23,0x1c884960416151c48a42160684148411d82df8a01240019842d88a20240c482c65e121d19821e2c6a18ca3⟩,
⟨1694,0x8003e41ca0b704981c80c201f,38,0x25c8722125819585471229146232fc65f1211241a49d49338ca21c463fc07a509f90e6c35b076987460d3c290c65e0ef1241e484865d8ff2002e12c83c58d431946268037280a0⟩,
⟨1846,0x10007c83941780b704982040c201f,42,0x6e48ccb24e847887558ff3151c48d85490a030cc41d003ce079d0f3432686580e9c1fdc12c835b00a01fec284c526892c245224d83d787ac24a04844525921e2018293034f0ff21de21e2c6a18ca3⟩,
⟨4725,0xce805002300a104982000c203e01b80c003e00a,17,0x15300060f2c04a03670c861364161832e17a23bc425906b60f16350c6519200⟩,
⟨4726,0x36a3a4008003e41ec0e807282f81780b7058024c0d4031,18,0x501866124e837246eb8ccb23c43ad464d0cb00f163a707788d4319463fc87f70ff6⟩,
⟨1846,0x8003e41ca0bc05b824c0c201f,37,0x74e09902a48755927624ea1cd83d607af24a01e2c7788d431946005c0500a131492292852690592134445c496122920183fc849b120b240c0874906921114964878526069e⟩,
⟨1694,0x4001f20e505b824c0c201f,31,0x124039d066208ec2a383210d6c1da61d1839b1200240c483488812112452292c806121e14982928524069e1de23fc800b86b601401e2c6a18ca3⟩,
⟨1846,0x1b22cd104001f00f4072838017c0bc05c02c014009303080c005201f,12,0x193e0f2c8d4913d24aa45e42a28d9b245c3bc46a18ca3⟩,
⟨4688,0x33a012808f024c0ce05e01f00dc060029010007c02200a,8,0x4e405280af800301360cb85e884ca⟩,
⟨4693,0x19a208c0284126037014807c02000a,17,0x18f03960d701c803cb18c00b4015b8aa017a22c6477886b60f16350c65191fe⟩,
⟨4726,0x2000ff07e83c41d00e505e02e0152093,25,0xf041e242eb07670b7623dc39cc8c011601b78332c6648cc71c14372465c0c9a196032f07788d4319463fc87fb8ff3⟩,
⟨4688,0x33a012808f0440126081033818407c037014807c02200a,15,0x6140a501401164000c928009b065c2f4425906621de21e2c6a18ca3⟩,
⟨1846,0x2000f8072838017c0bc05c024c10206101f00dc05201f,42,0x39b0c7c24aa0b409280aa017a22c643310ef11fee2a383ce11fe24002820826105920da42009148a6a14601e6810e89b2141828809069211197c28f452612571fe432f03cd878b1a86328c66089cc⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨1846,0x8003941780b704982040c201f,34,0x93b0e2c0b621cd85060a201460483451e92111d46293065f0a8e1524495c535079c0f3a1e683cd8cbc19821e2c74e0ef11a86328c7f9001713401b94050069e⟩,
⟨4688,0x6eaf4d810007282f016e0a8049818406001f,54,0x7640fa8178e32a87688dcd1bae2ad066391ea23ae45648b5913e227844ec5b68ff70c7c0f2c54704760c44072c0fc84dd09041364936909a24522c6465c8bd1193432706580e9c1de23fc87f7001709641ad8050078b1a86328c34f0736043a16c49001206⟩,
⟨4727,0x6f5c10007903380dc060029,3,0x16e48819080⟩,
⟨4728,0x83410007903380dc060029,3,0x16e487f907c⟩,
⟨4729,0x364410007282f016e0a8049818406001f,35,0x440883f87010a4c1d0c29f84d9212c49e036805d7136428305350a4224a016c4510120d2422293065f0cbc19823fc84e6001709641ad8050078b1a86328c34f0736⟩,
⟨4730,0x19a208003fc1ec0f407883b01d00e507002f016e0b0054028012601c,22,0x6f78ab41cf832a88ea115922d6302c8bd1177245c11bc6ce0b1919343a707f90fee1d463bc46a18ca3⟩,
⟨4730,0x66882000ff07e83d81e20e807283801780b7054028012601c,17,0xec81a6e2f146560e3c1cb649e85e88cb01fe43fb87fb8ff31d463bc46a18ca3⟩,
⟨4731,0x4001d00e505e02dc15009303080c005201f,73,0xc7c17f0366c6e68cc408e045ec6639148224a44fc89e0c9e0796101449106fd14cc49e823b127524003a8c50f04bc042c16ec4d11277193432c074e0ef11398483c9090cbb13401b9492b869e201a416484010f62206445c241074309b21cd87fb8a8e09ba426891480170d6c0280259078b1a86328c5218a4b24224834928100c1fe4487893c8cbc⟩,
⟨4688,0x2000e807282f016e0a8049818406001f,78,0x6ce0c7c152445ec168074b227e0a142630c9e04f424bc1e589df146224642028922069647f81a606f70abc1b4093a9200141a26882ba02110b5e166c93d8a431496181c3a1853f0d0a0d9c90884d809b2483488b910321344164928100d2452495c806121e24f232e865e0aa017a22c6474e0ef11398483c9090cbb1fe4005c25906b60f16350c65189a00dca028034f0736⟩,
⟨4731,0x34d81d80d4067033018c0a004601f00e807002f01700a9052024c10006101f00dc06001f,22,0x5bb01f9181806846620c9f08e011d893a9200043a481864d0ef109040d9c26c86b609641e2c6a18ca3⟩,
⟨4732,0x3539a6dcd106602f00b8054824c10007903a019c0c2037,12,0x79648b440184051244208437b86d00d6c1e2c6a18ca3⟩,
⟨4733,0xdd5e9b734410007282f016e0a9049818406001f,57,0xc0c198811c06cd92751d46287825e0216134449f023b09cc241e484865d900d20b2440c88b84820e86136439b113c22f049088938cc9229233207fb8a8e09ba426891480170d6c0280259078b193432c06e48e9c1de2350c65192570d3c3fc865e0a4b243c32f8908920d⟩,
⟨4733,0x375610007403941780b7049818406001f,74,0x72b8f781cec39f093b0ff30b0428c437686d00c7c28344d105e0143c480093e8a431496495c90f0cbe2422483493d9149224e47488e611a822c044f06640cc924843fdc54706070e86136026e84d92206426882c900d245232686580cbc1d383bc44e60fee24144830907921219763fc800b84b20d6c1e2c6a18ca313401b94050069e0e6c17706e49250⟩,
⟨4734,0x37afa6c07282e015209304001e40ce06101f00dc06001f,34,0x1680762050a0f2c13d040513be157837b834b0c441d0c29f868506ce136493a9103213441645500bd116323bc425906b60f16350c651821d23fc480090306d0⟩,
⟨4735,0x4001fa0e807282f016e0b00548280126037,11,0x36d436f1160245c49087fb8e9c1de2350c6518dc9⟩,
⟨4736,0x4001d00e505e02dc1600a0049818406001f,47,0x48bc75184bd0796277c20287010dee43fc84b04af151a49fc92d84b20d6c1e2c6e48cc224004818368127e136428305210a4c201832f07f90a20139848349088cbf14d449f4660869e24a01cd805000171d383bc46a18ca3⟩,
⟨4737,0x6f5b753a6c07e83e01ca0e005f02f01760b8052028012608003c81c40ce06101f00dc03e011,22,0x82c11161c9c1ae82028a9107963b2053e8c9f1a6c46a089e06c0248432c0259078b1a86328c9001206⟩,
⟨4736,0x2000e807282f016e0a0049818406001f,48,0x95e1bb8546928114600b447048e0a0b501ecc94004b20d6c1e2c4d006e50bb8372466111fe24004818368127e136428305210a4c201832f07f90a20139848349088cbf14d449f4660869e24a01cd805000171d383bc46a18ca3⟩,
⟨4731,0x34d81d80d4067033018c0a003e01d00e005e02e01520a4050824c10006101f00dc06001f,18,0x1c8027007960a0c8298643058649ec26c04821de212c835b078b1a86328c9001206⟩,
⟨4731,0x6a681fa0f807403941c00bc05c02a414209304001e40ce06101f00dc06001f,36,0x80a05dc1e58ba2100a208487f9055212c49ec0fc8b762292449c8d411602278332066492421fee326865804b20d6c372410e9200240c483436807ac1de21e2c6a18ca3⟩,
⟨4688,0x10007403941780b7049818406001f,55,0x45885bb113e174448b41e584051244201437b882121fe42582578a60151a49ec3d6128024fc1b404d90a0f24002830510120614844834526121114d440306610cbf24fa37249280cbc19823a707788ff21398005c25906b60f16350c65189a00dca028034f0736⟩,
⟨4729,0x10007282f016e0a8049818406001f,36,0x1344166c368034306961d0c29f868506ce24d826c892c213440349149257201849e465e0ef11398483c9090cbb1fe4005c25906b601401e2c6a18ca30d3c1cd84fc9250⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨4731,0xdd584001f00e907283801780b8054824c10006101f00dc06001f,39,0x268865f127e1440484491f0803100a203027e84fb12a03b3854704c6126c137449610dd2134403491489cc242432ec7f904b20d6c1e2c6a18ca31fde47b86658ff1193432c06eb0e17⟩,
⟨4688,0x8003941780b7049818406001f,48,0x193c49d40fe909920ae440888086cd13644800506081c043a28809030a42100a4834526121114d4403065f927b1e68385c93c91a8227832c84fc9250197032e465e0cc11d383bc46a18ca31fe4273000b89a00dca028034f0736⟩,
⟨4725,0x1b7d07c03a8126078,4,0x149828f492b8cbc⟩,
⟨4729,0x10007e83d01e20ec07402f01740b705802bc140093,18,0x7358a7214fa39f076891d423d4478c8bd117822ee366c72f0cba1d383bc46a18ca3⟩,
⟨4731,0x1a4008003f41e20e807282f016e0b0050024c12203b,20,0x1e08320c64311801b78492c6648dcd0e5c49e47f98ff7197032686580e9c1de2350c6518730⟩,
⟨4733,0xd36046012607903080a403e019,8,0x24a610140e584b20f16350c651821d⟩,
⟨4736,0x8941f00e005c0280132093,3,0x327c8d4913d⟩,
⟨4737,0xdd5e9b02000e505e02dc14009303c818405201f,38,0x5470e410e3e392826406d317942a486cd8d9c23d647948bc9280079649f465d0bd11d383bc47f9001713401b94050069e0e6c19b882c91172452480090305bf24a01e2c6a18ca3⟩,
⟨4738,0x2fc08003f81f40ce06101f00ec06e01f,4,0xe4c1d3836884c8⟩,
⟨4737,0x6eaf4d810007403941780b7054024c0c201f,57,0x40224a60dd00e5839007964a008bc8d9c15244a08547127b136428c0506127524ae4a04168068423fc49542df92000cc20c0c2d8821d144048189058cbc19822a805e88b191d383fc84e600170964268037280a00d3c1cd8337065c24a01e2c7788d431946416488b9229⟩,
⟨4739,0x44810007e83941c00bc05b82c0140093,15,0x39287208bca1b3636708f591e522f232e85e88e9c1de2350c6518ff2⟩,
⟨4740,0x5e023008003c81d80c203801b808003e019,2,0x1b70390⟩,
⟨4741,0xdd5eb1c44810007282f016e0a004981d80c201f,33,0x92f0976246454906ea151c3670941917919743a7077889cc002e1ad83c58d431946268037280a00e6c19b892811172452495c34f0ff21978292c90f0cbe⟩,
⟨4742,0xdd584001d00e505e02dc1500a0049819c0c201f,62,0x71792791b9a375c547124b14ba298c641870114620b4039805d70b820bc42df05af24000f241e59280250a2a805e88b191d383bc49009204241e2680372866e24a0290c525921e100620849090cbb25081b4092b8cbe24224834940869e1fe432f0881905924521cd835b00a009641e2c6a18ca3⟩,
⟨4743,0x1bd7d3766881500a104981d80ce037018808003e018,25,0x37e02d8057c001808d0ae8084417d82f705e20b4423b0c601a380f2c8ff032e17a23bc435b078b1a86328c833108d⟩,
⟨3251,0x6eac2000e807282f016e0a8049819c0c201f,61,0xcb311803b4427d8a9214fa24cc39184b9098c3fcc4978a8e12322974531890f0e0228c42eb85c10b7c16bc90012870f5e4a1894206d019743a70778920f242432ec00b84b20d6c1e2c6a18ca313401b94050073624a0416486e91032452495c34f0ff21486292c90f0cbe242248349408cbc⟩,
⟨3251,0x375610007403941780b7054024c0c201f,58,0x27c8405118025401e58e7319624a008bd11782506367092a8a3105e2480032b07a10b36287825e02160e4a26886598a431496495c90f0cbe24224834940911721ba4164806922919783a7077889cc241e484865d8ff2002e12c83c58d431946268037280a00d3c1cd83371250⟩,
⟨4737,0x1bd7dd4ec8b34410007e03e01780b7058028012608003c819c0c203e01d80dc05201f,24,0x1b382a048bc872309724a004618a5d07962404380879007c6440c74e0ef10d6c1e2c6a18ca313401b9436805d7⟩,
⟨4737,0x1baa08003c41d00e505e02dc140093048818405201f,52,0x22f24a006ce03cb152249f494110572222440487e870114c02a34940927b1d383bc400b86b613401b9439b066e1984482c9001206141e16fc928078b1a86328c36800a00bae26c85060a421498403065e0ff2144048349088cbf139829a8660869e⟩,
⟨3251,0x10007403941780b7054024c0c201f,47,0xdf81c810870796414c630125525020b402ac06d023fc28c04d905bf240019841818a0c0b6208745101206241629089068a4c242229a88060cbf196632f06608aa017a22c647788ff213981ad8050078b1a86328c34f1250⟩,
⟨4737,0x1bab0f804001fc0fc07c03b01d40e907002c012608003080f806e01f,26,0x73c89fc118022ec51609420da613ec3a60937097624c849b04c81258445c86e8a92097e2a389148cc109641e2c6a18ca3⟩,
⟨4742,0x10007282f016e0a8050024c0c201f,54,0x1c1127d080a0e4034203cb136416fc9000a0c0b6228809030a42241a29309088a6a201832fc9408c9f1b384a0c65e0cc11fe4273000b86b60f16268037280a00d3c1cd833712501fde33206eb0c9a19603fc489e1178235047486590cb31d383bc46a18ca3⟩,
⟨4744,0x2300f807502a014209303c00dc06201f,15,0x495418185b1043a482c9069211197c480092b8a0819781e2c6a18ca3⟩,
⟨4745,0x1a6ccd104601500a104980dc06201f,8,0x24aa0c0c2d8821d24161e2c6a18ca3⟩,
⟨4743,0x6eaf3441b6074839416e0a8050824c100079035018406201f,30,0x94212870da826885068e9c1de227309079212197612c835b078b1a86328c8068ff22206290c49b092c197832f8908920d2512416491480a0⟩,
⟨4743,0x37579a20db03a41ca0b7054028412608003c818406201f,15,0x4954178859b042c4a1c3c58d431946483c9090cbb1fe4028082c9229⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨4743,0x1bab08003941780b7054024c0c201f,40,0x151c3b443910a7d097216f82d79200250e4a20496105924521e2c907921219763fc800b89a00dca028034f073624a03fbc8b60cb223d633206eb0c9a19603fc46598e9c1de2350c6519286⟩,
⟨3251,0x8003941780b7054024c0c201f,39,0x208440291011e92415c3680a3024aa26c89000661060628302d8821d144048189058a42241a29309088a6a201832fc9439286196632f0660878b1a86328c7f909cc01401a7839b1250⟩,
⟨4742,0x1bd7d91024c10007f03e81d80ce06101f00dc03e019,17,0x36506f40cc82b604020e9612ec26404b20d6c1e2c6a18ca320b2423488b8390⟩,
⟨4743,0x4601f00ea054824c12208903c018403e019,14,0x1fa123e24a62e6c0fc84b20f16350c651920d242232f892b8cbc⟩,
⟨4744,0x1babcd104001d00e505e02dc14009304881e00c201f,37,0x12860da22a48751923f250e0f2c3b10e9c1de2350c65180170e6c372482c9229141026c85060a20241a484465f1257197849d434f0ff219822730547127f0cdc494065980a0⟩,
⟨4744,0xdd5e6882000e807282f016e0a004981e00c201f,54,0x1ba039008040f2c0bb928003f245e491f8d9c1d462a48941068406000b449440a8e24fe3a7000b84b20d6c268037280a00e6c19b832e12500f163bc46a18ca31b9232cc82c9117245247f810e89b2141828809069211197c495c65e12750d3c3fc866089cc⟩,
⟨4737,0x375610007483941780b7050024c0c201f,26,0x9408ea3250647489170cc819643fbc7f88c9a19603a707788d4319463fc800b89a00dca028034f07360cdc49406e48cb3⟩,
⟨4746,0x1babd3665d82000f807283801780b8054828013209304001f40f206101f00dc06201f,18,0x38f86d309902a486ce030022f20b4494007620f163bc46a18ca30cdc445c9149206⟩,
⟨4747,0xdd5ec8b34410007282f016e0a004981980c201f,52,0x6e81960191835e0b221b2c34003320dd607f4942040507200f2c945021d21bc48344d309a32422293065f032e1d38273000b84b20d6c2680372869e0cb83bc42ee1059220648a454711fe0f4249fc33712501966028094412810e6c1e2c6a18ca3⟩,
⟨4747,0x6eaf34410007282f016e0a004981980c201f,39,0x4a2890683cb24224a105258a4913444a2c4d78e9c1de227307f7001709641ad84d006e50d3c40347f91059220648a454711fe0f4249fc33712501966028094412810e6c1e2c6a18ca3⟩,
⟨4744,0x37579a208003941780b7050024c0c201f,33,0x1211241a4a14945128007964a10368128b251047f874e0ef1002e12c835b078b1a86328c4d006e50d3c1cd882c910324522a3893f92810cdc494065980a0⟩,
⟨4737,0x1bab08003941780b7050024c0c201f,67,0xb441458b9b04e613ec1e48b76088624c8263128022c224bc40192851232101441086d00dd42688525921e197c484452e920d14102878903120025102a3893f92812220440c86e906d201a48a465d0e9c13984804902120f242432ec7f9001709641ad84d006e501401a7839b066e0cb849403c58ef11a86328c6e48cb3⟩,
⟨4741,0xd4d05e02300e805c02c01520a4050024c100079033818406e01f,18,0x89f916316ce2dd85d103cb100a4a1041084b20d6c1e2c6a18ca32400481890686d0⟩,
⟨4744,0x37adba9d3605f82000f807283801780b8054828013209304001f40ce06101f00dc06201f,16,0x25042a441800d9c05a245e43b112800f163bc46a18ca30cdc47f89001206⟩,
⟨4746,0x3753a9a08c04001f80f807403941c00bc05c02a414009304001e40ce06101f00dc06201f,31,0x5b01bd000306ca01681990177080a0e401e59288210e444454690fd22064a141970bd109641ad83c58d43194619b86e4821d2400481890686d0⟩,
⟨4744,0x10007403941780b7050024c0c201f,47,0xf2c20292880dee44048888a8d24b6415c8299059251449fc74e0ef1002e1ad83c58d431946268037280a00e6c19b89280dc919663308535069e240048184d90a0c148429308060cbc1fe428809069211197e4a0466089cc⟩,
⟨488,0x8003941780b7050024c0c201f,56,0x249c07f40f4081c078819601810c9f0dbc201479a0a302350458089e122e1c2e38886590ff1251026c89000a0c043a28809030a42241a29309088a6a201832fc9408cb8197232f0660878b1d383bc46a18ca31fe4273000b89a00dca028034f066e24a017706e48cb3⟩,
⟨4686,0x6f5f4d99a2050826412603e01b80c404001f,21,0x26e0294057c001808d08580c00168847618c034701970bd10f163bc46a18ca323fc4198836821d⟩,
⟨4737,0x6f5f3440f807502a413009304482000f006101f00f006e01f,23,0xdd0201036507da05dc0d0928703f212c835b078b1a86328c82c909a043a48349088cbe24ae32f01c803cb⟩,
⟨4743,0x19a208c026012606102480dc04000a,7,0x7f81fa06b60f16350c65183cb⟩,
⟨4744,0x1bd7cd103e01ca0e005e02e01520a104982000f006101f00dc06201f,37,0xd1b24763c748d5918d198e460c8b1916022be2dd870b923e250e4a04927021d241a484465f1257197032e464d0cb019783fc87f704b20cdc19703c58ef11a86328c6e49059⟩,
⟨4746,0x6eac2000f107403941780b8054824c100079035818407c01f,8,0x24ec1e8425e078b1a86328c88b9229⟩,
⟨4732,0x37579a208003a01ca0bc05c02a414209904982000f206101f00dc06201f,42,0x93e0a63227e331c8b1916016ec2e8840188210da026889450a311486292c90f0cbe24220c0890682d1249c318064d0cb019783bc44e61212197612c83c58d43194619b86e491fe201a3fc88819229⟩,
⟨4746,0x334411e08c030414207903080f8070037018808003e019,10,0x4026e027e075002b82b7034e0db02028390⟩,
⟨4732,0x1babcd104001f00e507002f01700a9050824c10006101f00dc06201f,27,0x13f440e048e098c200c4960e1708ec49f09270d1c07964a2894410dd20da41649148ef1242432ec7f904b20d6c1e2c6a18ca3⟩,
⟨4744,0x1a9a0bc03a01780b805802a414809904982000f207603381840b0038,10,0x8b00b76198e2e8853188050dfa208464d0cb0⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨4747,0x5e412607603380ec06e02000f807402200a,15,0xdf80b6015f00060234830908721fc43f41970bd10d6c1e2c6a18ca3⟩,
⟨4744,0x1a9acd103a01780b8054829014209904982000f206703080dc06201f,26,0x8b1113e16ec48b45d10922100a4a20410928b06000b4423b0c601a383bc425906b60f16350c651866e23fc087490686d0⟩,
⟨4746,0x66882300c105082000f207603080f8070037018808003e019,4,0x20d844089451284⟩,
⟨4746,0x33440c105082000f206703080f8070037018808003e019,9,0x6fd0d0e44041c11057251410141c806d0⟩,
⟨4732,0xcd104001f00e507002f01700a9050824c10006101f00dc06201f,31,0x28c01810e2205a24a2063003cb251426c85060a12148429309088a6a201832fc93e11fe163232f06608ef11fe4273025906b60f16350c6518dc9⟩,
⟨4744,0x3757b2307403941920b805802a413209304001e40e4038,15,0x248891686ea227e49088b1916016ec2e883c58d4319463fc84e60dc9⟩,
⟨4746,0x3757b2308003a01ca0bc05c02a412608003c81c80d406102c00f806e01f,21,0x74b09902a4893b09fe13be278037506cd0d6c1e2c6a18ca32206445c91486d0134427305070ff2⟩,
⟨4747,0x1d00e506c03241780b805802a4126088,13,0x123b1e3a4634663918322c645808af8b76193432c07f70dc9⟩,
⟨488,0x4001ca0bc05b824c0c201f,66,0x27d828b126609cc25c843805fe0b445cd928b098c24bc48c892225140f249440e1a10064a1041086d01344440c86e906d20b2292c914921e197e32f89088a0e241a282050f1206240049f00f40cb30cdc494039b0cba19783a7077889cc24024810907921219763fc800b84b20d6c1e2c6a18ca313401b94050069e⟩,
⟨1846,0x6f5f6440e004981f40ce05c01f00f006e031014808003e01d,27,0xdf8365015f1186000c391036200e4105819b823108581a102ac05bf065c2f4435b078b1a86328c833108d043a48349088cbe⟩,
⟨3251,0xd36047823809302e00f806e031010007c03a011,13,0x26e0294057c001842c01200c001970bd10f16350c651821d⟩,
⟨1846,0xdd583e01ca0e005e82e012607803080f806e01f,53,0x42d067010081ae047d07961d881680cb324e21cd8904920b136448342480a0c242211d84c311fe197c480093a9257141032f06608aa017a22c644e6120f242432ec7f90d6c0f5c419883684d9213448a435b074609641e705470ed31de21e2c6a18ca3⟩,
⟨4688,0x3757a3f0f804001d80e807282e81600af054024c0fa07b03901a80cc031,24,0x1cd639f05490a020e4c198438d920b241a484465f09a213ac33043c58d43194627307f7100d24523fc85218cbc⟩,
⟨4706,0x1b24d3705e017a0a804981f40f6079033818406e02c,16,0x24c4175c47d87010f201bdc36806b61c843afc778879c0f16350c6518a5d⟩,
⟨4732,0xdeb899c1d209304001ec0f207401f00e004001f,7,0xeb41bc0701125827e48369103⟩,
⟨4688,0x37579a213384001f00e505e82e015009303080f806e01f,56,0x2500474c1e5925024fa17dc2d8927c241a484465f09a224c448202fb0ff80c00289c521873a0e721e642480476197827309079212197639086b60ebf0f5c1ec88068ff220b2440c88804d9213448a435b074609641e843ce078b14ba1cd84d00a8e1da63bc46a18ca3⟩,
⟨4688,0x1bab13384001f00e505e82e015009303080f806e01f,33,0x7010bae1b404d10a4b243c32f8908920d0b5e481890012501398483c9090cbb0d6c40347f9110324521e843ce078b14ba1cd84d00a8e1da63bc46a18ca3⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<75 then (if page<37 then (if page<18 then (if page<9 then (if page<4 then (if page<2 then (if page<1 then 0x7e00f862d003d007800ec01d0039007000dc01b0035006800cc0190031006000bc017002d005800ac01500290050009c01300250048008c01100210040007c00f001d0038006c00d00190030005800a8014002600480088010001e0038006800c001600280048008000e00180028004000600080008000 else 0xfe01f803e807c00f601e803c807800ee01d803a807400e601c8038807000de01b8036806c00d601a8034806800ce0198032806400c60188030806000be017802e805c00b6016802c805800ae015802a805400a601480288050009e0138026804c009601280248048008e01180228044008601080208040) else (if page<3 then 0x18002fc05f00bd017802ec05d00b9017002dc05b00b5016802cc05900b1016002bc05700ad015802a805480a8014e029805280a401460288050809f013c027404e009b0134026404c0097012c025404a0093248e02480488090011e0238046808c011602280448088010e02180428084010602080408080 else 0x20003fc07f00fd01f803ec07d00f901f003dc07b00f501e803cc07900f101e003bc07700ed01d803ac07500e901d0039c07300e501c8038c07100e101c0037c06f00dd01b8036c06d00d901b0035c06b00d501a8034c06900d101a0033c06700cd0198032c06500c90190031c06300c50188030c06100c1)) else (if page<6 then (if page<5 then 0x28004fc09f013d027804ec09d0139027004dc09b0135026804cc0990131026004bc097012d025804ac09501290250049c09301250248048c09101210240047c08f011d0238046c08d01190230045c08b01150228044c08901110220043c087010d0218042c08501090210041c08301050208040c0810101 else 0x30005fc0bf017d02f805ec0bd017902f005dc1a0017602ea05d00b9817202e205c00b7816e02da05b00b5816a02d205a00b3816602ca05900b1816202c205800af815e02ba05700ad815a02b205600ab815602aa05500a9815102a0053c0a7014d0298052c0a501490290051c0a301450288050c0a10141) else (if page<7 then 0x37206e00db81b6036a06d00d981b2036206c092a01af035c06b40d6126d0de606ac0d505cb0352494c0d4047124a2069c0d301a50348068c0d101a10340067c0cf019d0338066c0cd01990330065c0cb01950328064c0c901910320063c0c7018d0318062c0c501890310061c0c301850308060c0c10181 else (if page<8 then 0x3ee07d80fa81f403e607c80f8926c03e007bc0f701ed03d807ac0f501e903ce07980f281e403c607880f081e003be07780ee81dc03b607680ec81d803ae07580ea81d403a607480e881d0039e07380e681cc0396492891a81ca039207200e381c6038a07100e181c2038207000df81be037a06f00dd81ba else 0x46a08d01198232046208c0117822e045a08b0115822a045208a01138226044a089011182220442088010f821e043a087010d821a0432086010b8216042a0850109821204220840107820e041a0830105820a041208201038206040a08101018202040208000ff928703fc07f40fe01fb03f449540fc81f8)))) else (if page<13 then (if page<11 then (if page<10 then 0x4ea09d0139827204e209c0137826e04da09b0135826a04d209a0133826604ca0990131826204c2098012f825e04ba097012d825a04b2096012b825604aa0950129825204a20940127824e049a0930125824a049209201238246048a091012182420482090011f823e047a08f011d823a047208e011b8236 else 0x56a0ad015982b205620ac015782ae055a0ab015582aa05520aa015382a6054a0a9015182a205420a8014f829e053a0a7014d829a05320a6014b8296052a0a50149829205220a40147828e051a0a30145828a05120a201438286050a0a10141828205020a0013f827e04fa09f013d827a04f209e013b8276) else (if page<12 then 0x5e20bc017782ee05da0bb017582ea05d20ba017382e605ca4974172123105c60b8817082e005be0b7816e82dc19660b6c16d02d905b00b5c16b02d51c9c0b5016982d205a20b4016782ce059a0b3016582ca05920b2016382c6058a0b1016182c205820b0015f82be057a0af015d82ba05720ae015b82b6 else 0x6640cc4198032f065c0cb4196032b06540ca41940327064c0c94192032306440c84190031f063c0c7418e031b06340c6418c0317062c0c5418a031306240c44188030f061c0c34186030b06140c241840307060c0c14182030306040c0418002ff05fc0bf417e02fb05f20be017b82f605ea0bd017982f2)) else (if page<15 then (if page<14 then 0x6e40dc41b8036f06dc48dc1b6836c06d60da81b4836806ce0d981b2836406c60d881b0836006be0d781ae835c06b60d681ac835806ae0d581aa835406a60d481a88350069e0d381a6834c06960d281a48348068e0d181a2834406860d081a0833f067c0cf419e033b06740ce419c0337066c0cd419a0333 else 0x7660ec81d883b0075e0eb81d683ac07560ea81d483a8074e0e981d283a407460e881d083a0073e0e781ce839c07360e681cc8398072e0e581ca839407260e481c88390071e0e381c6838c07160e281c48388070c0e141c2038307040e041c0037f06fc0df41be037b06f40de41bc037706ec0dd41ba0373) else (if page<16 then 0x7d60fa81f483e807ce0f981f283e407c60f881f083e007be0f781ee83dc24cc0f6c1ed03d9250c0f6093e83d707ac0f541ea128407a60f481e883d0079e0f381e683cc07960f281e483c8078e0f181e283c407860f081e083c0077e05481df03bd07780eec1dd03b907700edc92b03b624c249641da83b4 else (if page<17 then 0x85810ac21504290850109c21304250848108c21104210840107c20f041d0838106c20d04190830105c20b04150828104c20904110820103c207040c081610282048408080e1018202840408061008200840007fe0ff81fe83fc07f60fe81fc83f807ee0fd81fa83f407e60fc81f883f007de0fb81f683ec else 0x8d811ac235046908d0119c233046508c8118c231046108c0117c22f045d08b8116c22d045908b0115c22b045508a8114c229045108a0113c227044d0898112c22504490890111c22304450888110c2210441088010fc21f043d087810ec21d0439087010dc21b0435086810cc2190431086010bc217042d))))) else (if page<27 then (if page<22 then (if page<20 then (if page<19 then 0x95612a825484a8094e129825284a40946128825084a0093e127824e849c0936126824c8498092e125824a8494092612482488490091e1238246848c091612282448488090e1218242848409061208240848008fe11f823e847c24e611ec23d047908f011dc23b047508e849e8239847208e011bc237046d else 0x9b002ac93384d7246c135826a84d409a6134826884d0099e49ac2671271099a133093504cb0994132434f01e80990131c26304c50988130c26104c1098012fc25f04bd097812ec25d126809724a1425c04b724a01cd825b128125040280944927e096a12d025984b2096249f092704b0095e12b825684ac) else (if page<21 then 0xa2a145028985120a221440287850e0a1a1430285850a0a12142028385060a0a141028185020a00497827f84fe09fa13f027d84fa09f213e027b84f609ea13d027984f224e413c427804ef09dc13b427604eb09d413a427404e709cc139427204e309c41384270125809be137892184dd09b8136c26d04d9 else 0xaa8154c2a905510aa0153c2a7054d0a98152c2a505490a90151c2a305450a88150c2a105410a8014fc29f053d0a7814ec29d05390a7014dc29b05350a6814cc29905310a6014bc297052d0a5814ac29505290a50140429385260a4a149029185220a42148028f851e0a3a147028d851a0a32146028b8516)) else (if page<24 then (if page<23 then 0xb28164c2c905910b20163c2c7058d0b18162c2c505890b10161c2c305850b08160c2c105810b0015fc2bf057d0af815ec2bd05790af015dc2bb05750ae815cc2b905710ae015bc2b7056d0ad815ac2b505690ad0159c2b305650ac8158c2b105610ac0157c2af055d0ab8156c2ad05590ab0155c2ab0555 else 0xba617482e885d00b9e17382e685cc0b9417242e405c70b8c17142e205c30b8417042e005bf0b7c16f42de05bb0b7449dc93c05b90b7016dc2db05b50b6816cc2d905b10b6016bc2d705ad0b5816ac2d505a90b50169c2d305a50b48168c2d105a10b40167c2cf059d0b38166c2cd05990b30165c2cb0595) else (if page<25 then 0xc241844308060f0c1c1834306060b0c14182430406070c0c181030186020c0218002ff85fe0bfa17f02fd85fa0bf217e02fb85f60bea17d02f985f20be217c02f785ee24c417b42f6124f0bd617a82f485e80bce17982f285e40bc617882f085e00bbe17782ee85dc0bb617682ec85d80bae17582ea85d4 else (if page<26 then 0xca4491432886500c9e1938326864c0c96192832486480c8e191832286440c86190832086400c7e18f831e863c0c7618e831c86380c6e18d831a86340c6618c831886300c5e18b8316862c0c5618a831486280c4e189831286240c46188831086200c3e187830e861c0c36186830c86180c2e185430a0613 else 0xd241a44348068f0d1c1a34346068b0d141a2434406870d0c1a1434206830d041a04340067f0cfc19f433e067b0cf419e433c06770cec19d433a06730ce419c4338066f0cdc19b4336066b0cd419a433406670ccc199433206630cc41984330065f0cbc197432e065b0cb4196432c06570cac195432a0653)))) else (if page<32 then (if page<29 then (if page<28 then 0xd9a1b3036586ca0d921b2036386c60d8a1b1036186c20d8248d035f86be0d7a1af091506bb0d741ae435c06b70d6c1ad435a06b30d641ac435806af0d5c1ab435606ab0d541aa435406a70d4c1a9435206a30d441a84350069f24721a7434e0ead0c0a499492d12520d361a6834c86970d2c1a5434a0693 else 0xe0e1c1838287040e061c08944125c0e0248bc38012600ec01bfc37f06fd24be1bf037d86fa0df21be037b86f60dea1bd037906f10de01bbc37706ed0dd81bac37506e90dd01b9c37306e50dc81b8c37106e10dc01b7c36f06dd0db81b6c36d06d90db01b5c93f86d60daa1b5036986d20da21b4036786ce) else (if page<30 then 0xe8e1d183a287440e861d083a087400e7e1cf839e873c0e761ce839c87380e6e1cd439a07330e641cc4398072f0e5c1cb4396072b24f61ca839487280e4e1c9839287240e461c8839087200e3e1c7838e871c0e361c6838c87180e2e1c5838a87140e261c4838887100e1e1c38386870c0e161c283848708 else (if page<31 then 0xefc1df43be077b0ef41de43bc07770eec1dd43ba07730ee41dc43b8076f0edc1db43b6076b0ed41da43b407670ecc1d943b207632488005c17d07610ebe1d7891912400eba1d703ad92460eb41d5c3ac8758070e48c092087560eaa1d5091986160ea61d483a887500e9e1d383a6874c0e961d283a48748 else 0xf7c1ef43de07bb0f741ee43dc07b70f6c1ed43da07b30f641ec43d807af0f5c1eb43d607ab0f541ea43d407a70f4c1e943d207a30f441e843d0079f0f3c1e743ce079b0f341e643cc07970f2c1e543ca07930f241e443c8078f0f1c1e343c6078b0f141e243c407870f0c1e143c207830f041e043c0077f))) else (if page<34 then (if page<33 then 0x247c1ff43fe07fb0ff41fe43fc07f70fec1fd43fa07f30fe41fc43f807ef0fdc1fb43f607eb0fd41fa43f407e70fcc1f943f207e30fc41f843f007df0fbc1f743ee07db0fb41f643ec07d70fac1f543ea07d30fa41f443e807cf0f9c1f343e607cb0f941f243e407c70f8c1f143e207c30f841f043e007bf else 0x107a20f041d883a107220e041b8836106a20d04198832106220c0417882e105a20b0415882a105220a04138826104a209041188221042208040f881e103a207040d881a1032206040b8816102a2050409881210222040407880e101a2030405880a101220204038806100a20104018802100220003ff87fe) else (if page<35 then 0x10fa21f043d887a10f221e043b887610ea21d0439887210e221c0437886e10da21b0435886a10d221a0433886610ca2190431886210c2218042f885e10ba217042d885a10b2216042b885610aa2150429885210a22140427884e109a2130425884a109221204238846108a211042188421082210041f883e else (if page<36 then 0x117a22f045d88ba117222e045b88b6116a22d045988b2116222c045788ae115a22b045588aa115222a045388a6114a229045188a21142228044f889e113a227044d889a1132226044b8896112a2250449889211222240447888e111a2230445888a111222204438886110a221044188821102220043f887e else 0x11fa23f047d88fa11f223e047b88f611ea23d047988f211e223c047788ee11da23b047588ea11d223a047388e611ca239047188e211c2238046f88de11ba237046d88da11b2236046b88d611aa235046988d211a2234046788ce119a233046588ca1192232046388c6118a231046188c21182230045f88be)))))) else (if page<56 then (if page<46 then (if page<41 then (if page<39 then (if page<38 then 0x127a24f049d893a127224e049b8936126a24d04998932126224c0497892e125a24b0495892a125224a04938926124a249049189221242248048f891e123a247048d891a1232246048b8916122a2450489891212222440487890e121a2430485890a121224204838906120a241048189021202240047f88fe else 0x12fa25f04bd897a12f225e04bb897612ea25d04b9897212e225c04b7896e12da25b04b5896a12d225a04b3896612ca25904b1896212c225804af895e12ba25704ad895a12b225604ab895612aa25504a9895212a225404a7894e129a25304a5894a129225204a38946128a25104a189421282250049f893e) else (if page<40 then 0x137426e44dc09b7136c26d44da09b3136426c44d809af135c26b44d609ab135426a44d409a7134c26944d209a3134426844d0099f133c26744ce099b133426644cc0997132c26544ca0993132426444c8098f131c26344c6098b1314328893189891310261c4c30985196826104c18982130226004bf897e else 0x13f227e04fb89f613ea27d04f989f213e227c04f789ee13da27b04f589ea13d227a04f389e613ca49c04f209e313c427844f009df13bc27744ee09db13b427644ec09d713ac27544ea09d313a427444e809cf139c27344e609cb139427244e409c7138c27144e209c3138427044e009bf137c26f44de09bb)) else (if page<43 then (if page<42 then 0x147428e451c0a37146c28d451a0a33146428c45180a2f145c28b45160a2b145428a45140a27144c28945120a23144428845100a1f143c287450e0a1b1434286450c0a17142c285450a0a13142428445080a0f141c28345060a0b141428245038a06140a28105018a02140228004ff89fe13fa27f04fd89fa else 0x14ec29d453a0a7314e429c45380a6f14dc29b45360a6b14d429a492b8a6824ea28205338a6614ca29905318a6214c2298052f8a5e24b6297452e0a5b14b4296452c0a5714ac295452a0a5314a429445280a4f149c29345260a4b149429245240a47148c29145220a43148429045200a3f147c28f451e0a3b) else (if page<44 then 0x156c2ad455a0ab315642ac45580aaf155c2ab45560aab15542aa45540aa7154c2a945520aa315442a845500a9f153c2a7454e0a9b15342a6454c0a97152c2a5454a0a9315242a445480a8f151c2a345460a8b15142a245440a87150c2a145420a8315042a045400a7f14fc29f453e0a7b14f429e453c0a77 else (if page<45 then 0x15ec2bd457a0af315e42bc45780aef15dc2bb45760aeb15d42ba45740ae715cc2b945720ae315c42b845700adf15bc2b7456e0adb15b42b6456c0ad715ac2b5456a0ad315a42b445680acf159c2b345660acb15942b245640ac7158c2b145620ac315842b045600abf157c2af455e0abb15742ae455c0ab7 else 0x166c2cd459a0b3316642cc45980b2f165c2cb45960b2b16542ca45940b27164c2c945920b2316442c845900b1f163c2c7458e0b1b16342c6458c0b17162c2c5458a0b1316242c445880b0f161c2c345860b0b16142c245840b07160c2c145820b0316042c045800aff15fc2bf457e0afb15f42be457c0af7)))) else (if page<51 then (if page<48 then (if page<47 then 0x247e2dcc5b90b7116e02dbc5b70b6d16d82dac5b50b6916d048ec9458b6716cc2d945b20b6316c42d845b00b5f16bc2d745ae0b5b16b42d645ac0b5716ac2d545aa0b5316a42d445a80b4f169c2d345a60b4b16942d245a40b47168c2d145a20b4316842d045a00b3f167c2cf459e0b3b16742ce459c0b37 else 0x17662ec85d88bb0175e2eb85d68bac17562ea85d48ba8174e2e985d28ba417462e885d08ba0173e2e785ce8b9c17362e685cc8b98172e2e585ca8b9417262e485c88b90171e2e385c68b8c17162e285c48b88170e2e185c28b8417062e085c08b8016fe2df85be8b7c16f62de85bc8b7816ee2dd85ba8b74) else (if page<49 then 0x17e62fc85f88bf017de2fb85f68bec17d62fa85f48be817ce2f985f28be417c62f885f08be017be2f785ee8bdc17b62f685ec8bd817ae2f585ea8bd417a62f485e88bd0179e2f385e68bcc17962f285e48bc8178e2f185e28bc417862f085e08bc0177e2ef85de8bbc17762ee85dc8bb8176e2ed85da8bb4 else (if page<50 then 0x186630c86188c30185e30b86168c2c185630a86148c28184e30986128c24184630886108c20183e307860e8c1c1836306860c8c18182e305860a8c14182630486088c10181e30386068c0c181630286048c08180e30186028c04180630086008c0017fe2ff85fe8bfc17f62fe85fc8bf817ee2fd85fa8bf4 else 0x18e631c86388c7018de31b86368c6c18d631a86348c6818ce31986328c6418c631886308c6018be317862e8c5c18b631643b10c5818ae315862a8c5418a631486288c50189e31386268c4c189631286248c48188e31186228c44188631086208c40187e30f861e8c3c187630e861c8c38186e30d861a8c34))) else (if page<53 then (if page<52 then 0x249049a4917124b194e48f42068ca6194a48e8652122c247048ac651922d194232809400c9f193c327491e0c9c1936326864c8c98192e325864a8c94192632486488c90191e32386468c8c191632286448c88190e32186428c84190632086408c8018fe31f863e8c7c18f631e863c8c7818ee31d863a8c74 else 0x19be337866e8cdc19b6336866c8cd819ae335866a8cd419a633486688cd0199e33386668ccc199633286648cc8198e33186628cc4198633086608cc0197e32f865e8cbc197632e865c8cb8196e32d865a8cb2196232c06579276249a49b86570cad24e832b06558caa19524908360128324f232a09379264) else (if page<54 then 0x1a3e347868e8d1c1a36346868c8d181a2e345868a8d141a2634486888d101a1e34386868d0c1a1634286848d081a0e34186828d041a0634086808d0019fe33f867e8cfc19f633e867c8cf819ee33d867a8cf419e633c86788cf019de33b86768cec19d633a86748ce819ce33986728ce419c633886708ce0 else (if page<55 then 0x1abe35786ae8d5c1ab635686ac8d581aae35586aa8d541aa635486a88d501a9e35386a68d4c1a9635286a48d481a8e35186a28d441a8635086a08d401a7e34f869e8d3c1a7634e869c8d381a6e34d869a8d341a6634c86988d301a5e34b86968d2c1a5634a86948d281a4e34986928d241a4634886908d20 else 0x1b3e36786ce8d9c1b3636686cc8d981b2e36586ca8d941b2636486c88d901b1e36386c68d8c1b1636286c48d881b0e36186c28d841b0636086c08d801afe35f86be8d7c1af635e86bc8d781aee35d86ba8d741ae635c86b88d701ade35b86b68d6c1ad635a86b48d681ace35986b28d641ac635886b08d60))))) else (if page<65 then (if page<60 then (if page<58 then (if page<57 then 0x1bbe37786ee8ddc1bb637686ec8dd81bae37586ea8dd41ba637486e88dd01b9e37386e68dcc1b9637286e48dc81b8e37186e28dc41b8637086e08dc01b7e36f86de8dbc1b7636e86dc8db81b6e36d86da8db41b6636c86d88db01b5e36b86d68dac1b5636a86d48da81b4e36986d28da41b4636886d08da0 else 0x1c3c387470e0e1b1c34386470c0e171c2c385470a0e131c243844708124c1c1e38387068e0c1c1638287048e081c0e38187028e041c0638087008e001bfe37f86fe8dfc1bf637e86fc8df81bee37d86fa8df41be637c86f88df01bde37b86f68dec1bd637a86f48de81bce37986f28de41bc637886f08de0) else (if page<59 then 0x1cbe397872e8e5c1cb6396872c8e581cae395872a8e541ca639487288e501c9e39347260e4b1c9439247240e471c8c39147220e431c8439047200e3f1c7c38f471e0e3b1c7438e471c0e371c6c38d471a0e331c6438c47180e2f1c5c38b47160e2b1c5438a47140e271c4c38947120e231c4438847100e1f else 0x1d3e3a7874e8e9c1d363a6874c8e981d2e3a5874a8e941d263a487488e901d1e3a387468e8c1d163a287448e881d0e3a187428e841d063a087408e801cfe39f873e8e7c1cf639e873c8e781cee39d873a8e741ce639c87388e701cde39b87368e6c1cd639a87348e681cce39987328e641cc639887308e60)) else (if page<62 then (if page<61 then 0x1dbc3b7476e0edb1db43b6476c0ed71dac3b5476a0ed31da43b447680ecf1d9c3b347660ecb1d943b247640ec71d8c3b147620ec31d843b047600ebf1d7c3af475e0ebb1d743ae475c0eb71d6c3ad475a0eb31d643ac475812491d5e3ab834c0eac1d563aa87548ea81d4e3a987528ea41d463a887508ea0 else 0x1e3c3c7478e0f1b1e343c6478c0f171e2c3c5478a0f131e243c447880f0f1e1c3c347860f0b1e143c247840f071e0c3c147820f031e043c047800eff1dfc3bf477e0efb1df43be477c0ef71dec3bd477a0ef31de43bc47780eef1ddc3bb47760eeb1dd43ba47740ee71dcc3b947720ee31dc43b847700edf) else (if page<63 then 0x1ebc3d747ae0f5b1eb43d647ac0f571eac3d547aa0f531ea43d447a80f4f1e9c3d347a60f4b1e943d247a40f471e8c3d147a20f431e843d047a00f3f1e7c3cf479e0f3b1e743ce479c0f371e6c3cd479a0f331e643cc47980f2f1e5c3cb47960f2b1e543ca47940f271e4c3c947920f231e443c847900f1f else (if page<64 then 0x1f3c3e747ce0f9b1f343e647cc0f971f2c3e547ca0f931f243e447c80f8f1f1c3e347c60f8b1f143e247c40f871f0c3e147c20f831f043e047c00f7f1efc3df47be0f7b1ef43de47bc0f771eec3dd47ba0f731ee43dc47b80f6f1edc3db47b60f6b1ed43da47b40f671ecc3d947b20f631ec43d847b00f5f else 0x1fbc3f747ee0fdb1fb43f647ec0fd71fac3f547ea0fd31fa43f447e80fcf1f9c3f347e60fcb1f943f247e40fc71f8c3f147e20fc31f843f047e00fbf1f7c3ef47de0fbb1f743ee47dc0fb71f6c3ed47da0fb31f643ec47d80faf1f5c3eb47d60fab1f543ea47d40fa71f4c3e947d20fa31f443e847d00f9f)))) else (if page<70 then (if page<67 then (if page<66 then 0x203c407480e101b2034406480c1017202c405480a101320244044808100f201c4034806100b201440248041007200c40148021003200440048000fff1ffc3ff47fe0ffb1ff43fe47fc0ff71fec3fd47fa0ff31fe43fc47f80fef1fdc3fb47f60feb1fd43fa47f40fe71fcc3f947f20fe31fc43f847f00fdf else 0x20bc417482e105b20b4416482c105720ac415482a105320a44144828104f209c4134826104b209441248241047208c4114822104320844104820103f207c40f481e103b207440e481c1037206c40d481a1033206440c4818102f205c40b4816102b205440a48141027204c4094812102320444084810101f) else (if page<68 then 0x213c427484e109b2134426484c1097212c425484a109321244244848108f211c4234846108b211442248441087210c4214842108321044204840107f20fc41f483e107b20f441e483c107720ec41d483a107320e441c4838106f20dc41b4836106b20d441a4834106720cc4194832106320c44184830105f else (if page<69 then 0x21bc437486e10db21b4436486c10d721ac435486a10d321a4434486810cf219c433486610cb2194432486410c7218c431486210c32184430486010bf217c42f485e10bb217442e485c10b7216c42d485a10b3216442c485810af215c42b485610ab215442a485410a7214c429485210a321444284850109f else 0x223c447488e111b2234446488c1117222c445488a111322244444888110f221c4434886110b221444248841107220c441488211032204440488010ff21fc43f487e10fb21f443e487c10f721ec43d487a10f321e443c487810ef21dc43b487610eb21d443a487410e721cc439487210e321c4438487010df))) else (if page<72 then (if page<71 then 0x22bc45748ae115b22b445648ac115722ac45548aa115322a445448a8114f229c45348a6114b229445248a41147228c45148a21143228445048a0113f227c44f489e113b227444e489c1137226c44d489a1133226444c4898112f225c44b4896112b225444a48941127224c4494892112322444484890111f else 0x233c46748ce119b233446648cc1197232c46548ca1193232446448c8118f231c46348c6118b231446248c41187230c46148c21183230446048c0117f22fc45f48be117b22f445e48bc117722ec45d48ba117322e445c48b8116f22dc45b48b6116b22d445a48b4116722cc45948b2116322c445848b0115f) else (if page<73 then 0x23bc47748ee11db23b447648ec11d723ac47548ea11d323a447448e811cf239c47348e611cb239447248e411c7238c47148e211c3238447048e011bf237c46f48de11bb237446e48dc11b7236c46d48da11b3236446c48d811af235c46b48d611ab235446a48d411a7234c46948d211a3234446848d0119f else (if page<74 then 0x243c487490e121b2434486490c1217242c485490a121324244844908120f241c4834906120b241448249041207240c481490212032404480490011ff23fc47f48fe11fb23f447e48fc11f723ec47d48fa11f323e447c48f811ef23dc47b48f611eb23d447a48f411e723cc47948f211e323c447848f011df else 0x48a49141227244c4894912122324444884910121f))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank9668) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank9668]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank9668]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank9668]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank9668]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank9668]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank9668]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank9668]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank9668]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank9668]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank9668]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank9668]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank9668]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank9668]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank9668]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank9668]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank9668]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank9668]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank9668]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank9668]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank9668]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank9668]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank9668]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank9668]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank9668]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank9668]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank9668]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank9668]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank9668]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank9668]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank9668]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank9668]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank9668]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank9668]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank9668]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank9668]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank9668]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank9668]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank9668]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank9668]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank9668]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank9668]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank9668]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank9668]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank9668]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank9668]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank9668]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank9668]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank9668]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank9668]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank9668]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank9668]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank9668]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank9668]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank9668]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank9668]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank9668]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank9668]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank9668]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank9668]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank9668]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank9668]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank9668]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank9668]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank9668]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank9668]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank9668]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank9668]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank9668]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank9668]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank9668]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank9668]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank9668]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank9668]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank9668]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 11, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank9668]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<4747) : wantedMask i=outRhs i := by
  by_cases hh37 : i<2368
  · by_cases hh18 : i<1152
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
      · by_cases hh13 : i<832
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
        · by_cases hh15 : i<960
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
    · by_cases hh27 : i<1728
      · by_cases hh22 : i<1408
        · by_cases hh20 : i<1280
          · by_cases hh19 : i<1216
            · have h := outPg1152 ⟨i-1152,by omega⟩
              rw [show 1152+(i-1152)=i by omega] at h
              exact h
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
            · by_cases hh26 : i<1664
              · have h := outPg1600 ⟨i-1600,by omega⟩
                rw [show 1600+(i-1600)=i by omega] at h
                exact h
              · have h := outPg1664 ⟨i-1664,by omega⟩
                rw [show 1664+(i-1664)=i by omega] at h
                exact h
      · by_cases hh32 : i<2048
        · by_cases hh29 : i<1856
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
  · by_cases hh56 : i<3584
    · by_cases hh46 : i<2944
      · by_cases hh41 : i<2624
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
            · by_cases hh45 : i<2880
              · have h := outPg2816 ⟨i-2816,by omega⟩
                rw [show 2816+(i-2816)=i by omega] at h
                exact h
              · have h := outPg2880 ⟨i-2880,by omega⟩
                rw [show 2880+(i-2880)=i by omega] at h
                exact h
      · by_cases hh51 : i<3264
        · by_cases hh48 : i<3072
          · by_cases hh47 : i<3008
            · have h := outPg2944 ⟨i-2944,by omega⟩
              rw [show 2944+(i-2944)=i by omega] at h
              exact h
            · have h := outPg3008 ⟨i-3008,by omega⟩
              rw [show 3008+(i-3008)=i by omega] at h
              exact h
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
        · by_cases hh53 : i<3392
          · by_cases hh52 : i<3328
            · have h := outPg3264 ⟨i-3264,by omega⟩
              rw [show 3264+(i-3264)=i by omega] at h
              exact h
            · have h := outPg3328 ⟨i-3328,by omega⟩
              rw [show 3328+(i-3328)=i by omega] at h
              exact h
          · by_cases hh54 : i<3456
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
    · by_cases hh65 : i<4160
      · by_cases hh60 : i<3840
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
            · by_cases hh64 : i<4096
              · have h := outPg4032 ⟨i-4032,by omega⟩
                rw [show 4032+(i-4032)=i by omega] at h
                exact h
              · have h := outPg4096 ⟨i-4096,by omega⟩
                rw [show 4096+(i-4096)=i by omega] at h
                exact h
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<4650, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank9152) j)) : ∀ i<4747, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  exact U25CarryPilot.exactCore
