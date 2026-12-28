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
    let pair : Nat × Nat := if page<75 then (if page<37 then (if page<18 then (if page<9 then (if page<4 then (if page<2 then (if page<1 then (0x1a005020a0e020a0512250a0b0230e001fc4f20510f0729080332dc01c0160a10010e070301af220705020a020110090403c520070c04031b02a201994020010f040b090332dc01cf02051a01040a080301872d02a52d32a8045c35080418031d07040501c501e0030d0c0c1804030903090c0203cd0818080808040808020425040c030306070236ee043503091806032f8d02b449082f29081014090303bc08111404070d070301af260a0c1a05042d33cf01800608140d2508053793010603d5010603d1010603cd010603c9010603c5010603c02010030436ff1424070508060332dc507f070a10010608090401c4110c0c030d0c070503120b050b0305040309010205020031be018602010183010101e0100807040201f008040341050104b43284380c0228060103ad010503a9010503a5010503a038040321050131cc201805057a0414080103c5010503b038040311050101952b3906040301952b3b04180d060101c020100f040201c0201c0309050136b84402210705011001d70a0e10080706080101c020100807050231e847300f01050601338c04852010080604070130fa105720600a0e09070f03030c0132c2010204c501020185010236e33c0b091e050215010233dc0201800a040232ec01030189010334c45a2656040378010408010331e801800604040201c02018070302040700,505) else (0x71018007071206060201d7280305040201a708020707020f37010c0a0101c020100304019f2127090f0309070133e5040801c8040238010220010333b1040c04080601290f0a3f1b200d021801023001031010020204872f8503ef04033c0c070208010233e5091728030185060333e50642030e7706033c01031c01030c010333d21c030c0d1c01840b04080a0133982c400c04030c3d080203db2fb103a310542018070234af01f807033d045108080204b5328a431d14040f0703260a0905031506040c0807031203050708010601012f853f02fc260918191016050a01061ad20202061ad102023c01022ed903b3086704032f31dd019f41100f03650803202002021c0102300103101002020c0102380103180103080802020404020132d2018060070c054807022d33d901e003071b028301ce12100107074109023192740c2f18192807022d5b2d32d357200937390f20210c0201af143c031e050232860408340417210703318a018040201818060230dd59304f050408030d02160b02713402082603070208070c0b032eab028b30027e4f090810090414090818040315070204872f8503d61d033c06032d33fb01b7301805042d33fb01b33d080710070304a80f07090705032d34887136082e020208070c04110d0201872d5b2d328b01c818100f0306300f350e0335db7c032404281907032f339177330214300f0a1f1f11010e150f03019d0c340c030d03090c090201a708020e020807370a03050b00,548)) else (if page<3 then (0x2f9002f8041f14240f1a130901318a01801f22162209070201c00f111f0311060101b11ac6020201b31ac50202328804018303024001023001020801020410020133cd0411076e08100202420a0236da180206039b142904061e06026e2f8502af01c01b020305080404b531eb1f241c1c04011709036e2f853f01f0019b152b02030513040c0d0236da21040335050401bb14111c040432a55940241b05041803090a0233845020470917091f080332f004af0807090705070230b50395330203040120030902328a5a03030117010207090301db100e01020304020f09010e01012f30871b028301804e121001460a0201e00b0c080339060201e001100a0438060233d43003040c1406032d01f92fd601b0301c0606780b300b0231b8372020690126070201c027020431c61b213807180818080302ea6018072612060302a301af1237040401c130070718050201f00807030401f009060315050236e605300f0913060201c3041910040360019007080c0431010f0f0a02318a7b085d01180603318a01806001170504349e085c1804020420080532dc01af180f0a10010e080232d05c643e0d050233af01fc0d375b20060401c01b24030337241b0a0e0c0603348601893a031a1c03070301e11b01020c050204b52ebc1c03a90188050335aa08385030050401c01728030332c202e901bd0226050302a72801980f040602a728019f08300523070302eb308503bf6721070603318a01e1020501c021180304318a01e1170106050301e535b1020533b10280240304338d03d8310703190104080c050b00,584) else (0x31b87710390f083c070132d458062208381e35080132a420018040010f0f050c090231ef4041250333060136da0c09032409062d080101f730cf01801031372b070132f003a641071424060301b7091f030414040b0d0818060232f003e7071818110f070201c11e11010e0502338d03ca0f09010e29072409012d33f901df11010e060301af1138030430fc0190084f11050430fc01900858040501c03008070321060101b11ab6020201b31ab502024001022001020801020420020133e5040874182506020c03840802050602151e131f0b013191792618110504318a0180400f082106022d01f931866f1c042c251c090231850185241802021c0401170a0230a102bb01802f1819101b0801318a0180410e08220602318a0180370a1f18011a080133d161163804022d32cf018060170b2d0702318a0180410e082418070102e81f0243061203031509013001cf12120c30060201e0130c032d0502160a08781f28060232d45806620f0f21070202eb33ab0a43330a0509080301c137020407091711040433f93006087801073208090436a05f20010707060332c401e7070308050401f1070106040301c126140304713e03231601041008025729040f05030d070202d001072d02a5318a01cf08210603019f301118040301e302a42f8502d8019220090117090336de2419040612060333ac303817070d0d070302ff30f9310197380906030a430a290a0702050306070b0204b532ae380505120106080204872f8503ea0c38050336f60c1424040302d2318a2501aa0821060401e535910917040720401f07020b0c090117030414050e00,598))) else (if page<6 then (if page<5 then (0x18010308080202060202012f33fb42027c3008072109021001e0010707090711080236d1010703930107038b01070387010702ff40201008060107080002eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f008060141050101c0300807040201c0300e030301c038020401f008060121050131f5150f111509016918090132ac2a56402a15090810090a0201bb25020401c0201807040201c0201e030301c038020401e018060111050130030606150c060101c020100f040201c0201e030301c030020401e0100e01090501042c040802051d070202b1396c0a410203100a040a0101c02010080703060101b2101707110c0202030c0a0230b630024e304f050408100212040d0202ea6c0a4102030407050a0202060d00018701e132f6106c0c0b61080101b3018733bd145324500701018933a31812025a180408490a0136de080c184805012d30b51b01ff0180520e0b0512450b0136da0c0c030336e30305071c4406011b02834e01890910030c080301e0100807040301d709100b04034107011010020218010308040c04090503080802021c01030c0103040440030136e308040321050203a41804031105021b02834e018909100f03023f0a0132b20608380801020c3c050a00,498) else (0x19f28082104042d31fd018e11411e010925410a0501c02010030432ac30507f050202090f0f0a0301cf1210030401c10629010e05060201c0201f030401c030020501e0100f0302040601318a0180053b20011716080201952b013707100603318a01853b1920060f07020a764019120f050a050202080c0010100202180802021e01030e0103060240030136ef100807110806032c32c56801fe060c0186012f01050207220e0120010230100202380103080802023e01030e0103060220030102b201c0030c111f060201807807050905032d33ed0e01ea060105020710120b0130010220200202100102380103180802023e01031e0103060210030132f103f00e300107071308025d33af380180061111180709030601da030318010204030f0a0101c02018030401e0010e0907050d07010c0101082f01802908100106080331e6094e3222220408080201e001170705030a0701380102180102300103101002020801023e01031e01030e0208030109081001020408050509010401013e0102202002021e0102300103101002020e0102380802070400,410)) else (if page<7 then (0x329702a80402019720060201b1102f03042f050309101709070435ad7e12070920060f08030e724f2906010509080301c02711030401c001060f03020430050534a83501aa11040501c126020601a708062309080705080201c0300f030401c038020501f0080703021c0601318a7b083d2018060202eb33b5373f03070707090902192603020408060502eb33b5373f0a050632db01913f030707070504180a015001a807120f0f110f10090232f004aa0508070907070232d401853b38040402b301c020180106060201b534c14e32420204070235f60180202103030111080101c0201807030e060101c11e1907140d060131b80180370c1d240602318a01804020180c06022ed802b201803828190603318a0180570901180603318a0180600117010b07022f33a5353248050331b841401046050401b718082804031e625f1906010519080310570a0f40270a0e050b0a0334a9780a021c172107042d33af01bb25040501c02018030436d6084108070506052f12063803020407080301b70a3803044601ed01a6112919060401b70a370106050301d90719040205060201c0201f030401c038020501e01807030401d7091b0403020c0701018a45181e04011307060945181903020401070c040705020a0f0101e0011806053306022d31d301b81f09100f3a0701670b036001970809073106056001900f091f19010f0f090a0101e019040205050707010a290609060516070201c02010030401c00f18090f030607012f8502b301804020240705080130e6018040201014060233b62f0208018e08111f080301b828100f3a0701670f0504080c00,601) else (if page<8 then (0x18010308084003012001035919fa02045b19f91e030308023e030120043c0301339a0711032d256a0702048220020238082003011e1ab802031e1ab7020340010308021e03010804020202021c0301103002022020020204a2010320100202380103180810030140010308020e03014004020202020c0301083802022020020204a2010320180202300103101002023001031008080301400103200103211ab20204231ab11e0206050140010320040202020204030133b2071d0c180706026809034a201f03022e30ce019005035116031c09026a100f03024a38020301853b3f08070109070061480c0305071d1807420f0f410d0101e0100807033e060101e01002050180610f0807050301e010090605050201e0100f030401e018020501f0080703023c060132d32603486739060102ba2f31c3113f782807013d582b38040301af1435030335ed571a111028060302a301c0012f0805033e572b310707060202339f38018a2e0b0421080101c0300807031e080700,376) else (0x39d01060398300c030918060133af02a0071504403b0908030904140d0101c708111c0311060101c0201c03030e0601048931e1045c410c06025b651b101405032d358d5b045c0505019f1c41030401c11a21030401c020020501c11f1c03040302fb5e021a020109070201c0201f030401fc0303060402048731e304253741080408090101cf1c02181c050501eb021804140403070402ae01aa1c0218021a02010902060c0102ae01817e03043a03d4020802b101dd021a0201090305090101c020100f040301e00709070803020c080034e10101019d33c602017132c30c01a3040133b40c0201a1040102a531b70202038b018702010180010160010140010130010124010122010133c601801d030110010108010101c020100f060501040101020b020001f00e01410401048732b805220907090f112e0a0103211904030c24070103af010503aa010503a7010503a20105039f0105039b0105300c022220300c022209013e5722091f1207071f090104b5328a052209100f11180902318a4f36020831210703318a0180053218120603318a0180053b0f110117160901318a0180053b0f2a15070101952c28120410060236c42b380709070f0701318a0180053b0f11180c0a0901318a770e5c0e0a0f060a090001800101101040090400,482))))) else (if page<13 then (if page<11 then (if page<10 then (0x397300e010918060101c7081107170111070101c0201e01050c060131b2018040201e0a060201c0201e010905022f864503c7041a010306080201c03e020501e01e01050408060101c00f140d030c060230b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e030120083803014001021001020420020102a432a302020818020110300202201002023c0410030132880a02065d0c06070240010320010304020e0301400802020206080301043c020220200202201c020230010310100202300103100c04030101c020100c0305014001032001031002020d0400018060100c03033e07012d32cf0180610f18060233d1611b0c0402027e6010020d0603018060100c03050301fe01eb060b01020907022d32cf7b083825220703018060100f04040180601c030502b301f0020601807002065101801f030601e0100c03030638070130e3039d2b070a020a0702038c0c35030536eb010603ad010603a8010603a5010603a0300c0309180c0700,386) else (0x31f9200183030301c0201f03020c06012eef02ea40090180050202a52dfe03a22071050230a302f32f090c0e6e070201c0201f0306050201c0201f05040301c03f020501e01f02051a06190302040807012f31b7027e040201a131802017097106021009000180010160200202700103101002027e01031e01030e024003010180010320010310043c0301018001032001031001030208020204043803014001021001020220020108180201103002022020020208180202201002023e0210030140010320010302040c0301200802020404080301023e0202202002022d31fd019f411e0109670803201e02023001031010020230010310010302010332ac01c03f0a0710010e020f0a00018060100e01053c070130b71b01fd542c5d0310180902018060100e010906020180600d120404018060100f04040180601e0305018070020601e0100e01050438070136e9010603ab010603a6010603a30106039e300e0109180e0700,360)) else (if page<12 then (0x100103019d339709080402020602020404020233f801ee020107040318080136f018110e010915070132ef400202103002022f85048a020330b801c03f0355050320200202200103101010030102d231d1071409041c052432251c0c0230b61801a83f0a070106090f0a0132dc7d32180f0a06030180403f0a071106020180403f030f10060240010320020e030103db2f8502af5b045c4407020180403f090b1006024001032004020232ce020189371e07061101020c0b0130b6027c043e021d031805144f0117060910012f8602ac7d043c123607022f8504aa02034001032008020232ac0180403f05021a07080202010332d401853b3801060602040408030103db319047051309211311223a0718070e0130a1426101e709311e041c3503110c0031e601022d31b9018003012f851a02c739081f7a07012f8501bb01af141d05042ed2181b516a018f031d20111018780d012eea1b01bb0196193128070338019711071805073801a807090f19100f0901770b015001901f090f1913020a0a27500c012eea0198340a01960c0d110303100a2927140f0201e0100f03023c060101e01f020501f00f03020438060134c4500a26262a060131907f20211f20090107200a01318a1c03110c03090416025c0b0201c0300f03021c060133811076130402019e2f85038a107712060201c0300f0303020a02290a0906023381100183030401c03f020501f00f030204180601328f200183030230a2038907030710041559060a0e0c0131e1010431c3202001850c100600,568) else (0x1c02018070302140700368f010135e1010132e30101018001016001014801014401014201012001010801010401010213020003a6010503a30105039e0105039b0105039701050393010518040242201804024209010612060103020c3608010308040c0411330701039803041f0406039807051a02041c0125090103da010403d6040321040132d618061940021d0701038c0718014005020393180110300712070034843b040201ca0501018001011b02d10189200402101040030120010310023e03012001031004020202023c03011b03d12903032001031008020202060202040438030132f91b3708213037070132c51b02ce7c1020050b3009012e338006127705022020020233986702033010020232914f37030334ab0104019d3390070920050101ff060a201105024330b70180403f0a071f080140010310021e03011b01db767a0f05043b080240010310041c03012f8502b36120105e060230861b02d8018230180602028a60601f26120602348d0103400818110400,381))) else (if page<15 then (if page<14 then (0x241d020109120109080101c0201e010504060101e432d32663100721170302051e0c0232d42501b221040360019807031529060460019807120f20060432d4254a68091807070201c0201803040316070001800101600101080102044002012801012401011e010110010103e016370904013801023c0408030140010304020603013c0102380802020404020140020215040001872d0187019e2d5b2fce01af490722730c0103871c09030436e3010603a4010603a10106039c01060399010603950106039018040311050236e31309030809300701018830b0018037090f080924090136e437020432fc7d03340414060202d73e3802020212070201872d34e24803020330080436964803020c270f070336e3010603a5010603a00106039c0106039901060395010603903804060e050236960a3e050c270a0e080302eb308503f30c2711070510090133aa6f1c0438191c070232ac245c5f081a070107100a024c3303020202020608040c3303020406020c040c0a01318a018708022f21180b0801038c0441060e07060236fc1d020109120309080136e33903140907060101c01b21030401c0201c0303060601019f221f0117070602402817050401170106050a01318a0180370a1f180a070201be1d021c01020702140900,476) else (0x7331db047c040201c0201f030204060131d90c0804030c1f7d0804329f01067331dc037a0201031808000180010103f0600201200102080102024002011030020104a82802012d32cf01f8071110202108014040020278010338082003010180010340010308041c030104c001020180010340010308100202040c100301200103081802023e0208030130a102d82a281009600c05090140010320010302040403012d31aa02d423180601500803201e02023808020238010318010302060217040036e1010603a20106039f0106039a01060397010603920106038f1806011130060136a136072101190707020180350b350405012108014001883601051c1e060418600b05018040380305019907120f1a0601051c090102eb33f60e01260a090513090101804038030501a907030e2a06060401c03b0301110502018040380704040180403e0305018078020601c0380601050c10070103ed453287431d020a04020c0a0b0101a320020532e101cc601d0401841e070501c1021d030432e102c901881e1a031e070336fc010801be1d020109120109160900,410)) else (if page<16 then (0x3b252410302400102082002012d32cf01f80711012f1f0801021e02013298710b0401205717080101872d31bc03a6483818070210010236960a3e12260a0e1008012ff001e01f03020c01af070233ac019f0202309a01c03e1213720602060a410d0270060208380202202002022018080301028f01fa31da0b151532093809022c33fd02402006092001170a0202be2e32cb437a16060230c702a5040c180c142513060811052c070907110101b5358f130102070f062307180b020180403509010513070232d401851a18380a0602081801c003034001032002020232d4254a680a050460019807031529011701060a010a08781f23050201b334c41f201b261f071c09022eef03bb4f2003050601400103200402022f34af05320520041803090202020419040030a201a21001c0012e01910701328a01027131e102022d31df02022eef02f04303022eef0390230302732eac03ad0204018006012ed702f4407f0401308a01c0192c7b05012f8501b301c01709220579080133a5200e127105012ed701b3019f22371806022f8501b301c01709220e70080131b0180202021c18030c0a6f0b0101b732ec0714042a170d32490a0101e0180703023c060101e0180711040201e01f020501f80703020c3006012ffa1001c0171803100f4609022eea1c01b27c442030012c1a290b0133942807030718472808012f85028b43250b370c02083f030608180e01038131a20714042914040d21112315110e0103903807030e10060134a30810030425050e090d210b06410e0234a308132e170d322b0d09080b012f8503b4790604013288047c04180500,600) else (if page<17 then (0x1c0202030102fe2d31a10239413e07022d01ca31dc610403018040201e0402018931bc206f1005025a31cb040d610e040c08024331dc020431df407d03030180403c0303018060020401c0201c02011b060004b1010101c0201c03040201c0201e030301c03c020401e01c02010181050136dd0106039e0106039b010603920106038f0106038b1c02011130060136dd0106039f0106039a01060396010603920106038f0106038b3c0201091806012cd6067a061a05000180010134f901032d34ce020334817a20030234810192020334997a020330a202d74d4504032f34b43203031808020235b20509100180050334c6126e0303358f320703035d33e767190601400701338701f80a023c5f060320010308023e030101ff030e130402338701f80d3b5f050320010308043c03010233cf019e01053b060101f807030f1e05022d34ee02032f34b43a03032001030801035b34ef02045b34ed01100402020e0202040c3003010a0851271f28060132f9033047201b25070132ac01b0103f03020221080133ae06126f20190600,399) else (0x1e01c0303063806010909101a22025031080101e01c03030e050201e01c0309040301e01f020501fc0303060830060101f731b70180240401319c1b0180061e050131b60401830303039d0106039801060394010603900106038d010603883c03030e10060131b7186806120c06011a0109090c0506012f8504ad0202328f01044331b6200183040231f920087b040231d9401003033299080873040231d03f050507100a060a680a022eac03e0020302f0704d021c050003af0102202002023c01031c0402023e01031e010302020180030120010201fe010908130502040102024002010180601f06030835070110300201338f6007050c0c0402060c290b0101f731b7061e015b25070101fc0309191f21060140010201fc0309182105024020020204010202200201081802014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02040301018040201c030501403e020220200202600103201e02023c01031c0402027c01033c02021b0400,377)))))) else (if page<27 then (if page<22 then (if page<20 then (if page<19 then (0x17328501800301338201bd062417037f070130b201c01d0a17060478080130b701991b052202050f080d750b0130b201bd0624210870070130a202d7131f1803090c08030283111e0f010905096a090130b201bd0624170613070230b201c32426040330a701bf0a1f0a0e09030c09032f861902b13f0a0710040b090330b201c31d28050a06022f8601a101e80a0710040b0901690b0132ed41020e020c030d0a680a012f02bb432eac02eb018006022f02bb2eef02eb255b42070101e01e01050438060101e01f020501fe0105040830060101c03e01050418060101c03e01050c050201c03f020501fe010504081006012eef03b3372020031e07000180010133af01fc0d375b050333af01fc0c0f384c06031c0440030120010304023e030134af01ff12160402200103040838030120010304100202020e0202080830030140010204200201021e0201018633ac28083820011a080101c01f200306081307011010020120200403012f02a5328a05161c2507042f02a5328a053205200418090201b501b633d405320920070432ee66051a1822070117090201e331d601f0040b0908303001090f06030617030d1103140104ac010201c03f1468040232df02a16c7e120e06024001032002021d0400328601027131dd02022d31db0180030131a20102070509030524050f080d770e0131a21827030608070306090731a218270306080705040105040203750f01308601e01c030531a24206081006060870090131a23f0306081001050402040a6a0d0159328101a30455030c1420411c0b00,579) else (0x28a6060450308060235ab071429050f080d15420a0406222015130e0a2a02050a0332ac0180403f09050432e15201ff050c313942080535aa08380180040633b301ff2120013610070701c10e3005040535b0404a300302040107100a010180403f0504090f0701019d31910180403f05040c0c090130851c02d85b5718060201c10e300504010e0702028f339a07080c2905170d15173007070e02028b01c03f030f0609070102bd7032bd0415281f3009080a0132ac0180403f0908090708011801b70a06200306080703060b01029133a1050c312415420507070504200e002ed70390019c0301018001013281080872040107142e03041b290524324206011e0240030120010302043c0301200103020838030120010302100202040c0202080830030135ad01930a202205013e0220030134e8437e0a080d060334ad018001850e0a23060201fe0102071b1d1f07010204020235b2024037031c23070335f7661f1a03031c070132a2603030080705040d130712062a0e024001030208020232c402e708132805101532090435b313052305251b1723090301fe010608221107070204b531aa0e4111050a0908172302050d0201fe010216062303041809012e24322b17050101ca318a70070e5c0612080102eb33872d0f1613071206230707110d0140010302100202080810030120200202021e02030132f002fe56130502053606180a0202eb01ca32810806550706110902019d31910180403f0908070301c31c200a0710060235ab601e22072006020f011f0b0032b2010245328701801e0400,582)) else (if page<21 then (0x80830030131f81c010307111009460902404002022f8503ea020332880c2f0303328018081708090126080320202003010180010340021e0301018001034004020202021c03010180010340081803010180010340100202020e0202040c0202080810030130b858681709180f0a262009080f210e001b01eb0180600f10063b080134a31b290513040d1307070b0f0c025f3070030403db2ee901b1183e6753060d131f050c030180601f030204380701018732f304180a08027c08020180601f03020c06020180601f030605030180601f05040401807f020601e01f030204083007012d32e90180601f030e07032d01f92fd6026a740c061633111f0903050710020180601f0307080607020180601f0c080429070135901d019b030204080f21090133e701f00f0908303001091503061a1e0e0131aa0e4e0405181a05031d0a0235ec10102638051c070131b2018d020826061d031b090132ac018047083505032f02a532860405161c2508030180403f030204060232ac01c7083003020202180901018040013e04040180411e20050506025801f82f850285720e0a06012f17090c0302bf338b21101109050917350401170d01028d4f03010e100c045504160b0130e701a52024291320401f09080f110d020180403f030e050235aa01082d34e93f0818217f070430a1028b01c03f0404018040033c090503048930e25b042914040d131f230b042d34e93f08380180060535b03b450a300505359815019b030601c31c20030501c7041c18030606030180403f05040401807f020601c03f0302040810200800,587) else (0x19d329b7c0e0302060101c030080601270600432ce70180030136e1050901180623070136e1010603a20106039e0106039b010603970106038f0806012120060133c4070e5408110601018040380601050c07012c32e102cd3f02010912010504160a08300e010912012f048530a03835542f070401c0032d0807032607000180010150010135af7c1546040108010204400201202002011801011401010e0101400102380102040802013c0102380802020404020140020225040037040c04080703020c640a0136de0d0703040394090c03180425070134e04d0190030536e3010603a4010603a00106039d0106039901060395010603900804032120060136d703090804031019180901028f2d328b01e0100f030617350c03090d0102cd3e050309270a0e080233fa3013524a1108070334a908067211050501c00130070705060101c03008070302240700018001010180010320023e0301018001032001032f8501cd01ff140a04060202023c030101800103200802020206020204043803010180010320100202020e0202040c30210400,405))) else (if page<24 then (if page<23 then (0x5a33a026182f1029070101f0080721040201f00f020501f80703021c200601140d02151810124619090130a202ca3f05050710010302040f0c032d01b531cd01ae300306010722074c130d0133ab070977040231e6436e030233c6160c4c040233c63d31030234c43822262612060132cf30100183040230a102e307182d0b03600802339701046f32aa20590605014531fa0204328d01052f31e030100185050231e643020332d201042f32a5047c04022f3290102065050230d601f0080406021c5c080232ff10463f04023291186814040232ff0105713290020532d1301001830403339801047132a97a0303338110091763050333c6010532a96e0c030301c0300f0302042807000180010103f05002013c1a9802023c1a970202100102080102024002012020020140400202780103380810030104b401020180010340010308040c0301041ad00202041acf0202400102100102300802020208020143329235018d04023b1a9602043d1a95043c040230100202300e020238080202380103080602270400,392) else (0x33d706710f01033d070110010308043c03015b32d101f80712060731080110010308200202021e0202041c20030140010208100201018902d2329306245408070202010201f80102043011010e080101803d122907050907010838020233fd010333eb4002033010020233fb37020334ab0104019d3390020433de4f0709040230080803015b31bc020d5b0230e001ef083018380671130520110e0236d70106038d01065001a807123005035001af1206200a070708014330e570503807051b1424120b0201af14240a080502400103100206030140010310040429040033c4010232d40102019d01032d32a902022f3293020201b430a302f5022c05023383311203027132a3020433b40c02040180050133bb010332cf40020332ff1020030231ac01c03f03021c0f6908012d01b731ab01cf0821110107280a02018101d0140d200f21070231c401c32d030531ab01cf082111050532ec030c0c092004080a1e600b0131c401b70c240a30060230d002c4210717050433942001070c04071108033288380401050203190c015f0b0133c60103339801030390133d03021d2043030102d3329010043d050302d33290102021093f070101f0080703023c280700,450)) else (if page<25 then (0x100103040838030101f0030c03061823070110010304200202081820030131fb018013030101891ac60202018b1ac50202400102300102041002012e33d301840602066a030308082e0f0d010e01012f97640a01b60a460a660a090a012c1ad802052c1ad70e023e05023c0102301002022c1ad802052c1ad73e020e05020c0402015b01b531c43801800a2e080a0224030f3e0e0201f0030c031f0619030801022d02002fb30390018f030133ab040f0182040132d001022d32a5020245328f018003010309030c0920020a0222025e0c0101f00c030938050101f00c0321040201f00f020401fc030918200501019d32900401830e050101b631f601bb151516020212062a0b0234ab0104019d339002080b050133842b06070705115d0a09013592051a40050501349001026f33a302020187338d02027131e601bd0302713296018d03027131e0301001830502019d2e2ed803ad700502338f0818630402318001c03f0505170f5112090234b20103019d339702033381010332910180060c04023285018008022c0500018001012f34bd026b10050234dd018202032f34bd02730403080840030110010308023e03015b34b3771004030233d5020a027a01033d290a00,454) else (if page<26 then (0x1f00f0302043806015b01872f31f5080187043c29071206310d015b33b301866a070806042f33b301866a090501031e090201f00f03021c0502019101020b0109060301f00f020501f106080306050301f00f05030401ff0302041820060101f00f062204022c5b2d5b2d30d14c061801e710080920182f11171913011b01db762b4f0f030621170a0101811e213f040201ff060a030401ff05040718081107012f86028a019f08191f20090802048931e1045c20030607020180403f03020408070132e15201ff21200136103a09022d33ab0801f0010608210f0a07300c00018001010e024003013c0101100103020838030110010302200202081820030101f00c03211d050133ac01801103013001023e021003010c010140010302080803013e0102301002020e022f03003390010232d301024332d102024332cf0180030132bf0e28200a18060232d8300107070907050d590a0101f00e010938050101f00e0121040201f00f020401fe01091820050134ab040f030132be02081c610c06015b01e131c801b710310703020f24090a0d01338a010432c901044532c7087804023397022051040201c03e010504082e070033d401010180010131bc3e02246e050132b05e02010c044003013e010132c214382d0400,473) else (0x1f806011130050101f8060121040201f807020401fe011110200501010d180613050401070a1004520d02070f0227030204010707220b030a3503020505121908030a350307170b0e470a0901712fb203957c040201b430a302f520601c04360800018001014201014001010a010101a501024001020408020106010140400202780103380802020404020103d3010302e7010402e2010402de010402d7010402d378040333050002f7010402f2010402ee010402eb010402e7010402e304030181040103ad041d0201090601452d99067a063206000180010110023e03011004020202023c03011008020202060202040438030110200202021e0202041c0202081820030101ea01807f0603081f0701404002023398370203103010030101800103400103018701e332bb0e161a020e0801018001034004020202020c030101e32d31bb647c1f0938200f110f080e0a0f0133fb0104019d32e0020433c63730070905010180010340080831040032e102d10e02681041300800,379))))) else (if page<32 then (if page<29 then (if page<28 then (0x1f80711010f210601080103022002021010020201ff050c070a20060101e2349e36110b1f060134ad018001850e2a05022d33a50601f8010608131d090233d801857a08091017070234ad01807e1514050335ad01930a0a1605023485018006731e0c14070201ff0809110e080a070130b201bd2a24040330b201bd2a170d54060203db31e6092505170d02520902400103083802025b2d31d902c9177404082b09023e0208030101fe0105090a29060201fe010e0a092007070104040201400102080102780602030101805f100c030137070004b1010133b601023388010232cb01024332c902024332c701800301019d329b077904017132c30408780501338a010433b404080276050101b430bd02ca3b030271070101c0380601050c70070132f91b1e0a071063070101c0380601051c060231b601c3390212050301c0380711040301c03e020601f80601050c050301c80f2c060107070310600a0131b601c03828015f060131b601cf2906250502029c1b2807040301bd1229060124060202b72807090615060202a5122f111305022a070707030211070202a008122a04060199081329050f08070301f91b2e0f03050d070232ec06192003021d070302b728070f09050330f101fd400618010c5d080101b12a070e03100e52080101c0380601052b060201b718290601210f07022e213e0801b603070215190604020201090107080805090151180171329b4b35360500,534) else (0x8200202021e200301404002023808020101800206030104390200018834bb031c11080710061307073a0d0134a31803042505070c040706021107070238110101f80703020c3006017801073a0204080c0407061307122f0f0132fe20044d07142d07017c12094e1a0501120802018803812f8602b70d2014040d13070711290e0101800e57200207020e08025b32d101f807050c070722090101f80703021c050201f807061b040233d7018e01021e361f0208120a0201f80705030401ff03020c040301ff060b030333ab018e6a070703050210090201f807050d040332fa01f807080a050301d201ff050c010f060201ff030e030d20060101f807050c111f060101f807030e131d060101f807140418050201f807140d0f1106015b2d33e0450183030507032d33ab01ff03020330070201b533a97c0183040501fb0411100403018834a7126a07070e0c17090201ff0503091116060201ff1404180809060101a001fa0206010302080404080414080e0133cb040e094e13060602112504380d0003af01023808020206020180030140010308047c030102a311030d2001070772090140010308100202040c70030140010308010302200202041c0202101060030111030d1c0401050207155d0b0103150329050707090d5c0a010711101705050710010d0c4f0c0101b72d33e8105605035b2d32ed01cd3101241a0803060240030134a30f07121703020507100a1e0608330f0108010302103003012d01b431f70187086919062a09013484018e0140161a050a1221370b00,573)) else (if page<30 then (0x1fe01020f130c113e080001800101308601c736144e050104023e0301380101020e3003011010200301404002023c040201018001034002023d040001fc030306083006012d5b5b2d31ab01f0010e070203152030071825110101fc03030618050201fc0309030401ff0306081020060101fc01020918011f070134af018001910f0719060101fc0309031014113c0800348301012f850102432eac049003010180010132cf301076040133920271030132ff10086e040132ff102003022eef02ea4010040232c0030c0903290507100d02560c017132c650030131b001d9070907030c03074c0a017c0402027e010302024003013001012f02bb2eef02eb018025060104010302202003013c01023e0204030101fe010207182003070104023b0300338901022d338702022d338501800301019d329002080b1161070101807c020141050132c62031030101807c03030301807e020401fc020121040201807f06081320060135af027a0212060a0219070a013383010431e62b0180030233ac01043381067a060401019d329b08016c02053a08000180010171329b0e2f4005013c010135aa08385632050108100202020e30390400,439) else (if page<31 then (0x2a4070f1019070a0703030603052b09060401c03f05030501ff030204040402a4161019070208070306051c170a0710070201fd16290502110960080133cb080202030306082b031e070802018a019a161019070a1502590a0130f301f9261907050501991629050202180f510901019c2f8502cb30140c0718034e0a015d01c0110529090810164a0a0131ad01d009010707030618090232ec490e1011050231d20201be02201f070a08023f03020408040c040b0306480c013f03020c07050d10080230a202d30803061801030b0a470b0101ff030204083006013291552b030101ff03020418050201ff03020c040301ff0306030401ff05040810204007000180010132e15201f80711031c1278090133b54001b806122f06032e240202019d31d8112b060e0511080204872eea03c50e0402338b010510060920220c060230b801c0201f0403048732af080654050120041e0c18050202043c030103f0010201ff241c0302040438030101bf30018e121b060e05111a05350c01040c02020808300301048732af09052111220701358f0103028d173085028b33210601041c020208180202101020030101b531bb018b4001a064053b080230b201a0201611170404053209190c0140400202023e023f0400592dd90180030101fe0105040830060134ad019d02401f152d070101fe01050418050201fe010c15040201fe01050c040301fe0109030401ff05040810050234ad018001880b0d20060101fe01111502193e0700,553) else (0x18060100c030306070101d709100108050301d70a0f08010605070101e01008070302440700038a0180020140027e03014004020202027c030140080202020678030140100202020e0202040c0202080870030140200202021e0202041c02020818020210106003010e01cf2101050405050401460b012d018834a5047740060135b2185f04040202023c0301020602020404380301020e0202040c0202080802022d33a901ff03020330070135af7c070e040235af7c0c092a050101ff03050c24050135ab027b200402021e0202041c020208180202101020030135af7c0d17040201ff09090f04020389030b0602040a070201fc0311030401ff040d07091b06012f2d32fc0185730711070301f807050c040301ff0503091017060134ad01800184010b100716080101ff03150c14050135af018912140c05012f33ab01920264070a0707180a0201f708061b070806010b030c040b081810123f0403410d00048a0101338301022d33810202019d329102022f2ff4038b018004012eac038b057b040101c03f020601df200302040870070131fb146c0301030306082b0306070301c03f030204180602030306082b030717080201c03f030e1060400700,449)))) else (if page<34 then (if page<33 then (0xe22351b30050101f0080703040602060103021c070107050508060524400802070309050304291828180a0101e0180703020c060131fe01e0030d50012610090901018a308d02d0072a10050a0306013b0c0233fc054039040301e0100f0302044807000180010110010208010202200201200102080102021002016020020270010310100202100802027e01030e0208030101800103200103100404030110100202100e020218010308080202180103080103020602030101e010080601470600018060100e0105044608000180010110010208010204200201200102080102041002016020020270010310100202100802027c01031c01030c0408030101800206030110100202100c020218010308080202180103080103040404030101d127020301e0100804030501200103100103080202450400070708120f1907051d430a012d32cf0180600b0c050606440a00,338) else (0x2d33ba100183040233fa010433cd027e024c050001800101181b02d1018d2205012001012001020401020210020160200403010180700c03040160200202700103101002020c020203010180700e030201807c02014b050001f00c03030201f00e020301fc020101814a0500018001012f34bd02730403080820030110010308021e030110010308041c030101f708060a040201f807030f061806012f33cf65211905021010020231d101fb0735095706032f34b4320303180802022eea1c01b27c73222c0208025b34d00204358f1a1f0110050130861b02b357090107071805340f0c0120010308020e030101e2349e361c0d05013585060199030320010308040c03010818020232b601f00f0504012607031b03d1190303101002021001030808080301200103100206030120010310040202020204030130891b5101f94050200503490a0033d2010233a701022f33a5018003012e32f306122a6f0601050304030e1f030e40090132f91b213f040232f91b32030332f91b2f032e30480700,386)) else (if page<35 then (0x1f00e0105410239070101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e030120010310010304087803012001031001030440020208384003012e52020201ad4f032e04010c042003011001030408180301600103101002021c0410030120010304020e030120010304080803012d31cd01e010143c1d200802600103041c020210100202700103100103040c040301200103100202020180600304180a0701024d0a00181b02d101ae040133fa010233d101022d33cf018003012d31cf01e0100c06060301e0100c03030678070101e00b060b0309294f08012d31cf01db150c061d1c0802120f0c032d0304084509012d31cf4001a01c0606181c440a0101e0100c03033e060231fa0201de10021606030201de10020d050401e0100c0309050301e0100f030501e01c020601f00c03030638060201e7090c03041c21070202af0c0a0c03091f1940090101e0100f09393f06010f0c031d100f05053b0901181b03d12e040101f00c03091805011802ec019a14040101e01c030306084c0700,411) else (if page<36 then (0x10021e03011004020202021c03011008020202060202040418030133f83e2f0302602002021001031b03d109101005010180010320020e0301181b03d11d0402018001032004020202020c030101800103200802020206020204040851040001f00f03020418060130f0018048180718030e08010180601f0302040850080003af0102101002021e01030e020180030120010310047c0301200103100103020878030120010310010302404003010e022003011001030208180301600103101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e01050478070101e0100e01053c060201e0100e0109050301e0100f030501e01e020601f00e01050438060201ed0a080504350340080102b5010a01b20d0f17180703020d394e0b00,333) else (0x1e0102338701f80a023c570603180802020602570300349c01022d33f302022d33f101800301018933e1731d040101e233eb69030201e233e638030301e2348618361c050101e333cf0180060814060101f806011110050132f37c150a0b050135b20e573204040e572108040203070103560b0035cd0186020101800101080102042002011e01011010020135aa0838560a0c06011801021c04080301060101018219d60209018219d52002085806021e09021c01021808020204010233c80187020d0f0304070102550200349e01022d33f502022d33f301800301180708042907030e34090118070804111f030f3309012d33e808612405017804030b0103120701039c0105039801050394010503910105038d01050388040311100501359c01022d34f102023481019d02023499018502022f33ce180801830502349e01042f33f302042f33f1027e040201e134e40f03025b34ef02035b34ed020331d902e015027a0503358f3902035d33e70180030434c44d330604025407000180010130b71b02d12e5b050230b71b02fd540920510700,405))))))) else (if page<56 then (if page<46 then (if page<41 then (if page<39 then (if page<38 then (0x18001012f33f1027904012eef039060030130a302da40084e05012f33ce20403e05017c04020202022003011801011c01021e020403011e01021c04020202025b0300022d5a34c704022d349d02022d349b02022d34990180030135ee5639030101d001fc020401807c0201210501358f201903012f35831e62110d06012f35831e621205022e35a2670d0c05012f349502042f3493067a040234f0066713065a06000180010108021e03010804020202021c030108100202020e0202040c1003016020020234817a02032f34b41a0303081808030101800103200206030101800103200402020202045904002d2ec5018003012f8602b277103905012e2360030201f807030e040233d701800806571f020802100a012f2ec1047c04050135ec1c3c030435ec2335023705022e2360030335ec5802290e025807000180010106022003011c01d201f906051d06011c0101080103021010030134ad01807e06010b0d070201f8071101060a06011801021e0208030104570200,378) else (0x5b30fc02eb030234af01035d33d4130180040101e01f030204087007015b33ed01030d69060101e01f03020438060201e01f0206030105080b03020c080301e01f0306040401e01f05030501ff030204083006021404060b070809184009010191019c0c130903080c051f3d0b0101e01f06030835060201e01f03060833060301e00f1009010832023b090134c201035d33e74d33040101e01f0903082d0f31080101a91f060b141c03112c090146019a1f07020902131a05112a0c01030905030403261808021b6b1801ce12070302130326070c0305050731061128070134c20103090a5a2604011b6b01e01f05043813131a0a0130fc02d30e0a6818060134c201035d33e76d030234c45a1313040132eb0e3249040301ff0302040810060134c45a1b0b0401018b349e0f0829490602060a600b000180010102041c0301040418030102100202040c0202080810030160200202021e025f040001fe010504081006010201fd050705020529023e025e0c000180010104021e030104080202020618030104100202020e0202080810030160200202041c0403011c03eb0202018001032002025d040032e102c9087f061806011257130d17050135af7c06030301fc03030e10050135af7c150f5c05002d34ee02012f8503f05b0300,478)) else (if page<40 then (0x2d34bf02022d34bd02022d34bb018003012d34b640310a0e0601029230bc02c7053b16230c080103860d01020b0501339e427d0604012d35bd02022d35bb02022d35b9020233840185020201b234bb04018004022f34bd02042f34bb027e04022f34b0084043050231d90180120302028f348502032f34b90140310e060303a6010403a20104039f0104039b010403970104039301042f34b9780304080402720804026408000386010202ea0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c02020808700301023e0202043c02020838020210304003012f34a307050a09041f020418010c0d0201be25041803050420031f0204063207012a01b607090f05061f090f260b0102021c03010206020204041803010c5d120f040234be28050a0e0d1a07110901020e0202040c02020808100301048931e1043d0403028e33ac04402d150a07012d34fc07050a022b0624121709610d001c03ea020134c001022d349702022d349502025b33e902025b33e70202338f0180600300,400) else (0x180010108020e03010804020202020c030101b533800204020216050f020a020c07060209160913012d35aa02032f34bd026b040308080803011002060301100402020202046904006f2ee50202592ee30180680400018635be0201018735bc020101b733d4018c03010180010106021003010c01015b33d90180030234a90806720809060131d601f00f09381f121008020801020e020803010401010e010208080202060202015a2f01f72ee901ef01842b25111a080901670e005935bb02012d01b634e103015e01f632eb030101e333d4018d030134d701022d34bf02022d34bd02022d34bb02022d34b9018003015b34b207012063060134ab060c026c12060134ab0e6f060f05015b2d32ab01ff101117094704070b0103ac31d90e720e05022f35aa020434b971040b040234a9080672060206046609000180010108010245339501fc06021c2040070902041002010e0101048931c5080854080c07010801020c040803010601016f19e802077119e7086806020e07020c010208080202040402010201015b32b301f0153b37100301650a005935c102011734c10180640400,420))) else (if page<43 then (if page<42 then (0x338101fc0608064f210406720a000180010102020c0301020602020404020235b07a06020871060034e301022d34e102022d34df02025b34b302025b34b1018003015b34b9014039050132eb0e12204908060101b732eb404906027007000180010102040c0301040408030101e32d33ba02402e0602020e026f04000180010104020e030104080202020608030101e32d31ff01bb41030a220802040c0403011002026d04003481010133d30101019d32e6020132d001012f34b0018803010180010133d010205e04017132a30241040132ff10083e040104025128040133e320020133dc0c1b030110010108010104b431f014070401040101026b02005935b7020134e901022d34e702022d34e502022d34e30180030134aa070801403f060134ab0e720e04017134ad0878040234ab0e72030334b10107018934af080140310608080134e101042f34df02042f34dd02045b34af067a04025d34b701202039060234b30678030334b108012057050334a9080672040434b1080171040402b301041c361b0602066a0a00,396) else (0x202027b040001fc020121600501181b02ff52040101fc020141040201fc03020401fe012120407a06000180010133f501c03e1213120807010202047904001735990202358701022d35850202018934a9020233d10180020134ab0608720401338701f80d12482106013585010431d90e571b040134ff0d12291807050d0f780a000180010132c401b11e01c017181011010e0a020206027704000180010134fe023e030234fe10304c04012f3583067508050104020603015b2d31f702c3312506032d35a91b2905070c040d1a0a02040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135d9010135ad010134ff01015b34d6020101e301025b01022d01020234d402010180010103dd2ed8039146040135bd0102358f01025d34b420030108010104010102730200018735b10201018735af020101e134d7020101e134d50201358d01022d358b02022d358902024334db0180030102983f0402142404081e09012f358301800302358501042f3583067a04022d34ba403106720600,399)) else (if page<44 then (0x1c0300807040201c0300e030301c038020401f0080601210501038215020101c0201807040201c0201e030301c038020401e018060111050133da01023f050507100109040c09011c110803062d34da110107070907041e190703060e010b080102f9080703020c08070202df0108029e41100e01050406080202bb2019080706030a080101c020100f040201c0201e030301c030020401e0100e0109050131be0102039f0103039b01030397010303930103038f0103038b0804030101c020100f040201c02018030301c030020401e01008070301860600018001810200308101800180030001807f020035ad01022d35ab01807e04000180010101fc0201413b027d070035af01022d35ad018003012d33ad01fc0c092f060233af01fc0d1720050233af01fc0d261140060101fc03090f092f31070133af01fc0d12251f210701338702a40d261f131f070109090d031f1f031e080133af70018c0d0210252f110901029c0312131c041f0704338f029c0d262d07030e0c090135ab0d12251c0303140a090135ab0104453593027e027c06000384010202ec010202cf010202020180030102206003010240400301018119d60205018319d504027c0406017c02027b0400,455) else (if page<45 then (0x1c140c0309040f0703028908300708050507010401013e0102221ab60203221ab50203202002021e0102300103101002020e01022d1ac602042f1ac5040c040238010318010308080202060202012d2f2d31ff01e010060501b70a030b02080741080201e10f08072005037501a8070708021007050106120f28050402bd10080719050401910e0121160a06042d32fb01c030080706032601ca0f071008071b05210a0208020e0208071907031e0a0201c0310e051c05022202af11010f3f06035b32af01b7072317060402c9310e030502ed010707090706030703021a040803020c0e021e1a070502d7021e0218050211080201e11707050c050201e010090638050330a201b101dc1d04042f8501bb019f2404062f8501bb01c0031d050502bc09100f1910060433ab04060e040519010809100f03070d080304190709070401cb2612060105020a060f0a03028809100f191306041103110408070306030c0a03018d0401a229040d1004080402ca3f0703071001030b0903308d02d70a201005050a01b60a20030d050a080302e120070907080907020f0504010f08071b08080806080d0212200601060b0603011e19071305045602eb0e0109100604029f1e170b180601020708060b0205170303010d040101870900359a010103ac318b65030101e0100807040201e0100e030301f00806014101860600,508) else (0x1c0350901050c0718080101c007191e010513070101f0010707050b060209130903110c18070301c00f121704033394170205030707090709025c01c2271a06011701060902041724030112060130010220200202100102380103180802023e01031e0103060210030101b7182903060711010f1a0601051c090201b001c33c03044902b304022d0e060301b001c03f0509050301f9070f02101a06010707130b02029e152c06010e040f0802010c15270e0a0907020609060b1e0106030f090101b201bf1029040401c020020507050a2111180705080202a937040c0c0703020d09010c01011b01830401ca22040807040401ec0405030338070232c503020c102f060301c0013703042eea1b01bb0196193106042fd81b4f01fc01020903090c200c07180e0202ac03300f0915060202bc09100f191006036001900f091820030d08030f05041f1907090f080201c31a0a17040409012b060107070405010e0b02043401ac0c0404071910030c0b022d02dc0703170505038907030707030601030b0a020c0804030c0a1507030a01b60d040f0a10050a0902510291100f30050302ca4603071103030808020f300302041801050409031a1e010501030507022d01e332be070718022f17010a0b0138010220200202180102300103101002020801023e01031e01030e020803010191010b018d01a63003070907030c03070b0101c020100f050501870700,526))))) else (if page<51 then (if page<48 then (if page<47 then (0x182703020408070504180a013209080304030a0410090131df0907090f032d070301a201b20e310e030d070301c038020407061b20180504029c3f030e1007060301d72404030302e9411f0301030e070101c020180705050201c0201f030401e0180703020c060101b102020c0c033607020201de020e0f05310702030d0f0d04080716080201e01807060b0501019101ac142803050f070201e71803022b0806022c0408030409030306030a0231dc0a320809030b0602090a0101c0010601020b01091820070501c31d100f040302ec01070291040c040b050301d6070d130a150a0306090101c020100f05050201c0201f030401c030020501e0100f030204060101a701073011031c070201e0010f0f05140717080201880b00018419d40201018419d3020110100202180103080802021e01032419d202052419d1041c04030e0103060240030101e0100807053d060102aa110601210f30070101cf10190601052b070102af05090121172807012d32fb01df030501c31c11080722060120010201e0100f051d05023010020238010308080202221ab60203221ab502033e01030e010306022003012d32f901df1904042d34ad0806011e110807031f0b0101c0300807051d060102ba1509011127060201b001c3320304010c12200a181801870800,486) else (0x2b329030d11010207050304018a0c0010100202180103080840030108023e03012001031001030804020202023c030120200202380820030140010308021e03014001030804020202021c03011030020220100202380810030140020e03014004020202020c030108380202202002022001030818020230010310100202300103100808030101c02010080705014001032001031002060301400103200402020202040189040002b00f0504010f080741090102b201060401d10b100f05030198070812040501e0100807040301e70c0804040301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e30070131f002be18020807110703061b0f030e0f060202a501075001a807111028060307140d20080721070101a708120807031f1f080101c0380204060b10030503110d280404061b0f19040407060b300805042d34a107111020010707031e0b0101c030080705050201c0300f030401f0080703021c01880700,380)) else (if page<49 then (0x200103100202030102bf040913040d1205050301018d0c0001e0100c03030638070102a50705071d100c0321090102c5010602c0010602bd010602b8010602b5010602b0300c030918060101c007191c0311060101c0201c03040d2c040807030603030e0a0101c020020501c11f1c0309050201c0201f030401c03c020501e01c03030608060101c020010f010e05070101c007190718050301c020100f0302018c070033e10101019d32c6020160010140010130010124010122010101bd03271814050101bb05201f12050110010101e01e01090b050101c0201f0909050108010101c020100f06050104010102018b020002bb072907092706012d01f00f09011703130a260a0102b329040f24050102ba2902080b050202c7010502c2010502bf010502ba010502b7010502b3300c0222050102bb010602ac0730030402ba29070908050201e130be02e81108071f070107062a110807031c080101b001c0201e0111060101051923040c020c0105040c0c0102bd011e1904040289180705140717070202c91f19070314060202c93008070512060201e92018030407060201e9201807050208070102b32907092007060102ca0711101703011d01090a032d02df041a0103060804018a0a00,463) else (if page<50 then (0x200802020404080301023e020220200202201e020230010310100202300103100e02030101c020100e01018f060001b001e01e030501e0100e01050438070102b20e33030502c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060101c0201e030401bd0a160a170109070201c0201f030401c03e020501e01e0105040806010183019f0d1e161e01090404018e0b00101002021c01030c0440030120010310023e03012001031001030408020202063803014001021001020420020101c00b10081c05010818020110300202201002023c0410030101c020100f040140010320010302b13c060510050304020e0301400802020206080301043c020220200202201c020230100202300103100103040c04030101a11f3c030201c0201c030201c030020301e010020301e7090c030401400202018d0400,333) else (0x2060202040418030102b10d020820191707012e31c1400302103002022f85038a02032020020220010310101003010f05040720030204180f0a0140010320020e030123060a060a01de0d0406110713061a0d0f01400103200402021c0308042905031c030809081c030c080132af010340010320080202020602020404020202ed030309010303070201c02019060208060101cf2d030a040201ef010531eb2d0f030531e60111210e0907060201910a0001e0100f03023c060101e0100f0306050201e0100f05040301e01f020501f00f030204380601021e01d0021204021503020418021e0e0101c0300f03021c060101c0300f0306050201c0300f05040301c03f020501f00f0302041806012c02be32f91b3711060101c0201f03020c060101c0201f09040201c03f020501e01f0302040806011c0103071101020408031c0407110303010306090102d820020501a018281008070603019009001e01030e0240030120010310010302043c0301200838030140010210010202200201081802011030020220200202201010030140010320010302040c018f0400,414)))) else (if page<53 then (if page<52 then (0x1f91b2e070b050307030e032e0f030508020c3602040805040c030903151405070c09030106050e2802050f04040d0b01019f1e231f040206050a022a010618080201051009200302040c0d0a0202b32903040911060302df0d080904030106050c02062202050f080b0301020c0c27061404010c0a010f090304111206080c070a0b0101fa063b0403080f0103090a0108010101c00f110f04032f8624421e019f1011210e100a02019f1841030302ad01064001a01828040401c020020401b7181118070502018501da10050a06060701040101221a02010306120703030a0102019302002d31b7020102be010502bb010502b6010502b3010502af010502ab18040242050102b7071801103706012d32fa01a907070a0e0220260a012e308d02c91f19050330bb02c91f12070717070102a20d130b350d0601232001de01051a06040216200c0c0102af1801103007019207002f856b01e00f1005044708011b02cc020c200502101040030120010310023e03012001031004020202023c03012001031008020202060202040438030101ff060a203005012020020232fd0103301020030101f0030c091b1d1f070140010310021e03014001031004020201f0030c091f19031c080140010310081801910400,469) else (0x380802020404020102c841020302dd010402d9010402d4010402d1010402cd010402c83804030202c83306030305014001030802020301524201bd030e3111100101950a0002bc010602b9010602b4010602b1010602ad010602a81804031130060102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e10060101c020020501cf111c030306060101c02018070302019407000236950201358d01015b34b6020101e301025b34b402012d029133d9030160010133df57020148010144010142010133ce0f01203605010c090304140c2e070101fe014127040102b80429030302a1031809200425070120010102c72d0f1b040101020c090329040f080207140d2104030703020a022b060e160901040e430302029030e03b0f02b301201110090207030203050402280707080b0202aa102807090615070101b70641011105027301c00c32010b0613080103040e47040202a40105029f182d1411050102a403180524050710080203090305042c020307010f0b0202b10c0b2b021309070207030e0329050f08080202a01a2a050f01070d01930900,419)) else (if page<54 then (0x40010320020603014001032004040199040001e0180703023c060101e0180711040201e01f020501f80703020c30060102b93807030e10060101c0201f030204019807002001020801020240020110300201380820030140010308041c030140010308100202040c1003012020020233b50103200103081802023e02080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806010197060002ba010602b7010602b2010602af010602aa010602a71806011130060101050418060111082809014201b607031e1a060111090201c0380601050c06020807080105260601050903100c0102b3042806010e03010f090102a705090107060201112008080c0101050c0d23050501c0201e010504060102cb2817030618030703221a02010306120102040301960c0060010108010204400201103002012801012401011e01011001013801023c0408030140010304020603013c0401950300,364) else (if page<55 then (0x712eae03ad02019c050020010201fc03111104020401020240020110010202af1c020930050101fe01180c1d230601400102040102022002010818020101b90719071906060120200202201c02023e01031e0204030101b001c01b21040201b001c0201c03050120200202201e020201fc030a5204033c01031c0402023c01031c0103020202030101c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c0201113006010207083003050302b7010602b2010602ae010602aa010602a7010602a33c0205029e241d020109180701221d030608110203019a0900180840030120010308023e030120010308043c03013499010320010308100202020e0202040c020234c601050b30050140010208200201021e02011010020131ef40020208380202202002022018020233ab10100801990500,322) else (0x18b01c31c2003060602018b01c03f0302040602018b01c03f060318060101c0011f1f05050401c03f02060703021c04070411101703020408100901040708012805072d34a604211703020408070901a00c001e0240030120010302043c0301200103020838030120010302100202040c0202080830030101e01108060504290701202002023e022003010390010202041c0301400103020818030140010302100202080810030133ab02130d040120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe0105040830060101e31c0504080f21070101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440030120010304023e0301200103040838030120010304100202020e020208083003014001020420020103901e020110100201202004030103ac0102200202019d040001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a8010602a53c03030e10019c0700,389)))))) else (if page<65 then (if page<60 then (if page<58 then (if page<57 then (0x2aa010602a708060121050202a609050a1e0320070102ba0e0118061a09070102a3030e102005040711101b050807070201c0300803040301a607005001010801020440020101fb0411071824060120010201f00c032004011801011401010e010102b00d23100c0501400102380102040802010c1ad802020c1ad702023c0102380802020404020102cd010402c8010402c5010402c1010402bd010402b8380403040140010308020201a5040002bc010602b8010602b5010602b1010602ad010602a80804032120060102cc010602bc0c041904060e070102b00c030504030c10190c0a0101c0300807030201a4070002be32f952030120023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c020208083003012f8502ea0203202020030140021e03014004020202021c030140100202020e0202040c020208081001a1040001e01f030204083001a00800,349) else (0x2d34ba02032d34b802031001030801032f34b1020502b70801200402021e0202041c020201ff03020c07182007010c03050403150c031809012e30c1028a02091f0f11080133b30102400102081002012d32ab01f8030421060301f807140d200f0601020e02016f31e04003020838020232fd01036f329002033010020233ab0709030230080803010c03050718041907080101f00f0302073606027d19d202037f19d10203400103100206030101f00f0302053a06027d19d202037f19d1020340010310040401a9040001f0080703023c060101f00807031e050201f0080705040301f00f020501f80703021c20060101c0300f03020401a807001001020801020240020120200201380810030140010308040c0301400102100102300802020208020130100202300e02023801030808020231990103380103080602030101c03008060101a7060002ba010602b6010602b3010602af080601212001a60700,353)) else (if page<59 then (0x4001030208020201fe0105010833070808013e0102301002020e0201af030001f00e010938050101f00e0121040201f00f020401fe010918200501019d3290040f04016f32c30c030101c03e0105040801ae07006f32d202016f32d002010c044003013e0101100103040838030101fc030903152f06015001fc03212d050101f00f03061823060110010304200202081820030101f00e011e04014001023001020410020101fc030315290f06010e01013c010237199202053919910208360502301002020c0402010201ad020001f00c030938050101fc03090731050101f00c020401f9030321040201f00f020401fc03091820050102a1030a0334100601339001026f32a3020202d90804020e02260702019d32970c0201ac05002d34aa02032d34a81003022d34b00203080802025b34aa0f03035b34b2020402ab01070140050110010308023e03014519d202034719d1020310010308043c03012d2f2d31cf01f80706032d32ab01f8010621060201ff03020c102f01a90700,381) else (0x4001030204040301400102080202012d32ab01f807111020070201ff11030e0e110101b7080003b1010101f806011130050101f8060121040201f807020401fe0111102001b606004201014001010a01014001020408020106010138080202040401b3030010023e03011004020202023c03011008020202060202040438030110200202021e0202041c0202081820030132cd0103103010030140020e03014004020202020c030102060801b1040001f00f030204050201f00f060338050101f1060805040137070101f00f03021c050201f00f061b040201f00f0306040301f00f05030401ff03020404035b32b301f001020c060502a901020b01070218080201f00f0505172006010c060a1103050201ff05040118021d070101f00f0302071c060201f00f0a1701061901b00800441a940202441a9302020e024003013c01011001030208380301100103022002020818200301300102551a820204571a814003033e021003010c01af0200,366))) else (if page<62 then (if page<61 then (0x1fe010c15040201fe01050c040301fe0109030401ff05040810200601010501030e0a061a080101fe011414040201fe010504150a1901be080004023e0301380101020e300301021e2003013c04020140020201bd040001fc0303060830060101fc03030e0729060101fc03030618050201fc0309030401ff0306081020060101fc0303190c19060101fc03090310141101bc08002f850102432eac03900301020240030130010102f001020401030220020201fc03110b0620060102f520080e04013c01023e02040301040201bb0300018501fc03030301fc0201212005014e0201fa0201040d2b050201ba0b003c0101020e300301021e02021010200301380802010401b9020001f80703020c30060101f80703021c050201f807061b04022d2f2d31cf01f80711070301f80705030401ff03020c10050201f80711030d20060101f80711070c1d060101f80703022b050201f80714041811060101fb04031e170901b80700060240030101f80304030e3106010801030210300301080103022002021010200301083802023e0208030101fe0105011b20060202040b10061a060201fe01051c07190701b70800,432) else (0x1e01008060101c706001001020801020420020120010208010204100201181b02d129040201d31008080c050110100202100802021c01030c0408030101e00711030201e01008070401200103100206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c504007e01e0100c030306070101e0100807030201c4070002023c0301020602020404380301020e0202040c0202080830030101fc03040e2a0501021e0202041c020208180202101020030101f50a11050b15060101dd041e0504080d01c10800038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c0202081802021010200301023e0201bf040001fe0105040830060101fe010504182001be0700,349)) else (if page<63 then (0x2a4030a070c14060101e01c0303060801cc0700200101200102040102021002011010040301101002021c0402020c0103020202030101f00e0101cb04002d34aa02032d34a61003022d34b20203080802022f34aa0708040302ab01070120050110010308021e030110010308041c03012d33ce20030210100202180810030120010308020e030120010308040c030102ec09200302081802021b02d119030310100202100103080808030120010310020603012001031004020202020401c9040001f0080703021c060101d00d0502080514070101e0180703020c060101e0100f03020401c807001001020801020220020101ed120603071806012001020801020210020110100202100802021e01030e02080301200103100404030110100202100e02021801030808020218010308010302060201c70400,314) else (if page<64 then (0x40402010201d5020002b4010502b0010502ac010502a9010502a5010502a00403111005012d33f302022d33f102025b33ef02035b33ed040201d405000390010210021e03011004020202021c030110080202020602020404180301101010030103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f030204050201f00f06031801d006000e022003011001030208180301101002021e0210030120010302040c03012001030208080301021e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c04200301100103040818030101fc03030e0b140601101002021c0410030120010304020e03012001030408080301041c020210100202100103040c04030101f00f05040118060220010310020201cd0400181b02d12e040101f00c03091801cc0600,326) else (0x20e0202040c020208081001e104001c02ea020101ff030204081001e0070002041c030102080202040418030102100202040c02020808100301021e0201df040001fe010504081001de070004021e030104080202020618030104100202020e100301041c04030120020201dd040001fc03030e1001dc060001e101022d33ec02012f8502f0020102022003011801011c01021e020403011e01021c040202020201db030008021e03010804020202021c030108100202020e0202040c100301081808030120020603012004020202020403015b33ce18070101d9060001f807030e1001d8060006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d7030001f80601111001d60600080102042002011e0101101002011801021c040803010601011c010218080401d50400,325))))) else (if page<70 then (if page<67 then (if page<66 then (0x121ac60203121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed040034ba01013381010132d3010132960101019d31e6020131d001011001010801010401010201eb02002c5834e90301018734b902015b34b00901ea040008020e03010804020202020c0301080808030110020603011004020202020403015b34aa08030302a40701070101e9060006021003010c01010801020e020803010401010e010208080202060201e703005b34b6040301e605005934c00201080102041002010e01010801020c040803010601010c010208080202040402010201e50200018933d40f03012d34bd02022d34bb02022d34b902025b34b902032f34b1020402be010402ba010402b7010402b3010402af010402ab08040201e4050002021c03010206020204041801e10400,309) else (0x1fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d020002900101028801010284010101ff010101fb0289020002020201fb040002020401f90400020404030102060201f7040004020603010404020108020201f5040034db010134ad010133ff01015b33d602015b01022d2e02022d33d402010801010401010201f3020002020c03010206020204040801f1040002040c03010208020204040801ef0400,292)) else (if page<68 then (0x1cc010101c8010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001da010101d5010101d1010101cd010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101f1010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe029b0200,278) else (if page<69 then (0x19b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101b1010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b9010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d002c50200,280) else (0x193038902000197010101930101018f0101018b01010187010101830381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a9010101a5010101a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019f02e90200,278)))) else (if page<72 then (if page<71 then (0x18a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a010101910101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c01010197010101940101018f038d020001a8010101a4010101a00101019c0101019703890200,271) else (0x5a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015e01015901015601015203cb02006701016401016001015c01015701015303c902006901016601016201015e01015901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501016101015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c01017701017303a90200,218)) else (if page<73 then (0x2701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501013101012e03ef02004301013f01013c01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005101014e01014901014501014101013e03df02005301015001014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015301014f01014b03d102006101015e03cf0200,216) else (if page<74 then (0x236a302002b36a10200369e01002b35f902002b35f702002b35f502005f35f202005901012b35c902005901012b01015c0235c703002b359d02002b359b020002bb01012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd020033eb0100019b01012b33d1020001b301014301011533bb02001533a502002d33a302002b32f902002b32f702002b2ff10200152df702001804e702003504ca02002f01012701012301011f01011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c03f90200,262) else (0x2b37ab02002b36ff02002b36fd02001536fb02002b36d302002b36d102002b36cf02001536bd02002b36a502005901012b36a30200,53)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank9668 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank9668).symm
def seedValue (i : Nat) : Nat := bankIn (if i<4747 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<4747, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank9668) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨2003,0x1bab07e03e01d40ba056024c0f2066032018407c03c01b80a003e01d,36,0x12601c703e986950eb40b1c3a982e724dc49a493906241a3c18b84f387720ee21f68252106e218e43388b211710a0043ec94506e709901f883ee87cc1b4633c45510ad7⟩,
⟨2003,0x37560fc07c03a81cc0ba056027012607903301900c203e01e00dc05001f,18,0x4f38a901a3c49c8937126724c212243e989f420dc4a283f107dd15ae1f306d18cf1⟩,
⟨1234,0x6eac2000e505b824c0c201f,66,0x3b992341204470856d85251c2a1dbc4ba04e51c8a25c452209cd12b6347893904d6144a28fc39b8a880e521c085190a2d0fa618202698aa20fc413483ee917122c844f885d0ad72514346868e0efc1422413c68d90530f44132037389e50e301338274877e1c643cd07518dcc1e401fbc3f984e81ea41f306d18cf1⟩,
⟨1235,0x100079033810407c03c01b80c0052020,4,0x21ee179428006e7⟩,
⟨2003,0x6f5f7540f8075024c0d006703080f807803b01b80c804001d,15,0xd1c1bb09310e6e250c37f91640dce1f703e60da319e21c085598d21⟩,
⟨4747,0x37540fc07c03a81c0093033818407c03c01b80a403e01d,43,0x24301b70970074e0d103ad038b2184108c874115f22bc1cdc2520aa615ac1f4c21f86b10bd8134c2c186031a30346868c8d1c09901b9c691106d0fb81f306d18cf114a8299493712721a3e1c085598d21⟩,
⟨4748,0xdd4edf353414107e03941700b0054829014009303c818406e01f,20,0x1d06135853a9160216c1c8487b86e70fb81f306d18cf10e0427dc528905314ca49b86908a11⟩,
⟨4749,0x1baa0bc03f01f00e505c02c01520a4050027012606101f00f006e01f,51,0x329416d051a05ce1cc03b904a4154c45b086110c815ac42d485a10ba09ac39e0423886315d230745b10a5424be122493092670e0427dc5288a6524dc2844280128c150e2a4483690531a3849c868f8d220dce13203ee0ab31a421f306d18cf1⟩,
⟨1234,0x2000e505b824c0c201f,68,0x6f00e7028d03db194a0b68173877209482a9885c116c2184432056b116222be45788b2128d0a004a302ee128b0912497c4fb8a5424c229445329267150e49b83ee0a9124e42acc8368d221a3e13483f987ef1b983cd0719077e09d013a468e0d2115d230745b10efc1ea4414c50887a209901b9c3e60da319e2279438c04ce⟩,
⟨1256,0x1b52078039415009303901a80cc031,17,0x126e0bb849c82f70d1e1490279c50d8d210f98368c67890531422413c5440d1c⟩,
⟨1257,0x1bab078039415009304001fc0fa06a03080f806e01f,24,0xbd8177093712721a3c29d837504cf09d041b8829850421f61b9c26407cc1b4633c4544078509ce45e09450d1c⟩,
⟨1257,0x6eac1f20e505b824c0c201f,52,0xdd429104f38d1e24e449b893392610912349425209920a4e25908d5070a1a503a1071484e90f0a139c56b8adb09bc3d687ae8f5e20ae33986890efc14221e8826409e50e30133856f07f10ff21fd426907cc1ea4368c678906e20a644f88bc128a⟩,
⟨4747,0x1bab08083e01d409303c019c0c203e01b80c005201f,23,0x3d6c5210ad709dc130c6908f5209901b9c3e60da319e2438487d928a1522299493712721a3c2ac468e0583⟩,
⟨4747,0xdd584041f00ea054024c0f006703080f806e01f,26,0x2678ad715b63d6c7ae0a420bd81a3894585dc1a421f307a90da319e22b788bc128a152249b0532926e24e434785588d1c⟩,
⟨4749,0xdd584041fa0f8075024c0f006703080f806e01f,20,0xdd4139c5210adb1eb63d7c6908f521b4633c456f117825142a44532926e24e434785588d1c⟩,
⟨1003,0xdebec8b3a00e505c02a414009304001fc0fa06703080f806e01f,23,0x32941ed82da07d60c3438184cf15d230745b1117824be498493712721a3c141087d86e709901f306d18cf1⟩,
⟨4750,0x7c03a01ca0e006482f01700b00548260126088,8,0x1af648305d891c41784346068c8e29⟩,
⟨4750,0x3e01ca0e006482f01700b00548260126088,2,0x73c128e⟩,
⟨1003,0xdd584041f00e507002e012607803080f806e01f,49,0x128e107e08202680ca505b40c3c5210f5c15b60fac282077715ae4a3494589f714a2089c532926e24e4497c5488d1e24c22abc5588aae1a3834845748c1d16c4414c50884c80dce2b783f887f90fea1f307a90da319e242e887d928a⟩,
⟨4747,0x1babda784041d40e0054024c0f206101f00dc06001f,37,0x59f0cd218105240a8806ae1e0c3c2870509ce2b6c26f0f5b1ebe2b5c31a077b0ad41ac81b984ff0986140068e0f5224e049cc68d84c80dce1f306d18cf115bc43ec8bc128a⟩,
⟨4749,0x1b52078039415009303801a80cc031,4,0x152429242741053⟩,
⟨4751,0x3757a6c080839415009303c81a80cc06101f00dc06201f,21,0x7570e0a139c56b8adb1eb63d7094685ec0d1c177093607cc1ea4368c6788ade20dc414c8bc128a⟩,
⟨4751,0x1bab080839415009303c81a80cc06101f00dc06201f,12,0x13ce2a4068f127224dc4a3c83709f420a6413c508928a⟩,
⟨4752,0xdd58928202079035818407c01f,8,0x1ebe1f8826d87cc1ea42b788bc128a⟩,
⟨4751,0xdd584041ca0e0054024c0f206603080f806e01f,9,0x128b251e286c6909053209e4a406d18cf1⟩,
⟨4747,0x1bab08083a81c00a804981e40ce06101f00dc06001f,9,0x12721a3c49b894005dc2516179856f128a⟩,
⟨4753,0x1babd36040415009303c81d80ce06101f00e006201f,29,0x75b120a1e182738a7615b63d6c7af8ad715441cdc4a185ec0c061a382ee126c1ea42b788bc0a88145a34703e8916425141f306d18cf1⟩,
⟨4754,0x1babdbf6d3c2020fd07503040d406703080f806e01f,9,0x6ea09ce292056d8f5b1ebe2b788bc128a⟩,
⟨4747,0x6eac2020e507002a012607903080f806e01f,37,0xadb1eb8136852209710e40256c551071d15ae4a489400d1e24e449b8948928b14a42a203810a32145a4a3c68d0d1c1ea4414c50886e70f982b788b2117825144a406d18cf1⟩,
⟨4751,0x1babda784041f00e507002e012606101f00dc06001f,45,0x6690c1829209308a8807b60f903c1878519d81c142739209233a2b6c6830f5b1ebe2b5c31a04ff0986140068e127024e6346c82984c80dce2b783f88f520f9842e887d916422f04a289480da319e238a494583eb⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨4753,0x1bab08083f41f00e507002e012606603080f806e01f,36,0x24dc49c89338d1e24c2279c1ed83e40f0a33b038284e72412467456d8d061ebe284426406e715bc1fc47a907cc20dc414c85d116422f04a289480da319e238a494583eb⟩,
⟨2352,0x17e0bc03e01d409304001fc0fa07903901a80cc06403080f806e01f,10,0x49e89300e60136838286e70f98368c6788aa2⟩,
⟨2352,0x3757a6c08083e01ca0e005c024c0e406603080f806e01f,50,0x104928e108e106410403db194a0b681878a481eb82b6c49812721a3c279c5440d1c15d230745b10a1109902b783f887f90fea1f307a9106e20a642e88b2117825144a406d18cf125160fac9478a1b1a42413c56b9291044e497c9309267⟩,
⟨2352,0x1babd3604041f00e507002e012606603080f806e01f,34,0x5d88bee108e0f6c42f096424e40f904b7072f15202a384bc093024c2499c26406e715bc1fe43fa87cc1ea4368c67890ba22c84a2c1f589f420a6413c508928a⟩,
⟨2352,0xdd584041f00e507002e012606603080f806e01f,16,0x13ce2a4068f127224dc24c04fa0a11209e41b8945105325200fac6d18cf1⟩,
⟨1238,0x6a682f011807282e01600a9050024c100079033818406e01f,6,0x73c084709ac38a44318702⟩,
⟨1003,0x37560e505b824c0c201f,47,0x2b6c7ae04da148825c4390095b15441c7456b92922500347893904d614a42a203810a32145a24c0945929007d613a48bc116421744a2868d0d1c1df8414c50887a20dce279438c04ce15bc1fc43fa84d20f983d486d18cf1⟩,
⟨1257,0x6ea41fc0fc04001f00e206703080f806e01f,5,0x6ea09ce45e05650ad6⟩,
⟨2352,0x375214107f02000e206703080f806e01f,6,0x37504e722e42b6887a90fb⟩,
⟨4747,0x1f20e505b824c0c201f,64,0x17ce2f086bc1209238232943850d2705b43a10714830f0d1c1400498077709d229d47ad0f5d1ebc415c68c0d1919cc34485748c1d16c43bf03d104c80dce279438c04ce15bc1fc43fc87f509a41f307a90da319e2348893609f714a22a1c548906d1a38414c5328d211422497c930926724dc49c868f83eb⟩,
⟨4751,0x3753b7cd2004041fa0a804981e40ce06101f00dc05201f,16,0xdd4139c8ba0ada0bca17983470a751eb63d7c69087cc1ea4368c6788ade⟩,
⟨4753,0x6ea41f808003c819c08203e01b80c0052020,4,0xeee2b5826985e6⟩,
⟨4754,0x6ea81fc0fc07c03a812608003e01a00ce06101f00ec06e01f,14,0x3ad89310f0c250c37f84e722f045905650ad61a441c085598d21⟩,
⟨4751,0x6ea82020f807502a012606703080f806e01f,37,0x4cf22e42b688af11640e6e2a989490f5c14ea17b02f71291251e180c2ee0f5209901b9c3e60da319e22b786910a87152241b468e126c14a8299493712721a3e1c085598d21⟩,
⟨4754,0x1ba9dbe66882020fd07c03941c00b8052024c0f206703080f806e01f,25,0x6ea09ce45c856d115e22c8254420c83db19d82894904919d14ea34187ad8f5f1a422b783f88f520f98368c6788702⟩,
⟨1228,0xdd4e9b02800fc07282e015209304001e40ce06101f00dc06001f,7,0x2b5826184cc09901f306d18cf1⟩,
⟨4755,0x37afa9a07282e01600a9050024c100079033818406e01f,3,0x13588b210ba⟩,
⟨4756,0x69b02fc0e505c02a414009304001fc0fa07903a01c80ce06101f00dc06201f,33,0x371067e0e1c1ce10b8064843a01ed916222bc329439b82da0b2e2890186878309b4133c19d8ae9183a2d8826406e70f98368c678925f24c2499c38104e7⟩,
⟨1238,0x353420d07282e01600a9050024c100079033818406e01f,3,0x13588b010b6⟩,
⟨1003,0xe505b824c0c201f,65,0x128e17ce211c10410b8194a458816d07e3061e29d47ae0ada252845d026b0aa615ac4a4c266128c252438a4947870215664a2c92f89f714a84984528822714ca499c543926e152249c88368d221a3e0fac3fa87f90fe22b7826909e50e3013382640d1c1a422ba460e8b620f983bf07a90da319e2414c50887a2⟩,
⟨1228,0xdd583e41ca0b704982040c2036,24,0x1e2c48f868a11cc239a1b5c79a0f0b1e062b5c56d87dd0fbc33a068907cc1df8415c7ab103c0dc83d486d18cf1⟩,
⟨1230,0x69b02800fd07282dc150093040018406c030,24,0x1a4a37588d404890d8c12586f10de70bec130493085dc24ce33983e6104f0f440fac81e06e41e683d486d18cf1⟩,
⟨1234,0x3757ac7072824c0d4066,9,0x9e71520347883709f42514414c8278a11⟩,
⟨1238,0x1babd4d03e41ca0b7054024c0c2036,44,0xd3614006fd837307de067420401d307e2211c1ed8f0d19dc48f88ce11d80d8c37886f385f6098249842ee022724ce49b83e60efc209e49cc68d90530f440fac7ab103c0dc83d486d18cf1217443ec94504cc⟩,
⟨4747,0x1bab07c839416e0a804981980c2036,42,0x24b069b091237ec69291d823501b184ea8de21bce27242fb04c124c2171853184d21a3c49c826b0ce60f983bf0827927024e6346c3d103eb20ae3d5881e06e41ea4368c678906e20a643ec94504cc⟩,
⟨4748,0x1a9a08c03d01bc0c805b829014009804981840b001e,23,0x12241b40dcc0406349c1f883fd235e0f6c25e9261044e499c423926e19cc33a068907cc1df83d486d18cf1⟩,
⟨4747,0xdd583e41ca0b704981980c2036,36,0x1a5046c04e484bd24c2298c269127225183e9c4ef8d931c2225906878e292516133085d128a19cc33a06890efc24e049cc68d905307d6415c7ab103c0dc83d486d18cf1⟩,
⟨4747,0x3e41ca0b704981980c2036,14,0x5288a65150e49b8548927220da347c9458a1b1a383484829904f⟩,
⟨1230,0x6eaf4d80e505b82a012608003080d8060020,11,0x2b5c26705040f4443ec94505f60bb81f306d18cf1⟩,
⟨974,0x1babd3603e41ca0b7054024c0c2036,43,0x259078903ef148237ec2f7069b099c3c341f8923e23b00f383630de21bce130493085dc24ce34703e60efc209e49cc68d905307d62ae482b8f5620781b907a90da319e228b4513928b0998347893904d6⟩,
⟨4748,0x6c8c1fa0f907282dc1500a004f824c0c2036,21,0xe371e5e341492506c613aa379c77e104f20ae3d5881e06e414a6289c94590531e683d486d18cf1⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨4751,0x6eac1fa0f907282dc1500a0049818406c030,40,0x1c6e3cbc694124e235846a86928dd6091212582fb05da097e13049460f3419cc34483e60efc24ca49c09398d1b20a61e881f590571eac40f03720f521b4633c426610fb2514347893904d6⟩,
⟨4754,0x5000fa06102080f8060019,3,0x14101f883fd⟩,
⟨4755,0x33a00f907302dc1500a004980d803c018,12,0x23381b186770de707b613049308f5220781b906d18cf1⟩,
⟨965,0x6c8f3440f907282dc1500a0049818406c018,24,0x1e201b2071b0d93078a0f6c77e07a21eac40f03720f521b4633c4516928b0bb44a4c1f5904f24e049cc68d9053⟩,
⟨1736,0x37560f907282dc1500a0049818406c030,46,0x4ea8d251b980f0067711a823381b186f384bf078a12582fb05da25264a4856b928f19cc1f3077e104f24c4499493812731a361e881f590571eac40f03720f521b4633c45298a272516414c26610fb2514347893904d6⟩,
⟨1736,0x1bab07c839416e0a8049818406c030,25,0x4960bec12242ed04bf098237246f106c80f983d48932927024e6346c82987a207d640f03720da319e2133087d928a⟩,
⟨2517,0x6c8c1fa0f907282dc1500a0049818406c031,41,0xe2d1d2033f06818cd520a80b6c5208a480ed20bfc2f705eb24be176825f84c125183cd03e6126524e049cc68d905307d62ae482b8f5620781b907a90da319e2289c5440a2d25163470940069b⟩,
⟨974,0x6eaf3440f907282dc1500a004f824c0c2036,29,0x408108a0fbc7868dfb247c47603630de71df8413c9398d1b20a63d5881e06e4079c1a6c29886c81ea41f306d18cf1078a347893904d6⟩,
⟨1007,0x33a210007a03c41d00e507082f01740b70580280126091,15,0x3af87480cb61c5a38dc67e0efc1ea4368c678927024e6346c8298cd5⟩,
⟨965,0x37579a207c839416e0a8050024c0c2036,55,0x11100d38971091214586e603ef05b62904524076905fe17b80e985eb0bb4089826083ce08420f1492f8d1a24e049cc68d905307d62ae482b8f5620781b905139059151028b49458d1c25144a0034d86820a621a243e60f521b4633c456b89d50d90347893904d6⟩,
⟨965,0x1bab07c839416e0a8050024c0c2036,58,0x3c40a710ebc3b5c56d8aac13b433e478b0f101bf648f891911d81482292036305ee0bd6379c2ed04bf24c20f1456b89d50f983bf0827926524e049cc68d90530f440fac55c90571eac40f03720f521b4633c45138a88145a4a2c68e04cc22f04a289400d1e24e4135834d86c8⟩,
⟨754,0xdd583e41ca0b7054024c0c2036,33,0x2da24be0bc825f84c113b032e47088de20fde0f1434485310d90347893904d615d230745b107cc24ca49c09398d1b20a60fac7ab103c0dc83d486d18cf1⟩,
⟨965,0x1babcd103941c20b80520280130093040018407c030,9,0x50807e20ff41ed87cc1b4633c487d928a⟩,
⟨974,0x69bb3460f406f02dc1520a4050024c06c01e,19,0x39143698eb5239c349c8d811af1a9e379c25f926119cc33a06890efc1ea4368c6789265⟩,
⟨1007,0x33a010007a03a81d00de05b82c01520a4050024c06c01e,16,0x18263c807518e4519fa1b2c8d88de7097a130460e8ce81df83d486d18cf1⟩,
⟨754,0x6eac1f20e505b824c0c2036,47,0x46b06950d251b9812241b40203108a089893383ef0d360fc41fe83c507b60f387d389de13be364c70889641a1e3a1071482f2217413309450ce61a241f3077e127024e6346c82987a207d6415c7ab103c0dc83d486d18cf1⟩,
⟨974,0x9303381900c204901800a403200a,23,0x201c01001cf039605c00b2110b217043f400190df21b803540ba833b183a17d83e60da319e2074c20405f9⟩,
⟨1228,0x3e41ca0b7054024c0c2036,54,0x5d58c7719aa189416d0a751bf61774188068e0d360f384238ae21e1a108491f11d822fe464494986c60bb834845748c1d16c41f3077e0a11209e3d585438d1c145a4a2c936022724be49846f38de20982499c93712721a3e0bc81f5903c0dc83d486d18cf1⟩,
⟨754,0x1f20e505b824c0c2036,31,0x349c3f991af07de12f44ef8d0f1d0838a42660de20982499c93712721a3e0bc87ab103c0dc833986740d120f983bf07a90da319e2414c1f59057⟩,
⟨1007,0xdd584001f20e505e02dc1500a004982040c2030,9,0x4fe0ef014e43ef07cc1ea4368c67882f2⟩,
⟨1228,0x19d008003e41ca0e005e02dc1600a8050024c03c01c,26,0x63c0fd318cc33d490a11ae1c6c47606ca046819fa37ec5b10d1a1a3233a077e104f20ae379c2608f521b4633c42449261⟩,
⟨1238,0x19a20cc03a817c0bc05c02c414009f04e824c0c2021,20,0x23502ffc6168bdf17b82ec01ed82da07e20bd46730ce815d230745b107cc1ea4368c678925f⟩,
⟨1736,0x1bd7d3666883300b7054028012608001f00dc060020,12,0x7b62ec00e982010360177011387cc1df83d486d18cf1⟩,
⟨2517,0x2fc08003f81d80d603e,3,0x1e2052c8a56⟩,
⟨1395,0xdd5e9b81fa0be05e02b01500a004f824c10007f03b019c07c03a01b80c0058028,11,0x15cc2ea06670b1219a82cf8ce81a24368c678928a⟩,
⟨1395,0x3757ac7cd106602000fd07c83941c00bc05b82c41500a5050027c12608001d00dc06002c,44,0x3bc0b6c1ed8cc8176029201008602036c15402b984d213aa2b6c5560cf519fc38b471b05701df8413c93812731a36414c3d110570dce1f3087091782514497c6f38f521b4633c49400a88152049fc68f0d1c⟩,
⟨1228,0x6eaf3a010007c839416e0a8050024c0c2030,46,0x6428fd318cc12f490a11ae19f634142b9927224dc1b2031a0ad70a00141027f84d60998122424b03ef0978379c33704c124c2346868c8ce81df83d48829904f0f440fac82b86e70f98368c67889e50e300bc887d928a⟩,
⟨1395,0x668825010007a02f81780b8058028012606701c00c005200a,14,0x1ed8bb003a608040db119e0ae0476867e8dfb0f983d486d18cf1⟩,
⟨4747,0x34db9a209403e41d40bc05c02c414009d04981a80ce03701800a404800a,26,0x6490d8d19900f6c524084503a618082fc81b60aa033a07a912731a361b9c3e60da319e24a0068f127224dc2a205168d1c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨4747,0xdebe9b73440f907a03a81780b80588280126080035019c0c203e01b80c005200a,29,0xbb017b8120c1ed82da233a46a81f882f51a4e34a028005700ad44a2c6730d1215d230745b110e124be122424b10fb0dce1f306d18cf1⟩,
⟨4748,0x1babce884001f20e505f82f016e0a8050024c100061,28,0xdd425d8520896e1a022b6c38b8f031a383d486d18cf10f442ae417911782514347851684d224e449b89338a6324e049cc68d9053⟩,
⟨4747,0x1bd7d36e6882000f907a03a817c0bc05c0280126080035019c0c203e01b80c005200a,7,0x15cc94586e70f98368c67890e1⟩,
⟨4751,0x8003e41ca0e005f02f016e0b0054028013e093,20,0x1fa632146a78c6619ea48508d70e3623b033f46fd8d1a1a3233a077e0f521b4633c48279057⟩,
⟨3326,0x1babce884001f20e507002f81780b7054029414009f049820006e030,47,0x365c8d78e901a9e3aec563099c14901e203c18adb0c0428905560cf50aa033f87168e360ae033a06890f521b4633c482787a220ae43848bc128a0bb44a0068f0a88145a1348939126e24ce298c93812731a36414c68e128f⟩,
⟨1007,0x6eac2000f907282f016e0a8050024c0c2030,43,0x3f4c6428d4f18cc48508d70d2619f633f825f928b25180fbc68d0d1919cc33a06890efc1ea4368c678904f24ca1e881f5905713ca1c60179128a044c1768269127224dc499c53184cc24e049cc68d9053⟩,
⟨1007,0x375610007c839416e0a8050024c0c2030,51,0x17e442281c217c608045d40c0018ee14ec1e004960a084a483ee84bf15ae3ad433707f30ff03c806e60ea31e680fbc269127224dc17685319267099830746740f5224c4499493812731a36414c3d103eb0dce0bc83e60da319e2438487d928a⟩,
⟨1228,0xdd588a43fc1f808003e81f20f107282f81700b705802bc11c08003e80f8076037,13,0xa710f1031c03af071215582b6c78b0ebd20a2415c8bc128a⟩,
⟨3326,0x1bab11487e02000f9074039417a0b705802bc13e0930470200076037,21,0x78814e21d786380adb0e242ab067c8f161df8414c3d1105722f04a286f38ad71e683d486d18cf1⟩,
⟨1228,0x3757a6c08003e41ca0e005b82a014009f04982440e406a01b80c405201d,50,0x1b80347036825b851f8cfe0b0613a02660d1524a84914100923e236446c48d78ba81800319863b86b11d6817b060e8ce81df81e88373906e20a64384945068f0a621a246e60f2015ae3cd031205dd0f983a8c9478de70d363d486d18cf1⟩,
⟨3326,0x10e83a817c0bd050027c126091,10,0x63b8c00182e30746740dcc1e403d486d18cf1⟩,
⟨4747,0x6eaf3a010007c839416e0a8050024c0c2029,66,0x6088ec6235e3b5c46484bd1204235c4ce05230a4e2590789123e246433f856d8cf9148229d868f127224dc133016d02ff0bdc33a05748c1d16c43bf068d90531572415c89f128a0a62497c7518f2013922a203ed04a4091237309308ad70d1e1f3079a128f1bce13041f5869b07de279438c02f21ea4368c6788d1c⟩,
⟨4755,0x1bd7d926b1c12607f03e819c0c205c01f00ec06e031,20,0x121424b44b8877212ec25043af07570e06346068d0d1922e245e034786890f983d486d18cf1⟩,
⟨1264,0x37579d008003e41ca0b70540280126061,60,0xa462140422896414823c3878a8cf919e43c2c56d929309a434783aa127224d449b82ea04f00bb84a2c82c8a880fb412902448ad713923c806e60ea31e684a3c6f384c124c2347077e127024e6346c82987a207d62ae482b89e50e300bc889f128a0d361a3c29883ef1ea41f306d18cf1⟩,
⟨3314,0x375610007c83941780b70540280126061,52,0x1192235c7ec851b1db83b5891a8adb1c6e476c7858aac12c833f46fd8d010e084a306740efc0f44415c4f2871805e44a2834d868f0a623d485220a41145a134853185ee0bb449c09398d1b20a61f306d18cf107de2ae468f127224dc499c2780d1c⟩,
⟨4747,0x8003fc1f80f907a03c41d00be05d02dc15e093,11,0x3af468a9250248848f878b0f0b1df83d486d18cf1⟩,
⟨1007,0x1bab08003e41ca0b70540280126061,50,0x4850971124e25d84a092930eae1c0c56d928b15ae3ad43fc0f3419e429045220a2d24fe134868f076924e417b82f5926e0bb4298c93384f00d1e0fbc68c0d1a1a3234703e60f521b4633c493812731a36414c3d10ab920ae0bc88bc128a⟩,
⟨1264,0x19d010e83f81c00be05b828012601e,13,0xc851fa6319825e9214235c346868c8ce81ea4368c67884c1⟩,
⟨3314,0x67401fc0fc07002f81780b7050024c03c01c,12,0x1f7c3490692920e235013c024492611a3033c468d0ce6⟩,
⟨4748,0x6eac1fc0fc078039417c0bc05b82a0140093040018406e030,36,0xcf215043010a280dd4291051684d21a3c49c893705da14c6499c6790500092c49c09398d1b20a61e881f586e713ca1c6087d915722f04a2856d877715ae1f306d18cf1⟩,
⟨4756,0x6eac2020f9075024c0ec06102e00f8062029,27,0x24b4482898612ec25043af07570bd849b89390d1e148817b88bc128a1eb42b6c7af0ad713041f6856f07cc1eba3d486d18cf1⟩,
⟨4756,0x6eac2020f907282a012606102e00f806e031,29,0x68314884a4c68f127224dc177094a0703146413a03ed09820f9849c09398d1b20dc4a288298ade1eb42b6c7af0ad71eba3d486d18cf1⟩,
⟨1007,0xdd583e41ca0b70540280126061,37,0xa44145a347894692720bdc49b82ed0a6324ce33c8252129425182b5c7ad0f5d1ebc1fe43fd0ade07de1f307a90da319e249c09398d1b0f440fac4f2871805e441b89451053⟩,
⟨4748,0x37af9a2133826012608103080e00600290100050022006,11,0x8604770003034602ac0ef033b183a42b485d03db⟩,
⟨4748,0x6f5f4dd9a213382a013009303080f80700300100074022006,15,0x25580450090000a086c94604960f98368c67890ba218e43ec1b403db⟩,
⟨4748,0x6f5f4dd9d013382a014209303080f806e01e,35,0x25c493f841a1a3c0d1c04512720d620014937059f04361770184030505fe4a300a8836807b612646bf046d058613049308d1a1ea41b9c3e60da319e2279485d054e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨4756,0xdd583e41ca0b7054024c0c2030,57,0x2f10c1811b015f863409fe125828007de15b63c2c68590541482292056b84ee0a08413c9328ab920ae1b9c4f290e121f615383f887f00fda3d483e60da319e24a0068f05830bb42a2051684d224e449b89338a6325180fbc945071805e40fac3d1127024e6346c8298d1c⟩,
⟨4757,0x37afac7049818407c03c01d80e0064029010007403200a,10,0x20d097103300d1c0e983681a3442e893f8d1e⟩,
⟨4758,0x19a2050824c030010,10,0x65602da07b6497c5748c1d16c43d486d18cf1⟩,
⟨1007,0x6eac1f20e505b82a0126061,38,0x16d83d9196835f825f9296252a1ac415f85eb05fe1a2494a127224dc17681131267251815381f7928a1ea44988932927024e6346c82987a207d61b9c3e60da319e2279438c02f2⟩,
⟨4756,0x6f5c2000f907282dc1500a004e824c0c2030,43,0x13c853a87de09dc1b2026b04bc251e373077e07a20dce1f304f287181a4449846f384c124ce0fac7a90da319e2160c4fb8a51150e2a448368d1c20a629946908a1105e4177093712721a3e0fbc87090fb⟩,
⟨2503,0x37ae10007c839416e0a8050024c0c2030,38,0x4e384f220a229d43ef04ee092c1250244929421f643843d110570dce1f306d18cf11a444984933858313ee29445438a9120da34708298a651a42284417905dc24dc49c868f83ef⟩,
⟨4756,0x353419808003f81f20e507002dc1620a004981c806e030014808003c01c,37,0x176176025900da8bdc1e2407e06220e2d1c6c15c069204831a0a48f88d4118519e413c06730efc1422415c37387cc14ca089c6f384c11b981224930926724dc3d486d18cf1⟩,
⟨4756,0x2000f907282dc1500a0049818406001c,31,0x38d867a8cfb2528135825e128f1b98122477e104f20ae279438c02f2152241b482985dc24c2379c260926724dc49c868f83ef07d63d486d18cf1⟩,
⟨1266,0x4001f20e505e02dc1500a004982040c2030,26,0x2790a750fbc1f6c1790d220bb827dc5288a87152241b468e105314ca49b89390d1f07de3484508849425281f306d18cf1⟩,
⟨4759,0x6a682000f907282e014a093040019c07c03c01c00c0052020,7,0x7e00d78e360ae01f306d18cf1⟩,
⟨1266,0x2000f907282f016e0a8050024c0c2030,41,0x4f01a4c33ec94b84f219cc344877e104f0f44415c37389e50e300bc82ee09f714a22a1c548906d1a38414c5328d211422379c260926724dc49c868f83ef07d63d4824c849425281f306d18cf1⟩,
⟨4760,0x6a683f012808c04001f20e807282e012606701b80c0052020,18,0x6c6884702ec17e44b201c21e2407e082990570dce1f306d18cf1044e4984933926e⟩,
⟨4761,0x7c83a41ca0a804982000e403e01e00dc060020,5,0x4fd20a23eac51f9053⟩,
⟨1266,0x10007c839416e0a8050024c0c2030,48,0x247c13c094c0cf9253242d886e90f70a081f7456b0f3409e4125024c9294138e3bf03d110570dce1f304f2871805e434882ee09f714a22a1c548906d1a38414c5328d211422379c260926724dc49c868f83ef07d63d486d18cf1⟩,
⟨1266,0x7c839416e0a8050024c0c2030,48,0x21ba154087b85700c0412586930a7519e413c07ad0f5d1ebc1fe456f04f219cc344877e07a220ae1b9c3e609e50e300bc82ee09f714a22a1c548906d1a38414c5328d211422379c260926724dc49c868f83ef07d63d486d18cf1⟩,
⟨2503,0x1bd7d4d024c12208903b01b80ce05802780dc052020,11,0x15ec41085f9108e082485d022724c2499c9370583⟩,
⟨1167,0x3e41ca0b70540280126061,74,0x46b848f15b4271c4658ec614e231c03890aac12c846c478b0c011750319891f123218ee122467f06251b983a8c79a0cf9251e41447ad0a7505b417742f702ff0a621a3c34d84f219d02ba460e8b620f983bf03d1105713ca1c601790d220bb827dc5288a87152241b468e105314ca3484508925f24c2379c260926724dc49c868f83ef07d63d486d18cf1⟩,
⟨974,0x3e41ca0b7054024c102061,54,0x68590541e162b5856d0a750fba1f783ed904f20ae34886f387f10fda4a3038c02f20f4449c09398d1b1f56211c1e703db1afc130493089f714a22a1c548906d1a38414c5328d2105fe0b0c24792671ea40fac3e60da319e21770113926e142249c868f83ef⟩,
⟨974,0x1f20e505b82a0126061,47,0x3400190b621ba03a487b81af092c0f380e983db09320bfc6bf046d0586153824789f70982498452885dc044e29949338a8724dc2a44939106d1a3e0fbc19d8c1d1a3834847a9105314221e881f586e705e41f306d18cf1⟩,
⟨1007,0x2000f405f02f01700a9052028013e093,5,0xcf61a4c33f46730d12⟩,
⟨1167,0x33a010007c83d01d40e807002dc1520a4050024c06e01e,15,0x470070a84f00e2433e468707f307de379c26087cc1df83d486d18cf1⟩,
⟨1266,0x10007c839417c0bc05b8280126061,46,0x56d86eb1e162b183ed8f161b30291091f8c0d1cd4349c6940cfd183a339868907cc1df83d486d18cf10f44347851684d214c649c09398d1b22f04a2868f927224dc499c2478e841c520f384f2871805e4415c1f59053⟩,
⟨2503,0x10007c839417c0b7050024c0c2030,42,0x67f11c00a7638542820712097e2b5c687066e0fe6373079a04f21df83d48931126524e049cc68d87a20dce1f306d18cf121f64a2868f927224dc499c2478e841c520f384f2871805e4415c1f59053⟩,
⟨2503,0x8003e41ca0b7050024c0c2030,18,0x91f8f161a4e1c5c3fc09c719cc34483e60efc1ea4368c678905705e438a474203ce⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨1802,0x3e41ca0b7050024c0c2030,75,0x315444a84830912304045604bf1b2c19ec6a78ac60a8226703758a280dd41258522050422f0455c87d8a2d15ae2b6c94504d21a3e3478939126e1c8a298c9338d54235413c08e611ae204034a0693070a1eb43d747af07f50ff21fe856f09c7183a33986740d121df83d48932927024e6346c82987a207d6415c37387cc1b4633c44f2871805e438a474203ce⟩,
⟨2503,0xef06781fc0e005f028013e093,8,0x1fa632146a78c6619e2346868c8ce8⟩,
⟨1266,0x8003e41ca0be05b8280126061,69,0xed71d8c292046486841204235c94985230a4e129024484bf138e48d090a11ae2384470070a8adb0e243c2c56b8eb51a1c373079a04f21df849943d1069b0d1e14c43850f520f98368c67889641a1e4a0093f8d1e227c4a285440a2d09a4298c93812731a36347c939126e24ce123c7420e29079c279438c02f220ae0fac8298d1c⟩,
⟨1266,0x4001f20e505b8280126061,18,0x91f8f161a4e1c5c3fc04f219cc34483e60efc1ea4368c678905705e438a474203ce⟩,
⟨1266,0x1f20e505b8280126061,45,0x75e0dd61a105221178145a2b5c56d928a09a4347c68f127224dc298c93384f01a4c3d687ae8f5e0ff21fe8279068f0e14339868907cc1df83d486d18cf124e049cc68d90530f440fac82b89e50e300bc871483ce⟩,
⟨754,0xf907282dc126061,22,0x3890f161c2a48fc8e08d270fde1fb43f884f21d0838a41e702f220ae339868907cc1df83d486d18cf1⟩,
⟨974,0x10007c03a81c20be05e02e01620ac04f824c102061,20,0x183246c87948cf819f429d456b8adb155e2acc3ee87de0fb61f7060e8d210f983d486d18cf1⟩,
⟨1266,0x1babd63e6883380f8075038417c0bc050027c126080032018407c030,21,0x71d083237581ed8a901a4a274c93f8489092c1cf05588d1e19cc34703e60f521b4633c487d928a⟩,
⟨1802,0xcd106601d40be05e02e01620a004f824c0c2021,6,0x24484d609281f306d18cf1⟩,
⟨1230,0xdd5e6883380e505f02f016e0a8050027c12608003080d8060020,12,0x24dc49c826704f220a628443d102f220781b906d18cf1⟩,
⟨1004,0x34d99d00ce06302000e105f02f016e0b1056028012608003d01c80c2030014808003c01c,23,0xfb08d80cc8097a31104ef0dd613c226481ed8d241a4a274c241848919cc33a077e0f521b4633c493084c1⟩,
⟨1004,0x19d0080039417c0bc05b82a014a0a0049818406c030,53,0x3db1760074c10081af09320fb04fb8ac614a21b1c2ee022714ae2a1c937073c152249c8559906d1a3e133838503ce1bf64760363125f098249845b10d1c1a421f3077e0f5220a628443d103eb20781b906d18cf10d9246188d486ca05e4413c2b80e2d⟩,
⟨1004,0x80039417c0bc05b82a014a0a0049818406c030,35,0x151c4a883c20b30074c2a781b622c84384301928a09a4347c68f12720fb817d89370aae0bb4298c113126707d81f3093812731a36414c179103c0dc8368c6788570⟩,
⟨1004,0x4001ca0be05e02dc1500a5050024c0c2036,37,0xa441524347852492720bdc49b82ed0a6324ce3b702608e4f246a1b3436306cc23b647606fd869b07d838dc3e6127024e6346c82983eb1a281b28179104f1df83d486d18cf1⟩,
⟨1266,0x3f40fc07d839817c0b7054027c126036,20,0x15fa1b4c8de11ce236033e87600abe1a2a2b185b10d1a19d0344877e0f5220781b906d18cf1⟩,
⟨1230,0xce804001ca0be05e02dc1500a0049818406c030,33,0x7dc099c2ac468f8d1e24e449b836384f20e1437ec8ec06c60982498468e07cc20a60fac81e06e40d9246a49228d0607d81b28179104f1df83d486d18cf1⟩,
⟨1230,0x4001ca0be05e02dc1500a0049818406c030,35,0x151c282071e22c843ec3018ad72514134868f92720bec49b855705da14c6499c26707cc24e049cc68d90530f4440f03720d0607d81b28179104f1df83d486d18cf1⟩,
⟨1004,0x2000e505f02f016e0a8050024c0c2036,65,0xae21ec02eac6758b0205b627704ef8fde05fe3cf868a925f0bb4402476004bf0982393c64306d7232a47b08c086cd0d8c1b30928123823c847308ee11da23b037ec34d84ce1efc341869383ec16c434646730ce81a241f30932927024e6346c82983eb20781b9036492451a281b28179104f1df83d486d18cf1⟩,
⟨1004,0x10007282f016e0a8050024c0c2036,42,0x39b8a2e22c8180c56d928a09a4347c55492721a4e1f702fb126e1c5a2ab82ed0a6324ce30442608efe1e063af86f383ec0d9430746730d120f983bf07a90da319e2413c93812731a36414c1f582f2⟩,
⟨1230,0x34d99a20cc03e01d40bd05c02a0140093032018407c030,31,0xf6c675841912c81c788b00ad60c0643dc87d89f70a0029443ee0d1d1566348833705f60bb82994690877e1e6812502448dcc1ea41f306d18cf1⟩,
⟨1230,0x19a20cc03e01d40bd05c02a0140093032018407c030,13,0x73c0cdc2ac468f8d1e24e449b82670d1c0f983d486d18cf1⟩,
⟨1266,0xd3665d82000fc07c039817c0ba05b82b01500a004f824c06c031,29,0xd502012393c36b86d31a2a48e88e71245236046bc6330c7705b61d9c18805ec0bb849b068c8ce81a241f3077e0f5220781b906d18cf1⟩,
⟨1230,0x19d0080039416e0a8050024c0c2036,37,0x9640e661c745480ab124fe347c68f127224dc13c83478682099c4670363125f0982498468e0efc20a6284482787a207d60bc87190f341d463c803fc03ec0f983d486d18cf1⟩,
⟨962,0x80039416e0a8050024c0c2036,31,0xf0820c85470e3a28b42690d1f1a3c49c83ee05f624dc2ab82ed0a6324ce133879a03ec0f983d48508927024e6346c82982f220781b906d18cf1⟩,
⟨1004,0xdd5e6881f80e507082f81700a4050027c12607a03a018407c030,14,0x24489d309480f143b907dd0eee45c456b928a0f983d486d18cf1⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨1230,0x8741f80fb07082f813e093,8,0x157c33e892211ae1a342b186d18cf1⟩,
⟨1266,0x34d80fe07e03ec17c0b8050027c126036,6,0x55f06c51a342b186d18cf1⟩,
⟨974,0x69b33a010007282f81780b7050024c0c2036,60,0xe4229d4528840107fa34745598d2207b60fb05d803ce0d362ab05f986d70da612648e70489236012c867d04f20ecc39747310e6a0ba037ec8ec119c099c2b183638a6524d82d886740d121a421f3082987a205e440f0372060824c22aa482c03ef09820fac71483c21df83d486d18cf1⟩,
⟨974,0x33a010007282f81780b7050024c0c2036,34,0x1e184190a8e134838e87e20fb81cf05480ab124fe347c68f127224dc0f3882c105207de130468e07cc1df83d488298a1107d60bc881e06e41b4633c471483c2⟩,
⟨965,0x6eaf6479a213303941780b80548280126079039018407c030,23,0x2edc5f1071d05b6151c17a84890a1012581e28ce820a6284481e0e290e781f703e60da319e243ec945125f⟩,
⟨1266,0x3646100072838417c0bc05b82a414009303c819c0c2031,16,0x7861064829052a19fa14c434d8efc1ea40bc871487dc0f98368c6788a2d⟩,
⟨974,0x10007282f81780b7050024c0c2036,42,0x282054715ae1ca482c0aa907de12fc1e284f222c843ec516928a09a4347c68f12720fb81cf09370aae14c6499c1e707cc1df83d48932927024e6346c82987a207d60bc881e06e41b4633c471483c2⟩,
⟨963,0x8003941780b7050024c0c2036,44,0x786106473c052a108a14c443183c5145c45905168adb2514134868f8d1e24e41f709370aae14c6499c25f84c11e06379c1e707cc1df83d48932927024e6346c82987a207d60bc881e06e41b4633c471483c2⟩,
⟨965,0x6eaf4d99d0080039416e0a0049818406c030,38,0x4b7061808bc09b03b883ec068a08e8252073d0e860dc88b890c715ae19b89450efc0f4440f03720e2907841df879a07f80fe613041f58494091249846e603c31ea41f306d18cf1⟩,
⟨965,0x34d99d0080039416e0a0049818406c030,58,0x2878c00182e1d688ce090519d6146849e892212c81dc839484a4154c45808b60ad621ee43d887d89f7092c141452887dc0e783474559906d1a440f1460e8ce81a383bf08298a110f440bc83bf0f341e401fe026083eb092812249308dcc07863d483e60da319e229505328d21⟩,
⟨974,0x6eaf6479a2080039416e0a0049818406c031,28,0xd981ccc7228964139a1c745588d1c1df8414c508904f05e438a41e106820fb4129056b84891b981a3c3e60f3407863d486d18cf1⟩,
⟨1004,0xd3603a017a0b70548290126036,14,0x32c07531c8a189c31906cb0c303c803fc07f31ea41f306d18cf1⟩,
⟨1266,0x1bd704001f40b805b01f00f007601d,6,0x35a04290ee411103ad1171⟩,
⟨1288,0xdd5e9b334410007282dc140093030812406c031,33,0x85e0e3c290834284f212dc2a442521164079c2b5c9450d2120a61e88179077e1e6812246e60a650d041a3c7a907cc1b4633c451f8e8307d80f0c71483c2⟩,
⟨965,0x1a9ace804001ca0b7050024c0c2036,35,0x47388d806d318cc391463b862505b618b41878a751a3a14204238e781d060fb01e2926e19d034486908efc1c520f083fc03c30f983d486d18cf109820fac92f9261⟩,
⟨965,0xce804001ca0b7050024c0c2036,25,0x50421f61cf01e70ad725142ac468f8d1e24e40f1424a048924c234703e610530f440bc879a0dcc07863d486d18cf1⟩,
⟨962,0x4001ca0b7050024c0c2036,35,0x217838e8845145a39e02690d1f1a3c1b2c9390e450fb81cf09370eb5155c298c93383c50fe61fe079a03c31c520f083e60f521b4633c4508927024e6346c82982f2⟩,
⟨963,0x44a10107302dc126036,15,0x3d5036b923a239c34646740d121df840f037207fa1ea41f306d18cf1⟩,
⟨962,0x1ca0b7050024c0c2036,44,0x145a1c742690d1f1a3c49c820c873c24dc0f6c5570a6324ce12fc25e8d4f23600f0c675919c1eae27804f186cf0ff42b781e1103c0dc833a03e60efc1ea4368c6788a11209e499493812731a36414c1f582f2⟩,
⟨963,0xdd5e9b334419808003f41f00e507002f81780b8054028013e0930408184070030,29,0x3db03a632400db0cc80ae015cc67a09f714ea294456d8aaf0fbc1f6c3ee0d210f983d486d18cf120a62844870928a14ca089c2ee1058⟩,
⟨963,0x1babd3667402000fd07282f016e0a8050024c0c2030,25,0xced1a080f6c38503f10d900f0c77e10530f440bc837387cc24c212f04f287180784379c26083eb1ea4368c678928a⟩,
⟨963,0xdd5e9b33a010007282f016e0a8050024c0c2030,28,0x23b437ec676870a07b614109490ad707863bf082987a205e41b9c3e612610978279438c03c21bce13041f58f521b4633c487d928a⟩,
⟨963,0x6eaf4d99d008003941780b70540280126061,63,0x29d476e1055155e40d469384191aa838b40bb0afd0ece074c63b83db18cc353c91a8d1419da13c08dd11cc235c476c8ec91da23b00b6c6fd85ec0bdc0bfc298869b07861770113926c16c433986740d121a423bf0829904f05e41b9c3e609e50e300f0892f92611bce13041f58f521b4633c485d128a⟩,
⟨965,0xcd106601700a004981e40c2059,4,0x7b633ac20c8964⟩,
⟨974,0x674033010007e83941780b7050024c0c2021,19,0x33b468203db0e140fc43e60efc20a60bc84f28718078449846f384c107d63d486d18cf1⟩,
⟨1158,0x3757ac7cd104001ca0bc05b82a01400930308160060020,39,0x121830086f90b8c2ab051f84d20e601cb4394877b0a00125893812731a361e884f2871821f645908bc128a15101c745088a9024fe1f705588d1e05e4414c68e06e707841f306d18cf1⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨963,0x37579d008003941780b70540280126061,43,0x149c4ce09921a9e344c8d711d923b037ec34d8486079c1c741e287dc15202ac493f8d1e24e449b81e1913e251433a068e0efc20a6284417906e70f98498425e09e50e300f086f384c107d63d486d18cf1⟩,
⟨974,0xcd106601700a004980a4014009,4,0x7b62ec00e98201⟩,
⟨963,0x19d008003941780b70540280126061,50,0x67691da02ec37ec298869b03840f3885c10de22c4458437f860313ee29442ee022714ae2a1c93703c50fb82a449390ab320da347c1e184bc16c434706908efc20a6284417906e70f98279438c03c224be49846f384c107d63d486d18cf1⟩,
⟨1158,0xce805001ca0b8054828012607d03080f8070030,11,0xb6c65282f507b6141094907cc1b4633c492f9261⟩,
⟨1212,0x1babce804001ca0bc05b8280126061,56,0xee4146829384a4094e12105760e451be2267070a8c661a9e33b48e104f0231646b88ed11d81bf614c434d84860fba1ddc8b8913e21f62b5c9450b6219cc33a082987a205e41b9c3e609e50e300f089308aa920a441601f78de709820fac71483c31df83d486d18cf1⟩,
⟨1288,0x1ba90bc83f00c204101f00e0060020,5,0x50421f42b588b19164⟩,
⟨1295,0x6df369d9d00bc04001f00e005e02dc1520a4050024c0f2076033818407001e,22,0x27807361cd446701ed8a75078a10643f187301a42498455483ef1bce130477e0f520fb81f306d18cf1⟩,
⟨963,0xce804001ca0bc05b8280126061,58,0xbb03c519da467810091da177e37ec298869b090c43e885c0ad622c645888b2050f0e0427dc528822714ae2a1c9370a9124e42acc8368d221a3e12f082c105207de38a41e18b621a38348477e105314221e8817906e70f98279438c03c224be49846f384c107d63d486d18cf1⟩,
⟨1212,0xdd5ec8b3440f8075038017c0bd05c02a014009f049818407c037,35,0x10580bb03db19d80f38904119c19fc13c816d85ec06201770113926c24dc49c868f125f0efc125085d128a0d1e19b837387cc09482b5c79a04891b983d486d18cf1⟩,
⟨1212,0x6eaf3440f8072838017c0bd05c02a014009f049818407c037,35,0x18b830d87710ee42a884f38ab10978416454407da13921290347917122c82b5c337106e25143470508927024e6346c82986e70f981df879a04891b983d486d18cf1⟩,
⟨1212,0x33440f8072838017c0bd05c02a014009f049818407c037,51,0xda00cd03db19d80f381e28aa62410467056b0cfe0fa61ac416d85ec0620180c269870213ee295052885dc044e49b052b8a8724dc1f705489272156641b46910d1f09782d8868e0d2120a6284492f877e1e6812502448dcc1ea41f306d18cf1⟩,
⟨1295,0x37afb22ce803e016e0a004982000c205c02c00dc03c01d,20,0x97a46c04ce0ced0a4e12446740efc1ea41b9c4f2871809281f306d18cf1227c49b89390d1e⟩,
⟨1563,0x1ac6ce805801f00e507002f81700a9050027c13209304001840b8020,12,0x11f214946f8899c138e353c90b11b0194a33b46788ce8⟩,
⟨1733,0x6f5f6459d007282e816e0ac054828013809303e8184078031,35,0x49a431207530c5c13c84c184160a340f6c30d850f24dc49c868f0efc20a61e8817909e50e300f086f384c107d6125089f11710d1e3d483e60da319e212902449261⟩,
⟨1733,0xdd5e7401ca0bd05b8280126061,52,0x1c2a470c53a119f0e401c081e28e451544279c38e89cd15621b145290a880fb42724252068f22c82b5c337106e251434708298a110dce1df87190f341d463c803f987cc0912373025e0de709820fac93089e50e300f0817907a21df83d486d18cf1⟩,
⟨1734,0x37559d007e03e01ca0e005f02e01520a004f827012606101f00f0070030,37,0x51a0c361dc839484a4154c44f08b60ad621f243d887d85080a0012502448d1f1a441f7055987cc1b4633c452a09f714a22a1c68e0a57152241b48298b6224be49846908a11⟩,
⟨1737,0xe806482e01600a90520280132093,5,0x11a023882ec05e10bee⟩,
⟨1738,0xdebec8b5359a207282e01600a90520280126079033818406e01d,16,0x83212441ed86c91cf0211c43191640dce12503ee07cc1b4633c49370702⟩,
⟨1563,0x1bd6dd4eb1b3a00f8072838017c0bd05c02a414009f04981e40e80670308160070031,31,0x8e013883680c3a1a481ed862e0a46186c3b8913c228c45b0861116222be1ca4508877e09281f703e604a415ac3cd02448dcc1ea4368c6789261⟩,
⟨963,0x67402000e505b8280126061,52,0x1cf01b2442383db10bc106430d8aa615ac1b2836309f714a8294452b8a87152249c8559906d1a44347c36284bc09121fcc6e60f341c641df81e18de724be13049308b621a38348477e0f5220a628443d103eb05e41b9c3e60da319e2279438c03c2⟩,
⟨1212,0x19d108003941c00c905e02dc14009304001e406e029,44,0x1c5a3a406940d031a08415056b8a4314ec1da45510aa90bdc17ac34d87370bc8180c6730d121df83d4837387cc1b4633c468f070221c245909450a88145a1348531927024e6346c8298d1f24e449b89338d1c⟩,
⟨1563,0x19a208003f41ca0bc05b8280126061,45,0x52a05ea0f1416d119d198034183848ae9183a2d8877e0f521a3c28b47148e780bb412f04f28718108a218c8b2128a0fb81f306d18cf10e04134853192701a3e49c89370aae05e40f0893383c324e6346c829925f⟩,
⟨1563,0xcd104001ca0bc05b8280126061,48,0x1cd429d8364872007b62a8820c8ad70e3a186c77e0f5214221b9c68f0a52151028b468e0e291cf0176825e09e50e302114431916425141f703e60da319e21c082690a6324e0347c939126e155c0bc81e11267078649cc68d9053⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨1212,0x4001ca0bc05b8280126061,60,0x1c2a39148e10af023b447605f38dfb176239a84b20a760e521c8055483ef1bce12fc30d8e781c52176825e0b6219d03bf07a9126507d61b9c4f287181a3c29485440a2d1a382114431916425141f703e60da319e21c082690a6324e0347c939126e155c0bc81e11267078649cc68d9053⟩,
⟨963,0x2000e505b8280126061,58,0x31e08950c38399c536075a0bb41dc43b9060314ec25d039b872012e22a884ad8ad70e3a1fcc79a0f370efc12f04228a5210c62a208b891640e0428b4945127f09a4347c68f12720fb849b85570a6324ce0f0c68d0d1c1ea4284493812731a36414c17906e707841f306d18cf1⟩,
⟨1212,0x4041fa0f807502a0126078033818407c037,34,0x33c854109dc18083470a280dd4290856d8f5b1ebe3d4837387cc1b4633c456f0a9121c243ec8ab917825142acc690926c14ca160c2ee126e24e434785588d1c⟩,
⟨1563,0x66882800fc07c03801780b8050024c10007d03080f8070030,16,0x1f7c34906929210235433b41ed84892524125868c0d1a19cc1f306d18cf1⟩,
⟨1212,0xce8039416e0a8050024c0f0061,55,0x10581ed897619d8143c25207570e0648208ce0cf215b613c07ae0a420bd817b830d8ad7097827dc52885dc14ca49b8939117821f62a4468f128a155e2ac45598d1c1a423bf08298a110f440fac17906e713ca1c601e10ade0ff41fe41e187cc1ea4368c6789261⟩,
⟨1256,0x1babce803f41ca0b70540280126061,53,0xd1e24e429d89370a250bb813a00fb050003300fc4544077b06ec0f6c39789510e6033b01e287052410467037c8adb09e03d6c7af8d1c1df81e881f582f20dce279438c03c215bc1fe81e18f520f98368c6789261097841b882990ba21f645908bc128a⟩,
⟨1733,0x1babce803f817c0b7050024c10007903a018406e01e,17,0x730078a1c148ce0adb09e03bf07a906e70f98368c67889e50e3049848b2128a⟩,
⟨1734,0xdd583c01ca0a804981a80cc031,12,0x24d849b83471272251a13483e60da319e241b89451053⟩,
⟨1256,0xdd5e7401ca0b70540280126061,40,0x24e434789370a440bb8289430187370e0428b43630f5c0d8a186c55107e215ae13a08b210fb25143bf082987a207d60bc837389e50e300f0856f07fa0ff20f0c3e60f521b4633c493084bc⟩,
⟨1802,0x1b7cd2067402020fd07502dc1500a004981e40ce06101b80a403c00a,24,0x21c0458c0e106ff079c0f14347119c14ea13c07ad8f5f1a423bf04f2871815bc1fe87a907cc1b4633c49308603⟩,
⟨1563,0x1ba9cd103f01f00e005e02e014009304001e40ce06101f00dc060029,9,0x61b21ee2b582f285e60dce1f306d18cf1⟩,
⟨1212,0x67401ca0b70540280126061,62,0xcd0368154c0f6c56b0cec079c0f143e99208233833c82780f5c0d6229d42f6068e0d1214c430d870a0c061c084fb8a5414a21770113926c14ae2a1c9370a9124e441b46910d1f09d012f092f926116c434706908efc20a628443d103eb05e4279438c03c215bc1fe83fc83c30f983d486d18cf1⟩,
⟨1212,0x1ca0b70540280126061,38,0x7ad8ad714902a882f70737151017988b206030e0428b4945128009a4347c68f127224dc17685570a6324ce12f068e0f5224e049cc68d905305e41b9c1e107cc1b4633c456f03c3⟩,
⟨1256,0x33a010107e83941c00b7052028012601e,9,0x4f01a0a3d7c77e07fa1ea41f306d18cf1⟩,
⟨1295,0x37afb22ce803e016e0a004982000fa06102c00dc03c01d,2,0x28784a4⟩,
⟨1295,0x39416e0a004981e00c2058,52,0x251c20fc100820802ec329416d830f14843d70679050f15bc1fe83fc87f5152242e892f926114ca089c93712721a3c2ac468e0531090c2b5c2740e290786279438c03eb21f64a285598d2109782ab817910530dce0f083d10efc1ea41f306d18cf1⟩,
⟨1563,0x67402f80fe07e03e01d40e005f02f016e0a4050024c10007d030816404001e,20,0xa341dc85548ceb0948129c693119c19e413c06730d121df83d4893087770f98368c6788964⟩,
⟨1295,0x1ca0b7050024c0f0061,54,0x5f38bb11cf020fc1040ca505b60c3c5210f5c0c3625902878531090c2b5c274022714ca49b8939125f22e243ec85d0a911a3c49849450ab1155c2acc68e0d211df8414c3d103eb05e41b9c4f2871807842b783fd07f90fea0f0c3e60f521b4633c471484bc⟩,
⟨1563,0x37579d007e03e01e00e507002f01700b0054828012608003c8160070031,31,0x4a385f38ca5108e0b6c434830f24e4292050d8d1e15101f50394871d0e5e347069090531422413c92f92610fc41f306d18cf122c84a285510ad7⟩,
⟨1802,0x67401ca0b7050024c0c2059,29,0xe151c8a470c68a0af0194a467c8ce919c07b60f1420c8b6219d03bf03fd07f90fea0f0c3e60f521b4633c471484bc0a1e498426083eb⟩,
⟨1563,0x6eaf3a00e505b8280126061,30,0x7ae06c50c362a8824310fb15ae4a2877e07a205e41b9c56f07fa0ff21fd43e60f521b4633c428784e81c5212f01e189e50e300f081f5870a⟩,
⟨1733,0x6f5f3a00e505b8280126061,42,0x53a8f5c144a33c837f86ca22c83bf056f07fa0ff21fd43e60f521b4633c428784e81c5212f01e189e50e300f081f5870a24e4347c4fb8a51150e347052b8a9120da414c5b1061b24be49846908a11⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨1738,0x67401e20e505b8280126061,61,0x176040233b05e11208238046702780e831eb81fe83fa822724dc49c868f90b822c414c424310f722c01ca45530a5405e427dc5288a871a38295c548906d20a62d8892f92611a4228442878ade0e142b5836284e81c520f0c4f2871807d6348830d84bc0dce0f083d10efc1ea41f306d18cf1⟩,
⟨1158,0x33a00e505b8280126061,61,0x128e108e08041040176194a0b6c1878a750d9414c424310b821ee45888b00729154c2b5836289f714a829441138a57150e49b8548927220da348868f861b0e14497c274126116c434706908efc20a628443d103eb05e41b9c4f2871807842b783fc87f507861f307a90da319e238a425e050f⟩,
⟨1212,0x6b1c2020fd075024c0d4067030815007c037,25,0x90a12e225044bb06ea14902b6c7ad8f5f1a30346868c8f521b4633c456f128024fe34788bc128a1a3e2a205168d1c⟩,
⟨962,0xe505b8280126061,48,0x15b63d703b78a4812e81c804b88aa20eee256c56b871d097829483e88a8822e245903810a2d251449fc94004d21a3e3478939126e14c6499c243050f15bc0f0c37383c21a3434703e60f521b4633c4508927024e6346c82987a2⟩,
⟨963,0x3e01d409804981e00c20370100074032011,22,0x470412000a1244113926e02a249c886390ba1a3c4a285588ab31a38348424c83fd0f98368c6788368⟩,
⟨1158,0x37af9d007c03941700a1049818407c01e,33,0x845044e4a380ef81d10402068c94610ba24e049cc68d87ed0fde0ff43e6036808320f0c372103c1bc411b4161854e20a60f6c6bf04c11ea4368c6789261⟩,
⟨1212,0x69b015008003c819c08203e01e00dc040011,4,0x9a61770188126c⟩,
⟨1295,0x19a208c0260126058010005002200a,7,0x7440d183fd07b61f306d18cf1⟩,
⟨1563,0x1fa0f107283801920b80548284138093,20,0x1b843cbc73390542498484069410581a3034686730d120fe21fb43f787cc1ea4368c6788e29⟩,
⟨1158,0x19d007c03941700a1049818407c01e,55,0x2b58551061b14ea211c18788630e5214008b110f92170143c25e070213ee29441138a57150e49b8548927220da348868f928a090c10643ee03c306d00ff437203db207812646e38d7e1bc4497c23682c3098249845b10d1c1a421f307a90da319e2414c508854e⟩,
⟨1733,0x19ba08c038414209303c818403c00a,19,0x143c20c836805b40f6c92f8489097e372465c8de21b042ba460e8b621ea4368c678854e⟩,
⟨1738,0x34dd9d1050824c0f206703080f805201e,37,0x971068e0dd84ad82bf0d621cdc4a882ff0d1217ac30185e41a343d482a7073c0fb81f3093f8d1e21c2459038106e420781b1485d128a1a3e49c89371267044c49946d18cf1⟩,
⟨1802,0x1babd9183941c00c905c02a414209304001e40d406702c0078014008,32,0xc36371c52404bf144a05d837f871d1422499493812731a36414c2a71280217445909450a881a381b9081e07391cf028b43f68f520e781f306d18cf1⟩,
⟨754,0x7282dc126061,74,0x30d8ad7149013c8186030f0944125824c83c01b8e0b6825f897107b20f6c4ad84190e142f9c100928e0e7239e02ed06ca108a218c38106e420781b14544116421f642e8516928a24fe4a002690d1f1a3c49c83ee073c24dc2ab8531822624ce12183f787ed07840bc81f58d1a1a382ba460e8b620f983bf07a90da319e24988932927024e6346c82987a2⟩,
⟨962,0x37560e507002f016e0a8050024c102078,44,0x1a5615c092181b2253007e052087e609fc33986890efc0dce42e88709057156234702c185dc24dc49c84d706e4138c279c4d0899e24fe269c5b102f2142241b8945105315bc1de029e868f1ea41f306d18cf1⟩,
⟨962,0x1bab072838016e0a8050024c102078,37,0xd1124864a2c56d84fb148229203f487e515ae1fe07900f3407841a3c29e877815bc3d4837386e4138c1f306d18cf12500267882b8ab120a62a204d0927f134e2d881790d1c⟩,
⟨432,0x1bd7d4d66881fa0f907282dc1500a00498200060020,18,0x68a01f8233a06c036407cc1df81e8837209c605e417709370f341eba3d486d18cf1⟩,
⟨1003,0x66882500fd07c83c41ca0b7054028012609103380c005200a,17,0x7170ae6340466410511df81b9c37209c605e41f3082b8f341eba3d486d18cf1⟩,
⟨1003,0x1babdbf6c8f5359a207e83e41ca0b70540280126080035019c06001f,30,0x7d781f8108e0708105860214900fac16d82ec036034703e60efc0dc82718179125f20dc414c870928a2500089c2ee126e1eba3d486d18cf1⟩,
⟨1003,0x6eaf3440fd072838016e0a8050024c0f001f,37,0x7631482292016d85ec0bdc0bfc34d83eb1eba3cd03e60f521b4633c492f928015622a2068e09e713422678508906e2514414c93605dc24dc49c84d7127f134e2d8817903c2⟩,
⟨1158,0xcd104a02000f907883941780b7054028012609103380c005200a,15,0x1c5c2b98d011990414477e0f520dce1b904e302f20f98368c6789057⟩,
⟨1158,0x3757b7ed91ea6b34410007c839416e0a8050024c10006a03380f006001f,35,0x3ebc0fc08470384082c3010a48090c373016d848905d812282800d1c1df83d483d106e70dc8271817907cc1b4633c492f906e20a6438487d928a2500089c2ee126e⟩,
⟨1563,0x37560f907b82dc10007d01f00f007603801b80c804c01f,11,0x10a41d1875e0eae2b6c1c38f0b155843b88bc128a⟩,
⟨1158,0x6eaf344100072838016e0a8050024c0f001f,52,0xebc10a456d843f2516122431287f81b98340430d86b10ed2290452405dd0bd817b82430f520f441b9c940105715622a2068e05830bb849b893909ae0dc827184f389a1133c49fc4d38b6205e42844837128a20a60f083bb8ad707d61f306d18cf1⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨933,0x37579a2072838016e0a8050024c0f001f,48,0x70e15a01d2854f09e61c0c37506020d1c2b6c5390f5e090c1ddc56b83eb0784160c2ee0f520f441b9c37209c60f98368c67890e121dc43ec8bc0ab11a38279c4d0899e142241b8945105324d849b893909ae24fe269c5b102f2⟩,
⟨1003,0xdd5edfb69e0fd07c839416e0a9050024c10206a,25,0x7e6149013ec735123f0e12341879a0efc20a61b9c37209c605e4415c7148e8415bc1de029e868f1ea41f306d18cf1⟩,
⟨1003,0x6eaf6fdb4f07c839416e0a9050024c10206a,28,0x1a1c34ac785924315b613ec3f48ad707d61a3c29e877815bc33986890efc1ea4414c37386e4138c0bc83e60da319e2415c7148e84⟩,
⟨1158,0xdd5edfb69e0fd07c839416e0a9050024c0d4067,35,0x1bac56d8ac61e1629206cc0f161cd41fd0606923f0e1234a06830f5d1e6830746730d120f983bf07a910530f441b904e302f21b4633c48bc128a20ae38a474203eb⟩,
⟨1563,0xce803941700a9050024c04201f,10,0x65282db07b60bb01f307cc1b4633c492f9261⟩,
⟨1738,0x4001e80e805e02dc1600a90520280126037,11,0x385438891c319fa34a46730d121df83d486d18cf1⟩,
⟨1802,0x8c0160070037010007c03a019,3,0xcfc1b4039c⟩,
⟨1843,0x6eaf3a010007c83941c00b7054828012601f,59,0x10a421f875e0d620c3416d0ca507b61c2856d8f0b091234386e606ca12c8343c5748c1d24be498485d105724dc49c84d70e291d081a6c280061b1df83d481f5877715ae12184f38a1120dc414c54409a11a38267893f9280134e2d883d110fb25141b9c37209c605e41f306d18cf1⟩,
⟨933,0x1babce803941c00b7050024c0f001f,44,0xebc1bac3428adb14e43d7839985000c361ddc56b848607d60e9493709e7151049c84cf09a1135c2ac493f9280134e2d8868e0efc1ea428443d106e70dc8271817907cc1b4633c4930906e20a643ec8bc128a⟩,
⟨1843,0x1bd7d9165d81fa0f907283841780b7054028012608103c01c00cc01f,48,0x292000c0c20098062a0b6865b083d0e2e070844b8d0103f0415068b10511490286c19d8d2115d230745b10efc20a6284482786e4138c0bc885690e11eac14f43478f520f98368c6788a881522347053282270bb849b89390d1e⟩,
⟨1846,0x1bd7d4d04001f20e807282f0170093040819c06e029,18,0x6958570248606d894c01f819cc344837390ba21c2415c29e868f1ea41f306d18cf1⟩,
⟨2003,0x1a9a09403e41d20e504980dc060029,8,0x3aa211c0e10fab147e414c113926e⟩,
⟨1843,0x3757b22cbb03e41ca0e105e02dc1500a004982040f001f,25,0xad70e661fa43f3073609fc3bf07ab07780a7a1f4c2ee126e24e434783478f520f98438494506e4138c0bc86d18cf1⟩,
⟨1261,0x1babd9166881f20e507082dc1500a004982040f001f,35,0x33b80d111a106e0490c27684fb0fd22b5c79a073303f01f4c2ee126e24e4347877e06e70dc82718179125f2174438494510571eac1de029e868f1ea41f306d18cf1⟩,
⟨1843,0x7c83a01ca0e105c0280132093,9,0x12421e2046806c98cee1eac3d486d18cf1⟩,
⟨1846,0x6f5f647a9acd103f41f20e8072838417c0bc05c02a014009304081c006e01f,29,0x11012a0b6865b1054149227e039b05dc044e29949370ae9183a2d888298a110dce497c85d10e11eac14f47a907cc1b4633c41ed8733⟩,
⟨2509,0x1bd7d3702a00d604101b8064022004,5,0x110b8c088085d10e1⟩,
⟨3205,0x6f5f344098033810406e030014808003e011,8,0x6e006d80d001de0dce42e887083db⟩,
⟨1846,0x3757b23cd103e41d00e507082f016e0a8050024c10201f,56,0x6e20e1c0a8816a0006086c64284d2139a025416d0cb620a829d85440a9024e41cd81ce03db0e661c5c5560d01067634705748c1d16c43bf093812731a36414c3d106e724be42e8877128a24fe1f9856b87e909fc3d583bc068f0a7a3d4837209c605e41f306d18cf1⟩,
⟨1278,0x1babd91e6881f20e507082f016e0a8050024c10201f,21,0xa8812f029d84b710510e6c1f9827f0d1c0dc82718179128a1eac1de029e868f1ea41f306d18cf1⟩,
⟨1846,0xfc84001fe0f607502f416e093,20,0x1e82393c68a8d0824a0491068891d1248248f89218efc1e683a8c79007f80f983d486d18cf1⟩,
⟨1261,0xdd5e6881f20e507082dc1500a004982040f001f,30,0x1ed870a1b26259078a87361e162b6c3f4848915ae373079a04fe09da14f477e10530dce1b904e302f20f9842e894510571eac3d486d18cf1⟩,
⟨432,0xdd5ea6b3440f907282dc1500a00498200060020,14,0x56b8777036014003d106e70dc8271817907cc1b4633c487d928a⟩,
⟨1278,0xdd5ea681f20e907282a012603e01b80c404001f,25,0x302ba03d41c086c6108e25b88288fab0676307437390e12514299411386891ea41aa82f605dc24dc1f306d18cf1⟩,
⟨2509,0x3757a9acd103e41ca0e105e02dc1500a0049820004001f,29,0xf1019fe259067e81760e2e07e03998d0109fc1a6c0d805dc044e49b877e07a20dce1b904e302f20f9842e894510571eac3d486d18cf1⟩,
⟨3205,0x37579a207c83941c20bc05c028012603d,20,0x1e5e38dc9270d28235846a86928dd615ae12243bb849919cc34483e610571eac3d486d18cf1⟩,
⟨3316,0x66882300fd07c83a01ca0e105e02dc1600a8050024c04001f,22,0x2448dd60e14344c4b211d91bf237ec1ed87170e66340477e06e70dc8271817907cc1eac3d486d18cf1⟩,
⟨3316,0x334411807e83e41ca0e105e02dc1600a8050024c04001f,18,0x78e8efe1e0649309230cfd1a50414071b0cf419cc344877e10571eac3d486d18cf1⟩,
⟨3320,0x37579a207c83a01ca0e105e02dc1500a0049820004001f,53,0x39a09c81654485038706d40dc419f896409a425c478909d509b433fc1ce0adb19fa0f6c785871715581ccc6808d181a343464877117820ae3d5893f8d1e24e4273456b8cf40d3614006428efc1ea41e8887d86e70dc8271817907cc1b4633c485d128a⟩,
⟨2509,0x1babcd103e41ca0e105e02dc1500a0049820004001f,38,0x214875a08961aa83418a7612dc414467c0ad719e81a6c2800a88152049fc68f1272139a347093812731a36414c3d106e70dc8271817907cc217443ec9450c851df83d486d18cf1⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨2509,0xdd5e6881f20e507082f016e0a8050024c10001f,12,0x1a2846743998cee07b60f984e687cc1df83d486d18cf1⟩,
⟨504,0x1a9a08003e41d00e505c02a0126009,3,0x17700fc126e⟩,
⟨3205,0x37af9a20cc02e014009301f00dc05202000f8064028009,13,0x278042e002002d83ce02aa1b9c3e60da319e242e8867039c⟩,
⟨3205,0x37af9a207e03e41d00e507082e01500a004e024c0fa06001f00f006201f,55,0xb680ec0cce046a26d824f0dc3112a3da85d908450bb832140fc121e23da483c8f211a12484490491f923e24863c400f7820112c80688385036807b61ccc68c0d1a15d230745b1104f24e6346c82986e70dc8271892f90ba218e3d587a9048a09121f306d18cf1⟩,
⟨1261,0x6eaf3440f9072838416e0a8050024c0f001f,37,0x68314823478279098224e4128c4bc04fe12dc3214280048a09122b5c6e60f340efc27342768d1c1df83d4893812731a36414c3d106e70dc8271817907cc1b4633c487d928a⟩,
⟨1261,0x1babce803e41ca0b7050024c0f001f,37,0xc441a48120c72e8cc02354461c3650d281b98122438503db12c81ccc687861b1d0838a42768f5620ae33986890efc1ea41b9c37209c605e41f306d18cf124c242e894503a5⟩,
⟨1278,0x10007e83941c20bc05c028013a093,12,0x1e5e38dc9270d28235846a86928dd619e233986891058⟩,
⟨1362,0x66882500f807403941c20b8052828013209303c00dc060029,30,0x8f68bd3233e3e7c6c603ce040220fc0db05520aa238d02b806e70f98368c678822713ee2944532926e24e434785588d1c155e414c6908a11⟩,
⟨1362,0xcd104a01f00f407403941c20bc05c028013209303c00dc060029,23,0x17e441f81c219d40f388ce8d270aa43398689022713ee2944532926e24e434785588d1c155e414c6908a11⟩,
⟨2509,0x1bd7cd103f41f00e807283841780b8050024c10207801b80a404001f,25,0x18f06d0074c1ce03db0aa4122427f10580dce42e8870822724dc49c868f0ab120a6347056f068f1ea41f306d18cf1⟩,
⟨3205,0x37ae0ea049819c06e030014807c02200a,13,0x832027407080a4813f02ba000c04e0b62067630748708583⟩,
⟨2509,0x6eaf3440f807403941c20bc05b828012608103c00a404001f,41,0xcfc1c6e41546640cd5196c0b6c6428f0315b629083f487e515ae27343478ade0f983bf07a906e4138c0bc86d18cf124be4a28548822713ee2944532926e24e434785588d1c155e414c6908a11⟩,
⟨1736,0x3757a6ccd104001ca0e105e02dc1500a00498200060020,21,0xdd61a262b5c244919d0eee126436405001df83d483d106e70dc8271817907cc1b4633c487d928a⟩,
⟨3316,0x1a4008003c41d00e507083041780b7052828012203b,6,0x75f0767196c38b471b8efc⟩,
⟨1736,0x6eaf34410007c03a01ca0e105e02dc1500a004981e004001f,55,0xe8c214838b0eae1d783818adb1e0632d882a8cfc19e82b5c3b18cd50d540b6c52105ec06201a38344869b0d903bf07a907a20dce1f3092f90ee22f04a28548926c0b061b904e302f21b4633c44fb8a5114ca2abc6908a11139a177093712721a3c2ac48298d1c⟩,
⟨2509,0x375610107c03a81c209303c00dc052020,23,0x1ddc2798ad714842b6c7ab8f551eb034847a906e70f98368c67890fb25142a44532926e24e434785588d1c⟩,
⟨3320,0x6f5c1d409303380f806e030014807c014008,17,0x15d00060e1c0748568144c06d80e1033b183a1b9c3e60da319e243848770583⟩,
⟨4749,0x1babcd104001f00ea07403841740b805802b014009304081f40f006701f00dc05201f,32,0x1d963b5c6089235233e46741e70cf819aa0b6c56d8a42190a1fa43f2868f183a34843e60f521b4633c492f928a15222994113926e24e434785588d1c⟩,
⟨1736,0x1babcd103e01d00e507082dc1500a004981e004001f,67,0xacc13e8c6d13381c4879f0f4124a048c876b8ecb15b61d78563042919aa10fc355062505b629082f605dd06201a38280128d09122b5c3f987f81e4037307518f340efc1b2077e0f520f441b9c3e6125f219c43ec9450a9124d827dc5288a65155e348450889cd0bb849b89390d1e1562347037209c605e4368c6789053⟩,
⟨4749,0x1bd7d3603a812606802d80f806e029013008003e008,18,0xae8003070203a42b405ec0d1206d00e1033b183a3d4837387cc1b4633c48708227⟩,
⟨1736,0xdd5e6881f00e507082dc1500a004981e004001f,47,0x14003f2868e15ae1df85200d061a2820fc8ce919c03aa0f38946896e1c6c28fc3640efc1ea41e8837387cc21f64a28548926c044e160c2ee06e4138c0bc86d18cf113ee2944532926e24e434785588d1c155e414c6908a11⟩,
⟨1736,0x6eaf3440f8072838416e0a8050024c0f001f,42,0x7bf055203ac34508ce8dcc079c0b6c1ed848919f00bb01f3048a0a621b202ee07cc1df83d483d106e4138c0bc86d18cf124be4384945022713ee2944532926e24e434785588d1c155e414c6908a11⟩,
⟨2624,0x37560fd07c03a01ca0bc05b82a414009304081e0060020,33,0x4f71b3029087348e6a0fe834a0384905819cc34486908efc0f441b9c37209c605e42a44532926e24e4347855890531a3838a456f07780f983d486d18cf1⟩,
⟨2624,0xdd5e5d81f00e807283841780b7054828012608103c00c004001f,48,0x520061446589021fc43b5876e02da246a32d88ed820120aa37ec5df86ca1e0639a856d8a420fd21f9456b8a4015bc34845748c1d16c41f3077e0f520dc827181790da319e242b49450a9114ca49b89390d1e1562414c68e0e29⟩,
⟨4749,0x1babcd103941c20bc05c028012603d,10,0x27f0f5715ae12243bb84990f983d486d18cf1⟩,
⟨2624,0xdd5e5d81f00e807283841780b7054828012607801e00c004001f,12,0xa0029003d106e70dc8271817907cc1b4633c487d928a⟩,
⟨4755,0x34d997608003c41d00e507082f81780b70548280126031,46,0x7f30ceb1e802b8075b8d151f3e3f6472287120ed23b5876e0e15061a48d48e11181233c4940922122c05b4476c8ed11d8196c2efc6fd8ae9183a2d883e60efc1ea4413c38490550d941a6c71486e4138c0bc86d18cf1⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨4755,0x1a6ccbb04001e20e807283841780b70548280126031,25,0xeb71fb23b5876e1234245847088e00e150e223c0c75f12931df83d4882790550d941a6c71486e4138c0bc86d18cf1⟩,
⟨4756,0x6eaf3a010007403941780b7050024c0f001f,64,0x4022efc0d10f0306d42b6c48287030df80e1c0b50003070203141ce03db194a0b6c355030f0d0a29089498aa90d940cec60e87a20dce1b904e302f20f9842e8877128a1522089c4fb8a5114ca49b89390d1e1562347055790531a422844714869b14804a3430d8efc1ea4368c67886c809da0e9492f9261⟩,
⟨2624,0x37579d007403941780b7050024c0f001f,43,0x1d7834286eb15ae290856d8f571eaa3d6094a068f14804a343e607a20dc82718179125f22f04a2854889f714a2299493712721a3c2ac468e0aaf20a63484508861b0d9013b41d292611df83d486d18cf1⟩,
⟨4756,0x19a208c0260070037010007c03a008,3,0xda00d003db⟩,
⟨4760,0xd6365d82200f107083441200300100074022008,5,0x259112e06087e38902⟩,
⟨4762,0x4001fe0f107403401700b705802bc1520a4,6,0x91a11c21dae38547658e45⟩,
⟨4763,0xd3602e815c0ac,4,0xea63a4c3b3926c⟩,
⟨4764,0x375797608003e01d00e507082dc1600af054824c0fa07801e00c004001d,39,0x4a600e902da107e33547cf929a15b629083f487e50a0034845748c1d16c43bf07a907a20dce1b904e302f20f98368c67890ad21f64a285488a65044e49b89390d1e1562414c68e0e29⟩,
⟨4765,0x2000ff07883a01c20be05c02dc1600af054829013c086,10,0x5758fd819aa31b494d0ecb2316470070a8e45⟩,
⟨2624,0x1babce803a01ca0b7050024c0f001f,68,0xa02a40ab836807380f6c65282db061e1a14521129d2012355094e12382398470070a8e452536122456b87f30ff01fe47900dcc1d463cd03bf0a4016c434646740d121a42413c3d106e70dc8271817907cc24be42e8867128a09d62a44532822724dc49c868f0ab120a63470714861b0d9013b41d292611df83d486d18cf1⟩,
⟨4766,0x1babd3609283f81c007a03b01780b705482800e203e01e00dc060020,17,0xe691e5237ec7990f0315ae2b6c3f28ade09f0140077e0f520dce1f3087d928a⟩,
⟨4766,0x1babd3667401d20e507082f016e0a9050024c0e201f,33,0x3db194a0e7016d83810d540c3c342929e249847646940d14251a339868907cc0f441b904e302f224be4984714861b1df83d486d18cf120a441404b7128a⟩,
⟨933,0xdd5e7401ca0b7050024c0f001f,41,0x68509e4140025187e509122b5c6e60f340efc4a78521096e1d06290030d86c814ca49b89390a911a3c2ac427683a51a38348477e0f5220a61e8837386e4138c0bc83e60da319e2498487d928a⟩,
⟨1261,0x674025010007c83a01ca0e005e02dc1500a0049819c06001e,28,0x1a4c15c027801b619ea07e06730d121df8413c37386e4138c1f306f384c11ea4368c67890570bb849b893909ae24fe269c5b102f2⟩,
⟨1261,0xdd5e7401d00e507002f016e0a8050024c0f0030,37,0x3ce0384467030104f014e43d782768efc0dc8271893090e11bce13041d28f521b4633c45588d1c13ce26784d08a1120dc4a2882982270bb849b893909ae24fe269c5b102f2⟩,
⟨1736,0x1ca0e005e02dc1500a004f824c0f0031,21,0xa72251e1a3834d87cc1bce3d486d18cf11562414c68e09a124d849b893909ae24fe269c5b102f2⟩,
⟨1261,0x37579d007283801780b70540280126078,22,0x27687d30d901b904e30da319e2438494504c1074a2ac48298d1c0bb849b893909ae24fe269c5b102f2⟩,
⟨1736,0x6eaf5359a207c83941b20b7054028012608003380c003a008,18,0x6c6884707b617e41ef81c203601f3082986e4138c0bc86d18cf121c24a282ee126e⟩,
⟨1228,0x1babcbb04001f20e507002dc1500a004f824c06201d,19,0xb6c26603100f981b904e30da319e226844cf126c0bb849b893909ae24fe269c5b102f2⟩,
⟨432,0x1babce803941c00b70540280126078,49,0xc0118ee1b2016d81f805d01f4c0d804cc253612243fc8f201b983a8c27685dc24dc279c939099e134226b8558927f0784269c5b10c1d19d034703e60efc14221b904e302f224be4984837105321c24a286f384c1074a3d486d18cf1⟩,
⟨962,0xdeb899c126030014808003200a,12,0x15602d8002813b0dce1b903e60da319e242e887081d3⟩,
⟨1228,0x3e41e20e8072838417c0bc05c0280126091,9,0xe3719fa32d866410571eac3d486d18cf1⟩,
⟨1261,0x37ae09303b019c07c03701800a403200a,16,0x70e056c2b40003036c03582c1833b183a1b9c3e60da319e2438487701d3⟩,
⟨1736,0x7c83a01ca0e106482f81780b8050027c126091,24,0x17be2ec871a0dfb18cc47b48f20d2b23ba46cc920923e24863c347d38ce619d0344882790571eac3d486d18cf1⟩,
⟨2624,0x6eaf4d997613383e41d00e507082f81780b8054028013e09303b00f8060019,30,0x5490a88149229202fd08470d9049c82690a1b09da133016d82e2078407080e985dc044e299468e0d210f98368c6789053209e1b90870928a⟩,
⟨3317,0x1babd4de6881f20e8072838417c0bc05c028012607f01f00dc060020,50,0x1cf890a00fc25c40040236046208f00a8825906d0225424482da1a2c13f82660ad714ec1fa427c05001a30346868c8ae9183a2d8868d90530dce1f3092f90ba218e43ec945128d1eac3d486d18cf107b61ccc5440a9024fe34789390d1c⟩,
⟨1736,0x1babce803e41d00e507082f016e0a8050024c06001e,54,0x8d711a8097a29a04ce067f10ce1ba8514084514881b2026604d205b612244ea82e207be14f467a8a9024fe3478939126e148033a03e612731a36414c3d106e4138c0bc892f915722f04a286f384c107b61ccc77e126115582b6c7858d011eac3d486d18cf1⟩,
⟨1736,0xdd5e7401f20e807283841780b7054028012601e,48,0x1a3c232c53b08db0dd41b185440ed60f061e147f30df0133812f491a91ae1e24476c8ec0cff1c6e27546fd8cfd0d1e1a6c3640adb1e162ab06808ce81a381f3077e07a20dc8271817911782514379c26090571eac3d486d18cf1⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨1736,0x37579d007c83941780b70540280126078,54,0x46d88cb13ee34785240a4114da1e183c10781158c2ab06f8099c1b30355025e8a8819ee2b6c68011cd235e25e067e8d261a5033ec68a096e1c6c41443640f5620ae33986740d121a38348477e10531422413c3d111782514379c26083a51ea4368c67881b0⟩,
⟨2624,0x6eaf34426708003e01d00e507082f81780b8054028013e09303c00f8060020,37,0x11ae15dc33e865b0adb14841fa43f28ad720b041542a903db078414005b10d211ea41b9c37207cc1b4633c487090fb25144a345488a65044e177093712721a3c2ac48298d1c⟩,
⟨1395,0x334412808003c41d00e507082f81780b8050024c12206701c00c005200a,7,0x41542b98cb619903d486d18cf1⟩,
⟨3317,0xcd104a02000f107403941c20be05e02e01500a004f824c0ce03801800a404200a,19,0x2bc05770ebb07b6120417102e805b415cc6730ce815d230745b107cc1ea4368c678925f⟩,
⟨470,0x66882500f807803a01ca0e105e02e014009303c00dc060029,30,0x7bf01d60aa40b6c1ed813f03a6000c0e100e90c041544521033b183a497c548822713ee2944532926e24e434785588d1c155e414c6908a11⟩,
⟨470,0x1babcd1099c1f00e8072838417c0bc05c02a014009f04981e007c030,26,0x5200cf51eaa07587a906e70dc81f306d18cf121c24a2811385dc13ee2944532926e24e434785588d1c155e414c6908a11⟩,
⟨470,0x1babcd103e01d00e507082f016e0a8050027c126078,35,0x415467e8cb619e80b6c52109cd0bd80c4034705310d36075869087cc1df81e8837209c605e4497c6f38f521b4633c4548926c14ca177093712721a3c2ac48298d1c⟩,
⟨470,0x1babce803941780b70540280126078,25,0xc861aa834288048c6619f448e48e691af1a2807583640d1919d0344877e104f24c2379c26083a51ea4368c67881b0⟩,
⟨1362,0x34d99a208c03e41d00be05e82a014009f04c024c06e031,26,0x600896418ee05d816d81d306204a6c2ee022724d8307467406e724be3a8c79007f907be0f6c2448dcc1ea41f306d18cf1⟩,
⟨1736,0xf907883a01ca0e105f02f41700a8050027c126091,24,0x174a314c5710fd01e1a3b5891f1232230a45fc8c88cd519fc2d888298ea31b981fe43f98f520f98368c6788733⟩,
⟨2509,0x37afac7d3702e815009303e80f80780370188074032011,27,0xe7c48504a012e2024003f03470d5400143aa021b02a20c4017f8d181a34346437390ba218e0f7c3e60da319e20da093f8d1e⟩,
⟨1362,0xdd5e6881f20e8072838417a0b7054028013e093,55,0x81c10d8964108a17b87890f0d14ec48f83640cfe05b627345440a9024fe3478939126e0aa414001ef87e907b62b6c3998cf91a383bf093812731a36414c3d106e70dc82718179125f217443ec9450de70efc3cdc79007f90f982b5c79a04891b983d486d18cf1⟩,
⟨2509,0x4001fe0fc078838417c0ba057828013e093,8,0x1a2a49146a811af1d9633e86788ce8⟩,
⟨2624,0xdd5e5d81e20e8072838417c0bd057828013e09301f00e006001d,31,0x3f406298ed6185448c88c2919119aa31dc67f02db05d014003f48adb139a414c87d928a0efc3a8c6e60f200ff21fcc3e60ad71e683d486d18cf1⟩,
⟨3317,0x1babcd103e01d00e507082f817a0b8050027c12607801f00dc060029,42,0x67f02db23380ba01e7050003841f943010a4214801b9c3e6125f21c243ec945077e15ae3cd02448dcc1522089c94d8f201d463d486d18cf113ee2944532926e24e434785588d1c155e414c6908a11⟩,
⟨1362,0xdd5e6881d00e507082f416e0a8050027c126078,51,0x1e20515075e0e0648c856d8cfe139a0b6c52105ec06201a383478cf513ee294494d85dc14ca49b09371272152234785578ab10aa434706908efc20a628443d106e4138c0bc892f91782514379c7518f200ff21fcc3e60ad71e683d486d18cf1⟩,
⟨733,0x6eaf4d99d007c839416e0a8050024c0f0030,44,0x5b40b7467f0d93148246701ed8d1e079c074c93901c20fa617701138a651a382ba460e8b621df8414c37209c605e4497c87090fb1bce3d486d18cf11e6e38c851f897812dc15480eb01b009820e94930928a⟩,
⟨3317,0x33440f9075038417c0bd050027c126021,14,0x8ce0cfe19dc0b6c1ed82e807be1f3092f84891b983d486d18cf1⟩,
⟨733,0x37579d007c839416e0a8050024c0f0030,33,0xd1e14ec49c83f2926e25320b743e607a20dc82718179077e15ae3cd0544097812dc4a2868e10510aa433d40eb01b01bce3d486d18cf109820e949309053⟩,
⟨733,0x1babce803e41ca0b70540280126078,37,0x5ec0bb849b89390d1e14ec1a0c279068f05ba41443e6127024e6346c82987a20efc128c2448dcc15ae3cd07a90da319e22a204bc096e0aa407580d804c1074a49849450d1c⟩,
⟨3323,0x66882500ea05f02f41700a004f824c0d003701800a404c00a,15,0xb6c67f013f2338000c1e700ef03840cec60e86e70f98368c678925f⟩,
⟨432,0xdd5e7401ca0b70540280126078,46,0x27905ec0d1e33ec2c189f714a217701138a6524dc49c868f0aaf15620b74251896e147e15482448ad71b983cd03bf01d60360347069087cc1df8414c50887a20dc82718179126121c24a286f384c1074a3d486d18cf1⟩,
⟨470,0x1babce803a01ca0e005b8280126078,26,0x2780d261ebc1fe424790571562269c5b10ce61a2434703e60efc20a61b904e302f21bce13041d28f521b4633c471481b0⟩,
⟨733,0x1f20e507082f81780b8054828013e093,7,0xfbc7ab10571ea4368c6788e29⟩,
⟨1167,0xdd5e7402000f107403941780b7050024c0f0030,32,0x25382bc017411d808d00b686fd8cb61cd433a05748c1d16c41f3092f928d24c20b740eb105515ae41601f78de709820e9471481b01df83d486d18cf1⟩,
⟨1362,0xce804001d00e505f02e01520a004f824c122021,13,0x3df07b612106528cc019cc33a03e60f521b4633c49308e29⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨1167,0x6eaf3a010007403941780b7050024c0f0030,54,0x62c0d24090646a08c28cf60902122417402da0aa414003f28a42091e2b5c82c03ef19cc33a06908ae9183a2d883d106e70dc8271817907cc24be43ec9450e29251a49845488a6524dc49c868f0ab105ba07580d80de709820e9477e0f521b4633c48298d1c⟩,
⟨1362,0x33a01e00ee07601f80f807283841bc0b805682a41400930488234112060,11,0x26d46e18d7917ba31286238be7194a346068d0d19⟩,
⟨1167,0x37579d007403941780b7050024c0f0030,88,0x107e219c364867907b60a4820082da0aa40a1061a86581d2639142ce0e1517841d4c82a921a241447086cb8d27241e46b88d811af097a26703af0ac60dd41bac5140ad714842b6c2800f571eaa3d603fa8ade091e33986740d1215d230745b107a20dce1b904e302f20f98497c87d915722f04a28714928d24c22a444fb8a5114ca49b89390d1e1562347055782dd03ac06c06f384c1074a3bf07a90da319e2414c6908a11⟩,
⟨1362,0x37579d008003a01ca0bc05b8280126078,46,0x375099c15b612f467d11ae23b029086fd929319d01e8837209c605e4497c930917825142a444fb8a5114ca49b89390d1e1562347055782dd03ac06c06f384c1074a3bf08298d2114221a6c347848f1ea41f306d18cf1⟩,
⟨733,0x1babce803a01ca0bc05b8280126078,42,0x3af06850dd62b5c5210adb1eae3d547ac05520d1e123c4fb8a5114ca49b89390a911a3c2abc55882dd1a3834843e60efc20a628443d106e4138c0bc88bc128a1bce13041d28f521b4633c40d801d6⟩,
⟨1167,0xcd104601f20e8072838417a0b7054828013e093,41,0x845044e077c0e882da19fc47000d18e1506d03e9c4b2071207b6343c6870cf50e662ba460e8b621df849cc68d90530dce1b904e302f224be379c7148f370ff21fcc3e604891b983d486d18cf1⟩,
⟨470,0xdd5e7401d00e505b8280126078,39,0x40246aa0cfa247047308d711c01c2a391494d926e24e43478558848f0fe63c8075182dd03ac34646740d121a381f3077e1053209e498485d128a1bce13041d28f521b4633c471481b0⟩,
⟨733,0x1bab0808384182071033816c07c037,9,0x6eb12f22b5c56d8f571eb02b788bc128a⟩,
⟨432,0x6eaf3a00e505b8280126078,56,0x194a0b6c1ed82e807be140034284f209461f942448ad71b983cd03bf03ef05ba27dc5288a6524dc49c84d38d1e14ea2abc558896e1d063a1082901d61c5206c06f384c1074a43ec9450b621a38348477e0f5220a628443d106e70dc8271817907cc1b4633c492f9261⟩,
⟨328,0x6f5b753b7cd6366881f20e8072838417c0bc05c028012608103f81c80d403701800a403e008,34,0x280e9029006d412c929405b4225c24484cc1a2c13f853a8ad60fcc1fa46908ae9183a2d8850886e724be3d587a9022724dc49c81f307cc1b4633c41ed8733⟩,
⟨470,0x3344098040010407c037018007c03a008,8,0x21f242e0280129409321b9c1f303db⟩,
⟨328,0x3753b7cd6366881fc0f907403941c20be05e02e014009303901a80c003e01800a403e008,33,0x1a2216c0dc087b81af0a001ddc56b04fe091207580a40ada19f01b9c37209c61eac3d48113926e24e427dc52890531a4228441f307cc1b4633c41ed8733⟩,
⟨933,0x6df34d997608003d01d00e507082f81780b70540280126031,16,0x19e80b6c53a8cfd0bd80c40347069b1a421f3077e0f521b4633c493605dc⟩,
⟨1167,0x1b22cd1026012606a033819007803701800a404802000e8044014008,17,0x8e21840e7c00290dc031c05540bb01b6036a1b9c3e60da319e22a441b403db⟩,
⟨1362,0x6f5b753b7cd9166881f20e8072838417c0bc05c028013e09304081fc0d403701800a4014008,35,0x2bc075d8d2619fa15c024782da0912133027f0a7515ac1f983f4853d0ef033986740d1215d230745b107cc24be415c7ab0f521b4633c44fb8a5120a634845088733⟩,
⟨4751,0x4001e80f105f02f01700a4050027c126090,11,0x2bc075d8d2619fa2d886730ce81a243d486d18cf1⟩,
⟨4755,0x6f5b7539a208003941c20bc05c028012603d,8,0x9fc2b58244877709321f306d18cf1⟩,
⟨1228,0x1a9acbb03e41e20e8072838417c0bc05c028013e093040019c07c03c01c00c0052019,14,0x94b82e2251e0b682660ae9183a2d883e610571eac3d486d18cf1⟩,
⟨328,0x19d007403941780b70540280126078,67,0x20a425689770cf220c037506eb22a615d8899917221ba436c0e10a280c0429d426612930aa4130456d014809da0e947858717155834043d106e70f98348882b82270b06177093706e4138c27dc5288a5724be2a1c5488d1c142207e09390d1f1eac0f6c3998ab31a42269c83681b020a62d881790efc1ea4368c6789261⟩,
⟨933,0x23209303901a80ce06401f00dc06002900c8058014008,14,0x1c38a260ad005d40da86e70f98368c678858321d042d086f10b7⟩,
⟨1228,0x1ba9dbe69b334410007e03e41d00e505f02e816e0af0540260126072035007c03a008,33,0xada0e064a2c1c58a750bd81a381d290e8216842e894a039c0f441b9c82b926c044e160c2ee06e4138c0bc84fb8a5120a6348450883df07b61f306d18cf1⟩,
⟨1362,0x375226707f03f012606701f00f00600290100064014008,19,0x4ec00190b621ba03a487b81af0a001fa456d0ad607840cec60e86e70dc81f306d18cf1⟩,
⟨328,0xce803a01ca0b70540280126078,55,0x1b2016d8a7506201a382a90cf9098213301ef929b09121fe07900dcc1d463cd03bf014807b607e039987cc1df81e884e30d2220ae3d585598f521b4633c44d382f224d8089c4fb8a5114ae2d8892f9261150e2a4483690531a38348450885dc24dc49c868f81b0⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨1228,0xce803941780b70540280126078,65,0x4bd13380f9837504f30fcc2b681ed8d0919dc34008ce91cd235e4a4c68a0ce81df8413c3d106e71a443d587a909a713ee294452b8b6224be498450890e122e4436c87b90dd0416211c7d58a3f0d1c29d4828814815662a1c548906d1a3834843e6126c20a6089c37209c605e4368c67885dc24dc49c868f81b0⟩,
⟨328,0x67401ca0b70540280126078,50,0x260848a19ea14003f2848915ac1fe06e60f340efc133087b90dd21c2082c3470a75108e41447d58a3f029017707a907a20dce1b904e307cc1b4633c49308d22156634844d38b6205e42a1c548906d20a63470936022724dc49c868f81b0⟩,
⟨1228,0x10007c83d01d00c805e02dc1520a40500260126037,17,0x71217823c58570123f238246006600d270d942d886730d121df83d486d18cf1⟩,
⟨1362,0xd6307c02fc10007883a01c20b0057824410007f03b019c07c01f,7,0x232c2710ec60f063b5c5150cd5⟩,
⟨1736,0x20c03f81f407c03c01d80dc03e01d,4,0x84a1d7821f86aa⟩,
⟨1362,0x36f9ac610607c02fc14008003a01c20b0057824c0fe07d03b019c07c03c01b807c03a019,15,0x154853a84010d0a1b20690926e24e414003f483df0dce1f306d18cf1⟩,
⟨328,0x33a00e505b8280126078,80,0xeae10044ce0cfe097a13042a907e921f245c856d0ad6246846b885b10b8216842e88e111c0040e38541ef87121e162ab094d84891a1c1fcc3fc0f201b983a8c79a077e0998211c1ed8fa712c81ccc6878a4a1c5205204fb8a51044e295c543926e1eac415c4d38a9124e42acc8368d221a3e06c05b10ce81a38348477e0f5220a628443d106e70dc8271817907cc1b4633c492f9261⟩,
⟨432,0xea070024c0f206703000f8060029,27,0xe1c0a085680008154007901c20dce1f3087090ee251441b4381022724dc49c84d7127f134e2d8830185830dc827186d18cf1⟩,
⟨1362,0x67401ca0e005b82a0140093,50,0x6820f5b1e682b5c5510a480e6e1a38347869b036033b41ed860307f2177077e0f520f441b9c3e6126115724a005290a881a38459038109e7133c2684508906e251441b482981480dc827186d18cf124d849b893909ae24fe269c5b102f2⟩,
⟨2089,0x1babdbf6d3c2000e807282f01700a904982040f206a,11,0x34405240adb15ae1f903f407e70f98368c6789053⟩,
⟨2602,0xdbf6c8c2000e807282f016e0a9050024c0f20760350164060020,26,0x735070914902b5c39007770a0614003d106e70dc8271817907cc14a443ec8b2128a105241b482992801df83d486d18cf1⟩,
⟨1322,0x33a010007403941c00bc05b828012601f,55,0xe2c200839c17ce0f6c9470739108e1658434073715521b28344869b145414a830d87a20dce1f309308ab921dc43ec8b2126e24e426b838109e7142241b894506e4138c38a441485521510268468e099e24fe41b48299280134e2d8817901481df83d486d18cf1⟩,
⟨1322,0x19d008003a01ca0e005e02dc140093,49,0x73907b639a842383e3149021a04b207200e6e1ca455483ef1bce130429508291df83d4837387cc24c24a0093909ae14a42a2068e11640e04279c4cf09a124fe2844837128a20da269c5b1105302901b904e302f21b4633c47148552⟩,
⟨2089,0x1b7ed9189282020ea03c81d80d403d,15,0x3d6c5240ad706b01ddc3bd856a0d640dcc3e60f5225004a288368a52⟩,
⟨2602,0x6c8f5359a208083c41d00e507002f01700a904981e40ec07203380f8078038,30,0x2008be707b61d7894707390f10211c51208680e6e2a8856b8adb1eb63d7055c90fb22c845e0945106d20a649b856f07f50f983d486d18cf1⟩,
⟨1322,0xce803a01ca0e005e02dc140093,57,0x1a119d613a01008bc22382467456b8d2712c82a88554837612a21c805128a76145420a43fa8ade0a5433986890efc1ea41e8837387cc24c249c84d70a521510347085d11640e04279c4cf09a124fe2844837128a20da269c5b1105302901b904e302f21b4633c47148552⟩,
⟨1322,0x67401d00e507002dc140093,76,0x802333c1c5929a07380f8c80483db1aa81ce491c11cc108e4700524059610d0259070a87200e6e1ca472287e715444a6c56b87f30ff01fe47900ea31e681df82950e290aa41c08937116421f643b84f38a52151049c8837128a133c26844d7106d24fe4a004d38b621a3233a06890d1c1df83d488298a11209e1e8837386e4138c0bc83e60da319e2498455c8148⟩,
⟨2602,0x11283841700a80500264126090,6,0x5708cea176046048cf0b62⟩,
⟨3317,0x69b02000ff07e83c41d00e507082f81780b80540280132093,15,0x4a6c7948e9d1d763cc86fd924c23b428a865b10541ea4368c6789058⟩,
⟨3328,0x1babce804001d00e505e02dc1500a004982040d4066,36,0x15242a205248a4819ea0f6c78183c215b62b5c347853d0fc81fa03f38d1c0f983bf07a91053138c0bc86d18cf124c20520295128a1436348482782270bb849b893904d2⟩,
⟨3329,0xce809282000f107603a01c20bc05b828004201d,11,0x379c65b04c105b6122817407cc1df83d4892f9261⟩,
⟨3332,0x3757a6cce804001fa0f107403941780b70540280126080,28,0xec60b6c2f603100d361400680848920a813f83d106e70dc8271817907cc24be4a3429512611df83d486d18cf121f64a2893605dc⟩,
⟨4751,0x8003c41d00e507082f81780b80500274126091,8,0x1c6e33cc65b0cc81ea4368c6788cd5⟩,
⟨4759,0x1a6ccd104001e20e807283841780b7050024c04201f,22,0x9198c361dac311c7568e2d25363bf875f128f19aa332016d848905d812283e60efc1ea4368c678925f⟩,
⟨4764,0xd3607042000fc07883a01ca0e105f02f01700a8050027c132093,16,0x1d5a4a6c63b8cb61b2c319851504ce235c47688ec0ce81a243d486d18cf1⟩,
⟨4764,0x34d810007e03c41d00e507082f016e0a8050027c132093,13,0xaf015dc3aec6640dfb2538379c5b10ce81df83d486d18cf1⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨4766,0x3757a9ace804001e20e807282f016e0a80500264126080,44,0x108e33a82f991a115b648dc7818ed6196c415467e0cd519e80b6c2f603100d36140094b84c125381e8837386e4138c0bc83e6125f02904a3429512611df83d486d18cf121f64590945126c0bb82b5c682126e⟩,
⟨4767,0xdd5ec8b4d99d008003c41d00e505e02dc140098049820005201f,31,0x24141c084130bd80da81b881760a0006841ce12970f441b9c37209c605e41f300a4128d0a543bf07a90da319e242e887d928a03a60f6c9308227⟩,
⟨4768,0x34d997608003c41d00e507082f81780b70540280126031,16,0x20aa33f065b0cd519e80b6c2f603100d361f3077e0f521b4633c493605dc⟩,
⟨4767,0x3757b22d4d67402000f107403941780b70540280126080,26,0x94782db09120b881ef83c22540379c260929f07b64a783e60efc1ea427181790da319e2497c930852a2514089c2ee126e⟩,
⟨4767,0x1babce804001d00e505e02dc1500a004981c80d4066,50,0x6938f7e1c682ec88f691e41b18467c8ce919c07b60f380e98201108e070810586040d8c292094f89e7151033986890d1c1df83d4850886e4138c0bc86d18cf124c20520295106e20a643849450a1b1a42413c11385dc24dc49c82690d00⟩,
⟨3328,0xdd5e7402000e807282f016e0a8050024c0d4066,38,0x1c3815b02cc000c06b83db253c2924302073715241acc5470a8d253e34002ee022724dc49c8269033b183a3d4882987a20dce1b904e302f20f98368c6789261029043b88b2128a⟩,
⟨4767,0x6f5f4d99a213384001fe0fd07883a01ca0e105f02f01700a8050024c060020,5,0x3db078433d42ee0227⟩,
⟨4769,0x8902000ff07e83c41ca0be05e02e0140093,14,0x6090f291d3a3aec7988dfb2498476860e8f521b4633c48299054⟩,
⟨572,0x1babd9267402000f107403941780b70540280126081,52,0x121425c41a1823606d00f6c51512a10478096444a927224dc4a7c16d0cb609123c0c82a0d1609fc2b6c56b868f0a7a1fa03f38d181a3434645748c1d16c4346c82986e70dc8271817907cc24be0520946852a24c23bf07a90da319e242e8863928a⟩,
⟨4766,0x1babd4d67402000f107403941780b70540280126067,17,0x3f707b6177094f126e0f983d4837209c605e4368c678926102904a2811e0a32⟩,
⟨3332,0x1babd3667402000f107403941780b70540280126067,19,0x2a8839b8ad70c0634102ee06e70f984590945070202901b904e302f21b4633c411e0a32⟩,
⟨3329,0x67402000fd07883a01ca0bc05b8280126021,10,0x680848920a813f877e0f521b4633c4930852a⟩,
⟨4767,0x3757b23d3684001f80f107403941c20bc05b828013209304001e40ce03c,51,0x366060c8f031dac2b6c5360ac60f061dc43b9099c132426dc4db0f9f243848d4422919e2340467c512086819d61cdc4b20aa20e3a2b5c60e8d121df83d4850892731a36414c3d106e70f9845908b89178251428b438106e4138c0bc86d18cf1⟩,
⟨4770,0x10007883b01d00e105f02f01700b00540280132093,7,0x47685150dfb196c3d486d18cf1⟩,
⟨1848,0x6c8c2000f107603a01ca0e105e02e816e0b0057028013209304882000f2072,16,0x2466304476b0e2d19aa1ce060e90530dce1b904e302f20f98368c6788a7e⟩,
⟨1848,0x1babce804001e20e807282f016e0a80500264126067,44,0x1d563a889260c10248828a857707381dfc3c0c75f12a20d3614006809054253e2d8868d0c1d20a61e8837386e4138c0bc83e60148251a14a89308efc1ea4368c67890fb251428b411e0a321a3c49c894f0d04⟩,
⟨2602,0x67402000f107403941780b7050024c042019,16,0x1bce4a3c26082db09120f9817103df0f983bf07a90da319e2497c930852a⟩,
⟨4751,0x4001e20ed07403941a00bc05b82c0140093,3,0x33f071b9055⟩,
⟨1848,0xdd5e7402000f107403941780b70540280126067,63,0x25c426d090a15ae103c2098d0606f438b41ce0adb1822130477f0f031d7c379c6fd91dd246648dc76b128f0d3614005150f9f108a10301ed87381a0849c894f023c1a30346868c8c1d24e6346c82987a20dce1f30946852a24c23bf07a910ba21f645908bc128a14641c080a406e4138c0bc86d18cf1⟩,
⟨3332,0x1babcd103c01ca0b8054028012608103c81a80ce037,25,0xd06233a15c01e705500384180c2ee022724dc49c868f0a4415ae1a3c3f207e70f983d486d18cf120a643849450a2d⟩,
⟨4751,0x1babd3666882000f007283841780b80540280126079035019c07c037,35,0x12241a384fe120a2b5c1db0a4415440dd8355038e0d1c14c439207370dfe17b02ef85e40c0617709360f5220a61b9c3e60da319e24a348709164251428b43810d04⟩,
⟨4766,0x6eaf6a1b23ce803841b00b7050024c10007903880dc04201d,23,0x1be04ce0adb097a33e88d7119c1bce33ac26083db09140f7c67407cc1df83d486d18cf124c245908bc128a⟩,
⟨1848,0x6eaf3a010007403941780b7054028012606a,74,0x5d911ed23c838d08cf919c14462f8c67503db108a104c431090a12e20d1c16d8683061e140094f048909fc2b5c4b20aa215521ad01bb07240dfe1c805128a761a3c49c8937128f1a081ce05290a880e0428c85168d001a30346868c8d1c209e49c09398d1b20a61e8837386e4138c0bc83e6125f15720520946852a24c23bf07a90da319e243ec8b2128a⟩,
⟨572,0x6eaf3a010007883a01ca0bc05b82a0140093,37,0x5ea0a0032d868090540fc408f03d106e7251a14a89308efc21f61d742e3127024e6346c4fa0a2720a6413c5088f030df21ce00a407cc22f04a2837209c605e43d486d18cf1⟩,
⟨572,0x37579d008003a01ca0bc05b82a0140093,29,0x67f0d061f903008a7604783478939126e151017185328a5614aa289c52c075d0e70455c9450d1c0f98368c678927024e6346c8298148⟩,
⟨21,0x6eab2ec10007e83c41d00e507082f81780b8054028013209303f01a006e030,34,0xa801e002c0270870876805b42b689510cb619ea2ba460e8f521b4633c4691126c0bb849b89390d1f13ee29445438d1c14ae2a44836905316c434845089054⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨1848,0xdd4e9b33a010007a03c41d00e505f82f016e0a004982040ce029,28,0x19aa33f016d8e2d190a4a6c56d04c11dfc3c0c75f0de70fe8414c37209c605e4497c930852a044e1fa00a4068f1ea41f306d18cf1⟩,
⟨21,0xce804001fa0f107403941780b70540280126081,55,0x34a02b812a1091e2b680e983f707b60b6800a8cb60e70122482a04fe20b033986890ae9183a3bf037209c605e414a869102270c0627dc5288a871a38295c548906d20a62d8892f92611a4228442ee126e24e4347c11e07e802901de029e868f1ea41f306d18cf1⟩,
⟨21,0x67402000f107403941780b70540280126081,51,0x4fc16d00030ae603c80e10f0321c22b283f580150d1e1fa03f3833b15d2307477e0f520dce1f3055c852a1a44089c30181480b0627dc5288a871a38295c548906d20a62d8892f92611a42284437209c605e4368c67885dc24dc49c868f823c⟩,
⟨1167,0x67402000f107403941780b70540280126021,12,0x25380f6c2608a2a1a024a5c930852a24dc49c868f823c⟩,
⟨1235,0x1ba9cd104001ca0e105e02e014009304001e40ce03e01b80c0052020,6,0x94984d30bcc1f306d18cf1⟩,
⟨21,0x33a010007883a01ca0bc05b82a0140093,65,0x6c809122b5856d0c4722c0459061d0737246e2aa476b0cfc1d5a1d8c66a84c10ece33d016d8f031d7c379c2f6031025401a2434d84d3091e005477e0f520f441b9c3e6052a1a4449b038106e4138c0bc86d18cf10c0627dc5288a871a38295c548906d20a62d8892f92611a4228440a405dc24dc49c868f823c⟩,
⟨1167,0xce805f82e010007e83941780b7050024c0fe071034019c06001e,23,0x492c8d78f32097a29b0563099c0cfe1bac3750a2819d03d483d106e4138c0bc83f207cc1b4633c40a41058⟩,
⟨1167,0x6f5b753a6cce805f82e010007e83941c20bc05b8280126071034019c060021,29,0x129b1e5233147988dfb1c5a38dc8ee0d06249646c88d78cfa15b4123c6f384c105b61228174048909fc1f3077e0f521b4633c492f9261⟩,
⟨21,0x19d008003a01ca0bc05b82a0140093,63,0x5041c380030ad003c82a801c221bc43a08b0915e0e6e2a9856b048f22a645d026985e50bcc17b83f20a75002a160c301870213ee295052885dc044e295c543926e152249c88368d221a3e08f05b1033b183a34706908efc1ea4414c50887a20dce1b904e302f20f98368c678925f24c22ae40a4052a⟩,
⟨572,0x6eac1fc0fc078039415009304001e40cc037,26,0x5490a881492292030205dc24dc49c839b84d215441c148b207e215ae2b6c9450d1c20a61b9c3e60da319e2286c690904f⟩,
⟨572,0x65d81fc0fc078039415009304001e40cc037,12,0x14a2295c5438a9120da08f050d8b621a383484829904f⟩,
⟨1167,0x37560fc07802a012608003c819c06e030,20,0x1a3c29d89390a2524dc1cdc2ee0aa20bcc459056b928a0dce1f306d18cf10e042a205168d1c⟩,
⟨658,0x3f81f80f0054024c10007903380f806e030,47,0x470153815005240a702bb027f22bc183432107370ebc19fc33c8aa60dd61ba85140ad615b4428c8a991740bcc160c94885e50bb828949370a7524e42a1c68f848f1a381b9c3e60da319e22ae43810a8b145a29505138d21⟩,
⟨668,0x1e00a804981e40d2067,10,0x9390d1e24dc29d82ee0a250c062a205168d1c⟩,
⟨1167,0x6eac1f808003c81d80d0038,5,0x7371544459056b928a⟩,
⟨572,0x197608083941c20a804981e407c037,24,0x24d81a389370a7524e42a1c68f848f05380a483810a2d04783d5c7aa8f5815bc34706908f520dce1f306d18cf1⟩,
⟨658,0xce804001f80f1075038417c0ba05602a014009304081e40c8037,43,0xc0ae80ef071c160c3018702098227dc4e6866a14a24a6c2ee0227150e295c870926e15222b283f5927220da348868f8ad70d1e1fa03f38b620676307468e0d211ea41b9c3e60da319e2497c9308ab9⟩,
⟨1235,0x37579d007883a01ca0e105e82bc14009304000f8070030,16,0x9821228520050024be1df83fc07cc091237307a90da319e2498487d928a⟩,
⟨1278,0x1bd7d4d67401e20e807282dc1500a004981d00d2031,59,0x40d480489b71dae355090e1235247047305d6119e233e46705f18cea1b180f6c1b4084706ac17ec2b18d1919d0344877e1053209e1b9c55c877e1e6e38c83fc07f30912373000a823c02901e887a906aa0bd8177037209c605e4335416d831024d849b83e60da319e2497c930852a⟩,
⟨1278,0x37579d007883a01ca0b70540280126066,48,0x1e823454928124424643b5c7658adb0e0a2ab024784fe19aa0b6c18804d3253649b0937127209a42a883f10ad725141b9c3f982920ff01f307900ea31e6800547a9023c24be49843d1052a02901b904e302f21b4633c45089053⟩,
⟨1278,0x19d007883a01ca0b70540280126066,14,0x5288a8714ae2a4483684fe14362d8868e0d2120a6413c92f9261⟩,
⟨1395,0x6c934dc17e0be02a012608003f81f40ec074037016407c03c01880b805001d,16,0xee21280317090a0b3e25c43af09790f001e2068c0d1a1a3249c893705dc⟩,
⟨1235,0x6eaf3a00f107403941c20bd05c02a014009303c819c0c003e,75,0x2ec87b502011b864a504db0ceb243c483c8f611e4234248d89199234246448dc2608ed7139a3b2c56d85730a623e7c269866a12c821142ea05dc0e5228904340603154445e08b891642174123c56b928a1a303468827927024e6346c373877e0fe612246e602920ff01f307900ea31e683d4811e125f24c2284482987020dc827186d18cf120b22a205168d1c⟩,
⟨1395,0x37559d007502f41700a004982000f206701f00dc060029,34,0x8b190e00e6e33ec55304c115ac12282f312911a381b9c55c8f340ff01f302448dcc1ea4368c67892610e042a2c5168a54144e3484113926e24e4347c3018583⟩,
⟨1848,0x6f5f645a6c04982000f206701f00f007603701700a404001d,16,0x68e24141bb03b60e481cdc4a8838e22c81b9c3e60da319e21c0830186aa⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨1693,0x41817e0af02000fe07d03b018007c03c01d80dc03a017,9,0x4ad0d3a0edc46c07880eae1d7836406aa⟩,
⟨658,0xce803c41d00e505b82a0140093,78,0xda00e9079c00148d0815d246e130476b89cd1d962b6834e838b21bc44cc874117222c045848af0737154c2b5839c0cd505b60bfc2f605310ae619a82c1860325361770113926e24e441b468f84d314a82a2c3810a27145a13f81490d1c1a423bf08298a110dce2ae43bf0f341d463c803fc07f30f9812246e60015047814a80a4125f0dc8271817907a21ea4368c6789261⟩,
⟨1235,0x1f80f0075024c102079,12,0x15222a1c8368a7515ae1f903f38d1c1a421f306d18cf1⟩,
⟨1278,0x37579d007803941c20bd05c02a014009303c819807c037,38,0x2fd8847038433a81e7119c19fc177011384c105b60f6c937048a05d00f7c939050009a41b18373925f0efc1fe02448dcc24c21f882698f341ea4414c3e60da319e2438487d928a⟩,
⟨668,0x1babce803c01ca0e105e82e01500a004981e407c037,12,0x91e0a7038104fe0dce1f302698f341ea4368c6789053⟩,
⟨21,0x67401d00e505b82a0140093,37,0x5730bdc27dc53a8a510bb82a1c52b926e152249c88368d1f0538134c1490f34002a08f05b10d1c1a421f3077e0f5220a628443d106e4138c0bc86d18cf124be49840a4052a⟩,
⟨658,0x19d007883a01ca0bc05b8280126081,53,0x290030a232c4810fe209823b5876e0cfa246a46b816d11db23b0080465b0dfb177e3c0c8568aca0fd6348868f8ad720aa1c243650d2115d230745b10efc0dc82718179125f24c22ae47148f550a5439a800a87e70fd0052029e868f1ea41f306d18cf1⟩,
⟨658,0xce803c41d00e505b8280126081,28,0x139a4a7494d926e159449c86910d1f15ae1fe07900ea31e680a483f407e716c41f3077e01481c523d542950e6a1ea4368c6788015⟩,
⟨668,0x6d301c8064,2,0x4fe927d⟩,
⟨1160,0x65e413801c,2,0x2441268⟩,
⟨1216,0x669413c01e,2,0x2601268⟩,
⟨1278,0x6d301cc066,2,0x50d127d⟩,
⟨959,0x197704e0260038018,2,0x1df9268⟩,
⟨986,0x65e4130018,2,0x1ed1268⟩,
⟨1496,0x66ec150028,2,0x2ec1268⟩,
⟨1734,0x6d300cc064,2,0x4fb127d⟩,
⟨1891,0xda603e41d20c9,2,0x7d9127d⟩,
⟨2146,0x1b9007903a80e406a,2,0x526927d⟩,
⟨2550,0x1b7a07803a80e006a,2,0x523127d⟩,
⟨955,0x65dc13609800f0070036018,2,0x1dd9268⟩,
⟨2461,0x375410107903a818207803901c00d4060,2,0x4ce927d⟩,
⟨2557,0xcbc892c13c09c,2,0x6df9268⟩,
⟨692,0xca483241520920448060024010,2,0x15a1268⟩,
⟨902,0x6f5f34a09e02d80f807803201700b0040016,2,0x1c31268⟩,
⟨455,0x6c933760f807382a0060008,2,0xe39268⟩,
⟨2586,0x6d301cc0e4,2,0x825927d⟩,
⟨982,0x32ee24b04f0270130018,2,0x1eb1268⟩,
⟨2595,0x19d007883a01ca0bc05b8280126021,28,0x5d011a016d0cb61bce130430d8ce815d230745b107cc1df8497c93090550d9438a47aa852a1cd43d4800a86e4138c0bc86d18cf1⟩,
⟨2602,0x1a6ccbb03c41d00e507082f81780b70548280126031,49,0xfe619d63d0064f0ae01a2a3f607cf8fc71c8a1c483b48ed61c2a0c3491a9206238446048cf1250248848b016d11db23b847688ec0cb61bf62efc5748c1d16c41f3077e104f0e1241543650e291eaa39a87a906e4138c0bc86d18cf1⟩,
⟨2624,0x3757a9ace803c41d00e505e02dc140093,45,0xf9f108e3b5843092340e60123c8e107051c2a2b6c3888f03145449b877e125f24c2052055490550d9438a48b2050014461ddc56b87091eaa14a87350f52002a0a483d110fb25141b9c37209c605e41f306d18cf1⟩,
⟨2630,0xdd5eb1f3a00e807282fc16e0b0054824c10007d03c81d80dc059,32,0x81e0f5048511a012e247103c004da1c2a2b6c26087111e06379c68c0d1a1a323bf07a907a20dc827181790da319e249847149178251449fc68f0964⟩,
⟨2595,0x1babce803c41d00e505e02dc140093,50,0x76b0f9f246a21148ed8a2a1bf629185120861091e1ca438104d224e42900280077722c843ec3f10ad725143bf09398d1b20a61e8837387cc24be49840a402920e122aa482a86ca1c523d542950e6a1ea4005437209c605e4368c6788a23⟩,
⟨2602,0x1ac60e084001e20ec07403841700b0054829010007903b01d00ce038,19,0x45842bc0737104221a046588471fb03e7c538859c1dac3b7070a92352384476c8ed1272⟩,
⟨2595,0xce803c41d00e505e02dc140093,50,0x7ec0eb71dac3b7091a122c2384470070a87111e063af86fd8a2a0e0427dc5288a8714ae2a448368d1f1446415455486ca16c434706908efc20a6284482786e70dc8271817907cc24be49840a40e291eaa14a87350f521b4633c400a8292⟩,
⟨2602,0x3e01e20e8073038417c0b705782a4148093,20,0x253a33e88048d54247047308d711c01c2a39145b10d1919d0344877e0f551cd43d486d18cf1⟩,
⟨2624,0x1babd3687c03c01dc07e03c41d00e507082c014009c04982000f2060,32,0x1b863f404db0ed61f3e21144308964091e1ca438104d2154445903f10ad72514346068d12731a36414c37386e4138c1f307aa8f521b4633c4939126e⟩,
⟨658,0x67401e20e807282dc140093,30,0x68f8a4024e449b891b921f24264a6c6888a2a0ff03c806e60ea31e68288c1490e6a0f983d486d18cf120a6413c1790ab9029014a87148015⟩,
⟨2595,0x1e00e807282f016e0a9050024c102079,32,0x15222a1c8368adb1e52365860687f41a503414384905814ea134c3f207e815bc30746730d121a3834843e60efc1ea4414c37209c605e4368c6788e29⟩,
⟨2624,0x37579d008003f41d00e505e02dc140093,52,0x1bac26e84b2048913381cc024c877b0f0c1c142800adb0c363ca456304c11b2c486c67b0c0d0fe81a6c6940d061a0a1c2482c0c1d19cc344877e0f5220a61e8837386e4138c0bc83e60da319e249842950e2914460a4800a814821f645908bc128a⟩,
⟨1156,0x33a021d0cc04001d00e505f02e01600ae0548280126021,16,0x7be0f6c2420ce915e0130430d8b6219cc33a03e60f521b4633c49308e29⟩,
⟨2630,0x6eaf5359d010e86601f80be05c02b81520a0049822410007903b00f806e026,28,0x73813041c58af008022f9c1ed884719d621844b20730091e2d8867406e724c243b887d916425141ddc3e60da319e22a8856b926e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨2637,0xdd5e7402000e807282f81780b70580280126066,58,0x7ef0eb61e803d0468a87690d0a292056d8a880e0a2a38523050009083914389059c1c2a47088cf1250248848b08ed11d81bf62efc68e0efc1ea4414c3d106e70dc82718179052a1c5243ec945077715ae286c690904f24dc49c826907e21480288c149001502901f306d18cf1⟩,
⟨1202,0x6eaf3a0100074039417c0bc05b8280126066,51,0x1c143980adb12c812c8649048907b60ba030d840105b414003b30e5d1980398834d8a4d24d849b893904d219d02ba460e8b621df83d483d106e70dc82718179125f24c243ec8b2128a0fc4288c14900150eee1f306d18cf115442b5c5200148⟩,
⟨2630,0x6eaf3a0100074039417c0bc05b82c0140093,36,0x1c8a385452311c2233c47688ec0dfb177e3bf07a907a21c5216589390d1e1488289424787020dce1b904e302f20fc42900511801502901f306d18cf1052428b42591053⟩,
⟨1202,0x37579d008003a01ca0be05e02dc140093,52,0x192412241ed82e808020b68280076619801a6c523126c24dc49c868f0a44144a259024787290e0428b42590ce815d230745b10efc1ea4414c3d106e70dc82718179125f24c243ec8b2128a0fc4288c14900150eee1f306d18cf115442b5c5200148⟩,
⟨1202,0x1babce804001d00e505e02dc140093,70,0x4c907721a4a1d78244840125282f9c1008bb1108e49b8939090a12e249fc4828413081e0f50675886112c846808d484da0e60123c8e211c10e0a186c70a8adb09821c447818de70fe812c8551077715ae29008bc117122c843ec85d128a1a30346868c8ce61df83d483d106e70dc8271817907cc1b4633c49308e2914460a4800a8148⟩,
⟨2624,0x1ba90a083f810007a038819c07c037,5,0x6eb22e42b6887a90fb⟩,
⟨1007,0x33a010007e83a01ca0be05e02dc140093,77,0x10ea050019981c3864e0d640a342008a4007380f6c5d80bf30b383550804861b1e522b1816d04c1233a365891c11cc0ecc39a4660069b07de3418682870920b034646740d1215d2307477e0f52209e1e8837387cc157238a451180151a4449b093712721a3e29d4149070213ee29445438d1c14ae2a44836905316c412c892f92611a4228440a406e4138c0bc86d18cf1⟩,
⟨1156,0x33a0100074039417c0bc05b82c0140093,78,0x6e189b61af231286238bdd17ce329416d8c36061e1d9c280051409081ddc7228ad61c2a459090f120f241447088cf07e323b847648ed11d820aa2aa46fd8bbf0d94346068d0d191df83d483d10ab90a5438a4511801524d849b89390d1f0e420fbc53a82920e0427dc5288a871a38295c548906d20a62d8892f926114221b9c37209c605e434843e60da319e2052069104b2⟩,
⟨2630,0x6ea44940fc03c81d80d003d,9,0xad606ae1ddc3bd856a0d640dcc3e60f52⟩,
⟨1007,0x19d008003a01ca0be05e02dc140093,55,0x3160692048323504614578048909820ba030d8500148c0b686600e620d36121039083ef19cc33a05748c1d1df83d483d106e70f98288c00a8d220e041b904e302f21b4633c451289f714a2295c5b1125f24c228440a40a75150e2a4483690531a3812c81490d21⟩,
⟨1007,0xce804001d00e505e02dc140093,56,0xebc1bac8b90ada15ac45788b205140fc6186c52307211552130438486ca1e06379c3fa03ef144a1c084fb8a7514a22a1c52b926e152249c88368d221a3e12c85b10d1c1a423bf07a9105314221e8837386e4138c0bc83e60da319e2497c9308e2914460a4800a8148⟩,
⟨1156,0x6eaf2ec0f007403941b00bc05c02c01520930350198090031,22,0x5440a921490292418782da17ce2ec4423927209a4286c68e0d2115d230745b107cc1b4633c4829904f⟩,
⟨1156,0x3757a6ccbb03c01d00e506c02f01700b0054824c10007f03e81e40ec06a034812007c031,20,0x17ce2ec416d8847061a49c83af0d1e0f1029105120a25145a12103e60da319e2414c8bc128a⟩,
⟨1202,0xcd103a01ca0d806482f01700b00548280126021,14,0x17102da07b62f9c5d886c915d230745b107cc1b4633c492f8e29⟩,
⟨1801,0xdd5eb1c1e00e504981e40d4069,6,0x5220a25145a134868f1053⟩,
⟨1156,0x1babcd103f81f80f007403941780b805802a414009304001e407c037,25,0x50009641210423926e24e41c244308964091e1cc055107770e0a459087d87e215ae2b6c94506e70f98368c678925f⟩,
⟨2637,0xd4d05e01d00e505e02e01600a9049824410007903b01a00ce019,6,0x5f38bb1108e25902060951⟩,
⟨2637,0x1ba9d4d67402800fe07e03a01ca0bc05c02c01520a004982000f207103380f806e020,24,0xebc1bac8b90ada15ac45788b20a4d07b6329416d830f0a28140037387cc24be49849370a46144a1c086d18cf1⟩,
⟨1202,0x37afba9da76c8b5359a207f03f01d00e505e02e01600a9050024c10007903880f806e021,21,0x97710b61ba83758847159412c855109640fc625448bc11640f98368c6788702144a27dc6908a11⟩,
⟨1007,0x67401d00e505e02dc140093,72,0x95a20c0153857604fe162410906420ebc25e433f86ea0dd64550899917222c645848af073714502a9856d0ad60964186c2988a4d0e42289438109f714ea294452a0227150e295c9370a9124e441b46910d1f09083d5c7ac07f507de288c5b10d1c1a423bf07a9105314221e8837386e4138c0bc83e60da319e2497c9308ab9029014a800a8292⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨1156,0xdd5e7401d00e505b8280126076,86,0x16d8cce05ce26d824f0dc3112e3da85d902010344130467d10091aa847b890f120f247047908e611ae238847048e005001c2a0da01ef8e4507b64a6c364926e108e49c843089640e121cc02478d181a3434646740d121df8413c3d106e70dc82718179125f157214a871480150efc3a8c79007f90ff01fcc2448dcc24c21f88269829220a61f3085d10c7219c43ec8b2128a15442b5c79a03ef1ea4368c6788148⟩,
⟨1156,0x6eaf3a00e807282dc140093,35,0x47308e00d541c2a391494d926e24e413483810aac09081f886740d121df81b904e302f21c5200547518f200ff01fcc3e604d31e680fbc7a90da319e20a480a41053⟩,
⟨21,0x33a00e807282dc140093,86,0xd834815ac43a4877038b02d4000c054839c06d00f6c65282db0d5418b418785140a00186c2608cfa2012355091c11cc235c1c848e007021c2a27dc7228a7514a24a6c1138a8714ae49b8548927220da348868f84840912134c3f987f81e4037307518f340efc0fbc1490e290c1000542950b621a320cec60e8ce81a2434706908efc1ea4414c508904f0f441b9c37209c605e41f306d18cf124be498455c8148⟩,
⟨27,0x1babce803941780b70540280126081,53,0xc9119d40f6c1b403450880300824484c119fa37584c90f2919f43c0c7978f3112dc431c56d8ad72514307482990500478154892f92610dc8271817907a20fce1fa00a4053d0f9834988d7919d1a2849306940ce620a4344871b00151df83d486d18cf1⟩,
⟨27,0xce803941780b70540280126081,68,0x19224a506010489098233f46eb0f2919f43c0c7978f3121702b683f590df21c207087d503ce14ea17701138a8724dc2a44939106d1a44347c00d924c233a46bc6930d281a2830746730d121a38348477e10530dce2ae451f90521c6c414000a823c0aa4497c93086e4138c0bc83d107e80fc8052029e868f1ea41f306d18cf1⟩,
⟨27,0x67401ca0b70540280126081,31,0x7080ea85dc044e4384423926e0fd649c86910d1f1f542b5c2698f3400361a3c3f38d210f983d4882986e4138c0bc86d18cf11572052051f8015⟩,
⟨658,0x4480fb07502fc16e093,9,0xeab182c3c0c68d0c1d1ea4368c6789246⟩,
⟨1007,0x19d00a003f41ca0bc05b82a0140093,44,0x19d6405c1ed84bd07be1228280069b19fa0a4824c84891bac3cbc7988ce820a61b9c3e61050047815480a4125f24c21b904e302f20f44006c8d7919d1a2849306940ce620a4344871b00151df83d486d18cf1⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<75 then (if page<37 then (if page<18 then (if page<9 then (if page<4 then (if page<2 then (if page<1 then 0x82010001f803e007a00f001d803a007200e001b8036006a00d00198032006200c0017802e005a00b0015802a005200a00138026004a009001180220042008000f801e003a007000d00190030005c00b0014002600480088010001e0038006800c001600280048008000e00180028004000600080008000 else 0x102020003f807e00fa01f003d807a00f201e003b807600ea01d0039807200e201c0037806e00da01b0035806a00d201a0033806600ca0190031806200c2018002f805e00ba017002d805a00b2016002b805600aa0150029805200a20140027804e009a0130025804a009201200238046008a01100218042) else (if page<3 then 0x182030005f80be017a02f005d80ba017202e005b80b6016a02d005980b2016202c005780ae015a02b005580aa015202a005380a6014a029005180a20142028004f809e013a027004d809a0132026004b8096012a0250049809201220240047808e011a0230045808a011202200438086010a02100418082 else 0x202040007f80fe01fa03f007d80fa01f203e007b80f601ea03d007980f201e203c007780ee01da03b007580ea01d203a007380e601ca039007180e201c2038006f80de01ba037006d80da01b2036006b80d601aa035006980d201a2034006780ce019a033006580ca0192032006380c6018a031006180c2)) else (if page<6 then (if page<5 then 0x282050009f813e027a04f009d813a027204e009b8136026a04d00998132026204c0097812e025a04b0095812a025204a00938126024a049009181220242048008f811e023a047008d811a0232046008b8116022a0450089811202220440087810e021a0430085810a021204200838106020a04100818102 else 0x30005fc0bf017d02f805ec0bd017902f005dc0bb0cf802ea05d01d2817302e405c40b8016f02dc05b40b6016b02d405a40b4016702cc05940b2016302c405840b0015f02bc05740ae015b02b405640ac015702ac05540aa015302a405440a8014f029c05340a6014b029405240a38146028a05100a18142) else (if page<7 then 0x37c06f40de01bb037406e40dc01b7036c06d40da01b3036406c40d781ae035a075894a01ac035606a80d481a8034e06980d281a4034606880d081a0033e06780ce819c033606680cc8198032e06580ca8194032606480c88190031e06380c6818c031606280c481882530061c0c301850308060c0c10181 else (if page<8 then 0x3fe07f80fe81fc03f607e80fc81f703ec07d40fa01f303e407c40f801ef03dc07b40f601eb03d407a40f401e703cc07940f201e303c407840f001df03bc07740ee01db03b407640ec01d7079c07540ea01d303a407440e801cf039c07340e601cb039407240e401c7038c07140e201c3038407040e001bf else 0x47008dc11b0235046808cc1190231046008bc117022d045808ac11502290450089c11302250448088c11102210440087c10f021d0438086c10d02190430085c10b02150428084c10902110420083c107020d0418082c10502090410081c10306c509da08141e10204252a080c642850f040407e01008200)))) else (if page<13 then (if page<11 then (if page<10 then 0x4f209e013b827604ea09d0139827204e209c0137826e04da09b0135826a04d209a0133826604ca0990131826204c2098012f825e04ba097012d825a04b2096012b825604aa0950129825204a20940127824e049a0930125824a049209201238246048a091012182420482090011f823e047a08ec11d0239 else 0x5760ae815c82b8056e0ad815a82b405660ac815882b0055e0ab815682ac05560aa815482a8054e0a9815282a405460a8815082a0053e0a7814e829b05340a6414c0297052c0a5414a029305220a40147828e051a0a30145828a05120a201438286050a0a10141828205020a0013f827e04fa09f013d827a) else (if page<12 then 0x5f40be417c02f705ec0bd417a02f309780bc417802ef05dc0bb417602eb05d40ba417402e705cc0b9417202e305c40b8417002df05bc0f0c16e02db05b40b6416c02d705ac0b5416a02d305a40b4416802cf059c0b3416602cb05940b2416402c7058c0b1416202c305840b0416002bf057c0af494b02bc else 0x6740ce419c0337066c0cd419a033306640cc4198032f065c0cb4196032b06540ca41940327064c0c94192032306440c84190031f063c0c7418e031b06340c6418c0317062c0c5418a031306240c44188030f061c0c34186030b06140c241840307060c0c14182030306040c0418002ff05fc0bf417e02fb)) else (if page<15 then (if page<14 then 0x6f40de41bc037706ec0dd41ba037306e40dc41b8036f06dc0db41b6036b06d40da41b4036706cc0d941b2036306c40d841b0035f06bc0d741ae035b06b40d641ac035706ac0d541aa035306a40d441a8034f069c0d341a6034b06940d241a40347068c0d141a2034306840d041a0033f067c0cf419e033b else 0x7740ee41dc03b7076c0ed41da03b307640ec41d803af075c0eb41d603ab07540ea41d403a7074c1a741d203a307440e841d0039f073c0e741ce039b07340e641cc0397072c0e541ca039307240e441c8038f071c0e341c6038b07140e241c40387070c0e141c2038307040e041c0037f06fc0df41be037b) else (if page<16 then 0x7fe0ff81fe83fc07f60fe894903f907f00fdc1fb03f507e80fcc1f903f107e00fb81f683ea07d20fa01f383e607ca0f901f183e207c20f801ef83de07ba1c281ee03db07b40f641ec03d707ac0f541ea03d307a40f441e803cf079a0f301e583ca07920f201e383c607880f041e003bf077c0ef41de03bb else (if page<17 then 0x87e10f821e843c087610e821c8438086e10d821a8434086610c82188430085e10b8216842c085610a82148428084e10982128424084610882108420083e107820e841c0836106820c8418082e105820a8414082610482088410081e1038206840c081610282048408080e10182028404080610082008400 else 0x8fc11f423e047b08f411e423c047708ec11d423a047308e411c4238046f08dc11b4236046b19e411a8234846808ce1198232846408c61188230846008be117822e845c08b6116822c845808ae115822a845408a611482288450089e1138226844c089611282248448088e11182228444088611082208440))))) else (if page<27 then (if page<22 then (if page<20 then (if page<19 then 0x97a13c027404bb097412e425c04b7096c12d425a04b3096212c025784ae095a4a3025604ab095412a425404a7094c129425204a309441284250049f093c127424e049b0934126424c04f2092e125824a84940926124824884900e70123824686c80918122c24504890910121c242848309041204240047f else 0xa04140428004ff253213f427e04fb09f413e427c04f709ec13d427a04f3252213c427784ee09d813ac27504e709cc139427204e309c4138427004df09bc137426e129009b6136826c84d809ae135426a093009d2134426804cf099a132c26504c90c36132026384c6098a131026184c20982130025f84be) else (if page<21 then 0xa88150c2a105410a8014fc29f053d0a7814ec29d05390a7014dc29b05350a6814cc29905310a6014bc297052d0a5814ac29485280a4e149829285240a46148829085200a3e147828e851c0a36146828c85180a2e145828a85140a26144828885100a1c1434286050b0a14142428385060a1014142820503 else 0xb0a16102c185820b0216002bf857e0afa15f02bd857a0af215e02bb85760aea15d02b905710ae015bc2b7056d0ad815ac2b505690ad0159c2b305650ac8158c2b105610ac0157c2af055d0ab8156c2ad05590ab0155c2ab05550aa8154c2a885500a9e153826b054d0a98152c2a505490a90151c2a30545)) else (if page<24 then (if page<23 then 0xb8a17102e185c20b8217002df85be0b7a16f02dd85ba0b7216e02db85b60b6a16d02d985b20b6216c02d785ae0b5a16b02d585aa0b5216a02d385a60b4a16902d185a20b4216802cf859e0b3a16702cd859a0b3216602cb85960b2a16502c985920b2216402c7858e0b1a16302c5858a0b1216202c38586 else 0xc04180430005ff0bfc17f42fe05fb0bf417e42fc05f70bec17d42fa05f30be417c42f805ef0bdc17b42f605eb0bd417a42f405e703601f4c2f305e50bc8178c2b985e20bc217802ef85de0bba17702ed85da0bb217602eb85d60baa17502e985d20ba217402e785ce0b9a17302e585ca0b9217202e385c6) else (if page<25 then 0xc86190832086400c7e18f831e863c0c7618e831c86380c6e18d831a86340c6618c831886300c5e18b8316862c0c5618a831486280c4e189831286240c46188831086200c3e187830e861c0c34186430c06170c2c185430a06130c241844308060f0c1c1834306060b0c14182430406070c0c18143020603 else (if page<26 then 0xd061a0834086800cfe19f833e867c0cf619e833c86780cee19d833a86740ce619c833886700cde19b8336866c0cd619a833486680cce199833286640cc6198833086600cbe197832e865c0cb6196832c86580cae195832a86540ca6194832886500c9e1938326864c0c96192832486480c8e19183228644 else 0xd881b0c36106c10d801afc35f06bd0d781aec35d06b90d701adc35b06b50d681acc35906b10d601abc35706ad0d581aac35506a90d501a9c35306a50d481a8c35106a10d401a7c34f069c0d361a6834c86980d2e1a5834a86940d261a4834886900d1e1a38346868c0d161a2834486880d0e1a183428684)))) else (if page<32 then (if page<29 then (if page<28 then 0xe0a1c1038187020e021c0037f86fe0dfa1bf037d86fa0df21be037b86f60dea1bd037986f20de21bc037786ee0dda1bb011e0a400dd61ba816e86e90dd01b9c37306e50dc81b8c37106e10dc01b7c36f06dd0db81b6c36d06d90db01b5c36b06d50da81b4c36906d10da01b3c36706cd0d980fb036586c7 else 0xe8e1d183a287440e861d083a087400e7e1cf839e873c0e761ce839c848f0e6e1cd439a07320e621cc0397872e0e5a1cb0395872a0e521ca039387260e4a1c9039187220e421c8038f871e0e3a1c7038d871a0e321c6038b87160e2a1c5038987120e221c40387870e0e1a1c3038586ca09981c203838706) else (if page<30 then 0xf0c1e143c207830f041e043c0077f0efc1df43be077b0ef420a452307790ef01ddc3bb07750ee81dcc3b907710ee01dbc3b7076d0ed81dac3b507690ed01d9c3b307650ec81d883b087600ebe1d783ae875c0eb61d683ac87580eae1d583aa87540ea61d483a887500e9e1d383a6874c0e961d283a48748 else (if page<31 then 0xf8a1f103e187c20f821f003df87be0f7a1ef03dd87ba0f721ee03db87b60f6a1ed03d987b20f621ec03d787ae0f5a1eb03d587aa0f521ea03d387a60f4a1e903d187a20f421e803cf879e0f3a1e703cd879a0f321e603cb87960f2a1e503c987920f221e403c7878e0f1a1e303c5878a0f121e203c389d5 else 0x100c201440208031004200440007ff0ffc1ff43fe07fb0ff41fe43fc07f70fec1fd43fa07f30fe41fc43f807ef0fdc1fb43f607eb0fd41fa43f407e70fcc1f943f207e30fc41f843f007df0fbc1f743ee07db0fb41f643ec07d70fac1f543ea07d20fa21f403e787ce0f9a1f303e587ca0f921f203e387c6))) else (if page<34 then (if page<33 then 0x108e21184228844108621084208840107e20f841e883c107620e841c8838106e20d841a8834106620c84188830105e20b8416882c105620a84140827104c2094412082310442084410081f103c207440e081b1034206440c0817102c205440a081310242044408080f101c2034406080b101420244040807 else 0x1110221c44308851108220c4410881110021fc43f087d10f821ec43d087910f021dc43b087510e821cc439087110e021bc437086d10d821ac435086910d0219c433086510c8218c430886010be217842e885c10b6216842c885810ae215842a885410a621484288850109e2138426884c109621284248848) else (if page<35 then 0x1190231c46308c51188230c46108c1118022fc45f08bd117822ec45d08b9117022dc45b08b5116822cc45908b1116022bc45708ad115822ac45508a91150229c45308a51148228c45108a11140227c44f089d1138226c44d08991130225c44b08951128224c44908911120223c447088d1118222c4450889 else (if page<36 then 0x1210241c48309051208240c4810901120023fc47f08fd11f823ec47d08f911f023dc47b08f511e823cc47908f111e023bc47708ed11d823ac47508e911d0239c47308e511c8238c47108e111c0237c46f08dd11b8236c46d08d911b0235c46b08d511a8234c46908d111a0233c46708cd1198232c46508c9 else 0x129225204a38946128a25104a189421282250049f893e127a24f049d893a127224e049b8936126a24d04998932126224bc497092d125824ac49509291250249c49309251248248c49109211240247c48f091d1238246c48d09191230245c48b09151228244c48909111220243c487090d1218242c4850909)))))) else (if page<56 then (if page<46 then (if page<41 then (if page<39 then (if page<38 then 0x1310261c4c309851308260c4c10981130025fc4bf097d12f825ec4bd097912f025dc4bb097512e825cc4b9097112e025bc4b7096d12d825ac4b5096912d0259c4b3096512c8258c4b1096112c0257c4af095d12b8256c1e2895a12b225604ab895612aa25504a9895212a225404a7894e129a25304a5894a else 0x139227204e309c51388270c4e109c1138026fc4df09bd137826ec4dd09b9137026dc4db09b5136826cc4d909b1136026bc4d709ad135826ac4d509a91350269c4d309a51348268c4d109a11340267c4cf099d1338266c4cd09991330265c4cb09951328264c4c909911320263c4c7098d1318262c4c50989) else (if page<40 then 0x141428245040a07140c28145020a031404280414e0a0013fe27f84fe09fb13f427e436309f813ee27d44fa09f313e427c44f809ef13dc27b44f609eb13d427a44f409e713cc27944f209e313c427844f009df13bc27744ee09db13b427644ec09d713ac0bc84ea09d313a427444e809cf139c27304e589ca else 0x149427d85248a48148e29145220a431484290451f8a3e147a28f051d8a3a147228e051b8a36146a1c2451a0a33146428c45180a2f145c28b45160a2b145228a05138486144c28945120a221442288050f84fe143c287450e0a1b1432286050b8a1609a4285450a0a13142428445080a0f141c28345060a0b)) else (if page<43 then (if page<42 then 0x15122a205438a86150a2a105418a8215022a0053f8a7e14fa29f053d8a7a14f229e053b8a7614ea29d05398a7214e229c05378a6e14da29b05358a6a14d229a05338a6614ca29905318a6214c2298052f8a5e14ba297052d8a5a14b2296052b8a5614aa29505298a5214a2294052783eb149c21885260a4b else 0x158c2b145620ac315842b045600abf157c2af455e0abb15742ae42698ab814462adc55b0ab515682acc5590ab115602abc5570148155a2ab05558aaa15522aa05538aa6154a2a905518aa215422a8054f8a9e153a2a7054d8a9a15322a6054b8a96152a2a505498a9215222a405478a8e151a2a305458a8a) else (if page<44 then 0x160a2c105818b0216022c0057f8afe15fa2bf057d8afa15f22be057b8af615ea2bd05798af215e22bc05778aee15da2bb05758aea15d22ba05738ae615ca2b905718ae215c22b8056f8ade00362b7456e0adb15b42b6456c0ad715ac2b5456a0ad315a42b445680acf159c2b345660acb15942b245640ac7 else (if page<45 then 0x168a2d105a18b4216822d0059f8b3e167a2cf059d8b3a16722ce059b8b36166a2cd05998b3216622cc05978b2e165a2cb05958b2a16522ca05938b26164a2c905918b2216422c8058f8b1e163a2c7058d8b1a16322c6058b8b16162a2c505898b1216222c405878b0e161a2c305858b0a16122c205838b06 else 0x170a2e105c18b8217022e005bf8b7e16fa2df05bd8b7a16f22de05bb8b7616ea2dd05b98b7216e22dc05b78b6e16da2db05b58b6a16d22da05b38b6616ca2d905b18b6216c22d805af8b5e16ba2d705ad8b5a16b22d605ab8b5616aa2d505a98b5216a22d405a78b4e169a2d305a58b4a16922d205a38b46)))) else (if page<51 then (if page<48 then (if page<47 then 0x178a2f105e18bc217822f005df8bbe177a2ef05dd8bba17722ee05db8bb6176a2ed05d98bb217622ec09470baf175c2eb45d58baa17522ea05d38ba6174a2e905d18ba217422e805cf8b9e173a2e705cd8b9a17322e605cb8b96172a2e505c98b9217222e405c78b8e171a2e305c58b8a17122e205c38b86 else 0x180a30106018c02180230005ff8bfe17fa2ff05fd8bfa17f22fe05fb8bf617ea2fd05f98bf217e22fc05f78bee17da2fb05f58bea17d22fa05f38be617ca2f905f18be217c22f805ef8bde17ba2f705ed8bda17b22f605eb8bd617aa2f505e98bd217a22f405e78bce179a2f305e58bca17922f205e38bc6) else (if page<49 then 0x188a31106218c421882310061f8c3e187a30f061d8c3a187230e061b8c36186a30d06198c32186230c06178c2e185a30b06158c2a185230a06138c26184a30906118c221842308060f8c1e183a307060d8c1a1832306060b8c16182a30506098c12182230406078c0e181a30306058c0a181230206038c06 else (if page<50 then 0x190c32106418c821902320063f8c7e18fa31f063d8c7a18f231e063b8c7618ea31d06398c7218e231c06378c6e18da31b06358c6a18d231a06338c6618ca31906318c6218c2318062f8c5e18ba317062d8c5a18b2316062b8c5618aa31506298c5218a231406278c4e189a31306258c4a189231206238c46 else 0x198a33106618cc21982330065f8cbe197a32f065d8cba197232e065b8cb6196a32d06598cb2196232c06578cae195a32b06558caa195232a067f0ca7194c32946520ca3194432846500c9f193c327464e0c9b1934326464c0c97192c325464a0c93192432446480c8f191c32346460c8b191432246440c87))) else (if page<53 then (if page<52 then 0x1a0c341451500151a0634082a903ef19fe33f467e0cfa099c33e44e38cf7139a33d86798cf119e033bc677073319da33b06758cea0d9233a06738ce619ca33906718ce219c2338066f8cde19ba337066d8cda19b2336066b8cd619aa33506698cd219a233406678cce199a33306658cca199233206638cc6 else 0x1a8635086a08d401a7e34f869e8d3c1a7634e869c8d381a6e34d869a8d341a6634c86988d301a5e34b86968d2c1a5634a86948d281a4e34986928d241a4634886908d201a3e347868e8d1c1a36346868c8d181a2e345868a8d141a260a4839b0d12251634446880d0f1a1c34346860d0b1a1434246840d07) else (if page<54 then 0x1b0636086c08d801afe35f86be8d7c1af635e86bc8d781aee35d86ba8d741ae635c86b88d701ade35b86b68d6c1ad635a86b48d681ace35986b28d641ac635886b08d601abe35786ae8d5c1ab635686ac8d581aae35586aa8d541aa635486a88d501a9e35386a68d4c1a9635286a48d481a8e35186a28d44 else (if page<55 then 0x1b8637086e08dc013fa36f86de8dbc1b7636e86dc8db81b6e36d86da8db41b6636c86d88db01b5e36b86d68dac1b5636a86d48da81b4e36986d28da41b4636886d08da01b3e36786ce8d9c1b3636686cc8d981b2e36586ca8d941b2636486c88d901b1e36386c68d8c1b1636286c48d881b0e36186c28d84 else 0x1c0638087008e001bfe37f86fe8dfc1bf637e86fc8df81bee37d86fa8df41be637c86f88df01bde37b86f68dec1bd637a86f48de81bce37986f28de41bc637886f08de01bbe37786ee8ddc1bb637686ec8dd81bae37586ea8dd41ba637486e88dd01b9e37386e68dcc1b9637286e48dc81b8e37186e28dc4))))) else (if page<65 then (if page<60 then (if page<58 then (if page<57 then 0x1c8439047200e3f1c7c38f471e0e3b1c7438e471c0e371c6c38d471a0e331c6438c47180e2f1c5c38b47160e2b1c5438a47140e271c4c38947120e231c4438847100e1f1c3c387470e0e1b1c34386470c0e171c2c4a6870a8e141c2638487088e101c1e38387068e0c1c1638287048e081c0e38187028e04 else 0x1d043a047400e7f1cfc39f473e0e7b1cf439e473c0e771cec39d473a0e731ce439c47380e6f1cdc39b47360e6b1cd439a47340e671ccc39947320e631cc439847300e5f1cbc397472e0e5b1cb4396472c0e571cac395472a0e531ca439447280e4f1c9c39347260e4b1c9439247240e471c8c39147220e43) else (if page<59 then 0x1d823b0075f8ebe1d7a3af075d8eba1d723ae075b8eb61d6a3ad07598eb21d623ac07578eae1d5a3ab07558eaa1d523aa07538ea61d4a3a907518ea21d423a8074f8e9e1d3a3a7074d8e9a1d323a6074b8e961d2a3a507498e921d224a6c7480e8f1d1c3a347460e8b1d143a247440e871d0c3a147420e83 else 0x1e023c0077f8efe1dfa3bf077d8efa1df23be077b8ef61dea3bd07798ef21de23bc07778eee1dda3bb07758eea1dd23ba07738ee61dca3b907718ee21dc23b8076f8ede1dba3b7076d8eda1db23b6076b8ed61daa3b507698ed21da23b407678ece1d9a3b307658eca1d923b207638ec61d8a3b107618ec2)) else (if page<62 then (if page<61 then 0x1e823d0079f8f3e1e7a3cf079d8f3a1e723ce079b8f361e6a3cd07998f321e623cc07978f2e1e5a3cb07958f2a1e523ca07938f261e4a3c907918f221e423c8078f8f1e1e3a3c7078d8f1a1e323c6078b8f161e2a3c507898f121e223c407878f0e1e1a3c307858f0a1e123c207838f061e0a3c107818f02 else 0x1f023e007bf8f7e1efa3df07bd8f7a1ef23de07bb8f761eea3dd07b98f721ee23dc07b78f6e1eda3db07b58f6a1ed23da07b38f661eca3d907b18f621ec23d807af8f5e1eba3d707ad8f5a1eb23d607ab8f561eaa3d507a98f521ea23d407a78f4e1e9a3d307a58f4a1e923d207a38f461e8a3d107a18f42) else (if page<63 then 0x1f823f007df8fbe1f7a3ef07dd8fba1f723ee07db8fb61f6a3ed03b18fb31f623ec07d78fae1f5a3eb07d58faa1f523ea07d38fa61f4a3e907d18fa21f423e807cf8f9e1f3a3e707cd8f9a1f323e607cb8f961f2a3e507c98f921f223e407c78f8e1f1a3e307c58f8a1f123e207c38f861f0a3e107c18f82 else (if page<64 then 0x200240007ff8ffe1ffa3ff07fd8ffa1ff23fe07fb8ff61fea3fd07f98ff21fe23fc07f78fee1fda3fb07f58fea1fd23fa07f38fe61fca3f907f18fe21fc23f807ef8fde1fba3f707ed8fda1fb23f607eb8fd61faa3f507e98fd21fa23f407e78fce1f9a3f307e58fca1f923f207e38fc61f8a3f107e18fc2 else 0x2082410081f903e207a40f081d903a207240e081b9036206a40d08199032206240c0817902e205a40b0815902a205240a08139026204a409081190222042408080f901e203a407080d901a2032406080b9016202a4050809901220224040807900e201a4030805900a201240208039006200a40108019002)))) else (if page<70 then (if page<67 then (if page<66 then 0x2102420083f907e20fa41f083d907a20f241e083b907620ea41d0839907220e241c0837906e20da41b0835906a20d241a0833906620ca4190831906220c2418082f905e20ba417082d905a20b2416082b905620aa4150829905220a24140827904e14344134826104a209241208239046208a41108219042 else 0x2182430085f90be217a42f085d90ba217242e085b90b6216a42d085990b2216242c085790ae215a42b085590aa215242a085390a6214a429085190a22142428084f909e213a427084d909a2132426084b9096212a4250849909221224240847908e211a4230845908a211242208439086210a42108419082) else (if page<68 then 0x2202440087f90fe21fa43f087d90fa21f243e087b90f621ea43d087990f221e243c087790ee21da43b087590ea21d243a087390e621ca439087190e221c2438086f90de21ba437086d90da21b2436086b90d621aa435086990d221a2434086790ce219a433086590ca2192432086390c6218a431086190c2 else (if page<69 then 0x2282450089f913e227a44f089d913a227244e089b9136226a44d08999132226244c0897912e225a44b0895912a225244a08939126224a449089191222242448088f911e223a447088d911a2232446088b9116222a4450889911222224440887910e221a4430885910a221244208839106220a44108819102 else 0x230246008bf917e22fa45f08bd917a22f245e08bb917622ea45d08b9917222e245c08b7916e22da45b08b5916a22d245a08b3916622ca45908b1916222c245808af915e22ba45708ad915a22b245608ab915622aa45508a9915222a245408a7914e229a45308a5914a229245208a39146228a45108a19142))) else (if page<72 then (if page<71 then 0x238247008df91be237a46f08dd91ba237246e08db91b6236a46d08d991b2236246c08d791ae235a46b08d591aa235246a08d391a6234a46908d191a2234246808cf919e233a46708cd919a233246608cb9196232a46508c99192232246408c7918e231a46308c5918a231246208c39186230a46108c19182 else 0x240248008ff91fe23fa47f08fd91fa23f247e08fb91f623ea47d08f991f223e247c08f791ee23da47b08f591ea23d247a08f391e623ca47908f191e223c247808ef91de23ba47708ed91da23b247608eb91d623aa47508e991d223a247408e791ce239a47308e591ca239247208e391c6238a47108e191c2) else (if page<73 then 0x2482490091f923e247a48f091d923a247248e091b9236246a48d09199232246248c0917922e245a48b0915922a245248a09139226244a489091192222442488090f921e243a487090d921a2432486090b9216242a4850909921224224840907920e241a4830905920a241248209039206240a48109019202 else (if page<74 then 0x25064a08940928024fe49f893e127b24f449e493c127724ec49d493a127324e449c4938126f24dc49b4936126b24d449a4933926624ca4990931926224c2498092f925e24ba497092d925a24b2496092b925624aa4950929925224a24940927924e249a4930925924a249249209239246248a49109219242 else 0x4a289449288250e4a189429284))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank10208) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank10208]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank10208]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank10208]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank10208]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank10208]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank10208]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank10208]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank10208]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank10208]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank10208]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank10208]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank10208]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank10208]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank10208]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank10208]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank10208]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank10208]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank10208]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank10208]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank10208]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank10208]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank10208]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank10208]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank10208]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank10208]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank10208]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank10208]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank10208]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank10208]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank10208]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank10208]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank10208]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank10208]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank10208]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank10208]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank10208]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank10208]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank10208]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank10208]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank10208]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank10208]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank10208]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank10208]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank10208]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank10208]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank10208]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank10208]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank10208]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank10208]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank10208]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank10208]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank10208]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank10208]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank10208]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank10208]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank10208]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank10208]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank10208]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank10208]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank10208]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank10208]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank10208]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank10208]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank10208]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank10208]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank10208]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank10208]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank10208]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank10208]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank10208]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank10208]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank10208]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank10208]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank10208]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 7, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank10208]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<4743) : wantedMask i=outRhs i := by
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
theorem exactCore (f : Nat → Bool) (h : ∀ j<4747, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank9668) j)) : ∀ i<4743, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  exact U25CarryPilot.exactCore
