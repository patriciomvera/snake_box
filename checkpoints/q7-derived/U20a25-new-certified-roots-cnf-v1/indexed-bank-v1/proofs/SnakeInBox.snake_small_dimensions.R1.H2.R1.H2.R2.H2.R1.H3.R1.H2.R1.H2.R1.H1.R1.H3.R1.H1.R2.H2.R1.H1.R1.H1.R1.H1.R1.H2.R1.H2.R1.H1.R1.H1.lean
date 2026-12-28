import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
    let pair : Nat × Nat := if page<75 then (if page<37 then (if page<18 then (if page<9 then (if page<4 then (if page<2 then (if page<1 then (0x19d0c340c030d03090c090201a708020e02080737080301a005020a0e020a0512250a0b0230e001fc4f20510f0729080332dc01c0160a10010e070301af220705020a020110090403c520070c04031b02a201994020010f040b090332dc01cf02051a01040a080301872d02a52d32a8045c35080418031d07040501c501e0030d0c0c1804030903090c0203cd0818080808040808020425040c030306070236ee043503091806032f8d02b449082f29081014090303bc08111404070d070301af260a0c1a05042d33cf01800608140d2508053793010603d5010603d1010603cd010603c9010603c5010603c02010030436ff1424070508060332dc507f070a10010608090401c4110c0c030d0c070503120b050b0305040309010205020031be018602010183010101e0100807040201f008040341050104b43284380c0228060103ad010503a9010503a038040321050131cc201805057a0414080103c5010503b038040311050101952b3906180d060101c020100f040201c0201c0309050136b84402210705011001d70a0e10080706080101c020100807050231e847300f01050601338c04852010080604070130fa105720600a0e09070f03030c0132c2010204c501020185010236e33c0b091e050215010233dc0201800a040232ec01030189010334c45a2656040378010408010331e801800604040201c02018070302040700,517) else (0x33b10280240304338d03d831070319010408090271018007071206060201d7280305040201a708020707020f37010c0a0101c020100304019f2127090f0309070133e5040801c8040238010220010333b1040c04080601290f0a3f1b200d021801023001031010020204872f8503ef04033c0c070208010233e5091728030185060333e50642030e7706033c01031c01030c010333d21c030c0d1c01840b04080a0133982c400c04030c3d080203db2fb103a310542018070234af01f807033d045108080204b5328a431d14040f0703260a0905031506040c0807031203050708010601012f853f02fc260918191016050a01061ad20202061ad102023c01022ed903b3086704032f31dd019f41100f03650803202002021c0102300103101002020c0102380103180103080802020404020132d2018060070c054807022d33d901e003071b028301ce12100107074109023192740c2f18192807022d5b2d32d357200937390f20210c0201af143c031e050232860408340417210703318a018040201818060230dd59304f050408030d02160b02713402082603070208070c0b032eab028b30027e4f090810090414090818040315070204872f8503d61d033c06032d33fb01b7301805042d33fb01b33d080710070304a80f07090705032d34887136082e020208070c04110d0201872d5b2d328b01c818100f0306300f350e0335db7c032404281907032f339177330214300f0a1f1f11010e150c03051200,545)) else (if page<3 then (0x1e535910917040720401f07020b0c0901170304140d012f9002f8041f14240f1a130901318a01801f22162209070201c00f111f0311060101b11ac6020201b31ac50202328804018303024001023001020801020410020133cd0411076e08100202420a0236da180206039b142904061e06026e2f8502af01c01b020305080404b531eb1f241c1c04011709036e2f853f01f0019b152b02030513040c0d0236da21040335050401bb14111c040432a55940241b05041803090a0233845020470917091f080332f004af0807090705070230b50395330203040120030902328a5a03030117010207090301db100e01020304020f09010e01012f30871b028301804e121001460a0201e00b0c080339060201e001100a0438060233d43003040c1406032d01f92fd601b0301c0606780b300b0231b8372020690126070201c027020431c61b213807180818080302ea6018072612060302a301af1237040401c130070718050201f00807030401f009060315050236e605300f0913060201c3041910040360019007080c0431010f0f0a02318a7b085d01180603318a01806001170504349e085c1804020420080532dc01af180f0a10010e080232d05c643e0d050233af01fc0d375b20060401c01b24030337241b0a0e0c0603348601893a031a1c03070301e11b01020c050204b52ebc1c03a90188050335aa08385030050401c01728030332c202e901bd0226050302a72801980f040602a728019f08300523070302eb308503bf6721070603318a01e1020501c021180304318a01e1170106050301e535b12404080c050700,590) else (0x1b02834e018909100f03023f0a0132b20608380801020c080231b87710390f083c070132d458062208381e35080132a420018040010f0f050c090231ef4041250333060136da0c09032409062d080101f730cf01801031372b070132f003a641071424060301b7091f030414040b0d0818060232f003e7071818110f070201c11e11010e0502338d03ca0f09010e29072409012d33f901df11010e060301af1138030430fc0190084f11050430fc01900858040501c03008070321060101b11ab6020201b31ab502024001022001020801020420020133e5040874182506020c03840802050602151e131f0b013191792618110504318a0180400f082106022d01f931866f1c042c251c090231850185241802021c0401170a0230a102bb01802f1819101b0801318a0180410e08220602318a0180370a1f18011a080133d161163804022d32cf018060170b2d0702318a0180410e082418070102e81f0243061203031509013001cf12120c30060201e0130c032d0502160a08781f28060232d45806620f0f21070202eb33ab0a43330a0509080301c137020407091711040433f93006087801073208090436a05f20010707060332c401e7070308050401f1070106040301c126140304713e03231601041008025729040f05030d070202d001072d02a5318a01cf08210603019f301118040301e302a42f8502d8019220090117090336de2419040612060333ac303817070d0d070302ff30f9310197380906030a430a290a0702050306070b0204b532ae380505120106080204872f8503ea0c38050336f60c1424040302d2318a2501aa0821030414050a00,603))) else (if page<6 then (if page<5 then (0xe010238010318010308080202060202012f33fb42027c3008072109021001e0010707090711080236d1010703930107038b01070387010702ff40201008060107080002eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f008060141050101c0300807040201c0300e030301c038020401f008060121050131f5150f111509016918090132ac2a56402a15090810090a0201bb25020401c0201807040201c0201e030301c038020401e018060111050130030606150c060101c020100f040201c0201e030301c030020401e0100e01090501042c040802051d070202b1396c0a410203100a040a0101c02010080703060101b2101707110c0202030c0a0230b630024e304f050408100212040d0202ea6c0a4102030407050a0202060d00018701e132f6106c0c0b61080101b3018733bd145324500701018933a31812025a180408490a0136de080c184805012d30b51b01ff0180520e0b0512450b0136da0c0c030336e30305071c4406011b02834e01890910030c080301e0100807040301d709100b04034107011010020218010308040c04090503080802021c01030c0103040440030136e308040321050203a4180403113f050700,479) else (0x1b828100f3a0701670804019f28082104042d31fd018e11411e010925410a0501c02010030432ac30507f050202090f0f0a0301cf1210030401c10629010e05060201c0201f030401c030020501e0100f0302040601318a0180053b20011716080235ed572c290707070a15090201952b013707100603318a01853b1920060f07020186210803032607070710030c0c020a764019120f050a050202080c0010100202180802021e01030e0103060240030136ef100807110806032c32c56801fe060c0186012f01050207220e0120010230100202380103080802023e01030e0103060220030102b201c0030c111f060201807807050905032d33ed0e01ea060105020710120b0130010220200202100102380103180802023e01031e0103060210030132f103f00e300107071308025d33af380180061111180709030601da030318010204030f0a0101c02018030401e0010e0907050d07010c0101082f01802908100106080331e6094e3222220408080201e001170705030a0701380102180102300103101002020801023e01031e01030e020803010401013e0102202002021e0102300103101002070400,430)) else (if page<7 then (0x1b1102f03042f050309101709070435ad7e12070920060f08030e724f2906010509080301c02711030401c001060f03020430050534a83501aa11040501c126020601a708062309080705080201c0300f030401c038020501f0080703021c0601318a7b083d20180602192603020408060502eb33b5373f0a050632db01913f030707070504180a01328a183f030707110703318a018060011701021508015001a807120f0f110f10090232f004aa0508070907070232d401853b38040402b301c020180106060201b534c14e32420204070235f60180202103030111080101c0201807030e060101c11e1907140d060131b80180370c1d240602318a01804020180c06022ed802b201803828190603318a0180570901180603318a0180600117010b07022f33a5353248050331b841401046050401b718082804031e625f1906010519080310570a0f40270a0e050b0a0334a9780a021c172107042d33af01bb25040501c02018030436d6084108070506052f12063803020407080301b70a3803044601ed01a6112919060401b70a370106050301d90719040205060201c0201f030401c038020501e01807030401d7091b0403020c0701018a45181e04011307060945181903020401070c040705020a0f0101e0011806053306022d31d301b81f09100f3a0701670b036001970809073106056001900f091f19010f0f090202d030e61f1010416010030c090b0101e019040205050707010a290609060516070201c02010030401c00f18090f030607012f8502b301804020240705080130e6018040201014060233b62f0208018e08111f0504080b00,601) else (if page<8 then (0x18010308084003012001035919fa02045b19f91e030308023e030120043c0301048220020238082003011e1ab802031e1ab7020340010308021e03010804020202021c0301103002022020020204a2010320100202380103180810030140010308020e03014004020202020c0301083802022020020204a2010320180202300103101002023001031008080301400103200103211ab20204231ab11e02060501400103200402020202040301308a01e0180d6a05034a201f03022e30ce019005035116031c09026a100f03024a38020301853b3f08070109070061480c0305071d1807420f0f410d0101e0100807033e060101e01002050180610f0807050301e010090605050201e0100f030401e018020501f0080703023c060132d32603486739060102e931c3113f782806013d582b38040301af1435030335ed571a111028060302a301c0012f0805033e572b310707060202339f38018a2e0b0421080101c0300807031e0601329702a804020197201c080800,374) else (0x2d358d5b045c0505019f1c41030401c11a21030401c020020501c11f1c03040302fb5e021a020109070201c0201f030401fc0303060402048731e304253741080408090101cf1c02181c050501eb021804140403070402ae01aa1c0218021a02010902060c0102ae01817e03043a03d4020802b101dd021a0201090305090101c020100f040301e00709070803020c080034e10101019d33c602017132c30c01a3040133b40c0201a1040102a531b70202038b018702010180010160010140010130010124010122010133c601801d030110010108010101c020100f060501040101020b020001f00e01410401048732b805220907090f112e0a0103211904030c24070103af010503aa010503a7010503a20105039f0105039b0105300c022220300c022209013e5722091f1207071f090104b5328a052209100f11180902318a4f36020831210703318a0180053218120603318a0180053b0f110117160901318a0180053b0f2a15070131a237400e1a184314080136c41d0f29070707070301952c28120410060232f003d463030536c42b380709070602029034b4322302010306090903040f0d01318a0180053b0f11180c0a090135ed572c3007070a0e0802318a0180053b380c03070801318a770e5c0e0a0f060a0900339a0711032d1015018a080101800101101040090400,496))))) else (if page<13 then (if page<11 then (if page<10 then (0x1c03e020501e01e01050408060101c00f140d030c060230b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e030120083803014001021001020420020102a432a302020818020110300202201002023c0410030132880a02065d0c06070240010320010304020e0301400802020206080301043c020220200202201c020230010310100202300103100c04030101c020100c0305014001032001031002020d0400018060100c03033e07012d32cf0180610f18060233d1611b0c0402027e6010020d0603018060100c03050301fe01eb060b01020907022d32cf7b083825220703018060100f04040180601c030502b301f0020601807002065101801f030601e0100c03030638070130e3039d2b070a020a0702038c0c35030536eb010603ad010603a8010603a5010603a00106039d01060398300c030918060133af02a0071504403b0908030904140d0101c0201c03030e0601048931e1045c410c06025b651b101409080c0800,381) else (0x30a302f32f090c0e6e070201c0201f0306050201c0201f05040301c03f020501e01f02051a06190302040807012f31b7027e040231802017097106021008000180010160200202700103101002027e01031e01030e024003010180010320010310043c0301018001032001031001030208020204043803014001021001020220020108180201103002022020020208180202201010030140010320010302040c0301200802020404080301023e0202202002022d31fd019f411e0109670803201e02021010020230010310010302010332ac01c03f0a0710010e020f0a00018060100e01053c070130b71b01fd542c5d0310180902018060100e010906020180600d120404018060100f04040180601e0305018070020601e0100e01050438070136e9010603ab010603a6010603a30106039e01060397300e010918060101c7081107170111070101c0201e01050c060131b2018040201e0a060201c0201e010905022f864503c7041a010306080e0a00,369)) else (if page<12 then (0x36f018110e010915070132ef400202103002022f85048a020330b801c03f0355050320200202200103101010030133c42807122603020517090230b61801a83f0a070106090f0a0132dc7d32180f0a06030180403f0a071106020180403f030f10060240010320020e030103db2f8502af5b045c4407020180403f090b1006024001032004020232ce020189371e07061101020c0b0130b6027c043e021d031805144f0117060910012f8602ac7d043c123607022f8504aa02034001032008020232ac0180403f05021a07080202010332d401853b38010606020401030e52051b172a170304080a0130a1426101e709311e041c3503110c0031e601022d31b9018003012f851a02c739081f7a07012f8501bb01af141d05042ed2181b516a018f031d20111018780d012eea1b01bb0196193128070338019711071805073801a807090f19100f0901770b015001901f090f1913020a0a27500c012eea0198340a01960c0d110303100a2927140f0201e0100f03023c060101e01f020501f00f03020438060134c4500a26262a060131907f20211f20090107200a01318a1c03110c03090416025c0b0201c0300f03021c060133811076130402019e2f85038a107712060201c0300f0303020a02290a0906023381100183030401c03f020501f00f030204180601328f200183030230a2038907030710041559060a0e0c0131e1010431c320200185040231f9200183030301c0201f03020c06012eef02ea40090180050232810e7b030202a52dfe03a2207108100700,567) else (0x6001014801014401014201012001010801010401010213020003a6010503a30105039e0105039b0105039701050393010518040242201804024209010612060103020c3608010308040c0411330701039803041f0406039807051a02041c0125090103da010403d6040321040132d618061940021d0701038c0718014005020393180110300712070034843b040201ca0501018001011b02d10189200402101040030120010310023e03012001031004020202023c03011b03d12903032001031008020202060202040438030132f91b3708213037070132c51b02ce7c1020050b3009012e338006127705022020020233986702033010020232914f37030334ab0104019d3390070920050101ff060a201105024330b70180403f0a071f080140010310021e03011b01db767a0f05043b080240010310041c03012f8502b36120105e060230861b02d8018230180602028a60601f26120602348d0103400103100103019d339709080402020602020404020233f801ee020107040318110900,384))) else (if page<15 then (if page<14 then (0x60019807120f20060432d4254a68091807070201c0201803040316070001800101600101080102044002012801012401011e010110010103e016370904013801023c0408030140010304020603013c0102380802020404020140020215040001872d0187019e2d5b2fce01af490722730c0103871c09030436e3010603a4010603a10106039c01060399010603950106039018040311050236e31309030809300701018830b0018037090f080924090136e437020432fc7d03340414060202d73e3802020212070201872d34e24803020330080436964803020c270f070336e3010603a5010603a00106039c0106039901060395010603903804060e050236960a3e050c270a0e080302eb308503f30c2711070510090133aa6f1c0438191c070232ac245c5f081a070107100a024c3303020202020608040c3303020406020c040c0a01318a018708022f21180b0801038c0441060e07060236fc1d020109120309080136e33903140907060101c01b21030401c0201c0303060601019f221f0117070602402817050401170106050a01318a0180370a1f180a070201be1d021c010207070201c02018070302140700368f010135e1010132e301010180130200,449) else (0x180010103f0600201200102080102024002011030020104a82802012d32cf01f8071110202108014040020278010338082003010180010340010308041c030104c001020180010340010308100202040c1003012001030818080301018e2001de01020716220201041a060d0130a102d82a281009600c05090140010320010302040403012d31aa02d423180601500803201e02023808020238010318010302060217040036e1010603a20106039f0106039a01060397010603920106038f1806011130060136a136072101190707020180350b350405012108014001883601051c1e060418600b05018040380305019907120f1a0601051c090102eb33f60e01260a090513090101804038030501a907030e2a06060401c03b0301110502018040380704040180403e0305018078020601c0380601050c10070104b23287431d020a04020c0a0a0101a320020532e101cc601d0401841e070501c1021d030432e102c901881e1a031e070336fc010801be0108241d020109120109080101c0201e010504060101e432d32663100721170302051e0c0232d42501b221040360019807031529180703160a00,428)) else (if page<16 then (0x3b252410302400102082002012d32cf01f80711012f1f0801021e02013298710b04012057070201c31c20030e17060101872d31bc03a6483818070210010236960a3e12260a0e1008012ff001e01f03020c01af070233ac019f0202309a01c03e1213720602060a410d02700602083802022020020220180803012c33fd02402006092001170a0202be2e32cb437a160707010180403509010513070232d401851a18380a0602081801c003034001032002020232d4254a680a050460019807031529011701060a010a08781f23050201b334c41f201b261f071c09022eef03bb4f2003050601400103200402022f34af05320520041803090202010301c020011701020419080030a201a21001c0012e01910701328a010231e101022d31df02022eef02f04303022eef03902303022eac03ad0204018005012ed702f4407f0401308a01c0192c7b05012f8501b301c01709220579080133a5200e127105012ed701b3019f22371806022f8501b301c01709220e70080131b0180202021c18030c0a6f0b0101e0180703023c060101e0180711040201e01f020501f80703020c3006012ffa1001c0171803100f4609022eea1c01b27c442030012c1a290b0133942807030718472808012f85028b43250b370c02083f030608180e0103903807030e1006012f8503b4790604013288010431db047c030201c0201f030204060131d90c0804030c1f7d0804329f010631dc037a020103180700,538) else (if page<17 then (0x1c0202030102fe2d31a10239413e07022d01ca31dc610403018040201e0402018931bc206f1005025a31cb040d610e040c08024331dc020431df407d03030180403c0303018060020401c0201c02011b060004b1010101c0201c03040201c0201e030301c03c020401e01c02010181050136dd0106039e0106039b010603920106038f0106038b1c02011130060136dd0106039f0106039a01060396010603920106038f0106038b3c0201091806012cd6067a061a05000180010134f901032d34ce020334817a20030234810192020334997a020330a202d74d4504032f34b43203031808020235b20509100180050334c6126e0303358f320703035d33e767190601400701338701f80a023c5f060320010308023e030101ff030e130402338701f80d3b5f050320010308043c03010233cf019e01053b060101f807030f1e05022d34ee02032f34b43a03032001030801035b34ef02045b34ed01100402020e0202040c3003010a0851271f28060132f9033047201b25070132ac01b0103f03020221080133ae06126f20190600,399) else (0x909101a22025031080101e01c03030e050201e01c0309040301e01f020501fc0303060830060101f731b70180240401319c1b0180061e050131b60401830303039d0106039801060394010603900106038d010603883c03030e10060131b7186806120c06011a0109090c0506012f8504ad0202328f01044331b6200183040231f920087b040231d2021c220205170d75090231d9401003033299080873040231d03f050507100a060a680a022eac03e0020302f0704d021c050003af0102202002023c01031c0402023e01031e010302020180030120010201fe010908130502040102024002010180601f06030835070110300201338f6007050c0c0402060c290b0101f731b7061e015b25070101fc0309191f21060140010201fc0309182105024020020204010202200201081802014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02040301018040201c030501403e020220200202600103201e02023c01031c0402027c01033c02021b0400,380)))))) else (if page<27 then (if page<22 then (if page<20 then (if page<19 then (0x30b201c01d0a1706047808012fb3029f1e220717060331cf0418052913040d75090130b201bd0624210870070130a202d7131f1803090c08030283111e0f010905096a090130b201bd0624170613070230b201c32426040330a701bf0a1f0a0e09030c09032f861902b13f0a0710040b090330b201c31d28050a06022f8601a101e80a0710040b0901690b012f02bb432eac02eb018006022f02bb2eef02eb255b42070101e01e01050438060101e01f020501fe0105040830060102e9019e2ee903bf070e322307190a0101c03e01050418060101c03e01050c050201c03f020501fe010504081006012eef03b3372020031e07000180010133af01fc0d375b050333af01fc0c0f384c06031c0440030120010304023e030134af01ff12160402200103040838030120010304100202020e020208083003014001020420020102010236d70321011d02011e0801018633ac28083820011a080101c01f200306081307011010020120200403012f02a5328a05161c2507042f02a5328a053205200418090201b501b633d405320920070432ee66051a1822070117090201b501b633d913071229020104090509030e0104ac010201c03f14680402038d023f02010418070232df02a16c7e120e06024001032002021d04003286010231dd01022d31db0180030131a218270306080703060105040203750f01308601e01c030531a24206081006060870090131a23f0306081001050402040a6a0d0159328101a30455030c1420410a0101e01c030306381c0700,564) else (0x180403f05040401807f020601c03f0302040503028a6060450308060210043d15130e34070506222015130e0a2a02050a0332ac0180403f09050432e15201ff050c313942080535aa08380180040633b301ff2120013610070701c10e3005040535b0404a300302040107100a010180403f0504090f0701019d31910180403f05040c0c090130851c02d85b5718060201c10e300504010e070235ad7c071226030707070902028b01c03f030f0609070132ac0180403f0908090708011801b70a0620030608070306200c002ed70390019c030101800101328108087204011e0240030120010302043c0301200103020838030120010302100202040c0202080830030135ad01930a202205013e0220030134e8437e0a080d060332e102c90188030534ad018001850e0a23060201fe0102071b1d1f07010204020235b2024037031c23070335f7661f1a03031c07014001030208020234e8437e0f040635ab027c040b0a0623080301fe010608221107070204b531aa0e4111050a0908172302050d0201fe0102160623030418090101ca318a70070e5c0612080140010302100202080810030131eb2d0f090d72060220200202021e02030132f002fe56130502053606180a0202eb01ca32810806550706110902019d31910180403f0908070301c31c200a0710060235ab601e22072006020f011f0b0032b201023287010217328501800301338201bd062417037f1e0800,532)) else (if page<21 then (0x4043803010180010320100202020e0202040c0202080830030131f81c010307111009460902404002022f8503ea020332880c2f0303328018081708090126080320202003010180010340021e0301018001034004020202021c03010180010340081803010180010340100202020e0202040c0202080810030130b858681709180f0a262009080f210e001b01eb0180600f10063b08015f3070030403db2ee901b1183e6753060d131f050c030180601f030204380701018732f304180a08027c08020180601f03020c06020180601f030605030180601f05040401807f020601e01f030204083007012d32e90180601f030e07032d01f92fd6026a740c061633111f0903050710020180601f0307080607020180601f0c080429070135901d019b030204080f21090133e701f00f0908303001091503061a1e0e0131aa0e4e0405181a05031d0a0235ec10102638051c070131b2018d020826061d031b090132ac018047083505032f02a532860405161c2508030180403f030204060232ac01c7083003020202180901018040013e04040180411e20050506025801f82f850285720e0a06012f17090c0302bf338b21101109050917350401170d0130e701a52024291320401f09080f110d020180403f030e050235aa01082d34e93f0818217f070430a1028b01c03f0404018040033c0905032d34e93f08380180060535b03b450a30050534b07d0207359815019b030601c31c20030501c7041c1803060810200900,549) else (0x3d1a95043c040230100202300e02023808020238010308060202019d329b7c0e0302060101c030080601270600432ce70180030136e1050901180623070136e1010603a20106039e0106039b010603970106038f0806012120060133c4070e5408110601018040380601050c07012f048530a03835542f070401c0032d0807032607000180010150010135af7c1546040108010204400201202002011801011401010e0101400102380102040802013c0102380802020404020140020225040037040c04080703020c640a0136de0d0703040394090c03180425070134e04d0190030536e3010603a4010603a00106039d0106039901060395010603900804032120060136d703090804031019180901028f2d328b01e0100f030617350c03090d0102cd3e050309270a0e080234a908067211050501c00130070705060101c0300807030224070001800101308a01ae2c0204071101020a32400c010180010320023e0301018001032001032f8501cd01ff140a04060202023c03010180010320080202020638210400,394))) else (if page<24 then (if page<23 then (0x339801030390133d03021d2043030102d3329010043d050302d33290102021093f070101f0080703023c06015a33a026182f1029070101f0080721040201f00f020501f80703021c200601140d02151810124619090130a202ca3f05050710010302040f0c032d01b531cd01ae300306010722074c130d0133ab070977040231e6436e030233c6160c4c040233c63d31030234c43822262612060132cf30100183040230a102e307182d0b03600802339701046f32aa20590605014531fa0204328d01052f31e030100185050231e643020332d201042f32a5047c04022f3290102065050230d601f0080406021c5c080232ff10463f04023291186814040232ff0105713290020532d1301001830403339801047132a97a0303338110091763050333c6010532a96e0c030301c0300f0302042807000180010103f05002013c1a9802023c1a970202100102080102024002012020020140400202780103380810030104b401020180010340010308040c0301041ad00202041acf0202400102100102300802020208020143329235018d04023b1a96043c02270600,412) else (0x8023e03015b34b3771004030233d5020a027a060433d706710f01033d070110010308043c03015b32d101f80712060731080110010308200202021e0202041c20030140010208100201018902d2329306245408070202010201f80102043011010e080101803d122907050907010838020233fd010333eb4002033010020233fb37020334ab0104019d3390020433de4f0709040230080803015b31bc020d5b0230e001ef083018380671130520110e020a4d1a1207220e070232f22f1004525c060336d70106038d01065001a807123005035001af1206200a060303da31e62d05180d130712290707070d014330e570503807051b1424120b0201af14240a080502400103100206030140010310040429040033c4010232d40102019d01032d32a902023293010201b430a302f5022c05023383311203027132a3020433b40c02040180050133bb010332cf40020332ff1020030231ac01c03f03021c0f6908012d01b731ab01cf0821110107280a02018101d0140d200f21070231c401c32d030531ab01cf082111050532ec030c0c092004080a1e600b0131c401b70c240a30060230d002c4210717050433942001070c04071108033288380401050203190c015f0b0133c63d43280400,461)) else (if page<25 then (0x32b05e02010c044003013e010132c2140202100103040838030101f0030c03061823070110010304200202081820030131fb018013030101891ac60202018b1ac50202400102300102041002012e33d301840602066a030308082e0f0d010e01012f97640a01b60a460a660a090a012c1ad802052c1ad70e023e05023c0102301002022c1ad802052c1ad73e020e05020c0402015b01b531c43801800a2e080a0224030f3e0e0201f0030c031f0619030801022d02002fb30390018f030133ab040f0182040132d001022d32a5020245328f018003010309030c0920020a0222025e0c0101f00c030938050101f00c0321040201f00f020401fc030918200501019d32900401830e050134ab0104019d339002080b050133842b06070705115d0a09013592051a40050501349001026f33a302020187338d02027131e601bd0302713296018d03027131e0301001830502019d2e2ed803ad700502338f0818630402318001c03f0505170f5112090234b20103019d339702033381010332910180060c04023285018008022c0500018001012f34bd026b10050234dd018202032f34bd02730403080840030110023e290400,434) else (if page<26 then (0x33c63730070905010180010340080831040032e102d10e02681041070101f00f0302043806015b01872f31f5080187043c29071206310d015b33b301866a070806042f33b301866a090501031e090201f00f03021c0502019101020b0109060301f00f020501f106080306050301f00f05030401ff0302041820060101f00f062204022c5b2d5b2d30d14c061801e710080920182f11171913011b01db762b4f0f030621170a0101811e213f040201ff060a030401ff05040718081107012f86028a019f08191f20090802048931e1045c20030607020180403f03020408070132e15201ff21200136103a09022d33ab0801f0010608210f0a07300c00018001010e024003013c0101100103020838030110010302200202081820030101f00c03211d050133ac01801103013001023e021003010c010140010302080803013e0102301002020e022f03003390010232d301024332d102024332cf0180030132bf0e28200a18060232d8300107070907050d590a0101f00e010938050101f00e0121040201f00f020401fe01091820050134ab040f030132be02081c610c06015b01e131c801b710310703020f24090a0d01338a010432c901044532c7087804023397022051040201c03e010504082e070033d401010180010131bc3e02246e2d0600,483) else (0x1b12a070e03100e52080101c0380601052b060201b718290601210f07022e213e0801b603070215190604020201090107080805090151180171329b4b35040101f806011130050101f8060121040201f807020401fe011110200501010d180613050401070a1004520d02070f0227030204010707220b030a3503020505121908030a350307170b0e470a0901712fb203957c040201b430a302f520601c04360800018001014201014001010a010101a501024001020408020106010140400202780103380802020404020103d3010302e7010402e2010402de010402d7010402d378040333050002f7010402f2010402ee010402eb010402e7010402e3040301810401452d99067a063206000180010110023e03011004020202023c03011008020202060202040438030110200202021e0202041c0202081820030101ea01807f0603081f0701404002023398370203103010030101800103400103018701e332bb0e161a020e0801018001034004020202020c030101e32d31bb647c1f0938200f110f080e0a0f0133fb0104019d32e0300709310600,408))))) else (if page<32 then (if page<29 then (if page<28 then (0x60240030134a30f07121703020507100a1e0608330f0108010302103003012d01b431f70187086919062a09013484018e0140161a050a12090201f80711010f210601080103022002021010020201ff050c070a20060101e2349e36110b1f060134ad018001850e2a05022d33a50601f8010608131d090233d801857a08091017070234ad01807e1514050335ad01930a0a1605023485018006731e0c14070201ff0809110e080a070130b201bd2a24040330b201bd2a170d54060203db31e6092505170d02520902400103083802025b2d31d902c9177404082b09023e0208030130f51c0439151a3b070234e8437e06040501fe0105090a29060201fe010e0a0920060235aa2020500a0c1d07080104040201400102080102780602030101805f100c030137070004b1010133b601023388010232cb01024332c902024332c701800301019d329b077904017132c30408780501338a010433b404080276050101b430bd02ca3b030271070101c0380601050c70070132f91b1e0a071063070101c0380601051c060231b601c3390212050301c0380711040301c03e020601f80601050c050301c80f2c060107070310600a0131b601c03828015f060131b601cf2906250502029c1b2807040301bd1229060124060202b72807090615060202a5122f1113050233842b060e0505032a070707030211070232ec06192003021d0c5d360a00,518) else (0x3381067a060401019d329b08016c02053a08000180010171329b0e2f4005013c010135aa08385632050108100202020e30030108200202021e200301404002023808020101800206030104390200018834bb031c11080710061307073a0d0135af7c07030e050201f80703020c30060132fe20044d07142d07017c12094e1a05011229090101800e57200207020e08025b32d101f807050c070722090101f80703021c050201f807061b040233d7018e01021e361f0208120a0201f80705030401ff03020c040301ff060b030333ab018e6a070703050210090201f807050d040332fa01f807080a050301d201ff050c010f060201ff030e030d20060101f807050c111f060101f807030e131d060101f807140418050201f807140d0f1106015b2d33e0450183030507032d33ab01ff03020330070201b533a97c0183040501fb0411100403018834a7126a07070e0c17090201ff0503091116060201ff1404180809060101a001fa0206010302080404080414080e0133cb040e094e13060602112504380d0003af01023808020206020180030140010308047c030102a311030d2001070772090140010308100202040c70030140010308010302200202041c020210106003010c0c2c05070705040d090207050c200c050e050408055c0c010711101705050710010d0c4f0c0101b72d33e8105605035b2d32ed01cd3101241a0240370b00,519)) else (if page<30 then (0x1fe01050418050201fe010c15040201fe01050c040301fe0109030401ff05040810050234ad018001880b0d20060101fe0111150219060101fe01020f130c113e080001800101308601c736144e050104023e0301380101020e3003015b31d902c91771030c2d080132df02ce0183030e2b06011010200301404002023c040201018001034002023d040001fc030306083006012d5b5b2d31ab01f0010e070203152030071825110101fc03030618050201fc0309030401ff0306081020060101fc01020918011f070134af018001910f0719060101fc0309031014113c0800348301012f850102432eac049003010180010132cf301076040133920271030132ff10086e040132ff102003022eef02ea40105605017132c650030131b001d9070907030c03074c0a017c0402027e010302024003013001012f02bb2eef02eb018025060104010302202003013c01023e0204030101fe010207182003070104023b0300338901022d338702022d338501800301019d329002080b1161070101807c020141050132c62031030101807c03030301807e020401fc020121040201807f06081320060135af027a0212060a0219070a013383010431e62b0180030233ac067a063a0500,456) else (if page<31 then (0x1df200302040870070131fb146c0301030306082b0306070301c03f030204180602030306082b030717080201c03f030e040302a4070f1019070a0703030603052b09060401c03f05030501ff030204040402a4161019070208070306051c170a0710070201fd16290502110960080133cb080202030306082b031e070802018a019a161019070a1502590a0130f301f9261907050501991629050202180f510901019c2f8502cb30140c0718034e0a015d01c0110529090810164a0a0131ad01d009010707030618090232ec490e1011050231d20201be02201f070a08023f03020408040c040b0306480c013f03020c07050d10080230a202d30803061801030b0a470b0101ff030204083006013291552b030101ff03020418050201ff03020c040301ff0306030401ff05040810204007000180010132e15201f80711031c1278090133b54001b806122f06032e240202019d31d8112b060e0511080204872eea03c50e0402338b010510060920220c060230b801c0201f0403048732af080654050120041e0c18050202043c030103f0010201ff241c0302040438030101bf30018e121b060e05111a05350c01040c02020808300301048732af09052111220701358f0103028d173085028b33210601041c020208180202101020030101b531bb018b4001a064053b080230b201a0201611170404053209190c0140400202023e023f0400592dd90180030101fe0105040830060134ad019d02401f15060201fe01090b2d3e0600,555) else (0x1d127020301e0100804030501200103100103080202450400070708120f1907051d430a012d32cf0180600b0c05060802018060100c030306070101d709100108050301d70a0f08010605070101e01008070302440700038a0180020140027e03014004020202027c030140080202020678030140100202020e0202040c0202080870030140200202021e0202041c02020818020210106003010e01cf2101050405050401460b012d018834a5047740060135b2185f04040202023c0301020602020404380301020e0202040c0202080802022d33a901ff03020330070135af7c070e040235af7c0c092a050101ff03050c24050135ab027b200402021e0202041c020208180202101020030135af7c0d17040201ff09090f04020389030b0602040a070201fc0311030401ff040d07091b06012f2d32fc0185730711070301f807050c1017060134ad01800184010b100716080101ff03150c14050135af018912140c05012f33ab01920264070a0707180a0201f708061b070806010b030c040b081810123f0403410d00048a0101338301022d33810202019d329102022f2ff4038b018004012eac038b057b040101c03f0302040870400800,443)))) else (if page<34 then (if page<33 then (0x33d2010233a701022f33a5018003012e32f306122a6f0601050304030e1f030e40090132f91b213f040232f91b32030332f91b2f032e05020e22351b30050101f0080703040602060103021c070107050508060524400802070309050304291828180a0101e0180703020c060131fe01e0030d50012610090901018a308d02d0072a10050a0306013b0c0233fc054039040301e0100f0302044807000180010110010208010202200201200102080102021002016020020270010310100202100802027e0208030101800103200103100404030110100202100e020218010308080202180103080103020602030101e010080601470600018060100e0105044608000180010110010208010204200201200102080102041002016020020270010310100202100802027c01031c01030c0408030101800206030110100202100c020218010308080202180103080103040404450400,341) else (0x1f00c03030638060201e7090c03041c21070202af0c0a0c03091f1940090101e0100f09393f06010f0c031d100f05053b0901181b03d12e040101f00c03091805011802ec019a14040101e01c0303060806012d33ba100183040233fa010433cd027e024c050001800101181b02d1018d2205012001012001020401020210020160200403010180700c03040160200202700103101002020c020203010180700e030201807c02014b050001f00c03030201f00e020301fc020101814a0500018001012f34bd02730403080820030110010308021e030110010308041c030101f708060a040201f807030f061806011010020231d101fb0735095706032f34b4320303180802022eea1c01b27c73222c0208025b34d00204358f1a1f0110050130861b02b357090107071805340f0c0120010308020e030101e2349e361c0d05013585060199030320010308040c03010818020232b601f00f0504012607031b03d1190303101002021001030808080301200103100206030120010310040202020204030130891b5101f94050200503490a00,403)) else (if page<35 then (0x1e0100e01050478070101e0100e01053c060201e0100e0109050301e0100f030501e01e020601f00e01050438060201ed0a080504350340080102b5010a01b20d0f17180703020d090201f00e0105410239070101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e030120010310010304087803012001031001030440020208384003012e52020201ad4f032e04010c042003011001030408180301600103101002021c0410030120010304020e030120010304080803012d31cd01e010143c1d200802600103041c020210100202700103100103040c040301200103100202020180600304180a0701024d0a00181b02d101ae040133fa010233d101022d33cf018003012d31cf01e0100c06060301e0100c03030678070101e00b060b0309294f08012d31cf01db150c061d1c0802120f0c032d0304084509012d31cf4001a01c0606181c440a0101e0100c03033e060231fa0201de10021606030201de10020d050401e0100c0309050301e0100f030501e01c03030638404c0800,407) else (if page<36 then (0x5b34ef02035b34ed020331d902e015027a0503358f3902035d33e70180030434c44d330604025407000180010130b71b02d12e5b050230b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133f83e2f0302602002021001031b03d109101005010180010320020e0301181b03d11d0402018001032004020202020c030101800103200802020206020204040851040001f00f03020418060130f0018048180718030e08010180601f0302040850080003af0102101002021e01030e020180030120010310047c0301200103100103020878030120010310010302404003010e022003011001030208180301600103101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f040004b1010133f8010233cf01022d33cd01804e0400,322) else (0x6022003011c01d201f906051d06011c0101080103021010030134ad01807e06010b0d070201f8071101060a06011801021e020803010401011e0102338701f80a023c570603180802020602570300349c01022d33f302022d33f101800301018933e1731d040101e233eb69030201e233e638030301e2348618361c050101e333cf0180060814060101f806011110050132f37c150a0b050135b20e573207010356080035cd0186020101800101080102042002011e01011010020135aa0838560a0c06011801021c04080301060101018219d60209018219d52002085806021e09021c01021808020204010233c80187020d0f0304070102550200349e01022d33f502022d33f301800301180708042907030e34090118070804111f030f3309012d33e808612405017804030b0103120701039c0105039801050394010503910105038d01050388040311100501359c01022d34f102023481019d02023499018502022f33ce180801830502349e01042f33f302042f33f1027e040201e134e40f02540500,390))))))) else (if page<56 then (if page<46 then (if page<41 then (if page<39 then (if page<38 then (0x18001032002025d040032e102c9087f061806011257130d17050135af7c06030301fc03030e10050135af7c150f5c05002d34ee02012f8503f00201018001012f33f1027904012eef039060030130a302da40084e05012f33ce20403e05017c04020202022003011801011c01021e020403011e01021c04020202025b0300022d5a34c704022d349d02022d349b02022d34990180030135ee5639030101d001fc020401807c0201210501358f201903012f35831e62110d06012f35831e621205022e35a2670d0c05012f349502042f3493067a040234f0066713065a06000180010108021e03010804020202021c030108100202020e0202040c1003016020020234817a02032f34b40204308a01e0180d1a0503081808030101800103200206030101800103200402020202045904002d2ec5018003012f8602b277103905012e2360030201f807030e040233d701800806571f020802100a012f2ec1047c04050135ec1c3c030435ec2335023705022e2360030335ec5802290e025807000180570200,389) else (0x48931e1043d0403028e33ac04402d150a6108001c03ea020134c001022d349702022d349502025b33e902025b33e70202338f01025b30fc02eb030234af01035d33d4130180040101e01f030204087007015b33ed01030d69060101e01f03020438060201e01f0206030105080b03020c080301e01f0306040401e01f05030501ff030204083006021404060b070809184009010191019c0c130903080c051f3d0b0101e01f06030835060201e01f03060833060301e00f1009010832023b090134c201035d33e74d33040101e01f0903082d0f31080101a91f060b141c03112c090146019a1f07020902131a05112a0c01030905030403261808021b6b1801ce12070302130326070c0305050731061128070134c20103090a5a2604011b6b01e01f05043813131a0a0130fc02d30e0a6818060134c201035d33e76d030234c45a1313040132eb0e3249040301ff0302040810060134c45a1b0b040135a90f0829490602060a600a000180010102041c0301040418030102100202040c0202080810030160200202021e025f040001fe010504081006010201fd050705020529023e025e0c000180010104021e030104080202020618030104100202020e0202080810030160200202041c0403011c03eb025d0400,470)) else (if page<40 then (0xc040803010601016f19e802077119e7086806020e07020c010208080202040402010201015b32b301f0153b37100301650a005935c1020134e801021734c102022d34bf02022d34bd018003012d34b640310a0e0601029230bc02c7053b16230c080103860d01020b0501339e427d06040135e601022d35bd02022d35bb020233840185020201b234bb04018004022f34bd02042f34bb027e04022f34b0084043050231d90180120302028f348502032f34b90140310e060303a6010403a20104039f0104039b010403970104039301042f34b9780304080402720804026408000386010202ea0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c02020808700301023e0202043c02020838020210304003012e24020201be25041803050420031f0204063207012a01b607090f05061f090f260b0102021c03010206020204041803010c5d120f110501020e0202040c0202080810610400,366) else (0x18934af0801403106080801358a010434e101042f34df02042f34dd067a04025d34b701202039060234b30678030334b108012057050334a9080672040434b10801710602066a08000180010108020e03010804020202020c030101b533800204020216050f020a020c07060209160913012d35aa02032f34bd026b04030808080301100206030110040202020204030101e433d70b521a0f016908006f2ee50202592ee30180680400018635be0201018735bc020101b733d4018c03010180010106021003010c01015b33d90180030234a9080672080906010801020e020803010401012d2f34d204142e0e090d29030b010e01020808020206026703005935bb02012d01b634e103015e01f632eb030101e333d4018d030134e6010234d701022d34bf02022d34bd02022d34bb018003015b34b207012063060134ab060c026c12060134ab0e6f060f05015b2d32ab01ff101117094704070b0101e433e25229040203ac31d90e720e05022f35aa020434b971040b040234a9080672060206046609000180010108010245339501fc06021c2040070902041002010e0101048931c5080854080c07010808650300,432))) else (if page<43 then (if page<42 then (0x1e134d50201358d01022d358b02022d358902024334db0180030102983f0402142404081e09012f358301800302358501042f3583067a04022d34ba40310402338101fc0608064f210406720a000180010102020c0301020602020404020235b07a06020871060034e301022d34e102022d34df02025b34b302025b34b1018003015b34b9014039050132eb0e12204908060101b732eb404906027007000180010102040c0301040408030101e32d33ba02402e0602020e026f04000180010104020e030104080202020608030101e32d31ff01bb41030a220802040c0403011002026d04003481010133d30101019d32e6020132d001012f34b0018803010180010133d010205e04017132a30241040132ff10083e040104025128040133e320020133dc0c1b030110010108010104b431f014070401040101026b02005935b7020134e901022d34e702022d34e502022d34e30180030134aa070801403f06012d2f34d6142e0e090d12170a0134ab0e720e0401359e0878030234ab0e72030334b10801403106086a0800,396) else (0x2cf010202020180030102206003010240400301018119d60205018319d504027c0406017c01030202027b040001fc020121600501181b02ff52040101fc020141040201fc03020401fe012120407a0600018001010c0657030333f501c03e12130503080329050e090d120809010202047904001735990202358701022d35850202018934a9020233d10180020134ab0608720401338701f80d12482106013585010431d90e57030231eb2e170d1b050134ff0d12291807050d0f780a000180010132c401b11e01c017181011010e0a020206027704000180010134fe023e030234fe10304c04012f3583067508050104020603015b2d31f702c3312506032d35a91b2905070c040d1a0a02040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135d9010135ad010134ff01015b34d6020101e301025b01022d01020234d402010180010103dd2ed8039146040135bd0102358f01025d34b420030108010104010102730200018735b10201018735af020101e134d7720300,394)) else (if page<44 then (0x5170303010d040101870900359a010103ac318b65030101e0100807040201e0100e030301f008060141050101c0300807040201c0300e030301c038020401f0080601210501038215020101c0201807040201c0201e030301c038020401e018060111050133da01023f050507100109040c09011c110803062d34da110107070907041e190703060e010b080102f9080703020c08070202df0108029e41100e01050406080202bb2019080706030a080101c020100f040201c0201e030301c030020401e0100e0109050131be0102039f0103039b01030397010303930103038f0103038b0804030101c020100f040201c02018030301c030020401e010080703018606000180010131eb2e0f080d1201810700308101800180030001807f020035ad01022d35ab01807e04000180010101fc0201413b027d070035af01022d35ad018003012d33ad01fc0c092f060233af01fc0d1720050233af01fc0d261140060101fc03090f092f31070133af01fc0d12251f210701338702a40d261f131f070109090d031f1f031e080133af70018c0d0210252f110901029c0312131c041f0704338f029c0d262d07030e0c090135ab0d12251c0303140a090135ab0104453593027e027c06000384010202ec01807b0300,469) else (if page<45 then (0x3e01031e01030e020803010191010b018d01a63003070907030c03070b0101c0201003041c140c0309040f0703028908300708050507010401013e0102221ab60203221ab50203202002021e0102300103101002020e01022d1ac602042f1ac5040c040238010318010308080202060202012d2f2d31ff01e010060501b70a030b02080741080201e10f08072005037501a8070708021007050106120f28050402bd10080719050401910e0121160a06042d32fb01c030080706032601ca0f071008071b05210a0208020e0208071907031e0a0201c0310e051c05022202af11010f3f06035b32af01b7072317060402c9310e030502ed010707090706030703021a040803020c0e021e1a070502d7021e0218050211080201e11707050c050201e010090638050330a201b101dc1d04042f8501bb019f2404062f8501bb01c0031d050502bc09100f1910060433ab04060e040519010809100f03070d080304190709070401cb2612060105020a060f0a03028809100f191306041103110408070306030c0a03018d0401a229040d1004080402ca3f0703071001030b0903308d02d70a201005050a01b60a20030d050a080302e120070907080907020f0504010f08071b08080806080d0212200601060b0603011e19071305045602eb0e0109100604029f1e170b180601020708060101870d00,501) else (0x2d32f901df1904042d34ad0806011e110807031f0b0101c0300807051d060102ba1509011127060201b001c3320304010c12200a18060201c0350901050c0718080101c007191e010513070101f0010707050b060209130903110c18070301c00f121704033394170205030707090709025c01c2271a06011701060902041724030112060130010220200202100102380103180802023e01031e0103060210030101b7182903060711010f1a0601051c090201b001c33c03044902b304022d0e060301b001c03f0509050301f9070f02101a06010707130b02029e152c06010e040f0802010c15270e0a0907020609060b1e0106030f090101b201bf1029040401c020020507050a2111180705080202a937040c0c0703020d09010c01011b01830401ca22040807040401ec0405030338070232c503020c102f060301c0013703042eea1b01bb0196193106042fd81b4f01fc01020903090c200c07180e0202ac03300f0915060202bc09100f191006036001900f091820030d08030f05041f1907090f080201c31a0a17040409012b060107070405010e0b02043401ac0c0404071910030c0b022d02dc0703170505038907030707030601030b0a020c0804030c0a1507030a01b60d040f0a10050a0902510291100f30050302ca4603071103030808020f300302041801050409031a1e010501030507022d01e332be070718022f17010a0b013801022020020218010230010310100202080801870300,543))))) else (if page<51 then (if page<48 then (if page<47 then (0x61b0f19040407060b300805042d34a107111020010707031e0b0101c030080705050201c0300f030401f0080703021c0601182703020408070504180a013209080304030a0410090131df0907090f032d070301a201b20e310e030d070301c038020407061b20180504029c3f030e1007060301d72404030302e9411f0301030e070101c020180705050201c0201f030401e0180703020c060101b102020c0c033607020201de020e0f05310702030d0f0d04080716080201e018070604021305170d04080711050b0a01019101ac142803050f070201e71803022b0806022c040803040903030603090b0101c0010601020b01091820070501c31d100f040302ec01070291040c040b050301d6070d130a150a0306090101c020100f05050201c0201f030401c030020501e0100f030204060101a701073011031c070201e0010f0f05140717080201880b00018419d40201018419d3020110100202180103080802021e01032419d202052419d1041c04030e0103060240030101e0100807053d060102aa110601210f30070101cf10190601052b070102af05090121172807012d32fb01df030501c31c11080722060120010201e0100f051d05023010020238010308080202221ab60203221ab502033e01030e010306022001870400,479) else (0x2c93008070512060201e92018030407060201e9201807050208070102b32907092007060102ca0711101703011d01090a032d02df041a01030608080202b329030d11010207050304018a0c0010100202180103080840030108023e03012001031001030804020202023c030120200202380820030140010308021e03014001030804020202021c03011030020220100202380810030140020e03014004020202020c030108380202202002022001030818020230010310100202300103100808030101c02010080705014001032001031002060301400103200402020202040189040002b00f0504010f080741090102b201060401d10b100f05030198070812040501e0100807040301e70c0804040301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e30070131f002be18020807110703061b0f030e0f060202a501075001a807111028060307140d20080721070101a708120807031f1f080101c0380204060b10030503110d2807031e01880800,394)) else (if page<49 then (0x1a11f3c030201c0201c030201c030020301e010020301e7090c030401400103200103100202030102bf040913040d1205050301018d0c0001e0100c03030638070102a50705071d100c0321090102c5010602c0010602bd010602b8010602b5010602b0300c030918060101c007191c0311060101c0201c03040d2c040807030603030e0a0101c020020501c11f1c0309050201c0201f030401c03c020501e01c03030608060101c020010f010e05070101c007190718050301c020100f0302018c070033e10101019d32c6020160010140010130010124010122010101bd03271814050101bb05201f12050110010101e01e01090b050101c0201f0909050108010101c020100f06050104010102018b020002bb072907092706012d01f00f09011703130a260a0102b329040f24050102ba2902080b050202c7010502c2010502bf010502ba010502b7010502b3300c0222050102bb010602ac0730030402ba29070908050201e130be02e81108071f070107062a110807031c080101b001c0201e0111060101051923040c020c0105040c0c0102bd011e1904040289180705140717070202c91f1907031408018a0800,434) else (if page<50 then (0x818020120200202201010030140010320010302040c0301200802020404080301023e020220200202201e020230010310100202300103100e02030101c020100e01018f060001b001e01e030501e0100e01050438070102b20e33030502c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060101c0201e030401bd0a160a170109070201c0201f030401c03e020501e01e0105040806010183019f0d1e161e01090404018e0b00101002021c01030c0440030120010310023e03012001031001030408020202063803014001021001020420020101c00b10081c05010818020110300202201002023c0410030101c020100f040140010320010302b13c060510050304020e0301400802020206080301043c020220200202201c020230100202300103100103040c04018d0400,323) else (0x10021e03014001031004020201f0030c091f19031c08014001031008020202060202040418030102b10d020820191707012e31c1400302103002022f85038a02032020020220010310101003010f05040720030204180f0a0140010320020e030123060a060a01de0d0406110713061a0d0f01400103200402021c0308042905031c030809081c030c080132af010340010320080202020602020404020202ed030309010303070201c02019060208060102b32c011d010c060201cf2d030a040201ef010531eb2d0f030531e60111210e0907060201910a0001e0100f03023c060101e0100f0306050201e0100f05040301e01f020501f00f030204380601021e01d0021204021503020418021e0e0101c0300f03021c060101c0300f0306050201c0300f05040301c03f020501f00f0302041806012c02be32f91b3711060101c0201f03020c060101c0201f09040201c03f020501e01f0302040806011c0103071101020408031c0407110303010306090102d820020501a018281008070603019009001e01030e0240030120010310010302043c030120083803014001021001020220018f0300,425)))) else (if page<53 then (if page<52 then (0x2a40105029f182d140402070902052307080605110a0131e8032e17040203090305042c020307010f0b0202b10c0b2b021309070231eb052903043190431829050f08070201f91b2e070b0506020c3602040805040c030903151405070c040d0b01019f1e020402a1011a231f050206050a022a01061808024001a01e221e050302b32903040911060301030b1023040b0f080302df0d0809010c06010f090304111206080c070a0b0108010101c00f110f04032f8624421e019f1011210e100a02019f1841030311030429040402ad01064001a01828040401c020020401b718111804031f110807050407060801040101221a02010306120703030a0102019302002d31b7020102be010502bb010502b6010502b3010502af010502ab18040242050102b7071801103706012d32fa01a907070a0e0220260a012e308d02c91f19050330bb02c91f12070717070102a20d130b350d0601232001de01051a06040216200c0c0102af1801103007019207002f856b01e00f1005044708011b02cc020c200502101040030120010310023e03012001031004020202023c03012001031008020202060202040438030101ff060a203005012020020232fd0103301020030101f0030c091b1d1f070140021e01910400,469) else (0x3c0408030140010304020603013c0102380802020404020102c841020302dd010402d9010402d4010402d1010402cd010402c83804030202c83306030305014001030802020301524201bd030e3111100101950a0002bc010602b9010602b4010602b1010602ad010602a81804031130060102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e10060101c020020501cf111c030306060101c02018070302019407000236950201358d01015b34b6020101e301025b34b402012d029133d9030160010133df57020148010144010142010133ce0f01203605010c090304140c2e070101fe014127040102b80429030302a1031809200425070102a9112b08040201f901090c2d062407012001010103030503092a0403081c0b0102c72d0f1b040101020c090329040f080207140d2104030703020a022b060e160901040e430302029030e03b0f02b301201110090207030203050402280707080b0202aa102807090615070101b70641011105027301c00c32010b0613080103040e471101930600,399)) else (if page<54 then (0x8380202202002022018020233ab101008040140010320020603014001032004040199040001e0180703023c060101e0180711040201e01f020501f80703020c30060102b93807030e10060101c0201f030204019807002001020801020240020110300201380820030140010308041c030140010308100202040c1003012020020233b50103200103081802023e02080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806010197060002ba010602b7010602b2010602af010602aa010602a71806011130060101050418060111082809014201b607031e1a060111090201c0380601050c06020807080105260601050903100c0102b3042806010e03010f090102a705090107060201112008080c0101050c0d23050501c0201e010504060102cb2817030618030703221a02010306120102040301960c0060010108010204400201103002012801012401011e0101100101380801950300,367) else (if page<55 then (0x1e01f020501fc0303060830060102a8010602a53c03030e1006012eae03ad02019c040020010201fc03111104020401020240020110010202af1c020930050101fe01180c1d230601400102040102022002010818020101b90719071906060120200202201c02023e01031e0204030101b001c01b21040201b001c0201c03050120200202201e020201fc030a5204033c01031c0402023c01031c0103020202030101c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c0201113006010207083003050302b7010602b2010602ae010602aa010602a7010602a33c0205029e241d020109180701221d030608110203019a0900180840030120010308023e030120010308043c03013499010320010308100202020e0202040c020234c601050b30050140010208200201021e02011010020131ef400801990400,330) else (0x20e0202040c020208081001a1040001e01f03020408300701018b01c31c2003060602018b01c03f0302040602018b01c03f060318060101c0011f1f05050401c03f02060703021c04070411101703020408100901040708012805072d34a604211703020408070901a00c001e0240030120010302043c0301200103020838030120010302100202040c0202080830030101e01108060504290701202002023e022003010390010202041c0301400103020818030140010302100202080810030133ab02130d040120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe0105040830060101e31c0504080f21070101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440030120010304023e0301200103040838030120010304100202020e020208083003014001020420020103901e020110100201202004030103ac0102200202019d040001e01c03030638060101e01c03030e050201e01c03090830019c0700,389)))))) else (if page<65 then (if page<60 then (if page<58 then (if page<57 then (0x2b6010602b3010602af010602aa010602a708060121050202a609050a1e0320070102ba0e0118061a09070102a3030e102005040711101b050807070201c0300803040301a607005001010801020440020101fb0411071824060120010201f00c032004011801011401010e010102b00d23100c0501400102380102040802010c1ad802020c1ad702023c0102380802020404020102cd010402c8010402c5010402c1010402bd010402b8380403040140010308020201a5040002bc010602b8010602b5010602b1010602ad010602a80804032120060102cc010602bc0c041904060e070102b00c030504030c10190c0a01010e09181801070106050a0101c0300807030201a4070002be32f952030120023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c020208083003012f8502ea0203202020030140021e03014004020202021c030140101001a10400,349) else (0x2d2f2d31cf01f80706032d32ab01f8010621060201ff03020c102f06012d34ba02032d34b802031001030801032f34b1020502b70801200402021e0202041c020201ff03020c07182007010c03050403150c031809012e30c1028a02091f0f11080133b30102400102081002012d32ab01f8030421060301f807140d200f0601020e02016f31e04003020838020232fd01036f329002033010020233ab0709030230080803010c03050718041907080101f00f0302073606027d19d202037f19d10203400103100206030101f00f0302053a06027d19d202037f19d1020340010310040401a9040001f0080703023c060101f00807031e050201f0080705040301f00f020501f80703021c20060101c0300f03020401a807001001020801020240020120200201380810030140010308040c0301400102100102300802020208020130100202300e02023801030808020231990103380103080602030101c03008060101a7060002ba080601212001a60700,370)) else (if page<59 then (0x3e021003010c01014001030208020201fe0105010833070808013e0102301002020e0201af030001f00e010938050101f00e0121040201f00f020401fe010918200501019d3290040f04016f32c30c030101c03e0105040801ae07006f32d202016f32d002010c044003013e0101100103040838030101fc030903152f06015001fc03212d050101f00f03061823060110010304200202081820030101f00e011e04014001023001020410020101fc030315290f06010e01013c010237199202053919910208360502301002020c0402010201ad020001f00c030938050101fc03090731050101f00c020401f9030321040201f00f020401fc03091820050102a1030a0334100601339001026f32a3020202d90804020e0226070233b20103019d32970c0201ac05002d34aa02032d34a81003022d34b00203080802025b34aa0f03035b34b2020402ab01070140050110010308023e03014519d202034719d1020310010308043c01a90400,364) else (0x2040b10061a060201fe01051c07190707014001030204040301400102080202012d32ab01f807111020070201ff11030e0e110101b7080003b1010101f806011130050101f8060121040201f807020401fe0111102001b606004201014001010a01014001020408020106010138080202040401b3030010023e03011004020202023c03011008020202060202040438030110200202021e0202041c0202081820030132cd0103103010030140020e03014004020202020c030102060801b1040001f00f030204050201f00f060338050101f1060805040137070101f00f03021c050201f00f061b040201f00f0306040301f00f05030401ff03020404035b32b301f001020c060502a901020b01070218080201f00f0505172006010c060a1103050201ff05040118021d070101f00f0302071c060201f00f0a1701061901b00800441a940202441a9302020e024003013c01011001030208380301100103022002020818200301300102551a820204571a8140021001af0600,378))) else (if page<62 then (if page<61 then (0x1fe0105040830060101fe01050418050201fe010c15040201fe01050c040301fe0109030401ff05040810200601010501030e0a061a080101fe011414040201fe010504150a1901be080004023e0301380101020e300301021e2003013c04020140020201bd040001fc0303060830060101fc03030e0729060101fc03030618050201fc0309030401ff0306081020060101fc0303190c19060101fc03090310141101bc08002f850102432eac03900301020240030130010102f001020401030220020201fc03110b0620060102f520080e04013c01023e02040301040201bb0300018501fc03030301fc0201212005014e0201fa0201040d2b050201ba0b003c0101020e300301021e02021010200301380802010401b9020001f80703020c30060101f80703021c050201f807061b04022d2f2d31cf01f80711070301f80705030401ff03020c10050201f80711030d20060101f80711070c1d060101f80703022b050201f80714041811060101fb04031e170901b80700060240030101f80304030e3106010801030210300301080103022002021010200301083802023e0208030101fe0105011b200701b70800,432) else (0x80103020602030101e01008060101c706001001020801020420020120010208010204100201181b02d129040201d31008080c050110100202100802021c01030c0408030101e00711030201e01008070401200103100206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c504007e01e0100c030306070101e0100807030201c4070002023c0301020602020404380301020e0202040c0202080830030101fc03040e2a0501021e0202041c020208180202101020030101f50a11050b15060101dd041e0504080d01c10800038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c0202081802021010200301023e0201bf0400,337)) else (if page<63 then (0x181b02d12e040101f00c030918050102a4030a070c14060101e01c0303060801cc0700200101200102040102021002011010040301101002021c0402020c0103020202030101f00e0101cb040034d301032d34aa1003022d34b20203080802022f34aa0708040302ab01070120050110010308021e030110010308041c03012d33ce20030210100202180810030120010308020e030120010308040c030102ec09200302081802021b02d119030310100202100103080808030120010310020603012001031004020202020401c9040001f0080703021c060101d00d0502080514070101e0180703020c060101e0100f03020401c807001001020801020220020101ed120603071806012001020801020210020110100202100802021e01030e02080301200103100404030110100202100e02021801030808020218060201c70400,322) else (if page<64 then (0x1c010218080202040402010201d5020002b4010502b0010502ac010502a9010502a5010502a00403111005012d33f302022d33f102025b33ef02035b33ed040201d405000390010210021e03011004020202021c030110080202020602020404180301101010030103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f030204050201f00f06031801d006000e022003011001030208180301101002021e0210030120010302040c03012001030208080301021e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c04200301100103040818030101fc03030e0b140601101002021c0410030120010304020e03012001030408080301041c020210100202100103040c04030101f00f05040118060220010310020201cd0400,316) else (0x20602020404180301020e0202040c020208081001e104001c02ea020101ff030204081001e0070002041c030102080202040418030102100202040c02020808100301021e0201df040001fe010504081001de070004021e030104080202020618030104100202020e100301041c04030120020201dd040001fc03030e1001dc060001e101022d33ec02012f8502f0020102022003011801011c01021e020403011e01021c040202020201db030008021e03010804020202021c030108100202020e0202040c100301081808030120020603012004020202020403015b33ce18070101d9060001f807030e1001d8060006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d7030001f80601111001d60600080102042002011e0101101002011801021c040803010601d50200,326))))) else (if page<70 then (if page<67 then (if page<66 then (0x20802020404080301121ac60203121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed040034ba01013381010132d3010132960101019d31e6020131d001011001010801010401010201eb02002c5834e90301018734b902015b34b00901ea040008020e03010804020202020c0301080808030110020603011004020202020403015b34aa08030302a40701070101e9060006021003010c01010801020e020803010401010e010208080202060201e703005b34b6040301e605005934c00201080102041002010e01010801020c040803010601010c010208080202040402010201e50200018933d40f030134e601022d34bd02022d34bb02025b34b902032f34b1020402be010402ba010402b7010402b3010402af010402ab08040201e4050002021c01e10400,308) else (0x1e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d020002900101028801010284010101ff010101fb0289020002020201fb040002020401f90400020404030102060201f7040004020603010404020108020201f5040034db010134ad010133ff01015b33d602015b01022d2e02022d33d402010801010401010201f3020002020c03010206020204040801f1040002040c01ef0400,293)) else (if page<68 then (0x1be02c7020001d0010101cc010101c8010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001da010101d5010101d1010101cd010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101f1010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec029d0200,278) else (if page<69 then (0x1a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101b1010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b9010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c102c70200,278) else (0x19c0101019701010193038902000197010101930101018f0101018b01010187010101830381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a9010101a5010101a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a802e90200,278)))) else (if page<72 then (if page<71 then (0x7701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a010101910101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c01010197010101940101018f038d020001a8010101a4010101a003890200,271) else (0x6101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015e01015901015601015203cb02006701016401016001015c01015701015303c902006901016601016201015e01015901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501016101015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c03a90200,218)) else (if page<73 then (0x2f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501013101012e03ef02004301013f01013c01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005101014e01014901014501014101013e03df02005301015001014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015301014f01014b03d10200,214) else (if page<74 then (0x1536bd02002b36a502005901012b01010236a302002b36a102002b35f902002b35f702002b35f502005f35f202005901012b35c902005901012b01015c0235c703002b359d02002b359b020002bb01012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d1020001b301014301011533bb02001533a502002d33a302002b32f902002b32f702002b2ff10200152df702001804e702003504ca02002f01012701012301011f01011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013303f90200,264) else (0x2b37ab02002b36ff02002b36fd02001536fb02002b36d302002b36d102002b36cf0200,35)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank10208 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank10208).symm
def seedValue (i : Nat) : Nat := bankIn (if i<4743 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<4743, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank10208) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨3331,0xdd5e7401ca0bc05b82a0140093,37,0xe491aa0340c67b0f0115a81bfc551073019f043e49430ce21a18413436f07c6146a414071986e519f22a9092e925f0db626f44e5079c15ae472c6880cfc1df43d406cf8cec⟩,
⟨3320,0xce803f41ca0bc05b82a0140093,45,0x6970bc033d887a8d0e19f03cbc82706e519f22a9036d89bd13941e7056b924a1a4833808280d0c1c6633f077d0f501b3e33b02eb126b24de346c4f58a4714fa34605268a8720d641445ae0d0324ba497c68e8a06⟩,
⟨4743,0x19d007282f016e0b00540280126030,48,0xe5e457c54c90dc0bc2070436f07c6146a38cc3728cf90f382b5c68f01d7045c466c6880cfc1df43d4037e0aa40afa27ac5238a7d1a302934543906b20a22d7092e925f1a3a281836d89bd1394367c67605d624d649bc68d8d03⟩,
⟨2713,0xce803941780b705802a0140093,67,0x4578246072f15a62a64567848f0910310417005d9060817a429612871864130c6080f011bc633d860b86de0f8c41383728cf90f382b5c6920d251c66414077d0f501a1833802eb126b24de346c3b88cf8146a33f037e09eb148e29f468c0a4d150e41ac8288b5c24ba497c68e8a060db626f44e50d1e1a062a906cf8cec⟩,
⟨2713,0x67401ca0bc05b82a0140093,50,0x3978a9c22be2b3c86e05e103821a5c54c8cf80afa1bf04f581d7148e29282eb022e14fa29349358a8724de41ac68f0d1b1a06466c6880b5c1a30347477d0f5020a2281836f06db137a27283e30d9f19d8497492f8ab2154828d467e0ad7⟩,
⟨3320,0x375626707e03a41ca0ba05602a012608003c80f807801d,26,0x2ae860a0a9619982f48e8e0bac49ac93784981416129037e059512ca437c39807db15a04a1836f06db0f8c367c6760a35⟩,
⟨938,0x33a00e505b82a0140093,80,0x98633bc0ad0ad300060ea8078838c21b844c4873117022bc457c8ae072f107e2a707d40acf14d6123c352868a0bd214b02ee857d0df827ac3330a4714943a382eb022e24d229f4526926b150e49bc8358d1e1a3633e024407f11e3c37207508f320eee2a6456b86e519f22d701a00c171a30347477d0f5020a228183ce06de0db626f44e507c61b3e33b092e925f15642a9051a8cfc⟩,
⟨1167,0x67401ca0bc05b8280126081,34,0x8038f271aa0301c7230cf61a1c3cbc5588ad81a2a305c6711051209a2ac8552104e1d000ea88e592371a2049286920ce020a034307198cfc1df43d406cf8cec⟩,
⟨1501,0xce804001fa0e505e02dc140093,31,0x401c7938d50180e391867b0d0e1e5e345460b8ce220a241345590aa4209c0ea88e592371a2049286920ce020a034307198cfc1df43d406cf8cec⟩,
⟨905,0x67401fa0e505e02dc140093,33,0x38912ca45d886603a1250c0f7083584cb19cc267825e8f550bba2d70828879c0db626f44e5125f15642a9071983aa2336481c6880cfc1df43d406cf8cec⟩,
⟨1213,0xdd583f81f808003c81a0070037,3,0x1bfc56a0730⟩,
⟨1501,0xce804001ca0bc05b82c0140093,75,0x36fc4d68d75188831045eb8c9e05c00c5027e871b0ee21bf04f58a6b148e29f4526899e150e41ac68f04bd099630c85dd04c318201c2c7808de319ec34505ae0d161a2a305c68c0d1d20a228183ce06de0db626f44e507c624ba497c5590aa4146a41387400e750754349069291bf240e486468812101a4c41407198cfc1df43d406cf8cec19c034302478389⟩,
⟨1227,0x67401ca0bc05b82c4140093,49,0x115e128e43d420484fd107e1dc49378d1e1a361cc026583dc1544130c5d50d5019dc2fbc72307ed0d2e33883ce06de0db626f44e507c624be2a9051a8e75075434888280ce01a1838cc8e5919b1a2033f077d0f501b3e33b02478389⟩,
⟨1765,0x375610107e03a812608003c81a00c8060,18,0x4cf09dc1eac1bf054204bd0e601f6c836128616b83d4036f06db137a1f186cf8cec⟩,
⟨905,0x33a00e505e02dc140093,70,0x25f8993041a1b8885b117015a645808ae1162081810241ee0baa0df82fb84f58d5014d6291c1170f521eac29f4526883f24d62678543926f20d6347868d86e50fe617742658389091e48dc8cd91cb235a34405ae0d1519c4343068c0d1d0f8c3be87a81051140c41343ce06db137a27286cf8cec24ba497c5520a351d0039d41d50cfc⟩,
⟨1167,0x37560f0074839417a09303c80f806e01d,35,0x1998305062124d618f89378a3c0ed012605058a1014fc129037e0a84153025948b787300fb62b409430d181a3a413436f07c6146a1ddc5588f321ea0367c6761051⟩,
⟨1227,0x14004001c408203e01e00e003a011,3,0x13f41768314⟩,
⟨905,0x19d007282dc140093,54,0x85b020e22c00f84206040907b8327817004cb0e361bf04f58a6b148e08b853e8a4d107e49ac543926f20d6347868d848f09102ac46e40f320eee0e2473a8e80075433f0552125d24be2d7068c0d1d1df43d408288a060f381b7836d89bd13941f186cf8cec⟩,
⟨938,0x3f41f20e807282f016e0b0050024c0d2029,30,0x67a8cf71f3a3c2c51c883d0bfe17d877d0a221416296493692701a2e414468d90561eaa3d406cf8cec134a49ec68d126f24d649941c489ca⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨1501,0x4d825009303b01a00ce03e01b80c005200a,14,0x9f838c0006158c0e080ed0a980d0060b86de0f8c367c676057d⟩,
⟨517,0x19a3cbb03f41f20e807282f016e0a004981a4060029,45,0x4c1040a2ba816f923c1d72330878587ed147220f41d505ff0bec33885718c1716b81f1877d12630db626f411692861444282c52c926d24e0345c8288d1b1eaa3d406cf8cec134a49ec68d126f24d649941c489ca⟩,
⟨2713,0x1fa0f907403941780b7050024c102029,44,0x247a3c2067f8aa20ad617742a6020507b40f706740efa24c0498c3ce06db1416296486f90ec1eaa269493d8d1a04121a2c116926d24e0345c82892861a3649bc9359265071214e07a807c6137a27286cf8cec⟩,
⟨2713,0xfd07282f016e0a004982040f0029,32,0x42420f451b0fa9146a2a645528d180db626f44e5022d1a3428885058a5924da49c068b905121be4a1868d926f24d649941c4868b1ea01f186cf8cec⟩,
⟨2713,0x7e83941780b7050024c102029,28,0xbba180037e0a990d161f187a8079c0db626f44e50d9f19d808b45058a5924da49c068b905121be43b09430d1b24de49ac9328389⟩,
⟨517,0x3f41f20e807282f016e0a004981d80d2029,33,0x20507b40f70105869707544980931879c0db626f41168a0b14b249b49380d1720a24a1868d8ce8134a49ec68d126f24d649941c489ca1df43d406cf8cec⟩,
⟨523,0xfd07403941780b7050024c062029,48,0x192e3f586678f9d1e0248c4900922a19ea33d867f8cfe1c543a3467d90521a2428e430785eb0bae176434b87c61df441349350a221416296493692701a2e414468d90561eaa3d406cf8cec134a49ec68d126f24d649941c489ca⟩,
⟨517,0x1fa0f907403941780b7050024c0ec029,24,0xbba08143ce06db137a27286cf8cec045a282c52c926d24e0345c82890df21d84a1868d926f24d649941c4820b⟩,
⟨517,0xfd07c83a01ca0bc05b8280126029,36,0x1a4e15ac920854c1e10286c5510205041633806860efa0db626f45058a5924da49c068b905121be4a1868d90561eaa3d406cf8cec134a49ec68d126f24d649941c489ca⟩,
⟨517,0x7e83941780b7050024c0f0029,31,0x8482f5883d146c3ea451a8205154a34603e306db137a27286cf8cec045a34685110a0b14b249b49380d1720a2437c9430d1b24de49ac9328389⟩,
⟨517,0x3f41ca0bc05b8280126029,39,0x75841e81b5147015a810585eb0e5e178430006fc040a2a642be8d180dbc1b6c4de89ca0f8c367c676022d1a3428885058a5924da49c068b905121be45889430d1b24de49ac9328389⟩,
⟨523,0x3f41d00e505e02dc140093,52,0x15a81b8c7938abf1b2428e45578c071cce1fb43820c170f8c1e7036d89bd22ec4a187aa89a524f6272867f0d241c4c338068610561df43d406cf8cec155028702ea020514fc28885058a5924da49c068b927c1a363468937926b24ca0e248288d18⟩,
⟨517,0x1fa0e505e02dc140093,53,0xf27180e2b5067b06e31a1c2afc3ee8f2f14d44138105924a1550349050e0e260ba808147aa9056182e338068607c61df43d403ce06db137a367c676127c134a49ec68d09ca22ec4a1853f0a221416296493692701a2e414468d926f24d649941c48d18⟩,
⟨523,0xf907403941780b70540280126069,46,0x56c8cc2175833dc71891eb23c4349c8c1123f247849047858fa5147220f42ff85f616b83380686104d1444282c52c8d1b0ba849b49380d1720a241547aa0ce8134a49ec68d126f24d649941c489ca1df43d406cf8cec⟩,
⟨938,0x9b04a02000f907a03a01780b804981a00ce03e01b80c005200a,9,0x123d1a463c502b58aa20a9817746700d0c⟩,
⟨2588,0xf907282dc1600a5050024c0d0029,34,0x41e81d61e1606d467b856b1df41b783e3022d21be4a182be86db137a282c52c926d24e0345c8288d1b1ea83d406cf8cec134a49ec68d126f24d649941c489ca⟩,
⟨2588,0x1f20e807282f016e0b0050024c0d0029,24,0x1e281c4491e8cf61a4628706700d0c1df41b6c4de90551ea83d406cf8cec134a49ec68d126f24d649941c489ca⟩,
⟨523,0x7c83a01ca0bc05b82a0140093,33,0x69714380ea81058efa0f381b6c4de822d1416296486f90ec250c346c2ea126d24e0345c82890551ea83d406cf8cec134a49ec68d126f24d649941c489ca⟩,
⟨523,0x3941780b70540280126078,32,0x42417ac41e8a361f5228d41058aa51a301f1836d89bd1394367c676022d1a3428885058a5921be4a1868d926f24d649942ea126d24e0345c8288389⟩,
⟨523,0x1ca0bc05b82a0140093,26,0x39807e00c001bf010585d40dbc1b6c4de89ca0f8c367c6760a0b14b249b49380d1720a22b401028d1b24de49ac9328389⟩,
⟨1795,0x1ca0bc05b8280126078,33,0xfa50e0633a06840f5420aa29005528d181df43d4036d89bd1b3e33b05110a0b14b249b49380d1720a2346c4d2927b1a3449bc935926507122728713020b⟩,
⟨517,0xe505e02dc140093,55,0x1c2c6fb8aeb23b648d45f08ed420a62eac6718f9d0e0820f47338f5312b6217c5150a350e541cc03f00a980df81c0c713020b15a008145ae0efa1ea01b7836d89bd0f8c367c6760a0b14b249b49380d1720a2269493d8d1a139445889430d1b24de49ac9328389⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨523,0x7c83a01ca0b7050024c0d2029,49,0x993135c1df03f1121c15a849006858f9d1e163e9451c883d143217fc2fb0a1b1df41e705110a0b14b2269493d8d1a139445d89430f351e3c1fc83f887c61d6649b49380d1720a22b4079902051ea0367c6760d1b24de49ac9328389⟩,
⟨1795,0x7c83a01ca0b7050024c102029,39,0x34345510ad409f017743f1068b0a701e7036f06db137a27281168a0b14b249b49380d1720a2437c87612860eee3cd43f907c615a03cc81028f501b3e33b068d926f24d649941c4820b⟩,
⟨523,0x7c83a01ca0b7050024c0ec029,69,0x4a10ed210dc49210be120244d44b404af0750117046904290f040ef03ab074f15a8342c1c806a5147217a02f585dd1a28345868a879c0dbc08b493d8d1a1444437c876116f22ec4a183bb8f351e3c1fc83f887c61d662b4079902051ea015f436d89bd1394367c6760a0b14b249b49380d1720a2346c937926b24ca0e241058703⟩,
⟨523,0x3e41d00e505b8280126029,28,0x15a8343478a06fd1544082c77d06db137a27285058a5924da49c068b90511a3649bc935926507123cd43f902050f8c3d406cf8cec⟩,
⟨523,0x1ca0b7050024c0f0029,31,0x8482f5883d146c3ea451a820b154a34603e306db137a27286cf8cec045a34685110a0b14b249b49380d1720a2437c9430d1b24de49ac9328389⟩,
⟨523,0xe505b8280126029,27,0x1cc03f006000df8082c36f06db137a27283e30a0b14b249b49380d1720a22b4079902051ea0367c6760d1b24de49ac9328389⟩,
⟨1795,0x19a204e0260082021,3,0xf8424403dc⟩,
⟨2588,0x337409e04e0260082021,6,0x1e283e8091213043819260⟩,
⟨2713,0x1ac8d4d86781c20be050027c12608003f81d80ce03e,12,0x11a41df046009931bd8352c6760ce222ec4a1868d926f⟩,
⟨2724,0x6b235361f008003c41d00e105801fc0de067,5,0xfd611803b544690a67⟩,
⟨2735,0xd646a6c3e017e08003c41d00e105802bc10007f03b019c07c01f,7,0x3b547620fd61180138c3be0aa4⟩,
⟨2628,0xe505b8280126078,75,0x1d5834006e314722abc260820e09fa287054c923223582b5041e91c0237c3c245510fa512b638446740d07148834205200aa51df4498c3ce06de0db626f4116927c134a49ec68d09ca217043e48bb128614fc28885058a591a301ddc79a8e2f1b901fc83f887ec0f8c2b407990d1b24de49ac9328e420ba8082c759820524da49c068b905107123d406cf8cec⟩,
⟨517,0x7282dc140093,39,0x33f45150a350e601f8037e0ab2148817501058ad01d661fc47990e2f040a269493d8a0b1a363468937926b14b249941c48f50209a49b49380d1720a21b7836d89bd13941f186cf8cec⟩,
⟨523,0x37579a207282a014209303501980c0030,23,0x27704cc099e1afc0f7010485d6045c49ac9378a0b16b83d404de8d9f19d8152883609e9250c41448268a06⟩,
⟨523,0x1babcd103941500a104981980c0030,21,0x3dc1afc08244ca85c0044e082c4f4928616b83d40503104d24da49c068b9051137a367c676054a⟩,
⟨523,0xcd103941500a104981980c0030,13,0xa4714fa2934543906b041628405ae0d181a3a4144826925d⟩,
⟨372,0x6f5f5359d013383e41d00e505c02a014209303380f8060029,17,0xd7a07b8130c1048174045c080893590510db615283f50f500f8c367c676125f⟩,
⟨372,0x1bd7ce803e41d00e505c02a014209303000f8060029,32,0x35a077c24402df09860f706e28cb31bbc35f84d2926f02e82b8c60b8b5c1ea01b7836d89bd0f8c367c676054a24ba415c53f0a220416497c68c10b8⟩,
⟨372,0xdebe7401f20e807282e01500a1049818007c030,42,0x1814e01060db424402df09860f706e28cb31bbc35f84d2926f24d608882eb017421700d005718c1716b83d4093692701a2e414436f06db137a1f186cf8cec0a94497482b8a7e1444082c92f8d18⟩,
⟨372,0x67401f20e807282e01500a1049818007c030,35,0x6b40b883a10910130c1ee05d6045c37146ef0d7e040449ac4cf126f20d6346c9430174143a28881058b5c20a2281836f06db137a15283f50f500f8c367c676125f⟩,
⟨1231,0x1b24ce804601500a10498180062010,14,0x93789a524d632d826782e005903d4036d89bd1b3e33b092e925f⟩,
⟨2537,0x1babce803941500a104981980c0031,19,0x49bc9358a0b0bac170018204cf13d21f186cf8cec140c413493692701a2e414485c1286⟩,
⟨2537,0xdd5e7401ca0a8050824c0c0031,34,0xa7036d000612201ee009f1b8a35f84d2926f24d608882eb0304099e289c4f490b8250c0d0060b8f5024da49c068b90510dbc1b6c4de87c61b3e33b02a5125f⟩,
⟨2537,0x67401ca0a8050824c0c0031,20,0x62a0b7c9348cb324d62678937906b1a3627a45718c1716b81f187a80d9f19d8414492e925f⟩,
⟨372,0x33a00e807282e01500a104981e00c003e,24,0x412175811703dc24d635f8937899e1a344a185540aaa02e827a492f8b5c1a3034747a81051137a367c676054a⟩,
⟨2599,0x6f5f37426708003e41e80e805e02e013c09804982400ce03e01800a404000a,26,0x9c015a028c04f416f84c1000620a81ed03dc01dc0ea8104834015c6305c5ae12600dbc1f186cf8cec0afa1b6c86f90ec⟩,
⟨372,0xe807282e01500a104981e00c003e,46,0xc781d407420db426083da24ba0b141700304144e32cc6ef0d7e21702694943127b1416346c68d126f20aa49ac55285d414b208b4932817424c0498c93692701a2e414436f06db137a15283f507e80f8c3d406cf8cec⟩,
⟨1506,0x6c9334412807c83a41ca0a10498180060029,20,0x3be0b7c1ee0cb31afc269493781c30bc42b8c60b8b5c1ea0414436d89bd1b3e33b051a925d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨1506,0x37af9d007c83a41ca0a8050824c0f0060,43,0x6841b681f00910130c1ee02111b8a37786bf0a36134a3468937883d24d608882eb05e21f523d4093692701a2e414436f06db137a1f186cf8cec0a9428d450e905714fc288810589e924be346085c10df⟩,
⟨1506,0x1bd7ce803a41ca0a8050824c0f0060,21,0x2090bac08b81ee126b1afc49bc4cf0d1a155017885ae0d181ea041444de8d9f19d8152892f89e9⟩,
⟨1506,0x19d007483941500a104981e00c003e,39,0x6840b883a106da075824404c307b81758117083f1b8a37786bf126b1f5226789378aaa20d6346c94305e2143a288810589e924be2d7068e8f5020a2281836f06db137a1f186cf8cec⟩,
⟨372,0x7282e01500a104981e00c003e,32,0xbd6070c51b10df14444a180eb0a0b1a36346841e926f1f5249ac55285d414b208b493285e2146a05d068c07c624da49c068b90510db626f46cf8cec⟩,
⟨1506,0x1bd7cd1039416e09303c819c060029,14,0x1ee0d7e07ec178c3e30f5020a21e7036d89bd1394367c6760205⟩,
⟨1506,0x37af9d007282dc150093,49,0x3029c01f01d0836d09100b7c26183dc1b8a32cc6ef0d7e134a49bc93582220bac178885c034015c6305c5ae126d24e0345c82886de0db626f43e3054a02e81e7077d0f501b3e33b092e905714fc288810589e924be08144e50d18⟩,
⟨369,0x19d007282dc150093,38,0xd6817103a80e8424404c307b817581170dc51bbc35f8935899e24de41ac68d92860bc42874511020b13d2497c5ae0f5020a228183ce06de0db626f44e507c61b3e33b02a50205⟩,
⟨369,0x7282dc150093,44,0x6080b7c1ed05dd196635f81fb10ec21be269430006fc250c49ec5058d1b1a3449bc93585d414b208b4932817102e82b8c60b8b5c0f8c3be87a8126024c649b49380d1720a21e7036d89bd1394367c6760205⟩,
⟨372,0xf9074039416e093,23,0x1c3078a0e11247a46fc691905519c0343077d06db137a27283f507e60fd008143e30f501b3e33b07130171⟩,
⟨523,0x1babd9184001d00e505e02e015209304081e40e406a,11,0x342451c8ad415a01f743f087e00f8c367c6761051⟩,
⟨1506,0xdd5e7401d00e507002dc126030,47,0xa2850c82950b060b18237072f0c9412683ba04fd04161bf055401741a303be83ce06de0db626f42a507ea0fd008143e30f501b3e33b00b8925f21f245884ee0998132a2818836128620a249ac93789a524f626785ae09ca⟩,
⟨1506,0x6eaf3a00e507002dc126030,34,0x3ba04fd0e341f7437e0a6a1480178852409dc14fc26544cc127b133c2d7068c0a060f381b7836d89bd13941f186cf8cec0a9408140b8906c20a243e48b11286⟩,
⟨8,0x37af9d00708284126037,29,0x238043a0020002814e00f80e841b6848805be130c1ee0dc5196637786bf0ae3182e2d707a806de0f8c367c676054a24ba497c85c10c5⟩,
⟨124,0x1bd7d36674014209904980f806e031,8,0x986131c6bd0f501b3e33b02a5125f⟩,
⟨1223,0x1bd7cd103e01ca0e005e02e01600a904c024c10006703000f8078020,36,0x7420e1847d03e50d4a103c209895b080205d45f08201175220fc20606fc1550346082886de0db626f43e30d9f19d842e087c9162045c49ac93789a524f626785ae03dc⟩,
⟨372,0x7c839416e093,3,0x5d07408171⟩,
⟨1506,0x37579d007282dc126030,9,0x80bc44a1836d89bd1394367c6760205⟩,
⟨1507,0x1bd6dd4edf02000f807403941780b8054824c102079,10,0x6848a6b15a61f903ee87e11a3a1f186cf8cec⟩,
⟨2537,0x9300c8044014009,5,0x3027801541a00c17⟩,
⟨1506,0x19d007282dc126030,48,0x1d0029ac2f187dd035c27a424402df09860f7011700081b8a32cc6ef0d7e14fa49ac4cf0a8724de2aa88358d1e1a36178868c0d1d15c6305c5ae0efa20a21e7036d89bd13941fa83f402050f8c3d406cf8cec02e205d092e925f⟩,
⟨1223,0x67401f00e507002e01520a1049818007c031,28,0xf849ac26389dc24de41b0943099513302694835927b133c2d708288a060db626f42a507e60fd0497c34586850f8c3d406cf8cec⟩,
⟨1223,0xce8039416e093,59,0xca41a290b2072806884f586a513d2291c189022e14fa29349358a8724de2aa88358d1b06da0e84943048805be130c1ee00081b8a32cc6ef0d7e098e1a1434585e224ba497c1a00d181a3a2b8c60b8b5c1df43d408288a060f381b7836d89bd13941f186cf8cec0a9408140b88174⟩,
⟨1506,0x1bd7d3767444940e105082000f207603380f8070030,23,0xa2814a84c10b2028643048488058a1cbc3a7063009341dd027e87c624c0498c2a510f922c437786e28f50⟩,
⟨523,0xdd5ec8c2000e505e02e015209304081e40e406a,9,0xa6a04161f743e30d9f19d8414453f0d18⟩,
⟨1507,0xd37674734409c04c024c12007901f00dc062020,34,0x4b4034c1202103c352834804080c441b682df09100f7092e8d141a2c34545718c1716b81b78116927b1a3442e09430d1b24de49ac93286850f8c3d406cf8cec⟩,
⟨2599,0x34dd9d104e026012609003b019c07c037018808003e018,28,0x71805680b3800301161a9418882df078a0f681a00ae3182e2d7093012630dbc1f186cf8cec045a431487612861a3649bc9359265⟩,
⟨2628,0x2f013604001e40ce03e01c00dc02c015,6,0x2c8072f07180dec1bb06fc⟩,
⟨369,0x39416e093,58,0x100818f175639d4522095b06fe20f41d0840c144e13042f185e2041637146598dde1afc458887610b8134a1bf0511128624f6282c68d8d1a24de49ac5528a5924ca131c0ba01710fd01f983f5054a040a1b7836d89bd13941e70931926d24e0345c82887c61df43d406cf8cec⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨372,0x1bab07c82f016e0a8050024c102036,28,0x1c5237dc70f91d61a4647288e586ce211e3c247808ad015a81f583eb8ce019c434303e30efa02e226f47aa0f5020741b6c6cf8cec⟩,
⟨517,0x3e41d40b70500264126036,22,0x72886cb20263c189201041239446788cd0d8f19d233886860d181df405c47aa0f5020741b6c6cf8cec⟩,
⟨523,0x6eaf6459a207c82dc1500a004980f806c030,44,0x247c3c408d4095b1a4206606e9108f06f02b4051a84fd07f2075010403f007b80814244049602e819a82f985d6045c49ac9378afd1a342d7067007c61df449744de90b821f24a187aa0f5020741b6c6cf8cec⟩,
⟨372,0x6eaf3440f907502dc1500a004980f806c030,38,0x7288f080d9648f88e511a8234c34846e90488092c05d0568066a07f20ff478303dc208e08148360ce019c4343068c07c61df405c44de90f9250c3d507a8103a0db6367c676020b⟩,
⟨372,0x37579d007c82dc1500a004980f806c030,31,0x27206f184c309100f70265049607f214043eb05f315a017406830f2602e849b49380d1c24f6082c3e30f5024be26f481d06db1b3e33b087c9286⟩,
⟨523,0x6eaf4d80f807502f016e0a004982040e4036,35,0x302c74d8eb91bee47586cc11ca23963c1c82e86c720923c045238ad015a828dc55307d60fae1f503ea8ad8182e343068e87c61df43d400b889bd0db6367c6760a5b⟩,
⟨1223,0x9982500fd07c03a81780b8050027413209303c0194060029,17,0x83719c817d48ce01bb235008046908bb11ba4338067107c62074367c676055f⟩,
⟨1223,0xdd5e9b33a010007c03a816e0a004c824c10007801f00d8060029,35,0x1b006f18abf09861da42a304ca140a14043b70ad0098e27c85238aa61a3a3be80b8903a21be45bc52d866a1ea0122024b09bd0db617cc3e30d9f19d843e4943125f⟩,
⟨1506,0x6eaf53426605e02e014009d04c824c10007901f00c0052020,25,0x83f19c817e08ce01bb235008046908bb11ba4159456804fd0a02338067109bd2074437c87c92860be61f186cf8cec⟩,
⟨1728,0x4cc0b704f8274132093,7,0x27206f18f50137a40e86cf8cec⟩,
⟨1223,0x3757a9ace803e01d40b7050026412608001f00d8060029,24,0x1eaa131c56805e20a02132826186c01df440e8935866a1ea0122024b09bd0db617cc3e30d9f19d843e4943125f⟩,
⟨523,0x3757b22ce802dc1500a004980f806c030,77,0xed520bc1fb46640a370d961b1c17000d2246641048e50183000a46a48d302a50b2c057041b841911cc34840d9818f033a06606e90f550c9415941bc0a3515a013f40ea020807f20fc01ee04c709101258105866a0be617581170a5b24d649bc5438afd1a342d706700ce21a18346068e87c61df43d400b8925d24be26f481d06db1b3e33b085590b821be43e49430174⟩,
⟨1223,0x1b2307c03c81c8078,6,0x5070a2220b829e0554127d⟩,
⟨1506,0xdd5ec8f3a00ea05b828013209303c80f806c030,59,0x28c051c8a481daa137c7290f010fda1b2c3670a35154429f84e787cd0e541ca46728951246646708e511a9235046986908dd21eaa1dd056804fd0a02132826186c019c033886860efa207445883350f50091012583ea89bd0db61cd03e30d9f19d843e492f904720d84a1868c0171⟩,
⟨1506,0x6eaf6479d007502dc14009303c80f806c030,58,0x7570a39205228c07548a481814137c2618efc1e023af06f186ce249849088e511aa234c2a8869087cd0e5429f86e90f550ee81ca456804fd08320fe41f803dc0bc4345860b8ce019c4343068c0efa207445883350f50091012583ea89bd0db61cd03e30d9f19d843e4943125f⟩,
⟨372,0x1babce802dc1500a004980f806c030,37,0xaf70d8646e08cd01d7038e18109410a7e150c49bc935822b0ba041d482e0f261d903ab42f104c724da49c068e127b041605d05ae0d181df43d406cf8cec02e2497c86f9286⟩,
⟨370,0x3757b22ce803e416e0a8050024c06c030,40,0x2478472880986ce1e122b504ad84de02e428d426181d4041017583cc822e07b849ac102926f15fa34685ae0ce21a183be892e925f21704a183cf853302e81f187aa0f5020741b6c6cf8cec⟩,
⟨523,0x1babd9189983f019c07c83d81d40bc05c028013a09304001c80cc03c,25,0x9ff13b81da054f8a3612f22b4078990131ba4274c4c48d2119c034604de916f15643d507a8103a1b3e33b08361286⟩,
⟨423,0x1bd7d3667404cc0a804980fc03a019,17,0x192034e130c0ea05d60f3208b84de903a217014cc39987c61ea0367c676036d⟩,
⟨1728,0x375626612507f83f00ff07c83d81d00be05b820007801d,17,0xabf1e001da425289d4153e2b408098f141e103be84de916f250c3d507a8103a⟩,
⟨1948,0x1bd7074824c078030014808003a019,7,0x87411d820812ca28d4862836d⟩,
⟨1728,0x6eaf3a02660ff07e033c0f907b03a016e0a004e026012603f,18,0x3c30fa513a8256c3601013137a1e7c3c2876d0f8c3d507a8103a1b3e33b0244125f⟩,
⟨539,0x3757b7ed91e7404cc1fe0fc06781f20ea05b82a014009c04c024c07e030,32,0x4361020111083d14d81e707d6905a146a1b000d38488137a14cc3b687330f8c3d406cf8cec24da49c068e127b07b8497c783104720d84a1868c0171⟩,
⟨523,0x3757b23ce809983fc1f80cf06701f20ea05b82a014009804981c807e030,18,0x1058dc8043629f877d07850eda1f187a80d9f19d82890783104720d84a1868c0171⟩,
⟨523,0x37579d007c83a816e0a8050024c06c030,37,0xd2113a63cd436010131e2825944b7820b24a048f08d811a7239847288e711cb0d8a3c18823820520d8338068c0efa02e226f4943079f02e83d507a8103a0db6367c6760172⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨370,0x1babce803e416e0a8050024c06c030,65,0x25f09102230690817c0fd83f144e808f905be3b647f10cc514d818089410a3514fc071c54301d724de48c08d3119a24d61b1011585d020ea41b8836905c1e4c3b20756820b24da49c068e127b02e43d506700d1815c6305c5ae0efa02e2497492f89bd20741b6c85590df250c1e7c29981740f8c3d406cf8cec⟩,
⟨523,0x69b043a0ea05f02dc126036,9,0x6c72082472868c0efa1ea0367c6760171⟩,
⟨539,0x6701fa0e105e028013a093,4,0x1ba434846760ce0⟩,
⟨1728,0x6f5f6459d013308703fc0ff07c03d81780b7054028012603f,45,0xf271e7c1d2c4ea0cc30f2e2ba01ee01a80910086c7fb0d221bee34505ae0ce01a1826f43cf8f56234c475870f06410c14133426c84c30f3240e83e3017103ae46682eb125f045c49ac9378d1a1df43d406cf8cec⟩,
⟨1728,0x1babd91674016e0a8050024c06c030,55,0x3cfc7638d111d1c3c7879906c01e0e494082112432398472c36505960366075c8cd020b0aba19047ab060a15a8133426c84de098617583cc822e24d649bc57e8d1a16b833886860d181df405c492e925f20741b6c86f92860f3e1ccc0ba07c61ea0367c6760172⟩,
⟨1926,0x36c0e705f02dc126036,9,0xe530d941b386710d0c1df43d406cf8cec⟩,
⟨2506,0x1babd9186701d40e105e028013a09304001e40b0038,16,0x13f21c603e7871715a0262410d8d2119c01f186cf8cec22de1ca48b11286⟩,
⟨2574,0x37579d013308844381fe0cf06601f00ea07382f016e0a8050026412603f,33,0xff61e4e348879f0f071816387c56a0cbf197a13786fb84bf13aa27503cb8ae81a282d7060b8ce019c434303e30efa1ea005c44de903a1b3e33b03cf91d6⟩,
⟨2599,0x11c010007402800b,3,0x8e010e8221⟩,
⟨423,0x1babd91e7404cc22110e07f833c19807c03a81780b7054028012603f,54,0x48083bd12d01ca811d8a0900a803042e0000503ae289c9378153034649ac1b6837d034e0f7050704881394345068b0d15207442e086291620a661e143b687330f8c49b49380d1c24f62890823906c250c469c4a884c702e2346092f89bd1df43d406cf8cec⟩,
⟨423,0x6eaf6479d007c03a816e0a8050024c07e036,39,0x27e43e804a50e30122038b8ad01b903cc80d3872912a249408cf11b0239847288e711cb0f0c411c8360efa24be26f436d916222de4a183cf87850e661f187a80d9f19d8131c0b88d18⟩,
⟨370,0xdd5e74016e0a8050024c06c030,36,0x2504181053f01c7150c075c937919a24d61b1011585d020ea41707930ec81d5a069c93692701a38131c93d86c002e41e7c0ba10df250c346077d0f501b3e33b00b8925f⟩,
⟨372,0x6ea74d99d010e83e41ce0bc05b828012603e01b00c0052024,46,0x8d592410436404c2440acf12b612581fc81aa0fae43d485b0ad321b6437486f81b3098639442cb0f011bc61b2c10591ca19c4343077d05f31ea83d4081d0f0607e026f436d87c61b3e33b00ea03dc040a41d492f822e⟩,
⟨423,0xdd4edf03f019c07c83d81ce0e105e028013a09303901a80ca06101800a403200a,27,0x1f444ff90da159e29ac4e181ba0410416851a901313a62624690821b19c034742f989f80abe3d507a803f00f8c367c67601d4⟩,
⟨1728,0xdeb87e02000f907b024c0600290100074032008,11,0x256c80981980f3842e02f9849a0f8c367c676036d⟩,
⟨1948,0x6f5b753b7c0fc04001f20e705b824c102061,11,0x3c2082d0acf14d61f583ea0d1d0f8c367c6760f06⟩,
⟨372,0x3753b7cd3667401f20bc05b828012607201f00d8060029,41,0x101312b628d40cc01bb2168436c87a84960f381b001b68488034e48f08d301740be6157c4f90f541ea040e87831049148e296c68e817107e026f436d87c61b3e33b00ea03dc040a41d492f822e⟩,
⟨372,0x1ba9dbe69b33a00f905b828012607201f00d8060029,41,0x10b621ba068c0dd095b146a3c4c78a123c06da082c24407f11b903cd40ba01d407e00f7078302051ea83be87a8125f137a40e836d822e0be61f186cf8cec2092157c4f90a4720ea296c68e8171⟩,
⟨1728,0x1bd70db02dc12607903280d8060029,20,0xd962a882cb072f0ad8458886f8ce21a183be87a805f30faa26f436d87c61b3e33b050185fb⟩,
⟨2574,0x37adba9cd104a41c20bc05c028013a09303c81d00d006101f00e0060020,15,0x469c8cd821b12a22b3c3e6850122be43d486e10db0faa1f186cf8cec⟩,
⟨1728,0xdd4e68836c0bc05b828013a09303c819407c03601800a404000a,28,0xe5e140c5510bb10d960f702cb01d4040215b00dd8a0e19c4343077d0f50207417cc2af87d5137a1b6c3e30d9f19d8280c2fd86c0⟩,
⟨1728,0x3753a6cce808741780b7050024c0f206501f00d8060029,32,0xd962a882cb072f0ad8457886d90f5092c122036004ca0986378c10591ca19c4343077d0f5024be41d411705f30faa26f436d87c61b3e33b050185fb⟩,
⟨2574,0x66883300b8050024c0f206503080c005200a,13,0x10de22c2071839381d712a217cc3ea87c61b3e33b050185fb⟩,
⟨372,0x1baace802dc14009301f00d8060029,29,0x7f10d80082c8cd0a0e155405d03e30efa1ea0497c4de86db1b3e33b068f022e150e41ac4f90a471a3241d452d926b24de346c68e8171⟩,
⟨423,0xdd4edf334421c07c83d81ce0bc05c029014009303901a80ca03c01d00d806002e014807c03200a,28,0x250055c0d9818e21b442cc86a035e06da122054f81a71a44338068609bd20741b6c2f987c61b3e33b04fc055f234c48f00eb919a⟩,
⟨370,0x674016e0a8050024c06c030,56,0x374122c51a84881e28372079a81a707b8387878302051ea81904555060a141c075c26684d924784668261820b0f321db43cf81740abe41244f90a870be6291c83585d61a3208b852d907524d649bc68f0d1b02e440e84de86db1a3a1f1877d0f501b3e33b00b8925f⟩,
⟨372,0x3757a6c0db03e41ce0bc05b828013a093040818406e030,29,0xc51184e349c8d58e8e2482366027c0e521ca239288478d021e022b4056a076f0a681f583eb8ce01a183be87a806de0f8c367c6760f06⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨423,0x6eaf4d99a207c83d816e0a004982000c203e01b80c0052020,25,0x1240233c3c500eb8a351eb6423c0d8035315a01dd02b283780a0213f477d0f500dbc1f186cf8cec0e2443e4943022e⟩,
⟨1163,0x668846210007f83a81c00be05e02e014009f04e824c0c2021,7,0x37e02a491db233e3d406cf8cec⟩,
⟨1728,0x358c1cc0e503b01b80da062027412204c,3,0x3108442088e⟩,
⟨372,0xdd5e9b33a021d07c83a81780b7050027412606101f00dc060029,49,0xdf80a9247688ce11aa235034844c48769153e2b4078a0f082482122c55f8f3f1ca439447ae0d5019e2378c26185310994069c0ba0ce019c434303e30efa1ea0367c676125f22de4a188d611ca24244938783104102e234604ed0712⟩,
⟨372,0x6eaf4d99d010e83e41d40bc05b828012606101f00dc060029,42,0x7148df81a4e476c74712411b303c207290e511c943408780908f15a82b403eb850109ee125824a049a091005d06700d0c1df43d4092f86de0f8c367c67610f9250c4728783104102e234604ed0712⟩,
⟨423,0xdd5eb1c43a0f907503801780b7050024c102061,35,0x37e074d91db181449047250d981e103408780905d20c42b4056a0a6c0fac1f5c3ea0ad8182e34303e30efa1ea0367c67611ca1e0c41040b88a7e150c49ec68d0d18⟩,
⟨1353,0x11883d01780b7054028013a093,12,0x18a2388c6138d27235633806860efa1ea0367c6760171⟩,
⟨2713,0x6eaf539a6dce806d833c0f907382f016e0a8050027412608003080f8060020,39,0x14804b508480a4829b041e895b12ca394482d0f0c1e143c2092085491eb6423c56805011df43d4036f07c61b3e33b087c913c250c3c184ed071202e429f8543127b1a3449bc9358d18⟩,
⟨2737,0x6eaf3a021d07c83a81780b7054028013a09303080f8060029,55,0x17d42b609dc107a1f686c48a9f20263c507841241091639442cb0f5c1aa033c46f183dc09860fc02650a9919c4343077d0f5024be1b783e30d9f19d8437c836128624e0345c8d611ca24242890783104102e23460543127b1a34069c937926b02e827683890172⟩,
⟨372,0x37579d010e83e41d40bc05b82a014009303080f8060029,17,0x488092c2ac40d3926f24d605d092f86de0f8c367c67610f9250c27683890172⟩,
⟨372,0x1babce808741f20ea05e02dc1500a0049818407c030,71,0x220c621088c14c422784c48f650ed61da46c48a9f15a0404c78a0f08157e49048fc91e11e7e122c7290e511eb835406788de307b80b80261853107e00be82650a99091012580d3926f24d617580ba09da1a2834586710d0c1df43d4092e925f0dbc1f186cf8cec0e2405c887c916f250c49c068b91ac239447b8909124e1e0c41040b88d18⟩,
⟨423,0x1f907c83801780b7054028013a093,13,0xfbc211e3484690120d0a9246ac91e92411a2833b068b0ce0⟩,
⟨1163,0x1b23d4d07e025010007e83e41ec0ea05b824c0e406a01b80c005200a,13,0x212107e28d851a8f0c1e10423c68c0efa1ea0367c6760ab2⟩,
⟨2713,0x6eaf4d81b607c83d81d40e005e02dc1500a004e8264126081033018006e030,36,0xbea20fc2b60d890b2c404c6810a3615a81f783f10ad00916069c4ee126f1330269493d899e16b8346077d0f500dbc1f186cf8cec21be2ac8836128614b608b82eb0ad8⟩,
⟨2713,0x1babd36668836c0f9075039c1780b7054028013a093040818006e030,29,0xad41a041f887288ad02026086c92011a7233c466c6c78ce915320f70104853815b01f1877d0f501b3e33b0389128614483c1811705d6⟩,
⟨1163,0xd91ea683f012807e83e41ec0ea05b824c0e406a01b80c005200a,5,0x48b1eb63d406cf8cec⟩,
⟨2737,0xd4d66882500f906c824c0ca03801800a404c00a,8,0x1b120f7041f81d40bea06cc2b6055f⟩,
⟨2775,0x6f5f3a01b607c83d81d40e006c82dc126074032818007803701800a404200a,27,0x17d441f81c31b1201601ee000406b60fcc0b1858a0b2c2ac477d0f5024be1b783e30d9f19d8437c93789a524f626785ae055f⟩,
⟨2985,0x3647a9a09403e41d40e9073824c0e406a01b80c005200a,7,0x84841f8a361f5628d468c0ab2⟩,
⟨1163,0x6eaf4d99d010e83e41d40e005e02dc1500a004e824c07c030,48,0xad816582fd0d5014d01fcc8098ba915ae13f4502876e15a0122c4ee126f1330269493d81a7133c2d706710d0c1df43d4036f07c61b3e33b086f90f9156441b09430a241e0c296c11705d6153205d082081711a3047280b9125f⟩,
⟨2775,0x1babce808743f20f907503841780b7054028013a09304000c005200a,42,0x6780d941bee2afc261870b0ed21db81f403f30412262456803dc153e348410d8ce90a92476c8d5919f247c49046700d0c0f8c3be892f871202e445bc94311ca1e0c41040b88d181ea83d406cf8cec⟩,
⟨3317,0x19a20fc04a01fa0f907b03a81c20bc05b828013a09301b80c005200a,12,0x3ae070c8ce0a3523503c2010d8efa1ea83d406cf8cec⟩,
⟨3319,0x37af9d00db03e41ec0e106c82dc12603701800a404200a,23,0x6441ba81580366000c2cb00d103a80fcc1ee0d8f12b60d0060b8efa1ea0497c36f07c61b3e33b085c10df⟩,
⟨1163,0x3757a6cce808741f20ea05e02dc1500a004e824c07c030,45,0xd211312469c3b3119b15a8075c68101c3153e25947288a351e26404c67b84fd0edc2b4067a8ad71ea8122c54c85d6045c338077d0f5024be1b780b907c61b3e33b086f90f922de4a188e50f06208205c468c0174⟩,
⟨2002,0x6eaf5362310ff04001ec0ea07383841780b7054028013a093,37,0x105d1e7e3c0451c8ad4157e1f783f107670fa022884ee076e0fa426244460ad0153e3484690021b0a9246ac67007c61ea0367c676116f1a2e41b09430a24150c49ec68d126f⟩,
⟨2713,0x34db9a20fc04a01fa0f907b03a81c20b704980dc060029,17,0x1ed07b8070c41e8d8f146a3c307850f08211e3be89380d171ea83d406cf8cec⟩,
⟨2775,0x3757a6dce808743f00f9075038416e09304081f406e029,40,0x34c07b41d0883d07b83e946c7895b2026130c8310cf41e0229b056a07de0fc414e092f86de0f8c42e094312701a2e46b0783104102e23d507a80d9f19d829f8543127b1a3449bc9358d18⟩,
⟨3320,0x6f5f6a5a6dce808741f20ea070836416e09301b80c0052021,33,0x55f036616584ee01ed07e6089c41e83dc19ee3e946c78efa1ea0497c36f07c61b3e33b086f92701a2e47285120f06208205c468c0a8624f63468937926b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨2713,0xdd5e9b73a021d0fc07801f20ea05b828012606001f00dc060029,42,0x52406700fb420f45360a9f1f564168789901319f013f43b70ad715a02a6477d125f0dbc1f1886f90f920d84a189380d17249c3c1882081711ea826947a80d9f19d829f8543127b1a3449bc9358d18⟩,
⟨2775,0x6a734db9a208c03e41c20d904980dc04000a,9,0x83d041c3e946c7895b0dbc1f186cf8cec⟩,
⟨3320,0x6eaf4db9a20fc03e41ec0ea07082dc12608103500dc06000a,22,0x51b10130cd02b5c29c0d180f8c3be885c1286156449c068b8a8624f63468937926b1ea83d406cf8cec⟩,
⟨3321,0x1a6dce808743f011807c83a81d00e105e02dc1500a004e824c06e028,38,0x2418c4119e017386c90cf309860b80725070b07d00b9c1f983dc15ae363c8098f0819c034303e30efa24ba497c8e50f06208205c468c04a81ea83d406cf8cec044449b49380d17⟩,
⟨1163,0x1babce808741f20ea05e02dc1500a004e824c07c030,49,0x20d0986363c4ad8de30ce0354041e8a361ca23eac67c8a480444170054c9241243a1f4853f0f54150c269493d8d1a24de49ac2458ce21a183be87a80d9f19d8497c0b910b8250c2ac893692701a2e47289270f06208205c468c0174⟩,
⟨2002,0x1bd7075038016e093032818006e0300148074014008,18,0x5a800406b6058c2c509fb0366070c36f10df09341f186cf8cec24f626785ae055f⟩,
⟨3321,0xdd5e74043a0f9075038016e0a004981a80c003701800a403a00a,39,0x122425f04f71eb81fcc80992401b1220fc8cf03dc03ac075c0ea07d2175227709378998134a49ec4cf0b5c1df43d4092f86de21be41b09430a241e0c41040b88d1809341f186cf8cec⟩,
⟨3323,0x1bd7cd1099c13809804980c005200a,6,0x104870307b81f186cf8cec⟩,
⟨3321,0x1babd36674043a0f907502dc1500a004e024c0c0030,39,0x1d983f10ad40948340854f8ad012ca39447898f0a202649008cf0d8f19d233ec7aa0cf90bac08b852d8efa1ea01c480b9116f250c4728783104102e2346024d048824be1f186cf8cec⟩,
⟨3323,0xdebe6884ce09c04c024c060029,10,0x513836d19f61c0c1ee07c61b3e33b08628488⟩,
⟨2713,0x6eaf4db9d010e83e41d40b7050027012606001f00dc060029,15,0x2a6490d1240233846786748cfb24be1c4894309a524f63468937926b⟩,
⟨3324,0x3f210007e83e41d40bc05b82a0140093,20,0x1a1c37dc7980e291c56388c693908f19c0343077d0f501b3e33b00b8923e23b64904924923d⟩,
⟨1790,0x1babce808743f20f907502f016e0a8050024c07c030,58,0x4f482df035a330826186fe19e83c045360ad40fbc1f885680cfc15ae13f438183dc19d2467c9208ce215c6305c5ae125d0dbc42e087c9286156446b024d048824be1f187aa09a51ea0367c6760a7e150c49ec68d126f24d634602e00222153233e4245817402e449b49380d17⟩,
⟨372,0xdd5e74043a0f907502f016e0a8050024c07c030,45,0xd501ca2378c80984c31b1e122438184fd19f01bf811105c015323d504d2927b1a3449bc9358cf90934122024581741e0c41048e50ce21a18346077d0f5002e2497c36f01720f8c367c67610f9250c49b49380d17⟩,
⟨1163,0x21c07c83801780b7054028013a093,19,0x314470f0d22211e3ef06138d211a40345068b0ce01a183be87a80d9f19d805c48d3120c⟩,
⟨1790,0x375621c07c83801780b7054028012606101f00dc06001d,25,0xe291c3c34886fc108f15a82b403eb850109ee125824a0ce01a183be87a801710dbc43e494311d609341f186cf8cec⟩,
⟨1790,0x37579a210e03e41d40e005e02dc1500a004980f806e030,27,0x1f480eb85d6045c49ac4ee126f144826544cc09a5208e49ec4cf06fe0910122c5ae0d181df43d406cf8cec02e241b0943119a⟩,
⟨2002,0x37afa6cce808702000bc05b82a014009d04981f4060019,44,0x157e364c8d687690e96318054f875c198630e46910df71c3c378c62084c305c00fa0173853804121758117126919c4343077d0f5002e2497492f871202e445bc8eb0c27131234848d30ce00edc1f186cf8cec⟩,
⟨3325,0x3757b23cd1099c3300fc07502e014009303901980b803701800a403200a,17,0x7d013f227704bc8538038608240eb87c61ea0367c67610df22de41b09430ad0⟩,
⟨3325,0x6eaf6479a213387c033010007e03a81ce0cc05c0280126078039017009a03701800a403200c,35,0x330876a905d05c028d851c8ad4045e23e43ef07e20a7009643b408a2140a2770113021e044e33f468c0f5024ba42ac88c116f20d84a183b70ad00f8c367c6760a24⟩,
⟨2002,0x1babce808701f20ea07082f016e0a80500274126030,49,0x8a20fa0277067c02220b8033f47830a24150c411c93d8d1a111849bc93587d204f626245680c271a42348010d8ce01a301f1877d01710e2405c88b78ab220d84a1893692701a2e4698918123c1ea83d406cf8cec07b833a48cd125f⟩,
⟨372,0x6eaf3a00f907502f016e0a8050024c07c030,35,0x3468823926f1e0c49ac67c02220bac170027e849a19f61c0c24407d219d21bf891e119a02e834600b8925f0dbc1f186cf8cec0e2405c887c906c250c49b49380d17⟩,
⟨1790,0x37579d008003e41e80ea07002dc1500a004e024c0c0030,26,0x78a123c175233e42eb022e24d649bc783099513302694823927b133c2d7068c0efa1ea0367c676017102e4437c8361286⟩,
⟨2985,0xdd5e7401f20ea07002f016e0a80500274126030,78,0x4328873110a3dbc5e58d7417542f6463b0c391bee47688fb920823d447788ce11aa235246a0690889f14c426243b58769157e2a7c5680f3f1e28404c7840ded18c02ba47290e501ca2392825f84c315a813dc6a804d50dcc1db43c285330f3e45bc0ba12861a282d7068b0d1519c033886860efa1ea01b780b907c61b3e33b00d391ac239447b89270f062082122c0b88d18⟩,
⟨3320,0x3753b7cd4d668843a1f809404001f20ea05b824c10206503080e0060029,22,0x2cb0d0215621f608098f0820c229ac3ea0d1d0f8c3be87a80d9f19d84728783104102e23460117126b⟩,
⟨3325,0x1a9a0fc04a02000fd07c83d81d40b704980dc060029,13,0x1d6038620fc51a8f0c1e10423c77d0f501b3e33b0117126b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨3326,0x37afa9acd1099c3f010007c83d812606501e80dc060029,16,0x20262ac451a857a06a619283ba03780dbc1f186cf8cec045c49ac2af90df⟩,
⟨3320,0x37afba9dbe6a6b3a021d0fc04001f20ea05b824c0ca06101f00dc060029,30,0x8098ab11ca216586a80de30986132827e8cfe19f043e486f8ce21a183be87a8125f0dbc1f186cf8cec0e244728783104102e23460117126b⟩,
⟨3326,0xdeb6ea75359d00fc06d82000f907b03a016e09304001940c203e01b80c0052020,34,0x3a7874b09d019502618ad31df83af06f18d021aa016382bd05961562436c8b810f521e6140456790131e1033886860efa1ea0497c36f07c61b3e33b0117126b⟩,
⟨3326,0x1bd6dd4edf35359d00fc06d82000f9075039c16e0a804981c80ca06101f00dc060020,28,0xcea454433290db15a6192810908481a0413e841f8a6b1ca23eac82d0a3519fc34743e30efa1ea0367c6760f06045c1758935879c⟩,
⟨3320,0x6ea76f9ac6ce808743f010007c83a81c00b70540280126072032818407c030,60,0x10261dac0e7910922d421102fa81d621ba436841f8abf153e2ac46c4895b159e3cfc78a10131e1039487288596118435406f68cf11bc60f7025f84c30a620fc02650cfe0f3833e06710d0c1df43d4092f86de02e41f186cf8cec23584728909124e1e0c41040b88d18045c1758935926f⟩,
⟨3320,0x3753b7cd63674043a1f807c83a81c00b70540280126072032818407c030,33,0x10f50a0a436c86f856c0bf413282cb0a6b097c35407ac0f5c0fe633e06710d0c1a3a3be87a806de02e41f186cf8cec23943c1882081711a301758935926f⟩,
⟨2985,0x67401f20ea07002f016e0a80500274126030,60,0xed618ec8b50acf21b4437c55f8a9f15623cfc78a10131e103d707290e51097c354030b858d09aa1db43c2879f19f027c852385d6045c29f4526926b133c2a1c937906b1a3c346c5d48f06208249388e501a709162d706710d0c1a30347477d0f5002e2497492f86de02e41f186cf8cec⟩,
⟨3326,0x46210005f02f01700a004c824c12208f,8,0x17b237dc5d511db233e3d406cf8cec⟩,
⟨3331,0x37579d010e83e41d40e005b82a014009c049818007e030,6,0x93789a524d649ec67c878c⟩,
⟨3336,0x1bab0fc04001f20f6074038016e080030817804001d,8,0xa4612944ad8ad020263c2089e1286⟩,
⟨3331,0xdd5e74043a0f907503801780b70540280126030,68,0x4e425ec11e05a506da3a7c2528cfb07b834445680cfe19f849046840d03157e3cfc3290ae61ca439447250ded1326354063004bf208249389211189239446b05ae0ce21a18346077d01710e2449a893692701a2e4314943079f0f0a196027b8533093412205d4925f0dbc3d4026184d51e122b50373017402e41f186cf8cec⟩,
⟨1943,0xdd5e7403f01980c403e41d40b705882a014009c04980fc060029,60,0x150c277c9378a2424d6410810b061713e81f685138f08235a15742b3856a06ea28d463001b303862f6456d82011b122ea83cb8cfb16b8338868c0efa02e21c4886290df0f3e1e1437006580b1a49fc836128609ee14cc24d048824be1b787a804c309aa3c2456a06e602e41f186cf8cec⟩,
⟨1943,0x6eaf3a00f907503801780b70540280126030,57,0x63b0ed027702528ad014482a182d7108f153e411c93d8d221a343878937864124d616642eb05c00f2e37dc91e11d6233445f468184f70cb01b803c285330f3e45bc8360174250c2d706700d0c1a303be87a801710dbc05c893692701a2e12682440ba924be1f186cf8cec⟩,
⟨3331,0x6f5f753a6c0db03f01f20b7049818406e0300148090040008,12,0x1a0416583ec01b30360437c77d0f500dbc1f186cf8cec⟩,
⟨3341,0xea04981f40e406a032818407c03701800a403a008,15,0x70c4fc90db0fa243d487a04a50a021f5836f04940f8c367c67609f8⟩,
⟨3331,0x6ea74d81b607e03e416e09303e018406e0300148090040008,2,0x5678d03⟩,
⟨3320,0xce808741f20ea07002f016e0a8050024c07c030,39,0x33f07ad8d031a1a075c8cf924119f03be87a801721a3c12504cf048817521f186cf8cec045c157c4f90a4714fa34605268a8720d62d7092e925f1a3a05c42eb126b24de346c3cb91ca⟩,
⟨3326,0xcd107e42000be05e02dc1580a8050024c12208f01c00c8060029013009003a00a,22,0x1ab10da06da2a7c0d983dc1a46075c67f0e23233e48f49208ce01a183be87a8017109341f186cf8cec⟩,
⟨2793,0x674043a0f907503801780b70540280126030,71,0x1da4252916a159e436886f8a9f15623c508098cfe157e366079f8ae918143d706300e521ca2392832084be0986354030b86a70b1a13543c2879f19f049388e511ac182e33886860efa1ea01b780b9049a09102ea43e30d9f19d834784cf022e0abe27c82eb126b24de346c7831049148e29f468c0a4d150e41ac5ae079724ba497c68e8171⟩,
⟨3320,0x6f5f5359a213386601f20ea05c028013809303280dc060029,10,0x41f85f51b1233940e18cfb21be075c117126b⟩,
⟨1274,0x37adba9dbe07e01f20ea05b82a0126072035018407c03701800a403a008,23,0x13e882d0a350f383c307840f5b211e2b3c6868efa1ea0126824a07c61b3e33b04f90f062092291c68e8171⟩,
⟨1943,0x33a00f907503801780b70540280126030,53,0x7d10c761294567908f1a44387886d06410366185c2c6878509f433e00eb923c23342ba42af89f813e4291c2eb022e14fa2934935899e150e49bc8358d1e1a361e5c2440ba916b833806860d181a3a3be87a8017124ba497c36f07c61b3e33b03890172⟩,
⟨2793,0x37af9d013386d81ec0b804980e00600290120064014008,5,0x59607e606cc10490df⟩,
⟨2985,0x37adba9dbe070031810006602f016e0a0049823410207d,15,0x30f86610c531bee3c045358ad30fbc1f8868e87c61df43d406cf8cec⟩,
⟨3326,0xce808743f20f907502f016e0a80500274126030,63,0x16581f981b309fa436887a07d1175222883b70acf15d2262444703dc184e348469001d719d2476c8c411ab233e33f09208ce01df41b783e307121ea83d406cf8cec2394289078310411a3c08b82af89f2148e29f468c0a4d150e41ac5ae125d24be34740b885d624d649bc68d81740dd846b00b90797⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨3331,0x353412807c83a81d20e704980dc060029,7,0x75841f81c31f5628d4117126b⟩,
⟨3319,0x37afa9ace807e036c0f9075039c1c20b704980dc060029,20,0x107e083867b8fa51b1e256c8098d0321be42e092f86de0f8c3d507a80d9f19d83c18117126b⟩,
⟨3317,0x1a9acd107e01fa0f907b03a81c20bc05b828013a09301b80c0052020,19,0x83885b083f1b1e256c86e8f0c1e1433d48478efa0dbc1f187aa0f501b3e33b0117126b⟩,
⟨3341,0x37adba9dbe6a6b3a021d0fc03e41d40e105b824c10207d03280e0060029,35,0x42d810690dd107e2ac47d28d8f12b6404c2cb04c320c2340867a0f0114d62b4c3ef07e21a3a1f1877d125f1ea83d406cf8cec23584728783104102e23460117126b⟩,
⟨3317,0x6ea76f9a9ace808743f00f907503841780b7050027412606501b80c0052020,32,0x107e08387d28d8f12b6404c68190b421b643d427e876e1a1a2b3c67a925f0dbc1f187aa0f501b3e33b037611ac1e0c08b89358cf7208205c468c11ca⟩,
⟨3346,0x33a01f80db03f41f20e707082dc126021,13,0x3dc07e6363c7288f0a1e103be892f8f541ea0367c6760f06⟩,
⟨4183,0x1a9ace807e036c12807c83d81d40e707082e012606501b80c0052021,16,0x7e616581ee0ab11b1e404c681925f0dbc1f187aa0f501b3e33b0117126b⟩,
⟨4609,0x1b7cd6307e02e00f907b039c1c20bc050027413209304001f40ca030,22,0x339884313fe223841f8a6b1a403eac82d0a35234e404c8cd8d8f19d2338068e8f541ea0367c676126f⟩,
⟨3315,0x674043a0f907502f016e0a80500274126030,59,0x31042418c0a19e036486798e4a0e16130c17003f307d00b9c1ee120122a2436c82b8acf1a2414e067a8cf719fc12a060b8ce01a181f1877d0f541ea0367c67611ca1e0c410468f05d624d649bc68d89f2148e29f468c0a4d150e41ac5ae01740dd846b00b9079724ba497c68e8171⟩,
⟨3317,0x2dc0e803c01c00dc04e0240100064028008,5,0x10b606b2063c2c503b0⟩,
⟨3326,0xdd4ea6b3441f907c83a81c20bc05b82a014009c049819406e030,33,0x18e076842d81ab10dd21b406cc67a8a0506da2b3c38183dc19f0075c674919f19f8490477d06de0e243d507a8022e0abe1758935849a09101f186cf8cec⟩,
⟨2737,0x3753b7cd4d674043a1f809403e41d40e105b824c0ca03701800a404001d,33,0x35606da43d02c503dc09fa2ac46c78d0d140a404c5678d0319fa497c36f0f541ea01bb08d60f06045c49ac2af849a0f8c367c6760cf7208205c468c11ca⟩,
⟨2737,0x1ba9dbe6a6b3a021d0fc03e41d40e105b824c0ca03701800a404001d,34,0x107083f1b1e256c7860f0a211e2b3c68684fd21ea42d886d90dd15623be892f86de1ea83d4037611ac1e0c08b8935849a0f8c367c6760cf7208205c468c11ca⟩,
⟨2737,0x33a021d07c83a81780b70540280126030,45,0xd501ca2378c80984c31b1e12243818ab119fc122067989f2148e175853e8a4d24d62a1c937906b1a3c346c0ba0f060dd841048e511ac16b833886860d181a3a1f1877d017124ba497c0b90f540f2e3d406cf8cec⟩,
⟨2985,0xdd4edf038018c08003f01980bc05b828012608d03901a80ca05c02680f806e030014808003200a,14,0x87a07d109fa22885d4876e159e082436f07c61b3e33b038909f8⟩,
⟨2985,0x67401f20ea05e02dc1500a004e824c060029,62,0x3e88acf21b4437c0e188a10bf429ac6610df71bc6130c17003e805ce14e05d489f813e4075c523822e14fa2934935878c150e49bc4c4888e20d6347868d821b184e348469007d216b8338068c0d1d0f8c3be80b8925d13b41c480b90f541ea0367c6761183234c47581ee0ce923342ac43cb925f⟩,
⟨3315,0xd4d66883f010007e83e41ec0ea05b826012603701800a4040008,14,0x85b017521ba256c67e8f0a1df43d4036f07c61b3e33b0117126b⟩,
⟨2985,0x33a00f907502f016e0a8050024c060029,54,0xc703b4216c0d5886e90da036633d45028acf19e63c182af904913e4075c523822e14fa29349358a8724de41ac68f0d1b250c0db424d0cfb0e0612205d48b5c1a30347477d017124ba1b783e3071202e43d507a80d9f19d848f01ee0ce923342ac43cb925f⟩,
⟨372,0x19d007c83a81780b70540280126030,35,0x6384f4836d05be122037503b621701f480ba12861a3649bc93582220bac2ea41ee0ce923342ac43cb926d24e0345c5718c1716b8497492f86de02e41f186cf8cec⟩,
⟨1770,0x33a00f907002f016e0a80500274126030,36,0x1bc611ac26184ca09fa1b9856a0d0215ee46e08e507d6091626945ae0efa1ea01b780b90ec820b841d887c92860edc2b4068d926f24d641d468301740f8c367c67604a8⟩,
⟨1943,0xd9186641d60e105e02dc1500a004e824c10007d,40,0x14d8228c6628768153e30fc4c4888c1a4c309c6908d202466387c8d39184233c46748cd8ce01a183be87a801711d5a347053f0a8620ec34608b792861a3649bc93590750edc1f186cf8cec⟩,
⟨1011,0x33a021d07c82f016e0a80500274126030,62,0x5360cb005c01c443010a3505ce0fcc0e383dc03ae33a43cb84fd0fc42b506810af70dd846e08e511ac1df405c436f017220b841b457e8b5c24ba497c2e8022b24da49c068e0ec81d5a3c9886f90f9250c1db85680d1b1a0c1f189410a7e150c49bc935907520ec05d068c0f540dd43d406cf8cec⟩,
⟨1011,0x19d007c82f016e0a80500274126030,45,0xa6c198a180861f81c7184e34800eb9230234c46688c183f30dd4338077d0f501b3e33b00b8905c15fa2d7092e925f0ba008ac93692701a383b207568f2621be4a1868d928214fc2a18937926b20ea41d80ba0d18⟩,
⟨1770,0x3649ac7cd103e81f20ee07002e816e0ae056028012607d01b80c005201d,36,0x3ae06cc8cf855d24a6188079f8f090ca22b503a6058d0cb01b983cf84fc0a0213dc3eb0494134a3be87a806de045649b49380d1c21be43e49430d1b0edc1f186cf8cec⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨372,0xce803e41780b70540280126030,69,0x77c14c82a885360d50198a264c6f182e0097e130c176848909fa1f8856a0d0215ee1bb091991b8239446b08ce919a19d21ba867d848807e61db88bb10f90ba029f8568128624da2a1868d927024de34709358d0615fa41d883a907020dc41707930ec81d5a05d05ae0ce21a18346077d0f5024ba497c36f07c61b3e33b03890172⟩,
⟨1011,0x6eaf3a00f9075038016e0a8050024c060029,38,0x2b609dc146a2890679104709862b503e985f20b1a135437309bf094a1f5833510df0dfc2b4083612861a3005c436f01721e6a3cc83f907f10f8c12206e401741ea0367c676125f⟩,
⟨1011,0x33a00f9075038016e0a8050024c060029,59,0x2b4c79f86e620b213e878a0cf803ae3444928123c233c490c8e611ca239c472c6a80e4a1e0c41244f90a471d1c08b853e8a4d24d62678543926f20d6347868d83f316b833886860d181a3a3be80b8925d0e2405c879a8f321d423c783f907f10f8c12206e401741ea0367c676125f⟩,
⟨1011,0x19d007c83a81c00b70540280126030,47,0x18ec2cc87d009f8277024a04a50fac45bc87c8a24150c1bf85681286208e49ec68d8d1a24de19989358a490b9c17582e003f324da49c068b8d1802e21b780b90f351e643a8478f07f20f8c12206e401741ea0367c676125f⟩,
⟨1011,0xce803e41c00b70540280126030,26,0x37505d015a049b468d927024de3470935907620ea41c08370ec807e605c87990ea11e3c12206e401741ea0367c676125f⟩,
⟨1274,0x37579d007c83a816e0a8050024c060029,18,0x54c86ec19f246b08cd0ce919f64a1892f8dc802e83d406cf8cec13b40fcc3890172⟩,
⟨1274,0x19d007c83a816e0a8050024c060029,52,0x216c43740ba8d0312b61c0c78a0f1303ae33a491e119e239447386a80e4a1e0c41245238e8e045c29f4526926b150e49bc8358d1b09f42d706710d0c1a30347477d017124ba497c36f01721e6a3a846e40f1e0fe41fc40ba07c61ea0367c67603f3⟩,
⟨1274,0xce803e41d40b70540280126030,46,0x56b87031e2633a491e119e239447386a810b81c943c1894310471a363468937926b1492173811105d60b8013e893692701a2e33886860d181df405c492f81721e6a3a846e40f1e0fe41fc40ba07c61ea0367c67603f3⟩,
⟨372,0x67401f20b70540280126030,69,0xa050ed227a03f109700948177456a0965146a2a886810f101e262bdc3761240237047288d6119e2334363c674928219f645bc87610df0456174053f0ad0250c49b45430d1b24e049bc68e126b15fa41d883a905c1d9013e81f984880fe43c786e40ea11e643cd43bb817416b834603e30efa1ea0367c676017124ba497c3890172⟩,
⟨1011,0x1babd91e9b04ce0ea04982000f207203300dc060029,19,0x58c2a580030bf6157c07b89dc045c296c1a00c171ea01b783e30d9f19d841b086f9286⟩,
⟨1274,0x22c0e004001fe0fd07883a81ce0e005e02dc140093,12,0x1b30304c82e8df81e0e3c0460b8d0c1df43d406cf8cec⟩,
⟨1501,0x6eaf6460fe07502000f2072033010406e029,12,0xbf61cbc4ee0a090dfe1bcc56a06de20d845888bb1286⟩,
⟨1770,0x8742000ff07e83d81e20ee07503a017c0bc05c02b8140093,13,0x123323b23b686fb8eae1d3630286cc0c171a183d406cf8cec⟩,
⟨1790,0x6eaf6460fc07502000f207202c0104070029,6,0x2fd87180e2e45889430ad0⟩,
⟨1943,0xdd5ec8c43a10007f83d81e20ee07503a017c0bc05c02b814009304001e40e406601c00c0052026,19,0x15b04fc89dc0ed61db85048ad00fb61ba855f8f3f0f8c367c676106c21be45bc943124e⟩,
⟨2002,0x1babd6388741f00ea07002f016e0a004980dc060029,37,0xf5a0f2e394472505961aa041747838f010bba179453f07d5150c2694263927b1a3433886860efa1ea01b783e30d9f19d81c4886f90f922aa458894311ca144841040b88d18⟩,
⟨2713,0x6f5f3a01b60cc03d81c00b7054028013a09303a80c005200a,19,0x339890583dc0a922ba454f856a0dbc1f18389017202e837200eb925f1df43d406cf8cec⟩,
⟨2713,0xdd5e74043a19808003f41ec0f1075038016e0a8050027412608003c8160060029,35,0x39283750d5020ba3c0456a06ff0e542a646710d0c0dbc1f188b111ca208205c468c0a350386075c92f822e24d649bc3e90dc802e83be87a80d9f19d8437c9430172⟩,
⟨2713,0x1babda7ec8b3a021d0cc04001fa0ea07002dc1500a004e824c060029,44,0x9fa13542650774097c1ca8783871115442a6451e06010386075c4a88efa24be1b7886f90f922c44a188208171045c29f85438d180faa2a985238a5b24d649bc3e90dc81ea005c80ba099e16b81f186cf8cec⟩,
⟨2737,0x1a6cce8087438017e08003f81ec0e707002f81780b7050024c11a08003f81d80c203e,17,0xd92157e3a383bf8c531c9413a06fb8d50097c33886860efa1ea0367c67611ca⟩,
⟨2793,0x1babd36674044821d0e004001fc0f6075038016e0a004e824c11a079030817009a037,30,0x190052105be13a02650c41098630406f18ab10dfe1b9856a0ae3182e2d7092e925f1b903d4089e1176250c41040b88d180faa1f186cf8cec⟩,
⟨2793,0x1babd36674044821d0e004001fa0f6075038016e0a004e824c11a079030817009a037,21,0xd98181439487250c531aa037e07808ae9182e33886860efa1b903d406cf8cec239441040b88d18⟩,
⟨2713,0xdd5ed3f6459d010e84001fa0ea07002dc1500a004e824c060029,63,0x33845fe0abf12b630f83bf83dc0a46314c27403e609aa132856a0df7097c3c1c3888aa215d226244470c271a4234808ed11a7230846708cf119b15321f545530a47182e33806710d0c1df4497c36f07c6217044f08b11176250c41040b88d1814b649ac93787d21b903d406cf8cec02e805c84cf0b5c⟩,
⟨2985,0x37afa6ccd106601f00ea05b828012606503080dc060029,27,0x2fa46728baa07b802d0002835b0c9420dc0b1858a0af427ec2fa81b30386075c5070efa1ea01b783e30d9f19d8437c117055f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨3314,0xdd5ec8845810007e83e01d40e707002f016e0a004982040f006a,13,0x4fa15a828dc3eb87d41a3a1f186cf8cec150e26785ae11da⟩,
⟨3315,0x6f5f4d99d010e86641fc0f607503801980be05b82a014009304001fc0f006102e00c0052024,29,0x837179c256c0eb02010a4606c07280e5109d013286a804be1a28338868607c61df43d406cf8cec02e405d089e11ca208205c468c022e⟩,
⟨3315,0x37579d010e83f81ec0ea07002dc1500a004e824c1000780328184060029,39,0xc8029082df09d0132862084c31820378c6798ad415c6305c5ae07c624ba44f02af919c184e223869009891a42469c8cd8ba924d649bc3e9128602e805c892f8dc81ea0367c6760ce0⟩,
⟨3315,0xdd5ec8b3a021d08003f41ec0ea07002dc1500a004e824c060029,51,0x15b02fd0596140e354027d0f0119e633c85748ce21a183be836f07c621be472851210411a30296c543919c23b44678613888e1a40262469091a723362ea44f90a991a3a05c44cf0b5c24d649bc3e9128602e805c892f8dc81ea0367c6760ce0⟩,
⟨2713,0x6eaf6459d010e84001fa0ea07002dc1500a004e824c060029,55,0x20dc5e705db12b60758100864a0a4606c027e87d709d013542650ad4097c3c1c7c8905b0e2233cc4c48d211a40469c8cd8ba90abe27c854c8d1419c0347492f86de0f8c437c87c913c250c41040b88d18045c49ac93787d21b903d406cf8cec02e805c84cf0b5c⟩,
⟨3315,0x37afa9acd106601f00ea05b828012607d03080dc060029,33,0xbe919ca2ea81ee03f90f2620fc39505f8153025445530a4713e4070c5d481d71a3a3be87a801710dbc1c4886f90f922c4296c117126b0fac1f186cf8cec⟩,
⟨2713,0x3757b22ce808742000ea07002dc1500a004e824c060029,24,0x1f783484690120d234e466c6798ad01532267868a0b5c1a2c338092f928624de1f486e40f501b3e33b00ba0172⟩,
⟨1011,0x1babd91eb1b3a021d08003a81c00b7050027412607903080dc060029,53,0x4e80efc1b9825f0ad40e2213e85748fbc131222386138d211a40476890691a7147a46708cf119b0c022544397872915102a101f987d51a2834586700efa24be1b783e307121b903d406cf8cec22c445d8504906c250c289082081711a30296c935926f⟩,
⟨1011,0x1babce808742000ea07002dc1500a004e824c060029,38,0x1816300b015b01aa01c60bf6157c4ee099807e62824263927b15322d701a00c170dbc1f1883610df250c289082081711a30296c117126b24de1f486e40f501b3e33b00ba0172⟩,
⟨2713,0x6eaf6fda9acd106602020f807502dc14009303080dc060029,22,0x3008a3c154c3d645238ad013e4070c6798ba903ae347477d0f501b3e33b00b890df250c296c117126b⟩,
⟨2793,0x11084041c00b7054028013a093,20,0x18a2387c691902f1f78309c6908d20241a469c68a0d1619c0343077d01711b903d406cf8cec⟩,
⟨1011,0xdd5e74043a0ea07002dc1500a004e824c060029,28,0x7ca0fc01f402091aee0f70673120723362ba41f9822e24d649bc3e90d141a2a1f1877d125f0e2405c80ba0dc81ea0367c6761286⟩,
⟨2002,0x1bd713383e01d40e404980a403200b,16,0x149029f81fc0a86098e49ec68d126f24d608b81138d180f8c3d406cf8cec⟩,
⟨1011,0x6eaf3a00ea07002dc1500a004e824c060029,24,0x7ca0fa01f802090fa435dc1ee0ce6240c46681f992861a2834543e30efa1ea0367c676017124be1c480b90174⟩,
⟨2002,0x1bd705b82000f206501c00dc060029,7,0x1638397856c22c4437c2fd8a03⟩,
⟨2737,0x6ea74d99d008003f81ec0e707002f016e0a004982340f206503080dc060029,33,0x4ca09fa130c3250de30bb62ac487c10dc22e045848af915c0e5e1bfc3730ad30bf6280c8cd11da233c2838117125f1df43d403e907d50dbc1f186cf8cec⟩,
⟨2737,0x6ea74d99d008003f41ec0e707002f016e0a004982340f206503080dc060029,22,0x6cc0e8e1ca439286298d501bf03c045588ce21a1847288cd11da233c2838117125f1df43d406cf8cec⟩,
⟨1011,0x33a00ea07002dc1500a004e824c060029,63,0x18c030505db09fa13f087c10dc09aa13288b0915f097c1cbc783871115442ac47de0c271a423480574920d234e466c8cd0a030bf6283882489f2148e08b853e8a4d24d61f544cf0a8724de2aa88358d1e1a360fcc68a0b5c1a2c338068c0d1d1df405c492e925f0dbc05c83e301741b903d406cf8cec⟩,
⟨1832,0xdd5ec8c43a10007503241780b7050024c10007903901a80b0037,42,0x3b5876e15a01ba87250abf1aa03cfc780905d15a828e437f8aa213f228c0394072a0e4e33886860efa1ea01b783e30d9f19d849f08b1116f250c27705048a24208e05c45248a4814fc34608e5124e⟩,
⟨2737,0x5f82f014c06601fc0f207403281840b805b026810406e00c,11,0x948438081213f21dfc397896d0dfe1b9836f07d5⟩,
⟨1274,0x6a6f34421d08003a81c00c905b828013a09303c81a806e030,55,0x19cc4508896146028e427d0ad4156209ec7de09891118309c6908d2023b448348d38968233c466c4a909510e50345068b0ce01df4345c6e40f500faa26943e30d9f19d844608aa916222ec4a1868d89dc1412289082381711492292053f0a8624f634689378d18⟩,
⟨2737,0x3757b23cd1099c2020f8075038016e0a805002741260720350184070030,32,0x1eb22b4051c83f90f2628c01ee072a0e4e33984a8920723362ba477d0f500faa1f186cf8cec21f245889430a091448411c26381711492292053f0d18⟩,
⟨1011,0x19d0075038016e0a80500274126030,52,0x6f00d1027e83f0077c1e4c1ee072a19cc2544903119a09f42ac441e871d141227708b110f9217028903ea8a86134a4a1882384c724f6346c68d126f24d629242eb05c007e6346077d0f5002e2497c36f07c61b3e33b0389017202e849b49380d17⟩,
⟨2737,0x6eaf64422c08003e01d40e707002f016e0a004982040f0061,10,0x5680cf20fac1f186cf8cec14b649ac9378d1a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨2737,0xdd5ec8b3a0100075039c1c00bc05b82a014009303c0184060029,52,0x198428dc5730c800bf437b4630056c097e130c56a0df70b1a1354373079f092c2ac45ae0ce20dbc1f1824410df21f246b88c591d819ce33ec1f987121df43d406cf8cec150e46785d489f2148e2a9852d8d1d02e24a18935926f1a3405d00b9125f⟩,
⟨1522,0x3757b22ce802f416e09303080dc060029,8,0xbe419a87a8125f0dbc1f186cf8cec⟩,
⟨2737,0x3757b22ce804001d40e707002dc1500a00498184060029,55,0x28f0661060115cc32002a58ded18c0157425f84c315a837dc4f906170b1a1354373079f0fa412583ea8ab116b8338868e81710dbc1f1824410df21f246b88c591d819ce33ec1f992860e24497c0ba0efa1ea0367c6760a7e150e346052d926b24de34682f90172⟩,
⟨2713,0x1babdbf6a6b34410107c03a81780b7054028012606101b80c005201d,25,0xd231fee387c7ae864115a8185c373119b092c2a6456c0d1419c0343077d0f5002e21b783e30d9f19d843e4943126b⟩,
⟨2985,0x7c03a81cc0e005b8280132093,11,0x3398903919f2084411868c0efa1ea0367c6760171⟩,
⟨1522,0xdd5ec8b3a00ea07002dc1500a00498184060029,17,0xa9914fc49bc55885f2150e346868c0488175233ec1f992860e2405c892f8174⟩,
⟨2713,0x44810007f83e01d40ce05f02f016e0a8050026412608f,25,0xd231fee387c793919b1b282ea86060bd9197a2b986400df71a282d7060b8ce01a183be87a80d9f19d805c48c591d8⟩,
⟨2713,0x44810007f83e01d40e706702f816e0a8050026412608f,15,0x3b1c79f8c0c1a223c787508f321532305c7a80d9f19d849109280f07⟩,
⟨1522,0x6eaf3a00ea07002dc1500a00498184060029,44,0xc0228f439807db1eba3d6854c8ded18c012fc2618ad40dd21354373079f13d812583e907d5098e17c86710d1802e21b783e3048821f246b86738efa1ea0367c6760a24175233ec1f992860e2405c892f8174⟩,
⟨1522,0x37579d0075038016e0a8050024c060029,40,0x6058c05a856c06a608b82fd855f24d62770504926f133026544d284c724f626782f90a24175233ec5ae0340182e34600b886de0f8c367c676071202e405d024403f324be41b086f9286⟩,
⟨1522,0x1babce803a81c00b70540280126030,65,0xa991bda318079d924e235841748ce119a07b828e44a88f0707001f6439506e709862b5037483b609aa1b983cf8a48141212584ee0a7e092828903ea8a86134a411c263927b1a3449bc93585d60b8017c88b110f9217041b09430ce21a303be87a801710dbc05c83e30d9f19d805d093692701a2e12201f9925f⟩,
⟨2713,0x7f03c81d00d006102080dc06001d,8,0x22bc43d439784960dfe1b9836f07d5⟩,
⟨1011,0xce803a81c00b70540280126030,55,0x1ba4397849622be43d486e10db0ad816586a80f071e022b4c54c91ca233428383e90a030bf641244f90a470bac08b853e8a4d24d61f544cf0a8724de2aa88358d1e1a3617c824403f316b833886860d181a3a3be87a8017124ba497c36f01720f8c367c6760174⟩,
⟨1011,0x67401c00b70540280126030,34,0x4f412820fa417842e80a7e0faa4a189368a86134a346c938126f098e34709358afd20ec41d482e0f2607e62d7068c017124ba497c36f01720f8c367c6760174⟩,
⟨1522,0xcd106602500f807503841700a004c824c0f006501b80c005200a,5,0x5f5038620dc0eb8ce4⟩,
⟨2574,0x11083e01c20b7054028013a093,16,0x18a2387c6918ff70436309c8d38d1419c0343077d01711b903d406cf8cec⟩,
⟨1522,0x37afa6ccd106601f00ea07082dc14009303c00dc060029,25,0x501aa058c2c509fb07b806cc0e185f203ae3be87a806de0f8c367c67610df045c157c4f90a47154c296c68e8171⟩,
⟨2737,0x11487803881b608003f41f00f1075039c1c20b7050026412607803481940c0029,21,0xea81a023e447c80e501ebc3dc07e589ad1f3a362041b85f5146a3be87a80d9f19d805c48f59233⟩,
⟨2737,0x3757b2211487803881b608003e01d40e707082dc14009904982040fe07801b80c005201d,41,0x989047826b402a00b51f3a3620002883702c607582b601c3156228dc56807df0fc41b784ed0712218a437c9430a87045c27c85238aa614b649ac9378d1a1a3a05c424d05381ea01f186cf8cec⟩,
⟨2985,0x6c8b3a012807c03a81ce0e1053826412607803280e0060029,20,0x176e362041b8a37040217d42fd01b30ad83940728859619c434745438a5b24d649bc68d055f⟩,
⟨3314,0x36c0ff07382dc14c093,9,0xd501e0e3c046710d0c1df43d406cf8cec⟩,
⟨2737,0x1babd9167402000ea07382dc1500a004981e0060029,64,0x19e036506fb8ca1157e1dfc5510d501326378c17004bf09860bb424484fd15622b506790ba9093433ec244121a23b428388ee91ca235846708cf119d233646682f909f2148e2a986710d0c1a3a3be87a8017124ba497c36f07c61b3e33b00ba10df21f245d8943078c13b40fcc389017214b649ac9378d1a⟩,
⟨2985,0x37afb4fd9167402000ea05b82a014009d04981e4060029,40,0x1bee378c66104c305c00fa0173820907b8339051e083f0c0217e00e181d723ae466c5070dc80f8c3be87a80d9f19d8497492f871202e405d01f990df14fc2a1c68c0a5b045c49ac9378d1a⟩,
⟨3315,0x35359a20cc04a01d40e105c028013209303c80dc060029,7,0x17e041f81c319c8075c117126b⟩,
⟨3319,0x1bab0cc84001e20ea074039c1a00b7050024c102079,19,0x1ba875c905d1e0e3c047688f3215a82b403f087e01a301f1877d0f501b3e33b08cd119d⟩,
⟨3320,0x3757b4fd9167402000ea07382dc1500a004981a4060029,48,0x1bee33086508de305c0130c176848909fa33dc7ce8a3c107e18042fc0a3524ba1b7887c878c13b429f85438d1814b649ac24d04880f8c46688ed119e19e633ec5d48712156249bc68d10df250c0fcc0b9125f1df43d406cf8cec⟩,
⟨3321,0x3757b4fd9106642000ea07383841920b7050024c102079,16,0x19ee3eb07ce8a3c0fba1f186cf8cec14fc2a1c68c0a5b24d649bc68d119a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨2985,0x1babda7ec8b3a0100075039c16e0a8050024c060029,56,0x153e1cbc69186ff17502b506640ca119e8378c17004c305da122427e8cf9107e075810081c319f046488d6119d23364668679849a19f612205d48ce01a183be87a8017124ba497c36f07c61b3e33b086f90f922c44a183c609da07e61c480b9022e24d649bc68d0ab1⟩,
⟨2737,0xdd5ec8b3a0100075039c16e0a8050024c060029,26,0x2805802c60d4c2a581c6140617ec2af89f217522ac468e81710dbc1f186cf8cec0e2405c886f9286045c49ac9378d1a⟩,
⟨882,0x37afb22cd103e01e00ea07082dc1500a004982000fa07803300dc060029,33,0x3720fa00d4c24409ff0bf428142af8a0e13e4466c5238a070be42a9868e817122de2a1c52d926b24de346827e876e21f21e304ed07120dbc1f186cf8cec⟩,
⟨882,0x6eaf6459d0075039c16e0a8050024c060029,33,0xa3c0c0227c837287d206e42b407aa8f5315b02ac45120d1d1ea005c492f86de0f8c367c676017413b40fcc3890172250c29f85438d1814b649ac9378d1a⟩,
⟨882,0x3757b22ce803a816e0a8050024c060029,29,0x9db0c0007180e181d7154c467c523904620920dc81170a5b24d649bc5438d1a1a30347477d0f501b3e33b00b8925f02e405d086f9286⟩,
⟨1522,0x1bd7da96c8f344198075038416e0a004981e40d406401f00dc060029,30,0x1c6015802c6000c06a83dc045c33cc935926f150c1ab854209dc14100d0060b8efa1ea01b783e30d9f19d8437c876127b1448411c68c0171⟩,
⟨1522,0x1babce806783300ea05b82a01400930320120060029,32,0x7d008241ee04c319c833d0780883d0de6296c11385f20dd81f1877d0f501b3e33b092f871202e40fcc8bb106c250c49c068b84c706e405d00b88d18⟩,
⟨1522,0xdd5e7403300ea05b82a01400930320120060029,32,0x13b8296c543083d24de33906798cfb141c46b42f90efa1ea0367c676125f0e2405c81f990df24e0345c93d84c702e82890823837220d84a1868c0171⟩,
⟨1522,0x6eaf3a019807502dc1500a00498190060029,20,0x7b82ea80f68201038617e02f90efa1ea0367c676125f02e4437c94304c706e405d00b88d18⟩,
⟨2737,0x1babd91e74033210007503a016e0a805002641260700350190090030,48,0x19e83c042618ad409121df827e899319ee26b87ce8d88107e49bc5430a3d13b83d4036f09da0e2443e48bb127b098e27b0512104720d84a1868c01712434467037611ac233405c824d0488141c466c1f9817424be1f186cf8cec⟩,
⟨1943,0xdd5e7402000ea05b82a01400930348190060029,49,0x797182233dc7290e4a0b2c3e742ff0cf21e0e3c0441e8a7e0de6296c5270ab10c0217e051a8c171df43d4036f07c61b3e33b08bb12701a2e131c512104706e441b068c01712394466867d8a0e233617c81f98174250c1c480b9125f⟩,
⟨1836,0xdd5e7402000ea05b82a01400930350190060029,35,0x8b80eb126b156249bc4b2872c150c25bc4ee06de0f8c367c676116224f62890823837220d834600b88cfb141c466c2f903f302e81c4892f81c30f2e437c9430172⟩,
⟨1522,0x6eaf3a010007502dc1500a00498190060029,47,0x3e5c5e70bc31ca03620682926f19e420f493581d60de6296c113872c0402070c3cb8d140f8c3be87a80d9f19d8437c8bb12701a2e131c823837220d834600b8919e2394466867d8a0e233617c81f98174250c1c480b9125f⟩,
⟨1522,0x37579d007502dc1500a00498190060029,26,0x3008a3d0dca1f6c7aa8f5315b017c84f607c61ea0367c67609da07e61c480b904c702e82890823837220d84a1868c0171⟩,
⟨882,0x1babce803a816e0a8050024c060029,38,0x8cf0baa239c0f7067903f815a8165852402010fc2152c53f01c60fa417ec2af89fe140417c882384c706e4346077d0f5002e2497c36f07c61b3e33b0389017202e8437c8361286⟩,
⟨1522,0x6eaf34410007883a81a00b7050026012608103c81a406e00a,27,0x47647688df719840b804f48f011e6405d456a0ad012ae1f8429c07e01a303be87a8125d0dbc1f186cf8cec21704a1851a83dc⟩,
⟨1765,0x6eac2000f807083601a00b7054028013a09304001b00ca060,12,0x15a01f406e90989135a486450707c61b3e33b08b79286⟩,
⟨1765,0x3757b2308003e01d40e1068032416e0a8050027412608003901b00d4037,21,0x11a613941ca04ad86e51b903d4036f07c61b3e33b04ed0712098e277051210471a3005c48361286⟩,
⟨1522,0xdd5e9b734419807c03a81c20b7054028012606a03480dc06000a,44,0xd4e0d6c27e836d09341c0c24406e50be40f707ce8ce41ea620f4536056713f221745180efa1ea01b783e30d9f19d843e49380d1713b828245121047098e05c48361286149029f8543127b1a3449bc9358d18⟩,
⟨1765,0x8802000f106402f81780b80540280132093,7,0x33086fb8c8a23ae3d406cf8cec⟩,
⟨1832,0x6b2353614807883841a20680328160092008,5,0x8021118073c7e288f9⟩,
⟨1792,0x6eaf6a1b2310e84001fe0fd07883a816e0a004981e40ee037,18,0x3750e4a0e0033c88e50efa15443cc87808f501b3e33b082e904720d84a1868c0171⟩,
⟨1792,0x6eaf64619807c03a81c20b7054028013209303901a80d0037,36,0x198437dc57411d60e003c047990ad415a01f8456c07180e4c2518393895b19ca2d7077d0f500dbc1f186cf8cec22c449f05048a24208e131c0b8906c250c292053f0d18⟩,
⟨1836,0x19a208c026012607902480dc04000a,7,0x102410706de0f8c367c67603dc⟩,
⟨1770,0x8742000ff07e83c41d40e807382dc140093,12,0x1c9433c837511ca1df43cc87808f501b3e33b0783905d⟩,
⟨1943,0x37579a208003a81c20b7054028013009304081e406e028,48,0xb9c3ae47540df7246047583750f9d1f5e20f43960d9820ba3c1c7808f3214d82b5056807dd0fc214e03f00d0c0f8c3be87a80d9f19d842e0111104720d84a180b88a4814fc2a1893d8d1a24de49ac2eb0d180b8049b49380d17⟩,
⟨2506,0x19a20a0027013008002080f8070030,4,0x9fa12683818488⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨1792,0x37579d00cc04001d40b70540280126030,64,0x542166446002810e9c18c07ee099309fa3cec1f40e52098633c867a124f239646b450709ca1e022b5037f83be0f262a8839787971ea01b783e30d9f19d81c4886610f922c428245121047098e05c468c106c250c0f7038005f204442a1893d8d1a24de49ac2eb05c006e449b49380d1707e605d00b9125f⟩,
⟨1522,0x1babce806601d40b70540280126030,28,0x97a3d587aa8ad80e0017c87a8125f0dbc05c83e30d9f19d80fcc2e0022224da49c068b84c71a3449bc93585d606e405d00b88d18⟩,
⟨1792,0x1babce803a816e0a8050024c0d2030,60,0x1bee33086508de305c0130c176848909fa33dc7ce8f53107a29b042e8a30146a3be87a8125d0dbc43e426389dc1448411c0b8906c250c292053f0a8624f63468937926b0bac34602e0037224da49c068b91da233c1bb08d6119a02e412682440a0e233617c81f9817424be1f186cf8cec⟩,
⟨1943,0x6eaf6fdb2310e84001d40b7050024c102079,18,0x72886ea19e429b056a0ad00fba1f843f007c61b3e33b0823906c250c34600b891ca⟩,
⟨2737,0x1babce806781c20b704982000f207403400dc06001d,18,0x67a0f0109862b5024486ff09fa1cbc7a806de21f2458894306ec09341f186cf8cec⟩,
⟨882,0xdd5e7401d40b70540280126030,34,0x3cb8ad815621c002440a0e2358466c8cd05f2141229f85120a86208e131c93d8d1a24de49ac2eb05c006e449b4938106c1a2e34600b8925f02e405d01f99286⟩,
⟨1522,0xdd5edfb6461fe0fe072038c1c40db04001f40ee07603981c20d806482dc14c09304402040f2037,24,0x15f82f287ee0f6f1f3a3cf07e6871114d82b505680ab00fba1f843f00d1416b834543e30efa1ea0367c6760171⟩,
⟨1792,0xdebed4b6460e607202dc10007901c00dc060029,3,0x27a03e905e1⟩,
⟨882,0x6eaf3a00b70540280126030,61,0x5f215b01c0057b8d8823d649248ee924e23c446e08e503dc107a46748cd919a03a807580eb8201038e1810941022b0ba029f89368a8624e049bc2638d1c24d62bf483b107520e041b8836905c1e4c3b20756837221be4a185ae0d181df43d400b8925d24be1b780b907c61b3e33b00ba03f3⟩,
⟨1522,0x1baa10e84001fe0fd07882dc140093,14,0x7288cf20dd447288248a471a3241d452d926b24de346c68e8171⟩,
⟨1522,0xdeb6ea82000f805b8280126081,34,0x7470e9b1d7237dc8eb05f21b3041747838f011e642b4c3f20d0c1df43d4068f1049148e41d452d81710fc229ac3ee87c61b3e33b05550d1924d649bc68d8d1d⟩,
⟨2736,0x1bd705b824c0f206501b80c005200a,17,0x302c601602b601c606a8437c1a00c171ea01b783e30d9f19d8157c2fd8a03⟩,
⟨2985,0xce8066016e0a8050024c100030,57,0x37809fa06801f404c319e846b450709ca07b83c046728ad312b61bfc3e6872f22be43d485b10dc21b643740e181d71df43d4092f86de0f8c367c6760d1e0f1841ac4ed03f30e2417ec5018ab013e4291c68c907514b605c42eb022e24d649bc68d8aaa06e434740ba0172⟩,
⟨3315,0x2f20b704981e40ca03c01b80c005200a,17,0x58000a0d680b1858a0ad8071886e116122be1b783e30d9f19d8157c2fd8a03⟩,
⟨1011,0x674016e0a8050024c100030,51,0x122427e84c321ea33d078090db15a615b037f85950e5e33cc24d0488141c46b08cd919a17523d4092f86de0f8c367c6760d1e0f1841ac4ed03f30e2417ec5018ab013e4291c68c907514b605c42eb022e24d649bc68d8aaa06e434740ba0172⟩,
⟨370,0x33a00b70540280126030,20,0xbe42b601f98ab013e4291c2eb0d19045c296c83a926b24de2aa868d837202e805c868e8171⟩,
⟨372,0x1bab08003e41d40b7054824c102036,25,0xf141d0a48f082111ca23961b388478f091e022b4056a07d60fae26f436d8ce21a1834603e30efa1ea0367c6760171⟩,
⟨882,0x375610007c83d81d00b7053024c102061,13,0x123c23943c206810ad015a81f583eb87c61df43d406cf8cec⟩,
⟨1011,0xdd5ec8c2000f907b03a81d00b7054829814009304081fc0e406a,20,0x1c4834048e78704247e49047338f08211e3cc851c8ad00fbe1f883e30efa1ea0367c6760174⟩,
⟨1011,0x6eaf64610007c83d81d40e805b82a414c0a004982040e406a,20,0x1472399c3ef0df715a03cd47840f14247847588e50d021e022b501f987c61df43d406cf8cec⟩,
⟨882,0xdd584001f20ea074039c1c00b70548280126081,9,0x99507e6266093d899e06e4391c7830b5c⟩,
⟨882,0xdd584001f20ea074038016e0a9050024c102030,23,0x423c56804f80fac1f5c91e899e2084411c1b90b5c1a3005c483612860e6a1dbc29c0f500f8c367c6760174⟩,
⟨1011,0x10007e83e41d40e807382dc152093,17,0xe241a02349c8e7923f24823c208478f3219c0343077d0f501b3e33b07830e47⟩,
⟨2985,0xd4d66882300c804c024c0b001f,4,0x107e0834117126b⟩,
⟨3315,0xdd5e7402000f907503a01ce0b7050024c102030,41,0x201034c2eec1d0895b1c6a0f70261901309f033a467a123c233c46c08e091ca239c47346810f0115a81f8856803f31c8e3c1877d125f21704a1839a876f0a703d403e30d9f19d805d01b90172⟩,
⟨3319,0x1babdbf6d3c4941f80e004001f20ea07402dc1520a004081fc0d4037,12,0x1bee1c447338f081e6428f056807df0fc41f1877d0f50⟩,
⟨882,0x6eaf3a010007c83a81d00b7050024c102030,53,0x2e412b60b7c26190130b943cd467a0f091e0213e056a0cf707b849ac6748a7e24de48f48cf91d8235c2a1c68d0a52208441188219049208e33cc1b90d181a3a2b8c60b8b5c02e2497492f8605217041b094307350ede14e07a807c61b3e33b00ba0172⟩,
⟨372,0x37579d008003e41d40b7050024c102030,41,0x2111b1e256c4cf022e0cd01f5041f926b147849bc53f123d1a3425bc5291042208e259473d0e891d163a1451a837202e82d7068c0d1d1df405c492f817220d84a1839a85381ea01f186cf8cec⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨882,0x37579a208003e01d40e807002dc1520a004982040f0030,34,0x8eb0df80dd4399c5680ad4140e19a83eb07d70fa826785ae0efa0e6a1e143e30f501b3e33b0543904913f027c85238a5b24d649bc68d04c71a302a9868e8171⟩,
⟨3315,0x10007b02f81780b70580298140093,10,0x8ec11cc1bee35406710d0c1df43d406cf8cec⟩,
⟨3319,0x1a6c08003f41e20ea074039c1c20bf05b82a4140093,26,0x61e8ccf1f9a3b4010d8d0e246430c092491a7230847008df8e361d5c38907470efc1d783be87238f321cce3d406cf8cec⟩,
⟨882,0x37579a208003e01d40e805b82a414009304081fc0f0030,52,0x30e0b7c2440201199e086c5e10ed52466469c8e0105e23b2475c8ec0cf31bee33dc7338f32140e2b403ef87e215c6305c5ae0efa24ba42ac94305381ea01f186cf8cec150e27e04f90e472092291c52d926b24de34682638d18154c34740b88372⟩,
⟨3320,0x8902000ff07e83d81d40b70548298140093,11,0x3c9c6ca0c0719e63cc860b8d0c1e023d406cf8cec⟩,
⟨882,0x1babcd104001f00ea07402dc1520a004982040f0030,38,0x7178e111bee399c50387de15a033e08eb11c1239847288e68cf21e0e3c0456a03720f8c3be87a80d9f19d82a1c4fc09f21c8e41245238a5b24d649bc68d04c71a302a9868e8171⟩,
⟨372,0x37579d008003a816e0a004982040f0030,29,0x11cc19e433e056a0ad00fbe1f785358e8a20b60dc87239049148e296c935926f1a342a9826381741a3034743e30d9f19d805c492f8172⟩,
⟨882,0x6eaf6459d007e038016e0a004982000fe030,22,0x6f184c308d6132824b066a0a021b9836f06db133c40e85ae07c61ea0367c676125f21f24a185680ad5⟩,
⟨3321,0xce804001fc0f9073838017c0b70548280126021,26,0x65d02e019e60bc479a84c31e2833c491e1216236047288e70d5019c434303e30efa1ea0367c676125d24be3c187428e47⟩,
⟨3321,0x33a014008003e41d40e707002dc14009304001fc078030,35,0x30308ce0ba617b8327c170048807b80bc424483e809863bf075e0de30fda1fc467c84fd0dcc1b7836d903a182e33803e30efa1ea0367c676125d24be3a140b90ad5⟩,
⟨3325,0x10007c839c1c20be05b82a4140093,28,0x15b432e85dd8cf31f4a38d479a90131e2833a491e119e238246008e511ce239a35405ae0ce21a183be87a80d9f19d83c187428e47⟩,
⟨3326,0x66882800f907502dc14009303e80f806c030,8,0x7f20f704de82050db61f186cf8cec⟩,
⟨3331,0x19d00a004001f20ea073838416e0a004982000fa030,34,0x606119c174c2f7067482e009100f70178848907d013f436f0cfe09863bf075e0de30fda1fc43cf8cfd182e338077d0f5024ba497c74281720edc1f186cf8cec⟩,
⟨3341,0x1b5207503901c008603501980c8060,5,0x9dc133027d093f899e⟩,
⟨3321,0x6eaf3a010007c83a81ce0b7050024c100030,53,0xa39140427fc686899e094a122069089890ed61da455f8d94180e399c67987da1e6a2a7c78a123c234e47308e511cb1a043c0456a0cf91a061db856803f31c8e3a147830a2416b8305c6700d0c0f8c3be87a80d9f19d805c492f817221f245bc8361286⟩,
⟨3346,0x1babd9167403f01c00ce06302000f9074038016e0a004982000fe030,26,0x6290d201bee12102440711092c3c2079906e606e4338077d0f5024be05c887c9286133c2d7036f06db20741f186cf8cec⟩,
⟨1927,0x6eaf6459d00fc07703801b60ce066031810007c83a01c00b7050024c100030,41,0x4fd0f0e0bf85d502df17da17286fc076e12b63cd456810131e283c206810f091e022b5068906de0db6267881d0ae3182e2d703e30efa1ea0367c676125d24be18140b910f9250c49ac9378d1a⟩,
⟨3346,0x35359a20fc067023010007e83e41d00e105c0280130093,19,0x81841f836d1f4a256c38184881e20086c8478f321ea008b893583fd07b81f186cf8cec⟩,
⟨3480,0x1fa07f03f01f6093,5,0xab7157e34586cf8cec⟩,
⟨4143,0x44810007d03a817c0bc05c02a4140093,9,0xc071b2837dc60b8d0c1ea0367c67611d8⟩,
⟨4183,0x8c41d40e805e82dc152093,11,0x39087088d0a0fd838bc3e30efa1ea0367c67611c3⟩,
⟨4609,0x33442240d405001f20ea07402fc16e0a9050024c0fa030,12,0xe1638d867f0c100fda1e7c60b87c61df43d406cf8cec⟩,
⟨1771,0x6eaf3a010007c83a81d00b7050024c100030,52,0xdd61b382008f090eba36602e50df7205e480482b876e15a034481ee0ce90f0e338868607c61df43d406cf8cec24be18140b910b821f246b88c291a823b048389221043233e473c8e19046247a4108934926b24de34688238cf920d84a1868c0171⟩,
⟨1927,0x118889043810007e83e41d40e905b82a4140093,13,0xe241820348867d108f1e64305c6700d0c1df43d406cf8cec⟩,
⟨3346,0x11887e038010007c83a417c0bc05b82a4140093,12,0x1aa2391883390191bee33e86710efa1ea0367c67611cf⟩,
⟨3306,0x1babcd108c44381f80e004001f20ea07482f816e0a9050024c100030,24,0x139433a837306de20342b503650d501a0439086850dc81a24338868607c61df43d406cf8cec21f24a188cf91cf⟩,
⟨1771,0x37579d008003e41d40b7050024c100030,44,0x7b833a41f4037209ea1b7856a04c319fc3c046f1879f19d41db8568078714783a243758a7e247a467c8ec0a8714a441048211046208641248238cf91a3034743e30f501b3e33b00b8925f02e443e48361286⟩,
⟨3306,0xdd5e9b33a022408003f41f00ea07002f81700a9050024c10007803901980c2030,41,0x77d0cca13a032504c309ea1b986788ad405fc3c9c50382df180e399c55f85ca1bee40bc90a11d8235c34745718c1716b8497492f860521f245d89430a5b1e643d4036f06db20741f186cf8cec⟩,
⟨416,0x33a01a808c04001fc0e807002f81780b705802a414c0a004c024c040014,15,0x68025f020123ac2f086fb8efa1ea0497c36f06db20741f186cf8cec⟩,
⟨416,0x1babce804001fa0ea074038017c0b7050024c0f0030,65,0x96e082c1df03c102040cca0b7c5038cba1cce0680325037809fa1b981f80aa215a80f706a80cf219ce47008e60cea0dbc1b6c4cf103a19c434305718c1716b81f1877d125d24be42e087c9176250c2a1c11709f813e4391c8248a4714b649ac9378d1a098e346055306eb02e834740b881721e643d406cf8cec⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨3321,0xce8067833011007c03a81c20b7050026412607803080e8060011,17,0x2f5097e20dc4ea0ce419ca338877d0f501b3e33b0935926f1a34131c0b88d18⟩,
⟨3321,0x1bd7ce806781f00ea07082f816e0a0049824010007801d00d806001d,31,0x130c3cc81a8080227a41ee0cf9233426f410586db1ea042ac87c822e24d649bc68d04c702e2346016f925d24be2b8c60b8b5c09341f186cf8cec⟩,
⟨1268,0x1babce808902000fd075038417c0b7050024c0f0030,49,0x4f40dd81b7867c8a0705da126816f875d180e399c24405ca1bee086c81791d8235046b85718c1716b81f1877d125d24be18140b91286150e49a44fc09f2148e296c935926f1a34131c68c0aa60dd605d068e81711e643d406cf8cec⟩,
⟨3321,0x6688330140054828013809304000f8070030,14,0x17682df09fa327c24d09ca09102b8c60b8b5c0f8c367c676125d⟩,
⟨416,0xdd5e7402000fd07503a017c0b7050024c0f0030,66,0x325066509ea1e081788abf0986364850382df19dc399873385ca1bee47688d511a6043633e455106e60dbc2b506a8078619e447308ce04f403403cc86710d0c15c6305c5ae07c61df43d406cf8cec24ba497c30290f922ec4a1854389f813e4391c8248a4714b649ac9378d1a098e346055306eb02e834740b88172⟩,
⟨3326,0x2f810007f83e01d40be05e02dc1520a004982000fa078,32,0xed627fc55f8a07205e399c8e60cf319e43c1c77d0f50150e27e072390490edc1f186cf8cec140a27c85238a5b24d649bc68d04c71a302a9868e8171⟩,
⟨3330,0x8902000fe07e03a817c0bc05c02a4140093,3,0x36608179244⟩,
⟨3346,0x358c19c0be02f014009d04982000fa065,10,0x3e808a2131222386908d2019c01f186cf8cec⟩,
⟨4609,0x6eaf34410007e03e01d40be05e02dc1520a004982000f0030,40,0x1ccc36586fb8d9823b449088d511a61a2433e437306de0f0c47308ce0d0215a833f868607c61df43d406cf8cec21f245bc94309f22092291c52d926b24de34682638d18154c34740b88ad0⟩,
⟨4743,0xdd5e9b33440e807382f416e0a9050024c100030,22,0x3730ad419f233c88cf11ca238446f836f0e110d841fb06e40e2f0f8c3be87a80d9f19d843e49430e47⟩,
⟨416,0x6eaf3a010007503a017c0b7050024c0f0030,18,0x90081a0250e41245238a5b154c3474935926f1a34131c37581711a3005d00b9125f⟩,
⟨4609,0x37af9a208003e01d40e805f82f016e0a9050024c10007f03c00d806001f,69,0x8bd15c8273c4ea0c9f07aa0f7046103fd11a633e4503877c043633dc274105e1f222a8881d09bd0d961b6c5ae0ce221f245d854389f813e41e7c6f191ca231247e88df11a7233c47087fd8d23237e38906860ce0238638d87470efc1d781fb43e30efa1ea0367c6760e472092291c52d926b24de34682638d18154c34740b88d14⟩,
⟨416,0x37579d008003a81d00b7050024c0f0030,67,0xc8029082df09d013286208989111c26786138d211a40086c67c86de24023fec8cf0d23234e470c8e111bf1c6c38907470ad409863bf07808ebc1bc61fb43cf81a0250e34506700d0c15c6305c5ae07c61df43d406cf8cec24ba497c87c913c250c391c8248a4714b649ac9378d1a098e346055306eb02e834740b88172⟩,
⟨1268,0x6eaf3a010007e83a817c0b7050024c0f0030,32,0x19d4267827a0b5c150e27e04f911cc1aa03be87a80d9f19d8338882d81a01a18391c8248a4714b649ac9378d1a098e346055306eb02e834740b88172⟩,
⟨3306,0x5f010007d03881940b6041,6,0x4b6076b0ed027fc502876e⟩,
⟨4609,0xdeb892810005b01f00c003e01d,13,0x9bd09461b6c1a486de06ee13f4220048909341f1886290f9⟩,
⟨4743,0xdebec881c009304001fc0e206802480c005801f,19,0x1994305067509f81b7842404ca0db6267881d0b5c0f8c367c67610f922aa49ac9378d1a⟩,
⟨372,0x1babce804001d40b7050024c0f0030,61,0x843111c19cc7538a6220523aa49261242235446986e9021b250e122090086411d1c2b502618efc1e023af06f1879f09e83cc85680cea140e20dc4b28e8a1cf628d40d009f813e4291c52d926b24de2a1c68d0aa6098e1bac0ba0d161a3034743e30f501b3e33b00b8925f02e445548b79286⟩,
⟨416,0x1babce804041f20ea05b8280126030,42,0x7de0d211a4033e48cf120d234e47388e58d501c8e3c1882386de06e41b9836d8ad420743d6c7ae0f541a2834586700ce21a18346077d017124be05c887c906c250c2b603f987f20f8c3d406cf8cec⟩,
⟨1268,0x6b1b3a02240b003f81c00be05e028013a09304001fc0e2061,17,0x52109d0132844b04c3131222386788d211a4048508d411ae19c01f186cf8cec⟩,
⟨1771,0x1babce803f41d40b7050024c0f0030,67,0x5d41008416178425b482d877c0cca192827a83f015440f706a80ce72380473027a0488092c1b7837306db15a8281c4cf103a1eba3d647aa8b5c19c4343077d125f217043e489e1176250c2b603f987f20fdc1f187a80d9f19d82a1c11709f813e4391c8248a4714b649ac9378d1a098e346055301a002e834740b88172⟩,
⟨4743,0x1babce803a81c00b7050024c0f0030,45,0x4a509101da068909ff234e281c8e58f5a19e42b501b9099e16b8497c8b7928615b01fc87a80a8713f0391c82481720edc1f186cf8cec140a2b4037589f2148e296c935926f1a34131c68c0aa6034005d068e8171⟩,
⟨4744,0x358d9a20be03a817c0bc05b828012608003e81940ba036,11,0x122068904a5234c26f410586db1b3e33b0935926f⟩,
⟨4745,0x66883300a9050024c04201f,9,0xc9f07b80b801f402f10f8c367c676125d⟩,
⟨4746,0xd63674033a17e07082f816e0a9053028012608003f81c407c021,22,0x469877c1184264c6f604bf09864a245510d50233847288d611a8234c33886860efa1ea0367c676125f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨372,0xdd5e7401d40b7050024c0f0030,60,0x12ca2f085ee11c105c0467426589ca19f21220689128a09ea1b9836f12880ed027fc6750ad4140e3d587a99287140a1db856806eb1c8e27e082489f2148e296c935926f150e346855304c703401fb83f907f315b005d068c0d1d0f8c3d406cf8cec02e2497492f817221f245bc8bb1286⟩,
⟨416,0x10007f83f41d40e705b82a4140093,5,0x11cc19f033c87838e47⟩,
⟨1771,0x1bab08003a816e0a9050024c102079,21,0xc071e4e37dc81791d8208606807808f3215a82b403f087e0182e34603e30efa1ea0367c6760171⟩,
⟨3320,0x334422408002f81780b8054828012601c,12,0x18a437dc690048423b046a08c28ce01ea0367c6760488⟩,
⟨4743,0xdebe6882000e005f02f01700a9050024c10007903b018407c030,17,0x4fd0ee80fc039503dc12a2339c8ce0cf8092c43e48b10ab20e681f186cf8cec⟩,
⟨1481,0x6f5f6a59a208003a81ce0e005f02f016e0a9050024c10007903b01a807c030,47,0x30f86138d201c6c33e45f091a7230847008ce05c923ae47606fb883f1cce292042e8a35147229f839787d9140428246868e471448338068c01710c0a43e48b107340f8c49ac93789a524f626785ae12871df43d406cf8cec⟩,
⟨1481,0x37579a208003f81d40e005f02f016e0a9050024c0f2030,22,0x82385c9133c4a1c37f86f30dcc1b6c81d0b5c1a301f1877d0f501b3e33b00b8917620d84a183758ad4⟩,
⟨4744,0x34d99d0070824c0fe03f,7,0x130c26f07990f8c3d406cf8cec⟩,
⟨4747,0xcd108702800fd07082a414009304000f8070030,8,0x43633e48d3119a1e643d406cf8cec⟩,
⟨4748,0x37afa6cce804001fa0e105f02e01520a004e824c10007f03c81d80c0030,40,0x12b626c439509930ee81dfc27e8abf05e2130c6c902df19dc39982e50df7243247688d391aa043637486860ae3182e2d7092e860522c445d87990f5025164a2039a07c61b3e33b087c925f⟩,
⟨4748,0x6f5f4d99d008003f41d40e105f02dc14009304001fc0f2030,28,0x5c0172817691da09fa467824d0cf909104a304ed06ff0e24082c94592881df4497492f860502e443e439a07c61e643d406cf8cec⟩,
⟨1506,0x3757b23ce804001d40e105f02f016e0a004981fc06c030,21,0xe671bee1e608eb04c3239413783c305e20f8c3be87a80d9f19d805c80ba104720d84a1868c0171⟩,
⟨1506,0x6eaf3a010007f03f41d40be05b8280126030,58,0x91991d91daa37dc7ce8e6720bc20f45350a3c1aa02174397871a239427705048a4825161bfc37986e60bc429f87238a24150c411c93d927c1a3449bc935928c0b922b506710d0c1a303be80b8925f21f245888bb106c250c49c068b87340f8c1bac0ba01721e643d406cf8cec⟩,
⟨1506,0x37579d008003f41d40be05b8280126030,22,0x733126b1e4e37dc937902f23b0346882190470340178868c0efa02e205c883612861e643d406cf8cec⟩,
⟨4748,0x1bd7d9166881c00ba05c02c015c0a9050024c10007f03c80f806001f,30,0x41f885619c61ca871204c807b81dd0747077f07cc13f493584e8099449bc4cf0d1a16b842e087c916222ec1cd03e306ff0db640e86cf8cec⟩,
⟨4749,0x37afa6ccd104001d40e807002fc1780b7054828012608003c816406001f,40,0x29c0b7c00183781882035c27e8c2c07aa25449448cf9233c47083820e361c483a38117034015c6305c5ae0efa24ba42e087c87340f3e1fb43e30ebc1df83d4038586db2074367c676095b⟩,
⟨1274,0x37579a208003a81c00bf05e02dc1520a004981e406001f,45,0x4fa233412204a88496134a49bc41e926b251a216451a872a0e5e2820512104724f64a3037f86f30db640e868c0efa02e243e48b1117620d84a189380d170e681bac3cf87ed0f8c3af077e0ad41e023d406cf8cec⟩,
⟨4748,0xcd105001fa0e707082dc1600ad054828012608001f00e006c030,21,0x11a7043646fc2440e36092c416c4de86cb0db6338868607c61df43cc87a80d9f19d847289458e47⟩,
⟨4749,0x11285e01780b805802b41520a604982000f2076,13,0x72f146a2a7c71b0d242380338068607340f8c367c6760e24⟩,
⟨1274,0x1babce804001fa0ea05b8280126030,40,0x9fa122424d0488043646a094686ff2518391c6051041251613e856a04c31df83c0475e0de30fda1e7c2f10f32182e346077d0f5002e2497c87c9162250c1cd03e30d9f19d81bac0ba0172⟩,
⟨1506,0x43a0ff07502dc152093,6,0x7238cf22082472868c0171⟩,
⟨4750,0xce06301780b1054828013a093,7,0x31486138d2019c03d406cf8cec⟩,
⟨1481,0x37579a208003f01d40e005f02f016e0a9050024c0f2030,38,0x1ad86a706da33e4244128e0ad60f706910ce61bee3fd890311d6234c46688c185e20db6172481d0d1419c0343077d0f5002e243e49430ab20e681bac3b707c61b3e33b054c0ad0⟩,
⟨4751,0x6eaf3a010007f03a817c0bc05b8280126030,46,0x2428cba05c00b9c1ee0ce50986256c2541289146a1ca867c84fd097a1bfc3730e470f0c410c8e6119c1a042b506700ce21a303be87a8017124ba497c87c9162250c1cd037581720edc1f186cf8cec15302b4027d0174⟩,
⟨1481,0x37579d008003a817c0bc05b8280126030,53,0x9bd08321b6c1020a2709aa0db426183dc0f300bb45d50cf909100b7c5f5928e1974399c6910df71fec47588d3119a2306178894785c91a2833806860ae3182e2d7077d0f5002e2497492f90b8218a43e49430ab20e681f186cf8cec0dd605d00b904fa⟩,
⟨4751,0x33a014007f038017c0b7050027012608003f80f0070030,14,0x25f119a091233e427e86e60db640e83e30d9f19d805c8244125f⟩,
⟨4752,0x19d00a003a817c0bd054828012608001f00f0070030,16,0x1942130c170119a09120bb467c84fd0f8c49742440dc81ea0367c676125f⟩,
⟨1941,0x37579d008003f81d40be05b8280126030,32,0xe261cb49378795137a49ac26186db25101378373128f15a845885590a981b903d4094805c90edc2b4027d06eb0e6805d03e30d9f19d843e49430172⟩,
⟨4753,0x3b01a80cc05e01d40e005e82dc1520a004981e40e803f,12,0x1aee1e40673103a1a28345477d0f501b3e33b05590e2f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨4754,0x6f5f34419807e03a81c20be05b82c01520a4050024c10007d03c81a806c01d,25,0xe4713b61b044fc8a350ed01c8c38c04a512a21cb44de86db1a303be87a8017122c445bc39a076e0f8c367c6760a98⟩,
⟨1481,0x1babce804001d40be05b8280126030,35,0x256c39507900dd21c489491291240c46f88cd05e20f2a4a4024407ec1b9038bc2e48f5024be43e48b112860e681f6c37581720edc1f186cf8cec15302b4027d0174⟩,
⟨1274,0xdd5e7402000ea05b8280126030,36,0x1882309c8d38c0a05c012208cd919a05e2122494484c309fa3bf075e0de30fe21e7c2e4876e15a013e83758c1719c03d4092e925f02e443e4943073402e81f186cf8cec⟩,
⟨1481,0x37afb52cd106602020ea07002dc1520a004981e40ec06a03300f806001f,22,0x53f0a020ee434344cf09510e541dd027e928916b8346077d0f5002e243e48b107340f8c367c6760ad8⟩,
⟨1771,0xdebed4b3a021d08083f41d40b7050027412607903b01a807c030,44,0x181431a86c90bd5206030f85e10e361a42348024211c1234e46108ce919b0b92417882d8d501c8e289025f10412394305c6700ce21a18346077d017124be05c83f987f20fdc1f187aa8f5d1ea0367c67604a8⟩,
⟨1936,0x334419807503801b00a9050024c042019,6,0x1f283f025121f186cf8cec⟩,
⟨1936,0xdebed4b34421c08083a81c00b7054828012607903b01a807c030,30,0x51205c9208e0f944cf09510e541dd027e87901aee0f706731206233434505ae0d151a303be87a8017121f2458855907340f8c367c6760ad8⟩,
⟨1771,0xdd5e7401fa0ea05b8280126030,28,0x9344a3c24406eb0f201bfc37986e60db62b5081d0f5d1eaa497c0b910f922ec41b0943073402e82b603f984fa1ea01f186cf8cec⟩,
⟨882,0x37579d007f03a81c00b7050024c07c030,42,0x68911a7134a34348cd84ca0b9211ac51204a8208e49ec37f928f06e42b505ae0d1802e2497c0b9116f20d81fcc3f90f500fb613f456c04fa21f24a1839a01740edc2b4037587c60db640e86cf8cec⟩,
⟨882,0x1babce803a81c00b7050024c07c030,26,0x7de0d211a4033e490611a6233417881b90d141a2c338092f817221f24a1839a017415b01fc827d07c61ea0367c67606eb⟩,
⟨1481,0x19d00a004041c20b7050027412607d03080f8060021,14,0x4e483dc097e13281fc89d819c43be892f87f20f8c3d406cf8cec⟩,
⟨1936,0x19d010e86602f010107503841b00ba05b82a414009d04981e40ec021,33,0xc0a251a31c48d402e01a420b9c8150c6007b812fc2618ce52512305c6700ce21df4497492f8ad80fe61fc83f707c61ea0367c67611ac1c8e41040b88d18⟩,
⟨1936,0x19d010e85e02020fc07503a01c20d805b82a414009d04981e40ec021,42,0x6348bd5181430f85e10e24184e34808e08d231fee469c8c2119c233a466c3c8105e1aa036487238d98208249088e50d14182e33806710d0c1a303be80b88ab20fe61fc83f707c61eac3d406cf8cec⟩,
⟨1481,0x1babce803a816e0a004e824c07c030,57,0x9f31490259c4fc8a7e12061d983b407d3081e104c4c483dc1a4233948d3119a0f20256c3950a350dfe12f436d89bd0b92345068b0d1519c0346077d017124be05c88b1116f0fe41f6c54c04fd15b043e4943073402e81db856806eb0f8c2b507ab037209f43d406cf8cec⟩,
⟨882,0xdd5e7401d40b7050024c07c030,41,0xbc2146a391c5588bdc0db6470482091ac05c026f48ce919a05da12584e50cf9091017241b904fd1a3005c492e925f02e443e4943073415b01fb827d0f500edc1f186cf8cec15302b403758174⟩,
⟨1481,0xdd5e6881d40e005b82a414009304001e40e803f,22,0x1f283dc12a233948cd05e212b62b5039504d50dcc1e4c36d903a1df43d408b112860e681f186cf8cec⟩,
⟨372,0x6eaf3a00ea05b8280126030,38,0x38d0a480f2228e453f07131a341cb493789bd24d61b6c94406e615a83d587a985c906e42a603b70ad00fb61bac56c04fa0e682ac80ba0d180f8c3d406cf8cec24be05c88b11286⟩,
⟨882,0x7c02000f907883ac1820a9,5,0xeda1d12399c836906e⟩,
⟨1274,0x6eaf6fdb5112503f41f20eb05b82a4102030,20,0xdb613e04de87df0cf81f505370372246648f8925924a1eae423c56c07350ede14e07a807c6⟩,
⟨1274,0x6eaf6fdb51d9189281f20eb05b82a4102030,17,0x124e24603cfc1b90f091e0229b056a07de0fc42b4027d0ad80f8c3d408371070⟩,
⟨1481,0xfc076038019c0cc06302000fd07c838016e0ac054828013a093,21,0xd741e143c3064f8711187c37dc6138d20251c345068a8ce01df43cc87a8108f0db640e86cf8cec⟩,
⟨1660,0x6eaf649ac7cd108c43f01d808003f41f20e005b82b01520a00498200070030,24,0x9f033e8373079f0928126867c84880b921b6c4d2903a0f8c43e49430f321ea0367c676108f233e46ac8c411db⟩,
⟨1660,0x37579d008003f41f20b7050024c070030,46,0x70e0df70d941bb03cf8cf9043619f06710d0c1df443e49430ead09f429f8543126f24d641d483b0d18209441700b88afd16b8497492f81721e6434008cf91b1239e46ac8ed924d241048f89250f571ea0367c6760174⟩,
⟨1660,0x1babce804001fa0f905b8280126030,16,0x207433a436d83dc0dbc0ff433e119f249a3d5c3e30f501b3e33b092f8174⟩,
⟨1771,0xdd5e7402000b7050024c10007d03080f8070030,24,0x233833e064f8de305c0130c1ee02fa099412581fc866a09fa3be87a8125d24be05c887c92860edc1f186cf8cec⟩,
⟨1772,0x37579d008003e41c00b7050024c070030,76,0x9f03cd451a8df70ce632e8463863e15cc23005370ded06e4318025f9233247c476c8c711b124a2494092986201e7e194478484c30e982b5032c04d50dc01b98299879f0dd61b6c4d2903a19c43be87a81155250c3ab47640f2620dc41c093692701a3813e853f0a8624de49ac83a90761a30412882e017115fa2d7092e925f02e805c83b70ad00cf81f186cf8cec⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨1010,0x6eaf6a39d00cc04001f20eb07082f81780b8054828012608001f00e0060021,42,0x33b889214bc223046011a714c831086f611d714dc120c6c80df707e432e817002e707b8130c2540ce9251233e467007c61ea0367c676125d24be43e48aa92861a3829f8543126f24d641d483b0d18⟩,
⟨1010,0x3757b51ce804001f20eb07082f81780b8054828012608001f00e0060021,15,0xb8065d02ed1bee33e08ed119c233c0fc83e30f501b3e33b092e925f⟩,
⟨1837,0xcd105002000f907082f416e0a9050024c10003e01c00dc060021,24,0xe182ee87898bdc248047041700d8f233c467417689ca19f212203f60dc81c5e3cd43e30efa1ea0367c676125d⟩,
⟨1010,0x37579d008003e416e0a004980f8070030,53,0xe351e262ee86c78bdc248047041ee02e0233c46741f402f12512130c38587111bc61fb41f9072d0db626f437584fd1df43d4087c928609f429f8543126f24d641d483b0d18209441700b88afd16b8497492f817402e41db8568067c0f8c367c67606ec⟩,
⟨1837,0x4001c20be05e02e01600a004f8274126061,10,0x69091a713ac475c6c80df719c03d406cf8cec⟩,
⟨1837,0x1babce804001f20e105e02dc1520a004e824c07e036,24,0x251c46988c18cee0e5a130c26f0ad41e121b388e60cf80950338868607c61df43d4092f879f137a1b6c6cf8cec⟩,
⟨1936,0x6eaf649ac7ce804001f40e105d02b81580a004e026012608003e818407e038,37,0x6510cb6188056a0272180625e8261874c08bc1100229023c069225a01b6851207b8345860b8ce2218a45bc943126d24e034703b7079f0a661f187a80d9f19d81294244125f⟩,
⟨1837,0x1babd926b1f3a010007d03e41c20bc05d02dc15c0ac054828012608003e80fc070036,24,0x9bc130c56a0cee1e1237dc36711da239446788cd0ce90f201cb46710d0c0f8c3be87a8079f137a1b6c6cf8cec⟩,
⟨1837,0x6eaf3a010007c83ac1c20b7054828012608003e80fc070036,58,0x50f098b13d025b44b80cea15a825945370f091e200dc83670792248048cc8e5119e233a46686c78ce90f20372079a872d137a1b6c6710d0c0f8c3be87a80d9f19d845bc8bb12861d5a3b20793107020942bf45ae125d24be41700b8928214fc2a18937926b20ea41d868c079f⟩,
⟨1010,0x1babce804001f20b7050024c070030,34,0x6a604c315a81354373072d0f3e0fc83760ce20f8c41b883804fa14fc2a18937926b20ea41d868c104a20b805c457e8b5c24ba497c0ba01721b3e33b0568067c⟩,
⟨1772,0x1babd37674044821d0e004001f20f705f02f01740b705702b01520a004982000fa07103080f8040014,30,0x33286510e981df031004d809d0097826182df047c33b865d0cf81bee2b8c60b8b5c1df43d406cf8cec24ba497c8629176250c2a8856a0f09⟩,
⟨1772,0x3757a6ece8089043a1f80e004001f20d805f02e816e0ae05602a414009304001f40e807101f00d8040014,25,0x766094a25942440f101b903cd43760ad41e121b386710d0c1df43d4092f916f250c1db83e309bd0db6367c67611ca⟩,
⟨1010,0xdd5e7402000f905b8280126030,75,0x38447278e3520263c404b292010910130c6900de30fda1fc4376088c0ec829b81b911da248048cc8e091a7233846788ce919b2334363c674903a137a1b6c1ee06de0e660ff4297073b06ee0fc83b70ad00cf833803e30efa1ea045bc9430ead1d903c9893692701a3813e853f0a8624de49ac83a90761a30412882e017115fa2d7092e925f02e805c86cf8cec⟩,
⟨1010,0x6eaf3a00f905b8280126030,41,0x46b0994125837304f70dbc1db836d8ad015a8269481d0f5b1eb83d503f907f307e413e83e30f501b3e33b00b910f9250c412857e8b5c24ba497c82e017114fc2a18937926b20ea41d80ba0d18⟩,
⟨1660,0x3757b24d91eb1c2000fa07703b016e0a9050024c102079,30,0x7f30ed720523cf09199249249c47648eb91d61bee399c7808f3214d82b5056809a50fba1f843f007d50f8c3be87a80d9f19d829f85430d18⟩,
⟨1772,0xdebe6882000f807002f81780b8054828012608003c818407c030,19,0xde01a204fd07e00f704a88ce723380ef867c1287217040e824b10f90e681f186cf8cec⟩,
⟨860,0x1babce804001c00b7050024c07c030,61,0xeda14d848c85178ce706b80f7026407740aca1ab41bc03e60efe13f437f84e809942b502618f011bc61fb4376066a1df43d4085c10f922c445d8943105c250429f854307340f8c19f026383f202e2346057e8b5c24ba497c838106e20da05c84d2926f24d641d483b01740db640e86cf8cec⟩,
⟨860,0xdd5e7402000e005b8280126030,62,0x5dd11c11c5e46746fb8bdc193e32e8573070c1bda3cfc63004bf24a047608c591ae19ce0f702618ad40700135437303b90f2614cc3cf835c0db6269481d0ce21df43d4085c1162250c3b2039a07c61b3e33b033e04c707e405c468c126f24d641d457e8b5c24ba497c83b107020dc41b40ba0172⟩,
⟨896,0x37579d008002f016e0a0049818407c030,34,0x92611aa2052086c6e9048815a0125837590f9250c1cd03e30d9f19d819f026383f202e23460937926b20ea2bf45ae125d24be41d8838106e20da05d00b9035c⟩,
⟨1224,0x8003f41d60e105e028013a093,7,0x49308d51029043637488369070⟩,
⟨1771,0x334414008002f81780b8054828013809304000f8070030,15,0x32e81700df705da476827e919e093433e424407c61ea0367c676125d⟩,
⟨1837,0x37579d008002f81780b7050024c07c030,67,0x32c02410a6c1c3828bc51a8d50097a401c60184c3251213f4692076e1ff048e08e6119c15a033e026404a80dd61b6c4de83801a28345460b8ce019c4343077d0f5021f24a187568ec81e4c41709410a7e150c1cd03e30d9f19d819f026383f202e23460937926b20ea2bf45ae125d24be41d8838106e20da05d00b9035c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨1941,0x1babce8040017a0b7050024c07c030,51,0x28d45de0ab117b847048d602e00db646748cd0a9805da26f44e50cf909102b4027e866a0fd837207990e2f0eee3be87a810f9250c1cd03e30d9f19d819f026383f202e23460937926b20ea2bf45ae125d24be41d8838106e20da05d00b9035c⟩,
⟨2505,0xa0020008203e01c00c003e01d,3,0x13f4244849a⟩,
⟨896,0xdd5e7402000b7050024c07c030,53,0x1233233a3b649448a6c09fa28bc51a876e097a2b4026404881392130c36d8f011bc61fb44de872d07001e547a810f9250c41709410a7e150c1cd03e30d9f19d819f026383f202e23460937926b20ea2bf45ae125d24be41d8838106e20da05d00b9035c⟩,
⟨1837,0x37561c108003f41f40f807703b01cc0e105b824c0c203f,11,0x275879e10290f3a492492712362394475c8eb079f⟩,
⟨1941,0x36a5b230bc02000f206f03501a00b0041,4,0x143e28243e68947⟩,
⟨1837,0xdd5edfb647a9cd36e6882000fd07d03e01dc0ec07303841780b7054828012608003500fc06c030,44,0x175a3f3472312490d862fa01ee119b233420f420c895112b61f243ca8675064828bc16f8a6e1974399c6fb872d137a1b6c5718c1716b81f1877d0f501b3e33b092e915522c44a188251282098e05c468c079f⟩,
⟨1949,0x37579d008003e81dc0e1050024c07e037,10,0x6a604c315a813543730ce20f8c367c676079f⟩,
⟨1993,0xd9185e02000eb05b82a412608003e81e40b003f,26,0x9198ed91cce47345360792145e28d439507181ea005c482e128214fc2a18937926b20ea41d868c07340f8c367c6760a98⟩,
⟨1731,0x37579a208003e01d60e105e02dc1520a004980fc06c030,45,0xe1c1bee348c8ed0ff70d8646788cd919a12a21f24568072d1a2833806860efa1ea045889430a5620b849c068e0a7e150c19f026381711a3049bc935907515fa2d7092e907620e041b8836879f137a1b6c6cf8cec⟩,
⟨860,0x6eaf3a010005b8280126030,53,0x730146a1e4867191ca107a466842b09510f921e4056807ec1b903cc871786c3137a1b6c3ce838006b819f077d0f5002e445889430ead1d903c98836906e20e049bc935907524e0347083b0734098e0fc857e817416b8497492f81711a301f186cf8cec⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<75 then (if page<37 then (if page<18 then (if page<9 then (if page<4 then (if page<2 then (if page<1 then 0x8000fc01f003d007800ec01d0039007000dc01b0035006800cc0190031006000bc017002d005800ac01500290050009c01300250048008c01100210040007c00f001d0038006c00d00190030005c00b00150028004c00900110020003c007000d0018002c0050009000e00180028004000600080008000 else 0x102020003f807e00fa01ec03d007900f001dc03b007500e801cc039007100e001bc037006d00d801ac035006900d0019c033006500c8018c031006100c0017c02f005d00b8016c02d005900b0015c02b005500a8014c029005100a0013c027004d0098012c02500490090011c02300450088010c0210041) else (if page<3 then 0x182030005f80be017a02f005d80ba017202e005b80b6016a02d005980b2016202c005780ae015a02b005580aa015202a005380a6014a029005180a20142028004f809e013a027004d809a0132026004b8096012a0250049809201220240047808e011a0230045808a011202200438086010a02100418082 else 0x202040007f80fe01fa03f007d80fa01f203e007b80f601ea03d007980f201e203c007780ee01da03b007580ea01d203a007380e601ca039007180e201c2038006f80de01ba037006d80da01b2036006b80d601aa035006980d201a2034006780ce019a033006580ca0192032006380c6018a031006180c2)) else (if page<6 then (if page<5 then 0x282050009f813e027a04f009d813a027204e009b8136026a04d00998132026204c0097812e025a04b0095812a025204a00938126024a049009181220242048008f811e023a047008d811a0232046008b8116022a0450089811202220440087810e021a0430085810a021204200838106020a04100818102 else 0x308060c0c10181030005fc0bf017d02f805ec0bd017902f005dc0bb017502e605c00b7816e02da05b00b5816a02d205a00b3816602ca05900b1816202c205800af815e02ba05700ad815a02b205600ab815602aa05500a9815202a205400a7814e029a05300a5814a029205200a38146028a05100a18142) else (if page<7 then 0x38a07100e181c2038207000df81be037a06f00dd81ba037206e00db81b6036a06d00d981b2036206c00d781ae035a06b00d581aa035206a00d301a50348068c0d101a1033e06780ce819c033606680cc8198032e33d40cb01950328064c0c901910320063c0c7018d0318062c0c501890310061c0c30185 else (if page<8 then 0x4060808100820003fe07f80fe81fc03f607e80fc81f803ee07d80fa81f403e607c80f881f003de07b80f681ec03d607a80f481e803ce07980f281e403c607880f081e003be07780ee81dc03b607680ec81d803ae07580ea81d403a627a40e901d10e5007400e781ce039a07300e581ca039207200e381c6 else 0x482090011f823e047a08f011d823a047208e011b8236046a08d01198232046208c0117822e045a08b0115822a045208a01138226044a089011182220442289c110021f043c087410e021a0432086010b8216042a08501098ab004240ea81088ad704201cb0107820e041a083010502090410081c1030204)))) else (if page<13 then (if page<11 then (if page<10 then 0x5020a0013f827e04fa09f013d827a04f209e013b827604ea09d0139827204e209c0137826e04da09b0135826a04d209a0133826604ca0990131826204c2098012f825e04ba097012d825a04b2096012b825604aa0950129825204a20940127824e049a0930125824a049209201238246048a09101218242 else 0x5820b0015f82be057a0af015d82ba05720ae015b82b6056a0ad015982b205620ac015782ae055a0ab015582aa05520aa015382a6054a0a9015182a205420a8014f829e053a0a7014d829a05320a6014b8296052a0a50149829205220a40147828e051a0a30145828a05120a201438286050a0a101418282) else (if page<12 then 0x5fe0bf817e82fc05f60be817c82f805ee0bd817a82f405e60bc817882f009960bbc17702ed05d80bac17502e905d00b9c17302e505c80b8c17102e105c00b7c16f02dd05b80b6c16d02d905b00b5c16b02d505a80b4c26782d205a20b4016782ce059a0b3016582ca05920b2016382c6058a0b1016182c2 else 0x67e0cf819e833c06760ce819c8338066e0cd819a833406660cc81988330065e0cb8196832c06560ca81948328064e0c98192832406460c881908320063e0c7818e831c06360c6818c8318062e0c5818a831406260c481888310061e0c38186830c06160c281848308060e0c18182830406060c081808300)) else (if page<15 then (if page<14 then 0x7020dfc1bf037d06f80dec1bd037906f00ddc1bb037506e80dcc1b8837006de0db81b6836c14880dac1b5036906d00d9c1b3036506c80d8c1b1036106c00d7c1af035d06b60d681ac835806ae0d581aa835406a60d481a88350069e0d381a6834c06960d281a48348068e0d181a2834406860d081a08340 else 0x7860f081e083c0077e0ef81de83bc07760ee81dc83b8076e0ed81da83b407660ec81d883b0075e0eb81d683ac07560ea41d403a7074c0e941d203a307440e841d0039f073c0e741ce039b07340e641cc0397072c0e541ca039307240e441c8038f071c0e341c6038b07140e201c38386070a0e101c18382) else (if page<16 then 0x80a10102018402080210001ff83fe07fa0ff01fd83fa07f20fe01fb83f607ea0fd01f883f007de0fb81f683ec07d60fa81f483e807ce0f981f283e407c60f881f083e007be0f781ee83dc07b60f681ec83d807ae0f581ea83d407a60f481e883d0079e0f381e683cc07960f281e483c8078e0f181e283c4 else (if page<17 then 0x88a111022184420882110021f843e087a10f021d843a087210e021b8436086a10d02198432086210c0217842e085a10b0215842a085210a02138426084a109021184220842108020f841e083a107020d841a0832106020b8416082a1050209841208221040207840e081a1030205840a081210202038406 else 0x90a121024184820902120023f847e08fa11f023d847a08f211e023b847608ea11d0239847208e211c0237846e08da11b0235846a08d211a0233846608ca1190231846208c2118022f845e08ba117022d845a08b2116022b845608aa1150229845208a21140227844e089a1130225844a089211202238446))))) else (if page<27 then (if page<22 then (if page<20 then (if page<19 then 0x984130426004bf097c12f025d84ba097212e025b84b6096a12d025984b2096212c025784ae095a12b025584aa095212a025384a6094a129025184a20942128024f849e093a127024d849a093212602478497092c2a6424a84941a10124c249049109201238246848c2402272424504890910121c2430cf8 else 0xa0a141028185020a02140027f84fe09fa13f027d84f909f013dc27b04f509e613c827884f009de13b827684ec09d613a827484e809ce13985d484e509c8138c27104e109c0137c26f0aaf09ba137026d84da09b2136026b84d609aa135026984d209a2134026704cd09984a2426504c9098c131426204c3) else (if page<21 then 0xa82150029f853e0a7a14f029d853a0e06287029c85380a6e14d829a85340a6614c894505310a6014bc297052d0a5814ac29505290a50149c29305250a48148c29105210a40147c28f051d0a38146c28d05190a30145c28b05150a28144c28905110a20143c287050d0a18178c285850a0a1214202838506 else 0xb0416042c0057f0afc15f42be057b0af415e42bc05770aec15d42ba05730ae415c42b8056f0adc15b42b6056b0ad415a42b405670acc15942b205630ac415842b0055f0abc15742ae055b0ab415642ac05570aac15542aa05530aa415442a8054f0a9c15342a6054b0a9415202a385460a8a15102a18542)) else (if page<24 then (if page<23 then 0xb8417042e005bf0b7c16f42de05bb0b7416e42dc05b70b6c16d42da05b30b6416c42d805af0b5c16b42d605ab0b5416a42d405a70b4c16942d205a30b4416842d0059f0b3c16742ce059b0b3416642cc05970b2c16542ca05930b2416442c8058f0b1c16342c6058b0b1416242c405870b0c16142c20583 else 0xc04180430005ff0bfc17f42fe05fb0bf417e42fc05f70bec17d42fa05f30dfc17742f885f00bde17b82f685ec0bd617a82f485e80bce179867d85e50bc817842f005df0bbc1c003e905dc0bb617682ec85d80bae17582ea85d40ba617482e885d00b9e17382e685cc0b9617282e405c70b8c17142e205c3) else (if page<25 then 0xc841904320063f0c7c18f431e063b0c7418e431c06370c6c18d431a06330c6418c4318062f0c5c18b4316062b0c5418a431406270c4c189431206230c441884310061f0c3c187430e061b0c34186430c06170c2c185430a06130c241844308060f0c1c1834306060b0c14182430406070c0c18143020603 else (if page<26 then 0xcf619e833c86780cee19d833a86740ce619c833886700cde19b8336866c0dd819ac9458cf90dd6272833512900cd219a0333928c0ccc199433206630cc41984330065f0cbc197432e065b0cb4196432c06570cac195432a06530ca41944328064f0c9c1934326064b0c94192432406470c8c19143220643 else 0xd6a1ad035986b20d621ac035786ae0d5a1ab035586aa0d521aa035386a60d4a1a9035186a20d421a8034f869e0d3a1a7034d869a0d321a6034b86960d2a1a5034986920d221a40347868e0d1a1a30345868a0d121a2034386860d0a1a1034186820d021a0033f867e0cfa01f01ae03f202e805c827d0d03)))) else (if page<32 then (if page<29 then (if page<28 then 0xdec1bd437a06f30de41bc437806ef0ddc1bb43ce86e90dd01b9c37306e40dc61b8837086e00dbe1b7836e84bd0db81b6c36d06d90db01b5c36b06d50da81b4c36906d10da01b3c36706cd0d981b2c36506c90d901b1c10587860d8c1b1436206c20d82081435f86be0d7a1af035d86ba0d721ae035b86b6 else 0xe761ce839c87380e6e1cd839a87340e661cc839887300e5e1cb8395872a0e521c9c39307250e481c8c39107210e401c7c38f071d0e381c6c38d07190e301c5c38b07150e281c4c38907110e201c3c387070d0e181c2c38507090e101c1c383070500101c1038107010dfe1bf437e06fb0df41be437c06f7) else (if page<30 then 0xef61de83bc87780eee1dd83ba87740ee61dc83b887700ede1db83b6876c0ed61da83b487680ece1d983b287640ec61d883b087600ebe1d783ae875c0eb61d683ac87580eae1d583aa87540ea61d483a887500e9e1d383a6874c0e961d283a487480e8e1d183a287440e861d083a087400e7e1cf839e873c else (if page<31 then 0xf841f043e007bf0f7c1ef43de07bb0f741ee43dc07b70f6c1ed43da07b30f641ec43d807af0f5c1eb43d607ab0f541ea43d407a70f4c1e943d207a30f441e843d0079f0f3c1e6c3cd07990f301e5894407940f261e443c7878e0f1a1e303c5878a0f121e203c287840f061e083c087800efe1df83be877c else 0x1004200440007ff0ffc1ff43fe07fb0ff41fe43fc07f70fec1fd43fa07f30fe41fc43f807ef0fdc1fb43f607eb0fd41fa43f407e70fcc1f943f207e30fc41f843f007df0fbc1f743ee07db0fb41f643ec07d70fac1f543ea07d30fa21f403e78cea0f9c1f343ca87cc0f961f283e407c70f8c1f143e207c3))) else (if page<34 then (if page<33 then 0x10842104420083f107c20f441e083b107420e441c0837106c20d441a0833106420c4418082f105c20b4416082b105420a44140827104c2094412082310442084410081f103c207440e081b1034206440c0817102c205440a081310242044408080f101c2034406080b101420244040807100c20144020803 else 0x11042204440087f10fc21f443e087b10f421e443c087710ec21d443a087310e421c4438086f10dc21b4436086b10d421a4434086710cc2194432086310c42184430085f10bc217442e085b10b4216442c085710ac215442a085310a42144428084f109c2134426084b109421244240847108c21144220843) else (if page<35 then 0x1182230045f88be117a22f045d88ba117222e045b88b6116a22d045988b2116222c045788ae115a22b045588aa115222a045388a6114a229045188a21142228044f889e113a227044d889a1132226044b8896112a2250449889211222240447888e111a2230445888a111222203600887110c22144420883 else (if page<36 then 0x1202240047f88fe11fa23f047d88fa11f223e047b88f611ea23d047988f211e223c047788ee11da23b047588ea11d223a047388e611ca239047188e211c2238046f88de11ba237046d88da11b2236046b88d611aa235046988d211a2234046788ce119a233046588ca1192232046388c6118a231046188c2 else 0x1282250049f893e127a24f049d893a127224e049b8936126a24d04998932126224c0497892e125a24b0495892a125224a04938926124a249049189221242248048f891e123a247048d891a1232246048b8916122a2450489891212222440487890e121a2430485890a121224204838906120a24104818902)))))) else (if page<56 then (if page<46 then (if page<41 then (if page<39 then (if page<38 then 0x130226004bf897e12fa25f04bd897a12f225e04bb897612ea25d04b9897212e225c04b7896e12da25b04b5896a12d225a04b3896612ca25904b1896212c225804af895e12ba25704ad895a12b225604ab895612aa25504a9895212a225404a7894e129a25304a5894a129225204a38946128a25104a18942 else 0x138026fc4df09bd137826ec4dd09b9137026dc4db09b5136826cc4d909b1136026bc4d709ad135826ac4d509a91350269c4d309a51348268c4d109a11340267c4cf099d1338266c4cd09991330265c4cb0995132834344c98992132226404c7898e131a26304c5898a131226204c38986130a26104c18982) else (if page<40 then 0x140228004ff89fe13fa27f04fd89fa13f227e04fb89f613ea27d04f989f213e227c04f789ee13da27b04f589ea13d0279c4f309e513c8278c4f109e113c0277c4ef09dd13b8276c4ed09d913b0275c4eb09d513a8274c4e909d113a0273c4e709cd1398272c4e409c70f3827184e289c41386270827a09c1 else 0x148429045200a3f147c28f451e0a3b147428e451c0a37146c28d451a0a33146428c45180a2f145c28b45160a2b145428a45140a26144a28905118a22144228805520a1f143c287450d8a1a1432286050b8a16142a28505098a12142228405078a0d1418282c5050a091410281c5030d12140a28105018a02)) else (if page<43 then (if page<42 then 0x15062a085408a8014fe29f853e8a7c14f629e853c8a7814ee29d853a8a7414e629c85388a7014de29b85368a6c14d629a85348a6814ce29985328a6414c629885308a6014be297852e8a5c14b6296852c8a5814ae295852a8a5414a629485288a50149e29385268a4c149629285248a48148e29185228a43 else 0x15882b0c5610ac115802afc55f0abd15782aec55d0ab915702adc55b0ab515682acc5590797155c2ab45560aab15542aa455404c7154e2a985528aa319fc2a885508aa0251a2a7c54f0a9d15382a6c54d0a98152e2a5854a8a9415262a485488a90151e2a385468a8c15162a285448a88150e2a185428a84) else (if page<44 then 0x160a2c105818b0216022c0057f8afe15fa2bf057d8afa15f22be057b8af615ea2bd05798af215e22bc05778aee15da2bb05758aea15d02b9c5730ae515c82b8c5710ae115c02b7c56f0add15b82b6c56d0ad915b017c856b0ad515a82b4c5690ad115a02b3c5670acd15982b2c5650ac915902b1c5630ac5 else (if page<45 then 0x168a2d105a18b4216822d0059f8b3e167a2cf059d8b3a16722ce059b8b36166a2cd05998b3216622cc05978b2e165a2cb05958b2a16522ca05938b26164a2c905918b2216422c8058f8b1e163a2c7058d8b1a16322c6058b8b16162a2c505898b1216222c405878b0e161a2c305858b0a16122c205838b06 else 0x170a2e105c18b8217022e005bf8b7e16fa2df05bd8b7a16f22de05bb8b7616ea2dd05b98b7216e22dc05b78b6e16da2db05b58b6a16d22da05b38b6616ca2d905b18b6216c22d805af8b5e16ba2d705ad8b5a16b22d605ab8b5616aa2d505a98b5216a22d405a78b4e169a2d305a58b4a16922d205a38b46)))) else (if page<51 then (if page<48 then (if page<47 then 0x178e2f185e28bc417862f085e08bc0177e2ef85de8bbc17762ee85dc8bb8176e2ed85da8bb417662ec85d88bb0175e2eb85d60bab17542ea05d38ba6174a2e905d18ba217422e805cf8b9e173a2e705cd8b9a17322e605cb8b96172a2e505c98b9217222e405c78b8e171a2e305c58b8a17122e205c38b86 else 0x180e30186028c04180630086008c0017fe2ff85fe8bfc17f62fe85fc8bf817ee2fd85fa8bf417e62fc85f88bf017de2fb85f68bec17d62fa85f48be817ce2f985f28be417c62f885f08be017be2f785ee8bdc17b62f685ec8bd817ae2f585ea8bd417a62f485e88bd0179e2f385e68bcc17962f285e48bc8) else (if page<49 then 0x188e31186228c44188631086208c40187e30f861e8c3c187630e861c8c38186e30d861a8c34186630c86188c30185e30b86168c2c185630a86148c28184e30986128c24184630886108c20183e307860e8c1c1836306860c8c18182e305860a8c14182630486088c10181e30386068c0c181630286048c08 else (if page<50 then 0x190e32186428c84190632086408c8018fe31f863e8c7c18f631e863c8c7818ee31d863a8c7418e631c86388c7018de31b86368c6c18d631a86348c6818ce31986328c6418c631886308c6018be317862e8c5c18b6316862c8c5818ae315862a8c5418a631486288c50189e31386268c4c189631286248c48 else 0x198e33186628cc4198633086608cc0197e32f865e8cbc197632e865c8cb8196e32d865a8cb4196632c86588cb0195e32b86568cac195632a86548ca8194e32986528ca4194632886508ca0193e327864e8c9c1936326864c8c98192e325864a8c94192632486488c90191e32386468c8c191632286448c88))) else (if page<53 then (if page<52 then 0x19fe1ba81c48d02205e1e1c0d00cf719fa33f06798cf619e833c46780cef19dc33b410d84c8251c17245070ae90a92122c0d38cec19d633a46740ce719cc339467206e519c633886708ce019be337866e8cdc19b6336866c8cd819ae335866a8cd419a633486688cd0199e33386668ccc199633286648cc8 else 0x1a7c34f469e0d3b1a7434e469c0d371a6c34d469a0d331a6434c46980d2f1a5c34b46960d2b1a5434a46940d271a4c34946920d231a4434846900d1f1a3c347468e0d1b1a3434646cc0d181a2e345868a8d141a2634446880d0f02e234386860d0b1a1434242f103f320ae341c6830d051a0833c86808d00) else (if page<54 then 0x1afc35f46be0d7b1af435e46bc0d771aec35d46ba0d731ae435c46b80d6f1adc35b46b60d6b1ad435a46b40d671acc35946b20d631ac435846b00d5f1abc35746ae0d5b1ab435646ac0d571aac35546aa0d531aa435446a80d4f1a9c35346a60d4b1a9435246a40d471a8c35146a20d431a8435046a00d3f else (if page<55 then 0x1b7e36f86de8dbc1b7636e86dc8db81b6e36d86da8db41b6636c86d88db01b5e36b86d68dac1b5636a86d48da81b4e36986d28da41b4636886d08da01b3e36786ce8d9c1b3636686cc8d971b2c36546ca0d931b2436446c80d8f1b1c36346c60d8b1b1436246c40d871b0c36146c20d831b0436046c00d7f else 0x1bfe37f86fe8dfc1bf637e86fc8df81bee37d86fa8df41be637c86f88df01bde37b86f68dec1bd637a86f48de81bce37986f28de41bc637886f08de01bbe37786ee8ddc1bb637686ec8dd81bae37586ea8dd41ba637486e88dd01b9e37386e68dcc1b9637286e48dc81b8e37186e28dc41b8637086e08dc0))))) else (if page<65 then (if page<60 then (if page<58 then (if page<57 then 0x1c7e38f871e8e3c1c7638e871c8e381c6e38d871a8e341c6638c87188e301c5e38b87168e2c1c5638a87148e281c4e38987128e241c4638887108e201c3e387870e8e1c1c36386870c8e181c2e385870a8e141c2638487088e101c1e38387068e0c1c1638287048e081c0e38187028e041c0638087008e00 else 0x1cfc39f473e0e7b1cf439e473c0e771cec39d473a03721ce639c87388e701cde39b87368e6c1cd639a87348e681cce39987328e641cc639887308e601cbe397872e8e5c1cb6396872c8e581cae395872a8e541ca639487288e501c9e39387268e4c1c9639287248e481c8e39187228e441c8639087208e40) else (if page<59 then 0x1d7c3af475e0ebb1d743ae475c0eb71d6c3ad475a0eb31d643ac47580eaf1d5c3ab47560eab1d543aa47540ea71d4c3a947520ea31d443a847500e9f1d3c3a7474e0e9b1d343a6474c0e971d2c3a5474a0e931d243a447480e8f1d1c3a347460e8b1d143a247440e871d0c3a147420e831d043a047400e7f else 0x1dfc3bf477e0efb1df43be477c0ef71dec3bd477a0ef31de43bc47780eef1ddc3bb47760eeb1dd43ba47740ee71dcc3b947720ee31dc43b847700edf1dbc3b7476e0edb1db43b6476c0ed71dac3b5476a0ed31da43b447680ecf1d9c3b347660ecb1d943b247640ec71d8c3b147620ec31d843b047600ebf)) else (if page<62 then (if page<61 then 0x1e7c3cf479e0f3b1e743ce479c0f371e6c3cd479a0f331e643cc47980f2f1e5c3cb47960f2b1e543ca47940f271e4c3c947920f231e443c847900f1f1e3c3c7478e0f1b1e343c6478c0f171e2c3c5478a0f131e243c447880f0f1e1c3c347860f0b1e143c247840f071e0c3c147820f031e043c047800eff else 0x1efc3df47be0f7b1ef43de47bc0f771eec3dd47ba0f731ee43dc47b80f6f1edc3db47b60f6b1ed43da47b40f671ecc3d947b20f631ec43d847b00f5f1ebc3d747ae0f5b1eb43d647ac0f571eac3d547aa0f531ea43d447a80f4f1e9c3d347a60f4b1e943d247a40f471e8c3d147a20f431e843d047a00f3f) else (if page<63 then 0x1f7c3ef47de0fbb1f743ee47dc0fb71f6c3ed47da0fb31f643ec47d80faf1f5c3eb47d60fab1f543ea47d40fa71f4c3e947d20fa31f443e847d00f9f1f3c3e747ce0f9b1f343e647cc0f971f2c3e547ca0f931f243e447c80f8f1f1c3e347c60f8b1f143e247c40f871f0c3e147c20f831f043e047c00f7f else (if page<64 then 0x1ffc3ff47fe0ffb1ff43fe47fc0ff71fec3fd47fa0ff31fe43fc47f80fef1fdc3fb47f60feb1fd43fa47f40fe71fcc3f947f20fe31fc43f847f00fdf1fbc3f747ee0fdb1fb43f647ec0fd71fac3f547ea0fd31fa43f447e80fcf1f9c3f347e60fcb1f943f247e40fc71f8c3f147e20fc31f843f047e00fbf else 0x207e40f881e903c207640e881c9038206e40d881a9034206640c88189030205c40b4816102b205440a48141027204c4094812102320444084810101f203c407480e101b2034406480c1017202c405480a101320244044808100f201c4034806100b201440248041007200c40148021003200440048000fff)))) else (if page<70 then (if page<67 then (if page<66 then 0x210041fc83f107d20f841ec83d107920f041dc83b107520e841cc839107120e041bc837106d20d841ac835106920d0419c833106520c8418c831106120c0417c82f105d20b8416c82d105920b0415882a905420a641488289050209e4138826904c209641288249048208e41188229044208641088209040 else 0x218042fc85f10bd217842ec85d10b9217042dc85b10b5216842cc85910b1216042bc85710ad215842ac85510a92150429c85310a52148428c85110a12140427c84f109d2138426c84d10992130425c84b10952128424c84910912120423c847108d2118422c84510892110421c84310852108420c8411081) else (if page<68 then 0x220043fc87f10fd21f843ec87d10f921f043dc87b10f521e843cc87910f121e043bc87710ed21d843ac87510e921d0439c87310e521c8438c87110e121c0437c86f10dd21b8436c86d10d921b0435c86b10d521a8434c86910d121a0433c86710cd2198432c86510c92190431c86310c52188430c86110c1 else (if page<69 then 0x228044fc89f113d227844ec89d1139227044dc89b1135226844cc8991131226044bc897112d225844ac89511292250449c89311252248448c89111212240447c88f111d2238446c88d11192230445c88b11152228444c88911112220443c887110d2218442c88511092210441c88311052208440c8811101 else 0x230045fc8bf117d22f845ec8bd117922f045dc8bb117522e845cc8b9117122e045bc8b7116d22d845ac8b5116922d0459c8b3116522c8458c8b1116122c0457c8af115d22b8456c8ad115922b0455c8ab115522a8454c8a9115122a0453c8a7114d2298452c8a511492290451c8a311452288450c8a11141))) else (if page<72 then (if page<71 then 0x238046fc8df11bd237846ec8dd11b9237046dc8db11b5236846cc8d911b1236046bc8d711ad235846ac8d511a92350469c8d311a52348468c8d111a12340467c8cf119d2338466c8cd11992330465c8cb11952328464c8c911912320463c8c7118d2318462c8c511892310461c8c311852308460c8c11181 else 0x240047fc8ff11fd23f847ec8fd11f923f047dc8fb11f523e847cc8f911f123e047bc8f711ed23d847ac8f511e923d0479c8f311e523c8478c8f111e123c0477c8ef11dd23b8476c8ed11d923b0475c8eb11d523a8474c8e911d123a0473c8e711cd2398472c8e511c92390471c8e311c52388470c8e111c1) else (if page<73 then 0x2482490091f923e247a48f091d923a247248e091b9236246a48d09199232246248c0917922e245a48b0915922a245248a09139226244a489091192222442488090f921e243a487090d921a2432486090b9216242a4850909921224224840907920e241a4830905920a241248209039206240a48109019202 else (if page<74 then 0x25024a0093f927e24fa49f093d927a24f249e093b927624ea49d0939927224e249c0937926e24da49b0935926a24d249a0933926624ca4990931926224c2498092f925e24ba497092d925a24b2496092b925624aa4950929925224a24940927924e249a4930925924a249249209239246248a49109219242 else 0x1286250a4a109419282))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank10732) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank10732]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank10732]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank10732]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank10732]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank10732]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank10732]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank10732]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank10732]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank10732]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank10732]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank10732]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank10732]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank10732]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank10732]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank10732]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank10732]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank10732]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank10732]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank10732]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank10732]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank10732]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank10732]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank10732]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank10732]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank10732]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank10732]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank10732]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank10732]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank10732]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank10732]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank10732]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank10732]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank10732]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank10732]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank10732]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank10732]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank10732]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank10732]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank10732]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank10732]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank10732]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank10732]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank10732]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank10732]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank10732]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank10732]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank10732]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank10732]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank10732]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank10732]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank10732]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank10732]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank10732]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank10732]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank10732]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank10732]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank10732]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank10732]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank10732]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank10732]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank10732]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank10732]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank10732]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank10732]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank10732]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank10732]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank10732]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank10732]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank10732]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank10732]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank10732]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank10732]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank10732]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank10732]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 5, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank10732]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<4741) : wantedMask i=outRhs i := by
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
theorem exactCore (f : Nat → Bool) (h : ∀ j<4743, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank10208) j)) : ∀ i<4741, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  exact U25CarryPilot.exactCore
