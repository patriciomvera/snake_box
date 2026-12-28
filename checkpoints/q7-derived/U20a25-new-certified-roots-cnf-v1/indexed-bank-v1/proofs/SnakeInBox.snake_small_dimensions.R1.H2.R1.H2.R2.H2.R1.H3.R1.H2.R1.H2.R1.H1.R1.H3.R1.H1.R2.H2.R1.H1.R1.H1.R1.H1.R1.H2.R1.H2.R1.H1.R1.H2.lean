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
    let pair : Nat × Nat := if page<75 then (if page<37 then (if page<18 then (if page<9 then (if page<4 then (if page<2 then (if page<1 then (0x2f339177330214300f0a1f1f11010e150f03019d0c340c030d03090c090201a708020e02080737080301a005020a0e020a0512250a0b0230e001fc4f20510f0729080332dc01c0160a10010e070301af220705020a020110090403c520070c04031b02a201994020010f040b090332dc01cf02051a01040a080301872d02a52d32a8045c35080418031d07040501c501e0030d0c0c1804030903090c0203cd0818080808040808020425040c030306070236ee043503091806032f8d02b449082f29081014090303bc08111404070d070301af260a0c1a05042d33cf01800608140d2508053793010603d5010603d1010603cd010603c9010603c5010603c02010030436ff1424070508060332dc507f070a10010608090401c4110c0c030d0c070503120b050b0305040309010205020031be018602010183010101e0100807040201f008040341050104b43284380c0228060103ad010503a9010503a038040321050131cc201805057a0414080103c5010503b038040311050101952b3906180d060101c020100f040201c0201c0309050136b84402210705011001d70a0e10080706080101c020100807050231e847300f01050601338c04852010080604070130fa105720600a0e09070f03030c0132c2010204c501020185010236e33c0b091e050233dc0201800a040232ec01030189010334c45a2656040378010408010331e801800604040201c02018070302040700,532) else (0x318a01e1170106050301e535b1020533b10280240304338d03d831070319010408090271018007071206060201a708020707020f37010c0a0101c020100304019f2127090f0309070133e5040801c8040238010220010333b1040c04080601290f0a3f1b200d021801023001031010020204872f8503ef04033c0c070208010233e5091728030185060333e50642030e7706033c01031c01030c010333d21c030c0d1c01840b04080a0133982c400c04030c3d080203db2fb103a310542018070234af01f807033d045108080204b5328a431d14040f0703260a0905031506040c0807031203050708010601012f853f02fc260918191016050a01061ad20202061ad102023c01022ed903b3086704032f31dd019f41100f03650803202002021c0102300103101002020c0102380103180103080802020404020132d2018060070c054807022d33d901e003071b028301ce12100107074109023192740c2f18192807022d5b2d32d357200937390f20210c0201af143c031e050232860408340417210703318a018040201818060230dd59304f050408030d02160b02713402082603070208070c0b032eab028b30027e4f090810090414090818040315070204872f8503d61d033c06032d33fb01b7301805042d33fb01b33d080710070304a80f07090705032d34887136082e020208070c04110d0201872d5b2d328b01c818100f0306300f350e0335db7c03240428190c03050a00,535)) else (if page<3 then (0x36f60c1424040302d2318a2501aa0821060401e535910917040720401f07020b0c0901170304140d012f9002f8041f14240f1a130901318a01801f22162209070201c00f111f0311060101b11ac6020201b31ac50202328804018303024001023001020801020410020133cd0411076e08100202420a0236da180206039b142904061e06026e2f8502af01c01b020305080404b531eb1f241c1c04011709036e2f853f01f0019b152b02030513040c0d0236da21040335050401bb14111c040432a55940241b05041803090a0233845020470917091f080332f004af0807090705070230b50395330203040120030902328a5a03030117010207090301db100e01020304020f09010e01012f30871b028301804e121001460a0201e00b0c080339060201e001100a0438060233d43003040c1406032d01f92fd601b0301c0606780b300b0231b8372020690126070201c027020431c61b213807180818080302ea6018072612060302a301af1237040401c130070718050201f00807030401f009060315050236e605300f0913060201c3041910040360019007080c0431010f0f0a02318a7b085d01180603318a01806001170504349e085c1804020420080532dc01af180f0a10010e080232d05c643e0d050233af01fc0d375b20060401c01b24030337241b0a0e0c0603348601893a031a1c03070301e11b01020c050204b52ebc1c03a90188050335aa08385030050401c01728030332c202e901bd0226050302a72801980f040602a728019f08300523070302eb308503bf6721070603318a01e1020501c0211806080c050700,592) else (0x36e308040321050203a41804031105021b02834e018909100f03023f0a0132b20608380801020c080231b87710390f083c070132d458062208381e35080132a420018040010f0f050c090231ef4041250333060136da0c09032409062d080101f730cf01801031372b070132f003a641071424060301b7091f030414040b0d0818060232f003e7071818110f070201c11e11010e0502338d03ca0f09010e29072409012d33f901df11010e060301af1138030430fc0190084f11050430fc01900858040501c03008070321060101b11ab6020201b31ab502024001022001020801020420020133e5040874182506020c03840802050602151e131f0b013191792618110504318a0180400f082106022d01f931866f1c042c251c090231850185241802021c0401170a0230a102bb01802f1819101b0801318a0180410e08220602318a0180370a1f18011a080133d161163804022d32cf018060170b2d0702318a0180410e082418070102e81f0243061203031509013001cf12120c30060201e0130c032d0502160a08781f28060232d45806620f0f21070202eb33ab0a43330a0509080301c137020407091711040433f93006087801073208090436a05f20010707060332c401e7070308050401f1070106040301c126140304713e03231601041008025729040f05030d070202d001072d02a5318a01cf08210603019f301118040301e302a42f8502d8019220090117090336de2419040612060333ac303817070d0d070302ff30f9310197380906030a430a290a0702050306070b0204b532ae380505120106080204872f8503ea0c380414050800,600))) else (if page<6 then (if page<5 then (0x300103101002020e010238010318010308080202060202012f33fb42027c3008072109021001e0010707090711080236d1010703930107038b01070387010702ff40201008060107080002eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f008060141050101c0300807040201c0300e030301c038020401f008060121050131f5150f111509016918090132ac2a56402a15090810090a0201bb25020401c0201807040201c0201e030301c038020401e018060111050130030606150c060101c020100f040201c0201e030301c030020401e0100e01090501042c040802051d070202b1396c0a410203100a040a0101c02010080703060101b2101707110c0202030c0a0230b630024e304f050408100212040d0202ea6c0a4102030407050a0202060d00018701e132f6106c0c0b61080101b3018733bd145324500701018933a31812025a180408490a0136de080c184805012d30b51b01ff0180520e0b0512450b0136da0c0c030336e30305071c4406011b02834e01890910030c080301e0100807040301d709100b04034107011010020218010308040c04090503080802021c01030c0103040440050400,469) else (0x1c02010030401c00f18090f030607012f8502b301804020240705080130e6018040201014060233b62f0208018e08111f080301b828100f3a0701670804019f28082104042d31fd018e11411e010925410a0501c02010030432ac30507f050202090f0f0a0301cf1210030401c10629010e05060201c0201f030401c030020501e0100f0302040601318a0180053b20011716080201952b013707100f07020a764019120f050a050202080c0010100202180802021e01030e0103060240030136ef100807110806032c32c56801fe060c0186012f01050207220e0120010230100202380103080802023e01030e0103060220030102b201c0030c111f060201807807050905032d33ed0e01ea060105020710120b0130010220200202100102380103180802023e01031e0103060210030132f103f00e300107071308025d33af380180061111180709030601da030318010204030f0a0101c02018030401e0010e0907050d07010c0101082f01802908100106080331e6094e3222220408080201e001170705030a0701380102180102300103101002020801023e01031e01030e020803010401013e0102202002021e02070300,437)) else (if page<7 then (0x35ed571a111028060302a301c0012f0805033e572b310707060202339f38018a2e0b0421080101c0300807031e0601329702a80402019720060201b1102f03042f050309101709070435ad7e12070920060f08030e724f2906010509080301c02711030401c001060f03020430050534a83501aa11040501c126020601a708062309080705080201c0300f030401c038020501f0080703021c0601318a7b083d20180602192603020408060502eb33b5373f0a050632db01913f030707070504180a01328a183f030707110703318a018060011701021508015001a807120f0f110f10090232f004aa0508070907070232d401853b38040402b301c020180106060201b534c14e3242020411080101c0201807030e060101c11e1907140d060131b80180370c1d240602318a01804020180c06022ed802b201803828190603318a0180570901180b07022f33a5353248050331b841401046050401b718082804031e625f1906010519080310570a0f40270a0e050b0a0334a9780a021c172107042d33af01bb25040501c02018030436d60841080705060543380401100306052f12063803020407080301b70a3803044601ed01a6112919060401b70a370106050301d90719040205060201c0201f030401c038020501e01807030401d7091b0403020c0701018a45181e04011307060945181903020401070c040705020a0f0101e0011806053306022d31d301b81f09100f3a0701670b036001970809073106056001900f091f19010f0f090202d030e61f1010416010030c090b0101e019040205050707010a29060906051606080900,594) else (if page<8 then (0x318a770e5c0e0a0f060a0900339a0711032d1015018a0801018001011010020218010308084003012001035919fa02045b19f91e030308023e030120043c0301048220020238082003011e1ab802031e1ab7020340010308021e03010804020202021c0301103002022020020204a2010320100202380103180810030140010308020e03014004020202020c0301083802022020020204a2010320180202300103101002023001031008080301400103200103211ab20204231ab11e02060501400103200402020202040301308a01e0180d6a05034a201f03022e30ce019005035116031c09026a100f03024a3802037a010401853b3f08070109070061480c0305071d1807420f0b032d32d357101069030d0f410a0101e0100807033e060101e01002050180610f0807050301e010090605050201e0100f030401e018020501f0080703023c060132d32603486739060102e931c3113f782806013d582b38040301af14350721080600,363) else (0x48931e1045c410c06025b651b101405032d358d5b045c0505019f1c41030401c11a21030401c020020501c11f1c03040302fb5e021a020109070201c0201f030401fc0303060402048731e304253741080408090101cf1c02181c050501eb021804140403070402ae01aa1c0218021a02010902060c0102ae01817e03043a03d4020802b101dd021a0201090305090101c020100f040301e00709070803020c080034e10101019d33c602017132c30c01a3040133b40c0201a1040102a531b70202038b018702010180010160010140010130010124010122010133c601801d030110010101fc030909040108010101c020100f060501040101020b020001f00e0141040103211904030c24070103af010503aa010503a7010503a20105039f0105039b0105300c022220300c0222090136a0241a142e05043e5722091f1206040e2807050c2c04252b01290707071f0f0104b5328a052209100f111809022f01cb318a1f1808465c0803318a4f36020831210703318a0180051a300504318a0180053218120603318a0180053b0f110117160901318a0180053b0f2a15070131a237400e1a184314080101952c28120410060232f003d463030536c42b380709070602029034b4322302010306090903040f0d01318a0180053b0f11180c0a0901318a0180053b380c03070a0900,495))))) else (if page<13 then (if page<11 then (if page<10 then (0x1c0201e010905022f864503c7041a010306080201c03e020501e01e01050408060101c00f140d030c060230b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e030120083803014001021001020420020102a432a302020818020110300202201002023c0410030132880a02065d0c06070240010320010304020e0301400802020206080301043c020220200202201c020230010310100202300103100c04030101c020100c0305014001032001031002020d0400018060100c03033e07012d32cf0180610f18060233d1611b0c0402027e6010020d0603018060100c03050301fe01eb060b01020907022d32cf7b083825220703018060100f04040180601c030502b301f0020601807002065101801f030601e0100c03030638070130e3039d2b070a020a0702038c0c35030536eb010603ad010603a8010603a5010603a00106039d01060398300c030918060133af02a0071504403b0908030904140d0101c0201c03030e0c0700,382) else (0x32810e7b030202a52dfe03a22071050230a302f32f090c0e6e070201c0201f0306050201c0201f05040301c03f020501e01f02051a06190302040807012f31b7027e040231802017097106021008000180010160200202700103101002027e01031e01030e024003010180010320010310043c0301018001032001031001030208020204043803014001021001020220020108180201103002022020020208180202201010030140010320010302040c0301200802020404080301023e0202202002022d31fd019f411e0109670803201e02021010020230010310010302010332ac01c03f0a0710010e020f0a00018060100e01053c070130b71b01fd542c5d0310180902018060100e010906020180600d120404018060100f04040180601e0305018070020601e0100e01050438070136e9010603ab010603a6010603a30106039e01060397300e010918060101c7081107170111070101c0201e01050c060131b2018040201e0a080e0800,365)) else (if page<12 then (0x36f018110e010915070132ef400202103002022f85048a020330b801c03f0355050320200202200103101010030133c42807122603020517090230b61801a83f0a070106090f0a0132dc7d32180f0a06030180403f0a071106020180403f030f10060240010320020e030103db2f8502af5b045c44070201c00f300302041b07020180403f090b1006024001032004020232ce020189371e07061101020c0b0130b6027c043e021d031805144f0117060910012f8602ac7d043c123607022f8504aa02034001032008020232ac0180403f05021a07080202010332d401853b38010606020401030e52051b172a170304080a0130a1426101e709311e041c3503110c0031e601022d31b9018003012f851a02c739081f7a07012f8501bb01af141d05042ed2181b516a018f031d20111018780d012eea1b01bb0196193128070338019711071805073801a807090f19100f0901770b015001901f090f1913020a0a27500c012eea0198340a01960c0d110303100a2927140f0201e0100f03023c060101e01f020501f00f03020438060134c4500a26262a060102d431b870070e332f21080131907f20211f20090107200a01318a1c03110c03090416025c0b0201c0300f03021c060133811076130402019e2f85038a107712060201c0300f0303020a02290a0906023381100183030401c03f020501f00f030204180601328f200183030230a2038907030710041559060a0e0c0131e1010431c320200185040231f9200183030301c0201f03020c06012eef02ea4009018008100700,573) else (0x6001014801014401014201012001010801010401010213020003a6010503a30105039e0105039b0105039701050393010518040242201804024209010612060103020c3608010308040c0411330701039803041f0406039807051a02041c0125090103da010403d6040321040132d618061940021d0701038c0718014005020393180110300712070034843b040201ca0501018001011b02d10189200402101040030120010310023e03012001031004020202023c03011b03d12903032001031008020202060202040438030132f91b3708213037070132c51b02ce7c1020050b3009012e338006127705022020020233986702033010020232914f37030334ab0104019d3390070920050101ff060a201105024330b70180403f0a071f080140010310021e03011b01db767a0f05043b080240010310041c03012f8502b36120105e060230861b02d8018230180602028a60601f26120602348d0103400103100103019d339709080402020602020404020233f801ee020107040318110900,384))) else (if page<15 then (if page<14 then (0x32d42501b221040360019807120f20060432d4254a68091807070201c0201803040316070001800101600101080102044002012801012401011e010110010103e016370904013808020140010304020603013c0102380802020404020140020203014201b607122906012101150a0001872d0187019e2d5b2fce01af490722730c0103871c09030436e3010603a4010603a10106039c01060399010603950106039018040311050236e31309030809300701018830b0018037090f080924090136e437020432fc7d03340414060202d73e3802020212070201872d34e248030203300f090336e3010603a5010603a00106039c0106039901060395010603903804060e050236960a3e050c270a0e080302eb308503f30c2711070510090133aa6f1c0438191c070232ac245c5f081a070107100a024c3303020202020608040c3303020406020c040c0a01318a018708022f21180b0801038c0441060e07060236fc1d020109120309080136e33903140907060101c01b21030401c0201c0303060601019f221f0117070602402817050401170106050a01318a0180370a1f180a070201be1d021c010207070201c02018070302140700368f010135e1010132e301010180130200,456) else (0x1c0201f030204060131d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f0600201200102080102024002011030020104a82802012d32cf01f8071110202108014040020278010338082003010180010340010308041c030104c001020180010340010308100202040c100301200103081808030130a102d82a281009600c05090140010320010302040403012d31aa02d423180601500803201e02023808020238010318010302060217040036e1010603a20106039f0106039a01060397010603920106038f1806011130060136a136072101190707020180350b350405012108014001883601051c1e060418600b05018040380305019907120f1a0601051c090102eb33f60e01260a090513090101804038030501a907030e2a06060401c03b0301110502018040380704040180403e0305018078020601c0380601050c10070104b23287431d020a04020c0a0a0101a320020501c1021d030432e102c901881e1a031e070336fc010801be0108241d020109120109080101c0201e010504060101e432d32663100721170302051e03160e00,414)) else (if page<16 then (0x20e0202040c3003010a0851271f28060132f9033047201b25070132ac01b0103f03020221080133ae06126f040203b252410302400102082002012d32cf01f80711012f1f0801021e02013298710b04012057070201c31c20030e17060101872d31bc03a6483818070210010236960a3e12260a0e1008012ff001e01f03020c01af070233ac019f0202083802022020020220180803012c33fd02402006092001170a0202be2e32cb437a160707010180403509010513070232d401851a18380a0602081801c003034001032002020232d4254a680a050460019807031529011701060a010a08781f23050201b334c41f201b261f071c09022eef03bb4f2003050601400103200402022f34af05320520041803090202010301c020011701020419080030a201a21001c0012e01910701328a010231e101022d31df02022eef02f04303022eef03902303022eac03ad0204018005012ed702f4407f0401308a01c0192c7b05012f8501b301c01709220579080133a5200e127105012ed701b3019f22371806022f8501b301c01709220e70080131b0180202021c18030c0a6f0b0101e0180703023c060101e0180711040201e01f020501f80703020c3006012ffa1001c0171803100f4609022eea1c01b27c442030012c1a290b0133942807030718472808012f85028b43250b370c02083f030608180e0103903807030e1006012f8503b4790604013288010431db047c04180500,534) else (if page<17 then (0x600103201e02023c01031c0402027c01033c01031c0202030102fe2d31a10239413e07022d01ca31dc610403018040201e0402018931bc206f1005025a31cb040d610e040c08024331dc020431df407d03030180403c0303018060020401c0201c02011b060004b1010101c0201c03040201c0201e030301c03c020401e01c02010181050136dd0106039e0106039b010603920106038f0106038b1c02011130060136dd0106039f0106039a01060396010603920106038f0106038b3c0201091806012cd6067a061a05000180010134f901032d34ce020334817a20030234810192020334997a020330a202d74d4504032f34b43203031808020235b20509100180050334c6126e0303358f320703035d33e767190601400701338701f80a023c5f060320010308023e030101ff030e130402338701f80d3b5f050320010308043c03010233cf019e01053b060101f807030f1e05022d34ee02032f34b43a03032001030801035b34ef02045b34ed011030190600,373) else (0x31a218270306080703060105040203750f01308601e01c030531a24206081006060870090131a23f0306081001050402040a6a0d0159328101a30455030c1420410a0101e01c0303063806010909101a22025031080101e01c03030e050201e01c0309040301e01f020501fc0303060830060101f731b70180240401319c1b0180061e050131b60401830303039d0106039801060394010603900106038d010603883c03030e10060131b7186806120c06011a0109090c0506012f8504ad0202328f01044331b6200183040231f920087b040231d2021c220205170d75090231d9401003033299080873040231d03f050507100a060a680a022eac03e0020302f0704d021c050003af0102202002023c01031c0402023e01031e010302020180030120010201fe010908130502040102024002010180601f06030835070110300201338f6007050c0c0402060c290b0101f731b7061e015b25070101fc0309191f21060140010201fc0309182105024020020204010202200201081802014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02040301018040201c030501403e02022020021b0400,435)))))) else (if page<27 then (if page<22 then (if page<20 then (if page<19 then (0x3287010217328501800301338201bd062417037f070130b201c01d0a1706047808012fb3029f1e2207170d75080130b201bd0624210870070130a202d7131f1803090c08030283111e0f010905096a090130b201bd0624170613070230b201c32426040330a701bf0a1f0a0e09030c09032f861902b13f0a0710040b090330b201c31d28050a06022f8601a101e80a0710040b0901690b012f02bb432eac02eb018006022f02bb2eef02eb255b42070101e01e01050438060101e01f020501fe0105040830060102e9019e2ee903bf070e322307190a0101c03e01050418060101c03e01050c050201c03f020501fe010504081006012eef03b3372020031e07000180010133af01fc0d375b050333af01fc0c0f384c06031c0440030120010304023e030134af01ff12160402200103040838030120010304100202020e020208083003014001020420020102010236d70321011d02011e080135bb0704282a1a3b070802018633ac28083820011a080101c01f20030608060206050c07200a0713080110100201202004030133b301f807030e0829371f033e0b022f02a5328a05161c2507042f02a5328a053205200418090201b501b633d405320920070432ee66051a1822070117030a0104ac010201c03f14680402038d023f020104180702338d03ca251d0e050301c03f0306081106024001032002021d04003286010231dd01022d31db018003012efe02a44202040f090d771c0a00,538) else (0x2d34e93f08380180060535b03b450a30050534b07d0207359815019b030601c31c20030501c7041c18030606030180403f05040401807f020601c03f0302040503028a6060450308060210043d15130e340205090332ac0180403f09050432e15201ff050c313942080535aa08380180040633b301ff2120013610070701c10e30050401071008010180403f0504090f0701019d31910180403f05040c0c090130851c02d85b5718060201c10e300504010e070235ad7c071226030707070902028b01c03f030f0609070132ac0180403f0908090708011801b70a0620030608070306200c002ed70390019c030101800101328108087204011e0240030120010302043c030101f8318a5030053b390701200103020838030120010302100202040c0202080830030135ad01930a202205013e022003012d31ab727e0f090731012f01090f290e0234e8437e0a080d060332e102c90188030534ad018001850e0a23060201fe0102071b1d1f07010204020235b2024037031c23070335f7661f1a03031c07014001030208020234e8437e0f040635ab027c040b0a0623080301fe010608221107070204b531aa0e4111050a0908172302050d0201fe01021606230304180901400103021002020808100301308a01ef090d72050220200202021e020301019d31910180403f0908070301c31c200a0710060235ab601e22072006020f011f0b0032b201801e0300,526)) else (if page<21 then (0x200802020206020204043803010180010320100202020e0202040c0202080830030132860104329c020457040231f81c010307111009460902404002022f8503ea020332880c2f0303328018081708090126080320202003010180010340021e030101f630b31f019d23070e03060d13010e331d0f01018001034004020202021c03010180010340081803010180010340100202020e0202040c0202080810030130b858681709180f0a262009080f210e001b01eb0180600f10063b08015f3070030403db2ee901b1183e6753060d131f050c030180601f030204380701018732f304180a08027c08020180601f03020c06020180601f030605030180601f05040401807f020601e01f030204083007012d32e90180601f030e07032d01f92fd6026a740c061633111f0903050710020180601f0307080607020180601f0c080429070135901d019b030204080f21090133e701f00f0908303001091503061a1e0e0131aa0e4e0405181a05031d0a0235ec10102638051c070131b2018d020826061d031b090132ac018047083505032f02a532860405161c2508030180403f030204060232ac01c7083003020202180901018040013e04040180411e20050506025801f82f850285720e0a06012f17090c0302bf338b21101109050917350401170d01019d2f3286040503173b0706110b0130e701a52024291320401f09080f110d020180403f030e050235aa01082d34e93f0818217f070430a1028b01c03f0404018040033c090810200800,558) else (0x208020143329235018d04023b1a9602043d1a95043c040230100202300e02023808020238010308060202019d329b7c0e0302060101c030080601270600432ce70180030136e1050901180623070136e1010603a20106039e0106039b010603970106038f0806012120060133c4070e5408110601018040380601050c07012f048530a03835542f070401c0032d0807032607000180010150010135af7c1546040108010204400201202002011801011401010e0101400102380102040802013c0102380802020404020140020225040037040c04080703020c640a0136de0d0703040394090c03180425070134e04d0190030536e3010603a4010603a00106039d0106039901060395010603900804032120060136d703090804031019180901028f2d328b01e0100f030617350c03090d0102cd3e050309270a0e080234a908067211050501c00130070705060101c03008070302240700018001010180010320023e0301018001032001032f8501cd01ff140a04060202023c030101800838210400,388))) else (if page<24 then (if page<23 then (0x33942001070c04071108033288380401050203190c015f0b0133c60103339801030390133d03021d2043030102d3329010043d050302d33290102021093f070101f0080703023c06015a33a026182f1029070101f0080721040201f00f020501f80703021c200601140d02151810124619090130a202ca3f05050710010302040f0c032d01b531cd01ae300306010722074c130d0133ab070977040231e6436e030233c6160c4c040233c63d31030234c43822262612060132cf30100183040230a102e307182d0b03600802339701046f32aa20590605014531fa0204328d01052f31e030100185050231e643020332d201042f32a5047c04022f3290102065050230d601f0080406021c5c080232ff10463f04023291186814040232ff0105713290020532d1301001830403339801047132a97a0303338110091763050333c6010532a96e0c030301c0300f0302042807000180010103f05002013c1a9802023c1a970202100102080102024002012020020140400202780103380810030104b401020180010340010308040c0301041ad00202041acf0202400102100102300808270400,422) else (0x2f34bd02730403080840030110010308023e03015b34b3771004030233d5020a027a060433d706710f01033d070110010308043c03015b32d101f80712060731080110010308200202021e0202041c20030140010208100201018834a7126a07071a17090f0a01018834a5146a07070c250a090202010201f80102043011010e080101803d122907050907010838020233fd010333eb4002033010020233fb37020334ab0104019d3390020433de4f07090402300808030104b52ebb03cb04056306025b31bc020d5b0230e001ef083018380671130520110e0236d70106038d01065001a807123005035001af1206200a060301852f34bd022d370741080436a03707142d01070708014330e570503807051b1424120b0201af14240a080502400103100206030140010310040429040033c4010232d40102019d01032d32a902023293010201b430a302f5022c05023383311203027132a3020433b40c02040180050133bb010332cf40020332ff1020030231ac01c03f03021c0f690801018101d0140d200f21070231c401c32d030531ab01cf082111050532ec030c0c092004080a1e600b0131c401b70c240a30060230d002c421071711015f280900,447)) else (if page<25 then (0x33d401010180010131bc3e02246e050132b05e02010c044003013e010132c2140202100103040838030101f0030c03061823070110010304200202081820030131fb018013030101891ac60202018b1ac50202400102300102041002012e33d301840602066a030308082e0f0d010e01012f97640a01b60a460a660a090a012c1ad802052c1ad70e023e05023c0102301002022c1ad802052c1ad73e020e05020c0402015b01b531c43801800a2e080a0224030f3e0e0201f0030c031f0619030801022d02002fb30390018f030133ab040f0182040132d001022d32a5020245328f018003010309030c0920020a0222025e0c0101f00c030938050101f00c0321040201f00f020401fc030918200501019d32900401830e050134ab0104019d339002080b050133842b06070705115d0a09013592051a40050501349001026f33a302020187338d02027131e601bd0302713296018d03027131e0301001830502019d2e2ed803ad700502338f0818630402318001c03f0505170f5112090234b20103019d339702033381010332910180060c04023285018008022c0500018001012f34bd026b10050234dd01820840290500,435) else (if page<26 then (0x1f00f0302043806015b01872f31f5080187043c29071206310d015b33b301866a070806042f33b301866a090501031e090201f00f03021c0502019101020b0109060301f00f020501f106080306050301f00f05030401ff0302041820060101f00f062204022c5b2d5b2d30d14c061801e710080920182f11171913011b01db762b4f0f030621170a0101811e213f040201ff060a030401ff050407180811070104b531a208182202040f090d130718230e0f012f86028a019f08191f200908022f8601dc431c38090d0705308a580197030830e2404202040f09040913420b0330e201a404183f0504048931e1045c20030607023190562c0114090d134209040180403f03020408070132e15201ff21200136103a09022d33ab0801f0010608210f0a070b0130e24316062a070304090d1342060206301000018001010e024003013c0101100103020838030110010302200202081820030101f00c03211d050133ac01801103013001023e021003010c010140010302080803013e0102301002020e022f03003390010232d301024332d102024332cf0180030132bf0e28200a18060232d8300107070907050d590a0101f00e010938050101f00e0121040201f00f020401fe01091820050134ab040f030132be02081c610c06015b01e131c801b710310703020f24090a0d01338a010432c901044532c7087804023397022051040201c03e010504082e0700,527) else (0x70f0227030204010707220b030a3503020505121908030a350307170b0e470a0901712fb203957c040201b430a302f520601c04360800018001014201014001010a010101a501024001020408020106010140400202780103380802020404020103d3010302e7010402e2010402de010402d7010402d378040333050002f7010402f2010402ee010402eb010402e7010402e3040301810401452d99067a063206000180010110023e03011004020202023c03011008020202060202040438030110200202021e0202041c0202081820030101ea01807f0603081f0701404002023398370203103010030101800103400103018701e332bb0e161a020e0801018001034004020202020c030101e32d31bb647c1f0938200f110f080e0a0f0133fb0104019d32e0020433c637300709050101800103400808030102eb019c32af080655070631090003db31d049030403db31d742030403db31e63317040332990f080d6305012d2d2e31d902d10e340e28510a01319040070f03062a170d13034d300d00,388))))) else (if page<32 then (if page<29 then (if page<28 then (0x1010020201ff050c070a20060101e2349e36110b1f060134ad018001850e2a05022d33a50601f8010608131d090233d801857a08091017070234ad01807e1514050335ad01930a0a1605023485018006731e0c14070201ff0809110e080a070103db31d0060c0d410d540802400103083802025b2d31d902c9177404082b09023e0208030134e8437e06040501fe0105090a29060201fe010e0a0920060235aa2020500a0c1d07080104040201400102080102780602030135ad027c071130060201805f100c030137070004b1010133b601023388010232cb01024332c902024332c701800301019d329b077904017132c30408780501338a010433b404080276050101b430bd02ca3b030271070101c0380601050c70070132f91b1e0a071063070101c0380601051c060231b601c3390212050301c0380711040301c03e020601f80601050c050301c80f2c060107070310600a0131b601c03828015f060131b601cf290625050230cf02b32c030401cf290204029c1b2807040301bd1229060124060202b72807090615060233842b060e0505032a07070703021107020f331707065d060101b12a070e03100e52080101c0380601052b060201b718290601210f07022e213e0801b603070215190604020201090107080805090151180171329b4b35040101f806011130050101f8060121040201f807020401fe011110200501010d180613050401070a1004520a360f00,532) else (0x3c010135aa08385632050108100202020e30030108200202021e200301404002023808020101800206030104390200018834bb031c11080710061307073a0d0135af7c07030e050201f80703020c30060132fe20044d07142d07015b32d101f807050c070722090101f80703021c050201f807061b040201f80705030401ff03020c040301ff060b030333ab018e6a070703050210090201f807050d040332fa01f807080a050301d201ff050c010f060201ff030e030d20060101f807050c111f060101f807030e131d060101f807140418050201f807140d0f1106015b2d33e0450183030507032d33ab01ff03020330070201b533a97c0183040501fb0411100403018834a7126a07070e0c17090201ff0503091116060201ff1404180809060101a001fa0206010302080404080414080e0133cb040e094e13060602112504380d0003af01023808020206020180030140010308047c030102a311030d2001070772090140010308100202040c70030140010308010302200202041c02021010600301048731ef400e04020c0c2c05070705040d5c0a010711101705050710010d0c4f0c0101b72d33e810560503060240030108010302103003012d01b431f70187086919062a09013484018e0140161a050a12090201f80711010f210601080103022020370400,490)) else (if page<30 then (0x1ff05040810050234ad018001880b0d20060101fe0111150219060101fe01020f130c113e080001800101308601c736144e050104023e0301380101020e3003015b31d902c91771030c2d080132df02ce0183030e2b06011010200301404002023c040201018001034002023d040001fc030306083006012d5b5b2d31ab01f0010e070203152030071825110101fc03030618050201fc0309030401ff0306081020060101fc01020918011f070134af018001910f0719060101fc0309031014113c0800348301012f850102432eac049003010180010132cf301076040133920271030132ff10086e040132ff102003022eef02ea40105605017132c650030131b001d9070907030c03074c0a017c0402027e010302024003013001012f02bb2eef02eb018025060104010302202003013c01023e0204030101fe010207182003070104023b0300338901022d338702022d338501800301019d329002080b1161070101807c020141050132c62031030101807c03030301807e020401fc020121040201807f06081320060135af027a0212060a0219070a013383010431e62b0180030233ac01043381067a060401019d329b08016c02053a08000180010171329b0e2f40390600,456) else (if page<31 then (0x2f2ff4038b018004012eac038b057b040101c03f020601df200302040870070131fb146c0301030306082b0306070301c03f030204180602030306082b030717080201c03f030e040302a4070f1019070a0703030603052b09060401c03f05030501ff030204040402a4161019070208070306051c170a0710070201fd16290502110960080133cb080202030306082b031e070802018a019a161019070a1502590a0130f301f9261907050501991629050202180f510901019c2f8502cb30140c0718034e0a015d01c0110529090810164a0a0131ad01d009010707030618090232ec490e1011050231d20201be02201f070a08023f03020408040c040b0306480c013f03020c07050d10080230a202d30803061801030b0a470b0101ff030204083006013291552b030101ff03020418050201ff03020c040301ff0306030401ff05040810204007000180010132e15201f80711031c12780901019d31d8112b060e0511080204872eea03c50e0402338b010510060920220c0602048732af0806540501019c31ef4e1440050102043c030103f001020404380301040c02020808300301048732af09052111220701358f0103028d173085028b33210601041c020208180202101020030140400202023e023f0400592dd90180030101fe0105040830060134ad019d02401f15060201fe01090b2d050101fe01050418050201fe010c15040201fe01050c040301fe01090810203e0700,536) else (0x180103080103040404030101d127020301e0100804030501200103100103080202450400070708120f1907051d430a012d32cf0180600b0c05060802018060100c030306070101d709100108050301d70a0f08010605070101e01008070302440700038a0180020140027e03014004020202027c030140080202020678030140100202020e0202040c0202080870030140200202021e0202041c02020818020210106003010e01cf2101050405050401460b012d018834a5047740060135b2185f04040202023c0301020602020404380301020e0202040c0202080802022d33a901ff03020330070135af7c070e040235af7c0c092a050101ff03050c24050135ab027b200402021e0202041c020208180202101020030135af7c0d1704020389030b0602040a070201fc0311030401ff040d07091b060101fc030c0c0a1a06012f2d32fc0185730711070301f807050c04032f33ab01f8070a05021017090134ad01800184010b100716080101ff03150c14050135af018912140c050101f708061b070806010b030c040b081810123f0403410d00048a0101338301022d33810202019d32910180400400,428)))) else (if page<34 then (if page<33 then (0x10040202020204030130891b5101f94050200503490a0033d2010233a701022f33a5018003012e32f306122a6f0601050304030e1f030e40090132f91b213f040232f91b32030332f91b2f032e05020e22351b30050101f0080703040602060103021c070107050508060524400802070309050304291828180a0101e0180703020c060131fe01e0030d50012610090901018a308d02d0072a10050a0306013b0c0233fc054039040301e0100f0302044807000180010110010208010202200201200102080102021002016020020270010310100202100802027e0208030101800103200103100404030110100202100e020218010308080202180103080103020602030101e010080601470600018060100e0105044608000180010110010208010204200201200102080102041002016020020270010310100202100802027c01031c01030c0408030101800206030110100202100c0202180103080804450400,354) else (0x1e0100c0309050301e0100f030501e01c020601f00c03030638060201e7090c03041c21070202af0c0a0c03091f1940090101e0100f09393f06010f0c031d100f05053b0901181b03d12e040101f00c03091805011802ec019a14040101e01c0303060806012d33ba100183040233fa010433cd027e024c050001800101181b02d1018d2205012001012001020401020210020160200403010180700c03040160200202700103101002020c020203010180700e030201807c02014b050001f00c03030201f00e020301fc020101814a0500018001012f34bd02730403080820030110010308021e030110010308041c030101f708060a040201f807030f061806011010020231d101fb0735095706032f34b4320303180802022eea1c01b27c73222c0208025b34d00204358f1a1f0110050130861b02b357090107071805340f0c0120010308020e030101e2349e361c0d05013585060199030320010308040c03010818020232b601f00f0504012607031b03d11903031010020210010308080803012001031002060301200404490400,402)) else (if page<35 then (0x33cf01022d33cd0180030101e0100e01050478070101e0100e01053c060201e0100e0109050301e0100f030501e01e020601f00e01050438060201ed0a080504350340080102b5010a01b20d0f17180703020d090201f00e0105410239070101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e030120010310010304087803012001031001030440020208384003012e52020201ad4f032e04010c042003011001030408180301600103101002021c0410030120010304020e030120010304080803012d31cd01e010143c1d200802600103041c020210100202700103100103040c040301200103100202020180600304180a0701024d0a00181b02d101ae040133fa010233d101022d33cf018003012d31cf01e0100c06060301e0100c03030678070101e00b060b0309294f08012d31cf01db150c061d1c080231fa0201de100216270c0802120f0c032d0304084509012d31cf4001a01c0606181c440a0101e0100c03033e060231fa0201de10021606030201de10020d0938404c0900,409) else (if page<36 then (0x2f33f1027e040201e134e40f03025b34ef02035b34ed020331d902e015027a0503358f3902035d33e70180030434c44d330604025407000180010130b71b02d12e5b050230b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133f83e2f0302602002021001031b03d109101005010180010320020e0301181b03d11d0402018001032004020202020c030101800103200802020206020204040851040001f00f03020418060130f0018048180718030e08010180601f0302040850080003af0102101002021e01030e020180030120010310047c0301200103100103020878030120010310010302404003010e022003011001030208180301600103101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f040004b1010133f801804e0300,327) else (0x35ec5802290e025807000180010106022003011c01d201f906051d06011c0101080103021010030134ad01807e06010b0d070201f8071101060a06011801021e020803010401011e0102338701f80a023c570603180802020602570300349c01022d33f302022d33f101800301018933e1731d040101e233eb69030201e233e638030301e2348618361c050101e333cf0180060814060101f806011110050132f37c150a0b050135b20e573207010356080035cd0186020101800101080102042002011e01011010020135aa0838560a0c06011801021c04080301060101018219d60209018219d52002085806021e09021c01021808020204010233c80187020d0f0304070102550200349e01022d33f502022d33f301800301180708042907030e34090118070804111f030f3309012d33e808612405017804030b0103120701039c0105039801050394010503910105038d01050388040311100501359c01022d34f102023481019d02023499018502022f33ce180801830502349e01042f33f3027e02540600,392))))))) else (if page<56 then (if page<46 then (if page<41 then (if page<39 then (if page<38 then (0x41c0403011c03eb0202018001032002025d040032e102c9087f061806011257130d17050135af7c06030301fc03030e10050135af7c150f5c05002d34ee02012f8503f00201018001012f33f1027904012eef039060030130a302da40084e05012f33ce20403e05017c04020202022003011801011c01021e020403011e01021c04020202025b0300022d5a34c704022d349d02022d349b02022d34990180030135ee5639030101d001fc020401807c0201210501358f201903012f35831e62110d06012f35831e621205022e35a2670d0c05012f349502042f3493067a040234f0066713065a06000180010108021e03010804020202021c030108100202020e0202040c1003016020020234817a02032f34b40204308a01e0180d1a0503081808030101800103200206030101800103200402020202045904002d2ec5018003012f8602b277103905012e2360030201f807030e040233d701800806571f020802100a012f2ec1047c04050135ec1c3c030435ec2335023705022e23600e02580600,387) else (0x808100301048931e1043d0403028e33ac04402d150a6108001c03ea020134c001022d349702022d349502025b33e902025b33e70202338f01025b30fc02eb030234af01035d33d4130180040101e01f030204087007015b33ed01030d69060101e01f03020438060201e01f0206030105080b03020c080301e01f0306040401e01f05030501ff030204083006021404060b070809184009010191019c0c130903080c051f3d0b0101e01f06030835060201e01f03060833060301e00f1009010832023b090134c201035d33e74d33040101e01f0903082d0f31080101a91f060b141c03112c090146019a1f07020902131a05112a0c01030905030403261808021b6b1801ce12070302130326070c0305050731061128070134c20103090a5a2604011b6b01e01f05043813131a0a0130fc02d30e0a6818060134c201035d33e76d030234c45a1313040132eb0e3249040301ff0302040810060134c45a1b0b040135a90f0829490602060a090134e806045a1c0402046009000180010102041c0301040418030102100202040c0202080810030160200202021e025f040001fe010504081006010201fd050705020529023e025e0c000180010104021e030104080202020618030104100202020e020208081003016020045d0400,476)) else (if page<40 then (0x48931c5080854080c07010801020c040803010601016f19e802077119e7086806020e07020c010208080202040402010201015b32b301f0153b37100301650a005935c1020134e801021734c102022d34bf02022d34bd018003012d34b640310a0e0601029230bc02c7053b16230c080103860d01020b0501339e427d06040135e601022d35bd02022d35bb02023384018502022f34bd02042f34bb027e04022f34b0084043050231d90180120302028f348502032f34b90140310e060303a6010403a20104039f0104039b010403970104039301042f34b9780304080402720804026408000386010202ea0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c02020808700301023e0202043c020208380202103040030120031f0204063207012a01b607090f05061f090f260b012d2d338401f80712302412200a0102021c03010206020204041803010c5d120f11050102010301f62fac01c4621e22021c030a13010e0d02040c10610400,386) else (0x359e0878030234ab0e72030334b10107018934af0801403106080801358a010434e101042f34df02042f34dd067a04025d34b701202039060234b30678030334b108012057050334a9080672040434b10801710602066a08000180010108020e03010804020202020c030101b533800204020216050f020a020c07060209160913012d35aa02032f34bd026b04030808080301100206030110040202020204030101e433d70b521a0f016908006f2ee50202592ee30180680400018735bc020101b733d4018c03010180010106021003010c01015b33d90180030234a9080672080906012d31ab01f00f090731311009020801020e020803010401010e01020808020206026703005935bb02012d01b634e103015e01f632eb030101e333d4018d030134e6010234d701022d34bf02022d34bd02022d34bb018003015b34b207012063060134ab0e6f060f05015b2d32ab01ff101117094704070b0101e433e25229040203ac31d90e720e05022f35aa020434b971040b040234a9080672060206046609000180010132aa2001c01c030a130318090108010245339501fc06021c2040070902041002010e650200,430))) else (if page<43 then (if page<42 then (0x2730200018735b10201018735af020101e134d7020101e134d50201358d01022d358b02022d358902024334db0180030102983f0402142404081e09012f358301800302358501042f3583067a04022d34ba40310402338101fc0608064f210406720a000180010102020c0301020602020404020235b07a06020871060034e301022d34e102022d34df02025b34b302025b34b1018003015b34b9014039050132eb0e12204908060101b732eb404906027007000180010102040c0301040408030101e32d33ba02402e0602020e026f04000180010104020e030104080202020608030101e32d31ff01bb41030a220802040c0403011002026d04003481010133d30101019d32e6020132d001012f34b0018803010180010133d010205e04017132a30241040132ff10083e040104025128040133e320020133dc0c1b030110010108010104b431f014070401040101026b02005935b7020134e901022d34e702022d34e502022d34e30180030134aa070801403f060134ab0e720e6a0500,383) else (0x35ab0d12251c0303140a090135ab0104453593027e027c06000384010202ec010202cf010202020180030102206003010240400301018119d60205018319d504027c0406017c01030202027b040001fc020121600501181b02ff52040101fc020141040201fc03020401fe012120407a0600018001012d5b3286029d1633170d12080a010202047904001735990202358701022d35850202018934a9020233d10180020134ab060872040134ab060e6c0401338701f80d12482106013585010431d90e571b040134ff0d12291807050d0f09017c01070e2c02050e090d130305780e000180010132c401b11e01c017181011010e0a0202060277040001ad01bc040803040313130703760c000180010134fe023e030234fe10304c04012f3583067508050104020603015b2d31f702c331251a0702040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135d9010135ad010134ff01015b34d6020101e301025b01022d01020234d402010180010103dd2ed8039146040135bd0102358f01025d34b420030108010104730200,413)) else (if page<44 then (0x2e120070907080907020f0504010f08071b08080806080d0212200601060b0603011e19071305045602eb0e0109100604029f1e170b180601020708060b0205170303010d040101870900359a010103ac318b65030101e0100807040201e0100e030301f008060141050101c0300807040201c0300e030301c038020401f0080601210501038215020101c0201807040201c0201e030301c038020401e018060111050133da01023f050507100109040c09011c110803062d34da110107070907041e190703060e010b080102f9080703020c08070202df100e01050406070202bb2019080706030a080101c020100f040201c0201e030301c030020401e0100e0109050131be0102039f0103039b01030397010303930103038f0103038b0804030101c020100f040201c02018030301c030020401e01008070301860600018001012c35aa0841170d1201810800308101800180030001807f020035ad01022d35ab01807e04000180010101fc0201413b027d070035af01022d35ad018003012d33ad01fc0c092f060233af01fc0d1720050233af01fc0d261140060101fc03090f092f31070133af01fc0d12251f210701338702a40d261f131f070109090d031f1f031e080133af70018c0d0210252f110901029c0312131c041f0704338f029c0d262d07030e0c7c0a00,493) else (if page<45 then (0x38010220200202180102300103101002020801023e01031e01030e020803010191010b018d01a63003070907030c03070b0101c0201003041c140c0309040f0703028908300708050507010401013e0102221ab60203221ab50203202002021e0102300103101002020e01022d1ac602042f1ac5040c040238010318010308080202060202012d2f2d31ff01e010060501b70a030b02080741080201e10f08072005037501a8070708021007050106120f28050402bd10080719050401910e0121160a06042d32fb01c030080706032601ca0f071008071b05210a0208020e0208071907031e0a0201c0310e051c05022202af11010f3f06035b32af01b7072317060402c9310e030502ed010707090706030703021a040803020c0e021e1a070502d7021e0218050211080201e11707050c050201e010090638050330a201b101dc1d04042f8501bb019f2404062f8501bb01c0031d050502bc09100f1910060433ab04060e040519010809100f03070d080304190709070401cb2612060105020a060f0a03028809100f191306041103110408070306030c0a03018d0401a229040d1004080402ca3f0703071001030b0903308d02d70a201005050a01b60a20030d050a090101870b00,459) else (0x8080202221ab60203221ab502033e01030e010306022003012d32f901df1904042d34ad0806011e110807031f0b0101c0300807051d060102ba1509011127060201b001c3320304010c12200a18060201c0350901050c0718080101c007191e010513070101f0010707050b060209130903110c18070301c00f121704033394170205030707090709025c01c2271a06011701060902041724030112060130010220200202100102380103180802023e01031e0103060210030101b7182903060711010f1a0601051c090201b001c33c03044902b304022d0e060301b001c03f0509050301f9070f02101a06010707130b02029e152c06010e040f0802010c15270e0a0907020609060b1e0106030f090101b201bf1029040401c020020507050a2111180705080202a937040c0c0703020d09010c01011b01830401ca22040807040401ec0405030338070232c503020c102f060301c0013703042eea1b01bb0196193106042fd81b4f01fc01020903090c200c07180e0202ac03300f0915060202bc09100f191006036001900f091820030d08030f05041f1907090f080201c31a0a17040409012b060107070405010e0b02043401ac0c0404071910030c0b022d02dc0703170505038907030707030601030b0a020c0804030c0a1507030a01b60d040f0a10050a0902510291100f30050302ca4603071103030808020f300302041801050409031a1e010501030507022d01e332be070718022f17010a01870c00,547))))) else (if page<51 then (if page<48 then (if page<47 then (0x61b0f030e0f060202a501075001a807111028060307140d20080721070101a708120807031f1f080101c0380204060b10030503110d280404061b0f19040407060b300805042d34a107111020010707031e0b0101c030080705050201c0300f030401f0080703021c0601182703020408070504180a013209080304030a0410090131df0907090f032d070301a201b20e310e030d070301c038020407061b20180504029c3f030e1007060301d72404030302e9411f0301030e070101c020180705050201c0201f030401e0180703020c06010201de020e0f05310702030d0f0d04080716080201e01807060b0501019101ac142803050f070201e71803022b0806022c040803040903030603090b0101c0010601020b01091820070501c31d100f040302ec01070291040c040b050301d6070d130a150a0306090101c020100f05050201c0201f030401c030020501e0100f030204060101a701073011031c070201e0010f0f05140717080201880b00018419d40201018419d3020110100202180103080802021e01032419d202052419d1041c04030e0103060240030101e0100807053d060102aa110601210f30070101cf10190601052b070102af05090121172807012d32fb01df030501c31c11080722060120010201e0100f051d05023010020238082001870400,492) else (0x2ba29070908050201e130be02e81108071f070107062a110807031c080101b001c0201e0111060101051923040c020c0105040c0c0102bd011e1904040289180705140717070202c91f19070314060202c93008070512060201e92018030407060201e9201807050208070102b32907092007060102ca0711101703011d01090a032d02df041a01030608080202b329030d11010207050304018a0c0010100202180103080840030108023e03012001031001030804020202023c030120200202380820030140010308021e03014001030804020202021c03011030020220100202380810030140020e03014004020202020c030108380202202002022001030818020230010310100202300103100808030101c02010080705014001032001031002060301400103200402020202040189040002b00f0504010f080741090102b201060401d10b100f05030198070812040501e0100807040301e70c0804040301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e30070131f002be18020807110f2101880a00,416)) else (if page<49 then (0x206080301043c020220200202201c020230100202300103100103040c04030101a11f3c030201c0201c030201c030020301e010020301e7090c030401400103200103100202030102bf040913040d1205050301018d0c0001e0100c03030638070102a50705071d100c0321090102c5010602c0010602bd010602b8010602b5010602b0300c030918060101c007191c0311060101c0201c03040d2c040807030603030e0a0101c020020501c11f1c0309050201c0201f030401c03c020501e01c03030608060101c020010f010e05070101c007190718050301c020100f0302018c070033e10101019d32c6020160010140010130010124010122010101bd03271814050101bb05201f12050110010101e01e01090b050101c0201f0909050108010101c020100f06050104010102018b020002bb072907092706012d01f00f09011703130a260a0102b329040f24050102ba2902080b050202c7010502c2010502bf010502ba010502b7010502b3300c0222050102bb010602ac073009081f018a0700,388) else (if page<50 then (0xe0240030120010310010302043c03012008380301400102100102022002010818020120200202201010030140010320010302040c0301200802020404080301023e020220200202201e020230010310100202300103100e02030101c020100e01018f060001b001e01e030501e0100e01050438070102b20e33030502c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060101c0201e030401bd0a160a170109070201c0201f030401c03e020501e01e0105040806010183019f0d1e161e01090404018e0b00101002021c01030c0440030120010310023e03012001031001030408020202063803014001021001020420020101c00b10081c05010818020110300202201002023c0410030101c020100f040140010320010302b13c060510050304020e0301400808018d0400,323) else (0x2060202040438030101ff060a203005012020020232fd0103301020030101f0030c091b1d1f070140010310021e03014001031004020201f0030c091f19031c08014001031008020202060202040418030102b10d020820191707012e31c1400302103002022f85038a02032020020220010310101003010f05040720030204180f0a0140010320020e030123060a060a01de0d0406110713061a0d0f01400103200402021c0308042905031c030809081c030c080132af010340010320080202020602020404020202ed030309010303070201c02019060208060102b32c011d010c060201cf2d030a040201ef010531eb2d0f030531e60111210e0907060201910a0001e0100f03023c060101e0100f0306050201e0100f05040301e01f020501f00f030204380601021e01d0021204021503020418021e0e0101c0300f03021c060101c0300f0306050201c0300f05040301c03f020501f00f0302041806012c02be32f91b3711060101c0201f03020c060101c0201f09040201c03f020501e01f0302040806011c0103071101020408031c0407110303010306090102d820020501a018281008070603019009001e0240018f0400,439)))) else (if page<53 then (if page<52 then (0x2a4182d14110501029d01020c07020130080331eb2e17030202a4020212040702a406102c02040f07030d08029c03040f013208040102130330050432ec030c070201062208090407120623070e09070201f903040f2e050f0808020a380205070a0607020c360204080c040d0801019f1e231f04024001a01e221e050302b32903040911060301030b1023040b0f080302df0d0809010c06010f090304111206080c070a02019f1c020503120a251c05031001d00b080404201824040c018c030419290b03090d0302a9172a030502a02129030502bd38020602a3010802801924050f08030a080108010101c00f110f100502019f1841030311030429040402ad01064001a01828040401c020020401b7181118040302a00f290a0204100808031f110807050407060801040101221a02010306120703030a0102019302002d31b7020102be010502bb010502b6010502b3010502af010502ab18040242050102b7071801103706012d32fa01a907070a0e0220260a012e308d02c91f19050330bb02c91f12070717070102a20d130b350d0601232001de01051a06040216200c0c0102af1801103007019207002f856b01e00f1005044708011b02cc020c200502101040030120010310023e03012001031004020202023c030120010310083801910400,486) else (0x40010304020603013c0102380802020404020102c841020302dd010402d9010402d4010402d1010402cd010402c83804030202c83306030305014001030802020301524201bd030e3111100101950a0002bc010602b9010602b4010602b1010602ad010602a81804031130060102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e10060101c020020501cf111c030306060101c02018070302019407000236950201358d01015b34b6020101e301025b34b402012d029133d9030101fc020168040160010133df57020148010144010142010133ce0f012036050101fe014127040102b80429030302a103180920042507012e010202a9112b082405012001010103030503092a0403081c0b0102c72d0f1b040101020c090329040f0802029e1533030303040f020130060302c701060703020a022b060e160901040e430302029030e03b0f02b30120111009020703020305040228070708150c0101b718301104027301c00c32010b0613080103040e471101930600,388)) else (if page<54 then (0x202002022018020233ab101008040140010320020603014001032004040199040001e0180703023c060101e0180711040201e01f020501f80703020c30060102b93807030e10060101c0201f030204019807002001020801020240020110300201380820030140010308041c030140010308100202040c1003012020020233b50103200103081802023e02080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806010197060002ba010602b7010602b2010602af010602aa010602a71806011130060101050418060111082809014201b607031e1a060111090201c0380601050c06020807080105260601050903100c0102b3042806010e03010f090102a705090107060201112008080c0101050c0d23050501c0201e010504060102cb2817030618030703221a02010306120102040301960c0060010108010204400201103002012801012401011e01011001013801023c040801950400,367) else (if page<55 then (0x1e01f020501fc0303060830060102a8010602a53c03030e1006012eae03ad02019c040020010201fc03111104020401020240020110010202af1c020930050101fe01180c1d230601400102040102022002010818020101b90719071906060120200202201c02023e01031e0204030101b001c01b21040201b001c0201c03050120200202201e020201fc030a5204033c01031c0402023c01031c0103020202030101c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c02011130060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d020109180701221d030608110203019a0900180840030120010308023e030120010308043c03013499010320010308100202020e0202040c020234c601050b30050140010208200201021e02011010020131ef40020208380801990400,327) else (0x20e0202040c020208081001a1040001e01f03020408300701018b01c31c2003060602018b01c03f0302040602018b01c03f060318060101c0011f1f05050401c03f02060703021c04070411101703020408100901040708012805072d34a604211703020408070901a00c001e0240030120010302043c0301200103020838030120010302100202040c0202080830030101e01108060504290701202002023e022003010390010202041c0301400103020818030140010302100202080810030133ab02130d040120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe0105040830060101e31c0504080f21070101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440030120010304023e0301200103040838030120010304100202020e020208083003014001020420020103901e020110100201202004030103ac0102200202019d040001e01c03030638060101e01c03030e050201e01c03090830019c0700,389)))))) else (if page<65 then (if page<60 then (if page<58 then (if page<57 then (0x2b6010602b3010602af010602aa010602a708060121050202a609050a1e0320070102ba0e0118061a09070102a3030e102005040711101b050807070201c0300803040301a607005001010801020440020101fb0411071824060120010201f00c032004011801011401010e010102b00d23100c0501400102380102040802010c1ad802020c1ad702023c0102380802020404020102cd010402c8010402c5010402c1010402bd010402b8380403040140010308020201a5040002bc010602b8010602b5010602b1010602ad010602a80804032120060102cc010602bc0c041904060e070102b00c030504030c10190c0a01010e09181801070106050a0101c0300807030201a4070002be32f952030120023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c020208083003012f8502ea0203202020030140021e03014004020202021c030140101001a10400,349) else (0x2d32ab01f8010621060201ff03020c102f06012d34ba02032d34b802031001030801032f34b1020502b70801200402021e0202041c020201ff03020c071820070101f00708062a05020c03050403150c031809012e30c1028a02091f0f11080133b30102400102081002012d32ab01f8030421060301f807140d200f0601020e02016f31e04003020838020232fd01036f329002033010020233ab0709030230080803010c03050718041907080101f00f0302073606027d19d202037f19d10203400103100206030101f00f0302053a06027d19d202037f19d1020340010310040401a9040001f0080703023c060101f00807031e050201f0080705040301f00f020501f80703021c20060101c0300f03020401a807001001020801020240020120200201380810030140010308040c0301400102100102300802020208020130100202300e02023801030808020231990103380103080602030101c03008060101a7060002ba080601212001a60700,368)) else (if page<59 then (0xc01014001030208020201fe0105010833070808013e0102301002020e0201af030001f00e010938050101f00e0121040201f00f020401fe010918200501019d3290040f04016f32c30c030101c03e0105040801ae07006f32d202016f32d002010c044003013e0101100103040838030101fc030903152f06015001fc03212d050101f00f03061823060110010304200202081820030101f00e011e04014001023001020410020101fc030315290f06010e01013c010237199202053919910208360502301002020c0402010201ad020001f00c030938050101fc03090731050101f00c020401f9030321040201f00f020401fc03091820050102a1030a0334100601339001026f32a3020202d90804020e0226070233b20103019d32970c0201ac05002d34aa02032d34a81003022d34b00203080802025b34aa0f03035b34b2020402ab01070140050110010308023e03014519d202034719d1020310010308043c03012d2f2d31cf01f807212f01a90900,371) else (0x1fe01051c07190707014001030204040301400102080202012d32ab01f807111020070201ff11030e0e110101b7080003b1010101f806011130050101f8060121040201f807020401fe0111102001b606004201014001010a01014001020408020106010138080202040401b3030010023e03011004020202023c03011008020202060202040438030110200202021e0202041c0202081820030132cd0103103010030140020e03014004020202020c030102060801b1040001f00f030204050201f00f060338050101f1060805040137070101f00f03021c050201f00f061b040201f00f0306040301f00f05030401ff03020404035b32b301f001020c060502a901020b01070218080201f00f0505172006010c060a1103050201ff05040118021d070101f00f0302071c060201f00f0a1701061901b00800441a940202441a9302020e024003013c01011001030208380301100103022002020818200301300102551a820204571a814003033e021001af0400,373))) else (if page<62 then (if page<61 then (0x1fe01050418050201fe010c15040201fe01050c040301fe0109030401ff05040810200601010501030e0a061a080101fe011414040201fe010504150a1901be080004023e0301380101020e300301021e2003013c04020140020201bd040001fc0303060830060101fc03030e0729060101fc03030618050201fc0309030401ff0306081020060101fc0303190c19060101fc03090310141101bc08002f850102432eac03900301020240030130010102f001020401030220020201fc03110b0620060102f520080e04013c01023e02040301040201bb0300018501fc03030301fc0201212005014e0201fa0201040d2b050201ba0b003c0101020e300301021e02021010200301380802010401b9020001f80703020c30060101f80703021c050201f807061b04022d2f2d31cf01f80711070301f80705030401ff03020c10050201f80711030d20060101f80711070c1d060101f80703022b050201f80714041811060101fb04031e170901b80700060240030101f80304030e3106010801030210300301080103022002021010200301083802023e0208030101fe0105011b20060202040b10061a0701b70800,431) else (0x20602030101e01008060101c706001001020801020420020120010208010204100201181b02d129040201d31008080c050110100202100802021c01030c0408030101e00711030201e01008070401200103100206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c504007e01e0100c030306070101e0100807030201c4070002023c0301020602020404380301020e0202040c0202080830030101fc03040e2a0501021e0202041c020208180202101020030101f50a11050b15060101dd041e0504080d01c10800038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c0202081802021010200301023e0201bf040001fe010504083001be0700,345)) else (if page<63 then (0x1f00c030918050102a4030a070c14060101e01c0303060801cc0700200101200102040102021002011010040301101002021c0402020c0103020202030101f00e0101cb040034d301032d34aa1003022d34b20203080802022f34aa0708040302ab01070120050110010308021e030110010308041c03012d33ce20030210100202180810030120010308020e030120010308040c030102ec09200302081802021b02d119030310100202100103080808030120010310020603012001031004020202020401c9040001f0080703021c060101d00d0502080514070101e0180703020c060101e0100f03020401c807001001020801020220020101ed120603071806012001020801020210020110100202100802021e01030e02080301200103100404030110100202100e02021801030808020218010308060201c70400,318) else (if page<64 then (0x18080202040402010201d5020002b4010502b0010502ac010502a9010502a5010502a00403111005012d33f302022d33f102025b33ef02035b33ed040201d405000390010210021e03011004020202021c030110080202020602020404180301101010030103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f030204050201f00f06031801d006000e022003011001030208180301101002021e0210030120010302040c03012001030208080301021e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c04200301100103040818030101fc03030e0b140601101002021c0410030120010304020e03012001030408080301041c020210100202100103040c04030101f00f05040118060220010310020201cd0400181b02d12e01cc0500,322) else (0x20602020404180301020e0202040c020208081001e104001c02ea020101ff030204081001e0070002041c030102080202040418030102100202040c02020808100301021e0201df040001fe010504081001de070004021e0301020618030104100202020e100301041c04030120020201dd040001fc03030e1001dc060001e101022d33ec02012f8502f0020102022003011801011c01021e020403011e01021c040202020201db030008021e03010804020202021c030108100202020e0202040c100301081808030120020603012004020202020403015b33ce18070101d9060001f807030e1001d8060006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d7030001f80601111001d60600080102042002011e0101101002011801021c040803010601011c0401d50300,326))))) else (if page<70 then (if page<67 then (if page<66 then (0x2040c0301020802020404080301121ac60203121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed040034ba01013381010132d3010132960101019d31e6020131d001011001010801010401010201eb02002c5834e90301018734b902015b34b00901ea040008020e03010804020202020c0301080808030110020603011004020202020403015b34aa08030302a40701070101e9060006021003010c01010801020e020803010401010e010208080202060201e703005b34b6040301e60500080102041002010e01010801020c040803010601010c010208080202040402010201e50200018933d40f030134e601022d34bd02022d34bb02025b34b902032f34b1020402be010402ba010402b7010402b3010402af010402ab08040201e4050002021c01e10400,308) else (0x1ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d020002900101028801010284010101ff010101fb0289020002020201fb040002020401f90400020404030102060201f7040004020603010404020108020201f5040034db010134ad010133ff01015b33d602015b01022d2e02022d33d402010801010401010201f3020002020c03010206020204040801f10400,290)) else (if page<68 then (0x1c1010101be02c7020001d0010101cc010101c8010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001da010101d5010101d1010101cd010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101f1010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef029d0200,278) else (if page<69 then (0x1a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101b1010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b9010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c602c70200,278) else (0x1a00101019c0101019701010193038902000197010101930101018f0101018b01010187010101830381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a9010101a5010101a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab02e90200,278)))) else (if page<72 then (if page<71 then (0x7c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a010101910101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c01010197010101940101018f038d020001a8010101a403890200,270) else (0x4b03d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015e01015901015601015203cb02006701016401016001015c01015701015303c902006901016601016201015e01015901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501016101015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018003a90200,220)) else (if page<73 then (0x3701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501013101012e03ef02004301013f01013c01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005101014e01014901014501014101013e03df02005301015001014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015303d10200,214) else (if page<74 then (0x2b36d102002b36cf02001536bd02002b36a502005901012b01010236a302002b36a102002b35f902002b35f702002b35f502005f35f202005901012b35c902005901012b01015c0235c703002b359d02002b359b020002bb01012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d1020001b301014301011533bb02001533a502002d33a302002b32f902002b32f702002b2ff10200152df702001804e702003504ca02002f01012701012301011f01011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb0200,266) else (0x2b37ab02002b36ff02002b36fd02001536fb02002b36d30200,25)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank10732 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank10732).symm
def seedValue (i : Nat) : Nat := bankIn (if i<4741 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<4741, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank10732) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨4741,0x3757b7ed9189282020fd07303900f206a03080f806e030,22,0x29f06ee09f4282039989450e0e28b05678a6a1ebc3d687a890f822c245d4942104a25001ce03e18ad3⟩,
⟨4741,0x6eaf6fdb23cd104041f00e607002dc140093035018407c030,30,0x7de8d221a4248308d38ce007b00fcc56592850906124c68a0d1619b03bec87c12840e702a906878d1815a61fbc3e18f510dcc40e86cf8ce4⟩,
⟨4741,0x3757b24d91eb1f34410107c03981c00b7050024c0d4030,25,0xa2c0e6829a87af0f5b159e1bc43c992850dcc269081d0f5120944a0053d0a820e702a906878d180f86367c6720ad3⟩,
⟨1667,0x37579d005b8280126030,44,0x129e46644de06cf0dcc1c7c3740a2c159629a87ab8f561ea84a143f80ad30d0a1ce05520684250029e8541126d209449a457b907520e8416c529068322c24a105ab0d180f863bec7a88d9f19c8343c92d925d⟩,
⟨1668,0x10007c83d81d40e805e82dc152093,2,0x6830f36⟩,
⟨1669,0x1ba908003f01ec0bc05b82a414c0a004982040e4061,9,0xcf51e04399c3ea89c30f863d446cf8ce4⟩,
⟨1669,0xce8040016e0a004982040f0030,53,0x7df159c2b2885b84e11f4c256480a0ce2247a46748e011c11c6c3a3c2600efd1e043af46f187ea19ee26743428b560f863bec7a88d9f19c8497468f8e471a101a107839049148634686878aa71478346052b8d1e150641a883a126924da34703418682⟩,
⟨1743,0x6ea734410007e03e41ec0ea07402f816e0a9053028012608003080f8070030,25,0x76d094645a456510f321f02a68249849815743c542400cfb2474472c8e48d5119b434343e18efb1ea2367c6720684⟩,
⟨2499,0x37539a20ce06601fc0fc07002f01520a004982000f806102c00f806001f,17,0x9871a44147833604e4227643e055f0aca19b01ba8373103a098a1f0c6cf8ce4⟩,
⟨1743,0x19d0080038016e0a004981e007c030,66,0x25184830a3c2810272113922d22b3887b10f321f013ec4e18959202848f48ce91a6238047048df0e36098a3a3c2600efd1e043af46f187ea0d9e3bec7a8925d1a3e27c07238d080d083c1c8248a431a34343c5538a3c1a30295c68f0a830d041a144ce8b5620d441d0934926d1a381a0c37506e620741f0c6cf8ce4⟩,
⟨1743,0xce804001c00b7050024c0f0030,49,0xae11bda316025e0cfc235e462c6590e5f239647348e604c019ea3544267879c0d9e1b9881d0b5619b434343e18efb1ea2367c6720e471a101a107839049148634686878aa71478346052b8d1e150641a883a126924da34703418682⟩,
⟨1664,0x67402000b7050024c0f0030,51,0x1a0087b0aca216a42dc2708fa612b24050671123d233a47008e08e361d1e130077e8ebd1bc61fa867b86cf0d0a3c1c6840aa7147834603e18efb1ea2367c672125d1a3e2a0c8350e472092290c68d107414ae49a49368d1c0d0634786878682⟩,
⟨1669,0x67402000fd07002f816e0b0050024c0ec030,48,0x216a06908af81fd0e600f605dd094f098a33808df919b097641688eb91d519ea37dc77d925d1c8e2ab439c0a0113e01f484ce8b5620d41a003e18f331ea2367c6720cf92092290c68d0a571a3c343c83a126924da34703418682⟩,
⟨1743,0x33a010007e838017c0b7050024c07c030,55,0x191c33104f70cf243dc8a8916022bc0c9017f09f80fb20b785338cb21cce1a143838ace0cde2b786078efb24b6497468f8aad0e7028044f806e620741f484ce8b5620d41a003e18f331ea2367c6720cf92092290c68d0a571a3c343c83a126924da34703418682⟩,
⟨1669,0x19d008003f41c00be05b8280126030,37,0x11610c8a2b3834286550de21e4c3678f511a3e499c39c0a0113e01b9881d07d2133a2d5883506800f86367c6720cf92092290c68d0a571a3c343c83a126924da34703418682⟩,
⟨1743,0x37afb7cd4d66884ce0b805802a41480a004982000f206502c00f8060020,22,0x1ec034419b60ee841e03770e061cc039184f722c243e085b907414ae49a439c07c31b3e339050086e6⟩,
⟨3323,0xdd4edf35359a207f03801700b0054829014009303e01e40ca06102c00f806001f,27,0x25a83a50aba09ec14783c190f7227245888b7916022be456c39804e40e0e2b38367873814021b9881d07d2098a1f0c6cf8ce4⟩,
⟨1669,0xce804001fa0e005b8280126030,42,0x66d8e7710780f60429841319f6389074784c01dfa3af46f187ea0f381a1467c8acd0f863bec7a88d9f19c849743410d1f13e041245218d1a14ae34786878680133a2d58835107424d249b468e0683⟩,
⟨3323,0x67402000e005f02f016e0b0050024c07c030,41,0x73009fa253c262919b09763c2054f11d723aa33d46fb8efb1ea2497468f8e4720921a0839c0a0113e0290c68d0a571a3c343c3e9099d16ac41a883a126924da347034186800f86367c6720685⟩,
⟨3323,0x33a010007002f816e0b0050024c07c030,52,0xa22336c38f8e7713ee20f03b6876c0e48128c8ae91691594124087a10f321f0120c3340dc81c5e1dec67d8efb1ea249743410d1f20922ab439c0a0113e0290c68d0a571a3c343c3e9099d16ac41a883a126924da347034186800f86367c6720685⟩,
⟨1647,0x19d0080038017c0b7050024c07c030,46,0x87b915309f619dc19202fe13fa27e056502de14ce19bc6590e670fd233ec56f0c0f1df63d4492d925d0d04347c4f80a431a34295c68f0d0f155a1ce03e9099d16ac41a883a126924da347034186800f86367c6720685⟩,
⟨3323,0x33a010007002f81780b70580280126030,27,0x12ec78411d519ea37dc77d8f511c8e41245218d1a20e8295c934926d1a381a0c68f0d0f0d04133c33786e620741f0c6cf8ce4⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨1163,0xd3667401fc0e005f02dc14009303c818407e01d,16,0x19be48108cc848b09763bec55687380a5e3d4426786e620741f0c6cf8ce4⟩,
⟨1163,0x19d0080038017c0b70580280126030,53,0xad51cee31a466f8bb21c2231888e61204237a46648be0ec81a0434242458e8f09063c7c6e40e2f19f63bec7a8925d1c8e41245218d1a14ae34786878682155a1a004ce8b5620d441d026004cf0c7c185033786e620741f0c6cf8ce424d249b468e0683⟩,
⟨1163,0xce804001c00be05b8280126030,46,0x33b9151064818dc4fc115e05bc299c3228cb21cce122c30a06550f2619bc56f0c0f1ea2496c92e868224ce1ce050089f01486346852b8d1e1a1e1b9881d07d2133a2d58835107424d249b468e06830d001f0c6cf8ce4⟩,
⟨1163,0x67402000e005b8280126030,50,0x8e10ffc1c221c2873b883c0e4813f471204c51d1e130077e8ebd1bc61fa83f7079c09161a143e906e6133a40e868a0b561df63d4468f906a13e0391c8248a431a3441d052b926924da34703418d1e1a1e1a0855687380d001f0c6cf8ce4⟩,
⟨1605,0xce802f817a0b7050024c10007902c00f806c030,23,0x1c7c8ae8aca146443d087c06cc0cd03ccc717877b1ea21a0868f907424d249b468e06830e701f0c6cf8ce4⟩,
⟨1605,0x19d008002f816e0a0049818407c030,41,0x7ca22ba27e087a0a670cd8399c6758df70c8a253c8ea91a52332460836887190fa4276477d8f5124ba1a0839c07c31b3e3390500868013e0290c68d107414ae49a49368d1c0d063478687848b⟩,
⟨1647,0x3753ac6cd104402000f1073838417c0bc05b82a414009303f01f0060020,30,0xc1048305bc07f46768cc717742af876b1231234c46fc784105d23b047588eb8cf51bee2b786078b561df6496c7238e851cce3d446cf8ce4⟩,
⟨1647,0xdd566882000e105f02dc1520a004982040f2030,34,0x68491bd157c38447998e2f0cde399c74290aa14ce2b483ed07de0a681f743e18efb1ea2367c6720d1f1c8e41245218d1a20e8295c934926d1a3834786878aad⟩,
⟨1669,0x1baa0f805e02000ee074038416009304001e40ec074,20,0x1f3c20f076b085614ce1cc039987d91a3c290c68d107414ae49a49368d1c0e701f0c6cf8ce4⟩,
⟨3323,0x37559a2080038417c0bc05b82c01520a004981e407c030,42,0x5650ced140819b087b916922c045708b08685246246988cd905d20b42a788ec11d623ae33d46fb8efb1ea2347c72390490e701f0c6cf8ce4140227c05218d1a20e8295c934926d1a383478687866f⟩,
⟨1669,0x1baa0bc04001d00e105f02f416e0b0054824c100079,29,0x68520ba2a786a891c9237a48cc7088d0719b4343477d8f511b3e33907239049140227c05218d1a20e8295c934926d1a3834786878e2f⟩,
⟨1640,0x19d008002f816e0b0050024c07c030,46,0x3e6085014ce20f03818e851cee1a148ae9169159443d087990f80cd03ccc3bd8cfb1ea2347c83510490e701f0c50089f01486346883a0a5724d249b468e0d1e1a1e19bc24586800d061a0892e86e6137819146cf8ce4⟩,
⟨1669,0x1ba9cd103f81fa0e105f02dc1520a6050024c10007903b80f806e030,15,0x19b487c11c9159c35443838a9e19b4343477d8f510e701f0c6cf8ce4⟩,
⟨1669,0x19d008003f417c0b7050024c07c030,54,0x33106470f0c13dc55d052d1b2633b4336866b21ee45bc567116022b645843ec868519f2343477d8d1f1c8e412439c0a0113e0290c83a0a571a1e19bc245868024ba1b984de06450fd21f0c7330a671cce19a07a88d9f19c81a0868d126924da34703418d1e⟩,
⟨3323,0x369d9a20bc04001f80be05e02dc1520a004982000f207101f00dc060011,39,0xdb41a783d80ad00bb024c0cde1a4612008ce8ff8239647248e691ca1aa225643590a9e0f941f6468a0cd819b4343477d8f511c8e412455687380f86367c6720a0113f027c068f0d0f⟩,
⟨1605,0xce8040017c0b7050024c07c030,55,0x364c8d28aba14081dbc33589fd0ee443dc8b48aca22c045708b08cfb0d0a0b785338e661964399c3f486680dcc26f03228d0d15bc303c5ab0efb1ea2496c68f87380f86367c6720a0113e0290c68d107414ae49a49368d1c1a3c343c337848b0d001a0c341125d⟩,
⟨1152,0x6df34d99a211207002000be05e02e01520a004982000f206503080f006002d,23,0x454c33b82470c6e27e012e032414ce0b7873384800b8c37dc68f0ade181e2d587a88d9f19c8496c301055e⟩,
⟨1152,0x67402000be05b8280126030,59,0x4584567072e1e80416082d0a321a241b3078f8f331c5e12009271241129e472c8e511d52332181c36906d10990134c38c84c013b21e603c707950ee219143378efb1ea249743410d1f20d4412439c07c31b3e3390500868013e0290c68d107414ae49a49368d1c0d063478687848b⟩,
⟨1605,0xdd4edf34d810007082fc16e0a9050024c102079,18,0x67c0e8514ce2af83ed07de0fba1f0c8248a4320e8295c68f0d0f1e043d446cf8ce4⟩,
⟨1636,0x6df35359a208003f41c20bf05b82a414009304001e40c2030,36,0xf9427e02098a6707b033e066d8e7710781c908ae90f40cc81c644ec8efb20921ce050089f0148641d052b8d1e1a1e1e703f507c31c483a3c77e92691d7a3d446cf8ce4⟩,
⟨1640,0x1ba9dbe69b334417808003f41d00e105f82dc1520a004981e406e030,37,0x10f80cd82b386768707233a46983ec91c1237c299c7088cf81df6391c8248738140227c0521907414ae3478687879c0fdc1fa83e18f021c483a3c77e8ebd1ea2367c6720645⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨1636,0x1ba9dbe6c8b5359a20bc04001fa0e105f82dc1520a004981e406001f,38,0x67691a60906466824383d1159c100c428070712b220f039987031cee28c833410490e7028044f80a4320e8295c68f0d0f0f381fb83e18f021ea21b984de06640c8a49a46cf8ce4⟩,
⟨1636,0xdd4edf3645a9acd104001fa0e105f82dc1520a004981e406001f,53,0x6620cfe299c3238a5e1d0a28c827b902a1c6c131892511bf233646a48d38dd219da3aa82419240090c19b487b9151159c45808af11610cc8345877d8e472092290c83a0a571a3c343c39c079c0fdc1fa83e18f021d1e3bf475e8f511b3e33903229269⟩,
⟨1640,0x8841f80f805e02dc148093,10,0x7fc0d241a2833606868efb1ea2367c6720d0f⟩,
⟨1643,0x66883300bf04981e40b2049,3,0xf442018959⟩,
⟨1152,0x33a010005b8280126030,61,0x4f721ee1dc88b00aca0f941b3c335871910781b5873b905a146438d826311be2334472833406640c8a389074784c01dfa3af46f187ea0fdc1e70240048b14021ce0556868019b434343e18efb1ea2367c672125d1a3e41a84f80e472092290c68d107414ae49a49368d1c0d0634786878682⟩,
⟨1163,0x33a00b7050024c0f0030,68,0x906128c50207cf22d243cc4fe84fb098a270c26784c012b233c83750e38242846748d791a60dcc47248e691ca14ce267481d0d511eb23d707ae8f551e0e2a9c51e0b5619b4343468c0efb24ba347c541906a13ec27c072390491486346883a0a5724d249b468e06831a3c343c3410ad30fe01fbc3f584800f863d446cf8ce4⟩,
⟨1222,0xda766882f00be05b829814009304001e40e2061,20,0x239235448cc8a9e129e1f643970cda1a1a3bec7a887380f86367c6720a0113f027c068f0d0f⟩,
⟨1605,0x67401fa0e005b8280126030,63,0x7f40b80bba07d841681ec0d51129e33808df91cb233627042418492216a44e4567115f22c213184fc0a671ebc3d6866d0d0d1df6497468f822c1c8e41243410ad30fe01fbc3f584801ea22ab439c07c31402122c4f80a431a34295c68f0d0f133a2d58835107424d249b468e06830dcc40e86cf8ce4⟩,
⟨1636,0x1ba9d63668833017807f03f017c0bc05b82a414c0a004982000f206503080f806e030,22,0x502066c234c45b887c11ca159c2af86a88707153c1cc04a78cda1a1a3bec7a887380f86367c6720a01⟩,
⟨1636,0xdd4edf358d9a20bc04041f80b7054828012607903080f806e030,41,0x41307b01cc05f00a9e177435448e011c9233846643320f5b1cee299c41e04c60e4833686868efb1c8e412456987f00fde1fac7a887380f86367c6720a0113e0290c83a0a5724d249b468f0d0f⟩,
⟨1636,0x6ea76f9ac6cd104041f80e005b82a414009303c818407c030,32,0x234e338050203d809060fb02481169159413f48ae11610cc83bec4f80a4320e8295c934926d1a3c343c56987ef1ea22ab439c07c30dcc40e86cf8ce4⟩,
⟨1645,0x67402f00e005b8280126030,43,0x12ec8cc8f5b129e299c39804c61df6391c8248ad30fe03d4439c0a0113e0290c52b8d1e1a1e1e4c26786640c8a26745ab106a20e8122c2400d1a24d249b468f8d1c0d061a0892e86e620741f0c6cf8ce4⟩,
⟨1605,0x33a00e005b8280126030,46,0x4b4874b15741db03b7863822d24588565115c22b6458433686140dd81bc43b886640c8a1b984ce903a16ac1f0c7a88d9f19c849743410d1f20d42b4c2400a01091627c05218d1a20e8295c934926d1a381a0c68f0d0f⟩,
⟨1636,0x3753b4ed916b1b34417807f03f017c0bc05b82a414009304001e40e2030,32,0xcd828108b710f8233a469855f0ace239a47283838d510dcc2a783c709bc0fb2131866d0d0d1df63d4472390490e701f0c6cf8ce4140227c068f0d0f⟩,
⟨617,0x19d005b8280126030,64,0x4d2120c124855e1a44181c2968662130e1d6827b867f0ed81dbc3ca89fd0ee443dc8a8916922de2b38565116022bc45708ad91610cc827e05338f571eac3d503228a010e70122c3f787f015a61200723904913e0290c8350d1a14ae41d0934926d1a3e3470341868219b034783e18f511b3e3390687925d⟩,
⟨1152,0x36fa21d0fc04001fa0ea05f02dc126078,15,0x39447848d511e0e2a888208cda1a1a346077d8f511b3e339068791c9⟩,
⟨1163,0x65d81fa0eb07202a0126078,5,0xaa41a0a2bdc5ab0d18⟩,
⟨1325,0x10007e83d01e20e707002f816e0b00540280126091,25,0xcc41b7c3b4460f8eab1c56312470f8cf41a28345866c0d0f234c482c92391d6246247606fb8f331df63d446cf8ce4⟩,
⟨1152,0x33a010007e838017c0b70540280126078,65,0xcfe09763eac1c2083408200db0104817006b642dc1ec128419c02a9c8470a9a0a5a15704f802df14ce1abc0e98a43062a1a502f285d20458295c933926924da267468d927b09004104245923c2336475c8ea8df71e662d5868c0d1e1df6343c92d925d0d421a20293868f0d2409a43e18f510dcc40e86cf8ce4⟩,
⟨1325,0x6df74d99d008003f01ec0ee07002f81780b70540280126074,39,0x3488241898708721db4211875a09762b3c7a00d1222dc1abc3b20acb250817942e90d1a19b0497434a868f0d241f0c373103a248049308ea91a623ac37dc77d8f511b3e33903508269⟩,
⟨1605,0x6b235361f00b004001e20ee074038016008003e81840b0020,7,0x2270445051a1f8e23dc76d8ed6⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨1325,0x1b7dce804001f80f9075038017c0bc05b82a0140093,62,0x5678f400eb434483b7876413fa1a24534064514f4276c8b7113b13482a083eb8acb20d64a1093c8d1c1a3649b4934852d12b22a6880a0f151ca439446a88f07144448c491e1041249849008e491d823ae47546fb8cda1a1a346077d8d0f0d421a54293868f04d21f0c7a88d9f19c849ac9370d17⟩,
⟨1636,0xdebe9b02000f907a039c17c0ba05b82b015009301900c403a014,21,0x123a23923c546a889631c940d3074785e50ba433686868efb0a4e1a3c34907c31ea2367c6720f07⟩,
⟨1644,0x6df734410007e03e41d40e707002f817a0b7054024c0ea031,31,0x26f84ed89a41a3649b4934866413e4280c93e8acb25084a0053c8a7a0d720de853f8d181a1e1a543e18f361d443c7c2418dc81ea2367c6720a22⟩,
⟨1636,0xdbee9b33a010007c83d01ce0be05d02dc1580a8050024c06e01d,36,0x146406bc78a81d302c248e88ce80032392473405983741aa2199086f0e4a0d5e4a1074785e50ba434681160340181e33686868efb24ba1a201348f510f86367c6720f07⟩,
⟨1636,0xdbee7402000ea073838017c0b70540280126078,49,0xe4a1aa2342c8e7123f1e2a28cc4fe876c0946276c8b709a415041f5c565906b250849e468e0d1b24da49a4332066c1e0e288866d0d0d1a303bec34a868f04d21f0c373103a1e6c3a8878f84831b9014b455104801ea2367c672125d⟩,
⟨1325,0x6df73a0100075038017c0b70540280126078,59,0x13002690cf21e2a3af04b18a39092c1a5025185e50ba4499c565928424d229e453d126d133a2a0c68d90471a24291491d8c04249c490890911ad149c410882190490cc8120c78f8dc81d443cd82968aa216ac303c68c0d1e1df6343c92e86950d1e1a4813487c31ea2367c6720480⟩,
⟨1636,0x4001f20f107703b01cc0be05e02dc1600ae05602a0140093,18,0x8330cf51db633d057892311c4046dc8ec11d723aa37dc5ab0efb1ea2367c6720d0f⟩,
⟨1644,0x33a0100075838017c0b70540280126078,57,0x4bb09a43c289170d031db4258c24b04a30906372079b06640ea01938534061d0bce174c2ea85cc14f42b2c942126b13482a0868e126e24da2a9068e926915ee41d483a106d20d8416c7938ec91d5c2d5868c0d0f24b6497435086950d1e1a4813487c31ea2367c6720480⟩,
⟨1645,0x1babd6366883380fc05e0280126080032818407803801b80c8052008,24,0x35e27dc0b087ce0006128c059848306b62810501916e21bc2b2c9420340181e1f0c6cf8ce4045849a4936855c⟩,
⟨1647,0x3753ac6ce804001f80f107382f81780b7050024c122078032818406e029,51,0x71c2aa85f20ffe230041e088c198c33047538a5e1dac3b6c7478e521c94256467a90141e0e4164553866d03a648c48d3123c233647608eb11d71bee347877d925d0d421a2034a868f1ea208b03b206af0bca49a493682690f86367c672055c⟩,
⟨1664,0x375610007e03c41dc0e705b829812606503080ec06201d,24,0x239c48cc6810edb159e258c52f075a092c1f383b684a3140645b856592840d421a5434786920f863d446cf8ce4⟩,
⟨1152,0x19d0080038017c0b70540280126078,53,0x123a23923c546a88f0720b22a9c3400ec71c94120c30f0dc81e6c19bc82489f005be299c2e98a43062a1a502f285d214ae499c934926d14fa267468d8a8424f649fc296866c09002d5866d0d0d1a3c1f0c77d8f511a1e496c92e82690dcc40e86cf8ce4⟩,
⟨1325,0x1b7dd3603f81d20e0054024c06201f,13,0x75709a2258c56792840bca174868d06920f863d446cf8ce4⟩,
⟨1644,0x6df42000fe07e83e41ec0ea07002f016e0a8050024c06201f,30,0x5341061108a1a5853d096322762690541128424f2347068d926d107449a429689591e123c34785908e19ec346077d8f511b3e33909370d17⟩,
⟨1325,0x1b7dd3667402000fe07e03e41ec0e005e02e816e0ae054028012601f,42,0x52f0c2a0ede46a071a8a9a183e3c5461c8ce5090610e4211875a22dc0b7c3578acf15964a1018a852d1d1e17942e90d1a24ce336077d925b24ba1a8434a868f0d2409a43e18f510dcc40e86cf8ce4⟩,
⟨1647,0x33a01f90be05802000f9078839c1c00bc05b82a014009303e81d00c205e,20,0x1da223dc52f051c0ed8128c241923119ca48f492e86a10d2a149c34782690f863d446cf8ce4⟩,
⟨1647,0x6a6f3a010007c83d81e20ea07403801780ba05b82b81500a004981f40e805e,44,0x185446a06238ea71a44222860109871122339828f051b090638d44ac848f1e2a40503378c0f19b03bec92e86a10d2a149c1348f510f86367c6720d17134849e489d916e208e41ac9420d1c1a3649b468c0d0f⟩,
⟨1666,0x69b82f80a804001fc0fa0710328104078031,5,0x76f0eb427f43448a03⟩,
⟨1325,0x36fb9d008003a81c00b70540280126078,48,0xcde29a051986821406276c51104e409b429e8823916e13482a085678acb20d64a1093c8d1c1a3649b4934852d0cd82a8868c0d0f0d2a1a3c13487ee0f863af47810efd0e301b9881d04c01bc612007a88d9f19c849ac9370d17⟩,
⟨1644,0x8003f41f20f607883a81ce0bc05b82a0140093,3,0x3c2467b1059⟩,
⟨1647,0x23008003f81fa0f407602f015a093,7,0x3cc4755124b248a34586cf8ce4⟩,
⟨1667,0x19d009404782000fe07e83b01780b705682a014009303a81940bc03b01b80a403e00a,22,0x1c083ac087206bc24181d319ce467833789f915343bec92e86880a4e1a4813487c31ea2367c672055c⟩,
⟨1647,0x4001fc0fd07602f01600ad0500274126091,9,0xe350cde30a88d511a8183e30e46720cd8⟩,
⟨1667,0xdd5e7402000fe07e83b01780b705682a01400930328184076037014807c03a00a,25,0x15800060e04059835b0d06139086f10cb159e4a101a00c0f0d10149c347869204d21f0c7a88d9f19c81abc2ae0439⟩,
⟨1644,0x67402000fe07e83d81e20ea07382f016e0ad054028012609103c01940c203b01b80a403e00a,10,0x5538683090619bc3360eaf1a3c49743508269⟩,
⟨1647,0x3757b2207f03f01c009303280ec06201f,25,0x8fa12381c043b684d10ea61d682720a0322ea45b85678acb25081a5434786920f863d44373103a1b3e33904ce8b56⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨1667,0x1ba9ce804001fc0fc07c83d81d00e005e02dc1500a004981d40ca06101d80a403e00a,31,0xeb01c081af0872074c241919e09c843788658ce5247e2af85650f1513f2280c54d0efb24ba1a20293869204d21f0c7a886e62074367c672055c⟩,
⟨1669,0x37afac6ce804001f20f607883a01c00bc05b82b41500a004e824c0e8065,44,0xaa81ffc2f9083c1b1422300b80ea714bc074c615119b2350469c71a8959183e3c5480a0c3919ca336077d86a10d10149c7a886e6207408b016f831524ce09a43e18d9f19c8496c92e855c0ba449a493690b7⟩,
⟨1669,0x37afb22ce804001f20f607883a01c00bc05b82b41500a004981d00ca01f,37,0x4df11f40e041c2015800060dc8059843909061a141ad90cb0680303c92e86880a4e1a3c3490f51133a2d5811606af0bca09a43e186e62074367c672055c0ba449a49368d1b⟩,
⟨1743,0x1ac608003e41ec0f107403801780b705682a014009d04982440fa07a03a01840bc031,27,0x147889c889c22d822303b78ea714bc30a88d40e3512b2307c78a90141872339466c0efb0d421a54293868f0f863d446cf8ce4⟩,
⟨1325,0x19d008003a81c00b70540280126078,63,0x45b43b68422094610e424186cf0eb413905670aca0d0a1a0c82c8aa70cde19b082489f005be299c3578a43062a1a5074785e50ba408b052b926724d249b453e899d1a362a1093d927f0a5a2d5868f0d0f24b6497434a868f0d2409a43f707c31d7a3c0877e87180dcc40e82600de309003d446cf8ce4⟩,
⟨1152,0xce804001c00b70540280126078,64,0x12381db447f8a0312cc1c044f384d10ea613283ad07500c9c18742e985d5250013908ba916e0b9829e85678acb250849ac4d20a821a3849b89368d1d24d2122c57b907520e8416c757052d09803bf47810ebd1bc6120068a0b561a2c345468c0d0f24b6497434a868f0d2409a43e18f510dcc40e86cf8ce4⟩,
⟨1325,0x2000fd07c83a817c0b705802a4140093,12,0x208234208ea8df41bee346077d8d0f1e663d446cf8ce4⟩,
⟨1644,0x8003e41e80ea05e02dc1600a90520280126037,12,0x1d0c41043850d2319b0343468c0efb1ea2367c6720d0f⟩,
⟨1667,0x6df42000fd07502dc1600a9050024c0f0037,18,0x7430f09208648f06040e240cd81c60296908e1544303c68c0d0f1e663d446cf8ce4⟩,
⟨1669,0x19d008003f41d60e005b8280126078,51,0x128428f896312b23c2478584830e301c486750df7227648f090311da230e46a88e711b0233c4a10924124b134834707ac126d154849a457b907520e83ab85ab0d181df6343c92d925d0d421a5429382690f861b9881d04801e663d446cf8ce4⟩,
⟨1325,0x19d008003f41c00be05b8280126078,43,0x132c5dd128419c046fc25d905a154e475c8ea8cf50a5a37dc77d925d0d2a1a3c34907c31e663d444ce8b561c8e33e48248a4314ae49a49368d1b24f61a0c373103a1b3e339035082691a3c343c3428480⟩,
⟨1743,0xda704001fa0f907502dc152093,5,0xd081d18412468f0d0f⟩,
⟨1934,0xdebec8b3a010007c03a01c00bc05b82b41520a6050024c0bc01f,45,0x1390342000c20800c107081abc30382a404fe0e781ec0cdf2410467454d11c10e1438d81a00c0f1df6497435086880a4e1a3c34902690f863d44373103a1b3e33904ce8b56045849a49368d1b0c7c389085b90cb⟩,
⟨1325,0x1babce804001fa0e005b8280126078,47,0x1d5c268868b140c258c742878e09c82b3c94206920f863ccc542127f133a2d584fb09f01c8e33e48248d1e1a1e13006f18e8f1d7a3bf42968f510d9e290c52b926924da346c93d86830dcc40e86cf8ce40d4209a43428480⟩,
⟨1325,0xce804001fa0e005b8280126078,19,0x2a9c29686cf1486295c934926d1a3649ec34186851a3c1a8413486e62074367c6720480⟩,
⟨1667,0x2000f907502f81780b705802a4140093,12,0x19ea3c1c723904123aa37dc68c0efb1ea2367c6720d0f⟩,
⟨1669,0x6eaf3a01f80db067833810007c83d81d00e005e02dc14c0a004981fc0c201f,20,0x1a44120c4c3848f0a3e139066c125d0d2a149c1348f510f8640e86cf8ce422764a104ac9014⟩,
⟨1743,0x3757a6cce804001f20ea07383801780b7054828012607d,65,0x42308721d68357831205bc325c1ec03da090628104d21279132426743428959202848f48ce91a6239246ac8e011c1237c46f471b0e8614442b786078b561df6343c92d925d0d101a54293868f0d241f0c38907180dcc40e82600de3148a295c85b916e25083a3c75e8efd159e3c0834186a104d23d446cf8ce4⟩,
⟨1644,0x1b7dd3667402000fc07c83a81c00bc05b82a4140093,39,0x1da84b489631c6c26748e11047208c1b3c54d066c1c482b3c747916e15964a105228d1a14ae2d5868c0efb1a1e1a5434787c31d7a3c0877e8f510e241a0c35082690dcc40e86cf8ce4⟩,
⟨1669,0xdd5e74035210007c83d81d00e005e02dc14c0a004981fc0c201f,8,0xd0a48f48d311c9235647008df11bd⟩,
⟨1644,0x36fb9d008003a81c00bc05b8280126078,38,0x78a923c1c6a30207088e360d0a28f426d0a8213482b3c93c8d1c1a3649b4934866c09801c603890f021bc61a0c6078d180f863bec7a886a104d21b9881d0d9f19c812002968aa2⟩,
⟨1668,0x8003e41d40e805e82dc152093,6,0x78390460d08341c68c0d0f⟩,
⟨1743,0x6df74d80fc07c83a81d20e0054824c06201d,25,0x68b1472125853d0969133a2a0c4b18a4115964a1068d0a5716ac346034a868f0d241f0c7a88d9f19c83a3068f0e8a⟩,
⟨1644,0x1b7dce804001d40e005b8280126078,21,0xd1b24da29049348a4e0d9e3a1834204831b9019b05510d181ea2367c6720d0f24ba09a4240052d⟩,
⟨1743,0x6f5f6f99a210e87c0338100074039c1c00bc05d02e01600a9052028012608002f0160070020,28,0x1078211466d8a6709183028241888c1a44224447b89870a3614786078cd81a3c1b9881d0d9f19c826745ab126924da346c93d913b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨1743,0xdebedf334421d0f8067033010007f03f01d00e707002f01740b80548290140093032816006201f,38,0x64b82df09180bac241891c140823e855f04e209be1390367916e2196431092d86a10d101a5429386920f863d44373103a1b3e33904ce8b5614fa2a1093f8d1e24d249b468d927b⟩,
⟨1941,0x8841f80e005e028013a093,9,0xfbd1a44348468a0ce41a2c33608d3120b⟩,
⟨1743,0xdbe67402000fc07c83a81c00bc05b82a4140093,72,0x192e0f6016f83da05d642cc85f90c5226e44d889a851e0946120c3ca84e4159c2b283678959202848c091e919d234c46fc8e011c1237c46f471b0e241d1e130077e8f021d7a378c3418f071d183bec92d925d0d421a2034a85270d2409a43e18f510dcc40e86cf8ce4133a2d5853e8a8424fe27c072390491486295c934926d1a3649ec68f0d0f⟩,
⟨2128,0x67402000ea074038017c0bc05b8280126078,42,0x2658bba19c046fc25d91d723aa2a7c6fb8efb24ba1a8434a868f0d2409a43e18f510dcc40e86cf8ce4133a2d5872390491486295c934926d1a3649ec6878acb22dc4a1055386cf0cd814b42400d1e⟩,
⟨2128,0x33a010007503a01c00bc05b8280126078,31,0x13903c70acf1d1e130077e8f021d7a378c4280f511b3e33904ce8b561c8e41245218a5724d249b468d927b1a1e4a1055386cf0cd814b42400d1e⟩,
⟨1743,0x19d008003a81c00bc05b8280126078,32,0xf9828184b18e8510a045b85659284154e1b3c34a82691ea21f0c6cf8ce4090014b4542127f209227d84f80a4314ae49a49368d1b24f619b068f0d0f⟩,
⟨2128,0xda704001f20ea05e82dc152093,3,0x1a107460d1e⟩,
⟨1644,0xce804001d40e005b8280126078,43,0x3b1c3400a670c0e27f431387ce094645b85659284154e214033184831d1e3c7c6e40ea20d9e391c82489f01486295c934926d133a346c93d866c16ac3478687925d0d2a09a47a887c31b3e3390240052d⟩,
⟨1165,0xcd107042000fc07c83ac1c00bc0548280126031,51,0x12584b30750091a193864b861d05be194c313031414d0128c73a048324621e548cd91d823ac475c68b06880d2a149c34786920f863d446cf8ce41d5c3b247938af716ac496c4d2126b24dc34749420acb1a3829e8541126d24d241d083a8d18⟩,
⟨1311,0x1babce804001f80f907b03a01c00bc05b82a414c0a004981fc0c201f,35,0x256466f051f034e128c2418795239c46c08cf123b247e3c540fe8e35177438443428efb24ba1a8434406950a4e09a47a887c30dcc40e86cf8ce4159642dc89d9284⟩,
⟨1165,0x67402000fc07c83ac1c00bc05b82a4140093,47,0x14704228969107429a04b18e7b1d14147c27204c0159e1c603890de31bf037dc2468efb0d421a5429382691ea21f0c373103a1b3e339057b8b5624b649749370d1d13482b2c53d0a8220ea346089d92841a3849b49349074⟩,
⟨1311,0x3539a6dcd104001f20f407403801700b0054829014009304001840bc05c01c008003e01d,22,0xfe8bb4034e470866d923f10743c4442189590a381478373103a1b3e339085b913b250834709369269⟩,
⟨1311,0x6a734db9d008003e81f20f4074038017c0b70548290140093030817003e01d,23,0x48f09270f151e023c2856784e41322147c77d925d0d421a2034a852704d23d443e18d9f19c834709369269⟩,
⟨1669,0x8702000f907a03a01700b705802a4148037,5,0x7131e2a384491d11bd⟩,
⟨1311,0x6a734db9d008003e81f20f407703a01c00be05b82a41480a004981840b801d,14,0x7a00f0a09764930342851f1df63d4435082690dcc40e86cf8ce4⟩,
⟨1152,0x67402000e005b8280126078,53,0x64e0c3a1d403298626092c29a04b18e8a0a3e128c24187ee1b9038bc79b048d14f42b2c942126b1504269068e126e24da2a9068e926915ee41d483a106f20da3c9c7648eae0cd814b42400b561a30343c92d925d0d2a1a3c34902690f863d446cf8ce4⟩,
⟨1165,0x2000fd07c83a81d00bc05b82a0140093,24,0x1e6238ac7550e1e1a5049209211041208c410c7838f0a1e12423867b0d1619b0343468c0efb1ea2367c6720d0f⟩,
⟨1311,0x34d810007502f81780b70580280126036,7,0x47543688df71df63d446cf8ce4⟩,
⟨1325,0x1babd9169b01fc0fc070824c0c203b018807c032008,21,0x4230d7211143b68410129606903ad116e216e2b3c56592840d2a149c34786920f863d446cf8ce4⟩,
⟨1644,0x6f5f645a6ccd104001f20f607403841780ad050024c122061010007c032008,12,0x235448fc60f90141872256424181a4034442dc6720cd8⟩,
⟨1743,0x6742000f607883a01ce0d005b82c0126036,13,0xe521dac1b5891891c92350469466d0d0d1df63d446cf8ce4⟩,
⟨2128,0x6701780ad0500274126091,4,0x183e30e46720cd8⟩,
⟨1325,0x3645a6cce804001f80f907503a01c20bc05b82801260910380184076008,49,0x10c322da0d283b6843906da128c24188500d9e1d685018ace159419b07838cc7209227c05338a431a3414b453e8a831a3c343c34a85270d1e1f0c1ec06ca24ba295c78104c01bc63a3c75e851f0e32276435082691ea2367c6720764⟩,
⟨1325,0x1a6cce804001f20ea07403841780b70540280126061,51,0x280c3b689db12961e080d2075a09c845d48b710b714442b3c5659284208e41a829684c01e04378c28f82df03a0291418a86940bca17481160a5724ce3460687925b0d421a54293868f0d2409a43e18f511b3e339024683d80d941c644ec925d⟩,
⟨1644,0x2000f907382f81780b70580280126036,8,0x2396475c3670df71df63d446cf8ce4⟩,
⟨1742,0x2000f607883a01ce0e106682f016e0b00500274126036,5,0x6cf1a423f186720cd8⟩,
⟨2497,0x5f010007d032818409a03c,4,0xed822704500a03⟩,
⟨1325,0xce804001f20ea07403841780b70540280126061,54,0x3b509660946143424186ce111427045340a030d04276c26d0acf09803c086f1866c1e0e288853d104722dc2a08565906b250849e468e0d1b24da49a429686ca0e32276468b0d181a1e497435086880d2a149c34782690f863d446cf8ce424d649b868b848d⟩,
⟨1644,0xcd1089423010007c83d81d00e105c028012603801b80a404000a,7,0x25640b8101403a6338891e119b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨1742,0x1babce808902000ea05e02dc14009304881f4076032,25,0x4390846120c3ad0850159e13006040f021bc637dc8eb91a7181e3bec92e86a10d1e1a4813487c31ea2367c6721284⟩,
⟨1742,0x1babce804001f80f907503a01c20bc05b828012609101d80dc05200a,19,0x3c1c33610430d9c42dc56592841a303bec687925d0d10149c1348f510f86367c67206af⟩,
⟨2499,0x22408003c41d40e807383401780b70580280126091,20,0x18382b886268fdf18103af46f18ed11dac37dc91811d7231446405ab0c0f1df63d446cf8ce4⟩,
⟨1644,0xd3667402000f907503a01c20bc05b82a0140093,61,0x83c0be449b40d78d1c02c2000c05910db06ac3e9854d03d8216842c880a0f1503a63388336123c2336270c783855c198e41244f80a671486346836702df0d5e0c5434a05e50ba408b052b92670680303c68f0efb1a1e496c92e86a10d10149c34782690f863d4424686e6137814b46cf8ce4⟩,
⟨1742,0xce804001f20ea074038417c0bc05b82a0140093,55,0x6bc2ae01e90be4276c110083a0fae08307d30a9a07b0405078a8ce22478466c2c991d719ea37dc77d925d0d421a2034a852704d23d443e1926b24dc345c24686e6137814b46cf8ce4150449e485b90de14443c1c823906b2508347068d926d24d219b068c0d0f⟩,
⟨2719,0x3591a9b0ce02f014009d04982000fa065,14,0x3e708a0130e22286910d2119b01f0c6cf8ce422dc4a1068e126d⟩,
⟨3301,0x6a734db9a211284001f20f6074038414009301f00dc04001f,16,0x4f8086c10f839e04180f6080a0ce22478466c85b90cb250834709369269⟩,
⟨2719,0x353619c07e03a81780a004e824c100066,16,0x12ee276c4c38a9f1a44339066c0d1720d64a105658d1c150449e468d926d⟩,
⟨3302,0x6b235361f008003c41ce0e105801f40da065,5,0xfc611143b444500a5e⟩,
⟨3306,0x1a9bce808902000ea07403841780ba05b82a014009303f81f40d401d,41,0x9c305be3f1818a888a0ea012743ad076c0ede339851b0a030d04276c92d925d0d421a5434782690f863d446cf8ce424d649b868b8a8224f245b8511104720d64a1068e0d1b24da34606879230⟩,
⟨1165,0x67402000f907503a01c20bc05b82a0140093,51,0x26444d809870f0208304bb8a4b149008946750483153e48608d38ce5159e130077e8f021bc61b387838a22208e45d485b8acb20d64a1068e0d1b24da49a433606e6137814b42468d181a1e497434a85270d2409a43e18f511b3e33909370d17⟩,
⟨1325,0x34d99a207c83a81d20e707082f016e0ad050024c12207803800d803e008,28,0x90606884280a33250846985420d1a239428e853386d620b239447838cda1a1a346068f0efb1ea2295c4de06e61b3e33901ec06ca⟩,
⟨1325,0x69b33a010007c83a81d20bc05b828012609103c01c006c029,37,0x1a209064a104280d1a234e290c8239043209214b474784c003a03af46f183d81378147c36506e61a3034787a88d0f24ba1a84240022c148a295c3b205e504d21f0c6cf8ce4⟩,
⟨1644,0x1a6cce804001f20e907382f016e0a004981c0076032,24,0x84611143ab8963159e4a102600d1a1e04378c5338cf520b239447838d1e0d421a3c34902690f863d446cf8ce4⟩,
⟨1325,0x69b33a010007c83a81780b70540280126078,43,0xe101cf04c012c60f606f1928419c437dc68d119e23ae290c8231043209219b0357852d05be0c5434a05e50ba4295c9338d181a3c3bec687925b24ba1a84293868f0d2409a43e18f511b3e33902468480⟩,
⟨1165,0x33a010007c83a81780b70540280126078,60,0xa04280a3869e0d720e0414087810846276c2718757088a08802de8acf09801a242f38f021bc629a067a90591ca23c1c5110a7a208e258c8ba90cb150420e8835928424f2344c68e0d1b24da49a4296848d1a30343c35086950a4e1a3c34902690f863d446cf8ce4090049ac9370d17⟩,
⟨418,0x67402000f807b03c41d40e805e02dc14009304881e006c029,55,0x36241e883d8106806882f90483035e21402c986cf0dac3368686868821bc4a10553855c13e0472c0e9919b138641245218a5715443478663848024ba08b077d89bc0dcc13006f18e8f1d7a147c3508f510ec81794934926d1a362a906878d1804d21f0c6cf8ce4⟩,
⟨418,0x67402000ea07402f016e0a8050024c0f0036,73,0x24004f2261c2418c1c056a40a8674924723260a04757922f2466113c55d0acb1d521e0c3a9905d153c06882720acf1d1e13007810ebd1bc626f028f86e60d421a54293868f0d243d4486210cb22ea4a1055387640bca17488248a431544331c51a069414ae347854182df062a499c934926d1a362a902468d0f1a3009a43e18d9f19c8496c92e8480⟩,
⟨977,0x2000f607883a81d00e706802f81780ba05b82c0140093,14,0x75492311804394872511d823aa33d46fb8c0f1df63d446cf8ce4⟩,
⟨1325,0x8003e01e20e8073838416e0b005702b41500a004f0274126091,11,0x3f7c5710ed6183848bc8c4918f187233a45ab0cc7⟩,
⟨850,0x19d00cc04001f00ea07402fc16e0a8050024c0f0037,79,0xd4860e08fa01660ad42701193000a09f01c0923302c20eb076881af1d5e17c856588340eae1d6866e8423034e10e4241852d159e3a3c2600f021d7a378c35086880a4e1a3c34910b72188432c86f1284154e1d908248cc714681a5054182df062a499c92d84800ab827c05218a57154434780e9925d04583bec7a886af0bca09a42e9126924da346c5520d0f1a301f0c6cf8ce4⟩,
⟨418,0x33a010007503a01780b70540280126078,42,0x76b123120ba47601e88df706a406888cd89c31df63d4435087640bca17488248a431544331c51a069414ae347854182df062a499c934926d1a362a902468d0f1a3009a43e18d9f19c8496c92e8480⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨418,0x19d008003a81780b70540280126078,66,0x86b915a024c1b040a506af0f060a0421184e30eae111456784c0035e3c086f181d219ea20d049a0e5120b43eac4b18a32034415704fb104913e028d02ea8a430d2817942e9022c14ae499c934917521bc432c93692841506346c5538aa21548123468c0d1e1a1e1a8434406950a4e1a3c34902690f863d446cf8ce4⟩,
⟨418,0xce804001780b70540280126078,78,0x4de06e60946069c2418d22130e1db454d075a1a4a074c6710acf0980388c8d5119e1e04378c91812330ea0199065e864e14d0187416f85e70ba61754182116e216e08a42e60a7a15964a109358a821a3849b89368aa41a3a49a42458af720ea41d0836906c20b63c9c7648eae03442d5866c0d0d1a303bec687925b24ba1a8434406950a4e1a3c13487c31ea2367c6720480⟩,
⟨850,0x8003e41d00e705e82dc15e093,15,0x473891f8d511e2a39287838cda1a1a3bec79b07ee0f863d446cf8ce4⟩,
⟨977,0xd3667402000f907503a01c20bd05b82a0140093,38,0xca036d216e25641ec12841e22074c6710d1a247646785219042208c41241a90e8f0ba408b052b8d181a3c3bec68786880a4e09a43e18f361d443c7c2418dc81ea2367c672125d⟩,
⟨850,0x67402000f907503a01c20bd05b82a0140093,23,0x48f06020f1506a43c1c823906b2508347068d926d24d20f446078d181df6343c79b0ea21e3e3d446cf8ce4⟩,
⟨977,0x6eac1f80e904980ec06201d,12,0x92c12884b18acb25081a5434786920f863d446cf8ce4⟩,
⟨1165,0x34d80fc07c83a81d20e4054024c06201d,15,0x41648248a67148634681e886940bca174852b92671a3c1f0c6cf8ce4⟩,
⟨850,0x33a010007c83a81c20bd05b82a0140093,30,0x534105914f41a248238a8207a241ac94212791a38346c9369269091a0d48935926e1a2e34603e18d0f04d23ccc2418dc81ea2367c672125d⟩,
⟨850,0x19d008003e41c20bd05b82a0140093,55,0x3c44106123c0d9a0f44918122e0ea032f43270a6a0c3a0b7c2f385d30baa0c1085b82290b9829e8942126b15043470937126d1a3a49a48250af720ea41d082d8ec906a42d5868c0efb1a1e496c29382691e6c3ccc7510f1f0fdc1f0c2418dc81ea2367c672125d⟩,
⟨418,0x67402000b70540280126078,67,0x1d4c26f0acf153c23002600d021aa231b464c91ce18c848b89198e4a1dac3b1c663904905be28d01e88a43062a1a5074785e50ba4295c933926922ea2a889368acb25082a0c57b8d1b154e2a901a904830fdc3c7c6e40ea21e6606885ab0cda1a1a346068f0efb1a1e496c92e86a10d2a1a4813487c31ea2367c6720480⟩,
⟨850,0x19a20ce04601f80ea06402f014009804982000cc05801c00dc04001f,5,0xa9f090613841ed03d8⟩,
⟨850,0xd3667402000f907503a01ce0bc05b8280126078,70,0x4e18cc714ce0fec3458488090628104f80a43159c2b2868d0d1f1a3843d88b49284216642d485910b706a43e984ac83d82028338836b123d233a46988e491bf238047048df11bd1c6c3c1c6840e47144433686868d1e1df6343c92e86880d2a149c34786920f86120078104c01bc6295c7478ebd1dfa1a0c0d106a104d23d446cf8ce4⟩,
⟨850,0x69b33a010007c83a81d00bc05b8280126078,42,0x4ac81a4202842dc0fe8e4f07b04a105da0e1119c4346891d91c2233c290c821104620920d487120e8f14ae346068f0efb1a1e497429387c309003af477e84c01bc61a0c0d106a104d23d446cf8ce4⟩,
⟨1165,0x36e0ea07402e81700b005702a414c08a,5,0xe362380300c8e611ca⟩,
⟨850,0x33a010007c83a81d00bc05b8280126078,56,0x7b425641ec101419c448f48ce91c02382120c71b0a9f1810469c67286d6091a3c1c6840e471444411c85b906b2508347068d926d24d20d486078cda1a1a346077d8d0f24ba1a2034a85270d241f0c240126e1a2e3af477e84c01bc61a0c0d106a104d23d446cf8ce4⟩,
⟨850,0x19d008003e41d40bc05b8280126078,39,0x120c42803d105be1a2c18a0a3924d228f053d126d1506346c5208cfa1810469c5271041208c410c7450e8c1d0c0d483418c0f1a3034783e18f511b3e3390687925b24ba1a8413481a2⟩,
⟨1325,0x6a734db9a20fc06d82000f907b03a01c20be05b824c04000a,14,0x10606d9202833686868efb1ea2367c67210b7250834709369269⟩,
⟨1325,0x33a010007c83a017c0bc05b8280126078,68,0x14061dbc4f3869e14361e183ad0acf1e142a7829687500c9c1874329862614d02b2c73a0f582462491c91e11c923b047588eb91d51bee3bec68786a10d2a149c347869204d21f0c7a88d9f19c812000d1105b15ee2d5892d925d045249ac9370d1d1d5c3c9c764916e22ea4a1068e128014f42a08936926920e841d41a90d18⟩,
⟨1636,0x8003f41f20f607583a01820b7,4,0x247849207848f58⟩,
⟨1644,0x1a9cd36e6883e210007c83d81d00e1050024c03e00a,15,0x20e81038fa612b24050671123c233c48c091990b7250834709369269⟩,
⟨1667,0x1b52d9185f01cc0e404001fc0fa07a03881bc078031,5,0xa030ede279c34f0a1b⟩,
⟨1644,0xce804001f20f607583a016e0a004981fc0f001f,63,0x26b490c020c19ca331437308be1378137827209910f021a0c3ad07500c9c187416f86530c4c0c505340e740cd82b2c3320d0f0d2a149c347869204d21f0c7a88d9f19c812000d1105b15ee2d5892d925d045249ac9370d1d1d5c3c9c76490b722dc45d49420d1c250029e8541126d24d241d083a8d18⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨1741,0x334410007e83e41d60e807082f01600a90530280126061,23,0xdb40cd81fd07b038c85dd0ce2247847088cf04832490492c6760f581a003d446cf8ce420e849b868e9075⟩,
⟨1325,0x19d008003e41d00bc05b8280126078,71,0x250420a0bd907b02ee867111c2233c48cc73a02df14d40c28313061d0c9c25983a804d409a42b2c36686540f0013904de06e60e30393c54f066c159e13007810de30a5a345835086950d2409a43e18f511b3e339024001a21d5c3b24793904a15ee2d5892d925d20b6343c935926e1a3a29e854110751a3045d49420d1c24da49a483a0352⟩,
⟨1644,0x10007c83d81d60e905f02f016e0a9050024c076031,37,0x4230eb4114056786af15962a687a006d91a0033d092611c91c3a475467a8df719b4343477d86a10d2a1a3c34907c31ea2367c672106d20de45b84b192841a3849b49349074⟩,
⟨1741,0x3757b52d91e7401cc0bf05b824c0e205b02480ec06200a,31,0x4284f380050d3c28700a386b90f061e041c0828108461d5c2718445159e13007810de31a1e1a54293868f0d241f0c7a88d9f19c8432c8ba9284⟩,
⟨850,0xce804001f20bc05b8280126078,61,0x6830f0c2b2c3ab8f58159e491c7850a9e23ac19b06fb86cd0ea0193830e86530c4c20e853409631cf63a28296928022ea45b81148a7a250849ac5410d1c24dc49b468e926915ee41d483a105b1e4e3b24757035216ac346077d8d0f24b6497435086950d1e1a4813487c31ea2367c67201a2⟩,
⟨1325,0x19d008003d81d00bc05b8280126078,73,0x302a403041cf03d8192e1abc16f868b062828182418cf819da467433411a6153447048df070a0dac38d8712048d1d1e130077e8ebd1bc633d41a00c0f19b4343477d86a10d10149c347869204d21f0c7a88d9f19c8120054190b721964a10553822c13ec27c072390491486295c934926d1a362a8857b8aa41a302d5892d925d06a4347868781a2⟩,
⟨1644,0x6b1b2ed9490fe07c022010007e83d01e20ee07403841780b0010007401c008,8,0x2e4097416f088c198e23dc7958ed6⟩,
⟨1644,0xd63674043a1fc0f806602000fd07c03d01dc0ea074038417c0bc05782a414c0a004981e00e406601b80c403a008,30,0x26001a718d2325c16f8314140c19b015a8c5f15bc303c5ab125b24ba1a8434405271ea21f0c6cf8ce4215442dc9420aa71a3c295c934926d⟩,
⟨1741,0x34d99760f804001f00ee07503a01c209303c01c8074031,12,0x198e3b5816f8a3406241a2c68f07c31b3e33903508a57⟩,
⟨1644,0xd63674043a1fc0f8067033010007e83e01e80ee07503a01c20be05e02bc1520a6050024c0f007203300dc062008,4,0x90619b0676925d⟩,
⟨1311,0x19d008003a017c0bc05b8280126078,71,0xdc4241835b08461db45020a030eb42b2c33606af0ec41b340fe85681c6a2ee87088e362462491c8d311bf233647608eb11d723aa147c6fb8efb0d421a2034a868f0d2409a43e18f511b3e33902400a8322dc4a1093389f613e0391c0d1105d159e3c2029690491486295c934926d1a362a8857b8aa41a302d5892d925d1a1e2a9c1a90d1e⟩,
⟨1311,0xce804001d00bc05b8280126078,86,0x1ad80e8016c325c00282df028e0c501c08281140c1ad422786cd153433e06768783246046746920668234c13908df91c1237c26f071b0e240dcc3a3c26007181dfa3af46f1851f159e3c2082e8a9e0a5a33606868efb24bc497c35086880d2a149c347869204d21f0c7a88d9f19c8120054190cb22ea4a10553822c13ec27c072390491486295c934926d1a362a8857b8aa41a302d5892d925d06a4347868781a2⟩,
⟨5,0x67402000bc05b8280126078,61,0x10a000a1a7835c81470f02108c1c082810eae138c2228acf09803c086f1868b19ea281841a105a12c63a1473b851f1c8e27d882489f0148608b052b926922ea432c551126d25082a0c57b8d1b154e2a901a90b561a303478687925b24ba1a8434a85270d1e1a4813487c31ea2367c67201a2⟩,
⟨850,0x19d008003e41ec0e805b8280126078,68,0xf0029804c883b3097813000c501a706da29a056781fd07b039d07a00bb40db23388918924c238447388d8119e247a48e891f8f1519b4343477d86a10d101a54293869204d2120079b0e2f0fdc1f0c2418dc81ea2367c672106d20de2bdc5ab125b24ba347453d0a8220ea346085b917525083470936926920e81a1000281a2⟩,
⟨1311,0x19a20f884602000f907a03a01c20b805802a41480a004980e004001d,13,0x19406da25640fe83d81e222ed0671123c238446789181233⟩,
⟨850,0xce804001f20e805b8280126078,63,0x1a0c3c3075a0ea0193830e86530c4c29a073a051f159e3c2854f0352250045d48b710b714f42b2c942126b15043470937126d1a3a49a457b907520e83b243420b561a303bec687925b0d421a2034a85270d1e1a481348f361c5e3ccc7510f1f0906372092e8cf70fdc00143e18f511b3e339024001a2⟩,
⟨1311,0x3f01f20ea07483981c80a904981e006201d,18,0x34583d1147249a451e0a7a24da2a0c68d8a41149c34603e18d9f19c8412468f0e8a⟩,
⟨850,0x67402000f905b8280126078,42,0x327061d0ca61898534075014f40f449358a821a3849b89368d1d24d22bdc83a90741d92147c745035219ee2d5868c0d0f24b609a424001a21e663a8878f87ee0f86120c6e400051ea2367c672125d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨1152,0x67402000e805b8280126078,65,0x4390978108c4c886af0eb41d4c366905d153c2b3c6a88d09239246ac8de92331c221b306838cda1a1a3bec35086950d1e1a4813484801c5e1fb83e184831b902a0c5658f3322ea4a105538e421d1e3c7c75100051ea2367c67201a22092290c52b926924da346c5510af7154834605ab125b24ba0d4868f0d0f⟩,
⟨5,0x33a010005b8280126078,35,0x1a2c50303d11d0a12004fb104913e0290c52b9269154449b45418af71a362a9c552035209063720799800503442d5868c0d1e0f863d446cf8ce41a1e496c92e8269⟩,
⟨418,0x3721b4d,5,0xa7721182a3c93f1281⟩,
⟨418,0x1b90,12,0x147e423052b907424d249b4938927803442a3c93f1281⟩,
⟨850,0x36a60ea,4,0x20d64a109419280⟩,
⟨1152,0x367a066,4,0x1422416c1a9127d⟩,
⟨1152,0x1b3d,7,0x29e8940106e06a449f45100480⟩,
⟨1311,0x35920f3,3,0x422493c9273⟩,
⟨1325,0x34de073,5,0xa8724da49a8937126b⟩,
⟨1644,0x36ffa6f,5,0xa7a0a5a147c937126b⟩,
⟨1668,0x7e01fe0f907a03841ae0b8,4,0x1e28404c805103f⟩,
⟨1741,0x6f5c0b80580208074032005,9,0x23a00a6065086210b707ba126005903f7⟩,
⟨1742,0xd3606a016e0b0052022010e028,4,0x17642dec73605d2⟩,
⟨1743,0x6eac3f810007983c415a07c,6,0x7988eaf1d482b2c8429083⟩,
⟨2499,0x4580ec07283541920a9,5,0xe1a1ed8401073b0e26⟩,
⟨2577,0xcd106601b00b8050027410e018,3,0x2d6469d83d8⟩,
⟨2623,0x35c1920a6050026411c087,9,0x12c23322eb46c40b8b16cc2cac010001e⟩,
⟨2629,0x3320f207503a01c80d806a0324110087,9,0xf67178c2f105e40b8e208247a88ce1199⟩,
⟨2638,0x3520f207503a01c80d806a0324110087,11,0x3dc07b38bc417902e3882091eb23b847048df11bd⟩,
⟨2679,0x9283f00f907a03a01ce0d8,8,0x20743d5477c0f071e223c4078b8f51⟩,
⟨2692,0x10007c83d81d00de06c035c18c096,3,0x355091d1014⟩,
⟨2719,0x41805f02d80f8076032,6,0x20f87520f8610b822b096c⟩,
⟨3301,0xcd1046013006102a8104040008,5,0x19408100fdc1b783d8⟩,
⟨3306,0x3c819c0c205c02a8110082014,7,0xd8c8ae072a122e24843e90738⟩,
⟨3318,0xcd102f816e09f04d02380c2021,34,0x6740ad91bee2f505920bce13a42e986900c0c1a44307c8ec919b234c46bc8d691ac18b035706e40d3b07b0120c16f8efb07d8124017d0f510f86367c92d8547⟩,
⟨3319,0x11487f02000fd07a03c41780b0056829013a09b,4,0x185431107578eab⟩,
⟨3321,0xfe04001fa0f4072835415a09d,3,0x2b186e78acd⟩,
⟨3322,0xa003000fe07d02080f8070030,3,0x199c3ef8772⟩,
⟨3323,0xfc84001fa0f407903a81cc0da06b02b413a092,6,0x67c92472082334491d923a⟩,
⟨3324,0x7f033810007e83d01aa0bc056828013a094,4,0x189a3cb86118dcf⟩,
⟨3328,0x4ce1fa07f03ec1b40ba,2,0x55d8aaf⟩,
⟨3331,0xfe04001fa0fa07a035417809d,2,0x7978dcf⟩,
⟨3334,0xcc03e41aa0b80500264128087,2,0x6c68b59⟩,
⟨3359,0xdd56ea01c00da05401980b4056,4,0x125429ec4ae9282⟩,
⟨4203,0xcc03e41ae0b80500264128087,2,0x6c78b59⟩,
⟨4233,0x8743300f907903681700a004c8250124087,3,0x33448358d06⟩,
⟨4733,0xdeb810407e030014809004001b00c8050010006,9,0x113076e06c40d6818a0328437885b85f0⟩,
⟨4737,0x6eab751b7b07903680cc05a,3,0x257453c1282⟩,
⟨4741,0x7c83d41e40ea07303681ac092,4,0x19aa41148031055⟩,
⟨4742,0x36419a206d035813006a03201680820300148080010005,11,0xedc0c5004b125e06c04b20a8d01ca17c005903d8⟩,
⟨4743,0x46010007c83c81d00e106d0358170092,3,0x3c3866b123f⟩,
⟨4744,0x69b33a01be07f030017e03d,10,0x6ea84e60cc611a432384980e883ca83b30f51⟩,
⟨4745,0xc005b81a80c804101f00f00740300148080032005,17,0x35014fe0eb04ee018a01a406b485990da21e843c827c00e50be002c80f50f51⟩,
⟨4746,0x8743300f907903681ac0b80500264124087,3,0x34f46689089⟩,
⟨4747,0x6a6b4d80f907982dc132048,4,0x1b1420f041b8aad⟩,
⟨4745,0x1800b7035016808203e01e00e80600290100064024005,14,0x4fc8350036a061c86d0a0021e84a2427c00e50be002c80f50f51⟩,
⟨4745,0x1a6c06002dc0b404101f00f00740300148064024005,3,0x4a241f70a57⟩,
⟨4748,0x86042219c05e028013a09403a01600aa0440120050010005,5,0xc23130e09e41b38028⟩,
⟨4749,0x42820905b81d007803a01c009c04802000c8050024008,3,0xcb00c90356⟩,
⟨4750,0x19d01258104042019,3,0x11a41ee83e4⟩,
⟨4751,0x19d01258184042019,3,0x11a41ef03e5⟩,
⟨4752,0xe403e41d00e506a832418c088,3,0x3db05e20fa3⟩,
⟨4753,0xdb03d817c0b7053015c032017,3,0x1b5c1d083bb⟩,
⟨4754,0xcd1046013005701c0080010005,5,0x3b70314012c05903d8⟩,
⟨4755,0x87433c0f607083601ae0be050027c12c087,4,0x167e31706aa0dee⟩,
⟨4756,0x46010107c03d01e60ec07483901b80da06883041780910300168070019,27,0x1cb820c116115322900942095c20d2294c83512792072256c6600f2d1f2c0d48845108520bc41b8910924b24ac28c85698fee⟩,
⟨4757,0x46022910e83c81d40e907202f81740b0056029811c08a,4,0x18c441606011046⟩,
⟨4756,0x46022911288742020f807a03a41c80dc06d03581a20cc06082f81780ba05802b014c094049024411c08a0300168070019,12,0x1a583e747b58f9620b64a5466892941d283fb89109227⟩,
⟨4758,0x3757b24d6383f01f00f207203800fe06803001680a8038,7,0x1cd0555893d154823e44db8acb⟩,
⟨4759,0xf403e01d20e607203841a2091,3,0x3e586638cc0⟩,
⟨4760,0x8c045221d08003e01ec0f407903a41c80dc06d03581a20be05e02e81600ac053024812208e04501800b4038,23,0x4a585678a7e136e266094b926d24d23d00797107520e841bc836906c20b6248c94a8cd12442492c9288a32⟩,
⟨4760,0x230114889444221d07c03d81e80e907203701b40d606883301820be05e02e81700b0056029813c094049024411c08a0300168070019,17,0xca51af0318894b8c0220bc401483712982528482490a9221245a48fc928841b⟩,
⟨4761,0x11808a443a0f907903a41c80da06c83581900be05d02c01580a6049023811406001c006402c005,12,0x107449b805c89b8128c41d483a0fff252a33445190959⟩,
⟨3902,0x23011488742000f907b03d01e00e907303901b40d606883201820be05e02e81700b00560298140092048823811406001c006402c005,15,0x3cf87e98fe5198a31886ba8c02200a41b894c8df6241248b4928841b⟩,
⟨3902,0x67404962300e083d81820be05e02dc1600a90500248042019,89,0x8e0114245504460acb250826cc51b0a5320d449e41a90a6313682a1883708ba19ac23746960ddc1f2640707ae8f551eb82b4c79f0f651d1439ec743129818883ecc5cb0b9d24b023dc5b50b6b16740e781fa8719098036805830d510d902dcc7120e261a8438d47168a3217642ee859282df05d04a3c8f011f223fc480c90a8efb12ea409c79511d623b047248cf91bf23ae46488ec801f1824335c92d925d16f62bbc8ea8d9f⟩,
⟨2836,0x11282e016e0b00548280132087,2,0x5950b14⟩,
⟨3902,0xce808c01ec0c105f02f016e0a90500248062021,13,0xb1407b03cf857791d723aa367c3d987c30a4e497477d86a1⟩,
⟨4019,0x3f810007e83ac1aa0bc,4,0x1e62401c836106f⟩,
⟨4760,0xbc02000fa0790340184070019,3,0x1cb854a0413⟩,
⟨4758,0x3757b24d63e68836c0fe07e03e01ec0f2072038017c0b705301a00b405401c0080032014,13,0x1291068c23f05521298138c4a588b090b715962b3c942041b⟩,
⟨4761,0x6def649ac7cd106d81fc0fc07c03d81e40e4070036817c0b705301a00b405401c0080032014,19,0x4a60555915f159c2b2885a90b7068c4a4447e095b14fc259c5450aa7252c106c9381271⟩,
⟨4762,0x8003d81820be05e02dc1600a9050021c080036,9,0x7a41c5a1b5c35f0b7b239247543d98efb⟩,
⟨4763,0x33441fc0db04001fc0f807b03c81d60e006d035417c0bc05b82980d005a01c0080032014,11,0x4a647d9892320a241d4523127124da49a483a0a52⟩,
⟨4764,0xce804601f00f207583800aa0380100064028008,11,0x2a904db8409033e067892e841b20a249b49349074⟩,
⟨4761,0xce8092c46010007c03d81e40eb070030417c0bc05b82c01520a004901a0040019,54,0x55383292508251885890b72538248094c8b2d03fa1ee05d90ef31c5a35445b50cd62536492c1a08975204e02c800f8b7b239247548df91d70f663bec1fa929a15bc30486cf8cd724b649743f8905120d841d47a0106d24a241bc523127124da49a483a0a52⟩,
⟨4763,0x36c1a807b03a017c0b805b82c0152087,6,0x6a88e2d16522ddc5dd0b7b⟩,
⟨4765,0xce807a038211807c03d81cc0e4070830417c0b705802a414008804380dc032005,17,0xb06252e0b7c04084c016e638b45d9125b24ba2dec94d91bf23ae47248ea8efb⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨4766,0x3757ac7ce807a03820fe07e03e01ec0f207303901c20c105f02dc1600a9050021c0b405401b8080032005,24,0x15561cd055203b311f8062894901fd253a42dc5658acf2508497420d80b214644a6c8df91d72392475477d83f5⟩,
⟨4766,0xce808c038210007c03d81e40eb07083681aa0c105f02f016e0b0054828010e05a01b8080032005,36,0x15560cb85670aca216c42dc1a4041911f8259453f096715142a9c94f0fb312464884925834124b6497405903f520a2416c7a0106d24a241bc523127124da49a483a0a52⟩,
⟨4761,0x33a024b11804001f00f607903ac1820be05e02dc1600a90500248040019,57,0xd591fce25646118946186c02047e30ed70980368016f8f9618b62cc05928b2d16462ec86a18e2d1aa22da866b129e2532416c8288eae244248cc4ba90271e54007c5bd91ab233e460c8d311d614644a6c8df91d7239247543d98efb25342b786090d9f19ae496c92e87f1⟩,
⟨4766,0x23011488741ec0f207503a41c80be05d02e016e0b00548294114087,7,0x2ce894a8d511c4838b45bd91c9⟩,
⟨4767,0x358e0f807903901c005a02c81580a8019,5,0x41311f22a9093c88fc⟩,
⟨4768,0xcd108c045221d0d404601f00f607903a81c80e006d035817c0ba05c02dc1600a9045021c0b405401c0080032005,19,0x2a904ad8403080420f0936892f253e067894901fd17644a7820d80b216f639e094d91c9⟩,
⟨4769,0x6eaf3a024b11804001f00f607903a81c00d606a830417c0bc05b82c01520a00438080032005,67,0x300862f8c28206830d46800fc91e622b2c24c823a18b801a82530987098011a4696039e1a860b7c0c50d51164a2c8c0fe87a4176441408270f7b1c4c4a8086210b725084914925925b24ba25d48138f2a1824367c0590b7b2356460c8eb071907ea4a686bb9209083639e08ec129b237e475c8e491d50f661fc477d8923⟩,
⟨4770,0x3755b22d7a6b1c49617807c03c01c00d6034019806e019,10,0x4df894514ce1c002060aa7142a26d44969271⟩,
⟨4771,0x1baacd1092c46022910e86a01f00f607903a81c80e006d035817c0ba05c02dc15208702d01500740370188080032005,44,0xe4e1c004ee0328066425785478a3b14720c383038a57107849a493692a20c7c0b7c94a915f164a2c8c85a90b117642888950129e208c0d0492d8c121b3e2dec51903f51cf03a1c94d91c90d424a0c4b2906a⟩,
⟨4770,0x1baad916bd358f9a212583e01e40f007003580d00370100064010005,16,0xe044a884df915f14ce42d453c929208182a9c4da8a8a125a49c420d83f5⟩,
⟨4772,0x1baa08c83e00d4068030816809203800c8048022005,7,0x2a9c3960a8d00f410088af90b5⟩,
⟨4773,0x3755b2208c83e01e40f007001a80d005a02480e00620190090044010005,9,0x31614ce00f453c8328133226ec95210b1⟩,
⟨4769,0x33a024b11804001f00f607903801ac0c105f02f016e0a90500248062019,53,0xaa70822031c0cf12a514ae20f0934926d25440b7c59281fd17643898951896520d44a844918cd10682106c3b30975204e3ca8059001f16f628c81fa929a1cf0476074392991e7c4a6c8df91d7239247543d987f115bc30486cf8cd724b649743508efb⟩,
⟨4770,0x3755b22d4d04641f00f2078038019006802d00e00620190090044010005,4,0x254a295c41e1269⟩,
⟨4770,0x6eab64424b08c83e01e40f007003200d005a02b00e00620190090044010005,15,0x26fc3970a671242102053c8aa7136a2a2847e127124da4a888af90b5⟩,
⟨4770,0xdd566884960f807903c01d40e006d03200d005a02b00e006202000c8044010005,12,0x12b6104c20d0aa708220678951106a0682496c20d80b2⟩,
⟨4771,0xd9103801b40d402d0164092019,4,0x12b6244c20103fe⟩,
⟨4771,0x1b22ce8092c2300e006a03200b205601c0064028008,9,0x19f136a23f0936883c2546106c4ba9027⟩,
⟨4769,0x19d012588c02000f807b03c81c00c105f02f016e0a90500248062019,52,0x24da23e441e04130806102455292792546067885b928425440b7c59281fd176438b46a88b6a127c3ff4950841b12ea409c059001f16f628c81fa929a1cf0476074392991e7c4a6c8df91d7239247543d987f115bc30486cf8cd724b649743508efb⟩,
⟨4773,0x1baa08c83e01e40f007501e00d406802d01600920310090044010005,6,0x18b0a3b007a29cc5468aa7⟩,
⟨4774,0x358c1e008c84001c20d506802800ec06803381800b00570248058022005,10,0x4d78fc8132222301cb00a0103442c488390b4⟩,
⟨4774,0x1baad63078036c11908003e01ec0f207803a81c20d505f02dc14c0a003401800b405802480dc0620190090044010005,21,0x9eb0e4e4a9851c031611ee1c00948803d14f20cc839612a507ea248c858915f216a295c934926d⟩,
⟨4774,0x1baad63078036c11908003e01ec0f207803a81c20da06a832017c0b705302800d006002d00dc0620190090044010005,6,0x553840308224a9841e126d⟩,
⟨4774,0xdd508c045221d08c84001f00f607a03c81e00ea07483841b40d606a832017c0bc05d02dc14c0a004702280c005a01d00dc0620190090044010005,43,0x3aa04451295020041380e48f2e107449a4801060715941a68185830e1528299c4a2872d14f21c002068a7d154e2a284969271254c457c88390b5216842dc90d924b0d42472451903f512ca49b8939906a⟩,
⟨4774,0xdd5668846022910e84001f00f607a03c81e00ea07483841b40d606a832017c0bc05d02dc14c0a004702280c005a01d00dc06202000c8044010005,16,0x80620f0553926d082223f00cf1292254c41a81a0925b083602c81fa8923⟩,
⟨4774,0x6740496230114889443a10007c03d81e40ea07083581aa0be05e02e016e0a9050022410e0370188080032005,60,0x1854313c7b992951eca3dec4d60d2c130e08e824c8acb1e5834006f90c5c00d41300234895900fe067886210b725084a987798d4305be35445f20b2516462ca40fe91e024364914925925b24ba106c3b30975204e3ca86090d9f01642dec8d5871907ea39e0743929b237e472435089d8⟩,
⟨4775,0x11808a443a0f607903a81d20be05d02e016e0b00548294114087,2,0x94f0e26⟩,
⟨4774,0xce8092c46022911288742000f807b03c81d40e106b02f81780b805b82a414009201b80c4040019,18,0x9530cd1204e007c5d912a7253647247950b7b15bc30486cf8cd724b649748df86a1⟩,
⟨60,0x353411907c03c81e00ea06401a00b405802b00e006e0310090044010005,15,0xf018d8921007a0cc839612a514ae20f093490b1250842dc8af90b5⟩,
⟨4776,0x2320f807903c01d40c803401680b005601d00e006e0310090044010005,26,0xe481011074181c34d030b061c299c3970a7912422a9c54508fc24e249b401e11072168457c85a926e24e641a894210b7⟩,
⟨4761,0xce8092c46010007c03d81e40c105f02f016e0a90500248062019,55,0x49b441e041908062a9c20892a812ca41a894210b70102130062d893e254c0b7c5928b2303fa1e905d912a725423a1c73c129906823cf83b30975204e3ca800f91d816f646ac519129b237e475c8e491d50f663bec1fa929a15bc30486cf8cd724b649743f886a1⟩,
⟨4769,0x2320fe07c03cc1c00da034016806e019,16,0x128a27144da0707154e41a8209115f159c4a1085a90b720dc29f4543108b⟩,
⟨3237,0x33442300e084001f00f607983bc1d20e006d02f81700b7058029814009e049021c0b4037010007c032005,25,0xca5160c0b7c03f92a1199635e09049215244248b491f925124b6106c8eb0a32200a40488428b291aa23bc88e491d5⟩,
⟨4774,0x1b7eda7ec8446010007c03bc1d40e907083681ac0d405782a414009e04c01c00d4060,11,0x37644d68d761d8a3b287f68a371472482490a921b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨3237,0x674049623008003e01ec0c105f02f016e0a90500248062019,64,0x160c330016f8f96061629c0953060714ae49a4936908820d44a0c94210b7253a27606528c620cc6300871207a416522ce82600d5116e6422c8460ef220bc4150809100520dc4a6494d12211e7c106c3b30975204e3ca800f91d816f64a6c8df91d7239247543d987f115bc30486cf8cd724b649743508efb⟩,
⟨4761,0x67403d01c108083e01ec0f307083681820be05b82c01520a00438168032005,31,0x1cb854a0aa70824457c5651284216a42dc94e8f5614644a6c8df91d715a641b882a105e14fa2a1884583f50d902ca46a88ef216f647248ea8efb⟩,
⟨4762,0x4642020f807983801b40c1034016806e019,17,0x129813682b28553906a1ebc457c94212a1216a42dc569906e14fa2a1884583f5⟩,
⟨4761,0x19d012588c02020f807b03cc1820be05e02dc1600a90500248040019,58,0x8348aa912ca104c20b929418882e585ce8b0605be0d1003f929a253238906a10bb216522ce81dd83f5098036806a886c816e63bc88419054202441b89108975204e3ca88ec00b2003e2dec8cf919223b228c894d91bf23ae47248ea87b30fe22b786090d9f19ae496c92e8efb⟩,
⟨4762,0x5e010007903401600ae037,2,0x3800945⟩,
⟨4769,0x2320f807903c01d40c804001a00b405801d00e006e0310090044010005,13,0x12a514ae20f0934926d24e22a9c94d12a8250842dc8af90b5⟩,
⟨4769,0x2320f807903c01d40da06402000d005a01d00dc0620190090044010005,12,0x24da20f020c8403154e1044950896520d44a1085b83f5⟩,
⟨4774,0x3755b2107c03a819005a02c81580a8019,6,0x41e126d080623f0553906a⟩,
⟨4776,0x1b2111808941fc0f807a03c81d40e906e035419009404001d80bc05a02c815807c0190090030010005,18,0x4ef833501d01e083c2002b22ea2b3c94212a6144441187bd88121a58248c0590959⟩,
⟨4776,0x8c044a19e08083e01e80f207503a41c20df06d03201820b7050027c12c09404902380ec05a02c815807c0190090030010005,8,0x19ac316c954102b1eae2b4c2088991⟩,
⟨4768,0xdd5e68846022911288742300f807b03c81d40e006d035817c0ba05c02dc1600a9049022810005e02d008003a019,51,0xc8028e088c11f8256c7e48aa515961ccc24c87780474261c6960f7b2540248c4978cd11464350c7798d5125240ecc0c50959033c07f41fa86d7165202c820d806a003e0b7c5928bb2254e4a6c8e48b7b237e2b7866b925b218844ec8b09284⟩,
⟨4768,0xce8092c46022911288742020f807b03c81d40c105f02dc1520a004900c4040019,71,0x459019a074a08121e083c18acd154a2b3c81c8d00254637bc7fe92a022ea4a1095112a81322317003504c008d20ecc1d9019e252401fc0c512a11de6350c1fa871905be354436b8b2516462ca40fe8bb2254e3a1c73c124524ac0d0420d876612ea409c79500b2003e2dec8d58a32253646fc8e48ade1824367c66b925b24ba1a8477d8ad3⟩,
⟨4769,0xd6384641f00f2073039010006802d00dc032012,16,0x14022798397070224fe0ca453c8a8a154e457c94210b5216242dc93883f5⟩,
⟨4756,0x358f9d012588c02020f807b03981c80c105f02f016e0b005602a414009204400dc040019,55,0x4a502060c44253e2e585ce8b0612460b7c668834401022da859d03bb098036806a88b731a8438d4716929d176448848138f2a23b002c800f8b7b233e46488ec83f525424a645698a32253646fc8eb91c923aa1ecc3f88ade1824367c66b8efb12ea0d0492d925d⟩,
⟨4756,0x33a024b11804041f00f6075830417c0bc05b82c01520a004900dc040019,40,0x253e4a707aa0f96033c4a4859681fd25284a841fa92210682106c4ba80b2003e28c894d91bf23ae47248ea87b30fe22b786090d9f19ae496c92e8efb15a64a64757105120b649b49349074⟩,
⟨4764,0x36c1a807b02f81700b705802a410e036,6,0x5d90b291c5a1b5c3640b7b⟩,
⟨3237,0x33a024b11803e01ec0c105f02f016e0a90500248062019,21,0x12a025284a646528f3e23b04a708df91d7239247543d987f115bc30486cf8cd724b649743508efb⟩,
⟨4756,0xcbb07603820f907b03cc1e00d906402f81700b7053028010e06802d00e80700310170080032005,35,0xb7c583030b11ee28e401e80590c0e295c41c926924da42208351283250842dc1a20d7512b20d04350841b016441b88028a86202442301dd8b291aa23bc88e491d5⟩,
⟨4761,0x8c83f81e60e006d02000b404e01b80c405c02000f806402c006,22,0x14c011904fe146c272041713682594268106a226e42788628ace250842cc85890b720dc29f4543108b⟩,
⟨4756,0x33a02300e083e41ec0f306d030417c0ba05b82a414008a043816808003a0188080032005,53,0x83a106e01640c5129911ba3f4c7aa8ad30f623c5094a0c620cc630087120bb216522ce81dd84c024dc35445b9851f1de4420c8371209245a48fc92d925d23b000800590b7b14640fd492c071925382ab47430e7b1d144a6c8df91d7239247543508efb⟩,
⟨1956,0x3f01b608003e41ec0d806082f81780b705802a410e040,6,0x71a87a41e28354877d8b7b⟩,
⟨4761,0x33441b60d403d81d60c805f02e016e0b005482980d005801c0080032005,10,0x7168bb21aa207f41dd804b0688251820d80b2⟩,
⟨4768,0x69b42320c802d0164032012,10,0x41d126e065029f05451284216242dc9369269⟩,
⟨4770,0x33a02300e084601fc0f607803b81c00da06503201820be05b82c01520a0044021c032005,32,0x117423747c98b9d160c0b7c6ee008116d42dac59d04c01aa22dcc7168bb223fc480c90a925b24ba2dec8c911d924b01c6494e11bf23ae47248ea8efb⟩,
⟨4771,0x1b22d63e74049611807003200b205601c0064028008,6,0x7fe892d254625944ba9027⟩,
⟨4775,0xdd56df758e0f2,2,0x53c8a8a⟩,
⟨1956,0x19d012588c01ec0c105f02f016e0a90500248062019,69,0x1950474257024c823c21882b2c94212a724f64a8c0350469073c0b7c949018a164a07f495112a01eba3d543d20f0b12b24a64936926920ea41d07de106d208c4a507450e821cf63a1865283f5253828c894d91bf23922dec05911d723aa2b7800f87b318243ca881389750ecc1fc46cf923f06823bec3508cd724b6497479f041b⟩,
⟨3237,0x11907c03cc1d40800340168082019,17,0x7cb082425948af90b5204a2a9c8458a4414ae49a4936908820d44a0c94210b7⟩,
⟨4756,0x6d4044211908003cc1d20bc05602a410007902c0104070037,11,0x27945008e930e041f283900a32216e457c85a908b⟩,
⟨3237,0xce8088436c1a808c84001f00f607983a81820be05e02dc15208702080c4040019,37,0x6af07061a2c51b883c08064a506528a441c48295c5d9126916520eec260126d154e35445b9908821163bc81fb86950d1e1a485bd929c14644a6c3508efb250641a894210b7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨4756,0x35341c108c83d81e00c805f02e016e0b2053028011008704001a00b405802080f807803a0188090032012,16,0x11ee00f4583035e00b20fec3458a57107849a435083f70164007887b10b5⟩,
⟨4770,0x6eab645ac70bc03e010006802d0160082037,6,0x49088fc0f944a685539271⟩,
⟨4756,0x6a684601c108c83d81e40ea05f02e016e0a9050022010e08002d016008203e01e00c4032012,21,0x76425284a782b40e2d0b882ec83010b3116f628c873c11d81d0e4a6c8df91d7239247543509269⟩,
⟨60,0x32ec2300e084641f00f607903a817c0b805b82a414008704001680b004101f00f0062019,31,0x4a6801e12a505be2c9494a005914ae20f0934926d25440d041fb801e253828c88af90b520d44a1085b8e7823b03a1c94d91bf23ae47248ea86a1⟩,
⟨4756,0x3755a6c11808143820f807b03c81d40be05c02dc15208804381680b204101e00c4032012,25,0x32914ea0d7851d868b0ec84a782b405c4176418081fb8b3116f602c800f11d81d0e4a6c8df91d7239247543508a57⟩,
⟨60,0x197611807042320f807b03c81d40be05c02dc1520a004382000b404101f00f0062019,26,0x1948a75151e28ec51c831405be2c9494a0a57254000f01a090b125064a1085b8e7823b03a1c94d91bf23ae47248ea86a1⟩,
⟨4756,0x6eab4d82050bc03e01e00ea04001c80d006602c0104074031,7,0x28043e50a75147627703458a57⟩,
⟨4771,0x674046011908003e01ec0ea06082f81780b705482941400920438160062019,62,0x6910db31b9e340c3900aa724e249b49349294090633441a28a2216d40eec2600764208235445b9929e1c4c350871a8e2d24960fdc5988b7b016400788ec11a6146442c494210b722be42d4743929b12da25d001e0ca5237e475c8e491d523ac3cf86fb86a10d241a3c34a87c30f483bec92d925d⟩,
⟨4771,0x33a023008c84001f00f6075030417c0bc05b82a41400920438160062019,49,0x9dc0e461c0853a8a3b14ae20f0934926d24e2299c18a02df164a2ec895183f716f64a7051910b122be42d473c11d81d0e4a6c53c896d00781a48347869524b6497465291bf23ae47248ea91d61bee1a8477d87c30f483cf894210b7⟩,
⟨4773,0x36f9a6c0e0853028010e07b03c017c0b805b82c814c0a0044021c10005c02d810407c03c01d00c403200f,25,0x25710ca223047b92710c4e09b85ce8b0614ce046430383fb0d160c483508020003c46488ec8b3a1aa247248ea82a4⟩,
⟨4776,0x6eab539a6d07c03200b2019,6,0x5539271080649b441d1269⟩,
⟨4773,0xd3667404942300e084641ec0f2075030417c0b7054828011008702d80c4040019,42,0x952827e070c0d141dd84c00ec835445b9929e1c5a17105d906020d2a1a3c34907c316622dec059001e23b0431484f10b1222442c887b10b51d0e4a6c8df91d7239247543508efb14f225b494210b7⟩,
⟨60,0x19d011804642000f807b03a81820be05e02dc1520a0049021c062019,43,0x20f0201926d14ea49c451d8a6706280b7c59292a514ae4aa09518a7912da00f07438e78194a49b8939906a250842dc92d925d1e7c1a5434786920f861e908eb11d8253646fc8eb91c923aa37dc3508efb⟩,
⟨3237,0x19d0118070423010007c03d81e60ea06082f816e0b0054828012408702d0104040019,40,0x147c422026d041324da0354665841212b249a494e834407c62ca41dd84c01aa22dcc779108520bc41508091025150c401490a922124a20fdc5bd80b2003c475894e11bf23ae47248ea8efb⟩,
⟨4771,0x668836c1a808c03d817c0b805b82c015208702c00e0040019,11,0x38b45d90d5103fa0eec025834408362dec059001e⟩,
⟨4773,0x3755b21cd104601f00ea06401680b204100f806402c005,5,0x12a6081202e8553841b⟩,
⟨4777,0x1ac7d3666882300f807803a80e405a02c810407403100f806402c005,9,0x8fc081202e851a0a360d16295c20d9271⟩,
⟨4773,0x33a023011488742300f807b03c81d40e906082f816e0a9052821c0b405902080dc062019,36,0x812101c553126e10744aa41af9284254a49c4936883c00b206701dd84c00ec835445b9929e1c4c15a0716925d1df61a8420d83f70d1e2cc45bd80b2003c472473c0e87⟩,
⟨4777,0x1baad9083e01d40c802d01640ac019,3,0x10249530aa7⟩,
⟨4778,0xdebe9b02300f807803a81b40c802d016408203e01e00c806202000d0064022005,14,0x936883c0832031c4b28a34146c2a04211831214ae0fdc18a0411⟩,
⟨4779,0x69b42300f806401e40b405901c0080032005,7,0x49b8203883a0812031c9369269⟩,
⟨3237,0xce809284601c108c04001f00f6075030417c0b7054828012408702d00c4040019,52,0x15122a9453a12ab24da49a495512842552299c208845f1b70316062e031409800ec016f819c252406285928b23165207f45d912a51d0e39e0652925b08361a3c3490b7b016400788ec11ab25364a7095191bf23ae47248ea83f70f861a8477d925d⟩,
⟨4773,0x67403d01c108c04001f00f607983a81820be05b82c01520a00438104040019,28,0x20d22aa4844041324da0354934929d07c62ca42600d5116e63bc882f1054003c2dec94e0959254646fc8eb91c923aa0fdc77d925d⟩,
⟨4766,0xdbe69b33a0230114887435011807b03c81d40c105f02dc1520880438104062019,29,0x126d107849c402c8a6703381a2c260076416e64a7871685c417644974301041b07ee2cc45bd80b2003c4a7073c0e87253647243508efb⟩,
⟨4766,0x1baace808c045221d0d404601f00f607903a81820be05b82a410e07202080c4040019,27,0x20f0063926d14ea49c451d8a6706280b7c592929e14ae4aa09370a7c14f2496c00f12a307ee497473c0e87253647243508efb⟩,
⟨2822,0x19d00e207042c011e08c04001ec0f2075030417c0b705802a4140092044021c10005b02080f8040019,45,0x51c09c403546e70d2c1eca23dc5cd8b9d160c0b7c668838601022da859d03bb098035445b98e241c4c350871a8e2d1764496c00f0b7b2324476494e095925460fdc92e89741cf0476094d91bf23ae47248ea8efb⟩,
⟨4777,0x1bab12508843f819e08003d01e40be05e028013e09d04b024811c05b01f00f0076032,11,0x340c62b8acb159e1d583ab8aba08464a1022f8c58⟩,
⟨60,0xce808c02000f807b03a81820be05e02dc1520a0049021c062019,70,0x5338a7424e2031c936883a24d21d3c954926e24e618405330bf2061a0c2818a0eec1de613001d802df1aa206700c50b2516462ca40fe8b062276432c942129e14f43a1c73c12a512da329401e129c253646fc8e491ab23b047588eb91d51bee4780910924b24b6497477d86a11e7c106c1fb86950d1e1a483e187a416622dec059001e⟩,
⟨2822,0x1c107b03a017c0b805b82c0152087,5,0x129b237e47248eb91d5⟩,
⟨3237,0x11904001e40e406a0348160092038,6,0x4ee085c0e4642c48af90b5⟩,
⟨4766,0x11904001e40e406a0340160082037,7,0x277050087020f9442c48af90b5⟩,
⟨4773,0xd90892823210106082000f207203501a00b0038,9,0x103a0dcc3d5894f07200f8642dc8af90b5⟩,
⟨4778,0x364424a08c84041e60c104001e40d0019,24,0xe662a503838aca159c3d587ab86e6136826f020992a507ee1f0c85b915f216a29f48458a8614ae49a49369088⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨896,0x1b50d4d08c032011907c03cc18c0b00500238110080034816008203e01e00dc032016,22,0x6bc0cc017942e7c41e0380194a47808f6120908360fdc8028a8620242a9c8459284216e295c9348a32⟩,
⟨896,0x1b50d4d08c02320f807b03cc17c0b805b82c01520a0044021c10006902080f8078019,24,0x10782f28201895907002dac59d03bb1aa21b208c911c9238246f45dd11e023d82dec7790aa721164a1085b8a32⟩,
⟨896,0x92846011908083e01ec0f3075030417c0b705802a414008704000f8078019,21,0xca510ac20f059683802554291052b926924da2a9c844108b150c3bec1fb87c3250641a894210b7⟩,
⟨4778,0x11904001e40d40680330160082038,7,0x28044ee07ca0e5842c48af90b5⟩,
⟨4756,0x34d997608c83e01e00ee075032017c0ac053028011008704001a00cc05802080c4048019,39,0x317c8c70b3e17320b7c460027911ee0c500e380260392016451d81020ec420f053a89dc252849b45469271154e4aa852b92670d420fdc059001e216242c894210b7220e42d08af90b5⟩,
⟨4756,0xcbb09284601a808c84041f00f2075030417c0b805482981400880438160062019,38,0x4db88581eac4a945338720154e4a9c545127124da20e893492941d0a416073b8a22208c3890713056814642ec85dd06a107ee1a543e191512168457c85a926e24e641a894210b7⟩,
⟨4773,0x494119080830410007903501a00b0038,16,0x157a3d587ab903a14421b98955129e0e3e25143e190b70e5e457c85a81a2⟩,
⟨4780,0x37adba9dbd85e02020f807903c418208003c8160070037,8,0xe602a5c3838aca159c3d687ad9284⟩,
⟨4781,0x40a07903901c40d4069,3,0x277050c09f8⟩,
⟨4782,0x37adac712505e02020f8079030410007903801a80b0038,11,0x1b9881d12ac1ea8299c5230a7b24e229e43979284⟩,
⟨4783,0x37adb210bc04041f00f206082000f20700350160070037,7,0x4ab05338a4614fa29e43979284⟩,
⟨4784,0x8c82000f2070034816009003e01e00e006e0320140058028005,6,0x2d980af072242d489f90b4⟩,
⟨4785,0xbc02dc10007902c00e006e033,3,0x1cc035906b9⟩,
⟨4786,0x6c80232101078830410007c03c81d80e406e02b010407c012,15,0x1e004b58abd06641f1c4dd8f5a1eb63d5085b916f2162457c85a81a2⟩,
⟨4784,0x8c84041f00f2075030416e08003c81a80d205802080f80780370140064024005,32,0xf0025ac56709bb1ebc3d585650a78066428ec49092b215281ca850b83b30742277095800af25624abc05910b722de3294956872f07ee457c85a90b1⟩,
⟨4784,0x125072036c11908083e01ec0f2075030417c0b7053022010e08003c81a80b003e01e00a0032012,24,0x179027504e88b6b137840e836b86e6256020f093692ae255a329451912a50e5e0fdc3e1801e216e42c48af90b5⟩,
⟨4786,0x358c190058028012208804381c40a2049,5,0xb3911802e7c42108f7⟩,
⟨4786,0xd6365d8320119050022010e07203881a80d00580248104062008,18,0x59c88c0173a205c44609dc020004080e481ca25640b7c18a06a1003c42c488390b4⟩,
⟨4772,0x358d9760c804641f00b0050022010e07203501a00c205a02c0124070019,13,0xb3911802e7c42088f705be00f49520341250842dc02c801e⟩,
⟨4772,0x1976133864023210107c03c81d40c1050022010e07803501a00b004902080c4040019,27,0x14784b4896b25482b285670f5a1eb6276451d89932564016435083f70d2a007889b90b3155449c453a8a8d154e4a1085b81a2⟩,
⟨4787,0x10481f40ca03c01c00c8028005,3,0xd5850180e8⟩,
⟨4788,0x1a6ccbb092823209004001fc0fa072030816807c03c01b8080032005,24,0x47801a821884ca13b84acc22f841f0eb41abc1fd82df07ee1f0c05910b322de42e085890bf216443d885a8a57⟩,
⟨4789,0xce8064023c0f106482c0140091044021c0fe06101f00dc040019,8,0x9c809fc1cf04c0166e0ad45cf8cc1⟩,
⟨4789,0x6ea76f5a6cce8099c49419008c84041e40ea06483041600a0044021c10007803901c00b003e01e00dc040019,27,0x14784b48a9f0d5e4ad01fd92b515942b387ad0f5b13b228ec4c9925b24ba1f0c00f1284216e431485890f6216a44dc8598a57⟩,
⟨4790,0x4600f207503a41920a9,3,0x411873b0e77⟩,
⟨4791,0x17e04001fc0fa07103380f8076037,2,0x377875a⟩,
⟨4792,0x1ac60c805802020b0050024411c08803e81840b0020,5,0x89c0a4022305cf8b9d⟩,
⟨4793,0xdd4ec833a019008c84041820b0050024411008704001f40e206a02c00f807803b01c00dc040019,27,0x9fc1cf04dd1180130059c8b37056a4ae04dd8f57159c4adc4ee12b30164007885b90b222de43148589137216649c454686af⟩,
⟨4794,0x369821d08c83d81d00c9053021c10007f03901a80cc06102d00f807803801b80c8028012,16,0xf001c0449a8332123e298c1ab0e3b171c03a050909dc003c42c88b790b1⟩,
⟨4795,0xd3667404941a907503801820ba05b82c01520a004380b803c010,6,0x25a82c50c040b7c92d925d⟩,
⟨4772,0xd3667404942300d484642020f807b03c81d40c105b82a414008804381e00d005801b80c4040019,51,0x4ae8377038309c80e7895d8ace13763d787ab0aca25724ad816f86af0ec80c50329868b256a20f095207190682496c92e86a107ee1a5434786920f862dec059001e22de42c48de919223822aa89369271148429d45468aa7250842dc52b81a2⟩,
⟨4789,0x1b7acbb092835210107b03a81820be05b829814008804381a806c031,17,0x2df06282e7c51d89d11ea82ce84de103a0dae1b9835087c3239246f48c911c1⟩,
⟨4794,0xd3665d8494119070024010007f03e81c80c205802480f80780370188080032005,6,0x34b031c25680b7c89b90b3⟩,
⟨4796,0x3753b7ad6369b33a0267125064023210107903a81820a0044021c0f007203801a40b003701880a0040019,33,0x27f09c80e782600b37056a4ae095d0aca159c3d687ad89d91476264c2da925b24ba1a8434a868f0d241f0c00f1284216e4314858913f216844dc8598a57⟩,
⟨4772,0xd36674049423008c84041f00f6075030417c0b7054828011008702c00c4040019,50,0x2720ace2576146c4dd8f5e1eac2b2895c82df0ec80c5034b86530d164af09520719256a29d45469271154e2aa89580a5723d80d0430103f7250842dc89b90b3239246f48c911c125280e00349068f0d2a1f0c3508b7b1df6496c92e81a2⟩,
⟨4793,0xdd4ec8423210106082000f206802c0104070037,8,0x159c3d783838720128a42dc8af90b5⟩,
⟨4796,0x3755b7b0be03e01e408003e81e80d803c,2,0x3b78a97⟩,
⟨4756,0x674049423008c84041f00f6075030417c0b7054828011008702c00c4040019,43,0x1b98383903a0f082b387af0f5615944af050b0a4b148e28689580aa714f62a28938926d24d24a908e491bd252847b01a0925b24ba3bec3010b7b250842dc8b790b122d242c81c006920d1e1a543e186a1⟩,
⟨4772,0x1b7cd9084641fc0fc07802000f207202d810407c037,14,0x3c309ed12dc1c1c3e60aca159c299c53e90b722de42c48b490b2⟩,
⟨4784,0x33a023008c84041fc0fc07903c01d40be05c02dc1600a9050022010e08003c81c80b204101f00dc040019,43,0x31705b384c0052805e80b9005400d846ac46002df111846f47f48f9a19803e6047b8bba17804ad841e126d24e24a904ba032914f247b01a0925b24ba00785bd90b1250842dc85390b408060ff42098959⟩,
⟨4784,0x674049423008c84041e40ea06082f816e0a9050022010e07902c80c4040019,34,0x567078625041a7051c8a430e662a3c5408a8014fe29289580f561ea83d5c37303fd1378104c77d86a107ee1a5434907c322de42c48af90b525064a1085b8959⟩,
⟨4797,0x6f5b753b7ad90099c4602050b004041e40ea06082e015208804001f40f007002c8080032012,24,0xa3825ac47b8969159c2f00199083c1eb6105820604020810276451d89932508256493a8a8d14ae49a49369271⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨4795,0x6ea76f5b20ce8092846011908083c81d40c105b82a414008804381f40f005901b80c4040019,47,0xe0c199039e0818102095d89bb1eae2b382e212b713e627ac95986af0ec81a2c18a0653257a0d0492d925d1df61a8430103f70d2a1a3c34907c316f602c800f10b7216445bc858913721662a345210a5724d249b49388719⟩,
⟨4795,0x3753b7ad90674049423008c84041e40ea06082dc1520a0044021c0f005901b80c4040019,42,0x22a851c083e23dc54f87570d5e2f00199083c0d1610582060402081028ec56709bb1eb43d787ab0aca25760d0492d925d1df61a5434786920f8642dc85891372166256493a8a8d14ae49a49369271⟩,
⟨4756,0x33a024a11804642020f807b03a81820be05b82a414008804380c4040019,30,0x41e12b608042ee84de12b50dcc4aec52b926914ea49b45469271154e2aa8958129424b649745bd9284216e0e00349068f0d2a1f0c35081a2⟩,
⟨4780,0x1bd6d9085e02020f807903041000790380160070037,9,0xa1614344ab09578a6714fa29e43979284⟩,
⟨4783,0x353424a08c84041900c104001e40b0038,8,0x254a329452b883c24d21cbc8af90b5⟩,
⟨4784,0x12504642020f8079032018208003c81c00b0038,14,0x81d06e61ea84ab0533927124da4abc53c872f250842dc8af90b5⟩,
⟨4784,0x65d849411908083e01e40ea06403041200580188080032005,30,0x95d06e615942b3881d0f5a1eb63d5051d899314ae20f09348a7524da2a349388aa715544ac01fb86950d1e1a4894210b706280b7c3e181a2⟩,
⟨4789,0xdd504041e40ea064030410e0790380164082019,10,0x53392a724e249b47aa083c07fa100c2098959⟩,
⟨896,0x19d012508c023210107c03d81d40c105f02dc1520a004380c4040019,30,0x201083c132649b45469271154e4ad452b92a825600c5016f8b25165a4a501c0126e24e641a894210b724b6497435086950d1e1a483e1801e⟩,
⟨4756,0xce8092846010107c03d81e60ea06082f81780b705802a4140091044021c032017,41,0xd950912300c2418b3816922e7c7cb09d413a23d504de103a0dcc0e782600b4a1c482ec85dd11c0232246808e591cc23943544779108520bc4150812900523c047b0910925d1df62cc45bd83bb⟩,
⟨4784,0x37adba9dbe6c842020f80790304100079038016007803801b80c8048014,7,0x2a5056503561eb4457053392ac⟩,
⟨4794,0x10007903b01d00b003c01c00c8048014,3,0x45801ad0730⟩,
⟨1205,0x33a024a0d483a81c00c105b82c01520a0048822010e01e,2,0x25a84b2⟩,
⟨4795,0x37adb21ce8092846011808083e01ec0f2075030417c0b705802a414008704001e40e405801e00dc040019,42,0x7c8012f1f2c473071312b625462ec85dd04b51eac2b2853812b014f24a109108efb16f600801dd81fd14fa2cdc260039e05be021892d8a9425740ecc1d8034400b4012c92e841b016400781fb87c3⟩,
⟨4795,0x1b21ce8092846011808083e01ec0f2075030417c0b705802a414008704001e40e405801e00dc040019,31,0x3fa45cf8c5c232446ac25a91c1237a2ee8519094522c24aec59b84c007660e785bd83bb068802c80fe804b07ee106c16f8086003c1f0c92d925d⟩,
⟨4797,0x6f5b753b2107e02c80f206802c010407803a01c00d8048014,5,0x35d22b82a503900aca⟩,
⟨4795,0x1b21ce8092846010107c03d81e40ea06082f816e0a9050021c0f207202c00c4040019,55,0x20e8345926e14ce29f053c8acb0e3e458495e87641806389071692b614642ce05d90bba173e47008c889d11eac3d508e611ca137840e836b86e6257629f477d86a10d2a1a3c5988b7b01c20eec1a200b203fa016802583f708360b7c0430380003c1f0c92d925d⟩,
⟨4797,0x33a024a11803d81e40ea064830417c0b705802a4140091044021c032017,15,0x2e7c6600b37096a13001cf06d7232447248e091bd17744ad85bd83bb⟩,
⟨4795,0x674049423008083e01ec0f2075030417c0b7054828010e07902c00c4040019,27,0x4ae835c0a8014fe4aec34a868f00b449c4936883c257a0b7c043125b03fa012c1a203f701641a8407087c3003c0e0020d925d⟩,
⟨4798,0x6eaf6f9b21d3604041d40e1060810407003701900c4028005,18,0x4f492b701601a2c5658a38159e3d587aa0f570d2a1a3c349127822ea4a105218a57⟩,
⟨4799,0x6eaf6f9a6cce809283d011808083e01ec0ea064030417c0b7054828010e05801b80c4040019,38,0x978f9023983e5874585c425462ee825a92be166e13001d8039e1df61a843010b7b00400eec1a200b203fa012c1fb82df010c496c938926d107803843e1801e083649745218a57⟩,
⟨4795,0x33a024a11804041f00f6075030417c0bc05b82a414008702c00c4040019,53,0x762167003803458b9f166828e08c889d11ea847304de103a0dae1b9895f8a5724ce29d0862083a15124a109370aa5154e2a9895d927824e249b441e12bd25280b7c0fe83bb010c012c1a200e12442496c92e86a108360fdc34787c316f602c800f0380⟩,
⟨4799,0x1baace8092846010107c03d81e60f0075030417c0bc05b82a414008804380c4040019,17,0x2df06284a5051c837f14ae49a4936908820d44a0c92d925d0d421f0c1c0108c⟩,
⟨893,0xce8092846010107c03d81e60ea06082f81780b7054828011008703c80c4040019,35,0x20e85e5037d16d60eec6a891c9237a2ee851906e8257e3d587aa0f570dcc0ff44de0413018e47808f60efb0d420fdc34a87c3003c2dec1c0095925763bc8937051f⟩,
⟨893,0x674049423008083e01ec0f3075030417c0bc05b82a414008804380c4040019,19,0xc5016f8996252810541bf926924da42208348aa906fa496c92e86a10f862dec1c012bb⟩,
⟨4756,0x11808083cc1d40c8060821c0f207002c8104040019,16,0x146c42207aa0a5724da0ff441d083c0826031c1fb801e12b22a18937051f⟩,
⟨893,0x33a024a11804041f00f607983a81820be05e02dc1520a004380c4040019,19,0x265820a926924da42208348aa925280c5016f8b25165a0df492d925d0f862dec1c012bb⟩,
⟨4756,0xd9083f81f80f207803a810007903b01c80e005602a010407c03c01c00dc06402e0160050024005,19,0x85419a875a12dc1e1850b89e9147202c08ba86e80fb02b2c567928414f2299c0310a7a⟩,
⟨4799,0xd9008c02020fe07b03c81e00ea070836017c0b805802a414c0a004f825812408804381580a8048,24,0x208c39007b60eb717882cec59f8c5c19a24a4c8d591bd1fd23e685dd0bc0256c20f0936890324e249d48f6122d⟩,
⟨4799,0xce8099c46011808083f81f80f607903c01d40e106c02f81700b7054828012408804382000f205602a010407c03c0188080032011,42,0x30b1143113a44f43b785b322dc1f403740acb25084a0c51c8a8f150229fc5250a2014004a5095f83b007740eec260018a00fe0c34185005406280d0492d925d0d4218085bd80b2018e0fdc00f06e6⟩,
⟨4800,0x6c843900fe07e03c81e00e106c02c01520a6050024411008704001e40e407002b015009003e01e00e006e010,24,0x12d01e0c3b5096e11f849b441e02d8232447045dd0a3215281c1c8ba916e0dd02b2c567928414f2299c5340a7a⟩,
⟨4801,0x6df3643a6c07501e40ec074038810407803801b80c4048014,7,0x45801ad07d90d5e290c3458a57⟩,
⟨4802,0x23007903a81c20d806482c01520a0048822010e010,6,0x58e919019800b6095b11ec⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨4801,0xdeb6c841fc0fc07903a819008003c81c80e204802080f807803801b80c4028005,20,0x22de4adc8ad89e90fb203a052192c10d16295c41d126e15281c1c53e0a7915942b389420a7d⟩,
⟨4803,0x3753b4ed9085f81fc0fc04001e40ea07102d80f8076037,6,0x3ab86ef157c27a454a0a01⟩,
⟨4774,0x1baad9083f81f80f807903a819008003c81c80e2059024010407c03c01b80c4032005,23,0x27a4074070506b61f6496186af14861a2c52b883a24dc4a9853e0a790812103453e916122ea4b0405903f7⟩,
⟨4774,0x6c843900fe07e03e01e40f007503201520a6050024411008704001e40e4059024010407c03c01b80c4032010,27,0x25b83c308fc0d3828b452207070dd01f605658acf254c45d496092c00d420fdc059001e081210341fe841312b249b441e0a7a⟩,
⟨4774,0x19d012508c02020f807b03c81d40c105f02dc1520a0049022010e07902c80c4040019,46,0x34e0786147445d44f506e8159e4a105448a8a15022a005250a2014004a98938926d10784b0816f92bf1eac3d507ab86e607fa26f020684130812031c8f6125b24ba3bec35083f70d2a1a3c34907c3003c2dec1c00959⟩,
⟨4799,0x6c841fc0f807903c01d408003c01d80e003e,10,0x51c8a8f0f0845d453a0acf2508299c5538aa9⟩,
⟨4801,0x13389282020f807903a81c20c105f02e014c0a004f825811007803b00e00640310140050022005,35,0x46ac8de8d4c0b88117c4c889f308461d4c058075a22ea2b2c5679284132628e01890a5724d229d09368a8d24e24afc4ec8f561ea83d5c35086950d1e1a4818a07c3⟩,
⟨4803,0xd916a702fc0c804001fc0fa07603081580a804802080f8062011,7,0x25ac3a988fc062449b441d083c⟩,
⟨4804,0x1bd7ce8092833c0c105b828012c08003f81f40ec03e01e00ec06401e,7,0x12f022f899108461d4c3ad1175⟩,
⟨4803,0x36439d012507202020f807903a81b00c105f02dc1520a004b024011008703c01d80e405602a012006e032018808003c019,48,0x15f40614241926900f80fec96212c3235646f45dd0e8b14861e105658acf1eb43d6c5338a740d421a543478692154a49b8553031400a80ff496084c00e320b7c92d925d01642dec00f03f70c043bec3e190aa21f045d49420aa7⟩,
⟨4803,0x6c873a024a0e404041f00f2075030417c0b7054828012c090044021c0f007602c815806e032018808003c019,34,0x4a487820fa02b3c7ad0f5b14722a3c52512c322ea4a1055386950d242aa418a040808040ff496084c00e320b7c92d925d01642dec00f03f70c043bec4ac87c3⟩,
⟨4805,0x6ea758c10107883801a20c906082000ec06102d80f8076020,17,0x75a0f0645bc5650ace226a44ec28e08ca113423004460f9b1f323d687ad88f7⟩,
⟨4806,0xdeb838010007d030816c0a003e01e00ec064020,6,0x22b04230a381d584b4913b⟩,
⟨4801,0x33a024a11804602020f807903a81820be05b82a4140090044021c0f005901b80c4040019,58,0x3c1875712d62b3c7af0acb258c45d49420a7314764b1447b8bc00624295c41e126912c849b420b0a8d24e249d49618906080410201fe92c109800ecc1d8007f0e3247b077d86020d2a1a3c3490b7b12b22aa818a129208360eec0c5005405be496c92e83f70f8602c800f01a2⟩,
⟨4801,0x19d012508c02020f807b03c81d40c105f02dc1520a0048022010e07802c80c4040019,38,0x51a127106bc295c936883a107815a095b0bb2177447002010f54239826f081d06d70dcc4b041dd818a00a80c5016f925b24ba3bec35083f70d1e1f0c5bd80b2003c0e009370aa6⟩,
⟨4798,0x3757b7cd90e9b02020ea070830408203801b80c4028005,7,0x1abc95f06070c4c194c5338f54⟩,
⟨4798,0x6eaf6f9b22d90ea7023010107503841900c105b81640820370188080032005,25,0xa430f0827a41d986ed03141000085805924da20e893492be14ce0fdc34a8692016445d49420f54159e3d5c5658f56⟩,
⟨4798,0x364223008c04041f00f207503841820b7054828012208804381e00b204101b80c4040019,29,0x69e0f0c4afc3b78a81150029fc53a12be15962b3c9610f561ea83d5c35086950d1e1a4800f0959154a49b8553032622dc45d49420aa7⟩,
⟨4803,0xdd5edf3645b21d4e04041e20ea06c03041600a9050024411008704001840ac05402400f8078037,22,0x4f4870614061e0c3b5096e12d225ac52188fc14ae49b441d083c15962b3c5848f5a1eb645b88ba9284⟩,
⟨4805,0x1bd707002000fa071030816c07c03c01d80c8062020,6,0x4bc069812d24b183ab116e⟩,
⟨4807,0xdd5ec8b538101070032018207103081580a804802080dc062020,23,0x147034c84550f02108c4b58757159e3d7856592c50d5e23f0345926d107420f034a868f0d2444ec8ba9284⟩,
⟨4808,0x1bd7dbe6c8b643a6c0e406401d40e8070036019c0a0048822010e08003e81c40c205602a012008203e01e00e006e031010007c02c014,21,0xb9d11180ad444e027f0a38137441708c013e023f005803840d5e290c3458a570d420078865913b⟩,
⟨4809,0xd916b2353616008f038019c08003881840ac05401f008003e016,7,0x14701c308c509b823f045f126d⟩,
⟨4803,0xd90e74049423008083e01ec0f207503801b00c105f02dc1520a0048822010e07803901580a804801b80c4040019,52,0x11c027f84fc88d1118a241c4600acf066423f07af038401822b2c35792c80d1649a49649192096a47045dd0b0f257a4ad89638a67258629d08f6034124b6497435083f70d2a1a3c3490b7b01640078552926e154c432c89d915425082a9c1fe87c3⟩,
⟨4798,0x36439d012508c02020f807b03c81d40c105f02dc1520a0044021c0f005901b80c4040019,27,0x2ec825a856801820d7c35c0a7f25861030201040807fa4af89420aa724ba3bec35083f70d1e1f0c5bd80b2003c0e004ac92c1⟩,
⟨4803,0x6d302fc08003f81f40ec07102d812407c03b01b80c8062005,12,0xaa0280c08100e80d3c1a7054f89eb0f0c1e0c95b875a⟩,
⟨4803,0x1bd6dd4ed334d824a07f03f017c0b8053028013e0960470220100076038816c09203e01e00e006e03201880a0028005,16,0x235646f462c05c408be27cc20f12b322e04b0c3ad0aca159c1a8434587c3⟩,
⟨4807,0x6f5f699a6c12502f81700b0053028013e09604702200fa05b01f00f007603801900a0028005,9,0x11ab18b046f422f85c4084627cc3ab00b0⟩,
⟨4803,0x6eab4d824a08083f81f80f807903a81820be05c029814009f04b023811007803b01c80c005b02480e006e03201880a0028005,20,0x8ac108c3c18757157c4b1c8ba92c30d1629084c98a750d421a5434786920f862aa852b81a2⟩,
⟨4803,0xd90674049423008c04041f00f207503841820be05b82a4140091044021c0f005901b80c4040019,55,0x181c313842312f0195022b09680f0c1e0c4b7117522dc2b2c567928425862cdc4b204c007660ec01dd8903033806281ff83fe0192016441e12c213b23d587ab925d1df61a84301041b07ee1a5434786920f862dec059001e12b20c9838c9275151a49a49369271⟩,
⟨4798,0x19d012508c02020f807b03c81d40c105f02dc1520a0044021c0f005901b80c4040019,44,0x2270445028e025211341370446005e00a612d44600cbe11ee06285dd0b0f17804af495b09641078241820b040c080410201fe92c324da49c493a92be23d83bec35083f70d2a1f0c5bd80b2003c0e004ac92c1⟩,
⟨4774,0xce8092846010107c03d81e40ea06082f816e0a9050024811008702c80c4040019,42,0x34f09780f0225b88ba916e15962b3c9420a34154e23f0544927124da295c41e083a0818100820412c2129625347ab0f541eae26f081d06e6257c0c98960926e154a2a9895306a10d2a1a483e18959⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨4789,0x49411808083c81d40c806082dc10e08003c81c00b205601f00f005c02c010006402e012,30,0x4f50a89144028e8058129415961bf01d8127122ea3d587aa0f5707741b98936928407fa26f041e12b50826102406383f70f8602c800f0959⟩,
⟨4798,0xd9084041f00f2075038418208003c01d80e003e,3,0x4afc7aa0f57⟩,
⟨1456,0xd90e74049410107c03c81d40c806082f816e0a004b023810e07803b01640640310140078032011,31,0x4b105658acf0b603d687ad8a43146829d0544831214ae49b441d083c08040ff495f1284154e3bec35086950d1e1a484ac83140f862a949370aa6⟩,
⟨1456,0x674049411808083e01e40ea064030417c0b7050025811c08702c80dc0620280100064022008,47,0x115821187530eb445d45658acf12c84a107ab0f571206264c1fe83fe033203241890a57107849a49368a8d24e249d42d803b3076001fc4ac92b5061a0c2818a1292083606281fb80b2003c1a4834786950f860d0492d925d⟩,
⟨60,0x67404600f807b03a81820be05e02dc1520a0049021c062019,47,0x28d0544927114ae49b441d083c08043d504de103a0dcc16c09370aa5154c4ad4186830a06280b7c949018a164a2cb45918b2903fa4a981be92bb070000f01a0925b24ba180879f041b07ee1a5434786920f861e90059001e⟩,
⟨893,0x4001e40e406a0340160082037010006402c014,3,0x4a781a203f7⟩,
⟨896,0xd36e74046010007f03e81f00f607903b01cc0e406082f81780b705802a414008804382000f206a02080f8040019,40,0x25484a7473d08fc136e4aa0206841308120df49370a7c14fc4a9c54506e807763cc46a88e351c5a2ec8910924b07ee2dec059001e24e249b49348a32160c4a708df91d7239247546fb8efb⟩,
⟨896,0xce808c02000f807b03ac1820be05e02dc1600a9050021c10007902080f8040019,39,0x29f0545126e0dd020e879884031de64a646a88b2d16520e00925925d07ee00785bd8a5220a2416c837106c24da49a483a0f4020de49448368a32160c4a708df91d7239247546fb8efb⟩,
⟨1456,0x6eaf6f9b24d916a734db9d011804001fc0fa07c03d81e40ec07303901820be05e02dc1520a0044021c10003e01c00c4040019,49,0x69e14ce25e03c08e7a070e0e18272083a252c2b2c1dd84c0080410207988d5116e626dc71a8e2d253a2ec8910924b16f602c800f127124da49a45190b0625382b3c865916e22ea4a8c85b9284237e475c8e491d51bee1a8477d925d⟩,
⟨896,0x674046010007c03d81820be05e02dc1520a0049021c062019,75,0x1d4032712a90c3a2fc8186830a08003bcc1d804c005be20e86a8818a03382c945968b23165207f42d812a3216e29d09359284151249b85538aa4154c0e0094e11bf239246ac8eb11d723aa3d006fb924b24a2496c92e8efb0d423cf820d83f70d2a1a3c34907c30f482cc45bd80b2003c3ab87648f2720a2416c837106c20da41bc83a927124da49a483a003c⟩,
⟨1456,0x1ac712504642020f807903041000790350160070037,10,0x95692ac1514457c94212a5216a42c485b9271⟩,
⟨4758,0xdd4edf3642101070830410007c03c81d80ce058,7,0x25148b08a181594299c7ab0f54⟩,
⟨4764,0x1bd7dbe09283e00eb07002000f2076030816c0b0031,16,0x14ce3b50519069711ee251434b116122761a84836106d24e249b49349074⟩,
⟨4764,0x6ea849423008083e01d60c105e01e40ec05802b00e006e0320188090040014,41,0x51e227225ac8af8987159c25147968f5e14302b28958129c136e4a584f308fc24fe29f895392332496414482d906e20d841bc9388a9a1242280454a0a7b14fe4ae834786950f8649b49349074⟩,
⟨4765,0x74035c17c0b0054829814009f04b0238110087,8,0x1f1a317009611ab237a2ee8010001e⟩,
⟨1456,0xce8092846010107c03ac1820be05e02dc1520a0049021c0f205801b80c4040019,49,0x1fd253a33585190dd11b9e2514796916115964a1094e0a9415342cdc5a392ba09800b7c02d03b307600e781dd8086033c0d101a405b02496496c92e86a108360fdc34a868f0f862dec059001e14a43c9c837106c20de49b49349074⟩,
⟨4764,0xd63892823210107c03c818208003c81a80b0038,9,0x12ad255c2a288af9284254a42d485890b7⟩,
⟨4772,0xdeb6ea76420fe07e02000f207103401780b004f02080f8076038,8,0xf0245bc3ad08d122b62b385650720⟩,
⟨4774,0xdd56a6f3a00fe07e03c81e00ba05702b012208f04382000f206803081600ac04101f00e0062020,29,0x91d11f81f2828c050f22c244ec86592a40ea0193830e88c509ba194c31308be14ce29ec53e0a7e254e2a28936127124da2ce42600b37⟩,
⟨1456,0xce808c01f00f606082f81780b7054828012408703c8160062019,53,0x129822c22b2c94212a6073e13005190b3717742e7c8e0119123981b5c16f81fd077602180cf0344253827447ab0f541eae26f081d06e60b60496c92e86a11e7c106c1fb86950d241f0c3d20b7b016400785290eae1d923c9c837126d24d241d001e0380⟩,
⟨4774,0x20c04001f40e805b01f00f0076032,4,0x8a0107c8b50756⟩,
⟨4780,0xdeb6ea76a00fe07e03ac100079038816c08203e01e00ec070037,17,0x9e614301f58399915d254c1c1c54a0ace1594414482d927124da49a483a06af⟩,
⟨4784,0x6eab34410107c03ac1820bc05c02a414c0a004381e40b204101b80c4040019,62,0x3778757157c2a503998a180e0a2798086888a1608120c1a6117522c24ab035787501980193816f861d0628194c3130b2d14ce4aa07ab0f541eae49b847e09b724fe29ec53e0a7e254e2a28936125b0d420fdc34a868f0d2402c800f0eae1d923c9c828905b20dc49c4936926920e81024209840d⟩,
⟨4789,0x1bd704001fc0fa07603a016c07c03c,6,0x4b407830ed425b88b71175⟩,
⟨4795,0x1babdbf6b1c2020fc07303901c20c104001e40ac05401f00f0070037,13,0xa2c14d023f095a87070dd02b3c7aa0f5725084a0054a0acb⟩,
⟨4798,0x1bd704001fc0fa07902d80f8078037,3,0x4ad43838a94⟩,
⟨4795,0x3757b7ed6384041f80f807903981c80c104001e40b204101f00f006e019,22,0x38289e70e661f305160a681eb62b3c95f09b7253e4aec54a0acb07ee1024209840d22c245b89421280⟩,
⟨4795,0x1babdbf6b1c2020f807903981c80c104001e40b204101f00f006e019,21,0x96c0dde1bb84f387d60e0e29a056789b7253e3d687af0f5625764a002048413081a45848ba9284⟩,
⟨1456,0x67404600f807b030417c0bc05b82a414009204381e4062019,44,0xf0c1a705678a6b1ea83d5c39989e713302a245408a8014fe28805000a7a257645d48b0928425601b984de04130b60497477d8f3e07ee1a5434786920f861e905bd905120b641b883a926d24d241d001e0380⟩,
⟨4784,0x1babdbe6c8b58e10107303901c20c103a815807c037,11,0x1bb44f308fc140624885658a671eac3d50938927f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨4801,0x1b22d646a6c494160070032414c0a004b024411c08804382000fa07502c0158062020,15,0x22f85c508ca0256147847b89690d2c23f049106a1004000784db926d⟩,
⟨4784,0x6eaf6f9b22d646a6f3a024a0fe04041f40ec07303901920c105f02f01740b7054828010e05801b80c4040019,40,0x173e14808c7098715f43cb47af0acb258226dc9580b47166e130054d039e074202b435086950d1e1a485bd926d22760eec1a201fd033c0fdc059041b05be021885b9284003c1f0c92d925d⟩,
⟨4784,0x3757b7cd916b234db9d012508c02020fa07b03b01cc0e406082f81780ba05b82a414008702c00c4040019,53,0x10011b522d2469104831a842cdc11e0bb2173e2b2c8e01191234c46804ea09d113ac3d588e611ca137840e836b86e625600b7c02981fd10740eec043019e01c20d108f011ec2496496c92e8efb0d42106c1fb87c316f602c800f126924dc42dc8621284⟩,
⟨4801,0x3757b7cd90e9b82020e607203841820ba05702b008203801b80c4028005,21,0x9e601604adc35787500c9c187432986261596299c5678f561ea83d5c34a868f0d2445d4942127f⟩,
⟨4803,0xdd588c02020fe07e03e01dc0ec07003241600a904001840b6020,13,0x8f70a383b504b58e7a159e40e4919925622764a104b48acb⟩,
⟨4804,0x1babdbe6c874dc23008083f01f40f807b03b81d80e0064830417c0ba05702b015206102d8104062020,21,0x7560ea025e432706980c3a147032986261322299c79d8f5b258625a456592510d421a5489d9284⟩,
⟨4801,0x6eaf6f9b22d4e69b446010107d03e01ec0ee07603981c80c105f02e815c0ac05481640820370188080032005,37,0x51c0d3211543c084230eae1abc3a8064e0c3a194c313096b14ce2b3c7ad0f5e258820e847e040c080410204db92c107ee1a543478692016449c4936926924d644ec8ba9284⟩,
⟨60,0x33a023007c03d81820be05e02dc1520a0049021c062019,53,0xa1c13cc1e043c187cc12dc23f05658a67159e1030204094d1eac3d507ab89bc20741b9896092b024fe45d48b70a7425082a249370aa715482a982d8038024e249b4934907420de41b4836106e20b641447938ec91d5c00f000f0f3e0d2a1a483e187a4⟩,
⟨896,0x1a9cd36e5d832011807883841600a904702300f20580208080032005,7,0x3e7860e82df1074021806383f7⟩,
⟨1456,0x334411808002f81700b0050022c0b003801b8080032007,7,0x11f41bd837c02a205586090c0c⟩,
⟨1456,0x334419008c040017c0b8058028011605802080dc040019,12,0x172c0b7c0fe8086009600242d8125b08360fdc6060c0d⟩,
⟨4784,0x1bd6dd56ea76f7b4ed9088942f817807c03d81e40f1077832416e0a904001f40f206c02c00f0076038,9,0xe3a1f22391c5670a0e0eb41ca895e0a94⟩,
⟨4801,0x1bd6dd56ea769db21cbb08a444a2110f806402f817808003e01ec0f207883a81d00d006482dc1520a00470230100079035016008203c01c00dc06200a,19,0x1cc03838a01159c27c0769105215944ac010a830d06140b7c52f0c1c1dac3b543508a46⟩,
⟨4801,0xdd569b72ec24a11488943e019008c84001f00f607502dc1520a0047023010c08003c816007803801b80c404000a,42,0x47e089811901a5828d051b117c22284ce8f9b1f323e7847b92c114ce20e89568ca514644a7852192a724dc29ec8440a4914f82a2883507c315f049b493490b7216242d08b490b222be42d489b90b3⟩,
⟨1456,0x1a6dcd109284522250f806402000f807b02f81700b7054828011608604001e40b003c01b80c4040019,12,0x25084b0485b85b024b61a841fb87c3183208986060c0d⟩,
⟨4801,0xdeb6ea73a00e106f82000fa07903701b00b805b01f00f0076032,12,0x1be4130056704450f0210748b791680ed81d5854a0991⟩,
⟨4801,0xdeb6ea74dd9d011806402000f207883a01c20d8064828011608003c81800b604101f00f006e031,37,0xf5f1f223dc48230fd120a42b2896086af0ea0193830e830d0614261c16f8a6314bc26b04d68c1c1dac3b547cf11e023d8486c919925b24ba1a8460c8c16182e30546060c0d⟩,
⟨4804,0x6401c20c9058028012208b,2,0x6070cc0⟩,
⟨4807,0x6eab6f617c07c03c810007d036016c07803b,2,0x95e0756⟩,
⟨4808,0xbf02000fe06e02f016c07c03b,2,0x3c08757⟩,
⟨4809,0xd7b6b1c4600ff07903c41de0ea07403841be0d806482180ac054,11,0x3db07af88ff208c2bd88068fdd20b847988f60f9e⟩,
⟨4801,0x1baace8099c46019008003e01780a9050024810c08003c816408203e01e00dc062019,70,0x7af8f8d1ee033587e890521e582af868012c925904b1c4c88a6314bc1d408ba916e135a3b5876a864e25823e7830e8a67061a0c2818a02df25884ad89540974254e29189370a7b136e23f08441276149229f0545106a24d847808f6121b2466491492586a115f0306460b0c17182a2b7866b925b24ba49b49348aea12b21024209840d⟩,
⟨4810,0x1bd704001f40f205b01f00f0076032,5,0x42308a01d5854a116e⟩,
⟨4811,0x1bd704001fc0f205b01f00f0076037,7,0x115821187830eae1c1c8ba86af⟩,
⟨4812,0x33c0ff07082dc13e08b,2,0x6f90c14⟩,
⟨4813,0x6a734db9760c8038414008b0240104074031,13,0x64e0c3a0c3418502df25881d4041d126b0d42305860b8c15⟩,
⟨4814,0x6401e20e1058028012208b,2,0x6638c0e⟩,
⟨4815,0x1a400458104062011,6,0x327061d061a0c2860b0c15⟩,
⟨4816,0x66883380bc050022c032015,5,0x47e06da0dec6090c0c⟩,
⟨4817,0xce804602000c105e02dc1600a004902180700370100064028011,12,0x15d20eec260018a01020150004814c15bc335c92d925d⟩,
⟨1456,0xce808c02000f807b030417c0bc05b82a414009203c80dc062019,41,0xae9077613000c5019c03fa2e5816f92d1216e4a1096085b00e3248cc79f041b07ee1a5434786920f861e905750c0c181a475c8ec119223b24b408d311d61bee1a8477d8ade0078335c92d925d⟩,
⟨4801,0x33a194804c02000f207403901a80c20580248104070014,5,0x115f0e5c42d46528360⟩,
⟨4818,0x6f5b755b7bda76c8753622508c83e01ec0f207883bc1da0c905b82a410007903081600aa04101e00ec070014,20,0x11300d8c445080f1fa227a4565072a0f944ac08af9169216a42c853e0a7b151449b44908a5e⟩,
⟨896,0xd4e69b72ec19008c03c41c20b0054822c0f20580208080032014,6,0x4815107000fdc6060c0d⟩,
⟨4818,0x6f5b755b4ed90e9b73a194811287c023210007c03d81e40f107082dc1600a904c02000f206a03081600aa04101e00ec070014,18,0x9690ed61da23e78507083a0e544b04490926e14f82a289369269148c3a2c8af90b5⟩,
⟨4819,0x23208003c81a80d006102c015c082038,4,0x126e4aa88af90b5⟩,
⟨4818,0xdeb6eab643a6dce865204cc24a11488943e019008003e01ec0b7054822c10007903501680780310100064028011,50,0x500893c13e02b388290ed215944ac052f0ed61daa3e7841d0ca525a623f0969115f22d242d485903801d161d4053392cf0628496c92e86a108360fdc3e18c172074104c4de126c14f649b853e0a8a148c290c953908820d449b49348c19⟩,
⟨4801,0xdeb6eab643a6dce865204cc24a11488943e019008003e01ec0b7054828011608003c81a80b403c0188080032014,30,0x47e092125a64b04652819e107407f49620b9605be4b4892d925d0d42106c1fb87c31818303481d0413137841a860c926e14f82a289369269⟩,
⟨4818,0xa401a00c20580248118032011,3,0x7280ee031c⟩,
⟨4820,0x6743290190058028011608003c81c80d40610248104032014,23,0x7280fe88f7172c303816f92d2105210188af9107255442d485a0ca506c0496c92e841b07ee30306068413⟩,
⟨4784,0xdeb6eab643a6dce865204cc24a11488943e019008003e01ec0b7054828011608003c81a807c03c0188080032014,47,0x4b204b58ace1da42b2895812c107ee29ec523116f216245a4859115f216a0e002098a5e1daa298c76b0f9e14ce184431592cd24b64974962103a1cf820e896a09bc0f861a849370a7c1514290c953908820d449b49348c19⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨896,0x1baad36e74329026612508a444a1f00c804001f00f605b82a414008604001e407c03c0188080032014,29,0x10b725600e0053386110c564b10966883a25a84a9c9371088149229f0545106a24b6497435087c315f0306456f126d24d240e820989bc⟩,
⟨896,0x674046010007c03d81820be05e02dc1520a004901e4062019,41,0x2df172c02180fe8009033c054485b92840700104c4de06e60b604b408c911a623b047648eb11d71bee48cc77d86a11e7c106c1fb86950d1e1a483e187a415d430306068ade0078335c92d925d⟩,
⟨1456,0x19a208c022c0b004902080dc040019,7,0x68409f81560012038420d83f7⟩,
⟨4784,0x8c022c0b004101b8080032011,6,0xd0813a02ac002404303f7⟩,
⟨4801,0x6eab34424a11804041f00c105b82c01520a0049021810007902c00dc040019,25,0xae61c8e411857402df256020e82d8129c1df60fdc3e18a49211041a860c8ade19ae496c9370a7c151449b49348aea⟩,
⟨4801,0x1baacd1092846010107c030416e0a9050024810c07901b80c4040019,32,0x15cc391c8230ae80c22189851c0f54136e4aa020992c1254e49b88440a4914f82a288350efb0d421a543e1927815f0306456f0cd724b649b49348aea⟩,
⟨4820,0x6eaf6fdb50d9184041c20c104001e4070037,6,0x51686e814d03d587aa0f57⟩,
⟨4821,0xce806442300be05e028011605801c00dc040019,11,0x1300608839e07760d1096811a62356463c8c7125d⟩,
⟨4821,0xce8046017c0bc058028011605802080dc040019,15,0x240ab004b034207f45cb12d505be4ac092d925d08360fdc6060c0d⟩,
⟨4822,0x1babd916b1c2020c104001e40c005602a00f8078037,8,0x257c2b2c5678f561eae26dc47e1284⟩,
⟨4823,0x1b2307803a80e006a,5,0x9ea1440280051b0a3a⟩,
⟨4824,0x6eaf646101075038418207902080e006e031,19,0x2a043c309db0d3828604fc12d70e0e1ba056786fc1eac3d507ab86950d240d488ba9284⟩,
⟨4801,0x33a024a11804041f00c105f02f016e0a9050024810c07901b80c4040019,29,0x385073c0f8420792d824f24b5820684130812256496a90b725084b0435083f70d2a1a3c34907c318322b7866b925b24ba49b49348aea⟩,
⟨4825,0x1baad36e74329024a11804041f00f606082f81780b7054828010c07901b00c4040019,49,0xbb41c5a4ad836c883a03fa0eec1b0019e06884b408df91a6239246408c7918e181c18443130a3825384a9c9371088149229f0545106a24b6497477d86a108360fdc34a87c324f02be060c8ade24da49a47aa041313a226f081d06e6⟩,
⟨4826,0x1bd7cd106701b80bc050022c0fa06102c0104040019,11,0x128c36680090906054461292d007ee304860610b7⟩,
⟨896,0x33a023007c03d81820be05e02dc1520a004901e4062019,42,0xd081550274002404302df0980307062e9191235646a08d292da216e2b2c94212d913a2104c4eb89d61eac26f081d06e625820e003508f3e07ee1f0c3d20aea182430306068ade0078335c92d925d⟩,
⟨4801,0x668838211805e02c014008b02c0104040019,17,0x2df172c02180fe8009033c05449681192234c47648eb125b08360fdc6060c0d⟩,
⟨4825,0x1b21ce809281f00c105f02f01700a004581e00e406a02c00c4040019,26,0x8c88c0e2350184496d0626159628d04e889d61eac3d506fb92c1137840e837312d524ba1a843e190b725082a9c5200c19⟩,
⟨4826,0xce8064023010006082f016e0b0050024810c04101b8080032014,17,0xae9077613000c5019c03fa2e5816f92d108360fdc6060c0d15bc335c92d925d⟩,
⟨4827,0x33a023008003e01ec0c105f02f016e0a90500248062019,70,0x55d09791e7e3b489648acf2590298c52f0ed61daa3e7851a06110c564b1095b12cd107423f020104080818252c4a689bc20741b9896d12d0232446988ec11d923ac37dc91992510d421a5434907c3216e45d49420aa724ec42204ac92d91512290060c926d24d22ba8526126b24dc2a981c00ade19ae496c92e8af800781e9079f0efb⟩,
⟨4828,0xda76c842020f807503841820ba05702b00f0072035010406e031,27,0x1dbc4fe8a0313d24adc3ad07500c9c18743298626159628d05678f561ea83d5c34a868f0d2449ac9370aa622dc45d49420aa7⟩,
⟨4829,0x364210107c03801820b704581e00e406a030816c0820370188080032011,32,0x76606281bd075303c21da84b4896b258c2b2c56786af1eb43d6c3a80a34259e0c501fb86950d1e1a4860c8c1724d649b855310b722dc45d49420aa7⟩,
⟨4829,0x197611804041f00c105b82a414009204301e00b204101b80c4040019,34,0x5730e47208c2ba016f92dd107423f020104080818267496e0efb0d422be060b0c17182a290c53a0a8921102900936926915d4306456f0cd7149849ac9370aa6⟩,
⟨60,0x19d011803e01ec0c105f02f016e0a90500248062019,49,0xae813e018443e60626107423f05658a34080410202060f561ea826f081d06e625ba4b6c96c8a4314e82a248440a40149845b8935928424dc2a9c553038024da49a460c8aea15bc2be001e0efb0d42335c92d925d1e7c1a543e187a4⟩,
⟨896,0x6eab3442300db06a03200f607803981c80c805f02e016e0a9050021c0d005802080c4040019,23,0x4ac851c805914ae20f09348b2924da3544844108c1de42a18823106a25324a8c92d86a107ee00785bd9283⟩,
⟨896,0x1baacd108c02000f907b030417c0bc05b82a414008702080c4040019,24,0x176438d45948f141aa425641c00e8a1d0439ec7430a32232446fc8e48b0623b2475c8ea8df7247e3bec3508b7b⟩,
⟨2822,0xdd569b33a024a08083e41820b7054828010e06002c00c4040019,47,0x27a495b92b322de2b3856510b2216242dc1a2039e096a2ee859286af05be290c345831414f229f44c9901c133226d04dd83fd24b6497435083f70d2a1a3c34907c3155a2dec059001e1eb83d74373103a1eaa295c8351074⟩,
⟨4761,0x1bd6dbf69b32ec24a08c83f81f80f00700240100072030816007c03c0188080032005,23,0x14784b48a9f25682b385650a78211828e451d86af06280fec16f87c30dcc40e883a0a5721ec42d489b90b3⟩,
⟨4786,0x6b1b3a011e048823c10e06101f00dc040019,8,0x4fe13741cf08c009802ce459b82b5⟩,
⟨4788,0x1bd6d63092840a1900b004041fc0fc070028012208e04402000e406102c00c4040012,14,0x49a83320d2c146c44c052011ee223055e8b9f173a4ae035081a2⟩,
⟨2890,0xdeb6dfb58d9d012504642020fe07e03e41ec0f007002f81700b7054828010e08003901840b003e01e00c4040019,46,0x1e83830d5e21143458a3900b20eec260108c1078353c5a510431cf63a1851906ce0b884a6c8df91c92320463895a12b2164a4a6489b90c5216642c41a0925b24ba1a8430107c3003c2dec373103a20e8295c934926d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨4761,0x6a6b3a024a08c03e41c00c105b82c01520a00438160040019,23,0x2ee825a8e7b073c0b7c0fe883c0688021802580e124b6497420d83f70f862dec059001e0dcc40e883a1269⟩,
⟨2822,0x1baad63674049410107c83d81820be05b82a414008702c00c4040019,47,0x10c422f84e4047810743a98ace15941a2c94100731472290c1ab0a8f0d702a045400a7f12da42fc85c116f169442c885890b725322c1852b907424d249b477d86a107ee1a5434786920f8602c800f12831eb83d547ae8f59⟩,
⟨2890,0x1b7cd9084641d408003f81f40e206a01f00f007003701700b0028005,10,0x4f492b3256e1abc1090a4300c442c88b790b1⟩,
⟨4763,0x6c8b58e11904001fc0fa06b03080f8078037,13,0x8fc12d2248838089780ede1e105258a4722de42c48b490b2⟩,
⟨4763,0x1b22d63846410007f03e81c80e206101f00f007003701700b0028005,10,0x4ee12b3256e1abc109129b22de42c88588062⟩,
⟨4788,0x3755b21ce809281e40ea070030416e0b0054828012208703c01c80d401e,5,0xbba096a28f05bd8b25⟩,
⟨4792,0xd4e09282020f9075830417c0b705802a414009f04b024410e048,13,0x11bd17742be873d883a168e41d07938b7b1eaa3d745928b37⟩,
⟨4788,0x3755b21ce8092846011808083e41ec0f206082f816e0b005482801220870390160040019,23,0x295c41d12b4257a4ae0260039e07760d10070925d08360fdc3e18aad01640078373103a1eaa49b853e0b25⟩,
⟨2822,0x1baace8092846010107c83d81820be05b82a414008702c00c4040019,34,0x94d8ace159442dc95a02df0628194c3130a6714f242204db8a7e14fa2a289388b0624b6497435083f70d2a1a3c34907c3016400787ae0f5d1eb21b9881d0f55⟩,
⟨4788,0x1a9a12507e01f20f607002e01600a9053021c0b2019,15,0x40185270f1017742ee073d8b2d1078100820a83fd20e849a43e18959⟩,
⟨4763,0x1b22d6384641fc0fc04001c80e206101f00f007003701700b0028005,6,0x94d8ace159442dc53e9271⟩,
⟨4797,0x7e01f20f6079039c1b40d805f02e016e0b00548248122087,11,0x33505c391c9200c3bcc8e00e381e202d487430b7b⟩,
⟨896,0x37559d011803d81820be05e02dc1520a0049021c062019,50,0x5b50d5119a847248030ef3238038e07880bba1cf620e883a1046257a2ee059282df062825d053388fc254e1008204040c24dc42204db8a7c14fc2a28938926d256825645830f591eaa0e0091f925b24ba3bec3508f3e0f861e9001e0b7b⟩,
⟨2684,0x19a20fc04602000f907b030417c0bc05b82c01520a004380e0040019,14,0x5d90b291c6a354878a0959254646fc8e491d723aa37dc77d8b7b⟩,
⟨2822,0x358e24a0bf04041f20c105f02dc1600a9050027c12c09104382000fe07d03901a80c806002b015009003e,17,0x9db0dde4ae0534128012dc49b853d08f9137026cc93c89b71eb21b9881d0f55⟩,
⟨1209,0xce809281f20f3070030416e0b0054828013a091044021c09001e,9,0xe7b177420e893704b50972147c8370b7b⟩,
⟨4771,0x19d012504041f20f2075030417c0b705802a4140096048822010e01e,9,0xe2d1aa03a085d90bba096a3bec5bd8f55⟩,
⟨1209,0xdebe74049410107c830417c0b705802a414008704001fc0fa05801f00f0040019,51,0x1bb84b589e714d023f4939926e2570416c82892a313e84a0053d04b9090608f05830784098049b41d9839e07420eec16f805303fa280c4910a7f25320d10043004b01c202b492d925d08360fdc3e180b2003c42dc86211751eb21b9881d0f55⟩,
⟨2822,0x9283f00f907b03cc1c00a9053021c0b2019,12,0x107439ec201041524dc39f81fe851f210641b83e18959⟩,
⟨4761,0xdbf6b1c2fc11807802dc10007f03e81840ac05402080f806e0310100064022005,11,0x1e0c4b5896e076623f00c50a6800a80c501fb80b2⟩,
⟨1205,0x6f5f58f9d012508c01f20f607903c01d40e006c030417c0b7054828012408703f81f40e405602a00c4040019,47,0x10d811e045f217a1ad80298381066e03040ce04e4073c2a684ba04b51e204af45a90e86208c2ee059282df253229e891f834124b6497477d86a108360fdc34a868f0d242dec059001e216e431086591750dcc40e81fe87c3⟩,
⟨1205,0x37579d012508c01f80f907b03c01d40e006082f816e0a9050024810e07f02c80c4040019,21,0x9490f041f4025a840808180ff434a86920f8645d49420acb12b249b495a06a11df62c185bd923f⟩,
⟨4761,0x6f5f649ac707903c01cc0e407002e815c0ac04001fc0fa06002080f807803801b80c4028005,17,0x9e701604adc35787500c9c18743298626250029a853d104a136c26604db9175⟩,
⟨4771,0x1b22d63e9b43f017c07c83d81b00a904001fc0fa06102b015009003c,9,0xe7e1cf62a6841d076a12d249b847e1273⟩,
⟨4792,0xdebed4b6460e607202000fe07d03880f807803b01c00dc028005,5,0x9e701604adc3579175⟩,
⟨4797,0x1bd7d9187e01f20f607903c01cc0e406c02e81700ae05602a410007f03e81c80d406102b015009004101f00f00700370188050024005,19,0x2a68788076a12d239ec19a883b042a1d4095c064e0c3a194c3130a68250029e8031116e⟩,
⟨896,0x19d011803d81820be05e02dc1520a0049021c062019,54,0x4a487820fa04af495184020810103094c907520e8416c8288f271d923ab852904b5160c49b495a095909721b98567903a15963d647ae8f551eb829f08ba916e216e4a101c000b216f6007891f834124b6497477d86a11e7c0fdc34a868f0d241f0c3d2003c⟩,
⟨1205,0x1baa0fc06a02000f907b03a81700b705802a4124086,19,0x391c708904920aa38d45218f1514f228f08440a4c151441a89360aad15f049b49348aea⟩,
⟨1209,0x19a211804001f20f606082f81780b705802a41400920430104040019,19,0x41187430e6d1e2640504ac92c1216e4a1025a91bf23ae37dc91f8efb18322b7866b925b⟩,
⟨2684,0xdd484641fc0fc04001c80e206a01f00f0076037,14,0x3b789fd1406277c95b875a22d245bc5670aca216842c885890b7⟩,
⟨2822,0x1baace808c01fc0fc07c83d81e00e005f02f01700b70548280124086040010407c03c01b80c4040019,43,0x2b98723904620aa20e8788040212b24b5453e07500c9c187430886530c4c299c53c926e147829ec4ce908824e62930545106a24d848fc3508aad15f0306460b0c17182a2b7866b925b24ba49b49348aea⟩,
⟨4825,0x69b43f00f907b03cc1d40e005482180b2019,9,0x83a1cf610089370e7e1338147c8418959⟩,
⟨4827,0x7e02f80f907b03c81e00ea07003601740b805702b015209204302000fe07d0300104078031,24,0xeb41dbc3a809fd0c9c27c430e90551534291032986261e2029e851b0a411330293093c89b6136e49b49348aea⟩,
⟨4829,0x3757b7ed91e5d83f00fc07c83d81e00d805c02dc1520a0049021810005602a0120082031,24,0x24dc23f441d07cc15ce27c452207d705be415454d03141e2029a074486a115d4306456f0cd7159645b89421279⟩,
⟨60,0xce808c01ec0c105f02f016e0a90500248062019,49,0x9490f041f4053d12dd25461008204040c25b64b644ac92d522ea45b885b8acf15964a1058306e620743d647ae8f551eb812e49369269182a305c60b0c1915d42b781c0003c0d241a3c34a87c30f4848fc77d86a119ae496c92e8f3e⟩,
⟨896,0xbc02000fe07d03c8160070037,3,0x1cc03838a94⟩,
⟨1209,0x3520f605f02e016e0a60500264110087,8,0x1a862c406a8919d239247048de8b65⟩,
⟨1956,0xf605f02e016e0b00548280132087,11,0x46748e68ba61aa235087168bb209722ca85b28b7b⟩,
⟨2822,0xc802c01520a004c824411c08c,2,0x5cb0bd4⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨4771,0x369db21d6469b44601a808003c81e20ea07083281700b0054829813208c04001f40f20720350160082038,30,0x43e088a039620484c38556220e153c3e7915e22b821683918ce6144427c0823083a1c4c15a05f001fd1c222ee88fc123324d249b87458a94⟩,
⟨4827,0x1b4ed91674046010007883841820be05e02dc1600a9050026412408604001f40f2072035016007c03c01d80e006e020,63,0x304c4c3848306c6022408080b5001223f00ac03a8071a20e895310bf21ca2f808ae915c22b62ec4260072a0e0a38985748a0e20921c30723859325462a5060c8c180f86367c60911bf23ae46988eb02df160c46488ec8df71df630346060ade19ae496c92e908824da49a4575126e24e63a2c57c06af⟩,
⟨4829,0x369da9cd36e74036c1a808003d81d00be05c02dc1600a9053028013208b04001e40b003e01d80e0040011,28,0x120510044827c217e431421c915c22b613003918d5c077627c023e8d51107438986a10e2d17c038445dd125d15f01e906090c0c⟩,
⟨4830,0x46010007e83c41d00e507083201780a4,9,0xf641ef23cac7970e1b20ac41488f0124b⟩,
⟨4827,0x6d3b6459d011804001f80f1070830417c0bc05b82c01520a004c824810c08003c81c80d4068033816007c03c01d80e006e020,6,0x8b08aca0e044b6c53e8af8⟩,
⟨4831,0x6eab6f7ac707c022c10007d03c81c00ce06402c014009203c01d80e0058008,23,0x4b1c30b08fc02000404004816b103407280e49107228645a48af115c0e3e1f0c6cf8c12211041a860c885c⟩,
⟨4827,0x6eab3a023008003e01ca0e106082f81780b705802a41400990490218100070033816007c03c01d80e0058020,52,0x105225140e5116122142b2896f831c13781b9896d92de1b3e304816f8b06232447646fb8c0d181829f45230a0503fa217041d0be01762389877d8e8b14ce290c53c8a8a211049b49348a4c24d82ba8937127320d4306456f0cd724b649745538af8⟩,
⟨4827,0x6eab3a023008003d81820be05e02dc1600a90500264124080038016007c03c01d80e0058020,68,0x102438640e4905620a4441c565115e22c24b7c381031c0dcc267481d12db10b820e85f001fd176238985028a0e2092391c96e8d9f182447608e491d505be2c188c911d9181a303055384b5237e475c6fb923f14fa291893712731d16299c5218a7915144220835126d24d22ba8526126c18322b7866b925b24ba2be03d20efb⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<76 then (if page<38 then (if page<19 then (if page<9 then (if page<4 then (if page<2 then (if page<1 then 0x8000fc946003e007a00ec01d0039007000dc01b0035006800cc0190031006000bc017002d005800ac01500290050009c01300250048008c01100210040007c00f001d0038006c00d00190030005c00b00150028004c00900110020003c007000d0018002c00500090010001c0030004000600080008000 else 0xfc01f403e007b00f401e403c007700ec01d403a007300e401c4038006f00dc01b4036006b00d401a4034006700cc0194032006300c40184030005f00bc017402e005b00b4016402c005700ac015402a005300a40144028004f009c0134026004b25244a1802500490090011c02300450088010c0210041) else (if page<3 then 0x16c02d405a00b3016402c495c00b0256602bc94c8b4a253602b805680ac015602a805480a8014e029805280a401464a2495e929401440284050009f013c027404e009b0134026404c0097012c025404a009301240244048008f011c0234046008b011402240440087010c0214042008301040204040007f else 0x1e803cc07900f101e003bc07700ed01d803ac07500e901d0039c07300e501c8038c07100e101c0037c06f00dd01b8036c06d00d901b0035c06b00d501a8034c06900d101a0033c06700cd0198032c06500c901904aac06380c6018a031006180c20182030036680bf017c02f405e00bb017402e405c00b7)) else (if page<6 then (if page<5 then 0x26604c80988130025e04b8096812c025604a80948128024e04980928124024604880908120023e047808e811c0236046808c8118022e045808a811424fa044c08901110220043c087010d0218042c08501090210041c08301050208040c0810101020003fc07f00fd01f803ec07d00f901f003dc07b00f5 else 0x2e605c80b8817002de05b80b6816c02d605a80b4816802ce05980b2816402c605880b0816002be05780ae815c02b605680ac815802ae05580aa815402a605480a88150029e05380a6814c029605280a48148028e05180a28144028605080a08140027e04f809e813c027604e809c8138026e04d809a8134) else (if page<7 then 0x36406c40d801af035c06b467281ac035606a80d481a8034e06980d281a4034606840d0019f033c06740ce019b033406640cc0197032c06540ca0193032406440c8018f031c06340c6018b031406240c40187251a06180c28184030606080c0818002fe05f80be817c02f605e80bc817802ee05d80ba8174 else (if page<8 then 0x3e207c00f781ee03da07b00f581ea03d207a00f381e603ca07900f181e203c207800ef81de03ba07700ed81da03b207600eb81d603aa07500e981d203a207400e781ce039a07300e581ca039207200e381c6038a07100e181c20cda07040e001bf037c06f40de01bb037406e40dc01b7036c06d40da01b3 else 0x46208c0117822e045a08b0115822a045208a01138226044a089011182220442088010f821e043a087010d821a0432086010b8216042a0850109821204220840107820e041a0830105820a041208201038206040a08101018202040208000ff81fe03fa07f00fd81fa03f207e00fb81f603ea07d00f981f2)))) else (if page<14 then (if page<11 then (if page<10 then 0x4e409c4138026f04dc09b4136026b04d409a0133826604ca0990131826204c2098012f825e04ba097012d825a04b2096012b825604aa0950129825204a20940127824e049a0930125824a049209201238246048a091012182420482090011f823e047a08f011d823a047208e011b8236046a08d01198232 else 0x5640ac415802af055c0ab415602ab05540aa415402a7054c0a9415202a305440a84150029f053c0a7414e029b05340a6414c0297052c0a5414a029305240a44148028f051c0a34146028b05140a241440287050c0a14142028305040a04140027f04fc09f413e027b04f409e413c027704ec09d413a0273) else (if page<12 then 0x5da0bb017582ea05d24b4817402e705cc0b9495802e405c60b8817082e025a20b7c16f02dd05b80b6c16d02d905b04b0816b82d605aa0b5016982d225800b4416802cf059c0b3416602cb05940b2416402c7058c0b1416202c305840b0416002bf057c0af415e02bb05740ae415c02b7056c0ad415a02b3 else (if page<13 then 0x6544a80194832825420c9c193032506480c8c191032106400c7c18f031d06380c6c18d031906300c5c18b0315259e0c50189831206220c40187830e061a0c30185830a06120c201838306060a0c10181830206020c0017f82fe05fa0bf017d82fa05f20be017b82f605ea0bd017982f205e20bc017782ee else 0x6ce0d981b2836406c60d881b08cea06c00d7c1af035d06b80d6c1ad035906b00d5c1ab035525740d501a9835106a00d3c1a7034d06980d2c1a5034925b40d201a38346068a0d101be834306840d041a0033f067c0cf419e033b06740ce419c0337066c0cd419a033306640cc4198032f065c0cb4196032b))) else (if page<16 then (if page<15 then 0x74e0e981d283a407464a441d103a107400e7c1cf039d07380e6c1cd039907300e5c1cb039507280e4c1c9039107200e3c1c7038d07180e2c1c5038907100e1c1c3038507080e0c1c1038106fe0df81be037b06f40de41bc037706ec0dd41ba037306e40dc41b812d006de0db81b6836c06d60da81b48368 else 0x7ce0f981f283e407c60f881f083e007be0f781ee83dc07b60f681ec83d807ae0f581ea83d407a60f481e803cf079c0f3450883cc07960f281e483c8078e0f181e283c407860f081e083c0077e0ef81de83bc07760ee81dc83b8076e0ed81da83b407660ec81d883b0075e0eb81d683ac07560ea81d483a8) else (if page<17 then 0x25504ad096c841a0832106020b8416082a1050209841208221040207840e081a1030205840a08121020203929f080c101420204030804100420003ff07fc0ff41fe03fb07f40fe41fc03f707ec4a6095d83f500780fd01f983f207e20fc01f783ee251e0fb494703ec07d64b0496a85b025640fa81f483e8 else (if page<18 then 0x8b4116422c045708ac115422a045308a41144228044f089c1134226044b089411242240447088c1114222044308841104220043f087c10f421e043b087410e421c0437086c10d421a0433086410c4218042f085c10b4216042b085410a42140427084c1094212042308441084210041f083c107420e041b else 0x936126824c8498092e125824a849407a21a00249849209221240247848e091812282448488090e1218242848409061208240847f08fc11f423e047b08f411e423c047708ec11d423a047308e411c4238046f08dc11b4236046b08d411a4234046708cc1194232046308c41184230045f08bc117422e045b))))) else (if page<28 then (if page<23 then (if page<21 then (if page<20 then 0x9ba137026d84da09b2136026b84d609aa135026984d209a2134026784ce099a133026584ca0cde132426404c7098a131026184c20982130025f84be097a12f025d84ba097012dc25b04b4096612c825884b0095e12b825684ac095612a825484a8094e129825284a40946128825084a0093e127824e849c else 0xa32146028b85160a2a145028985120a221440287850e0a1a1430285850a0a12142028392c60a0c4b1428285040a061408280850009fe13f827e84fc09f613e827c84f809ee13d827a84f409e613c827884f009de13b896d84ed09d813ac27504e909d0139c27304e509c81e3827184e209c2138026f84de) else (if page<22 then 0xaae15582aa85540aa615482a885500a9e15382a6854c0a9615282a485480a8e33d82a305450a88150c2a105410a8014fc29f053d0a7814ec29d05390a7014dc29b05350a6814cc29905310a6014bc297052c0a5614a829485281e7c149c29305250a48148c29112c30a421914290051e0a3a147028d851a else 0xb2e16582ca85940b2616482c885900b1e16382c6858c0b1616282c485880b0e16182c285840b0616082c085800afe15f82be857c0af615e82bc85780aee15d82ba85740ae615c82b885700ade15b82b6856c0ad615a82b485680ace15982b285640ac615882b085600abe15782ae855c0ab615682ac8558)) else (if page<25 then (if page<24 then 0xbae17582ea85d40ba617482e885d00b9e17382e685cc0b9617282e485c80b8e17182e285c40b8617082e086ce0b8016fc2df05bd0b7816ec2dd05b90b7016dc2db05b50b6816cc2d905b10b5e16b82d685ac0b5616a82d485a80b4e16982d285a40b4616882d085a00b3e16782ce859c0b3616682cc8598 else 0xc2e185830a86140c26184830886100c1e1838306860c0c16182830486080c0e181830286040c06180830086000bfe17f82fe85fc0bf617e82fc85f80bee17d82fa85f40be617c82f885f00bde17b82f685ec0bd617a82f485e80bce17982f285e40bc617882f085e00bbe17782ee85dc0bb617682ec85d8) else (if page<26 then 0xcb0195c32b06550ca8194c32906510ca0193c327064d0c98192c32506490c90191c32306440c86190832086400c7e18f831e863c0c7618e831c86380c6e18d831a86340c6618c831886300c5e18b8316862c0c5618a831486280c4e189831286240c46188831086200c3e187830e861c0c36186830c8618 else (if page<27 then 0xd381a6c34d06990d301a5c34b06950d281a4c34906910d201a3c347068d0d061a08346068b0d141a2496686880d0e4b7034312d804d21a0433f867e0cfa19f033d867a0cf219e033b86760cea19d033986720ce219c0337066a19f419a433386660cca198c33106610cc0197c32f065d0cb8196c32d0659 else 0xdb41b6436c06d70dac1b5436a06d30da41b4436806cc0d961b2836486c80d8e1b1836286c40d861b0836086c00d7e1af835e86bc0d761ae835c86b80d6e1ad835a86b40d661ac835886b00d5e4ac435706ad0d581aac35506a90d501a9c35306a50d481a8c54f92a925944a9835106a10d401a7c34f069d)))) else (if page<33 then (if page<30 then (if page<29 then 0xe1c1c34386070b0e141c2438407070e0c1c1438207030e041c0438006ff0dfc4a6837e86fc0df61be894f12a20df21be037b86f60dea1bd037986f20de21bc037786ee0dda4af896b06ec256e29f096586eb0dd41ba496a06e807004ae437392ac0dcc1b9437206e30dc41b8437006df0dbc1b7436e06db else 0xe881d0c3a107410e801cfc39f073d0e781cec39d07390e701cdc39b07350e681ccc3990731255e1cc0397929c255c1cb8396872c254a1cac39507290e501c9c39307250e48329439187220e424a8c390071f25541c7838e92d30e381c6c38d12a40e321c6038b87160e2a1c5038987120e221a14388070f) else (if page<31 then 0xefc1df43be12880ef61de83bc87780eee1dd83ba87740ee61dc83b8877025781dbc3b7076d0ed81dac3b507690ed0270495a87670ecc1d943b207630ec41d843b0075f0ebc1d743ae075b0eb41d643ac07570eac1d543aa075325901d4896387510ea01d3c3a7074d0e981d2c3a507490e901d1c3a30745 else (if page<32 then 0xf801efc3df07bd0f781eec3dd07b90f701edc3db07b50f681ecc3d907b10f601ebc3d707ad0f581eac3d507a90f501e9c3d307a50f461e883d087a00f3e1e783ce879c0f361e683cc87980f2e1e583ca07930f241e443c8078f0f1a1e303c5878a0f121e203c392bf0f0c1e143c207830f041e043c0077f else 0x10001ffc3ff07fd0ff81fec3fd07f90ff01fdc3fb07f50fe81fcc3f907f10fe01fbc3f707ed0fd81fac3f507e90fd01f9c3f307e50fc81f8c3f107e10fc01f7c3ef07dd0fb81f6c3ed07d90fb01f5c3eb07d50fa81f4c3e907d10fa01f3c3e707cd0f981f2c3e507c90f901f1c3e307c50f881f0c3e107c1))) else (if page<35 then (if page<34 then 0x107e20f841e883c107620e841c928b107020dc41b0835106820cc4190831106020bc417082d105820ac41508291050209c41308251048208c41108211040207c40f081d1038206c40d08191030205c40b08151028204c40908111020203c407080d1018202c40508091010201c40308051008200c4010801 else 0x10fe21f843e887c10f621e843c887810ee21d843a887410e621c8438887010de21b8436886c10d621a8434886810ce2198432886410c62188430886010be217842e885c10b6216842c885810ae19ac42b085510a8214c4290851109e2138426884c109621284248848108e21184228844108621084208840) else (if page<36 then 0x117e22f845e88bc117622e845c88b8116e22d845a88b4116622c845888b0115e22b845688ac115622a845488a8114e229845288a41146228845088a0113e227844e889c1136226844c8898112e225844a8894112622484488890111e2238446888c111622284448888110e22184428884110622084408880 else (if page<37 then 0x259223f847e88fc11f623e847c88f811ee23d847a88f411e623c847888f011de23b847688ec11d623a847488e811ce239847288e411c6238847088e011be237846e88dc11b6236846c88d811ae235846a88d411a6234846888d0119e233846688cc1196232846488c8118e231846288c41186230846088c0 else 0x127a24f049d893a127224e049b8936126a24d04998932126224c0497892e125a24b0495892a125224a049389261a3e2494492092312442484490091f123c247448e091b1234246448c0917122c245448a091312242444488090f121c2434486090b121424244840907120c241448209031204240448008ff)))))) else (if page<57 then (if page<47 then (if page<42 then (if page<40 then (if page<39 then 0x12f625e84bc897812ee25d84ba897412e625c84b8897012de25b84b6896c12d625a84b4896812ce25984b2896412c625884b0896012be4a044af095d12b8256c4ad095912b0255c4ab095512a8254c4a9095112a0253c4a7094d1298252c4a509491290251c4a3094512884a584a189421282250049f893e else 0x137626e84dc89b8136e26d84da89b4136626c84d889b0135e26b84d689ac135626a84d489a8134e26984d289a4134626884d089a0133e26784ce899c133626684cc8998132e26584ca8994132626484c88990131e26384c6898c131626284c48988130e26184c28984130626084c0898012fe25f84be897c) else (if page<41 then 0x13f827ec4fd09f913f027dc4fb09f513e827cc4f909f113e027bc4f709ed13d827ac4f509e913d0279c4f309e513c8278c4f109e113c0277c4ef09dd13b8276c4ed09d913b0275c4eb09d513a8274c4e909d113a0273c4e709cd1398272c4e509c91390271c4e309c5138827084e009bf098c26f84de89bc else 0x147428e451c12d7146e28d851a8a34146628c85188a30145e28b85168a2c145628a85148a28144e4ab45130a251448288c5110a211440287c50f0a1d1438286c50d0a191430285c50b0a151428284c5090a10141e28385068a0c141628285048a08140e28185028a04140628085008a0013fe33984ff09fd)) else (if page<44 then (if page<43 then 0x14fe29f853e8a7b14f429e453c0a7614ea29d05398a7214e229c05378a6e14da29b05358a6a14d229a05338a6614ca29905318a6214c2298052f8a5e14ba297052d8a5a14b2296052b8a5614aa29505298a5214a229405278a4d1498292c5250a491490291c5230a44148629085208a40147c28f451e0a3b else 0x157c2af455e0abb15742ae455c0ab7156c2ad455a0ab315642ac45580aaf155c2ab45560aab15542aa45540aa7154c2a945520aa315442a84245800515402a7854e8a9c15362a6854c8a98152e2a5854a8a9415262a485488a90151e2a385468a8c15162a285448a88150e14b45430a8515062a085408a80) else (if page<45 then 0x15f64a7457d0af915f02bdc57b0af515e82bcc5790af115e02bbc5770aed15d82bac57504b515d22ba05738ae615ca2b905718ae215c22b8056f8ade15ba2b7056d8ada15b22b6056b8ad615aa2b505698ad215a22b405678ace159a2b305658aca15922b2056386cf158c2b145620ac315842b045600abf else (if page<46 then 0x16722ce059b8a3f166c2cd459a0b3316642cc45980b2f165c2cb45960b2b16542ca45940b27164c2c945920b23149c29145910b2116402c7c58f0b1d16382c6c58d0b1916302c5c58b0b1509722c4c5890b1116202c3c5870b0d16182c2c5850b0916102c1c5828b0416062c085808b0015fe2bf857e8afc else 0x16e62dc85b88b7016de2db858a07a416da2db05b58b6a16d22da05b38b6616ca2d905b18b6216c22d805af8b5e16ba2d709498b5b16b42d648358d0616b02d5c5ab128a21122d545aa0b5316a42d445a80b4f169c2d345a60b4b16922d205a38b46168a2d105a18b4216822d0059f8b3e167a2cf059d8b3a)))) else (if page<52 then (if page<49 then (if page<48 then 0x17662ec85d88bb0175e2eb85d68bac17562ea85d48ba8174e2e985d28ba417462e885d08ba0173e2e785ce8b9c17362e685cc8b98172e2e585ca8b9417262e485c88b90171e2e385c68b8c17162e285c48b88170e2e185c28b8417062e085c08b8016fe2df85be8b7c16f62de85bc8b7816ee2dd85ba8b74 else 0x17e42fc45f80bef17dc2fb45f60beb17d42fa45f40be717cc2f945f20be317c42f845f00bdf17bc2f745ee0bdb17b42f645ec0bd717ac2f545ea0bd317a42f445e80bcf179c2f345e60bcb17944a405e48bc8178e2f185e28bc417862f085e08bc0177e2ef85de8bbc17762ee85dc8bb8176e2ed85da8bb4) else (if page<50 then 0x185830ac6150c291850309c6130c251848308c6110c211840307c60f0c1d18382c1860d8c1a1832306060b8c16182a4b3060a0c13182430446080c0f259c30389620c0d1818302c6050c091810301c6030c051808300c6010c0118002ffc5ff0bfd091a2ff05fd8bfa17f22fe05fb8bf617ea2fd094a8bf3 else (if page<51 then 0x18d831ac6350c6918d0319c6330c6518c8318c6310c6118c0317c62f0c5d18b8316c62d0c5918b0315c62b0c5518a8314c6290c5118a0313c6270c4d1898312c6250c491890311c6230c451888310c6210c41188030fc61f0c3d187830ec61d0c39187030dc61b0c35186830cc6190c31186030bc6170c2d else 0x195832ac6550ca91950329c6530ca4194632886508ca0193e327864e8c9c1936326864c8c9810a0325c64b0c951928324c6490c911920323c6470c8d1918322c6450c891910321c6430c851908320c6410c81190031fc63f0c7d18f831ec63d0c7918f031dc63b0c7518e831cc6390c7118e031bc6370c6d))) else (if page<54 then (if page<53 then 0x19d633a46740ce719c8338c6710ce119c0337c66f0cdd19b8336c66d0cd919b0335c9428cd619aa33506698cd219a233406679287199c33346660ccb19f633286648cc8198e4a5c6630cc51988330c6610cc1198032fc65f0cbd197832ec65d0cb9197032dc65b0cb5196832cc6590cb1196032bc6570cad else 0x1a6434c46980d2f1a5c34b46960d2b1a5434a46940d271a4c34946920d2319f834886908d201a3c347468e0d1b1a34346468c0d171a2c345468a0d131a2434446880d0f1a1c34346860d0b1a1434246840d071a0a34106810d0119fe19a067f0cfd19f033d467a0cf319e433c46780cef19dc33b46760795) else (if page<55 then 0x1ae235c06b78d6e1ada35b06b58d6a1ad235a06b38d661aca35906b18d621ac235806af8d5e1aba35706ad8d5a1ab235606ab8d561aaa35505420d531aa435446a80d4f1a9c35346a60d4b1a9435246a40d471a8c35146a20d431a8435046a00d3f1a7c34f469e0d3b1a7434e469c0d371a6c34d469a0d33 else (if page<56 then 0x1b6036bc6d70dad1b5836ac6d50da91b50369c67b8da61b4a36906d18da21b4236806cf8d9e1b3a36706cd8d9a1b3236606cb8d961b2a36506c98d921b2236406c78d8e1b1a36306c58d8a1b1236206c38d861b0a36106c18d821b0236006bf8d7e1afa35f06bd8d7a1af235e06bb8d761aea35d06b98d72 else 0x1bdc37b46f60deb1bd437a46f40de71bcc37946f20de31bc437846f00ddf1bbc37746ee0ddb1bb437646ec0dd71bac37546ea0dd31ba437446e80dcf1b9c37346e60dcb1b9437246e40d031b8e33e46e30dc51b88370c6e10dc11b8036fc6df0dbd1b7836ec6dd0db91b7036dc6db0db51b6836cc6d90db1))))) else (if page<66 then (if page<61 then (if page<59 then (if page<58 then 0x1c5a38b07158e2a1c5238a07138e261c4a38907118e221c42388070f8e1e1c3a387070d8e1a1c32386070b8e1625bc385470a0e131c2438447080e0f1c1c38347060e0b1c1438247040e071c0c38147020e031c0438047000dff1bfc37f46fe0dfb1bf437e46fc0df71bec37d46fa0df31be437c46f80def else 0x1cda39b07358e6a1cd239a07338e661cca39907318e621cc2398072f8e5e1cba397072d8e5a1cb2396072b8e561caa39507298e521ca239407278e4e1c9a39307258e4a1c9239207238e461c8a39107218e421c82390071f8e3e1c7a38f071d8e3a1c7238e071b8e361c6a38d07198e321c6238c07178e2e) else (if page<60 then 0x1d563aa87548ea81d4e3a987528ea41d463a887508ea01d3e3a7874e8e9c1d363a6874c8e981d2e3a5874a8e941d263a487488e901d1e3a387468e8c1d163a287448e881d0e3a187428e841d063a087408e801cfe39f873e8e7c1cf639e873c92b61cf039dc73b0e75138639d07398e721ce239c07378e6e else 0x1dd63ba87748ee81dce3b987728ee41dc63b887708ee01dbe3b7876e8edc1db63b6876c8ed81dae3b5876a8ed41da63b487688ed01d9e3b387668ecc1d963b287648ec81d8e3b187628ec41d863b087608ec01d7e3af875e8ebc1d763ae875c8eb81d6e3ad875a8eb41d663ac87588eb01d5e3ab87568eac)) else (if page<63 then (if page<62 then 0x1e503c9c7930f251e483c8c7910f211e403c7c78f0d001e3a3c7078d8f1a1e323c6078b8f161e2a3c507898f121e223c4078786841e1c3c347860f0b1e143c247840f071e0c3c1478206641e063c087808f001dfe3bf877e8efc1df63be877c8ef81dee3bd877a8ef41de63bc87788ef01dde3bb87768eec else 0x1ed03d9c7b30f651ec83d8c7b10f611ec03d7c7af0f5d1eb83d6c7ad0f591eb03d5c7ab0f551ea83d4c7a90f511ea03d3c7a70f4d1e983d2c7a50f491e903d1c7a30f451e883d0c7a10f411e803cfc79e8f3c1e763ce879c8f381e6e3cd879a8f341e663cc87988f301e5e3cb87968fb31e583cac7950f29) else (if page<64 then 0x1f503e9c7d30fa51f483e8c7d10fa11f403e7c7cf0f9d1f383e6c7cd0f991f303e5c7cb0f951f283e4c7c90f911f203e3c7c70f8d1f183e2c7c50f891f103e1c7c30f851f083e0c7c10f811f003dfc7bf0f7d1ef83dec7bd0f791ef03ddc7bb0f751ee83dcc7b90f711ee03dbc7b70f6d1ed83dac7b50f69 else (if page<65 then 0x1fd23fa07f38fe61fca3f907f18fe21fc23f807ef8fde1fba3f707ed8fda1fb23f607eb8fd61faa3f507e98fd21fa23f407e78fce1f9a3f307e58fca1f923f207e38fc61f8a3f107e18fc21f823f007df8fbe1f7a3ef07dd8fba1f723ee07db8fb61f6a3ed07d90fb11f603ebc7d70fad1f583eac7d50fa9 else 0x2050409c81310252048408c81110212040407c80f101d2038406c80d10192030405c80b1015202829dc809901220224040807900e201a4030805900a201240208039006200a40108019002200240007ff8ffe1ffa3ff07fd8ffa1ff23fe07fb8ff61fea3fd07f98ff21fe23fc07f78fee1fda3fb07f58fea)))) else (if page<71 then (if page<68 then (if page<67 then 0x20d0419c833106520c8418c831106120c0417c82f105d20b8416c82d105920b0415c82b105520a8414c829105120a0413c827104d2098412c82510492090411c82310452088410c8211041208040fc81f103d207840ec81d1039207040dc81b1035206840cc8191031206040bc817102d205840ac8151029 else 0x214e429885290a42146428885090a0213e427884e909c2136426884c9098212e425884a9094212642488489090211e4238846908c2116422828f9088210e4218842908421064a9c8411081210041fc83f107d20f841ec83d107920f041dc83b107520e841cc839107120e041bc837106d20d80d488351069) else (if page<69 then 0x21ce439887290e421c6438887090e021be437886e90dc21b6436886c90d821ae435886a90d421a6434886890d0219e433886690cc2196432886490c8218e431886290c42186430886090c0217e42f885e90bc217642e885c90b8216e42d885a90b4216642c885890b0215e42b885690ac215642a885490a8 else (if page<70 then 0x224e44988929124224644888909120223e447888e911c2236446888c9118222e445888a9114222644488889110221e4438886910c221644288849108220e4418882910422064408880910021fe43f887e90fc21f643e887c90f821ee43d887a90f421e643c887890f021de43b887690ec21d643a887490e8 else 0x22ce45988b2916422c645888b0916022be45788ae915c22b645688ac915822ae45588aa915422a645488a89150229e45388a6914c229645288a49148228e45188a29144228645088a09140227e44f889e913c227644e889c9138226e44d889a9134226644c88989130225e44b8896912c225644a88949128))) else (if page<73 then (if page<72 then 0x234e46988d291a4234646888d091a0233e46788ce919c233646688cc9198232e46588ca9194232646488c89190231e46388c6918c231646288c49188230e46188c29184230646088c0918022fe45f88be917c22f645e88bc917822ee45d88ba917422e645c88b8917022de45b88b6916c22d645a88b49168 else 0x23ce47988f291e423c647888f091e023be47788ee91dc23b647688ec91d823ae47588ea91d423a647488e891d0239e47388e691cc239647288e491c8238e47188e291c4238647088e091c0237e46f88de91bc237646e88dc91b8236e46d88da91b4236646c88d891b0235e46b88d691ac235646a88d491a8) else (if page<74 then 0x244e48989129224244648889109220243e487890e921c2436486890c9218242e485890a9214242648489089210241e4838906920c241648289049208240e4818902920424064808900920023fe47f88fe91fc23f647e88fc91f823ee47d88fa91f423e647c88f891f023de47b88f691ec23d647a88f491e8 else (if page<75 then 0x24ce4998932926424c64988930926024be497892e925c24b6496892c925824ae495892a925424a649489289250249e4938926924c249649289249248248e49189229244248649089209240247e48f891e923c247648e891c9238246e48d891a9234246648c89189230245e48b8916922c245648a89149228 else 0x94201a225064a08940127f24fc120093e127b24f449e493c127724ec49d493a127324e449c4938126f24dc49b4936066c24d649a89349268))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank11368) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank11368]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank11368]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank11368]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank11368]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank11368]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank11368]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank11368]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank11368]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank11368]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank11368]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank11368]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank11368]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank11368]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank11368]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank11368]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank11368]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank11368]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank11368]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank11368]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank11368]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank11368]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank11368]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank11368]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank11368]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank11368]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank11368]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank11368]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank11368]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank11368]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank11368]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank11368]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank11368]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank11368]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank11368]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank11368]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank11368]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank11368]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank11368]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank11368]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank11368]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank11368]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank11368]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank11368]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank11368]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank11368]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank11368]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank11368]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank11368]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank11368]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank11368]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank11368]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank11368]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank11368]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank11368]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank11368]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank11368]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank11368]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank11368]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank11368]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank11368]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank11368]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank11368]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank11368]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank11368]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank11368]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank11368]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank11368]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank11368]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank11368]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank11368]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank11368]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank11368]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank11368]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank11368]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank11368]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 30, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank11368]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<4830) : wantedMask i=outRhs i := by
  by_cases hh38 : i<2432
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
    · by_cases hh28 : i<1792
      · by_cases hh23 : i<1472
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
            · have h := outPg1408 ⟨i-1408,by omega⟩
              rw [show 1408+(i-1408)=i by omega] at h
              exact h
        · by_cases hh25 : i<1600
          · by_cases hh24 : i<1536
            · have h := outPg1472 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
            · have h := outPg1536 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
          · by_cases hh26 : i<1664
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
      · by_cases hh33 : i<2112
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
  · by_cases hh57 : i<3648
    · by_cases hh47 : i<3008
      · by_cases hh42 : i<2688
        · by_cases hh40 : i<2560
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
            · have h := outPg2624 ⟨i-2624,by omega⟩
              rw [show 2624+(i-2624)=i by omega] at h
              exact h
        · by_cases hh44 : i<2816
          · by_cases hh43 : i<2752
            · have h := outPg2688 ⟨i-2688,by omega⟩
              rw [show 2688+(i-2688)=i by omega] at h
              exact h
            · have h := outPg2752 ⟨i-2752,by omega⟩
              rw [show 2752+(i-2752)=i by omega] at h
              exact h
          · by_cases hh45 : i<2880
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
      · by_cases hh52 : i<3328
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
            · by_cases hh56 : i<3584
              · have h := outPg3520 ⟨i-3520,by omega⟩
                rw [show 3520+(i-3520)=i by omega] at h
                exact h
              · have h := outPg3584 ⟨i-3584,by omega⟩
                rw [show 3584+(i-3584)=i by omega] at h
                exact h
    · by_cases hh66 : i<4224
      · by_cases hh61 : i<3904
        · by_cases hh59 : i<3776
          · by_cases hh58 : i<3712
            · have h := outPg3648 ⟨i-3648,by omega⟩
              rw [show 3648+(i-3648)=i by omega] at h
              exact h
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
            · by_cases hh65 : i<4160
              · have h := outPg4096 ⟨i-4096,by omega⟩
                rw [show 4096+(i-4096)=i by omega] at h
                exact h
              · have h := outPg4160 ⟨i-4160,by omega⟩
                rw [show 4160+(i-4160)=i by omega] at h
                exact h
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
        · by_cases hh73 : i<4672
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<4741, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank10732) j)) : ∀ i<4830, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  exact U25CarryPilot.exactCore
