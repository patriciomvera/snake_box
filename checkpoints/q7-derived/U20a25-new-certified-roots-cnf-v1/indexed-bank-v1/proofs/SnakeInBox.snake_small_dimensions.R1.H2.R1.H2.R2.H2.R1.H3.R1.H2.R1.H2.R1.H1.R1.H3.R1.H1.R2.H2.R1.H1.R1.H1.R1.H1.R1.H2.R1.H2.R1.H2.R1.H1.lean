import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
    let pair : Nat × Nat := if page<76 then (if page<38 then (if page<19 then (if page<9 then (if page<4 then (if page<2 then (if page<1 then (0x35db7c032404281907032f339177330214300f0a1f1f11010e150f03077501e01c0309201c031120100c03019d0c340c030d03090c090201a708020e020807370a090230e001fc4f20510f0729080332dc01c0160a10010e070301af220705020a020110090403c520070c04031b02a201994020010f040b090332dc01cf02051a01040a080301872d02a52d32a8045c35080418031d07040501c501e0030d0c0c1804030903090c0203cd0818080808040808020425040c030306070236ee043503091806032f8d02b449082f29081014090303bc08111404070d070301af260a0c1a05042d33cf01800608140d2508053793010603d5010603d1010603cd010603c9010603c5010603c02010030436ff1424070508060332dc507f070a10010608090401c4110c0c030d0c070503120b050b0305040309010205020031be018602010183010101e0100807040201f008040341050104b43284380c0228060103ad010503a9010503a038040321050131cc201805057a0414080103c5010503b038040311050101952b3906180d060101c020100f040201c0201c0309050136b84402210705011001d70a0e10080706080101c020100807050231e847300f01050601338c04852010080604070130fa105720600a0e09070f03030c0132c2010204c501020185010236e33c0b091e050233dc0201800a040232ec010334c45a2656040378010408010331e801800604040201c02018070302040700,540) else (0x1e535b1020533b10280240304338d03d831070319010408090271018007071206060201a708020707020f37010c0a0101c020100304019f2127090f0309070133e5040801c8040238010220010333b1040c04080601290f0a3f1b200d021801023001031010020204872f8503ef04033c0c070208010233e5091728030185060333e50642030e7706033c01031c01030c010333d21c030c0d1c01840b04080a0133982c400c04030c3d080203db2fb103a310542018070234af01f807033d045108080204b5328a431d14040f0703260a0905031506040c0807031203050708010601012f853f02fc260918191016050a01061ad20202061ad102023c01022ed903b3086704032f31dd019f41100f03650803202002021c0102300103101002020c0102380103180103080802020404020132d2018060070c054807022d33d901e003071b028301ce12100107074109023192740c2f18192807022d5b2d32d357200937390f20210c0201af143c031e050232860408340417210703318a018040200404318a0180411f18050302fe31c8043e2e060a19110709180c0230dd59304f050408030d02160b02713402082603070208070c0b032eab028b30027e4f090810090414090818040315070204872f8503d61d033c06032d33fb01b7301805042d33fb01b33d080710070304a80f07090705032d34887136082e020208070c04110d0201872d5b2d328b01c818100f0306300f350c03051100,539)) else (if page<3 then (0x328804018303024001023001020801020410020133cd0411076e08100202420a0201852f34bd026401020c3302010301230e0236da0107038c180206039b142904061e060201b35d33d5020a0204260c022c01021d1f03020401061d15025b34882f6a01020c072c09085b33ae1b027c0e0110230204010902180f026e2f8502af01c01b020305080404b531eb1f241c1c04011709036e2f853f01f0019b152b02030513040c0d0236da21040335050401bb14111c040432a55940241b05041803090a0233845020470917091f080332f004af0807090705070230b50395330203040120030902328a5a03030117010207090301db100e01020304020f09010e010133ac095d190302020a0710070b0201b432ab01ff0304020a020c1e020a02032901020b08090b020c0703020401061d1e0334a3020a02066a070304021a02130302040105040218020d17012f30871b028301804e121001460a0201e00b0c080339060201e001100a0438060233d43003040c1406032d01f92fd601b0301c0606780b300b0231b8372020690126070201c027020431c61b213807180818080302ea6018072612060302a301af1237040401c130070718050201f00807030401f009060315050236e605300f0913060201c3041910040360019007080c0431010f0f0a02318a7b085d01180603318a01806001170504349e085c1804020420080532dc01af180f0a10010e080232d05c643e0d050233af01fc0d375b20060401c01b24030337241b0a0e0c0603348601893a031a1c03070301e11b01020c050204b52ebc1c03a90188050335aa08385030050401c01728030332c202e901bd0226050302a72801980f040602a728019f08300523070302eb308503bf6721070603318a01e1020501c021180304318a01e1170106080c050800,666) else (0x1b7091f030414040b0d0818060232f003e7071818110f070201c11e11010e0502338d03ca0f09010e29072409012d33f901df11010e060301af1138030430fc0190084f11050430fc01900858040501c03008070321060101b11ab6020201b31ab502024001022001020801020420020133e5040874182506020c03840802050602151e131f0b013191792618110504318a0180400f082106022d01f931866f1c042c251c090231850185241802021c0401170a0230a102bb01802f1819101b0801318a0180410e08220602318a0180370a1f18011a080133d161163804022d32cf018060170b2d0702318a0180410e082418070102e81f0243061203031509013001cf12120c30060201e0130c032d0502160a08781f28060232d45806620f0f21070202eb33ab0a43330a0509080301c137020407091711040433f93006087801073208090436a05f20010707060332c401e7070308050401f1070106040301c126140304713e03231601041008025729040f05030d070202d001072d02a5318a01cf0821060332d520304f1f01210704019f301118040301e302a42f8502d8019220090117090336de2419040612060333ac303817070d0d070302ff30f9310197380906030a430a290a0702050306070b0204b532ae380505120106080204872f8503ea0c38050336fb0417030436f60c1424040302d2318a2501aa0821060401e535910917040720401f07020b0c0901170304140d012f9002f8041f14240f1a130901318a01801f22162209070201c00f111f0311060101b11ac6020201b31ac510050400,584))) else (if page<6 then (if page<5 then (0x387010702ff40201008060107080002eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f008060141050101c0300807040201c0300e030301c038020401f008060121050131f5150f111509016918090132ac2a56402a15090810090a0201bb25020401c0201807040201c0201e030301c038020401e018060111050130030606150c060101c020100f040201c0201e030301c030020401e0100e01090501042c040802051d070202b1396c0a410203100a040a0101c0201008070306013796020f070504050205090301b2101707110c0202030c0a0230b630024e304f050408100212040d0202ea6c0a4102030407050a0202060d00018701e132f6106c0c0b61080101b3018733bd145324500701018933a31812025a180408490a0136de080c184805012d30b51b01ff0180520e0b0512450b0136da0c0c030336e30305071c4406011b02834e01890910030c080301e0100807040301d709100b04034107011010020218010308040c04090503080802021c01030c0103040440030136e308040321050203a41804031105021b02834e018909100f03023f0a0132b20608380801020c080231b87710390f083c070132d458062208381e35080132a420018040010f0f050c090231ef4041250333060136da0c09032409062d080101f730cf01801031372b070132f003a6410714241824050900,541) else (0x1c0201f030401c030020501e0100f0302040601318a0180053b20011716080201952b013707100f07020a764019120f050a050202080c0010100202180802021e01030e0103060240030136ef100807110806032c32c56801fe060c0186012f01050207220e0120010230100202380103080802023e01030e0103060220030102b201c0030c111f060201807807050905032d33ed0e01ea060105020710120b0130010220200202100102380103180802023e01031e0103060210030132f103f00e300107071308025d33af380180061111180709030601da030318010204030f0a0101c02018030401e0010e0907050d07010c0101082f01802908100106080331e6094e3222220408080201e001170705030a0701380102180102300103101002020801023e01031e01030e020803010401013e0102202002021e0102300103101002020e010238010318010308080202060202012f33fb42027c3008072109021001e0010707090711080236d1010703930107038b402010080601070800,384)) else (if page<7 then (0x34a83501aa11040501c126020601a708062309080705080201c0300f030401c038020501f0080703021c0601318a0180370c14210602318a7b083d20180602192603020408060502eb33b5373f0a050632db01913f030707070504180a01328a183f030707110703318a018060011701021508015001a807120f0f110f10090232f004aa0508070907070232d401853b38040402b301c02018010611070101c0201807030e060101c11e1907140d060131b80180370c1d240602318a01804020180c06022ed802b201803828190603318a0180570901180b07022f33a5353248050331b841401046050401b718082804031e625f1906010519080310570a0f40270a0e050b0a0334a9780a021c172107042d33af01bb25040501c02018030436d60841080705060543380401100306052f12063803020407080301b70a3803044601ed01a6112919060401b70a370106050301d90719040205060201c0201f030401c038020501e01807030401d7091b0403020c0701018a45181e04011307060945181903020401070c0a060b02d2433802021103040705020a0d0101e0011806053306022d31d301b81f09100f3a0701670b036001970809073106056001900f091f19010f0f090202d030e61f1010416010030c090b0101e019040205050707010a290609060516070201c02010030401c00f18090f030607012f8502b301804020240705080130e6018040201014060233b62f0208018e08111f080301b828100f3a0701670804019f28082104042d31fd018e11411e010925410a0501c02010030432ac30507f050202090f0f0a0301cf1210030401c10629010e0504080800,610) else (if page<8 then (0x1e1ab7020340010308021e03010804020202021c0301103002022020020204a2010320100202380103180810030140010308020e03014004020202020c0301083802022020020204a2010320180202300103101002023001031008080301400103200103211ab20204231ab11e02060501400103200402020202040301308a01e0180d6a05034a201f03022e30ce019005035116031c09026a100f03024a3802037a010401853b3f08070109070061480c0305071d1807420f0b032d32d357101069030d0f410a0101e0100807033e060101e01002050180610f0807050301e010090605050201e0100f030401e018020501f0080703023c060132d32603486739060102e931c3113f7828060101e502a4308601a0401c0d131b0425040105090f023d582b38040301af1435030335ed571a111028060302a301c0012f0805033e572b310707060202339f38018a2e0b0421080101c0300807031e0601329702a80402019720060201b1102f03042f050309101709070435ad7e12070920060f08030e724f2906010509080301c02711030401c001060f030204300807051c080a00,418) else (0x2ae01817e03043a03d4020802b101dd021a0201090305090101c020100f040301e00709070803020c080034e10101019d33c602017132c30c01a3040133b40c0201a1040102a531b70202038b018702010180010160010140010130010124010122010133c601801d030110010101fc030909040108010101c020100f060501040101020b020001f00e0141040103211904030c24070103af010503aa010503a7010503a20105039f0105039b0105300c022220300c0222090136a0241a142e05043e5722091f1206040e2807050c2c04252b01290707071f0f0104b5328a052209100f111809022f01cb318a1f1808465c0803318a4f36020831210703318a0180051a300504318a0180053218120603318a0180053b0f110117160901318a0180053b0f2a15070131a237400e1a184314080101952c28120410060232f003d463030536c42b380709070602029034b4322302010306090903040f0d01318a0180053b0f11180c0a0901318a0180053b380c03070801318a770e5c0e0a0f060a0900339a0711032d1015018a0801018001011010020218010308084003012001035919fa02045b19f91e030308023e030120043c0301048220020238082003011e1ab8021e090500,457))))) else (if page<14 then (if page<11 then (if page<10 then (0x20023e030120083803014001021001020420020102a432a302020818020110300202201010030132880a02065d0c06070240010320010304020e0301400802020206080301043c020220200202201c020230010310100202300103100c04030101c020100c0305014001032001031002020d0400018060100c03033e07012d32cf0180610f18060233d1611b0c0402027e6010020d0603018060100c03050301fe01eb060b01020907022d32cf7b083825220703018060100f04040180601c030502b301f0020601807002065101801f030601e0100c03030638070130e3039d2b070a020a0702038c0c35030536eb010603ad010603a8010603a5010603a00106039d01060398300c030918060133af02a0071504403b0908030904140d0101c0201c03030e0601048931e1045c410c06025b651b101405032d358d5b045c0505019f1c41030401c11a21030401c020020501c11f1c03040302fb5e021a020109070201c0201f030401fc0303060402048731e304253741080408090101cf1c02181c050501eb021804140403070402ae01aa1c0218021a02010902060c0d00,416) else (0x101002027e01031e01030e024003010180010320010310043c0301018001032001031001030208020204043803014001021001020220020108180201103002022020020208180202201010030140010320010302040c0301200802020404080301023e0202202002022d31fd019f411e0109670803201e02021010020230010310010302010332ac01c03f0a0710010e020f0a00018060100e01053c070130b71b01fd542c5d0310180902018060100e010906020180600d120404018060100f04040180601e0305018070020601e0100e01050438070136e9010603ab010603a6010603a30106039e01060397300e010918060101c7081107170111070101c0201e01050c060131b2018040201e0a060201c0201e010905022f864503c7041a010306080201c03e020501e01e01050408060101c00f140d030c060230b801c020100906030e080001800101700103101002027c01031c01030c044003010180023e0d0400,357)) else (if page<12 then (0x4001032004020232ce020189371e07061101020c0b0130b6027c043e021d031805144f0117060910012f8602ac7d043c1236070201e007090f032d06022f8504aa02034001032008020232ac0180403f05021a0703018d33170a1707060202010332d401853b38010606020401030e52051b172a170304080a0130a1426101e709311e041c350a0231b8183f050507100e0c4e011707050311100031e601022d31b9018003012f851a02c739081f7a07012f8501bb01af141d05042ed2181b516a018f031d20111018780d012eea1b01bb0196193128070338019711071805073801a807090f1910070502be0809090f1907090f0901770c015001901f090f1913020a0a27500c012eea0198340a01960c0d110303100a2927140f0201e0100f03023c060101e01f020501f00f03020438060134c4500a26262a060132d901ca020a020f09280703060f0901070707021a020c0a020401271a0102d431b870070e332f21080131907f20211f20090107200a01318a1c03110c03090416025c0b0201c0300f03021c060133811076130402019e2f85038a107712060201c0300f0303020a02290a0906023381100183030401c03f020501f00f030204180601328f200183030230a2038907030710041559060a0e0c0131e1010431c320200185040231f9200183030301c0201f03020c06012eef02ea40090180050232810e7b030202a52dfe03a22071050230a302f32f090c0e6e070201c0201f0306050201c0201f05040301c03f020501e01f02051a06190302040807012f31b7027e0402318020170971060210080001800101602002027010400f0400,601) else (if page<13 then (0x32d618061940021d070132d4516e0304038c071801400502039318011030050233ae21060c0264180e231e07120c0034843b040201ca0501018001011b02d10189200402101040030120010310023e03012001031004020202023c03011b03d12903032001031008020202060202040438030132f91b3708213037070132c51b02ce7c1020050b3009012e3380061277050220200202339867020333b54a02033010020232914f37030334ab0104019d3390070920050101ff060a201105024330b70180403f0a071f080140010310021e03011b01db767a0f05043b080240010310041c03012f8502b36120105e060230861b02d8018230180602028a60601f26120602348d0103400103100103019d339709080402020602020404020233f801ee020107040318080136f018110e010915070132ef400202103002022f85048a020330b801c03f0355050320200202200103101010030133c42807122603020517090230b61801a83f0a070106090f0a0132dc7d32180f0a06030180403f0a071106020180403f030f10060240010320020e030103db2f8502af5b045c44070201c00f300302041b07020180403f090b100c110800,438) else (0x3a4010603a10106039c01060399010603950106039018040311050236e313090308093007011206050711032d0701018830b0018037090f080924090136e437020432fc7d03340414060202d73e3802020212070201872d34e248030203300f090336e3010603a5010603a00106039c0106039901060395010603903802050703021c1c04060e080236960a3e050c270a0e080302eb308503f30c2711070510090132ac245c5f081a070107100a024c3303020202020608040c3303020406020c040c0a01318a018708022f21180b0801038c0441060e07060236fc1d020109120309080136e33903140907060101c01b21030401c0201c030306060130c078183f050507100e0c450a0c04019f221f0117070602402817050401170106050a01318a0180370a1f180a070201be1d021c010207070201c0201803040707080210170a17070302140c00368f010135e1010132e30101018001016001014801014401014201012001010801010401010213020003a6010503a30105039e0105039b0105039701050393010518040242201804024209010612060103020c3608010308040c0411330701039803041f0406039807051a02041c0125090103da010403d6040321120500,456)))) else (if page<16 then (if page<15 then (0x81808030130a102d82a281009600c050901400103200103020404030101c03807114f3e06022d31aa02d423180601500803201e02023808020238010318010302060217040036e1010603a20106039f0106039a01060397010603920106038f1806011130060136a136072101190707020180350b350405012108014001883601051c1e060418600b05018040380305019907120f1a0601051c090102eb33f60e01260a090513090101804038030501a907030e2a06060401c03b0301110502018040380704040180403e0305018078020601c0380601050c10070104b23287431d020a04020c0a0a0101a320020501c1021d030432e102c901881e1a031e070336fc010801be0108241d020109120109080101c0201e010504060132d42501b221040360019807120f201807080201c0201803040316070001800101600101080102044002012801012401011e010110010103e01637090401380802014001030402060301308601e01c157205023c0102380802020404020140020203014201b607122906012101150a0001872d0187019e2d5b2fce01af490722730c0103871c09030436e31804031130140700,431) else (0x32d401851a18380a0602081801c003034001032002020232d4254a680a050460019807031529011701060a010a08781f23050201b334c41f201b261f071c09022eef03bb4f2003050601400103200402022f34af05320520041803090202010301c020011701020419080030a201a21001c0012e01910701328a010231e101022d31df02022eef02f04303022eef03902303022eac03ad0204018005012ed702f4407f04012f8501b301c01709220579080133a5200e127105012ed701b3019f22371806022f8501b301c01709220e700801308a01c020180316060231b0180202021c18030c0a6f0b0101e0180703023c060101e0180711040201e01f020501f80703020c3006012ffa1001c0171803100f4609022eea1c01b27c442030012c1a290b0133942807030718472808012f85028b43250b370c02083f030608180e0103903807030e1006012f8503b4790604013288010431db047c030201c0201f030204060131d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f0600201200102080102024002011030020104a82802012d32cf01f8071110202108014040020278010338082003010180010340010308041c030104c001020180010340010308100202040c100301201808170400,472)) else (if page<17 then (0x28e2f32f5306f050230d05201ff0316280807031f2e0b0230f501ff0303090a37232d090234f901032d34ce020334817a20030234810192020334997a020330a202d74d4504032f34b43203031808020235b20509100180050334c6126e0303358f320703035d33e767190601400701338701f80a023c5f060320010308023e030101ff030e130402338701f80d3b5f050320010308043c03010233cf019e0105050233cf060e0401860103023b090101f807030f1e05022d34ee02032f34b43a03032001030801035b34ef02045b34ed01100402020e0202040c3003010a0851271f28060132f9033047201b25070132ac01b0103f03020221080133ae06126f040203b252410302400102082002012d32cf01f80711012f070201f803041107291f07012d01b733c609060c0223410720180302050f02021e02012fa002ba350302050e090e61180b013298710b04012057070201c31c20030e17060101872d31bc03a6483818070210010236960a3e12260a0e1008012ff001e01f03020c01af070233ac019f02022f8503ea400302083802022f85048a02032020020220180803012fe101a95c0c1015331721090231b85a020c101533170804318a018d330f080a060301f631b2018d020826230708032c33fd02402006092001170a0202be2e32cb437a16070701018040350901051306190900,503) else (if page<18 then (0x1e010302020180030120010201fe010908130502040102024002010180601f06030835070110300201338f6007050c0c0402060c290b0101f731b7061e015b25070101fc0309191f21060140010201fc0309182105024020020204010202200201081802014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02040301018040201c030501403e020220200202600103201e02023c01031c0402027c01033c01031c0202030102fe2d31a10239413e07022d01ca31dc610403018040201e0402018931bc206f1005025a31cb040d610e040c08024331dc020431df407d03030180403c0303018060020401c0201c02011b060004b1010101c0201c03040201c0201e030301c03c020401e01c02010181050136dd0106039e0106039b010603920106038f0106038b1c02011130060136dd0106039f0106039a01060396010603920106038f0106038b3c0201091806012cd6067a061a05000180190200,360) else (0x20e020208083003014001020420020102010236d70321011d02011e080135bb0704282a1a3b070802018633ac28083820011a080135af135658040335ab040b03073011132e04260a140d0101c01f20030608060206050c07200a0713080110100201202004030133b301f807030e0829371f033e0b022f02a5328a05161c250418090201b501b633d4053209200117030a0104ac010201c03f14680402038d023f020104180702338d03ca251d0e050301c03f0306081106024001032002021d04003286010231dd01022d31db0180030131a218270306080703060105040203750f01308601e01c030531a24206081006060870090131a23f0306081001050402040a6a0d0159328101a30455030c1420410a0101e01c0303063806010909101a22025031080101e01c03030e050201e01c0309040301e01f020501fc0303060830060101f731b70180240401319c1b0180061e050131b60401830303039d0106039801060394010603900106038d010603883c03030e10060131b7186806120c06011a0109090c0506012f8504ad0202328f01044331b6200183040231f920087b040231d2021c220205170d75090231d9401003033299080873040231d03f050507100a060a680a022eac03e0020302f0704d021c050003af0102202002023c01031c0402023e0201801b0400,495)))))) else (if page<28 then (if page<23 then (if page<21 then (if page<20 then (0x2100202040c0202080830030135ad01930a202205013e022003012d31ab727e0f090731012f01090f290e0234e8437e0a080d060332e102c90188030534ad018001850e0a23060201fe0102071b1d1f07010204020235b2024037031c23070335f7661f1a03031c07014001030208020234e8437e0f040635ab027c040b0a0623080301fe010608221107070204b531aa0e4111050a0908172302050d0201fe01021606230304180901018934a4021c4d2e2a0a12090140010302100202080810030120200202021e020301019d31910180403f0908070301c31c200a0710060235ab601e22072006020f011f0b0032b201023287010217328501800301338201bd062417037f070130b201c01d0a1706047808012fb3029f1e2207170d75080130b201bd062421087007010283111e0f010905096a090130b201bd0624170613070230b201c3242604032f861902b13f0a0710040b090330b201c31d28050a06022f8601a101e80a0710040b0901690b012f02bb432eac02eb018006022f02bb2eef02eb255b42070101e01e01050438060101e01f020501fe0105040830060102e9019e2ee903bf070e322307190a0101c03e01050418060101c03e01050c050201c03f020501fe010504081006012eef03b3372020031e07000180010133af01fc0d375b050333af01fc0c0f384c06031c0440030120010304023e030134af01ff1216040220010304083803012001030410301d0400,536) else (0x1807f020601e01f030204083007012d32e90180601f030e07032d01f92fd6026a740c061633111f0903050710020180601f0307080607020180601f0c080429070135901d019b030204080f21090133e701f00f0908303001091503061a1e0e0131aa0e4e0405181a05031d0a0235ec10102638051c070131b2018d020826061d031b090132ac018047083505032f02a532860405161c2508030180403f030204060232ac01c7083003020202180901018040013e04040180411e20050506025801f82f850285720e0a06012f17090c0302bf338b21101109050917350401170d0135f760031c060b12020109120b01019d2f3286040503173b07060a0235f760030c10061d02010901110c0130e701a52024291320401f09080f110d020180403f030e050235aa01082d34e93f0818217f070430a1028b01c03f0404018040033c0905032d34e93f08380180060535b03b450a30050534b07d0207359815019b030601c31c20030501c7041c18030606030180403f05040401807f020601c03f0302040503028a6060450308060210043d15130e340205090332ac0180403f09050432e15201ff050c313942080535aa08380180040633b301ff2120013610070701c10e30050401071008010180403f0504090f0701019d31910180403f0504070303da2fa002b00a3503020507070907071210181a0201030c0c160130851c02d85b5718060201c10e300504010e070235ad7c071226030707070902028b01c03f030f0609070132ac0180403f0908090708011801b70a0620030608070306200c002ed70390019c030101800101328108087204011e0240030101b502d231d008100824050a0403060d353f0f0120010302043c030101f8318a5030053b39070120010302083803012010301f0400,657)) else (if page<22 then (0x36de0d0703040394090c03180425070134e04d0190030536e3010603a4010603a00106039d0106039901060395010603900804032120060136d703090804031019180901028f2d328b01e0100f030617350c03090d0102cd3e050309270a0e080234a908067211050501c00130070705060101c030080703022407000180010131e40718050c2d4007010180010320023e0301018001032001032f8501cd01ff140a04060202023c030101800103200802020206020204043803010180010320100202020e0202040c0202080830030132860104329c020457040231f81c010307111009460902404002022f8503ea020332880c2f0303328018081708090126080320202003010180010340021e0301018001034004020202021c03010180010340081803012fa002ba350302050e090e610a020180010340100202020e0202040c0202080810030130b858681709180f0a262009080f210e0032fb02af0302040a020c171907291f0d031b01eb0180600f10063b08012d31ab0190600f0306083030031c090d025f30700504030180601f030204380701018732f304180a08027c08020180601f03020c06020180601f030605030180601f05040830200800,448) else (0x338110091763050333c6010532a96e0c030301c0300f0302042807000180010103f05002013c1a9802023c1a970202100102080102024002012020020140400202780103380810030104b401020180010340010308040c0301041ad00202041acf0202400102100102300802020208020143329235018d04023b1a9602043d1a95043c040230100202300e02023808020238010308060202019d329b7c0e0302060101c030080601270600432ce70180030136e1050901180623070136e1010603a20106039e0106039b010603970106038f0806012120060133c4070e5408110601018040380601050c07012f048530a03835542f070401c0032d0807032607000180010150010135af7c1546040108010204400201202002011801011401010e0101400102380102040802013c0102380802020404020140020225040037040c04080703020c64240b00,331))) else (if page<25 then (if page<24 then (0x1af14240a080502400103100206030140010310040429040033c4010232d40102019d01032d32a902023293010201b430a302f5022c05023383311203027132a3020433b40c02040180050133bb010332cf40020332ff1020030231ac01c03f03021c0f690801018101d0140d200f21070231c401c32d030531ab01cf082111050532ec030c0c092004080a1e600b0131c401b70c240a30060231c401f1070c1c050330d002c4210717050433942001070c04071108033288380401050203190c015f0b0133c60103339801030390133d03021d2043030102d3329010043d050302d33290102021093f070101f0080703023c06015a33a026182f1029070101f0080721040201f00f020501f80703021c200601140d02151810124619090130a202ca3f05050710010302040f4c130e0133ab070977040231e6436e030233c6160c4c040233c63d31030234c43822262612060132cf30100183040230a102e307182d0b03600802339701046f32aa20590605014531fa0204328d01052f31e030100185050231e643020332d201042f32a5047c04022f3290102065050230d601f0080406021c5c080232ff10463f04023291186814040232ff0105713290020532d1301001830403339801047132a97a0204280600,470) else (0x1f00f020401fc030918200501019d32900401830e050134ab0104019d339002080b050133842b06070705115d0a09013592051a40050501349001026f33a302020187338d02027131e601bd0302713296018d03027131e0301001830502019d2e2ed803ad700502338f0818630402318001c03f0505170f5112090234b20103019d339702033381010332910180060c04023285018008022c0500018001012f34bd026b10050234dd018202032f34bd02730403080840030110010308023e03015b34b3771004030233d5020a027a060433d706710f01033d070110010308043c03015b32d101f80712060731080110010308200202021e0202041c20030140010208100201018834a7126a07071a17090f0a01018834a5146a07070c250a090202010201f80102043011010e080101803d122907050907010838020233fd010333eb4002033010020233fb37020334ab0104019d3390020433de4f07090402300808030104b52ebb03cb04056306025b31bc020d5b0230e001ef083018380671130520110e0236d70106038d01065001a807123005035001af1206200a060301852f34bd022d370741080436a03707142d01070708014330e570503807051b14241206290d00,455)) else (if page<26 then (0x3e021003010c010140010302080803013e0102301002020e022f03003390010232d301024332d102024332cf0180030132bf0e28200a18060232d8300107070907050d590a0101f00e010938050101f00e0121040201f00f020401fe01091820050134ab040f030132be02081c610c0601338a010432c901044532c7087804023397022051040201c03e010504082e070033d401010180010131bc3e02246e050132b05e02010c044003013e010132c2140202100103040838030101f0030c03061823070110010304200202081820030131fb018013030101891ac60202018b1ac50202400102300102041002012e33d301840602066a030308082e0f0d010e01012f97640a01b60a460a660a090a012c1ad802052c1ad70e023e05023c0102301002022c1ad802052c1ad73e020e05020c0402015b01b531c43801800a2e080a0224030f3e0e0201f0030c031f0619030801022d02002fb30390018f030133ab040f0182040132d001022d32a5020245328f018003010309030c0920020a0222025e0c0101f00c030938050101f00c0321202c0600,406) else (if page<27 then (0x2060202040438030110200202021e0202041c0202081820030101ea01807f0603081f0701404002023398370203103010030101800103400103018701e332bb0e161a020e0801018001034004020202020c03012f33a7019602640102030902330b0231f201d42801020c0c24050b0a0101e32d31bb647c1f0938200f110f080e0a0f0133fb0104019d32e0020433c6373003032f01f72fe601af4115430707090a010180010340080803012d34a0090e0920070c02340608290a0e0202eb019c32af080655070702018834a21709204838090106310b003299170d6304012d2d2e31d902d10e340e28510a0101f00f0302043806015b01872f31f5080187043c29071206310d015b33b301866a070806042f33b301866a090501031e090201f00f03021c0502019101020b0109060301f00f020501f106080306050301f00f05030401ff0302041820060101f00f062204022c5b2d5b2d30d14c061801e710080920182f11171913011b01db762b4f0f030621170a0101811e213f040201ff060a030401ff05040718081107012f86028a019f08191f2009080230e201a404183f0504018041023c0404048931e1045c20030607020180403f03020408070132e15201ff21200136103a09022d33ab0801f0010608210f0a07300c00018001010e024003013c0101100103020838030110010302200202081820030101f00c03211d050133ac018011030130102f0300,529) else (0x32f91b1e0a071063070101c0380601051c060231b601c3390212050301c0380711040301c03e020601f80601050c050301c80f2c060107070310600a0131b601c03828015f060131b601cf290625050230cf02b32c030401cf290724040233842b060e0505032a07070703021107020f331707065d060101b12a070e03100e52080101c0380601052b060201b718290601210f07022e213e0801b603070215190604020201090107080805090151180171329b4b35040101f806011130050101f8060121040201f807020401fe011110200501010d180613050401070a1004520d02070f0227030204010707220b030a3503020505121908030a350307170b0e470a0901712fb203957c040201b430a302f520601c04360800018001014201014001010a010101a5010240010204080201060101404002027801033808020204010201c1370721200104070103d3010302e7010402e2010402de010402d7010402d378040333050002f7010402f2010402ee010402eb010402e7010402e304030181040103ad041d03040232e129255e019e0c0234021c010207040433100536d703041e0405038c0309191d0201090801452d99067a063206000180010110023e03011004020202023c0301100838310400,466))))) else (if page<33 then (if page<30 then (if page<29 then (0x2200202041c02021010600301048731ef400e04020c0c2c05070705040d5c0a010711101705050710010d0c4f0c0101b72d33e810560503060240030108010302103003012d01b431f70187086919062a09013484018e0140161a050a12090201f80711010f210601080103022002021010020201ff050c070a050201f80711100120060101e2349e36110b1f060134ad018001850e2a05022d33a50601f8010608131d090233d801857a0809050401990707080210060301885b32cf018078180e0217090234ad01807e1514050335ad01930a0a1605023485018006731e0c14070201ff0809110e080a070103db31d0060c0d410d540802400103083802025b2d31d902c9177404082b09023e0208030134e8437e06040501fe0105090a29060201fe010e0a0920060235aa2020500a0c1d07080136d70102041e1d060301895b33c6404107190a021602050c0104010201fe01020c0a2903070235901b027c0e01072c080436d701061e1d020104080140010208010278060203012d2e2d34a22020410741090235ad027c071130060201f8010204212006020188348818404107111017090a0201805f100c04032d5934d202116b0708161a030201030137100004b1010133b601023388010232cb01024332c902024332c701800301019d329b077904017132c30408780501338a010433b404080276050101b430bd02ca3b030271070101c0380601050c70360800,530) else (0x33ac01043381067a060401019d329b08016c02053a08000180010171329b0e2f4005013c010135aa08385632050108100202020e30030108200202021e200301404002023808020101800206030104390200018834bb031c11080710061307073a0d0135af7c07030e050201f80703020c30060132fe20044d07142d07015b32d101f807050c070722090130d002b1183907410721080201f80703021c050201f807061b040230fd02b11809063141070f0903028f30fd01d27709063141070906120c0201f80705030401ff03020c040301ff060b030302b1184041070f060433ab018e6a070703050210090201f807050d040332fa01f807080a050301d201ff050c010f060201ff030e030d20060101f807050c111f060101f807030e131d060101f807140418050201990707080111060301f807140d0f1106015b2d33e0450183030507032d33ab01ff0302033007022d595b30bd018801a80e01070917120807030d0d0c0304070812170301b533a97c0183040501fb04111004030199070f02020e0603018834a7126a07070e0c17090201ff0503091105030199070f0207090116080201ff1404180809060101a001fa0206010302080404080414080e0133cb040e094e130606021125040c012d018834a3027c0708090a06090e03030338100003af01023808020206020180030140010308047c030102a311030d2001070772090140010308100202040c700301029c07050c30010707056d0a01400103082060370400,553)) else (if page<31 then (0x34ad018001880b0d20060101fe0111150219060101fe01020f130c113e0800019c309201c03e010182060101800101308601c736144e050104023e0301380101020e3003015b31d902c91771030c2d080132df02ce0183030e2b06011010200301404002023c040201018001034002023d04002f33ff0184067203030e080201fc030306083006012d5b5b2d31ab01f0010e070203152030071825110101fc03030618050201fc0309030401ff0306081020060101fc01020918011f070134af018001910f0719060101fc03090310050301fc0318041411060136d701020702191d023c0900348301012f850102432eac049003010180010132cf301076040133920271030132ff10086e040132ff102003022eef02ea40105605017132c650030131b001d9070907030c03074c0a017c0402027e010302024003013001012f02bb2eef02eb018025060104010302202003013c01023e0204030101fe0102071820060201fe011110031d030701040202012f33ff018406720311111f013b0b00338901022d338702022d338501800301019d329002080b1161070101807c020141050132c62031030101807c03030301807e020401fc020121040201807f06081320060135af027a0212060a0219070a013383010431e62b0180063a0500,479) else (if page<32 then (0x19d329102022f2ff4038b018004012eac038b057b040101c03f020601df200302040870070131fb146c0301030306082b0306070301c03f030204180602030306082b030717080201c03f030e040302a4070f1019070a0703030603052b09060401c03f05030501ff030204040402a4161019070208070306051c170a0710070201fd16290502110960080133cb080202030306082b031e070802018a019a161019070a1502590a0130f301f9261907050501991629050202180f510901019c2f8502cb30140c0718034e0a015d01c0110529090810164a0a0131ad01d009010707030618090232ec490e1011050231d20201be02201f070a08023f03020408040c040b0306480c0130a202d30803061801030b0a470b0101ff030204083006013291552b030101ff03020418050201ff03020c040301ff0306030401ff05040810204007000180010132e15201f80711031c12780901019d31d8112b060e0511080204872eea03c50e0402338b010510060920220c0602048732af080654050102043c030103f001020404380301040c02020808300301048732af09052111220701028d173085028b33210601041c020208180202101020030140400202023e023f0400592dd90180030134a3060602066a080206320a0101fe0105040830060134ad019d02401f15060201fe01090b2d050101fe01050418050201fe010c15040201fe01050c040301fe0109030401ff05040810203e0700,538) else (0x8080202180103080103040404030101d127020301e0100804030501200103100103080202450400070708120f1907051d430a012d32cf0180600b0c05060802018060100c030306070101d709100108050301d70a0f08010605070101e01008070302440700038a0180020140027e03014004020202027c030140080202020678030140100202020e0202040c0202080870030140200202021e0202041c02020818020210106003010e01cf2101050405050401460b012d018834a5047740060135b2185f04040202023c0301020602020404380301020e0202040c0202080802022d33a901ff03020330070135af7c070e040235af7c0c092a050101ff03050c24050135ab027b200402021e0202041c020208180202101020030135af7c0d1704020389030b0602040a070201fc0311030401ff040d07091b060101fc030c0c0a1a06012f2d32fc0185730711070301f807050c04032f33ab01f8070a05021017090134ad01800184010b100716080101ff03150c14050135af018912140c050101f708061b070806010b030c040b081810123f0403410d00048a0101338301022d33810180400400,426)))) else (if page<35 then (if page<34 then (0x10040202020204030130891b5101f94050200503490a0033d2010233a701022f33a5018003012e32f306122a6f06012e32f3063c1e510601050304030e1f030e40090132f91b213f040232f91b32030332f91b2f032e05020e22351b30050101f0080703040602060103021c070107050508060524400802070309050304291828180a0101e0180703020c060131fe01e0030d50012610090901018a308d02d0072a10050a0306013b0c0233fc054039040301e0100f0302044807000180010110010208010202200201200102080102021002016020020270010310100202100802027e0208030101800103200103100404030110100202100e020218010308080202180103080103020602030101e010080601470600018060100e0105044608000180010110010208010204200201200102080102041002016020020270010310100202100802027c01031c01030c0408030101800206030110100202100c0202180804450400,360) else (0x1e0100c0309050301e0100f030501e01c020601f00c03030638060201e7090c03041c21070202af0c0a0c03091f1940090101e0100f09393f06010f0c031d100f05053b0901181b03d12e040101f00c03091805011802ec019a14040101e01c0303060806012d33ba100183040233fa010433cd027e024c050001800101181b02d1018d2205012001012001020401020210020160200403010180700c03040160200202700103101002020c020203010180700e030201807c02014b050001f00c03030201f00e020301fc020101814a0500018001012f34bd02730403080820030110010308021e030110010308041c030101f708060a040201f807030f06180601308a01d92c1a2005021010020231d101fb0735095706032f34b4320303180802022eea1c01b27c73222c0208025b34d01f0110050130861b02b357090107071805340f0c0120010308020e030101e2349e361c0d05013585060199030320010308040c03010818020232b601f00f0504012607031b03d11903031010020210010308080803012001031002060301200404490400,406)) else (if page<36 then (0x33cf01022d33cd0180030101e0100e01050478070101e0100e01053c060201e0100e0109050301e0100f030501e01e020601f00e01050438060201ed0a080504350340080102b5010a01b20d0f17180703020d090201f00e0105410239070101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e030120010310010304087803012001031001030440020208384003012e52020201ad4f032e04010c042003011001030408180301600103101002021c0410030120010304020e030120010304080803012d31cd01e010143c1d200802600103041c020210100202700103100103040c040301200103100202020180600304180a0701024d0a00181b02d101ae040133fa010233d101022d33cf018003012d31cf01e0100c06060301e0100c03030678070101e00b060b0309294f08012d31cf01db150c061d1c080231fa0201de100216270c0802120f0c032d0304084509012d31cf4001a01c0606181c440a0101e0100c03033e060231fa0201de10021606030201de10020d0938404c0900,409) else (if page<37 then (0x2f319702b10d010205020702070f43300e0201e134e40f03025b34ef02035b34ed020331d902e015027a0503358f3902035d33e70180030434c44d330604025407000180010130b71b02d12e5b050230b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133f83e2f0302602002021001031b03d109101005010180010320020e0301181b03d11d0402018001032004020202020c030101800103200802020206020204040851040001f00f03020418060130f0018048180718030e08010180601f0302040850080003af0102101002021e01030e020180030120010310047c0301200103100103020878030120010310010302404003010e022003011001030208180301600103101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f040004b1010133f801804e0300,338) else (0x6022003011c01d201f906051d06011c0101080103021010030134ad01807e06010b0d070201f8071101060a06011801021e020803010401011e0102338701f80a023c570603180802020602570300349c01022d33f302022d33f101800301018933e1731d040101e233eb69030201e233e638030301e2348618361c050101e333cf0180060814060101f806011110050132f37c150a0b05010235c80632420c04070135b20e573207010356080035cd0186020101800101080102042002011e01011010020135aa0838560a0c06011801021c04080301060101018219d60209018219d52002085806021e09021c01021808020204010233c80187020d0f0304070102550200349e01022d33f502022d33f301800301180708042907030e34090118070804111f030f3309012d33e808612405017804030b0103120701039c0105039801050394010503910105038d01050388040311100501359c01022d34f102023481019d02023499018502022f33ce180801830502349e01042f33f302042f33f1027e02540600,393))))))) else (if page<57 then (if page<47 then (if page<42 then (if page<40 then (if page<39 then (0x32e102c9087f061806011257130d17050135af7c06030301fc03030e10050135af7c150f5c05002d34ee02012f8503f00201018001012f33f1027904012eef039060030130a302da40084e05012f33ce20403e05017c04020202022003011801011c01021e020403011e01021c04020202025b0300022d5a34c704022d349d02022d349b02022d34990180030135ee5639030101d001fc020401807c0201210501358f201903012f35831e62110d0601022d3589187405022f35831e621205022e35a2670d0c05012f349502042f3493067a040234f0066713065a06000180010108021e03010804020202021c030108100202020e0202040c1003016020020234817a02032f34b40204308a01e0180d1a0503081808030101800103200206030101800103200402020202045904002d2ec5018003012f8602b277103905012e2360030201f807030e040233d701800806571f020802100a012d5b34a02020410403030f0f0b012f2ec1047c04050135ec1c3c030435ec2335023705022e2360030335ec5802290e025807000180570200,401) else (0x34c001022d349702022d349502025b33e902025b33e70202338f01025b30fc02eb030234af01035d33d4130180040101e01f030204087007015b33ed01030d69060101e01f03020438060201e01f0206030105080b03020c080301e01f0306040401e01f05030501ff030204083006021404060b070809184009010191019c0c130903080c051f3d0b0101e01f06030835060201e01f03060833060301e00f1009010832023b090134c201035d33e74d33040101e01f0903082d0f31080101a91f060b141c03112c090146019a1f07020902131a05112a0c01030905030403261808021b6b1801ce12070302130326070c0305050731061128070134c20103090a5a2604011b6b01e01f05043813131a0a0130fc02d30e0a6818060134c201035d33e76d030234c45a1313040132eb0e3249040301ff0302040810060134c45a1b0b040135a90f0829490602060a090134e806045a1c0402046009000180010102041c0301040418030102100202040c0202080810030160200202021e025f040001fe010504081006010201fd050705020529023e025e0c000180010104021e030104080202020618030104100202020e0202080810030160200202041c0403011c03eb0202018001032002025d0400,464)) else (if page<41 then (0x601016f19e802077119e7086806020e07020c010208080202040402010201015b32b301f0153b37100301650a005935c1020134e801021734c102022d34bf02022d34bd018003012d34b640310a0e0601029230bc02c7053b16230c080103860d01020b0501339e427d06040135e601022d35bd02022d35bb02023384018502022f34bd02042f34bb027e04022f34b0084043050231d90180120302028f348502032f34b90140310e060303a6010403a20104039f0104039b010403970104039301042f34b9780304080402720804026408000386010202ea0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c02020808700301023e0202043c020208380202103040030120031f0204063207012a01b607090f05061f090f260b012d2d338401f80712302412200a0102021c0301020602020404180301020e0202040c020208010303ac30aa01ba0711060d130708100b01048931e1043d0403028e33ac04402d150a6108001c03ea600300,386) else (0x34e101042f34df02042f34dd020434b3067a03025d34b701202039060234b30678030334b108012057050334a9080672040434b10801710602066a08000180010108020e03010804020202020c030101b533800204020216050f020a020c07060209160913012d35aa02032f34bd026b04030808080301100206030110040202020204030101e433d70b521a0f0602038c070107016906006f2ee50202592ee30180680400018735bc020101b733d4018c03010180010106021003010c01015b33d90180030234a9080672080906012d31ab01f00f090731311009020801020e020803010401010e01020808020206026703005935bb02012d01b634e103015e01f632eb030101e333d4018d030134e601022d34bf02022d34bd02022d34bb018003015b34b207012063060134ab0e6f060f05015b2d32ab01ff101117094704070b0101e433e25229040203ac31d90e720e05022f35aa020434b971040b040234a9080672060206046609000180010132aa2001c01c030a130318090108010245339501fc06021c2040070902041002010e0101048931c5080854080c07012d31ab01f00f0a0631331009020801020c0408650400,437))) else (if page<44 then (if page<43 then (0x2730200018735b10201018735af020101e134d50201358d01022d358b02022d35890180030102983f0402142404081e09012f358301800302358501042f3583067a04022d34ba40310402338101fc0608064f210406720a000180010102020c0301020602020404020235b07a06020871060034e301022d34e102022d34df02025b34b302025b34b1018003015b34b9014039050132eb0e12204908060101b732eb404906027007000180010102040c0301040408030101e32d33ba02402e0602020e026f04000180010104020e030104080202020608030101e32d31ff01bb41030a220802040c0403011002026d04003481010133d30101019d32e6020132d001012f34b0018803010180010133d010205e04017132a30241040132ff10083e040133e320020133dc0c1b030110010108010104b431f014070401040101026b02005935b702012d34e702022d34e502022d34e30180030134aa070801403f060134ab0e720e040134ab0e72030334b10107018934af0801403106080801358a067a066a0500,391) else (0x35ab0104453593027e027c06000384010202ec010202cf010202020180030102206003010240400301018119d60205018319d504027c0406017c01030202027b040001fc020121600501181b02ff52040101fc020141040201fc03020401fe012120407a0600018001012d5b3286029d1633170d12080a010202047904001735990202358701022d35850202018934a9020233d10180020134ab060872040134ab060e6c0401338701f80d12482106013585010431d90e57030230f912073c15050231d049170d1b050134ff0d12291807050d0f780a000180010132c401b11e01c017181011010e0a0202060277040001ad01bc040803040313130703760c000180010134fe023e030234fe10304c04012f3583067508050104020603015b2d31f702c331251a0702040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135d9010135ad010134ff01015b34d6020101e301025b01022d01020234d4020133fc01010180010103dd2ed80391460401358f01025d34b420030108010104730200,401)) else (if page<45 then (0x5602eb0e010910060411190e07030601090804029f1e170b180601020708060b0205170303010d040101870900359a010103ac318b65030101e0100807040201e0100e030301f008060141050101c0300807040201c0300e030301c038020401f0080601210501038215020101c0201807040201c0201e030301c038020401e018060111050133da010233b25001a807030c32010707170b023f050507100109040c09011c110803062d34da110107070907041e190703060e010b080102f9080703020c08070202df100e01050406070202bb2019080706030a080101c020100f040201c0201e030301c030020401e0100e0109050131be0102039f0103039b01030397010303930103038f0103038b0804030101c020100f040201c02018030301c030020401e01008070301860600018001012c35aa0841170d1201810800308101800180030001807f020035ad01022d35ab01807e04000180010101fc0201413b027d070035af01022d35ad018003012d33ad01fc0c092f060233af01fc0d1720050233af01fc0d261140060133af01fc0d0244050201fc03090f092f31070133af01fc0d12251f210701338702a40d261f131f070109090d031f1f031e080133af70018c0d0210252f110901029c0312131c041f0704338f029c0d262d07030e0c090135ab0d12251c0303140a7c0a00,499) else (if page<46 then (0x3e01031e01030e020803010e2306070b05020191010b018d01a63003070907030c03070b0101c0201003041c140c0309040f0703028908300708050507010401013e0102221ab60203221ab50203202002021e0102300103101002020e01022d1ac602042f1ac5040c0402380103180103080802020602020101b7010901a70802040c040b07032d2f2d31ff01e010060501b70a030b02080741080201e10f08072005037501a8070708021007050106120f28050402bd10080719050401910e0121160a06042d32fb01c030080706032601ca0f071008071b05210a0208020e0208071907031e0a0201c0310e051c05022202af11010f3f06035b32af01b7072317060402c9310e09040401b338060111060707030703021a040803020c0e021e1a070502d7021e0218050211080201e11707050c050201e010090638050330a201b101dc1d04042f8501bb019f2404062f8501bb01c0031d050502bc09100f1910060433ab04060e040519010809100f03070d0803041907090f0803028809100f191306041103110408070306030c0a03018d0401a229040d1004080402ca3f0703071001030b0903308d02d70a201005050a01b60a20030d050a080302e120070907080907020f0504010f08071b08080806080d0212200601060b0603011e19071308060101870900,491) else (0x1c0350901050c0718080101c007191e010513070101f0010707050b060209130903110c18070301c00f12170403339417020503050602ed01073806010707090707025c01c2271a06011701060902041724030112060130010220200202100102380103180802023e01031e0103060210030101b7182903060711010f1a0601051c090201b001c33c03044902b304022d0e060301b001c03f0509050301f9070f02101a06010707130b02029e152c06010e040f0802010c15270e0a06037f01a8150901191e010909020609060b1e0106030f090101b201bf1029040401c0200205019f221f0305019f241d030507050a2111180705080202a937040c0c0703020d09010c01010185019f0718041e18070709020185019f071822180705020b0a011b01830401ca22040807040401ec0405030338070232c503020c102f060301c0013703042eea1b01bb0196193106042fd81b4f01fc01020903090c200c07180e0202ac03300f0915060202bc09100f191006036001900f091820030d08030f05041f1907090f080201c31a0a17010e0602043401ac0c0404071910030c0b022d02dc0703170505038907030707030601030b0a020c0804030c0a1507030a01b60d040f0a10050a0902510291100f30050302ca4603071103030808020f300302041801050409031a1e010501030507022d01e332be070718022f17010a0b013801022020020218010230010310100202080801870300,536))))) else (if page<52 then (if page<49 then (if page<48 then (0x1c0300f030401f0080703021c0601182703020408070504180a013209080304030a0410090131df0907090f032d070301a201b20e310e030d070301c038020407061b20180504029c3f030e1007060301d72404030302e9411f0301030e070101c020180705050201c0201f030401e0180703020c06010201de020e0f05310702030d0f0d04080716080201e01807060b0501019101ac142803050f070201e71803022b0806022c040803040903030603090b0101c0010601020b01091820070501c31d100f040302ec01070291040c040b050301d6070d130a150a0306090101c020100f05050201c0201f030401c030020501e0100f030204060101a701073011031c070201e0010f0f05140717080201880b00018419d40201018419d3020110100202180103080802021e01032419d202052419d1041c04030e0103060240030101e0100807053d060102aa110601210f30070101cf10190601052b070102af05090121172807012d32fb01df030501c31c11080722060120010201e0100f051d05023010020238010308080202221ab60203221ab502033e01030e010306022003012d32f901df1904042d34ad0806011e110807031f0b0101c0300807051d060102ba1509011127060201b001c3320304010c12200a181801870800,479) else (0x2d02df041a01030608080202b329030d11010207050304018a0c0010100202180103080840030108023e03012001031001030804020202023c030120200202380820030140010308021e03014001030804020202021c03011030020220100202380810030140020e03014004020202020c030108380202202002022001030818020230010310100202300103100808030101c02010080705014001032001031002060301400103200402020202040189040002b00f0504010f080741090102b201060401d10b100f050301cf1103100c05030198070812040501e0100807040301e70c0804040301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e30070131f002be18020807110703061b0f030e0f060202a501075001a807111028060307140d20080721070101a708120807031f1f080101c0380204060b10030503110d280404061b0f19040407060b300805042d34a107111020010707031e0b0101c0300807051c01880700,385)) else (if page<50 then (0x2c5010602c0010602bd010602b8010602b5010602b0300c030918060101c007191c0311060101c0201c03040d2c040807030603030e0a0101c020020501c11f1c0309050201c0201f030401c03c020501e01c03030608060101c020010f010e05070101c007190718050301c020100f040301e0070907080302018c080033e10101019d32c60201600101400101300101240101220101019f1e2a030301bd03271814050101bb05201f12050110010101e01e01090b050101c0201f09090501080101019f1031030401c020020401af1819100f06060104010102018b020002bb072907092706012d01f00f09011703130a260a0102b329040f24050102ba2902080b050202c7010502c2010502bf010502ba010502b7010502b3300c0222050102bb010602ac0730030402ba29070908050201e130be02e81108071f070107062a110807060301cd022e02080205031c090101b001c0201e0111060101051923040c020c0105040c0c0102bd011e1904040289180705140717070202c91f19070314060202c93008070512060201e92018030407060201e9201807050208070102b329070920070601070c02ab08010526040a0406180c0202ca0711101703011d01090804018a0d00,458) else (if page<51 then (0x30010310100202300103100e02030101c020100e01018f060001b001e01e030501e0100e01050438070102b20e33030502c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060101c0201e030401bd0a160a170109070201c0201f030401c03e020501e01e0105040806010183019f0d1e161e01090404018e0b00101002021c01030c0440030120010310023e03012001031001030408020202063803014001021001020420020101c00b10081c05010818020110300202201002023c0410030101c020100f040140010320010302b13c060510050304020e0301400802020206080301043c020220200202201c020230100202300103100103040c04030101a11f3c030201c0201c030201c030020301e010020301e7090c030401400103200103100202030102bf040913040d1205050301018d0c0001e0100c03030638070102a50705071d100c0321018c0a00,356) else (0x2f85038a02032020020220010310101003010f05040720030204180f0a0140010320020e0301400103200402021c0308042905031c030809081c030c080132af010340010320080202020602020404020202ed030309010303070201c02019060208060102b32c011d010c060201cf2d020401e00f0d030a050201ef010531eb2d0f030531e60111210e0907060201910a0001e0100f03023c060101e0100f0306050201e0100f05040301e01f020501f00f030204380601021e01d0021204021503020418021e0e0101c0300f03021c060101c0300f0306050201c0300f05040301c03f020501f00f0302041806012c02be32f91b3711060101c0201f03020c060101c0201f09040201c03f020501e01f0302040806011c0103071101020408031c0407110303010306090102d820020501a018281008070603019009001e01030e0240030120010310010302043c03012008380301400102100102022002010818020120200202201010030140010320010302040c0301200802020404080301023e020220200202201e02018f0400,400)))) else (if page<54 then (if page<53 then (0x1001d00b0809050302a9172a030502a02129030502bd38050f08030a070108010101c00f110f100502019f1841030311030429040402ad01064001a01828040401c020020401b7181118040302a00f290a0204100808031f110807050407060801040101221a02010306120703030a0102019302002d31b70201040308040c0444070102be010502bb010502b6010502b3010502af010502ab18040242050102b7071801103706012d32fa01a907070a0e0220090202b007070a0707041e2609012e308d02c91f19050330bb02c91f12070717070102a20d130b350d0601232001de01051a06040216200c0c0101f903090208040c0429100b0b0102af1801103007019207002f856b01e00f1005044708011b02cc020c20050210010301f00f0302031040070120010310023e03012001031004020202023c03012001031008020202060202040438030101ff060a203005012020020232fd0103301020030101f0030c091b1d1f070140010310021e03014001031004020201f0030c091f19031c08014001031008020202060202040418030102b10d020820191707012e31c140030210301001910400,427) else (0x4001030802020301524201bd030e3111100101950a0002bc010602b9010602b4010602b1010602ad010602a81804031130060102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e10060160019c03091f190f0d03090a0101c020020501cf111c030306060101c0201807030201940700358d01015b34b6020101e301025b34b402012d029133d9030101fc020168040160010133df57020148010144010142010133ce0f012036050101fe014127040102b80429030302a103180920042507012e010202a9112b082405012001010103030503092a0403081c0b0102c72d0f1b040101020c090329040f0802029e1533030303040f020130060302c7022b060e160601040e430302029030e03b0f02b301201110150a0101b718301104027301c00c32010b0613080102a4182d14040202a5043c0513110601029d01020c07020130080331eb2e17030232ec030c0702010622080e090b020a380205070a0607020c360204080c040d0801019f1e231f04024001a01e221e050302b32903040911060301030b1023040b0f080302df0d0809010c06010f090304111206080c070a02019f1c020503120a25040402a51c241c030a01930700,453)) else (if page<55 then (0x801020240020110300201380820030140010308041c030140010308100202040c1003012020020233b50103200103081802023e02080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806010197060002ba010602b7010602b2010602af010602aa010602a718020507030e0a06011130080101050418060111082809014201b607031e1a060111090201c0380601050c06020807080105260601050903100c0102b3042806010e03010f090102a705090107060201112008080c0101050c0d23050501c0201e010504060102cb2817030618030703221a02010306120102040301960c0060010108010204400201103002012801012401011e01011001013801023c0408030140010304020603013c0102380802020404020102c841020302dd010402d9010402d4010402d1010402cd010402c83804030202c83306030301950600,345) else (if page<56 then (0x818020101b90719071906060120200202201c02023e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc030903350c0309070a0201fc030a5204033c01031c0402023c01031c0103020202030101c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c02011130060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d020109180701221d030608110203019a0900180840030120010308023e030120010308043c03013499010320010308100202020e0202040c020234c601050b30050140010208200201021e02011010020131ef40020208380202202002022018020233ab101008040140010320020603014001032004040199040001e0180703023c060101e0180711040201e01f020501f80703020c30060102b93807030e10060101c0201f03020401980700204001970300,343) else (0x20838030120010302100202040c0202080830030101e01108060504290701202002023e022003010390010202041c0301400103020818030140010302100202080810030133ab02130d040120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe0105040830060101e31c0504080f21070101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e07001c0440030120010304023e0301200103040838030120010304100202020e020208083003014001020420020101fc0303061f191f070103901e020101fc03090f1028060210100201202004030103ac0102200202019d040001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a8010602a53c03030e1006012eae03ad02019c040020010201fc03111104020401020240020110010202af1c020930050101fe01180c1d2306014001020401020220019b0300,365)))))) else (if page<66 then (if page<61 then (if page<59 then (if page<58 then (0xe010102b00d23100c0501400102380102040802010c1ad802020c1ad702023c0102380802020404020102cd010402c8010402c5010402c1010402bd010402b8380403040140010308020201a5040002bc010602b8010602b5010602b1010602ad010602a80804032120060102b0030c090304190c18090102cc010602bc0c041904060e070102b00c030504030c10190c0a01010e09181801070106050a0101c0300807030201a4070002be32f952030120023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c020208083003012f8502ea0203202020030140021e03014004020202021c030140100202020e0202040c020208081001a1040001e01f03020408300701018b01c31c2003060602018b01c03f0302040602018b01c03f060318060101c0011f1f05050401c03f02060703021c04070411101703020408100901040708012805072d34a604211703020408070901a00c001e0240030120010302043c0301200838019f0400,379) else (0x1f807140d200f0601020e02016f31e04003020838020232fd01036f329002033010020233ab0709030230080803010c03050718041907080101f00f0302073606027d19d202037f19d10203400103100206030101f00f0302053a06027d19d202037f19d1020340010310040401a9040001f0080703023c060101f00807031e050201f0080705040301f00f020501f80703021c20060101c0300f03020401a807001001020801020240020120200201380810030140010308040c0301400102100102300802020208020130100202300e02023801030808020231990103380103080602030101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a609050a1e0320070102ba0e0118061a09070102a3030e102005040711101b050807070201c0300803040301a607005001010801020440020101fb0411071824060120010201f00c032004011801011401a50200,353)) else (if page<60 then (0x1fc030903152f06015001fc03212d050101f00f03061823060110010304200202081820030101f00e011e04014001023001020410020101fc030315290f06010e01013c010237199202053919910208360502301002020c0402010201ad020001f00c030938050101fc03090731050101f00c020401f9030321040201f00f020401fc03091820050102a1030a0334100601339001026f32a3020202d90804020e0226070233b20103019d32970c0201ac05002d34aa02032d34a81003022d34b00203080802025b34aa0f03035b34b2020402ab01070140050110010308023e03014519d202034719d1020310010308043c03012d2f2d31cf01f80706032d32ab01f8010621060201ff03020c102f06012d34ba02032d34b802031001030801032f34b1020502be010502b70801200402021e0202041c020201ff03020c0718060202c007100c20050101f00708062a05020c03050403150c031809012e30c1028a02091f0f11080133b30102400102081002012d32ab01f8030421200f01a90900,386) else (0x10023e03011004020202023c03011008020202060202040438030110200202021e0202041c0202081820030132cd0103103010030140020e03014004020202020c030102060801b1040001f00f030204050201f00f060338050101f1060805040137070101f00f03021c050201f00f061b040201f00f0306040301f00f05030401ff03020404035b32b301f001020c060502a901020b01070218080201f00f0505172006010c060a1103050201ff05040118021d070101f00f0302071c060201f00f0a1701061901b00800441a940202441a9302020e024003013c01011001030208380301100103022002020818200301300102551a820204571a814003033e021003010c01014001030208020201fe0105010833070808013e0102301002020e0201af030001f00e010938050101f00e0121040201f00f020401fe010918200501019d3290040f04016f32c30c030101c03e0105040801ae07006f32d202016f32d002010c044003013e010110010304083801ad0400,375))) else (if page<63 then (if page<62 then (0x20240030130010102f001020401030220020201fc03110b0620060102f520080e04013c01023e02040301040201bb0300018501056d01fc03030301fc0201212005014e0201fa0201040d2b050201ba0b003c0101020e300301021e02021010200301380802010401b9020001f80703020c30060101f80703021c050201f807061b04022d2f2d31cf01f80711070301f80705030401ff03020c10050201f80711030d20060101f90605130a1f060101f80711070c1d060101f80703022b050201f80714041811060101fb04031e170901b80700060240030101f80304030e31060108010302103003010801030220020210102003010304030b03270a0701083802023e0208030101fe0105011b20060202040b10061a060201fe01051c07190707014001030204040301400102080202012d32ab01f807111020070201ff11030e0e110101b7080003b1010101f806011130050101f8060121040201f807020401fe0111102001b606004201014001010a01014001020408020106010138080202040401b30300,392) else (0x80103040404030101e0100c030201e018020301f0080403040120010310010308020201c504007e01e0100c030306070101e0100807030201c4070002023c0301020602020404380301020e0202040c0202080830030101fc03040e2a0501021e0202041c020208180202101020030101f50a11050b15060101dd041e0504080d01c10800038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c0202081802021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a080101fe011414040201fe010504150a1901be080004023e0301380101020e300301021e2003013c04020140020201bd040001fc0303060830060101fc03030e0729060101fc03030618050201fc0309030401ff0306081020060101fc031216040201fc0303190c19060101fc03090310141101bc08002f850102432eac039001bb0400,408)) else (if page<64 then (0x2d33ce20030210100202180810030120010308020e030120010308040c030102ec09200302081802021b02d119030310100202100103080808030120010310020603012001031004020202020401c9040001f0080703021c060101d00d0502080514070101e0180703020c060101e0100f03020401c807001001020801020220020101ed120603071806012001020801020210020110100202100802021e01030e02080301200103100404030110100202100e020218010308080202180103080103020602030101e01008060101c706001001020801020420020120010208010204100201181b02d129040201d31008080c050110100202100802021c01030c0408030101e00711030201e01008070401200103100206030110100202100c02021801030808020218040401c50400,303) else (if page<65 then (0x20020e03012004020202020c0301200802020206020204040801d1040001f00f030204050201f00f06031801d006000e022003011001030208180301101002021e0210030120010302040c03012001030208080301021e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c04200301100103040818030101fc03030e0b140601101002021c0410030120010304020e03012001030408080301041c020210100202100103040c04030101f00f05040118060220010310020201cd0400181b02d12e040101f00c030918050102a4030a070c14060101e01c0303060801cc0700200101200102040102021002011010040301101002021c0402020c010302020201cb040034d301032d34aa1003022d34b20203080802022f34aa0708040302ab01070120050110010308021e030110010308041c01c90400,331) else (0x2d33ec02012f8502f0020102022003011801011c01021e020403011e01021c040202020201db030008021e03010804020202021c030108100202020e0202040c100301081808030120020603012004020202020403015b33ce18070101d9060001f807030e1005015201ff050c010f01d8070006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d7030001f80601111001d60600080102042002011e0101101002011801021c040803010601011c010218080202040402010201d5020002b4010502b0010502ac010502a9010502a5010502a00403111005012d33f302022d33f102025b33ef02035b33ed040201d405000390010210021e03011004020202021c030110080202020602020404180301101010030103a00e01d10300,310))))) else (if page<71 then (if page<68 then (if page<67 then (0x8020e03010804020202020c0301080808030110020603011004020202020403015b34aa08030302a40701070101e9060006021003010c01010801020e020803010401010e010208080202060201e703005b34b6040301e60500080102041002010e01010801020c040803010601010c010208080202040402010201e50200018933d40f030134e601022d34bd02022d34bb02025b34b902032f34b1020402be010402ba010402b7010402b3010402af010402ab08040201e4050002021c0301020602020404180301020e0202040c020208081001e104001c02ea020101ff030204081001e0070002041c030102080202040418030102100202040c02020808100301021e0201df040001fe010504081001de070004021e0301020618030104100202020e100301041c04030120020201dd040001fc03030e1001dc060001e133ec01db0300,326) else (0x280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d020002900101028801010284010101ff010101fb0289020002020201fb040002020401f90400020404030102060201f7040004020603010404020108020201f5040034db010134ad010133ff010133d601015b01022d2e02022d33d402010801010401010201f302002d01b633d501f2040002020c03010206020204040801f1040002040c0301020802020404080301121ac60203121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed040034ba01013381010132d3010132960101019d31e6020131d001011001010801010401010201eb020034e90101018734b902015b34b00901ea0400,306)) else (if page<69 then (0x1d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101f1010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028402910200,278) else (if page<70 then (0x1b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b9010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d0010101cc010101c8010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001da010101d5010101d1010101cd010101c9010101c602bf020035a0010101e2010101dd010101d902b70200,278) else (0x19d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a9010101a5010101a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101b1010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc02d90200,278)))) else (if page<73 then (if page<72 then (0x1870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a010101910101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c01010197010101940101018f038d020001a8010101a4010101a00101019c0101019701010193038902000197010101930101018f0101018b01010187010101830381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200,277) else (0x5303c902006901016601016201015e01015901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501016101015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b039d0200,235)) else (if page<74 then (0x4301013f01013c01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005101014e01014901014501014101013e03df02005301015001014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015301014b03d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015e01015901015601015203cb02006701016401016001015c01015703c90200,214) else (if page<75 then (0x2b34c1020041348102004133ff02004133fd0200019b01012b33d1020001b301014301011533bb02001533a502002d33a302002b32f902002b32f702002b2ff10200152df702001804e702003504ca02002f01012701012301011f01011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501013101012e03ef0200,238) else (0x2b37ab0200379001002b36ff02002b36fd02002b36d302002b36d102002b36cf020036bd01002b36a502005901012b01010236a302002b36a102002b35f902002b35f702002b35f502005f35f202005901012b35c902005901012b01015c0235c703002b359d02002b359b020002bb0101029001012d01012b34ef02002d34ed02002b34c30200,135)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank11368 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank11368).symm
def seedValue (i : Nat) : Nat := bankIn (if i<4830 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<4830, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank11368) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨4830,0xdd56def69db21d36e7404601b60d404001f00f607883a81c20be05c02dc1600a9053026410007d02c80f807803b,31,0x11088e0046a0f261e34271093c14841b5c6d5088a111c28cc84e87001b3c21e873c0e7f185a3988603128b15d0438096312c1258e4b308608edf⟩,
⟨4830,0xdd56def69da6dce8092846010007c03d81e20ea070830417c0bc05b82c01520a004c82000fa05901f00f0076038,36,0x236a1db836307360dae1c2c49e0a00112a2228449088e10f430b45fe8e7814a4428074c92de15a84b189609221245a485c9178e4815d04b1c96610c11dbe2cec5dc0f4f⟩,
⟨4831,0x6ea7645a6dce808c044a1b608003d81e20e807082f81780b805b82c01520a604c81f00f205901f00f0076020,34,0x6bc8fbc20b03e08586039b09c4250049e06d71b5436b41e9888a111c1c006cf087a1cf0363c7438e7f185a3988603123825464b189609217259e4b1c966099c⟩,
⟨4830,0xdd56def69da6dce8092846010007c03d81e20ea070830417c0bc05b82c01520a004c82000b203e01e00ec070020,42,0x25383631b100e506b6073d0dae1c2c49e0a0016182228449088e1cce21e86168bfd1cf0428074c92df25bc4ad4910922d23e648bc7240ae8157a2b2896312c1258e4b308608edf16762ee07a7899c⟩,
⟨1297,0x3755a41ce808c02000f606082f81780b705802a414009904902000e003e01e00e0058020,44,0x1b1e2fd05fe8c2d10f422484f092de1338144476f878b15522a1c9638a89157443809660a8f159443045740b2c258a4a5c59d8c6b18d237b46318b201a5c4acc95a92c625822cb45dc11f3242e48bc7240f4f⟩,
⟨4830,0x19d00db06a023c11c08003d81d00be05c02dc1600a9053028013208b01f00ec040011,16,0x2a00020144808a08bc13886d503d3094436786c78e7f1cc44ad46318c5b⟩,
⟨4831,0x19a208f047013209504580f8076037018808003e011,10,0x144816404ce0020122008a08bc129c6c40394⟩,
⟨4832,0x37af9d011804001ec0f107403981ca0e1064030417c0bc05b829c1480a004c824812008601d80dc062020,44,0x1f2c40ec671101c205c2bec7948f2f089042a822f0d71094435b096f84e216561d0c39e86d724b64a1494592a918d0316c35906b5100437b46318b201a5c48b88f9922f1c901b107a782ee25664ad488e1123⟩,
⟨4833,0x1bd7ce808c02000f607903841820be05e02dc1600a004c825812408601f00f0076036,32,0x15f611206f38d2c08bc285850a8ddc1bb412886b606e21b20138837f0b2b18b631a8910922d23e648bc7240f4f14001c2c6f68c63164034b895992b5⟩,
⟨4832,0xd91674046010007b03c41c20c105f02f016e0a905002480fa031,66,0x133824e0512131c22f04e2094436a861483d325c2280038592e0185a2ff473c109d1d324b7876d8c6b244248b490b922f2238448c96e851106380c9835a86a80d641ae02a790e0258c4b04596878b25864b1c9660c69064e0bb863711ea2462392062e0c5b100437b46318b2017700fc020986c41e9e34b895992b5⟩,
⟨4834,0x1b22ce808c02000f807b03841820be05e02dc1520a004901f40b0031,60,0x1d324b785290a760ec21d5056a0a7814fc4b8059d8c6b244248b490b922f2238448c8dc92dd0a220c7019306b50d501ac835c054f15762b2487012c625822cb4547878b25864b1c9660c69064e0bb863711ea2462392062e0c5b100437b46318b2017700fc020986c41e9e34b895992b5⟩,
⟨4835,0xce8088423c11c08003d01820bc05b829c1480a004c824810c03b01b80c4040011,16,0x25be13886b88b2b0e861cf47a786c40d6a20086f68c63164034b895992b5⟩,
⟨4836,0x19d011804001fa0f607903841820be05e02dc1520a70500248076031,50,0x7c310a520f02ff46960c291b1435c46db8dad25c24b8c8568e78213a3a649518c6b245c447089192dd0a220c9c18e032605dc31b88f512311c90317062d86b50d501ac835c08021bda318c5900bb81e9e34b895983f008264ad42a786c4⟩,
⟨4834,0xd91674046010007c03d81c20c105f02f016e0a905002480b0031,74,0x1b184a2127836404bd89620dc20e4c380098810121ccc516075914f029f843d0edb1d9829d896f12e4161a4b883c58a8f25862aec9638ac921c04b3059d8c6b18d24b189608b2d244248b490b922f2238448c8dc92dd0a220c9c18e032605dc31b88f512311c90317062d86b50d501ac835c08021bda318c5900bb81e9e34b895983f008264ad42a786c4⟩,
⟨4837,0x6c8f3a023008003d81e40e106082f81780b7054829c14009203c8160076031,37,0x75214924b9084e8c6b1d321da48dc92dd0a220c9c18e032605dc31b88f512311c90317062d86b50d501ac835c08021bda318c5900bb81e9e34b895983f008264ad42a786c4⟩,
⟨4835,0x19d0110866023c11c08003d01820bc05b82a414e0a004c824810c03b01b80c4040011,6,0x5f90c2f1b1e4b8c39e8f4f⟩,
⟨4838,0x1babd9183a81c208003e81e40c205802080f807803b01c008003e016,15,0xe604e08474101a1eb851d07520ea82b505879123238c1da48dc92dd⟩,
⟨4837,0x19d011804001f00f6070830417c0bc05b82a414e0a00490160076031,64,0x49c117813589cb094e23285850b0616124b982710daa07a6280037f070b25c643847a310db25ca2a103cb12a318d64b04596922e244248b48f9922f2238448c96e8511064e0c7019302ee18dc47a89188e4818b8316c35a86a80d641ae04010ded18c62c805dc0f4f1a5c4acc1f80413256a153c36212e2⟩,
⟨4837,0xce808c02000f807b03841820be05e02dc1520a705002480b0031,48,0x185a399c5fe87521cf02924573909f15502aa896392c4158c4b0c3c592e51d3231ac6348511064e0c7019302ee18dc47a89188e4818b8316c35a86a80d641ae04010ded18c62c805dc0f4f1a5c4acc1f80413256a153c36212e2⟩,
⟨4838,0x36479d010e86a02f011e08e04001f00f605f02e016e0b0054829814009904582000e005801f00ec040011,17,0x7360e00292c7a3098810123b6c53b0a8414f84b783cb0c6b100437b46319221⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨2791,0x674046010007c03d81c20c105f02f016e0a905002480b0031,73,0xb37205a3a3479310b30e5828983a90a651b5a1d6484e87001b3c21ec73c0e7f185a39886030ae71550430055512c725882b18961878b25cc4b94971123e18d631a49181221245a485c917911c224646e48e692dd0a220c9c18e032605dc31b88f512311c90317062d86b50d501ac835c08021bda318c5900bb81e9e34b895983f008264ad42a786c4⟩,
⟨2791,0x33a023008003d81c20c105f02f016e0a905002480b0031,18,0x84e8eda1d7e3da48358dde15ce4a5c6358b2017700fc020986c41e9e34b895992b5⟩,
⟨4834,0xdd5ec8b3a023008003801820be05e02dc1520a7050026412408602c00ec062020,49,0x32f0a8021e82638c2d161a12885fe90a7215a3658743909d25c63a6463586b8100448b88f9922f05dc31b88f512311c903d3c62e0c5b0d884470891919325ba1c2c8488ded18c62c8069712b3256a438096312c1165a278496392cc⟩,
⟨4834,0x6c8b3a023008003d81820be05e02dc1520a00490160076031,62,0x51607590e6629e0770087a14fc29ec76d8a7625bc4b8855d92c7159243809660b3b18d64b189608b2d244248b490b922f2238448c8dc92dd0a220c9c18e032605dc31b88f512311c90317062d86b50d501ac835c08020a9e1c2c8488ae71bda318c5900bb807e0104c3620f4f1a5c4acc95a8796⟩,
⟨4837,0x1babd91e74046010006082f81780b7054829c14009904902180b003b01b80c8062020,45,0x75215822a1022410ad2158292422f04a2213a13886cb10db16564b8c39e8e9918d61ae035906a80d6a20086f68c63245c47cc91782ee18dc47a89188e481e9e317062d8b201a5c1b1095992b52238448c96e8796⟩,
⟨4834,0x33a023008003d81820be05e02dc1520a00490160076031,48,0x1dbc4b7897312e514f84b8836f079618d648849169217245e447089191b925ba1444193831c064c0bb863711ea2462392062e0c5b0d6a1aa035906b81004153c385909115ce37b46318b2017700fc020986c41e9e34b895992b5⟩,
⟨4837,0x3757a6fce807f82000f607883a01c00c105f02f016e0b0054829c14009904902000b0020,43,0x40dc7ca08ff162213fc28389d50a820cbc43d8c2d17fa138873c0b2b213e1cf474c8c6b05dc31b88f512311c90317062d919325ba1c2c8488ded18c62c805dc0f4f1a5c4acc95a92c413f44b3096392c3⟩,
⟨2791,0x19d011804001ec0c105f02f016e0a905002480b0031,69,0x93d0984140427105400d7215046d5032f0944367843d8d8f1cfe30b47310c0625ca2aa055512c825984b1c4fd12c425861e2c9710ae7255231ac63492c625822cb4910922d242e48bc8c992dd0a220c9c18e032605dc31b88f512311c90317062d86b50d501ac835c08021bda318c5900bb81e9e34b895983f008264ad42a786c4⟩,
⟨4834,0x19d0110866023c11c08003601820bc05b82a414e0a004c824810c03b01b80c4040011,5,0xd961ad84b8c39e8f4f⟩,
⟨4832,0xd91674046010007b03841820be05e02dc1520a70500248076031,65,0x473073013884c709901b540f4c50012e10e164b8856a0a7825c03afc586909d25c83a6494b8b3b18d648b88f9922f2238448c8e312dd0a220c9c18e032605dc31b88f512311c90317062d86b50d501ac835c08021bda318c5900d2e2566153c4ce0ae70f2c438056492c625822cb45dc03f008264ad43620f4f⟩,
⟨2187,0x6c8b3a023008003d81c20c105f02f016e0a90500248076031,74,0x1e98d6c07364b7c2710c6616221c5436b870b140024f0449088e14f0222c770087a14fc2aa453d8edb25bc4b8055d92c7159243809660b3b18d64b189608b2d2406488491691f3242e48bc88e112325ba1444193831c064c0bb863711ea2462392062e0c5b0d6a1aa035906b8100437b46318b2017703d3c69712b307e0104c95a854f0d8826705738796⟩,
⟨4832,0xce808c02000f607903841820be05e02dc1520a70500248076031,60,0x73011cc2710ad4150836a81e98b0d20d64b849720edb252e48b48e30a7c11161e586358990131c280038592e21338448c88e12dd0a220c9c18e03260d6a1aa035906b810040bb863711ea2462317062d91f3245e48b8724054f1bda318c5900bb807e0104c3620f4f1a5c4acc95a8ae7⟩,
⟨2420,0x674046010007b03841820be05e02dc1520a70500248076031,69,0x46a13540e604a004e212b036a81e98a840dfc25d08600f691e8c436c834107c20b64b804c80a000e164b8894b8c6b258c4b04596922e244248b48f9922f2238448c96e8511064e0c7019302ee18dc47a89188e4818b8316c35a86a80d641ae04010ded18c62c805dc0f4f1a5c4acc1f80413256a153c362099c15ce1e58969088b⟩,
⟨2187,0x33a023008003d81c20c105f02f016e0a90500248076031,69,0x94013542228447039b09c421e836b8daa07a64b1c3800d9e15d443847a3106820f8416c76f0ece1db83b6c96f097414f84b48445879618d64b189608b2d244248b490b922f2238448c96e8511064e0c7019302ee18dc47a89188e4818b8316c35a86a80d641ae04010ded18c62c805dc0f4f1a5c4acc1f80413256a153c3620ae7⟩,
⟨2420,0x3757a6f12508c02000f107503a01ca0e106082f81780b805802a414009904001e40b2038,20,0xe161cd8500076f143c224844a881710f6399c6168bfd1cf029248610802158c4b3096392c3⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨2187,0x19d011804001ec0e106082f81780b70548280124031,75,0x99c127028908be0e742710daa07a622402510d9e10f6363c73f8c2d1cc4301874c909d12e82b988358aa815544b2087092cc258e4b10961878b11164a5c6358c69258c4b045969221245a485c917911c22464b74288832706380c981770c6e23d448c47240c5c18b61ad435406b20d7020086f68c6316402ee07a78d2e25660fc020992b50a9e1b104ce0ae7⟩,
⟨2420,0xd9169b446021d07503a41c00a904301c00d4059,16,0x14f03b804490a7e10f42aec7660edb258e278456490e025982cec96312c1⟩,
⟨2420,0x69b446021d07503a41c00a904301c00d4059,12,0x10f422489638a8313c043845628ede1d9c3b6c53e0974⟩,
⟨1297,0x19d011804001ec0c105f02f016e0a90500248076031,48,0x12e84b789710796165a31ac9171221245a47cc90b922f2238448c96e8511064e0c7019302ee18dc47a89188e4818b8316c35a86a80d641ae0401054f13382b9c3859091111637b46318b2017700fc020986c41e9e34b895992b5⟩,
⟨1297,0xce808c02000f606082f81780b70548280124031,46,0x6c78bf417fa30b443d889215cc41ac55410e125984b1c4fd12c425861e2c288888b13382b9c193832605dc31b88f511f3246248bc724129718d631a462d8c5c100437b46318b2017700fc020986c41e9e34b895992b5⟩,
⟨2187,0x1b2107e03e01e40f0075039810007203801a80b0038,11,0x1d8456a11b9161a4b745290aba14fc29e05548abb⟩,
⟨2420,0xdd5ec873a019e08083c81cc0e106082dc1160720340160076031,35,0x1388632850713aa28003e1070b14bc1a985290a87156c1d503cb91cd23722c3458892dd18d031a463386b51f5c222c3cb0fad1f563eb035406b8100437b46318c6b⟩,
⟨2438,0x6ea76f9b21080838418208003c81c40d006702c00f8076037,9,0x717238e2c404c311b323721cd83998fae⟩,
⟨2791,0x1fa07f03f01f608b,5,0xaf115f631a46f68c63⟩,
⟨2420,0xd916c8758f9d008083e81e40e6070830416e0a905202801320920458160076031,48,0x1a5436286d68de717e82fe450d0a19142e2800385898614a42a1c86d0ae812e829d8600121723e6480c8f491e823cc31b8610863911162af45648f4f0d8831ac62d8c5c18d41ae035406b5100437b46318fac1f563eb43298796⟩,
⟨2420,0x3643ac7ce808c02020f207303841820b705482801320920458160076031,22,0x3b491b90ea44b7454210c112e839e0524909d18d61ae035408021bda318c7d60ae71f5a3eb894e8796⟩,
⟨2420,0x1b21d63e74046010107303841820b705482801320920458160076031,22,0x3aa11b914e02c3496e8a7c21822a0c87010ab158a25d08610c6b0d5020086f68c631f583eac7d68796⟩,
⟨4830,0x6c841fc0fc07c03c81e00ea04001c80e006602c010407803b,17,0xa3a10121eb83cb91c6237229145868b1125ba28b055d0a7e14f02aa43cb0abb⟩,
⟨4832,0x8c02020fa07b039c1c20ca05f02e016e0b00548280134099049024411c08c,20,0x1bce34b0837906e1bb436b45fa0d9e1b1e39fc5ff121723e648848f411e618dc308485a8e99⟩,
⟨2420,0x674046010107b03841820be05b82a41400990490160076031,36,0x15924b7853e032605dc4b8053290b512e81e5859d8c6b18b6317063512c625822cb435c06b2100437b46318fac1f562b9c7d68fae16402ee03620f4f1a5c4acc95a929d⟩,
⟨4834,0x6c8b2ec23008083f01f40f807b03c81e00e105f02e016e0a9050026412408002c00e8070031,32,0xcea191433d064e11164b8017703270f162a3c96192c715924b3059d8c6b18d031a46338c5b18b831a896312c1165a20086f68c6316402ee03620d2e⟩,
⟨4834,0x32ec23008083f01f40f807b03c81e00e105f02e016e0a9050026412408002c00e8070031,23,0x287851d87610ed21d5053e0ad42372205c58692dd15cc430497110c218d620086f68c6316402ee03620d2e⟩,
⟨2420,0x33a023008083d81c20c105f02dc1520a004c82480b0031,41,0x6750c8a1e2c33d064e258829fc54a909f2146438085a90ab25c425d06340c6918ce430863592c625822cb435c06a8100437b46318fac1f562b9c7d68fae16402ee03620f4f1a5c4acc95a929d⟩,
⟨4834,0x6c8b643ac712504041e40ea070830410007002c80f807803b,25,0x9720f201c6439c070b1400255c4c707ac15a81e5c8e691c6161a2c4496e8aba14f02aa47d60fae1f563eb43cb0ac9⟩,
⟨4835,0x23008083e81ec0f207503841b00ca05f02e016e0b00548280134099049024411c08c,22,0x6f40a1a143228003858d2c0e7a36286d68bfe17e82fe473c121723e642748f411e725c031b86108ded⟩,
⟨4836,0xcbb08c02020f607903841820be05b82a41400990490164076031,31,0x4b8853e032605dc4b8c59d8c6b18b6317063512c625822cb435c06b20d6a20086f68c631f562b9c7d68fae16402ee03620f4f1a5c4a744ce0796⟩,
⟨4836,0x65d846010107b03841820be05b82a41400990490164076031,35,0x26383d60a0015a81e5c8e3070b161a2c4496e86a421822a0c8700ac525c81e5863592c625822cb435c06b20d5020086f68c6316402ee03620f4f1a5c3eb07d70fad⟩,
⟨4837,0xf004580e8062011,12,0x25982aa896392c425861e2c193832618d220086f68c63⟩,
⟨2420,0x19d011804041ec0e106082f816e0a90500264124031,45,0x6750c8a19e8327078b14fe4b1054a909f2146438085592e325c00bb897292e4133825d05738fad1f563eb894e8c6818d2319c62d8c5c18d4430863592c625822cb44010ded18c62c805dc06c41e9e34b895992b5⟩,
⟨4832,0x1b22d4d87382fc160080832811c08003f81f40ec06102c00f8076020,15,0x15144ae88fc127823f84bb89af13aa243455287900f8e4b189660797⟩,
⟨4835,0x6eaf645b21d4d87382020fe07e03e01e40ea065023810006102c00f807803b01c00dc064020,24,0x1278257423a87ac148e28b0399073725c02a1c55b04480e1e1e5c8e691c62372464c5868b1125ba1e5856492c6⟩,
⟨4836,0x1bd7dd4ec8b58e0fe07e02000f2067030816008203e01e00ec070037,13,0x93c12ee1c543e08aff14b42b5040307330ec247348dc8736⟩,
⟨4838,0x1ba9d916a6c4941ce08083f81f80f8079032818208e04001e40e0067030816007c03c01d80e006e020,13,0x12e02322471c8db91b316202c303b392e40e6c4b184010796⟩,
⟨4839,0xdebeeab753b7bd916b1c1fc0fc07c03c810007903281840b004101e00ec070037,13,0x95d127820343c68aff14741ce039887660ed447188dc8a45⟩,
⟨1895,0x6c8b643a9b12507382020f207883a81940c104702000e006102c00f807803b01c00dc064020,25,0x12e02322471c39c11b723662c40586076725ce28b09730a8721b42ba09718fb11f603ec84010a890f2c2af456492c6⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨4835,0x6c8b643ac707e03e01e40f007502000e006102c010407c03c01d80e006e032,23,0x2574406893c14741cc4519876a21481d5056a06c7111629e053f079615762b248dc91c625ba2c3486d0aa9⟩,
⟨4835,0x6c8b643a9b12507382020fc07903a81940c104702000e006102c00f807803b01c00dc064020,28,0x1278257423a89bf148e28b0399073708904b803cb8b111f684b8c586880214fc1e5855d8ac9232647188e692dd21b42aa43b392c6⟩,
⟨1895,0x3645b21d4d892839c10107903a81940c104702000e006102c00f807803b01c00dc064020,28,0x14b41f045160977148a24f04c4076a0e4a1c5439c0a7816223ecc7da92e3239a46e496e90da14fc2aa43b388020f2c2aec56492c6⟩,
⟨4835,0x2f016007002000fa07903901c40d406102d016008203801b80c4040012,11,0x25741a505400e62288851d86ba0ed41d843aa0ad4⟩,
⟨4838,0xda76c873441a80ce05f01780b805b82c01520a004d023011008003e81c40cc061,11,0x128c2638d8f101a2ff85200e99145829484010ded⟩,
⟨4835,0x6eaf5399a207e03e01e40e006082f016e0a9050026412409104301c80e206102c00ec062020,51,0x131c253854017ec221439e887a17fc2ca873c0a3314724b985438ab625c614a88e311b923262c3496e83561e9e2cec5968c6b0d701ac835406b510041c2c8488ded18c61e5836f0c2123fc479c8f9921723d031b862e0c5b164034b895986c4⟩,
⟨4840,0x6d3b53817805b82c01520a0049024410c0790330184082038,8,0x10f41d3c5940e991458294859d8b2d⟩,
⟨4841,0x369da9c0bc02dc1600a9050024812208604001e40e206102c0104070037,3,0x1ccc52d92e8⟩,
⟨4835,0x6b233441cc07e03e01e40e006082f016e0a9050026412409104301c80e206102c00ec062020,57,0x9cb0a8022e444290a51fa421e86000b2a1cf028cc4650a390f4e4b9856b919123822c308db91b423724ba454390da15d04b8c7a78c6b258c4b0459686b80d641aa0401070b212237b46318a890f2c4b1c55e8b3b184247f88f3921723d031b862e0c5b164034b895986c4⟩,
⟨4838,0xdd5ec8b5361ce08083f81f80e00650238100071030816007c03c01d80dc062020,17,0x47312c6257449e073208904b803cb852a239a47188c98b11161a4b7496306de⟩,
⟨4842,0x6a03300e805c02dc1600a90500264110037,5,0xbf20e7a363c6030c00⟩,
⟨4843,0x37579d00cf03f81c00be050026811c08003081600a0020,8,0x9c432c028389d50a82464c58892dd⟩,
⟨4835,0x1ac8ce807302020f807903801820be05e02dc1520a004c824812208603901c40c205802800ec062020,41,0x4e21960141c4ea854123222c408db91b925d22a1c86d0ae825d63ed49718c6b258c4b0459686b80d50200838590911bda318c3cb12c7157a2cec90191e618dc317062d8b201a5c4acc95a86c4⟩,
⟨1895,0x6c8b3a023008083c81c00c105f02f016e0a9050026412408602c00ec062020,49,0x12e615023ed07d98aee25c6221443d0ecc25d4485c8f991e818dc308431c8767258e278456492cc24a049587a786c4167631ac62d8c5c18d44b189608b2d0d701ac835406b510041c2c8488ded18c62c8069712b3256a194c3cb06de⟩,
⟨4835,0x364610107903c41d40c10400160070037,10,0x3878b0d15cc2c447d88fb01f6446e496e90c1⟩,
⟨1895,0x33a023008083c81c00c105f02f016e0a9050026412408602c00ec062020,37,0xa4b0e6620245730a8514ec4ba890b91f323d031b861082ee064c29f097191b925ba43043b38f4f0d8831ac62d8c5c0d701aa0401070b212237b46318b201a5c4acc95a8796⟩,
⟨4838,0x364610107883a81820800350160070037,10,0x3878b0d15082c447d88fb01f6446e496e90c1⟩,
⟨4841,0x1b2307502000f206a0340160082037,6,0x5258733101246e496e90c1⟩,
⟨1895,0x19d011804041c00c105f02f016e0a9050026412408602c00ec062020,49,0x88510f44bac7678fb415d44ba453b12ea242e47cc90191e823cc31b861082ee064c29f097310c1258e427c87009e021c242d485587670f2c3d3c3620c6b18b6317096312c1165a1ae035408020e1642446f68c63164034b895992b5⟩,
⟨4844,0x1a9c07c03c81e00ea05b82c01520a0049024410c08003901c00d006102c0104070037,15,0x1ccc97411b925ba436853c0aa914fc2cec96312c1165a2aec54792c3⟩,
⟨4845,0xd20022c0e2031,9,0x6750c8a19e83270c6818ce20086f68c63⟩,
⟨4844,0x6c8b2ec0e005c02dc1520a004c824810c08002c00e8070031,40,0x1dc04bb053f12ed1db629d8975121723e647a08f30c6e18420bb8193878b151e4b0c55d92c713c22b2487012cc0d882cec6358c6918b6317096312c1165a200838590911bda318c5900d2e⟩,
⟨4846,0x364610107503041000790340160082037,7,0x3ed4396081725d2473496e90c1⟩,
⟨4847,0x364797608083c81820b7054828013208b02c00e806e031,26,0x9620a901dba2a1457312ee14ec4ba890b91f323d031b861082ee25ca4b8c7a786c418d6316c62e06b80d5020086f68c63⟩,
⟨1895,0xce808c02020e006082f81780b705482801320920430160062020,25,0x12ed0f1629f097312c4152a430097792ec0ece3d3c63490c218d61ae035408020e1642446f68c63164034b895992b5⟩,
⟨4847,0x6eac2020c104001e40b603e01e00ec06e032,6,0x7da8b11161a1c5436392dd⟩,
⟨4848,0xdebeea41fc0fc04001e40b603e01e00ec06e032,3,0x2bfc38a86c7⟩,
⟨4849,0x1b7bd916c8758e10107c030410007903801840b203e01e00ec06e032,23,0x471c8e007c40f5226bc39c09ad0f262b5c5880b0c25e03ec47d90aa921b44bbc49e097312b0438055e8ac9⟩,
⟨4850,0x1bd7d916b1c1c008003e81840b204901f00f0076020,6,0x49e052c111a222444186de⟩,
⟨4842,0xd403c81d40e805c02dc1600a90500264110037,7,0x427074c8e7823ea301860012ea⟩,
⟨4851,0xd916c874db9d008083e01d40e006082dc1600a9050026410007003501840b203e01e00ec06e020,37,0x45e094e13886c40daa17e82fe48fa921925d430b443d12f208901e5c5868b111dbe3ec47d90a8725ba29e055b0ae825e24ad47a7899c21c02b2496312c1258e4b3054486de⟩,
⟨4852,0x3601700b705802a41400990488238118037,10,0x5ff0d8f0e7a2fd05fc921723e647a06370c21⟩,
⟨4851,0x3645a41ce808c02020f607003041780b705802a4140099049021810007002c80f8078020,49,0xc77094e3a64263909d0f581e5c8e310ac15b42c4458692dd1da443687700aa914fc3ec07da0fb325e61e2c54792c315764b1c4f08ac921c04b3094b8f4f167631ac6348c5b258c4b04596870b212237b46318b201a5c4acc95a899c⟩,
⟨4853,0x3647ac708083a81c00c104001c00b203e01e00ec070037,27,0x24e44ab898c12e41eb03c809960e701e5c58692f00e202a105888fb11f603ec853e06de0f2c4b4896d12d4238c473496e90c1⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨1043,0x67404600f606082f81780b70548280124031,59,0x24f44b987250e342c3455b0b1121804b1c7d88fb01f6427e89620ac625864b943c592f523724b7486092d225a84bcc193832605dc4bd04ce07670e1642444ba05110d6a1aa035906b810044b186f692c118b8316c6348c6318d62cb45900bb807e0104c2a78f4f0d8834b895992b5⟩,
⟨1297,0x3757b22d6383f810007902c00f807803b01c00dc04001f,15,0x11d01cc07c40780140849e09620ed41c5439c11cd2372448c58892dd⟩,
⟨1359,0x6f5f755b7bda76c8b643a9b0f804001f00f107082c010007d03c81680b004101e00e006e032,18,0x1c90372101a24f02c60a420e6228b0529076a0ec22b5c96610e0238c1ca096311b9⟩,
⟨1359,0xdebeeab69db22d90ea6c3e010007f03f01f00f107082c010007902c010407c03c01d80e006e01f,21,0x86607660f002810a2c127829144b1076a0e702bfc2a7872825e046e45448796157a2b2496306d7⟩,
⟨1359,0x6c8b643a6dcd108c02000fe07e03e01d40e105e02e01520a6050026411608003c81c00b004101f00f007603801b80c404001f,37,0x12df09460b54256113a222e44748ff11b5236c46d08d992160e1e1d585880b0c0a9e4a2c362062a2598194c33f0c6318b631a855e8ac9150e1e5855490da0a22438096312c1⟩,
⟨1878,0x6d3b643a9cd36e7403e017808003c41c20b0054826412c08003c81980b0038,11,0x3fa07950bfb1fea30b46eb887a0eb228b05290edf⟩,
⟨1878,0xda76c87539a6dce807c02f010007e83c41c20b0054826412c08003c8160070037,10,0x7948ff5215221e8519889c0e6628e43ab0edf⟩,
⟨1895,0x1b4ed9081e40d2049,3,0x28b044d089c⟩,
⟨2420,0x1e40ea07403841920b805b82c01520a004c8258128037,6,0x90c11f425d435b06168dd7⟩,
⟨3000,0x46010007e83c41d00e507083201780a9,2,0x7338e78⟩,
⟨4851,0x458124022009,3,0x2002b8148⟩,
⟨1359,0x6c8b643a6dce808c02000fe07c03a81c20bc05c02dc1520a6050026412c08b04001e40e005801f00f007603801b80c404001f,50,0x28008fe0f8240d45528f2a03b24bcc519909d17701d9c43d097425be0b5439c113a22be445c88e91c7162046d88da11b323721d582a78edf15522a1c86d051125164ad4362062a258e4b30329867e0f2c20083d190e0157a2b2496312c1⟩,
⟨1878,0x37afb4ed90eb235379a211804001e40f107503841780b805902c01520a6050026813208c04001fc0fa03e01e00ec06401f,18,0x3d70a42148e28cc84e8e781ae447fc63b8c721b10129c22f04480f2e4a2c8e30edf⟩,
⟨4854,0xd646a6c46011007b03c41d00e7053022c092047010007c02a011,9,0x70001006000ba88fe206a3a4843492f3⟩,
⟨4854,0x1ac8d4d88c029011008003f41ec0f1074039c1600a60458160092044010007c02a011,9,0x102711943ca4196893703a44bd8979928b⟩,
⟨4842,0x1e40f107503a01c20b805b82c01520a004c8244116037,5,0x121723d04ba862f8c21⟩,
⟨4854,0x6f5f591a9b11804001fa0f607883a01ce0b0053022c0d206502c0124078038019008003e011,7,0x4bd81b9084e0b1828f08811162⟩,
⟨1359,0xd916c874db9d011804001fc0f807b03a81c20bc05c02dc1640a9053028013209604582000e005801f00f007603801b80c404001f,46,0xea883e11fc232881a90271e543ca40ec92f6146642749798bb810f425d096f82ee25d42c343ab0edf22c4448c88e0a8716224b7453c0ab615d0153c94592b3256a1b1096392cc0f2c318c62d90e015924b1896086d7⟩,
⟨1878,0xb805802a414c0a004c825812208b,10,0x6c78bfe17e4485c8f991e818dc308462d8c5c⟩,
⟨4842,0x46010007c83d81e40ea07082e0152099,6,0x76d109d20d63afc6ef1297⟩,
⟨1359,0x6c8b643a6dce808c02000fe07b03a81c20bf05e02e016e0a9050026411608002c00f007603801b80c404001f,13,0x6390a9e1d583a007470e881b103ee065325d4438096312c1⟩,
⟨4854,0x3e017e0be05e02000f105802000fe07d03c81780b004101f00f0076038,9,0xf2f154a2a8053b07c20f5c1d503cb8ad4⟩,
⟨3000,0x46010007e83c41d00e507082f01600a9,5,0xff51e522ee0854928b⟩,
⟨4855,0x3645ac703081740ac01d,3,0x24f026104c5⟩,
⟨4856,0x33a0f607402e016e0b0054829812c036,7,0x39fc73106fb242e48848ff91fd⟩,
⟨4857,0x1b22d63e68833811e08e038417808b03081780ba03e01d808003e011,9,0x16500100e6097b808a08bc129c63209cb⟩,
⟨4858,0xd916a6f3441f00b0047823810007e83d81e20e807082f01700b705802a414c0a004c825811608003081780b003e01d80d804001f,13,0x102711943ca419989370a7c4be497c02ee0eac4acc96612c6⟩,
⟨4858,0xd916a6f3442300bf058023c11c08003f41ec0f107403841780b805b82c01520a004c822c10c08003f81840b003e01d80d804001f,22,0x59b902d1fea3a487950aa50f8411d01cc0dad07a64be874c909d177048f89458b3a256643809630507⟩,
⟨4859,0x4600f207883a81d20a9,3,0x427476c8ed5⟩,
⟨4860,0x6eaf645a9bcd108c02000fe07b03c41c20bc05c02dc1600a9050026411608604001e40c205802080f807803b01c00d804001f,18,0x58692f625f4141c8e691c62372464c891911c16224b7494592fb21c04b1859d12b3⟩,
⟨4861,0x6eab6f7b4ed90ea734da2300bc04001f00f207883a01c20b0054826410007d03c8160082038,14,0x7f40f2a18283fd46168dd710f429483b387610ea82b5c922128b⟩,
⟨4862,0x6b235361f00bf04001e20e807082c010007f03c819c0bc03e,3,0x1f045300a64⟩,
⟨4863,0x369db21d4e69b446017808003c41d00e105802a41320790330184082038,12,0x1fd03ca860a0ff5185a375c43d074f14582948922128b⟩,
⟨4864,0xdebeeab753b7bda76c87591a6d11804001fc0f807903c41d00e105e02c015209904001e40c205802080f807001f,13,0x12fe0a0e2bfc5dc0a3314724bfc97e91cd23724a2c96392c1⟩,
⟨4861,0x3755b4ed90eb234da23008003e01e40f107403841600a904c82000fe07d03c81780b004101f00f0076038,16,0x148428b052907af25fc47048e391b423664bf43cb928b258e2a243cb12c1⟩,
⟨4860,0x3645a6dcd108c02000fe07b03c41c20bc05c02dc1600a9050026411608604001e40c205802080f807803b01c00d804001f,34,0x97d1191222e44748e391b7236846cc97f8a65213a2ee058612fd0a0e2c409800a8721b44bf097d92c725982a243cb0abd15922cec97510e0258c4b0459d12b3⟩,
⟨4861,0x6c841fc0fc07c03c81e00ea04001c80e005802080f0076038,4,0x14ca222c96f0796⟩,
⟨4862,0x17e0bc02000fe07903381780b003e,4,0x14b41f044c40a64⟩,
⟨4857,0x1bd7d916b1f3441a907083601780b805b828013208b04401d00c205e02c015808803e01d808003e011,15,0x25001c00dad1b140e505fc8bf425f247d48ff1219242c4b3c88e1123⟩,
⟨4857,0xd91668849423008003f81ec0e105e02e016e0b0054828013209204302000f207002c00f807803b01c00d804001f,43,0x301853b12f9185a375c427087a0ecc25f8177074f148a3a649740a2c14a44bf828391cd23722c4496e90da155229f897e12c725981e584010b3b164034b859d12b315762b2487012c625822cb4500070b⟩,
⟨4857,0x6c8b34424a11804001fc0f607082f01700b705802a4140099049021810007002c00f807803b01c00d804001f,41,0x8ca0f4c40705160f2a14c02a943e10797161a4be828391cd238c464c891911c25f62a1c58892dd14f02ad857412f925164b303cb0b3b164034b856492ea21c04b189608b2d16744acc500070b⟩,
⟨4858,0x4601a807903a81d00b805b82c0152088,5,0x109d1cf03a646000c06⟩,
⟨4860,0x1babd916b1f34419c07f038417808b04001e40d006102c014004001f,12,0x94e319097b89cb12fe14f84c405072372464c58892dd⟩,
⟨4863,0x1bd7da76c8816e0b00548280124091045821810007903401840b0050024810407c03c01d80e004001f,20,0x29200201cd81d8022624f0434097b12c41b849740988101246e48b112c725984b189608b2d⟩,
⟨4864,0x8003f81e40e206803381780b003e,6,0x8e391b30f82262052f0a64⟩,
⟨4860,0xd9166881fc0e105e02e016e0b00548280132092048821810007903881a00c2058024810407c03c01d80e004001f,43,0x117825183981b1e0f4c5ff0756223a3a648d98a5225d04c002838b1025fe2a1c86d12fc258e4b303cb0b3a18c6438055e8ac9258c4b045968b3b184247f88f3921723d031b862e0c5b164034b89598885⟩,
⟨1359,0xd91674046010007f03d81c20bf05e02e016e0a90500264124086040016007803b01c00c404001f,56,0x22600201e7016507304bdc22f04a718c8272c29f0507232645888918b1125ba2a0497e088510f43b3053b12fa242e47f88f411e718dc308431c92f914001c2c2a78ac921c04b189608c5c18b62ce85968b2016761b1069712b3256a1f7096392cc0ca61e5840107a3⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨4857,0xdd489283f817908003f81e80bc01f00f0076037010007c03a014,16,0x13963e1c586036115f612b088b8442162046d48da11b32372200822f06d7⟩,
⟨4860,0x6c8b58e17807f03e01d408003c81680b004902080f807803b01c00dc04001f,8,0xece2a1c39410da0a221e5896510e0⟩,
⟨4863,0x6eac4941fc08003f81e80bc01f00f00760320100074034014,11,0x3e1c58689cb0f2e2bec1b0844822382c4496e8802⟩,
⟨4865,0x6b235379760c804701c20b0050022007602000f8074028005,9,0xd1611942f94039828605dc0910045045e⟩,
⟨4866,0x3645b21d63e5d84942300c804001fc0f807a03a81c20d606a03201780b0052028011008003c816007c03c01d80e006e02000f8074028005,31,0x399c5860a3315521c3c05b0a6a1620446888b111c260229d843e072825f84be45438abd21b426dc56490e0259e4b303cb080225fe1b5c22f12a3⟩,
⟨4867,0x358d9760c804701c20b0050022007602000f8074028005,9,0xd1611982f94039828605dc0910045045e⟩,
⟨4868,0x1ac6cbb06401c20c8058028011008003c816007c03c01d80e006e02000f8074028005,16,0x11381ccc50f8ac1016c46d4221111a22304458981887c258c1e5822f06d7⟩,
⟨4866,0xd9165d84942300c804001fc0f807a03a81c20d606a03201780b0052028011008003c816007c03c01d80e006e02000f8074028005,3,0x4c089651304⟩,
⟨4869,0xd91668849423008003f81ec0ea07083041780ba05b82c015c0a90500264124087040016007c03c01d80e004001f,49,0xf8720f02c3057d879708842c4088b111c1a564c0c87192ca15d02bac98112ff0dae1bec22f0d961b200e502538dd71bb837686ef0bf217ec2fe48fa9221243248545de8e7618a64a8c9598b76003a2f1c5d78b6f23d02ee47a792dc⟩,
⟨4870,0x6d43642178073039010007902c0124070037,4,0x11381ccc5148759⟩,
⟨4871,0x37afbaada86c8b4da1fc08003f81f40ec07303901c20bc05c02dc1600a9050026410e08003c816008203e01e00ec070037,25,0x12f00e503e2453b0e87180c2ef490c11f41776375c43d130623724b1c9660bc716de2af456492ca258c4b0436b8aee⟩,
⟨4872,0x1bd6dd487f02f010007582f010007f03c8160070037,5,0xada16161da83878738⟩,
⟨4873,0x3591a9bcbb06402fc0e1050022010e08003f81e40e204101f00dc06201f,8,0x17d634605bf88fe05dc13b819306c4⟩,
⟨4874,0xa401a00b00500268124022005,3,0x42c0eb8057⟩,
⟨4871,0x364597611804001fc0eb07082f01700b7054828013208704001e40b004101f00f007603801b80c404001f,46,0x43d0ff52614232853b093720383cb879582d515524c2489d115f238e46d88d9930816204c1c96c10da0a224a2c951862a258e4b30329867e003a2dbc8f40bb90d8842a085910c52186431855e8ac925944b1896090cb⟩,
⟨4875,0x3591a9bcd1066032011c07083041700b0050026412c08801d808003e005,6,0x9808394094e2fc85fb12b3⟩,
⟨4876,0x6f5f757b22d63e68849419c07f03f01c20bc050025010003e01e00ec06401f,17,0x95212c626a42398e1f1c42272c6b704a708bc11a824204480f2e2c3458891c6⟩,
⟨4877,0xdebec8b5379a212508c02000fe07d03d81d80e106082f016e0b0054828013208704001e007c03c01d80c804001f,24,0x1ed43778574130c1f12363c7438bbd243047d0985911c252e4a8c966001d175e2dbc8f411ff17723d3c96512c6⟩,
⟨4878,0xfc04001f20f607082e016e0b00548280132087,9,0x1218177a47d07438bf91ed437785d78b6f⟩,
⟨4871,0x36459a212508c02000fe07b03ac1c20c105e02dc1520a004c821c0b003e01d80dc06201f,25,0x12dd156a4c3498386d72566153835c06b20d50200886290c3218c2b2454492ca258c4b048658796261c1b107a79297⟩,
⟨4879,0x19907b02e016e0b0054826410e036,9,0xe7f177a1bec90c122123e847c45e38baf⟩,
⟨1359,0xd91674046010007b03841820bc05b82a41400990490160076031,40,0x89e11786f604a7142c28545ac8bf617f24c3c500070b260e4b1896090cb2024431898291f916de2ebc5dc854f0d501ac835c054e10041e8c95a8f4f0d881f707a88f561e22138871a0413⟩,
⟨4869,0x1b22d2065d846010007f03d81d40e105c02dc1520a004c824810c08002c0104070031,41,0xa64145826203ac91b916224b7486d0aa914f029f843d0edb1d9829d897d121715764ba88f411e6159243806370c21258c0bb896092ed064e317062d8a8f165a2c8059d86c41a5c4b0c96392cc⟩,
⟨4871,0x1bd7dd5edfb643ac8d4de5d83f819008003f81e80ea070836c15a0a0044021c10007902c012408203e01c00dc06201f,13,0xeff14fc41e03b38b0d13101c3c39c13090e582c448dc91cd⟩,
⟨4880,0xfe04001fa0f407883841b60ad,2,0x77f9078⟩,
⟨4871,0x37afb22d63e9b72ec1fc0c804001fc0f807a03a81c20db06402b414008804382000f205a02c010407c03c01c00dc06201f,27,0x1f1439c0aff26201ebc5470a8a150e4b5c5548767113a1ca086d130710f44b0496392cc238c47349650abc157643803b491b9⟩,
⟨4881,0x1bd7d916b1c10007f03c81b80b405801f00e006e01f,8,0x127814084b107c10ed41ce08dc91cd⟩,
⟨4871,0x1bd7d916b1f2ec2300cc06402000fe07c03a81c20b7056828013208804382000f205802080f807803a01c00dc06201f,31,0x2e4868d8a7615521ca086d0b11262219ec177062f0d580c9098389b716b24380965128b25461b1096786661b2c36285a98ddc1bae2fe45d791b9⟩,
⟨4882,0x1bd704001fc0f206e035016009203e01c00dc03e012,14,0x1a58a230a0414144b1089c0f821da84c40738239a1da43ac91b9⟩,
⟨4883,0xdd56c8446019008003c81d40e105802b41520a0048821c0e4070,6,0x5c90d1b25f62aa455d128b⟩,
⟨4884,0x3755b50d9088c032017808003a81c20b005682a414009104382000f207002c0124070037,5,0x1306216a42ac9898769⟩,
⟨4885,0x1b7c0f806402000ea07082c015a0a0048821c0f207003501a40c8049,6,0x5c90d1b14fa28b844e0a76⟩,
⟨4871,0x1bd7d9165d846022d0c804001fc0f8075038416e0ad054828013209204382000f205802080f807803a01c00dc06201f,41,0x9620696288c404872e0e664c544dc0aba1a56438c98a0a8825b62c44989067b05dc1d6431786ac06482a6443e12c1258c4c1c3b4928b06ac1b103330d8a16a637706eb8bf923ea2dbc5d791b9⟩,
⟨4882,0x1bd7d646a6c3c0100070836c14007d030012408202000f8074022005,12,0x13e640c445988fe0982272c0c0008d00ae01ac881111c⟩,
⟨4882,0x1bd7dd5eb2353797611806402000f407903c41d40e106d82c015a0a9050021c0c0049020808003e01d,11,0x2e4868d82ee26242c3498812fb24e64a2c951801d⟩,
⟨4885,0x1bd7dd5edf3645ac7d4d86401fc0ea06b0350140091044021c100071034812408203e01b80c403e01d,24,0x16fe2fa447f00e50a0025003e10727115c2a385438a2c0d7c1afc44c889b0d884b3c966001d22de47349650b11⟩,
⟨4886,0x6f5f69daf6d6383581a808003f81f40e205802480f806e02000f8074028005,9,0xaf09862500281071c145804588e692ca⟩,
⟨4886,0x6f5f757b4ed916b1f53623008003d01c20db06b03501780ad050024410007f03881a00c005802480f806e02000f8074028005,29,0x85c11fc248012e80731062346049b88ca021a27cc77e0aa0146641ec7c30b071f0e41e0586931624e64a8c96792cc22c445bc8d612ca⟩,
⟨229,0x6f5f757b7cd916b1f4db97611806402000fe07a03a81c20db06b03501900bc05682a414008804382000c005802080f806e031010007c03a014,37,0x1021161a27cc07284c4126e27544a009200f841c9c4570a8e15162a285439316262a0bb81930aa9262421e896092730d884b3c96392cc003a45bc8d611c6239a4b288700b11⟩,
⟨229,0x6f5f645ac7cbb08c033019008003f81f00ea07082f016e0ad054828013208704001e00c005802080f8074037018808003e01d,27,0x2e4868d92fb05dc29f435603241532039455b0ae825a22d6456490e025944a2c36203941b2c36285a98ddc1bae2fe45b78baf⟩,
⟨4882,0x2300c804001e40f107503841600ad0548280122087,4,0x1724346c97d928b⟩,
⟨1992,0xd9088c032010007f03e01e40ea07082c015a0a9050024410e08003c01c00d403e,4,0x158029e03e41312⟩,
⟨4885,0xbf047816e08003f81b80bc03e01b808003e00e,3,0xf2c14607c1⟩,
⟨4886,0xc8038419e0b00500244110087,3,0x2fac68c0b7f⟩,
⟨4887,0xbf047816e08003f81b809e03e01b808003e00e,2,0x2801315⟩,
⟨229,0xdebec8b2ec23011686402000fe07c03a81c20bc05b82b41520a004c824810e080030016008203e01e00e8070037018808003e01d,27,0x2a009890ab721c62b345740b11262e240098b067b05620bb831786ac06482a6496092c601ca4c1c8e691230d882dbc33311f5⟩,
⟨4871,0x1bd6dd4edf364397611806402000f407903a81c20db05682a414008704001fc0f2072038016008203e01d00e006e031,18,0x3e28220238e46cc3878b0c063e4c401770aa926264a8c3620063003a199896e8738⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨4871,0x6f5b645a6dcbb08c033019008003f81f00ea07082dc15a0a9050026410e08002c010407c03a01c00dc06201f,27,0x46d48e48988261222749838738162043685740abc16b22b2487012ca258c21e896092c7259836585a98dd717f22dbc5d792dd⟩,
⟨4888,0x6eab645ac711806402000ea07082c015a0a9050024410e070,4,0x26262b2487012ca⟩,
⟨4884,0x1bd6d9088c032010007f03a81c20b705802b41520a0048821c10007903801b80d4058027812407c03801b808003e00e,13,0xacf150e2af496d0b10262e44748e391b326282a2096d92dd⟩,
⟨4884,0x37ac2300c804001fc0ea07083581a80b705682a414009e048821c10007903801a80b004f02480f807003701880bc04001f,20,0xed425888da89422392138c3e085000e702c4055c8a802624438c56692ce26281b10158867b⟩,
⟨229,0xd91668846010007f03d81d40e106082f01740b705702a414009e04c82480b004101f00e806201f,59,0x2a009890ab721c62b34574131410f824009631318262c0bb831786ac06482a6498392dd01ca28705d486fb094e375c6ee0d8a1b202fd85fc8b5323ea488490c9215177a39d83330c5323d04c385b78baf17722f1c5bb1305252e4acc7a786c40f164b0c96392cc0a9c1ae035906a8⟩,
⟨4869,0x1bab0fe05e02000fe07d03b017808003c8160070037,7,0x3e2456d0b0d0ed41c3c39c0b11⟩,
⟨4871,0x34800ae0560104062011,4,0xcea191418f831c⟩,
⟨4884,0x34800ae05601c4082031,4,0xcea191433d064e⟩,
⟨4889,0x37afbabda86a734da24a0fe04001fc0fa07b03b01cc0e407082f01700b705802a414009904382000f205e02c010407c038,18,0x43d074f1bae28a45fc8a0025fc4c3c3859305239a46e45d78b6f25944b189608b11⟩,
⟨4889,0x1babda86a734da24a0fe04001fc0fa07b03b01cc0e407082f01700b705802a414009904382000f205e02c010407c038,2,0x96e9319⟩,
⟨229,0x6c8b34423008003f81ec0e106082f01740b705702a414009e04c82480b004101f00e806201f,44,0x263214005888ab621b42ab0554931411fc4c5868802ee260e2aec56492ca23d04b189870b6f17724b0459d10cb218c430c86290b221503c0807286a80d7020c0945929725464acc7a786c40f164b0c96392cc⟩,
⟨4889,0x10006082f016e0b00548280132040,8,0x17722cc8917922d1bda1fcc4010f4f⟩,
⟨229,0x6c8b3a023008003d81c20c105e02dc1520a004c82480b0031,12,0x1ca153c95a87dc1ea23d5878884e21c68104c98c86c4⟩,
⟨1359,0xdebe6881b00bf05e02e016e0a9050026411603b01b80c404001f,22,0x144816402a00020045045e094647f88f90d6c25be0bb897a074025661b103ee0c6318b6317088e1123⟩,
⟨4890,0x37afb22d36e688494230075038417e0bc05c02dc1520a004c822c0f205901d80c404001f,27,0x47d45fc921907a64be81cc0ecc185a11a843d093c112425cc4ac099014001c2c2a791230d881f7096392cc1338438096312c1⟩,
⟨4891,0x8003f81d80b603e01e00ec06401f,6,0x8e407c4088614143ca046a⟩,
⟨4892,0x3645ac703c81680b2049,3,0x24f0445088e⟩,
⟨4893,0x36f9b4dd9169b44600ea05f82e016e0a9050026411608003f81e40b203c01d80dc06201f,27,0x48608fa12fa17f230b443d131c26364bec53e86390e704bd036b87400d881f7096392cc1338194c3cb0c5b18b8438096312c1⟩,
⟨4890,0x6c8b34424a11803f81c20bf05e02e016e0a9050026412408604001e40b203c01d80c404001f,40,0x1a4e36286d68bf417f247d490c921525f43b3061689b810f424f0449097312b02800385931d15742c4096e931a0d884b1c966099c164034b859d12b325a22cec8700abc15924b189608b2d⟩,
⟨4894,0x1b22d6385f823c08003f81e00c205e02c812407c03b01b008003e018,15,0x46c488386e90254054c52f87c407300a383c7879408d424f04468889⟩,
⟨4890,0xd91668849423008003f81ec0e105f82f01700b7054828013209204302000b203c01d80c404001f,40,0x8bc129c1cc0d8807a62fd05fc91f524324be87660c2d10f44c784c80a000e16153c8e6912316224b74574131a25d4438096312c116742cb45900b3b0d8834b895987dc258e4b30220099c⟩,
⟨4894,0x37afb22d36e5d83200fe07e03a41cc0e407082a414008804382000f205902080f807803b01c00dc06201f,28,0xe6c28a43b7010215a82bfc9848aa91d9c21e898e12f0239a46e496392cc003a1b5c9650abc25b02ae83880a761592438096312c1⟩,
⟨4894,0xd9169b72ec1fc0c804001fc0f407583a41c80e105e02a414008804382000f205902080f807803b01c00dc06201f,30,0x55493091d9c471c43d11b326381db898d873815a82c40585931e15741c4096392cc0dae4b288700abc15924b189608a7621643e2486190c6⟩,
⟨4877,0x36459a211804001ec0e106082fc1780b7054828013209202c80ec06201f,44,0x25ba4c34574131e218c430c62b8e761cf03a1c6030bbd25941b5c90c12c6261e47d09608bf923d02ee89870b6f175e2ee45e38b7626344a5c95192b31e9e1f707a88f561060153835c06b20d504c64362099c⟩,
⟨4890,0xd2065d81b00bf05c02dc1520a004c822c082031,15,0x2ff86c78db817e82fe490b91f323d031b861082ee064e317062d86c4⟩,
⟨229,0x36459d011804001ec0e106082f016e0a90500264124031,59,0x1c4055b10da155234407c482ee218c430c98a130718ae29d873b0e8717f42ef456490e025944860963130f23e84b045fc8bba261c2dbc5d78bb9178e2c8098d078b261a267007286a80d7020c098c928b252e4a8c7a786c41a5c4acc95a8f511eac3c442710e3408264b0c96392cc⟩,
⟨4877,0x1b22d6385e010007903401680b0037,5,0x96212781d983970714⟩,
⟨4894,0x34800ae05601c4062011,4,0xc8a19d418e8320⟩,
⟨2508,0xd646a6f48197611806401fc0f807903c01d20e607203841b00ae056028013c09d04d822010e078039018006201f,23,0x273064b8500171e2f9447f0d1a262c0bb898f0aa916222ad85741238248849b493986c41fda49e496512c6⟩,
⟨229,0x1b22ce808c01ec0e106082f016e0a90500264124031,74,0x71509ef20a6325c5c78be51a344c58177131e15522ae8388071413982b249650dd7258c3fb496090c521643b8c62b8a761cec39e06030bbd24304c3c8fa11e816a62dbc5dc8bc71b102c80253878b18c6286c257107e0f4637b44010fad1f563eb04178b1501ca48e0922126d24e649e47a786c41a5c4acc95a8f511eac3c442710e3408264b0c96392cc⟩,
⟨4895,0x1ba908c83f810007903901a80b003e01c00dc064016,9,0x76a148a1ce051191b716200ea0886910f⟩,
⟨4896,0x35399a207f03c81d40bf05e02e016e0b0054828012408604001e40e405801d80dc03e019,29,0x109a23fe2ca0595038805dc21e81ad02f508084c7c1da86d70e881f7054792c315784b189608b2d07f810604010ded18c62c8069712b3⟩,
⟨4897,0x6688230098045816003e008,10,0x40161009806b81fe0418100437b463183f0⟩,
⟨4898,0x1ac8cbb07c023210007f03c81d40e105b82c01520a0049021810007903901840b003e01d80e004001f,44,0x51c11d015087c211fc2a947908f2a1fea29f443d02ee14d41d6853b12e814a41d4c97f0a870a0e2ae88db911d238e2c4096e910d2212443c54792c3258e4b4459d88021bda318c5900d2e15784b189608b2d⟩,
⟨4899,0x23008b02c0064022009,6,0x40146010e20086f68c63⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨4896,0xd64674046010007f03c81d40e105f82f01700b705802a41400980490218100079039016007601f,34,0x43d0ecc06ee4be81c4121723fc47a08f38be205dc4c8c105932126442800385932025161f709638b2d18b631701fe0418100437b46318b201a5c4acc1f812b5⟩,
⟨4898,0xcd107e023210007f03d81e40ea05e02e016e0b0054828012408603c01c80d403e01e00ec06e01f,25,0x4a323fc12b06cb121616183dac5960f5e15022ba058812dd2216443c59d8c6318b62c8069712b315784b189608b2d⟩,
⟨4900,0x1a9ccd107e02000fe07b03c81d40bf05e02e016e0b0054828012408603c01c80b003c01d80dc03e019,25,0x109a23fe2ca0595038805dc21e81ad02f508084c881da87440fb82cb454792c307f810604010ded18c62c8069712b3⟩,
⟨4901,0x1baad9108c02000fe07b03a81c20b805b82c015209204582180f0061,25,0xdeb142c2854836121915ce41ac5960f5e15022ba094b929d16762a3c96192c72598318c63510e015924b189608b2d⟩,
⟨4896,0x36459d011804001fc0f607082fc1780b805b82c01520a004c024810c08002c00f007601f,41,0x87a1d980ddc97d0388242e47f88f411e717c40bb8991820b2642443c96e932514001c2c9921320252e4b1c9660b3a18b631708700ac9258c4b045968418100437b46318b201a5c4acc1f812b5⟩,
⟨4902,0x6c8b58e24a07f01e40b203e01e00ec03e019,15,0x2c401cd8399076a1b5c385893c140010bc21a842b15782b241fe0802⟩,
⟨4903,0xd916b1f34411e08c032415209804582240c005a02c80f803e016,18,0x146097202a024f0004038701760bb80d50c2604164acc1fe0418100437b463183f0⟩,
⟨4904,0x33a01a908c04001820bc05b82c014009204300dc040019,13,0x35f071047a88ff1219242c20086f68c63164034b895992b5⟩,
⟨4903,0x1bd7d9169b73441180548260116089030016407c03c01d80c803e016,14,0x43d132708420e6c89192c725984b1896083fc100437b463183f0⟩,
⟨2860,0x1baa0fc06a02000f607502e016e0b0054824810c078,3,0x2cb05740b3b⟩,
⟨4898,0x36459d011804001fc0f607083041780b705802a414009804902180b203e01e00ec06e01f,36,0x1d9821e897d0421264e0e6c96e8b2c2650287099103b50dae1d2c94b8f4f16742a3c96192c72598438056483fc10044c9896312c1165a37b46318b201a5c4acc1f812b5⟩,
⟨4896,0x6c8b3a023008003d81c20c105f82f016e0b00548280130092043020007803b,66,0x65d0fd81fe2294854388fe14be2a9455b02ba0f881e3c835828e089c1e508e691231d9811a858892dd10f424f0992898e1320108c215042e14001c2c991132613384c8092b12971e9e1f707ab0b3b16742a3c96192c72598317063512af21c02b2496312c1165a0ff04010ded18c62c8069712b307e04ad42710e34⟩,
⟨4898,0x6a733a023008c04001e40ea06082f016e0b00548280130092043016006e01f,18,0x97d0ecc041621e8994132108083d3c59683fc100437b46318b201a5c4acc1f812b5⟩,
⟨4901,0x6a733a023008003f81e40ea06082f016e0b0054828013009204302000f207202c00f806e01f,21,0x6d6236e4c7c8869322076a2a3c9618abc258c4b045968418100437b46318b201a5c4acc1f812b5⟩,
⟨4903,0xd4e69b73a194811804601e40ea05e02e016e0b0054828013009104581840b001f,20,0x10f43b301bb92fa0710485c8ff11e823ce2f88105932118b6317020c08021bda318c1f812b5⟩,
⟨4840,0x6a733a023008003f81e40ea06082f016e0b005482801300920488218100079039016007c01f,32,0x25d04bf85438507157446dc8e38b1025ba4434884910f264e280038593251e9e2a3c9618abc258c4b045968418100437b46318b201a5c4acc1f812b5⟩,
⟨4905,0xdd507e02000f607903a81c20b805b82c01520a0049024411608603c01c80e006a,8,0x23d4317c90c8a7d16582ae89688b3b⟩,
⟨4840,0x1a9cce808c02000fe07b03c81d40e106082f016e0b005482801300920488218100072038016007c01f,19,0x280038593272644443c96e932925d04a5c7a78b2d151e4b0c6f68c63164034b895992b5⟩,
⟨1705,0xd4e69b72ec23007903a81c20b805b82a41400910458120074031,11,0x4be890b8c261d9847a043d06a90d8820086f68c63⟩,
⟨1705,0x36459d011804001ec0e106082f016e0a9050024810c031,65,0xa7818be3d808f48b0d24001ea41c40393073a065c8e31123221e0ed458892dd0e164ca450004210848108c0fd06a913384ba017712ed064e1e2c99006b20d7010601fe0ac921c020089630ded2582318c5478b3a165a2c8059d92971e9e1b1069712b30fb83d447ab04e21c68104c96192c725980fc007292b5⟩,
⟨4840,0x37520fe05b82000f207202c00f8070037010007c032014,12,0x263e1b583e28738236e471c588110d2212443c1ad03b5⟩,
⟨4896,0xdebebdb58e26611803d81e40ea07083241740b805b82c015c0a9050025812208804381e40ac03c01c0080032010,12,0x19e1b884a00ba91ff63fe462582e61d982dd800e8bc7⟩,
⟨4896,0x1bd7d916b1f34426611803d81d40e105d02e016e0b005702a414009804382000f206102c010407801f,46,0x46d093c119414f827f80cf1a2c24dc47f06e216f24c585d491ea2442486490a85e801d639d8771887c10f44c801e982ee0416039c1ad0087009803b08c9911c221e4acc31512cf258e4b3005d801d07f810601f810e0⟩,
⟨4903,0x6bdb591ac7d36e6884cc23008c03d81e40ea07082e81700b705802b81520a004c021c0f206102c010407801f,39,0x4460075836e16f225888f50c510dc4250090c921517523fec7fc92fa18960b986898ecc07a60bb802d820b10f4039c1ad0087009803b095992c716ec2f1c05d801d07f810601f812c1⟩,
⟨4905,0x2fc08003f81ac0bc03e,3,0x1f085470a8b⟩,
⟨4906,0x11907b03a81740b805b82c015c0a904382000fe07903901780b004101f00f0070036010007c028012,22,0x1e98398175211bc1a086e2189602d853b0a1f0ea64ca497f11b7223a471c886910916ec00745e3870b⟩,
⟨4907,0x4001e40e807203881a80b003c01c00c8048014,5,0x766236829a81b6836c⟩,
⟨4896,0x3645ac7cd108c02000fe07b03a81c20ba05c02dc15c0a9050026010e08003c81840b004101f00f006201f,52,0x14c84c6c516093c148a258899586ac0dc44c4c5d491ea2442486490a85e81cec2a1c7718a9907a60bb802d820b264e039c1ad008700984ca82838aba16204b74990035625661b1031512cf25984b28870070b25d02af0564841807f802ec00e83f0⟩,
⟨4903,0x6c8b58e1fc0d405e02000fe07d03b01780b805802a414c08804001e40d406102c015807c03c01d80e003e019,20,0x88a1e502350a221278299057f8a4512c41b847c48988082c1d987438a7617fc301855e0ac9⟩,
⟨4908,0x1bd7d916b1f3a01fc08003f81f40f607603401780b805b82c01520a0048822010e08003c81a80c205802b00f807803b01c008003e019,23,0x24f006785350dc42fac5d491ea2442486490a9327178e1c2c9740abc1592448c8dc83d306b4443c05d801d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨4908,0xdebec8b58f9d011804001ec0e106082fc1780b7054828013008703c8160082031,74,0x91092151752019c371076606e4291451492fe0a0e2c4486d0aa915584c503c5932c1a20344c1e982ee00b60150105887a01ce0d68043804c01d847348dc910f25164a8c95986c425864b1c9660bc725942aec8700a941e0442a085910c3218c432c9900a000e164ba055e0ac908300ff005d801d07e020c035906b809c438d07888f561ea21f707a792b5⟩,
⟨4903,0xdeb6c8b58e1fc0d404001fc0eb05e02e01600a9053022010007903881840b005602200f807803b01c009003e019,20,0xaf2290056a0a1f16164c008db11b31d0e29d89938bfe180c2a5086190c60a0e2c4055e0ac9⟩,
⟨4903,0x1bd6d916b1f34423008c04001fc0f607583841820bc05d02dc15c0a904c021c0f205802080f806201f,50,0x56a132b16161b887a38ba924424854993878b26282aa468803d305dc016c02f820b01ce0d68043804c25164a8c9598f4f0d884b0c96392cc178e1ac89650a000e164ba055e06b808300ff005d801d07e020c054a0f0215744b7456490e0⟩,
⟨4896,0x6c8b58f9d011804001ec0e106082fc1780b7054828013008703c8160082031,43,0x2aa47970a6a14ec1d4c97f11b7238e443488493270a0e2ae858812dd26582a509900a000e164ba09458f4f0d881f707a88f561e2202ec00e883007f8138871a041807e04ad435c06b22594438055e0ac9⟩,
⟨4903,0x3591a6dcd108c02380f207503841740b805b82c015c0a905002441100870308120078020,14,0x5bc80eb23d4314490c921525f4344c766087a25824b1c5bb001d⟩,
⟨4908,0x1ac8d4de68833819008e03841780b00568280128091044018407803b010007c028005,7,0x31d850904a717ca4c0407592b3⟩,
⟨4909,0x1bd7d7b6b1f3442300c803c81d40e106482c015a0a9050022010e06102b0104032010,12,0x190129c4a00c8c1ff63fe45bc82e61a26007417712b3⟩,
⟨1992,0x37afaf6d646b1f34424a11804001fc0f607903a81c20bc05d02e016e0ae054828013008704001e00b004101f00f006201f,46,0x3e40a991ed428443560be5265803ac43e132d1e8e36405d491ea23fc488490c9216242a17a073b0ee3264e280038583b6076a0f4c177020b06b4021c02600ec2238443c94b92b30d8818a805d801d07f810601f812ca⟩,
⟨4903,0x23007c83c81d40e106482c01520a0048822010e010,2,0x7fe82e6⟩,
⟨4908,0x1baad90ea7334423008c04001ec0f207503841740b805b82c015c0a9050026010e078039016008201f,27,0x3d1c5d48f6b18962a0454c887a264e1c2c1da83d305dc082c1ad0087009803b094b92b316ec2f1c05d801d07f810601f80ae8⟩,
⟨4909,0x36f9b21d646a6f2ec2300bf04782000f907b03c81d40b805b82a411208704001fc08203e01b80c404001f,21,0x1317054223f881a8aa51d1a485484e8bc321583a1c7b58ede15520c981770b7516d44a5c3620bc7⟩,
⟨4910,0x8c81f40e406a03300f007003701700b0028005,7,0x2dc36b8a1f0440018c884910a⟩,
⟨4911,0x6f5b753b2111804642000f907b03c81d40b805b82a410007202080f00700370188050022005,21,0x7ae151c2a289970a65213a2c308560ada1ebc3dac76f0aa9063e0c70193129715744b748e0910a⟩,
⟨180,0x6f5b753b2111804642000f607903a81c20ba05c02dc15c0a9050024411008704001fc0f0072035010407c03c01c00dc062014,19,0x2d033d13130ccc47a86288b0c243248547af12fa15024a5c3620b76003a2ae857412dd⟩,
⟨4883,0x1bd6d916b1f4db97611804642000f607503841740b805b82b81520a004382000fe07802c010407c03c01b80c403e019,46,0x35d01d201c2043009b093c0a00141439902d526521f1452e86880cc402d002d087a264e4cb496086c40c544b1c966001f07f82ae88e3911d22ac44248af913a22180bb89978ae825ba2af056490e02594106005d801d⟩,
⟨180,0xdeb6c8b58f97611804642000f607503841740b805b82b81520a004382000fe07802c010407c03c01b80c403e019,15,0x2d054c8b6a26260bb899780bb003a10608700abc15922ba096e92ca⟩,
⟨180,0x6c8b58f9a212508c02000fe07b03a81c20bc05d02e016e0ae054828013008704001e00b004101f00f006201f,49,0x46f06e80e6005b80f307a628cc5d48b0c21582b687a38f5e1ed6312c5438a812652141c500070b016844748e3910a22124cb05740aba16204b743e4129725661b1096792c725982dd85e380bb003a0ff020c03f02594438055e0ac9⟩,
⟨1992,0x1bd7dd5ec8b58f9a212507f02000fe07d03d81d80e807082f01700b705802a4140096044021c10003e01e00ec06c01f,12,0x26183e243710f471b202ea4910921525f030185e3870b⟩,
⟨4883,0x1babd6409983f817e08003d81d60e105e02dc1600a9052828012c091044021c10007f038817807c03b,16,0x122223f83e113160f2e47a458692241f122ea47438e7f2186431896090cb⟩,
⟨1992,0x6f5f757b22d63e6884941fc08003f81ec0f007583841920bc05c02dc1600a9050025812208804382000f003e01e00ec06c01f,28,0x26183e243710f471b202ea48ff1221242c48545ff131315522ad876787c825982f1c96510e01592430c86311cd0a0e2c44500070b⟩,
⟨4883,0x7e02000f907b03841920a9,3,0x41ac7fe8ecf⟩,
⟨4908,0xdebec8b58f9a211804001fc0f607083041780ba05b82b81520a004c021c0f005802080f806201f,41,0x13140f162aa43e40ab615d04c4c68803b507a60bb8105887a06b4021c02600ec221e4a2c94b92a325661b1096192c7259802ec00e83fc08300fc096510e015923c0886580b40d641ae04180f4f⟩,
⟨180,0x3645ac7ce808c02000f6070830417e0bc05b82a41400980438160082031,39,0x287c44c889b13124424076087a15524c4c7630ae815744b7499610cb152802d09900ac921c04b2894592971e9e1f707a88f561e224b1c966001d10600ff01f812b509c438d035c06b2⟩,
⟨4896,0x358d9a212504601c20b805802b41520a6050026010e08002c010407801f,36,0x231c14f888b84c0015c233c46604a709fe323c646090016f24c588f50a0024321c2c5ff0d13076a0bb8105887c06b4021c02600ec256602ec00e83fc08300fc09630e76⟩,
⟨4908,0x2320b704001e40d405802080f8078037014007c032005,16,0xbb429a83ad00b607501ca436b03b5017644248cb910c0ed210608db910d⟩,
⟨4909,0x46410007903501840b004902080e0022005,13,0x8680226262050f832f0eb41d3c884915f22181da48db910d⟩,
⟨4906,0x8c83d81d40ba05c02dc1600ae054821c10007f03c81840b004101f00f0070036010007c028012,5,0x132a0a0e1da48db910d⟩,
⟨4912,0xd6308c023210007f03c81c20ad05482000fc079030816008203c01c00c4022005,30,0x3d30afe146c23307818f001df63ca47fa92fb10f82a00996832625161b108e0910a150c2ae4588110f0ed246dc88690cb15324b0496312dc⟩,
⟨4912,0xd6365d846011908003f81e40e105c02b41520a6050021c10007e03c81840b004101e00c403e019,43,0x28d85838afe148a2b684e584160ecc14f84828a6a09fe2a004801312262c47a890c8bfe16d40bb89980a8615724a8c362001d07f8432c54c92c1258c39d8884918f22161da420c11b7221a2c4088792dc⟩,
⟨4906,0x1ac6cbb092846011908003f81ec0e105d02e016e0ae054828010e08003c816008203e01e00c403e019,25,0x10e326602af4588132a14001c2c996076906ac1b103150bc7017600741fe041821962a6477192c1258c443c8db910d⟩,
⟨4911,0x1b2111804642000f607903a81700b705482000f007202080f00700370188050022005,5,0x132f15d02af496e910f⟩,
⟨4912,0x1bd610487e02000fe07b03c81d40b805b82a40fc07803901c00d403c01c00c8028005,13,0xb7146c2bf88560f5e1ed63b785400a8615722bac58812dc⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨3298,0xda608c040a10007f03c41d00e106402c015c0ad04801c80d4064,11,0x338880e102d1e523c005328a36143e496c942928b⟩,
⟨4913,0x37adba9dbd08c041220508003f81e40ea07083201600ae05682a413a09003901c00d403c01c00c8028005,12,0x1c463bfc56d0b0c06da02dc0798ce225f62a0054312a3⟩,
⟨4914,0xdd488c023210007c83d81e40ea07402e016e07203500f007003701700b0028005,9,0xa65265c427458610ac1ebc3dac94b910f⟩,
⟨4915,0x1ba911804642000fe07b03c81d40e106402e016e0b005702b415209d04801e00e407003500f007003701900b8028005,11,0x427476b0eda26642adc99886662212442896e910f⟩,
⟨3298,0x11804642000fe07b03c81d40e106402e016e0b005702b415209d04801e00e407003500f007003701900b8028005,15,0xdb456d00f31ed6338876f0a80150c2ae45759333252e442488512dc⟩,
⟨3298,0x1a6ccd108c023210007f03d81e40e105e02e016e0ae05682a4140098049024010e08003c01c808203e01e00dc06201f,46,0x6958ffb1ff227985ae8ca01e543ca47fa8a8024322adc5ff0ecc26262dc867104a701521b5c18f832608380bb8922128525164a5c95986c4178e02ec00e83fc0830432c54c8e7625ba443c8a7110d076a0fc050e074b⟩,
⟨4915,0x37ac17e09804781fc0f207803a816e08003901c00d404f01f00dc06202c014008003e010,7,0x2c4098b8ab90cf60ac454002d5⟩,
⟨4916,0x1ac6cd108c023210007f03d81e40e105e02e016e0ae05682a4140098049021c100078039016008203e01e00dc06201f,48,0x143e226444d803b00b421f0689893717ca3230253839a01521b5c356133312004c4898b11ea24322ff85b5033919c40d5895986c40c542f1c05d801d07f810608658a9925824b183330e76221e471c88e9109227444301da83f0⟩,
⟨4916,0xd63668846011908003f81ec0e105e02e016e0ae05682a4140098049021c100078039016008203e01e00dc06201f,31,0x388c7c384a70e2c02a43560a7e1dbc3dac5740abd21c6439086e90db26684a5c95180bb003a0ff020c10cb15324b0496312db25ba443c1da83f0⟩,
⟨4916,0x6b1b34423008c84001fc0f607082f01700b705702b41520a004c024810e08003c016008203e01e00dc06201f,16,0x260169c1d006e01580298c99a03b50c54007c00e841807e044a889e9109⟩,
⟨4917,0x37ac266118082440a10007f03e01ec0f207503841740b805b82c015c0ad054827412008904381e00e407003500f0070014,15,0x2ea462586e225f64cc45400aeb156e2dd800e8bc725ba2db85b912dc⟩,
⟨4918,0x9983f010007c83d81d40e805d02e016e0b005702a412c087,6,0x7a38ba91ed6312c5bb0bc7⟩,
⟨4917,0x1bd613308c041220508003f81ec0f207503841740b805b82c015c0ad054827412008904381e00e407003500f0070014,7,0x427476b0eda266c4cd45b71297⟩,
⟨4919,0x2660db04781ec0b7054821c0bc03e01d80cc04001f,5,0x3d307302ea423786e2⟩,
⟨4913,0x1bd6d63099846020910286d82000fe07c03d81e40e105b82c015c0ad054827412008704001e00e407003080f807803b01c008003e014,28,0xf4c2c3051b08cc1e063c0077d8f291fea4cc499b850725f62c405400a8615d62adc945801d21962a6496092c625ba44748e092dc⟩,
⟨4919,0xd63099846021d0ce04402000f907b03c81d00e105e02e81700b705802b81520a004e824810e061010007c022008,26,0x47c090003000a187028c761a4e35b85da8b801422285850a90601b2c4cd88358f6b1ec6495886592c110f84c4c94b92c6⟩,
⟨4917,0x37adac6cd10998460209102850022010007f03d81e40e105e02e81700b705702a4140092048021c100078039018408203e01e00c403e019,31,0x427476b0eda266e4cc48ff1221242c48545ff1335094e022802a832608380bb895986c4178e02ec00e83fc0830432c54c8e761dc64b049631117⟩,
⟨4903,0x353426611804642000fe07b03c81c20ba05c02dc15c0a9050024410e08003c01c80e006102c013c07c031010007c032012,44,0x7629d8440805a08fa4cd843e07c207a64c9c588028e05182adc55c867b05622a0016a92970c54007454c866625ba443c8e3911d221244e88860339262447a890c8bfe16d42f1c73b0ee321964b0436204ff⟩,
⟨4903,0x1ac6cd1099849423008c84001fc0f607903841780ba05c02dc15c0a9050024810e080039016008203e01e00c403e019,47,0xa3824202c218f02f8864609cb094e14f898189050d584c9c27f8900262c47a88ff1219242c2ff85b5133506ac1b105e380bb003a0ff073b0ee325824b18887911d2212445c88510ff22184538886918f22164ca89598a00⟩,
⟨4903,0xd6366884cc24a11804642000fe07b03841780ba05c02dc15c0a9050024810e080039016008203e01e00c403e019,40,0x135a00ec29f0885161829f87c38ede14ec016850a85071ed621e47b48b1015d02af487190e421ba436c993929725460d5800e83fc21962a6496092c6231e442c96d92dd221e4ca89598a00⟩,
⟨180,0x6c8b3a023008003d81c20c105e02dc1520a00490160082031,39,0x1f0c2838b1025b42a1c567932714001c2c99a132a238e442488793201dc62a6486592c1258c02d035906b810604acc7a786c40fb83d447ab0f1109c438d020983f001ca4ad45e386a9⟩,
⟨4896,0x12584600b003800f8064028008,4,0x77606640d78453⟩,
⟨4903,0x6c8b58f976125878035019008c04001c20da05d02e01600ae054829813a08702c00dc03e019,20,0x13ea3fec172887a1dc639d85ff020b05dc03089900081076a105096392cc017600746f68a1b⟩,
⟨4906,0x35e9ac8d63e7404cc24b11808a436c1a80c806302300f607082e81700b705802b81580a9043816003e019,41,0x10172054230c46508cd00603ef443d0b7217fc259073f894617520a9c1db03d30b1206600d7805505f20bb85cb1012218c430c85412c118a83b8c91c125025664ad49638b76178e02ec00e8453⟩,
⟨4916,0xce038419a0bc056828013a094,3,0x31d864d0e1d⟩,
⟨4919,0x6b234da0cc06400900400140088038010005,5,0x30119421e896092c7⟩,
⟨4903,0x6c8b58f9d012588c04521b60d4067032018c08c04001ec0e105e02e81700b705702a414008702c00c403e019,49,0xa7808323b8053f03200c5e2a6499b9334054e066017c8d900b120bb85d4932016d42db81058bfe25f63b307440e760ccc3c08995070b264e49cc95986c425982f1c05d801d08a61e8c4d4907e1372129c25712b525942aec56490e0⟩,
⟨4906,0x3f810007e83ac1c209d,4,0x1c46420486190c6⟩,
⟨4920,0xd916b1c3f011908003e41ec0eb0708368152058,5,0xa7620d626248361313⟩,
⟨4920,0x6c8b58e23008c84001ec0eb07083681600a904e81fc0b0019,30,0x5558f2e14d429d83b30aec08322b5c574133816184ca88500a89216442a054a128b252e4a8c9650abc159244248db910d21b44b7488790e0⟩,
⟨4903,0x6c8b58f9d012588c045221d0d4067032018c08003f81ec0e105e02e81700b705702a414008702c00c403e019,63,0x386082e0b0c15d025485588ab002182bc049001d7151c2a2c545087a044018bc194832005dc2aa45b5020b25f630d453b0bfe1d1039d83330c51267043688af91a916204b748861109221e4c9c55e0ac921c04b2894e92a325661b1096392cc16ec2f1c031801d0f4626a483f09b9094e12b895a9221⟩,
⟨4920,0xd63092c36c19c08c03d81c20bc05c02dc15a0a6050027412c058024808003e0190088038010005,9,0x13341198364001806fb0b12020499000bb⟩,
⟨4921,0x6b183c0100070837814009d0300144092011,5,0xe1d119827cc1968937⟩,
⟨4922,0x52022006802c01400920200088038010005,3,0x1dc0bf01d7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨180,0x36459d011804001ec0e106082f016e0a905002480b0031,68,0xdf60ed46c8028c266827544661339065a4ce887f915f223a4430884933805f20bb843e0b6a16dc082c1588c3514ec2ff833c0e881cec1e2877192c1258c4c9c8f511fe23b6485c91084a7246048c4917122f245a286c25707a30fe6200805a127325663d3c36207dc1ea23d5878884e21c68104c1f800e5256a00745e386a9⟩,
⟨4903,0x3645ac7d36e74049423008c04001ec0e1054829813008702c80c403e011,34,0x5ae0f2e1fea3b385548ab626262dc84dc087a1278108c21a819b035806a802a832625164a5c36212c7259802ec00e899c2594438056483fc083020081f812b5⟩,
⟨735,0xd916b1c49423008003f81c20ba05702b01520a6050024410e08003c816407c03c018807c032010,43,0x30385eb8fc72092409082c02df218642a04f80f7426282d301730d1313701c2c3c5887a127828009930424085e10d42159238248849cc94e92a30d884b0c96392cc13384b288700ac9083020087718b6a⟩,
⟨4923,0xcd1092823009802c812403e014,6,0xd5042303f4106040103f0⟩,
⟨4924,0xdebec8b58f9a20f004001c20d005b828013005901f00f007603801b808003e005,17,0x9a912a4388470f895913e0129c065839b143802a436b83b50e9602ec1f8099c⟩,
⟨735,0x3645ac7ce8092846011808003f81ec0e105e02e81700b705702b01520a004c021c10005901f00f006201f,49,0x46a073024f04c8042a085c0f4c50007c80e164cf03c5931422462aa496e8ab615d02d3017313131a2621e816f8b6a05dc4c9c7719273252e4a8c95986c425864b1c9660bc713384b288700ac907f81060401133b017600741f812b5⟩,
⟨1992,0x6c8b58fa6dce8092846011808003d81d40e10548298140098043816406201f,16,0x5cc2dc8177087a264e4acc36212c725982670870133b017600741f812b5⟩,
⟨4903,0xdd56c843f010007b03c81d40d805481e00e406a,3,0x41ac5740a81⟩,
⟨4924,0x3645ac7d3667404941f808c04001fc0f60750384152098040016407c03c018807c022005,38,0x8d791a20dd219bc52f82a10f881e3c1470794239a448c58892dd264e11a849e0990033606b00d5132601040154192031f064c02ec4ce12ca21c02b241fe041810040fc095a8a99⟩,
⟨4888,0xd916b1f4d99a212508c032011808003f81c20ad054828013009104381e40b204f01f00f006201f,24,0x22460a3096e82b1263007d027f062f0d5806a849e1326085e10d421586c4017600741fe041810040fc07810666⟩,
⟨4865,0x1ac8d4de9b334419008e038415a0a0048822006202000f805001e005,10,0x2539301191818bc5f102b105844acc3620666⟩,
⟨735,0x6c8b58f9d012508c023010007b03841820bf05e02dc1520a004c021c0b2031,69,0x45f094624f00758d90035806a837d8484076a07d01e783d3051c0a3098085002246447058892dd264e4c6047f131623d447f8910887c2432485890a82e60bd02da8177133c15321f2073b0f0205be4cec35906b808300ff0401129725663d3c362062a0fb83d447ab0f1109c438d09660bc7017600741f812b513384b288700ac9⟩,
⟨1992,0x1ac8d2065d846021d0d406402000fe07b03c81c20d805d02b81580a9053028013c09d04d821c0f0072030012006201f,15,0x27307670c0626262dc885910a810f44b046288ee3252e1b109638b76⟩,
⟨735,0x3645ac7ce808c023010007b03841820bf05e02dc1520a004c021c0b2031,55,0x3b8053c0a7e064018bc54c82ee10f42da897d8c3517fc3a2073b06661e041f208f51217087648c4917922d094e26a4210878b0fe6286c257107e13721e8c4180ded05be2aec56490e025944acc7a786c41ea23d5878884e21c684b0c96392cc07e04ad45e3899c⟩,
⟨4865,0x6ea41fc07202b015007c03c01d80c804001f00e8048022005,9,0x794068e2c40223111a222c447022f008a⟩,
⟨4888,0x1ac610e87202200e806c032414c096044021c0a002000f8044018008,8,0x17ac240009c02a1030c05f800f801d⟩,
⟨4865,0x1ac6cd1099846010007f03d81e40e106c03241780b705802b815a0a9050025810e08003c01c80e006102b01500a003e01e00ec07002000f8050022008,35,0x4cc487e90fc22044c6003688cc2668129c980924406ac4acc00e8bc723fc485819c8aeb26264a5c76610cb1b201b885d49221242a17a05b90e760c544b0496312dc⟩,
⟨4865,0xd63674049423008c04001fc0f607082f016e0ae05682a414009804382000b203e01e00c403e011,37,0x7c3239a2c4496e8ae8159a4c041e98990124810dc21a870b032e066c0d601aa0104015419203260d882f1c4ce12c107f81060401131310f84cec05d801d07e04ad49631297⟩,
⟨4865,0x358d9d012508c023010007b03841820bf05e02dc1520a004c021c0b2031,41,0xb800dfa0fec5f582e61a260bb898091ea2442486490a85e816e421f035906b807f84cec40112b31e9e1b1031507dc1eac138871a0bc7017600741f812b51338432c73b0ee325824b187888f51⟩,
⟨735,0x1b22ce808c023010007b03841820bf05e02dc1520a004c021c0b2031,55,0x29f85678aea156c3da85548f4725f61bec4a2808206401080212041f05dc10cc43e0b6a16e42db874405e8242e488c3f889a90c5e41f84dc87a310604c0473b06661dc62a6486592c1258c0b7c94b92b31e9e1b103150f511e22138871a03f0256a00745e3899c⟩,
⟨4888,0x6eab645ac712508c02000fe07b03041740ae05602a40b203e018807c032011,21,0xec6264e2ba099307960f162aa4983832625164a5c96192c7259826709650ac921b443803590802⟩,
⟨4913,0x1ba9d4e69b44941f808c84001f20f607083041700a904001fc0b203e01e007c032012,22,0x1e9039d140013d83d4842316182b6819f087a1ec03da8989899c221e471c88e9109238244281fe0802⟩,
⟨4924,0x92840a08003f81e40e405901f007c032012,13,0x7c4073c1ce01da870b0a0a280019e8435238e44741fe0802⟩,
⟨4913,0x1ba9dbe6c8753824a0fc04642000f607083041700a903f81c80b203e018807c032012,15,0x2a1c54c90cb1dc04cc48358ae826781ac835c08021338442496e910f⟩,
⟨1992,0x6c8b58f9d011804642000fe07b03841820bc05d02e015c0a9053028013c08702c80f8062019,45,0xa8715323c08770087a0f9041ac98991ea242e2ba0918922f245a129c19e84210f161fcc50d84ae13721e8c4180ded26622c4086d0abc15924380965129706ac4acc95a86c409c44b0c96392cc1338442496e910f⟩,
⟨4913,0x69b023207902c810407c03c01b80c405001f00c8048022006,15,0xe900980ac014c60cf41cd06d706480c7c895113d22120ff020c03b5⟩,
⟨4913,0x6a6b2ec24a11804641c20c105b82b41520a004c021c0f205901f00c403e019,29,0xc8c17f82de41730d1305dc4cc48f512190bd02dc8385887c1400109021a83561e9e1b103150bc7003e00744ce10cb258239d83590802⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨4924,0x92823207202c812407c03c01d807c032012,10,0x1cd06d7076a1c2c500033c084644241fe0802⟩,
⟨3298,0xd63668849423008c84001fc0f607082f01740b805b82b81520a004c024810e08003c01c80b203e01e00c403e011,24,0x266a28003858ce210e84cf01ab12b307e02f1c4ce110f2212442887f910c229c4434771833906484b049630802⟩,
⟨3298,0x6b1b34424a11804642000fe07b03841780ba05c02dc15c0a9050026012408704001e00b203e01e00c403e011,18,0x76f106b14fc2ba05678acd19c40c9894b899c25b64b7488790cb15324b049630802⟩,
⟨4915,0x353424a11804642000fe079038416e0ad054828012208704001c80b204f01f00f006e03100f8064024010,26,0x356133c266621f098902e61338443c8e3911d221244e888610cb153219981fe080223d448642f40b6a1cec18a896086c4⟩,
⟨4917,0x6ea83f01000798360170078,3,0x2ba07b490e3⟩,
⟨3298,0x6b1b34424a11804642000fe07b03841820bc05d02dc15c0a9050026012408702c80f806201f,47,0x4c02d383a00dc02b005319333076a1c2c500042310f80b9899a8900262c47a890c85e816d40bb867113310d641ae020c0802252e0d589598f4f0d8818a81f8001f003a267096e910f225444f488490cb1cec3b8c96092c6⟩,
⟨180,0x1b22ce808c02000f607083041780b70548280124031,53,0xa7e1dbc2b3c1900ae806781090177043310f82da861a85e81d10485c3f8862f20fc26e43d1883019c439d83330ee31532432c96092c60f904b6c96e9109221e0b7c05a0bc70d520d589598f4f0d8818a83ee0f511eac3c442710e3408260fc007292b5⟩,
⟨735,0x36439d012584601fc0fa07c03c81e0080039016007c03100f8064022005,40,0xdd221a03e0829612222404466822700da46c88b4017e044a4ca4194831d064047348bb110215522c4496e8ab615d00a9c1de83b608321c2c0cc01a10102015417c87a3137208b422980bb⟩,
⟨1705,0xe403a01c20d806482c01520a6050024410e010,5,0x11ea24320b9c6030b6a⟩,
⟨1992,0x6c8b58e17807f03f010007903401680b0038,9,0x97f15fe24f056a09620ecc262055e0ac9⟩,
⟨3298,0x6c8b58e0fe07e02dc10007903401680b004d022010007c03c01d00c405002400f8064028010,27,0x1f042348a300e704ba02bb86d40dc423841b682d815a844e88e38b10161846e08db11b4236646e43e4045310042af05648419⟩,
⟨2549,0x6c8b58e0e106d0364192060,2,0x4fa8ffb⟩,
⟨3298,0x1b22d63e9b446011807f03f01c20da05e02e016e0a9050027412208704001e40b405802000f807403100f8064020005,53,0x9d513de4c004e58a1f04c415dc47082d8227445a88b18b100924192c3dc11b6236846cc8dc8ce20f9029d854a06a905cc27d44650b481a2621e802d805400be01689900419248849cc362062a258e4b302570a1b100402ec5e390e015782b245b512c1⟩,
⟨4913,0x6a734db9d012587a02300fa07c03c01c20c805d02e01600ae054829812208702c007c032005,20,0x216431447f68e761cf02ff8603121723d047985cb070b08284c8002d087a18c637b405d8b6a⟩,
⟨4915,0xdebed4364224b08c03981c808003f81f40e206c034016007c037012007c032005,13,0xa470af828a438e046900be0d6899003b50828114c05d91cd⟩,
⟨4915,0xd90eb23537a40cbb092c46011807f03e81f00f207803841b00cc06482e015c0a9053028013c09d04382000fa078039016007c03100f8064020005,34,0x49008d01222240480b070b266616405ff121723d0273053b10a81e042d8c35482e624881b106f68a1b16d42c4496c11ac25ba2ba068982ee11c223285548ab6⟩,
⟨3298,0x6c8b58fa6dce808c02300fe07e03e01e00e105e02e81700b705702a414009e04382000b004001f00c4032005,34,0x4fa93331690344c9988b0d15d0338896092790d8826e450d878b0f464b0c96392cc094e12b85e38b6a05dc0b7c56490e025943dcc83f129d1004138895992b5⟩,
⟨3298,0x6c8b58f9d011804601ec0e106082f016e0a905002480b0031,57,0xd2c18f2369c8ff103e207e40f05c28b80242c2de45f10bfe0fce323073b078a1dc633885b502ee05be2b2487012ca1e9e1b103ee0f1107e0039458a8fac1f561e8c7b9907e1eac3d4494e8fad094e12b82710e34003c2f1c5900c631bda200841780b4082634b895992b5⟩,
⟨4913,0x6b184cc24b0f003e81c20d806b828013a04c,8,0x13de40bc80b902a1c3a23344660a1b⟩,
⟨4915,0xdeb815409a02400a0044010005,3,0xa8087006d⟩,
⟨4913,0xd6367403c011808083e81ec0e106082fc1780b705482981400580188064022005,65,0x133818964be053b01d5021821f07fd8901266223349999162128e25c496e89a8156e0b7c5678a7e154e2ba81db03d308321624540070b03300684190008100aa0be47a786c40fb83d5858a8fac1f5626e483f0c631bda129c25704e21c684ad405d90cb15323b8c15886780f144b0496307a3100420bc7a88f11⟩,
⟨3298,0x36459d011804601ec0e106082f016e0a905002480b0031,48,0x2640016820a087c0e16344c1748b790fce32305b502ee26621e2877192c1258c33889398f4f0d883c443d18f7320fc3d587a8929d1f5a129c25704e21c6802ec00f03f001ca2f1c5900c631bda200841780b4082634b895992b5⟩,
⟨4913,0x1bd6d916b1c4962050bc03f81f80fa07c03c01c20da05802a414c08704001680b0019,27,0x2d704fa8ff616e421e854c8a9414d4227453b070b0f901c3c20c8aa916202c3057410da15782b2487012ca258e4b3050d92dd⟩,
⟨4920,0xd4d674049623008c83f81f80fa07c03c01c20b805b82a410e08002c00f806202f00f8064028011,37,0xc0c1ff63fd85b9087c12e21d684bf87660ed426a03858ad415524ba020c8b1016182ae855b8ab921c82b3c53f0a8006400be44dc907e236e443496d92dd221e432c54c92c1⟩,
⟨3298,0x1b22ce808c01ec0e106082f016e0a905002480b0031,70,0x8558d27202a31e46d38c7b23fc40f881f903c170a2e0090b121505d62de45f10bfe0fce32305b502ee267019e073b078a1dc64b049631331236e4434884910f19c449fc7a786c40fb83c4458a8fac1f561e8c4dc8f7320fc3d587a8929d1f5a129c25704e21c6802ec00f03f001ca2f1c5900c631bda200841780b4082634b895992b5⟩,
⟨4913,0x6a734819a212588c02300fa07903841b40d805702a414c087038812007403100f8064022005,13,0xb5c1d983fd85b9087a0c5e3c08385831d263c0c8004106c4⟩,
⟨4920,0xdeb81f40d80680328134048005,3,0x15f00880a47⟩,
⟨2508,0x1b22d7a6b1f4dba40cbb08c01fc0f807803841780b805702a414c0a004f027413608704001f40f006002d016409003e018807c020005,45,0xc0e1f8e2f5c4b2096f12781ef852f0a29267016405ff121723d023844e608ca14ec42a07810b6316901aa41730d1310f44b0491c12440d884b1c966099c25b02aa455b0ac921c02c448e692dd15d04b285b502ee⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨2508,0x6c8b58f9a211804041fc0f607083681820bc05d02dc15c0a9050027810e05a02c810007c03a018807c032005,55,0x25bc6d3103f0f7c2e145c0121916f219ec5f10bfe0fce19e06460e760f143b8c4e60b6a05dc4cc48e6910f161a2c4496e8aa915d02ad821d84211592438096512b31e9e1b1058a8fac1f5637b450d878b25864b1c96609a91ee64a747d684a7095c20085e3899c⟩,
⟨4924,0x6bd353426612588c01f40e106d02c01520a604381e40b2019,10,0x5ae0ecc1fec2dc843e043a0848267086592c1⟩,
⟨4924,0x6bd353426612588c02020fa07083681820b805802a414c08703801680b2019,16,0x18183fd85b9043314f02b3c53f0aa715d44cf07d60fab1338432c54c92c1⟩,
⟨4924,0x35e9a9acd1092c46010107d03841b40c105c02a414c08702d016406202f00f8064022005,22,0x55a833d159e29f821a12db25ba442488780820e164cf0540032006ac4acc3620fac1f56432c54c92c1⟩,
⟨180,0xd9167404600f607083041780b70548280124031,65,0x10ab1a4e405463c8da618f647f881f103f170a2e0090c9216242a0bac5bc8be217fc1f9c6460b6a05dc4cf033c0e760f143b8c96092c6139826706710bc7164000782538f731352318c257107e13721e8c6f688021f5a3eac41780b407e0039493f929d1e9e1b1069712b3256a1f707a88f561e22138871a0413⟩,
⟨229,0x1b2311804001ec0f207503981c20b8054826410007f03501780b003e,13,0xa1e25fc292455b109d25d44b5086111b90f86473496e90c1⟩,
⟨229,0xd91ea6f48224a11804001fc0f6075038417e0bc05d02e016e0b0054829c132080038016008203c01c008003e011,31,0xccc29f08ca13962c2458512f60f162b9096210c021c2039453e04fc0a0e280038587441d324a2c94b92a30fb82c448c991b9238c473496e90c1⟩,
⟨2508,0x6c8c4940fc07502000fe07902c010407803801700b002400a,23,0xd2c112095d13641e5c50007ab0f5c25fc3858a3a0ed41c3c3aa0a45102e2c343a911c60ed246e496e90c1⟩,
⟨3298,0x34da24a11804782000fe07e83d81e20e807083601780ba05c02dc1600a9053028013a099045817809003e01b008003e011,25,0x102d11fe21e872682a1185a41ec1460bf415e00f4c8f98afb25f047fc7c38c611c4631dc6c41273253a4a8c6318c5b⟩,
⟨3298,0x1b23d36e68849423008003f81fa0f607883a01c20d805f82f01740b805b82a414c0a004c822c1000790330160076038018808003e011,26,0xa9828e0730002022f008a094e33882838a000eb21c2c50f054f0f2c1b103ee10c216224470891876923724b748608c6b⟩,
⟨4854,0x36460fe07502000f206602c0104070037,9,0xa4b0ed41cb039c0b112372473496e90c1⟩,
⟨3298,0x3647a6dd20e68849423008003f81fa0f607883a01ce0e106c02fc1780ba05c02dc1520a6050026411608003c8160090038018808003e011,12,0x1fd030507950ff5185a21ec3c58ce224884a2c3620a65⟩,
⟨229,0xd91e68849423008003f81ec0f207082fc1780ba05c02dc1520a004c824810c08002c0104078038018808003e011,53,0x7c215f62a946f60f2a1a58284450b0a151bb837686710759143c13f02838a000e164bd8532909e177027305550aa815761da457312ea25160d583ee031c063e318c11a0c6a21842c448dc91cd25ba430407292c1165a0c9c6358b201a5c4acc19306c4⟩,
⟨229,0x6c8f34424a11804001fc0f607082fc1780ba05c02dc1520a004c824810c08002c0104078038018808003e011,40,0x49c117813584a7139623285830f871f042c3c4e6078b14f82b909620a952180438486e90db01ca447058892dd218243089608327046831ac5968b20252e4a8c1ab0d2e25660c9818e031f⟩,
⟨3298,0x6c8c49423011204001e40f107503841740b705702a4140099049021c10007f03c816008203c01c00b8058012,17,0xd2c262037706c50d9617f22d4c4e60be118a64a8c5bb0bc7175e2dbc031801d⟩,
⟨3298,0xd9189284602240bc04001e40e105d02dc1600ae054828013209204382000fe079038016008203c01c00b8058012,13,0xa64149826204048a761e5c2a506710aaa25b22aec3b4928b⟩,
⟨2790,0xd9183e01e4078,3,0x42a05728ae6⟩,
⟨3298,0xd91eb1c49423011204001fc0f807903841740b705802b81520a004c824810e080038016008203c01c00b8058012,7,0x2b9867111b916224b7486d12d4⟩,
⟨229,0xd91eb1f34424a11804001fc0f607082fc1780ba05c02dc15c0a9050026412408002c0104078038018808003e011,29,0xb0f1610273053f8b11152a2b908518c532182430886010ab218a3388031930e177200745bb00e5063e0c70193129725460d5895986c4⟩,
⟨2508,0x1b2312508c035010007f03d81e40ea07082e016e0b0054826411008002c010407c01f,17,0x4f71400292c3858a640e7026204048a7625f42b989750b112372473496e90c1⟩,
⟨3298,0x3647a9cd3689283300ea07082fc16e0a7050026411008003f81e40e406a02c010407001f,17,0xa1e0e9e4bf843d05071bae28005fc870b1b701d103ee10c22372473496e90c1⟩,
⟨3298,0x6c8f29024a11804001fc0f607082fc1700b705802a4140099049024410c08002c010407001f,31,0x29905258988101229d86030ce215c84b1c54a90c021c22b144e6121723e646e48f40b1125ba31b886090c218b8316c6358b2d16404a5c3ee0c21⟩,
⟨2508,0x3757b2312508c02000fe07b03c81d40e105d02e016e0b005702a4140099048821c10005802080f807001f,29,0xa5b25d24bd839606fb1b202d4c8fa92211554486490a93121398314c6108b76178e2ebc8f40bb9239a2aec3b491b925ba2b989871297⟩,
⟨4882,0xd91eb1c46010007f03d81e40e106082e816e0b005702a4140099048821c10005802080f807001f,25,0xa64149826204048a701554344085910a81528273096c8abb0ed246e458892dd15cc436894592d410604c387a79297⟩,
⟨229,0x3647ac7cd108c02000f6070830417e0bc05b82a4140099049016006201f,48,0x14fe29c058412e90e1e1bec9109215177a46e473b0b1125ba2a5457210a318a6430486110c01e8c42d485590c526242ebc5dc8bc716ec338817700e5252e4a8c7a78d2e25661f707a88f561e2220c02a706b80d641aa098c86c4⟩,
⟨3298,0x23007903a81d00d805c02dc1600a9050026412c088,4,0x23ea48645fc92fa⟩,
⟨3000,0x6d43647a41cd108c02000f2078838417e0bc05d02e016e0a9050026411608003f81e40b203801b80c404001f,20,0x146829145dc076e0ede225443d8c2d19c41e2c39c054f0e801b104ce11b925ba430497d8c6b⟩,
⟨4882,0x37afb24d36e9043e010007883a01c20c805d02c010007f02f01700ac05402400f804001f,17,0x102d11fe3ca815d0aa5051c11383c7879408d424f43c592c710f621e889191cd⟩,
⟨4924,0x23008003c81e20ea07083601920b805b82c0152099,14,0x84c0fd31fd048547948f2a25f430506088ff5185a491094592fb⟩,
⟨3000,0x6c8f4839a211804001e40f107082fc1780ba05c02dc1520a004c822c10007f03c81a80b203801b80c404001f,9,0x12c415101e2c5dc054f13384b748608c6b⟩,
⟨3000,0xd91e9b74839a212508c02000f207082fc1780ba05c02dc1520a004c822c10007f03c81c00d405901c00c404001f,20,0x262422484b98958131c2640500070b17704cf097d8a7c25161b103ee12d213384b748608c6b⟩,
⟨4882,0xdd589281fc079035810407c01f,6,0x500070b09ee1cb08e692dd⟩,
⟨4924,0x1b00bf05c02dc1600a9050026412208b,12,0x17fc363c6dc0bf417f2485c8f991e818dc308462d8c5c⟩,
⟨3000,0x3647a6dcd1092846010007f03d81e40e105f82f01740b805b82a414009904582000b204101c00c404001f,15,0x2ee09890ae625d41f7098d0b11218231ac19302ee2678267036212b3⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨3000,0x3647ac7cd1092846010007f03d81c20bf05e02e81700b7054828013209204302000b204101c00c404001f,48,0x154a3ca83c78ff51d9c26a843d0940112425cc4ac099014001c2c2a7878b15c84b109638a7a152a4300870906820f82b1482d8bb8064c0bb899e11cd16224b7486090c2263431ac5968b2025164a5c3620d2e25661f70969099c⟩,
⟨229,0x1b23d63e68846010007b03841820bf05e02dc1520a004c824806201f,39,0x1c407c48ae621b4431886190c518a229d873b0e8717f42ef490c130f23e847c45fc930e16de2ebc5e38b761770267007286a80d7015384181319252e4a8c7a786c41ea23d5878892d4⟩,
⟨229,0xd91eb1f34423007b03841820bf05e02dc1520a004c824806201f,38,0x388071415cc43688628c5114ec39d86030bbd24304c3c8fa11f117e42dbc5d78bc71b102c802538c63095c37b44010fad1f5820bc58a80e51e9e1b1069712b31ea23d5878892d4⟩,
⟨3000,0x36462300d403c81d40b805b82c015208804001fc0e406a02f016008203e,10,0x525880925fc29d854112fa2372473496e90c1⟩,
⟨4878,0x1b23d36e68846010007f03d81c20bc05c02dc1600a9050026011608002c00f807801f,56,0x49013242518d8f180029d84048a4b25fc2a10989887a258e43845dc04fc0a0e28001bb070b00b6015007603b500100d680ae8388242e47f88f411e717c40bb8991820b26424a5c95192b318b63170588910f223846e48e692dd218231ac1fe0418100437b463183f0⟩,
⟨751,0x1b23ce808c02000f207083601820bc05b82a414009804902180d406001f00c403e011,39,0x3fd44f88b1713aa475814612fa23fe054097d8388001029f01778082064c0ce49398f4f224610601da93280e16280088792dd218231ac1fe08021bda318c5900d2e25660fc095a86c4⟩,
⟨4925,0x2300bf04001e40f107503841b00b0054828012208003f81d80c003e,9,0x7c1154a275479509f125f6346c939928b⟩,
⟨4926,0x3647ac7d36e6884940ea054826012208904001e40d4064030012007c01f,20,0x158e2878963838310f406a8613020b2184443c8a191b925ba430420c0802076a1c2c50003f0⟩,
⟨751,0x6c8f58f9d011804001e40e106082fc1780b7054828013009204301e40b2031,52,0x14ca292c7f6876e1cf03b3453b0bfe180c4cf840a8a7c267a0bb8177873826501d103858a002624109021a8aee24f23d3c36207dc165a43085888f56221e46e48e692dd218231ac1fe04e21c6810601f806b8100437b46318b201a5c4acc95a899c⟩,
⟨751,0x6b1f3a023008003d81e40e106082f016e0a9050024810c031,30,0x84f0eda1d7e41ac57302ef252e4308635899c261c1ac835c08021bda318c5968b201a5c4acc07280b409c438d07ab07dc08261b107a792b5⟩,
⟨751,0x358f9d011804001ec0e106082f016e0a9050024810c031,53,0x7c4073c1ce01da870b0a0a28004d5043512802a10218042c1ed22a5486010db20d041f082d82ef13384c3835906b807f84734891880216224b746f690c12184318c6358b2d16404a5c7a786c41a5c4acc3ee0f5625a40fc007280b409c438d020992b5⟩,
⟨4878,0x6eaf6479a211803f81ec0f2075030416e0a904c021c0f205802080f806201f,34,0x3710ba906e44884525921525fc2ee02838a000e160ed41e9805b04161da41ad004c26241ac835c03fc10603d3c36200bb003a2c4488791b9239a4b7420c83f0⟩,
⟨4878,0x6eaf6479a211804001fc0f607903a81820bc05d02dc15c0a9050026010e07902c00f806201f,21,0xbfe1cec485c628820b245e48b499007f310044c387a786c416ec2f1c05d801d221e4b7420c83f0⟩,
⟨4926,0x6eaf64797611804001fc0f207583841820bc03c816008203e018807c032005,30,0x52613001012141c5380a0015584b64688070b15760bb89828769010e1ae0418128b25462c4488791b925ba106454a10c3218c428485910a8⟩,
⟨4926,0x6eaf6479d011804001ec0f2070830417e0bc05b82a414009804381e40b0031,37,0x70f15d81c2c58682e9265447a802a820b094e48c499004ae0fe6200899f10c6261c106495192b31e9e1b103ee0f511e22138871a00bb003a0fc095a8b111eac443c8dc92dd⟩,
⟨4918,0xdebec8f3441f808003e41ec0f207503041740b705702a413008702c010406201f,19,0x3b7499b0abb0e160dd81da83d300b60d6802606b208300ff07a786c4017600741f8110f⟩,
⟨2693,0x36460f907903a81d20a9,4,0x15762a3476e8a85⟩,
⟨4918,0x1bd7d91e6883f010007c83d81e40ea06082f01740b705702a4140098043816006201f,12,0x150a3a2090b8c51245e48b43f993361e9e1b105bb0bc7⟩,
⟨4927,0x1bd7d91e6881e40f007303901900c105d02b815809803f81f40b004101f00c403e005,29,0x6af0f841e5c3c593140a0e2ab096c8a0015761c2c1bb03b500b621ec1ad004c01d81ac835c041807f820c005d83f0221e47188e690a1⟩,
⟨4928,0x8741f20f207083681b2092,3,0x349c82a9060⟩,
⟨4926,0x6b1f3a023008003d81e40e106082f016e0a905002480b0031,53,0x4140df64c805b7020b17fc3a1c7a38f6a2680485c910922f245a41f83f98802267e2c347d78ec6216442a0781133626262b9899f110f16224b7486d128b252e4a8c7a786c40fb83d447ab0f1125a82f1c05d801d05de0fc007280b409c438d020992b5⟩,
⟨4927,0x334411807b03a81cc0e405d02e016e0b205802b8152098043816008201f,20,0x1cec2ff8629121524442ea837d870b076a0f4c105835a009810601fe0b76178e02ec00e83f0⟩,
⟨4926,0x358f9d011804001ec0e106082f016e0a905002480b0031,40,0x8281bec9900b6e04162ff873b0c51242e488c91687f10fe6200899f910f25ba43047a310b5215641f0862933e1e9e1b107a88f1116ec2f1c05d801d05de0fc007280b409c438d020992b5⟩,
⟨742,0x3647ac7cd1092846010007f03c81d40e105802a414009804382000f205902080f807801f,42,0x47f0d18085227c428289d50e5613b8544087c14f82aec173133d06ec0bb839c005b00aa082c38581aa14004c4821a842b15dc49cc959899c162246e48e684182676443c96e90da25a802ec00e83f0⟩,
⟨742,0x3647ac7cd1092846010007f03d81e40ea07082c01520a004c021c10005902080f807801f,6,0x8358a8515cc0b9894b899c⟩,
⟨4925,0xdd5ec8f34424a11804001fc0f207583841820bc04c02000f205901e00e003e005,32,0x15b43e243b7071014e02ab096c8abb1a200dd8177073800b6015438581aa140010d494592a3256602ec1f80b11221e46e496e90c3218c428485910a8⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨742,0x6c8f58f9a211804001fc0f607903841820bc05d02e015c0a9050026010e05902080f806201f,47,0x263850007ac0e161e5c05c878b26282ab096c8abb158e4b1c5868ada10f421ec7630f601ed44c4c573133d2142432c85910a81e040b9899d86b20d701060418128b252e1b1005d801d07e02670588910f238c4b7486d12d4⟩,
⟨4925,0x36479d012588c043a1a808c03c81d40ba05c02b81520a60438164062019,26,0x1900a7c0c5e2a6406902f908320bb85730b6a25f63b345428bfe1d1039d83330c5121844acc95a86c416ec00743d189b9⟩,
⟨4929,0x6eaf6a3ac7d36e7404961a80c803f81f80fa07903841740ae05602a414c08703c8164062019,30,0x98f0aac05d22aec3858ac00e201db87670a76180c2dc83c5887a25864b1c2148aec15a81090215841915dc1b1058891b925ba1e8c4dc8b0d⟩,
⟨742,0x3647ac7ce808c02000f607903841820bf05e02dc1520a004c021c0b2031,50,0x4102ee0df62da85b70bfe1d0e3d1c7b50ae62682428499510cb218c42c88540f02267a47a890b9221094e48c4917922d095c1fcc40102e6221e4b7486d129725464acc7a786c40fb83d447ab0f1109c438d096a03f0256a00745e3899c⟩,
⟨742,0x1ac7ce808c02000f607083041780b70548280124031,50,0x3e2039e0e7007d038586b807f806a850008020a0a26e44d511cd2246443c21a841912802c4496e8aea086010b08608f692180436c834107c20b64314173099c267c02ec00e82ef252e3d3c3ee0f5625a40fc007280b409c438d020992b5⟩,
⟨751,0xd90e74049617808c03f81f40f807903c01c20a9053021c10007f03e81e40b003e018807c032005,16,0x242e47a060302e914ec082c16f870b0ecc4c803b4870f0d8802ec20c8ad4⟩,
⟨4926,0xdd5ec8f5919a20e403f81f80f007503841b00b0054829814008704001e409003e01b807c032005,22,0x98b11ea11fc486443e04ee180c1aa45b50a7c14ec0bb83e2871001041ce09598b110832443c8e692dd⟩,
⟨4929,0x1b23d4e690334424b11804601f40f207803a81c20da06c02b81520a6044821c09003a018807c032005,8,0x14f84cc454c82ee10f42da85b912b3⟩,
⟨4930,0xd91ea734819d012588c02fc11807d03c81e00ea070836015c0a9053021c10007f02400f807003100f8064022005,12,0x26520ef453e01972662015417c92b508a61e8c83f00bb⟩,
⟨4926,0x6eaf647ac8ce8092c4600fe07e03c81e00ea07082e81700ae054829814008704001e40b203e018807c032005,26,0x90b933d23d04798174934226821c2c99f1244256a1b107b9907e253a2c4420c910f239a4b744ce04240f164b0c96387a3⟩,
⟨4929,0x6eaf3441c807f03f01c20d806482c01520a6050021c10007901b807c032005,9,0x6a914ec0bb838800822566106488792dd⟩,
⟨4913,0x6c8f539a40ce8092c46017e08c03e81e40f0070836015c0a9053021c10007f02400f807003100f8064022005,13,0x7c315760ef455501972662015417c92b508a61e8c83f00bb⟩,
⟨751,0x1b23d63e74049623007f03f01f00f207803841780ba05c02b81520a6050021c10003e018807c032005,56,0x2302888555034a15762990560076e119429d85a406a905dc4cc47fb070b26822dc843d12c121962a5099f078b25864b1c2148424085e10ac4ce02ef15a847348dc910f08322c3458892dd15cc4368922035625661b1096a12ca0f4626e47b9907e253a129c25712b5⟩,
⟨229,0xd63e7404600f607083041780b70548280124031,52,0x128010ac3ae876614e02b508dc8a7c08322c3496e8a9515d4430486110c0216a42ac834105b218a0bbc5e38b20003c26a8631907e137237b44010fad1f563eb04178b1505cc0fc00728f4f1a5c4acc95a87dc1ea23d5878884e21c68104c96900b4⟩,
⟨742,0x6c8f58d9a211804001fc0f607903841820bc05d02dc15c0a9050026410e05801f00c403e005,31,0x4c0c19204a707280bb85fb0b53139847d435406b80a9c20c090c91e826322ef45b78baf17724acc7a786c41cec3b8c88e12dd2182432c96092c6⟩,
⟨742,0x3647ac6cd108c02000fe07b03c81c20c105e02e816e0ae054828010e05801f00c403e005,10,0x5731336261c0b9894b92dd2182432c96092c6⟩,
⟨751,0x1b23d6367403f4101070830417e0b7054828010e031,43,0x13b8480070b262c0ba43f38b6a05dc0c80317878a161c1e8c5868a7c150820087d68fab1f5820bc58a92b3256a3d3c36207dc09c438d054c8bc70ccc3b8c7888f5116223d588e692dd2182432c96092c6⟩,
⟨742,0xd91eb1b3a023007b03c81c20c105f82f016e0a9050021c062005,30,0x99e9217245a1fc43f9907e10604c041f80bba13380b9895a8f4f0d881f707a88f561e22138871a0bc7221e4b7486090cb25824b18177929d⟩,
⟨1705,0xd91ea683f010007983841820bf05e02dc1520a004c821c0b0031,32,0x11384ba450f06fd0eb2488443e06a80d7048546eb8ae426322ef45d78bba1e9e1b1054c90c2178e39d87718f111ea246e496e90c1158a430086592c1⟩,
⟨1705,0x6c8f5359a20fc04001ec0f3070830417e0bc05b82a414008702c00c403e005,30,0x20a06fd26402db81058bfe242e488c3f8880201764cfc1f806a91e9e1b105e38e761dc63c447a8910f25ba430486592c120f842ac85a8f46⟩,
⟨180,0x67404600f607083041780b70548280124031,44,0x17fc2dc890b887c0fe210904180a8426020fc07b48bba13381aa483e02e605de443c96e8e76178e00788608ee3165a2a6463690cb25824b1807280b4252e4a747a786c41a5c4acc95a8f511e22138871a0413⟩,
⟨229,0x37560fe07002dc10006102c00f8076037018808003e011,13,0x7c4079611d0146028e054a150428391cd2326448c58892dd⟩,
⟨742,0x1bd7da76c87539a6dcd103a01820bc05c02c81520a6050026412c08b03c816007c03b01b80c403e005,28,0xeb221e85198c2d1cf02fd86b911f323fe31dc25184a701144b7c8dc91232238316c2a706b80d5020086f68c6305dc1d5836212b3⟩,
⟨751,0xd916b1c1fc0ea07002000fe079030816009204101f00f007603801b808003e011,10,0x8c891b70a824bf01978aee0a0e4c6c39c06de⟩,
⟨742,0x1b4ed916c874db9a20fe04001fc0ea07403801820bc05c02c81520a6050026412c08b03c81840b003e01d80c403e005,49,0x5da25fc02d88cb11c71310446888c111625f202286cb0394094e2fc85fb11f524323018616887a05de1ce02838b1005cc18a896392cc15782b2496312c10a9c1ae035906a810041c2c8488ded18c61b7817712b30c721d583620653⟩,
⟨1705,0x37afb4ed916c874da1f008003f81e20ea05802000f206102c010407c03c01d80e006e032010007c02c00e,20,0x14a41d847908ff212c423f849e087a09fe140497e028c073646e489192c725984b189608aee⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨742,0x1b4ed916c874db9a211804001fc0f107503a01c00c105e02e01640a9053028013209604581e40c205801f00ec06201f,44,0x148a176897f076a261a472c8da91962242447c146039905de1ce02838b100d5205400b2000805cc4a2c951862a15782b2496312c10a9c1ae035906a810041c2c8488ded18c61b7817712b30c721d583620653⟩,
⟨1705,0xe806502480f007003200e8044010005,6,0x1b8002800d602f0079810d⟩,
⟨742,0x6c8b34423008003f81ec0f207003041780b705902a414c0a004c825812408602c00f806201f,64,0xf2e110c5860b10223c448c144815002c80020354845e094e28cc9798c7721582b6843d0f5e1ed637609938ae805cc4bec5438aa921b4039431c82ee0dbc194c3ab12ec252e3d3c3620b3b1674278454792c3258e4b3062d8abc15924b189608b2d0a9c1ae035906a810041c2c8488ded18c62c8069712b3⟩,
⟨742,0x6c8b3a023008003d81e40c105e02dc1520a004902180b0031,57,0xc6f126e47a8177054124320c9c2838b2c0f16463c58812dd2648442c887932526440fc017307400e8e1d1038586b20d70153855e0ac9212220089630ded2582317062d8c6313c22ce85968b20252e3d3c3620d2e25664ad43ee0f511eac138871a041301684b0c96392cc⟩,
⟨2508,0xdd589283f810007f03d01c00bc04001e40c205801f00e004001f,16,0x1f0e2bec58689cb0f881c3c2a207380a0e47348dc919316224b743859091⟩,
⟨2860,0xdebedf3645ac711804001fc0f407903a81c00ad05482000f205802080f806202000e8050022005,21,0x53812fe25dc57f8eff25f64bdc4e5824a15520234035832625164a8c36212ca15782b244fd911c⟩,
⟨4844,0xd646a6f3441900b004701c00b0056828012208804382000c205802600f004001f,10,0x27f854111fc24dc5bf8b7917d203ac465001d⟩,
⟨4865,0x6f5f75224a0fe04001fc0f405e01f80c204101f00f0076032010007c03a014,9,0xf8715fe2bec26389cb08900d8422f111c⟩,
⟨4900,0x1ac811806402c010007903c41d40e005802b41520a0048821c10006102c013004001f,9,0x4ff1164150468c8d17126e2e4897d928b⟩,
⟨2860,0xdebec8b58f9a212508c032010007f03d01e40ea07002f016e0ad054828011008704001e40b004101f00f0070031010007c03a014,30,0x35f9311261a4c041b186ac15524c9096092ec05dc2cb036b00ae2372464c88e12b30d884b3000e870b21224b2855e0ac921b427304fd92a3⟩,
⟨4865,0x23011204001fa0f407883a01780b00568290138090,9,0xca719103ca463e0f031dfe4a2c95191dc⟩,
⟨4881,0xdeb6ea76f9b2111808902000f407903a81780ad054827010007f03c81840b004101c00dc06202000e8050022005,13,0x111b237009283878b0c26024bec554806b064c0ce43620e76⟩,
⟨4901,0xdbe6c8446019008003c81d40e005682a414009104382000fe07603801840bc05801f00c4040010,16,0xcf60b543e0913a238e46408c68541126e2e4897d8aa925161b103150666⟩,
⟨4913,0xdd4edf364224a0fe04001fc0f407502f010007903b01c40b004101f00f0076037010007c03a014,7,0x28b052d881513102a1c97c8796⟩,
⟨4926,0x7002000fe07603881a40c205e02c00f8062020,6,0x8e3918d0f82150435f86ba⟩,
⟨2860,0x6c8b58f9a212508c044810007f03d01e40ea07002f016e0ad054828013808804382000f205802080f8078038018808003e014,30,0x9948220238e46cc4c4133e266219e899282ee26221ce02838b10165843684e612a32566018c00e91e80e16424433304a725942af056489fb⟩,
⟨4881,0x6f5f645ac707002000b004101f00dc06202000f8074022005,11,0xa9414605410780140497b808d13f644708919193⟩,
⟨4901,0x3645ac70c8058023c0e0058028012208804001780b003e01b808003e01d,9,0x28c05840f005f592f7126e15102a089fb⟩,
⟨4881,0x6f5f645ac7cd107e032010007f03d81e80f207503801700ad054828011008704001e00b004101f00f006e031010007c03a014,23,0x3dac540896a16221404283932515324b0497602ee262202b88c9912322384acc36212cc003a4b2856489fb⟩,
⟨4929,0x23008003e41ec0f407903a81700a9,5,0x109d1dac3b687b59297⟩,
⟨2860,0xd916b1f34424a11808902000fe07b03d01e40ea07002f01700b705682a414009c044021c10005802080f8078038018808003e014,11,0x4b74574131116584b2894b91e80e1642442539341⟩,
⟨4881,0x1a6c08e010406202000f8074022005,2,0x192008a⟩,
⟨4930,0xd916bcc1c007f030017c0a801f,5,0x99e1288141428109fd⟩,
⟨4930,0xdd5ec884941fc0bf05e02000fe07a03801a80bc04001e40d405801f00e006202c014008003e010,19,0xb5489b86bf0cf6287c3e092fe26842550522896213101da839c09cc16221c2c8488769⟩,
⟨4931,0x1b4ed9085e010007902c0124070037,4,0x14581ccc3ac8767⟩,
⟨4932,0x7c032010007883a01920b00568280122087,2,0x68a0b92⟩,
⟨4913,0x6f5f645a9a12508c032010007f03d01e40ea07003641a80bc05682a4140099048821c100079030016008203e01e00e0064031010007c03a014,36,0x12c40dc84a100740e620910998845e0d582aa49a20dd61d9821f09a18abd13fa27fc94586c40e1642445438aba26844c4488e001d239a199831512a30ed246e454c92c1⟩,
⟨4930,0x6b1832016008e03801600ad050024411008704001840b003c010007c03a014,11,0x150427f893712002de45bf8c8f17d22330057001d⟩,
⟨4913,0x6f5f645a9a12508c032010007f03d01e40ea07003641a80bc05b82b41520a004c824410e08003c81800b004101f00f0070031010007c03a014,5,0x13310dac1c2c84891b9⟩,
⟨4933,0x8743b019007c03801b20d406782c014c0a004b0244110087,8,0x1fd63f8c689013817d62dfc00f801d⟩,
⟨4934,0x1babd6308c032011c08003e01e80f207883a81c00d906a02c015a0a9050027012208701e008003a014,18,0x58684c11dfe0920706807320c423307f58d171a282e4897d926124ce4a2c951801d⟩,
⟨4913,0x6f5f645ac6cbb092846019008003f81f00f407903a81c00d906a02f016e0ad054828013809904382000b004101f00f0070031010007c03a014,22,0x97f845e0dbc1ab0554934615d02ad899889dd13fe4d0817713112326447095186c4003a2dbc96092c6⟩,
⟨4935,0x37ada6c12508c02000fe07903a81c00bc05682000f205802080f8078038018808003e01d00a0048022005,33,0x3470f280f0057f0ef507482b504b1109d0b6a1ccc39b076114ca287c57d8ac1016c46d489e84422234446088b045e0dbc4c4419212a30e16424454c92dc⟩,
⟨4936,0x37adba9dbe6d3b643a9a0f805e02000b0056824410007f03c8160070037,13,0xa5b155228b06838a76148a21f058609880ed44d0c3878738⟩,
⟨4936,0x6f5b645a9a12508c02000fe07a03c81d40e005e02b412208003c81800b004f01f00f0070031010007c03a014,24,0xcf61f0431791c725f246cc9a405000e702a1c5880aba157a27744ff928b25461b1038590910ccc2a6496092dd⟩,
⟨4937,0xda66b1844811c07002f01600ad052028012208804382000f206102c00f0070032010007c03a014,11,0x3be851b0c7c016c323c8c888cc268402b800e91e8⟩,
⟨4938,0x6deb591ac611808902f010007903a81c00bc05802b41520a0048822010e08003c81840bc05801e00e006e032010007c03a014,21,0x132411a22a002a2054114b61ccc8c70a23016c445c88d1349150c00748f40e7615324b049630769⟩,
⟨4937,0x36f9ac611207c023810007e83a81d00e005e02c015a0a4050024411008704001e40e006102c00f0070032010007c03a014,9,0xd0c14fa23309a480ae003a2a6496092c6⟩,
⟨4937,0x1bd6d646b184602240bc04001fc0f207503801780b705682a4140091044021c10007903081780b003e01e00e006e031010007c03a014,26,0x97f0a1f238e44589a4933e14ec291458609880ed41c3c39c0b1015724d2855d06d60ed24a2c3620e7615324b0496312dd⟩,
⟨4935,0x1bd6d916b1b2ec24a118089043a10007f03e01e80f207503801b20d405e02dc15a0a9050025811008704001e40b004101f00f0070031010007c03a014,23,0x4d088c89117236e46d09a484ff269024009a282ee268e49841ab06c4259800745e391e80e16424496092c6⟩,
⟨4865,0x1bd6dd4edeb4d823011204001e80f207503801780ad05482700fe04101f00f006202000f8074022005,16,0x16181e5c980844225f6445822f06de15004c44192032606721b1073b0a99⟩,
⟨4936,0x6deb58c22408e03a81c00bc05b82c015a0a4050024411008704001fc0c205802780f8078037010007c03a014,19,0x2a004888efb262e31f0161111d238e323c5f4918d11984d08057001d23d02a6496092c6⟩,
⟨2860,0x36459a211804001fc0f607903a81c00c105e02e816e0ae054828013208702c00f806201f,62,0x5401324120a23442a20541231c445c9a40900268a0bb89808ab50a0e27fc5668b1015d02bac9a392dd26622a6496092c616584d046c50d960728129c5fc8bf217ec47d490c9215177a39d8629926125664b305bb001d178e2ebc5b791e817723d3c2a706b80d641aa0385909110604c6436212dc⟩,
⟨4865,0x7c02000f107583241600a9,2,0x7670f2e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨4900,0x1b22d6386402c011e08e03801600a0048822010005802080f8076037010007c03a005,7,0x4bdc1b0850108bc4c9405e09fb⟩,
⟨4900,0x6f5f6459a211804001fc0f607903801820bc05d02dc15c0a9050026410e07902c00f806201f,64,0x25e01ca07c48a761d0e2fe85de921823e82fd825393240f160bb898a032615564c0443d130625b0436898286d62372464c891911c25164a8c95992c3258e4b3000e8bc7175e2dbc8f40bb91e9e153835c06b20d501c2c848883026321b1078110c3218c2af056490a025944b1896090cb215042c85960aee⟩,
⟨4872,0x36459a211804001fc0f607903801820bc05d02dc15c0a9050026410e07902c00f806201f,35,0x2aa479586bc126e15043e09191238e46dc8d993080a0e1ce086d0b1025ba4c9094592a30a9c1ae0354070b212220c098c86c425942af056489fb258c4b048658b2c⟩,
⟨4900,0xd3707c02000fe07903ac1c00c105d02dc15c0a903c01840b004101f00c403e011,18,0x7630aa915d04368072878b260e0c982a706b80e1642444180f0225944b1896090cb⟩,
⟨4901,0x37afb22d4d86401c00b00500244110087040016007c03c01b808003e01d,15,0x2dfc47f0be909fe232899280ae01784b3000e89fb258c44708919193⟩,
⟨4913,0x6b235361900b003801600a004e824410e08003081780b0020,7,0x32344650b7911a224dc2a20541⟩,
⟨4901,0x1bd7d916a6f3441fc08003f81f40ec07003041780b705802a4140099048821c10005801f00f004001f,36,0x126e2fac2a00b7f12ba23f849e0aff09fe1404283850426623e247438bbd243047d05fb04a7264a464c9660baf16de47a05dc8f4f0e164244418131915782b244fd92c6⟩,
⟨4933,0xe004001f40f406102f016007c03c01d808003e01d,6,0x8c884460a88117826386de⟩,
⟨2860,0x1b22cd108c02000fe07b03c81c00c105e02e816e0ae054828013208702c00f806201f,71,0x15e00868a4710f41b0450f8ecf14ec16403e1071c17f42ef48e39218231e46348fa133117ec129c9a287970f164c505860aa91f5e3b182838ae821b42c4096e932505dc4c9098409fb15782b2496512c62582432c86310c31e042a50596070b21221ac835c054e106047a098c8b6f175e2ee494592a325663d3c36212c3258e4b3000e8bc7⟩,
⟨4872,0xdd4eb1f2ec10007f03c81c00c105d02a414008704001840b004101f00c403e019,35,0x2fac5af8aa916d424141770125054a0ac416109370518150428390da231e43d888e8b1025ba442c884910f06b40ed438590910d5020c0362001f0176007496503fd⟩,
⟨4900,0x37afb22d63838010005a02c00c403e01b00c8044010005,14,0x11826f109815102a0893c077a066c0cc1193221e02ec1fe89fb⟩,
⟨4901,0x1b22d63e5d846021d0d403f81e40ea07002e81700ae054829810e08002d016007c03a018807c036019,31,0x4ca411011c7231a150419483201552141c86d0b1025ba4c901770b6a04164bec5ff0e881cec199862886c416ec018c00e92ca15782b241fe89fb⟩,
⟨4900,0x1bd7d916b1c1c008002d016006201f00d8064022005,2,0x9920055⟩,
⟨4935,0x1bd7d916bd358fa9bcbb07383200ee070032814009d04382000b4058018807c036019,17,0x8fa16fe2f6c47f096f09fe14044ea933105dc4c908c986c4259800741fe89fb⟩,
⟨2434,0xdd56def5381f008003c41d60c105802a40e405a02c0080032005,10,0x68841910f4260853b0ab71d9c3cb876310cb⟩,
⟨4936,0x6c8b58e17807f03f010007903401680b0019,2,0x3e40419⟩,
⟨4872,0x6c8b58f9d011804001fc0f207003041780ba05c02b81520a6050021c10005801f00c403e019,75,0x24f0086019b03ae221402d087a1d9e2ba09a40f8922bc46d48858a761d0e463c6030bfe26622da8177131e1556260828390da16204b749a392c121402a248659012218c431086190b221503c0854a132523d4485c25389a90f1648c4917922d095c41f84dc87a308a61fcc401130807fa27ec55e0ac92594495894592a325664ad436212c3258e4b3005d801d⟩,
⟨4901,0x364423008c84001ec0f207503801700b705482000f006002080f00700370188050022005,3,0x4cbc4ee89ff⟩,
⟨4911,0x6f5b4d82090fc04001fc0f607902e016e0a903f01e00e003c01c00c8028005,7,0x2a1c56792da26602c408658a99⟩,
⟨4901,0x6c8b4d823008c84001fc0f607903801700b705482000f005802080f807803801b80c404001f00b0050022005,17,0x2a50a820a30283932f264a1b781920326252e432c887910a223a44248c7910b⟩,
⟨4911,0xd916b1846011908003f81ec0f207002e016e0ad054828012208704001e00c004101f00f0070037018808003e014,35,0x34645c9090015524c5c33d067b05624cc85880aba15022ba055e89dd13fe4a2c00e90cb15324b04963066625ba443c8e3911d221247a890c8bfe16d439d85e386c4⟩,
⟨4901,0x3645ac6ce808c02000fe07b03c81c00c105b82b41520a004382000b004101f00c403e019,39,0x32302538be22684100c99791ea24322ff85b502ee264a463c88b911d2658442c885110906b40ed438590910d501ac82a7083025664ad47a786c40c542f1c05d801d15324b049630e76⟩,
⟨4908,0xd91092c1e40f007503a41c00a903801a80c005800f8064028008,12,0x8324c8055b110f1dc04b7453f0aba15762aa44ee89ff⟩,
⟨4911,0x37ae06802c01400920200088038010005,3,0x4ce88b11102⟩,
⟨4872,0x6c8b3a023008003d81e40c105e02dc1520a004902000b0031,66,0x9a08ab51e8e106437d9320010201ec5678a7e25b64b74997832f26582a0019002f905dc21f05b50b6e04164bec7660a7617fc3a201589217244218bc917922d13721e8c3f98802264a39d83330ee31532432c96092c626100d589598f4f0d882f1c05d83f0165802d02710e341e223d587a887dc08264ad400e82e6⟩,
⟨4901,0xd90892c4601b608c04001fc0f607903c01d40b805b82a414c09604081c80c205800f8064022005,13,0xa0615522c4455b0ae826823d1c20c86fb2640020405d8055⟩,
⟨4901,0xd63892c46021d0d404001fc0f607903a81740b805b82c015c0a904382040e406102c007c032011,19,0x2aa450310da16204b74887932516dc4bec5ff0e881cec31445bb001d178e48849650abc⟩,
⟨4912,0xdebec8b58fa6d12586d83500fa07b02e016e0b0054821c0c205a02c007c032011,30,0x997887a066a29d85b909011cc42ff84668e7f26662ea449e02a707a61624385819b03304c80040910f258e4b305e380bb08a60ff402a801d⟩,
⟨2434,0xd916b1f48023010e86a02000fe07b03c81820ba05b82b815208704081840b4058018807c032011,24,0x1552260886d12dd26604c7854490cb218c3c0854a132525163d3c36212c72598007440106b824424b2856483fd⟩,
⟨4901,0x37520fe07e02040f2061,3,0x2bfc5038a08⟩,
⟨4912,0x1b607b02e016e0b2053007c032017,3,0x1bec1da83d3⟩,
⟨4936,0x6bd358fa9cd36888436c19008c03d81e80e905c02dc1640b0053028013a09b04a024411008702c0080032016,17,0xd781fe83f0864b904b17d62f885da0b8010f41bec02d041403300d6805d801d⟩,
⟨2465,0x3755b7b07c03680f005a,2,0x4d189a1⟩,
⟨2434,0x3645ac7d2065d846010007f03d81e40e006d03041780ba05b82b81520a004e821c10205a02c00c403e019,50,0x4d08f6225ba2624887934826604c947c48a89218c430c54a0c511dc629d873b0d8f1d0e39fc6030bfe16d40bb84c103fd13f62af056492ca252e4a8c96392cc16ec2f1c6f68802245c26a4910922d242e48bc8f512310fe61ae07a786c4⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨742,0x36459d011804001ec0f206082f016e0a905002480b0031,75,0x4d047a389a10df628200408b1000f62ae45678a7e25b64b74997832f26582a0019002f905dc21f05b50b6e04160ac497d8ecc14ec2ff833c0e881cec1e287718a9921964b049630982242e4884253878b245e48b4257107e13721e8c3f988020d704c2005d83f016582f1c00e82e606ac4acc95a8f4f0d881f707a88f561e22138871a041301684b0c96392cc⟩,
⟨2434,0x6f5f591a9b0e606301d80e006502b010006102f01600620240100050022005,11,0x214401508c303de09bc46889370a88150419c9193⟩,
⟨2467,0xd6384041fc0f206081e00e407003501840be01f,8,0x15523ec086d096a1622140428392ca⟩,
⟨2434,0x6f5f645af4d63e9b439818c08083f81e40ec07003281820ac03801a80d005a02c00dc062024010007c022005,23,0x3efc4a9087a1194230c05f032f11a224dc4c105440a82268c98691b923264b1c9660b15159227ec9608339⟩,
⟨2434,0xd916bd358fa6dd20674039818c08083f81e40ec07483801940c105702b015206a02d016006e031012007c022005,25,0x11910a8246dc197930d10f42ba07670fb01552141c86d0b1025ba260898f0310258e4b3058a92ca15782b244fd8a76⟩,
⟨2467,0xd7a6b2358fa9b11803f81ec09904b021c0f007203501840be01f,11,0x369c5ed8ddd11fc25a84b78b1109fe140428389d5⟩,
⟨2860,0x1babd6469b73a024b0c805802020f107483801820b0054828012208804381840bc058,12,0x123c21fc46e08ca10f42c345a80ece1f624b1c58a92c1⟩,
⟨4872,0x6b2353619c05e028013a09404881f40c205d,5,0xc8d119431d846e09cb⟩,
⟨4936,0x1babd6469b73a024b0ce06402c010107c83a41c00c105e02c01520a004e825012208804381840bc058,13,0x8ca169e21fc49b891e261021e85868ecf1f664b1c58a92c1⟩,
⟨2860,0x1babd90eb234db9d012588c033819a0c805802020fe07d03d01e40ec07483981c80e006082f01740b0054828013a094048822010e07803901840bc058,19,0x235048f08ca13962e2c7c28aa91fda424055b1348165849e495192ae162a37b483f12c1⟩,
⟨2860,0x1bd7d916b1f4db9d012588c033819a0c804041fc0fa07b03d01e40ec07303901c00c105e02e81600a90530280132096048821c0d405801f00dc03e005,57,0x911124023f846f88ca16fe28a4646813815fe13bc63b08692610272c089891e110a21e85548ecf1f603ecc96c09a121b42cb04d1930d237246b08c99162258e4b3058a89a920fc26e400f8abc159227ec6c411f114ec301890c11f417ec129c25712b516de4b0454492ca⟩,
⟨4936,0x1b22d63ea6c3380fa07002f014009d04a024410007f03c81a00bc05a02c010007c03a01b80c4050010,18,0x48f13080d781e1416c07c10f88464489d11ba238e46dc8db11b30e704c3496609fb⟩,
⟨2434,0x6c8b58f9d011803d81e40c105e02dc1520a004c82480b0031,97,0x577021a29005238a290e38471c8c7118d123c2214984087a15522c307678fb01f6626849a412d80a0e436858812dd16580bb84c10a892024430c8590a94258231447718a761cec39e02c80e871ee830185de874b24304c3c8fa11f117ec47fc8fc91dc23d036205b78baf1772494094e8f4f0d8818a83ee0f561e222c543c587a31ea24b0c96392cc135241f84dc84a7095c138871a001e178e2c806318ded100420bc17304131a5c4acc95a92ca15782b244fd80b4⟩,
⟨2860,0x1b7cd90e6881d40e004c02000fe07903081780b003e0188080022005,23,0x2138012876601e629141378a2c150e150497f1329231e46dc8e3910b221a4428884804c083202ec02a83f0⟩,
⟨4936,0xe004001fc0e206102f016007c03a018808002200a,8,0x265208808e3918d0a820c741900329⟩,
⟨4937,0x6c8b58f9a20f804041fc0f2070030413005a02c00f807403100f806c022005,34,0x794093714ec15043e4118f236e442c88690c421860130596041915d03ec47d80aa92690141c86d0b1025ba4c9002a86c4162a08b49650abc15920ff41f809fb⟩,
⟨4938,0x37afaf4d6383f81ec0ea07002f01740b805b82c015c0a9053028013a091045022010007903901840b003e00f806c032014,23,0x323063b0c511b20485499812f8180c312c4e58a760a880f301de83d325d00d6820c8abc07fa443c8c991b9⟩,
⟨4939,0x359016007503801740b005702b014009d048822810e08003081780b0020,5,0x133123cc4b046288ee3⟩,
⟨4939,0xd6405801d40e005d02e01600ae054829814009d048822810e08003081780b0020,10,0x8f5121916f22ff86460e76269624dc2a08b6a⟩,
⟨4938,0xdebec8b5e9ac708083f81ec0ea07003041780ba05b82c015c0a9050027412208a04381680b003e00f806c032005,29,0x95d15fe0e007d9805f0ef42ba00cc035a12782c441de85010a0e4d2c9a50f4f25982c545e392ca15782b2405d83fd13f62da88879193⟩,
⟨4935,0x1bd7d916bd358f97611804041fc0f607003041780ba05b82b81520a004e824411408702d016007c03100f806c032005,44,0x1f0a3880848104b1d9c3b3c5da087a0df6016820a019806b44cc07438e7f180c2ff890b922123d047989a392c12196404886310c421864d28887925625464ab87a786c4258e4b3058a8bc701760ff44fd8b6a⟩,
⟨4938,0x35e9ac710285e023008003c81c80e206a02c0080032014,4,0x7980d685350419⟩,
⟨4940,0x6eab5e9ac8d6383c81d40e006d02f01740b805b82b81520a004e824410e08003f81c80c205802000f807403100f8064028010,52,0xdd229701db09200f824c541460aa00cf60b0849b8c7b04402f885a20c8c1cec19988f50c5123ee486490b1215180c2a049a502d8265244e88d491b5221646b488e91c72320463c8c6934b0d8818a8116845318c637b44010bc725940ff45b50507⟩,
⟨4941,0x359016007583801600a004e824410e08003081780b0020,10,0x45c0c8d1194234449b89cb0a82151096090cb⟩,
⟨4942,0x4600b0037010007c032014,3,0xd681da8414⟩,
⟨4943,0xd7a6b1f539a6dcd107e036c11807c83d81d00b805b829813006102c00e003e005,13,0xf661ff83d1c43d096f26600168073835a009802ec1fe83f0⟩,
⟨4943,0xd7a6b2358fa6dce8092c3f017c08c03e81f20f607402e016e0b0054828013009104382000fa071030816003e005,24,0x1a2a2d3c81508ca119a1e9c3bd0771269e47a89109219242a30189638bc716d44b04385934e07fa02ec1f812b5⟩,
⟨2434,0x3645ac7ce808c01ec0f206082f016e0a905002480b0031,76,0x127804300cd81d7110a016843d0ecf14ec4d3c5860fb315d04d2816c113a22bc46d488591c12320463c8c7118d269a432c8630a942698141c58812dd268e0bb89a483fd01760fc04c109fb15782b24965128b252e3d3c362062a0fb83d447ab0f1101684b1c9660b1508a61e8c4d4907e1372129c25704e21c6800785900c631bda200841782e6082634b895992b5⟩,
⟨4935,0x6082dc1600a90520274132087,7,0x47d490c8bf6177a2dbc5d78f4f⟩,
⟨4856,0x1bab0be03d81d40e806682f01740b805b82c015c0ad054829814009d04502000e803c01b007c032017,16,0xf562c344e58efc154031d863d8d90242c4cc097c0e88189639d81e98c9a⟩,
⟨4937,0xd91092c4600f207503a41c00a903801a80c005800f8064028008,2,0x99612fb⟩,
⟨4940,0x6f5f5e5ac612584041ec0f207403041780ba05b82c015c0a9053028013a07203801800b002000f8064022005,26,0x466133325f0251c4eb83b608321de82c4877103304c8004091c6221e3d3c58a8c631bda432c54c8ee325824b1805d8055⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨4937,0x6c8b3a023007b03c81820bc05b82a41400920300160062011,81,0x6fb1b202ed001e894712e22138079897f143e1da83b3076115a846dc586110e221a44308848fb100984ba055484191574275c58812dd269847f890b0e8818964d24190005505f23d3c3ee0f56162a2f1c8658a990cf01e283d180bb07e04d1c73b0ee325824b184c10f111ea22c8025384ae09c438d0362001e18c637b469712b3256a26784dc907e100420bc1730413157a27fc4ee80b4⟩,
⟨2191,0x6a683f419008c04041ec0da06082fc1780b705802a414009d048821c0b0036,34,0x7b99016210a2e2c63b087c1b20223c37d870b1eac37b4401082f170048848fb921523fc31ec90b0bfe178e3d3c73b102a16fe2f885b50c8c1dc64b047888f51⟩,
⟨4940,0x46010107f03d81e40f007703b41d40e006d032418c0ad0548298124088,10,0x6930c1021203f4c780909d1d243b3092212ae⟩,
⟨4943,0x347c23008083f81ec0f207503801b40c105e02dc1600ae05682a414009d049024410e040,26,0x7490eda213a424077d0efc1fd44d30785904618f62dfc5c2921617c42de45ff07e719182da892d9285255c3d3c5e38e76⟩,
⟨4944,0x37afac611803c81c00a9048021c10006102c00c404001f00d8064022005,22,0x607885117ac3b305b9002310f809bc197892e126e15041de81982326443c92210cb25824b1805d8055⟩,
⟨4945,0x1ac60ce03801780ad050027412808003a01c80c205e02d01600ac04901200800280120088038010005,12,0x6f6272c0860c76068e32688c7118d11981504018032f⟩,
⟨4946,0x358c19c0b003801780ad050027412808003081780b0020,7,0x32684660c7611a2272c2a08544⟩,
⟨4947,0x4600f907b03d01e40e806d0324170092,3,0x3d986931297⟩,
⟨4945,0xdeb6b1846021d0ce04041ec0f407903a01c00da06082f01700ae05682a414c0a004f027412c094049024010e07803a01c80e006102f01680b005601200800280120088038010005,33,0x37c10a225746078b0c1fe43ec45400ab715d64d4c65d813817ae34b04b2034716e421f09a89244003e432c54c92c1258c4b748f0118d231e4d4858a92dc⟩,
⟨4945,0x6f5b58c24b118087436c19c08c04041fc0f607903a01c00da06082f016e0ae05682a414009e04e824812008703801840b405801f008003e019009004401c005,28,0x1620268852c87c3159a298c9a891c7231a4d487a38d9026600ef41e984190ef416240cc132003363d3c58a8453178e02ec02a92dd⟩,
⟨4948,0xdeb6b184602180bc03f81ec0f2074036814c09204382000f207203801840be05a02c00e003e012,21,0x10351d2429545ed87611a582a00543096212c82ae4480034c162013fc280850721962a6496092c6⟩,
⟨4949,0x6b1836c19c0b004781ec0e005e02e016e0ad053028013a08003081780b003e010007c03200e,4,0x1b204cc09a9028c⟩,
⟨4948,0xdeb6b184602180bc04041fc0f607903a01b40c1053024810e07203801840be05a02c007c032012,14,0x9aa041915d63ec05400ab9162a432c54c92c1258c2c4028392dc⟩,
⟨4945,0xdeb6b1849623008083f81ec0f207403801b40c105e02e816e0b005702a414009e04e824812008703801840b405801f008003e019009004401c005,30,0x4d00a6325b44d50588050726aa463c8db911d221c442c886910926a247f890b12151d10312c7a78b1518c637b45e390cb1dc64b0496312dd⟩,
⟨411,0x1b22ce808c01ec0f206082f016e0a905002480b0031,69,0x115e231e014c2a08947077a26a00cc019b155200ec55d0acf065e29f843e12fb1d9829d89a892db25ba4d409a4832000aa0be4177134f01760fc09a382b10cf039d83c50ee31532432c96092c613042c8000f04a718c612b883f09b90f4637b42298802105e2c5417303560d8834b895992b50fb83d447ab0f1109c438d020980b4⟩,
⟨742,0x37af9a206c02fc1780b805b82a414008b01d80e006e031010007c022005,3,0x2482a7910f⟩,
⟨742,0x1b22d63e68849423007b03c81820bf05e02dc1520a004902180b2037018807c022005,37,0x131d07e04c9c98c10da16204b74173078b064e319c5478b3a165a2c8094b8f4f1a5c4acc3ee0f511eac3c4496192c7259826702a706b80d641aa0417880215782b2496892ca⟩,
⟨2434,0x334419c0c603ac1780a004d025012001c,4,0x191435b425184a7⟩,
⟨4888,0x3645ac703c81840b4059,3,0x24f04b98958⟩,
⟨4893,0x1bd7d916b1f34424a11804001fc0f6079038017e0bc05d02e016e0ae054828013c08702c80f0070031010007c022005,54,0x3cb8b0d16222ad498c09b8089037e4242098201141b787c48a890f1643188618a94260e31447b50e761b1e3a1c5de921823e847c45fc91ff23f247705b78bb901244470887929725461b103ee12c3258e4b304ce08020e801c2c84892ca159227ec19c8b76⟩,
⟨4937,0x3755b21cd108c02000f607903c41d40b805b82c01520a004b021c0c2059,9,0xce216de0fc021a8ae820d64bec94b899c⟩,
⟨742,0xd916b1f34424a11803d81e40e006082fc1780b70548280124059018807c022005,32,0x112421e857413011d8c432c9a48aa921b44b7498e82e625163d3c3620f511eac3c4471a12c72598153835906a8105e1d003859091259427ec1930802⟩,
⟨4893,0x37afb22d63e68817e0bc05c02dc1520a004581840b203c01d80dc064031010007c02c00e,10,0x49e042a12e40fc0146054f0736448c3ee099c⟩,
⟨742,0x6c8b58f9a212508c01ec0f2070030417e0bc05b82a414009202c80c403e011,38,0x98c0399264e2c4096e931d0dbc1e2c193815002c82a3c59d001e0014007417312971e9e34b895987dc1ea23d5896192c7259826702a706b2105e2008385909125942af056489fb⟩,
⟨4893,0xd9167402300f206082fc1780b705802a414009204882180c205902080dc040005,22,0x84e0b28165447a843d035f0176108c1f8133c16742cb45900f4f1a5c4acc95a92c7259826704178744⟩,
⟨4937,0xea06c02e81700b705802b81520a004c8258110087,8,0x177a486073b11f418a62fe45dc8b76⟩,
⟨4944,0xdebec8b58f9a211803c81d40e005d02e016e0ae0548298140096044021c10005902080f8070037018808003e005,29,0xb5c1d9821e83c50678126e0ac4279854205180e781ce8504137024f021503b50846039c1f813490d884b1c966099c13f6443c8919193⟩,
⟨4945,0x6402c011c07002c014009104382000fa06102f008003a005,7,0x2de449b82860a84092826380bc⟩,
⟨4945,0x6def69fac8cd107c03381900bf058023c11c08003f81f80f807903ac1c00bc05b8280128091044021c100078039018407c037018808003e005,19,0x4c5435e02c215562fac79589370a844c2025393510a0e2c345888ab6156a1b1096090cb⟩,
⟨4945,0xdebec8b58f9a212508c02000fe07b03c81c00bc05d02e016e0ae054829814009904b024410e08002c80f8078038018808003e005,55,0x4bc036f078b26282aac980887a21b44c60449071026a23e247b50a761b1e3a1c5fd0bbd243047d08ff91e817f22ee4945929725461b1096192c72598267055e0ac913f644708919193239a3c0886190c621962a2454a10a0216442a09a80b6a0e16424440112ca⟩,
⟨4893,0xdebec8b58f9d012508c01ec0f206082f016e0a90500248062005,67,0x3b3c55b0b60155247a098a0beb0f1624dc16104f30a840a301cf039d0a084c0449e087a085410d41da842301ce0fc09a890cb1e044d405b5131d2326448c887928b1e9e1b103ee0f511eac3c4496192c7259826702a706b80d641aa041788020e881d00385909125942b244fd82ee05cc066c05a04e21c68104c95992b5⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨4944,0xdd56c8b6439a20fc04001ec0f205f82e016e0b0054828012409104301c80c2059,13,0x43507e04c9c99e0a8f16742c8069712b325864b1c966099c⟩,
⟨4945,0x3755b21d4e668846010007b03c81d40ba05c02dc1600ae054828012c08804381c80c2059,12,0x1d9821e88358a9915d04c9c21a842307e04d2494b899c⟩,
⟨4948,0xdeb6c8b58e24a11804001ec0f207582f01700b705802a414c0a004c825811008704001fc0c205901f00e006e01f,26,0x8e391b309ec1db839c131815a82ad45858f6a14ec3a1c5fd0bbd243047d05fc92972546267055e0ac925ba2a2454a12ca⟩,
⟨4944,0x6f5b645ac7cd1092846010007f03d81e40bf05e02e81700b705802b81520a0049024410006102c80e006e01f,24,0x1d9e41ac574087a086a108c1f8135421964d445b5135016204b7494b87dc258e4b304ce07440e804b2855e0ac9⟩,
⟨742,0x3645ac7ce809284600f607903041780b70548280124031,39,0x42745940b2a10f4108c1f8133c16742cb400f001d263a4d4017702e613f63d3c3620d2e25664ad47a88f561e22138871a12c7259826700cd86b80d5020bc40107440e16424405a0413⟩,
⟨4893,0x1bd7d6367403200b0056828011008703080f8078037010007c032005,15,0x2b825388cc19182fa45f1040305dc0208891911c221e4acc95a80bb⟩,
⟨4924,0xe003f816c07c03c01d808003e016,2,0x1cc86de⟩,
⟨742,0x1b22ce809284600f607903041780b70548280124031,65,0xb4c15000bb83560324267826a055b8438159a4b385740b1025ba4c748f5121917fc2dc8575894710f810f82150435076a108c21700e007e039d800f0bba1dc62cb454c8c6d21964b0496302e60e881c2c41786b20a9c424440112971e9e1b1069712b3256a1f707a88f561e22138871a0413016826700cd92dc⟩,
⟨1086,0x3a81b00ba05c02dc1600ae0548280132087,3,0x4d245b78baf⟩,
⟨4893,0x1af4d6381840b2019,3,0x2518215042e⟩,
⟨4937,0x3645ac703081680b2049,3,0x24f04468889⟩,
⟨4944,0xdebed436420e607202000fe07403881a00bc04d02200f806e005,5,0x8df021428a438e11cd⟩,
⟨4944,0x3645af4d63e6884600f607903801820bf05e02dc1600a9050027410e05a02c810003e005,57,0x12dd26a0212c4ac88ca12a438787100aa925b02c447c28ab615d042407678ece10f44d2453b0c061346486086310c321642a5073c0e8725822c5498791f4087c4d1c5dd131916de2ebc1f283f0263a4c604fd8ac925944a8c9570f4f0fb83d447ab0f11258e4b304ce0bc7⟩,
⟨4945,0xd790164092019,3,0x251c210041f⟩,
⟨4948,0x1ac611808901e40d806883241780b005682a412408a044004401a005,14,0x5f0109d1f7c3be84660c7c00da0a189220e761d98432c96092c6⟩,
⟨4949,0x6c8b58da3ecbb08c01fc0f607903801b40c105e02dc15c0ad054828013a09204501800b405902000c403e019,38,0x881017e25ba4d504eb832000aa0bd0177134f126e1fcc90b8b5c0bd62ff87660b7210f84d4421e099e13ba3d3c362062a133800785e38b201a5c432c54c92c1258c39d81588678⟩,
⟨411,0xd9167404600f607903041780b70548280124031,76,0xf8e2c405608ac013560d1c8e392dd21f844080bf135400aa0bb89a78b15126e1fcc90b8a8916b817ac5ff09a81d982dc84a3887c081410a8211842e26aa19ec158867807e039d83c50bba1dc62a6486592c1258c4d405e38b20003c129c4d48c63095c41f84dc87a3106037b4173099c03360d587a786c40c5434b895992b50fb83d447ab0f1109c438d020980b4⟩,
⟨742,0xdebeb1b2ec19007002b414008804382000c205802080f006202000f8074028005,8,0x5dc4d08988919322381b1096092c6⟩,
⟨4930,0x34d80e004001840bc05802080f806202000f8074022005,10,0x1528541051c463888e9117222c11789888324⟩,
⟨4944,0x36fda9a0ec04001e60e006c83201700b7054829811008003f81840b004101f00dc06202000f8074020006,28,0xf8224441e58125051c0e6087b111d238e46342a0845e110a1ab033d0a7e1dbc30087f5887c0d88431482d906821c82a649608507⟩,
⟨4857,0x36a1a6c12507f02000fe079838017808003f81e40e206102c00f8078031010007c03a014,13,0x72a25f24cf835610db157a2b1487188020a0e1ce03859091⟩,
⟨742,0x6b1b34424a11803cc1c00c105f82f016e0a9050026410e06102c00c403e005,57,0x134414f629f897c8ae818984d4017713421510141c96d8b1025ba0b981ca04a70bca47a09a38bba16de2ee4930928b25464acc7a786c40c541f707ab10c521b63d188720abd158a438c6368a991e0e2f1c73b0ee325824b187888f51003e153835c06b2105e20083859091⟩,
⟨742,0x6b1b34424a11803d81e60e006082fc1780b7054828010e06102c00c403e005,39,0x31306e18ae8266a4b7488792e801764cfc1f802e60e1620bc35406b80a9c42444011261252e3d3c36207dc1ea23d5878890c520b641a085590b51e8c2af456290e318da4b049630bc7⟩,
⟨4857,0xdebea6b47d9760fd03d81e60e006082fc1780b705802a414009d04381840b004000f806402800e,39,0xcbc43e054116e40bb858a8bfe111e1fc490a91e624462ea899803d30518141c58884010e164d388c99123221e3d3c3ee0f56218a41f085590b51e8c2f1c73b0ee325823c447a883fd⟩,
⟨742,0xd9167404600f606082f016e0a905002480b0031,49,0x111d22120a309a703b50a0e100458812dd25f20ff405d83f0268e0ac4253862f0f1412b83d1883005cc4a7436207dc1eac138871a09f801682af456290e3165a00786368d2e25664ad43330e761dc64b0496310e003363c447a88413⟩,
⟨411,0x6c8b3a023007b03041780b70548280124031,21,0x9a9137210e421b83f0177426701730bc7165a4b0496309f821c041f00cd92b50d883d4420980b4⟩,
⟨742,0x1b23cd108c02000fe07b03c81d40e805e02e01640b0054829814009a04a023010006a02c00e006e01c,14,0x532909e25ec39e05420d72268247fc63b84a3094e43084010ded⟩,
⟨742,0x33a023007b03c81820bc05b82a414009204301800b0031,60,0x51205400b2000a0114117817312df0f162aa0983832605dc1d589910abb258e27704fe09d813f43d3c36207dc1ea23d5878884e21c684b486338c5b258c4b04596910f2238448c96e90c118d6066c2a706b80d5020bc40107440e8e1d0038590911bda318c5900d2e25664ad405a0413⟩,
⟨1079,0x6dfb6461f008003a816e0a904001fc0d405e028810407c037018808003e011,13,0xaa51e544c545540a7c054a0c983621123239a4b748608937⟩,
⟨742,0x19d011803d81e40c105e02dc1520a004902180b0031,45,0xbb804164ca099083f00eac0bb821b8abb0a821f0c27e050705cc1d003a2070b105e1ae02a711cd2326443c848880216224b746f690c118c631ac590128b1e9e1b1069712b3256a1f707ab04e21c68104c05a019b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨4831,0x3647ac711804001fc0f607903a81c00ba05c02dc1600ae054828013208704001800b004101f00e006e01f,28,0x12721414281096225fc1da897b073815cc4d046cb0bf223ea48645de8e7618a64b485bb0bb9175e2dbc58891b9239a4b7486d12d4⟩,
⟨4831,0xd91eb1c46010007f03d81e40e006082f01740b705702a414009904381800b004101f00dc06201f,41,0xa4014541eb838b879707261e2c05a9314161a2aa87d78ec615cc4c1486310c3216442a078112df25b247348e311b915762c4496e89dc21b44a2c9518f4f0d884b50969001d13f41ae035906a8⟩,
⟨4831,0x6c8f34424a11803d81e40e006082fc1780b70548280132087030016006201f,49,0xa5b14f84ba497b134615cc4d046c50d9617e40bb88fa931101784864253911c177a4d1c96e8e7621822ee87718a9921964b0496312df0e1620bc35406b20d701538848880225661f707a88f561e2200745d78b6f23d02ee47a786c4⟩,
⟨4857,0x1babd9184041e40f106081fc0b0037,9,0x70f0e282c345730fb11f602c548dc92dd⟩,
⟨4898,0x5e010007f03c81a00b0037,2,0x4c40738⟩,
⟨4831,0x33a023007b03c81820bc05b82a414009904901800b0031,74,0x5ed8da711fc25bc280050213aa1c70515011610f42c3476790731f662b989910aaa25f24b648e691b915762c4496e89dc21b429d89630c0621644b0490c0c571dc64c3c8fa0e761cf02fd89a38b151bdc267c98c907e137220c06f692df23f22dbc5d78bb9256a3d3c36207dc1ea23d5878884e21c68104c96a0b76003a2f1c17312c713f84b480cd80b4⟩,
⟨2663,0x3755b23,9,0xa2a148842c885412d914ce2af886092db⟩,
⟨1079,0x36479a211804001e40ea06082f01740b705702a414009904381fc0d406102e81600a204101f00dc06201f,36,0x161a3e186cb04c719402fc82538b7923ea4d1c17712191cec10dc5dc0c5325164a8c9598b76175e2dbc8f40bb91e9e1b102a70abb0f861ae08e692dd14ce141c49b89cb⟩,
⟨1079,0x36479a212508c01e40e006082fc1780b70548280132087030816006201f,45,0x6da02041f0451506bc0d741c705868aaa21023cac86310c3216442a021b92d9139624dc55d85440a821f0c38584fc105e1aa035c054e2122200894592a30d881f707a88f112326473496e801d0a0e2c445338f56⟩,
⟨1079,0x19d011803d81e40c105e02dc1520a004c82480b0031,79,0x35e070d895311964b1c088885110f4042899c0a40022c291c5868ecf20e63ecc5730a2a26441c7053b0aaa180c42c896c92f92430315c7718abb261e47d08f90e761cf0164074387c317ec36209a38b15135437b898c907e137220c06f684370a0e47e496f8b6f175e2ee495a8f4f0d881f707a88f1109c438d005a12d216223d5820991b9239a4b74533819b16ec00745e382e6⟩,
⟨2750,0x24a08c0380182058018807c032014,5,0x134e0e1615388488802⟩,
⟨3000,0x1b23cd108c02000fe07b03c81d40c105e02e816e0ae054828013008702c00f806201f,6,0x573130e266c4a5c96e8a67⟩,
⟨4289,0xda86c8c10007f03c81c40b0037,5,0xa71264446e496e8a67⟩,
⟨4831,0x3647a9ccd108c01fc0f607903a81c00da06082f01740b705702a4140098049021c0b003e01d00dc06201f,55,0x3c2c9a6087a16fe2e143c50c7c17c44d3c6460e7623d4314490b9219242a2d7854110c115102aec53e13290f864be458a8bb8250a3d3c3620b11239a2dd85e38830094e12b806103b508d24d3822982ee01024acc105932008282af805d801d07e0443c96e8a67⟩,
⟨4878,0x1b7ed9188c02000fa07903ac1920c105e02e01600a9053028011007f02c0100070037,20,0xe1e2ac05868ae61f123b3c7438c0617fc485c555122f26021fcc94592a323724b7453390c3⟩,
⟨4904,0x36a5b23073039010007f03c81c40b0037,5,0xa70264446e496e8a67⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<78 then (if page<39 then (if page<19 then (if page<9 then (if page<4 then (if page<2 then (if page<1 then 0x7400e43548038006e00d801a8034266600cc0190031265e4ce899b8030005e00b8016802c005600a80148028004e00980128024004600880108020003e007800e801c0036006800c8018002e005800a8014002600480088010001e0038006800c001600280048008000e00180028004000600080008000 else 0xf201e003b807600ea01d0039807200e201c0037806e26a801b4036006b00d401a4034006700cc0194032006300c40184030005f00bc017402e005b00b4016402c005700ac015402a005300a40144028004f009c0134026004b009401240240047008c0114022004300840104020003f007c00f401e003b) else (if page<3 then 0x15e02b8056930326084c0805600ab015402a405400a7014c029405200a30144028498500a0013e4cb404f009d0138026c04d00990130025c04b0b2c012a0250049809201220240047808e011a0230045808a26224d080448088010e021804280840106020804082df010001fc03f007d264801f003d807a else 0x1dc03b407600eb01d403a4074130b01ce039807200e301c4038407000df01bc037406e00db01b4036406c00d701ac035406a00d301a4034406800cf019c033406600cb0194032406400c7018c031406200c30184030406000bf017c02f405e00bb017402e405c00b7016c02d4999132e016602c805880b0)) else (if page<6 then (if page<5 then 0x25a04b0095812a025204a00938126024a049009181220242048008f811e023a047008d811a0232046008b8116022a0450089811202220440087810e021a0430085810a021204200838106020a041008181020202040007f80fe01fa03f007d80fa01f203e007b80f601ea03d007980f201e203c099c00ef else 0x2da05b00b5816a02d205a00b3816602ca05900b1816202c205800af815e02ba05700ad815a02b205600ab815602aa05500a9815202a205400a7814e029a05300a5814a029205200a38146028a05100a181420282050009f813e027a04f009d813a027204e009b8136026a04d00998132026204c0097812e) else (if page<7 then 0x35806ac0d501a90350069c0d301a50348068c0d101a10340067c0cf132c033a0670990019a033206600cb8196032a06500c98192032206400c7818e031a06300c5818a031206200c38186030a06100c18182030206000bf817e02fa05f00bd817a02f205e00bb817602ea05d00b9817202e205c00b7816e else (if page<8 then 0x264607a80f481e803ce07980f281e403c607880f081e003be07780ee81dc03b607680ec81d803ae07580ea81d403a607480e881d0039e07380e681cc039607280e481c8038e07180e281c4038607080e081c0037e06f80de81bc037606e80dc81b8036e06d80da9321036806cc0d901b1036006bc0d701ad else 0x450089c11302250448088c11102210440087c10f021d0438086c10d02190430085c10b02150428084c10902110420083c9a4020e041a0830105820a041208201038206040a08101018202040208000ff81fe03fa07f00fd81fa03f207e00fb81f603ea07d00f981f203e24bcc0f801ef03dc07b40f601eb)))) else (if page<14 then (if page<11 then (if page<10 then 0x4d0099c133026504c8098c131026104c0097c12f025d04b8096c12d025904b0095c12b025504a8094c129025104a0093c127024d0498092c12502490490091c12302450488090c1210241048008fc11f023d047808ec11d0239047008dc11b0235046808cc1190231046008bc117022d045808ac1150229 else 0x54c0a9415202a305440a84150029f053c0a7414e029b05340a6414c0297052c0a5414a029305240a441481315262e0a3c147028d05180a2c145028905100a1c143028505080a0c1410281050009fc13f027d04f809ec13d027904f009dc13b027504e809cc139027104e009bc137026d04d809ac1350269) else (if page<12 then 0x5d00b9c17282e405c60b8817082e005bc0b7416e02db05b40b6416c02d705ac0b5416a02d305a40b4416802cf059c0b3416602cb05940b2416402c7058c0b1416202c305840b0416002bf057c0af415e02bb05740ae415c02b7056c0ad415a02b305640ac415802af055c0ab415602ab05540aa415402a7 else (if page<13 then 0x64c4b94192832406460c881908320063e0c7818e831c06360c6818c8318062e0c5818a831406260c481888310061e0c38186830c06160c281848308060e0c18182830406060bbc072830206020c0017f82fe05fa0bf017d82fa05f20be017b82f605ea0bd017982f205e20bc017702ed05d80bac17502e9 else 0x26940d7c1af0abe269c4ba01ae835c06b60d681ac835806ae0d581aa835406a60d481a88350069e0d381a6834c06960d281a48348068e0d181a2834406860d081a08340067e0cf819e833c06760ce819c8338066e0cd819a833406660cc81988330065e4ce4197032d06580cac195131e06524c1c1940327))) else (if page<16 then (if page<15 then 0x26780e6c1cd039907300e5c1cb039507280e4c1c9039107200e3c1c7038d07180e2c1c5038907100e1c1c3038507080e0c1c1038107000dfc1bf037d06f80dec1bd037906f00ddc1bb037506e80dcc1b9037106e00dbc1b7036d06d80dac995836a06d20da01b3836626760d941b2036306c40d841b012ff else 0x7b00f5c1eb03d507a80f4c1e903d107a00f3c1e703cd07980f2c1e503c907900f1c1e303c507880f0c1e103c107800efc1df03bd07780eec1dd03b907700edc99803b6076a4be01da03b307640ec41d803af075c0eb41d603ab07540ea498f83a8074e0e981d283a407460e881d083a0073e0e781ce839c) else (if page<17 then 0x82e105820a8414267a10482088410081e1038206840c081610282048408080e1018202840408061008200932608000ffc1ff03fd07f80fec1fd03f907f00fdc1fb03f507e80fcc1f903f107e00fbc1f703ed07d80fac1f503e907d00f9c1f303e507c80f8c1f103e107c00f7c1ef03dd07b80f6c1ed03d9 else (if page<18 then 0x8ae115822a845408a611482288450089e1138226844c089611282248448088e11182228444088611082208440087e10f421e043b08744c7421c8438086c10d421a0433086410c4218042f085c10b4216042b085410a4214042726a210982128424084610882108420083e107820e841c0836106820c8418 else 0x92e125824a8494092612482488490091e1238246848c091612282448488090e1218242848409061208240848008fe11f823e847c08f611e823c847808ee11d823a847408e611c8238847008de11b8236846c08d611a8234846808ce1198232846408c61188230846008be117822e845c08b6116822c8458))))) else (if page<29 then (if page<24 then (if page<21 then (if page<20 then 0x9a8134c26904d109a0133c26704cd0998132c26504c90990131c26304c525ee131026184c20982130025f84be097a12f025d84ba097212e025b84b6096a12d025984b2096212c025784ae095a12b025584aa095212a09a284a7094c129425209820946128825084a0093e127824e849c0936126824c8498 else 0xa0e268c28305050a08140c28105010a0013fc27f04fd09f84cfc27d84fa09f213e027b84f6262413d427a04f309e413c427804ef09dc13b4276130c26362ee0275930925be13a827484e809ce139897609cc0a224bf02a784e509c8138c27104e109c0137c26f04dd09b8136c26d04d909b0135c26b04d5) else (if page<22 then 0xa88150c2a112eb0a82150029f853e0a7a14f029d853a0a7214e029b85360a6a4b8097905340a6614c829885300a5e14b8296852c267c14ac29505290a50149c29305250a48148c29105210a40147c28f051d0a38146c28d05190a30145c28b05150a28144c28905100a1e1438286850c0a1614282848508 else (if page<23 then 0xb0216002bf857e0afa15f02bd857a0af215e02bb85760aea15d02b985720ae215c02b7856e0ada15b02b5856a0ad215a02b385660aca15902b185620ac215802af855e0aba15702ad855a0ab215602ab85560aaa15502a985520aa215402a7054d0a98152c2a505490a90151c2a3135226624d349a58545 else 0xb8217002df85be0b7a16f02dd85ba0b7216e02db85b60b6a16d02d985b20b6216c02d785ae0b5a16b02d585aa0b5216a02d385a60b4a16902d185a20b4216802cf859e0b3a16702cd859a0b3216602cb85960b2a16502c985920b2216402c7858e0b1a16302c5858a0b1216202c385860b0a16102c18582))) else (if page<26 then (if page<25 then 0xc0218002ff85fe0bfa17f02fd85fa0bf217e02fb85f60bea17d02f985f20be217c02f785ee0bda17b02f585ea0bd217a02f385e60bca17902f185e20bc217802ef85de0bba17702ed85da0bb217602eb85d60baa17502e985d20ba217402e785ce0b9a17302e585ca0b9217202e385c60b8a17102e185c2 else 0xc82190031f863e0c7a18f031d863a0c7218e031b86360c6a18d031986320c6218c0317862e0c5a18b0315862a0c5218a031386260c4a189031186220c42188030f861e0c3a187030d861a0c32186030b86160c2a185030986120c221840307860e0c1a1830305860a0c12182030386060c0a18103018602) else (if page<27 then 0xd021a0033f867e0cfa19f033d867a0cf219e033b86760cea19d033986720ce219c0337866e0cda19b0335866a0cd219a033386660cca199033186620cc2198032f865e0cba197032d865a0cb2196032b86560caa195032986520ca21940327864e0c9a1930325864a0c92192032386460c8a19103218642 else (if page<28 then 0xd7c10dc17306bd0d781aec35d06b926341ae098a06b70d6c1ad435a06b30d641ac435806af0d5c1ab435606ab0d541aa035386a60d4a1a9035186a20d421a8034f869e0d3a1a7034d869a0d321a6034b86960d2a1a5034986920d221a40347868e0d1a1a30345868a0d121a2034386860d0a1a103418682 else 0xde81bcc37906f10de04c3c37786ee0dda1bb044786eb0dd41ba437406e70dcc1b9497086e40dc61b8837086e00dbe1b7836e86dc0db61b6836c86d80dae1b5836a86d40da61b4836886d00d9e1b3836686cc0d961b2836486c80d8e1b1836292f025de4bc4362019b0168104c97686c30d841b0436006bf)))) else (if page<34 then (if page<31 then (if page<30 then 0xe521ca039387260e4a1c9039187220e421c8038f871e0e3a1c7038d871a0e321c6038b89860e2c1c5438a07130e241c4438812e3260a1c3c9731343260c1c3897b130e0e1a4b9c97a870c25c81c2c38507090e101c1c38307050e081c0c38107010e001bfc37f06fd0df81bec37d06f90df01bdc37b06f5 else 0xebe1d783e4075d0eb81d6c3ad07590eb01d5c3aa87540ea61d483a887500e9e1d383a6874c25fa1d2c3a507490e901d1c3a307450e881d0c3a107410e801cfc39f073d12e81cf039d92f40e741ce439c07370e6c1cd497c90c126501cd09910733261a1cc839887300e5e1cb8396872c0e564bb839512e9) else (if page<32 then 0xf3a1e703cd879a0f321e603cb87960f2a1e503c987920f221e403c7878e0f1a4b78971078c0f161e283c487880f0e1e183c287840f061e083c087800efe1df83be877c0ef61de83bc87780eee1dd83ba87740ee61dc83b887700ede1db83b6876c0ed61da83b4876811161d983b287640ec61d883b08760 else (if page<33 then 0xfb61f683ec87d80fae1f583ea87d40fa61f483e887d00f9e1f383e687cc0f961f283e487c70f8c1f143e207c30f841f043e013290f7e4bf898007be0f7a1ef03dd87ba0f721ee03db87b60f6a1ed03d987b20f621ec03d787ae0f5a1eb03d587aa0f521ea03d387a60f4a1e903d187a20f421e803cf879e else 0x1032206040b8816102a2050409881210222040407880e101a2030405880a101220204038806100a20104018802100220003ff87fe0ffa1ff03fd87fa0ff21fe03fb87f60fea1fd03f987f20fe21fc03f787ee0fda4c643f607eb0fd41fa43f407e70fcc1f943f207e3269e1f883f087e00fbe1f783ee87dc))) else (if page<36 then (if page<35 then 0x10b2216042b885610aa2150429885210a22140427884e109a2130425884a109221204238846108a211042188421082210041f883e107a20f041d883a107220e041b8836106a20d04198832106220c0417882e105a20b0415882a105220a04138826104a209041188221042208040f881e103a207040d881a else 0x1132226044b8896112a225044988921122224098e1349111c2234446088a111222204438886110a221044188821102220043f887e10fa21f043d887a10f221e043b887610ea21d0439887210e221c0437886e10da21b0435886a10d221a0433886610ca2190431886210c2218042f885e10ba217042d885a) else (if page<37 then 0x11b0235c46b08d511a8234c46908d111a0233c46708cd1198232c46508c91190231c46308c51188230c46108c1118022fc45f08bd117822ec45d08b9117022dc45b08b5116822cc45908b1116022bc45708ad115822ac45508a91150229c45308a51148228c45108a11140227c3b3889e113a227044d889a else (if page<38 then 0x1230245c48b09151228244c48909111220243c487090d1218242c48509091210241c48309051208240c4810901120023fc47f08fd11f823ec47d08f911f023dc47b08f511e823cc47908f111e023bc47708ed11d823ac47508e911d0239c47308e511c8238c47108e111c0237c46f08dd11b8236c46d08d9 else 0x12b0255c4ab095512a8254c4a9095112a0253c4a7094d1298252c4a509491290251c4a309451288250c4a10941128024fc49f093d127824ec49d0939127024dc49b0935126824cc4990931126024bc497092d125824ac49509291250249c49309251248248c49109211240247c48f091d1238246c48d0919)))))) else (if page<58 then (if page<48 then (if page<43 then (if page<41 then (if page<40 then 0x133426644cc0997132c26544ca0993132426444c8098f131c26344c61318131626284c48988130e26144c20983130226004bf897e12fa25f04bd897a12f225e04bb897612ea25cc4b9097112e025bc4b7096d12d825ac4b5096912d0259c4b3096512c8258c4b1096112c0257c4af095d12b8256c4ad0959 else 0x13b627684ec89d813ae27584ea89d413a627484e889d0139e27384e689cb139427244e409c7138c27144e21308138627084e089c0137e26f84de89bc137626e84dc89b8136e26d84da89b4136626c84d889b0135e26b84d689ac135626a84d489a8134e26984d289a1134826884d0099f133c26744ce099b) else (if page<42 then 0x1434286450c0a17142c285450a0a13142428445080a0f141c28345060a0b141428249928a08140e28185028a04140628085008a0013fe27f84fe89fc13f627e84fc89f813ee27d84fa89f413e627c84f889f013de27b84f689ec13d627a84f489e813ce27984f289e413c627884f089e013be27784ee89dc else 0x14b4296452c0a5714ac295452a0a5314a429445280a4f149c29345260a4b149429245240a47148c29145220a43148429045200a3f147c28f451e0a3b147428e451c0a37146c28d451a0a33146428c45180a2f145c28b45160a2b145428a45140a27144c28945120a23144428845100a1f143c287450e0a1b)) else (if page<45 then (if page<44 then 0x15362a6854c8a98152e2a5854a8a9415262a485488a90151e2a385468a8c15162a285448a88150e2a185420a8315042a049938a8014fe29f853e8a7c14f629e853c8a7814ee29d853a8a7414e629c85388a7014de29b85368a6c14d629a85348a6814cc29945320a6314c429845300a5f14bc297452e0a5b else 0x15b82b6c56d0ad915b02b5c56b0ad515a82b4c5690ad115a02b3c5670acd15982b2c5650ac915902b1c5630ac515882b0c5610ac115802afc55e8abc15762ae855c8ab8156e2ad855a8ab415662ac85588ab0155e2ab85568aac15562aa85548aa8154e2a985528aa415462a885508aa0153e2a7854e8a9c) else (if page<46 then 0x16382c6c58d0b1916302c5c58b0b1516282c4c5890b1116202c3c5870b0d16182c2c5850b0916102c1c5830b0516082c0c5810b0116002bfc57f0afd15f82bec57d0af915f02bdc57b0af515e82bcc5790af115e02bbc5770aed15d82bac5750ae915d02b98572933515c82b8c5710ae115c02b7c56f0add else (if page<47 then 0x16b82d6c5ad0b5916b02d5c5ab0b5516a82d4c5a90b51262c2d405a78b4e169a2d305a58b4a16922d205a38b46168a2d105a18b4216822d0059f8b3e167a2cf059d8b3a16722ce059b8b36166a2cd05998b3216622cc05978b2e165a2cac5950b2916502c9c5930b2516482c8c5910b2116402c7c58f0b1d else 0x17362e685cc8b98172e2e585ca8b9417262e489a20b9117202e3c5c70b8d17182e2c5c50b8917102e1c5c30b8517082e0c5c10b8117002dfc5bf0b7d16f82dec5bd0b7916f02ddc5bb0b7516e82dcc5b90b7116e02dbc5b70b6d16d82dac5b50b6916d02d9c5b30b6516c82d8c5b10b6116c02d7c5af0b5d)))) else (if page<53 then (if page<50 then (if page<49 then 0x17b42f645ec0bd717ac2f545ea0bd317a42f445e80bcf179c2f345e60bcb17942f245e40bc7178c2f145e20bc317842f045e00bbf177c2ef45de0bbb17742ee421f0bb7268e2ed85da8bb417662ec85d88bb0175e2eb85d68bac17562ea85d48ba8174e2e985d28ba417462e885d08ba0173e2e785ce8b9c else 0x182e305860a8c14182630486088c10181e30386068c0c181630286048c0825f4301c6030c051808300c6010c0118002ffc5ff0bfd17f82fec5fd0bf917f02fdc6710bf617ea2fd05f98bf217e22fc05f7934c17dc2fb45f60beb17d42fa45f40be717cc2f945f20be317c42f845f00bdf17bc2f745ee0bdb) else (if page<51 then 0x18ae315862a8c5418a631486288c50189e31386268c4c189631286248c48188e31186228c44188631086208c40187e30f861e8c3c187630e861c8c38186e30d861a8c34186630c86188c30185e30b86168c2c185630a86148c28184e30986128c24184630886108c20183e307860e8c1c1836306860c8c18 else (if page<52 then 0x192a32506498c92192232406478c8e191a32306458c8a191232206438c86190a32106418c821902320063f8c7e18fa31f063d8c7a18f231e063b8c7618ea31d06398c7218e231c06378c6e18da31b05738c6b18d431a46340c6718cc31946320c6318c431846300c5f18bc31743ab0c5c18b6316862c8c58 else 0x19aa33506698cd219a233406678cce199a33306658cca199233206638cc6198a33106618cc21982330065f8cbe197a32f065d8cba197232e065b8cb6196a32d06598cb2196232c06578cae195a32b06558caa195232a06538ca6194a32906518ca21942328064f8c9e193a327064d8c9a1932326064b8c96))) else (if page<55 then (if page<54 then 0x1a2c345468a0d131a2434446880d0f1a1c34346860d0b1a1434246840d071a0c34146820d031a0434046800cff19fc33f467e0cfb19f433e467c0cf719ec33d467a0cf319e433c46780cef19dc33b46760ceb19d433a46740ce719cc33946720ce319c2338066f8cde19ba337066d8cda19b2336066b8cd6 else 0x1aa8354c6a90d511aa0353c6a70d4d1a98352c6a50d491a90351c6a30d451a88350c6a10d411a8034fc69f0d3d1a7834ec69d0d391a7034dc69b0d351a6834cc6990d311a6034bc69713401a5a34b06958d2a1a5234a06938d261a4a34909a98d231a4434846900d1f1a3c347468e0d1b1a34346468c0d17) else (if page<56 then 0x1b2636486c88d901b1e36386c68d8c1b1636286c48d881b0e36186c28d841b0636086c08d801afe35f86be8d7c1af635e86bc8d781aee35d86ba8d741ae635c86b88d701ade4cd06b70d6d1ad835ac6b50d691ad0359c6b30d651ac8358c6b10d611ac0357c6af0d5d1ab8356c6ad0d591ab0355c6ab0d55 else (if page<57 then 0x1ba437446e812ea1b9e37386e68dcc1b9637286e48dc81b8e37186e28dc41b8637086e08dc01b7e36f86de8dbc1b7636e86dc8db81b6e36d86da8db41b6636c86d88db01b5e36b86d68dac1b5636a86d48da81b4e36986d28da41b4636886d08da01b3e36786ce8d9c1b3636686cc8d981b2e36586ca8d94 else 0x1c2438447080e0f1c1c38347060e0b1c1438247040e071c0c38147020e031c0438047000dff1bfc37f46fe0dfb1bf437e46fc0df71bec37d46fa0df31be437c46f80def1bdc37b46f60deb1bd437a46f40de71bcc37946f20de31bc437846f00ddf1bbc37746ee0ddb1bb437646ec0dd71bac37546ea0dd3))))) else (if page<68 then (if page<63 then (if page<60 then (if page<59 then 0x1ca239407278e4e1c9a39307258e4a1c9239207238e461c8a39107218e421c82390071f8e3e1c7a38f071d8e3a1c7238e071b8e361c6a38d07198e321c6238c07178e2e1c5a38b07158e2a1c5238a07138e261c4a38909950e231c4438847100e1f1c3c387470e0e1b1c34386470c0e171c2c385470a0e13 else 0x1d223a407478e8e1d1a3a307458e8a1d123a207438e861d0a3a107418e821d023a0073f8e7e1cfa39f073d8e7a1cf239e073b8e761cea39d07398e721ce239c07378e6e1cda39b07358e6a1cd239a07338e661cca39907318e621cc2398072f8e5e1cba397072d8e5a1cb2396072b8e561caa39507298e52) else (if page<61 then 0x1d9c3b347660ecb1d943b249898ec81d8e3b187628ec41d863b0876093411d803afc75f0ebd1d783aec75d0eb91d703adc9808eb61d6a3ad07598eb21d623ac07578eae1d5a3ab07558eaa1d523aa07538ea61d4a3a907518ea21d423a8074f8e9e1d3a3a7074d8e9a1d323a6074b8e961d2a3a507498e92 else (if page<62 then 0x1e163c287848f081e0e3c187828f041e063c087808f001dfe4c4077f0efd1df83bec77d0ef91df03bdc77b0ef51de83bcc7790ef11de03bbc7770eed1dd83bac7750ee91dd03b9c7730ee51dc83b8c7710ee11dc03b7c76f0edd150a3b7097d8edb1db43b6476c0ed71dac3b5476a0ed31da43b447680ecf else 0x1e963d287a48f481e8e3d187a28f441e863d087a08f401e7e3cf879e8f3c1e763ce879c8f381e6e3cd879a8f341e663cc87988f301e5e3cb87968f2c1e563ca87948f281e4e3c987928f241e463c887908f201e3e3c7878e8f1c1e363c6878c8f181e2e3c5878a8f141e263c487888f101e1e3c387868f0c))) else (if page<65 then (if page<64 then 0x1f163e287c48f881f0e3e187c28f841f063e087c08f801efe3df87be8f7c1ef63de87bc8f781eee3dd87ba8f741ee63dc87b88f701ede3db87b68f6c1ed63da87b48f681ece3d987b28f641ec63d887b08f601ebe3d787ae8f5c1eb63d687ac8f581eae3d587aa8f541ea63d487a88f501e9e3d387a68f4c else 0x1f963f287e48fc81f8e3f187e28fc41f863f087e08fc01f7e3ef87de8fbc1f763ee87dc8fb81f6e3ed87da8fb41f663ec87d88fb01f5e3eb87d68fac1f563ea87d48fa81f4e3e987d28fa41f463e887d08fa01f3e3e787ce8f9c1f363e687cc8f981f2e3e587ca8f941f263e487c88f901f1e3e387c68f8c) else (if page<66 then 0x201640288049008200e401880290042006400880090001ffe3ff87fe8ffc1ff63fe87fc8ff81fee3fd87fa8ff41fe63fc87f88ff01fde3fb87f68fec1fd63fa87f48fe81fce3f987f28fe41fc63f887f08fe01fbe3f787ee8fdc1fb63f687ec8fd81fae3f587ea8fd41fa63f487e88fd01f9e3f387e68fcc else (if page<67 then 0x209641288249048208e41188229044208641088209040207e40f881e903c207640e881c9038206e40d881a9034206640c88189030205e40b8816902c205640a88149028204e40988129024204640888109020203e407880e901c2036406880c9018202e405880a9014202640488089010201e4038806900c else 0x211642288449088210e4218842908421064208840908020fe41f883e907c20f641e883c907820ee41d883a907420e641c8838907020de41b8836906c20d641a8834906820ce4198832906420c64188830906020be417882e905c20b6416882c905820ae415882a905420a641488289050209e4138826904c)))) else (if page<73 then (if page<70 then (if page<69 then 0x2198432c86510c92190431c86310c52188430c86110c0217e42f885e90bc217642e885c90b8216e42d885a90b4216642c885890b0215e42b885690ac215642a885490a8214e429885290a42146428885090a0213e427884e909c2136426884c9098212e425884a9094212642488489090211e4238846908c else 0x2218442c88511092210441c88311052208440c8811101220043fc87f10fd21f843ec87d10f921f043dc87b10f521e843cc87910f121e043bc87710ed21d843ac87510e921d0439c87310e521c8438c87110e121c0437c86f10dd21b8436c86d10d921b0435c86b10d521a8434c86910d121a0433c86710cd) else (if page<71 then 0x2298452c8a511492290451c8a311452288450c8a11141228044fc89f113d227844ec89d1139227044dc89b1135226844cc8991131226044bc897112d225844ac89511292250449c89311252248448c89111212240447c88f111d2238446c88d11192230445c88b11152228444c88911112220443c887110d else (if page<72 then 0x2318462c8c511892310461c8c311852308460c8c11181230045fc8bf117d22f845ec8bd117922f045dc8bb117522e845cc8b9117122e045bc8b7116d22d845ac8b5116922d0459c8b3116522c8458c8b1116122c0457c8af115d22b8456c8ad115922b0455c8ab115522a8454c8a9115122a0453c8a7114d else 0x2398472c8e511c92390471c8e311c52388470c8e111c1238046fc8df11bd237846ec8dd11b9237046dc8db11b5236846cc8d911b1236046bc8d711ad235846ac8d511a92350469c8d311a52348468c8d111a12340467c8cf119d2338466c8cd11992330465c8cb11952328464c8c911912320463c8c7118d))) else (if page<75 then (if page<74 then 0x2418482c90512092410481c90312052408480c9011201240047fc8ff11fd23f847ec8fd11f923f047dc8fb11f523e847cc8f911f123e047bc8f711ed23d847ac8f511e923d0479c8f311e523c8478c8f111e123c0477c8ef11dd23b8476c8ed11d923b0475c8eb11d523a8474c8e911d123a0473c8e711cd else 0x2498492c92512492490491c92312452488490c9211241248048fc91f123d247848ec91d1239247048dc91b1235246848cc9191231246048bc917122d245848ac91512292450489c91312252448488c91112212440487c90f121d2438486c90d12192430485c90b12152428484c90912112420483c907120d) else (if page<76 then 0x25184a2c945128925104a1c943128525084a0c9411281250049fc93f127d24f849ec93d127924f049dc93b127524e849cc939127124e049bc937126d24d849ac935126924d0499c933126524c8498c931126124c0497c92f125d24b8496c92d125924b0495c92b125524a8494c929125124a0493c927124d else (if page<77 then 0x25984b2c96512c925904b1c96312c525884b0c96112c125804afc95f12bd25784aec95d12b925704adc95b12b525684acc95912b125604abc95712ad25584aac95512a925504a9c95312a525484a8c95112a125404a7c94f129d25384a6c94d129925304a5c94b129525284a4c949129125204a3c947128d else 0x96e92dc25b64b6896c92d825ae4b5896a8a6725a84b4c96912d125a04b3c96712cd))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank12020) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank12020]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank12020]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank12020]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank12020]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank12020]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank12020]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank12020]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank12020]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank12020]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank12020]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank12020]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank12020]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank12020]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank12020]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank12020]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank12020]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank12020]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank12020]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank12020]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank12020]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank12020]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank12020]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank12020]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank12020]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank12020]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank12020]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank12020]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank12020]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank12020]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank12020]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank12020]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank12020]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank12020]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank12020]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank12020]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank12020]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank12020]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank12020]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank12020]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank12020]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank12020]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank12020]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank12020]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank12020]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank12020]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank12020]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank12020]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank12020]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank12020]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank12020]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank12020]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank12020]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank12020]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank12020]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank12020]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank12020]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank12020]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank12020]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank12020]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank12020]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank12020]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank12020]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank12020]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank12020]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank12020]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank12020]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank12020]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank12020]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank12020]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank12020]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank12020]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank12020]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank12020]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank12020]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank12020]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank12020]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank12020]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 18, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank12020]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<4946) : wantedMask i=outRhs i := by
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
theorem exactCore (f : Nat → Bool) (h : ∀ j<4830, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank11368) j)) : ∀ i<4946, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  exact U25CarryPilot.exactCore
