import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
    let pair : Nat × Nat := if page<81 then (if page<40 then (if page<20 then (if page<10 then (if page<5 then (if page<2 then (if page<1 then (0x18632fe671040392f21080201af143c031e0502318a018040200404318a0180411f18050302fe31c8043e2e060a19110709180c0230dd59304f0908030d02160a0201a502082603070a070c0903070802022a0a09030909032eab028b30027e4f0908100904019d0c40030d05041409031d040315070204872f8503d6203c11060201b431d001f7050303361b0811070d080c0e02161c1c05050e0407070a0a0230e002cb20510f072907033782082913040332dc01c0160a10010e070301af220711020110070403c520020518031d070c05031b02a201d920010f040b080332dc01cf0220040a060301c4110c0c030d0c0309090203cd0818080808040808025b33a10401a4040c030306090236ee0435032105032f8d02b449082f29081014090302bd33d2205b39050401af260a0c1a05042d33cf01800e140d2507053793010603d5010603d1010603cd010603c9010603c5010603c0201008040303120b050b0305040309010205020031be018602010183010101e0100807040201f008040341050104b43284380c0228060103ad010503a9010503a038040321050131cc201805057a0414080103c5010503b038040311050101952b3906180d060101c020100f040201c0201c030905011001d70a0e10080706080101c020100807050601338c04852010080604070132c201020185010236e33c0b091e050233dc0201800a040234c4018056030308010331e801800604040201c02018070302040700,546) else (0x32c202e901bd0226050302a72801980f040602a728019f083005230703318a01e11806040301e535b1020533b10280240304338d03d8380319010408080271018007071206060201872d02a52d32a8045c350803378a042510030c060101a9107061020d0f090335100b0203d931d2023b4f02181703070605040906090b110136ef01083801a80208349910102510080729080401c020100304019f2127090f050308042511070504030c09030425040c030309070133e5040801c80402380102202002021801023001031010020204872f8503ef04033c0c070208010233d21c030c0d1c018f070333e5091728030185060333e50642030e7706033c01031c01030c0408030103db2fb103a310542018070203bc08111404070d070234af01f807033d045108080204b5328a431d14040f070332dc507f071a0106080803260a09081505040c080703120305070801060101061ad20202061ad102023c01022ed903b308670403202002021c0102300103101002020c0102380103180103080802020404020132d2018060070c0548070201cf140d0305018732ff01e0030701a708020e020806042d33d901e003071b028301ce121001070741090232860408340417390702432eac02b37a0640203008023192740c2f181928070236d7032404282503050800,488)) else (if page<3 then (0x318a01801f221622090702328a5d030117010207080201db100e01020304070201c00f111f0311060101b11ac6020201b31ac50202328804018303022fc401e718060b0f263b4b09024001023001020801020410020133cd0411076e08100202420a0201852f34bd0265020c35010301230c0236da0107038c180206039b142904061e060201b35d33d5020a0204260c022c01021d1f030205061d1402019c0b08042a05075b33ae1b027c0f10230204010902180e020f0385070f121c04010509150b026e2f8502af01c01b020305080404b531eb1f241c1c04011709036e2f853f038b152b020813040c0b0230b503953302030520030f09010e0101018e320f121707070d08012f30871b028301804e121001460a0201a708020707020f070301e0100b030401e001100a0438060233d43003040c1406032d01f92fd601b0301c0606780b0a030199070f0918083007022f8502b301804020050332b102b121780e0802100f11270b0231b8372020690126070236e605300f1c050201c027020431c61b213807180818080302ea6018072612060302a301af1237040401c130070718050201f00807030401f009060315050201c30419100403600197080c04320f0f0802318a7b085d0118060332dc01af180f0a110603318a01806001170504349e085c180402042010010e0b0232d05c643e0d050233af01fc0d375b20060401c01b24030337241b0a0e0c0603348601893a031a1c03070332d001db100305338c601f030617030d12090401e101061c0e1b01020c060204b52ebc1c03a90188050302eb308503bf67040435aa08385030050401c01728080c050600,607) else (if page<4 then (0x318a0180400f082106022d01f931866f1c042c251c09024330df7a064021060331850185241802021c0401170a0230a102bb01802f04052f853f02fc26091819100802318a018040200f0503600e080903060807120e091b0c01318a0180410e08220602318a0180370a1f18011a080133d16116380402318a0180410e0824060236da250335040301bb14111c040332a55940241b0918030802029033c81e382a0c1123020103180c0432e14e01fc024201810301170102180c0103953804061203031508010189018734c8020606171108033001cf12120c30060201e0130c032d0502160a08781f050332d37128072105043384502047091728070232d45806620f0f21070201f92f8503ea0921050301e302a42f8502d80192200a1e080233ac303817141406022f8502b301b7092f05032d33fb01b73018050333ac095d1903020211080302eb33ab0a43330a050908032d33fb01b345040433f93006087801073a080401c137020407091711040436a05f210707050332c401e70a08040401f1070106040371412317040401c12614041005025729040f05030d070232d5504f1f01390603019f3029030302d001072d02a5318a01cf0821060301c0012017040336de24190a12050302ff30f931019738050432f004b7020504a80f070904030a430a290a0702050306070b02019901020b3601030109020d0b0301c02117030404b532ae380505120106080201b55b01f72f8502eb018a39070304872f8503ea0c38050336fb0417030436f60c14030402d2318a2501aa0824060301e535910917040520401f07020b0c0a1a09032d3488713e2e020208070c04140c012f9002f8041f14240f1a13050a00,623) else (0x3796020f0705040502050c0a0230b630024e304f050408100212040d0202ea6c0a4102030407050a0202060d00018701e132f6106c0c0b61080101b3018733bd145324500701018933a31812025a180408490a0136de080c030336da150318040236e3130903084806012d2d2e2d3284141101f807030c1217780e0236da0c0c030336e30305071c4406011b02834e01890910030c080301e0100807040301d709100b04034107011010020218010308040c04090503080802021c01030c0103040440030136e308040321050203a41804031105021b02834e018909100f03023f0a0132b20608380801020c080231b87710390f083c070132d458062208381e35080132a420018040010f0f050c090231ef4041250333060136da0c090324090603038c0c090329050436f210020510038c1c09031904062d090101f730cf01801031372b070132f003e707181805032d5b2d32d357204039080433e701f00f0a373c0f0d0f090301e30d080720050232f003a641071424060301b728020414040b0d0818060201c11e020401ef010801bd2001b608120807120e0902338d03ca0f0a0e29072408012d33f901df120e050301af1138030430fc0190084f11050430fc01900858040501c03008070321060101b11ab6020201b31ab502024001022d33a901f807213306022d33d901f008072406022001020801020420020133e5040874182506020c038408020b02151e13090236da28020636fa081904060e1f070131917926181108211b050900,559)))) else (if page<7 then (if page<6 then (0x5d33af3801800611111807030f0b0101c02018030401e10e0907050d06010c0101082f018029081106070331e6094e3222220408080201e1170705030a0601380102180102300103101002020801023e01031e01030e0208030104010130fa105720600a0e100f030a013e0102202002021e0102300103101002020e010238010318010308080202060202012f33fb42027c30080721090236d1010703930107038b01070387010702ff40201008060107080002eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f008060141050101c0300807040230030606040201c0300e030301c038020401f008060121050131f5150f111509016918090132ac2a56402a15090810090a0201bb25020401c0201807040201c0201e030301c038020401e018060111050101c020100f040201c0201e030301c030020401e0100e01090501042c040802051d070201b45b01f72fcb01a5621e421e281a0d050c0a0c100202b1396c0a410203100a040a0101c02010080703060700,413) else (0x1b2101707110c020203090201c0201f030401c038020501e0180703020c0601018a45181e051306060b02d2433802021103040705020a0d0101e001180605050301d7190f03023306022d31d301b81f09100f3a08670a036001970809073206046001900f091f1a0f0f080202d030e61f101001a110030c090234bb01bc241c0309141f09083001040a090f0101e019040205050707010a290609060516070201c02010030401c00f18090f0306070130e6018040201014060233b62f0208018e08111f080301b828100f3a08670704019f28082104042d31fd018e11411e010925410a0501c020020501c11f10030432ac3050018404090f0f0803080e0a0711050401cf1210030401c10629010e05030a764019120f050a05090201c0201f030401c030020501e0100f0302040601318a0180053b200117160802018e322117070504018e3220180106070802080a0010100202180802021e01030e0103060240030136ef1008071108060332c56801fe060c01860130050207220c0120010230100202380103080802023e01030e0103060220030101c0380705090a1807015b33e76001271d03010e090102160d0102b201c30c111f050201807807050905032d33ed0e01ea070502071009021001e10707090706020601da030319020412080130010220200202100102380103180802023e01031e0103060210070400,512)) else (if page<8 then (0x1af1435030335ed571a111028060302a301c0012f08050301952b310707050202339f38018a2e0b0421080101c0300807031e0601329702a80402019720060201b1102f03040503191709050435ad7e12070920060535ad7e1909150b060f080301af12300e04030e724f29070509070301c027020501c1260205348301b9020601a7080623040501af300811040401c001060f03020430050534a83501aa110405180703020c0806042e34fd061e5a180e051e0707050c0235ad7e190920060f0203090201c0300f030401c038020501f0080703021c0601318a0180370c14210602318a7b083d2018060235ab021c29371807060b1401040e0d04192603020c050502eb33b5373f0a050632db01913f030707070504180a01318a01800d333917060134df07090c5615031a0802328a183f0a07110603318a0180600117010215080132f004aa0d070907060232d401853b38040402b301c02018010611070101c0201807040301d72404030e050101c11e1907140d060131b80180370c1d2406022f339177330214300f0a1f1f120e150e02318a01804020180c06022ed802b201803828190603318a0180570a180b06022f33a5353248050331b841401046050401b718082804031e625f19070519070310570a4f270a0e070536960a3e0f11181008050b0a0334a9780a021c172107042d33af01bb25040501c02018030436d608490705050543380510030407070301b70a3803044601ed01a61129050502b301c0020602cf040806105a1006020e022019060e0301d907190402050c080800,579) else (if page<9 then (0x1010020218010308084003012001035919fa02045b19f91e030308023e030120043c030134ef71370301048220020238082003011e1ab802031e1ab7020340010308021e03010804020202021c0301103002022020020204a2010320100202380103180810030140010308020e03014004020202020c030101cb2fa1018801b608320107019707090b01420103083802022020020204a201032018020230010310100202018d333f03033001031008080301400103200103211ab20204231ab11e02060501400103200402020202040301308a01e0180d6a05034a201f03022e30ce019005035116031c090231e8473003036a100f03022f30bd018801b608330707019009046110070804024a3802037a08070109050061480c0305073507420f0f410c0101e0100807033e060101e010020501e10f0807040301e010090605050201e0100f030401e018020501f0080703023c060132d32603486739060102e931c3113f7828080700,362) else (0x1c11a21030401c0201c03040301e11b0102040302fb5e021a020109070201c0201f030401fc0303060402048731e304253741080408090101cf1c02181c050501eb021804140403070402ae01aa1c0218021a02010902060c0102ae01817e03043a03d4020802b101dd021a0201090305090101c020100f040301e00709070803020c080034e10101019d33c602017132c30c01a3040133b40c0201a1040102a531b70202038b018702010180010160010140010130010124010136b84423030122010133c601801d030110010101fc030909040108010101c020100f060501040101020b0200032119040f24060103af010503aa010503a7010503a20105039f0105039b0105300c0222203006040385012120040c0222080136a0241a142e05043e5722281205040e2807050c2c04252b01290707071f0f0104b5328a052209100f111809022f01cb318a1f1808465c0803318a4f36020831210703318a0180053218120603318a0180053b0f110117160901318a0180053b0f2a15070131a237400e1a184314080101952b01370710060232f003d463030536c42b380709070f0701318a0180053b0f11180c0a0901018e32210e090106070335af72290917240407080901318a0180053b380c03070801318a770e5c0e0a0f060a0900339a0711032d1015018a08010180090200,496))))) else (if page<15 then (if page<12 then (if page<11 then (0x180010320023e0301200838030133b1040c04080601290f0a5a0b024001021001020420020102a432a302020818020132b6019f41100f0a6a070210300202201010030132880a02065d0c06070240010320010304020e0301400802020206080301043c020220200202201c020230010310100202300103100c04030101c020100c0305014001032001031002020d0400018060100c03033e07012d32cf0180610f18060233d1611b0c0402027e6010020d0603018060100c03050301fe01eb060c020906022d32cf7b083825220703018060100f04040180601c030502b301f0020601807002065101801f030601e0100c03030638070130e3039d2b070a020a0702038c0c41030436eb010603ad010603a8010603a5010603a00106039d01060398300c030918060133af02a0071504403b0908030904140d0101c0201c03030e060131ba49029f12050909141903050f03022c20091e120202a42fb102d330204c07310b0d0a01328302a7080709120204101018340c0c329b02b9164e040e34a8080c18163618020c020107070b100105040e0a140134bb405501060530070234a8505803040322100802048931e1045c410c06025b651b101405032d358d5b045c0505019f1c410309080c0700,464) else (0x7e01031e01030e024003010180010320010310043c0301018001032001031001030208020204043803014001021001020220020108180201103002022020020208180202201010030140010320010302040c0301200802020404080301202002022d31fd019f411e0109670803201e02021010020230010332ac01c03f0a07110603100103020e020f0400018060100e01053c070130b71b01fd542c5d0310180902018060100e010906020180600d120404018060100f04040180601e0305018070020601e0100e01050438070136e9010603ab010603a6010603a30106039e01060397300e010918060160673701111027070460673701111f18070435ad4737120d23060501c7081107170111070101c0201e01050c060131b2018040201e0a060201c0201e010905022f864503c7041a010306080201c03e020501e01e01050408060101c00f14100c050230b801c020100906030e080001800101700103101002027c01031c01030c04400d0400,368)) else (if page<13 then (0x180403f090b1006024001032004020232ce020189371e07061101020c0b012f8602ac7d043c1236070201e00718032d050232ac0180403f0502210702018d33170a1e05022f8504aa02034001032008020232d401853b390403020602020e571b172a1a06030401030201914d030a12020408090130a1426101e709311e041c350a02018d33201807050307017032d63737091f0111080031e6018002012f851a02c739081f7a07012ed2181b516a018f202011280a022f8501bb01af141d100603318a1c03110c03090418780a012eea1b01bb0196193128017709012eea0198340a01960c0d110303100a2927140f0201e0100f03023c060101e01f020501f00f03020438060134c4500a26262a060102d431b870070e332f21080131907f20211f200a0720090101c0300f03021c060130e901d501b70709290609080301e331c2018d482f1030194e021806020708191001019e2f85038a10018905023381107613040201c0300f0303020a02290a0906023381100183030401c03f020501f00f030204180601328f200183030230a20390030710041559060a0e0b0131e1010431c320200185040231f9200183030301c0201f03020c060134d81c46190d18040506090a012eef02ea40090180050232810e7b030202a52dfe03a22071050230a302f32f090c0e6e070201c0201f0306050201c0201f05040301c03f020501e01f02051a06190302040807012f31b7027e0402318020170971060210080001800101602002027001031010400f0400,562) else (if page<14 then (0x101040030120010310023e03012001031004020202023c03015b01f730f00180600102250f090231e601e01f033e034c07031b03d12903032001031008020202060202040438030132f91b3708213037070101ff060a20040232c51b02ce7c102010070202fe30da2c041827122205381f08300d012e338006127705023392023b400402202002023392026b0303339867020333b54a02033010020233b2126e030332914f37030334ab0104019d339007092005014330b70180403f0a071f080140010310021e03011b01db767a0f05043b080240010310041c03012f8502b36120105e060230861b02d8018230180602028a60601f26120602348d01033392027b0303400103100103019d3397020408783e09080502020602020404020233f801ee0307040318070136f018110e010915070132ef400202103002022f85048a020330b801c03f0355050320200202200103101010030133c42807122603020517090230b61801a83f0a0806090f090132e002cd02027a07180939090232dc7d32180f0a06030180403f0a071106020180403f1210050240010320020e030103db2f8502af5b045c44070201c00f3003061b0c110800,439) else (0x395010603903802050703021c040607050307121c04060e090236960a3e050c270a0e0803070801101d0a09070302eb308503f30c2711070510090132ac245c5f081a070107100a024c3303020202020608040c3303020406020c040c0a012ed802b201803f102a0602318a018708022f21180b0801038c0441060e07060236fc1d03091203060233af01fc020a14247e031b0102090c0136e339031409070601601f0302041724070301c01b21030401c0201c03030606012d31c2018d6001980708074a090301e32d34c70711480603019f222017070502402817050518060301c021020535ab473707071a1a07170106050c01318a0180370a1f180a070201be1d021c010207070201c0201803040707080210170a17070302140c00368f010135e1010132e3010101800101600101480101440101420101200101080101040101021302000391010603860d11020b050203a6010503a30105039e0105039b0105039701050393010518040242201804024209010612060103020c3608010b040c0411330601039803041f0405039807051a02041d0702067e7b06110703041c0403250c01011a020b1a1b0d070133af01fc024232113b0201030105090901020b110132d4516e0304038c071801400502039318011030050233ae21060c0264180e231e07120c0034843b040201ca0501018001011b02d101892040110600,513)))) else (if page<17 then (if page<16 then (0x1804137030401a907030e2a0706030180403806040401c03b0301110502018040380704040180403e0305018078020601c0380601050c10070104b23287431d020a04020c0a0a0101a320020532e102c901881e040501c1021d1e040361241d02011b060336fc010801be0108241d020109120109080101c0201e010504060134c612640a230e10070234c612620c2b06050b080260019807120f38060332d42501b22107050201c020180304031607000180010131b81a1603071007080a720a016001010801020440020128010124010135ad7e0711312206011e010110010103e01637090401380802014001030402060301308601e01c157205023c0102380802020404020140020203014201b607122907210115090001872d0187019e2d5b2fce01af490722730c0103871c09030436e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007011206050711032d0701018830b0018037090f080924090136e437020432fc7d0334040407061b1c0414060203953802020212060201872d34e248030203300f090336e3010603a5010603a00106039c010603993804060e10140700,439) else (0x2eea01ce7c442030012c1a290a0133942807030718472808012f85028b43250b370c02083f030608180e0130a303a3170861050203903807030e1006012f8503b4790604013288010431db047c030201c0201f0302040601329f035d20040231d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f0600201200102080102024002011030020104a82802012d32cf01f8071110202108014040020278010338082003010180010340010308041c030104c0010201c03807019004020180010340010308100202040c1003012f8501eb01e01f0908032d090901200103081808030130a102d82a281009600c05090140010320010302040403012d31aa02d423180601500803201e02023808020201c03e01050c0187060338010318010302060217040036e1010603a20106039f0106039a01060397010603920106038f1806011130060131d52e018d018f091806040e02100a060105020d110731d52e029c09180402040e02100a06010502010c030630180228180136a136072101190707020180350b350406210701329b02cf520d190606070235901b7e070708120705019907120f1a0706034001883601051c1e060418600b05018040380601051c070132f11b03d21230070713160900,470)) else (if page<18 then (0xa0851271f28060132f9033047201b25070132ac01b0103f03020221080133ae06126f040203b252410302400102082002012d01b733c60f0c02234820180302050d02021e020134a21709200180101807013298710b052057060201c31c20030e1706015001a807120f0f20070201872d31bc03a6483818070210010201952c28120410060133ac019f020232ef01032f8503ea400302083802022f85048a02032eef03bb4f030320200202201808030134a9024020060921070331b85a020c101533170804318a018d330f080a060301f631b2018d020826230717090202be2e32cb437a160707016001980703152a060332d4254a680a180602018040350a0513060232d401851a18380a0602081801c00303400103200202025a30b05c0c100f3920011701060c010a08781f23050201b334c41f201b261f071c050a012f34b4320520041b070240010320040202029034b432230303060909030a0201c0211802040501328402bb19070a0b070501020c5011140319100030a201a21001c0012e01910701328a010231e101022d31df02022eef02f04303022eef03902303022eac03ad0204018005012ed702f4407f04012f8501b301c01709220579080133a5200e127105012ed701b3019f22371806022f8501b301c01709220e700801308a01c020180316060231b0180202021c18030c0a6f0b0101e0180703023c060101e0180711040201e01f020501f80703020c3006012ffa1001c0171803100f4629180b00,550) else (if page<19 then (0x18060020401c0201c02011b060004b1010101c0201c03040201c0201e030301c03c020401e01c02010181050136dd0106039e0106039b010603920106038f0106038b1c02011130060136dd0106039f0106039a01060396010603920106038f0106038b3c02052f35830672031c061d020109180c012cd6067a06040101c007160a170105070102831e1e031b0306025b33a920021c641f1f07170102031a0e00018001012f2f2d33e10264070807510a012d32cf01f80711014e070101fb0411074805012e2d33e701870402028e2f32f5306f050230f501ff061337232d070234f901032d34ce020334817a2003022d34e6020334810192020334997a02032f34b43203031808020235b2050199030334c6126e03035d33e7671f0403358f3207030334b113370346060140080120010308023e030101ff030e13040220010308043c03010233cf019e0105050233cf060e0401860103023b090101f8010612040301f807030f1e0502359901032d34ee02032f34b43a03032001030801035b34ef02045b34ed020434c206018001100502020e0202040c30190400,413) else (0x39801060394010603900106038d010603883c03030e10060131b7186806120c06011a0109090c0506012f8504ad0202328f01044331b6200183040231f920087b040231d2021c220205170d75090231d9401003033299080873040231d03f0505071a060a6809022eac03e0020302f0704d021c050003af0102202002023c01031c0402023e01031e010302020180030120010201fe010908130502040102024002010180601f06030835070110300201338f6007050c0c0402060c290b0101f731b724015b25060101fc0309191f21060140010201fc03091821050240010331f81a2503050a2c20080204010202200201081802014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02040301018040201c030501403e020220200202600103201e02023c01031c0402027c01033c01031c020203012d01ca31dc610403018040201e0402018931bc206f1005025a31cb040d610e040c08024331dc020431df407d03030180403c02011b0600,377)))))) else (if page<30 then (if page<25 then (if page<22 then (if page<21 then (0x1e01e01050438060101e01f020501fe0105040830060102e9019e2ee903bf070e322320090101c03e01050418060101c03e01050c050201c03f020501fe01050408101e07000180010133af01fc0d375b05032d33ad01fc0c0344060433af01fc0c0f384c06031c0440030120010304023e03015b34e6040739050134af01ff12160402200103040838030120010304100202020e020208083003014001020420020136d703221d031e060135bb0704282a1a3b07080232df01c9020806010d19071401050a3c0b15031102018633ac28083820011a080135af135658040335ab040b03073011132e04260a140d0101c01f20030608060206050c07200a0713080110100201202004030133b301f807030e0829371f033e0b022f02a5328a05161c2918080201b501b633d4053209200117030a0104ac010201c03f146804026003031903061a031c0902038d02420418050236d7251d0e040301c03f0306081106024001032002021d04003286010231dd01022d31db0180030131a21827031503060105040203750d0130861001a12f1c060604740901308601e01c06010d0602308601e01c030531a24206081006060870090131a23f0306081001050402040a6a0d0101e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060101f731b70180240401319c1b0180061e050131b60401830303039d3c03030e101c0700,526) else (0x100452130e340205080332e15201ff050c313942040107100c010180403f0504090f0701019d319101804044040c0c080130851c02d85b5718060201c10e3005050e060235ad7c071226030707070902028b01c03f030f0609070132ac0180403f0908090708011801b70a062003150306200a002ed70390019c03010180010132810808720401029033c8140a384706031e0240030120010302043c030101f8318a5030053b390701200103020838030120010302100202040c0202080830030135ad01930a202205013e0220030132e102cc01850e2d05022d31ab727e0f090731012f01090f290e0234e8437e0a080d060332e102c901880e0a231f070135f7661f1a0605020204020235b2024037031c23031c090101ff0608221805024001030208020234e8437e0f040635ab027c040b0a0623080335ad01840c171907060201ff0216062604060236d70102162b01030118090101091b1d020109130801018934a4021c4d2e2a0a12090101c31c200a0711060140010302100202080810030131d902cc146a07211a150a0901202002030101895b33c97e07211c0104170a02019d3191018040480810011f090032b20102328701021732850180030130b201c01d0a1706047808012fb3029f1e2207170d75080130b201bd0624210870070130b201bd0624170613070230b201c3242604032f861902b1490710040b080330b201c31d28050a06022f8601a101f20710040b0901690a012f02bb432eac02eb018006022f02bb2eef02eb255b421e0800,564)) else (if page<23 then (0x40081803010180010340100202020e0202040c0202080810030130b858681709270a2620110f210c0002860180600f10063b070101b5328d01800f401107203909015b32e75f210f52022508022d31ab0190600f0306083030031c090d0232e8750b3010030c0a071f03060c025f30700504030180601f030204380701018732f304180a08027c08020180601f03020c060203db30b201a01e221e060c0e1f090b030180601f030605030180601f05040401807f020601e01f030204083007012d32e90180601f030e07032d01f92fd6026a740c061633111f0c05070f020180601f0a080606020180601f0c080429070135901d019b030204080f21090133e701f00f0908303001091503061a1e0e0131aa0e4e0405181a05031d0a0235ec10102638051c070131b2018d020826061d03080235f760031c060b12070401b55b33e7600324100b02011b0b0132ac01c708300302021a080132ac018047083505032f02a532860405161c2508030180403f0302041807015801f82f850285720e0a06012f170a0c02018040013e04040180411e200505060202bf338b21101109050917350a0433b301ff2121361030050401170b011c01806309031005041c09031c0180630c100903190b090235f7630c10061d02010a0902019d2f3286040503173b0706110b0130e701a52024291320401f09080f110d020180403f030401c7041c18030e060235aa01072d34e93f081801a0060430a1028b01c03f0404018040033c0905032d34e93f08380180060535b03b450a30050534b07d0207359815019b030601c31c20030605030180403f05040401807f020601c03f0302040503028a6060450308060232ac0180403f0a050335aa08380180040501c10e3005050710200800,646) else (if page<24 then (0x202002011801011401010e0101400102380102040802013c0102380802020404020140020225040037040c04080703020c640a0136de0d07030403941503180425060101892d32d901f0080741010a0c0b220c0235ba044045040434e04d0190030536e3010603a4010603a00106039d0106039901060395010603900804032120060136d703110403101918080136fe041904060e0601028f2d328b01e0100f030617350c03090d0102cd3e0503300a0e070234a908067211050501c00130070705060101c0300807030224070034fb018402010180010131e40718050c2d06022f8501b301d70a1a16264008010180010320023e0301018001032001032f8501cd01ff140a04060202023c030101800103200802020206020204043803010180010320100202020e0202040c0202080830030132860104329c0204570402404002022f8503ea02032eef03b337030332880c2f03033280180817080a26070320202003010180010340021e0301018001034004020202021c030101800818210400,386) else (0x4531fa0204328d01052f31e030100185050231e643020332d201042f32a5047c04022f3290102065050230d601f0080406021c5c08023291186814040232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f0302042807000180010103f05002013c1a9802023c1a970202100102080102024002012020020140400202780103380810030104b401020180010340010308040c0301041ad00202041acf0202400102100102300802020208020143329235018d04023b1a9602043d1a95043c040230100202300e02023808020238010308060202019d329b7c0e0302270700432ce70180030136e1050a180623060136e1010603a20106039e0106039b010603970106038f0806012120060133c4070e5408110601018040380601050c07012f048530a03835542f070401c0032d0807032607000180010150010135af7c154604010801020440250300,353)))) else (if page<27 then (if page<26 then (0x19d3390020433de4f07090402300808030104b52ebb03cb04056306025b31bc020d0230e001ef083018380671130520110d0201852f34bd022d370742080336d70106038d01065001a8071230050336a03707142e05035001af1206200a070708014330e570503807051b1424120b0201af14240a080502400103100206030140010310040429040033c4010232d40102019d01032d32a9020232930102338343020201b430a302f5022c05027132a3020433b40c02040180050133bb010332cf40020332ff1020030231ac01c03f03021c0f690801339001c00f210f0366070133c61d63030131c401c32d030531ab01cf2911040532ec030c0c092004080a1e600b0131c401b70c240a30060231c401f1070c1c050330d002c42107170504339421070c04071107033288380401050203190c015f0b0132ff1046030233c60103339801030390133d03021d2043030102d3329010043d050302d33290102021093f070101f0080703040602060103023c07015a33a026182f1029070101f0080721040201f00f020501f80703021c20060132ec3f05050710010302134c130c0133ab070977040231e6436e0302328302dc07031206174e080233c6160c4c040234c43822262612060132cf30100183040230a102e307182d0b03600802339701046f32aa205906280600,492) else (0x1f00c0321040201f00f020401fc030918200501019d32900401830e050134ab0104019d339002080b050133842b0d07165d0a07013592051a40050501349001020187338d02027131e601bd03027131e030100183050201cb2ed803ad700402338f0818630402318001c03f0505170f5112090234b20103019d339702033381010332910180060c04023285018008022c0500018001015b34b37703032f34bd026b10050234dd018202032f34bd027304030808020233d70671030401b63383224f0f0140070110010308023e03010233d70a027a01033d080110010308043c03015b32d101f80712060731080134af0206066407070206120a0234b96a070708040e2f080135e3010302be32f4020431d9018f020310010308200202021e0202041c2003012d33a901f807051c171808014001020810020133cb04080664061018200f0a012d33a901f80721050301f807120f21050231ba1b2a270a01f0081c0209051c04074d0f0401f80106210f12060234a8080b018d0807050d080234a5146a07070c25070334a5146a0721050434b96a07070812170a0802020e020101803d122907050907015b32b101f015018205030838020233fd010333eb4002033010020233fb37020334ab070908290500,466)) else (if page<28 then (0x3001023e021003010c010140010302080803013e0102301002020e022f03003390010232d301024332d102024332cf0180030132bf0e28200a18060232d83107070907050d59090101f00e010938050101f00e0121040201f00f020401fe01091820050134ab040f030132be02081c610c0601338a010432c901044532c7087804023397022051040201c03e010504082e070033d401010180010131bc3e02246e050132b05e02012e33d301840602066a030308450b010c044003013e010132c2140202100103040838030101f0030c03061823070110010304200202081820030131fb018013030101891ac60202018b1ac50202400102300102041002010e01012f976e01b60a460a660a0909012c1ad802052c1ad70e023e05023c0102301002022c1ad802052c1ad73e020e05020c0402015b01b531c43801800a2e080a0224030f3e0e0201f0030c031f0619030801022d02002fb30390018f030133ab040f0182040132d001022d32a5020245328f01800301030c0c0920020a0222025e0b0101f00c0309382c0600,396) else (if page<29 then (0x3392023b030333983702031030020231f201d429020c0c24070234ac0c2905051748070335aa1030030534a2172948211710070101800103400103018701e332bb0e161a020e080134b96b06030507012b0d0901018001034004020202020c03012f33a70196026502030902330a0201b532ee020406020c64080631050b0d01012e2d2d34a02020501917060a0c0135b208061032301e20080233c467020301f831ce184f040333fb0104019d32e0020433c637300709050101800103400808030134a2170920483806032d34a0170920070c02340e290a0c0202eb33cb08065507063108003299170d6304012d2e31d902d10e340e2851090101f00f0302043806015b01872f31f5080187043c29071206310d015b33b301866a0708060433b301866a0906031e070201f00f03021c05020192020b0109050301f00f020501f106080306050301f00f05030401ff0302041820060101f00f0622040201872d5b2d30d14c061801e710080920182f11171912011b01db762b4f0f030621170a0101811e213f040201ff060a030401ff05040718081107012f86028a019f08191f29070230e201a404183f0504018041023c0404048931e1045c20030607021c028a01c12e1305040180403f03020408070132e15201ff212136103a08022d33ab0801f10608210f0a07300b00018001010e024003013c0101100103020838030110010302200202081820030101f00c03211d050133ac0180112f0400,541) else (0x1cb38071704041e21070704053f070304090712070201b7182906012106037a01c0043b0a080f0f080201c038072808050201c038072e0205022e213e0801b6030702151906040401090107080805090151170171329b4b35040101f806011130050101f8060121040201f807020401fe011110200501010d1806130505070a1004520c02070f02270302050707220a030a3503020505121908030a350307170b0e470a0901712fb203957c040201b430a302f520601c04360800018001014201014001010a010101a50102400102040802010601014040020201c1370721210502780103380802020404020103df010303da010303d6010303d3010303cf010303cb040333040003ad041d03040236d703041e0405038c030919040536da1e04030536d822021d0201090701452d99067a060501595b33c64048090f081d010405320d00018001012fa002ba3505050e096f080133b51a40030110023e03011004020202023c0301100802020206020204043803015b01b530a402c91b0203270c023320280d0102d231da0c290505174827090110200202021e0202041c0202081820030101ea01807f0603081f07012fa002ba0c29030205170e510a0203802fda01c71709200a0f1011460b02404010310400,469))))) else (if page<35 then (if page<32 then (if page<31 then (0x34b96a070f120f060301ff081a0e080a060103db31d0060c0d410d540802400103083802022d31d902c9177404082b08023e0208030134e8437e06040501fe0105090a29060201fe010e0a0920060235aa2020500a0c1d07080135aa103048040536d802041e040434a00f0107294917061d02050b0101ff020c0a2c050204010235901b027c0e050534b96b020b0135060301b55b34c80216062507032e35ab027c040635aa404107040536d701061e1f05035934d202116b0708161a030201040d01400102080102780602030101b533a9771030050434a20f01072969060334a2100729571220070201805f100c04035c33c6170a1f51171d010301370c0004b1010133b601023388010232cb01024332c902024332c70202019d32970401800401019d329b077904017132c30408780501338a010433b404080276050101b430bd02ca3b030271070101c0380601050c70070132f91b1e0a071063070101c0380601051c060231b601c3390212050301c0380711040301c03e020601f80601050c050302bb0e31030601c80f2c070707031060090131b601c03828015f060130cf02df2b030231b601cf290625050201cf290724040233842b141604022a07070703021107020f331707065d060101b12a070e03100e52080101c0380601052b060201c03b03011c14060201a33f070710050302b803152a17071251360900,513) else (0x8047c030102a3140d21070772070140010308100202040c700301029c07050c310707056d090140010308010302200202041c02021010600301048731ef400e5c050121070709070803025509011302bc040501061307060c0f05090d0302a62020210806015008010711101705050710010d0c4f0c012e2d34a22020410742080101b72d33e810560503060240030135ad027c071131060108010302103003012d34b96b060807042f08012d01b431f70187086919062a090134a20f01304227060235aa01062d34b1771030050435aa202048040335ad01062d34b17a027c050433af01847802040e303c07090301f902042104022d35a402052f34bd0265060819070234b3066a030531f302b0020c0e0a1e020337070f0c033484018e0140161a050a12090201f801061110050201f80711010f05025b32cf01f807110e02210801080103022002021010020201ff050c070a050201f8030421040301f807111001200601368036110b1f05015b32cf01f80708171107022d33a901f803052f33a9019202640721070301ff050d0f0f1206012d33a50601f90608131d080234a20f0e23482106032d33a901ff0819050334a217294804052d33a901f80711050433d801857a0809050434b96a070f040501990707080210060334a5146a07130e060301e332cf018078180e0217080234ad01807e1514050335ad01930a0a1605023485018006731e0c140a370900,529)) else (if page<33 then (0x1807c020141050101807c03030301807e020401fc020121040201807f06081320060135af027a0212060a0219070a013383010431e62b0180030233ac01043381067a060401019d329b096c02053a07000180010171329b0e2f4005013c010135aa08385632050108100202020e30030108200202021e20030140400202380802010180020603010439020034be1c11080710061307073a0b0135af7c07030e050201f80703020c30060132fe20044d07142d07015b32d101f807050c070722090130d002b118394f21060201f80703021c050201f807061b040230fd02b11809060188060330fd02b1180f72070f07032f35a30703050706035b30fd02b1180191050434a50406020604660e0206120b0201f80705030401ff03020c040301ff060b030333ab018e6a070a07060302b11801880f0210060201f807050d040332fa01f807080a050301d201ff050c010f060234b96a070807040e070201ff030e030d05025b32cf7a027c07110e080334c90711010d0220070101f807050c111f060101f807030e131d060101990707080120060201f807140418050201f807140d0f11060134a20f0e03206917070201a00f02070a16090701039a02060105080404080414080c0134b96b0608070c0604010605060709061a06090133cb040e094e130606021125040c0134a00f0809204f0218170603380c0003af01023808020206020180030140047c370400,527) else (if page<34 then (0x1fe0109030401ff05040810050201fe01140d2005010601f8010612050406080a09061a060101fe0111150219060101fe01020f130c11070135af7d0c120818033e080031ae01c03e010182050101800101308601c736144e050104023e0301380101020e3003015b31d902c91771030c2d080132df02ce0183030e2b06011010200301404002023c040201018001034002023d04002f33ff0184067203030e080201fc0303060830060101fc0303090c2906015b5b2d31ab01f0010e09031520300718250f0101fc03030618050201fc0309030401ff0306081020060101fc01020918011f070101ff0408030401ff090310040301fc0318041411060136d701020702191d023c0900348301012f850102432eac049003010180010132cf301076040133920271030132ff10086e040132ff102003022eef02ea40105605017132c650030131b001d9070907030c0a4c09017c0402027e010302024003013001012f02bb2eef02eb018025060104010302202003013c01023e0204030101fe0102071820060201fe011110031d030701040202012f33ff018406720311111f090201b331ab72027c0f103131021c0b045b32c90201fd0207152308035b30fd02c9170971171b02013b0b00338901022d338702022d338501800301019d329002080b11613a0800,488) else (0x2f32ff0202019d32910180030131b7057b030101c03f020601df200302040870070131fb146c0301030306082b0306070301c03f030204180602030306082b030717080201c03f030e040302a4070f1019070a0703030603052b09060401c03f05030501ff030204040402a4161019070208070306051c170a0710070201fd16290502110960080133cb080202030306082b031e07080202a4161019070a150259090130f301f9261907050501991629050202180f51090132835c01c11801060209300106110c0232ec30140c0718034e0801338201ba0320031905010905054c0c015d01c0112e090810164a090131ad01d00a0e03060603082611010603010518090232ec490e1011050231d20201be02201f070a48090130a202d308030619030b0a090202bb20110b05030c0505470a0101ff030204083006013291552b0301180504080f050c1040090201ff03020418050201ff03020c040301ff0306030401ff05040810204007000180010132e15201f807141c12780801019d31d8112b060e16070204872eea03c50e0402338b010510060920220c0602048732af080654050102043c030103f001020404380301040c02020808300301048732af0e2111220601028d173085028b33210601041c020208180202101020030140400202023e023f0400592dd90180030101fe0105040830060134ad019d02401f15060201fe01090b2d050101fe01050418050201fe01050c10203e0700,540)))) else (if page<37 then (if page<36 then (0x1d70a0f09040301d7091001080605070101e01008070302440700038a0180020140027e03014004020202027c030140080202020678030140100202020e0202040c0202080870030140200202021e0202041c0202081802021010600301140d021518101207020e01cf22050405050401460a012d018834a5047740060135b2185f04040202023c0301020602020404380301020e0202040c0202080802025b2d33e0450183030507022d33ab02062d33a901ff03020330070135af7c070e040235af7c0c092a050101ff03050c24050135ab027b200402021e0202041c020208180202101020030135af7c0d1704020389030b0602040a070201fc0311030401ff040d07091b060101ff0c0c0a1a050134a70c066a0721060201b533a97c018304045c32fc0185730705042d33a901f9030533d801857406040435ab027e05040401fb0411030301f807050c04032f33ab01f8070a071007020199070f02020e060234a7126a07070e0c17080101ff05030911050234ad01800184010b100716080101ff03150c14050135af018912140c050101ff140418040201f708061b0708410700048a0101338301022d33810180400400,437) else (0x32f91b213f040232f91b322e04020e22351b30050101f0080703040602060103021c070101e0180703020c060131fe01e0030d50012610090901018a308d02d0072a10050a0306013b0c0233fc054039040301e0100f0302044807000180010110010208010202200201200102080102021002016020020270010310100202100802027e0208030101800103200103100404030110100202100e020218010308080202180103080103020602030101e010080601470600018060100e010504460800018001012d31f102bc0324293b24080110010208010204200201200102080102041002016020020270010310100202100802027c01031c01030c0408030101800206030110100202100c020218010308080202180103080103040404030101d127020301e0100804030501200103100103080202450400070708120f1907051d430a01018060100c030306440800,336)) else (if page<38 then (0xf0c031d100f05053b0901181b03d12e040101f00c03091805011802ec019a14040101e01c0303060806012d33ba100183040233fa010433cd027e024c050001800101181b02d1018d22050120010120010204010202100201602004030101f00c03030160200202700103101002020c0202030101f00e020201fc02014b0400018001012d35a81003022f34bd0273040308080202038c07080120050110010308021e030110010308041c030101f708060a040201f807030f06180601308a01d92c1a2005021010020231d101fb0735095706032f34b4320303180802022eea01ce7c73222c0207025b34d002045b34ce1f03035b34e6070110050120010308020e03013680361c0d040120010308040c030130891b5101f940502007020818020232b601f00f0504012607031b03d119030310100202100103080808030120010310020603012001031004020202020449040033d2010233a701022f33a50180030133a106122a6f050133a1063c1e51480600,372) else (if page<39 then (0x2b5010a01b20d0f17180703020d090201f00e0105410239070101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e030120010310010304087803010909101a22025007012001031001030440020208384003012e52020201ad4f032e04010c0420030110010304081803016001031010020233af01fc0f0c295b06031c0410030120010304020e030120010304080803012d31cd01e010143c1d200802600103041c020210100202700103100103040c04030101806304180a0806022001031002024d0400181b02d101ae040133fa010233d101022d33cf018003012d31cf01e0100c06060301e0100c03030678070101e00b060b0309294f08012d31cf01db150c061d1c080231fa0201de100216270c0802121b033004084507012d31cf4001a01c0606181c440a0101e0100c03033e060231fa0201de10021606030201de10020d050401e0100c0309050301e0100f030501e01c020601f00c03030638060201e7090c03041c21070202af0c0a0c03091f1940090101e0100f09393f4c0700,411) else (0x30b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133f83e2f0302602002021b02d1018903035b31dd01e0100f0a16070310101003010180010320020e0301181b03d11d0402018001032004020202020c030101800103200802020206020204040851040001f00f03020418060130f0018048180718030e08010180601f0302040850080003af0102101002021e01030e020180030120010310047c0301200103100103020878030120010310010302404003010e022003011001030208180301600103101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e01050478070101e0100e01053c060201e0100e0109050301e0100f030501e01e020601f00e01050438060201ed0a0805043503404e0900,338))))))) else (if page<60 then (if page<50 then (if page<45 then (if page<42 then (if page<41 then (0x1f8071101060a06011801021e020803010401011e0102180802020602570300349c01022d33f302022d33f10180030135cd69020235c838020335e818361c040101e333cf01800e14050101f806011110050132f37c150a0b050135b20e573207010356080035cd0186020101800101080102042002011e01011010020135aa0838560a0c06011801021c04080301060101018219d60209018219d52002085806021e09021c010233c801890d120402180802020404020102550200349e01022d33f502022d33f3018003012d33e8086124050104030b0103120601039c0105039801050394010503910105038d010503880403111005015b34c81e020b0501359c01022d34f102023499018502022f33ce180801830502349e01045b33f302042f33f1027e04022f319702b10d0102070702070f43300d0201e134e40f030235c601035b34ef02035b34ed020302e015027a0403358f3902035d33e70180030434c44d330604025407000180010130b71b02d12e5b20510700,378) else (0x1c03eb0202018001032002025d040032e102c9087f061806011257130d17050135af7c06030301fc03030e10050135af7c150f5c05002d34ee02012f8503f00201018001012eef039060030130a302da40084e05012f33ce20403e05017c04020202022003011801011c01021e020403011e01021c04020202025b0300022d5a34c704022d349d02022d349b02022d34990180030135ee5639030101d001fc020401807c02012105012f35831e621e0501022d358918740c06012f349502042f3493067a065a06000180010108021e03010804020202021c030108100202020e0202040c1003016020020234817a02032f34b40204308a01e0180d1a05030818080301018001032002060301018001032004020202020403015b33e7671f04025b34ce1807015906002d2ec5018003012f8602b277103905012e2360030201f807030e040233d701800806571f020802100a012f2ec1047c045806000180010106022003011c01d201f906051d06011c0101080103021010570400,379)) else (if page<43 then (0x34af01035d33d4130180040101e01f030204087007015b33ed011069050101e01f03020438060201e01f020603010d0b03020c070301e01f0306040401e01f05030501ff030204083006020705050806052407021404060b07082140080102ad0c130903080c243d090101e01f06030835060246019a1f07020902131a050a0201e01f03060833060301e00f1009010832023b09015d33e74d33040101e01f0903082d0f070244019c1f0504270c05030c310b0131d62d3d2001c0042202011919050609040f0201ff03063803020a02022d0a0107030908042918070205050731061128070101a001901f090f19100f08035001901f090f1913020a0a270b0134c20103135a26030130fc02d30e0a6818060134c201035d33e76d030234f00667030234c45a1313040132eb0e3249040301ff0302040810060134c45a1b0b040135a90f0829490602060a090106045a1c040435c00a6e080402046008000180010102041c0301040418030102100202040c02020808100301602002022d01cb31f80f0b1e07030f090401cd30b201e01e0a050a080803021e025f040001fe01050408105e07000180010159328101a30455030c1420090104021e030104080202020618030104100202020e02020808100301602002022d01f9308601e01c0c06052d31ff01e01c03090314080302a4010a2d01f931e105230305090b0903041c045d0400,517) else (if page<44 then (0x4040201026502005935c1020134e8010234c101022d34bf02022d34bd018003012d34b640310a0e060103860d01020b0501339e427d06040135e601022d35bd02022d35bb020234dd018d02023384018502022f34bd02042f34bb027e04022f34b0084043050231d901801203023485010334b90140310e050303a6010403a20104039f0104039b0104039701040393010434b9780204080402720804026408000386010202ea0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c02020808700301023e0202043c020208380202103040030120031f0204063207012a01b607090f05061f090f260b012d2d338401ff1230241220090102021c030135ab027b080402020602020404180301020e0202040c02020808100301048931e1043d0403028e33ac04402d150a6108001c03ea020134c001022d349702022d349502025b33e902025b33e70202338f0180600300,358) else (0x2d358b02067a05025d34b701202039060234a908067204035d31f102be0801403108080234b108012057050334b10801710602066a08000180010108020e03010804020202020c03012d35aa02032d35a802032f34bd026b04030808080301100206030110040202020204030133d70b521a0f0502038c070107016906006f2ee50202592ee3018068040001b733d4018c03010180010106021003010c01015b33d90180030234a9080672080906010801020e020803010401010e01020808020206026703005935bb02012d01b634e103015e01f632eb030101e333d4018d030134e601022d34bf02022d34bd02022d34bb018003015b34b207012063060134ab0e6f060f05012d32ab01ff101117500407090133e25229030203ac31d90e720e05022f35aa020434b971040b046606000180010132aa2001c01c030a130318090133da01fc06021c20470702080102041002010e0101048931c5080854080c07012d31ab01f00f0a0631331009020801020c040803010601015b32b301f0153b371007026f19e802077119e7086806020e07020c0102080804650400,413)))) else (if page<47 then (if page<46 then (0x2f3583018003023585067a03022d34ba4031040232cd02b00e0a0707041e261a0a02338101fc0608064f210406720a000180010102020c030132ad181b02ff4b080602020602020404020235b07a06020871060034e301022d34e102022d34df02025b34b302025b34b1020201e333d70180030134b3067a03015b34b901403905013282019101a60931100e010b160a0101e331aa2501f80a04081260090232eb0e12204908060101b532a501fc0c0f0920400a090201b732eb404906027007000180010102040c0301040408030101e32d33ba02402e0602020e026f04000180010104020e030104080202020608030101e32d31ff01bb41030a220802040c0403011002026d04003481010133d30101019d32e6020132d001012f34b0018803010180010133d010205e04017132a30241040132ff10083e040133e3010232c620020104b431f0020233dc0c1b0301100101080101040101026b02005935b702012d34e702022d34e502022d34e30180030134b10107018934af0801400504018932a901f80a0408122f3106080b01358a010434e101042f34df02042f34dd067a066a0600,422) else (0x7c01030202027b040001fc020121600501181b02ff52040101fc020141040201fc03020401fe0121204005011b6b01e01f05043813137a0a00018001015b328602b333170d1208080102020479040035b00102358701022d3585020234ab0102018934a90180030101e3319702b00a02030732080233b2010632ab01f80d1b20400601338701f80d12482106013585010431d90e57030230f9124315040231d049170d1b050101e3328601e70121180712080234ff0d12291807050d0f780a000180010132c401b11e01c0171810120e090202060277040001ad01bc040803040313130703760c000180010134fe023e030234fe10304c04012f3583067508050104020603012d31f702c331251a0602040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135d9010135ad010134ff01015b34d6020101e301022d34d4020133fc010101800101018933e17303012e35a267030103dd2ed80391460401358f01025d34b420030108010104010102730200018735af020101e134d50201358d01022d358b02022d35890180030102983f0402142404081e720a00,427)) else (if page<48 then (0x29f1e170b180601020708060b0205170303010d040101870900359a010103ac318b65030101e0100807040201e0100e030301f008060141050101c0300807040201c0300e030301c038020401f0080601210501038215020101c0201807040201c0201e030301c038020401e018060111050133da01023f050507100109040c09011c110803062d34da1207070906041e190703060e010b080102f9080703020c08070202df100e0109060a070101c020100f040201c0201e030301c030020401e0100e0109050131be0102039f0103039b01030397010303930103038f0103038b0804030101c020100f040201c02018030301c030020401e010080703018606000180010135de41170d1201810600308101800180030001807f020035ad01022d35ab01807e04000180010101ff413b027d050035af01022d35ad018003012d33ad01fc0c092f060233af01fc0d261140060133af01fc0d024431060133af01fc0d12251f210701338702a40d261f131f0701338f029c0d262d07030e0c090135ab0d12251c0303140a090135d8010435ab027e027c05000384010202ec010202cf01020202018003010240400301018119d60205018319d504027c047b0700,449) else (if page<49 then (0x20200202180102300103101002020801023e01031e01030e0208030101c0200717011106020e2306070b05021e19071308050201af181910040401c02007090f0307070101c0201003041c140c0309040f07030c018f20310b05030c08030289083007080505070104010102b30806015e05023e0102221ab60203221ab50203202002021e0102300103101002020e01022d1ac602042f1ac5040c0402380103180103080802020602020101b7010901a70802040c040b07032d2f2d31ff01e010060501c1030b0208074107027501a8070708021007050106120f28050401910e0121160a06042d32fb01c0300807060301f107030421050201c0310e051c050202b630080a061706022202af11010f3f06035b32af01b70723170707030703021a040803020c0e021e1a070502d7021e0218050211080201e11707050c050230a201b101dc1d040401af121f03052f8501bb019f2404062f8501bb01c0031d05052eea1b516a018f1030110805018d0401a229040d100f0803141104080703090c080302ca4603071001030b0803308d02d70a201005050a01b60a20030d050a0909020f05050f08071b08080806080c0211190e0703060111080312200601060b06035602eb0e01091008060101870a00,466) else (0x3e01031e010306021003010711010f1a07060401b718290601051c070201b001c33c03044902b304022d0e060301b001c03f0509050301f9070f02101a070707130a02029e152c070e040f070218070804111f030f08010185019f07183a0504019f2237030407111335040407050a21040501b201bf1029040401c02018030401e10e090705050202a937040c0c0703020d09010c010101e010090604031b01830401ca22040807040401ec0405030338070202aa0e3a080403029e18290e011e060232c503020c1005042d01e332be071f022f07032fd81b4f01fd020903090c20130b0301c0013703042eea1b01bb0196193107070301f10a0418040202ac03300f09150602380197110718050502bc010838019f091004063801a807090f05053801ab0d0b041906042d6001900e0107210f0a100a036001900f0918230d07030f05230305190f20030433ab04060e0404190f02060d0b041907090f070201c31a0a18040301c0200709010e0602028809100f19130603019f1034100403019f241d0305043401ac0c04040719100904018d01a63003070907030c09022d02e303180404038907030e0901030b08020c0804030c0a1507030a01b60d040f0a10050a0902510291100f30050301af121f17040302e120070907050301d70a1a04040302ca46030711030307031a1f050108050202e02902030517030403050a0b0138010201c038060105230801870800,530))))) else (if page<55 then (if page<52 then (if page<51 then (0x2419d1041c04030e010306024003015501d6010709090f070301e0100807053d060102aa110601210f30070101cf10190601052b070102af050901211728070101e10f080720050202bd1008071905032d32fb01df03052d34ad08071e050501c31c110804037a0e01b20408022a060107070b022601ca0f071008071b0509022d32f901b7390b0422070120010201e0100f051d05023010020238010308080202221ab60203221ab502033e01030e0103060220030102ba0503071e2306022d32f901df030508020e0208071907031f0a0101c0300807051d060102b00a04080227030205070709190d0102ba1509011127060201b001c33203040c12200a180502010c15270e0a060201c0350a050c07060201c00f1107170118070101c007191e010513070101f107030410050201f10707050b050201c80718013905030185019f071804360603019f243503031c0c110c180503019f30020501b718020501cf1811030501c00f1203041e01a201370717060302c9310e030402fa010602ee010633941702080406380707070404121e03070205090708020609060b1e050401c227200117010607020a0707050704060204172403011206013001022020020210010238010318081001870400,463) else (0x2a501075001a8071110050407140d280403018801b6080231070721080101a708120807031f1f080101c0010507060b380404060b10030503110d280404061b0f1904042d34a10721210707031e090101c030080705050201c0300f030401f0080703021c0601182703020c0705041809011b6b1801ce120703021303260b03019801a60a0e0208071118090332da01b73c0507110601321404030a04100701050304030e0504029c0312131c041f070301a201b20e310e030d070301c0010507061b38040418070804290504029c3f030e1007060301d72404030302e9600301030e060101c020180705050201c0201f030401e0180703020c06010201de020e0f053107020d0f0d040807160b08010198019f05020a0e112907070a0b01019101ac142803050f070231f004760e01c12603070b070f0b0331d527074d40018f21090f0702130c0a0e030283111e0f0109050702300b04090303060309090131f40f02b90d2b070f080802019f1031030501c00106020b01091820060501c31d100f04030401ab02020829060602ec01070291040c040b050301d6070d130a150a0306090101c020100f040331d52e018d01941b040302012a08050a05050f0201c0201f030401c030020501e0100f03042c0b05030c05040c141c030903030204090101a701073011031c070201e10f0f05140717080201880a00018419d40201018419d3020110100202180103080802021e01032419d2041c024001870700,545)) else (if page<53 then (0x2bf040c1405020207110304030c0d0102be1e1903040289180705140717070202c91f19070314060202c93008070512060201e92018030407060201e9201807050208070102b329070920070601070c02ab08010526040a0406180c0202ca0711101a011d010909032d02df041a01030608080202b329030d120207050304018a0b0010100202180103080840030108023e03012001031001030804020202023c030120200202380820030140010308021e03014001030804020202021c03011030020220100202380810030140020e03014004020202020c030108380202202002022001030818020230010310100202300103100808030102b30806011f2018070201c02010080705012001031002060301400103200402020202040189040002b00f05050f080741080102b201060401d10b100f050301cf14100c04030198070812040501e0100807040301e70c0804040301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e300701018101d0140d2f0502061b0f031d050231f002d6020807110f2101880900,418) else (if page<54 then (0x1e7090c030401400103200103100202018d040001e0100c03030638070102c5010602c0010602bd010602b8010602b5010602b0300c030918060101c007191c0311060101c0201c03040d3807030603030e080101c020020501c11f1c0309050201c0201f030401c03c020501e01c03030608060101c020010f010e05070101c007190718050301c020100f040301e0070907080302018c080033e10101019d32c6020101fc0201700401600101400101300101240101220101019f1e2a030301bd03271814050101bb05201f12050110010101e0071701060e060101e01e01090b050101c0201f09090501080101019f1031030401c020020401af1819100f06060104010102018b020002bb0729070927060113029d0e0107021807052d01f00f0901170313080313029d0e01071d040f0a260a0102b329040f04022101fd020903070e200e240a0102ba2902080b050202c7010502c2010502bf010502ba010502b7010502b3300c0222050102bb010602ac0730030402ba29070908050201e130be02e81108071f070107062a1907050301cd022e02080205031c090101051923040c020c0105040c018a0d00,431) else (0x200802020404080301023e020220200202201e020230010310100202300103100e02030101c020100e01018f060001b001e01e030501e0100e01050438070102b20e33030502c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101bd0a160a180502328302dc0a0608040611080101c0201e01050c060101c0201e0109050201c0201f030401c03e020501e01e0105040806010183019f0d1e161e01090404018e0b00101002021c01030c0440030120010310023e03012001031001030408020202063803014001021001020420020101c00b10081c05010818020110300202201002023c0410030101c020100f040140010320010302b13c060510050304020e0301400802020206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101a11f3c030201c0201c030201c030020301e0100c03018d0500,346)))) else (if page<57 then (if page<56 then (0x31ef400202103002022f85038a0203202002022001031010100301328302dc0a0e0406060240010320020e0301400103200402021c0308042905031c030809081c030c080101d70907110f0a10050a090101e71803022b050201fb04030d040232af0103400103200802020206020204010301ae0201db120f0104070202ed060a0303050201c020190602080601328302ec12020705060102b32c011d010c060201cf2d020401ef0d030a040231eb3c10030301ef090706020191060001e0100f03023c060101e0100f0306050201e0100f05040301e01f020501f00f03020438060101c0300f03021c060101c0300f0306050201c0300f05040301c03f020501f00f03020418060102ea32f91b3711050101c0201f03020c060101c0201f09040201c03f020501e01f0302040806011c0103071101020408031c0407110303010306090102bb20190f040302d82008070603019007001e01030e0240030120010310010302043c03012008380301400102100102022002010818020120200202201010030140010320010302040c018f0400,403) else (0x1c00f20100402019f18020411030441040302ad01064001a01828040401c020020401b718110304221a02010318060302a00f290a0204100808031f190705040706070104010102019302002d31b7020102a407110701470601040b040c0444060102be010502bb010502b6010502b3010502af010502ab18040242050102b7071801103706012d32fa01a907070a0e0220090202b007070a0707041e08020b02a50703040810070402b70302020a0e11112609012e308d02c91f19050330bb02c91f12070717070102a20d130b350d0601232001de01051a06040216200c0c0101f90309020c0c0429100b0a0102be010602af180110300706010f02ab041404060b032d030401920c001b02cc020c2005021b02d119030310010301f00f0302031040070120010310023e03012001031004020202023c03012001031008020202060202040438030101ff060a20300501050407200302042708012020020232fd0103301020030101f0030c091b1d1f070140010310021e030101f00f03060734060201f0030c091f1c060240010310041c03014001031008020202060202040418030102b10d020820191701910800,433)) else (if page<58 then (0x524201bd030e3111100101950a0002bc010602b9010602b4010602b1010602ad010602a81804031130060102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e10060101bb14200d0309060101c020020501cf111c030306060101c0201807030201940700358d01015b34b6020101e334b402012d029133d9030101fc020168040160010133df57020148010144010142010133ce0f012036050101fe014127040102b80429030302a103180920042507012e010202a93c0824040120010103030503092a07081c090102c72d0f1b0401020c0c29040f0602029e1533030303041230040302c7022b060e160601040e430302029030e03b0f02b301201110150a0101b718301104027301c00c32010b0613080102a4182d14040202a5043c0513110601029e020c0901301707020a380205070a0607020c360204080c040d0801019f1e231f04024001a01e221e050302b329030409110603030b10230f0f060302df0d0809010c06010f090304111206080c070a02019f1c020403120a41040302a51c241c04031001d00b0809050302a9172a030502a02129030502bd38050f08030a07010801930200,439) else (if page<59 then (0x40010308041c030140010308100202040c1003012020020233b50103200103081802023e02080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806010197060002ba010602b7010602b2010602af010602aa010602a718020507030e0a06011130080101050418060111082809014201b607031e1a0711080201c0380601050c0602080708012b07050903100a0102b30428070e03010f080102a7050901070801112008080b0101050c0d23050501c0201e010504060102b7031807112d06020711133507050202cb281703210503221a02010306120102040301960c0060010108010204400201103002012801012401011e01011001013801023c0408030140010304020603013c0102380802020404020102c841020302dd010402d9010402d4010402d1010402cd010402c83804030202c833060303050140010308020201950400,346) else (0x20202030101b001c0201e040201c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c02011130060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d02010918070109090d033e0502221d030608110203019a090001f807030213050202b7030401070948070134910103180802025b33e60204328302bc070140050120010308023e030120010308043c030101f80703052805023499010320010308010334c601100302020e0202040c30030101fb0403152028060140010208200201021e02011010020131ef40020208380202202002022018020233ab10100804014001032002060301018b0201c03d0502040602110a02400103200404030101b90720190602060101bb061f1f03010199070001e0180703023c060101e0180711040201e01f020501f80703020c30060102b93807030e10060101c0201f03020401980700200102080102024002011030020138082001970400,368)))))) else (if page<70 then (if page<65 then (if page<62 then (if page<61 then (0x1fe0105040830060101e31c09080f21060101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e070001fc0309080b050201fc03120a4405011c0440030101fc030c0c093f060120010304023e030101fc0303250402200103040838030120010304100202020e020208083003014001020420020103901e020101fc03181028050210100201202004030160019c03091f280d03080103ac0102200202019d040001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a8010602a53c03030e1006012eae03ad02019c04006d01fe0160040120010201fc03111104020401020240020110010202af1c020930050101fe01091b040301fe01180c1d230601400102040102022002010818020101b90719071906060120200202201c02023e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a5204033c01031c0402023c01031c0202019b0400,382) else (0x2a80804032120060102b30c090304190c18080102cc010602bc0c041904060e070102b00c0305070c10190c0901010e091819080605080101c0300807030201a4070002be32f952030120023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c020208083003012f8502ea0203202020030140021e03014004020202021c030140100202020e0202040c020208081001a1040001e01f03020408300701018b01c31c2003060602018b01c03f0302040602018b01c03f060318060104111017030e06020703021c1703020c080201c0011f1f05050401c03f03020408100701040708012805052d34a6042117030e070901a00a001e0240030120010302043c0301200103020838030120010302100202040c0202080830030101e01108060504290701202002023e022003010390010202041c0301400103020818030140010302100202080810030133ab02130d0401328302bc2a1206050120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f05040830019e0700,407)) else (if page<63 then (0x1c0300f03020401a807001001020801020240020120200201380810030140010308040c0301400102100102300802020208020130100202300e02023801030808020231990103380103080602030101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a609050a1e0320070102ba0e0118061a09070102a3030e102805030711101b0d07060201b70a2f0b040301c0300803040301a607005001010801020440020101fb0411071824060120010201f00c020301f804032004011801011401010e010102b00d23100c0501400102380102040802010c1ad802020c1ad702023c0102380802020404020102cd010402c8010402c5010402c1010402bd010402b8380403040140010308020201a5040002bc010602b8010602b5010602b1010602ad080403212001a40700,317) else (if page<64 then (0x19d32970c0201ac050002b007030202084107012d34aa02032d34a81003022d34b00203080802025b34aa0f030334aa070803035b34b2020402be010502ab01070140050110010308023e03014519d202034719d1020310010308043c03012d2f2d31cf01f80706032d32ab01f8010605032d32ab01f8030421060201ff03020c10050201f807140d2f05012d34ba02032d34b8020310010308010334b1010502be010502b70801200402021e0202041c020201f8070315040301ff03021318050202c007100c20050101f708062a04020c030507150c031808012e30c1028a02280f11070133b3010240010208100201020e02016f31e0400302083802026f329002033010020233ab07090302300808030101f00f062204030c030c18041907070101f00f0302073606027d19d202037f19d10203400103100206030101f00f0302053a06027d19d202037f19d1020340010310040401a9040001f0080703023c060101f00807031e050201f0080705040301f00f020501f80703021c2001a80700,387) else (0x1f00f0a1806050201f00f0c18041901b00700441a940202441a9302020e024003013c01011001030208380301100103022002020818200301300102551a820204571a814003033e021003010c010101ff0501083a050240010302080803013e0102301002020e0201af030001f00e010938050101f00e0121040201f00f020401fe010918200501019d3290040f04016f32c30c030101c03e0105040801ae07006f32d202010c044003013e010101fc0303150402100103040838030101fc030903152f06015001fc03212d050101f00f030618230601100103042002020818200301400102300102041002010e01013c010237199202053919910208360502301002020c04020101f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101f00c020401f9030321040201f00f020401fc03091820050102a1030a0334100601339001026f32a3020202d90804020e0226070233b20c0201ac0400,365)))) else (if page<67 then (if page<66 then (0x2200202101020030101ff140e0e12050104030b03270a0601083802023e0208030101fe0105011b20060202040b10061a060201fe01051c071907070140010302040403014c0401fb030b0a2607030901400102080201b7030003b1010101f806011130050101f8060121040201f807020401fe0111102005010201f80710060b0114090201b60b004201014001012501f8070315072707010a010140010204080201380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040010023e03011004020202023c03011008020202060202040438030110200202021e0202041c0202081820030132cd0103103010030140020e03014004020202020c030102060801b1040001f00f030204050201f00f060338050101f10608050537060101f00f03021c050201f00f061b04025b32b301f1020c09060301f00f0306040301f00f05030401ff030204040302aa020b01070218070201f00f0505172006010c060a14040201ff05040118021d070101f00f0302071c1901b00800,390) else (0x81802021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a080101fe0114141901be060004023e0301380101020e300301021e2003013c04020140020201bd040001fc0303060830060101fc03030e0729060101fc03030618050201fc0309030401ff0306081020060101fc031216040201fc0303190c19060101ff090310141101bc07002f850102432eac03900301020240030130010102f001020401030220020201fc03110b0620060102f520080e04013c01023e02040301040201bb03006d01fc03030301fc0201212005014e0201fc01040d2b0701ba09003c0101020e300301021e02021010200301380802010401b902002501f807030202010732090101f80703020c30060101f80703021c050201f807061b04022d2f2d31cf01f80711070301f80705030401ff03020c10050201f80711030d20060101f90605130a1f060101f80711070c1d060101f80703022b050202b00703040809060301f8071404181101b80700060240030101f80304030e31060108010302103003012d32ab01f807111021070108202001b70400,441)) else (if page<68 then (0x180103080103020602030101e01008060101c706001001020801020420020120010208010204100201181b02d129040201d31008080c050110100202100802021c01030c0408030101e00711030201e01008070401200103100206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c504007e01e0100c030306070101e0100807030201c4070002023c0301020602020404380301020e0202040c0202080830030101ff040e2a0401021e0202041c020208180202101020030101fc030315091b060101fb04031e17050101f50a11050b15060101dd041e0504080d01c10800038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c2001bf0400,343) else (if page<69 then (0x2a4030a070c14060101e01c0303060801cc070020010120010204010202100201101004030101f00c030301101002020c0103020202030101f00e020201fc020101cb040034d301032d34aa1003022d34b202030808020234aa0708030302ab01070120050110010308021e030110010308041c030101ff0305101805012d33ce2003021010020218080202328302bc070110050120010308020e030120010308040c030102ec09200302081802021b02d119030310100202100103080808030120010310020603012001031004020202020401c9040001f0080703021c060101d00d0502080514070101e0180703020c060101e0100f03020401c807001001020801020220020101ed12060a1805012001020801020210020110100202100802021e01030e02080301200103100404030110100202100e020218010308080201c70400,324) else (0x40402010201d5020002b4010502b0010502ac010502a9010502a5010502a00403111005012d33f302022d33f102025b33ef02035b33ed040201d405000390010210021e03011004020202021c030110080202020602020404180301101010030103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f030204050201f00f06031801d006000e022003011001030208180301101002021e0210030120010302040c03012001030208080301021e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c04200301100103040818030101fc03030e0b140601101002021c0410030120010304020e03012001030408080301041c020210100202100103040c04030101f00f05040118060220010310020201cd0400181b02d12e040101f00c03091801cc0600,326))))) else (if page<75 then (if page<72 then (if page<71 then (0x40c020208081001e104001c02ea020101ff030204081001e0070002041c030102080202040418030102100202040c02020808100301021e0201df040001fe010504081001de070004021e0301020618030104100202020e100301041c04030120020201dd040001fc03030e1001dc060001e101022d33ec02012f85010203ab2eac02f0030102022003011801011c01021e020403011e01021c040202020201db030008021e03010804020202021c030108100202020e0202040c100301081808030120020603012004020202020403015b33ce18070101d9060001f807030e1005015201ff050c010f01d8070006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d7030001f80601111001d60600080102042002011e0101101002011801021c040803010601011c010218080401d50400,332) else (0x20802020404080301121ac60203121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed040034ba01013381010132d3010132960101019d31e6020131d001011001010801010401010201eb020034e901ea020008020e03010804020202020c0301080808030110020603011004020202020403015b34aa08030302b7010502a40701070101e9060006021003010c01010801020e020803010401010e010208080202060201e703005b34b6040301e60500080102041002010e01010801020c040803010601010c010208080202040402010201e5020034e601022d34bd02022d34bb02025b34b9020334b1010402be010402ba010402b7010402b3010402af010402ab08040201e4050002021c0301020602020404180301020e1001e10400,299)) else (if page<73 then (0x1fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d020002900101028801010284010101ff010101fb0289020002020201fb040002020401f90400020404030102060201f7040004020603010404020108020201f5040034db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f302002d01b633d501f2040002020c03010206020204040801f1040002040c01ef0400,296) else (if page<74 then (0x1cc010101c8010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001da010101d5010101d1010101cd010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101f1010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe029b0200,278) else (0x19b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101b1010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b9010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d002c50200,280)))) else (if page<78 then (if page<76 then (0x193038902000197010101930101018f0101018b01010187010101830381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a9010101a5010101a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019f02e90200,278) else (if page<77 then (0x18a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a010101910101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c01010197010101940101018f038d020001a8010101a4010101a00101019c0101019703890200,271) else (0x5a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015e01015901015601015203cb02006701016401016001015c01015701015303c902006901016601016201015e01015901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501016101015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c01017701017303a90200,218))) else (if page<79 then (0x2c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501013101012e03ef02004301013f01013c01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005101014e01014901014501014101013e03df02005301015001014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015301014b03d102006101015e03cf0200,216) else (if page<80 then (0x18701015901012b01010236a302002b36a102002b35f702002b35f502005f35f202005901012b35c902005901012b01015c0235c703002b359d02002b359b020002bb0101029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d1020001b301014301011533bb02001533a502002d33a302002b32f902002b32f702002b2ff10200152df702001804e702003504ca02002f01012701012301011f01011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f03f90200,260) else (0x2b37ab02002b36ff02002b36fd02002b36d302002b36d102002b36cf02002b36a50200,35)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327).symm
def seedValue (i : Nat) : Nat := bankIn (if i<5127 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<5127, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨1316,0x1b2010e87041d00e7070837c1ac0a6052827c11c040,68,0x4606f01200477082c0564034091d08a21c2488789941cf634e48140524213446b88cd10d221a643504548f9f1d2230b800c8b5b27c017809d593c320e21e7c7871322016a13e02ba001717fa28e05330a761d6a3bf08aa89c91ea841b07ad0e2b1cda46a890693bf26b420dc42e90a711844f989f613f127ea3d189db8f97⟩,
⟨1316,0xd9008743820e7070837c1ac0a6052827c11c040,52,0x245606a092f836700be024c1960612114e1bdc6cb06881b5a3e2433681dd1a4e09000ac910e23b414904e48f541d6a3c3400c801717fa4f789f005e0265c1e7c7a304f80ae821047870efc23544c8841b885d214e23089f313ec27e24fd48e7935a⟩,
⟨2217,0x6c8043a1980708294132040,17,0xc6f1dce3e5c7488bfd1e1c3bf08d51322106e217485388c227cc4fb09f893f5⟩,
⟨4204,0x3641a3e0cf04a01d20de060829414009f0470224070008,15,0x186837b81ed03ce3d243368da81a4e30943020bfd27d84fc49fa8b39⟩,
⟨5127,0x1a6c12584a015c0a503400e006e008,11,0x18480f3866d1f1a1bdc80006041082217485393e6⟩,
⟨4204,0xd90092c44a22110e83b81d20e406f03181820a6052828013e08e01b806402c008,29,0xfd21f1036b480594071d68056c836125e246e06f000c85e0265c3bf0420885d214e02d427c13e627d84fc49fa8574002e2ff423b8b39⟩,
⟨5128,0x6c803820b80530100032009,12,0x12881974028004f046e0900906801717fa4fb09f893f5⟩,
⟨4204,0x364024b112888443a0e907383781820a6052828013e08e01b806402c008,4,0x20d844388ed11cf⟩,
⟨5129,0x34d822107202c414a040,8,0x1f103f487c9083710ba429c46113e6⟩,
⟨5130,0xd9068f844a19009403a01c80b0053029414008e04400e806e019,19,0xd6819600d919961ac06cb06e51f1219b467d001717fa4f789f013e627d84fc49fa9342⟩,
⟨1316,0x6c8043a1c107383841ac0a6052827c11c040,60,0x65830881ad03ed01b219b437b8f8d1e923d1c6d40c25281441b0292060427bc4cb84208f0e1df84c8841b885d214e2ca498a935c28124d648e7925e246e06f0a040f9708ee02d427c0574002e2ff42f004161470299853b11aa11841e7c7a3045111524c789ad13e027cc4fb09f893f5⟩,
⟨1316,0x364021d0e0839c1c20d6053029413e040,44,0x5a24641961407187030f0292125e15ca48dc91a92340378105851c060417282d6c9ef05e014cc29d88d500b509f023082ba001717fa2ca423b879f1e8c502022888a9263c4d689f013e627d84fc49fa8f97⟩,
⟨4204,0xd90092c14a09f04780dc032008,29,0x125d245203640d4066d06ce017c7c6832c13921bdc8000c38187a30f000b8bfd27bc4f802f004f80ae8210442e90a727cc4fb09f893f5⟩,
⟨5130,0x1b20094836813008903301680aa038012008003a008,23,0x30881960496005a0748098123815ca497c92e125b17282d6c9ef00b5002e2ff422893e027cc4fb09f893f5⟩,
⟨1316,0x1b2010e87041ce0e1053029413e040,63,0x48e4575003d0d2a12584a20c220658024ca03940a0c2419b437b8f8d1e923d1c0ac8da820d828746620f56190245f8292140808ee1144454931e26b43e5c3020b940032005c5fe8b5b27bc4f802f0132e0f3e3d1827c057410823c3877e1322106e21748538a6614ec46a846113e627d84fc49fa8b29⟩,
⟨5128,0x6c8049612808c83e01e00a803300c404c008,19,0xf83970ae5280c48d091d0b94002e2ff48fa8b5b2354217453b13e60cda4fb09f893f5⟩,
⟨5128,0xd900874380128073838414a09f0488100032008,64,0x1a143088662049614bc28e00e9003c28104db09898c3201b2184870e0b390cda4268a0386f71f1a365886910d321a83d247a38f4f116622c869c0f971f3030b88fa93e00bc04f0c83888411e1c3bf0991083710ba429c5330a76235402d427c08c227cc15d000b8bfd1652129823b879f1e8c4fb09f893f5⟩,
⟨5131,0x6c8043a12808c039c1c20a604f82380800370100064022008,41,0xd906ce19b437b8c291e9205646d40cc41eac10c824b0a380378074801e001927c04cb84208f0e1df84c8841b885d214e299853b11aa016a13e046113e627d84fc49fa8574002e2ff42530477⟩,
⟨5128,0xd9008742500e7070829814a09f0470100032008,58,0x7e908b21f1439f07a4900b22924490a0389931288287448c812f025804c048e802d15ca48d491a140b065850207cb8f9f1f303a443020b94002e2ff45ad93de27c0178027c05741e1c3bf0991083710ba429c5330a76235423089f311cf1652149023b879f1e8c4fb09f893f5⟩,
⟨5131,0xd90070014a0a004f8100032009,18,0x7c68f470cda22c802782371f2e3e6000b8bfd106e217485388c227cc4fb09f893f5⟩,
⟨5128,0x364021d073838414c0a504f8238080019,41,0x159281433102190a08147006f001e123824be5020302001927c017805330a76016a13e02ba001717fa2ca425304770f3e3d18a0585241e1c3bf08d51322106e217485388c227cc4fb09f893f5⟩,
⟨4204,0x1b2010e839c1c20a6052827c080019,18,0x836140828161e7c7a30f0e1df846a8991083710ba429c46113e627d84fc49fa8524⟩,
⟨5128,0xd900824132089032809003a008,14,0x16812c065825106100c27002e2ff49ef13e027cc4fb09f893f5⟩,
⟨5128,0x1b20133092c32012907d039c1c20d8058029814009f04c8238048008,21,0x12c128800b4660832718025020572925c24b62e5000b8bfd16b613e09f313ec27e24fd42ba0b29⟩,
⟨5130,0x1b20133092c3200fa07082c0132010,10,0x610032706582ff49ef13e027cc4fb09f893f5⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨1086,0xd9008741ce0e1053029413e040,51,0x5020049804c2814184834406f7213419b46e08f4921aa435021f08b211624c50a04931e263e4c744548ee708a241b029211cf1f2e3e60302001717fa47d49f013c320e21e7c7a308411e1c3bf08d51322106e217485388c227cc4fb09f893f5⟩,
⟨1316,0xd9008741c20ac052827c080018,37,0x1dd046e27244590f541a7236a0773843a08a23e5c7cc0e911cda30b89f0132e0f3e3d1827c05741e1c3bf08d513221e8e20dc42e8c3c2000429c46113e627d84fc49fa8bfd⟩,
⟨477,0xd9008741ca0e1058829413e040,39,0x44604e203ee190810c86d40f54139240b00ee932e26f81e7c7a30a7609f015d07870efc23544c885878f47106e217461e1000214e4f985fe822c0a483e4c461066d1f1e4fb09f893f5⟩,
⟨4204,0xd90092c43a1c8074038418809703200dc052019,13,0xd0622480fb86420c2508642ff48d50a7627cc4fb09f893f5⟩,
⟨1086,0x6c8043a0e1053029413e040,55,0xfb888e0416208c434851c11541ea83d587ad0da820d84ed09b6135b26b436b445901dd0a4830f08000f470cda3e4c7c78f9b1f3a3e7858791c4087c3e5c7cc0bfd241a47d499713ab0f3e3d187870efc264420dc42e90a714cc29d88d508c227cc4fb09f893f5⟩,
⟨477,0xd9008741ca0e1052827c080019,56,0x245448dc0d4003c06ce272451c032c1ea83d5866880671b5008b045906c41e8e19b40ee8f931f1e3e5c7cc001727bc4f802f0132e1e4a13e02ba0f0e1df84c8841b8a6614ec46a89f3884110ba429c46113e6187c30a0641043e17fa129823b879f1e8c4fb09f893f5⟩,
⟨2215,0x364019e072038417c0a8052828013e09804b023811804001c00dc058008,27,0x48e092f803c06a40d9c51c032c1eac229c6d4001717fa4f789f005e0106e21748538a6614ec46a846113e60cda4fb09f893f5⟩,
⟨650,0xd9008741fc0ec074039c1c20de06b02d81500a50470230110040017809803a019,43,0xa2819600680126264c92f0aa9246e0fb401e0416147038ac3020e6d241a005c5fe93de27c017808388ae11e1c3bf0991083710ba429c5330a7623544f9825304770f3e2ca4116066d27d84fc49fa88c2⟩,
⟨477,0x6c8043a0e1052827c080019,62,0xa03869a24bc501891b923a128800f48910e3214bc3a981450f4f1e1a229c7ca0d960dca08b037b90000cda32b07df0fbc195047100ee8477094c39b4906801723ea4f802f0132e0f3e3d1827c057410823c3877e11aa264420dc42e90a711844f989f613f127ea18b861f0c28190432bc21f0bfd⟩,
⟨477,0x364021d070829413e040,61,0x94402583418572891d24b601601a9036700be0cb066586881f782ca498a066d1f584dbc98f8f921f1a365880586e5181e22a4773852408a207746578c28187c18b821f00b51e1c20dc27c10a710ba46a877e08c21f2e2e5000b8bfd16b64f789f013e626444ce82ba079f1e8c4fb09f893f5⟩,
⟨650,0x364021d0e406401c20d806002b414a0a004f80f0074029,40,0x18b8251059c832c00a4181404a01e524ba2b9493b92751652161430911c40d761ac07c98f920dca18105ca120d002e2ff48fa8b5b27bc4f809f305e00f4e1e7c7a3068027d84fc49fa81dd⟩,
⟨1005,0x1ac60e404a01d00e106c032418809904381c80c803701800a404000c,18,0x9160aea0350025402609c9065844607098d07184e005c5ad93de27c04f989f613f1⟩,
⟨1005,0x1b2012587202500e80708360188099032010406e02d014809004001d,33,0xa8812f6244c095858604fc006c1469275255a07c05728236022a25101f68b9416b61e9c53b08fc15c21a0042e93e627d84fc49fa80b50a4e019c00b8bfd⟩,
⟨650,0xd90092c43a0e1052827c132029,70,0x6d20bc8215839f85440bd90f72226054685860b0a09f893b828e2484497492e126107da3e6c7ce8f9e161e019c61e0f880d884000145136d26284f28990931f263a4f9c6378527016a1a004208ee711f813e0853885d23543e5c7cf8f981d221810736920d002e178099705740f4e07743cf8f461dac4f989f613f127ea31f45fe86ab⟩,
⟨1005,0x12504a407802d010007803a005,9,0x4ee04f409f003386d224be490892e00b5⟩,
⟨1086,0x1b200c8033414009f04c8104062029,13,0xcd4184030e019603570ea42ff49ef13e027cc4fb09f893f5⟩,
⟨1086,0x1b2012506402520e104f82640c204101b80a404001d,32,0x1c2c33306100c38058a0cb013f008a150a148021f06bb07da264c0790527016a005c5fe93de27c015d03d38ed627cc4fb09f893f52484497093b925d⟩,
⟨1316,0xd9008742000e106d033414a09f04e826411c029,33,0xe2b1eac34fc7ae8da81e003e207a38e6f1ce23e60906932e18fa1aac866828a1a7239b4617131e26524c746378ee71dac4f989f613f127ea3a445fe8f97⟩,
⟨2215,0x1ac608803841b00c104c82580a00300148080022005,3,0x6a4031804c⟩,
⟨3391,0x6c8043a129070836014a09f04c8204060029,42,0x6658c381b2c3d1c7ae8de718400cb045389f717b23e6000b93de18fa433469c8e6d185c48ac92f8511087c4c5098f8c6f1dac3a445fe8f97158c41c414501dd0f3e3d182f013e027cc4fb09f893f5⟩,
⟨4204,0x6c8043a0e106c030417c0a504f8274132091,24,0x22d433587ae8da81bce308061c0f98265c31f469c8e6d185c4c5098f8c6f1dac4f989f613f127ea3a445fe8f97⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨3391,0x6c8043a129070836014a09f04c80f0060029,48,0x114e0dd4196106c12882b447cd8f9d1f101b9435d88980b0834fc00b93de265c1e9c63e86ab219a4c749b6922b24be49dc92e8511087c4c5098f8c6f1dac3a445fe8f97158c41c414501dd0f3e3d182f013e027cc4fb09f893f5⟩,
⟨5127,0x364021d070836014a09f04e8264062029,25,0xd961e8e332c8360c2018700cb01ab875227bc4f800ee90cd05144c5098f8c6f1dac4f989f613f127ea3a445fe8f97⟩,
⟨1086,0x1b2010e84a41c20d8052827c052018,40,0x86005241fc86070c241bb443607691a7e501c288843e245c49a092d8019002e17802ba07a703ba1e7c8668ac6051441c47a31314263e31bc76b0e9108a24f809f313ec27e24fd45fe8f97⟩,
⟨3391,0x1b2010e86402500e104f827413203801800a404c024,18,0x61a0de71870251019600520128079400b93de27c03b589f313ec27e24fd463e8bfd⟩,
⟨4204,0x364021d07083601820a504f8274132091,19,0x36587a38ccb20d8379c6100c3818fa4c5098f8c6f1dac4f989f613f127ea3a445fe8f97⟩,
⟨5128,0x6c8043a0e106d02fc14a09f04e826411c029,54,0x3e88a450b1038ac4538f3106f635c485789931f28365880d85241e8e3d3c47d88981f3e3e607368b94241a005c2f013c30f4e07743cf8c7d0d562b188388f4626524f2898e8c6f1dac3a445fe8f97280e0cb08360ee7219a0a289ef13e027cc4fb09f893f5⟩,
⟨1316,0x364021d070836814a09f04e826411c029,34,0x6c10f921ae214907ae8ade15c036a0a040f98265c31f456310711e8c34e47368c2e260c4ca498e8c6f1dac4f989f613f127ea3a445fe8f9720d83b9c866828a⟩,
⟨1316,0x364021d09403841b40a504f8274132029,55,0x3cc46b88c1d1b2c25107c40695161e2b9491381a0183e0c0c2920b390132018c026032c20d8185469f94071f3018105ca120d002e47d45ad93de27c017803d381dd0f3e3d1863e86ab219a0a28994931d26284c7c6378ee71dac4f989f613f127ea3a445fe8f97⟩,
⟨3391,0x3481976094027c11e08703901a8082037014809004001d,8,0xdc02541b5032c18700c0c00b86ab⟩,
⟨4204,0x364022110e83841be0da06c029413e0610180074022008,20,0x5a48a048e81a81cf427247158ade1ea83d587cf8e910c0839b49fa920d0bc0017c00b8bfd⟩,
⟨5127,0x24a10e83781b40a004f827012c08e,6,0x7888efe1b5036989971322⟩,
⟨1086,0xd9008741c20da052827c052018,52,0x20d801301b5032c18643e486cb0f881f3639e87158ad915bc3d58a038d3f0a22149021f1314263e4c746378ee71f2e3e7c74886041cda2e50906801727d42d6c9ef05e00f3e077476b0c7d17fa1aac563028a08a24f809f313ec27e24fd48388f46⟩,
⟨1316,0x69032ec24a04d81400820290100074022005,10,0x9151244035c09d4026036a00be0e0435580b5⟩,
⟨5128,0xd9009282000e106f03701b00b0052826c13208e046010405201d,24,0x19963080196052414023d909cd9314263c4c7c6378f971d22005c5fe93ea27bc4f802f00ed627cc4fb09f893f5⟩,
⟨5132,0xd0058029414009904b024411c087,7,0x4c789898ce119ac30807cb8e91⟩,
⟨1316,0x1b2012506781c20db052827c13208e030810405201d,29,0x3750a480cb0a0609441dbe2b5ca040d961e8e23d447d8f171b50369800b93ea27bc4f802f00ed627cc4fb09f893f518fa2ff48668f58⟩,
⟨1316,0x1b2012506781c20db052827c13206102080dc05201d,25,0x122b034001301b5005f24be0cb069f8c38060614903020b94002e2ff49f50b5b27bc4f809f313ec27e24fd42f006ab⟩,
⟨650,0x6c8043a0e1052827c052018,30,0x98f0ce12654307c7658da61e0214442920f58087c2b181450f971f303a4499710710f3e3d180ee8ed618fa11449f013e627d84fc49fa8bfd⟩,
⟨1086,0x6783380e105f02ec14a0a004f827412c061,6,0x56f0e701d3a3c007cc0e91⟩,
⟨1316,0xd90099833c19c07082b014a0a004f825811e041,32,0x4e8017c29380b50a2210f8915007013f03d1c56310cd1e9c0d94196100010b230e061e8c3c0606005c5fe93ea27bc4f809f313ec27e24fd42f00574⟩,
⟨3391,0x6c8043a0e1052827c0c2018,53,0x51120d82b70786043e1b5036947a38fd2219a2b843a9004d0658199067d110e26864c7c9ef0944198205642921329263a33847488f971f1a3b580ee90711e8c4cb800c8ca818fa309822893e027cc47107c7866d051448348fa93ec27e24fd400b8bfd⟩,
⟨650,0x364021d070829413e018,68,0x123400b4572828e2450489c36201ae27ce017c293884109f0429c42e8ac61a7e01341ba032c0cc81d484e48cfa1288330c8870cc102b214909a19329263e4c746540b2919c247106130f8d1f1e19b41450c7d1dac11447cb8e910c082e509068019002e2ff48fa8b5b27bc4f809f313ec27e24fd42f0132e0ae841c47a301dd⟩,
⟨170,0x1b20125810406e02d0100078032011,33,0xa1f141002a801e00290912161401d052306bc01e8025838127bc4f803d384a60168005c5fe88fc108221748538a6614ec46a829384f827cc4fb09f893f5⟩,
⟨3391,0x1b2012588841b80d806b02941300380170050018008,23,0x8c48e803c1cf428e07160f9f1d2239b4906801717fa2d6c9f005e010ba299853b11aa27cc4fb09f893f5⟩,
⟨3918,0x8741c20d706482bc14009f04b0238110087,8,0x1f6c05646d40cbe1eac006400b932e⟩,
⟨4204,0x6c8049622110e83841920af052828013e0960488238018008,32,0x248409f891a8a8d007834fc51c0f4e184444909f005e00f4e1e7c7a304a601680a2800b8bfd14cc29d88d5052709f04f989f613f127ea15d00ee8709⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨5128,0x6c8044221d07082bc14a0a004f825812208e03000c0018008,43,0x2a204bd858604fc04a80959279052a49089570023247048d4069894420d818105ad93e00bc01e9c3cf80b40514005c5fe885d11f8299853b11aa0a4e13e056310711e8c4f989f613f127ea15d00ee8709⟩,
⟨5133,0xd90087414a0960488238032009,15,0x471061a8f8f128819903368050009e483400b8bfd23ea4fb09f893f5⟩,
⟨4204,0x1b2011088741c20af052828013e09604882380c000c,36,0x15ca2ca409611c4004648d07c780d30e5a2510a04106c172848348fa8b5b27c017800ee80b4002e2ff442e8a6614ec46a856310711e8c4f989f613f127ea1c24a06828a⟩,
⟨5128,0x35e5ac60c80384140091047021c0e404902080e806e02e0100064018008,21,0xc330cc819b470b011513262b94095012c24bc008c91b923401a62d6c9f013e627d84fc405a0017⟩,
⟨1316,0x364021d0ce03841580a5050027c12c060,55,0x246814a8023246a00ec01e06640ea428e061a0f4e18442510a04131220d8503419600aa00ce1c2429206c4200018105ca0b5b27bc4f802f0132e0f4e07743cf84a601680a2800b8bfd09f015d05330a7623544f9c420885d214e2b188388f4627cc4fb09f893f5⟩,
⟨4204,0x1b2006002b414a04101e00e806e019,17,0x125e24f003682c2872d0cda1ac035d8f8d0dca005c5fe93ec27e24fd42f007a7⟩,
⟨1316,0xd9008741c20a5050027c12c060,57,0xb0f00763e2433207521a0030d07a70c221c2644904a21408281a4c50996932b265414907cb8b9416b612985330a7623541c2461e100000ce005c5fe832c01541b10836052709f023f09f3884110ba429c5631071051407743cf8f460ae817809ef13e027cc4fb09f893f5⟩,
⟨1602,0x6c8049621d07082f814c0a5050027c110028,49,0x140800a04c544a213440c8433e88ed11c41b5a3e3c332066d172848348fa8f2514cc29d88d5070918784000033801717fa0cb005506c420d8149c27c08fc27ce210442e90a7051407743cf8f460ae817809ef13e027cc4fb09f893f5⟩,
⟨59,0x6c8043a0e1052828013e060,49,0x91a052a008c91a81d600761a0011606421d6832086128c81086414903020b5b27c0178025300b41df846a853b07092000019c362106c0a4e23f014501dd0f3e4f9c420885d214e13e056310711e8c4f989f613f127ea15d000b8bfd⟩,
⟨59,0x364021d070829413e060,27,0x37fc01d832c01541b1083613e70a4e210447e04f8214e217456313de27c04f982f0057420e21e7c7a313ec27e24fd40ee828a⟩,
⟨170,0x364021d07082e81580a504f824407401d,45,0x123607d4490c24d027a1dfc13b86d48ae000ce3d743620cd127ce30942190d38108234d47cb8f9827f230b88fa85e0265c4c883d381dd0f3e3d1805a028a002e3d1429b8c3817fa3d1c8668ae100764fb09f893f5⟩,
⟨1316,0x6c804940e105d82e013e09b04b8244082038010007403200c,28,0x262c340061a0e13128819903368a5e00a0013c1f501d6246c490c13d0f0c09dc4fb09f893f50168005c7a290cd187010c86128bfd⟩,
⟨1602,0xd3604001820be05e02b014009c0488238110028,3,0x33443308664⟩,
⟨3838,0xd9006781c20bb056029413e097048818408203a01c00b403a019,39,0x2bfc574829103e4035c340020c0c842b806d4827c0a4830947cb8f980c082e501d093f9185c015c5ad80b41e8a14dc61c0f47219a4fb09f893f500ce0fb42938ae10ae8178000b8bfd⟩,
⟨3838,0x364021d07082b014a09f04880e805a01d,59,0x2ce40f906801a0e19089b58c221cf4251048e81cd003a48d8921827a1c562b705700ad915bc3d5827705431b503694a068efe07da019c7cf8f981d221810736920d27cc178099705740f4e1e7c7a300b40514005c7a285370a4e077461c0bfd1e8e4334570803b27d84fc49fa80aa⟩,
⟨3918,0x4a41c206102080e004001d00d0064028008,7,0x29400e383ae2470490892f925c⟩,
⟨5128,0x364021d07082b014a09f04b024405e01d,31,0x3084321066d01b43d3857004ee1b503694a068f980bc04cb83d381dd0f3e3d1805a028a002e3d1429b8c3817fa3d1c8668ae100764fb09f893f5⟩,
⟨1316,0x6c8043a0e105d82b014a09f04b824405001d,69,0x9c4040a44e0945048523b42ce44c49237128833e8805099303ac34f89a113a626ee01a0035804a058a4c4c98905241e1819806d491c421a4435056d0adf15c03e3c32106640cda3e5c7cc0e6d241a30b800b91f50bc04cb89b8137c0f4e07743cf8f4605143d1429b8c381e8e4334570803b27d84fc49fa8432184a32086420bfd⟩,
⟨170,0x1b2010e83841580a504f824407401d,24,0x2470497c0eb00da0418149021914080d603bf805503a127f230b802b801717fa1e7c7a313ec27e24fd40ee828a⟩,
⟨1316,0x36400e105682940c204101d00dc03a019,27,0x295c29001c724ee48e092e925f01b40830396866d0d601aec7c686e507424fe461713ec27e24fd402b85e00f4e02d000b8bfd⟩,
⟨170,0x6c8043a0e1052827c07401d,31,0x27b40d701c7245409cc13a005f06ca012c19600aa0a48149c9ef13e027cc17802ba07a703ba1e7c7a313ec27e24fd405a028a002e2ff4570803b⟩,
⟨1316,0x69b041a2090a002000f0054024011408203c01d00dc060024010005c02800c,12,0xdb6241450a891a077e0a5421286bb0df616103d3927d⟩,
⟨1086,0xd9006781c20da06c02b014a09f04e826012008003c01840a8050024010407403700b8050018008,41,0xe7b1c5a2b787ab132a1d3a10f878010000e121bb4292091d003848a49141279035c00947cf8e910c0839b4906801717fa17803d38f4506ca0cb09ef13e027cc3d1c8668ae127d84fc49fa8432⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨1086,0x1b2010e84601c20ac052827c12003a,52,0x1e003a744208f5627ce38ac362006400c010f84a204320930295c4f6849a14bc07500e681bc038e3e7c7cc13f91cda48342f0132e0f4e07743cf8f46094c02d07a285110154012c19613de27c04f9800b8bfd05143d1c8668ae100764fb09f893f5⟩,
⟨1316,0x364021d088038417c0a504f82400b2030,35,0x36a07ab0c811c5601901818944035c01c024289ed093429787cf8f9827f239b490685e0265c3d148668ae10076012c19613de27c04f989f613f127ea005c5fe828a⟩,
⟨1602,0x6781bc0be050027c134087,3,0x30ec6d48e9d⟩,
⟨3838,0x358c19e088038415809f04e824010e06101d00c0058020,22,0x3802e513f027247aa06421e0021049f386b00d88005c7a2832c27bc4f809f30f47219a2b849f613f1⟩,
⟨1086,0xd9008741c20ac052827c12003a,31,0x51c0d401a000c01b1c77f122a244248dc91a043e00321780997057400761444055004b002e2ff4145036506584f789f013e603ba4fb09f893f5⟩,
⟨1086,0x6c8043a0e1052827c12003a,59,0x4f34996114f203639c45e80f4f11f6264c3e88524093411d0030803c038e49dc012922b2470497492f926106a419b435d8f941f1a1b9421f036500960cb074893f917284f782f013c30f4e07743cf8f46094c02d0145001717fa3d148668ae10076144405513e027cc4fb09f893f5⟩,
⟨3838,0x1b2007082b414a0a004e824411c06102080e806e019,42,0x79b8cc917a0308870987d1128811d001e01cd24ee48e092e925f24c20368106072d0cda1ac035d8f8d1b2c1b947cc0e9117280e849fc8c2e00ae4f809f313ec27e24fd42f007a7094c02d000b8bfd⟩,
⟨4123,0x6c8043a0e1052827c13403a,49,0xcb71f1447107cc8f9b1cf64db09b00d8726564ca86648e701c56309456e0ad915bc3d587ac0da50c843e7c7cc0e911cda48348fa932e1e8e3bf861c0bfd087c144405513e027cc3d1414501dd0f3e3d188668ae100764fb09f893f5⟩,
⟨5128,0x6c8043a0e1054829413e03a,46,0x56d06610cc04d6c98a9343268833e88ed0dad23883ebc6108f8f0d563e609068e3327bc39b47a38d38185c47d48000f0020363bf861c0bfd087c144405513e027cc3d148668ae100760a280ee879f1e8c4fb09f893f5⟩,
⟨5134,0x6c8033c19107082c01580a8052827c11c06102080e0060019,33,0x4321b5006f057001ef1eba2c3c9ae0f88262a4c487cb8f980c082e505ad85e001683d147a390cd15c2083033693ec27e24fd41d093f9185c015c00b8bfd⟩,
⟨5134,0x364019e07082c01580a8052827c12206102080e0060019,27,0x1a5406e01ef090a07344a20c34281c18105ca0b5b01683d148668ae11870083033693ec27e24fd41d093f9185c015c00b8bfd⟩,
⟨170,0x364021d070829413e03a,29,0x72d281c502069c0f0020363bf861c043e0a2202a86170bfd23ea4f809f3132e0f4e07743cf8f4627d84fc49fa828a1e8a4334570803b⟩,
⟨1086,0x6c802320e106082f816c0b005602a014a0a004e824407c03c01c00c8028008,31,0x30c07ae82c526564d64989001c1f143e2048d8b0f15ca07cc92f03bf24d048dc91a92341f2e3e603020b94002e2ff45ad879f0cda4fb09f893f5⟩,
⟨1086,0x364019e07082e816c0b005602a014a09f04e82440c204101f00f0064019,35,0x37c86d2849a1eba2b806d40944086407340de01c7087c3d1c7cb8f9823ea17803d3879f01683d148668ae11870083033693ec27e24fd41d093f9185c015c00b8bfd⟩,
⟨3838,0x1b2008c039c1c80e1058029414009d048823811806102080e0032008,25,0xd0421dc4db09af8f2f1e624c4c9890cc9198230d06110e13128829780e681c71f303a449f893f50bc002d000b8bfd⟩,
⟨4123,0x1b2010e83841920a8052827c13a091,63,0x38ac6408f311e6805646648cc11844384c7cc0e911cda006431701e716022b9491a0b5b16522e501df92350168181092f12371dfc471090691f51f26365821f07600f60212042d932e10ae02a89f50c381e8a4334570803b0f4e1e7c7a301dd041819b49f613f127ea0a281d093f9185c015c00b8bfd⟩,
⟨1086,0xd9008741c20a8052827c13a091,60,0x128c044c242894420360a9800e091b251449781df921d15ca48dc91a92341dfc2ca48e20f931b2c10f8106066d0c082e5090683a127f230b802b91f516b64cb83d380b40514005c7a286d210b621200ee87b00ec01e7c7a3038118702ff442b80aa27d44fb09f893f5219a2b8401d8537⟩,
⟨3838,0x6c8043a0e1054829413e091,33,0xada0cc219809ad931526864d1067d11da1b5a32a042c8f47238830847c68f8f0d563e6090691f51e8a30e05fe885701544fa89f613f127ea4334570803b⟩,
⟨4123,0x1b2012508741c80ba05802b01500a5050027c138091,17,0xd9219a8332c6129307262434d47c48f881e8e30b89f613f127ea433461c0bfd⟩,
⟨5128,0x1b2010e87001c20be052827c122066,53,0xbb4015e2f4057280ad247048d091d01d621a643502190f5d1a6a3e5c7cc0b9416b61e9c05a0f450da41bf442d884803ba1d803cf8f461870215c05513ea219a2b8401d820c0cda0a281d093f9185c015c00b8bfd0a2210f877f13e027cc4fb09f893f5⟩,
⟨5134,0x1ac60fe07e83e011908003f81e40ec07383841740b005402440e406102080f006e03201700b004802000e8050010005,34,0x84c8bd016fe2e045a190431c2c1cf84c981f201e42c04057925e077e49085729406015a48e091b9235246848e89f511f516b61e9c8668ae10cda4fb09f88b29⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨4123,0xd9008741ce0e1052827c122088,69,0xfbc02b234286608e131288297821901cd038e0758a070f4f11f650209da935c26d84f2898a93132624332c3020b94241a00642f013c30f4e02d036906fd109007743b0079f1e8c30e0106066d05140e849fc8c2e00ae005c5fe851127c04f985948d961f28406c8e7843e1dfc215c9f513ec27e24fd442d80aa1e8a4334570803b⟩,
⟨4123,0x6c8043a0e7070829413e091,46,0xab87a204080814580891b25142b949409268006448dc91a0485039a2510611101b165218105ca001916b617803d380b4007621200ee876001541e7c7a3020c0cda3bf89f613f127ea0a281d093f9185c015c00b8bfd⟩,
⟨1086,0x364021d070829413e091,49,0x1f324bc49a0a041237246833440eb0c25086434d47a38f932388406c288820c087c19b477f08571870181090683a127f230b802b801717fa4fa88fa93e027cc07741450f45219a2b8401d885b0f601d80055079f1e8c4fb09f893f5⟩,
⟨1316,0x364021d072838414a09f,38,0xef852414ae071c0f78f4706d419b47c98f8f161e18105ca13ea16b617803d381dd01684334570803b0f6002a83cf8f4600960cb021f13de27c04f989f613f127ea005c5fe828a⟩,
⟨3838,0x1b2007383241820a9052827c12c03b,10,0x61e0859186a21607c68bfd27d44fb09f893f5⟩,
⟨4123,0x3640118073838414a09f030810407c03b01c00c8032011,33,0x9916024974572927724ea0ed82c2036a0cda3bf84a2043214ae07340de01c70c082e509f50b5b27d84fc49fa85e00168433457088480096005c5fe8b29⟩,
⟨59,0x1b2010e838414a09f,70,0x5b3884911b81d646d68a31141030f020b08591e8e0fe43038ca81f1a054031b066d01322c0451480af24bc0efc57292d824d04bc892a9236247048dc91a923420362ca48e20524065810f83b007b010901bf436900aa219a2b8401d80b405141e9c0ee879f1e8c18105ca120d0032005c5fe93ea23ea2d6c9ef13e027cc4fb09f893f5⟩,
⟨170,0xd3606d81820af053029412c036,5,0x102d0f1c1e7c7cb0f97⟩,
⟨477,0xd9003841b00c8060826412c068030815809e03b010007c02200e,23,0x28202698049059a4a249241229244e0690031837d009a005c5fe8560118421749f313ec12884fc49fa856a⟩,
⟨477,0xd9008741c20c10548294076017,57,0x32c1872077456e8ac6139241c47ae8c3f1880371c18181591fc444388ee0b3919f44d709a19320263e33846130ed608a2104820e80aa08643e587cb8f981d22006400b93de27c017809a6054c007632a08e20f8f241a47d45fe885d27cc216042c93ea27d84fc49fa8f8d⟩,
⟨650,0x1b2010e83841820a9052826412c03b,61,0x122a0348492c03182cb15ba15a8563004d139241c47ae832c187e31006e38c39060625100ac8fe2221c477067d135c26864c8098f8ce11f2c3e5c7cc0e910032005c9ef13e00bc04d3065411c41f1e48348fa885810b24fa87c68560118421742a6003b03ba3b589f313ec27e24fd46130bfd⟩,
⟨1086,0x83416c06601f00e006e03201700a002c006,4,0x7f205409351257⟩,
⟨1316,0x8f018409e03e010007c02c011,3,0xb2c2b502e3⟩,
⟨3910,0x70834418209d04d026410e061,3,0x321456c0ad7⟩,
⟨4123,0x1ce077038419e0c60608274134099047021c0c204e,5,0xc8515b82b784e20f46⟩,
⟨4123,0x1ac610e88301ce0e1063030415e09e04c823810e06101d808002c011,24,0x13863c5878c0f08203640d44e485240a22021400b93e026444df042d8560118421742a613e627d84fc4921924a⟩,
⟨5128,0x23c10e01f00b804001f00d0058020006,4,0x5e005181f782c8⟩,
⟨5134,0xe106082c01520a50500274134099048823810e061,12,0x15b631bc738131e26524c4c9890c331e8c3e5c7cc0e91⟩,
⟨4123,0x1b2010e88301c20c1054829413203b,41,0x511098e503827714080658406c911924a0032005c9ef13e00bc047107c7920d23ea1bf442c085927d43e342b008c20a9800ec0ee8ed618763210563107118fc0a285fe885d27cc4fb09f893f5⟩,
⟨650,0xd9008741c20c1054829413203b,30,0x1fc81500f4e1d8093512570f3e406c63f028a0032005c5fe86ab165247107c7920d23ea1bf42b008c210ba153001d93e627d84fc49fa81dd⟩,
⟨4123,0xd90039c1c20b005782a4032009,19,0x4c4c61a0d3e187237fc4a2032c00a0012c7368c2e002e2ff49ef13e027cc4fb09f893f5⟩,
⟨5135,0x1b20108882423c10e07082c01520a503280ec07001f00b0050020008,37,0x13292624142c66582c5003c246c1df84d809dc131c61c8c211bfe50201960f981d22181000c801717fa4f789f005e00dfa21649f50f8d10901580461085d27cc4fb09f893f5⟩,
⟨5136,0xd9006701c20a5050027402200d,10,0x79789931ae201841628f981d224fd400b8bfd⟩,
⟨5137,0x6c801ce0e105802a40ca045,19,0x4dbc69e0d05222c3f886148cc113262510097812c123a39b49f893f5185c005c6540bfd⟩,
⟨5138,0xd3604d816c03e01d80e004c016,3,0xfe43b0079f⟩,
⟨3250,0x6c8046022910e86a01c80be05d02e016e0b005782b015208e,14,0x8ef8dad196434dc617134c1950471090691f527d84fc49fa8bfd⟩,
⟨477,0x6c8043a0e106082a414a03b,68,0x23b833e86200c1f196440b4a091342265a4cac9951410003c50447938511010a503c0a8124215ca4884924126824aa48dc91a92340378406c23c80b408a20a280ee85601184216442c085d10b61bf47cb0f970c082e5000c801727d42d6c9f005e02698153001d93e60d563e345948ca823883e3c90691f527d84fc49fa8bfd⟩,
⟨650,0x43a0e907382f816e0b0057829814a087,7,0x36b462011da23b83e587cb934c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨3250,0x6c8043a0e106082dc15e0a90528238070016,48,0x19960c4c196006700c00b14011941115ca48d00de1315203602d09a2045119f431f86128ea223be36b47cb0f971728005c5ad93de27c04f982f0134c16521ac038481dd051440b47e50ca823883e3c90691f527d84fc49fa8bfd⟩,
⟨2606,0xd9004781fc0e807083581820b705782a414a04f01f00e006e01f00b004401c00c,26,0x379009b00b648e85ea0a2e14cc282051c056b0ad20b381658e910c08005c5fe93ea27c04f989f613f127ea17803848fca⟩,
⟨2606,0x6c8043a0e106082dc15e0a905280f8070016,44,0xde4026c0471236249428b803009c9065831ec0550c3f187230ec1818cb2051432e48168f961f2e3a4400b93ea27bc4f802f0134c0a9800ec9f30ca823883e3c90691f517fa3f28358070903ba4fb09f893f5⟩,
⟨5135,0x6c804cc0e8070830417c0af054829814a08f01f00e803e016,30,0x9150070249627e02920ac606ca23f045d935b268627241960cfa187e30e460f83031f2e3e6000b8bfd27bc4f809f313ec27e24fd42f00fca⟩,
⟨5139,0x364011f077839c1c20c105b02bc1520a501d00e003e011,29,0x9f800e02b181b288fc1148309804d808e245448d8925924a002e4f809f305e019502ff47e510710f3e4fb09f8838105c6272481a93f5⟩,
⟨5139,0x6c801de0e7070830416c0af054829407c03a01c007c02c011,37,0x23025602384a20c261852090045200b71eda23f05040ac60ad20b3829202cb28260b8c030001716b64f809f305e019502ff47e506b00e1241c43cf93ec27e2272481a93f5⟩,
⟨5135,0xd9008741d00e106082f815e0a905280f8070016,38,0x56d0f5d0cc02b189ad931511f84d0c9a208a418c630846ff832c282636b4a078f971f304f789f0054c00764f983558ca823883e3c90691f527d84fc49fa8bfd03ba3f288388a2e⟩,
⟨5135,0x6c8043a0e106082f815e0a905280f8070016,48,0x380f84a08843e15ca48a491412270348013403009c9065830fc61c89441b5a3f888ed140f0c082e5000c801716b64f789f005e00a9800ec9f306ab165232a08e20f8f241a47d45fe8fca0d601c240ee879f145c4fb09f893f5⟩,
⟨5139,0x3640111073838416c0b005480f807002e0120058018008,19,0x701f09411087c2b949149228244e2e5000c801717fa2d6c3558b290f3e4fb09f893f5⟩,
⟨5140,0x36400fe07c03c016c068033011007c03801700b405002400b0050018008,29,0x7ed17a82dfc5c08b430dba17b41fe83ff02a05018572926924ac0084010001b00382e509068019002e2ff48fa8b5b0f3e4fb09f893f5⟩,
⟨5141,0xd9008741dc0e1063030414a097047019809c04902280e006e011,37,0xe7e264245246378e2b1dce457063f89c4013602388a1123413262b94095012c123a3e5c7cf8e911cda2e50906801717fa2d6c9f005e026f8153001d93e627d84fc44e493f5⟩,
⟨5142,0x82016c06601f00e006e03201700a002c006,4,0x7f205409349256⟩,
⟨5141,0xd9008741d20e106082bc1520a501f00e002c011,69,0x8ac263c4350454909a11f846a877e097c158c023c36c86ce0bd22b98a0b045101680f9c1f09414282a27280d21413009a25100ac8ff41fea3f88693910e167218105ca001916b64f802f013c30a9800ec9f306ab165232a08e20f8f241a47d48180fca20e21e7c51710342062371ca0780600d601c240ee93ec27e24fd400b8bfd⟩,
⟨5143,0xd9008741c20c105782a414a03e01c005802a011,47,0x27dc0178ac60b080d9447e08a926404d1067d0c2624ee1144a09843e016801381f203e10c0800649f005e00a9800ec9f306ab165232a08e20f8f241a47d47e510710f3e28b803006b00e1207749f613f127ea005c5fe9415⟩,
⟨5144,0x1b2007403841600a90530294022009,20,0x18de4c8076f8ed6268825102288cfa009a012c1200f971d22005c5fe93e027cc4fb09f893f5⟩,
⟨5145,0xd9008743300fe07703a01c20b60548294132088,21,0x106f1f4c3ba463f8c8418de338476b0f971d224f989db8ca823883e3c90691f527d84fc49fa8bfd⟩,
⟨5146,0x6c802320e707082c015203a0170050018008,12,0x28222b9401192341728005c5fe8b5b27d84fc49fa8b29⟩,
⟨5141,0x6c8043a0e106082bc1520a501f00e002c011,35,0x4d0c98f8cfa28323098047141a2830505ca0a8060002e4f802f0054c00764f9865411c41f1e48348fa8bfd1f941ac038481dd0f3e28b89f613f127ea40d0818940f⟩,
⟨5143,0xd9008741fc0ee074038416c0b005782a414a09104700e8070016,33,0x230378406c05a012a08a20b144a209932832332c61a0cd426404c549a20c63002e2d6c9f005e023883e3c90691f50e1237fc9f313ec27e24fd46108bfd⟩,
⟨5145,0x6c801ce0e105b02c015e0a903400f80740380120080032016,27,0x17a41ff8150057601ac572926824aa506891a92340378406c05a0b940032005c5fe8b5b0d562ca435807090f3e4fb09f893f5⟩,
⟨5147,0x1b2007082c01520a6052824405a00d,15,0x301c4c9851100d4019c7cb8f98002e4f809f313ec27e24fd46108bfd⟩,
⟨5140,0x36400fe07c03c01ce0e106b035016c0b005481a00c205802480f807002e016809004001d00b0050018008,29,0x93104100ff44f8015004fc49a492b1287248228345730ae502565044a0a13f91728006400b8bfd16b61aac594879f27d84fc49fa851e⟩,
⟨5148,0x1af407083581a80b603901a80d006603201840b004901f00f007003701700a004001d00b0050018005,15,0x24c4506813207fa14b44f8015004fc49a492b128724822b985728019⟩,
⟨5149,0xd6307381dc0de068031811c04e,2,0x4e209c9⟩,
⟨5150,0x7f03e00d005e02c015c0a004f02480dc02c005,9,0xbd417681f5c3eb040a250e4a340990921⟩,
⟨5140,0xd9008741fc0f807803b81c20cd06302d81600a9052826412208e034012407c03801700b402c014,60,0x248609f81e78a290a5a283ca0f09480ad45074a0e005428283b9c7718a5e15b831bc563131e0a3c1464989851119a838586038f971f303a4430213f917282d6c9f005e026f8153001d86ab165241c43cf8dff27cc31fc0ac8019002e3084a0d8ca823883e3c90691f527d84fc49fa8bfd⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨5148,0xd90099843a0fe07c03c01dc0e106c833018c0c105f82c01520a504c824411c06802480dc02c014,54,0x58603ce15ca2f4095c92b8257c16ac46e899f215828d45079005283c4f389d5056a188c50744a30ad715b62b7047d8ac6118446a87738a5e1f3e3e609fc8b9416b617809be054c00763e3459491c41f1e48348fa8dff27cc4fb09f8812a13264fd400b8bfd⟩,
⟨3910,0x1b200fe06681f00e106883041740a504f0274132068033018409e04d02200f805a016,27,0x17a058686d915cc4920924924e07de3c6878404ee0ad43d1856d0ad815c23e603020bfd17282d6c2f0054c27cc4fb09f893f5⟩,
⟨3910,0x6c8043a0e106082bc1520a501f00e002c014,69,0x8aa065423f05630f461b2427248aa8ccb0cc0303098a13ca260c4c7c98e8c6f283804a84c994141f2e3e60748801726444f0c01d86ab1f1a2ca481806b00e1241c43cf8dff18422ff48870ff51fe825107f1045128322ce4a0b832c282a4f786e390312068503c5170fca03ba47107c7920d23ea178030213e027cc4fb09f893f5⟩,
⟨2606,0x364021d070830415e0a905280f8070016,48,0xdb2264c2f48c0715cc1444a0b00b5016c0f9c1f08f461672505c610832c282a371c8189034281e1e7c5170f971f3018105ca0019002e2d6c9ef13e027cc1aac5948ca823883e3c90691f517fa3f28358070903ba4fb09f893f5⟩,
⟨3250,0x364021d070830415e0a90528238070016,38,0xa0d00b400c00238228832c184c308412008a41eda23082ae079f196436b400b93de27c017802a6003b27cc32a08e20f8f241a47d45fe8fca0d601c240ee93ec27e24fd444c0a2e⟩,
⟨2606,0x1b2010e83841820af0548294070016,51,0x506805a008e08a201346728944263c3bf432e935a23543bf045d88c200c0157019600aa1872307c61d8cb2113028b83580fca20601c247cb8f98002e4f789f005e026984c882a6003b27cc1aac65411c41f1e48348fa93ec27e24fd45fe81dd⟩,
⟨3250,0x34801b605702b014c0a504b010407e01f,6,0x3c707970ab822607cb0f97⟩,
⟨3910,0x1a400db02f815c0ac053029412c036,4,0xf1c1e5c7cb0f97⟩,
⟨5135,0xd3609280e406601f00e806002e012008003e0160088038010005,13,0x91a005a0a541650ae52450489c0d013e616b6230803006b0⟩,
⟨5140,0x1b20073838419e0a9052823c022009,22,0x9b6931f196e338476b11181dbe2510228804d00963e5c748801727c04f989f613f127ea30ec60f8bfd⟩,
⟨5141,0x1c8073838419e0c906302a4132088,4,0x1a1444607f10edf⟩,
⟨5142,0x19d012504440e406a033012407c03a012008003e0160088038010005,6,0x16812c05942b949141227⟩,
⟨5143,0x6c804940e7070833c18c0a9052826412c08801f00e805e01f00b004401c008,28,0xa22504002f81a5282c2510a0a936d26524c7c98e8ce11dac3e5c74886041728005c5fe8b5b27c04f989f613f127ea178059488c2⟩,
⟨5135,0x364018e073838415c0a9052827812008f01f00e8070016,37,0x1a500be48a81651237246806f005a0451282e503ca0a036b1b6c0cb03020b94002e4fa89ef05e0165223082ba90001f1a4f802a613e627d84fc49fa83031876310460f8bfd⟩,
⟨5143,0x364011907383841600a90120050018008,13,0x141100382b9491a92341728005c5fe8b5b27d84fc49fa8b29⟩,
⟨5145,0x1b2011206d81ec0c105b82b014a08f,10,0x6200d4d1f2c3e5c6170bfd23ea4fb09f893f5⟩,
⟨5146,0x1b2012506d81ce0e106082a414a09104780f807001f00b0050018008,40,0x282200705731249059615a85631071283247706319343263c4c7c67084510378505c7cb8e910c082e5000b8b5b27c017807c68b29060630ec60f8dff27cc4fb09f88e03139230e85fe93f5⟩,
⟨5146,0x1b2012506d81ce0e106082a414a09104780f807403800f8058018008,46,0x504029d12a82b181029071128850647f111dc1672318c9a18993263c4c7c9439294180e339422882ca0a2202d005a80b6016e50687cb8f98002e4f809f313ec27e217807c68ca8060630ec60f8e03139230e85fe93f5⟩,
⟨5148,0xd90092836c19907383841820a9052824411e00d,31,0x2b606b88ac60a2241c403414191326477070b0c6318644d0c98a1329263c4c7c98e8f981d22005c5fe93e01f1a37fc9f313ec27e24fd470182c5⟩,
⟨5146,0xd9006d81ce0e106082ec1520a5048823c07c03a01c007c02c008,43,0x4d0866e1316262a4c4c83a8ccf20e2385856309930ad401a016582ca249048d00de045119c2507003282c528343e5c74880170bc03e342ba93e0060630ec60f8dff27cc4fb09f88e03139230e85fe93f5⟩,
⟨5151,0x364021d072038418c0c1054824411004f01f00e004001f00c805801c009,47,0x43545ea0aba146a15a82b5856815300b2c9240d9d246848e887703a42240449052f0d0518b830c89b7936327364c4c69e0d3e1fc4384c4a200501cda2e506170ca8238848348fa8dff27cc4fb09f893f51c06013800b8bfd⟩,
⟨5135,0x1b2010e83841820a9052823c070016,77,0x6ed0e06161038d88d90e562d0c5bf88c424f24b509700ae6280c4930925924a2492493816589480ad42b18838894428323fd07fa8fe223b82ce46319343263c4c7c6708451283e50684e48c3a1c0637fca078cb2183e310461d83031f2e3a445ca13ea16b617809a6130b165232a08e20f8f241a47d45fe81dd118415d48000a2e1f1a4f802a6003b27cc4fb09f893f5⟩,
⟨5134,0x3800e106883041760a9052828013a099048823810e061,7,0x3d747888ada281c3e5c7cc0e03⟩,
⟨5134,0x12508743800e707083441820bb054829414009d04c824411c087,13,0x111002b2322863f107520e22b18a070019002e32a06108e03⟩,
⟨5134,0x364022410e83841820a90528244070016,40,0x378505c02800b408a2503816289441b24332c61a066019a8380c6108dff0c08005c5fe85e00d5647107c7920d23ea15d48000a2e1f1a4f802a6003b27cc4fb09f893f5281e4c4c983935a⟩,
⟨5146,0x6c803380e1052828002200d,10,0x288941000be005c5fe93e027cc4fb09f893f5⟩,
⟨5151,0x364011107383841600a90120050018008,13,0x141100382b9491412271728005c5fe8b5b27d84fc49fa8b29⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨5152,0x6c8049421d07383841600a904700e8070030012008003e01d00b0044018008,32,0x248449d804502e213e027dc563079f20e231f80ac8cc3139200bc0d001a8283e309822881bc282e00649f013e627d84fc49fa8ca8118402d400b8bfd⟩,
⟨5144,0xd90039c1c20b00548294022009,9,0xfe21288506002693f127ea005c6540bfd⟩,
⟨5153,0xd9006601c20c905c028013a018,9,0xedf088c11445fe93e027cc4fb09f893f5⟩,
⟨5154,0xd90039c1c20b005480e004802000c8058018008,5,0x1417037802d000b8bfd⟩,
⟨5155,0x36400e707083241700b0054828013a018,14,0x9a1931f19f450847f10ca8184c11449f013e627d84fc49fa8bfd⟩,
⟨5139,0x364024a073838416c0b00548124074038018009004001f00b0044018008,18,0x17094162826023c2ae0ac60f3e41c45ca001717fa4f985ad93ec27e24fd459488c2⟩,
⟨5139,0x6c8044821d07083041600a90528280070016,46,0x8880159191431f883a94131288508c613045128441444a10141a1f2e181000c80170bc032a05fe81dd281e4ca81b588c20aea40005170f8d0a9800ec9f51418065850389ef13e027cc47107c7920d23ea4fb09f893f5⟩,
⟨5139,0x364022410e83841820b00548294070016,24,0xbe508828884511e4e3b50a0994180c08005c5fe85e023883e3c90691f5065850389ef13e027cc4fb09f893f5⟩,
⟨5156,0xd3601c80cc04101d00e0060024010007c0320160088030010005,12,0x52a069448d122a00382b9491b9235246806f005a0b5b⟩,
⟨5157,0xd90092843a11007082a414a0a004c823811003a0180044018008,31,0x4c849b78c6f282a3b7c4a2008f158c41c463f0159198627240d40f971d22006400b85e00a9800ec9f30ca823883e3c90691f527d84fc49fa8bfd⟩,
⟨5158,0x364024a10e84781c20c90548294140099047022002c011,32,0x13921490a0a855c158c4db43cf9071263e31f863781591dbe33047cb8e910032005c2f0054c00764f9865411c41f1e48348fa93ec27e24fd45fe88c2⟩,
⟨5159,0x34d824a08882d80e406602480e8070032014009004001f00b0044010005,10,0x1709416087c15703cf801927cc2d6c4611229⟩,
⟨5157,0x1b2012508741c20be054829414008e04400e807003000b0044018008,42,0x88801591d4431f8a1383e1003a04b04a2142615ca49209149227284a1144a120f961f2e18105ca0019002e2d6c9f005e02698153001d93e60d562ca465411c41f1e48348fa93ec27e24fd45fe88c2⟩,
⟨5134,0x1b2011208741c20c10548294070016,57,0x2e300e0272450094151a004db4915118226424c7c9258c1d18de509876f8cc112881144026804b284a50687c708f51a4c23b8a09836b065850389950f971d22005c5fe93ea27bc17808e20f8f241a47d40ee88c20aea40005170f8d27c0153001d93e627d84fc49fa940f⟩,
⟨5139,0x6c8049419807082a414a0a004c8198074038018007c02c011,35,0x74030012c0d600f8457282e1284e48a49139416011e01342ae0ac612881e7c8388edf18dc31bc7cb8e910c082e5000b8bfd27cc2d6c9f613f127ea178035588c2⟩,
⟨5142,0x1b200cc038415c0a905282800cc03a01c007c02c011,29,0x2ca05c21548358005f00c048d0a1201bc009602d0228941306d618105ca001717fa4fa82f008c20aea40007c693e027cc4fb09f893f5⟩,
⟨5157,0x358c24a0e704641dc0e1063024411c072034012407c03a010007c032016009003801a005,22,0xa0e82051c2c0e104c98a98074a149c03402cb05944f989f613f1118402d0028006b249048d09451237⟩,
⟨5157,0x364021d07083041520a50500260070016,82,0x38802f217b2198483a8c071d5844d0761915c1b6a271070c09c905da50949ae0552262a1ac0665927928360b1491c14220378014005a04511f2e3e603020b9407424fe42f0131726e04df035593da118415d48000f8d167247684a20d3e1cda30b80ac910e18c64d087018019002e32a0610832c282c4c78a070a2e03ba2ca48e20f8f241a47d42a6003b27bc4f809f313ec27e24fd4a078bfd⟩,
⟨5134,0x1b2010e83841820a90528280070016,101,0x27e24840b1495c89860b56149c4dc08dd0a5a02dc288900a226628d45040ecb215a3beca0f0f11213c4274330935c265225202b509e6279c4ea89bd9315262450746230c3315ba2b6c56e0ad7158c29d47cd079f20e23b9c7718a5e18dc31bca1289441fe83fd488711da167234f86318e03065850587cb8f9f1f303a447368b94185c005c5fe93de0bc04dc09be06ab165247107c7920d23ea07749ed08c20aea40005170f8d27c0153001d93e627d84fc49fa940f263c4d089b0140e⟩,
⟨2606,0xd9008741c20c10548294070016,36,0x2840017c1b5804b0a220cb02288f271bf823b876a140e281e23082ba9000145c181000b8bfd27d44f789f005e00a9800ec9f30f8d23883e3c90691f527d84fc49fa81dd⟩,
⟨5134,0xd9008741c20c10548294072019,26,0x4520dad184a30ec81680aa20003f487b690a70f3e230823b847927cc4d307c68ca823883e3c90691f527d84fc49fa8bfd⟩,
⟨5130,0xd90092c43a0e106082a414a039,77,0xd9b1b6a45088a08e7a1ae827244e50f31034838aca0f8c7f282050600ac940a221c42688388cfa21a8371c816903126864c509948944116622ec98f931d1148508c69c88a920003f4877e8ee711f8429c8d50efc1f2e3e7c7cc0e910c0839b46170019002e1780991137c2786153001d8f8d195047107c7920d23ea0f8c76b0c2608a250389f013e627d84fc49fa8bfd⟩,
⟨5130,0x6c8043a0e106082a414a039,29,0xd4d0f1c4c7863f0c6e0f3e1e9c461140a1dac1144a070f961f2e3a4461713e027cc4d307c68ca823883e3c90691f527d84fc49fa8bfd⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨5134,0x1b2010e83841820b70548294132041,83,0x455855b8abb1e623b8c50680b70a220074016812c15ca48a4914122712880680a0a94141b6c3f2847b030328340d9467d015915c40cb08ee11101006107466e0cb91d441e386a68f960c084fe45ca0c2e0032005c5ad93de27c017809a6130b0a9800ec7c68b29195047107c7920d23ea0774990132126524c749a1936d263e4e6c98f0ce1086428b8a050e911dac4f989f613f127ea3e5c6130bfd⟩,
⟨5135,0x6c804fc1c80ce06381ce0e106082c41520a504f026411e06102b010407c038,45,0x58407c8295c00e82020258055c93c928915ca4a041ba922b2452489c4a201a0282a50504f3141a1b6c0cb07e506640ea418105ca0019002e2d6c9ef13e00bc01aac5948ed627cc4fb09f893f5184c0c0c6208bfd⟩,
⟨5140,0xd3603f01f008003901980c204902080f8074038010007c022005,10,0x4060bb425c02b942c41229244e023c1b28b5b⟩,
⟨5142,0x92843a1cc0e206703180fe07e03b01b80d006402f81760ac052828013408d,14,0x7cd098f230426e089e0bbd178836487780e701f2c3e6074893c3⟩,
⟨2690,0xd90047c1f80f8078030417809904b02441100800330184092041,25,0xb0610ca2a084368b0c16862f405bf8bb411884b8057312ec280c4928924924e172847d45ad93e027cc4fb09f893f5⟩,
⟨2690,0x364024a10e83841820be054829413208f,76,0x282c13b880002cd18722a082b509c9186430e819614142014251056d0adf21aa43505ec8ff41fea3f887ae8cfa281e0c0c7cc0b94002e4f789f005e026163e345948ca823883e3c90691f503ba4c18994935f26ee4e9898e931426864db498f935c264033842190e911dac3e5c6130bfd27b42b18838855c083a1e7ca0708c20a9800ec9f313ec27e24fd4517140a⟩,
⟨141,0x364022c10e86a01520a504b023811006102b00f807401f,51,0x2344a884e2040404b016682d925122b94924129b2452489c171808f009a0cb04a4056a0cc81d484e48cfa1288330c8870cc1126a33600ac93f91728006400b8b5b27bc4f809f305e00d563e345948ca823883e3c90691f527d84fc49fa8bfd⟩,
⟨5140,0xd9009f833818e07383841600ae054829414009e048023c0d006102b012408203a,28,0x406055c9449281016c48a4913941f13cc0dd4047941a28300d946db032c0c08006400b8bfd27bc4f802a613e627d84fc49fa8b29⟩,
⟨5152,0x1b2010e86701ec0e1063029413a09a04c8258122061,19,0x3a982228ade15b63cc47658e701f2e3e607488bfd241a4f802530ed627cc4fb09f893f5⟩,
⟨5157,0xd9004700c2056020808003a00c,8,0xa5a282013f027f016a005c5fe8527⟩,
⟨141,0xd90092843a0e106082a414a099,77,0xa29025014b44a88a08099004b01668ae52490491892094250a2250802b509c9283830e8a0a0f11128840007f111dc1672371c67d0a82281e3104181808d083a1570563079f20e2503846113da1728005c5ad93e00bc04d30985854c00763e345948ca823883e3c90691f503ba4c80994931d26864db498f8ce1086428b8a050e911dac4f989f613f127ea3e5c6130bfd⟩,
⟨141,0x6c8043a0e106082a414a099,36,0x2b244386e38cfa117640007e908fc214e02349ae134326404c7c6708c261dac3e5c7cc0e910032005c9f30f8d195047107c7920d23ea4fb09f893f517fa10c8517140a⟩,
⟨141,0x364021d07083041520a5,28,0x20ea40003c700aa0f3e1048228808d086428b8a050f961f2e4f809a6054c00764f987c68ca823883e3c90691f527d84fc49fa8bfd⟩,
⟨477,0x1b2007383841900c005802a414a019,30,0xa0d941701c8034c24b09440c084f802f00ca8106e299853b11aa0d884f9c420885d0168005c5fe901b2000429c86693e61f1a4fb09f893f5⟩,
⟨2606,0x6c8043a0e105f82a414a019,40,0x65801807099422194610c88920fe2186a077480d84790c08005c9ef13e00bc032a08e20f8f241a47d45fe91aa106e1b109f3884110ba40a86e39000214e433404693e61f1a4fb09f893f5⟩,
⟨2606,0x364021d07082fc1520a5,63,0x430455b8ab61b383e646ba0e7a1e6238ac79e8c7f18fc05648870cfa26864ca49cf1363263e4c74607942319dc3b9c6130ed608a228b86e3902a1f2e3e7c7cc0e911cda006400b93e026a432a08e20f8f241a47d45fe8ae11dfa3bf0991003b2000429c7c68a6614ec46a8866808d27cc4fb09f893f5⟩,
⟨2690,0xd9008c045221d07202f81740b005602a411c088,12,0x1a6e33e86170ca8238848348fa93ec27e24fd45fe9343⟩,
⟨5130,0x6c8046022910e830017c0a9052826412e01f,43,0x5401fe926824aa2e9493a8fa60b0a40b07c7075215041e9c2ae079f18fc321061d84320032005c2f006ab165232a08e20f8f241a47d4376870920003e3441b885d214e43349f313ec27e24fd46130bfd⟩,
⟨2690,0x6c8043a0e1054829413208e,58,0xd3079f009a50684e48ea212880cb051c0cc322203304332075219b005645410f960032005c9ef13e026981aac7c68ca823883e3c90691f5106e21749901329263a502898f8cee14cc29d86078ee7184c46a877e10a7219a3e5c5fe8ed6145c02342a6003b27cc4fb09f893f5⟩,
⟨2690,0x364021d07082a414a099,54,0x2c2855c07c649e43cf941f24560a280d0141a28300d9467d032c1b8c30e41818a8226864ca498f931d19dc309876b060427bc4f802f0054c007632a08e20f8f241a47d45fe8a6614ec46a8376870920003e3441b885d214e433404693e627d84fc49fa8a2e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨3288,0xd90039c1c20af054823c08203a0168090040019,18,0xa0f81a000c00d9480d832c1b8c30e418193de27c04f989f613f127ea02d000b8bfd⟩,
⟨477,0x364021d07082c01520a5,47,0x18019614221c2610c868011241c4a30a461a91da03ba406c6d68f971cda005c9ef0ca817fa46a8517047919b0114454113e00d884f9c42090001f1a20dc853885d219a02349f311c41f1e48348fa93ec27e24fd42f00604⟩,
⟨141,0x1b2010e83841520a5,50,0xac84321982509024b00600096039019606641a4c1d480ee8cd808f2114454106c427ce4000420883714ec429c42e91aa219a02346540b2923883e347c786ab0c082e509068019002e2ff48fa93de27c017802a6003b27cc4fb09f893f5⟩,
⟨477,0x69b018007203300f0070030012008003e0190088030010005,12,0xb0a49e420c922b2848016825e883710ba429c86693e6⟩,
⟨477,0x1b2010e839c1c20c0058829412000c,40,0x18de3b9c76b045103ba1a4837688370e12429c42e91aa1bb043347cb8e910c082e502f0054c00761d48594931d268e3e208e78f9200980cb09ef13e027cc19b404693ec27e24fd400b8bfd⟩,
⟨2606,0x1b200330154092041014809002200c,16,0x1321a5492e0aea0038008009580b717282d6c9f613f127ea013000b8bfd⟩,
⟨2690,0xd9004a40cc0490120050018008,12,0x2580070572925c24b62e5000b8bfd16b64fb09f893f5⟩,
⟨3288,0x364012807c03c009204101800a4048011,16,0x16802df834d81ee0132045c5ca120d23ea2d6c9f613f127ea013000b8bfd⟩,
⟨4123,0x1b200fe04001f00f0070836c14a066024810407403001700a402200c,26,0x5c08bd0168642b036f06dd16c40e0814a924215ca497092d926119b03e7c7cc0604172848348fa8b5b0d604fb09f893f5⟩,
⟨5130,0x1b200ce04a41c20db05d82941400660248044018008,18,0x7830e700a220e0805a9242150449707cc0e910c08005c5fe93e027cc4fb09f893f5⟩,
⟨4123,0x1b200fe07c03380f807383841b60c1058829414004902080f007402e014807c02200c,30,0x8a2099313922d8804901a4051a489c572869516720264a05084120a6406c358060417282d6c9f613f127ea17803a90b290098005c5fe88f6⟩,
⟨5130,0x1b200ce03841b60b105282640cc04101780a403e011,21,0xf061d961444037100005c21c247cc06041728005c5fe8b5b27c04f989f613f127ea17803a90f92⟩,
⟨888,0x364021d07383841820b1052826402200c,58,0x78c03781ce0144408c8382016a4a2c9210ae51504497c92e125b19b0216880d86ed281425107748edf1dce297847b0c6f11523b587cb8f981d2218105ca13ea16b64f802a6003b27cc1d48594931d27344ec87c413cc26563e288e78f92009819b404693ec27e24fd400b8bfd⟩,
⟨4123,0x364009803301240600290120080018008,20,0x121a03e400d923415ca1a540f68a8217282d6c05a001717fa11c422893e027cc4fb09f893f5⟩,
⟨5130,0x334407203501980c8030013808003e0190088030010005,10,0x1708153034001f092b122724682b985728019⟩,
⟨5130,0x334412803901a80cc030014809004001f00c8044018005,17,0x2e102a6068003e1228246a495400e001b1232502804a01ed0032013005a0471⟩,
⟨477,0xd9008741ce0e1058829412000c,35,0x12f417401d1034006f0012922b2470497ca050471016811441bc01dd0c082e505ad85e00a9800ec3a90b2900980cb09ef13e027cc19b404693ec27e24fd400b8bfd⟩,
⟨477,0x6c8043a0e707082c414a090,27,0x1ac0384885d1bb0433479385112834017c03001dd0658005c5fe93de27c04f989f613f127ea4d1c7c4132b1f14473c0468f92⟩,
⟨888,0x364024b0ce06681c20ac052828013c00d,21,0x6a13261b1079793e71ae2210477e90a710ba46a877e0f981d22005c5fe93e627d84fc49fa82c5⟩,
⟨5134,0x364024a10e86703300e707082f814a0a004e80e806000d,43,0x48e00e8125f18de079456d8612158c1ac03cf907100d432e44c98e2b1e5e3cc46b88d701f2c3e5c7cc0e910c0839b490693e02698153001d93e6058a0194025001717fa1a48461066d011a4fb09f893f5⟩,
⟨5135,0xd9008741ce0e1058829411c00d,50,0x92f123701b407402288f46184030a06128ccc1c2c1ac04c9806700d01444a070e0910ae23d486688c206f0012803282c5002e2ff49f513e026984c882a6003b0cda1d48989131d1f104cac7c511cf011a3e486ff81dd27cc4fb09f893f5⟩,
⟨5140,0x1b2004882240cc030014809004000c,8,0x1288406c6110c2004802ff49f893f5⟩,
⟨5144,0xcd109282520e104c00a404001f00e8030010005,12,0x14a0074407c827e2470490892f925c0d2402d429388c2⟩,
⟨5147,0x364024a0e406d81ce0e106802f81620ae052826011002f014807c03a00c,38,0x91b801e037824742190d051e8c18b859c80da03ca07b4a0c0cc11288406c10604510c080e849fc8c2e00ae4fa89f013e627d84fc49fa85e00ea43e485948692118402d400b8bfd⟩,
⟨5148,0x36401980708294140099044019807003001780a402800c,17,0x1e51504014830909440f3e3b7c6070c6f1f2e3a44302001717fa4fb09f893f5⟩,
⟨5147,0x1b20125072036c198073838417c0b1057029412202f014807c03a00c,27,0x251080d8e130418506c228941c07424fe4617005727c037fc9f313ec27e24fd4a0a0b290ea417803020692118402d400b8bfd⟩,
⟨5148,0xd9009283900e7070826012203a01800b8052024010007c03a00c,32,0x33a008c52f091d1a14341459c8e13198207b44a214182036083022883a127f230b802b8b5b27c04f989f613f127ea50505948692118402d400b8bfd⟩,
⟨5147,0x364024a0e406d83300f0073838417c0b1057029412203a014807c03a00c,34,0x5a00b7e0d3607b808b81ed150401484a20ee91dbe31bca0e141b016a3e5c74886041728483400b8bfd23ea2d6c2f00752165237fc9f313ec27e24fd434908c2⟩,
⟨5148,0x364021d0ce06601c20bb052828013a099,8,0x1e0c3b2c7738c6f1f2e3e607488bfd⟩,
⟨5154,0x6701c20db05d829414009d,5,0xe701e0c3cd07cc0e91⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨5147,0xd9008741ce0e106082c414a00c,58,0x92f801f03e4247459c8d041a144490a110e131982251080d820c01681144a0e0511283623d446105751c18382469c085707424fe46170057002e2ff49f511f527c04d302a6003b263a4dac7c4132b1f14473c7c90dff27cc50500ee8b290ea419b404693ec27e24fd42f00604⟩,
⟨477,0x6c8043a0e707082c414a08e,55,0x8c0de091d086434100ac91241c2633044a2101b041802d02288cee19581c243490a66200020dc53b10a710ba46a8866941b2828503c6ff81dd26d64c747c40b29239e18101d093f9185c006402b801717fa2d6c9f013e60bc019b404693ec27e24fd43a90f92⟩,
⟨3391,0x364021d07083601920ba058829412208e,61,0x159039c32f80f78d3f1b22083005a037819981118607932d262c4c849b5936f197630887098f970c082e501d093f90032015c00b8b5b27c01d485878f9d1f3647100ee920d1bfe1c247da10001f243bf48d50efc264400ec349083710ba43349f30d38185c2ff48fa866d011a4fb09f893f5⟩,
⟨2732,0x1b2012587803380e106c02c414a09d048823409204101c0050018008,21,0x12760b1a00705ec812a1558264c6c88d870c08005c5fe85e00ea437fc9f313ec27e24fd477e0ae1⟩,
⟨2732,0xd90092c3c019c0c803941c20d8058829413a091047022009204101c0050018008,16,0x2540a144c989c91c2c38605008ccc1558005c5fe8dff27cc4fb09f893f5⟩,
⟨2732,0x1b2010e83841b00ba058829412208e,58,0x73d0f31143a02dc556037826284ca49cf131f263a303c610044608a2034c0f78052128834fc7cb8f9f1d2218105ca001716b64f802f007521f242c3c7cd91c403ba48346ff8efd1df84c8801d8a6614ec46a8349083710ba43349f30d38185c2ff48fa866d011a4fb09f893f5⟩,
⟨2732,0xd9008741c20ba058829412208e,36,0x3de083007c84511dce29785560692106e21748d510cd1a7018105ca03a127f230b802b801717fa2d6c9f013e60bc019b40468752161e47100ee920d23ea4fb09f893f5⟩,
⟨3391,0x334409804501c80d406402c01040600290120080024005,6,0xf7820c01f2114402b8692⟩,
⟨5135,0x1b2007283841a20a5048812402800c,10,0x9502851326272470b0e1814024fd400b8bfd⟩,
⟨5142,0x6c8044221d07083641620a5048823802800c,70,0x55d139c01e44c504c98ccc21bc50588d3113c1dde3bc02770a8d04f409f82938511214050889e5137726be4ca49830f961f303e487cf0f9b1bfe23d447b10cd18403b9c0f80052281e251076f8d3f14bc23082ba8aac0a9800ec58787520cda02342f013e027cc2d6c00b8c2e17fa0e849fc8b940c0847100ee920d23ea4fb09f893f5⟩,
⟨5155,0x36400f807803940c2058026812406e029,5,0x68c128c04a800b8bfd⟩,
⟨5142,0x364021d07083641620a5048823802800c,61,0xae524ea078428a0a8504fc149c2888d871326508c2ae0ac60f3e41c46070ccc263a4c48a0b140f1d2237fc3490e0c219a308077481f000a4251076f8d3f14bc17805ad8c2e07424fe45ca001717fa1d48336808d0c0823082ba8aac27c0153001d93e6161e47100ee920d23ea4fb09f893f5⟩,
⟨5158,0x364021d07803981c20d905f02ec14a0a004c8238110015,48,0x283a252056b868c158c1e7c8388c84181c338481491a6263c3bbc778132a1e0c508828880b5016c3e587cb8f981d22005c5fe937c275619b404691c4241a47d4818057527c0153001d93e627d829787738ee912883b7c9f893f5⟩,
⟨5159,0x6c801cc0e106c831014a09104702200c200d,21,0x981132601a098905111998332456b8adb1f303a44906801717fa4f806ff93e627d84fc49fa82c5⟩,
⟨5142,0xd9008741c20d9058829412208e,53,0x131419984c7c5008c0e0d1841c43d00ac6284e01ac1629416284c25107748edf184034fc52f0e910c082e501d093f9185c005c5fe8b5b0bc019b40468752161e3e6c8e201dd241a47d46ff88f511843830866857515584f802a6003b27cc4fb09f893f5⟩,
⟨5158,0x364026710e83841620a504c824411c00d,42,0x22287f21e6235c4a11051100d0264c70b0ccc058a3e60906801711ea2308866857515584f802a6003b0f4012986100c7e20e24c84994931d26284c7c6378dff27cc4fb09f893f51d2250585fe8f97⟩,
⟨2034,0x1b2013388c043a19c07283841b00d105d82c414a096048822003000c,31,0x11143f90f311ae2508828880b5281e25106c50e131f2e3e60748920d002e2ff46ff88f5118443342ba93e00a9800ec9f313ec27e24fd43d01071⟩,
⟨2731,0x6c8049421d0fe078038010007603841ba0da06c02f814a09d04882340c0018,15,0x2aac2228d911e623ce47cb8f9f17fa48349f00dff27cc4fb09f893f5⟩,
⟨2034,0x1b2010e83841620a504c824411c060,66,0x13f0527016a144455581f000a446885468944156e333055c0cbb0fe450989cd936d26284f289949321263c4c7c98e8c7e1a7231bc61004a61f2e3a443020e6d185c005c5fe85e00cda02343a90b0f1f3c3e747cd91c403ba48348fa8dff11ea23d846110cd282c41c4563057515584f802a6003b27cc4fb09f893f5⟩,
⟨2034,0xd9008741c20b1052824411c060,34,0xf781d1041802d022887f20c082e501d093f9185c015c00b8bfd16b61d4858791c403ba48348fa8692118415d455613e00a9800ec9f3066d011a4fb09f893f5⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨2731,0x6c8036c10007803941c20d805f02b81580a504c024411c06102080c005201f,76,0x17a026a479c87190d4424142888b43003850945bf8bb4058a4b4c93e8ae5280c422c666125d24b8496c93093c127944c5823a936e26d64dbc7a30cbb08641e7c6110e13037807404a201ef03e0295c4f6848e09301244242820c016834fc2288f971f3e18105ca03a127f230b802b801717fa4fa88fa8b5b27c017805878f9e1f3a3e6c6ff93e627d84fc49fa8692⟩,
⟨51,0x6c8043a0e106802c414a09d0488238028008,71,0x27004e48445126a0a1473f0284128c04a86c89134132600cc6c394220a6e3e7c302001726e04df058784a626424ca498e908b27824c804a20cbb26da3e747cd82c519984c5098f8c6f1d223e5c6ff8c2015561fc8a0b0e0c11ec23d486688c20aea4f808180aac2388077490691f51f241d48336808d0a9800ec9f313ec27e24fd49a60bfd⟩,
⟨51,0x364021d07083401620a50488238028008,63,0x38ac8d30f641cfc3bc05468a4509dc09f8a12827a0a4e144401982c519983e587cf8f981cda17807cd8c2026424c5098f939b263c31bc55587f21c1823d847a90cd20603e489a60dff1d2250585fe8f9703e01d48336808d0c0823082ba8aac27c0153001d93e6161e47100ee920d23ea4fb09f893f5⟩,
⟨644,0x364019c07283841a20b105282440c2014,20,0xa2201a0a078d711326251056c0d8a1c2c384c7cc0e91002e2ff49f00dff27cc4fb09f893f5⟩,
⟨51,0xd9008741c20b1052824411c014,44,0xa425100198cbb0508005c7ce8f9b26524c749b6931f18de2aac3f90e0c11ec23d486688c20aea4f808180aac2388077490691f51f241d48336808d0a9800ec9a60dff27cc4fb09f893f51d2250585fe8f97⟩,
⟨644,0x1b2013308742000e607083701b40d806802f815c0a504e826412208e,37,0x8030f063eb00ae110b231e31fc2228f641cfc3e587cf8019002e4f809a6133a011a3e6c8e2120d23ea1298610131f26424e6c98f0c6f1bfe4f989f613f127ea3a445fe8f97⟩,
⟨5158,0x8c04521a607f83981bc0d806b831815c0a804b0238110087,6,0x7d6108002b83aac00c8017⟩,
⟨260,0xd9008742000f007303841b00d005f02ec14a09d04c824411c061,59,0x409885c8cc2221850985de8bc418fe3bc02228d9115bc04101420944199832ec7cb0f980c08005c99d13ab27864f3c0468f9d1f3640c02ba93e00a9800ec57104a618404c8498a136d263e50889948f391f3e4f2898e8c6f1bfe4f987488bfd1f2e3e788e2120d23ea4fb09f893f5⟩,
⟨51,0x6c8043a0e1058829412208e,43,0x35c456c0d8a0208144405a803326524c746378aab0fe4505870608f611ea4334461057520602ab06ff8f971f303a4400b8bfd27c04d302a6003b27cc19b404687521f2447100ee920d23ea4fb09f893f5⟩,
⟨260,0x12507281d80e807083701b00c405d82c41500a504e8264120087,30,0x89c11391ec843788b211471b0437646b8939b27684d249bb9329260c3c1898f131f263a32146378f971f303a447c908f611dc43344611030⟩,
⟨260,0x6c8043a0ec07403841b80d806202ec1620a504e82400c8061,49,0x125d245211d4017878e086427b43cf81bc016834fc04704510208216c7cb0f9707424fe461713ea0bc04d309b8054c00763e4834908f5219a07bc4610ae10c081d485ad8b9400980cb09ef13e027cc005c5fe866d011a4fb09f893f5⟩,
⟨644,0xd9006d82300c1057829814a09801c007c022008,14,0x21900aa037802d00470451002e2ff49f013e627d84fc49fa85e0⟩,
⟨260,0x6c8043a0e507083701b00b10528274120061,64,0x24ba33609148944035244585008f641b04422ca0d0f181ae04e6c9e09329260c3c2098f1320263a3214637828420563ed080001041f2e3e6074885e026984c882a6003b1f243e787ce8f9b0d2423d80f786040ea42d6c5ca004c06584f789f013e6002e2ff4336808d27d84fc49fa8b0f11dc43344610ae1⟩,
⟨2034,0xd9004440c804101800a4048008,10,0xf8925d15ca48a49138b9416b64fb09f893f5⟩,
⟨2731,0x364021d07283841b00b105282400c200d,15,0x3cbc08209930a22018402f801717fa0cb09ef13e027cc4fb09f893f5⟩,
⟨260,0x1b2010e83941c20d80588294120061,29,0xf2f02081444045099313e00dec0d48aab0bc007c03f908c215c2013019613de27c04f9800b8bfd161e1d48336808d27d84fc49fa8604⟩,
⟨260,0xd9008741ca0e10588294120061,46,0x5bf0b400d301a5c34d885a0130023c4a20ee91dbe34fc56d8a5e02081fc847710cd11842b843020b94241a0e849fc8c2e27d447d45ad85e00a9800ec3a90b0f00980cb09ef13e027cc19b404693ec27e24fd400b8bfd⟩,
⟨2731,0x6c8043a12907c03981c20db06b02dc1620a504b0104076037,55,0x28b01e08bd0016e28d450791a8083a42e88d283fc23122e94751102c1f681d8042408591f2c3e5c30213f9002e2ff49f5134c276e4f3c2a6003b1f241a4847a88f6219a46a89f3126124bc49a030a8ae524b62d6c58791c4241a47d45ca066d011a4fb09f893f5⟩,
⟨2731,0x364021d09484401c20d9058829411c041,63,0x27048ae113613920dd0500802f15560dbc34d128b280c497c930937c0a9800ec0f801ef00983b587728ee911ec43343d009930124251076f832c27bc31f88388ac623543b9c08200331a7e297858791c403ba48348fa87520cda02342f013e027cc2d6c9f613f127ea005c61703a127f22e503020bfd⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨2731,0x1b2010e84401c20d9058829411c041,66,0x8b110ba139242888d28374231200bc4208ea210b4414c3170cd801282aac63f107111ec23d456310cd128846a87748edf1dca3b9c69f86921f2c3e5c3020b9407424fe461713ea16b617809a613b7279e153001d8752161e013019613de27c04f98336808d002e2ff408200332388077490691f527d84fc49fa8a5e⟩,
⟨2731,0xd9008742200e106c82c414a08e,45,0x1fd1216497880d8023246e01800e3847101681adc384894408a22104800002f22483b9c853885d235423085558a5e0c082d6c2f0054c00761d487c9004c065800cc9ef13e027cc19b404693ec27e24fd400b8bfd⟩,
⟨2732,0x364012804c01240600290120080018008,10,0x6e901b08a2005c5fe93e027cc4fb09f893f5⟩,
⟨5142,0x1b2010e86641c20dc06d03601a00cf0620294140060,11,0x456855b0e2b273639e898f131d1f3e3a44736920d⟩,
⟨5158,0x1b2010e84401c20da06c03401880a505002740c0049018005802200c,28,0x2470497c0de047101682ab02230c6f282c3cbc4c980921f2e3a4430213e027cc27240d4004c0cda02349f613f1002e2ff42f013f5⟩,
⟨5158,0xd9008742200e1058829411c040,65,0xe7a1e5e38ac89a115a138450749b58cbd19762510a1309c905d006a00d000600d6e40b03848f6d140221048000837005e3bf4853885d23543bf025e88c21f3e3a4473685e026444dc09be054c00761d487c90f9d1f36013019613de27c04f98336808d002e2ff408200332388077490691f527d84fc49fa8aab⟩,
⟨5159,0xd9005040c804101800a4048008,10,0xf8925d15ca49dc93a8b9416b64fb09f893f5⟩,
⟨5160,0x1a6c0a004401800ac02080e006002000f8044010005,12,0xda61adc38485851082400001510a710ba12f486693e6⟩,
⟨429,0x6b1843a1e00e404402000f207403841b40d8068031014009204381800820300100044018008,11,0x45244c98e2b012406b44a20ab7157032ec9f88017⟩,
⟨260,0x6c8043a11007082c414a08e,59,0x45700d68ab81402229c4e4939b26da06a098f131f00c631bc63f008e20e21e8056308f611f823b8a14142703de1a48a130aab1f2e3a443020e6d17282d6c2f0054c00761d487c90b0f1f3a3e6c026032c27bc4f809f3066d011a005c5fe8104006647100ee920d23ea4fb09f893f5⟩,
⟨51,0x364021d07082c414a08e,41,0xaa1f680d7480008370f3e429c42e8095118448d892e8ae50fe448a4913810400980cb00198b0f238807747c907520c082e50906801717fa47d45ad93de27c04f989a6066d011a4fb09f893f5⟩,
⟨260,0x6c8043a12806082e814a09603380c0052011,16,0x15432ac8000f930f3e471004a8b29241a005c5fe91f527d84fc49fa934c⟩,
⟨429,0x6c8043a11807203841820ac0528258080011,26,0x470688115202a898e8cac1f10400000b8bfd27c017809a6054c007619b404690a711844f988e2120d23ea4fb09f893f5⟩,
⟨429,0x364021d08883841820a504b0100060011,71,0x22a4228931e08264ca81658d710ada3cc45ea0bb4147038ac44c1083210441f83c7078f195a1e7c17083520d60365837281ad238807fc5878ae502083e587cb8f981d2239b45ca120d23ea2d6c9f005e0269815309169248244e497491b1229009819b4046801717fa21747b68efd1df84c8801d90a714cc29d88d508c227cc4fb09f893f5⟩,
⟨429,0x1b2010e84441c20c10528100060011,33,0xf88161e4c743728ae511520d4804a808e0d101e7c1ae81ad10ba23085ca001717fa2d6c9f005e00a9800ec9f3066d011a4fb09f893f5244e497491b1229⟩,
⟨477,0x46007002000c8058010005,2,0xde00b4⟩,
⟨2731,0x1b2008c03a01c80e106482a014a0a004e825c070008,26,0x6b88d961e623e209948c1d263a3b7ca10845103ba30942190f971f303a44906801717fa47d49f013e627d84fc49fa85e0⟩,
⟨5158,0x1b2010e84441c20c10528238060011,64,0x141a41f803201d403a21e3c3cf8a5e281402d001e008e01f21144613815915563c9c2888cc1005a25108e2062e12321a5459c8b0f012823f00f901f10fe41a480d6804c1f2c3e5c7cf8f980c084fe45ca120d0032005c5fe91f516b64f802f0134c0a9800ec9f3066d011a4fb09f893f52450497491b1229⟩,
⟨5161,0x6c8043a11104b024411c04101800a4048008,22,0xac8c22198225108e2062e0d2a2c3c0f281f20fe4483400c801717fa47d49f613f127ea49749148692⟩,
⟨5162,0x1b2007082c014a0960488238052009,14,0x709940c12881144029004f002e2ff49f00dff27cc4fb09f893f5⟩,
⟨5163,0x364011107083241820b0052825812208e02000c005201f,44,0x15361a7c572838503da03740ec047108a222cca060df21c263e5c7cc0604172848341d093f9002e2ff48fa8b5b27c017809139406245a497491b12291bfe50a877e11aa214e29d89f313ec27e24fd457088c2⟩,
⟨5164,0x1af21258460092029010007c032008,3,0x7602448471⟩,
⟨5162,0x1b2010e84441c20c1052825811c030,59,0x35348388d96065430c045d915526284ca469c8e1811544c7898f931d1dd450304548c2008a250b04a2142b14cc3bf453b10a723543bf0461142928543e5c7cc0e910c0839b46170bfd23ea178099113c30a9800ec336808d006648d89148dff065850989ef13e027cc4fb09f893f5⟩,
⟨5163,0x6c8043a118070832014a0970488238080008,46,0x66e8d9c1f323e6c66513141cf43cc49b1931f263a38ac6078eea1152112c228942c12883e5c7cf8e911cda48349f005e00a9819b404680331bfe30945fe8efd1df84c8801d90a714cc29d88d508c227cc4fb09f893f5⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨5163,0x364021d08c038414a0970488238080008,27,0x7742389421263c4c4c61a142b1f2e005c5fe85e00cda02340198dff08643bf477e11aa264400ec85388c227cc4fb09f893f5⟩,
⟨5163,0x1b2010e84601c20a504b824411c040,20,0x26284c7c61a08a912881144029004f2856005c5fe93e00cda02340198dff27cc4fb09f893f5⟩,
⟨5165,0xd9003841600a50488238052009,19,0x4c5098f8c3418de3b7c4a2045100a4013c7cb8e91002e2ff49f00dff27cc4fb09f893f5⟩,
⟨5158,0xd9008742220e1060829411c030,37,0x1314263e30d06378edf1288114434a81dd03e41fc8a168692285610c8a150dff065850987cb8e910c08005c5fe93de27c04f982f0066d011a4fb09f893f50066497491b1229⟩,
⟨5162,0x6601c20c90528280132087,4,0x18de3b7c7cb8e91⟩,
⟨5166,0x1b200e4070033819a08883841820b0054029414009e04c0104062008,50,0x28583ae1b2c134c8000a08205a3c20528049a03c83d7442d81d10e821a0047e0f971f303a448fa924224504ffca03122d033a0e849fc8c2e00ae00f03cf8412037802d000b8bfd08e219b42f01236245211449f0054c27cc4fb09f893f5⟩,
⟨5166,0x364019a08883841920c105802a014a09e0488238062008,46,0x1c2872e21a4434c53b085d235422cc461142e033a11c4228942a26b84db098f1329262a4c4c9890c341bfe3e5c7cc0b9407424fe46170057002e2ff48fa93e00bc015309f3066d27d84fc49fa9227280c48b491b1229⟩,
⟨5167,0xd3602a0062011,9,0x85d0d6023081aa035306d44fa89f3066d⟩,
⟨63,0x1b2010e84441c20c10528238080008,64,0x143a254873f003f1f322d0054d916926c6385870d88aa181e3ba8a0608a918401144a160a660d022b8453b10a710ba46a877e142b11843e5c7cf8f981d22005c5fe91f516b617802a6066d246c4a249148b82280c48b45ca120d1bfe2510a17032c285e4f789f013e627d85098019808d00764c889f893f5⟩,
⟨5168,0x364019908883841600a8052824411c0880380124070008,39,0x189c572820303ce2c3c34d8f8802542d006cb09931402335c6658cd419ac4c5098f931d0c08005c5fe91f516b619b4913925d251248a45c11406245a2e509068dff27cc4fb09f893f5⟩,
⟨5168,0x1b2012504441c20b0054029413208e038012407c038017007c020008,38,0xa302cb129027cc0898ac614bc1e7c838843218de3038670943018403e5c7488b940032005c5fe8b5b0bc019b49241221244e497494492291bfe0cb09ef13e027cc4fb09f893f5⟩,
⟨63,0xd9008742220e1060829411c008,34,0x1da80b401fe1144a18073e0ce01ce047e0692007e2510a17001717fa4fa82f013220a9800ec3368033246c48a4196142f284c02349ef13e027cc4fb09f893f5⟩,
⟨63,0x6c8043a111070830414a08e,14,0xa16803f065850bca1313de27c04f98336808d27d84fc49fa8033⟩,
⟨5158,0x6c8043a111070829412208e,33,0x94415561a5459c8b0f285207c83f9142d1bfe1810019925d246c48a477e8efc23544c8801d86920d0020dc853866d011a2174866803f27cc4fb09f893f5⟩,
⟨5161,0x3641af210e84601ce0c9053029412c08e01c007c022008,21,0x107e0f1e1e7c51c008e0078309c0ac8f961f2e006400b93e027cc4fb09f893f50bc04d306608bfd⟩,
⟨63,0x364021d088838414a08e,50,0x2288ed603ba2aac219142923882510587862e0d2a2ce43f900940132013019614260d001a4853308371dfa29d8853885d23543bf0866803f246c49749148604241a005c5fe91f527bc4f802f013220a9800ec9f3066d011a4fb09f893f5⟩,
⟨2731,0x364021d073829414209602080d8052019,22,0x708a7610ba21dc86688f11130420c3c7078f195a3e587cb801717fa4f989a613520f3e4fb09f893f5⟩,
⟨5158,0x1b2010e84602200e10528284082011,38,0x450a500a22074479388fc2850509c0f80f93161e4710555843203ba02d004700f908a23b58302120d23ea4f802f0054c00764f98026001717fa50bc349066d011a4fb09f893f5⟩,
⟨5166,0x34d824a0a004602200e104c0104060029010007c022005,16,0xb082120174802f0360295c4f681d103ba02d007c845127c04f980260692⟩,
⟨5168,0x364011808803941c20c9052828012c04101800a403e011,24,0x19764db4500931f114e50a876f942e11f850a0a138f931f363e74587860427d84fc49fa85e00098005c5fe8692⟩,
⟨5169,0x6c8043a0e1064831814a0a004c825811c011,24,0x3525068500932919f64c740ac942a184e3b7c906801923ea178001f804c0cda005c5fe942f011a4fb09f893f5⟩,
⟨5170,0x6c804cc21d08803581920a505001640a003000f8064022008,20,0x9342b18715885d00c800bc0d48f9f1f304fe4736920d002e2ff49f313ec27e24fd42f00a5e⟩,
⟨5161,0x364021d08c03841920a504b0238082011,41,0xa6614ec46a856309ed286441f8a14878f195a1e7c3d0008e01f21144a188cc1238850c07cb0f97241a47d49f005e02698153001d93e60098005c5fe942f0d2419b404693ec27e24fd4a13003f⟩,
⟨5161,0x1b2010e84601c20c90528238082011,56,0x1ce244d08ae05111b6a271001691da24b83e208e20099123a43e459c8d041a1428044e489ca035206a0a0d136d26524c7c98e942a1dbe11440ee8c84184a10c8a1494261d22181090691f527c04f982f0137026f800fc026001717fa50bc349066d011a4fb09f893f5⟩,
⟨5168,0x1b2007403901c20c9054029413a099,20,0x1b2c35c47c413291e624c7460e942a184e3b7c76b0f981d222ff490691f527cc4fb09f893f5⟩,
⟨5169,0x1b2011008741ce0e106e03681b00d4068032c18c0a004b02380a2011,13,0x9c406fa477c55b0ea722b444e07158e6d241a4dc09be139a⟩,
⟨5169,0x1b2011008741ce0e106e03601a80d0066832c18c0a004b024011c051,13,0xab613f044ec89b143106584f789f013e627d84fc49fa939a⟩,
⟨5170,0x34d821409304400e80660280104070030013809004001f00a0044010005,8,0xec00f080a9884805c200bc0d80019⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨5169,0x1b2011008743900e807383841b80d806a03341960c9050024011c051,6,0x61294311a1433045fe9116⟩,
⟨5171,0xdd56c8043a0e807203841b80c9052828012008e03c01c00a200d,40,0x15742a6c4fc10cd227644d88d51124286243984c309891f284e689bc8f8926d84ca4995932a28342e505ad808d238848348fa82c5222c264c030801717fa0cb09ef13e027cc4fb09f893f5⟩,
⟨5161,0xd9008741c20c9052824011c041,80,0xada0b2c51c0a9d0864320c4368aab0f3e1614533035200542b8453b085d235412f42bb90cd1e4e50cc15294321e5e264c0308060281402d022894300a2200b448c869f16022ce48e20094013207fc57f0b0f25fa49e492f124824aa50180f79238246e48d491a123a285218105ca120d23ea2d6c2f0054c007600fc026001717fa50bc19613de27c04f98349066d011a4fb09f893f5⟩,
⟨5168,0xd90046409204101800a4048011,13,0x990d2a49780f7923717282d6c9f613f127ea013000b8bfd⟩,
⟨247,0x364012907083201500a505001940a204c020807c02200d,61,0x14d15362f6407b81dd01a82adc637844621ec43904c30f9427344de47c49360263c4ca4995932a28340b147cb8e911728483400c91f516b617803491430285e5018930922e24b649dc92e8b0f1e5e1444016812c0c084970026066d002e2ff49f013e627d8264c500837506ec25109f893f5⟩,
⟨5170,0x1a6c0a0044018004101e00e006002000f8044010005,4,0x5412f42c290cd⟩,
⟨5171,0x364021d07603901c20d0067830414a0a004e826813204c,17,0x9891b2c44d89bc8f891dce4cac9950c851ce03e607488bfd011a3cbc4c993f5⟩,
⟨5172,0x1ce070836c1a00cf066831811c04e,3,0x27048ae1136⟩,
⟨247,0x6c8043a0e1064029411c0680328144082011,69,0xf5d1a723c24773943428662f6417107a0158c23f0a190b620bda0f9c376801c203606940d000f7198627241ba037514023e5c7cc0e911cda30b8991137c0a9800ec0198692132602482f01426286050bc01f926024ee497457f11c4161e48348fa8511005a04b04a2060424b80264026066d011a005c5fe93e027cc4fb09f893f5⟩,
⟨247,0x364021d070832014a08e0340194082011,30,0x497815705c6080c08c81b001ee04b057f00190bc0153001d93e6007e0130a1789442502496c945925f0132005c5fe866d011a4fb09f893f5⟩,
⟨5170,0x1b200a404401c20a5050019c0a00490180060022008,19,0x111898f0a5e26540818288941a00d6017c0d48f97002e2ff49f013e627d84fc49fa85e0⟩,
⟨5171,0x6c8043a0ec07083601a00cf062030414a0a004e82640c004c,16,0x131c4ddca0b131d190a11187cb8bfd27c04f989f613f1094c3cbc4c993f5⟩,
⟨5171,0x6c8043a2090a403b01c20d0062030414a0a004c82380d00600270124088011,26,0x49a943404083b9c52f14330a2200b430213e027cc4df0026066d1326024801f942f011a4fb09f8801717fa17804e493f5⟩,
⟨879,0x364021d08003841b20d0052826411c0680270124082011,27,0x50d01b78ee727c04f989be099301241780a131430285e181001f924224b84a2c92f8099002e2ff4336808d27d84fc44e493f5⟩,
⟨247,0x1b2010e83841900a504701a0082011,65,0xd4d1eba4c7869c8c6f06de2f6417101a000d650cc83887a0158c0dd01ba8a0128641298a1708fc28503e4c7cd8f9e23882ca457280f724ee4a2c92e925f24b8496c04c8f971f303a447368b94241a30b88fa8b5b0bc0153001d93e60066013000b8bfd0d245098a180944285e19b404693ec27e24fd4302003f⟩,
⟨879,0x1b2010a850024c11007083601a00cd05282801320660300110082030013807c022008,28,0x156e3cbc5ec851105c402d40a9801f034a0680a0d139b26524c7898e8c6f1f2e3a443020019002e2ff49f013e627d84fc49fa85e0⟩,
⟨879,0x364021d088038414a0690288124082011,61,0x139b263c2ae8607107121a426f456310cd19b0457089b038223543ba4773836f1a7e2724485894b06e80dd45008e9107424fe461713e026f8153001d93e6132602482f01426286007c0a13804c0c082ba492b0ae60128496c572869516b61a585ca142f0d2419b404693ec27e24fd400b8bfd⟩,
⟨247,0x6c8043a0e1052824011c041,62,0x66c0ee91aa431bc5ec9142263c1610a1709c9265a4ca82b0084810ba216c171941a005e06c00d4836f24b62b94a1386950d2c2ce407b94262860264c049094428521a487cb8e910c082e509068c2e23ea2d6c2f0054c007600cc01f804c0cda005c5fe942f06584f789f013e6011a4fb09f893f5⟩,
⟨879,0x1b2010e83841a00cf0668294132040,26,0x7c40e711f364ca4a0b131d1dce22a4748808d15c23db441b885d1e5e3bf485391aa27cc4fb09f893f5264400ec77e08c2⟩,
⟨3288,0xd9008742200e10528124080011,39,0x2b9434a80dd03da497891b9234285811c4228836f1392264c1ba00920c082e505ad93e014cc29d88d50a01005e2174461054c00764f98a17804c0cda02349f613f127ea005c5fe85e0⟩,
⟨5142,0x364021d074038419a0a5048023809800d,54,0xa18898923884de49b60f941f264ca4995932a0d880190a0d0060058a3e7c7cc120d23ea2804017854c285e0130336808d002e2ff42f00f6d106e4f9c420885d2248251066c032c27bc4f8001f8f2f1dfa429c8d513e627d84fc49fa932200763bf046100f7⟩,
⟨5158,0x364021d070833414a09004701a4098019,37,0xdd15ca497848c92372468008c0d902e10340505859c8b9416b617802a6003b007e0130a17832c27bc4f8025e885d118403dc9f300b4002e2ff4238866d011a4fb09f893f5⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨5160,0x6c835e411808803841b80d8068033c14a0a004c018007003000f806c022008,19,0x4e689948ab6283445680d00a38036400f02f000b408a24f809f313ec27e24fd400b8bfd⟩,
⟨5158,0x1b2010e84a01c20cd052824011c019,25,0x612814509806e81ed0c082e505ad85e00a9800ec026001717fa50bc19613de27c04f98238866d011a4fb09f893f5⟩,
⟨5142,0xd9008741c20cd052826012008e,67,0x44b45a1837e282c01845bf89c903400e14a1401b201f248e0a03125f24b64984a13089d1e5e3e605ca120d07424fe48fa8b5b006612f45708efd26443bf05330a76140200bc2a6003b285e01302f00f6d106e217485391241288336019613de007e46a846100f70168005c5fe847108a24f809f3066d011a4fb09f893f5⟩,
⟨5142,0x6c8043a0e1052826012008e,39,0x374572925e025e48dc91a002303640b840d000611326505823880b408a22e505ad85e00a9800ec01f804c0cda005c5fe942f06584f789f0008d097a217446100f727cc4fb09f893f5⟩,
⟨63,0x364021d070829412008e,58,0x8389141205a0dbc37b89c913940b840d401a02134506886a10d5265222cc45d931d1a7222a4a0b1124128833607b68a01108220dc01790a710ba46a846100f7285e01301960f971f303a447368c2e002e2ff49ef13e00bc04f0c2a6003b27cc19b404693ec27e24fd4019803f⟩,
⟨247,0xd9008741c20a504c82380a204d,25,0xac623542518773894418de50a8838931e18fc4c4ca060cd614023e5c74880331bfe4f989f613f127ea30805fe803f⟩,
⟨879,0x6c8043a0e106802b014a099047013406002e,48,0x208c2f64346058402543ba452f06ed1288509c3d3855c18de22a4a150f9d1f3c2c3c3cf93b5263c3e2063f131526264c48a060cd61f2e3a4430200170bc0153001d8dff27cc50b4019866d011a4fb09f893f518402ff401f80f7⟩,
⟨3288,0x364021d07803841b20d105602941400990440140092044,20,0x26403e2c607068c20e21e8056311aa15ae3ba47738a5e1d222ff49f3066d011a4fb09f893f5⟩,
⟨5142,0xd9005240c804901800a402a008,10,0xea926015ca4a309438b9416b64fb09f893f5⟩,
⟨5158,0x36400f807801a4092029,12,0x16fc2d0034c06970d362e5090691f516b64fb09f893f5⟩,
⟨5160,0x1b200a401a00c8050027812408803801800a4048008,10,0x572892224b6080c0f68b9416b64fb09f893f5⟩,
⟨5161,0x6c8043a0e1052826411c04d01d00c005c00c,56,0x17a21b6c5c1028d238242345a00ae5284c1a5c34d8696285050581f203e3281e3e7458793c11f104c8098e8c6f19b004a84e489441c363860709836f0dca1ac07cb8f9f1d2218105ca120d002e47d45ad8dff27cc50b4019866d011a4fb09f893f518402ff401f80f7⟩,
⟨5166,0xe106482c014a0a004c824411c087,4,0x263c4c4ca150c34⟩,
⟨879,0x1b2010e86441c20a504c823809a030,48,0xe1240001b7941c1bd414447ae803515ba2b5c8668ac6235441c47738c0e18de22a49ae131e26524c5498993121f2e3e60748860427c01780991003b285a19b40468c2002542510a170dff27cc4fb001f803327e24fd400b8bfd⟩,
⟨1792,0x1b2010e838414a099047013406000c,57,0x142910ba1c00866858f21a62e088468b40284c1a5c34d942807c65058a078f9d161e4f047c41320263a31bc66c0d961392335c6658c0c19ac0dbc0950944285c03dc6100f971f3e3a443020b94241a005c5fe91f516b617806ff93e6285a00fc019866d011a4fb09f893f5⟩,
⟨2217,0x364009802681240600290120080018008,13,0x125f003e2ab009500b408a24f809f313ec27e24fd400b8bfd⟩,
⟨5135,0x668843a1c807903a81a00c904c022010e07203501100600290120080018008,19,0x47106608b0f1a1429785728b3901f203740f6923524be007000f801b0168005c2388451⟩,
⟨5142,0xcd107202500d0064831013008703901a80c80300148090040008,11,0x3e452f123419762b9459c80dd03da005c2388451⟩,
⟨1792,0xd9008741c20a5047013406000c,43,0x341c7ce8a5e238803e4594923815ca497c92d9416025e2474a07936c262630887098c34128822a423884510e0018105ca120d002e2ff48fa8b5b27c017806ff93e6285a00fc019866d011a4fb09f893f5⟩,
⟨5142,0xd9008741c20cc064829411c00d,34,0x8770f9b1a0832f88920e2b00d83cd09b6135f19924c4c9890c221c2630d07cc0e911cda48340198dff007e0b1428880681326005c5fe93e027cc4fb09f893f5⟩,
⟨102,0x6c8044221d07e03901c20da064029413605c02b006401a008,38,0x58603ce15ca2f4091a923400cc50b024b0a0814cc135c78404bc20262ca47c411c4241a47d45ad85e02644153001d93e60cda4fb0032806b002e2ff44a9894427e24fd45ca008d⟩,
⟨5148,0x6c8044221d070832014a09804700c003800d,46,0xe881cd03de23081bc0f93161e01985228e2b1e6e01b05468d711ae0142c9948f981d2218107368b94241a2d6c991054c007637fca16803f00660b14032801717fa14444a2047108a24f809f3066d011a4fb09f893f5⟩,
⟨5160,0xd9001a00c8050027812408803801800a4048008,4,0x2516497ca1401ed⟩,
⟨5161,0x1babd3768fc2020f907080e0060020,3,0x22fc2c790d3⟩,
⟨5161,0x6c803f00f0072838414a098028013c09204401800b0052008,35,0x422c52f142901f22e0891a0b4015ca509834b869b0d2c50a09f386c41f263e745878f970c082e50906801717fa4fb48fa8b5b0bc011c422893e027cc4fb09f893f5⟩,
⟨5169,0x1b2008c0260092029010007c028008,18,0x5330a76141e120024483b5007803e49fc801717fa11c422893e027cc4fb09f893f5⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨5148,0x6c8043a0e1064029413008e01800b003800d,45,0x1ed0d2a49785729237246850c459491c42852272470d8e18140230c89df1312283811c42288604172848348fa8b5b27c017802a6003b1bfe4f98a16803f006619b404693ec058a0194035801717fa25109f893f5⟩,
⟨879,0x6c8043a0e1066029411c030,19,0x332c1b78c2028385058034006a058a1c0000b8bfd006637fc01f93e627d84fc44c993f5⟩,
⟨1792,0xd9008741c20a504e826411c08c,18,0x6378ee7263c3cd09898cca199630807cb8e9117fa00cc6ff803f27cc4fb09f893f5⟩,
⟨5148,0x364022110e83841900a504700c403800d,39,0x216c3400f0811840de07c98066148a38ac79b806c151a35c46b8050b26523e607488e6d241a005c5fe9322007637fca16803f006619b404684510e00144416293e027cc4fb09f893f5⟩,
⟨5161,0x6c8040a1f80a404001e00e506c02940a004f0248110052008,13,0x20312445098572908b1f3a2c3c7cb8b9416b64fb09f893f5⟩,
⟨5161,0x6f5b64021d10888143f00f007083741b40d1063029412c04f026812401a008,37,0x5f2284c2b948c88b29238850a45e80953148a3a98715916922d0459479b806c0c0839b45ca120d23ea2d6c336808d02541444034001717fa4f809f313ec27e24fd49450a01⟩,
⟨5170,0x6f5b64022510e884440a1fc07203841b80a50280134092019,34,0x86a10ac219a2f4053b0953070812042f901190d2a2b947ca0b291f1247107cf8f980c082e5090683a127f2005c5fe91f527cc2d6c336808d27d84fc49fa928a⟩,
⟨5171,0xa4019c0a004f0248110052008,3,0x80c4910696⟩,
⟨5148,0xd9008741c20cc064029411c00d,62,0x1f88760109010482ae08c20d60054c53b061a0708079c08c869515ca50cc4e48e18140230c8989141c2514497892a9237246811c4a1884510e00144403402b900ca0b143020b9407424fe400c8b5b27c017802a6003b1bfe4f98a16803f006619b404693ec06de04a84a213f113264fd400b8bfd⟩,
⟨5173,0xd9008744220e4070829411c068028012408800c,29,0xf881b2c4c743800c6f08a2144452f00b4016a081c00f128a1f2e3a44302001717fa4f806ff93e6285a00fc019866d011a4fb09f893f5⟩,
⟨5174,0x1c80d805802a014a0a004c824411c087,10,0x6658d9626283e2098f931d18de30807cb8e91⟩,
⟨5169,0xd900460130049014808003e008,10,0x5a143108a2005c5fe93e027cc4fb09f893f5⟩,
⟨5175,0x6c8043a0e4070834414a08e034012408800c,33,0xb50a22007038012881b2c081c66c0a5e286c3080a189237286a386c5008604002e2ff49f005e00a9800ec6ff93e6285a00fc019866d011a4fb09f893f5⟩,
⟨5173,0x6c8043a0e4070829413208e034013409200c,36,0xa221c0001a8d96158c50ac7c41071235448dc9890c7e1dce50d466b140c286c03dc610060427c017806ff93e6285a00fc019866d011a4fb09f893f5286e04a800b8bfd⟩,
⟨5175,0x36400980248110052024010007c018008,12,0x3848d405a143108a2005c5fe93e027cc4fb09f893f5⟩,
⟨5176,0x422068033814009204401c00a4048008,5,0x6270406079c945125e⟩,
⟨5177,0x364014807082c014a09904881a00ce0500248110052008,17,0x1314263e303063789c914bc50cc1038f971d2237fc9f313ec27e24fd46100bfd⟩,
⟨5178,0x10e839819c0c805b829814a096047022010e036,10,0x88610fc02b21e3c7cb0f970032005c9a61364⟩,
⟨5178,0x364021d10283841900a504701a009a00c,40,0x3ce0f8c317002028743860a060c7e0f3e0454930128c28722b948e78b0f286a2e505ad8dff184003dca1b812a002e2ff44a2142d007e00cc336808d0a9800ec9f313ec27e24fd42f00604⟩,
⟨5178,0x1b2010e88141c20c8052823809a00c,12,0x15ca1a5434b143a17282d6c336808d27d825109f893f5⟩,
⟨3288,0x364021d07083441880ac052826412206902a0140092044,29,0xa6614ec46a850e90cd1cf4434c8b4908d27824c8098e8c6f284c336070d8f971f3e3a44336808d1bfe4f989f613f127ea30805fe8b39⟩,
⟨5163,0xd90087426c118070829413209704700e0064026,14,0x1fc855c0f3e50ac63f043217fa153001d93e627d84fc49fa803f⟩,
⟨879,0x1b2010e83841980c805282380d2066,50,0x9af8f99263a3360670940c285649ac57406950c283e5c7488b9416b637fc1b78c2001ee48d01f083e3016e36583800511016a006ca1d13e0286e50700950993002e2ff44a2142d007e00cc336808d0a9800ec9f313ec27e24fd42f00604⟩,
⟨879,0xd9008741c20cc064029411c066,51,0x2b1814e907102ae31f853b128502b22820574862e125e24d458781e70406081ca1a836f172800645ad8c2001ee50dc2a6003b27cc178094a128724b60f8c05b801b28745070302012a1288264ca16803f006619b404693ec27e24fd400b8bfd⟩,
⟨247,0x6c8043a0e1066032014a08e,26,0xa1c869606de4a1ca1d00f7286e507009509440c08005c5fe85e00a9800ec9f3142d007e00cc336808d27d84fc44c993f5⟩,
⟨879,0x364021d0e403401920a504c023811006802200a4018008,31,0x32ec7cd8f9d238833040ac843214bc18b80ee80f903ce48d492f801c003e1810906801923ea178005a001717fa11c422893e027cc4fb09f893f5⟩,
⟨1792,0x1b2010e87201c20d0064831c1880a50320150032008,40,0x3f0102892f0ae50ad0104c91b9234141e06748920a5e19763e744e491c4197a330449a8604172848341d093f9185c015c00b8bfd23ea2d6c2f0054c00764f98238866d011a4fb09f893f5⟩,
⟨1792,0x1b2010e87a03900e1068032414a0880268114032008,35,0x2b9491a0b29033a3f108968f9d224a29786828d040e0004b4097891d172848341d093f9185c015c00b8bfd23ea2d6c2f0054c00764f98238866d011a4fb09f893f5⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨247,0x364021d070833014a08e,42,0x8e20cc11f3634286838a5e01f22ce491a836f00381c0023880b427424db02289313282c50b86110e13186803dc4c98604241a005c5fe91f527c017806ff93e6285a00fc019866d011a4fb09f893f5⟩,
⟨879,0x34d80e9073834018c0b0050026012208e044021c052024010007c03a008,24,0x2a602f8338068003ce07b492f1255246e48d00ee843202b03ef059c8019002e11c422893e027cc2ca44610519⟩,
⟨1792,0xd3604640d0066014809004001f00e8064010005,18,0x20900bd02a6131c39c06700d00079c0f6801908e22308866851924aa48d092f1237⟩,
⟨879,0xd9008741c80e1064829413008e,62,0x6a810d216862dfc350069f0e002b94a031234247406748928a5e1a140dbc86685190a2239c48098cc116523e208e20e910c082e5090683a127f230b802b801723ea2d6c2f0054c007650b470b00f708e211449f0066d011a308898b132926244db09898c341bfe4f989f613f127ea00cc01f8bfd⟩,
⟨3288,0xd9008741c20c9052826011c044,46,0x1628981003826e091a914b235406748920a5e19763e6c7ce91cf06de4db098993121868181090683a127f230b802b85e00a9800ec6ff942d0066385807b803f0168005c5fe847108a24f809f3066d011a4fb09f893f5⟩,
⟨291,0xd90084440a19c0cd03941c20a8052828013c04902200e001a008,22,0x56309ed0f40048ca1c01150d2c0de05728f93161e18105ca001717fa2d6c33693ec27e24fd492f128a⟩,
⟨291,0x6c8043a0e1052826011c044,47,0x1c0034a851115d439c45948f882388048c99493121ad40b1491c9237246850dca18894419b03a443020b94241a005c5fe91f516b61780991054c007637fca1680331c2c03dc01f847108a24f809f3066d011a4fb09f893f5⟩,
⟨879,0xd9008744300e7070829413008e,14,0x96094415d40dbc59491cf1728005c5fe8b5b27d84fc49fa8123⟩,
⟨1792,0x364011c070837419a054010007c02800c,13,0x4c814cc09e850e851122923cbc8a593e027cc4fb09f893f5⟩,
⟨3288,0x1a6c08e02a006202000f807402800c,4,0xe5a230813e8519⟩,
⟨5142,0x7083341600a5050027412208e,9,0x132b1ae23cbc98a0d6a1b0e3e607488e16⟩,
⟨5148,0x11083b41500a5,3,0x3e207cf0f94⟩,
⟨879,0x6c8043a11d070829413008e,37,0x905161e24588e200f928620dbc93f1236248c490c906801717fa47d42f0142d1370146428894161bfe00fc019854c007603dc238845127c04f98336808d27d84fc49fa8123⟩,
⟨291,0x364021d070829413008e,41,0x3c03de282048c891703e409f813f8cd806de5060035812308e202d022886041728005c5fe8b5b0bc050b4336808d0a4e230828c854c00761444a0b00f71bfe00fc01993e027cc4fb09f893f5⟩,
⟨51,0x1b2010e838414a08e,74,0x800109d206250785041426025641181428f9d0ad425207c409c91b2c0b1489b098621bc3e6853a8f5d15b63ba47718ee714bc2b746378ac6276a4d7098f141c26ee4d7c3cf9071262a4c4c9890c7e0864251066a140c285c308005a81231370433428c8511282c385807b8dff007e00cc7cb8f981d22005c5fe93e00a9800ec9f3066d011a4fb09f893f5⟩,
⟨63,0x36401b607283841500a5048823c0d005700f8074018008,36,0xf402b181670a852490161013f125b284e07c00f9072d139221646590c3a187218109f505e0060630ec61f00b5002e2ff4349066d27d84fc49fa8527118414645878f93⟩,
⟨63,0x1b200db03941c20a8052823c0d005700f8074018008,18,0x3f901a0285e0cb001f8b0f0c084f789f013e60bc019b49f613f127ea0c0c4610519⟩,
⟨247,0x69b0150072033010404802000e804401c005,4,0xdc50bc5ad866d⟩,
⟨291,0xd9008741c80e1052826408a01d,42,0x950993128838586f88cdd065803dc59491c40c082e50906801723ea4f789f005e0011a0c0c62088c20a32153001d931d26284db498f8ce1183e3a4476b13e627d84fc49fa8f97187600cc5fe891d⟩,
⟨645,0x1b200e4038413209104781a40c805a02b811405201f,25,0x96b05b24a4894e0ae915cc242c34b012a0ad024844a209c91be230e85ca001716b64fb09f893f5060631045fe891d⟩,
⟨879,0x36400a803201040480200088038018008,7,0x1fc80d0142f0cda4fb09f893f5⟩,
⟨63,0x1b200db03941c20a8052826411e057022807c03a00c,36,0x50a00fc9b6931f19c2307c7488ed61f2e30ec13f81f00e5a216461c832c06de0c0c9ef13e027cc4fa87c98b0f0cda4fb09f893f50c0801504610519016a005c5fe85e0⟩,
⟨63,0xd9008741c20a504c811403a00c,47,0x2820095803f04fe07c0396894410b237c461c832c06de3e4c587812300a8247430213ea27bc4f802f0134c0cda02341818c41016a005c46105190a9800ec9b6931f19c2307c7488ed627cc4fb09f893f51f2e30ec0198bfd⟩,
⟨291,0x36401c8072838418c0ae0540294132091022010402800c,23,0x7c492f8aea003e0080029072d128821646f88f931f362c3c3020b94002e2ff49f50b5b0cda4fb09f893f5⟩,
⟨645,0xd9008741c20a504c824403a00c,49,0x1ed0d2a336057512430040007454100521288384c5948cdd2388048c61c8604172848348fa8b5b0bc0310405a80170d24230828c854c007619b4046931d26284db498f8ce1183e3a4476b13e627d84fc49fa8f97187600cc5fe803f⟩,
⟨63,0x6c8043a0e1052826403a00c,22,0x91401a0005a50bc026032c050a00fc302001717fa4f789f013e60bc019b404693ec27e24fd41818033⟩,
⟨645,0xd3604a0150072020809004001d0088038010005,4,0x3e203dca17866d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨5135,0xd9008741c20c9052826012206602200c002800c,33,0xb0f19ba4c58575136b26de0080a078604172848348fa8b5b0bc0307c019820c08a24f80336808d07424fe46170057002e2ff46ff93e627d84fc49fa8e13⟩,
⟨5163,0x6c8043a0e105280c003a00c,45,0xa08007809fc48b01ef03e034fc48c940f128807b40f88aac16b602d4349032c050a50601060451007e19b41d093f9185c015c46105190a9800ec1818033011a178000b8bfd172818109ef13e027cc4fb09f893f5⟩,
⟨63,0x364021d070829403a00c,46,0x2b501d1059a48d892404c72486490439c068019b050ac4e48c3a06580a14a0c020c08a200fc3020b9407424fe4617005727bc4f802f00303006602d400b8bfd219a1a4846105190a9800ec9f3066d011a4fb09f893f5⟩,
⟨645,0x19a2125047413004f01f00e004001f00d005001c008,7,0x15a80e882cd246c49209219241⟩,
⟨5163,0xcd109282300e104c017405202000f8050010005,5,0xa5003a203e434908c2⟩,
⟨5165,0xd36038413004f01880a404001f00e8038010005,22,0x53f87a0059a104892400bd246850ac1d70285098e1ce03380680016a433434908c20a3211449f013e6⟩,
⟨57,0x1b2008c8110082030014809003a008,26,0xa986fd0ec000e41df8b0103da079457f125e24aa07bc91b923524682e5000c8b5b27d84fc49fa80b5002e2ff43490527⟩,
⟨5165,0x36401b6070829814a09804b013c08802900f807401c008,29,0x3ae050a132044c0a080f1c1e7ca1581e403a2076c01e0039285a3e587cb860427c04f989f613f127ea178005a801717fa1a484610519⟩,
⟨63,0x1b2010e838414a01d,48,0x2270452c4c209811f36473c66e931428384ddc98f931d19c250b44e48e16187437fc4c9832c00d001ac025005f058a00fc7cb8e91241a005c9ef13e026984dc02a6003b27cc19b404693ec27e24fd41818c3b187c307c0198bfd⟩,
⟨888,0x6c803f01c80ce06681d80e5070836018c0ae0528278136099027813405200d,40,0x21a64234a1314280d24383c3380945219a230878886b012880de080008591be23e4c7cd8f9d161e3e5c7cf8f980c084fa8025006b0658506876b13de27c04f989f613f127ea01a800b8bfd⟩,
⟨888,0x364021d070829413200d,53,0xf08199c404c7c403781392264c2228c3a18723cdc797806c1dce0cb06b68d711ae050689e0936d262850709949320263e4c746708ed6094c3e5c7cc0e91241a005c9ef1322007619b40468c3b1882307c0198bfd0a2200fc9f013e627d84fc49fa82c5⟩,
⟨102,0xd90088443a0e4070829412200d,48,0x26de341060291241c2601984208a4510ba38ac78410ef1e6e01b05468e711f24404c6b68d711ae03e209af93291f303a44736920d264400ec0468c41183e00cc288803f058a012800b8bfd08a20de09f00dff27cc4fb09f893f5⟩,
⟨5165,0x6c80496190070836815c0a504c024411808803300a403e008,26,0x34a8ae5008c48d0a1884961288384c5008ccf1f24400053b10a71728005c5fe8b5b0bc011449f00dff27cc4fb09f893f5⟩,
⟨5161,0x6c8043a0e4070836815a0a5048813c09a00d,53,0x1432285248dc91a123a28624f344a2132c2654384c5008d6d199e3c206280f9220263e6074885e0264430ec6208511007e11449f00dff277c50b498900661652471090691f518720de00250017058a307c0198bfd0cda02342a6003b27cc4fb09f893f5⟩,
⟨5134,0x364021d07203841b40a5048813c09a00d,41,0xf09281c35b4396932a10b23e24a1488c2285a3e6074893ea2644153001d866d011a307c288803f27c00b14025001706f037fc9f30c3917fa00cc59491c4241a47d49f613f127ea4c4898e8066⟩,
⟨5134,0x1b2010e83901c20a5048813c09a00d,42,0xa191237246848e8a1889441c2628046678f92279a3e24996132a1e6835c0a070f981d2217802a6003b0cda023460f80330a2200fc162804a002e2ff4228837827c037fc9f313ec27e24fd49890066⟩,
⟨102,0xd9008741c80e1052824409e00d,24,0x1f124ca87c90d7118643cbc70b0993281c4c480330f981d222ff40468511007e4f801628dff27cc4fb09f893f5⟩,
⟨102,0x6c8043a0e1052824409e00d,39,0x41d43c7079f03a007bc39690cd118415d480008591f262c3c0330c391f2c3e5c3020b9427d42d6c9f0134c0a9800ec9f3066d011a4fb09f893f5187630f801980650094005c5fe8378⟩,
⟨5134,0xd9006d81c20af054029814a09d04c007c02200d,29,0xf89161e4ca80f7941005083c9c86688c210ba1ac080587090c082e505ad804a08e211449f013e60cda50bc9f613f127ea018000b8bfd⟩,
⟨5161,0x1af2d3608742320ee073833c18c0a604f013c06002f01480900400190088038010005,21,0xa38082641f81660fa6139a1e7c59c861c036003640f681e5245449789241237246815309f30471⟩,
⟨102,0x364021d070829409e00d,56,0x20fc105051c079f03ba00f0047142923883e4c53310000d6029d8853885d23544f684ee89e61b6c5038030142f065801987cb0f970c0848348fa93de0bc04d30985854c00760c0c61f0c410066144401f804a002e2ff4238845106f04f809f3066d011a4fb09f893f5⟩,
⟨5134,0x6c8043a118072038414a00d,58,0x79e0f27202650687c6132d26de34288ee107b0f1c105052f09440f3e077407c9431011c3e587cb85e026984d482a6003b187630f86208c1f0a2200fc025047108a20de0336808d187e45084c98061065830e801993de27c04f9800b8bfd139201988e2120d23ea4fb09f893f5⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨888,0x364021d072038414a00d,66,0x89b112413123e5068513791f124db0995932a28203c9c8668ae1126c251034f8695167206c00f692a52454497857292372468503859491c40c082e5090691f516b617801818c41183e0b14025047108a20de0336942f011a3cbc288803f2284264c030832c187400cc9ef13e027cc4fb09f8801717fa272403313f5⟩,
⟨102,0x1b2010e838414a00d,35,0x3c9ca0d10cd265a15d49bd9000130c3e4c7cd8f9e06f04508797899300c20cb061f8c3a13920198162801717fa4f782a6003b0066144401f93e027cc4fb09f893f5⟩,
⟨888,0x364021d07082940c8011,22,0x41b90a710ba06b446101a006de50bc0260604002e2ff49f305e00cda02349f613f127ea0c0c0198066⟩,
⟨5134,0x6c8023009802080dc03e008,10,0x5a01d008a2005c5fe93e027cc4fb09f893f5⟩,
⟨5136,0x1b2010e86701ca0e10680294118008,71,0x50a0a1309450254422c4a208f61be2333c9e0936d26284c8098f8ee719c250387a30e0f13263c447978d6d1ae23e5c7cc0e91002e4d3061d8c3e1882307c7cf0f9d1f36272461d10cd0d2407bc3020b5b172819b439688c20aea153001d885927d40234a11100018722ff40198f931bfe0cb01bc0b0f27bc144401f93e027cc4fb09f893f5⟩,
⟨5161,0x1a6c0db030415c0ac053029412c036,5,0x10751e8c1e7c9f51000⟩,
⟨5152,0x6c8043a0e507082fc14a099,48,0x284041c0563108b20e23c4447d909d18843e608fa93b71882473c7ce88c2219a15d42a6003b27824c80773942226524c746708c1f1d223e5c61d900018722ff40198f931bfe0cb01bc0b0f27bc144401f93e027cc4fb09f893f5⟩,
⟨1792,0x6c803981ca08e03b01c20da0620274122049022808003e00c,9,0x7001318264c095812a016c4fd400b8bfd⟩,
⟨5166,0x7e01f20e807083601820a5,4,0x21a642347cb8f9f⟩,
⟨1792,0x364021d072838414a008,71,0x50406de0d7d1eba2f642c203e402461c00a1009441be250889ae136d26ee4ca4990131f263a3384a07142703e007bc7cb8f981d2218105ca0b5b0bc04dc06208c1f0a2200fc0330f9e1f3637fc349066d0e5a21640468cb211844fa8a1490cd0aea40002a6003b18720cb01bc0b0f27bc4f809f30f93187c30ec0198bfd26984fb09f893f5⟩,
⟨291,0x1b2010e83941c20a5,37,0x136d263e048c6708451009e01500270700118415d48000c391bfe0cb01bc0f93161e3e5c748801727bc4f802a6003b27cc19b404693ec27e24fd461d8c41183e00cc5fe8066⟩,
⟨888,0x1b2010e838414a099,69,0x837035a068000d004c016e0d681960a08025c1ac04208cce148a29d842e8e2b1e103cc479b8ee7132635b46b88d701ce2365880986e526283e20994931f263a338476b0f971f303a443020e6d1728005c5ad93de0bc04c882a6003b0cda02341818c3b183e00cc5fe8511007e4f809f3006616524710091920d23ea4fb09f893f5⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<81 then (if page<40 then (if page<20 then (if page<10 then (if page<5 then (if page<2 then (if page<1 then 0x7c00f401e003a007000dc01b003500680774a158032006200c0017802e005a00b0015802a005200a00138026004a5060012002300440084010001f003c007400e001b2848006800c8018002e005800a8014002600480088010001e0038006800c001600280048008000e00180028004000600080008000 else 0xfc01f403e007b00f401e403c007700ec01d403a007300e401c4038006f01ee01b8036806c00d601a8034806800ce0194032006300c40184030005f00bc017402e005b00b4502802c805800ae015802a805400a601480288050009e0138026804c009601280248048008e01180228044008601080208040) else (if page<3 then 0x17c02f405e00bb017402e405c00b7016c02d405a00b3016402c405800af015c02b405600ab015202a005380a61a7e029405200a301440284050009f013c027404e009b0134026404c0097012c025404a0093012402444538090011e0238046008b011402240440087010c0214042008301040204040007f else (if page<4 then 0x1fa03f007d80fa01f203e007b00f501e803cc07900f101e003bc1f680ee01da03b007580ea01d203a007380e601ca039007180e201c2038006f80de01ba037006d80da01b2036006b80d601aa035006980d201a2034006780ce019a033006580ca0192032006380c6018a031006180c201820300a0f00bf else 0x27e04f809e813c027604e809c8138026e04d809a8134026604c80988130025e04b8096812c025604a80948128024e0498092812402440484090011f023c047408e011b0234046408c0117022c045408a011302240444088010f021c0434086010b021404240840107020c041408181020202040007f80fe))) else (if page<7 then (if page<6 then 0x2fa05f00bd817a02f205e00bb817602ea05d00b9817202e205c00b7816e02da05b00b5816a02d205a00b3816602ca05900b1816202c205800af815e02ba05700ad815a02b205600ab815602aa05500a9815202a205400a7814e029a05300a5814a0292052021f1408028e05180a28144028605080a08140 else 0x50806d00d981b203620a140d801af035c2ab080d88a9286e505ca0f8a82035806ac0d501a90350069c0d301a50348068c0d101a103400dbc0cf819e033a06700cd819a033206600cb8196032a06500c98192032206400c7818e031a06300c5818a031206200c38186030a06100c18182030206000bf817e) else (if page<8 then 0x3dc07b40f601eb285007a80f481e803ce07980f281e403c607880f081e003be0778a07142d286200e40ee01db03b407640ec142c03ae07580ea81d403a607480e881d0039e07380e681cc039607280e481c8038e07180e281c4038607080e081c01e9c06fc0df01bd037806ec0dd01b9037006dc0db01b5 else (if page<9 then 0x45608a81148228044e08981128224044608881108220043e087810e821c0436086810c8218042e085810a8214042608481088210041e0838106820c041608281048208040e08181028204040608081008200286607fc0ff01fd03f807ec0fd01f903f007dc0fb01f503e807cc0f901f1284e07c03f901ef else 0x4d209a0133826604ca0990131826204c2098012f825e04ba097012d825a04b2096012b825604aa0950129825204a20940127824e049a0930125824a049209201238246048a091012182420482090011f823e047a08f011d823a047208e011b8236046a08d01198232046208c0117940d045c502c116822c)))) else (if page<15 then (if page<12 then (if page<11 then 0x54c0a9415202a328360a8815082a0053e0a7814e829c05360a6814c8298052e0a5814a829405260a481488290051e0a38146828c28285094145828905100a1c143140f05060a08140828004fe09f813e8cd804f809ec13d027904f009dc13b0a2e04ea09d0139827204e209c0137826e04da09b0135826a else 0x5c80b8c17102e105c00b7c16f02dd05b80b6c16d02d905b00b5c16b02d505a80b4c16902d105a00b3c16702cd05980b2c16502c905900b1c1630066058a0b1016182c205820b0015f82be057a0af015d82ba05720ae015b82b6056a0ad015982b205620ac015782ae28340ab415602ab05540aa415402a7) else (if page<13 then 0x6480c8c191032106400c7c18f031d06380c6c18d031906300c5c18b031506280c4c189031106200c3c187030d06180c2c185030906100c1c183030506080c0c181030106000bfc17f02fd05f80bec17d02f905f00bdc17b02f505e80bcc17902f105e00bbc17702ed05d80bac17502e905d00b9c17302e5 else (if page<14 then 0x6c00d7c1af035d06b80d6c1ad035906b00d5c1ab035502080d501a9835206a250c01a8034f069c0d341a6034b06940d241a40347068c0d141a2034306840d041a0033f067c0cf419e033b06740ce419c0337066c0cd419a033306640cc419814130a480cbc197032d06580cac195032906500c9c1930325 else 0x7400e7c1cf039d07380e6c1cd039907300e5c1cb039507280e4c1c9039107200e3c1c7038d07180e2c1c5038907100e1c1c3038507080e0c1c1038107000dfc1bf037d06f80dec1bd037906ee0dd81ba837406e60dc81b88370285e0db81b6836c06d60da81b4836806ce0d981b28364035a0d8c1b10361))) else (if page<17 then (if page<16 then 0x7c00f7c1ef03dd07b80f6c1ed03d907b00f5c1eb03d507a80f4c1e903d107a00f3c1e703cd07980f2c1e503c907900f1c1e303c507880f0c1e103c107800efc1df03bd07780eec1dd03b907700edc1db03b507680ecc1d903b107600ebc1d703ad07580eac1d503a907500e9c1d303a507480e8c1d103a1 else 0x840107c20f041d0838106c20d04190830105c20b04150828104c20904110820103c207040d0818102c20504090810101c20304050808100c2010401080050481ff83fe07fa0ff01fd83fa07f20fe01fb83f607ea0fd01f983f207e20fc01f783ee07d80fac1f503e907d00f9c1f303e507c80f8c1f103e1) else (if page<18 then 0x8c0117c22f045d08b8116c22d045908b0115c22b045508a8114c229142108a21140227844e089a1130225844a089211202238446088a111022184420882110021f843d087810ec21d0439087010dc21b0435086810cc2190431086010bc217042d085810ac21504290850109c21304250848108c2110421 else (if page<19 then 0x93c127424e049b0934126424c0497092c125424a049309241244248048f091c1234246048b091412242440487090c1214242048309041204240047f08fc11f423e047b08f411e423c106c08ee11d823a847408e611c82388aab08e011bc237046d08d811ac235046908d0119c233046508c8118c2310461 else 0x9bc137426e04db09b4136426c04d709ac135426a04d309a4134426804cf099c133426604cb0994132426404c7098c131426204c30984130426004bf097c12f425e04bb097412e425c04b7096c12d425a04b3096412c425804af095c12b425604ab095412a425404a7094c129425204a309441284250049f))))) else (if page<30 then (if page<25 then (if page<22 then (if page<21 then 0xa3c147428e051b0a34146428c05170a2c145428a05130a241444288050f0a1c1434286050b0a14142428405070a0c141428205030a04140428004ff09fc13f427e04fb09f413e427c04f709ec13d427a04f309e413c427804ef09dc13b427604eb09d413a427404e709cc139427204e309c4138427004df else 0xabc15742ae055b0ab415642ac05570aac15542aa05530aa415442a8054f0a9c15342a6054b0a9415242a405470a8c15142a205430a8415042a0053f0a7c14f429e053b0a7414e429c003f0a6e14d829a85340a6614c829885300a5e14b8296852c0a5614a829485280a4e149829285230a441484290051f) else (if page<23 then 0xb3c16742ce059b0b3416642cc05970b2c16542ca05930b2416442c8058f0b1c16342c6058b0b1416242c405870b0c16142c205830b0416042c0057f0afc15f42be057b0af415e42bc05770aec15d02b985720ae215c02b7856e0ada15b02b5856a0ad215a02b38cb20acc15942b205630ac415842b0055f else (if page<24 then 0xbbc17742ee05db0bb417642ec05d70bac17542ea05d30ba417442e805cf0b9c17342e605cb0b9417242e405c70b8c17142e205c30b8417042e005bf0b7c16f42de05bb0b7416e42dc05b70b6c16d42da05b30b6416c42d805af0b5c16b42d605ab0b5416a42d405a70b4c16942d205a30b4416842d0059f else 0xc3c187430e061b0c34186430c06170c2c185430a06130c241844308060f0c1c1834306060b0c14182430406070c0c181430206030c04180430005ff0bfc17f42fe05fb0bf417e42fc05f70bec17d42fa05f30be417c42f805ef0bdc17b42f605eb0bd417a42f405e70bcc17942f205e30bc417842f005df))) else (if page<27 then (if page<26 then 0xcbe197832e865c0cb6196832c86580cae195832a86540ca6194832886500c9e1938326864c0c96192832486480c8e191832286440c861904320063f0c7c18f431e063b0c7418e431c06370c6c18d431a06330c6418c4318062f0c5c18b4316062b0c5418a431406270c4c189431206230c441884310061f else 0xd3a1a7034d869a0d32509834c06970d2c1a5434a06930d241a44348068f0d1c1a34a11868c0d161a2834486880d0e1a1834286840d061a0834086800cfe19f833e867c0cf619e833c86780cee19d833a86740ce619c833886700cde19b8336866c0cd619a833486680cce199833286640cc619883308660) else (if page<28 then 0xdba1b7036d86da0db21b6036b86d60daa1b5036986d20da21b4036786ce0d9a1b3036586ca0d921b2036386c60d8a1b1036186c20d821b0035f86be0d7a1af035d86ba0d721ae035b86b60d6a1ad035986b20d621ac035786ae0d5a1ab035586aa0d521aa035386a60d4a1a9035186a20d421a8034f869e else (if page<29 then 0xe3c1c7438e071b0e341c6438c07170e2c1c5438a07130e241c44388070f0e1c1c34386070b0e141c2438407070e0c1c1438207030e041c0437f86fe0dfa1bf037d86fa0df21be037b86f60dea1bd037986f20de21bc037786ee0dda1bb037586ea0dd21ba037386e60dca1b9037186e20dc21b8036f86de else 0xebc1d743ae075b0eb41d643ac07570eac1d543aa07530ea41d443a8074f0e9c1d343a6074b0e941d243a407470e8c1d143a207430e841d043a0073f0e7c1cf439e073b0e741ce439c07370e6c1cd439a07330e641cc4398072f0e5c1cb4396072b0e541ca439407270e4c1c9439207230e441c84390071f)))) else (if page<35 then (if page<32 then (if page<31 then 0xf361e683cc87980f2e1e583ca87940f261e483c887900f1e1e383c6878c015450a47a3078b0f141e243c407870f0c1e143c207830f041e043c0077f0efc1df43be077b0ef41de43bc07770eec1dd43ba07730ee41dc43b8076f0edc1db43b6076b0ed41da43b407670ecc1d943b207630ec41d843b0075f else 0xfb61f683ec87d80fae1f583ea87d40fa61f483e887d00f9e1f383e687cc0f961f283e487c80f8e1f183e287c40f861f083e087c00f7e1ef83de87bc0f761ee83dc87b80f6e1ed83da87b40f661ec83d887b00f5e1eb83d687ac0f561ea83d487a80f4e1e983d287a40f461e883d087a00f3e1e783ce879c) else (if page<33 then 0x1038206c40d08191030205c40b08151028204c40908111020203c407080d1018202c40508091010201c40308051008200c401080110001ffc3ff07fd0ff81fec3fd07f90ff01fdc3fb07f50fe81fcc3f887f00fde1fb83f687ec0fd61fa83f487e80fce1f983f287e40fc61f883f087e00fbe1f783ee87dc else (if page<34 then 0x10b6216842c88581dfc215c42b085510a8214c429085110a0213c427084d1098212c42508491090211c42308451088210c4210841108020fc41f083d107820ec41d0839107020dc41b0835106820cc4190831106020bc417082d105820ac41508291050209c41308251048208c41108211040207c40f081d else 0x1136226844c8898112e225844a8894112622484488890111e2238446888c111622284448888110e2218442888411062208440888010fe21f843e887c10f621e843c887810ee21d843a887410e621c8438887010de21b8436886c10d621a8434886810ce2198432886410c62188430886010be217842e885c))) else (if page<37 then (if page<36 then 0x11b8236c46d08d911b0235c46b08d511a8234c46908d111a0233c46708cd1198232c46508c91190231c46308c51188230c46108c1118022fc45f08bd117822ec45d1409117222e045b88b6116a22d045988b2116222c045788ae115a22b045588aa1150229845288a41146228845088a0113e227844e889c else 0x2822246c48d09191230245c48b09151228244c48909111220243c487090d1218242c48509091210241c48309051208240c4810901120023fc47f08fd11f823ec47d08f911f023dc47b08f511e823cc47908f111e023bc47708ed11d823ac47508e911d0239c47308e511c8238c47108e111c0237c46f08dd) else (if page<38 then 0x12b625684ac895812ae25584aa895412a625484a88950129e25384a6894c129625284a48948128e25184a28944128625084a08940127e24f849e893c127624e849c8938126e24d849a8934126624c84988930125e24b8496892c125624a84948928124e24984928924124624884908920123e247848e891c else (if page<39 then 0x133626684cc8998132e26584ca8994132626484c88990131e26384c6898c131626284c48988130e26184c28984130626084c0898012fe25f84be897c12f625e84bc897812ee25d84ba897412e625c84b8897012de25b84b6896c12d625a84b4896812ce25984b2896412c625884b0896012be25784ae895c else 0x13b227604eb89d613aa27504e989d213a227404e789ce139a27304e589ca139227204e389c6138a50744e21434138627084e089c0137e26f84de89bc137626e84dc89b8136e26d84da89b4136626c84d889b0135e26b84d689ac135626a84d489a8134e26984d289a4134626884d089a0133e26784ce899c)))))) else (if page<60 then (if page<50 then (if page<45 then (if page<42 then (if page<41 then 0x1432286050b8a16142a28505098a12142228405078a0e141a28305058a0a141228205038a06140a28105018a02140228004ff89fe13fa27f04fd89fa13f227e04fb89f613ea27d04f989f213e227c04f789ee13da27b04f589ea13d227a04f389e613ca27904f189e213c227804ef89de13ba27704ed89da else 0x14b4296452c0a5714ac295452a0a5314a429445280a4f149c29345260a4b149429245240a47148c29145220a43148429045200a3f147c28f451e0a3b147428e451c0a37146c28d451a0a33146428c45180a2f145a28b05158a2a145228a05138a26144a28905118a221442288050f8a1e143a287050d8a1a) else (if page<43 then 0x15362a6854c8a98152e2a5854a8a9415262a485488a90151e2a385468a8c15162a285448a88150e2a185428a8415062a045400a7f14fc29f453e0a7b14f429e453c0a7714ec29d453a0a7314e429c45380a6f14dc29b45360a6b14d429a45340a6714cc29945320a6314c429845300a5f14bc297452e0a5b else (if page<44 then 0x15ba2b7056d8ada15b22b6056b8ad615aa2b505698ad215a22b405678ace159a2b305658aca15922b205638ac6158a2b105618ac215822b0055f8abe157a2af055d8aba15722ae055b8ab6156a2ad05598ab215622ac05578aae155a2aa85548aa8154e2a985528aa415462a885508aa0153e2a7854e8a9c else 0x163a2c7058d8b1a16322c6058b8b16162a2c505898b1216222c405878b0e161a2c305858b0a16122c205838b06160a2c105818b0216022c0057f8afe15fa2bf057d8afa15f22be057b8af615ea2bd05798af215e22bc05778aee15da2bb05758aea15d22ba05738ae615ca2b905718ae215c22b8056f8ade))) else (if page<47 then (if page<46 then 0x16ba2d705ad8b5a16b22d605ab8b5616aa2d505a98b5216a22d405a78b4e169a2d305a58b4a16922d205a38b46168a2d105a18b4216822d0059f8b3e167a2cf059d8b3a16722ce059b8b36166a2cd05998b3216622cc05978b2e165a2cb05958b2a16522ca05938b26164a2c905918b2216422c8058f8b1e else 0x173a2e705cd8b9a17322e605cb8b96172a2e505c98b9217222e405c78b8e171a2e305c58b8a17122e205c38b86170a2e105c18b8217022e005bf8b7e16fa2df05bd8b7a16f22de05bb8b7616ea2dd05b98b7216e22dc05b78b6e16da2db05b58b6a16d22da05b38b6616ca2d905b18b6216c22d805af8b5e) else (if page<48 then 0x17ba2f705ed8bda17b22f605eb8bd617aa2f505e98bd217a22f405e78bce179a2f305e58bca17922f205e38bc6178a2f105e18bc217822f005df8bbe177a2ef05dd8bba17722ee05db8bb6176a2ed05d98bb217622ec05d78bae175a2eb05d58baa17522ea05d38ba6174a2e905d18ba217422e805cf8b9e else (if page<49 then 0x183a307060d8c1a1832306060b8c16182a30506098c12182230406078c0e181a30306058c0a181230206038c06180a30106018c02180230005ff8bfe17fa2ff05fd8bfa17f22fe05fb8bf617ea2fd05f98bf217e22fc05f78bee17da2fb05f58bea17d22fa05f38be617ca2f905f18be217c22f805ef8bde else 0x18b6316862c8c5818ae315862a8c5418a631486288c50189e31386268c4c189631286248c48188e31186228c44188631086208c40187e30f861e8c3c187630e861c8c38186e30d861a8c34186650d8a060c32186230c06178c2e185a30b06158c2a185230a06138c26184a30906118c221842308060f8c1e)))) else (if page<55 then (if page<52 then (if page<51 then 0x1934326464c0c97192c325464a0c93192432446480c8f191c32346460c8b19143224a150c88190e32186428c84190632086408c8018fe31f863e8c7c18f631e863c8c7818ee31d863a8c7418e631c86388c7018de31b86368c6c18d631a86348c6818ce31986328c6418c631886308c6018be317862e8c5c else 0x19b6336866c8cd719ac335466a0cd319a433446680ccf199a33306658cca199233206638cc6198a33106618cc21982330065f8cbe197a32f065d8cba197232e065b8cb6196a32d06598cb1196032bc6570cad195832ac6550ca91950329c6530ca51948328c1450ca21942328064f8c9e193a327064d8642) else (if page<53 then 0x1a34346468c0d171a2c345468a0d131a2434446880d0f1a1c34346860d0b1a1434246840d071a0c34146820d031a0434046800cff19fc33f467e0cfb19f433e467c0cf719ec33d467a0cf319e433c4a0a8cf019de33b86768cec19d633a86748ce819ce33986728ce419c633886708ce019be337866e8cdc else (if page<54 then 0x1ab635686ac8d581aae35586aa8d541aa635486a88d501a9e35386a68d4c1a9635286a48d481a8e35186a28d441a8635086a08d401a7c34f469e0d3b1a7434e469c0d371a6c34d469a0d331a6434c46980d2f1a5c34b46960d2b1a5434a46940d271a4c34946920d231a4434846900d1f1a3c347468e0d1b else 0x1b3636686cc8d981b2e36586ca8d941b2636486c88d901b1e36386c68d8c1b1636286c48d881b0e36186c28d841b0636086c08d801afe35f86be8d7c1af635e86bc8d781aee35d86ba8d741ae635c86b88d701ade35b86b68d6c1ad635a86b48d681ace35986b28d641ac635886b08d601abe35786ae8d5c))) else (if page<57 then (if page<56 then 0x1bae37586ea8dd41ba637486e88dd01b9e37386e68dcc1b9637286e48dc81b8e37186e294191b88370c6e10dc11b8036fc6df0dbd1b7836ec6dd0db91b7036dc6db0db51b6836cc6d90db11b6036bc6d70dad1b5800cc6d58daa1b5236a0a038da71b4c36946d214161b4636886d08da01b3e36786ce8d9c else 0x1c2e385870a8e141c2638487088e101c1e38387068e0c1c1638287048e081c0e38187028e041c0638087008e001bfe37f86fe8dfc1bf637e86fc8df81bee37d86fa8df41be637c86f88df01bde37b86f68dec1bd637a86f48de81bce37986f28de41bc637886f08de01bbe37786ee8ddc1bb637686ec8dd8) else (if page<58 then 0x1cae395872a8e541ca639487288e501c9e39387268e4c1c9639287248e481c8e39187228e441c8639087208e401c7e38f871e8e3c1c7638e871c8e381c6e38d871a8e341c6638c87188e301c5e38b87168e2c1c5638a87148e281c4e38987128e241c4638887108e201c3e387870e8e1c1c36386870c8e18 else (if page<59 then 0x1d2e3a5874a8e941d263a487488e901d1e3a387468e8c1d163a287448e881d0e3a187428e841d063a087408e801cfe39f873e8e7c1cf639e873c8e781cee39d873a8e741ce639c87388e701cde39b87368e6c1cd639a87348e681cce39987328e641cc639887308e601cbe397872e8e5c1cb6396872c8e58 else 0x6f03b5876a8ed41da63b487688ed01d9e3b387668ecc1d963b287648ec81d8e3b187628ec41d863b087608ec01d7e3af875e8ebc1d763ae875c8eb81d6e3ad875a8eb41d663ac87588eb01d5e3ab87568eac1d563aa87548ea81d4e3a987528ea41d463a887508ea01d3e3a7874e8e9c1d363a6874c8e98))))) else (if page<70 then (if page<65 then (if page<62 then (if page<61 then 0x1e303c5c78b0f151e283c4c7890f111e203c3c7870f0d1e183c2c7850f091e103c1c7830f051e083c0c7810f011e003bfc77e8efc1df63be877c8ef81dee3bd877a8ef41de63bc87788ef01dde3bb87768eec1dd63ba87748ee81dcc3b947720ee31dc43b847700edf1dbc3b7476e0edb1db43b6476c0ed7 else 0x1eb03d5c7ab0f551ea83d4c7a90f511ea03d3c7a68f4c1e963d287a48f481e8e00ec7a28f441e863d087a08f401e7e3cf879e8f3c1e763ce879c8f381e6e3cd879a8f341e663cc87988f301e5e3cb87968f2c1e563ca87948f281e4e3c98a110f251e483c8c7910f211e403c7c78f0f1d1e383c6c78d0f19) else (if page<63 then 0x1f2c3e547ca0f931f243e447c80f8f011a3e387c6941c1f183e2c7c50f891f103e1c7c30f851f083e0c7c10f811f003dfc7bf0f7d1ef83dec7bd0f791ef03ddc7bb0f751ee83dcc7b90f711ee03dbc7b70f6d1ed83dac7b50f691ed03d9c7b30f651ec83d8c7b10f611ec03d7c7af0f5d1eb83d6c7ad0f59 else (if page<64 then 0x1fa83f4c7e90fd11fa03f3c7e70fcd1f983f2c7e50fc91f903f1c7e30fc51f883f0c7e10fc11f803efc7df0fbd1f783eec7dd0fb91f703edc7db0fb51f683ecc7d90fb11f603ebc7d70fad1f583eac7d50fa91f503e9c7d30fa51f483e8c7d10fa11f403e7c7cf0f9d02463e707cd8f9a1f3250b87cc0f97 else 0x2028404c80910112020403c807100d2018402c80510092010401c80310052008400c801100120003ffc7ff0ffd1ff83fec7fd0ff91ff03fdc7fb0ff51fe83fcc7f90ff11fe03fbc7f70fed1fd83fac7f50fe91fd03f9c7f30fe51fc83f8c7f10fe11fc03f7c7ef0fdd1fb83f6c7ed0fd91fb03f5c7eb0fd5))) else (if page<67 then (if page<66 then 0x20aa4150829905220a24140827904e209a4130825904a209241208239046208a411082190422082410081f903e207a40f081d903a207240e081b9036206a40d08199032206240c0817902e205a40b0815902a205240a08139026204a409081190222042408080f901e203a407080d10192030405c80b1015 else 0x212c425484a109321244244848108f211c4234846108b211442248441087210c4214842108321044204840107f20fc41f483e107b20f441e483c107720ec41d483a107320e441c4838106f20dc41b4835906a20d241a0833906620ca4190831906220c2418082f905e20ba417082d905a20b2416082b9056) else (if page<68 then 0x21ac435486a10d321a4434486810cf219c433486610cb2194432486410c7218c431486210c32184430486010bf217c42f485e10bb217442e485c10b7216c42d485a10b3216442c485810af215c42b485610ab215442a485410a7214c429485210a321444284850109f213c427484e109b2134426484c1097 else (if page<69 then 0x222c445488a111322244444888110f221c4434886110b221444248841107220c441488211032204440488010ff21fc43f487e10fb21f443e487c10f721ec43d487a10f321e443c487810ef21dc43b487610eb21d443a487410e721cc439487210e321c4438487010df21bc437486e10db21b4436486c10d7 else 0x22ac45548aa115322a445448a8114f229c45348a6114b229445248a41147228c45148a21143228445048a0113f227c44f489e113b227444e489c1137226c44d489a1133226444c4898112f225c44b4896112b225444a48941127224c4494892112322444484890111f223c447488e111b2234446488c1117)))) else (if page<75 then (if page<72 then (if page<71 then 0x232c46548ca1193232446448c8118f231c46348c6118b231446248c41187230c46148c21183230446048c0117f22fc45f48be117b22f445e48bc117722ec45d48ba117322e445c48b8116f22dc45b48b6116b22d445a48b4116722cc45948b2116322c445848b0115f22bc45748ae115b22b445648ac1157 else 0x23ac47548ea11d323a447448e811cf239c47348e611cb239447248e411c7238c47148e211c3238447048e011bf237c46f48de11bb237446e48dc11b7236c46d48da11b3236446c48d811af235c46b48d611ab235446a48d411a7234c46948d211a3234446848d0119f233c46748ce119b233446648cc1197) else (if page<73 then 0x242c485490a121324244844908120f241c4834906120b241448249041207240c481490212032404480490011ff23fc47f48fe11fb23f447e48fc11f723ec47d48fa11f323e447c48f811ef23dc47b48f611eb23d447a48f411e723cc47948f211e323c447848f011df23bc47748ee11db23b447648ec11d7 else (if page<74 then 0x24ac495492a125324a44944928124f249c4934926124b249449249241247248c4914922124324844904920123f247c48f491e123b247448e491c1237246c48d491a1233246448c4918122f245c48b4916122b245448a49141227244c4894912122324444884910121f243c487490e121b2434486490c1217 else 0x252c4a5494a129325244a44948128f251c4a34946128b25144a249441287250c4a14942128325044a04940127f24fc49f493e127b24f449e493c127724ec49d493a127324e449c4938126f24dc49b4936126b24d449a4934126724cc4994932126324c44984930125f24bc497492e125b24b4496492c1257))) else (if page<78 then (if page<76 then 0x25ac4b5496a12d325a44b4496812cf259c4b3496612cb25944b2496412c7258c4b1496212c325844b0496012bf257c4af495e12bb25744ae495c12b7256c4ad495a12b325644ac495812af255c4ab495612ab25544aa495412a7254c4a9495212a325444a84950129f253c4a7494e129b25344a6494c1297 else (if page<77 then 0x262c4c5498a131326244c44988130f261c4c34986130b26144c249841307260c4c14982130326044c0498012ff25fc4bf497e12fb25f44be497c12f725ec4bd497a12f325e44bc497812ef25dc4bb497612eb25d44ba497412e725cc4b9497212e325c44b8497012df25bc4b7496e12db25b44b6496c12d7 else 0x26ac4d549aa135326a44d449a8134f269c4d349a6134b26944d249a41347268c4d149a2134326844d049a0133f267c4cf499e133b26744ce499c1337266c4cd499a133326644cc4998132f265c4cb4996132b26544ca49941327264c4c94992132326444c84990131f263c4c7498e131b26344c6498c1317)) else (if page<79 then 0x272c4e549ca139327244e449c8138f271c4e349c6138b27144e249c41387270c4e149c2138327044e049c0137f26fc4df49be137b26f44de49bc137726ec4dd49ba137326e44dc49b8136f26dc4db49b6136b26d44da49b4136726cc4d949b2136326c44d849b0135f26bc4d749ae135b26b44d649ac1357 else (if page<80 then 0x27ac4f549ea13d327a44f449e813cf279c4f349e613cb27944f249e413c7278c4f149e213c327844f049e013bf277c4ef49de13bb27744ee49dc13b7276c4ed49da13b327644ec49d813af275c4eb49d613ab27544ea49d413a7274c4e949d213a327444e849d0139f273c4e749ce139b27344e649cc1397 else 0x280c5014a02140328045004a0013ff27fc4ff49fe13fb27f44fe49fc13f727ec4fd49fa13f327e44fc49f813ef27dc4fb49f613eb27d44fa49f413e727cc4f949f213e327c44f849f013df27bc4f749ee13db27b44f649ec13d7))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 48, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<5168) : wantedMask i=outRhs i := by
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
        · by_cases hh78 : i<4992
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<5127, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.u25Bank15327) j)) : ∀ i<5168, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  exact U25CarryPilot.exactCore
