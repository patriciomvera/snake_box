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
    let pair : Nat × Nat := if page<81 then (if page<40 then (if page<20 then (if page<10 then (if page<5 then (if page<2 then (if page<1 then (0x1af143c031e0502318a018040200404318a0180411f1818060230dd59304f0908030d02160a02070802022a0a09030909032eab028b30027e4f0908100904019d0c40030d05041409031d040315070204872f8503d6203c11060201e01807030e05022ed802b237493b3409010b0c0a02161c1c05050e0407070a0a0230e002cb20510f072907033782082913040332dc01c0160a10010e070301af220711020110070403c520020518031d070c05031b02a201d920010f040b080332dc01cf0220040a060301c4110c0c030d0c0309090203cd0818080808040808025b33a10401a4040c030306090236ee0435032105032f8d02b449082f2908101409032ed802a148496f09010211090302bd33d2205b39050401af260a0c1a05042d33cf01800e140d2507053793010603d5010603d1010603cd010603c9010603c5010603c0201008040333fa0c250702080c04010603050c0403120b050b0305040309010205020031be018602010183010101e0100807040201f008040341050104b43284380c0228060103ad010503a9010503a038040321050131cc201805057a0414080103c5010503b038040311050101952b3906180d060101c020100f040201c0201c030905011001d70a0e10080706080101c020100807050601338c04852010080604070132c201020185010236e33c0b091e050233dc0201800a040234c4018056030308010331e801800604040201c02018070302040700,538) else (0x2a72801980f040602a728019f083005230703318a01e11806040301e535b1020533b10280240304338d03d8380319010408080271018007071206060201872d02a52d32a8045c350803378a042510030c060101a9107061020d0f090335100b0203d931d2023b4f02181703070605040906090b110136ef01083801a80208349910102510080729080401c020100304019f2127090f050333c4360c251d050608042511070504030c09030425040c030309070133e5040801c80402380102202002021801023001031010020208010233d21c030c0d1c018f070333e5091728030185060333e50642030e7706033c01031c01030c0408030103db2fb103a310542018070203bc08111404070d070234af01f807033d045108080204b5328a431d14040f070332dc507f071a050630fa01b60804360705040106080b03260a09081505040c080703120305070801060101061ad20202061ad102023c01022ed903b308670403202002021c0102300103101002020c0102380103180103080802020404020132d2018060070c0548070201cf140d0305018732ff01e0030701a708020e020806042d33d901e003071b028301ce121001070741090232860408340417390702432eac02b37a0640203008023192740c2f181928070236d7032404282503050800,486)) else (if page<3 then (0x328a5d030117010207080201db100e01020304070201c00f111f0311060101b11ac6020201b31ac50202328804018303022fc401e718060b0f263b4b09024001023001020801020410020133cd0411076e08100202420a0201852f34bd0265020c35010301230c0236da0107038c180206039b142904061e060201b35d33d5020a0204260c022c01021d1f030205061d1402019c0b08042a05075b33ae1b027c0f10230204010902180e020f0385070f121c04010509150b0204b531eb1f241c1c04011709036e2f853f038b152b020813040c0b0230b503953302030520030f09010e0101328a0e1808060c17110705040e0c02018e320f121707070d08012f30871b028301804e121001460a0201a708020707020f070301e0100b030401e001100a0438060233d43003040c1406032d01f92fd601b0301c0606780b0a030199070f0918083007022f8502b301804020050332b102b121780e0802100f11270b0231b8372020690126070236e605300f1c050201c027020431c61b213807180818080302ea6018072612060302a301af1237040401c130070718050201f00807030401f009060315050201c30419100403600197080c04320f070333b62f09172803462007090f0b02318a7b085d0118060332dc01af180f0a110603318a0180600117010e070232d05c643e0d050233af01fc0d375b20060401c01b24030337241b0a0e0c0603348601893a031a1c03070332d001db100305338c601f030617030d12090401e101061c0e1b01020c060204b52ebc1c03a90188050302eb308503bf67040435aa08385030050401c01728030332c202e901bd0226080c050800,609) else (if page<4 then (0x4330df7a064021060331850185241802021c0401170a0230a102bb01802f04052f853f02fc26091819100802318a018040200f0503600e080903060807120e091b0c01318a0180370a1f18011a080133d16116380402318a0180410e0824060236da250335040301bb14111c040332a55940241b0918030802029033c81e382a0c1123020103180c0432e14e01fc0242018103011701020b0202a101ed0f0d020118070103953804061203031508010189018734c8020606171108033001cf12120c30060201e0130c032d0502160a08781f050332d37128072105043384502047091728070232d45806620f0f21070201f92f8503ea0921050301e302a42f8502d80192200a1e080233ac303817141406022f8502b301b7092f05032d33fb01b73018050333ac095d1903020211080302eb33ab0a43330a050908032d33fb01b345040433f93006087801073a080401c137020407091711040436a05f210707050332c401e70a08040401f1070106040371412317040401c12614041005025729040f05030d070232d5504f1f01390603019f3029030302d001072d02a5318a01cf0821060301c0012017040336de24190a12050302ff30f931019738050432f004b7020504a80f070904030a430a290a0702050306070b02019901020b3601030109020d0b0301c02117030404b532ae380505120106080201b55b01f72f8502eb018a39070304872f8503ea0c38050336fb0417030436f60c14030402d2318a2501aa0824060301e535910917040520401f07020b0c0a1a09032d3488713e2e020208070c04140c012f9002f8041f14240f1a1309010601900a060107010612210a02318a01801f2216220911050900,625) else (0x3796020f0705040502050c0a0230b630024e304f050408100212040d0202ea6c0a4102030407050a0202060d00018701e132f6106c0c0b61080101b3018733bd145324500701018933a31812025a180408490a0136de080c030336da150318040236e3130903084806012d2d2e2d3284141101f807030c1217780e0236da0c0c030336e30305071c4406011b02834e01890910030c080301e0100807040301d709100b04034107011010020218010308040c04090503080802021c01030c0103040440030136e308040321050203a41804031105021b02834e018909100f03023f0a0132b20608380801020c080231b87710390f083c070132d458062208381e35080131ef4041250333060136da0c090324090603038c0c090329050436f210020510038c1c09031904062d090101f730cf01801031372b070132f003e707181805032d5b2d32d357204039080433e701f00f0a373c0f0d0f090301e30d080720050232f003a641071424060301b728020414040b0d0818060201c11e020401ef010801bd2001b608120807120e0902338d03ca0f0a0e29072408012d33f901df120e050301af1138030430fc0190084f11050430fc01900858040501c03008070321060101b11ab6020201b31ab502024001022d33a901f807213306022d33d901f00807240602200102080102042002010c038408020b02151e13090236da28020636fa081904060e1f07013191792618110504318a0180400f082106022d01f931866f1c042c251c1b050b00,558)))) else (if page<7 then (if page<6 then (0x1e10e0907050d06010c0101082f018029081106070331e6094e3222220408080201e1170705030a0601380102180102300103101002020801023e01031e01030e0208030104010130fa105720600a0e100f030a013e0102202002021e0102300103101002020e010238010318010308080202060202012f33fb42027c30080721090236d1010703930107038b01070387010702ff40201008060107080002eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f008060141050101c0300807040230030606040201c0300e030301c038020401f008060121050131f5150f111509016918090132ac2a56402a15090810090a0201bb25020401c0201807040201c0201e030301c038020401e018060111050102d75028060105040612100a011001d0100e010504060a090101c020100f040201c0201e030301c030020401e0100e01090501042c040802051d070201b45b01f72fcb01a5621e421e281a0d050c0a0c100202b1396c0a410203100a040a0101c02010080703060700,417) else (0x32ea019e571209010d60190e0a0202d030e61f101001a110030c090234bb01bc241c0309141f09083001040a090f0101e019040205050707010a29060906051607022ed802ad018549110618010506060b0201c02010030401c00f18090f0306070130e60180402010050333f801904f03073588321d030735884b041907050414080235884f051b0504011308023487320208348f2a0631070185060433f701c31d251008060201b828100f3a08670704019f28082104042d31fd018e11411e010925410a0501c020020501c11f10030432ac3050018404090f0f0803080e0a0711050401cf1210030401c10629010e05030a764019120f050a05090201c0201f030401c030020501e010020534f844231d040f0302040901318a0180053b200117160802018e322117070504018e3220180106070802080a0010100202180802021e01030e0103060240030136ef1008071108060332c56801fe060c01860130050207220c0120010230100202380103080802023e01030e0103060220030101c0380705090a1807015b33e76001271d03010e090102160d0102b201c30c111f050201807807050905032d33ed0e01ea070502071009021001e10707090706020601da030319020412080130010220200202100102380103180802023e01031e010306021003015d33af3801800611111807030f0b0101c0201807050d070700,513)) else (if page<8 then (0x1af300811040401c001060f03020430050534a83501aa11040535b804140106050606180703020c0806042e34fd061e5a180e051e0707050c0235ad7e190920060f0203090201c0300f030401c038020501f0080703021c0601318a0180370c14210602318a7b083d2018060235ab021c29371807060b1401040e0d04192603020c050502eb33b5373f0a050632db01913f030707070504180a01318a01800d3339050234880180570a18050231d501bb01af072c090d070504223d0a0d02348801804f200901170701348701d503110705070702328a183f0a07110603318a0180600117010215080132f004aa0d070907060232d401853b38040402b301c02018040431a702b301cf2009010611080101c0201807040301d72404030e050101c11e1907140d060131b80180370c1d2406022f339177330214300f0a1f1f120e150e02318a01804020180c06022ed802b201803828190603318a0180570a180b06022f33a5353248050331b841401046050401b718082804031e625f19070519070310570a4f270a0e070536960a3e0f11181008050b0a0334a9780a021c172107042d33af01bb25040501c02018030436d608490705050543380510030407070301b70a3803044601ed01a61129050502b301c0020602cf040806105a1006020e022019060e0301d907190402050348018020091803030105090201b2101707110c020203090201c0201f030401c038020501e0180703020c0601018a45181e051306060b02d2433802021103040705020a0d0101e001180605050301d7190f03023306022d31d301b81f09100f3a08670a036001970809073206046001900f091f1a0f0f09080a00,618) else (if page<9 then (0x20100202380103180810030140010308020e03014004020202020c030101cb2fa1018801b608320107019707090b01420103083802022020020204a201032018020230010310100202018d333f03033001031008080301400103200103211ab20204231ab11e02060501400103200402020202040301308a01e0180d6a05034a201f03022e30ce019005035116031c090231e8473003036a100f03022f30bd018801b608330707019009046110070804024a3802037a08070109050061480c0305073507420f0f410c0101e0100807033e060101e010020501e10f0807040301e010090605050201e0100f030401e018020501f0080703023c060132d32603486739060102e931c3113f7828060101e1170106051b060201af1435030335ed571a111028060302a301c0012f08050301952b310707050202339f38018a2e0b0421080101c0300807031e0601329702a80402019720060201b1102f03040503191709050435ad7e12070920060535ad7e1909150b060f080301af12300e04030e724f29070509070301c027020501c126020533df01dd0206348301b90206348f01ad020601a70806231107051c080900,432) else (0x60010140010130010124010136b84423030122010133c601801d030110010101fc030909040108010101c020100f060501040101020b0200032119040f24060103af010503aa010503a7010503a20105039f0105039b0105300c0222203006040385012120040c0222080136a0241a142e05043e5722281205040e2807050c2c04252b01290707071f0f0104b5328a052209100f111809022f01cb318a1f1808465c0803318a4f36020831210703318a0180053218120603318a0180053b0f110117160901318a0180053b0f2a15070131a237400e1a184314080101952b01370710060232f003d463030536c42b380709070f0701318a0180053b0f11180c0a0901018e32210e090106070335af72290917240407080901318a0180053b380c03070801318a770e5c0e0a0f060a0900339a0711032d1015018a0801018001011010020218010308084003012001035919fa02045b19f91e030308023e030120043c030134ef71370301048220020238082003011e1ab802031e1ab7020340010308021e03010804020202021c0301328302f80f05037506021030020232e0029b05015f2706022020020204a21010090400,434))))) else (if page<15 then (if page<12 then (if page<11 then (0x1c020100c0305014001032001031002020d0400328302b60620100c01990701018060100c03033e07012d32cf0180610f18060233d1611b0c0402027e6010020d0603018060100c03050301fe01eb060c020906022d32cf7b083825220703018060100f04040180601c030502b301f0020601807002065101801f030601e0100c03030638070130e3039d2b070a020a0702038c0c41030436eb010603ad010603a8010603a5010603a00106039d01060398300c030918060133af02a0071504403b090803090b03358f082336070504140801348401bb0b15210311070101c0201c03030e060102a42fb102d330204c07310b0d0a01328302a7080709120204101018340c0c329b02b9164e040e34a8080c18163618020c020107070b100105040e0a1401328302bc18240d072b22141c0a02048931e1045c410c06025b651b101405032d358d5b045c0505019f1c41030401c11a21030401c0201c03040301e11b020532d07477110102060302fb5e021a020109070201c0201f030401fc0303060402048731e304253741080408090101cf1c02181c050501eb021804140403070402ae01aa1c0218021a02010902060c0135ba110c08180513070202ae01817e03043a03d4020802b101dd021a0201090305090101c020100f040301e00709070803020c080034e10101019d33c602017132c30c01a3040133b40c0201a1040102a531b70202038b0187020101800b0200,531) else (0x1010020230010332ac01c03f0a07110603100103020e020f0400018060100e01053c070130b71b01fd542c5d0310180902018060100e010906020180600d120404018060100f04040180601e0305018070020601e0100e01050438070136e9010603ab010603a6010603a30106039e01060397300e010918060160673701111027070460673701111f18070435ad4737120d23060501c7081107170111070101c0201e01050c060131b2018040201e0a060201c0201e010905022f864503c7041a010306080201c03e020501e01e01050408060101c00f14100c050230b801c020100906030e0800328302bc3c0198040101800101700103101002027c01031c01030c044003010180010320023e0301200838030133b1040c04080601290f0a5a0b024001021001020420020102a432a302020818020132b6019f41100f0a6a070210300202201010030132880a02065d0c06070240010320010304020e0301400802020206080301338401bb3c05018f0502043c020220200202201c020230010310100202300103100c040d0400,399)) else (if page<13 then (0x1e01f020501f00f03020438060134c4500a26262a060102d431b870070e332f21080131907f20211f200a0720090101c0300f03021c060130e901d501b70709290609080301e331c2018d482f1030194e021806020708191001019e2f85038a10018905023381107613040201c0300f0303020a02290a0906023381100183030401c03f020501f00f030204180601328f200183030230a20390030710041559060a0e0b0131e1010431c320200185040231f9200183030301c0201f03020c060134d81c46190d18040506090a012eef02ea40090180050232810e7b030202a52dfe03a22071050230a302f32f090c0e6e070201c0201f0306050201c0201f05040301c03f020501e01f02051a06190302040807012f31b7027e040231802017097106021008000180010160200202700103101002027e01031e01030e024003010180010320010310043c0301018001032001031001030208020204043803014001021001020220020108180201103002022020020208180202201010030140010320010302040c0301200802020404080301202002022d31fd019f411e0109670803201e020f0400,425) else (if page<14 then (0x1b01db767a0f05043b080240010310041c03012f8502b36120105e060230861b02d8018230180602028a60601f26120602348d01033392027b0303400103100103019d3397020408783e09080502328301f56707150f2f37070902020602020404020233f801ee0307040318070136f018110e0109150701348701d00811070513070132ef400202103002022f85048a020330b801c03f0355050320200202200103101010030133c42807122603020517090230b61801a83f0a0806090f090132e002cd02027a07180939090232dc7d32180f0a06030180403f0a071106020180403f1210050240010320020e030103db2f8502af5b045c44070201c00f3003061b06020180403f090b1006024001032004020232ce020189371e07061101020c0b012f8602ac7d043c1236070201e00718032d050232ac0180403f0502210702018d33170a1e05022f8504aa02034001032008020232d401853b390403020602020e571b172a1a06030401030201914d030a12020408090131d601b201b738040507332c0208110c0301bd12111e010905070130a1426101e709311e041c350a02018d33201807050307017032d63737091f0111080031e6018002012f851a02c739081f7a07012ed2181b516a018f202011280a022f8501bb01af141d100603318a1c03110c03090418780a012eea1b01bb0196193128017709012eea0198340a01960c0d110303100a2927140f0201e0100f03023c100700,538) else (0x32e3010101800101600101480101440101420101200101080101040101021302000391010603860d11020b050203a6010503a30105039e0105039b0105039701050393010518040242201804024209010612060103020c3608010b040c0411330601039803041f0405039807051a02041d0702067e7b06110703041c0403250c01011a020b1a1b0d070133af01fc024232113b0201030105090901020b110132d4516e0304038c071801400502039318011030050233ae21060c0264180e231e07120c0034843b040201ca0501018001011b02d10189200402101040030120010310023e03012001031004020202023c03015b01f730f00180600102250f09021b03d12903032001031008020202060202040438030132f91b3708213037070101ff060a20040232c51b02ce7c10201030080133c401032e338006127705023392023b400402202002023392026b0303339867020333b54a02033010020233b2126e030332914f37030334ab0104019d339007092005013283028c30201c651007024330b70180403f0a071f080140010310021e110400,407)))) else (if page<17 then (if page<16 then (0x10010103e01637090401380802014001030402060301308601e01c157205023c0102380802020404020140020203014201b607122907210115090001872d0187019e2d5b2fce01af490722730c0103871c09030436e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007011206050711032d0701018830b0018037090f080924090136e437020432fc7d0334040407061b1c0414060203953802020212060201872d34e248030203300f090336e3010603a5010603a00106039c0106039901060395010603903802050703021c040607050307121c04060e090236960a3e050c270a0e0803070801101d0a09070302eb308503f30c2711070510090132ac245c5f081a070107100a024c3303020202020608040c3303020406020c040c0a012ed802b201803f102a0602318a018708022f21180b0801038c0441060e07060236fc1d03091203060233af01fc020a14247e031b0102090c0136e339031409070601601f0302041724070301c01b21030401c0201c03030606012d31c2018d6001980708074a090301e32d34c70711480603019f222017070502402817050518060301c021020535ab473707071a1a07170106050c01318a0180370a1f180a070201be1d021c010207070201c0201803040707080210170a17070302140c00368f010135e1130200,506) else (0x8100202040c1003012f8501eb01e01f0908032d090901200103081808030130a102d82a281009600c05090140010320010302040403012d31aa02d423180601500803201e02023808020201c03e01050c0187060338010318010302060217040036e1010603a20106039f0106039a01060397010603920106038f1806011130060131d52e018d018f091806040e02100a060105020d110731d52e029c09180402040e02100a06010502010c030630180228180136a136072101190707020180350b350406210701329b02cf520d190606070235901b7e070708120705019907120f1a0706034001883601051c1e060418600b05018040380601051c070132f11b03d21230070713080132b6018078030312060201804137030401a907030e2a0706030180403806040401c03b0301110502018040380704040180403e0305018078020601c0380601050c10070104b23287431d020a04020c0a0a0101a320020532e102c901881e040501c1021d1e040361241d02011b060336fc010801be0108241d020109120109080101c0201e010504060134c612640a230e10070260019807120f38060332d42501b22107050201c020180304031607000180010131b81a1603071007080a720a016001010801020440020128010124010135ad7e0711312206011e150200,488)) else (if page<18 then (0x18040350a0513060232d401851a18380a0602081801c00303400103200202025a30b05c0c100f3920011701060c010a08781f23050201b334c41f201b261f071c050a012f34b4320520041b070240010320040202029034b432230303060909030a0201c0211802040501328402bb19070a0b070501020c5011140319100030a201a21001c0012e01910701338801b71811180301850701328a010231e101022d31df02022eef02f04303022eef03902303022eac03ad0204018005012ed702f4407f04012f8501b301c01709220579080133a5200e127105012ed701b3019f22371806022f8501b301c01709220e700801308a01c020180316060231b0180202021c18030c0a6f0b0101e0180703023c060101e0180711040201e01f020501f80703020c3006012ffa1001c0171803100f4609022eea01ce7c442030012c1a290a012f85028b43250b370c02083f030608180e0130a303a3170861050203903807030e1006012f8503b4790604013288010431db047c030201c0201f0302040601329f035d20040231d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f0600201200102080102024002011030020104a82802012d32cf01f8071110202108014040020278010338082003010180010340010308041c030104c0010201c038070190040201800103401010170400,504) else (if page<19 then (0x2d34ce020334817a2003022d34e6020334810192020334997a02032f34b43203031808020235b2050199030334c6126e03035d33e7671f0403358f3207030334b113370346060140080120010308023e030101ff030e13040220010308043c03010233cf019e0105050233cf060e0401860103023b090101f8010612040301f807030f1e0502359901032d34ee02032f34b43a03032001030801035b34ef02045b34ed020434c206018001100502020e0202040c3003010a0851271f28060132f9033047201b25070132ac01b0103f03020221080133ae06126f040203b252410302400102082002012d01b733c60f0c02234820180302050d0234e01308640502030702021e020134a21709200180101807013298710b052057060201c31c20030e1706015001a807120f0f20070201872d31bc03a64838180702100102328302b642040b550b0d080201952c28120410060133ac019f020232ef01032f8503ea400302083802022f85048a02032eef03bb4f030320200202201808030134a9024020060921070331b85a020c101533170804318a018d330f080a060301f631b2018d020826230717090202be2e32cb437a160707016001980703152a060332d4254a680a1806190800,458) else (0x40010201fc03091821050240010331f81a2503050a2c20080204010202200201081802014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02040301018040201c030501403e020220200202600103201e02023c01031c0402027c01033c01031c020203012d01ca31dc610403018040201e0402018931bc206f1005025a31cb040d610e040c08024331dc020431df407d03030180403c0303018060020401c0201c02011b060004b1010101c0201c03040201c0201e030301c03c020401e01c02010181050136dd0106039e0106039b010603920106038f0106038b1c02011130060136dd0106039f0106039a01060396010603920106038f0106038b3c02052f35830672031c061d020109180c012cd6067a06040101c007160a170105070102831e1e031b0306025b33a920021c641f1f07170102031a0e00018001012f2f2d33e10264070807510a012d32cf01f80711014e070101fb0411074805012e2d33e701870402028e2f32f5306f050230f501ff061337232d070234f92040190400,396)))))) else (if page<30 then (if page<25 then (if page<22 then (if page<21 then (0x10100201202004030133b301f807030e0829371f033e0b022f02a5328a05161c2918080201b501b633d4053209200117030a0104ac010201c03f146804026003031903061a031c0902038d02420418050236d7251d0e040301c03f0306081106024001032002021d04003286010231dd01022d31db0180030131a21827031503060105040203750d0130861001a12f1c060604740901308601e01c06010d0602308601e01c030531a24206081006060870090131a23f0306081001050402040a6a0d0101e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060101f731b70180240401319c1b0180061e050131b60401830303039d0106039801060394010603900106038d010603883c03030e10060131b7186806120c06011a0109090c0506012f8504ad0202328f01044331b6200183040231f920087b040231d2021c220205170d75090231d9401003033299080873040231d03f0505071a060a6809022eac03e0020302f0704d021c050003af0102202002023c01031c0402023e01031e010302020180030120010201fe010908130502040102024002010180601f06030835070110300201338f6007050c0c0402060c290b0101f731b724015b25060101fc0309191f211b0700,473) else (0x1ff0608221805024001030208020234e8437e0f040635ab027c040b0a0623080335ad01840c171907060201ff0216062604060236d70102162b01030118090101091b1d020109130801018934a4021c4d2e2a0a12090101c31c200a0711060140010302100202080810030131d902cc146a07211a150a0901202002030101895b33c97e07211c0104170a02019d3191018040480810011f090032b20102328701021732850180030130b201c01d0a1706047808012fb3029f1e2207170d75080130b201bd0624210870070130b201bd0624170613070230b201c3242604032f861902b1490710040b080330b201c31d28050a06022f8601a101f20710040b0901690a012f02bb432eac02eb018006022f02bb2eef02eb255b42070101e01e01050438060101e01f020501fe0105040830060102e9019e2ee903bf070e322320090101c03e01050418060101c03e01050c050201c03f020501fe01050408101e0700328302bc3c018804010180010133af01fc0d375b05032d33ad01fc0c0344060433af01fc0c0f384c06031c0440030120010304023e03015b34e6040739050134af01ff12160402200103040838030120010304100202020e020208083003014001020420020136d703221d031e060135bb0704282a1a3b070802018633ac28083820011a080135af135658040335ab040b03073011132e04260a140d0101c01f20030608060206050c07200a07131d0900,531)) else (if page<23 then (0x32ac018047083505032f02a532860405161c2508030180403f0302041807015801f82f850285720e0a06012f170a0c02018040013e04040180411e200505060202bf338b21101109050917350a0433b301ff2121361030050401170b011c01806309031005041c09031c0180630c100903190b090235f7630c10061d02010a0902019d2f3286040503173b0706110b0130e701a52024291320401f09080f110d020180403f030401c7041c18030e060235aa01072d34e93f081801a0060430a1028b01c03f0404018040033c0905032d34e93f08380180060535b03b450a30050534b07d0207359815019b030601c31c20030605030180403f05040401807f020601c03f0302040503028a6060450308060232ac0180403f0a050335aa08380180040501c10e30050404100452130e340205080332e15201ff050c313942040107100c010180403f0504090f0701019d319101804044040c0c080130851c02d85b5718060201c10e3005050e060235ad7c071226030707070902028b01c03f030f0609070132ac0180403f0908090708011801b70a062003150306200a000180010132810808720401029033c8140a384706031e0240030120010302043c030101f8318a5030053b390701200103020838030120010302100202040c0202080830030135ad01930a20220501318a02880206010f5507033e0220030132e102cc01850e2d05022d31ab727e0f090731012f01090f290e0234e8437e0a080d060332e102c901880e0a231f070135f7661f1a0605020204020235b2024037031c23031c1f0a00,581) else (if page<24 then (0x31e40718050c2d06022f8501b301d70a1a16264008010180010320023e0301018001032001032f8501cd01ff140a04060202023c030101800103200802020206020204043803010180010320100202020e0202040c0202080830030132860104329c0204570402404002022f8503ea02032eef03b337030332880c2f03033280180817080a26070320202003010180010340021e0301018001034004020202021c03010180010340081803010180010340100202020e0202040c0202080810030130b858681709270a2620110f210c0002860180600f10063b070101b5328d01800f401107203909015b32e75f210f52022508022d31ab0190600f0306083030031c090d0232e8750b3010030c0a071f03060c025f30700504030180601f030204380701018732f304180a08027c08020180601f03020c060203db30b201a01e221e060c0e1f090b030180601f030605030180601f05040401807f020601e01f030204083007012d32e90180601f030e07032d01f92fd6026a740c061633111f0c05070f020180601f0a080606020180601f0c080429070135901d019b030204080f21090133e701f00f0908303001091503061a1e0e0131aa0e4e0405181a05031d0a0235ec10102638051c070131b2018d020826061d03080235f760031c060b12070401b55b33e7600324100b02011b0b0132ac01c708300302021a200900,512) else (0x41acf0202400102100102300802020208020143329235018d04023b1a9602043d1a95043c040230100202300e02023808020238010308060202019d329b7c0e0302270700432ce70180030136e1050a180623060136e1010603a20106039e0106039b010603970106038f0806012120060133c4070e5408110601018040380601050c07012f048530a03835542f070401c0032d0807032607000180010150010135af7c1546040108010204400201202002011801011401010e0101400102380102040802013c0102380802020404020140020225040037040c04080703020c640a0136de0d07030403941503180425060101892d32d901f0080741010a0c0b220c0235ba044045040434e04d0190030536e3010603a4010603a00106039d0106039901060395010603900804032120060136d703110403101918080136fe041904060e0601028f2d328b01e0100f030617350c03090d0102cd3e0503300a0e070234a908067211050501c00130070705060101c0300807030224070034fb018402010180210200,392)))) else (if page<27 then (if page<26 then (0x33c61d63030131c401c32d030531ab01cf2911040532ec030c0c092004080a1e600b0131c401b70c240a30060231c401f1070c1c050330d002c42107170504339421070c04071107033288380401050203190c015f0b0132ff1046030233c60103339801030390133d03021d2043030102d3329010043d050302d33290102021093f070101f0080703040602060103023c07015a33a026182f1029070101f0080721040201f00f020501f80703021c20060132ec3f05050710010302134c130c0133ab070977040231e6436e0302328302dc07031206174e080233c6160c4c040234c43822262612060132cf301001830402339701046f32aa20590605014531fa0204328d01052f31e030100185050231e643020332d201042f32a5047c04022f3290102065050230d601f0080406021c5c08023291186814040232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f0302042807000180010103f05002013c1a9802023c1a970202100102080102024002012020020140400202780103380810030104b401020180010340010308040c0301041ad008270400,433) else (0x34af0206066407070206120a0234b96a070708040e2f080135e3010302be32f4020431d9018f020334a8080187030310010308200202021e0202041c2003012d33a901f807051c171808014001020810020133cb04080664061018200f0a012d33a901f80721050301f807120f21050231ba1b2a270a01f0081c0209051c04074d0f0401f80106210f050334a8080b0184090b0412080234a8080b018d0807050d080234a5146a07070c25070334a5146a0721050434b96a07070812170a0802020e020101803d122907050907015b32b101f015018205030838020233fd010333eb4002033010020233fb37020334ab0104019d3390020433de4f07090402300808030104b52ebb03cb04056306025b31bc020d0230e001ef083018380671130520110d0201852f34bd022d370742080336d70106038d01065001a8071230050336a03707142e05035001af1206200a070708014330e570503807051b1424120b0201af14240a080502400103100206030140010310040429040033c4010232d40102019d01032d32a9020232930102338343020201b430a302f5022c05027132a3020433b40c02040180050133bb010332cf40020332ff1020030231ac01c03f03021c0f690801339001c00f210f0366280800,468)) else (if page<28 then (0x40838030101f0030c03061823070110010304200202081820030131fb018013030101891ac60202018b1ac50202400102300102041002010e01012f976e01b60a460a660a0909012c1ad802052c1ad70e023e05023c0102301002022c1ad802052c1ad73e020e05020c0402015b01b531c43801800a2e080a0224030f3e0e0201f0030c031f0619030801022d02002fb30390018f030133ab040f0182040132d001022d32a5020245328f01800301030c0c0920020a0222025e0b0101f00c030938050101f00c0321040201f00f020401fc030918200501019d32900401830e050134ab0104019d339002080b050133842b0d07165d0a07013592051a40050501349001020187338d02027131e601bd03027131e030100183050201cb2ed803ad700402338f0818630402318001c03f0505170f5112090234b20103019d339702033381010332910180060c04023285018008022c0500018001015b34b37703032f34bd026b10050234dd018202032f34bd027304030808020233d70671030401b63383224f0f0140070110010308023e03010233d70a027a01033d080110010308043c03015b32d101f80712060731290900,435) else (if page<29 then (0x33b301866a0906031e070201f00f03021c05020192020b0109050301f00f020501f106080306050301f00f05030401ff0302041820060101f00f0622040201872d5b2d30d14c061801e710080920182f11171912011b01db762b4f0f030621170a0101811e213f040201ff060a030401ff05040718081107012f86028a019f08191f29070230e201a404183f0504018041023c0404048931e1045c20030607021c028a01c12e1305040180403f03020408070132e15201ff212136103a08022d33ab0801f10608210f0a07300b00018001010e024003013c0101100103020838030110010302200202081820030101f00c03211d05013001023e021003010c010140010302080803013e0102301002020e022f03003390010232d301024332d102024332cf0180030132bf0e28200a18060232d83107070907050d59090101f00e010938050101f00e0121040201f00f020401fe01091820050134ab040f030132be02081c610c0601338a010432c901044532c7087804023397022051040201c03e010504082e070033d401010180010131bc3e02246e050132b05e02012e33d301840602066a030308450b010c044003013e010132c21402021008382d0400,448) else (0x3da010303d6010303d3010303cf010303cb040333040003ad041d03040236d703041e0405038c030919040536da1e04030536d822021d0201090701452d99067a060501595b33c64048090f081d010405320d00018001012fa002ba3505050e096f080133b51a40030110023e03011004020202023c0301100802020206020204043803015b01b530a402c91b0203270c023320280d0102d231da0c290505174827090110200202021e0202041c0202081820030101ea01807f0603081f07012fa002ba0c29030205170e510a0203802fda01c71709200a0f1011460b02404002023392023b030333983702031030020231f201d429020c0c24070234ac0c2905051748070335aa1030030534a2172948211710070101800103400103018701e332bb0e161a020e080134b96b06030507012b0d0901018001034004020202020c03012f33a70196026502030902330a0201b532ee020406020c64080631050b0d01012e2d2d34a02020501917060a0c0135b208061032301e20080233c467020301f831ce184f040333fb0104019d32e0020433c637300709050101800103400808030134a2170920483806032d34a0170920070c02340e290a0c0202eb33cb08065507063108003299170d6304012d2e31d902d10e340e2851090101f00f0302043806015b01872f31f5080187043c29071206310d015b33b301866a0708031e20300a00,517))))) else (if page<35 then (if page<32 then (if page<31 then (0x4332c70202019d32970401800401019d329b077904017132c30408780501338a010433b404080276050101b430bd02ca3b030271070101c0380601050c70070132f91b1e0a071063070101c0380601051c060231b601c3390212050301c0380711040301c03e020601f80601050c050302bb0e31030601c80f2c0707070310080231b601f51209040431b601f5130306318a01f8100206010f60080131b601c03828015f060130cf02df2b030231b601cf290625050201cf290724040233842b141604022a07070703021107020f331707065d060101b12a070e03100e52080101c0380601052b060201c03b03011c14060201a33f070710050302b803152a040501cb38071704041e21070704053f070304090712070201b7182906012106037a01c0043b0a080f0f080201c038072808050201c038072e0205022e213e0801b6030702151906040401090107080805090151170171329b4b35040101f806011130050101f8060121040201f807020401fe011110200501010d1806130505070a1004520c02070f02270302050707220a030a3503020505121908030a350307170b0e470a0901712fb203957c040201b430a302f520601c04360800018001014201014001010a010101a50102400102040802010601014040020201c1370721210502780103380802020404020103df0403330400,501) else (0x3484018e0140161a050a12090201f801061110050201f80711010f05025b32cf01f807110e02210801080103022002021010020201ff050c070a050201f8030421040301f807111001200601368036110b1f05015b32cf01f80708171107022d33a901f803052f33a9019202640721070301ff050d0f0f1206012d33a50601f90608131d080234a20f0e23482106032d33a901ff0819050334a217294804052d33a901f80711050433d801857a0809050434b96a070f040501990707080210060334a5146a07130e060301e332cf018078180e0217080234ad01807e1514050335ad01930a0a1605023485018006731e0c14070234b96a070f120f060301ff081a0e080a060103db31d0060c0d410d540802400103083802022d31d902c9177404082b08023e0208030134e8437e06040501fe0105090a29060201fe010e0a0920060235aa2020500a0c1d07080135aa103048040536d802041e040434a00f0107294917061d02050b0101ff020c0a2c050204010235901b027c0e050534b96b020b0135060301b55b34c80216062507032e35ab027c040635aa404107040536d701061e1f05035934d202116b0708161a030201040d01400102080102780602030101b533a9771030050434a20f01072969060334a2100729571220070201805f100c04035c33c6170a1f51171d010301370c0004b1010133b601023388010232cb01024332c90180360400,524)) else (if page<33 then (0x34a50406020604660e0206120b0201f80705030401ff03020c040301ff060b030333ab018e6a070a07060302b11801880f0210060201f807050d040332fa01f807080a050301d201ff050c010f060234b96a070807040e070201ff030e030d05025b32cf7a027c07110e080334c90711010d0220070101f807050c111f060101f807030e131d060101990707080120060201f807140418050201f807140d0f11060134a20f0e03206917070201a00f02070a16090701039a02060105080404080414080c0134b96b0608070c0604010605060709061a06090133cb040e094e130606021125040c0134a00f0809204f0218170603380c0003af01023808020206020180030140010308047c030102a3140d21070772070140010308100202040c700301029c07050c310707056d090140010308010302200202041c02021010600301048731ef400e5c0501210707090708030255090102a62020210806015008010711101705050710010d0c4f0c012e2d34a22020410742080101b72d33e810560503060240030135ad027c071131060108010302103003012d34b96b060807042f08012d01b431f70187086919062a090134a20f01304227060235aa01062d34b1771030050435aa202048040335ad01062d34b17a027c050433af01847802040e303c07090301f902042104022d35a402052f34bd0265060819070234b3066a030531f302b0020c0e0a1e020337070f1221370f00,534) else (if page<34 then (0x180010132cf301076040133920271030132ff10086e040134b91e08180406095b080132ff102003022eef02ea40105605017132c650030131b001d9070907030c0a4c09017c0402027e010302024003013001012f02bb2eef02eb018025060104010302202003013c01023e0204030101fe0102071820060201fe011110031d030701040202012f33ff018406720311111f090201b331ab72027c0f103131021c0b045b32c90201fd0207152308035b30fd02c9170971171b02013b0b00338901022d338702022d338501800301019d329002080b1161070101807c020141050101807c03030301807e020401fc020121040201807f06081320060135af027a0212060a0219070a013383010431e62b0180030233ac01043381067a060401019d329b096c02053a07000180010171329b0e2f4005013c010135aa08385632050108100202020e30030108200202021e20030140400202380802010180020603010439020034be1c11080710061307073a0b0135af7c07030e050201f80703020c30060132fe20044d07142d07015b32d101f807050c070722090130d002b118394f21060201f80703021c050201f807061b040230fd02b11809060188060330fd02b1180f72070f07032f35a30703050706035b30fd02b1180191061220380900,481) else (0x1ff03020c040301ff0306030401ff05040810204007000180010132e15201f807141c12780801019d31d8112b060e16070204872eea03c50e0402338b010510060920220c0602048732af080654050102043c030103f001020404380301040c02020808300301048732af0e2111220601028d173085028b33210601041c020208180202101020030140400202023e023f0400592dd90180030101fe0105040830060134ad019d02401f15060201fe01090b2d050101fe01050418050201fe01050c040301fe0109030401ff05040810050201fe01140d2005010601f8010612050406080a09061a060101fe0111150219060101fe01020f130c11070135af7d0c120818033e080031ae01c03e010182050101800101308601c736144e050104023e0301380101020e3003015b31d902c91771030c2d080132df02ce0183030e2b06011010200301404002023c040201018001034002023d04002f33ff0184067203030e080201fc0303060830060101fc0303090c2906015b5b2d31ab01f0010e09031520300718250f0101fc03030618050201fc0309030401ff0306081020060101fc01020918011f070101ff0408030401ff090310040301fc0318041411060136d701020702191d023c0900348301012f850102432eac04903b0400,478)))) else (if page<37 then (if page<36 then (0x21e0202041c020208180202101020030135af7c0d1704020389030b0602040a070201fc0311030401ff040d07091b060101ff0c0c0a1a050134a70c066a0721060201b533a97c018304045c32fc0185730705042d33a901f9030533d801857406040435ab027e05040401fb0411030301f807050c04032f33ab01f8070a071007020199070f02020e060234a7126a07070e0c17080101ff05030911050234ad01800184010b100716080101ff03150c14050135af018912140c050101ff140418040201f708061b0708410700048a0101338301022d338102022f32ff0202019d32910180030131b7057b030101c03f020601df200302040870070131fb146c030130cb02bd330c650501030306082b0306070301c03f030204180602030306082b030717080201c03f030e040302a4070f1019070a0703030603052b09060401c03f05030501ff030204040402a4161019070208070306051c170a0710070201fd16290502110960080133cb080202030306082b031e07080202a4161019070a150259090130f301f9261907050501991629050202180f51090132ec30140c0718034e08015d01c0112e090810164a090131ad01d00a0e03060603082611010603010518090232ec490e1011050231d20201be02201f070a48090130a202d308030619030b0a090202bb20110b05030c0505470a0101ff030204083006013291552b0301180504080f050c1040090201ff0302041820400700,538) else (0x34b906310744050210010208010204200201200102080102041002016020020270010310100202100802027c01031c01030c0408030101800206030110100202100c020218010308080202180103080103040404030101d127020301e0100804030501200103100103080202450400070708120f1907051d430a01018060100c030306070101d70a0f09040301d7091001080605070101e01008070302440700038a0180020140027e03014004020202027c030140080202020678030140100202020e0202040c0202080870030140200202021e0202041c0202081802021010600301140d021518101207020e01cf22050405050401460a012d018834a5047740060135b2185f04040202023c0301020602020404380301020e0202040c0202080802025b2d33e0450183030507022d33ab02062d33a901ff03020330070135af7c070e040235af7c0c092a050101ff03050c24050135ab027b2020410600,351)) else (if page<38 then (0x2f34b4320303180802022eea01ce7c73222c0207025b34d002045b34ce1f03035b34e6070110050120010308020e03013680361c0d040120010308040c030130891b5101f940502007020818020232b601f00f0504012607031b03d119030310100202100103080808030120010310020603012001031004020202020449040033d2010233a701022f33a50180030133a106122a6f050133a1063c1e51050132f91b213f040232f91b322e04020e22351b30050101f0080703040602060103021c070101e0180703020c060131fe01e0030d50012610090901018a308d02d0072a10050a0306013b0c0233fc054039040301e0100f0302044807000180010110010208010202200201200102080102021002016020020270010310100202100802027e0208030101800103200103100404030110100202100e020218010308080202180103080103020602030101e010080601470600018060100e010504460800018001012d31f102bc0324293b24450900,370) else (if page<39 then (0x10100202700103100103040c04030101806304180a0806022001031002024d0400181b02d101ae040133fa010233d101022d33cf018003012d31cf01e0100c06060301e0100c03030678070101e00b060b0309294f08012d31cf01db150c061d1c080231fa0201de100216270c0802121b033004084507012d31cf4001a01c0606181c440a0101e0100c03033e060231fa0201de10021606030201de10020d050401e0100c0309050301e0100f030501e01c020601f00c03030638060201e7090c03041c21070202af0c0a0c03091f1940090101e0100f09393f06010f0c031d100f05053b0901181b03d12e040101f00c03091805011802ec019a14040101e01c0303060806012d33ba100183040233fa010433cd027e024c050001800101181b02d1018d22050120010120010204010202100201602004030101f00c03030160200202700103101002020c0202030101f00e020201fc02014b0400018001012d35a81003022f34bd0273040308080202038c07080120050110010308021e030110010308041c030101f708060a040201f807030f06180601308a01d92c1a2005021010020231d101fb073509570810490900,435) else (0x1001030208180301600103101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e01050478070101e0100e01053c060231f801e0100e0a050301e0100e0109050301ed060b010207060301e0100f030501e01e020601f00e01050438060201ed0a080504350340080102b5010a01b20d0f17180703020d090201f00e0105410239070101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e030120010310010304087803010909101a22025007012001031001030440020208384003012e52020201ad4f032e04010c0420030110010304081803016001031010020233af01fc0f0c295b06031c0410030120010304020e030120010304080803012d31cd01e010143c1d200802600103041c044d0400,346))))))) else (if page<60 then (if page<50 then (if page<45 then (if page<42 then (if page<41 then (0x4030b0103120601039c0105039801050394010503910105038d010503880403111005015b34c81e020b0501359c01022d34f102023499018502022f33ce180801830502349e01045b33f302042f33f1027e04022f319702b10d0102070702070f43300d0201e134e40f030235c601035b34ef02035b34ed020302e015027a0403358f3902035d33e70180030434c44d330604025407000180010130b71b02d12e5b050230b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133f83e2f0302602002021b02d1018903035b31dd01e0100f0a16070310101003010180010320020e0301181b03d11d0402018001032004020202020c030101800103200802020206020204040851040001f00f03020418060130f0018048180718030e08010180601f0302040850080003af0102101002021e01030e020180030120010310047c0301200103100103020878030120010310010302404003010e02204f0400,366) else (0x8100202020e0202040c1003016020020234817a02032f34b40204308a01e0180d1a05030818080301018001032002060301018001032004020202020403015b33e7671f04025b34ce1807015906002d2ec5018003012f8602b277103905012e2360030201f807030e040233d701800806571f020802100a012f2ec1047c045806000180010106022003011c01d201f906051d06011c0101080103021010030101f8071101060a06011801021e020803010401011e0102180802020602570300349c01022d33f302022d33f10180030135cd69020235c838020335e818361c040101e333cf01800e14050101f806011110050132f37c150a0b050135b20e573207010356080001800101080102042002011e01011010020135aa0838560a0c06011801021c04080301060101018219d60209018219d52002085806021e09021c010233c801890d120402180802020404020102550200349e01022d33f502022d33f3018003012d33e8086124540600,367)) else (if page<43 then (0x35a90f0829490602060a090106045a1c040435c00a6e080402046008000180010102041c0301040418030102100202040c02020808100301602002022d01cb31f80f0b1e07030f090401cd30b201e01e0a050a080803021e025f040001fe01050408105e07000180010159328101a30455030c1420090104021e030104080202020618030104100202020e02020808100301602002022d01f9308601e01c0c06052d31ff01e01c0309031408032d01f931e105230305090b0903041c0403011c03eb0202018001032002025d040032e102c9087f061806011257130d17050135af7c06030301fc03030e10050135af7c150f5c05002d34ee02012f8503f00201018001012eef039060030130a302da40084e05012f33ce20403e05017c04020202022003011801011c01021e020403011e01021c04020202025b0300022d5a34c704022d349d02022d349b02022d34990180030135ee5639030101d001fc020401807c02012105012f35831e621e0501022d358918740c06012f349502042f3493067a065a06000180010108021e03010804020202021c590400,410) else (if page<44 then (0x2008020202060202040478030120100202020e0202040c02020808700301023e0202043c020208380202103040030120031f0204063207012a01b607090f05061f090f260b012d2d338401ff1230241220090102021c030135ab027b080402020602020404180301020e0202040c02020808100301048931e1043d0403028e33ac04402d150a6108001c03ea020134c001022d349702022d349502025b33e902025b33e70202338f010234af01035d33d4130180040101e01f030204087007015b33ed011069050101e01f03020438060201e01f020603010d0b03020c070301e01f0306040401e01f05030501ff030204083006020705050806052407021404060b07082140080102ad0c130903080c243d090101e01f06030835060246019a1f07020902131a050a0201e01f03060833060301e00f1009010832023b09015d33e74d33040101e01f0903082d0f31080101ff03063803020a02022d0a0107030908042918070205050731061128070101a001901f090f19100f08035001901f090f1913020a0a270b0134c20103135a26030130fc02d30e0a6818060134c201035d33e76d030234f00667030234c45a1313040132eb0e3249040301ff0302040810060134c45a1b0b600500,460) else (0x2d01b634e103015e01f632eb030101e333d4018d030134e601022d34bf02022d34bd02022d34bb018003015b34b207012063060134ab0e6f060f05012d32ab01ff101117500407090133e25229030203ac31d90e720e05022f35aa020434b971040b046606000180010132aa2001c01c030a130318090133da01fc06021c20470702080102041002010e0101048931c5080854080c07012d31ab01f00f0a0631331009020801020c040803010601015b32b301f0153b371007026f19e802077119e7086806020e07020c01020808020204040201026502005935c1020134e8010234c101022d34bf02022d34bd018003012d34b640310a0e060103860d01020b0501339e427d06040135e601022d35bd02022d35bb020234dd018d02023384018502022f34bd02042f34bb027e04022f34b0084043050231d901801203023485010334b90140310e050303a6010403a20104039f0104039b0104039701040393010434b9780204080402720804026408000386010202ea0180020120027e03012004020202027c610400,394)))) else (if page<47 then (if page<46 then (0x40c0403011002026d04003481010133d30101019d32e6020132d001012f34b0018803010180010133d010205e04017132a30241040132ff10083e040133e3010232c620020104b431f0020233dc0c1b0301100101080101040101026b02005935b702012d34e702022d34e502022d34e30180030134b10107018934af0801400504018932a901f80a0408122f3106080b01358a010434e101042f34df02042f34dd02042d358b02067a05025d34b701202039060234a908067204035d31f102be0801403108080234b108012057050334b10801710602066a08000180010108020e03010804020202020c03012d35aa02032d35a802032f34bd026b04030808080301100206030110040202020204030133d70b521a0f0502038c070107016906006f2ee50202592ee3018068040001b733d4018c03010180010106021003010c01015b33d90180030234a9080672080906010801020e020803010401010e01020808020206026703005935bb660300,368) else (0x4020603012d31f702c331251a0602040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135d9010135ad010134ff01015b34d6020101e301022d34d4020133fc010101800101018933e17303012e35a267030103dd2ed80391460401358f01025d34b420030108010104010102730200018735af020101e134d50201358d01022d358b02022d35890180030102983f0402142404081e09012f3583018003023585067a03022d34ba4031040232cd02b00e0a0707041e261a0a02338101fc0608064f210406720a000180010102020c030132ad181b02ff4b080602020602020404020235b07a06020871060034e301022d34e102022d34df02025b34b302025b34b1020201e333d70180030134b3067a03015b34b901403905013282019101a60931100e010b160a0101e331aa2501f80a04081260090232eb0e12204908060101b532a501fc0c0f0920400a090201b732eb404906027007000180010102040c0301040408030101e32d33ba02402e0602020e026f04000180010104020e030104080202020608030101e32d31ff01bb41030a22046d0a00,425)) else (if page<48 then (0x1c020100f040201c02018030301c030020401e010080703018606000180010135de41170d1201810600308101800180030001807f020035ad01022d35ab01807e04000180010101ff413b027d050035af01022d35ad018003012d33ad01fc0c092f060233af01fc0d261140060133af01fc0d024431060133af01fc0d12251f210701338702a40d261f131f0701338f029c0d262d07030e0c090135ab0d12251c0303140a090135d8010435ab027e027c05000384010202ec010202cf01020202018003010240400301018119d60205018319d504027c0406017c01030202027b040001fc020121600501181b02ff52040101fc020141040201fc03020401fe0121204005011b6b01e01f05043813137a0a00018001015b328602b333170d1208080102020479040035b00102358701022d3585020234ab0102018934a90180030101e3319702b00a02030732080233b2010632ab01f80d1b20400601338701f80d12482106013585010431d90e57030230f9124315040231d049170d1b050101e3328601e70121180712080234ff0d12291807050d0f780a000180010132c401b11e01c0171810120e090202060277040001ad01bc040803040313130703760c000180010134fe023e030234fe10304c04012f3583067508750600,476) else (if page<49 then (0x1a70802040c040b07032d2f2d31ff01e010060501c1030b0208074107027501a8070708021007050106120f28050401910e0121160a06042d32fb01c0300807060301f107030421050201c0310e051c050202b630080a061706022202af11010f3f06035b32af01b70723170707030703021a040803020c0e021e1a070502d7021e0218050211080201e11707050c050230a201b101dc1d040401af121f03052f8501bb019f2404062f8501bb01c0031d05052eea1b516a018f1030110805018d0401a229040d100f0803141104080703090c080302ca4603071001030b0803308d02d70a201005050a01b60a20030d050a0909020f05050f08071b08080806080c0211190e0703060111080312200601060b06035602eb0e0109100604029f1e170b180601020708060b0205170303010d040101870900359a010103ac318b65030101e0100807040201e0100e030301f008060141050101c0300807040201c0300e030301c038020401f0080601210501038215020101c0201807040201c0201e030301c038020401e018060111050133da01023f050507100109040c09011c110803062d34da1207070906041e190703060e010b080102f9080703020c08070202df100e0109060a070101c020100f040201c0201e030301c030020401e0100e0109050131be0102039f0103039b01030397010303930103038f0103038b080401860400,518) else (0x3801ab0d0b041906042d6001900e0107210f0a100a036001900f0918230d07030f05230305190f20030433ab04060e0404190f02060d0b041907090f070201c31a0a18040301c0200709010e0602028809100f19130603019f1034100403019f241d0305043401ac0c04040719100904018d01a63003070907030c09022d02e303180404038907030e0901030b08020c0804030c0a1507030a01b60d040f0a10050a0902510291100f30050301af121f17040302e120070907050301d70a1a04040302ca46030711030307031a1f050108050202e02902030517030403050a0b0138010201c03806010523060220200202180102300103101002020801023e01031e01030e0208030101c0200717011106020e2306070b05021e19071308050201af181910040401c02007090f05030c2808030507080703200b050703050307080101c0201003041c140c0309040f07030c018f20310b05030c08030289083007080505070104010102b30806015e05023e0102221ab60203221ab50203202002021e0102300103101002020e01022d1ac602042f1ac5040c0402380103180103080802020602020101b70802040c040b410101870a00,439))))) else (if page<55 then (if page<52 then (if page<51 then (0x1c007191e010513070101f107030410050201f10707050b050201c80718013905030185019f071804360603019f243503031c0c110c180503019f30020501b718020501cf1811030501c00f1203041e01a201370717060302c9310e030402fa010602ee010633941702080406380707070404121e0307020509070301b71824050705020609060b1e050401c227200117010607020a07070507040602041724030112060130010220200202100102380103180802023e01031e010306021003010711010f1a07060401b718290601051c070201b001c33c03044902b304022d0e060301b001c03f0509050301f9070f02101a070707130a02029e152c070e040f070218070804111f030f08010185019f07183a0504019f2237030407111335040407050a21040501b201bf1029040401c02018030401e10e090705050202a937040c0c0703020d09010c010101e010090604031b01830401ca22040807040401ec0405030338070202aa0e3a080403029e18290e011e060232c503020c1005042d01e332be071f022f07032fd81b4f01fd020903090c20130b0301c0013703042eea1b01bb0196193107070301f10a0418040202ac03300f09150602380197110718050502bc010838019f091004063801a807090f19100f0a01870a00,478) else (0x31d527074d40018f21090f0702130c0a0e030283111e0f0109050702300b040903030603090901019f1031030501c00106020b01091820060501c31d100f04030401ab02020829060602ec01070291040c040b050301d6070d130a150a0306090101c020100f05050201c0201f030401c030020501e0100f03042c0b05030c05040c141c030903030204090101a701073011031c070201e10f0f05140717080201880a00018419d40201018419d3020110100202180103080802021e01032419d202052419d1041c04030e010306024003015501d6010709090f070301e0100807053d060102aa110601210f30070101cf10190601052b070102af050901211728070101e10f080720050202bd1008071905032d32fb01df03052d34ad08071e050501c31c11080705022601ca0f071008071b0509022d32f901b7390b0422070120010201e0100f051d05023010020238010308080202221ab60203221ab502033e01030e0103060220030102ba0503071e2306022d32f901df030508020e0208071907031f0a0102b4022907070109011e090101c0300807051d060102b00a04080227030205070709190d0102ba1509011127060201b001c33203040c12200a180502010c15270e0a060201c0350a050c07060201c00f1107170118070101c0201e01051301870700,490)) else (if page<53 then (0x30010310100202300103100808030102b30806011f2018070201c02010080705012001031002060301400103200402020202040189040002b00f05050f080741080102b201060401d10b100f050301cf14100c04030198070812040501e0100807040301e70c0804040301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e300701018101d0140d2f0502061b0f031d050231f002d6020807110f070202a501075001a8071110050407140d280403018801b6080231070721080101a708120807031f1f080101c0010507060b380404060b10030503110d280404061b0f1904042d34a10721210707031e090101c030080705050201c0300f030401f0080703021c0601182703020c07050418090101e1061206031d1007021b6b1801ce120703021303260b03019801a60a0e0208071118090332da01b73c0507110601321404030a04100701050304030e0504029c0312131c041f070301a201b20e310e030d070301c0010507061b38040418070804290504029c3f030e1007060301d72404030302e9600301030e060101c020180705050201c0201f030401e0180703020c06010201de020e0f053107020d0f0d040807160b08010198019f05020a0e112907070a0b01019101ac142803050f070231f004760e01c12603070b070f050901880e00,508) else (if page<54 then (0x1e01e01090b050101c0201f09090501080101019f1031030401c020020401af1819100f06060104010102018b020002bb0729070927060113029d0e0107021807052d01f00f0901170313080313029d0e01071d040f0a260a0102b329040f04022101fd020903070e200e240a0102ba2902080b050202c7010502c2010502bf010502ba010502b7010502b3300c0222050102bb010602ac0730030402ba29070908050201e130be02e81108071f070107062a1907050301cd022e02080205031c090101051923040c020c0105040c0c0102be1e1903040289180705140717070202c91f19070314060202c93008070512060201e92018030407060201e9201807050208070102b329070920070601070c02ab08010526040a0406180c0202ca0711101a011d010909032d02df041a01030608080202b329030d120207050304018a0b0010100202180103080840030108023e03012001031001030804020202023c030120200202380820030140010308021e03014001030804020202021c03011030020220100202380810030140020e03014004020202020c0301083802022020020220010308180801890400,430) else (0x2063803014001021001020420020101c00b10081c05010818020110300202201002023c0410030101c020100f040140010320010302b13c060510050304020e0301400802020206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101a11f3c030201c0201c030201c030020301e010020301e7090c030401400103200103100202018d040001e0100c03030638070102c5010602c0010602bd010602b8010602b5010602b0300c030918060101c007191c0311060101c0201c03040d3807030603030e080101c020020501c11f1c0309050201c0201f030401c03c020501e01c03030608060101c020010f010e05070101c007190718050301c020100f040301e0070907080302018c080033e10101019d32c6020101fc0201700401600101400101300101240101220101019f1e2a030301bd03271814050101bb05201f12050110010101e0071701060e018b0700,357)))) else (if page<57 then (if page<56 then (0x2ea32f91b3711050101c0201f03020c060101c0201f09040201c03f020501e01f0302040806011c0103071101020408031c0407110303010306090102bb20190f040302d82008070603019007001e01030e0240030120010310010302043c03012008380301400102100102022002010818020131fc6e01c0350a0b0716080120200202201010030140010320010302040c0301200802020404080301023e020220200202201e020230010310100202300103100e02030101c020100e01018f060001b001e01e030501e0100e01050438070102b20e33030502c3010602be010602bb010602b6010602b2010602af30020502b80a290e0109180701328302bc3c17040101bd0a160a180502328302dc0a0608040611080101c0201e01050c060101c0201e010905022d02bf043a010306070201c0201f030401c03e020501e01e0105040806010183019f0d1e161e010904040a01141d0b05030c03018e0800101002021c01030c0440030120010310023e0301200103100103040838018d0400,385) else (0x2001031004020202023c03012001031008020202060202040438030101ff060a20300501050407200302042708012020020232fd0103301020030101f0030c091b1d1f070140010310021e030101f00f03060734060201f0030c091f1c060240010310041c03014001031008020202060202040418030102b10d0208201917070131ef400202103002022f85038a0203202002022001031010100301328302dc0a0e0406060240010320020e0301400103200402021c0308042905031c030809081c030c080101d70907110f0a10050a090101e71803022b050201fb04030d040232af0103400103200802020206020204010301ae0201db120f0104070202ed060a0303050201c020190602080601328302ec12020705060102b32c011d010c060201cf2d020401ef0d030a040231eb3c10030301ef090706020191060001e0100f03023c060101e0100f0306050201e0100f05040301e01f020501f00f03020438060101c0300f03021c060101c0300f0306050201c0300f05040301c03f020501f00f0302041801900700,396)) else (if page<58 then (0x2c7022b060e160601040e430302029030e03b0f02b301201110150a0101b718301104027301c00c32010b0613080102a4182d14040202a5043c0513110601029e020c0901301707020a380205070a0607020c360204080c040d0801019f1e231f04024001a01e221e050302b329030409110603030b10230f0f060302df0d0809010c06010f090304111206080c070a02019f1c020403120a41040302a51c241c04031001d00b0809050302a9172a030502a02129030502bd38050f08030a070108010101c00f20100402019f18020411030441040302ad01064001a01828040401c020020401b718110304221a02010318060302a00f290a0204100808031f190705040706070104010102019302002d31b7020102a407110701470601040b040c0444060102be010502bb010502b6010502b3010502af010502ab18040242050102b7071801103706012d32fa01a907070a0e0220090202b007070a0707041e08020b02a50703040810070402b70302020a0e11112609012e308d02c91f19050330bb02c91f12070717070102a20d130b350d0601232001de01051a06040216200c0c0101f90309020c0c0429100b0a0102be010602af180110300706010f02ab041404060b032d030401920c001b02cc020c2005021b02d119030310010301f00f0302031040070120010310023e01910400,500) else (if page<59 then (0x8010204400201103002012801012401011e01011001013801023c0408030140010304020603013c0102380802020404020102c841020302dd010402d9010402d4010402d1010402cd010402c83804030202c83306030305014001030802020301524201bd030e3111100101950a0002bc010602b9010602b4010602b1010602ad010602a81804031130060102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e10060101bb14200d0309060101c020020501cf111c030306060101c0201807030201940700358d01015b34b6020101e334b402012d029133d9030101fc020168040160010133df57020148010144010142010133ce0f012036050101fe014127040102b80429030302a103180920042507012e010202a93c0824040120010103030503092a07081c090102c72d0f1b0401020c0c29040f0602029e15330303030412300e1601930700,342) else (0x328302bc3c0c040131ef40020208380202202002022018020233ab10100804014001032002060301018b0201c03d0502040602110a02400103200404030101b90720190602060101bb061f1f03010199070001e0180703023c060101e0180711040201e01f020501f80703020c30060102b93807030e10060101c0201f030204019807002001020801020240020110300201380820030140010308041c030140010308100202040c1003012020020233b50103200103081802023e02080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806010197060002ba010602b7010602b2010602af010602aa010602a718020507030e0a06011130080101050418060111082809014201b607031e1a0711080201c0380601050c0602080708012b07050903100a0102b30428070e03010f080102a7050901070801112008080b0101050c0d23050501c0201e010504060102b7031807112d06020711133507050202cb281703210503221a02010306120102040301960c006001950200,400)))))) else (if page<70 then (if page<65 then (if page<62 then (if page<61 then (0x401020240020110010202af1c020930050101fe01091b040301fe01180c1d230601400102040102022002010818020101b90719071906060120200202201c02023e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a5204033c01031c0402023c01031c0103020202030101c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c02011130060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d02010918070109090d033e0502221d030608110203019a090001f807030213050202b7030401070948070134910103180802025b33e6070140050120010308023e030120010308043c030101f80703052805023499010320010308010334c601100302020e0202040c30030101fb0403152028060140010208200201021e0201101001990300,341) else (0x2043c0301200103020838030120010302100202040c0202080830030101e01108060504290701202002023e0220030102041c0301400103020818030140010302100202080810030133ab02130d0401328302bc3c06040120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe0105040830060101e31c09080f21060101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e070001fc0309080b050201fc03120a4405011c0440030101fc030c0c093f060120010304023e030101fc0303250402200103040838030120010304100202020e020208083003014001020420020103901e020101fc03181028050210100201202004030160019c03091f280d070201bb0620160503060103ac0102200202019d040001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a8010602a53c03030e1006012eae03ad02019c04006d01fe0160040120010201fc03111140019b0600,387)) else (if page<63 then (0xe010102b00d23100c0501400102380102040802010c1ad802020c1ad702023c0102328302bc380302380802020404020102b445020202cd010402c8010402c5010402c1010402bd010402b8380403040140010308020201a5040002bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c18080102cc010602bc0c041904060e070102b00c0305070c10190c0901010e091819080605080101c0300807030201a4070002be32f952030120023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c020208083003012f8502ea0203202020030140021e03014004020202021c030140100202020e0202040c020208081001a1040001e01f03020408300701018b01c31c2003060602018b01c03f0302040602018b01c03f060318060104111017030e06020703021c1703020c080201c0011f1f05050401c03f03020408100701040708012805052d34a6042117030e070901a00a001e0240030120043c019f0400,383) else (if page<64 then (0x6f329002033010020233ab07090302300808030101f00f062204030c030c18041907070101f00f0302073606027d19d202037f19d10203400103100206030101f00f0302053a06027d19d202037f19d1020340010310040401a9040001f0080703023c060101f00807031e050201f0080705040301f00f020501f80703021c20060101c0300f03020401a807001001020801020240020120200201380810030140010308040c0301400102100102300802020208020130100202300e02023801030808020231990103380103080602030101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a609050a1e0320070102ba0e0118061a09070102a3030e102805030711101b0d07060201b70a2f0b040301c0300803040301a6070050010108010204400201328302b8043c040101fb0411071824060120010201f00c020301f8040320040101ff110709171c06011801011401a50200,360) else (0x41002010e01013c010237199202053919910208360502301002020c04020101f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101f00c020401f9030321040201f00f020401fc03091820050102a1030a0334100601339001026f32a3020202d90804020e0226070233b20103019d32970c0201ac050002b007030202084107012d34aa02032d34a81003022d34b00203080802025b34aa0f030334aa070803035b34b2020402be010502ab01070140050110010308023e03014519d202034719d1020310010308043c03012d2f2d31cf01f80706032d32ab01f8010605032d32ab01f8030421060201ff03020c10050201f807140d2f05012d34ba02032d34b8020310010308010334b1010502be010502b70801200402021e0202041c020201f8070315040301ff03021318050202c007100c20050101f708062a04020c030507150c031808012e30c1028a02280f11070133b3010240010208100201020e02016f31e040030208380801a90400,386)))) else (if page<67 then (if page<66 then (0x41c0202081820030132cd0103103010030140020e03014004020202020c030102060801b1040001f00f030204050201f00f060338050101f10608050537060101f00f03021c050201f00f061b04025b32b301f1020c09060301f00f0306040301f00f05030401ff030204040302aa020b01070218070201f00f0505172006010c060a14040201ff05040118021d070101f00f0302071c060201f00f0a1806050201f00f0c18041901b00700441a940202441a9302020e024003013c01011001030208380301100103022002020818200301300102551a820204571a814003033e021003010c010101ff0501083a050240010302080803013e0102301002020e0201af030001f00e010938050101f00e0121040201f00f020401fe010918200501019d3290040f04016f32c30c030101c03e0105040801ae07006f32d202010c044003013e010101fc0303150402100103040838030101fc030903152f060101f00f030618230601100103042002020818200301400102301001ad0300,381) else (0x21e02021010200301380802010401b902002501f807030202010732090101f80703020c30060101f80703021c050201f807061b04022d2f2d31cf01f80711070301f80705030401ff03020c10050201f80711030d20060101f90605130a1f060101f80711070c1d060101f80703022b050202b00703040809060301f8071404181101b80700060240030101f80304030e31060108010302103003012d32ab01f807111021070108010302200202101020030101ff140e0e12050104030b03270a0601083802023e0208030101fe0105011b20060202040b10061a060201fe01051c071907070140010302040403014c0401fb030b0a2607030901400102080201b7030003b1010101f806011130050101f8060121040201f807020401fe0111102001b606004201014001012501f8070315072707010a010140010204080201380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040010023e03011004020202023c03011008020202060202040438030110200202021e2001b10400,394)) else (if page<68 then (0x1ff040e2a0401021e0202041c020208180202101020030101fc030315091b060101fb04031e17050101f50a11050b15060101dd041e0504080d01c10800038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c0202081802021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a080101fe0114141901be060004023e0301380101020e300301021e2003013c04020140020201bd040001fc0303060830060101fc03030e0729060101fc03030618050201fc0309030401ff0306081020060101fc031216040201fc0303190c19060101ff090310141101bc07002f850102432eac03900301020240030130010102f001020401030220020201fc03110b0620060102f520080e04013c01023e02040301040201bb03006d01fc03030301fc0201212005014e0201fc01040d2b0701ba09003c0101020e3001b90400,411) else (if page<69 then (0x1004020202020401c9040001f0080703021c060101d00d0502080514070101e0180703020c060101e0100f03020401c807001001020801020220020101ed12060a1805012001020801020210020110100202100802021e01030e02080301200103100404030110100202100e020218010308080202180103080103020602030101e01008060101c706001001020801020420020120010208010204100201181b02d129040201d31008080c050110100202100802021c01030c0408030101e00711030201e01008070401200103100206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c504007e01e0100c030306070101e0100807030201c4070002023c0301020602020404380301020e0202040c020208083001c10400,317) else (0x20e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c04200301100103040818030101fc03030e0b140601101002021c0410030120010304020e03012001030408080301041c020210100202100103040c04030101f00f05040118060220010310020201cd0400181b02d12e040101f00c030918050102a4030a070c14060101e01c0303060801cc070020010120010204010202100201101004030101f00c030301101002020c0103020202030101f00e020201fc020101cb040034d301032d34aa1003022d34b202030808020234aa0708030302ab01070120050110010308021e030110010308041c030101ff0305101805012d33ce2003021010020218080202328302bc070110050120010308020e030120010308040c030102ec09200302081802021b02d1190303101002021001030808080301200103100206030120040401c90400,335))))) else (if page<75 then (if page<72 then (if page<71 then (0x1f807030e1005015201ff050c010f01d8070006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d7030001f80601111001d60600080102042002011e0101101002011801021c040803010601011c010218080202040402010201d5020002b4010502b0010502ac010502a9010502a5010502a00403111005012d33f302022d33f102025b33ef02035b33ed040201d405000390010210021e03011004020202021c030110080202020602020404180301101010030103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f030204050201f00f06031801d006000e022003011001030208180301101002021e0210030120010302040c03012001030208080301021e020210100202100e0201cf0400,311) else (0xe01010801020c040803010601010c010208080202040402010201e5020034e601022d34bd02022d34bb02025b34b9020334b1010402be010402ba010402b7010402b3010402af010402ab08040201e4050002021c0301020602020404180301020e0202040c020208081001e104001c02ea020101ff030204081001e0070002041c030102080202040418030102100202040c02020808100301021e0201df040001fe010504081001de070004021e0301020618030104100202020e100301041c04030120020201dd040001fc03030e1001dc060001e101022d33ec02012f85010203ab2eac02f0030102022003011801011c01021e020403011e01021c040202020201db030008021e03010804020202021c030108100202020e0202040c100301081808030120020603012004020202020403015b33ce18070101d90600,319)) else (if page<73 then (0x2020201fb040002020401f90400020404030102060201f7040004020603010404020108020201f5040034db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f302002d01b633d501f2040002020c03010206020204040801f1040002040c0301020802020404080301121ac60203121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed040034ba01013381010132d3010132960101019d31e6020131d001011001010801010401010201eb020034e901ea020008020e03010804020202020c0301080808030110020603011004020202020403015b34aa08030302b7010502a40701070101e9060006021003010c01010801020e020803010401010e010208080202060201e703005b34b6040301e60500080102041001e50300,314) else (if page<74 then (0x1e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101f1010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d020002900101028801010284010101ff010101fb02890200,278) else (0x1bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d0010101cc010101c8010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001da010101d5010101d1010101cd010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e602a70200,278)))) else (if page<78 then (if page<76 then (0x1a7010101a3010101a00101019b010101970101019302f1020001a9010101a5010101a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101b1010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b9010101b602cf0200358a010101cb010101c8010101c402cd0200,278) else (if page<77 then (0x1a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c01010197010101940101018f038d020001a8010101a4010101a00101019c0101019701010193038902000197010101930101018f0101018b01010187010101830381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e602f10200,278) else (0x6d01016901016501016101015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a010101910101018e010101890101018603970200,252))) else (if page<79 then (0x4901014501014101013e03df02005301015001014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015301014b03d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015e01015901015601015203cb02006701016401016001015c01015701015303c902006901016601016201015e01015901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007203bf0200,216) else (if page<80 then (0x1f01011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501013101012e03ef02004301013f01013c01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005101014e03df0200,216) else (0x2b37ab02002b36ff02002b36fd02002b36d302002b36d102002b36cf02002b36a50200018701015901012b01010236a302002b36a102002b35f702002b35f502005f35f202005901012b35c902005901012b01015c0235c703002b359d02002b359b020002bb0101029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d1020001b301014301011533bb02001533a502002d33a302002b32f902002b32f702002b2ff10200152df702001804e702003504ca02002f01012701012304810200,218)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825).symm
def seedValue (i : Nat) : Nat := bankIn (if i<5168 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<5168, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨899,0x364021d0708294080011,20,0x7060a1c1c786010d1a3edc18f0dd205c011bc77f940910b4220486808e5281e5054a0d141e⟩,
⟨492,0x1b2010e838414a040,70,0x1500d29148643f08c911c222303d6455888d51b2a3a649c2939527104d4899f133c267607b06dd102b18ba0d1c1c182bb1f285040545885a10c82a6c868088123a623947e00fc11d721894a03856d1edc31946208dd20a6415601700b4b23da3f1c91b121e044011bc77f9409281e1a347db9415283450781e0142218a0015c00b8c1f⟩,
⟨672,0x36400e10688260122029012008003e00c,19,0x4a80d989b712d038f871d822008de5024a079415283450781e0142218a0015c00b8c1f⟩,
⟨899,0xd9009283340d005d02c015c0a5050027813a091,14,0x7978d911b284d4899d8c541b7440ac7e08eb9183e5054a0d141e⟩,
⟨699,0x364021d070830414a091,49,0x2e524ba10c40f687ae0b1040f843f83830576247ca09937526960c7862f8c620a6415608f68fc7246c4878110046f28120f00a110c5000ae005c0f60e2718ba307c6e902a01dfe0b803468fb70ada3db8a079415283450783008625⟩,
⟨437,0x1b2010e838414a091,52,0x1a5225049cc029c229a309c4b40fbb036a40ac3a7086421a022048e98f2421ec0aec1500c5d1c4e1894300856d1edc31946208dd205c02d2c8f68fc7246c487805a822008de3bfca04940f0d1a3edca0a941a283c0f00a110c5000ae005c60f81ec⟩,
⟨437,0xd9008741c20a5,33,0x125425100a1c02d038f068e06d42378eff169647b47e382e0063c37483468fb70ada3db83128bb6246c005c60f921e16fa501ca04940f282a5068a0f0601⟩,
⟨492,0x19a209401c80d4030014809004001f00c8044018005,2,0x2d00df⟩,
⟨492,0xd36038013007203080a404802000f8044018005,17,0x11e60f88073c047126125104a100f6038f09221b345be80b5009611bca04940f⟩,
⟨668,0x1b2010a838006002000f806402200c,23,0x12bc0e40a2e06062a6c26f11e60f88068c0e8007d24a84984a04940f282a5068a0f0ae7016a012c00b8c1f⟩,
⟨672,0x6c835e41b608c039c1640a9030807c032011,17,0xc9c214e329c52e87c30f88074003e9409281e5054a0d141e016a012c00b8c1f⟩,
⟨699,0x1b20125887414a09804800c003e00c,69,0xee81da83f446ea0ffd02b6417c42d0a6a19ce403462589ef063c0ab451709680356068c49e813001f8494c012125f24c04978150072a151640ac54d90d01102474c7df801926ea4d0005a804b0b2c3ed46678b0b053811bc5be8b4b23da3ee034681ec068e501ca04940f15ce06d43008017183e2ed83129236243c5054a0d141e⟩,
⟨668,0xd90087414a09804800c003e00c,41,0x3de127c21ac3c4801d00364978218807d0f8812688f308e505762c2c14e0b7d016a012c2378b4b23da3ee034681ec068e501ca04940f15ce06d43008017183e2ed83129236243c5054a0d141e⟩,
⟨699,0x358c11907382c015209204381c804802000f806402200c,31,0xbf84f781a4227c289c69513981ac2339c8068c4b136e25a0097812c1282494c00e8b0724c0497892e8c5016fa5054a0d00b50096005c5a58ccf⟩,
⟨492,0x6c8043a0a504c024003e00c,34,0x5458a9b23a647983e202a000fa0aec3b9829c23da3ee034681ec1f7e189474a8bb6246c005c60f921e0c024dd457381b5068e501c2379409281e5054a0d141e⟩,
⟨668,0x1b2012588742300e705902b013e0610188080032011,33,0xa37095e12c80d007c3198448206ea0c601ee22168545902b070a2a6c868088123a60f00a110c5000ae503c9ba804b002e1dcc6678c1f071e5054a0d141e⟩,
⟨668,0xd9008742300a504f80c4032011,27,0x21ec6520968213407641c291e621ec239414e11ed1f6a3ee01c78fbf246c4878a0a941a283c180457381b5016a012c00b8c1f⟩,
⟨672,0x364024a10e84601ce0a9052826012000c,65,0xa910ba2229447f92e426362fd84fc925324a0495850f09ef0346318418f0bd602b642ac64d0ce7189628b82248cc2194811204b404b9007a00d884d07c41ede076404081f40934479887b08e51f7e006490f060126ea2b9c0da80b50096005c14e056d03d811bc1a394072812503ca0a941a283c3ed46678c1f⟩,
⟨736,0xd90046013006102d0104040008,12,0x145c00f40fa049a002e307c2379409281e5054a0d141e⟩,
⟨672,0x1b2010e84601ce0a9052826012000c,48,0x127a0a9800e8b0724a249400d589ef20be37507fe8f6f10b40b8029f86d218c01ca881585191536434044082a0199e3ed43128bb616fa180457381b5016a012c00b8c1f053815b40f6046f068e501ca04940f282a5068a0f0b4b⟩,
⟨672,0xd9008742300e7052826012000c,62,0x18780ce1146068c49f08ff07684950583931b17ec4a209420c9f00b001e47b9845008860340067909a0f88479887b08e5153628b852c8451007a078001b04910d1a0a805a58fbf1f802ed81e0142216fa18049ba8ae7036a02d40258017183e0a702b681ec08de0d1ca039409281e5054a0d141e⟩,
⟨668,0x6c8043a118052826012000c,47,0x4a9849412850734016003c81ac088642683e2020123cc239454d8a2e094c00f40f0003601f612443468fb8166247b4150029c0c4a48d890f060115ce06d405a804b08de005c60f8347280e50242b681ec281e5054a0d141e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨672,0x1b201250874250110087029406001e00e006402200c,37,0x66618961a34793896801b81c7c6e50395028e0c780d601ab03460064300935715ce012c00b88e50f88329060f8f73213447980da856d0a64502428c10f6281e5054a0d141e⟩,
⟨899,0x6c8049421d052827c062011,27,0x37509040c60198447b443e8cce1f6a3ee01c2838f0ee63efc60f923628264878a0a941a283c4dd44728f73213447980da90f6⟩,
⟨672,0x1b20125087425011c08d044021c0a500f006402200c,21,0x1a605160a5c1488147054006ac0d1838311ca006430080b50096005c60f856d281e5054a0d141e⟩,
⟨1368,0x69b049614008804381200410100074032005,9,0x3a070a12680258347280e5024440940f⟩,
⟨1638,0x6c833f8128088043814a03000f006402200c,18,0x4a04910d1a3ed4373030c0dd2051c0d581a3282a5068a0f00190c02012c00b8c1f⟩,
⟨492,0x364021d052826012000c,60,0x1db6232062c8c4b12d004b05838dd418c0333c5a5902b1ede47b47da8fb8071e1dcc333085a0ab05040432051921a0220479202a02544494c943801d24d64990925126124c0497892e829c0ada07b002580b508de18945db1236002e307c90f0b7d0c020d1ca039409281e5054a0d141e⟩,
⟨668,0x6c8043a0a504f8264062011,25,0x8c81ba83dc463008d010b440ac1c290d011020e0ca0787731f6a312066791ed1f7048d890f0c1f071e5054a0d141e⟩,
⟨672,0x43a0ee06082f81600af053029414009d04c822010e040,8,0x268e34249c18c5f11a837507e00fc1⟩,
⟨1638,0x43a0e706082c015209d04c825811c087,10,0x68f936c226e4d200ad8d090032005c6240ccf⟩,
⟨669,0x6c8039c19908803b81ce0e406f036818c0c105d02d81600a904d826411c06102d015c08003e01700b404802000f805802200c,32,0x22bc279c14e89ea13de25e01ca81a7009a25a080f900d16b62fec68f88ce26d833b89a39348246c314000b921e282a5068a0f06cd18902d2c6678c1f⟩,
⟨669,0x1b2012588742200a504c80c402200c,66,0x8af115d13ce27a84f781a7009a25a07838464053a3dac52e8ca319501144333105b20ae37bc45e02a00dcc2320395141011a02168545902b10c80e147928a9b21a022048e98f241f80189400b94090c024d2c9cc93a527782b9c0da84c70ee63ed46240ccf23da3ee091b121e183e0e3c2b6829c281e5054a0d141e⟩,
⟨2171,0x6c8049421d0528264120031,59,0x4b882e7858c150649ac50f09ef1a0c021863193490a64056c9b68ef52272347c38a0eca1992415c651109a07161d841c0038523cc43d84728fbf1f803ae400c8017282618049ba8ae7036a1dcc7da8c48199e47b47dc1236243c307c1c7856d05380d1ca039409281e5054a0d141e⟩,
⟨668,0x364021d052824006200c,56,0x22bc45744f389ea13de3dac1a58ca319501144333105b1bde22f015008c824e2234042d125020560e14792829d21a022048e98f2410f615b414e0ccf23da31207da8fb8071e1dcc60f9236243c18049a59399274a4ef057381b5068e501ca04940f282a5068a0f01ec⟩,
⟨669,0xd6308741dc0de06d031811c04e,7,0x45788ae89e713d427bc9cc93a5⟩,
⟨3538,0x358c21d077039c1c00da06082fc1740ac054826c13208703080c0040011,26,0x929927400e20d2c1ce02fe053a3dac6518ca808a21998792856d20b637bc7b788bc002e503c9a593bc20563ff4a0a941a⟩,
⟨672,0xd9008741520a504c8100060011,31,0x31807928dd4054037484640ffd20562168868088123a63c9046808e5281e18049a58ae7036a3ed46240ccf23da3ee091b121e282a5068a0f0c1f⟩,
⟨3538,0xd90033812006102080dc06002000f807401c00c,19,0xa88174926b24e249449280071143c27bc00b8c1f068e501ca04940f282a5068a0f057d⟩,
⟨3839,0x19d008f02780c205701f00dc04000e,4,0x5ce163821e056d⟩,
⟨3950,0x23a0fe07c018408203e01c00c003e01d,8,0x17ec2f5847f88fd0a6a4a889371270⟩,
⟨3538,0x6c803300fe07c03041580a504c825812008f04401d80cc06102080dc06000c,42,0x47815724a610ac956127424e63bfc2c7043c05443db843e8a0c18c637482be856d0a642a0c77c0d091a0c34147e00eb90032005c60f94130c020d1ca039409281e5054a0d141e2806247c3e5831e⟩,
⟨4023,0x1b2007f03e013c06102080dc06002000e804401c00c,20,0x142a14d414412a224a649d493a0eff01160a887b70017183e1f2c2be856d281e5054a0d141e⟩,
⟨4039,0x353424a0e403a018c09e04401d80cc06102b813807c03a01b80c004001c0088038018005,19,0x2a0c697842b144e055c4b40288011e4ab0928127305ca3bfc2c7043c003215b4a079415⟩,
⟨4429,0x6c8039019c08803a018c0bb052828013a099044018407403000f804401c00c,18,0x7968e971e0e26dc697839a144e25a0144008f1f823ae400b8c1f282a5068a0f0601⟩,
⟨5168,0x364021d0ce035818c0bb052828013a09904b02200a2011,18,0x7298f2d1a203a5c4b409b7072a0e685138fc01f823ae474a92362834507857381b5⟩,
⟨5169,0x36401c80e206701d00d006483181760a9052828013a099,12,0x1d2e3cb488b8f07223e34bc6950fc11d723ee06240c1f⟩,
⟨5169,0xd90072038819c0c603a019e0c906303041620a9052828013a099,17,0xd2b22303c1c6ca8d941b7644f8a188fc11d723ee06240c1f1ffa5054a0d141e⟩,
⟨4023,0x1b2010e830417c0a9052827812000c,87,0x2d944c28ba1042e04b0473804d12d050c4a18015925644c2458392aa285e49489281256229a3f1c2990fb7141815f46ee856d176c2df430093342806337c18f132f26a44e209cb087c282637b84888fbe268c3ff468f936c269037480ad91390032005c8558bc719341f105a58fb515ce48147650ccf26ea3efc7e00ca22134479848f82a005380d1ca039409281e06d48f68fb8246c48786240c1f03d85054a0d141e⟩,
⟨4039,0xce06301760b7054829414009f04e8264120087,8,0x1b4c3a5c6100f271f823ae47da8c48⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨3538,0xd9008741820be054829412000c,62,0x1450547016c14c87e3925300e2287863085961f6e3ff4488887c1a3e4db09a9132f26904d186e9031e02b642ac9029139178e3b2864d0fbf1f80006400b94130c024dd45738fb518902d2c66791ed1f7048d890f07c4194442688f3091f05400a701a394072812503ca0a941a283c06d40f60c1f⟩,
⟨3538,0x6c8043a0c1054829412000c,19,0x40ac84f10571ba442688f3091f036a3ed4150029c03d80d1ca039409281e5054a0d141e⟩,
⟨4023,0xd906bc843a0bf05b82bc1520a504c80c002200c,33,0x1a90f6629744f7804d227233a867489680ada056c62c8c3619443efc7e00019002e503c9ba8c48199e47b47dc1236243c5054a0d141e183e0a8082a0def⟩,
⟨4023,0x6c8043a0bf054829412000c,56,0x8362f1c2288fd118b24034673896801fa0548929929124fc4a8494f05a60f961f0c7db8def20bc415045e0019002e180457381b50d9a2d2c66791ed1f7048d890f0c1f15162a6c8e9870f0e5440ac86810f61ba43ed4150029c03d80d1ca039409281e5054a0d141e⟩,
⟨4039,0x6b1843a0e7063030017c0b0057829811c08804381840820370180080030011,20,0x254449d42d3034b0afa27bc22c845120be056c6ea0019002e503c87b070f0e545054a0d07cb⟩,
⟨4429,0xd63030015e090047821c0c204101b80c004000c,19,0x4a8892a05a6051015f450f056d18c6318018f0347280e5024a07870f0e545054a0d07cb⟩,
⟨4039,0x358c21d073830017c0b0057829811c08804381840820370180080030011,3,0x44e07e38dd4⟩,
⟨5168,0x6bcb58c24b073831c1200870390184060020,23,0x4b010b0b09256425e007e004d14ba28784b40cea19d2339c4ac801716fa0d1ca039409281e5054a0d0b4b⟩,
⟨4039,0x6c8043a0b6054829412000c,56,0x8360548948927e253c16982be8bc708b211447e8815b20ac3ed87e3914d0f961f0c00c8017098e1b346240b4b199e1c3c395102b21a03ed415001ec068e501ca048fb728602a2c54d91d3281e43d86e911ed1f7048d890f141528340a7057381b50c022ed860f941e⟩,
⟨672,0x364021d054829412000c,41,0x114d02b61ec86510fc728603edc545902b153643408e990f61ba40a8066791ed18903ed47dc0fbf1f802ed891b0019002e307c90f060126ea2b9c0da8347280e5024a079415283450780f6029c⟩,
⟨3538,0xd36092c120072030815c09203701800a4040005,13,0x11424a04ac8943097801fa03f01ca8b7d068e501ca04940f⟩,
⟨4023,0x364021d07383181800be05b829412000c,46,0x1b812860e0e494881581a3229a0c780ad8c4912d0374852e87b219be33506510fbf1f802ed800c860126ea2b9c0da81ec0538013034682a0068e501ca048017183e216844090d015162a6c8e990f6281e5054a0d141e⟩,
⟨4039,0x36400c0048023c0c203701800a404000c,22,0x1b812860e0e494881581a3229a0c780260347280e502400b8c1f10b4220486810f6281e5054a0d141e⟩,
⟨3538,0xd900300120066030812406e030014809004000c,18,0x5170dd205182ed800b8c1f068e501ca048a9b10b4220486810f6281e5054a0d141e⟩,
⟨4429,0xd90083418006601f00dc060029012008002200c,23,0x4a842d302a80dea2c841b8020516124a185db0b7d0098005c60f86b310b4220486810f6281e5054a0d141e⟩,
⟨4429,0x6c8018006601b80c0052024010007c02200c,19,0x1c3c0d405a624a44a808a6857d0098005c60f86b310b4220486810f6281e5054a0d141e⟩,
⟨3538,0x1b2010e839c18c0c0052824006e00c,48,0x19aa25049cb005826903f9c3278d0602b602d822c8519229a3c2862489681ba43f1c7e00eb90c4a006400b8c1f0c022b9c0da8347280e502426381ec05382d2c5458a9b23a61acc42d088121a043d8a07868d05405054a0d141e⟩,
⟨3538,0xd9008741ce0c6060029412000c,46,0x186015503460254929928624fc4a84950129e0b4c226c85208bc0f663edc66a0ca20f863748359885a21a0220487b0fbf1f800064300937526f607b014e004c0d1a0a801a394072812503ca0a941a283c005c60f8b4b⟩,
⟨4023,0xd9005f82500da06082dc1600a504c81fc0ec06502f010007c03801800bc052011,20,0x11aa32d85fd896811461ad831f01fe012a3f007e08625246c013000b8c1f11a05054a0d141e⟩,
⟨4023,0xd9008741ce0c105b829413203601800a402200c,73,0xf551a1631244db8968025e04b000e84021f6e2fd85eb0212250c2c1c98d925224a2494092b01a30b1c0bf052e86d211a02a2c7298f250ada3eec383891f153622048e98f242156429c5e390a31ee6427845e07ae23cc1ecc3d907af0f883efc7e00fca0c4a3a545db1236281e2df4a0a941a283c18049ba934b15ce06d402600171696328866a0c1f⟩,
⟨4039,0xd9008341ce0a8052828013209601d00dc060011,26,0x6828c49268c25a07d786b60e0e07f81b80b09250c3f0075c8625176c2df40260017183e47e05a586a80d1a5054a0d141e⟩,
⟨5168,0x1b2012588741ce0c605b829412000c,34,0xad8c49063c25a00d180fc24a43f1c468091f110200645be860115ce06d402600171944335060f8fb71ba41a34150029c03d80d1ca039409281e5054a0d141e⟩,
⟨5169,0x353421d088031814c09904b021c0c20300100044018008,9,0xc4902b625a018f0395034606b000c8017⟩,
⟨4023,0xd9008741ce0c605b829412000c,61,0xf851f762fd89c28faf17ac4d249a30c951dea342447f8bfb0a6431240f7802f12d0191849e06b6012a0848102928604024948928925628622394a1806a81f6e33506510fc01f943f0475c8625243c180457381b503d80a70026068d05400d1ca039409281e5054a0d141e002e307c8fc0dd2⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨4039,0x1b2010e88341ce0da054029413204001d00dc060011,33,0x8c6268c3c147d789681ca61c1c35b0ca3188e0dc00ff0fc716124a187e006251d2a2ed891b0b7d2696013000b8c1f23f02d2c354068d11a05054a0d141e⟩,
⟨3538,0x6c8043a0e7063029412000c,54,0x8878e531a5231689cc0d20186223184db8f0718920c781cd0a2712d0068c0d600fc24a43f1c468091f21a022048e98f2423cc1f0c84d0fb71ba43f0074a9236243c2df4300934b15ce06d40f6029c00981a341500347280e5024a0794152834507800b8c1f⟩,
⟨4023,0x364024b10607283340ec07403181880b804c82400c20300170080018008,37,0x9ab1e5436c89d00c3127284e607928d2a0b2c26dc7838c49028e0e685138968034606b00d580fc2498494800c8017183e2df41a3940728123c908e990d0281e5054a0d141e⟩,
⟨4023,0x36401ca0cd03b01d00e006303101700b6056026412006401800a404000c,23,0x25858492861f6e1ca881590d023cc1f0c84d0bb616fa2b9c0260347280e5024a0794152834507800b8c1f⟩,
⟨883,0x1b2010e883414a09603200c0052011,18,0x1b9885a21a02204472820416124a183128bb6281e2df4a0a941a283c013000b8c1f⟩,
⟨492,0x364021d063029412000c,57,0x8b142a14c839906b31a12341487b08e5269443409cc102b1a5425a06690c4a072a289ca1881ac24a449b0950037319443edc7de0fc51f903f2459891ed1ba43f0075c9236243c18049a5939915ce06d40f6029c00981a341500347280e5024a0794152834507800b8c1f⟩,
⟨3538,0x358c110063821c0c20300100044018008,7,0x25a0671839513de06b00d5941a⟩,
⟨492,0x1b2010e829412000c,34,0x10b86b6025828784b40ce919ce47b45988373256449486e90ca812b207b0026068d05400a7091b0017183e48783008ae7036a0d1ca039409281e5054a0d141e⟩,
⟨668,0x364020d03281840a004901800a4048008,17,0xa9b145c23944bc0049040a046835b0017183e503ca0a941a283c4a18959098d⟩,
⟨672,0xd90087441a0a503200c0052011,17,0xca20f8611bc04b00df16120dcc5db0017183e2df4a04940f282a5068a0f1286⟩,
⟨883,0x364020d03281840920300148090022008,2,0x14e0395⟩,
⟨3538,0xd9004a01c00b601800b0052011,9,0x88106e047983e1909a281e5054a0d141e⟩,
⟨4023,0xcd1046016e09704380a404000d,8,0x922071c2378ca208a201980250017⟩,
⟨4039,0x364020d07002601200300148080028008,23,0x2a6c8f30a2e08860780087803d006c12442378017183e5024a07941528145034a0b141a283c2b9c943125f⟩,
⟨5168,0x6a83341920a504e826412c087,4,0x19323d547e00fca⟩,
⟨5169,0x6d82500e907382dc14c0a504b00c0052008,8,0xd501ecc0ff120516b63efc7e00625⟩,
⟨5170,0x1b2007403901b00d40648294132096,11,0x30fc6830fc01d7248d890f1415283450786248c1f⟩,
⟨672,0x6c8043a20d0528240060029,50,0x9a913461b28342477a90f623a63c1ca191431286031247e38cd41f6e37484b4037323da2cc41500fc11d72189491b121e0c024dd457381b505be019802500610a6401804db806203d8005c60f8347280e5024a07941528345078943125f⟩,
⟨883,0x36419fd0cc84601d00d906482a414c0a504e823c118011,27,0x365077a8f0721ec11bc8680081209c23706f70d1f26d84d489a413461f823ae400b9409281e5054a0d141e1f70312c60f8a83⟩,
⟨2268,0xd9006601b20c904e826412c088,8,0x21ec474c6848f07281e5054a0d141e⟩,
⟨883,0xd9067f436c11807403641920a9053029413a0960478230022008,25,0x7ae0f5e23880d0008108de23701b98a8307805088628141600ae005ca04940f282a5068a0f06011f6a50406258c1f⟩,
⟨2268,0x6c8043a11807383601920c105b82b81580a6052826012c090,36,0x146601940f0003d0a30337c24b807d213c1eb88270fbf1f803f287e094220c024dd457381b500cc018002506e600c207b01a39407002e307c2379409281e5054a0d141e⟩,
⟨2268,0x6c8043a11807383601920c105b82b014c0a504c0258120088,16,0xada01f461b07af11b8005c60f9375068e501c2379409281e5054a0d141e⟩,
⟨2268,0x364021d08c039c1b00c905b82b014c0a504c0258120088,23,0xb8054d88e221ec2370a0b060115ce06d402514100dcc01840f60347280e5024a0794152834507800b8c1f⟩,
⟨883,0x1b2010e84601920b7054829412c090,34,0xa19143011b80dcc0ad900d1896339c00c937505be01282990060136e01883730fb500c207b01a394072812503c00b8ccf23da3ee091b121e282a5068a0f0c1f⟩,
⟨2268,0x1b20125087435019c07402dc1520a504c8258120088,31,0x3d547298d951b28429c77a8d0e21ec3f0475c8e9505be14c803009b700c407b000b8347280e5024a078ccf23da3ee091b121e282a5068a0f0c1f⟩,
⟨5171,0x69b347e24b,4,0x10c84340440940f⟩,
⟨883,0x6c8043a118054829412c090,49,0x12051d9423706b8936c26a44d1c9a413461a12312023781d912d00dcc7df8fc018a04dd45738066009414c80300ccf23da3ee091b121e11ca43d884d11e6286650403730fb500c207b01a394072812503c00b8c1f282a5068a0f01b5⟩,
⟨672,0x364021d1068294120030,29,0x56d03da3290651037321341f108f308e5286650403730fb50d1a0a8092f81b5009401840f60347280e5024a0794152834507800b8c1f⟩,
⟨2268,0x3534148074839c1520610220064022008,6,0x10d84a6072a25a08068b5b⟩,
⟨2268,0xd90087423c0a9052825c120019,52,0x5f80b9438b087d20be3f4446e09ef06964acc2b6926024ba329036e881c038e42683e2049a23cc2394a1994100dcc47b47da8fb8246c504c90f060115ce06d40330060009401ac03081ec068e501ca04940f282a5068a0f001708a232986540c1f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨2268,0x6c8043a0a504c025c120030,55,0x16381738a5d0c7a0bf054586d2153622048e9813d0ada2c8c6538ca4160e07f80878dd201be4a1c930125d038e124434688dc08de18945db001900ae2df4a05140d282c180457381b500cc012803081ec068e501ca04940f282a5068a0f0017183e49cc1500451⟩,
⟨2268,0x364021d052825c120030,33,0xeff14ba15c817e0a8b0da42a6c44091d323cc1f0c84d056d1946328865088dc0c022b9c0da806103d80d1ca039409281e5054a0d141e002e307c93982a0⟩,
⟨5172,0x6c8043a0b60528264120030,86,0xfc8b8813c0461017692841c8c2d945a586331ba448148aa915616b647b43468c3f26944d184d10a591f783ed45218e531a0c27c06718eff0dcc3124a180f0a073c0e7050f057205f850404b40a8b00621b48a198f4c0a3203f054d888123a647983e1909a1f803ae43128e95176c48d890f0b7d0c022b9c0da804a00c214c803009b700c407b000b8c1f068e501ca04940f282a5068a0f125224e64bd815008dc⟩,
⟨5169,0x6c8049621d0528264120030,91,0xea05d08bf621884c28a1791841578209845e1287251439183d98b6519be50c452c920522aa45585ad91ed14d430fc690134a268c19dc7de0fbb1f6a394c6830ce30dcc3124a180f0a073c2878513941012d02a2c01894330a3203f054d90d01102474c7df8fc01f943f0475c8e95176c48d81e01422243c2df4300937527d82b9c0da804a00c214c803009b700c407b000b8c1f068e501ca04940f282a5068a0f131d24a40a8046e1434⟩,
⟨5173,0xd90087414a09904800e806001f,58,0x7e411ed1a5e337c7298f071e6036509cb135226904d186100d09189250c06718968143c289c04780311f7e3f007e08eb91d2a48d890f060126ea4d2c57381b505be01284db806224a40a8046e14341dea43d8a18853200c007b000b8c1f068e501ca04940f282a5068a0f0596⟩,
⟨5174,0xd9008741ae0a504c824006001f,79,0x43607de8be9218821f4851905e1d940a7417f11b5236606e474b039527ec4d1c4b40a5926aa4d4c6248c48189c31286208d9118403cbc53511b61f7e3f007e50fc11d722ed8a09937526964fb016f804a24a42370a1a0ef521ec14c803005a80dba01840f60347280e5024a0794152834507800b8c1f0b2c21fc5fd88ff0b4850d430087cb0f88479895002a015ce06d44729431⟩,
⟨5175,0xd90092843a0da06b02e816e0a504f026412c09003e01e0078032,46,0x1f10b0c147e1adc35b00990d1a25a062414301eaa294c6100e531e5e3f043128e95176c48d85be934b15ce0b7c03309b700c43bd487b053200c007b000b8c1f068e501ca04940f282a5068a0f07cb0f8847980da88e5⟩,
⟨5173,0x6c8043a0a504c824006001f,93,0x10314722fd82e68ba307c042b81838b69160e2c2885d01b90d7a1adc35b0b5b072a026489d89680d1a32505418c921d2c4fa09d91347099e4d4c5448d941eac2a688d59437286c23fc47e8bfb0b4821ac3c4887f286a16587e00fca1f823ae43128bb6246c48785be82df00cc01284db806225c6494898808dc28683bd487b053200c016a036e806103d80d1ca039409281e5054a0d141e002e307c3008ae725400a803e587c423cc06d44729431⟩,
⟨5174,0x12508301b609f04e81f80f803e01d80c803c01c,9,0x4cf09c22a247940a9a24cc4c4043588e5⟩,
⟨5175,0xd9004001aa0cd06082f81740b705282741320960460184082011,28,0xd7402646bb868d1f0832e86491385268e4d549a989681b2a50c07aa8fc01f823ae46280017183e4878a04940f282a5068a0f0ef5⟩,
⟨5175,0x6c8043a0a504c8240076030,59,0x46e062d8cc218c033488158fbc23da337c7299437286c23fc5fd85a40f1221fc7df8fc01d2a48d890f135726ea0b7c4db806211b83bd429900600b501b7403081ec068e501ca048017183e180457392a005401f2c3e211e6036a23947b9856d286a503ca0a941a283c50d087b1431⟩,
⟨5176,0xcf02f81780b7050027c13a09a04c8258118087,3,0x31046e50c20⟩,
⟨5177,0x3755b2007c035419a0c105282741320960308104052011,13,0x990d7825a0a180f55002e307ca04940f282a5068a0f0ef5⟩,
⟨5169,0x364021d0528264120030,57,0xe531e5050e4855942f19844a2866f8cd406e047b43468fbc1f6a40ac79394380e541b48a1b8f730ada50d43e20ef523cc43d8472943128683efc7e00fc11d2a48d890f135726ea2b9c0da82df00c214c803009b700c407b000b8c1f068e501ca04940f282a5068a0f08dc⟩,
⟨5172,0x6c800c204902080c005202400c8050022008,2,0x1b701d9⟩,
⟨5173,0xd9009282320e004c02400820300148090028008,23,0x2c8c0a081fe021e4a1c1001260176c006402b8017183e2df4a05140d282c12682379409281e5054a0d141e⟩,
⟨5172,0xd9009281c00d6052828013009002080c005200d,28,0xca28cc541803d03c003eca1a896828683f287e08625284418045738347280e01980250017183e12682379409281e5054a0d141e⟩,
⟨5175,0x6b1849420508802b012008f043818407c0370180080038019,17,0x2e5086221f42b68c6318c22878038831e002e504c1a394072812503ca0a941a⟩,
⟨5176,0x6b1843a2090a404782200e707002a414c096047021c0ca061022010407c037018009004001f00c8050022008,20,0x7bc2c8c43587890436023c253039512d0312c0ad8ce913de0d2c21894152834006400b849a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨883,0x6c8043a0e706082dc1520a50500240082030,56,0x209c375079392081b9437406610f730ada50e05838cd416963efc3128bb616fa4d5c9ba8066009401ac29912730dcc49789599260286e49741b988dc1f6a1b7403087c423cc247c237943124a40a8003001ec002e0d1ca039409281e5054a0d0ae7036a180460f941e⟩,
⟨883,0x364021d06082dc1520a50500240082030,8,0x23da3ee01b99236243c5054a0d141e⟩,
⟨883,0x1b2010e830416e0a50500240082030,62,0x9d109ab26a83f147e48d9523da3d6066f8bf21ee629642b691b6007a0770a1a143501061a341b985a80dba1f108f3091f09343efc7e00fc11d7218945db1236243c18049ba939915ce06d416f8066009401842990060136e01880f60017183e0d1ca0392a0054011bca189409281e5054a0d141e⟩,
⟨3536,0x1b2001d00dc06002c014807c032011,11,0x4a1c930037000fa005c60f9409281e5054a0d141e⟩,
⟨5172,0x6c8049621d05b8294120030,51,0xb9c2c7043214ba429c45e07b30f64374066a11ed0d1a3ef07da86e605f8504054586d228663d3028c8a9b1102474c7df8fc0246c4878300937515ce06d4030853200c007b000b8c1f068e501c93982a011b811bca189409281e5054a0d141e⟩,
⟨672,0x364021d05b8294120030,52,0x160e50e05a5943723da33387da8fb80d1a4acca1a926024bc49740ee06dd0a301f101b991e621ec2394a1a0625176c48d890f0b7d0c022b9c0da806600c00128035806103d80d1ca038017183e494893982a011b811bca189409281e5054a0d141e⟩,
⟨672,0x1b2010e8294120030,27,0x3ed4373068d28203740a198519110247983e1909a054011bca1881b500c001840f60347280e5024a0794152834507800b8c1f⟩,
⟨492,0xd90087414a090,59,0x28b85278eff07bc2c1c938925e24ba103c21881bf0f1211bc2b687c407161d643aa83850e9221ec1c191e621ec2394a199410199e2d2c37311ed1f6a3ee015e838f05400184025006603d80d1c3128bb6246c005c60f9413243c2df4a039409281e5054a0d141e0c024dd457381b5⟩,
⟨672,0xd90092843a0a9052826007603801b80c403e016,36,0xec64db89040c871ba80cb8664905718ba02fc43e8fc11d2a005ca099409281e18041d001ec0ee63ed466791ed1f7048d890f14152834507860f88e521ec42688f301b5⟩,
⟨883,0x6c8049421d06b02c01520a504000f807403700f807003200e,49,0x5d1138a289c4db8cca0b2238708068a2e146625a025d84af094c2a0c07c847a24ba4b84172832e0a643f287e09422002e396ca039409281e3a543008ae7036a0e800f60ccf23da3ee091b121e282a5068a0f0c1f098e125c21890f6⟩,
⟨899,0x1b2008f8184082037010007c03a019,18,0x151004a01f200d892f926b24e649c800b8c1f2812503ca0a941a283c131c24b8431⟩,
⟨117,0x364024a10e82a414a03701880b003e019,57,0x752194296825d8f171e302a2c274850f14ba0b8c77f838306e6337c84f030d10c81b48a0806e61f7e3f007e09422176c005c60f940f0c024dd457383a003d81dcc3668fb523da3ee091b121e0b2c1d843ac90f6213447980da874c054010c424b84c711ca5054a0d141e⟩,
⟨883,0x1b20030815808203e01b80b804001f00e806402000c,16,0x145c12bc27483c70290497c925126c24d40a8800c80b5002e307c2188383⟩,
⟨1146,0xd9008741820b705802a414a08002080f806e02e00f807403200c,62,0x77910b1223e24546950cdd19f620709f593b527304cf062c8d611ac640346738a2712d0173c2e4814625c6492892f925d1dfe16381e284b214d40dcc24183831f803f2874a8c5000325024a07860115ce06d41d00c4303d8333c8f68fb8246c4878a0a941a283c131c05a8017183e165824b8431⟩,
⟨2171,0x364024a08f04641c00b805802a412208e04000f807402e010007c038016,35,0x4cfc692896818ae2a0c4b60a270ba617442090a9a09cc143c183814602904b8c17292642494497c92e8019002e2b9c6218c1f065c5024a079415283450781d010f6⟩,
⟨2171,0x364024a10e84781520a501b80c403e019,48,0xec63584806881b103825a01220050006c21ec2418fc01f823a5462800170c022b9c66791ed1f7048d890f0c1f054010c424b84c7065c11e816986e900ea42688f301b50eb21d8447287732812503ca0a941a283c0e800f610f6⟩,
⟨117,0x1b2012508741520a501b80c403e019,58,0x5d091be16ca4fac63d8d61201a25a025c8a8300a00f1c01b125f285e49cc93b887b065c11e816986e900ea1d30150109a0eb21d848f310f611ca3f2874a8bb618a02df4a04940f0c022b9c0da83a003d81dcc66791ed1f7048d890f14152834507826380b5002e307c24b8431⟩,
⟨672,0xd9004600c205a01b808003e019,14,0x2578a2e078e03e4a04940f282a5068a0f04c7016a005c60f8497⟩,
⟨2171,0x1b2003081680b2019,3,0x28b825904af⟩,
⟨2268,0x1af210e85d826c0e7053023811008703f01e00ac03e01c00dc04c016,9,0xca702b6106c6750a5614ba006400b8b4b⟩,
⟨5169,0x6f5b64021d07382f81600af05302440fc070,15,0x2e8c5b28bf620c4322c6ea0bb6246c48785be94152834507862e8c1f⟩,
⟨5172,0x6c8043a20905802a414a096047019403200c,17,0x12c12d0007462c82440c4a07b08f68fb8246c4878a0a941a283c02d400b8c1f⟩,
⟨2268,0xdeb6c8049621d0bb050026c0e7057829813009704882200c204101e00e006e031013008003e016,24,0x10363b50a188a6a11b823f42dd05bd0e9815f448f93400ee616584408a8b23a62a6ca0794152834507862e8c1f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨117,0xd9008741520a501b80c403e019,75,0x18380980b5b14863f448d38bc71da8107420d9057117837504640e2510b42370654143402a44a885839301252249f8931126124bc497493182a00de00b4c37606e618ba1ca8a08102b151650cc54d90d01102474c03a8431092e18945db0019002e503c5be860126802b9c0da87730d9a3ed462181ec1696333c8f68fb8246c4878a0a941a283c307c2638596⟩,
⟨2268,0x43a0e705f02dc1600af053029411c036,6,0x9040dd40f703efc7e01375⟩,
⟨5173,0x1ac610e83f81dc0e7070036817e0b7054827812e08e04381c80c205a02c00e0040019,21,0x4612d801404b403c3201a2d6c14e8fd11ed63ba06538ca808a22df4a0a941a2778333c05a8017⟩,
⟨117,0x6c8043a0a905280c403e019,45,0x11390f66056ca1a849a10b4416082f105711b8317443d902b1536434044091d323cc1f0c3e200750b2c3efc7e00bb60032005ca07860126ea2b9c0da87731f6a310c0f60ccf23da3ee091b121e282a5068a0f0c1f⟩,
⟨5173,0x364021d054829413e036,19,0x40ac8680c3623cc1f0c3e2140f036a3ed462181ec183e47b47dc1236243c5054a0d141e⟩,
⟨3126,0x364021d05b82a414a09f,17,0x10d0205643d861b0e21281e3ed462181ec183e47b47dc1236243c5054a0d141e⟩,
⟨3617,0x6c8043a0c00548294062019,57,0x14311db816e8a1a12a2160e498492f125d018a16f03a6085a176c005c5be94090c021dcc6218b4b199e47b47dc1236243c131c62e0c1f03d850d479208810a3240ac868087b15ce2a2c54d91d30dd80b4c37314102866479884d0c360ada01d4a0781b5282a5068a0f0fb5⟩,
⟨117,0x364021d0548294062019,25,0xcf611a83dbc712891f1c423d308f3109a186c31702b680751f803f04a079415283450780da87731f6a310c0f60c1f⟩,
⟨3617,0x43a0e705802a414a0a004f8264122087,14,0x9b60c87269044dc682815b18b832847e00eb90032005c6218ccf⟩,
⟨5173,0x8741ce0b0054829414009904b024411c087,12,0x26d8321c9a411371a0a056c7e00eb90032005c6218ccf⟩,
⟨1063,0x1b2011208743800f806e03581900c606082d81600ac053029413c09904702200b0016,22,0x45e042711a8233848f8fc01f82487870b81ec1e4a43408e9940f282a5068a0f134b1e48479884d01b5⟩,
⟨5175,0x364021d074039c1b40c606002fc1740b6057829813c08e02f01600ae04901f00e0050016,22,0x20d8152252c4a0c2170945053a2f1c8740fd11eca417800c8017183e4dec5a587c3282a5068a0f072a⟩,
⟨5175,0xd9008741d00b0054829413208e,68,0x2274418882f8dd4286e1f2c2be885a084e25a07838a831b6a32e86498cf919f636349c213ae26924cf89b5936c26da321c7e00eb90d9a310c667845119501f0c4408e531d2a40ac7da8f2521a04d2c792058e14ba2a2c54d91d323cc42686510ca3286a15b47108e1723da3ee091b121e03d8307ca0794152834507857381b5⟩,
⟨5176,0xd9008741fe0f6077039c1c00d6066031817e0b6053027811c06c034012405c02d014009002c00c,33,0x94d13e004c8159116a25604af48748f67053c0a7c095096a22ba26dc00b8c1f27324ef05a5897814ba2a2c54d91d323cc4268a0794152834507857388bc⟩,
⟨5177,0xd506682c014a0a004e824411c088,3,0x33c07aa8dab⟩,
⟨671,0x364021d054829411c031,65,0x29f1ed625a8a1c115d136e50e445e09781ba825a09029203201a2d6ca1b86f005a61b9852e872a28202a2c792902b1ca650cc54d90d023a63c908f3109a194632886540451286a189474a934b27324ef057381b50d9a3ed46218ccf1c42385c23780752812503c8f68fb8246c4878a0a941a283c1dcc0f60c1f⟩,
⟨117,0x1b2010e82a414a031,37,0x772240a426868f91e621ec4db0868134a269040ac6828c5d18be0a7c70b846f00ea333c8f68c431f6a3ee07e00fc11d72307c91b121e2812503ca0a941a283c06d40f60773⟩,
⟨243,0xd90092843a0f605b82b414a0a004c823c0cc031,71,0x2ac459783cd10ec42e426700f0161049ac0798a8324e449dc3b482e8285013a005b00f20f1214c8851891e0eaa1a8070910f611ca3f287e08bb6002e48785be94090c024d2c18f058c13de317857381b50ada31700f6140f26a44fcc9a313ea269222f06320fbf0d501e709ba934a1a0a3ae47e00c41246c317c60f868d00ea5054a0d141e⟩,
⟨243,0xd9008741ec0b7056829414009904781980a0031,60,0x14b22fd877f82ec24e24c6c97092e70ba22fec8518ab10e38233042d0d950da41d38792888123a63c9007988bc0f3831907df8fc1176c48d890f060126ea4d2c03a831e0b1827bc62f0ae7036a15b462e01ec281e5054a0d141e26944d489a30d0518be3ae47e00c41183e1c1c81f0dba⟩,
⟨671,0x6c8049621d0e006701fc0f706b02e816e0a5050023c118031,33,0x7c422d4209486188d410b43d687aa8d950e9c394c792888123a63c907e00fc11d723a5491b140f282a5068a0f134b27d81dcc03a8c5c22fc31780f60c1f⟩,
⟨5176,0x24a0ce06681740a5050027813a08c,5,0xf2f1b2836447e08eb9⟩,
⟨243,0x1b2010e839c16e0a5050026411e031,72,0x16ca0b405d0829501602c20935942f24ea49c893b82e809d002d829914380f121d643aa875f0d401d2487b08e5053e42b085590a701e62ed800b9413243c2df4a04860126961dcc346831e0b1827bc62f0ae7036a15b462e140f282a5068a0f0b4b26a44e149a4903e1b743ebc5138d01267a4d209a30d0518be3ae47e000751882307c0f611f8⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨243,0xd9008741ce0a5050026411e031,39,0x439877b88d4119821683a70f251102474c79211e6213403cc81f13851f5e4d249a30d051f803f0475c921e281e5054a0d141e26964dec0da877300ea317c6208c5c18ba307c0f611f8⟩,
⟨671,0xd63038016c091047821c0c20380188080032008,19,0x120c938871a24ba1c640e39433086247983e1909a18ba15b462e140f282a506805a8017⟩,
⟨720,0x6c804960e705e02dc15c0a8050027813006102f00c404000e,34,0x52e90a708641da4173942824e250bc92e92630e3403ec42d071910f61d3854594331536434044091d3002e307c90f056d092211bca04940f0d1a5054a0d141e⟩,
⟨243,0x6c8043a0e7052828011e031,40,0x24be49cc0f684830f881d648f310f611ca0b4014f8491044011bc0798fc1078050886280057002e5024300868d00ea0c7862e858c13de317857381b50ada317060f81ec281e5054a0d141e⟩,
⟨671,0x1a6c05702b0150031,7,0x2394868074e205621f4a09940f⟩,
⟨5178,0x364024a10e829411e031,32,0x17e10c419704900d4043d847280170c020e8062f856d18b812442378e1701e647b47de029f18ba307c91b121e03d85024a07868d00ea5054a0d141e⟩,
⟨243,0x1b2010e829411e031,20,0x10b41d387128881287403cc8f68fbc207c0a7c62e8c1f246c4878a079415283450780f60075⟩,
⟨720,0x6c804961be07f039c1c00bf05e02b81500a004c00c404001f,24,0x5a03d8c2ca0596243c434018687192866498c07d887b15362b9c248846f2812503c34694152834507800b8c1f⟩,
⟨720,0xd90092c43a0e70570294130031,81,0x9f113d43fa02e705d40ba6056c1660f341db814642b682d021cc2fec46a88d4270a4cf86788ce7188800744b4093c0d6c07dc9719287160e497c930125e24ba03ec43d8491044002d42378fc01f8218945db03c02844314000c8057002e307c5be94090c024dec9d28ae7036a1dcc34680f309bc3c9054d8e2510b41d3844090d003d8503c5a58dba053e01d431d871928665054a0d141e⟩,
⟨720,0x6c8049621d07382b814a031,35,0x3d8c8730edc11aa23506180d05270a4d1c99f133c19e231081680dba053e3f007e08eb9183e4dec3b980f31e48389442d074e00ea220486801ec281e5054a0d141e⟩,
⟨5178,0x6c8049621d0738294132031,45,0x428194632a02288f07150632606828c5618843ae491b01b501e6334c60f933b268c234c7d811d3243c22f082b8f6f11a84e087d791f81f801dcc7e08e2503d840d8168085a0e9c01d444090d0281e5054a0d141e⟩,
⟨720,0x364024b10e839c14a031,59,0x31b44b409b7025804bc583802424ba0a8011000b508de50e82b687c31ede415c46a138226760b4c7d786d2206c1ca81680b4b23f03f007e08bb6078050886280057002e307c5be94090c024d2c57381b50ee61a3479211d31536389442d074e00ea220486801ec281e5054a0d141e⟩,
⟨5178,0x6c8043019a0c804d82500da05d02d81600a004d82440ce06402d016008a029012007c036019,25,0xa2e025a10b84db895609ec31b40fb841b081818d821887c3282a5068a0f020b04400f00a110c5000ae005c60f8491⟩,
⟨5179,0x6c8043019a0c803681920ba058028013609104701d80ce06102d011403e019,16,0x85c253c219058c145c27bc0968e3a136e33ec6368c44283c005c60f887b⟩,
⟨5178,0xd90092c43a190052826006201f,74,0x21709490b1c114451707b2025604584b4143b19a4415ca1d0fbf1f804dd49a5877301e6137879211d31c4a21683a701ec24c40090395102b21a0220416986e61f785040a19929104162c1c92e8b7d166247b41681236243c2ed8312928724c0077805a887b15362b9c0da8220078050886280057002e307c248846f2812503c300868d00ea5054a0d141e⟩,
⟨5178,0x6c8049621d052826006201f,58,0x20d863608621f0c82b88bc11a84e1499f143a1f803f043b98e2510b41d3844081ec20563ef0868129104162c1c92e8b7d166247b41681236243c2ed8312928724c0077805a887b15362b9c0da8220078050886280057002e307c248846f2812503c300868d00ea5054a0d141e⟩,
⟨5178,0x364024b10e8294130031,72,0xf5e04586250c47125033d849d08d4052c03d47b78f4c0a3215b4a1d1287254c49ac583802424c0497892e81de10f6124411000b508de3f007e08bb6078050886280057002e307c5be94090c024dd457381b50ee61a340798a9b1c4a21683a70075110207b0598872a20564340a0786ec05a61b987de11ed05a048d890f141028665054a0d141e⟩,
⟨5179,0x34d824b05802b014a09f0488238110040,11,0x235067b0f6f1e983f007e08e2510b42204868140f⟩,
⟨1709,0x364024b10e82f814a031,63,0x466c3568dd40d5e26dc6da8ca60f8642684b40cf919f633c46828c6919783c1c54193dd267c4d1c6af1384270a4e089c188d41f803f0475c8e9518a04fb057381b50d1a389442d102b1e4a50ec621143a183e3ef08f682d0246c48783a7088100ea03cc3b981ec21a04d2c79211d3281e5054a0d141e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨1064,0x364024b10e870414a031,62,0x21406af1b6a328c654045112d033e467d8cf11a0a32f07838a8327ba4cf89a38d5e27084e149c113831f803ae474a8c5027d806d43468e251e4a50ec621143a183e03cc3b981ec26963c908e988bc1fc242683e190570d5a21683a70075110240ac7de11ed05a048d890f10d0281e5054a0d141e⟩,
⟨5180,0xd796b1843a0fe07703801b409e04c825c11c08704001c80c205802480dc052020,15,0x25b007d029d0b1c3dac52e8ca31950005c5be93bc0ada503ca0a941a⟩,
⟨1064,0x6c8049621d0528160092031,58,0x52e8cff0b1c4eb499e80fa268e4d205138d0518aa50f04c68eb9176c005c5be860115ce06d43468a8b23a62a6c2b6943b188450e860f80f320bc416c3e190570d5a40ac7de11ed05a048d890f0bfb11aa10a07e087731c4a07b07e0085a0e9c01d444090d0281e5054a0d141e⟩,
⟨720,0x364024b10e832414a031,44,0x19e24cf46da93481d4c30c46498e531e0e31687e00fca1d723a54712885a1f8a3c94a1d8c422874307c3a7088100ea03cc3b981ec26963c908e98fe10d5a40ac7de11ed05a048d890f10d0281e5054a0d141e⟩,
⟨720,0x1b20125887414a031,13,0xa2e12ea25e0214096805a02a6ca0794152834507857381b5⟩,
⟨1064,0x364021d0528164092031,52,0x224a44c040a815b1ba83b286690d7110fa4d1c62a8fbc23f030c06510c561c2e310823784a615063efc7e00eb918a0006400b8c1f28264878a04940f26ea4e3457381ec0ee603cc87b06a011ca1a3403a9415283450783e2109a23cc0b400da898d⟩,
⟨1709,0x364021d0528264092031,52,0xada163862d8a2e1ae2270c4db8dba0b9c2af067c8cf10ec8045407d133d144e4d1c9a40c551860328870b8c421d722ed86280017183e4878a078b7d0c024d5c57381ec0ee603cc87b06a311ca1a3403a9415283450783e2109a23cc0b400da8428⟩,
⟨1064,0x1b2010e8294092031,61,0xc700aae3bfc15f8159003a08600a3012c0d6c25a84b60b0c022804589599287248c4aa8925127124c4498092f125d016a00f823786ad085001483128bb60032005c60f8b7d2812503c3008ae7074007b03a486900d1c1d6487b07c4213447980da887f0d402394168068d00ea5054a0d141e⟩,
⟨1709,0xd9008742c00d6052827c0b0031,38,0x4de09b70ba6173ca1c8abc1ca6316c63b8f4b18e03dcc74a92360c024d5c573877301e643d8351909a23cc06d443f86a011ca0b403468075282a31104b404282834507860f81ec⟩,
⟨5178,0x6c8043a0a504c01600ae031,53,0xbc7085c1d70188832e0b9e051805f858e1dfe15b4356843514d43f0400c921e15ce0e800f606a00d201a8c3ac87c4213447980da846f24c449c4925125d25c6497ca14142f24c603ec34680752812503ca0a941a283c1d2447290f605a0005c60f8601⟩,
⟨5180,0xd9003041780b704c01d40b005602080dc064031014808003e010,32,0xc6c10685838bc7149e1d70517032e081e02fc2188bb6243c2df435007550eb211bc948925d285050bc93180fb2812503ca0a941a283c1d2400b8c1f⟩,
⟨1709,0x364021d05282600b0031,51,0x20543ae06ad19480cc02b6943c287450a0971942f24be498c01a022001f611bc7e08625078050886280057002e4878a04940f0c020e8007987490eaa43d83e2109a23cc1e2435008e505a01a3403a9415036a31104b404282834507860f81ec⟩,
⟨1709,0x1b2010e82940b0031,54,0x914117d1f0834006eb887d104a20806dd075c19e22e409c2936c267a38e871e134a26924d2062a8c301944385c3568fc01f823ae490f140f26ea4f503b980f321ec1a80346875f11ca504ca0a80750f8842688f302d0036a31104b404282834507860f81ec⟩,
⟨5178,0x364021d0528280132031,53,0x122822fa3e106eb8eca1ae221f466a93961c7438f07de0fc51f9047e09a3934818aa357862b0c3019443efc7e00fc11d723a546281413243c4dd49ea077301e643d835008e50d1a01d4a0a909a23cc0b400da8c4412d010a0a0d141e183e07b054186ad⟩,
⟨5180,0x6b184520e807283801b00ce058028012208e04382000dc06102d812008c020,16,0x258e4b904a105d1132027144db895d19f24e5899e8c4412d050684fc89ef⟩,
⟨5180,0x364021d07b8294140031,60,0x220046c88be92281f084e10a1e0b891ba821f47de0fc823da338c673895902b6205440e082510403f007e092360032005ca09921e0c024f509f0077301e643d835006a311ca1a3403a87c4213447981680c4412d010a060f81ec150621ec237943a2812503ca0a941a283c1ab457381b5⟩,
⟨5181,0x6c8036c0f606082dc15e0a502d80f807803b01c00c8032008,18,0x20781c70ada11446610eca19a4415c7df8fc0281e5054a0d141e0c0202d400b8c1f⟩,
⟨243,0x1b2010e8294140031,56,0x1036056c3b18ce719a84cfc8f68cf11f7836e814f943d287821ec110046f28743f0474a923607805088628001900ae005c90f1409281e4dd4573877301e61d243aa875921ec1f1084d11e60f121a8047282d00d1a01d4a0a81b5188825a0214141a283c307c0f606ad⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨117,0xd90087414a031,27,0x2fc218846f065c0cc070b80f30f881a803a491e621ec2394168068d00ea005c60f9409281e5054a0d141e0c0206d41d001ec⟩,
⟨243,0x1b2004c010406e030014809003e01d,23,0x7f849e1287040007a893001ed04402ed81e0142218a0015c00b8c1f16fa12682379409281e5054a0d141e⟩,
⟨720,0x1b20104881423c0b704f02040cc06102c011408203801b80bc04802000f807402c014,26,0xab842906101e1477f8aa207bc0a8814b093e025801ac00c8017183e503c2a3857d25542c1c5be9415283450785db126b⟩,
⟨1064,0x33a011e04f018409e03e017808003e016,3,0xb9c2c60308⟩,
⟨720,0x1b2010e840016e0b0052827813004101b807c03a008,69,0xb6520402e84690936b20524cfc99e081c19e6056c71e8ce913de10a016f801d05a026dc07a86d210f649aca1780390788497892e926311fa23f047f01ed03d23f285db001916fa02d42a380bf0862126800b8483070611bca04940f0afa180457381b5188607b06670c1f169647b47dc068d01e601d43129236243c5054a0d141e⟩,
⟨1709,0x1d80e403e01d00e006b033c1920c604c0244110087,5,0x111f1a543bc871d0c8f⟩,
⟨720,0x1b2010e830414a0a1,77,0xb651742481ca178bf624c62f5807c88ff11fa23f01b9847a085027bc35693b527303f588148e4c201a207065409680488014002502d019be47b46670c431f701a340798483070610c42be909a0f88245448a049a23cc23941970e220660387c7128fbf1f803f283128e95176c48d800b8c1f243c2df4300937515ce06d41d0007508de385c0f61409281e5054a0d141e⟩,
⟨1146,0x8741ce0b705802bc14c0a5047010407e01f,3,0x23702be88bc⟩,
⟨580,0x6c8043a0e705b82a414a0a1,43,0x114412203c305c0497c95005a608f41bd462e856d0dcc40ac3420c361f6a1b343008075016a005c43d8a9b15ce06d4a0814330934216844090d021ec0b402378e1703d85024a0794152834507866a0c1f⟩,
⟨1146,0x6c801ca0a504c0160082030,18,0x34680a71f702cc43128bb6078050886280017183e2df4a04940f282a5068a0f0601⟩,
⟨1468,0x364021d052828406e028,48,0x117850c447e05a60b7416b8951126124c616f037a8c5d0dcc40ac6678c431f6a1a103468c1f0c022a2c8e99410286612688f6847a10f62a6c237940915ce06d442d088121a043d81680e1703d8503c03a9236243c5054a0d141e⟩,
⟨1468,0x1b2010e8294142037,45,0x5a60e1e15f406e051925444a1c0f5126124c024f007d80de014e08802de0625176c0f00a110c5000ae005c60f8b7d0c0201d443d8a9b15ce06d424d085a1102434087b02d008de385c0f61409281e5054a0d141e⟩,
⟨580,0xd90087414a0a1,63,0xb9818605730b1c07d43878a5d0ada4a1c93883e5194e3290228926024bc4974591849001f6037805382200d1a09103e185bc23da11e824d087b10b42a2c54d90d01102474c87b02d0016a11bc70b8625176c48d81e0142218a0015c00b8c1f243c2df4a04940f282a5068a0f060115ce06d40f60075⟩,
⟨720,0x35e411e05b825c10e06101f008003e00e,5,0x58e14ba0b986538451⟩,
⟨1168,0x6c835e421d10a082423c0c005d02dc14a09e04081d008203a014809c03e019,32,0x21483d903d987b205a00c30319872a111e1c3c0e28fbf1f801894a0a941a283c18049ba937b15ce06d435980b504400f00a110c5000ae005c60f864f⟩,
⟨1168,0x6c8043a0a504c0160082029,54,0x2d3070f0afa03703e1849015163d302d70519123e2a6c868088123a605040fa853225444a1c93881ea24c2498092f125d164624f007d80de014e18945db001916fa180457381b500ea1acc05a822008de5024a079415283450781e0142218a0015c00b8c1f⟩,
⟨1468,0x364024a08c83800820300148090028008,17,0xb23028207f80fa9287040049805db001900ae005c60f8b7d282a5068a0f06b3⟩,
⟨2268,0x6f5b753b2010e88242800be05b829412c07c03c015008203e01e00e0064014,22,0x64f91ed17ec2cc447f8a3a0b4a0f787df8fc00c4a307c91b121e282a5068a0f060126ea2b9c0da8075⟩,
⟨1168,0x364021d0528260082029,79,0x394c66f8f5a23da33c07de0dba20563c9c707872a0a641c3c2a388dc17e412509501286250a07d46e50f7318b8110422304510ada071c0f685bc019e034084d07c423cc43d86220a59153625a025904bb095e12e443d84a60920088005a846f1f7e3f003128e95176c48d81e0142218a0015c00b8c1f243c5024a07941528345078300935726ea2b9c0da81ec00ea091036686b3⟩,
⟨2268,0x364021d0c802f815c0a504f827412c088,14,0x6dd102b19e23c9c7078dca18b8307ca0a941a283c4d5c0f60244⟩,
⟨5169,0x34d824a0ce06681740ae052828013c09d,3,0x36e8a1c102b⟩,
⟨5178,0x6c8049422109483801760a8052827413608d03e010406e01f,18,0x265058e14b22fc886a0db51e72143c7e50fc1176c1804573928a24e24a109f98fb4⟩,
⟨5180,0x6ea758c12907d83801760a803e01e80ce06101f00dc05e01f,13,0x8a20e4e203c2ca0bf6219c2fc890f141528344a2898d9284⟩,
⟨5180,0x1b2012508742520be05d82a014a09a03e019c07c03a01b80bc03e01c,19,0x1034273058e0878298452c943c17cc3c607df8fc1283c2ed83008ae7036a49c49321284⟩,
⟨5181,0x8f01840ae04101b808003e01a,2,0x265058e⟩,
⟨5178,0x6c8043a12906082dc14a04101f00f406e029,70,0x1760727063c16505fb0cf1220a246486c0bf214b250f4a1d0f390a1e50f05860b311f5e40f8a18856d11b83198449091f1f943f045db121e16fa4d2c9451289263649c49420ca226a44fcc7da13460d9a4cf49a40c301d7231082480c1f03d809102d4060115ce06d435992a0250c01d443585320a8e5024a07872a0e1e5054a0d141e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨5178,0x364021d09482dc14a04101f00f406e029,85,0xece150643a486c05cd214e337c5fb0bf20b18297452c89ef1dfe3178632831e1562289c8f68cf11b2a30987de0fbb1b742a2c81588ff17f63d3028c8a9b21a0474c79205a321ec50e839505320e1e151c7df8fc01f943f045db1236243c5024a079415283450789ba934b251449c494212e5251032889a913f31f684d18366933d269030c075c8c420920307c0f602440b50180457381b50d664a809430075⟩,
⟨5180,0xdd46c8043a1f80e004001820b705281e00e0037,19,0x20947c210bb1c682d945eb0ba31f803f287e08bb6246c48785be9415283450780f60244⟩,
⟨5178,0x1b2010e84a416e0a502080f806e029,45,0xd5d219c3e1486c0bf617e450f047f88fd11f82fec2d285a6287416a07e00fca1f82314090f1415283450783008ae7036a01d4359928a25404a189f98fb4268c1b349f51385269230c075c8c420920307c0f60244⟩,
⟨5180,0xd90087438019009483fc1820be05b829412c08802080f005a01e,26,0x9140cc21f0837506690e0f11b814c8078891f1f7e3f007e08017281218049ba824418b815b4a0794152834507860f81ec⟩,
⟨5182,0x1b2010e84a41fe0be05b82940ea04101e00b405201e,42,0x51d08fd11fc169ca1e0a531c963a5491b060115ce06d403a86b3250a4a809430ca2267a4d209c2934918b631702b6940f282a5068a0f135716623ebc38386cd268c30c075c8c420920307c0f60244⟩,
⟨5183,0x82410207503201840a8041,3,0x28e847e88fe⟩,
⟨5182,0x1b2010e84a416e0a502080dc052014,63,0x460062a8dd419a4383c46e053201e216b8a1f917c14d4291052c8bf6287c2cc462d8c5c1f5e0f782b3056d0e0e1c3c3ee87830afa1b7438e88bc28744cf49a413461860328875c8625176c005ca04940f282a5068a0f060126ae4ef057381b500ea091036686b31884124060f81ec25144a149501286⟩,
⟨170,0x1b2010e84a414a04101e00dc052014,46,0x5988faf13424d1807a8d050a32116438380aa0afa1b742d30fc01d72189400b940f04881b342638c420920307c0f6126b25de4a14a19891f11fc23f02d711e6213450f830094152834507835992a0250c01d457381b5⟩,
⟨170,0xd9008742520a502080dc052014,40,0x14ac2d2c21e11ed082e18a07de06330a321b98447870f0a8e1bd43c500aa11fe23f4a0805ae2866479884d143e246c4878a079415283450783008ae7036a01d4359929126024a109501286⟩,
⟨5178,0xd9008742520a502080f806e029,13,0x11e6123e42682d3143a0c0206d403a86b325404a1820180aa⟩,
⟨170,0x6c8043a129052810406e029,56,0x22fa46008cd8dd428783e1063891f820564e1499e8faf1e4e4d249a41346213431546e50d0523cc383c6e70c5c194243d828c856d0e0e15f436e88bc287414c805b040301543f007e08eb9002e4878a04940f282a5068a0f135727a806d412206cd1884124060f81ec⟩,
⟨5178,0x1b2012508742500e506d029413e09901f80e006e029,62,0x6ac8f491f08435c75111e323c438e48be0e53198433846478c5a19aa3c1c4b4005203ea191884d11e621ec3efc7e50fc10c4a3a5491b0c50002e4878a0a941a283c4dd49de01b500ea373845e135718b84edc9f98fb4268c1b349cb1348270a4d246828ca11d7209107e00c42183e07b07e40fc5⟩,
⟨5180,0x1b2010e84a01ca0df06d02dc15e0a504e026412c08e01f80e006e029,50,0x86b8f4923c6478871c917c19c23a886718f071ca625a089a00521d94056c0fa8cd20c8c3efc7e50fc10c4a3a5491b141a283c006400b9375277806d403a88bc276e4fcc7da13460d9a4e589a40d051d7209107e00c42183e07b07e40fc5⟩,
⟨5182,0xd9009f84cc24b11088743900ff07403681aa0c90620294138099,14,0x5f28f4922d42f7871c8ea219c23c1c7e50eb9183e06d40f613b7⟩,
⟨5182,0xd90099849621d09403fc1d00e606f83681880a504f8264070029,33,0x64f03ea056c029112512d050f88bf0f7c1c963df83128e95246c5068a0f0019002e4e3403a8c5c268c4e589a40d0519423ae41220fc01884307c0f60f4c⟩,
⟨5184,0x36400fe07002a00fc056020808003a00c,6,0x9380bf6054429645db0ae7⟩,
⟨5185,0x1b200e403a01b40cf0648310132088,4,0x1a56338c7838c1f⟩,
⟨5178,0xd90087414a04101f80f006e029,69,0xa3907ba0a603208b07040407fc0fa811600a425a0a20917c14d42910a20143e213450f003380b620563d3028c90d028743f147e411f816624e587d79348268c15906828dce18b832842b687070fba15f436e88bc1f803ae43128bb6002e503c5be941528345078300935727782b9c0da807504881b343598c420920307c0f600aa⟩,
⟨5180,0x364021d09403f81be0d5067829413e04902080f8078029,60,0x22e643546db0d5912303ef04800bfb19e431548f68ba30b4a16988978ce916d2080c0ad86bd0d6c193c0ff01f500a43f287e08625176c48d86280019002e48785be9415283450783008ae7036a01d43598c5c265e4fcc7da13460d9a4cf49a40d0519423ae41220fc01884124060f81ec⟩,
⟨5180,0x1b2010e84a01fc0df06d035814a09f02080f8078029,27,0x308c6900e3a19c63c1c4b4143c22f8394c74a9236243c5054a0d141e277806d462e0d0519423ae41220fc01884124060f81ec⟩,
⟨5170,0x364021d094037c1ae0a504f8264070029,29,0xfc51a5650c84b40b5b00a404380fa864f184644d08d991a70c4a5068a0f001700ea31709cb13481a0a328475c82441f80310860f81ec⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨5182,0x364019e070036c12201e,9,0x109a23cc15988e98c1f281e5054a0d141e⟩,
⟨5180,0x6c8043a12807f037c14a04101f00f005201e,13,0x143c28641acc248056d281e5054a0d141e287c07b00da9357⟩,
⟨5184,0x125038017e09f,4,0x21343dcc8f310f6⟩,
⟨5186,0x1b2010e837814a04101f00f005201e,39,0x40ac82a0fbb19f226dc07a926b253e169828c891f28803ce06e58dce002e18049ab8ae7036a01d43598c5c267a4d206828ca10ada503ca0a941a283c3ae41220fc01884124060f81ec⟩,
⟨5187,0x1b20125887414a04101e00dc05201e,56,0xd88180c4d08b0705300ab459880670dd23ebc3730fbb19f226dc07a92ef24d64a7c94f00b60b4c504028c891f286622043128bb6002e2df43008ae7036a01d436686b3015450e862e1346267a4d206828ca10ada503ca0a941a283c3ae41220fc01884124060f81ec⟩,
⟨5188,0x6c8043a1c80c803fc1d00e606d035819c0cd062030417c0b7050026c1320960488238082037,26,0x6708e391e0e44940ad882021ca414079c8e341c6224646ae8cf918a0006400b921e282a5068a0f138d27a84fe06210c1f⟩,
⟨5189,0x6c8043a0ec07283681aa0ce066030417c0b1052827c132041,40,0x1e0e3a8889d0f4919e4435c6db0f391ab238d048c8d5d1f943f04628121e282a5068a0f01b5265e4edc9f99346267a4eb49a40d051d723f006210dca26ae328462e0c1f03d809107e28fbc⟩,
⟨5170,0xd90087414a04101e00dc05201e,61,0xeca18e23c9c8f18db61f0833c4a2294441f783f147e411ed193e42688f310f6288637287be0f771ca650f0a191442287c4e149cb133d1f684cbc9a49348268c341462e0ca10ada3efc7e00fc11d723a5491b121e281e5054a0d141e26ae4dd40da82440d9a1acc6210490183e07b0055143a⟩,
⟨5180,0x364024a10e82c014a08e02080f006e029,71,0x44105fb08a317422e8c2c60b6513de38f071d0b4312d02d04362060300a41a5c583931b285e080c950129e254816945fd8b311f083ebc6b88dba19e231547e00fc10c4a2ed891b0c50002e48785be9415283450783008ae700ea1b3435980aa287450c887b0ca2268c4d1c99e9348270a4d24618109a23cc06d475c8c420920307c0f60244⟩,
⟨5186,0xd9007201d00da0680324188099,3,0x3c1c6708c1f⟩,
⟨5187,0x7e02000ff07c83a016e0a5,4,0x217442b87e00fca⟩,
⟨5188,0x364021d08003fc1ec0ee07403241880be05d82dc14a099,18,0x78390cb19aa43947650fbf1f804dd49fc0ca2272c4d206180eb91884307c0f60244⟩,
⟨5189,0x6c8043a10007f83b81d00da06b03381980c906202f81760b7058829413c099,28,0x1e9230808670f3921c63a886d70f671ca63c1ca210fca1f823a5491b13bc27f006d49db9346272c4d206180eb91884307c0f60244⟩,
⟨5190,0x10e84001fe0ee06d82f81760a5,7,0x438c79f90cb1e2e3efc7e093f8⟩,
⟨5188,0x6c8043a10007f83b81d00ce06603241880be05d82dc1620a504f026411c037,8,0x102a5114a220c4203d8328860f9446⟩,
⟨507,0xd9008742000ff078039819c0cc05f02ec16e0b1057029413c09904700e006e029,34,0x35d01fb025401484b41444137241404f786252834005c9ea0ae7036a01d45988fc5136e5078a218fc81f5e3eec366934627d44d246180eb91884307c0f60244⟩,
⟨5188,0x1b2009403e01e004901c00c0052024,5,0x1fe0d74014800b8c1f⟩,
⟨507,0xd90087425010007f83c01cc0cc05f02ec16e0b1057029413c09904700e006e029,27,0x34a86718e3a12d051100fd94430c4a5068a0f0075272c4d209f513491f903f147d78fbb0d9a4d186180eb91884307c0f60244⟩,
⟨5189,0xe403a019e0c90620244110087,3,0x34a86718e3a⟩,
⟨5191,0x8741fc0f8073032418e0be05b829412c087,8,0x23643b286720cd61f7e3f009ba93e0⟩,
⟨5192,0xd9008742000fe073032417c0b7058829409a04101f00f005201f,41,0xf6e01ea14c86ca0dae1e0e34a86959447192a3f287e08017243c5024a079415283450783008ae7036a01d43598ca226a44e589a40fc81f8a3ebc7dd86cd268c30c075c8c420920307c0f60244⟩,
⟨507,0x1b2010e84001e00e606602f81760b705882b814a08e02080f006e029,51,0x256410b015b15064ac032790b4160e07d4a22096a025404580290968289007ec4db8fc00c4a2ed800c801716fa5054a0d141e15ce06d403a86b3015450e82cb143219444fa89a48b311f903ebc7dd86cd268c30c075c8c420920307c0f60244⟩,
⟨5192,0x364021d08003c01d00e605b82940c804902080f006e029,37,0xbf7174823fc5b105a528862cf01019444022c04600290625176c48d800b921e16fa5054a0d141e0c022b9c0da80750d6602a8a1d13ea269230c075c8c420920307c0f60244⟩,
⟨507,0x1b20125087414a08e02080f006e029,50,0xa23144720a051086951445192a38e44b4144803f63f147e40b311a003ebc71a0e31123224606ae8fbb28783f28628121e282a5068a0f137527a81b3487b0ca2268c4d249a5136c272c4d20618109a23cc06d475c8c420920307c0f60244⟩,
⟨5180,0x8843900e806483181620a8052824411e088,5,0xfc51a543ebc6f18fbb⟩,
⟨5190,0x6c8043a0e806483181820b705802b014a05e02080f8078029,39,0x4b942e792a2144e2a0c2d28d2a1a562fec7e28f841f5e35c47e00fc118a04878a0a941a283c180457381b500ea1b343599346268e4e589a41385269230c075c8c420920307c0f60244⟩,
⟨5180,0x364024a10e83a01920a502080f006e029,76,0x7be29202230a2e0b9a0ad409782e61dfe4b889600b0724e249ac936926c24d403d42a58068136e02d85a58e39144e14c88f68cf428623ef06dd103e288c50f03128bb6246c005c90f0b7d2812503ca0a941a0c024d2c36686b32874165887b1352268c4cf49cb1348186042688f30eb918841240122031e18ca31742c609ef18bc07ec0f60c1f283c2b9c0da9432⟩,
⟨5190,0x13384a00e406a02f012407c03801b80c0052024010007c01c005,9,0x127616180b9835b044303fc07d408b0052⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨507,0xd90092843a0a502080f006e029,57,0x126b01ea14c893909b728620b9871c903e088634047d786021f902d6ca1e0968288c16304f78c5e18ba0c780fd933d26a44d209a30c302134479875c8625176c005c5be9409281e5054a0d141e0c024d2c57381b500ea091036686b31884124060f81ec015450e82cb1432⟩,
⟨5180,0xd9068f843a19909404781b40d806482e814a09e04d823c11005a01f00e006e029,30,0x5ad8d2d021c31b452986331f783eec517071920563bfc62e8c65063c005c60f940f282a5068a0f060126962b9c0da81ec00ea091099e9348⟩,
⟨5190,0x6c8049621d094032414a0990470158070029,34,0x7e28c3f1a562d6c087064f18b433905298a5d145c48d800b921e00ea2a2c54d8c931d724e606188f07188407b0792024423a63f0060f90d0281e5054a0d141e⟩,
⟨5191,0xdeb6c8347c21d104872025011e06d03541920a504e810407c03a014809803e016,51,0x2e8c5f90b651eb438f075114421f8a3ebc37e86fc206c0ab436c8719085027bc6478b5b009404380fa8625176c48d800b921e281e2df4a0a941a0c022b9c0da80750d9a1acc2cb134619263ae460f8fc0136e38700f60f0709203f28122141e⟩,
⟨5170,0xd9008741920a502080f006e029,59,0xaa003506fb0db22c1c3198636288e26dc70e0a4308782910a23143c273030c46498f071f803f2875c8625176c005c5be82441884124060f81ec01542204a198f2521a04d2c792059628642a2c8e98a9b281e5054a0d141e25484a7c9509271253c169848f81fb0c0250e803a86b3⟩,
⟨507,0x6c8043a0a502080f006e029,19,0x1ad810181fe00a425a0a1905a6123e07eca1d06252834507800b8c1f0c0201d435980aa⟩,
⟨5170,0x1b2012588741d00c9057029413a099,31,0x44806958d9819ce4d4861f91ed27304d187de0dba1862324c8158f0721a0474c7920fc01f823ae491b121e281e5054a0d141e0488310860f81ec⟩,
⟨5178,0x1b2011083801b00d506202a014a09e04e82000f805e02800f806e00e,19,0x3bfc52c927117e44b8497385d11eb42ac47510fca1d722ed8a079415283450783008ae7⟩,
⟨5180,0x10e86701b60be05d829414009d,7,0x473478c0e981e5a3efc7e08eb9⟩,
⟨170,0x364021d052810406e029,69,0x46319c850e8695895d1e0e50f0184058c13de51147e28faf207c50c42b688dc272c4cf49a91348268c31986180ca2213422488f310f6286425a05ad8052021c07d4319872a0a641b74448870f0a8e1bd40fd80aa1f803f0475c8625246c005c90f1409281e5054a0d141e26962b9c0da807504881b3435984c71884124060f81ec⟩,
⟨507,0xd9008c043a0d7056829412c036,12,0x214e47b43ce0fbc183e48d890f13750f865054a0d141e⟩,
⟨507,0xd9008c043a0d70528258110036,23,0x44d43d9815b19a4317481581fb1f7e3f0000c8017183e4dd40f607c321a047983e201b5281e5054a0d141e⟩,
⟨2268,0x88436c19a0c803681b00d505d02dc15e0a80528280136096048822010e036,16,0x1b6a33c47928ea220a83dc07e287b21f5e334862e90361f7e3f007e50eb9⟩,
⟨5170,0x364023010e86401800ae0528258110036,30,0x3d90f6418b83fa485611ed19e21e707de0fbb1b7440ac7df8fc0183e48d890f137526f607b012207c321a047983e201b5281e5054a0d141e⟩,
⟨170,0x1b2010e8294082029,46,0x8d9105823f03c343d987b21f5e237066910362864394c0fd933d26944d209a3091f21a0474c7920c30194447983e187c40154310824806cd1f7e3f0075c8e95183e48d8a079415283450789ba934b27c006d40f60244⟩,
⟨507,0x364021d052825811c041,45,0x21602584acc583926024ba25b00e989ef093402d4253005019d22564237896802b650d462c8bb60032005c5be9409281e180457381b504881a1062181ec1696333c8f68fb8246c487860f868d01545054a0d141e⟩,
⟨1168,0x364021d07382c01520a004882380c20490208090032016,40,0x16ca25c05d0821b203e40805ad8d1f26d64cf067882df003e239c096130b25662c1ca17926124c0497493180bd094c01405db1236243c2df4a0a941a283c310c5a58ccf016a005c60f849a⟩,
⟨2268,0x3901a80cc04d01c009004001900b0030010005,7,0x4bc00e8b0724bc497401b00b5⟩,
⟨5170,0x8c81e40d406803301840b0041,2,0x47688fd⟩,
⟨5170,0x1b2008c83e01e006803301940c20580280134082030,16,0xe74272c47e0b65174250c85db121e16fa5054a0d141e285e498c97e9260⟩,
⟨5178,0xd3608241c00690328104070030017009002800c,6,0x3c482ad07bc2c84591870f⟩,
⟨5190,0xd9008c02800f9074039c1b40c90528104070030,14,0x2d70bfb237c42d87290fc01f943a5491b14152834507830093eb⟩,
⟨5170,0xd9008742320f006d032414a065028013c09a04402080b803200c,36,0x56a2a6c43d9432288c50e895112be24c24978312940f15ce06d403a8b4b016a005c24d0d61201a333c8f68fb8246c487874a8c50183e1a3434200aa03d85054a0d141e⟩,
⟨5170,0x1b2010e88141b40af05282600a8041,69,0xfd110382e2484d07c4128447984fc89901536056051703c528642c1c95512c40032333c3950ca8016a40345138e3c13de38e862b805411b826dc67c82df19e24cf06b1896809202b9c0da8e9518a0310c3420244093411bca04940f08a207ec62e81ec169647b47dc068d015448d890f060116fa5054a0d141e176c189400b8c1f⟩,
⟨5170,0xd9008741b40af05282600a8041,52,0x56a2a6c51703c5257a4974a19005411b827bc4db82df1c7433e46788c572678358c4b40490093402d423786251d2a2ed8628001716fa5024a07860115ce06d4122068418862d2c8f68fb80d1a02a891b121e282a5068a0f045103f6317460f81ec⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨3617,0x6c8043a0da06a82bc14a041,58,0x14f006a12d426dc94f09782872169851706d21e4a247c54d88811e481f2c8f3057d12d01f0c84d056d201a2d6c6510e21286e50c822881fb0e1e317482d072a0c4a005ca07860126962b9c0da807504881a1062181ec183e2d2c8f68fb80d1a02a891b121e282a5068a0f0a53⟩,
⟨3328,0x364021d05d8294132028,30,0x680136c26924d206590c3019443ae49ba82440d083ed462181ec183e47b47dc068d246c487884f109a23cc06d487b10d0281e5054a0d141e⟩,
⟨5170,0x364024a10e839c1600a905002440c204d0248104074037012008003e019,18,0x172831e24ba00e024803c7094c0140095140f282a5068a0f057d016a005c60f8431⟩,
⟨5178,0x6c8043a11e06482b814a041,60,0xa1e3c6020692290b1841484f78fd11c7838e840e0c5703f6120c7df860127a82b9c2be843108de3400a0487c40ada30d88068ce72678358c74a8c501f0819f466791ed1f70487891b0c43183e3f04122109e213447980da90f621a040ac7da868d281e3f0034200aa03d85054a0d141e⟩,
⟨5170,0x6c8043a0da06a829409a041,68,0x13de0ad4356804a288c0a800e3812f2544497c58412be24ea49cc939143a276a4e606b08ce7201a25a0a1906251d2a2ed86280b7d0c022b9c03a82440d08310c0f60b4b199e47b47dc1236243c469c43e94130f9602d400b8c1f086211bc68014090f8815b461b109a23cc43408158e211f6a06d434680aa281e5054a0d141e⟩,
⟨5190,0xd90039c1aa0cd06482c0152091,12,0x273034a86b0910f1c72339c8068e9518a0310c6678c1f⟩,
⟨3126,0x364021d06d035414a041,44,0x24e249742418036092001404b41446136e50c8218846f1a0015f42b68c360f9642683e211e621a040ac7108625002e307ca04940f0c022b9c0da82440d0807b07da91ed1f701a340551236243c5054a0d141e⟩,
⟨3617,0x364021d073835c1760a5,15,0x337c84f109a23cc43d88680fbf1f80307ca079415283450789ba81b5⟩,
⟨3126,0x1b2010e836814a041,36,0x1880321c8068968092011bc7750ca308a207ec62e902b1c42394c61b06251d2a5024a078ae7036a09103420fb5188607b060f91ed1f701a340551236243c5054a0d141e⟩,
⟨507,0x1b2010e82bc14a041,49,0x5a525442fec9308cc705404db82378c871944207066481fb0e1e415c62e872a1f8250243008ae700ea09103420ccf23da3ee091b121e183e1a340550a9a21ec42683e5857d0f8847988e9940f282a5068a0f143e186c07b00da9357⟩,
⟨170,0xd90087414a041,40,0x12d01240a1d048324e2497421882a008de340081581fb0afa1f108f3143e23a62a6861b11ed1f6a3ee0342068d0154189460f9236243c5024a07941528345078300935715ce06d40f60244⟩,
⟨507,0xd9001980c204001800bc0580290120080032010,52,0x5ce10c82c70a2e07da3d304e382bf0a3214c828f02cb07bc0074591893c0c7a0c303bd81fe03ea036c9439246160e49c492f926024bc49740e9887b0922088005a8bb6078050886280057002e307c5be940909bc220454d88e5281e5054a0d141e⟩,
⟨743,0x364021d07382b814a036,68,0x1eb447946ca8e531e4a30aca00133d26a4429c8558f73214823309a39348268c1ecc3d90c30194433503e187c41f7e3f007e08eb91d2a48d89ba934b27d8091079211d31aba314090f085a110236e8621046f03f61a347da87072056434038c943311ca2d2c055007507402b9c0da86010c4a5024a0794152834507860f81ec⟩,
⟨1168,0x37c19907503041740b605802b814a0a004e8264122040,9,0x10e61dee23509c288cc26923f007e088e5⟩,
⟨3126,0x6c8043a198052827413208c,28,0x2350394c6780ca318be34146498fc01d723a5491b024423a63574628121e10b4220486808e50154503ca0a941a283c310860f81ec⟩,
⟨1168,0xd9008741c80ae0528278132037,68,0x17ec29643928eff05da49c497092e70ba216304f790a318bc0c785138ab111a833c46808d9517f64e1499e9352092023309a49348268c30d82b90f250ada3f007e08eb9176c18049a5937b15ce06d403a82441e48474c6ae8c50243c21684408dba1884307c0f606330e3250cc3468fb52056434047280aa281e5054a0d141e⟩,
⟨507,0x1b2010e839c15c0a5,44,0x267a4d206788d0518b8328424802e7188411bc0fd868d1f6a36e8383871920563f0075c86252812180457381b5074001d412214331aba314060f81ec243c216844090d011ca02a8a079415283450788fc0b4b⟩,
⟨743,0x1b2010e839c14a09f,27,0x4e107d888d418863dbca1d8fc01f8209106ae8c50243c216844090d011ca02a8a079415283450788fc103618ba07ec60f81ec⟩,
⟨1168,0x1b2010e839c14a089,41,0x1fe0d6c4a1c206126008620a80354096808de1a343d78c441884310c62382560c4a5024300937515ce06d40f6007523a62a6c42d088121a023940550cd303f6307c2b682e7281e5054a0d141e⟩,
⟨2268,0x114072035019809a037014809004001f00c8048018005,5,0x8dc0862088002b86a8⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨1063,0x1b2010e839c1500a5,65,0x427194632a02288f0715063260682846408de23703e19057136e36d416f88d419f233c49a3138326783ebc7d8068d1f803f0475c8625176c48d81e01422002e2df4a04860104883574628121e10b422048fc0b4b206c31740f60cd303f6307c2b68f2505ce43409a58f2423a62394055140f282a5068a0f0490⟩,
⟨2268,0x1b2010e839c14a099,50,0x60896c12f00a742c709681ed6297480f900d16b6328c6540451286e50d400b93bc15ce06d45458a9b23a615b4173905b0f86415c6ea08c8084e09102480d5d18a048786698c5d183e07b00fd885a1102434047280aa281e5054a0d141e⟩,
⟨3126,0xd9008742320f6077039c1b40b6054829813c09804b82380c205a,23,0x118028096c12d00a748068b5b1dd63f4476a0ca8176c005c60f8b7d268021ec2379409281e5054a0d141e⟩,
⟨507,0xd9008741ce0a5,72,0x1eaa33c072989b705be33a8195143402b6316461b0bc708360548583929124fc497892e82a00862125c23788dc0f86415c45e0dd411901b3421384901e4a15b41738cd318ba40d839501fb1696189474a8bb6246c006400b8b7d281218049a58ae7036a0e801220f2423a62a6c6ae8c50183e07b090f085a1102434047280aa281e5054a0d141e⟩,
⟨743,0xd9001900c205a01800a4040019,21,0xdf250e2c1c930125d03a621ec2488220016a2ed81e0142218a0015c00b8c1f16fa5054a0d141e⟩,
⟨810,0x4a00ce03801800a4048008,3,0x19240ff01f5⟩,
⟨1063,0xd90087414a036,32,0xf5e334865107c3183e4dd442d088120563ef0868046f05ce1a347dc0b3123da07ec91b121e15362394055007515ce06d43009409281e5054a0d141e⟩,
⟨1168,0x1b2010e86641920a5,57,0xe531d4431687838fca1d723a547e293461b6a33c499e93481e4a50ec621046f05ce1a347dc0b31153601d457381b50c02502462e934b1e48474c7f088d4270a4d247e00d5d18a0307c0f6085a11023f04122102b1f7847b40fd9236243c434047280aa281e5054a0d141e⟩,
⟨2248,0xd90087414a096,82,0x7868ea60d74394c0fd012a00a433fc4b404901856256484d015b20ae3f844db8db511a833e46789385275a4cf451388cc26944d1c9a4934818aa34147e00fca1f823ae43128e950032005c9f602441f8a3c94a1d8c4208de0b9c5988a9b00ea2b9c0da8601281231748158fbc1aba314060f885a110207b0868134b1e48474c47280aa281e1aa0213868d1f7047b40fd9236243c5054a0d141e⟩,
⟨492,0xd90087414a049,76,0xd5e41c09ee86ac27084e0864b08d515622fec2e685cf022a25a84bc012a1f803f0475c8bb6002e2df49f60fc91f90109c84d0ca20b1c2974545856d136e50e47298ca311903a541220f252876310823782e70d1a3ee05988a9b00ea2b9c0da8601281231748158fbc23da07ec91b0d5d18a0307c90f085a110243409a58f2423a62394055140f282a50680f6141e⟩,
⟨117,0x6c8043a0a5,31,0x324c2480f0712d007b023782e70d1a3ee059891ed03f62a6c8e988e50154091003a8ae7036a3f0075c8c1f246c4878a04940f282a5068a0f0601⟩,
⟨170,0xd9003000a004101b80c0052024010007c02200c,7,0x80459001ac229a013000b8c1f⟩,
⟨170,0x1b2006d032414a099,87,0x41bc830114220223fd85b10b1e13de1bec37e0b8406962e901569271285e4a7c94f12a40b4c1bd439506e620563ed434680aa073401884db910f1f8a3a845218a4414ba3ca8a080a8b070a14c848f9433153643404408f240afa14e83e591e60ada1f0c84d0ae7068e32846510ca308a2234077f0e171a0c324c7838c491f803f2875c8625176c48d800b8c1f243c2df4a039409281e5054a0d141e0c024d149ed0075⟩,
⟨437,0xd90082429006703081680a00490220090018008,7,0x28b84bc00b80434007400b8c1f⟩,
⟨437,0x36f9b20104881435014807202bc15208803201840b40500248090018008,27,0x3fd85b10d1f130e2d6c10e094912f028b809581b5160e2c785db0017183e48785be8fda1cb6501ca04940f282a5068a0f0e95⟩,
⟨492,0x1b2012586a01c80c805602a41200880308104048020,41,0xa2e12f0012410d812c164206d45d202ad285e0184928925024ac4ac8373072a01fa03f0a08102b070a50cc54d90d011022ed891b0b7d009a005c60f8395068e501ca04940f282a25a0a0d141e⟩,
⟨507,0x1a6c06082840ca050024810404802000f8074022005,7,0x78019812c010a013405b0060⟩,
⟨580,0x6802c01400920440120074022005,4,0x2562086c017804d⟩,
⟨135,0x1b2012508201c006802c0150092041010007c03a011,23,0x255051700870ec81d840d6021c24a24ac4971141528345078026839515ce43d82be87c423cc018000b8c1f⟩,
⟨135,0x36400c80528284132028,53,0x21c2564252401982a2010c2c209358087025609100fd8b5b1506347c0300679199c15b4299109a1df03bd448891e621ec07b06240fb51f701a343128bb616fa18049b4807511a0013400b8c1f072a0d1c70b9407281225a05738efe281e5054a0d141e⟩,
⟨507,0x1b20048014009204502080a4048020,15,0x8040db812c00d6013400b8c1f06ec0d1ca039409281e5054a0d141e⟩,
⟨1063,0x3640111030814009204101800a4048008,3,0xa701009252⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨135,0x1b200640294142099,25,0xef521ec010407e842706ec021c1ca804d15ce0d1c4680efe1c2e189400b8c1f280e5024a0794150c0225a0a0d141e⟩,
⟨1168,0xca05802801240700300148090010005,5,0x1289256a07f808d06b6⟩,
⟨1708,0x6c8029206401b80c0052011,12,0x12c4a2458392b525602ed800b8c1f16fa5054a0d141e⟩,
⟨1711,0x36400a505001840b00500248104052011,43,0x564955831212a82c2010b021a0d5812402e681150f882ac48f30d95058e0b7c02081ac01fa06e021381fb0d660dd87e08eb90c4a2ed800c8b7d2812503ca0a941a283c18049a880750740013400b8c1f⟩,
⟨492,0xd90036814a0990308140082011,35,0x28cc5308a4b15163c3068911e61946426868281ec192431207da8fb80d1a1abc3129422282a18049b48968283450785418c93010e02a875c934500ea307c7e003a0⟩,
⟨437,0x3641af206402941320610280100050011,66,0x9601b504362e90959142f25c64b8897081bd0b9e14c82c70b5b0a74297468f8459194601845fd8fe11a0a1b9881588d511a831207da8fb80cd01a347e08625176c48d8a04860126a24da49c084c71506324c0438eb9268a01d47e0004d12d0005c60f84de15362c0c42d088121a0503ca08143311ca5054a0d141e⟩,
⟨437,0x6c801b40a504c81840a0011,39,0x192010e01f60d6e2c1c928029c25644a1807e80fc06f206d45459433153623940f6004d074018945db0017281e2df4a0a860112d05068a0f0a831926021c0550eb9268a01d460f8fc0⟩,
⟨445,0x6c801b40a504c81840a0040,71,0x5180608eff16b649289388d1f25c21a343950cba0b9e03e88158a4317f6439845e0dba0b1c291046a88d419e2297471a8a8b10b450cc5818a9b21a022044728fc1176c006400b8b7d0c024ce89b4938112d02a0c649845118be329865187c3186015b46508d0518840d1c0da940728124d1403a8eb91f80021c0550c1f281e5054a0d141e⟩,
⟨492,0x364020506602d80d005e02d01600ae05002480f805c02d014009002c00c,8,0x8521fe44a4829e0f865054a0d141e⟩,
⟨492,0x6c801b40a504c81840a0028,81,0x131210be4aec5ef099413e00ac84a288fe0de024802de85a60b744ac095e929e03d8163838786e614ba1ca8a080a8b2056247ca198a9b21a0220409511e6136e2d6c57c82df19f2347c62b8d8d1f6a1a103468625002e180499d136912d02a0c649845118be3298651909a0f9615f40de87c3186015b46508d0518840d1c0da940728124d1403a8eb91f80021c0550c1f281e5054a0d141e⟩,
⟨668,0x364024b06d035816c058028012408203e0148090040016,24,0x3ea4a1031984240e1e1e282d30a5d0406124054586a0123e2a6c440940f0f961f0ca0a941a283c014800b8c1f⟩,
⟨437,0x36400da05282640c2050,41,0xa3314c2292c5458f0c1a24479814e01ec0afa06f42b687c3213432846518451186034146210347036a1894a1114072812503ca0a860112d05068a0f0a831926021c0550eb9268a01d460f8fc0⟩,
⟨437,0x1b2006d0294132061,51,0x14d450e857d040647984728b310a743eb8299056d0d5001483668dab0f86426865086841f761dcc4b90c301a0a33e462f0c42136e27bc1a3896a12d80e540da8fc01d72189400b8c1f280e5024a07941526744d1403a89682834507804380aa⟩,
⟨170,0xd90036814a099,18,0x5198a6114962a2c7870f0c1e242b9c0da8c93010e02a87e00eb92844307c9a28075⟩,
⟨437,0x1b2002a8124082037014809002200c,9,0x63600b004ac14600b8002e307c3e58376⟩,
⟨445,0x6c800cc049022010405202400a0044018008,12,0xd6c2c3004d002103602ed800b8c1f16fa5054a0d141e⟩,
⟨492,0x1b200528274132060,47,0x289c0d609b204023f2459889dc1f5c36986dd0ef31b283f043128601265c4e7c7e20cb723564e1c12b03760d1a324847282c7068e3108618109a15d0474c05513451d72307ca0394091dfc503ca0a941a283c2b9c9a88075⟩,
⟨445,0x6c8012006602481040520240100050018008,14,0x49701fb013406f40d80017183e0d1ca039409281e5054a0d141e⟩,
⟨445,0xd900294132060,63,0x457c4d389ef136e289c1d081ab012604c835602020402252435b8b20037a02d86d1853203d828d40da82c706ec0d1c3468c4204ac2a0c7e20968192430c06498cb721341f1077f0ae815ce3f0075c86252844005c60f940728121804997134526a24e1c9cf8075235623948e980aa281e5054a0d141e⟩,
⟨492,0x36400a50500264052011,19,0x1abc1ca88e5037a2a0c4b40c9419263f008e980aa281e505475c934500ea307ca0d141e⟩,
⟨507,0x36400e10528280132029,66,0x5eb08fd17e415d42a0853221aa080c9450f4d1f922cc4a2208641f5c15f471a087a1c6a1dcc6dd056d19f633c83e18ca118be30c06828c42068e07b035980520d9a3f287e08625002e504ca03940926744d449f908e521ec25a064a11d30154503ca0a941a283c2be457e8aff037a3c446498eb9268a01d460f8fc0⟩,
⟨652,0x6def2ec0f804801c80c205002080f80700300100074018008,8,0x11fa15045d092a2285e495092b01b7⟩,
⟨652,0xd9003e01c80db05b02400c8061028009004001f00e8058018008,33,0x93b146a00781ef842424d849a83c08088070a0a305b48b1e28442ed890f0b7d0f960d1ca0394090afa1f0c05b0017183e151c47291d3281e5054a0d141e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨652,0x36400e1052828013201d,48,0x70a0d300428b20051818943008f111f7011443e587c3192423942b68ca1009a005c1ca896819280b1c1a3868018be3414624068d15f206f46498eb9268a307c7e001fb267443d88e980aa280e5024a079415283450789a88075⟩,
⟨507,0x1b200708294140099,84,0x24a649d00d3834b13d44ea48f8901e206a41784d990d613b8347c7c20f3d1e8236988158ffd1de636507a6853205180b1c026857d068e15b43400ca11950329862f84510f8634146490c481f6a3ee034681fb15fc2bfc57e8af91f943f0491b0017243c501ca04860126744cb89a8936927024e7c9e713f211ca43d80de89681f8832506498fc023a6503ca0a941a283c3ae49a28c1f235602a89c38075⟩,
⟨492,0xd900294140099,21,0x1ec068e1a346210c92186042688f301fb1d72307ca039409268a01d48e980aa281e5054a0d141e⟩,
⟨507,0x6c802220a8020809003a011,15,0x26849e1286005e08049291251071e013034694152834507800b8c1f⟩,
⟨652,0x1b2005682a014a099,47,0x26a04a0801e24d80a543690fbd0e0e4e7c6d1932e00ea02d80d4056d1df0457c4db839a143c06f451381ac03f62394312838f0c02013034680600a643bd487b11d30154005c60f83471c2e07b0a039409281e5054a0d141e⟩,
⟨652,0xd9002a014a099,40,0x13503f147e48fae0518289c8af89b7073428780d601fb00980e3c34686250c024e7c47281bd1b464cb803a80600a643bd487b11d30154005c60f83471c2e07b0a039409281e5054a0d141e⟩,
⟨668,0x12507301d80db068033418808c,4,0x22c626a04d509dc⟩,
⟨670,0x6102680f004001d0088038010005,6,0x929926d034803d41cd0060⟩,
⟨844,0x21c08003fc1e00ed072036c1580a5,8,0x23a2435881a90341f943f049e713f2⟩,
⟨135,0x6c8014a099,77,0x90716c417385d08ba425c450bc93592700a9603d41cd09b705380d308d90eca16d24f8c9bc11f722284510808900e201a347c6670fb51f700a307848a831a0c32882a3909a1b4614c862491e6068e3bd448a89141222021c77f0e1703d806f487b08e523a646d80550fbf1f803ae45db1236002e307c90f0b7d280e5024a07941528345078300932e268a4da49cf8075⟩,
⟨170,0x35e99a206d82701300900308134082005,8,0x86152c25d804b068e501c2378532⟩,
⟨445,0x1b2006d82841380980480134082024,29,0x932011600cc017926b24be497804e07c402462ba057380aa0a64508824d10f623a6012c1a39407002e307c2379409281e5054a0d141e⟩,
⟨445,0x6c803b01c807c036c1a00c906202841300900440134082024,26,0x4f78ce3024c34a41cd04bb1de42b9c7a78f4b037a0d1ca110017183e501c2379409235646d887b11d3281e5054a0d141e⟩,
⟨445,0x1b200ec07203200f806d83401920c4058028413008c0440134082024,13,0xd2918ca3bc86798e27037a307ca079415283450788d591b6⟩,
⟨170,0x6c801d20db06803241880a9052823009a041,74,0x5f84510ada12787650cc2010043e087f0bfb1f0835c40e3109a0f88012c5740ae70a8e0d1c055053219e836500de8ba316d24f8c9bc11f723de4048807100d1f6c35307d68fb51f7e3f007e08eb90c4a2ed891b03c02844314090f0b7d280e180499d135127024e4c9d80075016a005c60f849a08de021ca048a9a236c43d88e9940f282a5068a0f0fc8⟩,
⟨492,0x1af4cd1036c13006802681040520240100044010005,12,0x146a00f40969261003a4a20942809a00c402d424d046f⟩,
⟨170,0x36400e906d83401920c4052823009a041,36,0x229e34a40de8c6518a833cc622034703d83eec1100fae0d1a02a831283c02844314002b8017183e501c300933a27264ec003a846f010e5024a079415283450785ad8fc8⟩,
⟨435,0x36400e406803041500a5048823009a049,24,0xd006cc197033018a83eec7d7068d0c4a180499d007500a011bc0439409281e5054a0d141e0254005c60f83a0⟩,
⟨435,0x36400e9068030414a0910460134092041,24,0x15ce00e0713832e18a83ed80d983a00c4a180499d00751f90014023780872812503ca0a941a283c04a800b8c1f⟩,
⟨170,0x1b20074836c1a00c4052823009a041,30,0x4083a324bc007000e8062068e06cc095005012d002a83128bb607805088a0380b508de021ca048017183e2a6887b11d3281e5054a0d141e⟩,
⟨435,0xe405a026812408202400c8048022005,9,0x810746497800e001d025402d40258062⟩,
⟨445,0x358c1c80d404401d00d006483101520870100044018008,8,0x3561dcc4f78d1f19c633586950c4b⟩,
⟨492,0xd6307203500e80680310130087039016809a0410120080024011,26,0x53838f0d1a06f40979253003a498092f01de150633844b401b300c4012c6280b7d016a005c24d046f2812503ca0a941a⟩,
⟨652,0x39019007403401920c40608244118087,6,0x7110cf319e431946950c44⟩,
⟨844,0x36400db058829412208c0268124082008,23,0x14c80340d940368244434207731f823ae43128017183e5024300935100ea021c87b11d3281e5054a0d141e⟩,
⟨844,0x36400db068029411804d0248104020008,22,0x57380381c4e0cb862a034c0c4a180499d007521ec474c1a394072812503ca0a941a283c04a800b8c1f⟩,
⟨170,0xd90036c1a00c4052823009a041,29,0x50069825a0146034703d802a887b11d3153418945db03c02844005c60f94070c024ce89b4939300ea11bc0439409281e5054a0d141e⟩,
⟨844,0x1b2006082c414a0910460134092041,37,0x56d1e4e07ac2960532040001a0598886403683eb843d0e351c5624443420fbb0ee63f0475c8625176c504c5be860126a201d4028046f010e5024a0794152834507800b8c1f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨1060,0x1b20068030414a0910460134092041,22,0x57380381c4e0cb862a034c0c4a180499d00750740014023780872812503ca0a941a283c04a800b8c1f⟩,
⟨1060,0x1b2006d03401900a5048823009a041,42,0x35b01fe014e1d383468fb50dcc01a8943801d24c0497806a9410096e2a2ca198a9b110243d8212012a00a025a03128bb6078050886280b7d0c0202d400b8c1f093411bc0439409281e5054a0d141e⟩,
⟨1113,0x364024b06803241880ad0528244118041,28,0x16b6037843d8d2a15ce31947138cf318a81d383468fbb1f6a005c99d139300ea11bc04394091888307c4408a9b281e5054a0d141e⟩,
⟨1113,0x1b2012583401920c40528244118041,27,0x2cc41738fae15ce38a834207731c4e33cc6790c5d2056116454d90d00c024ce803a846f010e5024a079415283450786220c1f⟩,
⟨1168,0xd9009281c80d0054029412208c0340134082030,36,0x1ea151c0ee832e066049849358c5425104a147dd820504403eb834686250780508862800570c024ce803a80b5002e307c24d046f010e5024a079415283450781d010f6⟩,
⟨2248,0x36400e906803241820a90528244118041,32,0x9060e0c57385880f5c389c197033018ba317c9bc0c541b1e40387db0fad1f6a307c91b1413243c180499d007508de021ca04940f282a5068a0f03a0⟩,
⟨442,0xd9003401880a5048823009a041,47,0xa540dd09ef00d013a062f031e065c0cc06798c540e9c1d647dd822009203eb834688c81f902d6c14610f608b2311021203a00780508862800570c024ce89c98075016a005c60f849a08de021ca04940f282a5068a0f00aa⟩,
⟨447,0xd9003241820a502080c402200c,65,0xf841eda3dbc3e787af15ce15b45170451097206fc01e81c701020170931942f17402e905b1137823ee4048808900e201a347c7ed087d18963ed47dc07610eaa0e201c2838f0ee63f007e08625176c48d8a09921e16fa396ca038e950c024da49c08075016a12680258017183e11bc0439409281e5054a0d141e⟩,
⟨1060,0xdbde5d81f0090039018409a0410180080032005,12,0x97202045d0925f285e494892b01b70734012c0310347⟩,
⟨1113,0xe403841ae0d00648310110087,3,0x34a4672114b⟩,
⟨1168,0x36400e906d03401920c406082c01520a5050024009a041,52,0x19503b2869490f822923e1072b0d7108b242685740ae708482da49f1937823ee47bc809100e201a3eb47df8fc01f823a545db123618a048785be860127024e4c03a846f010e247c0df8062002e0d1ca039409281e5054a0d141e1f703ed46258c1f⟩,
⟨2268,0x1c80d403a01a00c906202c0152087,4,0x19ac347c6950c4b⟩,
⟨1060,0xd9003681a00c906203041600a9052824009a041,50,0x45926b1562497875091490138395829907c408b23d3c5740ae708482da48fb84902024403880688dc1f943ae474a8bb6246c48785be860126d24e4c03a849a08de021c48f81bf00c4005c1a394072812503ca0a941a283c3ee06258c1f⟩,
⟨1060,0x6c801b40d006483101820a9052824009a041,27,0x497c0ef1252150606f46708fb6084818049b4939300ea02d424d004b08de021c0310347280e5024a0794152834507800b8c1f⟩,
⟨1113,0x668813008a03901a80b004d02080c00520240100048022005,10,0xe812f24bc029c0ef00b50934012c2378062⟩,
⟨1168,0x6c801d80da06803241880c1052824009a041,70,0x3150b8908a0110c83a10fb15d02b9c5b1015607340e6c58f0b07035606dc01e81c7025e2e9092a1261003a4aa8a178fbb25104a14942128a1f5c02687e40b5b19c22a0c22c868d084806fc48f8625176c48d81e0142218a0006490f0b7d0c024e4c9ed0075016a1268025846f010e01881a394072812503ca0a941a283c005c60f898d⟩,
⟨1113,0x1b20d7902600d005a02681200820300148090040011,29,0x95e007a04b496a1261003a4a2094284c010f6026822c8bb6078050886280b7d016a1268025846f2812503ca0a941a283c018800b8c1f⟩,
⟨1113,0x36400ec06d03401920c4052824009a041,53,0x6fc05562d88a178ba0174213005b480e60dea47dc3731012202240347da868d08b23f205ad941003d82a2c1c294331536220487b0490131a18945db12360780508890f0b7d0c024da49c9807508de021c0310347280e5024a0794152834507800b8c1f⟩,
⟨1113,0xd9003b01a00c4052823009a041,56,0x1f083dcc84d0abf0ee614602b68ae8052e06b804981dd01ac076487b126d24a2497854d942f003e00740d98077025425a022c806200960d1c0dd00aa1f803f043128bb6246c0f00a11121e16fa501c300938100ea02d400b8c1f093411bc0439409281e5054a0d141e⟩,
⟨1168,0x36400dc064829412008c02a0134088041,38,0xee839a0a3006dc6ca81bf0a6443d814b8a9b145c00f4936925124bc007c00e806200960d1c7e08eb90c4a501c300935100ea02d400b8c1f093411bc0439409281e5054a0d141e⟩,
⟨2418,0x6c801b80c10528230038010,12,0x1b2a0cb82990fc11d725024a079415283450789a88075⟩,
⟨3126,0x36400d806803241820a50488230082028,14,0x6978c651190363c342068d282a5068a0f133a272601d46220c1f⟩,
⟨3126,0x1b2007203701b00d0064830414a0910460134088041,28,0x1c4831505738fbb00703eb811006cd186c25c831283c02844314002b8017183e180499d007508de021ca04940f282a5068a0f03a0⟩,
⟨3271,0xd9003401920ba0528244118028,12,0x18ba40ac6c78fb50d081a3460f94152834507899d0075⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨3126,0x6c801a00cc0628294118041,50,0x5ad8d2f040a31949438cf324c03eec01e8fae04401b343500cc7145c2a6c868088121ec30d86220490223e294c88c11171f863f144a08625078050886280057002e307c300933a270e4e4c03a89b7093411bc0439409281e5054a0d141e⟩,
⟨3273,0xd9003401980a5046016c088041,35,0x265815902b6072625a021210f6153602a85c20fae1f7a01d47e48459257e0078031062500960d1c0dd0c36136e501c05a846f010e5024a0794152834507800b8c1f⟩,
⟨3273,0x6c801a00cc0528230088041,39,0x40440f604b71992020492f001d0c4a2ed81e014220c024da49c980b5015440c09e7004b08de021c03103470374501ca04940f282a506800b8c1f1f5c3ef403a8fc908b230d84db941e⟩,
⟨170,0x36400d00660294118041,36,0x153643d80f60424202225a00950cc91f5c40c07e48fbd068e11640dd00aa186c18945db03c02844005c60f94072812503ca0a941a0c024da49c993ce00ea021c4db941e⟩,
⟨442,0xd9003401920c405602a414a0a00488104038008,45,0x43105ca1eb892e90f603bc4340541858810fa40ac69493780ada31746328c5f063c40387d68c7618ae237034206cd246c504c90f060126744da49c98075016a005c24d046f010e5024a079415283450786220c1f⟩,
⟨442,0x6c801a00c40560294140091026811408201c,34,0x3b98cfb014e31945418d2a19c23f207d7068d037431104b4012a025e01503128bb6078050886280017183e2df4a04940f282a5068a0f060126744e4c03a8087⟩,
⟨492,0x36400d006483101580a8052811007000c,27,0x3ec541925e19c200747e402201f5c1a3431283c02844314002b8601272601d405a846f010e5024a0794152834507800b8c1f⟩,
⟨492,0xd9003401920c40560294140091022010403800c,46,0x92e82e5078e10c43d710f621a02a0c2c4087d205634a49bc056d18ba319462f831e201c3eb463b0c5711b81a1036681ec188848d8a09921e0c024ce89b4939300ea02d400b8c1f093411bc0439409281e5054a0d141e⟩,
⟨442,0x6c801a00c4056029414009d048813408200c,52,0x157e3e1035107730d0011c87b98c5c213415b457403d421ec2a6c57383a301ac0764080942f24bc0070011001d00a025a00f601ba1f803f043128bb6246c0f00a11121e16fa180499d138100ea02d423780872812503ca0a941a283c005c60f8557⟩,
⟨170,0x1b20068033014a041,86,0x2e00b6211222e845d20bf2285e49dc94f02e305ca10c486a07ae1e72404828790f60b1021f48158d1f174650cc2b68c5d18c4317c18f0b69184e31d862b91f726f440c03420cdd1a4a31ec3668e98223e46ac6220fae2230445c7e18fc5037436a42ab8db61b4c36e816f80aa1f803f287e08eb9183e2ed891b1413243c2df4300933a265c4d449b4938727264f389f9007508de021ca04940f282a50684db941e⟩,
⟨442,0x36400d1066031414a08d,28,0x23cc50cc84d0e4d199c47c868f8c871c763eb86d70da61b743a5460f9236243c5054a0d141e265c4da47e291121aa43f0c9c38075⟩,
⟨492,0xd3606a01e40e807203801920a90490244110087,11,0x4798a19909a1c9a33388f90d1f190e1a10366921e⟩,
⟨442,0x1b20066031414a041,63,0x49c4214125d086415cc1700a2e0da42a6c440856d21ec3c986c98d9512e414c801c070704403eb834681ec13de2b9c71d0e3b074012400dd0a531aa4444888c11171f863f144a08fc11d72189474a9236078050886280057002e307c300935126d24e1c03a846f010e5024a079415283426dca0f00aa⟩,
⟨1060,0x6c804960f005682940c2041,52,0x17ec510c5d188ff17f61f0c5d08b650b5c036c36106c116b64a88943942f01bc4984930126305ce21ec17006d20d402a6c4408bb6246c48785be860127cc01d424d070704401a347da846f010e5024a079415283450781e0142218a0015c00b8c1f⟩,
⟨1113,0x19d00c80304160091046022010e01e,5,0xcf118b80cc02b683a0⟩,
⟨1168,0x36400f007002b414a091046022009a041,42,0x1970cf101ea120c3aa926b24e216f092f125d03da116436e87c423cc43d821202200d1a3eec7da87070c4a0f00a110c5000ae180499d0075016a11bc0439409281e5054a0d141e002e307c1d00ae7⟩,
⟨2173,0x4700c204d020808003a005,2,0x7a8547⟩,
⟨3126,0x11e030813c082037010007c034019,4,0x81a15f4218858c⟩,
⟨3273,0x1b2012504641580a504882301100610278134082037,32,0x205638c479384590ada30d8287852c065c14c843e926b24e2497892e8fc11d72005c60f860126744d4403a846f010e5024a079415283450781d010f6⟩,
⟨3328,0x364026708c03801920c406082c41580a5048823009a041,48,0x1eb425c82990bf2146621f424a0ce40404080c6958a591f902cc454181e0007a3eb807d8220019e034071586840ee618945db03c02844314002b8601272601d405a8017093411bc0439409281e5054a0d141e0740311060f8ae7⟩,
⟨3273,0xd9009281c00c906202b014a091046013c09a041,47,0x2e845b49012285e47dc0f60fb8258633b434682b509722a0c027805400940a8006601ed08b2340066487c423cc43d874a8bb6246c314000b921e16fa180499d1369272601d423780872812503ca0a941a283c311060f8ae7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨3309,0x36400f007003681920c005282440b404101e00e806e01f,37,0x1ec1f7040483a70a870b4c2d94951142f11fa23f09309263079003302be8e95246c48785be860126d201d405a80170934311060f887b08de021ca04940f282a5068a0f0ae7⟩,
⟨196,0x6c804960f0070032414a0910268104078037,41,0x1ec1f7040483468a8701ca2d9492f88fd11f850bc93600c4018a03d428c8ced1d2a48d800b921e16fa18049b480751888307c440891f1516474c43d8a9b08de021ca04940f282a5068a0f0ae7⟩,
⟨197,0x67404960e003081600a004f02680f00700360100078032005,14,0x4fb814d0b9a1024971125f24ae49ac936126a0a9603d428c8019⟩,
⟨3309,0xd7969b04961a808c03c81c00c905c0298130092048823810e06102c00e004001f,20,0x2c0403c67201ec14ba114433f06840d1a03e41e180e50032487805a846f2812503c00b8c44⟩,
⟨197,0x6c801980c90528244118041,56,0x10be23fc4e385cf0b9a4b8c987125f24ba33b42c600c519a42f783e187c401881c3c62e872a10f62a2c8158a9b21a022048e98cc9092027bc8bf0ae71c74311071d8e3c1f803a5491b0017183e18049b48075136e126823780872812503ca0a941a283c289c05501ba⟩,
⟨442,0x1b201258260120061028010404000c,18,0x9299260036e0b801c28a9b1102012c1a39407002e307c2379409281e5054a0d141e⟩,
⟨442,0x1b20070032414a090046014009a041,63,0x40485d08e4c1ffa2da48f90f27163c2d2c6c88fb80a3015b425c8b070a641a3403e8081025e21f47e3925f003a49aca17925224a2494092b01b721341f100df91e621ec06e85738fc11d72189474a8bb6246c48785be860126a201d405a804b08de021c0310347280e5024a0794152834507800b8c1f⟩,
⟨1168,0x1b20068832414a090046018409a041,32,0x24d6494407a8547036e14c80df8d9521ec2be857a8b031f823ae4300935100ea012c237808700c40d1ca039409281e5054a0d141e002e307c0dd0a27⟩,
⟨3273,0x6c804940f00648294120060028013c09a041,62,0x39e0b420e4822483878b6207be47dc7dc05b116961a34223044b12bc2c1c10081c7007a0204096812f17484bf895112d224be0074a17925424a449449281256036e42683e201bf15d043d83128bb6246c48785be8601016a12684c6804b08de021c0310347280e5024a0794152834507800b8c1f⟩,
⟨197,0x36400cc0648294118041,38,0x517003d025a497c00e925224a206dc1c28a9b1102332424809ef228a45040dd006200960d1c0628625280e180405a8017183e26dc24d046f010e5024a0794152834507851380aa⟩,
⟨442,0x6c804960c8052814009a041,37,0x68d0d6c3ed458386e6043401a8959801d008c498092f125d01aa504025b8a8b28662a6c8e98625176c2df430080b500a011bc0439409281e505409509682834507800b8c1f⟩,
⟨1168,0x6c804ce24a070834414a08c026812408200d,49,0xecf19d447bc72a934c269a3ef0a18902b103620947b990571e703e108c88f59231c3650629034c0a580cb84b90532068e01a00310fc01f823ae474a9236002e307c90f14072812503ca0a941a283c4ce89a8938100ea43d83e2109a⟩,
⟨1168,0x364024a070834414a08c0300134092041,50,0xdb834c0ee63e108c90d950a643dcc7b682970ada0e8c0ee810124da494492f001c003e0074248109a15d03f007e08eb90c4a2ed81e01422280e18049a8938100ea02d424d0a2700a011bc0439409281e5054a0d141e0254005c60f90f6⟩,
⟨56,0x1b2012503841a20a50460134092041,23,0x14c86ca803815f42bd42480fc11d721894300935100ea014023780872812503ca0a941a283c04a800b8c1f⟩,
⟨56,0x1b200660294118041,48,0x1a3e3338621834c16b61a341a3821b022801889599287003a498092f125d03b2129884d07c415ce479801c10f6037404a80280968018a18945db0b7d280e4da403a80b508de021ca04940f282a506800b8c1f136e507851380aa⟩,
⟨197,0x364024a066032014a041,75,0x28f44e589cd07c20ac855f875513203e10223047213de3dcc84d0e40029c15b45740ae709420e8c0e381dd01ac0764080942f257e496092f001c00440078010001d025401404b40fc01f8218945db12360780508800c921e16fa18049c080b5002e307c4db849a08de021ca04940f282a5068a0f0a2705be36b86d60da60154155c6db132e00ea36e801c10f6⟩,
⟨334,0xd90092813006102781340880410120080018008,15,0xad417012bf24bc007800e80b508de5024a0794152834507800b8c1f⟩,
⟨844,0xd9009284100e005802941400500278134082008,25,0xf8417f651002e8856d13f227140f682e024bc4b887e00fc1281e5054a0d141e0c024e0403a808721ec2b9c3e211e6⟩,
⟨1138,0x1baad9004a02020be05b82c01580a504b02200f006401c00c004c008,27,0x2da45d08b1e1d92347c33f068d092a07d47df8fc00c4a307c5db1236282648785be936900ea11bc0439409281e5054a0d141e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨844,0x6c804941180660294082008,84,0x22082fd85d08ba316ca22944e68b8114760f7c3aa8472250c4c6ca1792e325c24b9c2e88bfb1f08510015d056d088c1140225844308a212e44c809f9138a07b40e381de05c03f007e08bb6246c48785be9381016a12682379409281e5054a0d0d3721ec38f03e2109a23cc04bc096814e15ce0b7c04386010c4a005c60f92be069827bc71d0e3b018a36b06d70da61b7400e09970075144e02a84db941e⟩,
⟨1138,0x16007002000c205b028013c09a020,3,0x17444fc89c5⟩,
⟨1168,0x364016007002000a80500278134040019,6,0x4fb85cf145c21ec2390ae7⟩,
⟨334,0x364024a0660294082008,50,0x5d18bf616ca3e1447f88fc17f61240971925f24c60d30096814e1f803f043128bb6246c005c60f921e16fa18049c0846f010e5024a079415283426dc51382df1b5c36b087b0e3c15ce38ec4f78e3a018a02a86d30dba00704cb803a941e⟩,
⟨844,0x364016007002000bc0500278134040019,4,0x95e173c2480ae7⟩,
⟨197,0x1b20125033014a041,65,0x2a0056a497c95f12e325c40d302c60bfb0ada3e106520d7102c047bc895100f201a347c6670fb80d1a013c02a014e21341f104f791e615ce38e871d80c521ec3f007e0923618a0006400b8c1f243c18049b4938108de021ca04940f282a50684db941e144e0b7c6d10dae1a6e36b06d30dba265c01d40550038⟩,
⟨56,0xd90033014a041,58,0x42f88ff11fc173c971930e24be49746768cd217bc1f0c3e200c40b1821ec38789ef22fc2b9c3950e3a1c7638f08158a8b0a3206e854d90d01102474c06285571b6c36886d30dba0070289c055049a1f803a5460f92360c024cb89b4807508de021ca04940f282a50684db941e⟩,
⟨170,0xd1f07002000c10528274122040,5,0x8d51c3a38d47e00fc1⟩,
⟨196,0xd9004402000cc052814009e01c,28,0x5fc0690031004b068e02a828c8532002e307ca038601270201d42378087281226dca19885a110243404728038281e5054a0d141e⟩,
⟨196,0x6c8041810006602940c204f,32,0x1ed8237c46a8fbb0dcc14fc2b680f50a7403107e00fc1002e307c300938100ea216844090d0281e5040a1988e500705054a0d126c24a426e44db941e⟩,
⟨196,0x364020c070033014a04f,21,0x9c3092017385fd80c4137218044db887b15ce11bc04394091536239401c140f282a5068a0f12e3⟩,
⟨197,0x1b2012585801c008002c014009a020,13,0x58e145c14644e1854b0b9c173c54d940f282a5068a0f0ae7⟩,
⟨334,0x1a9a125864019e0c104381840a204d,15,0x33ec62f0e251c6a31101a38968073425a851394072812503ca199415⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<81 then (if page<40 then (if page<20 then (if page<10 then (if page<5 then (if page<2 then (if page<1 then 0x7e00f801e803c007600e801c8037006c00d401a0033006400c4018002f005c00b4016002b00540a780148028004e00980128024004600880108020003e007800e801c0036006800c8018002e005800a8014002600480088010001e0038006800c001600280048008000e00180028004000600080008000 else 0xfe01f803e807c00f601e803c807800ee06cc03b007400e601c8038807000de01b8036806c00d601a8034806800ce0198032806400c60188030806000be017802e805c00b6016802c805800ae015802a805400a601480288050009e0138026804c009601280248048008e01180228044008601080208040) else (if page<3 then 0x18002fc05f00bd017802ec05d00b9017002dc05b00b5016802cc05900b1016002bc05700ad015802ac05480a8014e029805280a40146028805080a0013e027804e809c0136026804c8098012e025804a8094012602480488090011e0238046808c011602281220089011002180428084010602080408080 else (if page<4 then 0x202040007f80fe01fa03f007d80fa01f203e007b80f610fa03d407a00f201e203c007780ee01da03b007580ea01d203a007380e601ca039007180e201c2038006f80de01ba037006d80da01b2036006b80d601aa035006980d201a2034006780ce019a033006580ca0192032006380c60186156006100c1 else 0x282050009f813e027a04f009d813a027204e009b8136026a04d00998132026204c0097812e025a04b0095812a025204a00938126024a049009181220242048008f811e023a047008d811a0232046008b8116022a0450089811202220440087810e021a0430085810a021204200838106020a04100818102))) else (if page<7 then (if page<6 then 0x30406040c0017f02fc05f40be017b02f405e40bc017702ec05d40ba017302e405c40b8016f02dc05b40b6016b02d405a40b4016702cc05940b2016302c405840b0015f02bc05740ae015b02b405640ac015702ac05540aa015302a405440a8014f029a05300a5814a029205200a38146028a05100a18142 else 0x38c07140e201c3038407040e001be037806ec0dc81b8036e06d80da01b2036206c00de81af035c06b40d601ab035406a40d401a7034c06940d201a3034406840d0019f033c06740ce019b033406640cc0197032c06540ca0193032406440c8018f031c06340c6018b031406240c40187030c06140c20183) else (if page<8 then 0x4060808100820003fe109c0ff01fd065407f00fd01f903f007dc0fb01f505c007d00f981f203e207c00f781ee03da07ac0f501e903d0079c0f301e503c8078c0f101e103c0077c2de01de1f8e07740ee01db03b407640ec01d703ac07540ea01d303a407440e801cf039c07340e601cb039407240e401c7 else (if page<9 then 0x48609081208240047e08f811e823c047608e811c8238046e08d811a8234046608c81188230045e08b8116822c045608a81148228044e08981128224044608881108220043e087810e821c0436086810c8218042e085810a8214042608481088210041e0838106820c041608281048208040e08181028204 else 0x5080a0c1410281050009fc13f027d04f809ec13d027904f009dc13b027504e809cc139027104e009bc137026d04d809ac135026904d0099c133026504c8098c131026104c0097c12f025d04b8096c12d025904b0095c12b025504a8094c129025104a0093c127024d0498092c12502490490091c1230245)))) else (if page<15 then (if page<12 then (if page<11 then 0x58e0b1816282c405860b0816082c0057e0af815e82bc05740ae415c02b7056c0ad415a02b305640ac415802af055c0ab415602ab05540aa415402a7054c0a9415202a305440a8414d829a05320a6014b8296052a0a50149829205220a40147828e051a06fc0da82bb05160a28144837305100a1c1430285 else 0x60e0c18182830406060c08180830005fe0bf817e82fc05f60be817c82f805ee0bd817a82f405e60bc817882f005de0bb81768eff05a00bb017582ea05d20ba017302e505c80b8c17102e105be0b7816e82dc05b60b6816c82d805ae0b5816a82d405a60b481688fb7059e0b3816682cc05960b2816482c8) else (if page<13 then 0x6900d1c1a3034506880d0c1a1034106800cfc19f033d06780cec19d033906700cdc19b033506680ccc199033106600cbc197032d06580cac1948328064e0c98192832406460c881908320063e0c7818e831c06360c6818c8318062e0c5818a831406260c481888310061e0c38186830c06160c281848308 else (if page<14 then 0x70c0e141c2038207020e001bf837e06fa0df01bd86af06f40de41bc037706ec0dd41ba06ac06e40dc46e9037006de0db81b6836c06d60da81b4836806ce0d981b2836406c60d881b0836006be0d781ae835c03f60d6c1ad035906b00d5c1ab035506a80d4c1a903511ba00d401a7834e069a0d2c1a50349 else 0x78c0f141e203c307840f041e003bf077c0ef41de03bb07740ee41dc03b7076c0ed41da03b307640ec41d803af075c0eb41d603ab07540ea41d403a7074c0e941d203a307440e841d0039f073c0e741ce039b07340e641cc0397072c0e541ca039307240e441c8038f071c0e341c6038b07140e241c40387))) else (if page<17 then (if page<16 then 0x80c101420204030804100420003ff07fc0ff41fe03fb07f40fe41fc03f707ec0fd41fa03f307e40fc41f803ef07dc0fb41f603eb07d40fa41f403e707cc0f941f203e307c40f841f003df07bc0f741ee03db07b40f641ec03d707ac0f541ea03d307a40f441e803cf079c0f341e603cb07940f241e403c7 else 0x890111c22304450888110c2210441088010fc21f043d087810ec21d0439087010dc21b0435086810cc2190431086010bc217042d085810ac2150429084c109421184220842108020f841e083a107020d841a0832106020b8416082a1050209841208221040207840e08501034206040b081410242040407) else (if page<18 then 0x90e12182428484090612081738481090011fc23f047d08f811ec150047908f011dc23b047508e811cc1c18c3608e211c0237846e08da11b0235846a08d211a0233846608ca1190231846208c2118022f845e08ba117022d845a08b0115c22b045508a8114c229045108a0113c227044d0898112c2250449 else (if page<19 then 0x98e131826284c40986130826084c0097e12f825e84bc097612e825c84b8096e12d843d84b5096812cc25904b1096012bc25704ad095812ac25504a90950129c25304a50948128c25104a10940127c24f049d0938126c24d04990930125c24b04950928124c2490491091e1238246848c091612282448488 else 0xa0c141428205030a04140428004ff09fc13f427e04fb09f413e427c04f709ec13d427a04f309e413c427804ef09dc13b427604eb09d413a427404e709cc139427204e309c4138427004df09bc137426e04db09b4136426c04d709ac135426a04d309a4134426804cf099c133426604cb287a132826484c8))))) else (if page<30 then (if page<25 then (if page<22 then (if page<21 then 0xa8615082a085400a7e14f829e853c0a7614e829c85380a6e14d829a8f6e01e614d029985320a6214c0297852e0a5a14b0295852a0a5214a029385260a4a149029185220a42148028f851e0a3a147028d851a0a32146028b85160a2a145028985120a221440a1b050f0a1c1434286050b0a1414242840507 else 0xb0216002bf857e0afa15f02bd857a0af215e02bb85760aea15d02b985720ae215c0676856f0adc15b42b6056b0ad415a4a1f05680ace15982b285640ac611642b105610ac0157c2af055d0ab8156c2ad05590aae15582aa85540aa615482a885500a9e15382a6854c0a9615282a485480a8e15182a28544) else (if page<23 then 0xb8417042e005bf0b7c16f42dd85ba0b7216e02db85b60b6a16d02d985b20b6216c02d785ae0b5a16b02d585aa0b5216a02d385a60b4a16902d185a20b4216802cf859e0b3a16702cd859a0b3216602cb85960b2a16502c985920b2216402c7858e0b1a16302c5858a0b1216202c385860b0a16102c18582 else (if page<24 then 0xc0017fc2ff05fd0bf817ec2fd05f90bf017dc2fb05f50be817cc2f905f10be017bc2f705ed0bd817ac2f505e90bd0179c2f305e50bc8178c2f105e10bc0177c2ef05dd0bb8176c2ed05d90bb0175c2eb05d50ba8174c2e905d10ba0173c2e705cd0b98031423905cb0b9417242e405c70b8c17142e205c3 else 0xc8018fc31f063d0c7818ec31d06390c7018dc31b06350c6818cc31906310c6018bc317062d0c5818ac31506290c50189c31306250c48188c31106210c40187c30f061d0c38186c30d06190c30185c30b06150c28184c30906110c20183c307060d0c18182c30506090c10181c30306050c08180c3010601))) else (if page<27 then (if page<26 then 0xd021a00663867f0cfa19f033d867a0cf219e033b86760cea19d033986720ce219c0337866e0cda19b0335866a0cd219a033386650cc8198c33106610cc0197c32f065d0cb8196c32d06590cb0195c32b06550ca8194c32906510ca0193c327064d0c98192c32506490c90191c32306450c88190c3210641 else 0xd881b0c36106c10d801afc35f06bd0d781aec35d06b90d701adc35b06b50d681acc35906b10d601ab835586aa0d521aa035386a60d4a1a9035186a20d421a8034f869e0d3a1a7034d869a0d321a6034b86960d2a1a5034986920d221a40347868e0d1a1a30345868a0d121a2034386860d0a1a103418682) else (if page<28 then 0xe081c0c38107010e001bfc37f06fd0df81bec37d06f90df01bdc37b06f50de81bcc37906f10de01bbc37706ed0dd81bac37506e90dd01b9c37306e50dc81b8c37106e10dc01b7c36f06dd0db81b6c36d06d90db01b5c36b06d50da81b4c36906d10da01b3c36706cd0d981b2c36506c90d901b1c36306c5 else (if page<29 then 0xe861d083a087400e7e1cf839e873c0e761ce839c87380e6e1cd839a847a0e681ccc39907310e601cbc397072d0e581cac39507290e501c9c39307250e481c8c39107210e401c7c38f071d0e381c6c38d07190e301c5c38b07150e281c4c38907110e201c3c387070d0e181c2c38507090e101c1c3830705 else 0xf041e043c0077f0efc1df43be077b0ef41de43bc07770eec1dd43ba0773053e1dc83b887700ede1db83b6876c0ed61da83b487680ece1d983b287640ec61d883b087600ebe1d783ae875c0eb61d683ac87580eae1d583aa87540ea61d483a887500e9e1d383a6874c0e961d283a487480e8e1d183a28744)))) else (if page<35 then (if page<32 then (if page<31 then 0xf841f043e007bf0f7c1ef43de07bb0f741ee43dc07b70f6c1ed43da07b30f641ec43d807af0f5c1eb43d607ab0f541ea43d407a70f4c1e943d207a30f441e843d0079f0f3c1e743ce079b0f341e643cc07970f2c1e543ca07930f241e443c8078f0f1c1e343c6078b0f141e243c407870f0c1e143c20783 else 0x1004200440007ff0ffc1ff43fe07fb0ff41fe43fc07f70fec1fd43fa07f30fe41fc43f807ef0fdc1fb43f607eb0fd41fa43f407e70fcc1f943f207e30fc41f843f007df0fbc1f743ee07db0fb41f643ec07d70fac1f543ea07d30fa41f443e807cf0f9c1f343e607cb0f941f243e407c70f8c1f143e207c3) else (if page<33 then 0x10842104420083f107c20f441e083b107420e441c0837106c20d441a0833106420c4418082f105c20b4416082b105420a44140827104c2094412082310442084410081f103c207440e081b1034206440c0817102c205440a081310242044408080f101c2034406080b101420244040807100c20144020803 else (if page<34 then 0x1108220c4410881110021fc43f087c10f421e443c087710ec21d443a087310e421c4438086f10dc21b4436086b10d421a4434086710cc2194432086310c42184430085f10bc217442e085b10b4216442c085710ac215442a085310a42144428084f109c2134426084b109421244240847108c21144220843 else 0x1188230c46108c1118022fc45f08bd117822ec45d08b9117022dc45b08b5116822cc45908b1116022bc45708ad115822ac45508a91150229c45308a51148228c45108a11140227c44f089d1138226c44d08991130225c44b08951128224c44908911120223c447088d1118222c44508891110221c4430885))) else (if page<37 then (if page<36 then 0x120624084808424120023fc47f08fd11f823ec47d08f911f023dc47b08f511e823cc47908f111e023bc47708ed11d823ac47508e9287e23a047388e611ca239047188e211c2238046f88de11ba236c46d08d911b0235c46b08d511a8234c46908d111a0233c46708cd119802a846588ca1192231c46308c5 else 0x1282250049f893e127a24f049d893a127224e049b8936126a24d04998932126224c0497892e125a24b0495892a125224a04938926124a249049189221242248048f891e123a247048d891a1232246048b89160070245448a0913122424444640910121e2438486890c121624284848908120e24184828904) else (if page<38 then 0x130426044c0097f12fc25f44be097b12f425e44bc097712ec25d44ba097312e225c04b7896e12da25b04b5896a12d225a04b3896612ca25904b1896212c225804af895e12ba25704ad895a12b225604ab895612aa25504a9895212a225404a7894e129a25304a5894a129225204a38946128a25104a18942 else (if page<39 then 0x138227000a709bf137c26f44de09bb137426e44dc09b7136c26d44da09b3136426c44d809af135c26b44d609ab135426a44d409a7134c26944d209a3134426844d0099f133c26744ce099b133426644cc0997132c26544ca0993132426444c8098f131c26344c6098b131426244c40987130c26144c20983 else 0x140027fc4ff09fd13f827ec4fd09f913f027dc4fb09f513e827cc4f909f113e027bc4f709ed13d827ac14e89ea13d227a04f389e613ca27904f189e213c227804ef89de13ba27704ed89da13b227604eb89d613aa27504e989d213a227404e789ce139a27304e589ca139227204e389c6138a27104e189c2)))))) else (if page<60 then (if page<50 then (if page<45 then (if page<42 then (if page<41 then 0x147e28f851e8a3c147628e851c8a38146e28d851a8a34146628c85188a30145e28b85168a2c145628a85148a28144e28985128a24144628885108a20143e287850e8a1c1436286850c8a18142e285850a8a14142628485088a10141e28385068a0c141628285048a08140e28185028a040188280c5010a01 else 0x14fe29f853e8a7c14f629e853c8a7814ee29d853a8a7414e629c85388a7014de29b85368a6c14d629a85348a6814ce29985328a6414c629885308a6014be297852e8a5c14b6296852c8a5814ae295852a8a5414a629485288a50149e29385268a4c149629285248a48148e29185228a44148629085208a40) else (if page<43 then 0x157e2af855e8abc15762ae855c8ab8156e2ad855a8ab415662ac85588ab0155e2ab85568aac15562aa85548aa8154e2a985528aa415462a885508aa0153e2a7854e8a9c15362a6854c8a98152e2a5854a8a9415262a485488a90151e2a385468a8c15162a285448a88150e2a185428a8415062a085408a80 else (if page<44 then 0x15fe2bf857e8afc15f62be857c8af815ee2bd857a8af415e62bc85788af015de2bb85768aec15d62ba85748ae815ce2b985728ae415c62b885708ae015be2b7856e8adc15b62b6856c8ad815ae2b5856a8ad415a62b485688ad0159e2b385668acc15962b285648ac8158e2b185628ac415862b085608ac0 else 0x167e2cf859e8b3c16762ce859c8b38166e2cd859a8b3416662cc85988b30165e2cb85968b2c16562ca85948b28164e2c985928b2416462c885908b20163e2c7858e8b1c16362c6858c8b18162e2c5858a8b1416262c485888b10161e2c385868b0c16162c285848b08160e2c185828b0416062c085808b00))) else (if page<47 then (if page<46 then 0x16fe2df85be8b7c16f62de85bc8b7816ee2dd85ba8b7416e62dc85b88b7016de2db85b68b6c16d62da85b48b6816ce2d985b28b6416c62d885b08b6016be2d785ae8b5c16b62d685ac8b5816ae2d585aa8b5416a62d485a88b50169e2d385a68b4c16962d285a48b48168e2d185a28b4416862d085a08b40 else 0x177e2ef85de8bbc17762ee85dc8bb8176e2ed85da8bb417662ec85d88bb0175e2eb85d68bac17562ea85d48ba8174e2e985d28ba417462e885d08ba0173e2e785ce8b9c17362e685cc8b98172e2e585ca8b9417262e485c88b90171e2e385c68b8c17162e285c48b88170e2e185c28b8417062e085c08b80) else (if page<48 then 0x17fe2ff85fe8bfc17f62fe85fc8bf817ee2fd85fa8bf417e62fc85f88bf017de2fb85f68bec17d62fa85f48be817ce2f985f28be417c62f885f08be017be2f785ee8bdc17b62f685ec8bd817ae2f585ea8bd417a62f485e88bd0179e2f385e68bcc17962f285e48bc8178e2f185e28bc417862f085e08bc0 else (if page<49 then 0x187a30f061d8c3a187230e061b8c35186830cc6190c31186051146178c2e185a30b06158c2a185230a06138c260d5a07b06128c24184630886108c20183e307860e8c1c1836306860c8c18182e305860a8c14182630486088c10181e30386068c0c181630286048c08180e30186028c04180630086008c00 else 0x18f431e463c0c7718ec31d463a0c7318e431c46380c6f18dc31b46360c6b18d431a46340c6718cc31946320c6318c431846300c5f18bc317462e0c5b18b431643330c5818ae315862a9435051831506298c5218a231406278c4e189a31306258c4a189231206238c46188a31106218c421882310061f8c3e)))) else (if page<55 then (if page<52 then (if page<51 then 0x197232e065b8cb6196a32d06598cb2196232c06578cae195a32b06558caa195232a06538ca6194a32906518ca21942328064f8c9e193a327064d8c9a193250c064c0c97192c325464a0c93192432446480c8f191c32346460c8b191432246440c87190c32146420c83190432046400c7f18fc31f463e0c7b else 0x19f433e4a1c8cf819ee33d867a8cf419e633c86788cf019de33b86760ceb19d433a46740ce719cc33946720ce319c433846700cdf19bc337466e08dc19b6336866c8cd819ae335866a8cd419a633486688cd0199e33386668ccc199633286640cc6198a33106618cc21982330065f8cbe197a32f065d8cba) else (if page<53 then 0x1a7634e869c8d381a6e34d869a8d341a6634c86988d301a5e34b86968d2c1a5634a86948d281a4e34986928d241a4634886908d201a3e347868e8d1c1a36346868c8d181a2e3458a208d151a28344c6888d101a1e34386868d0c1a1634286848d081a0e34186828d041a0634086808cff19fc33f467e0cfb else (if page<54 then 0x1af635e86bc8d781aee35d86ba8d741ae635c86b88d701ade35b86b68d6c1ad635a86b48d681ace35986b28d641ac635886b08d601abe35786ae8d5c1ab635686ac8d581aae35586aa8d541aa635486a88d501a9e35386a68d4c1a9635286a48d481a8e35186a28d441a8635086a08d401a7e34f869e8d3c else 0x1b7236e06db8db61b6a36d06d98db21b6236c06d78dae1b5a36b06d58daa1b5236a06d38da61b4a36906d18da21b42368014e0d9f1b3c36746ce0d9b1b3436646cc14381b2e36586ca8d941b2636486c88d901b1e36386c68d8c1b1636286c48d881b0e36186c28d841b0636086c08d801afe35f86be8d7c))) else (if page<57 then (if page<56 then 0x1bf637e86fc8df81bee37d86fa8df41be637c86f88df01bde37b86f68dec1bd637a86f48de81bce37986f28de41bc637886f08de01bbe37786ee8ddc1bb637686ec8dd81bae37586ea8dd41ba637446e78dce1b9a37306e58dca1b9237206e38dc61b8a37106e18dc21b8237006df8dbe1b7a36f06dd8dba else 0x1c7838ec71d0e391c7038dc71b0e351c6838cc7190e311c6038bc7170e2d1c5838ac7150e291c50389c7130e251c48388c7110e201c3e387870e8e1c1c36386870c8e181c2e385870a8e141c2638487088e101c1e38387068e0c1c1638287048e081c0e38187028e041c0638087008e001bfe37f86fe8dfc) else (if page<58 then 0x1cf839ec73d0e791cf039dc73b0e751ce839cc7390e711ce039bc7370e6d1cd839ac7350e691cd0399c7330e651cc8398c7310e611cc0397c72f0e5d1cb8396c72d0e591cb0395c72b0e551ca8394c7290e511ca0393c7270e4d1c98392c7250e491c90391c7230e451c88390c7210e411c8038fc71f0e3d else (if page<59 then 0x1d783aec75d0eb91d703adc75b0eb51d683acc7590eb11d603abc7570ead1d583aac7550ea91d503a9c7530ea51d483a8c7510ea11d403a7c74f0e9d1d383a6c74d0e991d303a5c74b0e951d283a4c7490e911d203a3c7470e8d1d183a2c7450e891d103a1c7430e851d083a0c7410e811d0039fc73f0e7d else 0x1df83bec77d0ef91df03bdc77b0ef51de83bcc7790ef11de03bbc7770eed1dd83bac7750ee91dd03b9c7730ee51dc83b8c7710ee11dc03b7c76f0edd1db83b6c76d0ed91db03b5c76b0ed51da83b4c7690ed11da03b3c7670ecd1d983b2c7650ec91d903b1c7630ec51d883b0c7610ec11d803afc75f0ebd))))) else (if page<70 then (if page<65 then (if page<62 then (if page<61 then 0x1e783cec79d0f391e703cdc79b0f351e683ccc7990f311e603cbc7970f2d1e583cac7950f291e503c9c7928f241e463c887908f201e3e3c7878e8f1c1e363c6878c8f181e2e3c5878a8f141e263c487888f101e1e3c387868f0c1e163c287848f081e0e3c1878294421e083c0c7810f011e00021c77f0efd else 0x1ef63de87bc8f7828803ddc7bb0f751ee83dcc7b90f711ee03dbc7b68f6c1ed63da87b48f681ece3d987b28f641ec63d887b08f601ebe3d787ae8f5c1eb63d687ac8f581eae3d587aa8f541ea63d487a88f501e9e3d387a6943c1e983d2c7a50f491e903d1c7a30f451e883d0c7a10f411e803cfc79f0f3d) else (if page<63 then 0x1f783eec7dd0fb91f703ed87da8fb41f663ec87d88fb01f5e3eb87d68fac1f563ea87d48fa81f4e3e987d28fa41f463e887d08fa01f3e3e787ce8f9c1f363e687cc8f981f2e3e587ca8f941f263e487c88f901f1e3e387c68f8c1f163e287c48f881f0e3e187c28f841f063e087c08f801efe3df87be8f7c else (if page<64 then 0x1ff63fe87fc8ff81fee3fd87fa8ff41fe63fc87f88ff01fde3fb87f68fec1fd63fa87f48fe81fce3f987f28fe41fc63f887f08fe01fbe3f787ee8fdc1fb63f687ec8fd81fae3f587ea8fd41fa63f487e88fd01f9e3f387e68fcc1f9601d47e50fc91f903f187e28fc41f863f087e08fc028863efc7df0fbd else 0x207640e881c9038206e40d881a9034206640c88189030205e40b8816902c205640a88149028204e40988129024204640888109020203e407880e901c2036406880c9018202e405880a9014202640488089010201e4038806900c201640288049008200e401880290042006400880090001ffe3ff87fe8ffc))) else (if page<67 then (if page<66 then 0x20f641e883c907820ee41d883a907420e641c8838907020de41b8836906c20d641a8834906820ce4198832906420c64188830906020be417882e905c20b6416882c905820ae415882a905420a641488289050209e4138826904c209641288249048208e41188229044208641088209040207e40f881e903c else 0x217642e885c90b8216e42d885a90b4216642c885890b0215e42b885690ac215642a885490a8214e429885290a42146428885090a0213e427884e909c2136426884c9098212e425884a9094212642488489090211e4238846908c211642288449088210e4218842908421064208840908020fe41f883e907c) else (if page<68 then 0x21f643e887c90f821ee43d887a90f421e643c887890f021de43b887690ec21d643a887490e821ce439887290e421c6438887090e021be437886e90dc21b6436886c90d821ae435886a90d421a6434886890d0219e433886690cc2196432886490c8218e431886290c42186430886090c0217e42f885e90bc else (if page<69 then 0x227644e889c9138226e44d889a9134226644c88989130225e44b8896912c225644a88949128224e44988929124224644888909120223e447888e911c2236446888c9118222e445888a9114222644488889110221e4438886910c221644288849108220e4418882910422064408880910021fe43f887e90fc else 0x22f845ec8bd117922f045dc8bb117522e845cc8b9117122e045bc8b7116d22d845ac8b5116922d0459c8b3116522c8458c8b1116122c0457c8af115d22b8456c8ad115922b0455c8ab115522a8454c8a9115122a0453c8a7114c229645288a49148228e45188a29144228645088a09140227e44f889e913c)))) else (if page<75 then (if page<72 then (if page<71 then 0x237846ec8dd11b9237046dc8db11b5236846cc8d911b1236046bc8d711ad235846ac8d511a92350469c8d311a52348468c8d111a12340467c8cf119d2338466c8cd11992330465c8cb11952328464c8c911912320463c8c7118d2318462c8c511892310461c8c311852308460c8c11181230045fc8bf117d else 0x23f847ec8fd11f923f047dc8fb11f523e847cc8f911f123e047bc8f711ed23d847ac8f511e923d0479c8f311e523c8478c8f111e123c0477c8ef11dd23b8476c8ed11d923b0475c8eb11d523a8474c8e911d123a0473c8e711cd2398472c8e511c92390471c8e311c52388470c8e111c1238046fc8df11bd) else (if page<73 then 0x247848ec91d1239247048dc91b1235246848cc9191231246048bc917122d245848ac91512292450489c91312252448488c91112212440487c90f121d2438486c90d12192430485c90b12152428484c90912112420483c907120d2418482c90512092410481c90312052408480c9011201240047fc8ff11fd else (if page<74 then 0x24f849ec93d127924f049dc93b127524e849cc939127124e049bc937126d24d849ac935126924d0499c933126524c8498c931126124c0497c92f125d24b8496c92d125924b0495c92b125524a8494c929125124a0493c927124d2498492c92512492490491c92312452488490c9211241248048fc91f123d else 0x25784aec95d12b925704adc95b12b525684acc95912b125604abc95712ad25584aac95512a925504a9c95312a525484a8c95112a125404a7c94f129d25384a6c94d129925304a5c94b129525284a4c949129125204a3c947128d25184a2c945128925104a1c943128525084a0c9411281250049fc93f127d))) else (if page<78 then (if page<76 then 0x25f84bec97d12f925f04bdc97b12f525e84bcc97912f125e04bbc97712ed25d84bac97512e925d04b9c97312e525c84b8c97112e125c04b7c96f12dd25b84b6c96d12d925b04b5c96b12d525a84b4c96912d125a04b3c96712cd25984b2c96512c925904b1c96312c525884b0c96112c125804afc95f12bd else (if page<77 then 0x26784cec99d133926704cdc99b133526684ccc999133126604cbc997132d26584cac995132926504c9c993132526484c8c991132126404c7c98f131d26384c6c98d131926304c5c98b131526284c4c989131126204c3c987130d26184c2c985130926104c1c983130526084c0c981130126004bfc97f12fd else 0x26f84dec9bd137926f04ddc9bb137526e84dcc9b9137126e04dbc9b7136d26d84dac9b5136926d04d9c9b3136526c84d8c9b1136126c04d7c9af135d26b84d6c9ad135926b04d5c9ab135526a84d4c9a9135126a04d3c9a7134d26984d2c9a5134926904d1c9a3134526884d0c9a1134126804cfc99f133d)) else (if page<79 then 0x27784eec9dd13b927704edc9db13b527684ecc9d913b127604ebc9d713ad27584eac9d513a927504e9c9d313a527484e8c9d113a127404e7c9cf139d27384e6c9cd139927304e5c9cb139527284e4c9c9139127204e3c9c7138d27184e2c9c5138927104e1c9c3138527084e0c9c1138127004dfc9bf137d else (if page<80 then 0x27f84fec9fd13f927f04fdc9fb13f527e84fcc9f913f127e04fbc9f713ed27d84fac9f513e927d04f9c9f313e527c84f8c9f113e127c04f7c9ef13dd27b84f6c9ed13d927b04f5c9eb13d527a84f4c9e913d127a04f3c9e713cd27984f2c9e513c927904f1c9e313c527884f0c9e113c127804efc9df13bd else 0x285e50b8a16942c285650a8a149428284e5098a12942428465088a109420283e5078a0e941c28365068a0c9418282e5058a0a941428265048a089410281e5038a06940c28165028a049408280e5018a0294042866500ca01140128004ffc9ff13fd))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 52, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<5172) : wantedMask i=outRhs i := by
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
theorem exactCore (f : Nat → Bool) (h : ∀ j<5168, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank15825) j)) : ∀ i<5172, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  exact U25CarryPilot.exactCore
