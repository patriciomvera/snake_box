import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
    let pair : Nat × Nat := if page<81 then (if page<40 then (if page<20 then (if page<10 then (if page<5 then (if page<2 then (if page<1 then (0x1af143c031e0502318a018040200404318a0180411f1818060230dd59304f0908030d02160a02070802022a0a09030909032eab028b30027e4f0908100904019d0c40030d0315070204872f8503d6203c11060201e01807030e05022ed802b237493b3409010b0c0a02161c1c05050e0407070a0a0230e002cb20510f072907033782082913040332dc01c0160a10010e070301af220711020110070403c520020518031d070c05031b02a201d920010f040b080332dc01cf0220040a060301c4110c0c030d0c0309090203cd08180808080408080214111c030c05045b33a10401a4040c030306090236ee0435032105032f8d02b449082f2908101409032ed802a148496f09010211090302bd33d2205b39050401af260a0c1a05042d33cf01800e140d2507053793010603d5010603d1010603cd010603c9010603c5010603c0201008040333fa0c250702080c04010603050c0403120b050b0305040309010205020031be018602010183010101e0100807040201f008040341050104b43284380c0228060103ad010503a9010503a038040321050131cc201805057a0414080103c5010503b038040311050101952b3906180d060101c020100f040201c0201c030905011001d70a0e10080706080101c020100807050601338c04852010080604070132c201020185010236e33c0b091e050233dc0201800a040234c4018056030308010331e801800604040201c02018070302040700,538) else (0x2a72801980f040602a728019f083005230703318a01e11806040301e535b1020533b10280240304338d03d8380319010408080271018007071206060201872d02a52d32a8045c350803378a042510030502180d04081d0b07010c090101a9107061020d0f090335100b0c0136ef01083801a80208349910102510080729080401c020100304019f2127090f050333c4360c251d050608042511070504030c09030425040c030309070133e5040801c80402380102202002021801023001031010020208010233d21c030c0d1c018f070333e5091728030185060333e50642030e7706033c01031c01030c0408030103db2fb103a310542018070203bc08111404070d070234af01f807033d045108080204b5328a431d14040f070332dc507f071a050630fa01b60804360705040106080b03260a09081505040c080703120305070801060101061ad20202061ad102023c01022ed903b308670403202002021c0102300103101002020c0102380103180103080802020404020132d2018060070c0548070201cf140d0305018732ff01e0030701a708020e020806042d33d901e003071b028301ce121001070741090232860408340417390702432eac02b37a0640203008023192740c2f181928070236d7032404282503050800,476)) else (if page<3 then (0x318a01801f221622090702328a5d030117010207080201db100e01020304070201c00f111f0311060101b11ac6020201b31ac50202328804018303022fc401e718060b0f263b4b09024001023001020801020410020133cd0411076e08100202420a0201852f34bd0265020c35010301230c0236da0107038c180206039b142904061e060201b35d33d5020a0204260c022c01021d1f030205061d1402019c0b08042a05075b33ae1b027c0f10230204010902180e020f0385070f121c04010509150b0204b531eb1f241c1c0401170c0a0230b503953302030520030f09010e0101328a0e1808060c17110705040e0c02018e320f121707070d08012f30871b028301804e121001460a0201a708020707020f070301e0100b030401e001100a0438060233d43003040c1406032d01f92fd601b0301c0606780b0a030199070f0918083007022f8502b301804020050332b102b121780e0802100f11270b0231b8372020690126070236e605300f1c050201c027020431c61b213807180818080302ea6018072612060302a301af1237040401c130070718050201f00807030401f009060315050201c30419100403600197080c04320f070333b62f09172803462007090f0b02318a7b085d0118060332dc01af180f0a110603318a0180600117010e070232d05c643e0d050233af01fc0d375b20060401c01b24030337241b0a0e0c06031008070520070603348601893a031a1c03070332d001db1012040401e101061c0e1b01020c060204b52ebc1c03a90188050302eb308503bf67040435aa08385030050401c01728030332c202e901bd0226080c050800,603) else (if page<4 then (0x318a0180400f082106022d01f931866f1c042c251c09024330df7a064021060331850185241802021c0401170a0230a102bb01802f04052f853f02fc26091819100802318a018040200f0503600e080903060807120e091b0c01318a0180370a1f18011a080133d16116380402318a0180410e0824060236da250335040301bb140c21040301bb14111c040332a55940241b091803080232e14e01fc0242018103011701020b0202a101ed0f0d020118070103953804061203031508010189018734c8020606171108033001cf12120c30060201e0130c032d0502160a08781f050332d37128072105043384502047091728070232d45806620f0f21070201f92f8503ea0921050301e302a42f8502d80192200a1e080233ac303817141406022f8502b301b7092f05032d33fb01b73018050333ac095d1903020211080302eb33ab0a43330a050908032d33fb01b345040433f93006087801073a080401c137020407091711040436a05f210707050332c401e70a08040401f1070106040371412317040401c12614041005025729040f05030d070232d5504f1f01390603019f3029030302d001072d02a5318a01cf0821060301c0012017040336de24190a12050302ff30f931019738050432f004b7020504a80f070904030a430a290a0702050306070b02019901020b3601030109020d0b0301c02117030404b532ae380505120106080201b55b01f72f8502eb018a39070304872f8503ea0c38050336fb0417030436f60c14030402d2318a2501aa082406032d3488713e2e020208070c0a0330a1028b30027e4f210304140a012f9002f8041f14240f1a1309010601900a0601070106122111050c00,621) else (0x2b1396c0a410203100a040a0101c0201008070306013796020f0705040502050c0a0230b630024e304f050408100212040d0202ea6c0a4102030407050a0202060d00018701e132f6106c0c0b61080101b3018733bd145324500701018933a31812025a180408490a0136de080c030336da150318040236e3130903084806012d2d2e2d3284141101f807030c1217780e0236da0c0c030336e30305071c4406011b02834e01890910030c080301e0100807040301d709100b04034107011010020218010308040c04090503080802021c01030c0103040440030136e308040321050203a41804031105021b02834e018909100f03023f0a0132b20608380801020c080231b87710390f083c070132d458062208381e35080131ef4041250333060136da0c090324090603038c0c090329050436f210020510038c1c09031904062d090101f730cf01801031372b070132f003e707181805032d5b2d32d357204039080433e701f00f0a373c0f0d0f090301e30d080720050232f003a641071424060301b728020414040b0d0818060201c11e020401ef010801bd2001b608120807120e0902338d03ca0f0a0e29072408012d33f901df120e050301af1138030430fc0190084f11050430fc01900858040501c03008070321060101b11ab6020201b31ab502024001022d33a901f807213306022d33d901f00807240602200102080102042002010c038408020b02151e13090236da28020636fa081904060e1f070131917926181108211b050900,559)))) else (if page<7 then (if page<6 then (0x6021003015d33af3801800611111807030f0b0101c02018030401e10e0907050d06010c0101082f018029081106070331e6094e3222220408080201e1170705030a0601380102180102300103101002020801023e01031e01030e0208030104010130fa105720600a0e100f030a013e0102202002021e0102300103101002020e010238010318010308080202060202012f33fb42027c30080721090236d1010703930107038b01070387010702ff40201008060107080002eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f008060141050101c0300807040230030606040201c0300e030301c038020401f008060121050131f5150f111509016918090132ac2a56402a15090810090a0201c0201807040201c0201e030301c038020401e018060111050102d75028060105040612100a011001d0100e010504060a090101c020100f040201c0201e030301c030020401e0100e01090501042c040802051d070201b45b01f72fcb01a5621e421e281a0d050c0a0c04061200,417) else (0x18a45181e051306060b02d2433802021103040705020a0d0101e001180605050301d7190f03023306022d31d301b81f09100f3a08670a036001970809073206046001900f091f1a0f0f080202d030e61f101001a110030c090a0101e019040205050707010a290609060516070201c02010030401c00f18090f0306070130e60180402010050333f801904f030735884b04190705041408023487320208348f2a0631070185060433f701c31d251008060231fe200198281807051b22090501b828100f3a08670704019f28082104042d31fd018e11411e010925410a0501c020020501c11f10030432ac3050018404090f0f0803080e0a0711050401cf1210030401c10629010e05030a764019120f050a05090201c0201f030401c030020501e010020534f844231d040f0302040901318a0180053b200117160802018e322117070504018e3220180106070802080a0010100202180802021e01030e0103060240030136ef1008071108060332c56801fe060c01860130050207220c0120010230100202380103080802023e01030e0103060220030101c0380705090a1807015b33e76001271d03010e090102160d0102b201c30c111f050201807807050905032d33ed0e01ea070502071009021001e10707090706020601da030319020412080130010220200202100102380103180802023e01031e0210070400,510)) else (if page<8 then (0x33df01dd0206348301b90206348f01ad020601a7080623040501af300206348f01b011070811060401c001060f03020430050501c12f020534a83501aa110405180703020c0806042e34fd061e5a180e051e0707050c0235ad7e190920060f0203090201c0300f030401c038020501f0080703021c0601348801803707190503318a0180370c14210602318a7b083d2018060235ab021c29371807060b1401040e0d04192603020c050502eb33b5373f0a050632db01913f030707070504180a01318a01800d3339050234880180570a180502348801804f200901170701348701d503110705070702328a183f0a07110603318a0180600117010215080132f004aa0d070907060232d401853b38040402b301c02018040431a702b301cf2009010611080101c0201807040301d72404030e050101c11e1907140d060131b80180370c1d2406022f339177330214300f0a1f1f120e150e0231d602b139019f110705100802318a01804020180503329302ad48086007090c08022ed802b201803828190603318a0180570a180b06022f33a5353248050331b841401046050401b718082804031e625f19070519070310570a4f270a0e070536960a3e0f11181008050b0a0334a9780a021c172107042d33af01bb25040501c02018030436d608490705050543380510030407070301b70a3803044601ed01a61129050502b301c0020602cf040806105a1006020e022019060e0301d907190402050348018020091803030105090201b2101707110c020203090201c0201f030401c038020501e0180703020c080700,585) else (if page<9 then (0x1030020232e0029b05015f2706022020020204a2010320100202380103180810030140010308020e03014004020202020c030101cb2fa1018801b608320107019707090b01420103083802022020020204a201032018020230010310100202018d333f03033001031008080301400103200103211ab20204231ab11e02060501400103200402020202040301308a01e0180d6a05034a201f03022e30ce019005035116031c090231e8473003036a100f03022f30bd018801b608330707019009046110070804024a3802037a08070109050061480c0305073507420f0f410c0101e0100807033e060101e010020501e10f0807040301e010090605050201e0100f030401e018020501f0080703023c060132d32603486739060102e931c3113f7828060101e1170106051b060201af1435030335ed571a111028060302a301c0012f08050301952b310707050202339f38018a2e0b0421080101c0300807031e0601329702a80402019720060201b1102f03040503191709050435ad7e12070920060535ad7e1909150b060f080301af12300e04030e724f29070509070301c027020501c1261107051c080700,429) else (0x7132c30c01a3040133b40c0201a1040102a531b70202038b018702010180010160010140010130010124010136b84423030122010133c601801d030110010101fc030909040108010101c020100f060501040101020b0200032119040f24060103af010503aa010503a7010503a20105039f0105039b0105300c0222203006040385012120040c0222080136a0241a142e05043e5722281205040e2807050c2c04252b01290707071f0f0104b5328a052209100f111809022f01cb318a1f1808465c0803318a4f36020831210703318a0180053218120603318a0180053b0f110117160901318a0180053b0f2a15070131a237400e1a184314080101952b01370710060232f003d463030536c42b380709070f0701318a0180053b0f11180c0a0901018e32210e090106070335af72290917240407080901318a0180053b380c03070801318a770e5c0e0a0f060a0900339a0711032d1015018a0801018001011010020218010308084003012001035919fa02045b19f91e030308023e030120043c030134ef71370301048220020238082003011e1ab802031e1ab7020340010308021e03010804020202021c090400,432))))) else (if page<15 then (if page<12 then (if page<11 then (0x338401bb3c05018f0502043c020220200202201c020230010310100202300103100c04030101c020100c0305014001032001031002020d0400018060100c03033e07012d32cf0180610f18060233d1611b0c0402027e6010020d0603018060100c03050301fe01eb060c020906022d32cf7b083825220703018060100f04040180601c030502b301f0020601807002065101801f030601e0100c03030638070130e3039d2b070a020a0702038c0c41030436eb010603ad010603a8010603a5010603a00106039d01060398300c030918060133af02a0071504403b090803090b03358f082336070504140801348401bb0b15210311070101c0201c03030e0601048931e1045c410c06025b651b101405032d358d5b045c0505019f1c41030401c11a21030401c0201c03040301e11b020532d07477110102060302fb5e021a020109070201c0201f030401fc0303060402048731e304253741080408090101cf1c02181c050501eb021804140403070402ae01aa1c0218021a02010902060c0134d7081c641020060235cb0c080a0e0513070233ad323707170b154e040106080c0202ae01817e03043a03d4020802b101dd021a0201090305090135bf0b150307090e01020409040c0101c020100f040301e00709070803020c080034e10101019d33c60b0300,487) else (0x40010320010302040c0301200802020404080301202002022d31fd019f411e0109670803201e02021010020230010332ac01c03f0a07110603100103020e020f0400018060100e01053c070130b71b01fd542c5d0310180902018060100e010906020180600d120404018060100f04040180601e0305018070020601e0100e01050438070136e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a19071712080133d467201026231e070360673701111027070460673701111f18070435ad4737120d23060501c7081107170111070101c0201e01050c060101c0201e010905022f864503c7041a010306080201c03e020501e01e01050408060101c00f14100c050230b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e0301200838030133b1040c04080601290f0a5a0b024001021001020420020102a432a3020208180201318a6120105e0913070110300202201010030132880a02065d0c06070240010320010304020e0301400802020206080d0400,404)) else (if page<13 then (0x7032d63737091f0111080031e6018002012f851a02c739081f7a07012ed2181b516a018f202011280a022f8501bb01af141d100603318a1c03110c03090418780a012eea1b01bb0196193128017709012eea0198340a01960c0d110303100a2927140f0201e0100f03023c060101e01f020501f00f03020438060134c4500a26262a060102d431b870070e332f21080131907f20211f200a0720090101c0300f03021c060130e901d501b70709290609080301e331c2018d482f1030194e021806020708191001019e2f85038a10018905023381107613040201c0300f0303020a02290a0906023381100183030401c03f020501f00f030204180601328f200183030230a20390030710041559060a0e0b0131e1010431c320200185040231f9200183030301c0201f03020c06012eef02ea40090180050232810e7b030202a52dfe03a22071050230a302f32f090c0e6e070201c0201f0306050201c0201f05040301c03f020501e01f02051a06190302040807012f31b7027e040231802017097106021008000180010160200202700103101002027e01031e01030e024003010180010320010310043c03010180010320010310010302080202040438030140010210010202200201081802011030020220200202081802022010100f0400,480) else (if page<14 then (0x32914f37030334ab0104019d339007092005014330b70180403f0a071f080140010310021e03011b01db767a0f05043b080240010310041c03012f8502b36120105e060230861b02d8018230050334fb053f09080708180802028a60601f26120602348d01033392027b0303400103100103019d3397020408783e0908050233d701e52d07070502020602020404020233f8482a0186040433f801ee0307040318070136f018110e0109150701348701d00811070513070132ef400202103002022f85048a020330b801c03f0355050320200202200103101010030133c42807122603020517090230b61801a83f0a0806090f090132e002cd02027a07180939090232dc7d32180f0a06030180403f0a071106020180403f1210050240010320020e030103db2f8502af5b045c44070201c00f3003061b06020180403f090b100602348f69671d0705024001032004020232ce020189371e07061101020c0b012f8602ac7d043c1236070201e00718032d050232ac0180403f0502210702018d33170a1e05022f8504aa02034001032008020232d401853b39040335e6030704030a0603020602020e571b172a1a06030401030201914d030a12020408090101bd12111e010905070130a1426101e709311e041c350a02018d332018070503110800,482) else (0x35ab473707071a1a07170106050c01318a0180370a1f180a070201be1d021c010207070201c0201803040707080210170a17070302140c00368f010135e1010132e3010101800101600101480101440101420101200101080101040101021302000391010603860d11020b050203a6010503a30105039e0105039b0105039701050393010518040242201804024209010612060103020c3608010b040c0411330601039803041f0405039807051a02041d0702067e7b06110703041c0403250c01011a020b1a1b0d070133af01fc024232113b0201030105090901020b110132d4516e0304038c071801400502039318011030050233ae21060c0264180e231e07120c0034843b040201ca0501018001011b02d10189200402101040030120010310023e03012001031004020202023c03015b01f730f00180600102250f09021b03d12903032001031008020202060202040438030132f91b3708213037070101ff060a20040232c51b02ce7c10201030080133c401032e338006127705023392023b400402202002023392026b0303339867020333b54a02033010020233b2126e0920110600,423)))) else (if page<17 then (if page<16 then (0x6001010801020440020128010124010135ad7e0711312206011e010110010103e01637090401380802014001030402060301308601e01c157205023c0102380802020404020140020203014201b607122907210115090001872d0187019e2d5b2fce01af490722730c0103871c09030436e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007011206050711032d0701018830b0018037090f080924090136e437020432fc7d0334040407061b1c0414060203953802020212060201872d34e248030203300f090336e3010603a5010603a00106039c0106039901060395010603903802050703021c040607050307121c04060e090236960a3e050c270a0e0803070801101d0a09070302eb308503f30c2711070510090132ac245c5f081a070107100a024c3303020202020608040c3303020406020c040c0a012ed802b201803f102a0602318a018708022f21180b0801038c0441060e07060236fc1d03091203060233af01fc020a14247e031b0102090c0136e339031409070601601f0302041724070301c01b21030401c0201c03030606012d31c2018d6001980708074a090301e32d34c70711480603019f222017070502402817050518060301c02117010605140700,474) else (0x78010338082003010180010340010308041c030104c0010201c03807019004020180010340010308100202040c1003012f8501eb01e01f0908032d090901200103081808030130a102d82a281009600c05090140010320010302040403012d31aa02d423180601500803201e02023808020201c03e01050c0187060338010318010302060217040036e1010603a20106039f0106039a01060397010603920106038f1806011130060136a136072101190707020180350b35040621070135901b7e070708120705019907120f1a0706034001883601051c1e060418600b05018040380601051c070132f11b03d21230070713080132b6018078030312060201804137030401a907030e2a0706030180403806040401c03b0301110502018040380704040180403e0305018078020601c0380601050c10070104b23287431d020a04020c0a0a0101a320020532e102c901881e040501c1021d1e040361241d02011b060336fc010801be0108241d02010912060331b201803d12110f0f0109090101c0201e010504060134c612640a230e10070260019807120f38060332d42501b22107050201c020180304031607000180010131b81a1603071007080a72150b00,449)) else (if page<18 then (0x201808030134a9024020060921070331b85a020c101533170804318a018d330f080a060301f631b2018d020826230717090202be2e32cb437a16060235bc03072a07090707016001980703152a060332d4254a680a180602018040350a0513060232d401851a18380a0602081801c0030340010320020202348801b7072317010607010a08781f23050201b334c41f201b261f071c050a012f34b4320520041b070240010320040202029034b432230303060909030a0201c021180303348101be200a17010204080101bd120e0a1701050119090030a201a21001c0012e01910701338801b71811180301850701328a010231e101022d31df02022eef02f04303022eef03902303022eac03ad0204018005012ed702f4407f04012f8501b301c01709220579080133a5200e127105012ed701b3019f22371806022f8501b301c01709220e700801308a01c020180316060231b0180202021c18030c0a6f0b0101e0180703023c060101e0180711040201e01f020501f80703020c3006012ffa1001c0171803100f4609022eea01ce7c442030012c1a290a012f85028b43250b370c02083f030608180e0130a303a3170861050203903807030e1006013288010431db047c030201c0201f0302040601329f035d20040231d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f0600201200102080102024002011030020104a82802012d32cf01f807111020210801404020170400,542) else (if page<19 then (0x18001012f2f2d33e10264070807510a012d32cf01f80711014e070101fb0411074805012e2d33e701870402028e2f32f5306f050230f501ff061337232d070234f901032d34ce020334817a2003022d34e6020334810192020334997a02032f34b43203031808020235b2050199030334c6126e03035d33e7671f040335bf0104358f3207030334b113370346060140080120010308023e030101ff030e13040220010308043c03010233cf019e0105050233cf060e0401860103023b090101f8010612040301f807030f1e0502359901032d34ee02032f34b43a03032001030801035b34ef02045b34ed020434c206018001100502020e0202040c3003010a0851271f28060132f9033047201b25070132ac01b0103f03020221080133ae06126f040203b252410302400102082002012d01b733c60f0c02234820180302050d0234e01308640502030702021e020134a21709200180101807013298710b052057060201c31c20030e1706015001a807120f0f20070201872d31bc03a6483818070210010201952c28120410060133ac019f020232ef01032f8503ea400302083802022f85048a02032eef03bb4f0303202008190400,439) else (0x40102024002010180601f06030835070110300201338f6007050c0c0402060c290b0101f731b724015b25060101fc0309191f21060140010201fc03091821050240010331f81a2503050a2c20080204010202200201081802014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02040301018040201c030501403e020220200202600103201e02023c01031c0402027c01033c01031c020203012d01ca31dc610403018040201e0402018931bc206f1005025a31cb040d610e040c08024331dc020431df407d03030180403c0303018060020401c0201c02011b060004b1010101c0201c03040201c0201e030301c03c020401e01c02010181050136dd0106039e0106039b010603920106038f0106038b1c02011130060136dd0106039f0106039a01060396010603920106038f0106038b3c02052f35830672031c061d020109180c012cd6067a06040101bd0a020601c007160a170105070102831e1e031b0306025b33a920021c641f1f07170102031a0e00,384)))))) else (if page<30 then (if page<25 then (if page<22 then (if page<21 then (0x35af135658040335ab040b03073011132e04260a140d0101c01f20030608060206050c07200a0713080110100201202004030133b301f807030e0829371f033e0b022f02a5328a05161c2918080201b501b633d4053209200117030a0104ac010201c03f146804026003031903061a031c0902038d02420418050236d7251d0e040301c03f02061f060197200306081108023588570a0707050507024001032002021d04003286010231dd01022d31db0180030131a21827031503060105040203750d0130861001a12f1c060604740901308601e01c06010d0602308601e01c030531a24206081006060870090131a23f0306081001050402040a6a0d0101e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060101f731b70180240401319c1b0180061e050131b60401830303039d0106039801060394010603900106038d010603883c03030e10060131b7186806120c06011a0109090c0506012f8504ad0202328f01044331b6200183040231f920087b040231d2021c220205170d75090231d9401003033299080873040231d03f0505071a060a6809022eac03e0020302f0704d03023e02b13c021f023e030914021c0c0003af0102202002023c01031c0402023e01031e010302020180030120010201fe01090813401b0700,492) else (0x204020235b2024037031c23031c090101ff0608221805024001030208020234e8437e0f040635ab027c040b0a0623080335ad01840c171907060201ff0216062604060236d70102162b01030118090101091b1d020109130801018934a4021c4d2e2a0a12090101c31c200a0711060140010302100202080810030131d902cc146a07211a150a09012020020301018630a101a3019026121711120e0601030726092018120201895b33c97e07211c0104170a02019d3191018040480810011f090032b20102328701021732850180030130b201c01d0a1706047808012fb3029f1e2207170d750801338201be054a73050130b201bd0624210870070130b201bd0624170613070230b201c3242604032f861902b1490710040b080330b201c31d28050a06022f8601a101f20710040b09080330c001cf111f0504016908012f02bb432eac02eb018006022f02bb2eef02eb255b42070101e01e01050438060101e01f020501fe0105040830060102e9019e2ee903bf070e322320090101c03e01050418060101c03e01050c050201c03f020501fe01050408101e07000180010133af01fc0d375b05032d33ad01fc0c0344060433af01fc0c0f384c06031c0440030120010304023e03015b34e6040739050134af01ff12160402200103040838030120010304100202020e020208083003014001020420020136d703221d031e060135bb0704282a1a3b070802018633ac28083820011a1d0900,539)) else (if page<23 then (0x35f760031c060b12070401b55b33e7600324100b02011b0b0132ac01c708300302021a080132ac018047083505032f02a532860405161c2508030180403f030204180701018040013e04040180411e200505060202bf338b21101109050917350a0433b301ff2121361030050401170b011c01806309031005041c09031c0180630c100903190b090235f7630c10061d02010a0902019d2f3286040503173b0706110b0130e701a52024291320401f09080f110d020180403f030401c7041c18030e060235aa01072d34e93f081801a0060430a1028b01c03f0404018040033c0905032d34e93f08380180060535b03b450a30050534b07d0207359815019b030601c31c20030605030180403f05040401807f020601c03f0302040503028a6060450308060232ac0180403f0a050335aa08380180040501c10e30050404100452130e340205080332e15201ff050c313942040107100c010180403f0504090f0701019d319101804044040c0c080130851c02d85b5718060201c10e3005050e060235ad7c071226030707070902028b01c03f030f0609070132ac0180403f0908090708011801b70a062003150306200a000180010132810808720401029033c8140a384706031e0240030120010302043c030101f8318a5030053b390701200103020838030120010302100202040c0202080830030135ad01930a20220501318a02880206010f5507033e0220030132e102cc01850e2d05022d31ab727e0f090731012f01090f290e0234e8437e0a080d060332e102c901880e0a231f070135f7661f1a061c1f0700,586) else (if page<24 then (0x180010131e40718050c2d06022f8501b301d70a1a16264008010180010320023e0301018001032001032f8501cd01ff140a04060202023c030101800103200802020206020204043803010180010320100202020e0202040c0202080830030132860104329c0204570402404002022f8503ea02032eef03b337030332880c2f03033280180817080a26070320202003010180010340021e0301018001034004020202021c03010180010340081803010180010340100202020e0202040c0202080810030130b858681709270a2620110f210c0002860180600f10063b070101b5328d01800f401107203909015b32e75f210f52022508022d31ab0190600f0306083030031c090d0232e8750b3010030c0a071f03060c025f30700504030180601f030204380701018732f304180a08027c08020180601f03020c060203db30b201a01e221e060c0e1f090b030180601f030605030180601f05040401807f020601e01f0302040830070131d501eb01806028080307020180601f060b01022d08012d32e90180601f030e07032d01f92fd6026a740c061633111f0c05070f020180601f0a080606020180601f0c080429070135901d019b030204080f21090133e701f00f0908303001091503061a1e0e0131aa0e4e0405181a05031d0a0235ec10102638051c070131b2018d020826061d031b200a00,503) else (0x41ad00202041acf0202400102100102300802020208020143329235018d04023b1a9602043d1a95043c040230100202300e02023808020238010308060202019d329b7c0e0302270700432ce70180030136e1050a180623060136e1010603a20106039e0106039b010603970106038f0806012120060133c4070e5408110601018040380601050c07012f048530a03835542f070401c0032d0807032607000180010150010135af7c1546040108010204400201202002011801011401010e0101400102380102040802013c0102380802020404020140020225040037040c04080703020c640a0136de0d07030403941503180425060101892d32d901f0080741010a0c0b220c0235ba044045040434e04d0190030536e3010603a4010603a00106039d0106039901060395010603900804032120060136d703110403101918080136fe041904060e0601028f2d328b01e0100f030617350c03090d0102cd3e0503300a0e070234a908067211050501c00130070705060101c0300807030224070034fb0184210300,393)))) else (if page<27 then (if page<26 then (0x31ac01c03f03021c0f690801339001c00f210f0366070134d0070f15140564070133c61d63030131ab01cf2911040532ec030c0c092004080a1e600b0131c401b70c240a30060231c401f1070c1c050330d002c42107170504339421070c04071107033288380401050203190c015f0b0132ff1046030233c60103339801030390133d03021d2043030102d3329010043d050302d33290102021093f070101f0080703040602060103023c07015a33a026182f1029070101f0080721040201f00f020501f80703021c20060132ec3f05050710010302134c130c0133ab070977040231e6436e030233c6160c4c040234c43822262612060132cf301001830402339701046f32aa20590605014531fa0204328d01052f31e030100185050231e643020332d201042f32a5047c04022f3290102065050230d601f0080406021c5c08023291186814040232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f0302042807000180010103f05002013c1a9802023c1a970202100102080102024002012020020140400202780103380810030104b401020180010340010308040c270400,441) else (0x8023e03010233d70a027a01033d080110010308043c03015b32d101f80712060731080134af0206066407070206120a0234b96a070708040e2f080135e3010302be32f4020431d9018f020334a8080187030310010308200202021e0202041c2003012d33a901f807051c171808014001020810020133cb04080664061018200f0a012d33a901f80721050301f807120f21050201f80106210f12060234a5146a07070c25070334a5146a0721050434b96a07070812170a0802020e020101803d122907050907015b32b101f015018205030838020233fd010333eb4002033010020233fb37020334ab0104019d3390020433de4f07090402300808030104b52ebb03cb04056306025b31bc020d0230e001ef083018380671130520110d0201852f34bd022d370742080336d70106038d01065001a8071230050336a03707142e05035001af1206200a070708014330e570503807051b1424120b0201af14240a080502400103100206030140010310040429040033c4010232d40102019d01032d32a9020232930102338343020201b430a302f5022c05027132a3020433b40c02040180050133bb010332cf40020332ff102069280500,440)) else (if page<28 then (0x2e33d301840602066a030308450b010c044003013e010132c2140202100103040838030101f0030c03061823070110010304200202081820030131fb018013030101891ac60202018b1ac50202400102300102041002010e01012f976e01b60a460a660a0909012c1ad802052c1ad70e023e05023c0102301002022c1ad802052c1ad73e020e05020c0402015b01b531c43801800a2e080a0224030f3e0e0201f0030c031f0619030801022d02002fb30390018f030133ab040f0182040132d001022d32a5020245328f01800301030c0c0920020a0222025e0b0101f00c030938050101f00c0321040201f00f020401fc030918200501019d32900401830e050134ab0104019d339002080b050133842b0d07165d0a07013592051a40050501349001020187338d02027131e601bd03027131e030100183050201cb2ed803ad700402338f0818630402318001c03f0505170f5112090234b20103019d339702033381010332910180060c04023285018008022c0500018001015b34b37703032f34bd026b10050234dd018202032f34bd027304030808020233d70671030401b63383224f0f0140070110023e290400,432) else (if page<29 then (0x2d2e31d902d10e340e2851090101f00f0302043806015b01872f31f5080187043c29071206310d015b33b301866a0708060433b301866a0906031e070201f00f03021c05020192020b0109050301f00f020501f106080306050301f00f05030401ff0302041820060101f00f0622040201872d5b2d30d14c061801e710080920182f11171912011b01db762b4f0f030621170a0101811e213f040234bb400d4017050201ff060a030401ff05040718081107012f86028a019f08191f29070230e201a404183f0504018041023c0404048931e1045c20030607021c028a01c12e1305040180403f03020408070132e15201ff212136103a08022d33ab0801f10608210f0a07300b00018001010e024003013c0101100103020838030110010302200202081820030101f00c03211d05013001023e021003010c010140010302080803013e0102301002020e022f03003390010232d301024332d102024332cf0180030132bf0e28200a18060232d83107070907050d59090101f00e010938050101f00e0121040201f00f020401fe01091820050134ab040f030132be02081c610c0601338a010432c901044532c7087804023397022051040201c03e010504082e070033d401010180010131bc3e02246e050132b05e2d0300,473) else (0x380802020404020103df010303da010303d6010303d3010303cf010303cb040333040003ad041d03040236d703041e0405038c030919040536da1e04030536d822021d0201090701452d99067a060501595b33c64048090f081d010405320d000180010133be02047704012fa002ba3505050e096f080133b51a40030110023e03011004020202023c0301100802020206020204043803015b01b530a402c91b0203270c023320280d0102d231da0c290505174827090110200202021e0202041c0202081820030101ea01807f0603081f07012fa002ba0c29030205170e510a0203802fda01c71709200a0f1011460b02404002023392023b030333983702031030020231f201d429020c0c24070234ac0c2905051748070335aa1030030534a2172948211710070101800103400103018701e332bb0e161a020e080134b96b06030507012b0d0901018001034004020202020c03012f33a70196026502030902330a0201b532ee020406020c64080631050b0d01012e2d2d34a02020501917060a0c0135b208061032301e20080233c467020301f831ce184f040333fb0104019d32e0020433c637300709050101800103400808030134a2170920483806032d34a0170920070c02340e290a0c0202eb33cb08065507063108003299170d63300500,483))))) else (if page<35 then (if page<32 then (if page<31 then (0x3388010232cb01024332c902024332c70202019d32970401800401019d329b077904017132c30408780501338a010433b404080276050101b430bd02ca3b030271070101c0380601050c70070132f91b1e0a071063070101c0380601051c060231b601c3390212050301c0380711040301c03e020601f80601050c050302bb0e31030601c80f2c0707070310080231b601f51209040431b601f5130306318a01f8100206010f60080131b601c03828015f060130cf02df2b030231b601cf290625050201cf290724040233842b141604022a07070703021107020f331707065d060101b12a070e03100e52080101c0380601052b060201c03b03011c14060201a33f070710050302b803152a040501cb38071704041e21070704053f070304090712070201b7182906012106037a01c0043b0a080f0f080201c038072808050201c038072e0205022e213e0801b6030702151906040401090107080805090151170171329b4b35040101f806011130050101f8060121040201f807020401fe011110200501010d1806130505070a1004520c02070f02270302050707220a030a3503020505121908030a350307170b0e470a0901712fb203957c040201b430a302f520601c04360800018001014201014001010a010101a50102400102040802010601014040020201c1370721210502780804330400,502) else (0x2f34bd0265060819070234b3066a030531f302b0020c0e0a1e020337070f0c033484018e0140161a050a12090201f801061110050201f80711010f05025b32cf01f807110e02210801080103022002021010020201ff050c070a050201f8030421040301f807111001200601368036110b1f05015b32cf01f80708171107022d33a901f803052f33a9019202640721070301ff050d0f0f1206012d33a50601f90608131d080234a20f0e23482106032d33a901ff0819050334a217294804052d33a901f80711050433d801857a0809050434b96a070f040501990707080210060334a5146a07130e060301e332cf018078180e0217080234ad01807e1514050335ad01930a0a1605023485018006731e0c14070234b96a070f120f060301ff081a0e080a060103db31d0060c0d410d540802400103083802022d31d902c9177404082b08023e0208030134e8437e06040501fe0105090a29060201fe010e0a0920060235aa2020500a0c1d07080135aa103048040536d802041e040434a00f0107294917061d02050b0101ff020c0a2c050204010235901b027c0e050534b96b020b0135060301b55b34c80216062507032e35ab027c040635aa404107040536d701061e1f05035934d202116b0708161a030201040d01400102080102780602030101b533a9771030050434a20f01072969060334a2100729571220070201805f100c04035c33c6170a1f51171d010301370c0004b1010133b60180360300,543)) else (if page<33 then (0x30fd02b1180f72070f07032f35a30703050706035b30fd02b1180191050434a50406020604660e0206120b0201f80705030401ff03020c040301ff060b030333ab018e6a070a07060302b11801880f0210060201f807050d040332fa01f807080a050301d201ff050c010f060234b96a070807040e070201ff030e030d05025b32cf7a027c07110e080334c90711010d0220070101f807050c111f060101f807030e131d060101990707080120060201f807140418050201f807140d0f11060134a20f0e03206917070201a00f02070a16090701039a02060105080404080414080c0134b96b0608070c0604010605060709061a06090133cb040e094e130606021125040c0134a00f0809204f0218170603380c0003af01023808020206020180030140010308047c030102a3140d21070772070140010308100202040c700301029c07050c310707056d090140010308010302200202041c02021010600301048731ef400e5c0501210707090708030255090102a62020210806015008010711101705050710010d0c4f0c012e2d34a22020410742080101b72d33e810560503060240030135ad027c071131060108010302103003012d34b96b060807042f08012d01b431f70187086919062a090134a20f01304227060235aa01062d34b1771030050435aa202048040335ad01062d34b17a027c050433af01847802040e303c07090301f902042104022d35a406081921370700,534) else (if page<34 then (0x1fc0318041411060136d701020702191d023c0900348301012f850102432eac049003010180010132cf301076040132ff10086e040132ff102003022eef02ea40105605017132c650030131b001d9070907030c0a4c09017c0402027e010302024003013001012f02bb2eef02eb018025060104010302202003013c01023e0204030101fe0102071820060201fe011110031d030701040202012f33ff018406720311111f090201b331ab72027c0f103131021c0b045b32c90201fd0207152308035b30fd02c9170971171b02013b0b00338901022d338702022d338501800301019d329002080b1161070101807c020141050101807c03030301807e020401fc020121040201807f06081320060135af027a0212060a0219070a013383010431e62b0180030233ac01043381067a060401019d329b096c02053a07000180010171329b0e2f4005013c010135aa08385632050108100202020e30030108200202021e20030140400202380802010180020603010439020034be1c11080710061307073a0b0135af7c07030e050201f80703020c30060132fe20044d07142d07015b32d101f807050c070722090130d002b118394f21060201f80703021c050201f807061b040230fd02b118090601881220380900,469) else (0x2bb20110b05030c0505470a0101ff030204083006013291552b0301180504080f050c1040090201ff03020418050201ff03020c040301ff0306030401ff05040810204007000180010132e15201f807141c12780801019d31d8112b060e16070204872eea03c50e0402338b010510060920220c0602048732af080654050102043c030103f001020404380301040c02020808300301048732af0e2111220601028d173085028b33210601041c020208180202101020030140400202023e023f0400592dd90180030101fe0105040830060134ad019d02401f15060201fe01090b2d050101fe01050418050201fe01050c040301fe0109030401ff05040810050201fe01140d2005010601f8010612050406080a09061a060101fe0111150219060101fe01020f130c11070135af7d0c120818033e080031ae01c03e010182050101800101308601c736144e050104023e0301380101020e3003015b31d902c91771030c2d080132df02ce0183030e2b06011010200301404002023c040201018001034002023d04002f33ff0184067203030e080201fc0303060830060101fc0303090c2906015b5b2d31ab01f0010e09031520300718250f0101fc03030618050201fc0309030401ff0306081020060101fc01020918011f070101ff0408030401ff09031014113c0700,491)))) else (if page<37 then (if page<36 then (0x35af7c070e040235af7c0c092a050101ff03050c24050131d502db430844050235ab027b200402021e0202041c020208180202101020030135af7c0d1704020389030b0602040a070201fc0311030401ff040d07091b060101ff0c0c0a1a050134a70c066a0721060201b533a97c018304045c32fc0185730705042d33a901f9030533d801857406040435ab027e05040401fb0411030301f807050c04032f33ab01f8070a071007020199070f02020e060234a7126a07070e0c17080101ff05030911050234ad01800184010b100716080101ff03150c14050103880c11030d13060135af018912140c050101ff140418040201f708061b0708410700048a0101338301022d338102022f32ff0202019d32910180030131b7057b030101c03f020601df200302040870070131fb146c0301030306082b0306070301c03f030204180602030306082b030717080201c03f030e040302a4070f1019070a0703030603052b09060401c03f05030501ff030204040402a4161019070208070306051c170a0710070201fd16290502110960080133cb080202030306082b031e07080202a4161019070a150259090130f301f9261907050501991629050202180f080230fe01c03f1c080c51070132ec30140c0718034e08015d01c0112e090810164a090131ad01d00a0e030618070232ec490e1011050231d20201be02201f070a48090130a202d308030619030b0a47400b00,530) else (0x18001012d31f102bc0324293b24080134b906310744050210010208010204200201200102080102041002016020020270010310100202100802027c01031c01030c0408030101800206030110100202100c020218010308080202180103080103040404030101d127020301e0100804030501200103100103080202450400070708120f1907051d430a01018060100c030306070101d70a0f09040301d7091001080605070101e01008070302440700038a0180020140027e03014004020202027c030140080202020678030140100202020e0202040c0202080870030134d42764030140200202021e0202041c020208180202101060030134b7190708180414054b0901140d021518101207020e01cf22050405050401460a012d018834a5047740060135b2185f04040202023c0301020602020404380301020e0202040c0202080802025b2d33e0450183030507022d33ab02062d33a901ff03020330410800,354)) else (if page<38 then (0x308a01d92c1a2005021010020231d101fb0735095706032f34b4320303180802022eea01ce7c73222c0207025b34d002045b34ce1f03035b34e6070110050120010308020e03013680361c0d040120010308040c030130891b5101f94050200702081802021b03d119030310100202100103080808030120010310020603012001031004020202020449040033d2010233a701022f33a50180030133a106122a6f050133a1063c1e51050132f91b213f040232f91b322e04020e22351b30050101f0080703040602060103021c070101e0180703020c060131fe01e0030d50012610090901018a308d02d0072a10050a0306013b0c0233fc054039040301e0100f0302044807000180010110010208010202200201200102080102021002016020020270010310100202100802027e0208030101800103200103100404030110100202100e020218010308080202180103080103020602030101e010080601470600018060100e010504460800,365) else (if page<39 then (0x600103041c020230cf01bb01c10e3a26060310100202700103100103040c04030101806304180a0806022001031002024d0400181b02d101ae040133fa010233d101022d33cf018003012d31cf01e0100c06060301e0100c03030678070101e00b060b0309294f08012d31cf01db150c061d1c080231fa0201de100216270c0802121b033004084507012d31cf4001a01c0606181c440a0101e0100c03033e060231fa0201de10021606030201de10020d050401e0100c0309050301e0100f030501e01c020601f00c03030638060201e7090c03041c21070202af0c0a0c03091f1940090101e0100f09393f06010f0c031d100f05053b0901181b03d12e040101f00c03091805011802ec019a14040101e01c0303060806012d33ba100183040233fa010433cd027e024c050001800101181b02d1018d22050120010120010204010202100201602004030101f00c03030160200202700103101002020c0202030101f00e020201fc02014b0400018001012d35a81003022f34bd0273040308080202038c07080120050110010308021e030110010308041c030101f708060a040201f807030f0618490700,428) else (0xe022003011001030208180301600103101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e01050478070101e0100e01053c060231a902af100414050331f801e0100e0a050301e0100e0109050301ed060b010207060301e0100f030501e01e020601f00e01050438060201ed0a080504350340080102b5010a01b20d0f17180703020d090201f00e0105410239070101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e030120010310010304087803010909101a22025007012001031001030440020208384003012e52020201ad4f032e04010c0420030110010304081803016001031010020233af01fc0f0c295b06031c0410030120010304020e030120010304080803012d31cd01e010143c1d20044d0a00,353))))))) else (if page<60 then (if page<50 then (if page<45 then (if page<42 then (if page<41 then (0x4030b0103120601039c0105039801050394010503910105038d010503880403111005015b34c81e020b0501359c01022d34f102023499018502022f33ce180801830502349e01045b33f302042f33f1027e04022f319702b10d0102070702070f43300d0201e134e40f030235c601035b34ef02035b34ed020302e015027a0403358f3902035d33e70180030434c44d330604025407000180010130b71b02d12e5b050230b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133f83e2f0302602002021b02d1018903035b31dd01e0100f0a16070310101003010180010320020e0301181b03d11d0402018001032004020202020c030101800103200802020206020204040851040001f00f03020418060130f0018048180718030e08010180601f0302040850080003af0102101002021e01030e020180030120010310047c03012001031001030208780301329402ac14275605012001031001030240404f0400,370) else (0x8100202020e0202040c1003016020020234817a02032f34b40204308a01e0180d1a05030818080301018001032002060301018001032004020202020403015b33e7671f04025b34ce1807015906002d2ec5018003012f8602b277103905012e2360030201f807030e040233d701800806571f020802100a012f2ec1047c045806000180010106022003011c01d201f906051d06011c0101080103021010030101f8071101060a06011801021e020803010401011e0102180802020602570300349c01022d33f302022d33f10180030135cd69020235c838020335e818361c040101e333cf01800e14050101f806011110050132f37c150a0b050135b20e573207010356080001800101080102042002011e01011010020135aa0838560a0c06011801021c04080301060101018219d60209018219d52002085806021e09021c010233c801890d120402180802020404020102550200349e01022d33f502022d33f3018003012d33e8086124540600,367)) else (if page<43 then (0x35a90f0829490602060a090106045a1c040435c00a6e080402046008000180010102041c0301040418030102100202040c02020808100301602002022d01cb31f80f0b1e07030f090401cd30b201e01e0a050a080803021e025f040001fe01050408105e07000180010159328101a30455030c1420090104021e030104080202020618030104100202020e02020808100301602002022d01f9308601e01c0c06052d31ff01e01c0309031408032d01f931e105230305090b0903041c0403011c03eb0202018001032002025d040032e102c9087f061806011257130d17050135af7c06030301fc03030e10050135af7c150f5c05002d34ee02012f8503f00201018001012eef039060030130a302da40084e05012f33ce20403e05017c04020202022003011801011c01021e020403011e01021c04020202025b0300022d5a34c704022d349d02022d349b02022d34990180030135ee5639030101d001fc020401807c02012105012f35831e621e0501022d358918740c06012f349502042f3493067a065a06000180010108021e03010804020202021c590400,410) else (if page<44 then (0x2008020202060202040478030120100202020e0202040c02020808700301023e0202043c020208380202103040030120031f0204063207012a01b607090f05061f090f260b012d2d338401ff1230241220090102021c030135ab027b080402020602020404180301020e0202040c02020808100301048931e1043d0403028e33ac04402d150a6108001c03ea020134c001022d349702022d349502025b33e902025b33e70202338f010234af01035d33d4130180040101e01f030204087007015b33ed011069050101e01f03020438060201e01f020603010d0b03020c070301e01f0306040401e01f05030501ff030204083006020705050806052407021404060b07082140080102ad0c130903080c243d090101e01f06030835060246019a1f07020902131a050a0201e01f03060833060301e00f1009010832023b09015d33e74d33040101e01f0903082d0f31080101ff03063803020a02022d0a0107030908042918070205050731061128070101a001901f090f19100f08035001901f090f1913020a0a270b0134c20103135a26030130fc02d30e0a6818060134c201035d33e76d030234f00667030234c45a1313040132eb0e3249040301ff0302040810060134c45a1b0b600500,460) else (0x2d01b634e103015e01f632eb030101e333d4018d030134e601022d34bf02022d34bd02022d34bb018003015b34b207012063060134ab0e6f060f05012d32ab01ff101117500407090133e25229030203ac31d90e720e05022f35aa020434b971040b046606000180010132aa2001c01c030a130318090133da01fc06021c20470702080102041002010e0101048931c5080854080c07012d31ab01f00f0a0631331009020801020c040803010601015b32b301f0153b371007026f19e802077119e7086806020e07020c01020808020204040201026502005935c1020134e8010234c101022d34bf02022d34bd018003012d34b640310a0e060103860d01020b0501339e427d06040135e601022d35bd02022d35bb020234dd018d02023384018502022f34bd02042f34bb027e04022f34b0084043050231d901801203023485010334b90140310e050303a6010403a20104039f0104039b0104039701040393010434b9780204080402720804026408000386010202ea0180020120027e03012004020202027c610400,394)))) else (if page<47 then (if page<46 then (0x40c0403011002026d04003481010133d30101019d32e6020132d001012f34b0018803010180010133d010205e04017132a30241040132ff10083e040133e3010232c620020104b431f0020233dc0c1b0301100101080101040101026b02005935b702012d34e702022d34e502022d34e30180030134b10107018934af0801400504018932a901f80a0408122f3106080b01358a010434e101042f34df02042f34dd02042d358b02067a05025d34b701202039060234a908067204035d31f102be0801403108080234b108012057050334b10801710602066a08000180010108020e03010804020202020c03012d35aa02032d35a802032f34bd026b04030808080301100206030110040202020204030133d70b521a0f0502038c070107016906006f2ee50202592ee3018068040001b733d4018c03010180010106021003010c01015b33d90180030234a9080672080906010801020e020803010401010e01020808020206026703005935bb660300,368) else (0x4020603012d31f702c331251a0602040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135d9010135ad010134ff01015b34d6020101e301022d34d4020133fc010101800101018933e17303012e35a267030103dd2ed80391460401358f01025d34b420030108010104010102730200018735af020101e134d50201358d01022d358b02022d35890180030102983f0402142404081e09012f3583018003023585067a03022d34ba4031040232cd02b00e0a0707041e261a0a02338101fc0608064f210406720a000180010102020c030132ad181b02ff4b080602020602020404020235b07a06020871060034e301022d34e102022d34df02025b34b302025b34b1020201e333d70180030134b3067a03015b34b901403905013282019101a60931100e010b160a0101e331aa2501f80a04081260090232eb0e12204908060101b532a501fc0c0f0920400a090201b732eb404906027007000180010102040c0301040408030101e32d33ba02402e0602020e026f04000180010104020e030104080202020608030101e32d31ff01bb41030a22046d0a00,425)) else (if page<48 then (0x1c020100f040201c02018030301c030020401e010080703018606000180010135de41170d1201810600308101800180030001807f020035ad01022d35ab01807e04000180010101ff413b027d050035af01022d35ad018003012d33ad01fc0c092f060233af01fc0d261140060133af01fc0d024431060133af01fc0d12251f210701338702a40d261f131f0701338f029c0d262d07030e0c090135ab0d12251c0303140a090135d8010435ab027e027c05000384010202ec010202cf01020202018003010240400301018119d60205018319d504027c0406017c01030202027b040001fc020121600501181b02ff52040101fc020141040201fc03020401fe0121204005011b6b01e01f05043813137a0a00018001015b328602b333170d1208080102020479040035b00102358701022d3585020234ab0102018934a90180030101e3319702b00a02030732080233b2010632ab01f80d1b20400601338701f80d12482106013585010431d90e57030230f9124315040231d049170d1b050101e3328601e70121180712080234ff0d12291807050d0f780a000180010132c401b11e01c0171810120e090202060277040001ad01bc040803040313130703760c000180010134fe023e030234fe10304c04012f3583067508750600,476) else (if page<49 then (0x1c1030b0208074107027501a8070708021007050106120f28050401910e0121160a06042d32fb01c0300807060301f107030421050201c0310e051c05022202af11010f3f06035b32af01b70723170707030703021a040803020c0e021e1a070502d7021e0218050211080201e11707050c050201e019060533050330a201b101dc1d040401af121f03052f8501bb019f2404062f8501bb01c0031d05052eea1b516a018f1030110805018d0401a229040d100f0803141104080703090c080302ca4603071001030b0803308d02d70a201005050a01b60a20030d050a08031001d010080a0706032e070a0331c401b60a040417201701090a020f05050f08071b08080806080c0211190e0703060111080312200601060b06035602eb0e0109100604029f1e170b180601020708060b0205170303010d040101870900359a010103ac318b65030101e0100807040201e0100e030301f008060141050101c0300807040201c0300e030301c038020401f0080601210501038215020101c0201807040201c0201e030301c038020401e018060111050133da01023f050507100109040c09011c110803062d34da1207070906041e190703060e010b080102f9080703020c08070202df100e0109060a070101c020100f040201c0201e030301c030020401e0100e0109050131be0102039f0103039b01030397010303930103038f0103038b080401860400,523) else (0x33ab04060e0404190f02060d0b041907090f070201c31a0a18040301c0200709010e0602028809100f19130603019f1034100403019f241d0305043401ac0c04040719100904018d01a63003070907030c09022d02e303180404038907030e0901030b08020c0804030c0a1507030a01b60d040f0a10050a0902510291100f30050301af121f17040302e120070907050301d70a1a04040302ca46030711030307031a1f050108050202e02902030517030403050a0b0138010201c03806010523060220200202180102300103101002020801023e01031e01030e0208030101c0200717011106020e2306070b05021e190713040302b62611070c040308080201af181910040401c02007090f05030c2808030507080703200b020702b63707040507030503070a013801a81807050330070301c0201003041c140c0309040f07030c018f20310b05030c08030289083007080505070104010102b30806015e05023e0102221ab60203221ab50203202002021e0102300103101002020e01022d1ac602042f1ac5040c0402380103180103080802020602020101b7010901a70802040c040b07032d2f2d31ff01e0100807410101870b00,440))))) else (if page<55 then (if page<52 then (if page<51 then (0x1c0c110c180503019f30020501b718020501cf1811030501c00f1203041e01a201370717060302c9310e030402fa010602ee010633941702080406380707070404121e0307020509070301b71824050705020609060b1e050401c227200117010607020a07070507040602041724030112060130010220200202100102380103180802023e01031e010306021003010711010f1a07060401b718290601051c070201b001c33c03044902b304022d0e060301b001c03f0509050301f9070f02101a070707130a02029e152c070e040f070218070804111f06030804240804030f07010185019f07183a0504019f2237030407111335040407050a21040501b201bf1029040401c02018030401e10e090705050202a937040c0c0703020d09010c010101e010090604031b01830401ca22040807040401ec0405030338070202aa0e3a080403029e18290e011e060232c503020c1005042d01e332be071f022f07032fd81b4f01fd020903090c20130b0301c0013703042eea1b01bb0196193107070301f10a0418040202ac03300f09150602380197110718050502bc010838019f091004063801a807090f05053801ab0d0b041906042d6001900e0107210f0a100a036001900f0918230d07030f05230305190f20090f0a01870700,476) else (0x20b01091820060501c31d100f0403081d0b05030c06030401ab02020829060602ec01070291040c040b050301d6070d130a150a0306090101c020100f05050201c0201f030401c030020501e0100f03042c0b05030c05040c141c030903030204090101a701073011031c0201880900018419d40201018419d3020110100202180103080802021e01032419d202052419d1041c04030e010306024003015501d6010709090f070301e0100807053d060102aa110601210f30070101cf10190601052b070102af050901211728070101e10f080720050202bd1008071905032001c01807051406032d32fb01df03052d34ad08071e050501c31c11080705022601ca0f071008071b0509022d32f901b7390b0422070120010201e0100f051d05023010020238010308080202221ab60203221ab502033e01030e0103060220030102ba0503071e2306022d32f901df030508020e0208071907031f0a0101c0300807051d060102ba1509011127060201b001c33203040c12200a180502010c15270e0a060201c0350a050c07060201c00f1107170118070101c020020501c007191e010513070101f107030410050201f10707050b050201c80718013905030185019f071804360603019f2435071201870600,467)) else (if page<53 then (0x2b30806011f2018070201c02010080705012001031002060301400103200402020202040189040002b00f05050f080741080102b201060401d10b100f050301cf14100c04030198070812040501e0100807040301e70c0804040301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e300701018101d0140d2f0502061b0f031d050231f002d6020807110f070202a501075001a8071110050407140d280403018801b6080231070721080101a708120807031f1f080101c0010507060b380404060b10030503110d280404061b0f1904042d34a10721210707031e090101c030080705050201c0300f030401f0080703021c0601182703020c07050418090132d801e00e0b06052b070201e1061206031d1007021b6b1801ce120703021303260b03019801a60a0e020807111807110b01321404030a04100701050304030e0504029c0312131c041f070301a201b20e310e030d070301c0010507061b38040418070804290504029c3f030e1007060301d72404030302e9600301030e060101c020180705050201c0201f030401e0180703020c06010201de020e0f053107020d0f0d040807160b08010198019f05020a0e112907070a0b01019101ac142803050f070231d527074d40018f21090f0702130c0a0e030283111e0f0109050702300b040903030603090901019f1031030501c020100f030601880700,533) else (if page<54 then (0x1c020020401af1819100f06060104010102018b020002bb0729070927060113029d0e0107021807052d01f00f0901170313080313029d0e01071d040f0a260a0102b329040f04022101fd020903070e200e240a0102ba2902080b050202c7010502c2010502bf010502ba010502b7010502b3300c0222050102bb010602ac0730030402ba29070908050201e130be02e81108071f070107062a1907050301cd022e02080205031c090101051923040c020c0105040c0c0102be1e1903040289180705140717070202c91f19070314060202c93008070512060201e92018030407060201e9201807050208070102b329070920070601070c02ab08010526040a0406180c0202ca0711101a011d010909032d02df041a01030608080202b329030d120207050304018a0b0010100202180103080840030108023e03012001031001030804020202023c030120200202380820030140010308021e03014001030804020202021c03011030020220100202380810030140020e03014004020202020c03010838020220200202200103081802023001031010020230010310080801890400,419) else (0x10300202201002023c0410030101c020100f040140010320010302b13c060510050304020e0301400802020206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101a11f3c030201c0201c030201c030020301e010020301e7090c030401400103200103100202018d04007e01e0110b0309060201e0100c03030638070102c5010602c0010602bd010602b8010602b5010602b0300c030918060101c007191c03050201ae0201e01505020111080101c0201c03040d3807030603030e080101c020020501c11f1c0309050201c0201f030401c03c020501e01c03030608060101c020010f010e05070101c007190718050301c020100f040301e0070907080302018c080033e10101019d32c6020101fc0201700401600101400101300101240101220101019f1e2a030301bd03271814050101bb05201f12050110010101e0071701060e060101e01e01090b050101c0201f09090501080101019f1031100f06018b0700,378)))) else (if page<57 then (if page<56 then (0x1e01f0302040806011c0103071101020408031c0407110303010306090102bb20190f040302d82008070603019007001e01030e0240030120010310010302043c03012008380301400102100102022002010818020131fc6e01c0350a0b0716080120200202201010030140010320010302040c0301200802020404080301023e020220200202201e020230010310100202300103100e02030101c020100e01018f060001b001e01e030501e0100e01050438070102b20e33030502c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101bd0a160a1811060101c0201e01050c060101c0201e010905022d02bf043a010306070201c0201f030401c03e020501e01e0105040806010183019f0d1e161e010904040a01141d0b05030c03018e0800101002021c01030c0440030120010310023e03012001031001030408020202063803014001021001020420020101c00b10081c05010818018d0300,362) else (0x2001031008020202060202040438030101ff060a20300501050407200302042708012020020232fd0103301020030101f0030c091b1d1f070140010310021e030101f00f03060734060201f0030c091f1c060240010310041c03014001031008020202060202040418030102b10d0208201917070131ef400202103002022f85038a020320200202200103101010030140010320020e0301400103200402021c0308042905031c030809081c030c080101d70907110f0a10050a090101e71803022b050201fb04030d040232af0103400103200802020206020204010301ae0201db120f0104070202ed060a0303050201c020190602080601328302ec12020705060102b32c011d010c060201cf2d020401ef0d030a040231eb3c10030301ef090706020191060001e0100f03023c060101e0100f0306050201e0100f05040301e01f020501f00f03020438060101c0300f03021c060101c0300f0306050201c0300f05040301c03f020501f00f03020418060102ea32f91b3711050101c0201f03020c060101c0201f09040201c03f0302040801900700,408)) else (if page<58 then (0x1b718301104027301c00c32010b0613080102a4182d14040202a5043c0513110601029e020c0901301707020a380205070a0607020c360204080c040d0801019f1e231f04024001a01e221e050302b329030409110603030b10230f0f060302df0d0809010c06010f090304111206080c070a02019f1c020403120a41040302a51c241c04031001d00b0809050302a9172a030502a02129030502bd38050f08030a070108010101c00f20100402019f18020411030441040302ad01064001a01828040401c020020401b718110304221a02010318060302a00f290a0204100808031f190705040706070104010102019302002d31b7020102a407110701470601040b040c0444060102be010502bb010502b6010502b3010502af010502ab18040242050102b7071801103706012d32fa01a907070a0e0220090202b007070a0707041e08020b02a50703040810070402b70302020a0e11112609012e308d02c91f19050330bb02c91f12070717070102a20d130b350d0601232001de01051a06040216200c0c0101f90309020c0c0429100b0a0102be010602af180110300706010f02ab041404060b032d030401920c001b02cc020c2005021b02d119030310010301f00f0302031040070120010310023e03012001031004020202023c01910400,483) else (if page<59 then (0x2801012401011e01011001013801023c0408030140010304020603013c0102380802020404020102c841020302dd010402d9010402d4010402d1010402cd010402c83804030202c83306030305014001030802020301524201bd030e3111100101950a0002bc010602b9010602b4010602b1010602ad010602a81804031130060102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e10060101bb14200d0309060101c020020501cf111c030306060101c0201807030201940700358d01015b34b6020101e334b402012d029133d9030101fc020168040160010133df57020148010144010142010133ce0f012036050101fe014127040102b80429030302a103180920042507012e010202a93c0824040120010103030503092a07081c090102c72d0f1b0401020c0c29040f0602029e1533030303041230040302c7022b060e160601040e430302029030e03b0f02b3012011101501930b00,358) else (0x202002022018020233ab10100804014001032002060301018b0201c03d0502040602110a02400103200404030101b90720190602060101bb061f1f03010199070001e0180703023c060101e0180711040201e01f020501f80703020c30060102b93807030e10060101c0201f030204019807002001020801020240020110300201380820030140010308041c030140010308100202040c1003012020020233b50103200103081802023e02080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806010197060002ba010602b7010602b2010602af010602aa010602a718020507030e0a06011130080101050418060111082809014201b607031e1a0711080201c0380601050c0602080708012b07050903100a0102b30428070e03010f080102a7050901070801112008080b0101050c0d23050501c0201e010504060102b7031807112d06020711133507050202cb281703210503221a02010306120102040301960c0060010108010204400201103001950300,394)))))) else (if page<70 then (if page<65 then (if page<62 then (if page<61 then (0x2af1c020930050101fe01091b040301fe01180c1d230601400102040102022002010818020101b90719071906060120200202201c02023e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a5204033c01031c0402023c01031c0202030101c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c02011130060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d02010918070109090d033e0502221d030608110203019a090001f807030213050202b7030401070948070134910103180802025b33e6070140050120010308023e030120010308043c030101f80703052805023499010320010308010334c601100302020e0202040c30030132d801e00e0a07052b070101fb0403152028060140010208200201021e02011010020134fb0c020131ef40020208380801990400,354) else (0x2100202040c0202080830030101e0110806050429070102ea210202202002023e0220030102041c0301400103020818030140010302100202080810030133ab02130d040120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe0105040830060101e31c09080f21060101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e070001fc0309080b050201fc03120a4405011c0440030101fc030c0c093f060120010304023e030101fc0303250402200103040838030120010304100202020e020208083003014001020420020103901e020101fc03181028050210100201202004030160019c03091f280d070201bb06200304018101c11d03160503070103ac0102200202019d040001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a8010602a53c03030e1006012eae03ad02019c04006d01fe0160040120010201fc0311110402040102024002011030019b0300,386)) else (if page<63 then (0x380102040802010c1ad802020c1ad702023c0102380802020404020102b445020202cd010402c8010402c5010402c1010402bd010402b8380403040140010308020201a5040002bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c18080102cc010602bc0c041904060e070102b00c0305070c10190c0901010e091819080605080101c0300807030201a4070002be32f952030120023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c020208083003012f8502ea0203202020030140021e03014004020202021c030140100202020e0202040c020208081001a1040001e01f03020408300701018b01c31c2003060602018b01c03f0302040602018b01c03f060318060104111017030e06020703021c1703020c080201c0011f1f05050401c03f03020408100701040708012805052d34a6042117030e070901a00a001e0240030120010302043c03012001030208380301201030019f0400,378) else (if page<64 then (0x1f00f062204030c030c18041907070101f00f0302073606027d19d202037f19d10203400103100206030101f00f0302053a06027d19d202037f19d1020340010310040401a9040001f0080703023c060101f00807031e050201f0080705040301f00f020501f80703021c20060101c0300f03020401a807001001020801020240020120200201380810030140010308040c0301400102100102300802020208020130100202300e02023801030808020231990103380103080602030101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a609050a1e0320070102ba0e0118061a09070102a3030e102805030711101b0d07060201b70a2f0b040301c0300803040301a60700328302f802015001010801020440020101fb0411071824060120010201f00c020301f8040320040101ff110709171c060118010114010101f8010611311206010e010102b00d23100c0501400801a50300,362) else (0x3919910208360502301002020c04020101f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101f00c020401f9030321040201f00f020401fc03091820050102a1030a0334100601339001026f32a3020202d90804020e0226070233b20103019d32970c0201ac050002b007030202084107012d34aa02032d34a81003022d34b00203080802025b34aa0f030334aa070803035b34b2020402be010502ab01070140050110010308023e03014519d202034719d1020310010308043c03012d2f2d31cf01f80706032d32ab01f8010605032d32ab01f8030421060201ff03020c10050201f807140d2f05012d34ba02032d34b8020310010308010334b1010502be010502b70801200402021e0202041c020201f8070315040301ff03021318050202c007100c20050101f708062a04020c030507150c031808012e30c1028a02280f11070133b3010240010208100201020e02016f31e0400302083802026f329002033010020233ab0709030230080801a90400,390)))) else (if page<67 then (if page<66 then (0x40020e03014004020202020c030102060801b1040001f00f030204050201f00f060338050101f10608050537060101f00f03021c050201f00f061b04025b32b301f1020c09060301f00f0306040301f00f05030401ff030204040302aa020b01070218070201f00f0505172006010c060a14040201ff05040118021d070101f00f0302071c060201f00f0a1806050201f00f0c18041901b00700441a940202441a9302020e024003013c01011001030208380301100103022002020818200301300102551a820204571a814003033e021003010c010101ff0501083a050240010302080803013e0102301002020e0201af030001f00e010938050101f00e0121040201f00f020401fe010918200501019d3290040f04016f32c30c030101c03e0105040801ae07006f32d202010c044003013e010101fc0303150402100103040838030101fc030903152f060101f00f030618230601100103042002020818200301400102300102041002010e01013c01023719920208360401ad0700,381) else (0x2501f807030202010732090101f80703020c30060101f80703021c050201f807061b04022d2f2d31cf01f80711070301f80705030401ff03020c10050201f80711030d20060101f90605130a1f060101f80711070c1d060101f80703022b050202b00703040809060301f8071404181101b80700060240030101f80304030e31060108010302103003012d32ab01f807111021070108010302200202101020030101ff140e0e12050104030b03270a0601083802023e0208030101fe0105011b20060202040b10061a060201fe01051c071907070140010302040403014c0401fb030b0a2607030901400102080201b7030003b1010101f806011130050101f8060121040201f807020401fe0111102001b606004201014001012501f8070315072707010a010140010204080201380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040010023e03011004020202023c03011008020202060202040438030110200202021e0202041c0202081820030132cd010310301001b10400,393)) else (if page<68 then (0x101020030101fc030315091b060101fb04031e17050101f50a11050b15060101dd041e0504080d01c10800038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c0202081802021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a080101fe0114141901be060004023e0301380101020e300301021e2003013c04020140020201bd040001fc0303060830060101fc03030e0729060101fc03030618050201fc0309030401ff0306081020060101fc031216040201fc0303190c19060101ff090310141101bc07002f850102432eac03900301020240030130010102f001020401030220020201fc03110b0620060102f520080e04013c01023e02040301040201bb03006d01fc03030301fc0201212005014e0201fc01040d2b0701ba09003c0101020e300301021e02021010200301380802010401b90200,408) else (if page<69 then (0x1e0180703020c060101e0100f03020401c807001001020801020220020101ed12060a1805012001020801020210020110100202100802021e01030e02080301200103100404030110100202100e020218010308080202180103080103020602030101e01008060101c706001001020801020420020120010208010204100201181b02d129040201d31008080c050110100202100802021c01030c0408030101e00711030201e01008070401200103100206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c504007e01e0100c030306070101e0100807030201c4070002023c0301020602020404380301020e0202040c0202080830030101ff040e2a0401021e0202041c020208182001c10400,307) else (0x1e01e0105040801ce07000c04200301100103040818030101fc03030e0b140601101002021c0410030120010304020e03012001030408080301041c020210100202100103040c04030101f00f05040118060220010310020201cd0400181b02d12e040101f00c030918050102a4030a070c14060101e01c0303060801cc070020010120010204010202100201101004030101f00c030301101002020c0103020202030101f00e020201fc020101cb040034d301032d34aa1003022d34b202030808020234aa0708030302ab01070120050110010308021e030110010308041c030101ff0305101805012d33ce20030210100202180810030120010308020e030120010308040c030102ec09200302081802021b02d119030310100202100103080808030120010310020603012001031004020202020401c9040001f0080703021c060101d00d050208051401c80800,336))))) else (if page<75 then (if page<72 then (if page<71 then (0x1c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d7030001f80601111001d60600080102042002011e0101101002011801021c040803010601011c010218080202040402010201d5020002b4010502b0010502ac010502a9010502a5010502a00403111005012d33f302022d33f102025b33ef02035b33ed040201d405000390010210021e03011004020202021c030110080202020602020404180301101010030103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f030204050201f00f06031801d006000e022003011001030208180301101002021e0210030120010302040c03012001030208080301021e020210100202100103020e0201cf040003b1010101f00e01091801ce0600,304) else (0x601010c010208080202040402010201e5020034e601022d34bd02022d34bb02025b34b9020334b1010402be010402ba010402b7010402b3010402af010402ab08040201e4050002021c0301020602020404180301020e0202040c020208081001e104001c02ea020101ff030204081001e0070002041c030102080202040418030102100202040c02020808100301021e0201df040001fe010504081001de070004021e0301020618030104100202020e100301041c04030120020201dd040001fc03030e1001dc060001e101022d33ec02012f85010203ab2eac02f0030102022003011801011c01021e020403011e01021c040202020201db030008021e03010804020202021c030108100202020e0202040c100301081808030120020603012004020202020403015b33ce18070101d9060001f807030e1005015201ff050c010f01d8070006022001d70400,334)) else (if page<73 then (0x2060201f7040004020603010404020108020201f5040034db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f302002d01b633d501f2040002020c03010206020204040801f1040002040c0301020802020404080301121ac60203121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed040034ba01013381010132d3010132960101019d31e6020131d001011001010801010401010201eb020034e901ea020008020e03010804020202020c0301080808030110020603011004020202020403015b34aa08030302b7010502a40701070101e9060006021003010c01010801020e020803010401010e010208080202060201e703005b34b6040301e60500080102041002010e01010801020c040801e50400,306) else (if page<74 then (0x1f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101f1010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d020002900101028801010284010101ff010101fb0289020002020201fb040002020401f9040002040401f70400,285) else (0x1cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d0010101cc010101c8010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001da010101d5010101d1010101cd010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f802a10200,278)))) else (if page<78 then (if page<76 then (0x19b010101970101019302f1020001a9010101a5010101a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101b1010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b9010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd0200,278) else (if page<77 then (0x1930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c01010197010101940101018f038d020001a8010101a4010101a00101019c0101019701010193038902000197010101930101018f0101018b01010187010101830381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a002f10200,278) else (0x6101015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a010101910101018e01010189010101860397020001a00101019c0101019803910200,257))) else (if page<79 then (0x3e03df02005301015001014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015301014b03d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015e01015901015601015203cb02006701016401016001015c01015701015303c902006901016601016201015e01015901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016503bf0200,216) else (if page<80 then (0x2d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501013101012e03ef02004301013f01013c01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005101014e01014901014501014103df0200,214) else (0x2b37ab02002b36ff02002b36fd02002b36d302002b36d102002b36cf02002b36a50200018701015901012b01010236a302002b36a102002b35f702002b35f502005f35f202005901012b35c902005901012b01015c0235c703002b359d02002b359b020002bb0101029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd0200019b01012b33d1020001b301014301011533bb02001533a502002d33a302002b32f902002b32f702002b2ff10200152df702001804e702002d2ff404cb03003504ca02002f01012701012301011f01011b048102003103ff0200,236)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301).symm
def seedValue (i : Nat) : Nat := bankIn (if i<5172 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<5172, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨1150,0x364020c07003301600a5,83,0x27947b7916014d411f84b30b0527864eb09d00a2e0f8004a009691f41382418882f905b00480a207dd85cc0e2807041c402ff05e80bec18b01a903420188025856a067c3dc071408d911a03f107e286241d302ed891c922116fa502c9c200b4002e135ca038a8b23ac49545fd85ca137a27b8501885710f8435099e8fce183e4b982568ae708ca3c08a068a9b28265064a0f08df122626d0a110600⟩,
⟨1482,0x1b2005882940c2040,21,0xb311f6411e433310011f7c1dc03000fce08ca3c08a068a9b10ae21f086a08df28265064a0f1422⟩,
⟨574,0x1b20070033014a065,60,0xada15a8429023e0c1431887140b5b12cc0cf869180500096094400f06f6025a3f1031212390c004db09c20fce01682a2c8eb085710f83f7881790d41cbc502c74c006a0dc23ee434580e324c411f82e504ad15362b9c2328f02281a504ca0a140711be244ca0c941e1368508800b8c1f⟩,
⟨1389,0xd90046017e0af0308100040019,14,0x23887c00ad4416c7ba0a9b10ae21f086a08df28265064a0f1422⟩,
⟨574,0xd9003801980a5,57,0x4480f5807040ce804b067c38a0467856d26f647cc5a58b09047c3f788178fb91f761a2c071926208fc17282568ae71f883f145db123907725098629005724422df472f140b1d3018009c20fce01681194781140d002e307c54d885710f8435046f891328265064a0f1422⟩,
⟨1150,0x1b200c804601c20da06082fc1600af05002600b4020,20,0x18b80cf8257808e019412383e0056a20b637cc7ba0017183e502c232940d28265064a0f1422⟩,
⟨2239,0x1b2010683301600a5,50,0x45f852c067c01a0031001e025628b801e848804381a2c7dc8dc0205e11f893106240772509862900572816180099e80b408ca3c08a068017183e26d08eb0a9b1f3023607e293841f9c215c43e10d411be504ca0c941e28443f1011f0913⟩,
⟨2493,0xc803841920b00500244118087,2,0x62b0e3e⟩,
⟨2563,0x1b2008c03301600a5,56,0x608068002c005900c40cf84de812b095e28b80e6003d091008703458fb91b801c50817847e07725098629005716fa502c300133d01681194781140d002e307c4da11d61536501c7cc08d81f8a4e107e7085710f8435046f941328325078a110fc4047c244c92a88bf⟩,
⟨2239,0x1b2006602c014a011,67,0x1b8429d8fb905283fcc7e5852c19cc3d748ca8ab11d4845345a58a4312cc2c280958128025a24fc00e806200963f3475e0624176c2df43001396279602d02328f02281a005c60f89b41516475854d9414280e440087f88d01f8a3e609c20fce1f88215c43e10d411be244ca099419283c508811f126f117e49849318a03⟩,
⟨5172,0x6a6b3f819008c838417e0ba05802b01400910438134074019,14,0x12012800a0259862e006a1be61c94370902f16fa506405a0017⟩,
⟨574,0xd9003301600a5,53,0x460d6e08702578966144e1a2c4de8c561f723700a1a033e117e50cc9330a032200234046c0fc41f8a2ed81dc942618a4015c00b8c1f16fa502c99e93841f9c1194781140d1368475854d9414280e3e6011f085710f8435046f891328265064a0f1422⟩,
⟨2239,0xd9004640c803801800a4048008,10,0xfb928a160e498c9300bb616fa5064a0f1422⟩,
⟨433,0x6c801980a5,51,0x49540d9801e144e04ac6730a2e150600f407c88bf12cc06c47e48fcb166201a82440fb20dc238e0124066620023ef83b8023e2828215ca038a9b21a821f046f891313681890a058600272c3f3805a04651e045034a099419283c508800b8c1f⟩,
⟨574,0x6c801d00c405882940b2040,20,0x19cc450c2578ae7153647582e508df183e4e587e704651e045034a099419283c50880d88a83⟩,
⟨2323,0xd9007202300e806202a013006402080c005c0240100044018008,24,0x28a493c0f3005e12cc339851381a80352067c00c8a8301f21220232940d2826005c60f81fd0d165064a0f1422⟩,
⟨204,0x6c802300c105d02c414a008,51,0x4a3051f05a600f2033021d00cd213c1f0425881db23d22b9c15f891303fe2474487023e038003e419f0fc91f962cc42440e340e4a3ec8345902f200218905be940b0c004d509cb0fce01681194781140d28265064a0f1422002e307c3b80fbe⟩,
⟨574,0x6c801760a5050005c02200d,24,0x85015a83e08f2a0a5847a42930060057e0b5c7e28ebc002e307c9aa0fce08ca3c08a0690d428265064a0f1422⟩,
⟨415,0xd9004601d00c405d829414006401800a4022008,32,0x12cc24ac6730058144e0c100d4819f122608f89cb0fce03802a0c0e604910c0002d000b8c1f08ca3c08a0686c803fa237c86a141328325078a110624⟩,
⟨2563,0x1b20104847014a0a004881900b20560260104018008,29,0xf5b1b3236c42960ae7052a12745170926126e00749548fc51d78189030013541f9c02d02328f02281a504ca0c941e2844005c60f81b1⟩,
⟨2563,0x6c801d00c4052828012206402c815809804101800a4018008,24,0x1c7834c04b3029c036403749440a03002e307c30013961f9c1194781140d28265064a0f142203622a0c0ff0624⟩,
⟨3159,0x39019007403341920c40608244118087,2,0x71e0c57⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨5172,0x6c802300c10588294052008,51,0x3e0456d0a331c8215a85678ae70930079824e896618ae0b5c501833e033e3f247e58b311f641b20a13140b267a4e589e28fce0ee03ef84ed01b1121c245c01e8a830398124446f90d40198180005a0017183e1194781140d28265064a0f1422⟩,
⟨5173,0xd7a07802000e106c034019a0a004f81800ac054,5,0xa331f0245d456d0ad9⟩,
⟨5174,0x364024a08c04001880a505001640ac049,28,0x1f0228cc56e8ea422e250d42b50ae7079a126024e8fcd1d7850989e28fce01681194781140d28265064a0f1422002e307c0d88a83⟩,
⟨5174,0x364024a08c04001d00e4062029414009004400c0018008,42,0x5d0943316d212c492c91fa15ce06cc6761143144e34bc6730966286c2ed89108b7d28164e580d8803d21743f109f48fce1f9a2a0c0e6049111be180005a0017183e1194781140d28265064a0f1422⟩,
⟨5175,0xe403a01b00d00678324110087,2,0x6740d33⟩,
⟨204,0x364011806082c414a008,50,0x56c8ae7224812748888966286e27b851381a80352495400f093f286c08f819f0d4f1f743eec341068b28682a0c0e601c0122e243824888df21a80330312140b0c004e289cb13c51f9c02d02328f02281a504ca0c941e2844005c60f8770⟩,
⟨5172,0x364020508e03601a00c105882940b2049,37,0x3c609e014b02b50f5b156250d456c8917121c237c54d8ae70738126024c849d1f8a3af05db03b9284c18009aa13c51f9c02d02328f02281a504ca0c941e2844005c60f81b1⟩,
⟨5174,0xdbe08242200f007503900d404902080900400140088030010005,5,0xb1e16c404a80d5801d⟩,
⟨5176,0xd9003041620a502c0124082008,49,0x56a1e54023c293052c15ce018015f82d7286c0cf88010878200238b87d90730121c3f1475e0624282e48845be940b0c004d507e700b408ca3c08a06941328325078a110017183e1dc07df126124ac498c5d2143324cc03305db1239⟩,
⟨1482,0x6c801820b10528124080008,27,0xafc19f01b21f3038e03330ae7280e435043e05ca11be1890a05940d28265064a0f14220c004d507e70f020ee04a2893180cc⟩,
⟨1482,0x6c801a00c10588294092008,8,0x28682a0ca1c05ca24c049b893080cc⟩,
⟨5172,0x1b200a203401620a502c8130090045,15,0x3ec87dd0b3119cc249849b893f183e4e587e70fbe12cc5078a110a83⟩,
⟨5176,0x6c801820b10528244082008,15,0x2cc47d901fc1c5c1a083120bb616fa5064a0f14221f9c1dc07df00cc⟩,
⟨5172,0xd9003401820b10528164082008,45,0xd3319d2353c7dd0a330d1612a425301d915ce019415f833e28700074a1a09da123a24387e68fc50c485098a059354272c3f3805a04651e045034a099419002e307c0d887702552498406609660b945078a110a83⟩,
⟨5177,0x364024b06082c414a008,20,0x166222fc2440fb20ccc400486a087c0c483f382328f02281a504ca0c941e28441dc07df00cc⟩,
⟨1318,0x1b2012508141820b1054829402200d,33,0x2dc05e815a838c0f2a0f821958293052c23d208f80308060057e0b5c7e28ebc002e307ca0694130c004d507e7090e11be1b208008878282e5064a0f1422⟩,
⟨1482,0x36400d006082c414a008,37,0x93f035a00742930fba1f641cc0a1a09660b941890300136c272c3f3805a04651e04005c60f87701f7c4980930925624c6033019f143811be50e4a05940d28265064a0f1422⟩,
⟨204,0x1b2006082c414a008,32,0xd16076429302bf0366289c2e5033e2870243846f943924ac498c93000cc0c48502c30013541f9c02d02328f02281a504ca0c941e2844005c60f8770⟩,
⟨1318,0x1b2006002c41500a5,32,0x2286339857384af150611e43980fc91f962cc47d9068b183e18009cb0fce08ca3c08a0681b10ee03ef88eb0a9b10ae21f086a10fa28265064a0f1422⟩,
⟨1318,0xd9003001620a5,44,0x1cb433a48fa11131a663388673114315ce12b42578a8301c8353c7dd0e2d1f7614983709414205e215ca038a9b21a821f08eb10fa1d3048e400b8c1f24424e587e704651e045034a099419283c50880d88fbe⟩,
⟨204,0x6c801620a5,16,0xd040cf8027804b0198149800b8c1f28161194781140d28265064a0f1422⟩,
⟨1318,0x1b2012503841b00d706082940c0009,46,0x6f811bb213c2b6057413c51f724dec80911f22022348c633936c1f761a2c02792392442371c6968c6a19fc4e5867c0e2701984cf47e702511c782598028033e0096005c60f84651e04502ca06941328325078a1101b1⟩,
⟨1482,0x6c8012208f030810407c037010007c03a019,7,0x11ec2348c1f28265064a0f1422⟩,
⟨1318,0x36400e10608294082009,60,0xa4c453c87e067f1aea37c084f0ae80b9416183d591f227cc4dec80890121a4614b02b50c6218ce31906d88c7b19fc33e07138fc524723148a0b92210c004cf49b613841f9c03301288e3c067c012ca0581b112cc01407dd8fb90d16013c00b8c1f08ca3c08a06941328325078a11091d⟩,
⟨3298,0x3753b2011686d81ae0be05b829814a06102080dc03a009,33,0x47b0fb449d05fb10ad24da49cc766815c053632b46748a6a1f843f1000c860004a2012819f004b2816259802804651e045034a099419002e307ca0f1422⟩,
⟨1482,0x1b20048823c0c204101b808003a019,9,0x5ca0af615a86308c1f28265064a0f1422⟩,
⟨644,0x6c804621b605f02dc14c0a504f02580c204101b807c03a009,39,0x49942128471095a0a1027104070b1411a04f70ce812ae2f1c0ae8ecd1f843f1000c82510094259802805ca067c012c00b8c1f281611a4300042808ca3c08a06941328325078a11057b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨1129,0xdbdec8045010007c03581920c505282340d006102080dc03e01d,35,0x1f9847c0ba108e209542598a9a21b239646e38dc822263f347e28e98176c48e41dc942618a4015c00b8c1f16fa18009fa8fce08ca3c08a06941328325078a1101b1⟩,
⟨644,0x1b200608294082009,82,0x5d08829286628b81de926614a60f0077a8a831a5a11a465702840af610a01938e231224316c2e50ce21746150c5b48d750a5847e88f911f426f636c480b1011202640487d8890d16b642783e08c2623d22b9c293091d09223a605db123918a448845be8600267a4db09cb13b31f9c02d006602511c780cf8025940b036225980280fbb1f721a2c0278017183e1194781140d28265064a0f1422⟩,
⟨644,0xd90030414a009,24,0x1c5030b846f82841c78259819f00500096094400b8c1f28164cf47e704651e045034a099419283c50880d880cc⟩,
⟨1129,0x6c804960a50500244110080,38,0x93100e325cc1a2c2e7058a1f7212bc4f7102f0ad42b9c71e0a2718c63188630833b185c33f800b8c1f0c004cf47e704651e0450340d880cc23ac435054d941328325078a110399⟩,
⟨1137,0xd9004640b40580280124052008,14,0x58386b2023001185db0017183e2df4a0c941e2844498095b1263⟩,
⟨1129,0x1b200608294122040,42,0x29b056a0a583dc86d88dc018ac289c23880f9091012bc4b3068b188c31142348bfb119e23407140fc41f8a005c60f8600267a4e107e704651e0450340d880cc0508475854d88df28265064a0f1422⟩,
⟨1203,0x36400c806082a014a040,34,0xfc928a0682498c93088bf01f212201c4068b1f881890300136c1f9c02d000b8c1f05080cf8234940b12cc12bc2328f02281a475854d88df28265064a0f1422⟩,
⟨1318,0x6c802320c806082940d0040,60,0x21fe23405b10f98071e2b9c10c034e1f883f1491093841f9c033025791d6256c498c5d2143324cc48e458f0fbb128e28b80948a9b160e04a8012087c0168119478100610dc25050a03833e08d2502ca068725205e3ee425990d411be504c1420017183e25985be9419283c50889300bb6⟩,
⟨3298,0x6c802320d0064030414a040,56,0x20c4236483a910416c42e844c2098616b614985b48b07163c2e900951433004849809330fc41f8a2ed891c922116fa4e109ee8fce0168119478100cc050821f04b30fbb0e4a40bc86a00610dc23ee42599414280e237c19f046928165034a099419283c508800b8c1f⟩,
⟨3568,0x19d012582400e407103501a40cc06102480b4040005,7,0x2c2407d098206f00cf8a05940d⟩,
⟨3568,0x358c24b11486a01ce0e006082f81700b005782a414c09004382000f007203481840b00490168080028008,29,0x30a03421738109125425684b9409503410cd837c04f710631bb6310c6918b5b16fa1b200308017071c0cf8a05940d28265064a0f0b4b⟩,
⟨5172,0xd0058028012408802400a0030010005,3,0x4ad010b801d⟩,
⟨3568,0x3640118064030414a040,71,0x173822292e4145c2c1c094812a286837c05a5838e23e22fec573937b26f2236446c07ac20b611203e000d4038202987e20fc50c482ed891c83b9284c31489108b7d0c004db09c20fce016803301420966095e119478111d615363eec7ef102f21a8397874c00610dc23ee42599414280e237c19f046928165034a099419283c508800b8c1f⟩,
⟨833,0x1b20064030414a040,54,0x83108d920f644108ba0b62174226105b48b07163c2e904c30b5b068250cc671052624c249809330df0205e3ee47dd84b312cc3f107e28bb6247248845be936c27084f747e700b408ca3c0800b8c1f0362033086a08df067c11a4a05940d28265064a0f1422⟩,
⟨1203,0x34d80c105f82bc0e40690320064022005,17,0x4150c902d0c583929424c001f424704280f8015a882d8f7416fa5034a0988b7⟩,
⟨1318,0x6c801d00c105682940c8040,47,0x50cc5d0805c1f8c0afc7cc0a2e09702a0c573803d03982da423c88bf09102c781c4068b1f7e3ee43120bb624422df4300135427d23f3805a04651e04005c60f82841516475854d88df067c11a4a05940d28265064a0f1422⟩,
⟨3298,0x1a6cd1f06a01d00c9058021c05c028,4,0x1a463134330868b⟩,
⟨1145,0x36400c105281a40c8040,35,0x11e41b90ce215ce23602598725205e14987e20fc5176c005c60f860026d84e107e704651e04033086a0a9b280e237c19f046928165034a099419283c50881a08b5b⟩,
⟨1318,0x6c8347c0e8072032415e0a5,12,0xd903ec8671103a0e4a307ca0c941e28444db07e700cc⟩,
⟨3568,0x364024b0db83f01f60e8072033c18c0b7,16,0x19ca463486391f127e04dec9bc8c1f247248848eb10d428265064a0f1422⟩,
⟨148,0x1b2007403901920a504801e00e80660308110080008,86,0x214842514b216485fb10f20f5e1ec06f8079417c226d44cf8bf519d005504f78518143c0e5417187c10c7806f8327003205e8036404a036900c4144c945001d00604c10956927624aa4994932126324c2498093301d701c612b45818fc21f8818905db03b9284c006491086000168005c60f887c1516475854d898a0e281c081c4033e281612203458fb9205e1498a0390d411be1194781140d28265064a0f1422⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨148,0x1b2006082940d2040,49,0x1433157e008846802bf1f302b9c04a06bd0d781a2c7dc902f0a4c2c8c49d0b20166211e45ad8fc41f8a18905db123924422df49aa13841f9c02d02328f02002e307c066028421a8501c46f833e08d2502ca06941328325078a110341⟩,
⟨446,0x1b200608294080029,37,0x1d057e3e6049b8ae7145c12b401e81cc24c84a2c94401f906e41220312060026a83f3805a04651e04005c60f82841536501c46f833e08d2502ca06941328325078a110094⟩,
⟨148,0x1b20070830414a040,55,0x1fec1ce8ba1261c50cc3e00bf624c849809330bfb20b6417c23f08d011b03e607e20fc507725098300133d27083f382328f02281a03308eb0a9b012840585d18b6923f44044293102f1f724350a09940711be0d047dd868b037c2df49109419283c50885db1239⟩,
⟨739,0x369b97608c83c81e00ea04801c80d40610168080018008,10,0xd9839706f02d885d212562866498c933033e⟩,
⟨148,0xd90030414a040,53,0x4480f5807040ce82e3095a2b9c04a11fa26f64054808901200c23f7829306e1205e3ee47dd868b037c0d0419f04692828501c54d90d411be2ed891c83b9284c314802b922116fa3978a058e980c0002d02328f02281a504ca0c941e2844005c60f8284⟩,
⟨446,0xcbb03c81d40e9072032415207803901a80c20300100044018008,13,0x1259036650cc1cb8ba116c42da45d011fa202c40548088399⟩,
⟨833,0x1b2008c03a41c00c1052818402200c,55,0x36647ae05120a582fc814a848b24de4a8c6e001d71f64020c52c868b037c3f2c7e28ebc176c48e49108b7d28164d507e701b103de00f425881cc08840700248860003ce1f048f4891d07320a284b301d20168005c60f828408ca3c08a06941328325078a110094⟩,
⟨1129,0x6c803900e8070036019209801c00c00520260100044018008,18,0x51381b319cc495449f81d700b0502c05a0465281a504ca0c941e2844005c60f8399⟩,
⟨833,0xd9004601c00c1052818402200c,37,0xd251c9e3134345846906820a2874c123924424db09cb0fce019825980e90a830398427821d11e9123a070024880940c0002d02328f02281a504ca0c941e2844005c60f8284⟩,
⟨1129,0x34d81a807903a01920b705802a4124087,4,0x1a4a393c6269221⟩,
⟨1145,0x1b2013383f01c00a804c01840ac04101f0080022008,19,0x122c9518bf203ae020c52c83880d162ed805a0465281a504ca0c941e2844005c60f8399⟩,
⟨574,0x6c802300e006082940c2011,62,0xae8c65202640bc2348cd2189a3ee423c8ce914663d7011f00651b321448296006005ae0d047e68fc51d78509874c1239003248849aa136c1f9c06c4066003d03b625980e90a830398112084f04420380124430000b408ca503400b8c1f0ad4079c3e091e9123a0250781028428265064a0f1422⟩,
⟨574,0x3640118070030414a061,30,0x67f0c61188c0c9c19f023e0ad4079c3e091e928164cf47e701b1019824744b301d2012802d000b8c1f05081194781140d28265064a0f1422⟩,
⟨833,0xd9004601c20da064830414a091,40,0x26fa1eac69481e71f6415a86e00c6218c2319c6420cf818b8389c6230fc4267a4e587e700cc1506073022401c00922025030000b408ca3c08a06941328325078a110017183e0a108a181b1⟩,
⟨446,0x36401180608294140061,56,0x1f6406f874e0ce6166214b049f8926052a0074954926e24a806a414502bf1d7818905db123924422df49aa13961f9c276848e81db150612c48a181b114260730248833e068208f84b301d20168005c60f8465153407bc781009405081800a05940d28265064a0f1422⟩,
⟨446,0x1b2008c030414a061,34,0x92b127003520a2814d80600a583d4c0df033e0682284c11f0966153400f40e601d203de502c30000b4002e307c142049101281194781140d28265064a0f1422⟩,
⟨574,0xd3604702200e106082840c20410100044010005,11,0xc850b0086010e022c2b5052c1ee23d4ca069413⟩,
⟨429,0x6c801c20c906082940c2011,54,0x5b1101523f406b40d80fb21d38010c3980a13072e285849f81b3003a0a2815f823e22863af0312122116fa502c300135426d84e587e700b408ca3c08a06941328325078a110017183e06c40660284012849b8930925624c62e90a199266037c2ed891c8399⟩,
⟨833,0xd9003241820b70548294140061,40,0x96220dc5d08f8816d235d48fd11f2202c40445ad84691f723eec7e20fc51d302ed891c8c52183e48845be936c27083f38066049108ca3c08a06941328325078a11091d012850cc93301be⟩,
⟨1145,0x364024a08c83801500410120050022008,6,0xec83880d165064a0f1422⟩,
⟨429,0x36400c906082940c2011,44,0x9621f9847b8ba116c42da48fd1016202a40445ad84691f7611e484f07c123d206b43120e9824422df49b60fce01681194781140d28265064a0f1422002e307c0660284123a02505d2143324cc06f85db1239⟩,
⟨833,0x6c801920c105b82a414a061,43,0x2e844148b6905360b5c8fd0325121a40588088b5b068211a474c0c1f176c48e49108b7d0c004db07e700cc092202502328f02286649989371261037c38f019f01ad28165034a099419283c50880d88fbb⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨833,0x36400c906082a414a061,32,0xaf615a823d8c7b18b8389c8f487c0213c0d0460f8600267a3f382328f020198247404a127424c006f871e033e035a502ca06941328325078a1101b1⟩,
⟨1150,0x1b2008c83401820a80528280122088,25,0x8bf16621dbc7d90c621b8033f862b0624183e4cf47e701b101980a10248809408ca3c08a0694130d165064a0f1422⟩,
⟨429,0x1b20064830414a061,35,0x2f8214074a0f8207648f48327064a38a823f068b068238f0623033e035a1890a0586000168005c60f81b1050812442328f02281a504ca0c941e2844247404a01be⟩,
⟨833,0x364024a08c838015004101d0090028008,6,0xec874a0d165064a0f1422⟩,
⟨833,0x6c8035019008c83041600a104c02440c20490208090040008,54,0x396030502882854172029405360b5c67b896a144e01185ad8d2319a431141a083bd017c15ec21405ca213c1f042a191e9064e0c947118e211c540e645db001916fa02d000b8c1f0922247493a124d24c049b893092a524c81274232940d28265064a0f1422⟩,
⟨1150,0x65d82d01480a00440120075030816009204101f00f00700300140080010005,11,0x2c8c3368216042e23e047b806b0b4606cc1c7033e⟩,
⟨833,0x36401a80c804641820b005082600c20490208090040008,56,0xa24153c2c60a3d145c2c8c52680a40b9c173404f87600eba11f801a86d80d901f043c308680dde11e48f48034047c0e3819f0341176c0ee4a130c5216fa502c05a0017183e124448e926e24c24ad892b12ee24c64a9493212e624c41274232940d28265064a0f1422⟩,
⟨1145,0xd90030414a0750348184062011,50,0x8820ba11f102d885b484b3163c2c8c7e20fc524424e105d2143324cc2ed891c8fbb07020e107dc868b06e80e381a0828401984db099e8fce0c00189024e84651e045034a099417013e1d740df0b7d283225980d6941e2844005c60f8094⟩,
⟨73,0x6c801820a503080dc062011,44,0x1520172c51e812a0eee012410b80a408f200d43bf0624176c0ee4a130c520c000a1093212b624c64b98931049d08ca3c08a069413071c0df83a88755013e1d740df0b7d283225980d6941e2844005c60f8094⟩,
⟨73,0x36400c10528184062011,54,0x87f94361f100afc82d91e90f801f0402483841f883f14a0b922116fa4d509c200b4002e307c48e926124ac498c5d2143324cc2ed891c8fbb1f721a2c1ba038e068206f804a028401984db099e8fce0c00189024e84651e045034a098966035a5064a0f1422⟩,
⟨73,0x1b200608294120061,51,0x5584a9030a0b982ac410902161b320afc03582d7008201c40d98049071c0cf87e28ebc0032005c60f940b26a84ab493012b624ac498c9731262093a1194a06941328320d044b301ad283c50880df009405080330781136c267a3f383000624⟩,
⟨473,0xd90092832011907003341600a004881840820300120080032008,19,0x15ec2b5047b18c233f8622868b0f8207648f4941328325078a1100b4002e307c93a1260⟩,
⟨434,0x1b2006082940c2030,49,0x137b0f5647cc2e50c6218ce31900d8067e0a583ec80d90db11b800b5c62b0e4103b21cc091c92210168005c60f81b1123a4a28931849d08ca5034a099419068225980d6941e284406f804a028401983c089b6133d1f9c18003120049⟩,
⟨473,0x36401a80c804641c20cd06082c0140091030816009204101e0080028008,27,0x348c6338c450cfc1a2c5ad8471008c285814a02950a5836c416b8c561c822ed800b8c1f16fa5034a099419283c50889371261⟩,
⟨73,0xd90030414a061,52,0x5ae007462b012a144e2c1c08901140d16311467f047b0f8247a40ec87550ea206c80248341093a25980d692b6251449d0931926124c006f83120bb616fa180099e936c1f9c02d02328f02281a504ca0c941e2844005c60f81b101980a1048e8094⟩,
⟨429,0x6c802320c10528244092031,71,0x1d7055f8c621f1019f841101140eca0e8c583899c073804a40950294052a50b0945001d24dc4b68a19926524c6498493012661f883f143120bb624720ee4a13141724422df43001384016811947810017050827683e0909e15d0247416b8dc00a8614b06d88c561c82307c066133d1f9c38a8573804903625034a099419283c50883ae8094⟩,
⟨429,0x36400c10528244092031,40,0x91a1d78a1a8c7b0ad4126054181d6007a03fc0d694262442180099e9396278a3f3805a0017183e0330142049108ca3c08a06909e15d0247404a0e2a28265064a0f14221c822b9c02481b1⟩,
⟨429,0x1b200608294122031,53,0xba416c450cc80a91fa24cc06c02348fbb03ac1d703b7856a18c4318462e0966035a189074c0bb62472505c9108b7d26d802d000b828409221194781140d213c2ba048e809405ae370062b0e410362307c066133d1f9c38a8573804928265064a0f1422⟩,
⟨434,0x1b20060829412208f,37,0xf8817f642880f2102f0ad431886308fc41f8a4e1078102840f824278574091d012837002960db118ac390460f80cc267a3f387150ae7009206c4a06941328325078a1101ad⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨429,0xd90030414a091,40,0x932280c3980fc91f962c807d9029c12cc19f862d8cfe18b806c80d68dc005ae31587208e2a0c48307c300133d1f9c1194781140d28265064a0f142201980a104ed091d012806c45738049⟩,
⟨415,0xd9003041580a80528280092030,29,0x102f0e4a067c4898fc91f962cc41b30fb20d16189030013961e040a1004a02bf067c06b4a05940d28265064a0f142215ce01249aa0fce⟩,
⟨434,0x369a0f807903c01d407803901a80920410100044018008,7,0x49640d5943316c42e845d00b69⟩,
⟨434,0x6d3753410107903841900c103901040400190088030010005,12,0x1086035024f01b221fe44009108b7d2832124448e8966⟩,
⟨446,0x1a6c06082fc16e0ac,3,0x40bc82d90a2⟩,
⟨415,0x6c801900c10560294140030,49,0xabf286603500d58022036006bc09511fa163c06c87dd819f12cc18905db123924422df430000b408ca3c0800b8c1f05080afc19f01ad28165034a098ae726a83e200df109e15d0012448e809428325078a110fc501984e107e70fc4⟩,
⟨431,0xd9007d836c19e08c04041cc0c105f029814a08e,28,0x21f83758766856a089007580e00fc21f88180005a0017183e0a1024884651e045034a099419283c5088573909e15d0012448e8094⟩,
⟨431,0x1b2008083901920c1056029411c030,51,0x168c44612a517e4499093301af01002e8c5b491fa27cc4dec9ae9011202433482348fb21d302ed891c8017183e48845be860026d83f38066049108ca3c0819f01ad28165034a0981be213c2ba048e809428325078a110bfb220244085738049⟩,
⟨431,0x6c801820ac052828011c030,28,0x150633983980fc91f9606bc8a1819f1f1006f87e20fc5183e5064a0f142227084e587e70f0203620330573909e15d0012448e8094⟩,
⟨473,0x36400c10568294140030,53,0x29524dc06fc951072c17f63e207bb056a0a5e150c296068b0db03a707dc87021f883f1475e0624176c0ee4a130600270802d000b8c1f03620330142049108ca3c083e0909e15d0247404a02bf067c06b4a05940d28265064a0f142215ce01249aa0fce⟩,
⟨415,0x1b200608294140030,41,0xa831a5a073049f9262003a495492a01a0188631a818b1143035e067c0ec82bf0c4818009aa13961f9c02d000b8c1f03620a10248809408ca3c085738049067c06b4a05940d28265064a0f1422⟩,
⟨415,0xd90030414a030,50,0x5c209a7054c2ac4513893f034a022c030003424ac00c0937056a1b5214b0931126324c23dc47a9809c0242067c3120017183e4cc49d10fce050812442328f0213b406c457387c115d0012448e8094067c06b4a05940d28265064a0f1422⟩,
⟨73,0x6c801820a5,57,0xba12866035001101b0025447e858f0b650364259887f910005143e2015f81be02423ee47dd838106fc0e200cf833e035a42785740ae700922474248809405083f107e28624176c48e49108b7d281618009aa13841f9c02d02328f02281a504ca0c941e2844005c60f80cc⟩,
⟨148,0xd900294140031,24,0x18c433f88178c451f720cf83a5037e183e502ca06933d1f9c06c4066085710f8435087d004928265064a0f1422⟩,
⟨415,0x1b200560294140091,28,0xe6012bc7d90c46188a33f8631102f183e4cf47e704651e0450340d880cc23ac2a6c42b887c21a843e8024941328325078a110094⟩,
⟨415,0xd900294140091,21,0x8fc15ce39087208c561b80067c60f933d1f9c06c4066085710f8435087d004928265064a0f1422⟩,
⟨421,0x1b2007002b414a0a0,44,0x20e845105fd8b5b12cc16b006e00fa254623f025681d715ce2df430013dd1f9c02d00d880cc1536124442b887c21a843e8024809400960cf80cf940b002e307c2328f02281a504c7e0068b1f725064a0f1422⟩,
⟨421,0xd9002b414a0a0,39,0x69c03d83530a8614b015f8e9c034a1b347dc87021d78189030013541f9c06c454591d61536124442b887c21a843e8024804b067c067ca058017183e1194781140d28265064a0f1422⟩,
⟨429,0xcd104701c20dd0668104022005,4,0xa58022c7ad8ab1⟩,
⟨44,0x6c8014a0a0,51,0x16c289925600f64a902d28bfb15b206b48a18ae7005812bc25684a11506018407206f00dc20694025833e033e0250a058600278a3f3805a0017183e06c454591d615365050a03849110ae21f086a10fa00921194781140d28265064a0f1422⟩,
⟨148,0x2220c002080f006002000f8064028008,9,0x5a4038a4a94931125724aa135c87d0491⟩,
⟨415,0x1b2005280f003e011,32,0x1c21f00345848f1f721b84030802d00b6025030000b409ae2a6ca0a14070096005c60f84651e0450341bf085721a821f087d004928265064a0f1422⟩,
⟨421,0x1b200a0838414a03d,60,0x150e2d947e510d517e4296025786bc16b600f4091009a041c4988944943303fe4a8c9538fcd1f8a18905db122116fa18009f493f51f9c06c48eb0a9b0922012c00b8c1f08ca3c081bf033e1c5400b0a05940d11181a2c7dc86e10de0215c43e10d428265050a0390fa00925064a0f1422⟩,
⟨431,0x1af2d3609983c011808003f01c20dc068032c1800980480130040005,26,0x9f990c7274026748b211812374461856f8a5d150600f409111d60922215c43e10d4160643e8025833e28161194a069413⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨473,0x1b2008c838414a01c,59,0x2d6c85d115101342f584b3020e25142fc81b308bf24c649987e2062427d2012c00b8c1f11181a2c7dc90d917f616b00d2860006fc12442328f021f801b84378019f0a260cf8715002c2816215c43e10d42828501c87d00491eb614b0a06941328325078a1101b11f9a4fd47e70fc5⟩,
⟨431,0xd7969b04cc1e00e604602000fc07603841b80d006683001300900460130040005,2,0xd789aa⟩,
⟨415,0xd90038414a01c,64,0x6606bc5f91143145c2960257803d0244076486c8bfb0b5806943e083470d163f007dc86e111181bc00cf8f5b1b70144c2960fcd1f8a18905db060027444f149fa8fce03623ca054591d615365050a0384910096005c60f84651e040df819f0e2a0058502ca06885721a821f087d004928265064a0f1422⟩,
⟨421,0xd900460180098048009004001d,23,0xbc5228937145c00f40910a9b0922215c43e10d421f4012c19f140b002e307c232940d28265064a0f1422⟩,
⟨415,0x6c801c20a5,31,0x30892b124d24c649800d2807b033e0cf87150624002e307ca05860008ca3c08a068a8b23ac2a6c42b887c21a843e8024941328325078a11002c⟩,
⟨431,0x1b2010482940ac01d,42,0x53874a0d16293c7dc83e60dc20b10033806b145c0a6c3120bb6077250986290b7d0c0002d000b8c1f09ae215c43e10d42828501c2568ae7033e1194781140d153643e8024941328325078a11126e⟩,
⟨473,0x3640119052807401a008,21,0x1e50e941a2c7dc86e100ce01ac3120017183e215c43e10d428265050a0390fa00925064a0f1422⟩,
⟨485,0x36400dc06202b414a04c,23,0x39084d388fc1f8037009d101b110ae21f086a10fa28265064a0f142215ce38040cf802c26c03f380248f02⟩,
⟨644,0x36f811907503a41c80a903c01c80d406403081680b00540260114010005,13,0xb62205225b85d0804616d2249858f143324cc4aa49308b5b⟩,
⟨644,0x364011905280a003a008,75,0x574898101312cc04a8142082916b6348c6228fbb0cc21a2c00c922116fa4db00661407092212b45d2143324cc2ed891c8ede1e50318477805531c0200b09b00ea41f9c290c52201af1516475854d8ebc1f9a1c9481781e515620a502a1893f003a076431200b408ca3c08a0680f315ce067c42b887c24dc49843000017183e435087d004928265064a0f1422⟩,
⟨473,0x1b2008c829403a008,37,0x7301f641a78364028403ca2ac449f8294003a07643120fce016812b42328f02281a2a6c2a180f315ce067c42b887c21a843e8024941328325078a11126e24c2180000b8c1f⟩,
⟨431,0xd90046414a01d,60,0x226005747d88ea4202630988898fbb15622598345829400a0013c025025103b2290c52201af18c23b7877805430aa63f3475e0e9824720064910860026d802d0232940d002e307c0d88f281516475854d885710f8435087d141328325078a110e01033e00b09b00fce00923c089371261⟩,
⟨431,0xd9004641520a5,45,0x4600a025985ad8e3c144e348c67b8fde18c440bc6228fb9176c005c60f8b7d1cbc502c74c133d26d8033086a04ad15ce119454d90fa1b6214b00d7940d28265064a0f14221c02067c01613601f9c012478101b1⟩,
⟨204,0x6c802320a5,51,0x41d071e08fc1f8025985fd8fb20d622d6c2d6073001b822fc10e074a0d1606bc95292640c480ee4a130c5200ae005c60f860027ba06c4066049110ae21f086a0e0100584d807e704ad15ce067c2328f02281a2a6c87d004928265064a0f1422⟩,
⟨44,0x36400a5,63,0x1ebc3e000d114ba33a479a015d26f63bc080990121f6236986d88c260cfa3eec71e04480d1609444b303bc01f207bc07380cc095a3804573819f0058124442b8a8b1536435043e11d61e5043e802481b101681194781136c26c03f38300140d2826488400c9419002e507891c8c1f28443a607e10fc4⟩,
⟨73,0xdbe83e01e40a503c00f0070014,6,0x1f0943317402f48312002c⟩,
⟨204,0x6c881d40e006c0180082019,2,0x24b8ac9⟩,
⟨231,0x6eab6fbb21d3603c81cc0e4,8,0x16222d245960b6b174850c89108b7d⟩,
⟨415,0xd3606d81820ac053029412c036,2,0x3d607ab⟩,
⟨431,0xcd109981aa0cd0580294140099048823811001f,11,0x14d88f4852c1e2033f4685934a267e33f875e0fc4⟩,
⟨433,0x36460f3072033c19806802c014009e04d024811005a00c,13,0x6f605562c484a58944123c4b1895c94332858483090c121b⟩,
⟨473,0x8c01fa0f306e03301780ac,8,0x206c489086d10d827f44f589189233⟩,
⟨485,0x1fc0f403f41e60e906e03641900bc,9,0x11ca2282489086d10d8240448309189233⟩,
⟨495,0x12587002000c105e02e01600a0,2,0x468091d⟩,
⟨644,0x26612583e01e60e906c8344198091,14,0x9e71141276c391089f91811c8e45b48d911bf240448309199148⟩,
⟨644,0x13303e01e60e906c8344198091,4,0x15f247a45740284⟩,
⟨650,0x8c01f00f307483641a2091,9,0xe45227e46c88df920224184ee09e81148⟩,
⟨668,0x358e0f307001680b2049,10,0x518897212ea2a345701429246a46c88e991bf⟩,
⟨703,0x7601e60f107483801b20a9,5,0x113f205240548d911bf⟩,
⟨833,0x347c1a906d03401600a004d8244110087,8,0x18c440c86800c2826824d389b8136c⟩,
⟨870,0x8841e60bc05c0290138098,5,0xe9e1d5e46c89189098⟩,
⟨884,0x12587002000c105e02e016009f,4,0x1ee023640f7891d⟩,
⟨953,0x6eac2f010107e03cc182079034016806e019,17,0xb3b150a440840584b6101a211c41d8bbd09782fcc8e9920c2430486c2470bfb⟩,
⟨953,0xdd585e02020f306d0304100079034016806e019,10,0xa148a8515c212d825887fb17ee442488083b9⟩,
⟨1145,0x1a3e0d4030417a0b805802a4110087,5,0xcd12064346c8218fc5⟩,
⟨1147,0x1a3e0d402e01600a9048823c110087,5,0xfb92064346c6310c67⟩,
⟨1150,0x33f99a204882340fa03d,5,0xdb00a581b842a206f2⟩,
⟨1167,0x34d824b054829c08203f,9,0x7180f8019846691407182239ac79406c8⟩,
⟨1203,0x6c8c3e010007f83f41e40f107503a01a00b0,5,0x11f62400482883a1075⟩,
⟨1318,0x1330928102079,3,0x23e057408df⟩,
⟨1327,0x7f02000fd07883941b609b,2,0x7a19200⟩,
⟨1426,0x11408742000f907a03a01a80c605e02e01640a6052027011c087,9,0x1581d58352475890ba1d40006400b93ec⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨1536,0x3649ac903081680b2019,3,0x28b425304a9⟩,
⟨1661,0x65d819209e04e024812008a0448184042018,8,0xad2113c625835806a4301819f0e5e⟩,
⟨1661,0x4960d106482781380920448184042018,15,0x15a4295035806a40c606030c4b08c019f46a383b109ae36147940f46⟩,
⟨1840,0x32ee09e04e0184042011,4,0xad214a81ac0352⟩,
⟨1886,0x1a6f03501600a004901c00a4010005,11,0x191c0f901300d642c3808c0104251a4ae4a19941d⟩,
⟨1940,0x1bd7125819c09202900b0038010004,7,0x200cc8190000409cc1d884d7⟩,
⟨1940,0x1a6f12583a81b606a02c014009202900b0038010004,24,0x146406604968218042e1ac45830794000446b88dc8bb128485080a0f941b283c506895c9433283a09cc1d884d7⟩,
⟨1940,0xd37892c1d40db03501600a0049014805801c008,19,0x251c519013002521ac810b0b0e02301e508d711b92840507ca0d941e28344ae4a19941d⟩,
⟨1661,0x69bf37624b06d834413c09c04c8244112061010806002c00e,19,0x28b44b909750f281a1c4b28d400cfa094454d0e912840507ca0d941e28342de890e8a27⟩,
⟨1963,0x1a6f03081680b2049,8,0x145a25c84ba9420283e506ca0f141a⟩,
⟨2172,0x34df9bb06882440c205802a8124010005,21,0x9b31c840f905c80a4f13042c1810b0217025202dc5d89424283e506c95c9433283a2de890e8a27⟩,
⟨2300,0x34de0ea06882440ca05802a8124010007,15,0x39104f68b90032e26081090217125a5090a0f941b257250cca0e8a27⟩,
⟨2172,0xd37e6ec1a20b805802a413609104401840b00550248048014008,24,0x16b6086068e81991f762c3858e08fc26d83058001001710f85090a0f941b257250cca0e8b6b16f4507090e8a27⟩,
⟨8,0x1bd712582c015208802c015c0a004900b0038010004,15,0x348c3270b5b001008609b60198182c000800b92b91e5009cc1d884d7⟩,
⟨2300,0xd3781a80d205e02c015c0a00490230058010005,8,0x161c2d0c095042604244ae4a19941d⟩,
⟨2300,0x1a6f075034412206a03481780b00570248058010005,13,0xb901c8826084f68b061286255047e0bb12848507ca0d8a27⟩,
⟨8,0x69bf37624b06d83441820b804882200c205e024805801c008,33,0xb060254251c10b813011f80020519087c1c5c1a1c3ca11ae23722ec4a121420283e506ca0f141a257250cca0e8b7a243a3ca013983b109ae289c3d58a9a⟩,
⟨2172,0x1a6f07d03a81b80d106082e81520a004881a80d005802b8124080005,26,0x46610da220e437891e8bd317e604dc09b0b901366391072009ed160c250c4a3813017625090a0f941b257250cca0e8a27⟩,
⟨2300,0xd3783e81d40dc06883041740a905002440d406102f01600ae0490200058012005,30,0x46610da21bc48f45f989c5055e26cc8820e4217a62e404c18b2113042c185a18426049a21f002a004a17625090a0f941b258c50cca0e8a27⟩,
⟨2317,0x8c03501980cb03a81d00db05c02c01520a004f0264110086,7,0x342475e0c151a3a34948dc91d3⟩,
⟨2300,0x1a6fd2167fc1d40db06883041520a004f026412208803501840bc057024810002c009,53,0x10e5214e48185fb8b3a0f7a29a453207f315d62da05c78b5b121a2f1c213134426d84d209fe816d180230586028c020004005c47e11d31d222ec4a12141f28364c40a19941d16d6507086802730762135c6c28f411e843d1079408df1e0a1eac54d0e2e⟩,
⟨2323,0x1a6f07503801b60b805802a414009e04d826411006a02f01540a00490090028012004,32,0x141a24e0575891e16d02e3c5ad890d26884db09a4016d180230586028002002e474c7488bb128385090a0f941b25724ba8a19941d1b0a1eac5710a9a⟩,
⟨2563,0x34de24b07d03c81d40e9070034415209103501600aa005,23,0x26d48c087c1026a39003ff0a5102722bac5b40b8f204c2ec4a0e1433283a5090a10141f28365078a0d0ae2⟩,
⟨2317,0x7503a01b60b805802a414009e04d8264110086,9,0x90d26884db09a40c01182c30147488d85⟩,
⟨8,0x1a6fd2166ec1c00db06883201820a004f026412208802f010002c00e,61,0xd1118c844fc67f110713662fcc4e08a4c141a2fec4680c2c270e4edc9a6134126644dbc9b8136d26d830ec4868a03122628b447e0e2e0d0e091c00407ab12ca46b854d11b923a65090a10141f28365078a0d12ea28665074571141016d62de8a0e121d04e60ec426b8f441e50237c7828a27⟩,
⟨2300,0x69bc1e00ea06d83241820b7054828013209104401a8080037,31,0x1ff85fd8bd31506234065f0cbb18584d309c31333267e4dc09b60cb71a4a35ac60710141c5c474c7489424283e506c5b5941c1b0a3ca046f8f05⟩,
⟨2323,0xd9186601e00ea06482dc14009904381a80c2037,7,0x1ff85758bd3150632f865d8b90⟩,
⟨2715,0x1a6fcff83c01d40c906082dc1600a004c8244110087035018408003e01d00dc05200e,27,0xba834786320e482fdc38490ea119e2340616138826804cc89a6134b26924d204899433283a3ca046f8f0517205090a0f941b⟩,
⟨3089,0x1babcff84041820bf05b826c0e203e01d00dc05200e,8,0x5d41a3c319072417ee1c248751433⟩,
⟨3110,0x34df9ff07803a81920c105e02dc1600a004c8248122088035018408003e01d00dc05200e,15,0x304446788d0270c300854d941d1b0a3ca046f8f0517205090a0f941b⟩,
⟨3325,0x1a42cdd8304162091,7,0x1b9038906df1c6838c0a081416⟩,
⟨8,0x1a6fcdd83801b60d104f027013209102f010007c03a010806002c00e,47,0x28344e28aec15062fcc685934821bc3afc60b0c2615361a1c47e109e0f8245b45c809b3230238fc71e0e3d001019f45138e912848507ca0d92ea286650742ff8ae216f448747a20f281e0a33f442b14152820218c86808df⟩,
⟨1661,0x1a00b7058028013609904a0244118088,6,0x619934a182c4cfc99e8cf8⟩,
⟨2300,0x69bc1e003801800b4052008,10,0xfb820a283e506ca0f141a251a50cca0e8616⟩,
⟨2715,0x6802c0140092048822801a009,7,0x300899f801719f0012812882d7⟩,
⟨3110,0x1a6fd2167fc4960f0075036c1a00b004c825012207d035018407802d014808402c00e,29,0x9651a821e5033e85ef0be61ef444206a610a423f054d82d705481a3430b0e91263a50cca0e85ff1b0a3ca057606fe17205090a0f941b⟩,
⟨3568,0xc882e01600af0548290136088,6,0x68d8cd126dc305899f933d⟩,
⟨3110,0x1a6fcdde5dc4960f006d83401820bd04c82440c203a010807002c00e,28,0x26d8346c60b0df118c434006f80d400d0e30983890bf30dc8437828e0ebf1f8a2254a0e85ff28202de890e8f281e0a33f443190d0⟩,
⟨3842,0xd9183a81c00db06803041780b0054828013c099048822010c040,32,0x1c383b9c7b38d711a2237cc875113f119e23406801014204e4db09a413b8270c4e0099f890d182c301460111ae2372474c74890d01b0a3ca046f8f05⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨2323,0xd37e90b37619007d03c01c00d006082f01520a004c824411008702f016808000e,53,0x9c1145a28344a18bfb150625944680d11122642783e09387269845b44d9936f26e036cc70e02f00dbe27cc38f86e413da46043890c6718c631906310cf81a005080a0f141a259a4ba8a19941d15c450405bd08df282c3c1467e8b902848507ca0d921d⟩,
⟨2323,0x34dfa42cdd83c01c00db06803041780a90500278132091044017808000e,33,0x7fe0f562fec5b4096511a01ef461d8cdf271032dc9b71341267e244c7810a9a23a62ec4a12141f28362b88a080b6b16f4507090e8f441e50237c7828cfd⟩,
⟨4042,0x1a6fcdd892c37c0fe07d02fc1740b604f02000e206102f00f8074029,25,0x7360d1a1be835e06cb160c1c943eb8a1c1ece1ef484f0bb12848507ca0d9303264850cca080b7a243a218c5fb941d⟩,
⟨4046,0x34df9bb0c883e81780ba05c02c014009e03881840bc04001f00e805200e,31,0x1cec50e089e0f821c903478c110e123f285fb90ea17f6233c468138826fc4d0499e9424283e506c98193242866507490e8f2811be2158a0a9410⟩,
⟨4661,0x1a6fd2166ec4960fa048823c11a08703880f805200e,19,0x1f048b686321b660ba836f871f0d1e1b904f691810e24318c631141b28665074a081416⟩,
⟨3089,0x1a6fcdd83c01c00db06802f014009e04c824411005e02000f807400e,48,0x144c1f0439d8db30d1e304444f07241ae21c487e50bf71be643a85fd88cf11a04e189c00c02246a33e06800fce0d0e244c7489303264850cca0e8ae21b0a3d107940f0519fa2158a0a941010c6434046f8b902848507ca0d921d⟩,
⟨3110,0x34df9bbcbb83c01c00db068027813209102f010007c03a010807002c00e,24,0xf281eac4b7068712ca35006a08251182230985c80a9a2848507ca0d85ff15c42de890e8856282a504086808df⟩,
⟨4042,0xd3783c41d40db06082c014009904882240d406102000a402c00e,30,0x6ba904311a607bc3e206a6213c1f044da89ef12d425a03ca13860f5630084b28c441a82094454d0e912848507ca0d8d851e883ca046f8f05⟩,
⟨4046,0x1a6f07883a81b60c105802bc14009904a024411e0880350184080029,30,0x35c86bb17a62a0c8820bfb1a16234c9a41386182c30086f98c6215343a445d894242840507ca0d941e28344c40a19941d1b0a3ca046f8f05⟩,
⟨5174,0xd37e5dc1e20db06802f414009c04c824411006102000e805201c,52,0x10022d705fb90750e02231046987c40d4c1ef45418c331a164f849a50c1626824cfc67d0cfb1a003f383890bf30dc8437828e10431d7e474c5d89424283e506c9881433283a2de890e8d851e503c1467e8856282a504043190d011be50382950b9c⟩,
⟨5176,0x1a6f08083c41d40c103501840b4029,21,0x6bd10882c185de86bb0d5e2fcc5e9910522082fec5d894242840507ca0d941e28344c40a19941d⟩,
⟨4042,0xd37e5dc1e20db0680280138099048818408003a014807002c00e,35,0x1e504b502470f5627b44b28c63190634009f01341182c4e1c9c4138403de50e0a1b0fca1534474ca0d8b7a243a3ca07828cfd10ac5054a08086321a0237ca07052a⟩,
⟨8,0x1a6fcbb83801b609e04e024404201c,70,0x3e0916d10082a0c6d98bd3230234446b89106220a44105fd8c6318c831884680c2c19f034009c3934c26824cc89b7136f26e04db49b60c3b121a40986a006871f9430980040cfd1e0a21584318f441b0a13b8275842e05fa13b08680f2809ae237c2270b6b282a15b8239921d16f450402b4940e0a545074a0e1424283e506c2ff8ae2⟩,
⟨3110,0x1bab11207b837c1980c803f81f80f107603a81d00d005f82e81600a90500278132091045021c100079,15,0x20103cd8a83241634447b38d7120aa318c6320c6220e634006a013df⟩,
⟨3110,0xda869bc1e20ea070036c1820b0054828013c099048817008003c,55,0x28c84dc09ed027226cc7220e42184c2e104420bbd17e62f4c883110522082fec46788d018584e1c9a6134126644f5c9bf136e26de4dc09b6936c002e30ec4869026235c46e4a0e14242840507ca0d941e28344ba898e9433283a2b888680d851e50237c7828d40⟩,
⟨4042,0xd37892c3300fa070034419c0a004c824411008704001fc0b805a,18,0x8b6909e1c7832a04b28d110f562a0c50689fa13da4604a0d92ea286650745710a27⟩,
⟨4042,0x69bc49622d0df06402020ea070036c1a20c105f82c01520a004f027013209104381c40b800c,36,0x227e441c65a0bf31ece272c81d02af1b7804a04b28d91136638f46f40e401f944edc99a934c235c2a688dc941b258c50cc8680f441e5035005138bfb17ee43a8a0e8017⟩,
⟨2172,0xd3786a01d40e006d83441820b805802a4140091044021c0d4040,25,0xa2d140621f03d58b5b12ca30ec66f8a9a23a65090a10141f28365078a0d0ae221a02daca0e0f411e883ca046f8017⟩,
⟨2563,0x1a6f08083a81c00db068830417e0b0054828013c09c04c824410e071035017008000c,9,0x13811f944d049b7937010f8237c7828d40⟩,
⟨2563,0xd3784041d40e006d83441820bf05802a414009e04e0264122071035017008000c,30,0x68d8ebc1dce30546858d11227e4050813934426d84d209dc090d180230586028a03235c46e48e98e912848507ca0d8d851e50237c7828d40⟩,
⟨2172,0x69bc3820ea070036c1a20c105c02c01520a004882200d4040,7,0x21f09b70c16270c4e1079408df⟩,
⟨2172,0x69bc1d40e006d83441820bc05802a414009e04e0264122071035017008000c,6,0x50188cf11a021f06a00f05⟩,
⟨2563,0xd37e90b3760db06082f41520a004f026c13209103881840b803c,36,0x266430b09b6936c187624345b40bbd1be0221038906fe15d81b905f986df21bc410c7e291d317625090a0f941b263a50cca0e941016d62de8a0e121d282c3c1467e8d40⟩,
⟨2323,0xd37e90b3761a907803801b60d006082f01520a004f0264122040,24,0x13f42fdc4f6891321d4318c18b08cf11a034009c3934126de4dc0a0e8ae21e0a3c086a00cfd243a5090a0f941b⟩,
⟨2172,0xd37e90b3760e006d83041520a004f027013209102e010007800c,44,0xf381ef45e387fe14da2bac89f87ab16d0409c5ad89651876337c48993b818de3c0843e0a03172030986a011ae153446e48e98bb12848507ca0d93102866507457114101e50237c5b58b7a283848747828cfd⟩,
⟨2323,0xd3782000f206a03401840b4029,15,0x2ccc42206bb0d5e50c0a0e14242840507ca0d941e28344c40a19941d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨2563,0x34de24b07503a41c00db04001c40d405c0148050018005,28,0x145a04a44a90022141a04c012387ab12dc25948ad0bd312262a688e994242840507ca0d941e28344ae49751433283a2b880820b5b⟩,
⟨3110,0xd37892c1f40dc06082f01700b005002040e2061,14,0x86d13f6247a4e145f98bd303de2bb05758bfb283a5090a0f941b⟩,
⟨3842,0x34dfa42cdd892c3820fa07c83401600a004c824411008704001c40c2029,26,0x35989650e7027cc78687150e3827b46888712246a318c6320c62062c33e0680134126944e209c3141b260650cca0e9410⟩,
⟨4042,0x1a6f03881a80d2029,3,0x2c3835f86bc⟩,
⟨4661,0x5f010007d03881940b803c,3,0x22105970b28⟩,
⟨5174,0xd37e8033760d005e02c014009104382000fa07403881840b803c,21,0xc551f7e36cc36f86fe170826cc4420880163848d498e9433283a5090a0f941b16d62de8a0e121d⟩,
⟨3842,0x69bf4859bb07c836c1a00c105e0280132091044021c0e206102e0100078029,37,0x89e14cc29885190a52286c2d14587123517ee2fcc45b9108220e233c4680f02235c46e4a10141f28365078a0d131d264850cca0e8b7a282c309867e8f051e883d0479408df⟩,
⟨3089,0x1a6fcdd83c01c00db06802f013c09904882200b804001e00e8052021,47,0x1ce0392068f0be02fdc3890c11116e44206f98316119e23406801386267e30087810e91260650cca0e8d8517a6244c7e50c261720487467e88631e0a2158a0a941021a03d107a08f2811be17fc5bd0ae215345090a0f941b⟩,
⟨3089,0xd37e6ec1e00e006d834017809e04c82440b804001e00e8052021,48,0x3322c38001092d025228b44a90218042e28343d5896e12ca35041288c111f9430985c80a9a28485080a0f941b283c506895c92ea286650742ff8ae216f4487413983b109ae3d047a20f281e0a33f442b14152820218c86808df⟩,
⟨3089,0x69bf3760e006d834017809e04c82440b804001e00e8052021,40,0x241c44fc6410d111ae431906310c831a0031109f01341276a30589c39388270c4e1046381ef287030448d70a9a2372474c2ff8ae216f448746c28f281e0a33f442b14152820218c86808df⟩,
⟨3202,0x69bc1e20ea070036c1a00c105802bc1580a004e026412809104401a8080029,25,0x113f22b24838685907527c24ed49a508c426824cfc67d8cfa1a003f388d711b923a6361479408df1e0a50e05710a9a⟩,
⟨3202,0x1a6fd2166ec1f80f1070036c1a00c1056028013809904a0244080029,41,0xb5c10082bc483a87bd17ee41886ba870111a64f7c9c307ab180425946220d41190450e05ce0a9a23a63a445d89424283e506c5710b7a243a361479408df19fa2fcca0e87120dc81b7ca0b1410⟩,
⟨3089,0x69bf3760e006d834013c09c04c82440b804001e00e804200c,28,0x5481bf83468b90190418585f986df21bc410c75f8c1128665074a12141f28364874a0b068710f82158a0a941010c6434046f85ff⟩,
⟨3202,0x1babd0066ec1820bd03880f005200c,9,0x2a40dfc1a3430b0bf30dbe43788219433⟩,
⟨3203,0x34de0d104882000e206a01e00b405200c,17,0x9ed1c8027f44d98b0e0dee1be839c02a40d1a1858a0d9303286650745138fca⟩,
⟨3203,0x34dfa00cdd892c1f40dc06883041700b005002440e206101e00e805200c,25,0x9b31392390058309ed0e421c7c39b07380d1e1b2c6418c2619043f285d89424283e506c9819433283a2de890e8a27⟩,
⟨8,0xd37e5dc1c00db04f0270122021,61,0xd752086234c46813861804005c3af06a6213c1f0412387ab22da25948c08e3f1c883908a1c0b901906289c608868710f833f4782941610ac218c2738f441e82361427202c209ca50548680f2809ae48745bd141008c6237c2b4056908da14e8297000815343a44a12141f283617fc571140b⟩,
⟨2172,0xca48278124090030808403a010,8,0x7620c6026b940c11be15a429d052e⟩,
⟨792,0x1978ca48248120010,5,0x104e205ec0540318⟩,
⟨2172,0xca482781380920480184042010,3,0xc60295887c⟩,
⟨1940,0x69bc4960ea06d81a80c205002480a402c00e,4,0xf28091c3d58a9a⟩,
⟨3089,0xd37e6ec0fa079030816805a029,13,0xb0e0d761bf05771420283e506ca0f141a262050cca0e8b7a⟩,
⟨3203,0x4001e20ee07403781a00cf06502c011c04e,4,0x27c24eb083a89ea⟩,
⟨3842,0x34df9bb12583d01e20db06082bc14009904a021c0fa06101680a402c00e,26,0x5138c8320c831a04f6896a0f28259464d0b5c17a63044a1c0a9a23a62ec4a12141f28362de890e8f421e803ca05ce1059⟩,
⟨4046,0x46021d0e003f01f20f407883a81d00db06082e016c0af05602a4140040,20,0x23f640d48ba109b20f641d482f88c411a640b488211b923a6361479408df20b24f589f113e8⟩,
⟨3842,0x69bf377977ca403c41b60bd05002640c204001d007002c00e,55,0x20d858707c9177a1bf05770bd31f9c1ef45419387186632609b7936c19e4359061d8fde189440983438f0220b21c483720bf30a3843788218ebf1f8a43848e98e912848507ca0d9310286650745b58b7a283848744318c061b0a3ca07828856282a504086808df⟩,
⟨5174,0x1babd2167fc330101078830414009904a022010e079,6,0x40387bd150630cc64c0f05⟩,
⟨5177,0x1a6f03c81840b4059,8,0x145a291852f9420283e506ca0f141a⟩,
⟨5178,0x69bf3fe0f107503801b60bc054828013c099048021c0d405e02000f8074005,72,0x13d63784390114c02b0227889f920b227a29a468887b00166416c3848ca819a42ce83de87c11136201ca1c8ebd080250d85fb8bd3220c44148820bfb119e23409c393b726984ea099b937826de4dc09b60c3b1894400881311ae153446e45d89424283e506c9881324286650745710b6b28383d087a20f401e50218c7828856282a434046f8019⟩,
⟨5179,0x69bf37608003c81840b4029,15,0x1ae435d8bb128485080a0f941b283c50689881433283a2de890e9439⟩,
⟨5180,0x6d43647a00cdd87f02000fd078836c136079,6,0x36f86fc209e2c707a1852f⟩,
⟨1793,0x1a6fd0066ec1e20db06082f01700a003c8184080029,25,0x6df0e0240f87c688d027124fe8a1e0bf317ee2bb8577943b283a5090a0f941b16d6507079408df287048745bd0a9a⟩,
⟨5181,0x3fa10007883a81820bc05d02e0140040,10,0x6b79059207c23409c493f527f4361479408df⟩,
⟨5182,0x7f02000fd07d03e41b80bc,2,0x86d123d⟩,
⟨5183,0x34de24b07c83d01e20ea074036c1820bc058028013206a03080a402c00e,21,0x9b31af425a0513879412ca3c3485d13eb27124e189c201ef23a6506c8680d851e503c14a1c0a9a⟩,
⟨5184,0x1a42cdd83c41820b1,7,0x1b9038906df20b240f8a081416⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨3842,0x34df9bbcbbe5201e20e006d828013c099048017808003e01d007002c00e,50,0x4b281191e1a2a0c58e11f619304f809a512031d862f0c9c39386287e07bca200b5c17a61c04a1c068728743c085ce0a9a23a62ec4a19941d2848507ca0d8ae216d62de8a0e121d180c00606c28f28282c218c7828856282a504086808df⟩,
⟨5183,0xda869bc1f20f5075036c1700a004c821c0e2005,23,0x31046858f0d1896259409d013216502d2c5f98b1c23ec48f490191ae23a650cca0e9424283e506c5e18ec3⟩,
⟨5185,0x69bf37607903881840b4029,2,0xa1d8aeb⟩,
⟨5186,0x19bb0b802000e206c0340140074029,5,0x6cb0d1a1c5c39b0a0f⟩,
⟨5187,0xd37e6ec4960e8072036c1b00c9050026410e0800388184074029,36,0xc4a18c834786cb0df451083530a1c0f7a427865f0c41163846b88e9928d260650cca0e941016d6507090e8f441e50218c8680fca16f42f4ca208a9a2848507ca0d8c4b⟩,
⟨5188,0x6f5c0e206701f00bc05200e,4,0x5d41c84319868f⟩,
⟨5189,0x37af9bb12583e8100071034019c0c203e01d00a404800e,14,0x4f789b513fa1bdc39c073614381f04301068d0d9651109469303⟩,
⟨1940,0x69bc4960ea06d81c40d406102480a402c00e,2,0x3ca096e⟩,
⟨5189,0xd37e6ec4960db064828013208704001c40c203e01d00a404800e,21,0x1158288647ec59d1445286650745b5941c243a3d107940fca16f43c345e9944115345090a0f941b⟩,
⟨1940,0xd37e6ec4960db05c0280132087038818407c03a014805801c005,30,0x86d0ebf27ec4fa85f98c9a21742bb05fd915d288a3c344b28794287e2f4ca20810415345074a12141f28362dac5bd141c243a3d047a20f28⟩,
⟨5189,0x36a1a6f075036c1820a9050026410e0810388184080005,19,0x233086d10de287e2fcc5e98aec15d62feca0e9424283e506c8680f411e883ca046f8f05⟩,
⟨5190,0x3f41f40f907a03a81b80c105d02a4140040,4,0x1198436888390de⟩,
⟨3436,0x36a1a6f0fc83a81920c105d02e015208a,4,0x1ad835ac9f593ee⟩,
⟨5191,0x6d434dfa42cff87e01f20ea06d83241820a9050026410e080038817807c005,28,0x1a4631087fc8cd323f61c4859d0724168a22785fb8bc72210406885d0f0d287e46b89921433283a3c1462510142848507ca0d91d3⟩,
⟨5192,0x1a42cdd8304162028,7,0x1b90389065f1ff25040a0b0687⟩,
⟨5193,0x1a6fd2167fc1e00ea06082c01520a004c822810e08003c81a80c205a,19,0x35d465b879b196a1ef45e387fe14da50e45ab9310286650745b5941c17205090a0f941b⟩,
⟨1940,0xd37e5dc1c00db04f027004201c,78,0x4a38130146426105260b0e141a04cc3d5896e12ca511c9f60bf326de511861d943f16d02f4ca249448288a3128343879417203c087828018180c21584318f441e82361427704eb085c0bf427610d01e50135c46f844e16d650542b70473243a2de8a080569281c14a88d70a9a2372474c5d8941c28485080a0f941b283c506895c92ea286650742ff887c00101cc05710e91⟩,
⟨3842,0xd3781f40e206702f81700b40580280124028005,15,0xfac5290129145a254809809842840507ca0d941e28344ae4a19941d⟩,
⟨5191,0x3f01f60cc03e41e80e807303581920c10548280132087,7,0x442084d901a217432f87868f05⟩,
⟨5189,0x69bf4859ff07503801b60c105802a414009904381c40d405c02000f0028005,47,0x3c0850687ab12dc2594a2391fb161c2c7091a93ec26984f8c5f9936f26e04db0a230c3b287e2da05e99449288a2e7054d11b923a62ec4a12141f28364ba898e9433283a2b888680b6b283836147a08f441e50237c7828c4a⟩,
⟨4046,0x118087438019807c83c41d40e806d83041600a9050026410e040,13,0xfce192e35dc86f10431d7e43840f791041b0a3ca046f8f05⟩,
⟨5191,0x10e87c038010007883b01d00c105c02c0140040,5,0x107b1188361479408df⟩,
⟨5174,0xd37e7fc1f80ea070036c1600a9050027813209004381a80b804001e00e8028005,58,0x598a62236a50e865108b71950233c3de87c11d7e3af45fb8807286c4418a238b8411082ef45770bf323722ec498e9433283a4de09f193df26dc50e45e98fce270e4dbc9a6137026e24db061d8b6b18943c145c7941c172051144318856282a434046f9424283e506c5710a9a⟩,
⟨4046,0xd37e6ec1c00db0500278132090043817008003c01d00a0028005,36,0x28784414a1b0bd31f9c4e1c9a613f626e24dbc9b8136d26d830ec5c78b90288a3128a2406872848507ca0d8f2816d62de8a0e121d282c218c7828856282a504086808df⟩,
⟨5174,0x34dfa42cdd887438010006082c014009904381840b40400148050018005,36,0x2542c180110114048e259464d0bd30f7a304482d8bf30dbe35dc86f10431d7e438446981ef17625090a0f941b251a50cca0e941016f448746c28f2811be50587828104⟩,
⟨5178,0x34de24b07501a80920370148050018005,13,0x12a160c008808a024717625090a0f941b251a50cca0e8104⟩,
⟨5180,0x3f019808003e41d00d805c0280132087,3,0x3b0c64c10ba⟩,
⟨5189,0x34de24b11808742000fa07903c41d40e805d02c00d40490148050018005,16,0x22de46046bd09b5136604a03e080222874091ca0d9433283a36147940104⟩,
⟨1793,0x69bf4019bb0cc03c41b60c906082dc1400990438184080029,10,0x3808ebf17a630cc65f1424283e506c7828c4b⟩,
⟨1793,0x69bf4859bb10e83c41d00db06082c014009904381840b80400148050018005,41,0x93f1a5c0abc4db0a06170846044f7907520e845b48a6109e0e0226cc6bc0c4b12ca51149f0139826944e249c39386286c50e054d11d328364b18a19941d16f448748680d851e883ca046f9416⟩,
⟨5174,0x19bb03880e8062029,3,0x1b2c346868f⟩,
⟨5189,0x1a6fcdd83d01d00db06482c014009904382000e206102000e8052024,33,0xb4517ee1ce04668a1c0f7a1f043010b0e1662510c786928d260650cca0e8f441e50218c42b14152820434046f8fca16f42f4ca208a9a2848507ca0d9436⟩,
⟨1793,0x34df9bb10e83a01b60b0050026410e06102e010007803a0148050018005,42,0x4aa8b0e02601ce008c07ab12dc2594a229436287e30985e98c8228823f285c8070115345090a0f941b25724c0ca19941d16d62de8a0e121d1e823d10794141610c63c1442b14152820434046f8104⟩,
⟨5194,0x69bc49606803381840b405002480c0052005,10,0x32381f10260091c3d5928d257250cca0e8104⟩,
⟨5195,0xd37e90b3fe24b07d03e41e80e8060828013208703881a00ce06102d00c0052005,22,0x5a28bf70e7044205fd90ba27da4d3065f0f0d12ca512850e07bd0f8218089469303286650747828104⟩,
⟨5187,0x1a6fcdd892c1e80e8072036c1920bc05c02801320870388184074029,19,0x4fd886d13ea17e642e85760bfb28863c34a0e8f411e883ca05e9944115345090a0f941b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨5187,0xd37e6ec4960e806d83041620a004c821c0c203c01d00a4018005,36,0x2301eac4b70965288647ec5830b3a289650fc5e98c8228823f285c814400ee02a685d89424283e506c95c9433283a50405b58b7a283848747a20f28282c218c8680f05⟩,
⟨3202,0xd37e6ec3800e806d8280132087038818408003c01d00a4018005,39,0x4cc5830bf312ca512c8839445287e07bc6130bd3286c3208a208fca15342ec4a19941d2848507ca0d8b6b16f4507090e8f411e883ca0a0b08631e0a0410a218856282a504086808df⟩,
⟨1793,0xd37e6ec1d00db050026410e06102e010007803a0148050018005,38,0x4b2943a19341ef45e9870918221b905f986df21bc410c75f90e111a62340a1c0b9019044e10380944315345074a12141f28362de890e8f28282c218c7828856282a504086808df⟩,
⟨1801,0x34df9bb12583a41b607003080a4042005,17,0x75e048e17c44b2943b28721abc5ae8b5c1534474c5d89424283e506c5bd121d⟩,
⟨8,0x69bf2ee0e006d8278138021,50,0x587144a023025948ad05f514342f4c501943628821c245ad87011f9c006060304e71b0a139016104e507e83ca026b921d16f4118c46f85680ad211b429d052e0f2821f0004073028162a688e98e912848507ca0d92b9286650742ff8ae2⟩,
⟨1793,0x69bc49606a03401840b405002480c0052005,7,0x2c38a2501180f564ae4a19941d⟩,
⟨1801,0x1a6f03501840b405002480a402a005,4,0xebc1eac1fd804e⟩,
⟨1781,0xcdd8300174040,7,0x1c6836988560dea2378a0a9410⟩,
⟨1940,0x6f5c0fa07101e00b4022005,2,0x37f009b⟩,
⟨2172,0x37500f3,3,0x2e9c5d81239⟩,
⟨2563,0x37560fe03c81ac082037,9,0x8a3101c1f684838bf7264850cc5b80b6e⟩,
⟨3089,0x1980500264126088,7,0x342478290fa1e50398072f8e6b⟩,
⟨3202,0x23805b010007402800c,5,0x4e91e50237c14a828f⟩,
⟨4046,0x6bd04960db,7,0x4758a099419283c46888dc91ae⟩,
⟨2983,0x6ea3642067,2,0x5d38b49⟩,
⟨4514,0x364a067,6,0x5d29202163a2c7c5900b49⟩,
⟨1299,0x674049611804c016007000d,15,0x144c16101c7007c1194025006600303978a05940d1cd6361479404d7⟩,
⟨5187,0x69b03500e50580298110028,4,0x1a363eec804868b⟩,
⟨5189,0xda803980ca013,3,0xee88fc8b31⟩,
⟨5194,0x3755ac9,2,0xa161424⟩,
⟨637,0xdd5024800c004,6,0x13e800700040ee8a16141d⟩,
⟨5195,0x37560fc03581700aa03c,7,0x220c5290bf3263a50cc5b80b6d⟩,
⟨5196,0x36a79d1,4,0x243c507090c1430⟩,
⟨5197,0x69b812400b,7,0x397800c140b281a0a0013d8057⟩,
⟨5198,0x37560fe03b01ac0bc03e,6,0x44e8bf7264850cc5b80b6e⟩,
⟨2996,0x3592073,3,0x2ed0a149424⟩,
⟨5199,0xdd40154092029,4,0x12e8291052806c8⟩,
⟨5200,0x337610107f83840da02d,11,0x1bf85f98b9023de47b090e941d2848507ca0d9411⟩,
⟨5201,0xcff82d806c02d,6,0x431905e0f7a1c1c37786e4⟩,
⟨5202,0x8743f81f008003fc1fa0f407883b01d40e805e02c015808a,5,0xd6f21a441a486e107b⟩,
⟨5203,0x3180d1062828413608d,4,0x1b5637186dc0db2⟩,
⟨1781,0x66ec180040,3,0x410846b86f5⟩,
⟨5204,0xff04001fe0fa07b03c416e0af,3,0x43a4834905c⟩,
⟨5205,0x69bc19c06402f014009400e,10,0x587095516dc0bb017912cd286650744f6941b⟩,
⟨5206,0x4fc0ff06602fc15e07a,5,0xbde213c43e882e105f⟩,
⟨5207,0x674049605b,8,0x1e9e14b02b504e909e2135c794140d⟩,
⟨5208,0xec03801b80b004c013,24,0x8201b5c1d803b211be135c1d8940d28160ee094d143304fa05ec1db80a82836507c516942907740ed01d983b5⟩,
⟨5209,0x10107081a40ce013,20,0x16842e405e990ff220043e826b83b1243c506ca0f8a2d28520ee81da03b3076a5034a0583b8⟩,
⟨5210,0xbc05c02c014009f034819c06c013,28,0xf763dd87bc0f8828b247a43e090fa09ae0ec4a06940b07704e206020017076e00180bd80a82836507c516942907740ed01d983b5⟩,
⟨5211,0x5e02e01600a0034819c06e013,44,0x16842e405e991060b402fdc7c4088b0bca1d543ed08b708201f201d803b211be43e826b83b12710301000b8006253450cc13e817b076e02a090f141b283e28b4a1483ba07680ecc1da940d28160ee05a18648⟩,
⟨5209,0x2f01700b005001a40ce013,45,0x7b92194429c82f8bf70b22101845b8f880adc51642b40ae823d251683e0945b0760237c87d04d707624e206020017000c49e8a19827d02f60edc0541412281a502c1dc14112836507c516942907740ed01d983b5⟩,
⟨5210,0x4001c20b803881a40ce013,29,0x10bc23ec45448598bd312c82d084c213ed1808005c1db800602f602a0a09921e2836507c516942907740ed01d983b5281a502c1dc0b4b⟩,
⟨5210,0x1c20b805881a40ce013,38,0x85e11f622a242cc4b20bd30d641b003449002172051689f68c04002e0edc003017b0150504c90f141b283e28b4a1483ba07680ecc1da940d28160ee05a5891721f4237c26b83b1⟩,
⟨5211,0x3c416e0b1034819c06e013,53,0xf0f2164118c4b20bd300141ac836000010d1238dc801027127da301000b800624cc4a34a09940d28160ee0a06140e2822506ca0f8a2d28520ee81da03b3076a245c87d0bf70fb410403e40648253450cc5a183b00764237c26b83b104fa05ec1db80a8⟩,
⟨5209,0x1780b805001a40ce013,55,0x47d891888b60b3a2f4c4b20b4213082e40a2d888b0bca1f6820807c8213c1f048f4945a122e1dc0a2c83b00764237c87d04d707624fb46020017000c4a68a19827d02f60edc0541413243c506ca0f8a2d28520ee81da03b3076a5034a0583b816b62d2c5a18648⟩,
⟨5209,0xbc05001a40ce013,20,0xd802f4c34490c1200e516487d04d707625034a0583b82836507c516942907740ed01d983b5⟩,
⟨5210,0x5c81a40cc013,27,0x1af459a06892182401ca1590fa09ae0ec4583121e281a502c1dc03b616e2506ca0f8a2d28520ed01d983b5002e02a01db83ba⟩,
⟨5211,0xf107403841920bf05e02c013a07c03c80f8058013,45,0x80e08341ef43700d7517ee413c259907417dc45241d803b218044fe49f08c04002e001894d143328304878a0d941f145a50a41dd03b407660ed4a06940b0770212c46f910517e609f40bd83b7015043e826b83b1⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨5211,0xbc05001e40d2013,67,0x1644203056817ee3dec7c4800328b63e208828bf30a54400844585e31118150c5c809640d1200141ee0b2213061af442583af04e20ec01d908df21f4135c1d893881808001893d143304fa05eca09940e28222d6c5918620160c4878a06940b07700ed85b8941b283e28b4a1483b407660ed400b80a8076e0ee8a2d1459⟩,
⟨5212,0x99c1d00bf05c02c0152013,28,0x1f9e20706ba909e0f8243e826b83b118044dc06020017076e00180bd80a8243c506ca0f8a2d28520ee81da03b3076a5034a0583b8⟩,
⟨5213,0x2000f907903bc1d00e705c02c0152013,25,0xfcd1f4840b47f6120b180a4dc06020017076e00180bd80a8243c506ca0f8a2d28520ee81da03b3076a5034a0583b8⟩,
⟨5213,0x3e41e40f107403901c20b805802a40c2013,33,0xfa41fda3f188e10af920ea51748fa13ed26e04f846020017076e00180bd80a8243c506ca0f8a2d28520ee81da03b3076a5034a0583b8220843e826b83b1⟩,
⟨5213,0x1f20f107403901780b805802a4140013,33,0xa31151a46fc8e9945d216c2ba08f4945c1f1044101da83b4076650a41dd10fa09ae0ec49f693881808005c1db800602f602a0a0f141928265034a0583b8⟩,
⟨5214,0x4001f20e807203241780b805802a4140013,34,0x7f68fa423e83f1885e100f22a247a4a2e0f8821f4135c1d893ed26e04e206020017076e00180bd80a8243c506ca0f8a2d28520ee81da03b3076a5034a0583b8⟩,
⟨5215,0x10107c81d0048013,19,0xf703e4088c0f822fcc8f4910722000ebc1d908df21f4135c1d8943304fa05ec1db80a8⟩,
⟨5213,0x1780b005482800d2013,33,0x98212c82e40a2f145d28262d6c598945a28be2f4ca2d862016462c18a2c921e281a502c1dc03b616e2506ca0f8a2d28520ed01d983b5002e02a01db83ba⟩,
⟨5,0x3e41d00e003a01c40d803a0180090026011,45,0xbc728b042c431e8bf30d98223000283dc0f901ce884f07c1072e23dc8f48003075e09c41d908df09ae0ec4a06940b07704fb46020017000c4c0ca19827d02f60edc054141b283e28b4a1483ba07680ecc1da945f⟩,
⟨5,0xbc05482800d2013,85,0x1c108c617e853a8d4c04a22ba047a0b9b1a3842785fb8bf31fda42bc906923d23e83f1885d10bc201e4544002896410f426080008d71172038b87fa10021ff21dc0a2e83af04e20ec046f90fa09ae0ec460113ed26e030100031266263a50cc13e817b28265030a07141116b62cc4590945a28be2f4ca2d862016462c18a2c921e281a502c1dc03b616e2506ca0f8a2d28520ed01d983b5002e02a01db83ba⟩,
⟨5,0x5e02800d2013,58,0x23183bc1e1a2a0c85d123d17e6178c446096407b81ac43570689000a517c5e9945b28b418805918b0628b20ed81d783b00764237c87d04d707624fb4602000624cc50cc13e817b28264878a06940b07702dc400b80a8076e5038a08941b283e28b4a1483ba07680ecc1da8b5b⟩,
⟨5209,0x3e41ee0ba0348194078013,35,0x1eec3e410af07b851143100b23075e0ec846f84d7076250cc13e817b16d62e9491903b6243c5034a0583b816e2506ca0f8a2d28520ee81da03b3076a005c05403b7⟩,
⟨5210,0x7c8364072013,20,0x23d23c543e084630f9012441dc08df09ae0ec4a0714112836507c516942907740ed01d983b5⟩,
⟨5211,0x2f40c2013,29,0x3c60a9e14e81d788df24e650cc5f990de04fa05ec1db80a80a543d5c87d04d707625038a08941b283e28b4a1483ba07680ecc1da83b8⟩,
⟨5209,0x2000f907a02e81700b703480f006e013,41,0xbf70fb442c8208145a0c902c18a2c8bc7217c42e81db03b00764237c26b83b127da3010003129a286609f40bd921e281a502c1dc0b712836507c516942907740ed01d983b5002e02a01db8b5b⟩,
⟨5,0x2800d2013,56,0x1fb83e9034486c0160c18801ee0bbd17a61f20a2c909e0f822ba0a2d8bf320a6246c48a90c921bc3f1487090c0112a00145ad83b6075e0ec846f90fa09ae0ec4a19827d26e03010003017b243c5034a0583b816e2506ca0f8a2d28520ee81da03b3076a005c05403b7⟩,
⟨5209,0xd403a01700b705802bc1520a4,2,0x7ee0fa4⟩,
⟨5213,0x4ce0fc03c81a0052013,36,0x160c202c30c084707a624185de83b6075e43e8a19921e281a502c1dc0b712836507c516942907740ed01d983b5002e42783e407c111be135c1d88bf304fa05ec1db80a8⟩,
⟨5214,0x26707402f40d0013,56,0x38408ec23189641e2a454454190ba17a651743449459075e0ec09f693701808005c0031266286609f41db9413281c50443e407c1213e42788708fc521bc245448d88df20a65034a0583b82836507c51683b407660ed487d04d70762000ca2d80a802f650a41dd0271⟩,
⟨5215,0x3e41d20e106c80e0052013,29,0x1c20476118c4b20f1522a42a0c1d783b024cc50cc13e817b076e02a0a09940d28160ee0a0714112836507c516942907740ed01d983b5⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨5213,0x26705e8280052013,54,0x39989640d402dac8ad0b5c174a42f0a2f8bd328ba0ed8a19827d27da4ffc60213c618020018a0c9413243c5034a0583b816e2506ca0f8a2d07680ecc1da8017076e1f203e0909f213c437848d88df21f4135c1d8800328b602a00bd9429077409c4a2f0005⟩,
⟨5213,0x13382f4140013,77,0x123228a840945c8035517ee2abc4388be609981b5c36c82b8051e0f181a880011a80118c0ee82511a363f70344945d28bc14a85f99053123624547ab90de1f8a22541d7827107600ec8602937027fe301000b800624cc49cc953943304fa05ec1db80a8243c5034a0583b828185038a08941b283e28b4a1483ba07680ecc1da80050f901f0446f909f213c43e826b83b1⟩,
⟨5214,0x1e6013,16,0x151a28c48df91d323640ed41da03b328520ee8a0f141928265034a0583b8⟩,
⟨5216,0x4ce0e90548280128013,55,0x3e2040c0d531d32342c9c40c0426923004003109f213c51745418463093c5038a088810000625ec3f009642028504c0bd827116d61f0487d0903171e2e945b4145e243c5034a0583b8076c2dc4a0d941f145a50a41dd03b407660ed400b80a8076e237c26b83b1⟩,
⟨5217,0x13382fc15209904001c403a013,36,0x838701aa881c1aea22dc87d0c0226e0301000b8006254e50cc13e817b076e02a090f141b283e28b4a1483ba07680ecc1da940d28160ee084f07c80f82237c26b83b1⟩,
⟨5216,0x26707482a4140013,68,0xad015ec76c83551a2200046a98e2e1f1051842950eb528c020402318003093c25ec54187e0120625905c7901416d009c49c40c042692300400312a7286609f40bd941328185038a088b6b174a51781db121e281a502c1dc0b712836507c516942907740ed01d983b5002e02a01db87c80f82237c84f909e21f4135c1d8945d⟩,
⟨5217,0x2d0100074026011,10,0x14782b807620ebc939943304fa05ec1db80a8⟩,
⟨5218,0x26705f02ec15c0a004c824007e013,45,0xc091f0037407640f2a0a54518476c856817ee15ec2f287da0dae09f446f90fa09ae0ec4a06940b07704d6c99c0c01002e0edc00307c1213c0004054017b04e25030a0714112836507c516942907740ed01d983b5⟩,
⟨5219,0x2e014009d04c82581000710178080026011,33,0x964037235341288e991a1a43e826b83b12692300400b800624b24c0ca19827d02f60edc0541413281a502c1dc141f145a50a41dd03b407660ed40028eb5⟩,
⟨5219,0x99c14009904001c407c03a0180080026011,39,0xbd016d05681db2518c36606f00b460ec0a06940b24f4427c84f10fa0a540d543e407c111be135c1d892a7286609f40bd83b701505038a08941b283e28b4a1483ba07680ecc1da83b8⟩,
⟨5220,0x4ce0bb058828013209004001c407c013,53,0x11c41d363b206ff0f2a1db215a0001835706c2518c75a852a06aa502c1dc135b18024d5c6018017000c4a9ca19827d076e1f203e0909f213c51743b8091621f4237c26b83b1000202a00bd827128185038a08941b283e28b4a1483ba07680ecc1da887a⟩,
⟨5218,0x99c2000b10548280132013,48,0x20383c545e98bf70006240c48288f728c851886b88b901c5c3fd08010ff9122c09c413e88df21f4135c1d88c0227da3010003017b16d62e94a2f03b6243c5034a0583b816e2506ca0f8a2d28520ee81da03b3076a005c05403b7⟩,
⟨5212,0x4ce10005802a4140013,16,0x28b83e209c40c04002e0edc003017b0150427c84f10fa09ae0ec4a2e9460⟩,
⟨5220,0x10007403841780bb05b82a4110071034016407c0370180080026011,59,0x3f3468e10da1fc243487b18b3a17ee2fcc405880e1118211829505a30b5e0d549fc9370254e4c40a19827d281c50443e4109f21f4240c5e990ae15064fb4602000602f62dac5d2945e076c4878a06940b07702dc4a0d941f145a50a41da03b3076a005c05403b70774237c26b83b1⟩,
⟨5212,0x26708002a4140013,82,0x7b190da21a414a85e18bf728c2211c48087da0dae22bca3204ae12062f4c8570251150607001de034908c600046b88b9028c438b87fa10021ff21dc0a2e03af04e20ec087d0c0227da4fe4602000624cc4c40a19827d02f65078a0c941328185038a088b6b174a51781db121e281a502c1dc0b712836507c516942907740ed01d983b5002e02a01db8005213c1f203e088df09ae0ec4a2e9460⟩,
⟨5218,0x133840407e013,25,0x7db115e135c1d88b6b174a51781db121e281a502c1dc0b712836507c516942907740ed01d983b5002e02a01db87c1⟩,
⟨5220,0x2020f903880dc026011,23,0x22302cf836117e62fdc0019107221044001389429077443e8953943304fa05ec1db80a80702237c26b83b1⟩,
⟨5219,0x4ce10105001c4026011,50,0xa3185a208c60d84257000310201ff85e9946407022e7013890fa254e50cc13e817b283c5064a09940e28222dac5d2945e076c4878a06940b07702dc4a0d941f145a50a41dd03b407660ed400b80a8076e1f203e088df09ae0ec45fd9462⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨5220,0x10107881a006e013,14,0x4068bd3220c441488203ba04fa05ec1db80a821f4135c1d88bfb⟩,
⟨5212,0x13382a4140013,61,0x110017a6000c24f01c203a4118c4b20d40181c0010a318b9028c80944692891728b851801d78271076043e8602937018080018933143304fa05eca09940e28222dac5d2945e076c4878a06940b07702dc4a0d941f145a50a41dd03b407660ed400b80a8076e001484f07c80f82237c26b83b1⟩,
⟨5216,0x26708083e4140013,71,0x18d41048b0604a248d46868aa71db23ad42b404630a5415cc446048b0a7a2fcc001910722000ed813890fa269230049ab8c03000c4a34953931d286609f4a0c941316e2005ca071411213c1f20a2e8bfb28c41a8046f84d707621a24a2e000428c62e40a3207c1000a4878a06940b077002a01db817b2836507c516942907740ed01d983b5⟩,
⟨5216,0x1338404140013,39,0x2c1834a069317a651803500b9028c82fec1db08df09ae0ec49469310286609f40bd921e16e2005c05403b7000a1f0484f068928b85034a0583b82836507c516942907740ed01d983b5⟩,
⟨5218,0x16e07903880dc052013,30,0x58306940d26240c1db128d262050cc13e817b243c5034a0583b816e2506ca0f8a2d28520ee81da03b3076a005c05403b70d40237c26b83b1⟩,
⟨5208,0x2000f905c02000e206803200dc052013,52,0x12dc000c4b2145f0e7642d485e90be168c2f1ca2c06162406180831a8b1c160c09c49f68c04000c4a34981943304fa05eca098b6b174a51781db121e281a502c1dc0b712836507c516942907740ed01d983b5002e02a01db87c80d40237c26b83b1⟩,
⟨5219,0x8003a417809d03c01c40d006503080a4026009,56,0x21b2474072c91c817e62e747888f13166c2ca05c204630e5c08ec4b2115a285643e860193ed27f230100031303286609f40bd9413281c50445b58ba528bc0ed890f140d28160ee05b8941b283e28b4a1483b407660ed400b80a8076e1a8046f84d707622f4c1dd0b20⟩,
⟨5220,0x8003e41ec0e805b80e0048013,22,0x44603dc17e62f0c85890be075e0ec846f943304fa4fb46020017076e00180bd80a8213e43e826b83b1⟩,
⟨5219,0x10007482f010007803881a00ca06101f00e0052013,27,0x14a8a31853d07704a9ca0714112836507c516942907740ed01d983b503f21860946943304fa05ec1db80a80d40237c26b83b1⟩,
⟨1843,0x26705002000e2013,67,0x1ccc78a800328c6118c11d896422b45190857864503f25114312861828b009c49f693ff18084f186008006251a50cc13e817b2832504ca07141116d62e94a2f03b6243c2dc400b80a8076e00143e4109f21f45174a3006a011be135c1d88bd328c41a24a2e140d28160ee0a0d941f145a50a41da03b3076a42783e083ba⟩,
⟨1843,0x13382800e2013,43,0x42c4859145f17e62fdc00187271208241447b873317a65188350027104fa4fb46020017076e00180bd80a8213c1f203e088df09ae0ec4344945c281a502c1dc141b283e28b4a1483ba07680ecc1da9460⟩,
⟨5189,0x1f20e106c80e0052013,29,0x23b0384259023191511e2a0ebc1d81266286609f40bd83b70150504ca06940b07705038a08941b283e28b4a1483ba07680ecc1da8a83⟩,
⟨5208,0x4ce0a003c0124026009,54,0x7550d091038208840c0f881c6e0010231822f04764df09f6938818084d24600800602f65038a0887c1213e427887d04d707625174344945c28c02e405e98b5c0e664878a06940b07700ed85b8941b283e28b4a1483ba07680ecc1da801701500edca2f0251⟩,
⟨5215,0x6102c00e0032013,13,0x3bc09000ebc1d808df09ae0ec4933143304fa05ec1db80a8⟩,
⟨5218,0x8003e41ec0e805b80e0052013,33,0xb1c2406186085f146427da3010003017b16d62e94a2f03b6243c5034a0583b816e2506ca0f8a2d28520ee81da03b3076a005c05403b7213e43e826b83b1⟩,
⟨1843,0x13382800f0013,65,0x2090ee018d47c40b3a104442bca31145812c83c34231945f0006511454190ae16b82f4c13893ed27103010003128d286609f40bd9413281c50445b58ba528bc0ed890f0b71002e02a01db80050f901f0446f909f213c43e826b83b128ba1a24a2e140d28160ee0a0d941f145a50a41dd03b407660ed4a300733⟩,
⟨5208,0x2dc0f206803300dc052013,29,0x3d30c302cc858303b6075e237c87d04d7076250cc13e817b243c5034a0583b816e2506ca0f8a2d28520ee81da03b3076a005c05403b7⟩,
⟨1843,0x99c140013,37,0x696114c1d54208063510165160399868928b81f2084f07c107600ec846f90fa09ae0ec4a06940b07704a68a19827d02f60edc054141b283e28b4a1483ba07680ecc1da8005⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨5208,0x5001e406e013,62,0x583020e0d2c0dbc00086891a8235301288d0b1d6a3c142950463078c25902588a7512f617d854187e70a4c0ed81d7827111be43e89a48c01000c49cc946943304fa05eca09921e281a502c1dc0b71002e02a01db940c281c5044a0d941f145a50a41dd03b407660ed400291e915d01ccc26b83b1⟩,
⟨5212,0x3e41ce0d80500264110013,21,0x12081e3047047618d0b27da30109a48c01002e0edc003017b0150430488011e90e6643e826b83b1⟩,
⟨4,0x1ce0a001b80a4026009,53,0x113d1a6642d08ad0e3e12c8001011d800a08c651701288271180a4e5c6008017000c4998946943304fa05ec1db80a828264878a06940b07705038a08941b283e28b4a1483b407660ed4a2f10c1220043e8a2291e90e662f4ca2c03ba0f90237c26b83b1⟩,
⟨4,0xa003300dc052013,58,0x78b8bc708c62e4020d01c00d401d542ef01f90008186059d0b06075e0ec01d910fa180a0018933128d253450cc13e817b281c50445b58ba528bc0ed890f140d28160ee05b8941b283e28b4a1483b407660ed400b80a8076e00148f487c811be135c1d888230e662f4ca2c03ba⟩,
⟨4,0x5000dc052013,50,0x85e8bc72406104858e063516400010a2283b007644fb46020006253450cc13e817b16d62e94a2f03b6243c5034a0583b816e2506ca0f8a2d28520ed01d983b5002e02a01db87c811be208c860910017a651601dd11e90e6643e826b83b1⟩,
⟨5189,0x26607c8364070013,19,0x118ca2f8f1515060ee0a0714112836507c516942907740ed01d983b523d22ba026b83b1⟩,
⟨4,0x28006e013,50,0x20d07da178e2fdc8e1101c288a2e7c344800422002f4ca2c08230f900ec01d908df21f44fb46020006253450cc13e817b16d62e94a2f03b6243c5034a0583b816e2506ca0f8a2d28520ee81da03b3076a005c05403b723d21ccc26b83b1⟩,
⟨946,0x2d806c013,20,0xdc01b9082107bd0e0c1ee83dd9412281a502c1dc14182836507c516942907740ed01d983b5⟩,
⟨5208,0x7c8360140013,63,0x439885910a723142fdc4f60b4513fa2e2459b07380e5c25b847b86a012c81a245ae115a16d042b846f93ed27fe30100031303286609f40bd941928262dac5d2945e076c4878a06940b07702dc4a0d941f145a50a41dd03b407660ed400b80a8076e001457403b200082f6488011e90e6643e826b83b1⟩,
⟨5189,0x3e4140013,4,0x288a5168a2c0733⟩,
⟨5208,0x364140013,57,0x11d41cb22fdc7880f12169443682318bf316662f0ca2f88eb11d429b457e8aff1506300c9fc8c04000c4c40a19827d02f65130a06940b07702dc400b80a8076e5038a08941b283e28b4a1483b407660ed4a2f000523d2516c574084b11be14985e9944507741ccc26b83b1⟩,
⟨5210,0xb105482800dc013,40,0x72e1cf00008b901c5c400813890fa260650cc13e817b076e02a090f140d28160ee0a06140e2822506ca0f8a2d28520ed01d983b5174a51781db0ae80a4c2f4ca2283ba0e66135c1d88770⟩,
⟨5210,0xb105001dc0ce013,59,0x3ad46858463096214a81e30a750bec20d0128862304121804344945a0c942d181d7940d28160ee09a48c01002e0018939928d262050cc13e817b076e02a0a0714112836507c516942907680ecc1da800523d22ba0399909f0764001087d084b17a651141dd08df09ae0ec4a2c0770⟩,
⟨5210,0x10005882800ce013,75,0x36b069d117d2098342c6cc8f651ec63ad42950463078c12c453a85f6240829b4423945a16382c801d793f918084d24600935718064ccc601000624e64c40a19827d02f65038a088b6b174a51781db121e281a502c1dc0b712836507c516942907680ecc1da801701500edc00291e928b62ba084f83b2000843e842588df0a4c2f4ca2283ba0e66135c1d89458⟩,
⟨5208,0x8002c4140013,64,0xd1208386a602511a163ad42950463078c12c453a85f612c823a84708b32160c51683b803b6075e237c9a48c01000c49cc9469310286609f40bd9413243c5034a0583b816e2005c05403b7281c5044a0d941f145a50a41da03b3076a00148f48ae8213e0ec800210fa0a4c2f4ca2283ba0e66135c1d89458⟩,
⟨5210,0x2fc140013,34,0x2c884060adc2fdc2b410a71eec22dc1d8140b0770237c87d127a286609f40bd83b701505044a0d941f145a50a41dd03b407660ed4574073309ae0ec41d90004⟩,
⟨4,0x400140013,19,0x3e20a2c13881808005c1db800602f602a0a2d8ae80e66427c1d9000421f4135c1d8945a⟩,
⟨4,0x140013,47,0x2c1891a8b4a14ea22305fb88f1108e2fcc5c81102220243fc002052610962f4ca228ae823d21ccc00283b611be43e826b83b1263a50cc13e817b243c5034a0583b816e2506ca0f8a2d28520ee81da03b3076a005c05403b7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨5,0x3c8184032013,6,0xa2f84b11096237c26b83b1⟩,
⟨946,0x3f818403e013,15,0x10182c885850760237c26b83b124f450cc13e817b076e02a02ff8004⟩,
⟨946,0x1fc0c2013,50,0x2d182240dae1f040e00491057047a42318001051e150c7b88efb1c4614442b403b211f40ebc13883b011be43e826b83b1281a502c1dc126624e64a9ca19827d02f60edc054140c281c5044a0d941f145a50a41dd03b407660ed42ff8004⟩,
⟨1843,0x3080f803c013,44,0xa7a089053a01c028be12442318001051e0f1877d8e230a2215a01d782710760502c1dc08df21f4135c1d8926624e64a9ca19827d02f60edc054140c281c5044a0d941f145a50a41dd03b407660ed42ff8004⟩,
⟨950,0x6102f80e0032013,42,0x857109e22b447a44b20bd314ee1274541800528be4fb4602000602f6504c5b58ba528bc0ed890f140d28160ee05b8941b283e28b4a1483ba07680ecc1da801701500edc489000421f4237c26b83b1⟩,
⟨950,0x3080f8070013,49,0x5a20d982a8815a82f428c20a3c1e300010a543bfc70c8ef808c60ed81d7827111be43e826b940d28160ee093992a728185038a08941b283e28b4a1483ba07680ecc1da840605b41ccc93d143304fa05ec1db80a807620ec02ff8004⟩,
⟨1843,0x72013,22,0x8f48eff0f82118c3e404910770237c87d04d707625038a08941b283e28b4a1483ba07680ecc1da8004⟩,
⟨5189,0x26407e013,22,0x3e0857b23d215a077f8efb28160ee046f90fa09ae0ec4a08941b283e28b4a1483ba07680ecc1da8004⟩,
⟨5,0xc2013,48,0x23e8483485c11c222b425905e9849d15060014a2f8463288a0ed85fb83b204fa4fb46020017076e00180bd80a828264878a06940b07705038a08941b283e28b4a1483ba07680ecc1da945e1224243c00210fa11be135c1d88733⟩,
⟨1,0x13,48,0x4460b68147857b038014a8000856808c63d4c7138f711dfe1f040018ae8000a1ccc2ff800428185038a08941b283e49e89399266145a50cc87d08df2852502c13e84d707740ee01d8027102f60edc1d983b4076a0ebc05403b1⟩,
⟨4,0x1b230fc04001f20f207503a01b00b7,5,0x11f6217042bc85011c2⟩,
⟨5,0x1b230fc04001f20f2075036016e0a9,2,0x21027⟩,
⟨168,0x1ec0be05c02dc1600a9053025812a088,6,0x9b7937b1a363b3475e0ebd⟩,
⟨379,0x12504001820bc05d02dc1600a004f8264122087,7,0x4d289c30c6e1f1031b484f8f76⟩,
⟨625,0xd3783c41600a004c825812208e04401e40c2059,8,0x1a004d0071f934b12ca34444bd8a83⟩,
⟨943,0x1b2308083c81820790350160082037,6,0x8ff87fe0fd8201c5fd942c⟩,
⟨944,0x19907403901b00d40648318122088,5,0xe3c1a6234cc9cc934b⟩,
⟨945,0x4941cc0e503b01b80da0668328188091,4,0x1b6a26a088589da⟩,
⟨946,0xe403a01b00cf066832418c088,2,0x8a10d33⟩,
⟨947,0x11803ac1b80d4068033419004c,7,0x26c088893a7271e47fc90c9169⟩,
⟨948,0x69bc1fc0f807803ac19008002c013c022005,19,0x2d285368b13130e01205c98bd326204ae4a12038d009a2fdca19941f12ca5070a0e941b⟩,
⟨949,0xd2167441d606802080a4048008,10,0x369068c0c7408040f906ae251a50cca0e921e⟩,
⟨950,0xce883ac150028,3,0x1bbc332865c⟩,
⟨951,0x3649ac906d0364192099,3,0x46847850f09⟩,
⟨56,0x6b274df9d013f892c1d60d906b8260022008,67,0x4f849d3107713542fec3b8116f0b9c01c45c982d71562253c186098800440fac109021502520e345710965236e45404d98bd30066124830e834b013c47fc904921922d22a0c05a142424b2499895c92ea28602e945da121b283600e052111aa151a475891114572866512823280181cbc39ac794140b281a36344f79181⟩,
⟨952,0x1babd3784041f20f106c835c0ba055,5,0xa4c17e62b8891691b7⟩,
⟨952,0x6b274de0eb06c835c19e09104701d00aa04f0248064010005,33,0xb12130603b05e983b8231e4f849d60ddf1c882e4c4c40b5b07d6085409491ff241248688b48a830168509095c931028665128a180ba51768486c8db1137⟩,
⟨954,0x10007f83e81ec0db05b827c13208b,12,0x27fe4d788740dd41f083b6477d8d7d214e43e87940d85⟩,
⟨1628,0x10007f83e81ec0de06e036c17c08b,5,0x13ff1e4c43a06c28d8c⟩,
⟨1637,0xd37832011608003c81a80b0037,9,0x14240fc0507c4b2941b1b1a237c7940d85⟩,
⟨1843,0x6ea81c20b004c822c1100700350198090010,37,0x113c20ea34cc9f0939826824cfc6c0033e22ae4524786140b16722590a0690ff16d4507c8170b91167e5128a0e8d8d1b14362c6c48c1f18a45078a0c8d901dfe43e87940d85⟩,
⟨5189,0xdeb89281000790340154052024,11,0xf4c84f07c115d029181fe88ea14a2237c87d1310⟩,
⟨5208,0x37560e006c03041780b80580280132096045822010007903501a00c203c01d80dc052010,18,0x7c48bf70f981f2c4898d8f281a502c19f0cf527104d009a6134b1a2250cc6be0d7d⟩,
⟨5208,0x1babcdd03801b00c105e02e016009904b022c11008003c81a80d006101e00ec06e029010005002000c,12,0x52615a0295140b067c386477c0efb28b049cca19940e⟩,
⟨625,0xdd583801820bc05c02c0132096045822010007903801a80d0064030816408203c01b80b8058029010005002000c,29,0x271067c0c94a058b48281a0a5458f941f0dc0244c587141c28361c48431086328b049cca198a831b1635f436f87130e221b846c48d8a⟩,
⟨625,0x1bab060826411607903a81840b204101b80c4052009,46,0x75a85250a580c9414a90a722125034a1c8a0316e62dd0138804a000c35f06c2825124e61dc01b7868e0d181778350075107fe2cb486f0847048c1d7484f844802d0104058208230c4e2a003c486ae04841d5494d1433⟩,
⟨2847,0x10007f83e01c00d806082f016e0b00500264114088,9,0xca81a223004733934a270a4e187c48f05⟩,
⟨5208,0x19ba08e027812409004501700b60410100074020009,10,0x270018078c0c60271140c0ad05038a05833e⟩,
⟨5210,0x37ae267070027812409004502000f206802e016c08203e01e00e005c02c0100074020009,14,0xa06040f0630111c00c0846009c0ffc1e507860d9651609399310⟩,
⟨5210,0x37ae26707f83f41c00d805c02c015009e04c824011408003c81c00d006102d812008203e01e00e005c02c0100074020009,37,0x5d0144e163c83905681d004878a0889642836507c74b934c26964d205c99429174a34288d00e931cc0397c7480e8f28b4153454d0a9404a24ba8a0f141928265034a05833e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨5210,0x37ae24a07f83f41c00b804f026412008a04001e40c205902080f8078031014808003a009,32,0x26260ea45448baa099813843c305680d3a5044a1c945a0d901ab83b8068e0d181a80a228241048c2a0c4bd8a5f23d25034a05833e06de2fd45fc0001⟩,
⟨5210,0xdeb83fc1fa0e0060828413208a03c81a80c205902080c4052009,56,0x21b648009fc0b1c20e4045c513800216ba2e402e80a9117cc05a091b94240b1e16002078b6b283e1e1813c143b12ca50705d8941b0d964874a088569281c14a8a2d12ea0ee01a3834605de0eaa1d74350075112f63c148f4891d1220244877d8ef8067c38641b78001⟩,
⟨5210,0x30414209904501840b604101880a4038009,62,0x213ec17a641c8a2d0a2717ee2fcc2e905d010dc21b454883b70b1e160054d07700bbc1d74489109e23d23bfc48e85691df61b2c346068e28405078a0c9413281a502c9751433283a2e405ae896500a4006018c0e920a561a805d892372848507ca0d9411243a2de8a07052a1df00cf870c836f⟩,
⟨5211,0x6c9359213603a81680b203e01c00dc064026,5,0x41014c011105168a48⟩,
⟨5210,0x1820a104c82280c204101880a4038009,88,0x286e27b4513858a0b9a1748a2d89c6136641b08fb0ca61d7a34289f0139927ec4d349f613ea27dc00107868bd3122651685ae896507b801480270ca80030301818c0b9025d44a687491420246e5090a19941f0f0c2ec4a0e941b0d9648745bd14110ad25038295052b04a21ab83b802460d1c1a3012105de0eaa1d74350075104823c14488091112243bec77c07c1213c47a477f891d283c5064a09940d28160cf870c836f⟩,
⟨5212,0x1bd7d926b240ea06102d0104076037010007c03a014,7,0x293451683c609861384939927a⟩,
⟨5213,0xd6484001d80ea068032416e0b004c81e00e006a,12,0x27c04fb083a00041e1a2d705e98b93174a48dc5da1424⟩,
⟨5213,0x6f5f593a9d08002dc16009e04c824011408003801a00c205a02080f007603701900a404802000e8050020009,37,0x91328ba45f88a20bf31366259414b00f300a4012800c0318243a5044a0605680ad251701ee06ae24e621c0a250e9728405078a0c9413281a502c19f0b93174a48dc5da1424⟩,
⟨5214,0x1bd7d64827812008a02d00f8070037019009804001d00a8040014009,24,0x5ba15a4531940c08200c600b20168145a006000103f6009c49e894d0e9728405078a0c9413281a502c19f0001⟩,
⟨5212,0x6f5f59210005b82c013c099048022810007003401840b404101f00f007603701900a404c0240100074020009,16,0x282215a0a0d945c28ba0f70a2f14200d5c5078a0c9413281a502c19f0278⟩,
⟨5213,0x1bd703901680ac04101e00ec070032016009004001f00e8050020009,12,0x24980eb00058a4d058e01281e3029307b849cc2708001⟩,
⟨5212,0x6f5c2000e005b82c013c099048022810007003401840b404101f00f007603701600a404c0240100074020009,22,0x16d016402d00008027145d1754130c26604e10ad05044a0d941f28b81e1813c06ae28160cf893d0001⟩,
⟨5214,0xdebec8c2000fd07883b01b80c905e02640ae03e01e00e006e032013009002c014,11,0x4fac78793f717a643643fb8bc7178610401ee129a⟩,
⟨5212,0x6f5c1820a104c82280c205a02080c4052009,73,0x13e027d841d085d123d22b63c345e983d30f1251782198a2d22fc45105f98549156226cc4b28296052803cc029004a009c006018c0b931d2e5080a12141f28185070a0e941b0ad0503834e06cb28b849cc3570770048c1a3834602420bbc1d543ae86a00ea20904782891012243bec3e0909e23d23bfc48e941e2832504ca06940b067c38641b7945a⟩,
⟨5212,0x1820a104c82280c205a02080c4052009,53,0x591151217485240a520a9828b026192e507b01318988927424dc49bc936828f0094013800c031809c250303c30568281c1a74a088e9628585074a19945c0d5c17783aa875d0ea2090477d87c123d23bfc48e941e2832504ca06940b067c38641b7945a⟩,
⟨5214,0x1baa060828413205b02080c4052009,68,0xc522c2c1848311165a051022384560ba00b780a303c725ca0f6096a924d24e80148027001924dc49c4937926d0030516018c054d0b1e1384a06145a0f0c15a0a070ae31b1e1a745bd94111d2c50b0a0e86ae048c1a3812105de0eaa1d743a88241097e3bec8f48eff123a5078a0c9413281a502c19f0e1906de2a505258a61⟩,
⟨5210,0x60828413204101880a4038009,16,0xdbe1c4c6c48d8a28b42b88a08940e0a541a383460ef81dfe0cf870c836f⟩,
⟨5215,0x668c13c05b01700b003a01b,4,0xad01b2c27104e6⟩,
⟨5216,0x19a308f04701c009e02d810407c02000e8068028009,13,0x141115c415a02a682da078c05900b40002009409c814a8001⟩,
⟨1039,0x37af9bb04f02400b603e01e00c805c02c0100040012004,23,0x1b7c3898d891b14301818c140c081e05a074b8002285a507c13c0b6b2838506c365921d16f4504400b8001⟩,
⟨5208,0x69bf37411e08e038013c09002d810407c02000e8068020009,20,0xc05a0a2c04061d2e50802c7854d283e2b88a0d941e2832504ca06804e28c015a0a05833e⟩,
⟨1039,0x60828413205b02080c4052009,30,0xb4000208140a0034e94580ad0103c02703f928c0517c93d127328665178347068c0bbc1d543a88efb1dfe5034a05833e1c320dbca2d0001⟩,
⟨5208,0x1a6ecdd030414209902080c4052009,30,0x149804a009c0060939831828662b40a16142915c651706c7869d0bbc3bfca0f141928265034a2d040f0ad03beca05833e1c320dbca06140e⟩,
⟨5208,0xcdd030414209902080c4052009,44,0x7ec28b4a2e84c309c21e1843187120dc036246c58d8a24f45080a2e1433283e2b885d8941d283651602b406ae0d1c1a302ef075104823bec3e091e91dfe2474a0f141928265034a05833e1c320dbca2d040f⟩,
⟨1039,0x30414209902080c4052009,12,0xdbe1c4c6c48d8a28b82b88a089458081e3bfc347068c⟩,
⟨5208,0xcdd822c05c02c,4,0xdbe1c4c6c48d8a⟩,
⟨5210,0x1a6f08003e41e20c105f02dc1600a004c82481140370148028012004,12,0x10323c3c4b28d0e27da05b06000c040004005c1288001⟩,
⟨5212,0x1a6f08003e41d00b805b828013209204500f00700320148090012005,13,0xcbb180a4d349f710ba1e1a2f0c4b283dc00a40138a19941d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨5210,0x19bb070030413205a02080c4052009,49,0xf0f12ca4fb4411016c18085168001001728b82d705e99438287642783e0878615c447a448e86ae0ee01d743a882411e0a103c5d882780d9648d8a0f141a1d2e50b45b5941c16f42e40a12141f28365044350121d28b01a303470001⟩,
⟨5214,0x99826c0f907903c41d40e1050026411003e01d80e006e026,10,0x9a68d111e2e11205e384110c4e208c3bf0f15⟩,
⟨5214,0xcdd84001c20a004c8220100070030816807c03801700b0052026,33,0xca81a2230149a693ee215c1b24a2f0f1516b82f4c582143b0d962ec491b141e28343a5ca168b6b28382de894d1433283a2e40a12141f2836504490e9458⟩,
⟨5212,0x34de10007503841700b7050026411407803801a807803801900a4048009,19,0x30109f68017215c517078a8b5c17a62ec491b141e2834509074b941f283650b45b5941c⟩,
⟨5210,0xcdd830413205a02080c4052009,44,0x105e516c51686a7288a51703bf109e0f822ba0a2f10ff28b451605c8131025345090a169433283e2daca0e0bb1283a506c365921d16f45044128891d0d5c0918347068c04841d543ae86a00ea20904782840f⟩,
⟨5212,0x6f5c1820b703c81d00c005a02c810406e0310148060014009,18,0x22a92d402d80ea00010ba9009c211841783d30d5c4c40a2282410eba091848e8001⟩,
⟨5212,0x37ae0c105b81e40c005a02c810407603701880a4030009,21,0x45525a801481d40002088805a020a0a8017505170357024204f04a68a2282410eba091848e8001⟩,
⟨625,0x6c8c1d40e006082dc13207903a816808203b01b80c4052009,52,0x2880b784ff04f8113c22802c88bf7163e05240b4110521bc496c927041417e60ea05400b32177a09c45d402510d5c1dc01b7868e048417783aa840f24f44a689920b900d402f64a228241123a2a0c52f945c286650b025f87e70eba21c01230001⟩,
⟨14,0x1b2313383a818209903c816808203b01b80c4052009,55,0xa6800584f710fe153c5f990de1f124e20007124b26982c181d383aa220c342c4058ba907f40138200884607a609c452f8b0428b82a0c3f3944504a22474357077006de091834605de0eba1d4412084bf1e0a103c438109e24e64c4098e943328582e403500001⟩,
⟨625,0x364610007b03a81b00b8050026412808803c01c80e006a,7,0x2d708e110bc27da4d306858bd3⟩,
⟨2847,0x34d810005b82800f0004,7,0x3978a058018179450346c81413⟩,
⟨5212,0x19a408003e41ec0f107403401700b7058028012408a0440070020004,20,0x1b6240d49018db019f041d085890be0a544cfc9f093d527da0c6072f0c0218080060a060017⟩,
⟨5212,0x6eaf53ba6ecd203e41ec0f107403801820b805b82c014009204402000c205802a80f806e02000a804001c004,26,0x2b50f7605c014948c70b89281a320c6c78d8c1afa35f06c2945c13da289c4f80abc0b9a17481ff03f625d450cc8820401⟩,
⟨625,0x36460ea06082dc13207802d010407603701880a402a009,68,0x216242849f593fb27de4f7c9ee90752414289c59d05ce17ee1fd853187f8145a51705b58b5c174a2b9074b9237283e25904b28f1515062c7c7868271178e2ea4208016c02c805a0001004e0802094448e86ae0ee00dbc12105de0eaa1d74782840f281c516813c087010f41df8a14929a25d450cca16110417a62e403500001⟩,
⟨5212,0x11884001f20f607a030416e0b00500264124088043012006e010,18,0x7c508181d7e34446858f0d12ca363ca06940b067c33d46be8d7c180a4d089a68f05⟩,
⟨5214,0x3647a6d0fc04001ec0f407502e013207803901c00d4048,8,0x246e507c5ae0964217c3c3c5c80bd3⟩,
⟨2847,0xd9183d01d40c105b82c014009903c01c80e003e01d80e006e0290130040012004,24,0x182251709a693ee28bc2f1c208016c02d02c7c001001704a23c1413c08700efc4a68a19942c22082f4c5c80001⟩,
⟨5212,0x364624a0fc83e41e20ea06082dc1600a004c82200ee07503901a009004401d80dc048010,33,0x10c617e618405970b06101835d45fb8f881f123c5475f8d11186632a0629145c18224fd89f79389269a4fac9f513e927dc3c14438087a285844105e18bc7⟩,
⟨5212,0xd9183a81820b7050026411007803b81d40e4070034016809004402080ec06e031012005002000c,42,0x3af934d18d631b829602930ad432a00bd8c06067c397814c940b281a2b80a0f0d9028262d70545096628bc42f878c0f0f28b82f1c48e87700bbc3c14438087a285249cca19942c22082f4c5c80bc3⟩,
⟨5214,0x1b230fc03d81e80ea06082dc14009904b01e00e407002d012008203b018805002000c,38,0x3af934d18d631b829602930ad405ec603033e1cbc0a64a05940d15c050786c8141316b82a284b3145e217c3c60787891d0ee01778782887010f450a49399433285844105e98b90⟩,
⟨5216,0xce8047013c09c01d808002800c,4,0x52614b02b5140d⟩,
⟨1475,0x6c8f3741f9075030416e0b0050026411008003c01d80e005a02400f807803b01c00c804802000b8050018005,42,0x14a052c020215a05168591088a170c5ae0ae4246e507c4b2141328c03dd85fb8f881f123c3478a8a831d7e34446868d0927c04e249a693ec27dc3c14438142924e644105e98b9007c250cca160448⟩,
⟨5217,0x4941fc0fd03f81fa0f907883941820ba,2,0x90010c6⟩,
⟨5218,0x1bd704001fc0fa076039019c0b403e01e00ec070037012006002e005,11,0x497c1d60149088a15d843501020efc4c9000c8001⟩,
⟨14,0xd91899c1d40c104c816808203b01b80c4052009,59,0x4e249fd0f8828c243785f9946216744fbc5b58d0e23ec2fdc5d28822215e42c8919145e0b86112020a145c00a401500250b1f17860f701f0827122082f4c0070b9004a22474357077006de091812105de0eaa1d743500751048212fc782840f28b421c043d077e213c4a68a19942c⟩,
⟨625,0x11c07e83e41d60c105b82c014009901d80a4040009,24,0x243c51804b28d0d00a401280270f76197c32a000b8f88180a4e249a693fa220643788838e810d9009447828d8d⟩,
⟨1475,0x36460f2073039010007f03e816807c03c01d80e006e0260120060012005,13,0x41428c420305891430174a0f84058804e0efc4a68a19942c⟩,
⟨15,0x1b2307903981c808003f81f40b403e01e00ec0700370130090030009,26,0x783ac07ea0ff827b83dc165c2c48a180ba510181fe05d4841002d000082e184cc10e209e03bf129a263a50cca160001⟩,
⟨625,0xd9183e41d60c105b82c0140099040016807c03c01d80e006e0290130090040009,26,0x6028ca8182234389a693fb280043a485910a722102fdc0078bf304e2094425f9273286650b06c691ff2412486c90d121c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨1013,0x1b2307f83f01d60c105002640f2070034016808203c01900c4048009,32,0x20f62a289f00c0126964d2488300171a162e4c0270401174a0f705418ba9177a23ac42393102866363490d921924342fcca1607700e8a1d741288f05⟩,
⟨15,0xd9183f01d60c104c816808203b01b80c4052009,48,0x178642f41ee13ed009c4d300010d111e2a05a02240bc723d21044313909e221009c45e983f517ee003c48e929a286647fc904921b10d02fcca1607700e8a17783aa875d0d40094410e0d8d04f0091812102411e0a103c3bf0001⟩,
⟨625,0x33a01c008003fc1820b8058028003c01c,6,0x7c40f571ef214b02b5140d⟩,
⟨364,0x2480a4014009,4,0x405b00290001⟩,
⟨1475,0x10007c83d01e20eb06482e0160099,6,0x9f013ec20f442e88ad8f0d⟩,
⟨2847,0xe083e41d60da0500264128092,7,0x32749a50c00270c4e106c6921b⟩,
⟨15,0x6c8c1f80eb060826408203b01b80c4052009,64,0x1018189c5fb817b04e2301858f8f571d6a0cf872f052c28163a5c2b5140d283e48784b209650b862c485970bc3220813e42768b9328602f4c2660ba50eec21b42a10a9a1528003c3bf091d28524a6898e943321a236348ff9209243648844340bf328581dc03a287550eba0dbc350024202d809e0782840f⟩,
⟨5210,0x6c8f2900eb07083601600a004f826412207001e00e0048009,17,0xd0117264d005d2934b07c234440270c61194e006060314332858363490d8251⟩,
⟨5212,0x1b24cfee7402000eb050024c0f0036,7,0x506ca0f87b91d2e2f2883410d1⟩,
⟨5210,0xd91e7402000f907583841820b005002640e003c01d80e006c0240100060020009,30,0x71d93e017264d2c5d2845a07c25180025004e28b400606030e5e28b80cf8a05940d285249cca19942c1b1a486c37086ef209c3c145ec8f15⟩,
⟨5210,0xd9184001f20eb07083041600a004c81c009003c01d80e006c0240100060020009,18,0x9a68d0b27c43b0c83d05c322b62e4c4b2941c205c516878a904e20d043441288f05⟩,
⟨1013,0xd9183f01d60e1060828013207903801a00c204101d80c4048009,16,0x17ee0fd4438878510da221453a8bbd11d64c4098e943310d02fcca16075d⟩,
⟨15,0x36460fc075830413204101d80c4052009,23,0x51688800bd307ea47a457407c1001e103c48e88680ee01d142ef036f0d4008706c68246048205b013c0001⟩,
⟨1013,0xd91ea773759a312508b439019007c83c41920b0050024411008703e80f807803b01c0090040005,23,0x28c816f81020f8215a04f6878623d231846318316229c45406440d00190e50a493d14332858507c71f915b⟩,
⟨5210,0xd91eb273480c1050826012207d010006002800c,9,0x29615c8113c7138e21285249cca19942c⟩,
⟨5214,0x1b23cd189281f20f107583241820b0050024411008703e80f807803b01c0090040005,16,0x7ea4e609a113e127be4f8883d110422b64874a0d902e281a41a0868904e⟩,
⟨15,0x1b2307e03ac18204101d80c4052009,61,0xa9015d022143e087850efc28b41ee0a60177a23ac423944517a65178a2d004a009c00606030e5e1d2e2e4ca0f89652838506c817033e281a118c232800f02d80904123021c04a22474a149310263a50cc827106821a23634a07121d04f021a05f9942c0ee01d142ef07550eba0dbc3500001⟩,
⟨5210,0x1b23ce889281f80eb04001e407803b01c00a4048008,28,0x110a2a404368ae8145a1934a0f944503e420bc423941b0d8c40b8a261429251a4c4098e9433209c41a086891ff24122ef45f9942c⟩,
⟨463,0xdeb899c1d60c103c81040760310148090032008,22,0x53f041003e4063c00103ef0168073c3bf019d213c1f04933128d25342de06c682780e8a17783aa8001⟩,
⟨463,0x6c8c1f80eb06082600f204101d80c4052024,23,0x50c05d286c6108212f02588ae8039e1194a06945a123a4c40a1991ff2412486c4340bf328581d143ae800f⟩,
⟨463,0x36460fc075830413007902080ec062029,32,0x281a4878232891309622ba03e0880b162450c05d28ba911d6211c3bb06170c3018700e7891d262050cc5bc11ff2412486c4340bf328581d143aa875d⟩,
⟨5218,0x69bc3f017c08003e41ec0f107082e010007d030816407803b,9,0x86d110a1eac5e18965217a45505418a75⟩,
⟨5218,0x1b23d37e7fc3f010007c83c41d60e105c02000fa06102c80f807803b01c00a404e005,30,0x4368885145a2cb82220b0e0834040831a877e0e0e42c85fb886a178e518853a8a7728524a6898e9324286650b05bc10680e34507ca0d8104⟩,
⟨5219,0x668846211807c83c41c20c1058021c0b00380100040010005,12,0x18c834446800e4618883c5477f833e007c502c9a69342⟩,
⟨5220,0x11883601a00b00500264122087,6,0x6320d111a0031109a69342⟩,
⟨5219,0x364624a11883e41e20eb070830416009904382000fa05801f00ec0700290100040010005,52,0x4404a003409b31b4a2a34521054201e814a86d5033e28c844449d1938c27bc4f7c83b8a270ebc25942e18eb51d86100464c0cc01e2a3bfca148b7823fe4864a07121d21824410082134d266c507ca0d902e281a518c9331433285841a0868904e⟩,
⟨5221,0x4600b00380100064010005,2,0x5a01cc⟩,
⟨5222,0x3649ac907083741ac09d,3,0x46847b00f5d⟩,
⟨5223,0x9283c019c0cd04001c20dc06c034017e0bc05d028013a094,6,0x26b0f371e84142074d8f8f⟩,
⟨5224,0x6c8f5920e106e827410007d03a015007803b,11,0x2a344368a42110a3d807ae8ab128524c74a19942c⟩,
⟨184,0x6c8f4de24a07c83c41d60e106082c013a09104382000fa03c01d80a402a005,39,0x25a038480b81534259472e915128ce3a6ca3409b31f1031e09e4938926b24d4c9a113e127ba4f887230e3b16f0434490d940e243a430474b941f283650a488203ff080202dc7108f57⟩,
⟨1801,0xd3787c02000f907883ac16005801c00a4010005,9,0x75e12ca289c8ad907720f62de090c921a⟩,
⟨5225,0x34de0f106882440d405801c00a4010005,4,0x12ca1d7871f8a27⟩,
⟨5226,0x1b2312503e41e20eb06082c013009104001f40b005001f00f00760380148080010005,33,0x5cd0a9e2b902278e271c42517862309650ebc4ba85bc0104180c397874b941f283640b8a0680f920d04344827142908c6519493314332858503890e8d8d⟩,
⟨5227,0x3647ac9cdd668c1820a104c02440fa04101d8080030005,15,0xf182a784e115c815a022780b91c4e388c710942924e650cca16140e⟩,
⟨1013,0x6c8f53b9bacd1892845a1c80c803e41e20c9058028012208703e80f807803b01c0090040005,2,0x1fa8c46⟩,
⟨5228,0xdebe9bc4fc19007883ac1600a004c024410e07d028813c09203c01d80e0052005,17,0xb0e016202e408a077e18f01f044d9899d12d4259c9468b782438503890e941b⟩,
⟨5226,0x1b2307c83ac18209803e816008203b01880a4010005,57,0xc5013c8340063189ed28d825941fa946b28d451a49cc13a826844f849ef93dd27c41c246030e5e22083a5c5c9941f2838506c817033e281a118c07c94650208501848e942924cc50cca160b78209c41a08688d8d243445a4a07121d10d01dc03a285de0eaa1d741b786a0⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨5228,0x329224a08c03c41d60c104c024810c0580100040014008,14,0x71d831823d21f040ce93e208c6301472f0d8d2818503890e8001⟩,
⟨5228,0x6c8f29224a07883ac18209804301e00b003b01c0080020008,21,0xa6f28b80cf80cf140b281a4878a0d941f1d2e51b0882142924cc50cca1602780dc21bbc8270bd3⟩,
⟨2966,0xd9183c01d6070,9,0xb1216922cb05d28b96172647fc904921b⟩,
⟨5228,0xd9183ac18209803e81e00b004101d80c4052008,12,0x28d8006000b946a123a36343a285de06de2e583500bd3⟩,
⟨5229,0xdbfec932920eb,11,0x502c72f140d175648785d2941c24365078a0c9221⟩,
⟨5230,0xda96c8c1d6073,5,0xb1216922cb08ff9209⟩,
⟨5231,0x3647977ca484001e20eb06082c013008604001f40b203e01e00ec040010,26,0x30005bf15c8289c71d907727c40c606028e97283e506c817140d08c6502ca1494332858413883410d11b1a5030a07121d⟩,
⟨5232,0x6c8c3e010007883ac1820b0049824410007d01f00f0076020,15,0x16fc5680a27151438ec83b907b285250cca16121924345078a0c9221⟩,
⟨366,0xdebe7404ce100060824c0f00410148064014007,7,0x2f280b7109e0f824998946940d⟩,
⟨366,0x1b2308003ac18209304881e008203e01d80a4032007,20,0xefc0628a2e0bca1c4e47a40b7091d253450cca1602780dc21bbc827121e2836507c74b9429⟩,
⟨5233,0xda96c8c2000eb050024c0fa07801f00f00760380148050010005,21,0xb12040402c43bf145c17944a3494d1433285847fc90486e10dde413890f141b283e3a5ca148104⟩,
⟨366,0x1b23cbb65241d60c104c01f40f004101d80c4052008,38,0x235878606660c947139471016800080b70465281a4878a0d941f1d2e397819f1266286650b0a0f1419244209e043407450bbc1d54364036f22082e583500bd3286051b4a148001⟩,
⟨819,0x6c8f34624a07c83c41d60e006082c012208704001f40b203e01e00ec070024010006402e010,23,0x5178623032312ca1508214049d0c001f0457211e9285250cca16121d002e507ca0d902e281a41a0868904e⟩,
⟨366,0xd91e5241d60c104c01f40f004101d80c4052008,55,0x10e80f90ae8125c1274011096505ae0fd462b139826844f849ef93e21c4e391871d8333283600dc05a0104063040b800b8c95281a51bc231940b02dc2474933128d286650b0827106821a25030a07121d10d01dc03a285de0eaa1d741b79104172c1a805e9946c⟩,
⟨819,0x6c8f34624a07c83c41d60e106082c014009104381f40b203e01e00ec0700290100064010005,31,0x10e80f90ae8125c1274011096505ae0fd462b139826844f849ef93e21c8c38ec946921d020802d001b9266286650b0a0d902e281a41a0868904e⟩,
⟨5231,0x6f5c4ce0f907883ac1b00c102080ec0620290120064028008,18,0x9f593df217441e85e18b5b07b807403bf109e0f82499894688680ee01d148609104⟩,
⟨5233,0x364797707c83ac18209803e816408203b01880a4010005,41,0xbc32174221453a91e927d64f7c83d115b12ca21b424e860015d051bca0f941b205c02d0a06846328162474a14931d286650b0827106821a2503890e88680ee01d748609104172c1a805418104⟩,
⟨5224,0x6c8c49422d0fc067033410007c83c41d60e8070836017e0bc05c02c014009d048821c10007d02a012007803b,12,0x28ce51a0a0f8ec31786259085d0c8721a2488472313c9⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<82 then (if page<41 then (if page<20 then (if page<10 then (if page<5 then (if page<2 then (if page<1 then 0x7e00f801e803c007600e801c83b828ca0ccc01b8036006a00d0019823e006400c4018002f005c00b4a31802b005400a40140027004c0094012002300440084010001f003c007400e14340364006c00d00190030005c00b00150028004c009001100200034006000b00140024003827d000c000c0010000 else 0xf401e403c007700ec01d403a007300e401c4038006f00dc01b4036006b00d401a4034006700cc0194032006300c40184030005f00bc0174a1d005c00b6016802c805800ae015802a805400a601480288050009e0138026804c009601280240047008c0114022004300840104020070928d21d78a38946a) else (if page<3 then 0x16e02d805c00b5016802cc78100b2016202c005780ae015a02b005580aa0152029c05300a50768029005180a2035a0284050009f013c027404e07940136026804c8098012e025804a809301240244048008f011c0234046008b011402240440087010c0214042008301040204040007f00fc01f403e007b else (if page<4 then 0x7ea517807b80f601ea03d007980f201e203c007780ee01da03b007580ea01d203a007300e501c8038c07100e101c0037c06f00dd01b8036c06d00d901b0035c06b00d501a8034c06900d101a0033c06700cd0196032806480c8018e031806280c401860308060946b018002fc05f00bd017802ec05d00b9 else 0x26a04d00998132026204c0097812e025a04b0095812a025204a00938126024a049009181220242048008f811e023a047008d811a0232046008b8116022a0450089811202221c04a310110021e0438086810c021604280848108020e0418082810402060408080810001fe03f807e80fc01f603e807c80f8))) else (if page<7 then (if page<6 then 0x2ec05d40ba017302e405c40b8016f02da05ac0b5016902d0059c0b3016502c8058c0b1016102c0057c0af015d02b8056c0ad015902b0055c0ab015502a8054c0a9015102a0053c0a7014d0298052c0a501490290051c0a301450288050c0a10141028004fc09f013d027804eca1f813a027204e009b8136 else 0x37806ec0dd01b9037006dc0db01b5036806cc17181b0035c06b00d581aa035206a00d381a60348068c0d101a1034006780ce819c033606680cc8198032e06580ca8194032606480c88190031e06380c6818c031606280c48188030e06180c28184030606080c0818002fe05f80be817c02f405e40bc0177) else (if page<8 then 0x3fa07f00fd81fa03f207e00fb88bf03ec07d40fa01f303e407c40f801ee03da07b00f581ea03d207a00f381e603c8078c0f101e103c0077c0ef01dd03b8076c0ed01d803ae07580ea81d403a607480e881d028de07380e681cc039607280e481c8038e071804a01c50388070c0e101c1038006fc01c01bd else (if page<9 then 0x46808cc1190231046008bc117022d045808ac115145d045208a01138226153608941120223044408840b60220043e087810e821c0436086810c8218042e085810a821404260848108821008e2083c0b7146c041c0834106020b041423f01048208076a081c1030205040851681018202040208000ff81fe else 0x4e609c8138026f04dc09b4136026b04d409a4134026704cc0994132026304c40984130025f04bc097412e025b04b4096412c025704ac095412a025304a40944128024f049c0934126024b049409241240247048c103c007800e048a091012182420482090011f823d047808ec11d0239047008dc11b0235)))) else (if page<15 then (if page<12 then (if page<11 then 0x5660ac815882b0055e0ab815682ac05560aa815482a8054e06c415302a505480a8c15102a105400a7c14f029d05360a6814c946005300a5c14b0c82052a0a50149829205220a40147828e051a0a30145828905100a1c143028505060a08140828004fe09f8a26827c04f609e813c827804ee09d813a8274 else 0x28aa0bc817882f005de0bb817682ec05d6511017502e905d00b9c17302e505c80b8817082e005be0b7816e82dc05b60b6816c82d805ae0b5816a82d405a60b4816882d0059e144c16702cd05980b2c16502c905900b1c16302c505880b0c16102c105800af815e82bc05760ae815c82b8056e0ad815a82b4) else (if page<13 then 0x6680cc81988330065e0cb8196832c06560ca81948328064e0c98192832406460c881908320063e0c7818e831c06360c6818c8317062c0c5418a031306240c44188030f061c0c34186030b06140c241840307060c0c14182030306040c0418002ff05fc0bf417e02fb05f40be417c02f705ec0bd417a02f3 else (if page<14 then 0x6e60dc81b8837006de0db81b6836c06d60da81b4836806ce0d94398036406c60d881b0836006be0d781ae835c06b60d681ac835806ae0d581aa835406a60d481a88350069e0d381a6834c06960d281a48348068e0d181a2834406860d081a0033f067c0c6019e833c06760ce819c8338066e1ccc19b0335 else 0x77e0ef81de83bc077600041d703ad07580eac1d503a907500e9c1d303a507480e8c1d103a107400e7c1cf039d07380e6c1cd039907300e5c1cb039507280e4c1c9039107200e3c1c7038d07180e2c1c5038907100e1c1c3038507080e0c1c1038107000dfc1bf037d06f80dec1bd037906f00ddc1bb0375))) else (if page<17 then (if page<16 then 0x7fe0ff81fe83fc07f60fe81fc83f807ee0fd81fa03f307e40fc41f803ef07dc0fb41f603eb07d40fa41f403e707cc0f941f203e307c401241f083e007be0f781ee83dc07b60f681ec83d807ae0f581ea83d407a60f481e883d0079e0f381e683cc07960f281e483c8078e0f181e283c407860f081e083c0 else 0x88010fc21f043d087810ec21d0439087010dc21b0435086810cc2190431086010bc217042d085810ac21504290850109c21304250848108c21104210840107c20f041d0838106c20d04190830105c20b04150828104c209041108201038206840c081610282048408080e10182028404080610082008400) else (if page<18 then 0x9061208240848008fe15b423e847c08f411e023b847608ea11d0239847208e011bc237046d08d81728235846a08d0119c233046508c8118c231046108c0117c22f045d08b8116c22d045908b0115c22b045508a8114c229045108a0113c227044d0898112c22504490890111c22304450888110c2210441 else (if page<19 then 0x984130426004bf097c12f425e04bb097412e425c04b7096c12d425a04b2096212c025784ae095a180025604ab095412a425404a7094c129425204a309441284250049f093c127424e049b0934126424c00cc092e125824a84940926124824883b909201238246848c091612282448488090e12182428484 else 0xa02140027f84fe09fa13f027d84fa09f213e027b84f609ea13d027984f209e213c027784ee09da13b027584ea09d213a027384e628be139427204e309c4138427004df09bc137426e04db09b4136426c04d709ac135426a04d309a4134426804cf099c133426604cb0994132426404c7098c131426204c3))))) else (if page<30 then (if page<25 then (if page<22 then (if page<21 then 0xa8415042a0053f0a7c14f429e053b0a7414e429c0537034a14d829a85340a6614c829885300a5c14b4296052b0a5414a429405270a4a149029185220a42148028f851e0a3a147028d851a0a32146028b85160a2a1450289051104e21440287850e0a1a1430285850a0a12142028385060a0a14102818502 else 0xb0616082c085800afe15f82be857c0af615e82bc85780aee15d82ba85740ae615c82b885700ade15b82b6056b0ad415a42b405670acc15942b205630ac415842b0055f0abc15742ae055b0ab415642ac05570aac15542aa05530aa415442a8054f0a9c15342a6054b0a9415242a405470a8c15142a20543) else (if page<23 then 0xb8417042e014700b7e16f82de85bc0b7616e82dc85b80b6e16d82da85b40b6616c82d885b00b5e16b82d685ac0b5616a82d485a80b4e16982d285a40b4616882d085a00b3e16782ce859c0b3616682cc85980b2e16582ca85940b2606bc2c885900b1e16382c6858c0b1616282c485880b0e16182c28584 else (if page<24 then 0xc08180c30106010bfe00202ff05fd0bf817ec2fd05f90bf017dc2fb05f50be817cc2f905f10be017bc2f705ed0bd817ac2f505e90bd0179c2f305e50bc8178c2f105e10bc0177c2ef05dd0bb8176c2ed05d90bb0175c2eb05d50ba8174c2e905d10ba0173c2e705cd0b98172c2e485c80b8e17182e285c4 else 0xc841904320063f0c7c18f431e063b0c7418e431c06370c6c18d431a06330c6418c4318062f0c5c18b4316062b0c5418a4314062728b6189831286240c46188831086200c3e187830e861c0c36186830c86180c2e185830a86140c26184830886100c1e1838306860c0c16182830486080c0e18183029445))) else (if page<27 then (if page<26 then 0xd061a0834086800cfe19f833e14430cf619e833c86780cee19d833a86740ce619c833886700cde19b8336866c0cd619a833486680cce199833206630cc4338833086600cbe197832e865b0cb4196432c06570cac195432a06530ca41944328064f0c9c1934326064b0c94192432406470c8c19143220643 else 0x2870244c35d86ba0d721ae035b86b60d6a1ad035986b20d62513c35814420d5e1ab835686ac0d561aa835486a80d4e1a9835286a40d461a8835086a0039e1a7ca1b069e0d3a1a7034d869a0d321a6034b86960d2a1a5034986920d221a40347868e0d1a1a30a24068b0d141a2434406870d0c0ed83428684) else (if page<28 then 0xdee1bd837a06f30de41bc437806ef28a21bb837686ec0dd61ba837486e80dce1b9837286e40dc61b8837086e00dbe1b7836e86dc0db61b6836c86d80dae1b5836a86d40da61b4836886d00d9e516036706cd0d981b2c36506c90d901b1c36306c50d881b0c36106c11f941b0035f86be0d7a1af0a1d9441 else (if page<29 then 0xe741ce439c07370e6c1cd439a07320e621cbc397072d0e581cac39507290e501c9c39307250e481c8c39107210e401c7c38f071d0e381c6c38d07190e301c5c38b07150e281c4c38907110e201c3c387070d0e181c2c38507080e0e1c1838287040e061c0838006ff28a01bf837e86fc0df61be837c86f8 else 0xef61de83bc87780eee1dd83ba87740ee61dc83b887700ede1db83b6876c0ed61da83b487680ece1d983b287640ec61d883b087600ebe1d743ae075b0eb41d643ac07570eac1d543aa07530ea41d443a8074f0e9c1d343a6074b0e941d243a407470e8c1d143a207430e841d043a0073f0e7c1cf439e073b)))) else (if page<35 then (if page<32 then (if page<31 then 0xf761ee83dc87b80f6e1ed83da87b40f661ec83d887b00f5e1eb83d687ac033e1ea83d487a80f4e1e983d287a40f461e883d087a00f3e1e783ce879c0f361e683cc87980f2e1e58a2e07950f261e483c887900f1e1e383c6878c0f161e283c487880f0e1e183c287840f061e083c087800efe1df83be877c else 0xff21fe03fb87f60fea1fd03f987f20fe21fc03f787ee14061fb43f607eb075e1fa83f487e80fce1f983f287e40fc61f883f087e00fbe1f783ee87dc0fb61f683ec87d80fae1f583ea87d40fa61f483e887d00f9e1f383e687cc0f961f283e487c80f8e1f183e287c40f861f083e087c00f7e1ef83de87bc) else (if page<33 then 0x107020dc41b0835106820cc4190831106020bc417082d105820ac41508291050209c41308251048208c41108211040207c40f081d1038206c40d08191030205c40b08151028204c40908111020203c407080d1018202c40508091010201c40308051008200c401080110001ffc3ff07fd0cca1ff03fd87fa else (if page<34 then 0x10ee21d843a887410e621c8438887010de21b8436886c10d621a8434886810ce51a0433086510c8218c431086110c0217c42f085d10b8216c42d085910b0215c42b085510a8214c429085110a0213c427084d1098212c42508491090211c42308451088210c4210841108020fc41f083d107820ec41d0839 else 0x116622c845888b0115e22b845688ac115622a845488a8114e123c45308a51148228c45108a11140227c44f089d1138513844d889a1132226044b8896112a225023f089311242244448088f111c2234446088b111422244440887110c22144420883246a2208a258881110021fc43f087d10f621e843c8878))) else (if page<38 then (if page<36 then 0x11e023bc47708ed11d823ac47508e911d0239c47308e511c8238c47108e111c0237c46f08dd11b8236c37a88da11b2236046b88d611aa50f446a08d311a42344a2388d0119e233846694461198232c46508c91190231c46308c51188230c46108c1118022f845e88bc117622e845c88b8116e22d845a88b4 else (if page<37 then 0x126624c84988930125e24b8496892c125624a84948928124e24984928924124624884908920123e247848e891c1236246848c8918122e245848a891412242444488090f121c2430485890a121224204838906120a241048189021202240047f88fe11fa23ec47d08f911f023dc47b08f511e823cc47908f1 else 0x12e625c84b8897012de25b84b6896c12d625a84b4896812ce25984b2896412c625884b0896012be25784ae895c12b625684ac895812ae25584aa895412a625484a88950129e25384a6894c129625284a48948128e25184a28944128625084a08940127e24f849e893c127624e849c8938126e24d849a8934)) else (if page<39 then 0x136226c04d789ae135a26b04d589aa135226a04d389a6134a26904d189a2134226804cf899e133a26704cd899a133226604cb8996132a26504c98992132226404c7898e131a26304c5898a131226204c38986130a26104c18982130226004bf897e12fa25f04bd897a053825e44bc09770f5625d84ba8974 else (if page<40 then 0x13e027bc4f709ed13d827ac4f509e913d0279c4f309e513c8278c64189e213c227804ef89de13ba27704ed89da13b227604eb89d613aa27504e989d213a227404e789ce139a27304e589ca139227204e389c6138a27104e189c2138227004df89be137826ec4dd09b9137026dc4db09b5136826cc4d903b3 else 0x146028bca1a8a2e145a28b05158a2a145228a05138a26144a28905118a221442288050f8a1e143a287050d8a1a1432286050b8a16142a28505098a12142228405078a0e141a28305058a0a141228205038a06140a28105010a01140027fc4ff09fd13f827ec4fd09f913f027dc4fb09f513e827cc4f909f1)))))) else (if page<61 then (if page<51 then (if page<46 then (if page<43 then (if page<42 then 0x14e029bc5370a6d14d829ac5350a6914d0299c5330a6514c8298c5310a6114c0297c52f0a5d14b8296c52d0a5914b0295c52b0a5514a8294c5290a5114a0293c5270a4d1498292c5250a491490291c5230a451488290c5210a41148028fc51f0a3d147828ec51d0a39147028dc51b0a35146828cc5190a31 else 0x155c2ab45560aab15542aa45540aa7154c2a945520aa315442a845500a9f153c2a7454e145715342a6454c0a97152c2a5454a0a9315242a445480a8f151c2a345460a8b15142a245440a87150c51245428a8415062a085408a8014fe29f853e8a7c14f629e853c8a7814ee29d853a8a7414e629c85389439) else (if page<44 then 0x184c2bb45760aeb15d42ba45740ae715cc2b945720ae315c42b845700adf15bc2b7456e0adb15b42b6456c0ad715ac2b5456a0ad315a42b445680acf159c2b345660acb15942b245640ac7158c2b145620ac315842b045600abf157c2af455e0abb15742ae455c0ab7156c2ad455a0ab315642ac45580aaf else (if page<45 then 0x165c2cb45960b2b16542ca45940b27164c2c945920b2316442c845900b1e163a2c7058d8b1a16322c6058b8b16162a2c505898b1216222c405878b0e161a2c305858b0a16122c205838b06160a2c105818b0216022c0057f8afe15fa2bf057d8afa15f22be057b8af615ea2bd05798af215e22bc05778aee else 0x16d82dac5b50b6916d02d9c5b30b6516c82d8c5b10b6116c02d7c5af0b5d16b82d6c5ad0b5916b02d5c5ab0b5516a82d4c5a90b5116a02d3c5a70b4d23442e9c5a60b4b16942d245a40b47168c2d145a20b4316842d045a00b3f167c2cf459e0b3b16742ce459c0b37166c2cd459a0b3316642cc45980b2f))) else (if page<48 then (if page<47 then 0x175a2eb05d58baa17522ea05d30ba517482e8c5d10ba117402e7c5cf0b9d17382e6c5cd0b9917302e5c5ca8b9417262e485c88b9617202e3c5c70b8d17182e2c5c50b8917102e1c5c30b8517082e0c5c10b8117002dfc5bf0b7d16f82dec5bd0b7916f02ddc5bb0b7516e82dcc5b90b7116e02dbc5b70b6d else 0x17d42fa45f40be717cc2f945f20be317c42f845f00bdf17bc2f745ee0bdb28ac2f685ec852617b02f5c5eb0bd517a82f4c5e90bd117a02f3c5e70bcd17982f2c5e50bc917902f1c5e30bc517882f0c5e10bc117802efc5df0bbd17782eec5dd0bb917702edc5db0bb517682ecc5d90bb1176051b85d78bae) else (if page<49 then 0x18520d046140c27184a11ec6120c23184430846100c1f183c307460e0c1b1834306460c0c17182c305460a0c13182430406078c0e181a30306058c0a181230206038c06180a30106018c02180230005ff8bfe17fa2ff04868bfb17f42fe45fc0bf717ec2fd45fa0bf317e42fc45f80bef17dc2fb45f60beb else (if page<50 then 0x18ca31906318c6218c231802c90c5f18bc317462e0c5b18b4316462c0c5718ac26f462a8c5418a631486288c50189e31386268c4c189631286248c48188e31186228c44188631086208c40187e50dc61f0c3d187830ec23c8c3a187230e061b8c36186a30d06198c32186230c06178c2e185a30b06158c2a else 0x1948328c6510ca11940327c64f0c9d1938326c64d0c991930325c64b0c9508d232506498c92192232406478c8e191a32306458c8a191232206438c86190a32106408c8018fe31f863e8c7c18f631e863c8c7818ee31d863a8c7418e631c86388c7028c831bc0bd8c6e18da31b06358c6a18d231a06338c66)))) else (if page<56 then (if page<53 then (if page<52 then 0x19c8338c6708ce019be337866e8cdc19b6336866c8cd819ae335866a8cd419a633486688cd0199e33386668ccc199633286648cc8198e33186628cc4198633086608cc0287832fc65f0cbd197832ec65d0cb9197032dc65b0cb5196832cc6590cb1196032bc6570cad195832ac6550ca91950329c6530ca5 else 0x1a40347c68f0d1d1a38346c68d0df01a32346068b8d161a2a34506898d121a2234406878d0e1a1a34300540d0b1a1434246840d07182234181d80d051a08340c6810d011a0033fc67f0cfc19f633e867c8cf80cfa33dc67b0cf519e833cc6790cf119e033bc6770ced19d833ac6750ce919d0339c6730ce5) else (if page<54 then 0x1abe35786ae8d5c1ab635686ac8d581aae35586aa8d541aa635486a88d501a9e35386a68d4c1a9635286a48d481a8e35186a28d441a8635086a08d401a7e34f869e8d3c1a7634e869c8d381a6e34d869a8d341a6634c81d90d311a6034bc6970d2d1a5834ac6950d291a50349c6930d251a48348c6910d21 else (if page<55 then 0x1b38366c6cd0d991b30365c6cb0d951b28364c6c90d911b20363c6c70d8d1b1819706c58d8a1b1236206c38d861b0a0ee86c20d831b0436046c00d7f1afc35f46be0d7b1af435e46bc0d771aec35d4a290d741ae635c86b88d701ade35b06b70d6d1ad635a86b48d681ace35986b28d641ac635886b08d60 else 0x1bb637686ec8dd81bae37586ea8dd41ba637486e88dd01b9e37386e68dcc1b9637286e48dc81b8e37186e28dc41b8637086e08dc01b7e36f86de8dbc28a636ec6dd0db91b7036dc6db0db51b6836cc6d90db11b6036bc6d70dad1b5836ac6d50da91b50369c6d30da51b48368c6d10da11b40367c6cf0d9d))) else (if page<58 then (if page<57 then 0x1c38386c70d0e191c30385c70b0e151c28384c7090e111c20383c7070e0d1c18382c7050e091c10381c7030e051c08380c7010e011c0037fc6ff0dfd1bf837ec6fd0df91bf037dc6fb0df51be837cc6f90df11bde37b86f68dec1bd637a86f48de81bce37986f28de41bc637886f08de01bbe37786ee8ddc else 0x1cae395872a8e541ca639487288e501c9e39387268e4c1c9639287248b1f1c90391c7230e45051439107218e421c8239001420e3f1c7c38f471e03b11c7638e871c8e3819fa38dc71b0e351c6838cc7190e311c6038bc7170e2d1c5838ac7150e291c50389c7130e251c48388c7110e211c40387c70f0e1d) else (if page<59 then 0x1d2e3a5874a8e941d263a487488e901d1e3a387468e8c1d163a287448e881d0e3a187428e841d063a087408e801cfe39f873e8e7c1cf639e873c8e781cee39d873a8e741ce639c87388e701cde39b87368e6c1cd639a87348e681cce39987328e641cc639887308e601cbe397872e8e5c1cb6396872c8e58 else (if page<60 then 0x1dac3b5476a0ed31da43b447680ecf1d9c3b347660ecb1d943b247640ec71d8c3b147620ec31d843b047600ebf1d7c3af475e0ebb1d743ae475c0eb71d6c3ad475a0eb31d643ac47580eaf1d5c3ab47560eab1d543aa47540ea71d4c3a947520ea31d443a847500e9f1d3c3a74a338e9c1d363a6874c8e98 else 0x1e283c4c7890f111e203c3c7870f0d1e183c2c1db8f0a1e123c207838f061e0a3c102e18f031e023c0077f8efe1dfa3bf077d8efa1df23be077b8ef61dea3bd07798ef21de20d987780eef1ddc3bb47760eeb1dd43ba47740ee71dcc3b947720ee31dc43b847700edf1dbc3b7476e0edb1db43b6476c0ed7))))) else (if page<71 then (if page<66 then (if page<63 then (if page<62 then 0x1ea63d487a88f501e9e3d387a68f4c1e963d287a48f481e8e3d187a28f441e8614bc7a10f411e803cfc79f0f3d1e783cec79d0f391e703cdc79b0f351e683ccc7990f311e603cbc7970f2d1e583cac7950f291e503c9c7930f251e483c8c7910f211e403c7c78f0f1d1e383c6c78d0f191e303c5c78b0f15 else 0x1f203e3c7c70f8d1f183e2c7c501ef1f123e207c38f861f0a3e107c18f821f023e007bf8f7e1efa3df07bd8f7a1ef23de07bb8f7606e83dd47ba0f731ee43dc47b80f6f1edc3db47b60f6b1ed43da47b40f671ecc3d947b20f631ec43d847b014661ebe3d787ae8f5c1eb63d687ac8f581eae3d587aa8f54) else (if page<64 then 0x1fa03f3c0160fcd1f983f2c7e48fc81f8e3f187e28fc41f863f087e08fc01f7e3ef87de8fbc1f763ee87dc8fb81f6e3ed87da8fb41f663ec87d88fb01f5e3eb87d68fac1f563ea87d48fa81f4e3e987d294591f483e8c7d10fa11f403e7c7cf0f9d1f383e6c7cd0f991f303e5c7cb0f951f283e4c7c90f91 else (if page<65 then 0x201e4038806900c201640288049008200e001480310052008400c801100120003ffc7ff0ffd1ff83fec7fd0ff91ff03fdc7fb0ff51fe83fcc7f90ff11fe03fbc7f70fed1fd83fac7f50fe91fd03f9c7f30fe51fc83f8c7f10fe11fc03f7c7ef0fdd1fb83f6c7ed0fd91fb03f5c7eb0fd51fa83f4c7e90fd1 else 0x2098412c82510492090411c82310452088410c8211041208040fc81f103d207840ec81d1039207040dc81b1035206840cc0ec81be206440c4818102f205c40b4816102b205440a48141027204c4094812102320444084810101f203c0afc80e901c2036406880c9018202e405880a9014202640488089010))) else (if page<68 then (if page<67 then 0x211242208439086210a4210841908221025100840107f20fc41f483e107b20f441e483c107720ec41d483a107320e412cc838907020de41b8836906c20d641a8834906820ce4198832906420c64188830906020be417882e945420b8416c82d105920b0415c82b105520a8414c829105120a0413c827104d else 0x218e4318a3090c52188430c86110c1218042fc85f10bd217842ec85d10b9217042dc85b10b5216842cc85910b1216042bc8570004215a42b085590aa215242a085390a6214a429085190a22142428084f909e213a427084d909a2132426084b9096212a4250849909221224240847908e211a4230845908a) else (if page<69 then 0x220a441088191022202440087f90fe21fa43f087d90fa21f243e087b90f621ea43d087990f221e243c087790ee21da43b087590ea21d243a087390e621ca439087190e221c2438086f90de21ba437086d943e21b4436486c10d721ac43540f290d421a6434886890d0219e433886690cc2196432886490c8 else (if page<70 then 0x228a45108a191422282450089f913e227a44f089d913a227244e089b9136226a44d08999132226244c0897912e225a44b0895912a225244a08939126224a449089191222242448088f911e223a447088d911a2232446088b9116222a4450889911222224440887910e221a4430885910a221244208839106 else 0x230a46108c19182230246008bf917e22fa45f08bd917a22f245e08bb917622ea45d08b9917222e245c08b7916e22da45b08b5916a22d245a08b3916622ca45908b1916222c245808af915e22ba45708ad915a22b245608ab915622aa45508a9915222a245408a7914e229a45308a5914a229245208a39146)))) else (if page<76 then (if page<73 then (if page<72 then 0x238c47148e211c3238447048e011bf237c46f48de11bb237446e48dc11b7236c46d48da11b3236446c48d811af235c46b48d611ab235446a48d411a7234c46948d211a3234246808cf919e233a46708cd919a233246608cb9196232a46508c99192232246408c7918e231a46308c5918a231246208c39186 else 0x2408480c9011201240047fc8ff11fd23f847ec8fd11f923f0039c8fb91f623ea47d08f991f223e247c08f791ee23da47b08f591ea23d247a08f391e623ca47908f191e223c247808ef91de23ba47708ed91da23b247608eb8fce23ac47548ea11d323a447448e811cf239c47348e611cb239447248e411c7) else (if page<74 then 0x248649089209240247e48f891e923c10f848ec91d1239247048dc91b1234246648c89189230245e48b8916922c245648a89149228244e48989129224244648889109220243e487890e946d2438486c90d12192430485c90b12152428484c90912112420483c907120d2418482c90512092410481c9031205 else (if page<75 then 0x25064a08940928024fe49f893e927c24f649e893c927824ee49d893a927424e649c8938927024de49b8936926c24d649a8934926824ce4998932926424c64988930926024be497892e925c24b6496892c925824ae495892a925424a649489289250249e4938926924c249649289249248248e49189229244 else 0x25864b0896092c0257e4af895e92bc25764ae895c92b8256e4ad895a92b425664ac895892b0255e4ab895692ac25564aa895492a8254e4a9895292a425464a8895092a0253e4a7894e929c25364a6894c9298252e4a5894a929425264a489489290251e4a38946928c25164a289449288250e4a189429284))) else (if page<79 then (if page<77 then 0x26064c08980930025fe4bf897e92fc25f64be897c92f825ee4bd897a92f425e64bc897892f025de4bb897692ec25d64ba897492e825ce4b9897292e425c64b8897092e025be4b7896e92dc25b64b6896c92d825ae4b5896a92d425a64b4896892d0259e4b3896692cc25964b2896492c8258e4b1896292c4 else (if page<78 then 0x26864d089a09340267e4cf899e933c26764ce899c9338266e4cd899a933426664cc89989330265e4cb8996932c26564ca89949328264e4c98992932426464c889909320263e4c7898e931c26364c6898c9318262e4c5898a931426264c489889310261e4c38986930c26164c289849308260e4c189829304 else 0x27064e089c0938026fe4df89be937c26f64de89bc937826ee4dd89ba937426e64dc89b8937026de4db89b6936c26d64da89b4936826ce4d989b2936426c64d889b0936026be4d789ae935c26b64d689ac935826ae4d589aa935426a64d489a89350269e4d389a6934c26964d289a49348268e4d189a29344)) else (if page<80 then 0x27864f089e093c0277e4ef89de93bc27764ee89dc93b8276e4ed89da93b427664ec89d893b0275e4eb89d693ac27564ea89d493a8274e4e989d293a427464e889d093a0273e4e789ce939c27364e689cc9398272e4e589ca939427264e489c89390271e4e389c6938c27164e289c49388270e4e189c29384 else (if page<81 then 0x28065008a00940027fe4ff89fe93fc27f64fe89fc93f827ee4fd89fa93f427e64fc89f893f027de4fb89f693ec27d64fa89f493e827ce4f989f293e427c64f889f093e027be4f789ee93dc27b64f689ec93d827ae4f589ea93d427a64f489e893d0279e4f389e693cc27964f289e493c8278e4f189e293c4 else 0xa199432286250c0a17942e285a50b0a15942a285250a0a139426284a5128a12142328445084a10141f283c5074a0e141b28345064a0c1417282c5054a0a144c28265048a089410281e5038a06940c28165028a049408280e5018a029404))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 50, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<5234) : wantedMask i=outRhs i := by
  by_cases hh41 : i<2624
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
        · by_cases hh38 : i<2432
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
  · by_cases hh61 : i<3904
    · by_cases hh51 : i<3264
      · by_cases hh46 : i<2944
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
      · by_cases hh56 : i<3584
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
    · by_cases hh71 : i<4544
      · by_cases hh66 : i<4224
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
      · by_cases hh76 : i<4864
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
        · by_cases hh79 : i<5056
          · by_cases hh77 : i<4928
            · have h := outPg4864 ⟨i-4864,by omega⟩
              rw [show 4864+(i-4864)=i by omega] at h
              exact h
            · by_cases hh78 : i<4992
              · have h := outPg4928 ⟨i-4928,by omega⟩
                rw [show 4928+(i-4928)=i by omega] at h
                exact h
              · have h := outPg4992 ⟨i-4992,by omega⟩
                rw [show 4992+(i-4992)=i by omega] at h
                exact h
          · by_cases hh80 : i<5120
            · have h := outPg5056 ⟨i-5056,by omega⟩
              rw [show 5056+(i-5056)=i by omega] at h
              exact h
            · by_cases hh81 : i<5184
              · have h := outPg5120 ⟨i-5120,by omega⟩
                rw [show 5120+(i-5120)=i by omega] at h
                exact h
              · have h := outPg5184 ⟨i-5184,by omega⟩
                rw [show 5184+(i-5184)=i by omega] at h
                exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<5172, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.u25Bank16301) j)) : ∀ i<5234, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  exact U25CarryPilot.exactCore
