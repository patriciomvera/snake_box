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
    let pair : Nat × Nat := if page<82 then (if page<41 then (if page<20 then (if page<10 then (if page<5 then (if page<2 then (if page<1 then (0x1af143c031e0502318a018040200404318a0180411f1818060230dd59304f0908030d02160a02070802022a0a09030909032eab028b30027e4f0908100904019d0c40030d031507025a33841202083e031a1f0606300c0301c02018030403802ed902d108060a2011100f0a0a241b0201030f090711150201e01807030e05022ed802b237493b3409010b0c0a02161c1c05050e0407070a0a0230e002cb20510f072907033782082913040332d00c2f20204020210f090332dc01c0160a10010e070301af220711020110070403c520020518031d070c05031b02a201d920010f040b080332dc01cf0220040a09070231d91902b808060a201117120703251a03030f0910130303cd08180808080408080214111c030c05045b33a10401a4040c030306090236ee0435032105032f8d02b449082f2908101409032ed802a148496f09010211090302bd33d2205b39050401af260a0c1a05042d33cf01800e140d2507053793010603d5010603d1010603cd010603c9010603c5010603c0010610080705201008070301b333990f1119074f312107080b0433fa0c250702080c04010603050c0403120b050b0305040309010205020031be018602010183010101e0100807040201f008040341050104b43284380c0228060103ad010503a9010503a038040321050131cc201805057a0414080101952b3906180d060101c020100f040201c0201c030905011001d70a0e10080706080101c02010080705060132c201023698018c02020185010234c401805603030804020201c02018070302040700,579) else (0x338d03d8380319010408080271018007071206060201872d02a52d32a8045c350803378a042510030502180d04081d0b07010c090101a9107061020d0f090335100b0c0136ef01083801a80208349910102510080729080401c020100304019f2127090f050333c4360c251d050608042511070504030c09030425040c030309070133e5040801c80402380102202002021801023001031010020208010233d21c030c0d1c018f070333e5091728030185060333e50642030e7706033c01031c01030c0408030103db2fb103a310542018070203bc08111404070d070234af01f807033d0451070330a402e1018021120e1508080204b5328a431d14040f070332dc507f071a050630fa01b60804360705040106080b03260a09081505040c080703120305070801060101061ad20202061ad102023c01022ed903b308670403202002021c0102300103101002020c0102380103180103080802020404020101cf140d0305018732ff01e0030701a708020e020806042d33d901e003071b028301ce121001070741090232860408340417390702432eac02b37a0640203008023192740c2f181928070236d70324042825060230ff01f00708063b58070532fe204027122006043485120807110f060303ac30fe0e2a291b2418080634aa0e2a291b2517060a082103050d00,492)) else (if page<3 then (0x40010230010201b430a502d108060a2011130c0a07034101121411020801020410020133cd0411076e08100202420a0233f20c0a080302020807350a0201852f34bd0265020c35010301230c0236da0107038c180206039b142904061e060201b35d33d5020a0204260c022c01021d1f030205061d1402019c0b08042a05075b33ae1b027c0f10230204010902180e020f0385070f121c04010509150b0204b531eb1f241c1c0401170c0a0230b503953302030520030f0901328a0e1808060c17110705040e0c02018e320f121707070d08012f30871b028301804e121001460a0232f1060805234828093e090201a708020707020f070301e0100b030401e001100a0438060231863b0410018c050333d43003040c1406032d01f92fd601b0301c0606780b0a030199070f0918083007022f8502b301804020050332b102b121780e0802100f11270b0231b8372020690126070236da0c35030436e605300f1c050201c027020431c61b213807180818080302ea6018072612060302a301af1237040401c130070718050201f008070315050201c30419100403600197080c04320f070333b62f09172803462007090f0b02318a7b085d0118060332dc01af180f0a110603318a0180600117010e070232d05c643e0d050233af01fc0d375b20060401c01b24030337241b0a0e0c06031008070520070603348601893a031a1c03070332d001db1012040401e101061c0e1b01020c060204b52ebc1c03a90188050302eb308503bf67040435aa08385030050401c01728030332c202e901bd0226050302a72801980f040602a728019f083005230703318a01e11806040301e535b1020533b102802404080c050700,624) else (if page<4 then (0x18601e3172ed91d65380197082819100f0a0e0903802ed902d10806220811100f09010a3f02010314041b1401318a0180370a1f18011a080133d16116380402318a0180410e0824060236da250335040301bb140c21040301bb14111c040332a55940241b091803080232e14e01fc0242018103011701020b0202a101ed0f0d020118070103953804061203031508010189018734c8020606171108033001cf12120c30060201e0130c032d0502160a08781f050332d37128072105043384502047091728070201f92f8503ea0921050301e302a42f8502d80192200a1e080233ac303817141406022f8502b301b7092f05032d33fb01b73018050333ac095d1903020211080302eb33ab0a43330a050908032d33fb01b345040433f93006087801073a080401c137020407091711040436a05f210707050332c401e70a08040401f1070106040371412317040401c12614041005025729040f05030d070232d5504f1f01390603019f3029030302d001072d02a5318a01cf0821060301c0012017040336de24190a12050302ff30f931019738050432f004b7020504a80f0709070502019901020b3601030109020d0b0301c02117030404b532ae380505120106080201b55b01f72f8502eb018a39070304872f8503ea0c38050336fb0417030436f60c14030402d2318a2501aa082406032d3488713e2e020208070c0a0330a1028b30027e4f210304140a012f9002f8041f14240f1a08025a028f1731e2200907143c061b08130d010601900a060107010612210a02318a01801f221622090702328a5d030117010207080201db100e01020304070201c00f111f0311060101b11ac6020201b31ac50202328804018310050500,630) else (0x36e3130903084806012d2d2e2d3284141101f807030c1217780e0236da0c0c030336e30305071c4406011b02834e01890910030c080301e0100807040301d709100b04034107011010020218010308040c04090503080802021c01030c0103040440030136e308040321050203a41804031105021b02834e018909100f03023f0a0132b20608380801020c080231b87710390f083c070132d458062208381e35080131ef4041250333060136da0c090324090603038c0c090329050436f210020510038c1c09031904062d090101f730cf01801031372b070132f003e707181805032d5b2d32d357204039080433e701f00f0a373c0f0d0f090301e30d080720050232f003a641071424060301b728020414040b0d0818060201c11e020401ef010801bd2001b608120807120e0902338d03ca0f0a0e29060330a403e10207070a071907240a0101b470308701f80708060a2938031c081b0201030f022214012d33f901df120e050301af1138030430fc0190084f11050430fc01900858040501c03008070321060101b11ab6020201b31ab502024001022d33a901f807213306022d33d901f00807240602200102080102042002010c038408020b02151e13090236da28020636fa081904060e1f07013191792618110504318a0180400f082106022d01f931866f1c042c251c09024330df7a064021060331850185241802021c0401170a0230a102bb01802f04052f853f02fc26091819100802318a018040200f0503600e080903060807120e091b050d00,564)))) else (if page<7 then (if page<6 then (0x180102300103101002020801023e01031e01030e020803010401013e01021e0102300103101002020e010238010318010308080202060202012f33fb42027c30080721090236d1010703930107038b01070387010702ff40201008060107080002eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f008060141050101c0300807040230030606040201c0300e030301c038020401f008060121050131f5150f111509016918090132ac2a56402a15090810090a0201c0201807040201c0201e030301c038020401e018060111050102d75028060105040612100a011001d0100e010504060a090101c020100f040201c0201e030301c030020401e0100e01090501042c040802051d070201b45b01f72fcb01a5621e421e281a0d050c0a0c100202b1396c0a410203100a040a0101c0201008070306013796020f0705040502050c0a0230b630024e304f050408100212040d0202ea6c0a4102030407050a0202060d0001e132f6040b0f23180712166c0b01018701e132f6106c0c0b61080101b3018733bd145324500701018933a31812025a180408490a0136de080c030336da15031848050600,463) else (0x1d7190f03023306022d31d301b81f09100f3a08670a036001970809073206046001900f091f1a0f0f080202d030e61f101001a110030c090a0101e019040205050707010a290609060516070201c02010030401c00f18090f0306070130e60180402010050303d730dd2702065a1e0809340d140c023487320631070185060433f701c31d251008060201b828100f3a08670704019f28082104042d31fd018e11411e010925410a0501c020020501c11f10030432ac3050018404090f0f0803080e0a0711050401c10629010e05030a764019120f050a05090201c0201f030401c030020501e0100f0302040601318a0180053b200117160802018e322117070504018e3220180106070802080a0010100202180802021e01030e0103060240030136ef1008071108060332c56801fe060c01860130050207220c0120010230100202380103080802023e01030e0103060220030101c0380705090a1807015b33e76001271d03010e090102160d0102b201c30c111f050201807807050905032d33ed0e01ea070502071009021001e10707090706020601da030319020412080130010220200202100102380103180802023e01031e010306021003015d33af3801800611111807030f0b0101c02018030401e10e0907050d0601082f018029081106070331e6094e3222220408080201e1170705030a06013808070300,510)) else (if page<8 then (0x348f01ad020601a7080623040501af300206348f01b011070811060401c001060f03020430050501c12f0205348701b52c030534a83501aa110405180703020c0806042e34fd061e5a180e051e0707050c0235ad7e190920060f0203090201c0300f030401c038020501f0080703021c0601318a0180370c14210602318a7b083d2018060235ab021c29371807060b1401040e0d04192603020c050502eb33b5373f0a050632db01913f030707070504180a01318a01800d3339050234880180570a180502348801804f200901170701328a183f0a07110603318a0180600117010215080132f004aa0d070907060232d401853b38040402b301c02018040431a702b301cf2009010611080101c0201807040301d72404030e050101c11e1907140d060131b80180370c1d2406022f339177330214300f0a1f1f120e150e02318a01804020180503329302ad48086007090c08022ed802b201803828190603318a0180570a180b06022f33a5353248050331b841401046050401b718082804031e625f19070519070310570a4f270a0e070532f002ee080613170180060a08050b0c0334a9780a021c172107042d33af01bb25040501c02018030436d608490705050543380510030407070301b70a3803044601ed01a61129050502b301c0020602cf040806105a1006020e0220190d04517f050c100106070301d907190402050348018020091803030105090201b2101707110c020203090201c0201f030401c038020501e0180703020c0601018a45181e0513040705020a0b015a019f2ed13402e012023f0187090201e0011806053309080800,598) else (if page<9 then (0x1cb2fa1018801b608320107019707090b01420103083802022020020204a201032018020230010310100202018d333f0303300103100808030136e51804150501030606080401020904071001400103200103211ab20204231ab11e0206050120100e01077d0602400103200402020202040301308a01e0180d6a05034a0104201f02022e30ce019005035116031c090231e8473003036a100f03022f30bd018801b608330707019009046110070804024a3802037a08070109050061480c0305073507420f0f410c0101e0100807033e060101e010020501e10f0807040301e010090605050201e0100f030401e018020501f0080703023c060132d32603486739060102e931c3113f78280601348701bf02080720060201e1170106051b060203da30de2a291b0537070534b82a291b052017060a080a0201af1435030335ed571a111028060302a301c0012f08050301952b310707050202339f38018a2e0b060332ff01b808030421060101c0300807031e0601329702a8040201972006027131e601832718050301b1102f03040503191709050435ad7e12070920060535ad7e1909150b06070402d22f8702ce116b073d01030f0a0301af12300e04030e724f29070509070301c027020501c126020533df01dd0206348301b9231107051c080800,485) else (0x10010101fc030909040101c020100f060501040101020b0200032119040f24060103af010503aa010503a7010503a20105039f0105039b0105300c0222203006040385012120040c0222080136a0241a142e05043e5722281205040e2807050c2c04252b01290707071f0f0104b5328a052209100f111809022f01cb318a1f1808465c0803318a4f36020831210703318a0180053218120603318a0180053b0f110117160901318a0180053b0f2a15070131a237400e1a184314080101952b01370710060232f003d463030536c42b380709070f0701318a0180053b0f11180c0a0901018e32210e090106070335af72290917240407080901318a0180053b380c03070801318a770e5c0e0a0f060a0900339a0711032d1015018a0801018001011010020218010308084003012001035919fa02045b19f91e030308023e030120043c030134ef71370301048220020238010320085810040334a7112a0180060a060331bc02fd29283f1906040608200b011e1ab802031e1ab7020340010308021e03010804020202021c0301103002022020020204a2010320100202380103180810030140010308020e03014004020202020c090400,439))))) else (if page<15 then (if page<12 then (if page<11 then (0x18060100c03033e07012d32cf0180610f18060233d1611b0c0402027e6010020d0603018060100c03050301fe01eb060c020906022d32cf7b083825220703018060100f04040180601c030502b301f0020601807002065101801f030601e0100c03030638070134b00f15036410080102040517210d0130e3039d2b070a020a0702038c0c41030436eb010603ad010603a8010603a5010603a00106039d01060398300c030918060133af02a0071504403b0908030904140d01348401bb0b15210311070101c0201c03030e0601048931e1045c41050331b47e02611b0c06025b651b101405032d358d5b045c0505019f1c41030401c13b020401c11a21030401c0201c03040301e11b020532d07477110102060302fb5e021a020109070201c0201f030401fc0303060402048731e304253741080408090101cf1c02181c050501eb021804140403070402ae01aa1c0218021a02010902060c0135cb0c080a0e0513070233ad323707170b154e040106080c0202ae01817e03043a03d4020802b101dd021a0201090305090101c020100f040301e00709070803020c080034e10101019d33c602017132c30c01a3040133b40c0201a1040133dc0102038b018702010180010160010140010130010124010136b84423030122010133c601801d0b0400,484) else (0x33a16a060e060502018060100e01053c070130b71b01fd542c5d0310180902018060100e010906020180600d120404018060100f04040180601e0305018070020601e0100e01050438070136e60a290f061b060136e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a19071712080160673701111027070460673701111f18070435ad4737120d23060501c7081107170111070101c0201e01050c060101c0201e010905022f864503c7041a010306080201c03e020501e01e01050408060101c00f14100c050230b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e030120083803012f8502b3018040202b060133b1040c04080601290f0a5a0b024001021001020420020102a432a3020208180201318a6120105e0913070110300202201010030132880a02065d0c06070240010320010304020e0301400802020206080301043c020220200202201c020230010310100202300103100c04030101c020100c0305014001032001031002020d0400,402)) else (if page<13 then (0x34c4500a26262a060131907f20211f200a0720090101c0300f03021c060130e901d501b70709290609080301e331c2018d482f1030194e021806020708191001019e2f85038a10018905023381107613040201c0300f0303020a02290a0906023381100183030401c03f020501f00f030204180601328f200183030230a20390030710041559060a0e0b0131e1010431c320200185040231f9200183030301c0201f03020c06012eef02ea40090180050232810e7b030202a52dfe03a22071050230a302f32f090c0e6e070201c0201f0306050201c0201f05040301c03f020501e01f02051a061903020408070131802017097106021008000180010160200202700103101002027e01031e01030e024003010180010320010310043c0301018001032001031001030208020204043803014001021001020220020108180201103002022020020208180202201010030140010320010302040c0301200802020404080301202002022d31fd019f411e0109670803201e02021010020230010332ac01c03f0a07110603100103020e020f0400,403) else (if page<14 then (0x28a60601f26120602348d01033392027b0303400103100103019d3397020408783e0908050233d701e52d07070502020602020404020233f8482a0186040433f801ee0307040318070136f018110e010915070132ef010331d9023b400402103002022f85048a020330b801c03f0355050320200202200103101010030133c42807122603020517090230b61801a83f0a0806090f090132e002cd02027a07180939090232dc7d32180f0a06030180403f0a071106020180403f1210050240010320020e030103db2f8502af5b045c44070201c00f3003061b06020180403f090b100602348f69671d0705024001032004020232ce020189371e07061101020c0b012f8602ac7d043c1236070201e00718032d050232ac0180403f0502210702018d33170a1e05022f8504aa02034001032008020232d401853b39040335e6030704030a0603020602020e571b172a1a06030401030201914d030a12020408090101bd12111e0109050701018d33201807050307017032d63737091f0111080031e601022f31b702018004012f851a02c739081f7a07012ed2181b516a018f202011280a022f8501bb01af141d100603318a1c03110c03090418780a012eea1b01bb0196193128017709012eea0198340a01960c0d110303100a2927140f0201e0100f03023c060135c931170e031806041e090201e01f020501f00f03020438100700,515) else (0x35ab473707071a1a07170106050c01318a0180370a1f180a070201be1d021c010207070201c0201803040707080210170a17070302140c001301000391010603860d11020b050203a6010503a30105039e0105039b0105039701050393010518040242201804024209010612060103020c3608010b040c0411330601039803041f0405039807051a02041d0702067e7b06110703041c0403250c01011a020b1a1b0d070133af01fc024232113b0201030105090901020b110132d4516e0304038c071801400502039318011030050233ae21060c0264180e231e07120c0034843b040201ca0501018001011b02d10189200402101040030120010310023e03012001031004020202023c03015b01f730f00180600102250f09021b03d12903032001031008020202060202040438030132f91b3708213037070101ff060a20040232c51b02ce7c10201030080133c401032e338006127705023392023b400402202002023392026b0303339867020333b54a02033010020233b2126e030332914f37030334ab0104019d339007092005014330b70180403f0a071f080140010310021e03011b01db767a0f05043b080240010310041c03012f8502b36120105e060230861b02d80182301818110800,463)))) else (if page<17 then (if page<16 then (0x6001010801020440020128010124010135ad7e0711312206011e010110010103e01637090401380802010402060301308601e01c157205023c0102380802020404020140020203014201b607122907210115090001872d0187019e2d5b2fce01af490722730c0103871c09030436e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007011206050711032d0701018830b0018037090f080908023585064d2d3c0424070136e437020432fc7d0334040407061b1c0414060203953802020212060201872d34e248030203300f090336e3010603a5010603a00106039c0106039901060395010603903802050703021c040607050307121c04060e090236960a3e050c270a0e0803070801101d0a09070302eb308503f30c2711070510090132ac245c5f081a070107100a024c3303020202020608040c3303020406020c040c0a012ed802b201803f102a0602318a018708022f21180b0801038c0441060e07060236fc1d03091203060233af01fc020a14247e031b0102090c0136e339031409070601601f0302041724070301c01b21030401c0201c03030606012d31c2018d6001980708074a090301e32d34c70711480603019f222017070502402817050518060301c02117010605140700,480) else (0x4040020278010338082003010180010340010308041c030104c0010201c03807019004020180010340010308100202040c1003012f8501eb01e01f0908032d090901200103081808030130a102d82a281009600c05090140010320010302040403012d31aa02d423180601500803201e02023808020201c03e01050c0187060338010318010302060217040036e1010603a20106039f0106039a01060397010603920106038f1806011130060136a136072101190707020180350b35040621070135901b7e070708120705019907120f1a0706034001883601051c1e060418600b05018040380601051c070132f11b03d21230070713080132b6018078030312060201804137030401a907030e2a0706030180403806040401c03b0301110502018040380704040180403e0305018078020601c0380601050c10070101a320020532e102c901881e040501c1021d1e040361241d02011b060336fc010801be0108241d02010912060331b201803d12110f0f0109090101c0201e010504060134c612640a230e10070260019807120f38060332d42501b22107050201c020180304031607000180010131b81a1603071007080a72150b00,439)) else (if page<18 then (0x83802022f85048a02032eef03bb4f0303202002022018080301348859104e2120060231b85a020c101533170804318a018d330f080a17070202be2e32cb437a160707016001980703152a060332d4254a680a180602018040350a0513060232d401851a18380a0602081801c0030340010320020603010a08781f23050201b334c41f201b261f071c050a012f34b4320520041b070240010320040202358f022e200a170603029034b432230303060909030a0201c021180204050101bd120e0a1701050119090030a201a21001c0012e01910701338801b71811180301850701328a010231e101022d31df02022eef02f04303022eef03902303022eac03ad0204018005012ed702f4407f04012f8501b301c01709220579080133a5200e127105012ed701b3019f22371806022f8501b301c01709220e700801308a01c020180316060231b0180202021c18030c0a6f0b0101e0180703023c060101e0180711040201e01f020501f80703020c3006012ffa1001c0171803100f4609022eea01ce7c442030012c1a290a012f85028b43250b370c02083f030608180e0130a303a3170861050203903807030e1006013288010431db047c030201c0201f0302040601329f035d20040231d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f0600201200102080102024002011030020104a82802012d32cf01f80711102021170900,524) else (if page<19 then (0x1c007160a170105070102831e1e031b0306025b33a920021c641f1f07170102031a0e00018001012f2f2d33e10264070807510a012d32cf01f80711014e070101fb0411074805012e2d33e701870402028e2f32f5306f050230f501ff061337232d070234f901032d34ce020334817a2003022d34e602033481019202032f34b43203031808020235b2050199030334c6126e03035d33e7671f040335bf01045b34e80204358f3207030334b113370346060140080120010308023e030101ff030e13040220010308043c03010233cf019e0105050233cf060e0401860103023b090101f8010612040301f807030f1e0502359901032d34ee02032f34b43a03032001030801035b34ef02045b34ed020434c206018001100502020e0202040c30030134b80a087804030a0851271f28060132f9033047201b25070132ac01b0103f03020221080133ae06126f040203b2524103024001020820020134b3770e19194107110e230a022d01b733c60f0c02234820180302050d02021e020134a21709200180101807013298710b052057060201c31c20030e1706015001a807120f0f20070201872d31bc03a6483818070210010201952c28120410060133ac019f020232ef01032f8503ea4008190500,464) else (0x20010201fe010908130502040102024002010180601f06030835070110300201338f6007050c0c0402060c290b0101f731b724015b25060101fc0309191f21060140010201fc03091821050240010331f81a2503050a2c20080204010202200201081802014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02040301018040201c030501403e020220200202600103201e02023285432d020f05023c01031c0402027c01033c01031c020203012d01ca31dc610403018040201e0402018931bc206f1005025a31cb040d610e040c08024331dc020431df407d03030180403c0303018060020401c0201c02011b060004b1010101c0201c03040201c0201e030301c03c020401e01c02010181050136dd0106039e0106039b010603920106038f0106038b1c02011130060136dd0106039f0106039a01060396010603920106038f0106038b3c02052f35830672031c061d020109180c012cd6067a06040101bd0a160a1701051a0800,373)))))) else (if page<30 then (if page<25 then (if page<22 then (if page<21 then (0x36d703221d031e060135bb0704282a1a3b070802018633ac28083820011a080135af135658040335ab040b03073011132e04260a140d0101c01f20030608060206050c07200a0713080110100201202004030133b301f807030e0829371f033e0b022f02a5328a05161c2918080201b501b633d4053209200117090234885828086c0403070104ac010201c03f146804026003031903061a031c0902038d02420418050236d7251d0e040301c03f02061f060197200306081108024001032002021d04003286010231dd01022d31db0180030131a21827031503060105040203750d0130861001a12f1c060604740901308601e01c06010d060231a24206081006060870090131a23f0306081001050402040a6a0d0101e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060101f731b70180240401319c1b0180061e050131b60401830303039d0106039801060394010603900106038d010603883c03030e10060131b7186806120c06011a0109090c050601328f01044331b62001830402309001c0013e0908100182080231f920087b040231d2021c220205170d75090231d9401003033299080873040231d03f0505071a060a6809022eac03e0020302f0704d03023e02b13c021f023e030914021c0c0003af0102202002023c01031c0402023e01031e0103020201801b0400,511) else (0x2d31ab727e0f090731012f01090f290e0234e8437e0a080d060332e102c901880e0a231f070135f7661f1a0605020204020235b2024037031c23031c090101ff0608221805024001030208020234e8437e0f040635ab027c040b0a0623080335ad01840c171907060201ff0216062604060236d70102162b01030118090101091b1d020109130801018934a4021c4d2e2a0a12090101c31c200a0711060140010302100202080810030131d902cc146a07211a150a0901202002030101895b33c97e07211c0104170a02019d3191018040480810011f090032b20102328701021732850180030130b201c01d0a1706047808012fb3029f1e2207170d750801338201be054a73050130b201bd0624210870070130b201bd0624170613070230b201c3242604032f861902b1490710040b080330b201c31d28050a06022f8601a101f20710040b09080330c001cf111f0504016908012f02bb432eac02eb018006022f02bb2eef02eb255b42070101e01e01050438060101e01f020501fe0105040830060102e9019e2ee903bf070e322320090101c03e01050418060101c03e01050c050201c03f020501fe01050408101e07000180010133af01fc0d375b05032d33ad01fc0c0344060433af01fc0c0f384c06031c0440030120010304023e03015b34e6040739050134af01ff12160402200103040838030120010304100202020e0202080830030140010204201d0300,529)) else (if page<23 then (0x31aa0e4e0405181a05031d0a0235ec10102638051c070131b2018d020826061d03080232b301f00f062a111d0211033f0b0435f760031c060b12070401b55b33e7600324100b02011b0b0132ac01c708300302021a080132ac018047083505032f02a532860405161c2508030180403f030204180701018040013e04040180411e200505060202bf338b21101109050917350a0433b301ff2121361030050401170b011c01806309031005041c09031c0180630c100903190b090235f7630c10061d02010a0902019d2f3286040503173b0706110b0130e701a52024291320401f09080f110d020180403f030401c7041c18030e060235aa01072d34e93f081801a0060430a1028b01c03f0404018040033c0905032d34e93f08380180060535b03b450a30050534b07d0207359815019b030601c31c20030605030180403f05040401807f020601c03f0302040503028a6060450308060232ac0180403f0a050335aa08380180040501c10e30050404100452130e340205080332e15201ff050c313942040107100c010180403f0504090f0701019d319101804044040c0c080130851c02d85b5718060201c10e3005050e060235ad7c071226030707070902028b01c03f030f0609070132ac0180403f0908090708011801b70a062003150306200a0001800101328108087204012ebc0391081d0b0507080306690b011e0240030120010302043c030101f8318a5030053b390701200103020838030120010302100202040c0202080830030135ad01930a20220501318a02880206010f5507033e0220030132e102cc01850e2d1f1f0700,595) else (if page<24 then (0x2cd3e0503300a0e070234a908067211050501c00130070705060101c030080703022407000180010101f83197053d027b060131e40718050c2d06022f8501b301d70a1a16264008010180010320023e0301018001032001032f8501cd01ff140a04060202023c030101800103200802020206020204043803010180010320100202020e0202040c0202080830030132860104329c0204570402404002022f8503ea02032eef03b337030332880c2f03033280180817080a26070320202003010180010340021e0301018001034004020202021c03010180010340081803010180010340100202020e0202040c0202080810030130b858681709270a2620110f210c0002860180600f10063b070101b5328d01800f401107203909015b32e75f210f52022508022d31ab0190600f0306083030031c090d0232e8750b3010030c0a071f03060c025f30700504030180601f030204380701018732f304180a08027c08020180601f03020c060203db30b201a01e221e060c0e1f090b030180601f030605030180601f05040401807f020601e01f030204083007010180601f060b01022d08012d32e90180601f030e07032d01f92fd6026a740c061633111f0c05070f020180601f0a080606020180601f0c080429070135901d019b030204080f21200a00,484) else (0x180010340010308040c0301041ad00202041acf0202400102100102300802020208020143329235018d04023b1a9602043d1a95043c040230100202300e02023808020238010308060202019d329b7c0e0302270700432ce70180030136e1050a180623060136e1010603a20106039e0106039b010603970106038f0806012120060133c4070e54081106010180403803055b339301c11b011b0601050c0a012f048530a03835542f070401c0032d0807032607000180010150010135af7c1546040108010204400201202002011801011401010e0101400102380102040802013c0102380802020404020140020225040037040c04080703020c640a0136de0d07030403941503180425060101892d32d901f0080741010a0c0b220c0235ba044045040434e04d0190030536e3010603a4010603a00106039d0106039901060395010603900804032120060136d703110403101918080136fe041904060e0601028f2d328b01e0100f030617350c03090d01338d03ca0711132c05240800,383)))) else (if page<27 then (if page<26 then (0x33b40c02040180050133bb010332cf40020332ff1020030231ac01c03f03021c0f690801339001c00f210f0366070133c61d63030131c401c335030431ab01cf2911040532ec030c0c092004080a1e600b0131c401b70c240a30060231c401f1070c1c050330d002c42107170504339421070c04071107033288380401050203190c015f0b0132ff1046030233c60103339801030390133d03021d2043030102d3329010043d050302d33290102021093f070101f0080703040602060103023c07015a33a026182f1029070101f0080721040201f00f020501f80703021c20060132ec3f05050710010302134c130c0133ab070977040233c6160c4c040234c43822262612060132cf3010018304022e319601c01f19290603339701046f32aa20590605014531fa0204328d01052f31e030100185050232d201042f32a5047c04022f3290102065050230d601f0080406021c5c08023291186814040232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f0302042807000180010103f05002013c1a9802023c1a970202100102080102024002012020020140400202780103380810030104b40c270300,450) else (0x32ee1007295709060333ef070f020705035b32d101f80712060731080134af0206066407070206120a0234b96a070708040e2f080135e3010302be32f4020431d9018f020334a8080187030310010308200202021e0202041c020236d30c2003012d33a901f807051c1718080130cb01f00f050418161108014001020810020133cb04080664061018200f0a012d33a901f80721050301f807120f21050201f80106210f12060234a5146a07070c25070334a5146a0721050434b96a07070812170a0802020e020101803d122907050907015b32b101f015018205030838020233fd010333eb4002033010020234a7112a291f38060a080233fb010432ca37020334ab0104019d3390020433de4f07090402300808030104b52ebb03cb04056306025b31bc020d0230e001ef083018380671130520110d0201852f34bd022d370742080336d70106038d01065001a8071230050336a03707142e05035001af1206200a070708014330e570503807051b1424120b0201af14240a0805024001031002060301400103100404290400018731fa100189040133c4010232d40102019d01032d32a90202329301023383010331e643020201b430a302f5022c05027132a302040180280600,457)) else (if page<28 then (0x4200202081820030101891ac60202018b1ac50202400102300102041002010e010132c9018002022f976e01b60a460a660a0909012c1ad802052c1ad70e023e05023c0102301002022c1ad802052c1ad73e020e05020c0402015b01b531c43801800a2e080a0224030f3e0e0201f0030c031f0619030801022d02002fb30390018f030133ab040f0182040132d001022d32a5020245328f01800301030c0c0920020a0222025e0b0101f00c030938050101f00c0321040201f00f020401fc030918200501019d32900401830e050134ab0104019d339002080b050133842b0d07165d0a07013592051a40050501349001020187338d02027131e601bd03027131e030100183050201cb2ed803ad700402338f081863040232b05d0202318001c03f0505170f5112090234b20103019d339702033381010332910180060c04023285018008022c0500018001015b34b37703032f34bd026b10050234dd018202032f34bd027304030808020233d70671030401b63383224f0f050333fe070140040110010308023e03010233d70a027a01033d080110010308043c030101b432bb0718040301b432c208100731290700,432) else (if page<29 then (0x1f00f03021c05020192020b0109050301f00f020501f106080306050301f00f05030401ff0302041820060101f00f06221905011b01db762b4f0f030621170a0101811e213f040201ff060a030401ff05040718081107012f86028a019f08191f29070230e201a404183f0504018041023c0404048931e1045c20030607021c028a01c12e1305040180403f03020408070132e15201ff212136103a08022d33ab0801f10608210f0a07300b00018001010e024003013c0101100103020838030110010302200202081820030101f00c03211d05013001023e021003010c010140010302080803013e0102301002020e022f03003390010232d301024332d102024332cf0180030132bf0e28200a18060232d83107070907050d59090101f00e010938050101f00e0121040201f00f020401fe01091820050134ab040f0301338a010432c901044532c7087804023397022051040201c03e010504082e070033d401010180010132b05e02012e33d301840602066a030308450b0131ba021e7404020c044003013e010132c2140202100103040838030101f0030c0306182307011020202d0400,423) else (0x3d6010303d3010303cf010303cb040333040003ad041d03040236d703041e0405038c030919040536da1e04030536d822021d0201090701452d99067a060501595b33c64048090f081d010405320d000180010133be02047704012fa002ba3505050e096f080133b51a40030110023e03011004020202023c0301100802020206020204043803015b01b530a402c91b0203270c023320280d0102d231da0c290505174827090110200202021e0202041c0202081820030101ea01807f0603081f07012fa002ba0c29030205170e510a02404002023392023b030333983702031030020231f201d429020c0c24070234ac0c2905051748070335aa1030030534a2172948211710070101800103400103018701e332bb0e161a020e080134b96b06030507012b0d0901018001034004020202020c03012f33a70196026502030902330a0201b532ee020406020c64080631050b0d01012e2d2d34a02020501917060a0c0135b208061032301e20080233c467020301f831ce184f040333fb0104019d32e0020433c637300709050101800103400808030134a2170920483806032d34a0170920070c02340e290a0c0202eb33cb08065507063108003299170d6304012d2e31d902d10e340e2851090101f00f0302043806015b01872f31f5080187043c29071206310d015b33b301866a0708060433b301866a0906031e20300900,513))))) else (if page<35 then (if page<32 then (if page<31 then (0x19d32970401800401019d329b077904017132c30408780501338a010433b404080276050101b430bd02ca3b030271070101c0380601050c70070132f91b1e0a071063070101c0380601051c060231b601c3390212050301c0380711040301c03e020601f80601050c050302bb0e31030601c80f2c0707070310080231b601f51209040431b601f5150305318a01f8100206010f60080131b601c03828015f060130cf02df2b030231b601cf290625050201cf290724040233842b141604022a07070703021107020f331707065d060101b12a070e03100e52080101c0380601052b060201c03b03011c14060201a33f070710050302b803152a040501cb38071704041e21070704053f070304090712070201b7182906012106037a01c0043b0a080f0f080201c038072808050201c038072e0205022e213e0801b6030702151906040401090107080805090151170102a72d31d0154b0d1b42080171329b4b35040101f8060121040201f807020401fe011110200501010d1806130505070a1004520c02070f02270302050707220a030a3503020505121908030a350307170b0e470a0901712fb203957c040201b430a302f520601c04360800018001014201014001010a010101a50102400102040802010601014040020201c1370721210502780103380802020404020103df010303da0403330400,504) else (0x5b32cf01f807110e02210801080103022002021010020201ff050c070a050201f8030421040301f807111001200601368036110b1f05015b32cf01f80708171107022d33a901f803052f33a9019202640721070301ff050d0f0f12060135ad01850e2a04022d33a50601f90608131d080234a20f0e23482106032d33a901ff0819050334a20f31480f12060334a217294804052d33a901f80711050433d801857a0809050434b96a070f040501990707080210060334a5146a07130e060301e332cf018078180e0217080234ad01807e1514050335ad01930a0a1605023485018006731e0c14070234b96a070f120f060301ff081a0e080a060103db31d0060c0d410d540802400103083802022d31d902c9177404082b08023e0208030134e8437e06040501fe0105090a29060201fe010e0a0920060235aa2020500a0c1d07080135aa103048040536d802041e040434a00f0107294917061d02050b0101ff020c0a2c050204010235901b027c0e050534b96b020b0135060301b55b34c80216062507032e35ab027c040635aa404107040536d701061e1f05035934d202116b0708161a030201040d01400102080102780602030101b533a9771030050434a20f01072969060334a2100729571220070201805f100c04035c33c6170a1f51171d010301370c0004b1010133b601023388010232cb01024332c902024332c70180360400,517)) else (if page<33 then (0x33ab018e6a070a07060302b11801880f0210060201f807050d040332fa01f807080a050301d201ff050c010f060234b96a070807040e070201ff030e030d05025b32cf7a027c07110e080334c90711010d0220070101f807050c111f060101f807030e131d060101990707080120060201f807140418050201f807140d0f11060134a20f0e03206917070201a00f02070a16090701039a02060105080404080414080c0134b96b0608070c0604010605060709061a06090133cb040e094e130606021125040c0134a00f0809204f0218170603380c0003af01023808020206020180030140010308047c030102a3140d21070772070140010308100202040c700301029c07050c310707056d090140010308010302200202041c02021010600301048731ef400e5c0501210707090708030255090102a62020210806015008010711101705050710010d0c4f0c012e2d34a22020410742080101b72d33e810560503060240030135ad027c071131060108010302103003012d34b96b060807042f08012d01b431f70187086919062a090134a20f01304227060235aa01062d34b1771030050435aa202048040335ad01062d34b17a027c050433af01847802040e303c07090301f902042104022d35a402052f34bd0265060819070234b3066a030531f302b0020c0e0a1e0203370a0533a73d0b070f05033484018e0140161a050a12090201f801061110050201f80711010f21370700,535) else (if page<34 then (0x32ff102003022eef02ea40105605017132c650030131b001d9070907030c0a4c09017c0402027e010302024003013001012f02bb2eef02eb018025060104010302202003013c01023e0204030101fe0102071820060201fe011110031d030701040202012f33ff018406720311111f090231d91d355c02019a0708060307091903040810030c0a0703290c0c190201b331ab72027c0f103131021c0b045b32c90201fd0207152308035b30fd02c9170971171b02013b0b00338901022d338702022d338501800301019d329002080b1161070101807c020141050101807c03030301807e020401fc020121040201807f06081320060135af027a0212060a0219070a013383010431e62b0180030233ac01043381067a060401019d329b096c02053a07000180010171329b0e2f4005013c010135aa08385632050108100202020e30030108200202021e20030140400202380802010180020603010439020034be1c11080710061307073a0b0135af7c07030e050201f80703020c30060132fe20044d07142d07015b32d101f807050c070722090130d002b118394f21060201f80703021c050201f807061b040230fd02b11809060188060330fd02b1180f72070f07032f35a30703050706035b30fd02b1180191050434a50406020604660e0206120b0201f80705030401ff03020c040301ff060b1020380600,507) else (0x338b010510060920220c0602048732af080654050102043c030103f001020404380301040c02020808300301048732af0e2111220601028d173085028b33210601041c020208180202101020030130a103a20266040240400202023e023f0400592dd90180030101fe0105040830060134ad019d02401f15060201fe01090b2d050101fe01050418050201fe01050c040301fe0109030401ff05040810050201fe0114030335ad01880b0d2005010601f8010612050406080a09061a060101fe0111150219060101fe01020f130c11070135af7d0c120818033e080031ae01c03e010182050101800101308601c736144e05015a3291041040050104023e0301380101020e3003015b31d902c91771030c2d080132df02ce0183030e2b06011010200301404002023c040201018001034002023d04002f33ff0184067203030e080201fc0303060830060101fc0303090c2906015b5b2d31ab01f0010e09031520300718250f0101fc03030618050201fc0309030401ff03060810050201fc030c0c0920060101fc01020918011f070135af01910f0719050101ff0408030401ff090310040301fc0318041411060136d701020702191d023c090034830101432eac049003010180010132cf301076040132ff10086e3b0500,473)))) else (if page<38 then (if page<36 then (0x1b533a97c018304045c32fc0185730705042d33a901f9030533d801857406040435ab027e05040401fb0411030301f807050c04032f33ab01f8070a071007020199070f02020e060234a7126a07070e0c17080101ff05030911050234ad01800184010b100716080101ff03150c14050103880c11030d13060135af018912140c050101ff140418040201f708061b0708410700048a0101338301022d338102022f32ff0202019d3291020231fb0180020131b7057b030101c03f020601df200302040870070131fb146c0301030306082b0306070301c03f030204050301fd0f0729050202180802030306082b030717080201c03f030e040302a4070f1019070a0703030603052b05052d3001c00f05042709080401c03f05030501ff030204040402a4161019070208070306051c170a071007020301050a0e1b07070401fd16290502110960080133cb080202030306082b031e07080202a4161019070a150259090130f301f9261907050501991629050202180f080230fe01c03f1c080c51070132ec30140c0718034e08015d01c0112e090810164a090131ad01d00a0e030618070232ec490e1011050231d20201be02201f070a48090130a202d308030619030b0a470a0101ff030204083006013291552b0301180504080f050c1040090201ff03020418050201ff03020c040301ff0306030401ff05040810204007000180010132e15201f807141c12780801019d31d8112b060e16070204872eea03c50e543f0600,552) else (if page<37 then (0x100802027c01031c01030c0408030101800206030110100202100c020218010308080202180103080103040404030101d127020301e0100804030501200103100103080202450400070708120f1907051d430a01018060100c030306070101d70a0f09040301d7091001080605070101e01008070302440700038a0180020140027e03014004020202027c030140080202020678030140100202020e0202040c0202080870030140200202021e0202041c0202081802021010600301140d021518101207020e01cf22050405050401460a012d018834a5047740060135b2185f04040202023c0301020602020404380301020e0202040c0202080802025b2d33e0450183030507022d33ab02062d33a901ff03020330070135af7c070e040235af7c0c092a050101ff03050c24050135ab027b200402021e0202041c020208180202101020030135af7c0d1704020389030b0602040a070201fc0311030401ff040d07091b060101ff0c0c0a1a050134a70c066a072117410800,378) else (0x20010308040c030130891b5101f94050200702081802021b03d119030310100202100103080808030120010310020603012001031004020202020449040033d2010233a701022f33a50180030133a106122a6f050133a1063c1e51050132f91b213f040232f91b322e04020e22351b30050101f0080703040602060103021c070101e0180703020c060131fe01e0030d50012610090901018a308d02d0072a10050a0306013b0c0233fc054039040301e0100f0302044807000180010110010208010202200201200102080102021002016020020270010310100202100802027e0208030101800103200103100404030110100202100e020218010308080202180103080103020602030101e010080601470600018060100e010504460800018001012d31f102bc0324293b24080134b9063107440502100102080102042002012001020801020410020160200202700103101008450400,344))) else (if page<39 then (0x2d31cf01e0100c06060301e0100c03030678070101e00b060b0309294f08012d31cf01db150c061d1c080231fa0201de100216270c0802121b033004084507012d31cf4001a01c0606181c440a0101e0100c03033e060231fa0201de10021606030201de10020d050401e0100c0309050301e0100f030501e01c020601f00c03030638060201e7090c03041c21070202af0c0a0c03091f1940090101e0100f09393f06010f0c031d100f05053b0901181b03d12e040101f00c03091805011802ec019a14040101e01c0303060806012d33ba100183040233fa010433cd027e024c050001800101181b02d1018d22050120010120010204010202100201602004030101f00c03030160200202700103101002020c0202030101f00e020201fc02014b0400018001012d35a81003022f34bd0273040308080202038c07080120050110010308021e030110010308041c030101f708060a040201f807030f06180601308a01d92c1a2005021010020231d101fb0735095706032f34b4320303180802022eea01ce7c73222c02070233d413018603035b34d002045b34ce1f03035b34e60204348e070110040120010308020e03013680361c0d490500,443) else (if page<40 then (0x20e024f040004b1010133f8010233cf01022d33cd0180030101e0100e01050478070101e0100e01053c060231a902af100414050331f801e0100e0a050301e0100e0109050301ed060b010207060301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22090201ed0a080504350340080102b5010a01b20d0f17180703020d090201f00e0105410239070101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e030120010310010304087803010909101a22025007012001031001030440020208384003012e52020201ad4f032e04010c0420030110010304081803016001031010020233af01fc0f0c295b06031c0410030120010304020e030120010304080803012d31cd01e010143c1d200802600103041c020210100202700103100103040c04030101806304180a0806022001031002024d0400181b02d101ae040133fa010233d101022d33cf0180030102c50f080403057c4c0800,378) else (0x2f319702b10d0102070702070f43300d0201e134e40f0302329401e01f0908032d013f0a0a0235c601035b34ef02035b34ed020302e015027a0403358f3902035d33e70180030434c44d330604025407000180010130b71b02d12e5b050230b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133f83e2f0302602002021b02d1018903035b31dd01e0100f0a16070310101003010180010320020e0301181b03d11d0402018001032004020202020c030101800103200802020206020204040851040001f00f03020418060130f0018048180718030e08010180601f0302040850080003af0102101002021e01030e020180030120010310047c0301200103100103020878030120010310010302404003010e022003011001030208180301600103101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100e024f0400,351))))))) else (if page<61 then (if page<51 then (if page<46 then (if page<43 then (if page<42 then (0x2d2ec5018003012f8602b277103905012e2360030201f807030e040233d701800806571f020802100a012f2ec1047c045806000180010106022003011c01d201f906051d06011c0101080103021010030101f8071101060a06011801021e020803010401011e0102180802020602570300349c01022d33f302022d33f10180030135cd69020235c838020335e818361c040101e333cf01800e14050101f806011110050132f37c150a0b050135b20e573207010356080001800101080102042002011e01011010020135aa0838560a0c06011801021c04080301060101018219d60209018219d52002085806021e09021c010233c801890d120402180802020404020102550200349e01022d33f502022d33f3018003012d33e8086124050104030b0103120601039c0105039801050394010503910105038d010503880403111005015b34c81e020b0501359c01022d34f102023499018502022f33ce180801830502349e01045b33f302042f33f1027e02540600,373) else (0x4080202020618030104100202020e02020808100301602002022d01f9308601e01c0c06052d31ff01e01c0309031408032d01f931e105230305090b0903041c0403011c03eb0202018001032002025d040032e102c9087f061806011257130d17050135af7c06030301fc03030e10050135af7c150f5c05002d34ee02012f8503f00201018001012eef039060030130a302da40084e05012f33ce20403e05017c04020202022003011801011c01021e020403011e01021c04020202025b0300022d5a34c704022d349d02022d349b02022d34990180030135ee5639030101d001fc020401807c02012105012f35831e621e0501022d358918740c06012d43328f0629110709070f0307070f090710012f349502042f3493067a065a06000180010108021e03010804020202021c030108100202020e0202040c1003016020020234817a02032f34b40204308a01e0180d1a05030818080301018001032002060301018001032004020202020403015b33e7671f04025b34ce020433f6180701590500,387)) else (if page<44 then (0x30a402d11e1b050408101f100a02020e0202040c02020808100301048931e1043d0403028e33ac04402d150a6108001c03ea020134c001022d349702022d349502025b33e902025b33e70202338f010234af01035d33d4130180040101e01f030204087007015b33ed011069050101e01f03020438060201e01f020603010d0b03020c070301e01f0306040401e01f05030501ff030204083006020705050806052407021404060b07082140080102ad0c130903080c243d090101e01f06030835060246019a1f07020902131a050a0201e01f03060833060301e00f1009010832023b09015d33e74d33040101e01f0903082d0f31080101ff03063803020a02022d0a0107030908042918070205050731061128070101a001901f090f19100f08035001901f090f1913020a0a270b0134c20103135a26030130fc02d30e0a6818060134c201035d33e76d030234f00667030234c45a1313040132eb0e3249040301ff0302040810060134c45a1b0b040135a90f0829490602060a090106045a1c040435c00a6e080402046008000180010102041c0301040418030102100202040c02020808100301602002022d01cb31f80f0b1e07030f090401cd30b201e01e0a050a080803021e025f040001fe01050408105e07000180010159328101a30455030c1420090104021e5d0400,494) else (if page<45 then (0x80102041002010e0101048931c5080854080c07012d31ab01f00f0a0631331009020801020c040803010601015b32b301f0153b371007026f19e802077119e7086806020e07020c010208080202040402010265020034e8010234c101022d34bf02022d34bd018003012d34b640310a0e060103860d01020b0501339e427d06040135e601022d35bd02022d35bb020234dd018d02023384018502022f34bd02042f34bb027e04022f34b0084043050231d901801203023485010334b90140310e050303a6010403a20104039f0104039b0104039701040393010434b9780204080402720804026408000386010202ea0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c02020808700301023e0202043c020208380202103040030120031f0204063207012a01b607090f05061f090f260b012d2d338401ff1230241220090102021c030135ab027b08040202060202040418610400,363) else (0x5935b702012d34e702022d34e502022d34e30180030134b10107018934af0801400504018932a901f80a0408122f3106080b01358a010434e101042f34df02042f34dd02042d358b02067a05025d34b701202039060234a908067204035d31f102be0801403108080234b108012057050334b10801710602066a08000180010108020e03010804020202020c03012d35aa02032d35a802032f34bd026b04030808080301100206030110040202020204030133d70b521a0f0502038c070107016906006f2ee50202592ee3018068040035be0101018735ba020101b733d4018c03010180010106021003010c01015b33d90180030234a9080672080906010801020e020803010401010e01020808020206026703005935bb02012d01b634e103015e01f632eb030101e333d4018d030134e601022d34bf02022d34bd02022d34bb018003015b34b207012063060134ab0e6f060f05012d32ab01ff101117500407090133e25229030203ac31d90e720e05022f35aa020434b971040b046606000180010132aa2001c01c030a130318090133da01fc06021c204710650900,414)))) else (if page<48 then (if page<47 then (0x3dd2ed80391460401358f01025d34b42003010801010401010273020001e134d50201358d01022d358b02022d35890180030102983f0402142404081e09012f3583018003023585067a03022d34ba4031040232cd02b00e0a0707041e261a0a02338101fc0608064f210406720a000180010102020c030132ad181b02ff4b080602020602020404020235b07a0602087106002d34e102022d34df02025b34b302025b34b1020201e333d70180030134b3057b030134b3067a03015b34b901403905013282019101a60931100e010b160a0101e331aa2501f80a04081260090232eb0e12204908060101b532a501fc0c0f0920400a090201b732eb404906027007000180010102040c0301040408030101e32d33ba02402e0602020e026f04000180010104020e030104080202020608030101e32d31ff01bb41030a220802040c0403011002026d04003481010133d30101019d32e6020132d001012f34b0018803010180010133d010205e04017132a30241040132ff10083e040133e3010232c620020104b431f0020233dc0c1b0301100101080101040101026b0200,414) else (0x35d8010435ab027e027c05000384010202ec010202cf01020202018003010240400301018119d60205018319d504027c0406017c01030202027b040001fc020121600501181b02ff52040101fc020141040201fc03020401fe01212040050102ff330d103505011b6b01e01f05043813137a0a00018001011c03c902025b328602b333170d1208080102020479040035b00102358701022d3585020234ab0102018934a90180030101e3319702b00a02030732080233b2010632ab01f80d1b20400601338701f80d12482106013585010431d90e57030230f9124315040231d049170d1b050101e3328601e70121180712080234ff0d12291807050d0f780a000180010132c401b11e01c0171810120e090202060277040001ad01bc040803040313130703760c000180010134fe023e030234fe10304c04012f3583067508050104020603012d31f702c331251a0602040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135d9010135ad010134ff010134d6010101e301022d34d4020133fc0101018001012f34b8780301018933e17303012e35a267730400,427)) else (if page<49 then (0x308d02d70208319501cf0a201005050a01b60a20030d050a08031001d010080a0706032e07090b020f05050f08071b08080806080c02319601f00807180207070211190e0703060111080312200601060b06035602eb0e0109100604029f1e170b180601020708060b0205170303010d040101870900359a010103ac318b65030101e0100807040201e0100e030301f008060141050101c0300807040201c0300e030301c038020401f0080601210501038215020101c0201807040201c0201e030301c038020401e01806011105013f050507100109040c09011c110803062d34da1207070906041e190703060e010b080102f9080703020c08070202df100e0109060a070101c020100f040201c0201e030301c030020401e0100e0109050131be0102039f0103039b01030397010303930103038f0103038b0804030101c020100f040201c02018030301c030020401e0100807030501020d23080709020302110201860c000180010135de41170d1201810600308101800180030001807f020035ad01022d35ab01807e04000180010101ff413b027d050035af01022d35ad018003012d33ad01fc0c092f060233af01fc0d261140060133af01fc0d024431060133af01fc0d12251f210701338702a40d261f131f0701338f029c0d262d07030e0c090135ab0d12251c0303140a7c0a00,499) else (if page<50 then (0x101002020801023e01031e01030e0208030101c0200717011106020b029d07050c140e0a04060c02080e0e020e2306070b05021e190713040302b62611070c040308080201af181910040401c02007090f05030c2808030507080703200b020702b63707040507030503070a013801a81b04050330070301c020020501af18191004041c140c0309040f07030c018f20310b05030c08030289083007080505070104010102b30806015e05023e0102221ab60203221ab50203202002021e0102300103101002020e01022d1ac602042f1ac5040c0402380103180103080802020602020101b7010901a70802040c040b07032d2f2d31ff01e010060501c1030b020807060301e0100801064106027501a8070708021007050106120f28050401910e0121160a06042d32fb01c0300405319601e704050807060301f107030421050201c0310e051c05022202af11010f3f06035b32af01b70723170707030703021a040803020c0e021e1a070502d7021e0218050211080201e11707050c050201e019060533050330a201b101dc1d040401af121f03052f8501bb019f2404062f8501bb01c0031d05052eea1b516a018f1030110805018d0401a229040d100f0803141104080703090c080302ca4603071001030b090101870b00,475) else (0x1b001c33c03044902b304022d0e060301b001c03f0509050301f9070f02101a070707130a02029e152c070e040f070218070804111f06030804240804030f07010185019f07183a0504019f2237030407111335040407050a21040501b201bf1029040401c02018030401e10e090705050202a937040c0c0703020d09010c010131c401b60a1f120707170b090101e010090604031b01830401ca22040807040401ec0405030338070202aa0e3a080403029e18290e011e060232c503020c1005042d01e332be071f022f07032fd81b4f01fd020903090c20130b0301c0013703042eea1b01bb0196193107070301f10a0418040202ac03300f09150602380197110718050502bc010838019f091004063801a807090f05053801ab0d0b04191007030f05230305190f20030433ab04060e0404190f02060d0b041907090f070201c31a0a18040301c0200709010e0602028809100f19130603019f1034100403019f241d0305043401ac0c04040719100904018d01a63003070907030c09022d02e303180404038907030e0901030b08020c0804030c0a1507030a01b60d040f0a10050a0902510291100f30050301af121f17040302d9082010040402e120070907050302ca3f05020307100106090301d70a1a04040302ca46030711030307031a1f050108050202e02902030517030403050a0b0138010201c0380601052306022020020218010230100801870400,529))))) else (if page<56 then (if page<53 then (if page<52 then (0x1cf10190601052b070102af050901211728070102bd1008071905032001c01807051406032d32fb01df03052d34ad08071e050501c31c11080705022601ca0f071008071b0509022d32f901b7390b0422070120010201e0100f051d05023010020238010308080202221ab60203221ab502033e01030e0103060220030102ba0503071e2306022d32f901df030508020e0208071907031f0a0101c0300807051d060102ba1509011127060201b001c33203040c12200a180502010c15270e0a060201c0350a050c07060201c00f1107170118070101c020020501c007191e010513070101f107030410050201f10707050b050201c80718013905030185019f071804360603019f243503036001980711102006041c0c110c180503019f30020501b718020501cf1811030501c00f1203041e01a201370717060302c9310e030402fa010602ee010633941702080406380707070404121e0307020509070301b71824050705020609060b1e050401c227200117010607020a07070507040602041724030112060130010220200202100102380103180802023e01031e010306021003010711010f1a07060401b718290601051c0f01870900,441) else (0x3110d280404061b0f1904042d34a10721210707031e090101c030080705050201c0300f030401f0080703021c0601182703020c07050418090101d9080106050913070132d801e00e0b06052b070201e1061206031d1007021b6b1801ce120703021303260b03019801a60a0e020807111807110b01321404030a04100701050304030e0504029c0312131c041f070301a201b20e310e030d070301c0010507061b38040418070804290504029c3f030e1007060301d72404030302e9600301030e060138060107070310010d090101c020180705050201c0201f030401e0180703020c06010201de020e0f053107020d0f0d04080716070201f807060b04010198019f05020a0e112907070a0b0101b1040c040b03350702019101ac142803050f070231d527074d40018f21090f0702130c0a0e030283111e0f0109050702300b040903030603090901019f1031030501c00106020b01091820060501c31d100f04030401ab02020829060602ec01070291040c040b050301d6070d130a150a0306090101c020100f04031907100502050305080201c0201f030401c030020501e0100f03042c0b05030c05040c141c030903030204090101a701073011031c0201880900018419d40201018419d3020110100202180103080802021e01032419d202052419d1041c04030e010306024003015501d6010709090f070301e0100807053d060102aa110601210f3001870800,531)) else (if page<54 then (0x2ca0711101a011d010909032d02df041a01030608080202b329030d120207050304018a0b0010100202180103080840030108023e03012001031001030804020202023c030120200202380820030140010308021e03014001030804020202021c03011030020220100202380810030140020e03014004020202020c030108380202202002022001030818020230010310100202300103100808030102b30806011f2018070201c02010080705012001031002060301400103200402020202040189040002b00f05050f080741080102b201060401d10b100f050301cf14100c04030198070812040501e0100807040301e70c08030401e010090204050301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e300701018101d0140d2f0502061b0f031d050231f002d6020807110f070202a501075001a8071110050407140d280403018801b6080231070721080101a708120807031f1f080101c0010507060b380404060b102807031e01880800,391) else (if page<55 then (0x1ae0201e01505020111080101c0201c03040d3807030603030e080101c020020501c11f1c0309050201c0201f030401c03c020501e01c03030608060101c020010f010e05070101c007190718050301c020100f040301e0070907080302018c080033e10101019d32c6020101fc02017004016001014001010105041802011d330801300101240101220101019f1e2a030301bd03271814050101bb05201f1205011001010105041b2418060301e0071701060e060101e01e01090b050101c0201f09090501080101019f1031030401c020020401af1819100f06060104010102018b020002bb0729070927060113029d0e0107021807052d01f00f0901170313080313029d0e01071d040f0a260a0102b329040f04022101fd020903070e200e240a0102ba2902080b0502210c01f0010209030502022c0c040d0202c7010502c2010502bf010502ba010502b7010502b3300c0222050101e130f6028f210807020f080202bb010602ac07300908050201e130be02e81108071f070107062a1907050301cd022e02080205031c090101051923040c020c0105040c0c0102be1e1903040289180705140717070202c91f19070314060202c93008070512060201e92018030407060201e9201807050208070102b329070920070601070c02ab08010526040a04061804018a0e00,494) else (0x2bb010602b6010602b2010602af30020502b80a290e010918070101bd0a160a1811060101c0201e01050c060101c0201e010905022d02bf043a010306070201c0201f030401c03e020501e01e0105040806010183019f0d1e161e010904040a01141d0b05030c03018e0800101002021c01030c0440030120010310023e03012001031001030408020202063803014001021001020420020101c00b10081c05010818020110300202201002023c0410030101c020100f040101bb0c2406040240010320010302b13c060510050304020e0301400802020206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101a11f3c030201c0201c030201c030020301e010020301e7090c030401400103200103100202018d04007e01e0110b0309060201e0100c03030638070102c5010602c0010602bd010602b8010602b5010602b0300c030918060101c007191c0311018c0700,359)))) else (if page<58 then (if page<57 then (0x1fb04030d040232af0103400103200802020206020204010301ae0201db120f0104070202ed060a0303050201c020190602080601328302ec12020705060102b32c011d010c060201cf2d020401ef0d030a040231eb3c10030301ef090706020191060001e0100f03023c060101e0100f0306050201e0100f05040301e01f020501f00f03020438060101c0300f03021c060101c0300f0306050201c0300f05040301c03f020501f00f03020418060102ea32f91b3711050101c0201f03020c060101c0201f09040201c03f020501e01f0302040806011c0103071101020408031c0407110303010306090102bb20190f040302d82008070603019007001e01030e0240030120010310010302043c03012008380301400102100102022002010818020120200202201010030140010320010302040c0301200802020404080301023e020220200202201e020230010310100202300103100e02030101c020100e01018f060001b001e01e030501e0100e01050438070102b20e33030502c3010602be300e010918018e0700,396) else (0x2af010502ab18040242050102b7071801103706012d32fa01a907070a0e0220090202b007070a0707041e08020b02a50703040810070402b70302020a0e11112609012e308d02c91f19050330bb02c91f12070717070102a20d130b350d0601232001de01051a06040216200c0c0101f90309020c0c0429100b0a0102be010602af180110300706010f02ab041404060b032d03040b0101c80e113a070502019208001b02cc020c2005021b02d119030310010301f00f03020310060202b8050a100840060120010310023e03012001031004020202023c030102ee050a1008053b0701200103100802020206020204043803017e0201de10020d030633090101ff060a20300501050407200302042708012020020232fd0103018731fa0203301020030101f0030c091b1d1f070140010310021e030101f00f03060734060201f0030c091f1c060240010310041c03014001031008020202060202040418030102b10d0208201917070131ef400202103002022f85038a020320200202200103101010030140010320020e0301400103200402021c0308042905031c030809081c030c080101d70907110f0a10050a090101e71803022b0801910700,445)) else (if page<59 then (0x5b34b6020101e334b402012d029133d9030101fc020168040160010133df57020148010144010142010133ce0f012036050101fe014127040102b80429030302a103180920042507012e010202a93c0824040120010103030503092a07081c090102c72d0f1b0401020c0c29040f0602029e1533030303041230040302c7022b060e160601040e430302029030e03b0f02b301201110150a0101b718301104027301c00c32010b0613080102a4182d14040202a5043c0513110601029e020c0901301707020a380205070a0607020c360204080c040d0801019f1e231f04024001a01e221e050302b329030409110603030b10230f0f060302df0d0809010c06010f090304111206080c070a02019f1c020403120a41040302a51c241c04031001d00b0809050302a9172a030502a02129030502bd38050f08030a070108010101c00f20100402019f18020411030441040302ad01064001a01828040401c020020401b718110304221a02010318060302a00f290a0204100808031f190705040706070104010102019302002d31b7020102a407110701470601040b040c0444060102be010502bb010502b6010502b31804024201920600,440) else (if page<60 then (0x2ba010602b7010602b2010602af010602aa010602a718020507030e0a06011130080101050418060111082809014201b607031e1a0711080201c0380601050c0602080708012b07050903100a0102b30428070e03010f080102a7050901070801112008080b0101050c0d23050501c0201e010504060102b7031807112d06020711133507050202cb281703210503221a02010306120102040301960c0060010108010204400201103002012801012401011e01011001013801023c0408030140010304020603013c0102380802020404020102c841020302dd010402d9010402d4010402d1010402cd010402c83804030202c83306030305014001030802020301524201bd030e3111100101950a0002bc010602b9010602b4010602b1010602ad010602a81804031130060102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e1006016a4402019a1f0504081103021a0c0301bb14200d0309060101c020020501cf111c030306060101c0201807030201940700358d01930200,392) else (0x5b33e6070140050120010308023e030120010308043c030101f80703052805023499010320010308010334c601045b33ef01100402020e0202040c30030132d801e00e0a07052b070101fb0403152028060140010208200201021e0201070503062211081708011010020131ef40020208380202202002022018020233ab10100804014001032002060301018b0201c03d0502040602110a02400103200404030101b90720190602060101bb061f1f03010199070001e0180703023c060101e0180711040201e01f020501f80703020c30060102b93807030e10060102ae37041408050201c0201f030204019807002001020801020240020110300201380820030140010308041c030140010308100202040c1003012020020233b50103200103081802023e02080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c02018060101970600,344)))))) else (if page<71 then (if page<66 then (if page<63 then (if page<62 then (0x202004030160019c03091f280d070201bb06200304018101c11d03160503070103ac0102200202019d040001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a8010602a53c03030e1006012eae03ad02019c04006d01fe0160040120010201fc031111040201fc030c0c0a05020401020240020110010202af1c020930050101fe01091b040301fe01180c1d230601400102040102022002010818020101b90719071906060120200202201c02023e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a5204033c01031c0402023c01031c0202030101c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c02011130060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d02010918070109090d033e0502221d030608110203019a090001f807030213050202b703040107094807013491010318084001990400,386) else (0x8081001a1040001e01f03020408300701018b01c31c2003060602018b01c03f0302040602018b01c03f060318060104111017030e06020703021c1703020c0802018b01c03f030501c0011f1f05050401c03f03020408100701040708012805052d34a6042117030e070901a00a001e0240030120010302043c0301200103020838030120010302100202040c0202080830030101e0110806050429070102ea210202202002023e0220030102041c03014001030208180301018b01c03f05040811070140010302100202080810030133ab02130d040120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe0105040830060101e31c09080f21060101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e070001fc0309080b050201fc03120a4405011c0440030101fc030c0c093f060120010304023e03015b33e8040739050101fc0303250402200103040838030120010304100202020e020208083003014001020420020103901e020101fc0318102805021010019d0300,409)) else (if page<64 then (0x1b70a2f0b040301c0300803040301a6070034fb01015001010801020440020120010201f00c020301f8040320040101ff110709171c060118010114010101f8010611311206010e010102b00d23100c0501400102380102040802010c1ad802020c1ad702023c0102380802020404020102b445020202cd010402c8010402c5010402c1010402bd010402b8380403040140010308020201a5040002bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c18080102cc010602bc0c041904060e070102b00c0305070c10190c0901010e09181908060301c0300107010605070101c0300807030201a4070002be32f952030120023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c020208083003012f8502ea0203202020030140021e03014004020202021c030140100202020e0202040c1001a10400,342) else (if page<65 then (0x1f8070315040301ff03021318050202c007100c20050101f708062a04020c030507150c031808012e30c1028a02280f11070133b301024001020810020132ab01f807070812210702020e02016f31e0400302083802026f329002033010020233ab07090302300808030101f00f062204030c030c18041907070101f00f0302073606027d19d202037f19d10203400103100206030101f00f0302053a06027d19d202037f19d1020340010310040401a9040001f0080703023c060101f00807031e050201f0080705040301f00f020501f80703021c20060101c0300f03020401a807001001020801020240020120200201380810030140010308040c0301400102100102300802020208020130100202300e02023801030808020231990103380103080602030101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a609050a1e0320070102ba0e0118061a09070102a3030e102805030711101b0d070301a60800,373) else (0x100103040838030101fc030903152f060101f00f030618230601100103042002020818200301400102300102041002010e01013c010237199202053919910208360502301002020c04020101f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101f00c020401f9030321040201f00f020401fc03091820050102a1030a0334050202b30a17101010060133ab02080b0401339001026f32a3020202d90804020e0226070233b20103019d32970c0201ac050002b007030202084107012d34aa02032d34a81003022d34b00203080802025b34aa0f030334aa070803035b34b2020402be010502ab01070140050110010308023e03014519d202034719d1020310010308043c030101e5020809073006012d2f2d31cf01f80706032d32ab01f8010605032d32ab01f8030421060201ff03020c10050201f807140d2f05012d34ba02032d34b8020310010308010334b1010502be010502b70801200402021e0202041c2001a90400,378)))) else (if page<68 then (if page<67 then (0x2023c03011008020202060202040438030110200202021e0202041c0202081820030132cd0103018731ca0203103010030140020e03014004020202020c030102060801b1040001f00f030204050201f00f060338050101f10608050537060101f00f03021c050201f00f061b04025b32b301f1020c09060301f00f0306040301f00f05030401ff030204040302aa010832b301f001020b01070218090201f00f0505172006010c060a14040201ff05040118021d070101f00f0302071c060201f00f0a1806050201f00f0c18041901b00700441a940202441a9302020e024003013c01011001030208380301100103022002020818200301300102551a820204571a814003033e021003010c010101ff050108040301fe010504053a060240010302080803013e0102301002020e0201af030001f00e010938050101f00e0121040201f00f020401fe010918200501019d3290040f04016f32c30c030101c03e0105040801ae07006f32d202010c044003013e010101fc0303153801ad0600,384) else (0x1fc0201212005014e0201fc01040d2b07024e0201fc0104080c240701ba0a003c0101020e300301021e02021010200301380802010401b902002501f807030202010732090101f80703020c30060101f80703021c050201f807061b04022d2f2d31cf01f80711070301f80705030401ff03020c10050201f80711030d20060101f90605130a1f060101f80711070c1d060101f80703022b050202b00703040809060301f8071404181101b80700060240030101f80304030e31060108010302103003012d32ab01f80711050332ab01f8070708021021080108010302200202101020030101ff140e0e12050104030b03270a0601083802023e0208030101fe0105011b20060202040b10061a060201fe01051c071907070140010302040403014c0401fb030b0a2607030901400102080201b7030003b1010101f806011130050101f8060121040201f807020401fe0111102001b606004201014001012501f8070315072707010a010140010204080201380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040010023e030110043c01b10400,418)) else (if page<69 then (0x40c0202080830030101ff040e2a0401021e0202041c020208180202101020030101fc030315091b060101fb04031e17050101f50a11050b15060101dd041e0504080d01c10800038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c0202081802021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a080101fe0114141901be060004023e0301380101020e300301021e2003013c04020140020201bd040001fc0303060830060101fc03030e0729060101fc0303011d050201fc03030618050201fc0309030401ff0306081020060101fc031216040201fc0303190c19060101ff090310141106011401eb0a0a0d03110c01bc09002f850102432eac03900301020240030130010102f001020401030220020201fc03110b0620060102f520080e04013c01023e02040301040201bb03006d01fc03212001ba0600,412) else (if page<70 then (0x10020603012001031004020202020401c9040001f0080703021c060101d00d0502080514070101e0180703020c060101e0100f03020401c807001001020801020220020101ed12060a1805012001020801020210020110100202100802021e01030e02080301200103100404030110100202100e020218010308080202180103080103020602030101e01008060101c706001001020801020420020120010208010204100201181b02d129040201d31008080c050110100202100802021c01030c0408030101e00711030201e01008070401200103100206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c504007e01e0100c030306070101e0100807030201c4070002023c0301020602020404380301020e3001c10400,317) else (0x21e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c04200301100103040818030101fc03030e0b140601101002021c0410030120010304020e03012001030408080301041c020210100202100103040c04030101f00f05040118060220010310020201cd0400181b02d12e040101f00c030918050102a4030a070c14060101e01c0303060801cc070020010120010204010202100201101004030101f00c030301101002020c0103020202030101f00e020201fc020101cb040034d301032d34aa1003022d34b202030808020234aa0708030302ab01070120050110010308021e030110010308041c030101ff0305101805012d33ce20030210100202180810030120010308020e030120010308040c030102ec09200302081802021b02d119030310100202100103080808030120020601c90400,330))))) else (if page<76 then (if page<73 then (if page<72 then (0x20020603012004020202020403015b33ce18070101d9060001f807030e1005015201ff050c010f01d8070006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d7030001f80601111001d60600080102042002011e0101101002011801021c040803010601011c010218080202040402010201d5020002b4010502b0010502ac010502a9010502a5010502a00403111005012d33f302025b33ef02035b33ed040201d405000390010210021e03011004020202021c030110080202020602020404180301101010030103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f030204050201f00f06031801d006000e022003011001030208180301101002021e0210030120010302040c030120010302080801cf0400,317) else (0x80102041002010e01010801020c040803010601010c010208080202040402010201e5020034e601022d34bd02022d34bb02022d5c01b532fa0c05025b34b9020334b1010402be010402ba010402b7010402b3010402af010402ab08040201e4050002021c0301020602020404180301020e0202040c020208081001e104001c02ea020101ff030204081001e0070002041c030102080202040418030102100202040c02020808100301021e0201df040001fe010504081001de070004021e0301020618030104100202020e100301041c04030120020201dd040001fc03030e1001dc060001e101022d33ec020131a901022f85010203ab2eac02f0030102022003011801011c01021e020403011e01021c040202020201db030008021e03010804020202021c030108100202020e0202040c10030108180801d90400,317)) else (if page<74 then (0x1fb0289020002020201fb040002020401f90400020404030102060201f7040004020603010404020108020201f5040035b5010134db01015b34b0020134ad010133ff010133d60101018901022d33d402010801010401010201f302002d01b633d501f2040002020c03010206020204040801f1040002040c0301020802020404080301121ac60203121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed040034ba01013381010132d3010132960101019d31e6020131d001015b03db30de03011001010801010401010201eb020034e901ea020008020e03010804020202020c0301080808030110020603011004020202020403015b34aa08030302b7010502a40701070101e9060006021003010c01010801020e020803010401010e010208080202060201e703005b34b6040301e60500,319) else (if page<75 then (0x1e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101f1010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d020002900101028801010284010101ff02890200,278) else (0x1c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d0010101cc010101c8010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001da010101d5010101d1010101cd010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea02a70200,278)))) else (if page<79 then (if page<77 then (0x34e6010101a7010101a3010101a00101019b010101970101019302f1020001a9010101a5010101a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101b1010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b9010101b602cf0200358a010101cb010101c802cd0200,278) else (if page<78 then (0x1860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c01010197010101940101018f038d020001a8010101a4010101a00101019c0101019701010193038902000197010101930101018f0101018b01010187010101830381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f70200,278) else (0x7201016d01016901016501016101015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a010101910101018e0101018903970200,251))) else (if page<80 then (0x4e01014901014501014101013e03df02005301015001014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015301014b03d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015e01015901015601015203cb02006701016401016001015c01015701015303c902006901016601016201015e01015901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c10200,214) else (if page<81 then (0x2301011f01011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501013101012e03ef02004301013f01013c01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005103df0200,216) else (0x2b37ab02002b36ff02002b36fd02002b36d302002b36d102002b36cf02002b36a50200018701015901012b01010236a302002b36a102002b35f702002b35f502005f35f2020001e101015901012b35c902005901012b01015c0235c703002b359d02002b359b020002bb0101029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd020003820101019b01012b33d1020001b301014301011533bb02001533a502002d33a302002b32f902002b32f702002b2ff10200152df702001804e702002d2ff404cb03003504ca02002f01012704810200,230)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890).symm
def seedValue (i : Nat) : Nat := bankIn (if i<5234 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<5234, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨54,0x6c8c1f20eb060824410e07d02c81040760310148064010005,67,0x43743dd81f40c642c9009b89c212e025c40f9919516dc21b864a0fb60a520a94150801f05c631bca1393c5272a4e3c9bf0036283a506ca0f0e4a1cda397c24d0a87094651b89118af91770074c1f080bb12524abc964947128d4420484e11092474491092b125d10e01dd03a505d90eb41d8887c113e17481a80549810c⟩,
⟨255,0xd91e68c4940f907883ac1c20c1058028012208704001f40c205901f00f00760380148080010005,32,0x16481acc35a01f312e2046407f942727a84df8a0e941b283c397c964947128d448e8922125921f044f808614500dd01be0a2c105f289242708849081⟩,
⟨467,0xdebe9bc1c008003e81840b204901f00f0076020,3,0x16ec4bc0983⟩,
⟨254,0xd91e68c4940f907883ac1920c1058028012208703e80f807803b01c0090040005,2,0x7f0c5e⟩,
⟨255,0x6c8f34624a07c83c41d60c1058028012208704001f40c205901f00f00760380148080010005,12,0x3a603fca38946a12e203f8086105f289242708849081⟩,
⟨54,0x1b2307e03ac18209802080ec062029,52,0x17a030005b8b24023c1e083e28af315f203fc4b880fe01905170a2c105f28a0512423200360696010408600131838085410a0be60d3e24a49649471210242708848db024744910a25125910e03020a3507740e9417643ad076206f609445d206a0⟩,
⟨65,0x1f20f107583841820b00500264122087,5,0xc8b283c3d007368e5f⟩,
⟨189,0x36479d112503e41e20eb06082c0140099048821c10007d02480f807803b01c00a4040008,31,0x31242009389016e50785920044023c074c86a07c515ea1e28911804118b80048a3392c928e251a891d1244227c5140a2e145820be42708849081⟩,
⟨189,0x1b23ce889281f20f107583041600a004c824410007d02480f807803b01c00a4040008,25,0x5c813a6074c4e10af51cd028d472f90ac283c306c05e932628e251a86d8113e1d7e5170a2c105f213844248409467⟩,
⟨200,0x1b23ce889282000f907883ac1c00b8058028013208704001f40c204901f00f00760380148080010005,48,0x240e27b44df0cb81a4c452c2008cdc016e27f04e113df27904f909c48b2412ec25d051a941a28365064a0f0cc3023c010802210d40f8a074c3c51223259251c4a350b8b2474491092b125423465140a2c105f213844248408998⟩,
⟨41,0x1b23ce889283e20f907883ac1c20c1058028013208704001f40c203e01e00ec0700290100040010005,22,0x5b701f319b60464a1380292712506ca0f12c928e251a8797913e0dd01be082f909c221242040860f40⟩,
⟨41,0x36479d112503e41e20eb06082c014009904001f40c204901f00f00760380148080020008,34,0x10b0b25026422184fe09c2237c46b451a90ac0052032097a935928e251a8797913e1838004c1a500bd2890512892c8ebf28b8516082f909c22124204a338db0⟩,
⟨41,0x1b23ce889281f20f107583041600a004c82000fa04901f00f00760380148080020008,42,0xa0e10ac270e46b465989c20802050035980b7164804783c10f400f8a2bcc57c8029002630701a500bd259251c4a350db024744910a24144a24b23cbc89f14501d7e5170a2c105f213844248409467⟩,
⟨189,0x6c8f3460eb060828413207d02080ec040010,30,0x1e3054c09bc02f0009852715ea0d281a585651e5238f07910f25255e51c4a350db02890512892c8ebf28b8516082f9449213844248409467⟩,
⟨200,0xd91e68c1f20eb06082640fa04101d80c4052008,34,0x6598c1b2712507877610af1e5a3ce08ca8971005202f475f945c28b0417ca24892928ce420484e11091b6021c03ba074a0bb21d683b1037b1e5e44f85d206a0⟩,
⟨254,0x2000f907883ac1920b80580280132091,9,0x1389283c34a077610af1ac23cb479c1195⟩,
⟨255,0x6eaf3a19a212507c42000e006082c013209104380f8076020,20,0x1f6e0f242af05291dd03bb02008c881a4c50c89e29389283450787978e3c18b8330c86a1223⟩,
⟨254,0xd91e6884940f907883ac1820b004c824410007d02400f807803b01c00a4040008,43,0x2c904430632138407cc7340b6e215842c007f87c515ea488c086004100263070a370e8617703afc5e3945c24b425c04b8946725924d64a38946a1b6048e8922125624a8495492e944701fc38f089f0f2f⟩,
⟨281,0xd91eb241d60e004001f40cc054028012407c03c01d80a4040005,16,0x24426045920a3b28dc16ec5dc0af5178e519c97a947128d448e89221256⟩,
⟨281,0x36461f007e03e41d60c102080ec062029,54,0x4788ad6177051b8592014013820464085010c023c004c3e28e860f14488c7340a3516dc16f072f90ac2160519c96494711b6048e8922125624a84954a2d945624ba44f807f034b288e0dec064003617481a8012887620eb417643a50774181051a84380929⟩,
⟨255,0xdd5e74334424a0f884001c00c1058026412208a03c00f8076020,7,0x2f7460d90d401fe488c71e141e⟩,
⟨41,0x1b2307e03e41d60c102080ec062029,30,0x60d80411d2203fc9c4941e023200a407f0e3c0696511c064113e17da24a46d80870181051a83ba074a0bb21d683b1037b04a22e903500036⟩,
⟨200,0x23106c03401700b0050026412208a,4,0x18363a346459389⟩,
⟨254,0x1b2307582000f207402c0104070029,11,0x51b85dc06cd109023e49a6147128d448e89221256⟩,
⟨255,0x37ae23107883601820b004c824411407401e00ec070029,13,0x3dc080204303c50cb3002439b460d80c81d1a38f07979389⟩,
⟨189,0x1b2311883f01d60c102080ec062029,32,0x24306c0860e8d040c02f4a249447069603fc9c4892928e236c043807740bb20dec1288ba40d403cbc01b0a9301fc2f40604146a17cc00a43b1074a⟩,
⟨255,0x1b2312503f01d609004001e407803b01c00a4020008,19,0xd2875f801328b80430a2c020620be5124a23834b28ce420484e11091b605120a251259⟩,
⟨281,0xdd587f81f80f1075830416e08003c81a0070037,8,0x224643748a00bda1028213892a9257⟩,
⟨41,0xd9183f01d60c102080ec062029,56,0x11e227084b80a371770110c7340e640c0451b820790a80c62184c366898c151c2db808c877a21a81f143c512231cbe03fca1e141e017a03f85e80be600522e9012886a006f624a4a3392d628e248e8922125624a84954a2d945624ba21c0604146a0ee81d283ad0762⟩,
⟨189,0x1b23d3689984940c804001f40f206802c80f0076038,15,0x212c43a945c111c25c0542898924462be4a33934c26b251c4a350bd0⟩,
⟨255,0x3649ac704981680ac054,5,0xa9e14803ae075c8eb7⟩,
⟨467,0x8003fc1f20f407583601820b7,9,0x1427287243d089190e921ba495492b90f8⟩,
⟨500,0x1c007f83e41d60d806082dc1600a0,6,0x88d8fb603a6437487c1142⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨518,0x3fc0ff07c83ac1820b7,6,0x89190e921ba495492b9142⟩,
⟨500,0x7f83e41d60d806082dc1600a0,4,0x286e4f0010301f4⟩,
⟨533,0xcdd668c1c20c105080ec036010,5,0x56509bc3e78198144a⟩,
⟨1468,0x67403200f1064830416008e04600ec036010,8,0x9bc0cc41998db51cc80d2ca239449⟩,
⟨1695,0x37ae06701f00e006e03201800a4048016,6,0x5aa040f0bfa18c896492d6⟩,
⟨2158,0x6c8f4dc128054024011607203200e806e024,24,0x205c404d034b288e07e434d1449163019fc82f8b841b6031a86d60dad1b56368814387cc11dc3d4c6d383ba⟩,
⟨5234,0x4700fa04d0208074022005,2,0x480545⟩,
⟨5235,0x3649ac903e81840ba056,3,0x28ec5508a5b⟩,
⟨5236,0xb0038010006102e015c0a0020,3,0x29b42e405cb⟩,
⟨4549,0xff04001fe0fa07c833c17c0b7,4,0x238a448c86e10e9⟩,
⟨5237,0x6dfb6460ed07282040fe041,6,0x91d8ba71810244c48b146a⟩,
⟨5238,0x337597704f026006e017,5,0x42708c41594a251447⟩,
⟨5239,0x19bb11883a01700b005201c4082031,11,0x361036b06840de41c743500eba28b85160a269259⟩,
⟨1750,0x66ec11602c,7,0x21a8a2987210dce1b586d58dad⟩,
⟨5240,0x66ec1820b1050827c074028,7,0x140c7a984d411dc21a848d8689⟩,
⟨5241,0x337600b,4,0xda40a0c1408284⟩,
⟨5242,0x69bc3e010007883b01d00b0032017809400e,5,0x2ff237e28d485810a9⟩,
⟨5243,0x33760e905481d80e8041,15,0x243c5d10bb217882df8a2c9259171a5184a2e1458269851c4a2d144d⟩,
⟨5244,0x28413e09d,3,0x44d07bd0f7b⟩,
⟨2895,0x364b9d1,5,0xb4f16be516ca2b144f⟩,
⟨5245,0x92c0b601d,3,0x139c7a984d4⟩,
⟨5246,0x3d01d80e807283101700b0054829012408a,2,0x7ef8d84⟩,
⟨5247,0x19bb02080fc06e02c,3,0x1b483ea871f⟩,
⟨5248,0x1ac907a8394102041,7,0x24505f30c08247c48fca309462⟩,
⟨5249,0x33a20a801d00b804a005,3,0x1934086010d⟩,
⟨5250,0x19bb05400e805c025,3,0x18483690684⟩,
⟨5251,0x8c015c07002000c8050010005,3,0x110c0e80035⟩,
⟨5251,0x359397712582a013005401c0094040005,18,0x26c84ef28fa28eca41846228941a1002a810c28ce5184951147128c413507a983f8⟩,
⟨5252,0x4600ae0380100064028008,3,0x110c0e801c3⟩,
⟨5253,0x19bb05b00e806c02c,6,0x83a86e710d41f083e0944c⟩,
⟨5254,0x33760b602080fc07402c,2,0xa42947f⟩,
⟨5255,0x19ba12582600b6018,5,0x44909de51f426a0f53⟩,
⟨5256,0x34859d105b00d805c02c,5,0x106d0dd01c383e0944e⟩,
⟨5257,0x1ac90fc04001fe0f907503a01b00b8,8,0x249048c48fd90ef28c22ee09390bc7⟩,
⟨5258,0x1a9d0a603841a20c902e012808800c,4,0x13840ad48be8a35⟩,
⟨5259,0x6b274de0ea07482a40b2019,7,0x126c4b88be620884160a309272⟩,
⟨5260,0xd6487e02000f907503601ae0a9,9,0x123123ec41248fd9059177049c85e39461⟩,
⟨5261,0x49617e04001fc0fa07102f015c09803b,10,0x4d689fe0f8a28383ff08aa10e413c826a0879⟩,
⟨5262,0xcdd65dc4960db,9,0x5320a4e1594281050409a83d4ca251447⟩,
⟨5263,0x230058012808003200a,7,0x15400081d0030a0fe030c83ba⟩,
⟨5264,0x7e83d01d00e506683101700b0054829012408a,2,0x8db947e⟩,
⟨5265,0x66e81b609b030810404201b,3,0x136029b856a⟩,
⟨5266,0x12588c42000ff07a03541820bc05d02e01480a0,11,0x3b907658f54218e3e9c86e8fbc1ea6479c9c793c5⟩,
⟨5267,0xe403a01c20d80648318122088,2,0x7318d53⟩,
⟨5268,0xfe03f41f20f407603841b80bc,2,0x8891227⟩,
⟨5269,0xd3787f42000f907b03a01c20da,12,0x23f6509c7429433286249c875f945d28b6515ca2e1458⟩,
⟨5270,0x33a024b11883a815c0ac,4,0x1b28369c8860f53⟩,
⟨5271,0x23106f831814c09f04d822010e006,3,0x5a07848e11⟩,
⟨5272,0x1bab0ff04001f40e705f01ec0be03f,6,0x92311212244303045a8acd⟩,
⟨5273,0x49419a06d02e813809b,2,0x2690506⟩,
⟨5274,0x9400e0060029013009002200a,5,0x171000207c404c83ba⟩,
⟨5275,0x19a2060828402a010,6,0x1f88464066238f01a59447⟩,
⟨5276,0xd9188c03e01ec07e03e41ea0f107082fc13208b,18,0x8d71068215442c092312301e84492891f126d1b6036ac4910928226823b87a98da7⟩,
⟨5277,0xd91eb241c208003e81e40e806803080f0076038,10,0x4470875150a212c421146726984d64a38946a⟩,
⟨5278,0x36460ff07903c41de0e4,3,0x48c09229255⟩,
⟨5279,0x5f010007d03a01b00b8041,2,0x4468895⟩,
⟨5280,0x3fe10007e83e81e20ee0760384160061,7,0x2c3090990ad286450e0a0e143a⟩,
⟨5281,0x6c8f3a20ea064022c10007903901980c2038,8,0x106625c458c0db2170c4d30a38946a⟩,
⟨1750,0x337608b,2,0x38486d6⟩,
⟨1801,0x33440f106803041780a00458070030010,10,0x9c8937a0a48368072d034b08c8511c6d38d9d⟩,
⟨5282,0x4420fd07883841a00c9048822c0c2021,56,0x1b5011385878e4022884554887917617f648c4455123b18182e7085490ab21543964a0e93d426fa4dec6cf8e5a28941b582f305e0227e4d80a38945a232c2df8a2c8db0170c5184a2e14581b6451243849118226814dc1b6847c11dc3d4c6d385fb27224f1ca1905f7⟩,
⟨5282,0x22107e83c41c20d0064822c0c2021,14,0x6df0f900bc652886ce944a0dac23b82fd911822683d4c6d39391⟩,
⟨5283,0x3380bc048022c0c2021,14,0x76f0db808c4178c1a58d9d28941b582fd847c06da23b87a98da7⟩,
⟨5282,0x11083f41e20d0064822c0c2021,26,0x9e1937c1f6c368072d14a321aa43507d4922329444e4489f85650e12446089a053706da11f02fd86d60ad423b87a98da7⟩,
⟨5284,0x66883380bc050022c038018,4,0xa4811906d38d9d⟩,
⟨5285,0x33c0e0050027c13208b,6,0x6d290d41f52488c7a98da7⟩,
⟨5286,0x34de0ea04001fc0e205e028013c07c030,10,0x3a008a9141c5184a2e1458267e4d80a38945a⟩,
⟨5287,0x1c008003f41e20dc06c035417c0b805b0250116021,21,0xfe41ff23b2076790c227244e40a5190311cb43ed88f691181b5a36ac89a05fb15f243507a98da7⟩,
⟨5288,0x69bc1f808b04001e40b8058,17,0xb32120423e847b0db011dc3d4c6d38bc428c25170a2c134c26b251c4604145a⟩,
⟨5287,0x67444400be04f8264116021,55,0x43b45b78be62950529c5d394a616282c482fa85f10e603b8079d8af913f830308ed90d41f5a3ecc7d78fb1159a36946fc8db01b3c17982ed85de0bc017644770f2f22683d4c6d38b4f170c2f10a2c946124e45170a2c12e328e251686d913c1284c52949cb85fb⟩,
⟨5276,0x33a22300fc07c03d80fc078838417e09904582000b8058,21,0x10f129383d005b78be6295036c07978b8617885184939145c28b036c8494113411dc3d4c6d38baf⟩,
⟨5289,0xce888801e20d804f8264116021,60,0x17cc412ca508c1423063ef87870d281d8231a82ed8f2f17882df85c31368270a500876f0b5c24623e3ca1a939412503e40a4e141027264e54a5189260bea17c4a13141a0bcc178c6d0937a124452949cb85fb15f243507d214a7226823b87a98da728941b58a2c946128b851606d90db0⟩,
⟨5289,0x67444400f104f8264116021,48,0x29422f9879b8f4029522d709188f8f1f205270a1a9410272a4e509c994a30bc636846d8144a0dac17982ed8bc428b25184a2e14581b644de8a0d14261250248849308ee0be217d457c90d41f48529c89a0f531b4e52949cb85fb⟩,
⟨5290,0x7e03ec10007f03f41f20e106b030416c099,7,0x490c86890f11e6249e47978f40⟩,
⟨5287,0x33a222004f8264116021,55,0x1d004548b561640222c60414aa1e0637d47d689fc17cc52984170ba7295217d42f885f70e602be460610d41f4e3e9049414a7294a5098a1013971b6036782fd85e60bb617782f005d9226823b87a98da7170c5164a30945c28b04b8c99f935926c051c4a2d0db2⟩,
⟨5289,0x1a6f07502000fe07d03881a80bc05c02800f8078030,13,0x74011522d58590088b28c25170a2c133f26b24d80a38945a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨2977,0x33a222107e038417e099048822c0fe05e02e01600a0021,31,0x509ca4e141d26fc4df49bd8ba1174e52a46040db018d436882fd85e60bbc17802ec8b8628b45164a30945c28b036c8a070922226823b87a98da7⟩,
⟨4349,0x6d436461fc0fd05f82f00fe07e83c411607f03381780b0021,12,0x21fa2f9859708a5166236b42f305e0226823b87a98da7⟩,
⟨4349,0x19d111084001fc0fd0788384160099048822c0c2021,40,0x21e249e47a00b6f17cc528487e942729444dec7368da1175e17ec2f305db11dc3cbc89a0f531b4e2f105bf14591b602e18a30927228b851609a6136028e250b0a190c0c28b436c82fb85f1⟩,
⟨2977,0x67441c20bf04f8264116021,58,0x4fc93e417384de439f8da0172e39a47d690fe13f82f98a53082e174e43f45d094a30bea17c42fb873015f2303086a0fa71f48249849109281b6036b46cf0daf0bf617982ed85de0bc0176489a08ee1ea6369c5c3145928c25170a2c12e3267e51c4a2d0db2272250b0a1914a7⟩,
⟨5276,0x34de1fc0fd06701fc0fd07082f813e08b03881a80c2021,39,0x27e49f38b9c27321cfc6fc8b971cd23eb487f09fc17cc529841714a30bda17c42fb8db01b5a36786d785fb0bcc176c2f005d911dc5184a2e1458267e51c488c11341ea6369c606145a⟩,
⟨5281,0x6d4364624a0fc05f82f00fd07082dc13207f038817806e021,10,0x79890e617cc2d2c3f907db0bcc178089a08ee⟩,
⟨5282,0x1b7ed9187f03f41f807f03f41f20f207082dc13208b,12,0x248043988720f3121fc3d006d80dad227644d07a98da7⟩,
⟨5276,0x19d107f03f41e00e104f8264116021,47,0x2bac51a8a930e5a20145f314a2159a5284a009427272c4e606d290d40f8a2be4a4e0ba70bf617982ec88ee16fc51646d80b8628c249c8a2e1458267e4d309b01471272250b0a1914a7174244ec89a0f531b4e3030a2d0db2⟩,
⟨5281,0x6c935921e00cc06202000fd07883841b00b8054028013e09904b024010c060,10,0x8ed8faf24102bac575118318283b806978ec1⟩,
⟨5291,0x33a226707e83c41c209f04c822c0f2021,34,0x4018f37152652848188e5a28024da49c30c26272c4e607810da5162c43503e28c6a1b4417ec2f308ee1e5e2d3c5c3145c28b036c85d09118227644d07a98da7⟩,
⟨4349,0x33a222107f03f41e20e104c822c0c2021,9,0x10fd1cb4528c9c89118227644d07a98da7⟩,
⟨4349,0xce883f81fa0e104f8264116021,23,0x509ca51139817cc3694a5590d415f243f4a4e0f531b4e17eca2c946124e45170a2c0db2285850c8a538ba1⟩,
⟨5276,0x19d113383f41e20e104f8264116021,35,0x3d005f314a1295640c472d0c6a169e5184a2e14581b644e189b4939828024e587db13c4273437e47d990fd1b3c3cbc89d911822683d4c6d385fb17422c5878110d4⟩,
⟨5281,0xfc03fc1fa0f9070830416e099,2,0x8748f31⟩,
⟨5276,0xce8899c1fa0e104f8264116021,53,0x11201738438c3a091db146a48207700aeb15dc3b04549880517cc52845d3949c1e042c5886a07c51b6017982ec88ee1e5e2d3c5c3145928c25170a2c133f28e251686d9113b22683d4c9c31427273050ec9cd1401272c37e47d990fd0bf62e846cf0da7⟩,
⟨5281,0x674411607903881600a0021,22,0x47c074116d4494c2f305d9226823b87a98da716fc51646d80b8628c25170a2c133f269851c4a2d0db2⟩,
⟨4349,0x67441fa0e104f8264116021,63,0x27d04fe0b9c14181cf45a58c3123282db892410ee29123cc493c8f4017cc52845d38e5a294617b42f88af929383ed89e213e7284e4f389cd1399273037e47d990fd227644606350d9e1b5e17ec2f305d911dc3cbc89a0f531b4e2df8a2c8db0170c5184939145c28b04cfca38945a1b644e44a538ba1⟩,
⟨5276,0xce883e41c20d805f02e013e08b03e81c40c2021,52,0x13f827d05060b9c0e7a30c45b710ee21d452249f39427279c4e649cc0df9247c2d707d98b2e1640303044594a90bda17d42fb8c6a1b3c36bc2fd85e60bbc17802ec88ee16fc51646d80b8628c25170a2c133f26b251c4a2d0db2227444d07a98da7⟩,
⟨5282,0x19d107c838417c0a004f8264116060,43,0x481c5758aea23b635988710c141f6c43d08ca0ee01dd03bb081b10e41a5e3b04a0093c4284e4da49c3139627344e607810da521a82be46d80c6a1e5e2d3ca30927228b851606d90f40227444d07a98da7⟩,
⟨5291,0xce05f01ea0f1074038417c0b804581f40c2021,13,0xe5e172e528c446911b17ac17982ef08ee22683d4c6d385f5⟩,
⟨3513,0x67441c209f04c822c0f0021,50,0x6d08e5a0bc636e477011db16243ebc7d88df927364df8a1510f129562dbc5d3949c294444e87a00be61b6036746cf144a0dac23b82fd8f2f22683d4c6d38b4f170c2f10a2c946124e45170a2c135928e24e44a538ba1181043f4a2d0db2⟩,
⟨5282,0x69bc1f80e104581e40c2021,8,0x295017d42f885e611dc44d07a98da7⟩,
⟨5291,0x6c935921e008003841b00d4068028013e060,5,0x11db1f5e481c5758aea⟩,
⟨5292,0x6201e20e106882c4116089,8,0x1828460c8188c6a22683d4c6d38d66⟩,
⟨5293,0x67441c209f04c822c0b8021,54,0x59008121116243c5d394ac29563ed87700ee81a5e3b0454994a80bbc3cbc5a7934c26b251c45e80c0828b4205c3e28b7e1b602e18a2c946128b851602f308ee22683c089c3136927304f109cd1401272c369486a0af9294436e487e8db21ea6369c2fd8ba1⟩,
⟨5294,0x3649ac90f006602000e106e03601700a004f826412c060,6,0x8ed8faf1f623b805770ec1⟩,
⟨2977,0x33a20e104f8264116021,36,0x10063cdc54994ae158452b4a009386272c4e607810da5102e43503e28af9294436e487e8ba10bf617984770f2f22683d4c6d38b4f16fc51646d80b8628c25170a2c0db2⟩,
⟨3513,0x34de21c0cc04001b20be04c8258116079035018406e021,20,0xbc639686958d2c1ada20144018db028941b582fd85e611dc44d07a98da728c25170a2c0a93⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨4349,0x3380f1058822c0c2021,7,0x528c72d092111dc44d07a98da7⟩,
⟨5293,0x1babdbf6a743f01c00ce06402000f9078838017c0b804581840b0021,35,0x286c50489d313f827087350a35181839a06d010e90bc6302087a8f832230446c7db10fd249636c0a2506d60bf61798477113428c25170993147121a8488c7a98da7⟩,
⟨5294,0x1bd704001c40ce0580280124060008,6,0x4b082200e7a264897a933f⟩,
⟨5295,0x1a6f10e07002000c105f02c014009904b02000e206a02c0140092030,14,0x39d899016722c80a570c0804bc44606960fb61e5e4cfca38945a⟩,
⟨5296,0x1a6f04001c40d40580280124060008,10,0x4a3821f0e76264059014ae25ea4cfca38945a⟩,
⟨3513,0x67444381f80e0067033019008003801b20be04c8258116021,43,0x1c6832b07210df021a8340022929603944a518921295e25e85d394ad12e23ce05f30db9152636b06d68dab050e17ec2f305d911dc3cbc89a0b8628b45164a308af528b851606d90b4f0f8a488c7a98da7⟩,
⟨3513,0x33a221c0fc07003381980c804001c00be04c8258116021,40,0x21c443d05208be6130225f84c494b012f42e9c4b88e5a1ac23ed8a51825e1dc03ba07760d2f1d8236e42fd85e60bb223b87979134170c5164a308af528b851606d90b4f21a8488c7a98da7⟩,
⟨5289,0x34de10104581c40d40610280124042008,23,0x52a46060c08228445045f305ef0bdc2624a580db00bcc17782f005d9226823b87a98da728b45184a2e1458⟩,
⟨2977,0x19d104f8264116021,50,0x5f30989227c1f205d394a912e228d412f0d611b403440a518923124e36e49e2137c284e4e18781139627344e649cc10d40f8a52947d4922315ea2e849c894a728c25170a2c94581b642e185a78db01b3a36782fd85db11dc44d07a98da7⟩,
⟨3513,0xcd103c41c20a00458070030010,9,0xe6d0e120d2ca238f830a5244d07a98da7⟩,
⟨5283,0x34de0fe07803a819c08002f014007c030,9,0xba7294c518460609fc28b85164a2d1458⟩,
⟨5287,0x1b230fc07d82000fe07803841ac0b604c822c0d405e02e016006e021,22,0x4458b18120a30203ed94aa26c04d645f30c0c28e220145d1946a1b6017982ef05e0226823b87a98da7⟩,
⟨5293,0xdd583f8100071034014009e030,5,0x73d141c4cfc6061471⟩,
⟨5295,0xda7022c0fe07103401780a004f01b80a4042008,19,0x185059382030fb64b149ad133b26721cf45070c3418d417982f005d9226823b87a98da7⟩,
⟨5295,0xfe04581c40d405e02c014009e04901b80a4042008,28,0x204800cf12c9181652bc5be926c24e22ee45bf0bc628e052b435a8db0050e516ca2b0db30bcc176c2ec913411dc3d4c6d383ba⟩,
⟨5297,0x1a209f04c822c0c2021,97,0x11601da447b05968bb11cfc2dd87a90bb8110c36c44828c0829542dc83551359269849c46061471174c2ddc5d294af12e027044fd945c28c2529c33c87bb170e528c7d38d6004bc3c0c6d48df91a503b047348e671cc62c305868b0b161c36c06d60dad1b5636886cf0daf186831a8a2d94561b6617982ef05e00bb23cbc1a594471dbc4e54a0f942b270c509c9c905f70be217d42f68db9294a4e589c814a41f0614a489a053706da23b87a98da728922e8425e05fb⟩,
⟨5287,0x9f04c822c0c2021,79,0x43449218f4321da47b05b906aa26983030a388ba5295e25c04fd945c23b45184a5386790f762e1ca518fad1f663ebc7d88df90bf2248c4910d611ac009786d00d11296236e42f685f50be217dca52937c284e507c9cb139327244e40a520f830a520d2c29b836d1b6036b06d68dab1b3a367861a0c6a28b651586d985fb0bcc17802ec88ee09783cbc89a0f531b4e511ca248ba1⟩,
⟨5297,0x78038414009f04c824411608903c01c00d4060,37,0xfb115d647686b310e21f6c3d0c7700ee81dd83b0489d0f4016e42e8c6d80c3418d4516ca2b0db31e5e3c089c3142727304f109cd1401272c36947d2113421a82be47a98da7⟩,
⟨5298,0x3200f1070828012208b,5,0xda11cb444d07a98da7⟩,
⟨5299,0x6f5c10007903b01a009204101c00c0052008,5,0x61f109a07f49a612c9⟩,
⟨5300,0x19a20cc064015209904b022c110021,14,0x7288d1006960d742948d2b1b3a367847711341ea6369c2fd9447⟩,
⟨5284,0x334419c050022c038018,6,0x7c194a40a5244d07a98da7⟩,
⟨5301,0xcd106603200f0070826412c08b04401c006e021,30,0x3ff86c915562dc833c8f3f1e802a4ca5a0d2f186831a82fd85e611dc44d07a98da7269851c45d2945b28ac36cc5c3945828b851845d18db0⟩,
⟨5297,0x1c209f04c822c0e0021,52,0xc940834a5986c912e019e4a588d611ac00978a5a8b8728b05170a3092c928e22e945d18db028b651586d985e60bb617643e28f02270c4e60a59034b06ba52909c89397097823b8a23944917424df09cc8da51f4844d086a0af9294e3d4c6d385fb⟩,
⟨5299,0x6f5c4ce08003c81a009204101c00c0052008,4,0xc940834a5992c9⟩,
⟨5301,0xda7099c33009904b022c0f207703400a4042008,29,0xec11526100447c934907ae185059f12c625882c9c10687861024192861a0c6a0bf617982ed85de0bb223b879791341ea6369c3e290d4⟩,
⟨5302,0x6f5b5ec1e00e006d834c198094838417c09904b024411608903c81d80e206a0340180092021,52,0x15d647d06b30a401f6c3bd889d8ee01dd03b986168c071d822ca85e98a93106a242c48707ed0fc64d249630dac0bf617982ed88ee1e5e44d03e290d415f23d4c6d38d6016fe30d06350bed17722f185be926c24e22df8a38147128b651586d98db0⟩,
⟨5301,0x6c8b4dc1e00e006d834c19807082f8132096048822c11207903881a00c0021,37,0x632164e083410994b6296a2df4936127116fc51c0a3894b312e05170a3094651b6030d0635145b28ac36cc2f305db0bb244d047707c515f23d4c6d3825e1ac22e1c33c8d60⟩,
⟨5301,0x34dc1e00e006d834c198078038417c09904b024411608903c81c40c0021,30,0x42686431688083434a134c259251c4a3514b50d92494c6d8145b28ac36cc2f305db0bb244d047707c521a82be47a98da704bc2e1c33c8d60⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨5302,0x4a011606801b80a4042008,13,0x1032e04301068203050e176c2ec913411dc3d4c6d383ba⟩,
⟨5303,0x37540e1050027c13209104582240f0060,36,0x1f622bac8ed0d6621c43ed887a0ee01dd03bb0760913a1e802f94a350c3418d4516ca2b0db31e5e3c089c3142727304f109cd1401272c36947d2113421a82be47a98da7⟩,
⟨5301,0x69b81c209f04c822c112021,53,0xb18178e5184a2e09700d841b1435a94b6259251c4a5b94b50cf22e1c6d80db30f8a3c089c313b627484e609e2139a28024e58a59137c273252c412f0d601ac20d2c1ae94a427224e5c6d28fa42268435057c94a7097817ec4770f531b4e511ca248ba1⟩,
⟨5303,0xd926b243c01c00cc03e41c20c105f028013e09904b0244112060,9,0xd6629563ed87700ee81d8244e87a00f2f⟩,
⟨5301,0x1c209f04c822c112021,59,0x3598a558fb61dc03ba07608a93102e200c5f314b716fc1ce499f945d28c251c4a2e097128b25168a2c14b51ac236c0a2d94561b6617982ec8f2f0f8a3c089c3139827884e68a00939606960d74a521391272e36947d2113421a82be4a5384bc0bf623b87a98da7288e51245d094b1⟩,
⟨5303,0xd6488841e00de06e03581a808b04001e40b0037,17,0x120d0fe63d38480080523b65174a3114611b6036bc4770f531b4e516ca2b0db3⟩,
⟨5303,0x4ce22107803841bc0dc06c835015009904581e40e2021,34,0x3f41349155651c49630f3f296652d81148805132a19e45c3897028b05170a5b8db0050e516ca2b0db30bcc176c2ec913411dc3d4c6d387c515263cf47a00f37⟩,
⟨5297,0xe104f8264116021,57,0x14b60d6a08a433c897028b04b24a2e147128c22f945f314b72396473079b8f401dc03444a5a0d2f1a4c52d4a5894b2050e36746cf0db3186831a879787c51e044e189cc137c27320d2c1ae94a427224e5c6d28fa42268435057c94a7097817ec4770f531b4e511ca248ba1⟩,
⟨5300,0x1b23d37668833019004c825812208b044012406e021,19,0x1ad45d194b60452396833c8d10296836c01438d9d1b3c44d07a98da70bf64b24a38946a⟩,
⟨5300,0x1b23d37668833019004c825812208b039012406e021,13,0xb180d681acca5b06791ac00978a5a0db0170e4b24a38946a⟩,
⟨2977,0x4f8264116021,51,0x2f984028e5a1e702a4c6880d2f1ac225c0a5a145c15ea2b50a338b8715e82bcca58834b06ba52909be138627224e649cc13971b4a3c087d210d40f8a2be4a53944728922e8425e0db018d436746cf145b28ac36cc2fd85e611dc44d07a98da7⟩,
⟨2,0xd3703801620910458180042019,37,0x1f10c30065c0c88174000403a433c8ba31ca2396814385db0bc0176489a08ee0f8a488c7a98da725924b58a38946a16fc2ee056a146715e8516ca2b0db315b231a86d80b87⟩,
⟨401,0x6c8c1d408003901c40d40580280124060008,10,0x4a3873b043e264058c14ae25ea4cfca38946a⟩,
⟨2,0x6a703200e004f8244116021,58,0xe284470802309829187c8174606444b80a351af409786d00d101b4436742fd85e60bb617643e290d5170e15407c185e822682a4c23788ee1b60164056a146718d44a88a38946a15e8516ca2b0db3000417e486a12231b3c3ea47a98da708c8512482f8dab1b5836b45d09458⟩,
⟨2,0x35380e004f8244116021,37,0xe81240e3b9078b8dbe1b7036906fc9391272c4df09bd137900042b647c185f90bd0512482f945818d436b06d68dab1b4436746cf08ee226817ec5d08fa921a8488c7a98da7⟩,
⟨5287,0x6441e40be050027c13a08b,20,0x1d02481c7720f171b7c36e06d20df927224e589be137a26f236886ce8d9e1f0644d07a98da7⟩,
⟨5297,0x8a01b60be050027c13a08b,11,0x481c6df0df927264e646ce8d9e1f0644d07a98da7⟩,
⟨5300,0xd91e9bc1fc0f0075033810006102f013c07c030,3,0x2808a518ba3⟩,
⟨5301,0xe006f836c14c0a404f8244116021,56,0x182a34407e991d51cc83ed86d00e5a29684f109ca09fc1b7c3eb09038fb2159a36c06350d9d0bcc17802ec90d528c23e0c89a0db2289217e486a12231b3c529c939136a275652c4227053708f82bd4a2e945b28ac36cca2e000211dc512836b0ba11f523d4c6d385fb⟩,
⟨2064,0x36a1b23d37899c35019c0c806202f00f10530290130091045819c0c2021,19,0x30547320fd31b40344040810fd18d436746cf05fb0bcc23b83e290d521a844d07a98da7⟩,
⟨2064,0x38013e09704a8244116021,70,0x5a9073b0e7e27644e58ba310202c804430c0813843e387c30dbe27224e5c6fc94b527564da8a5891db1dc83b946ce85e60bbc1764a30933f26984d64a3894621f0644d06d90b7e170c51242fc8d9e1b602ee05e394a7089c14dc23e0af528ba516ca2b0db311dc512836b0ba124e451700010fa90bf63c3040e07c521a8488c7a98da7⟩,
⟨5301,0x78038014809f04b8244116021,69,0x9c2110c3980604106c165c457c8f491ed23d439f8a5a8ec81b5636886d785e60bbc4354a30935928e251885bf0b86289217e46d80bb8178e49c8786081c103a43503e2922327244f609f09410272637e49cb13901b7020407c1844e0a6e11f057a945d28b651586d9945c000423b8a2506d6174244d06ce85fb1f523d4c6cf0da7⟩,
⟨5303,0x36fdb23d37889438019007202f81780b8053029412208b03881a80c2021,21,0x971295228d412f0c231f6c36806880e511fc848c46d80c6a1b5636886ce8d9e22683d4c6d385fb⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨5301,0x3c01c009f04b8244116021,75,0x39e88a1097117cc26483a0873d140428304fe0fae1f6430303ed8b20168452dca5a8ba31b6036882f305e00bb24354a308bb8178e4cfc9b0147128c42e186d914490bf2529c939082010381f1486a122327244e549e21394159a37e49cb13901b7020407c1844e0a6e11f057a945d28b651586d9945c000423b8a2506d6174244d06ce85fb1f523d4c6cf0da7⟩,
⟨2064,0x1c009f04b8244116021,48,0x13122f984b8913e0f9239907db0da01cb452d49e213941b7020406d80d9d0bb61f1486a94611f0644d06d914490bf243509118d9e294e113829b847c15ea5174a2d94561b6623b8a2506d6174249c8a2e00021f523d4c6d385fb⟩,
⟨4349,0x6c8f4de1c00ce06401e40f105f02f0170091045818406e021,16,0x13122f984b8913e0f9239907db0da021fa36c02fd85db11dc44d07a98da7⟩,
⟨5289,0x34de19008082441160710350184092021,12,0x4bc3440a5489231b3a367847711341ea6369c2fd897a⟩,
⟨5301,0x19d10588244116028,13,0x71a0cac1c8437c086a0d0036b06d68dab1ca244d07a98da7⟩,
⟨5289,0x33a21c00c804a017c0bc05c0244116071030812406e021,13,0x14b604521b1ca5a8fb629520a1c89a0f531b4e17ec5c30db2⟩,
⟨5303,0x6a774de190064824411607103500dc052021,28,0x164028304eb89fc13841cec39e8e621cc228d4688825e296c1b1c6ce8d9e0bf617982ec913411dc3d4c6d392c9267e51c4a31145c⟩,
⟨2,0xe004f8244116021,52,0x1ace368068814b5296e25c4a548ba321fa4f109c8939a272e37d040814a71b642e187c19449089c17e429b847c25922bd4a38945d28c449c8a30945c000436c06ce8d9e28941b58477145b28ac36cc2fd8ba11f521f1486a90d4244644d07a98da7⟩,
⟨2064,0x98048022c0c2021,9,0x34b08c40db423e144a0dac23b87a98da7⟩,
⟨2,0x70027c116021,16,0x6aa0d2c23214472892417c5798810000436b06d68dab11dc3d4c6d38ba1⟩,
⟨4349,0x19a204c0240082021,4,0x6aa0d2c2321447⟩,
⟨2071,0xdbf6d436461010708304100037,3,0x2f9840b913a⟩,
⟨5289,0x3649ac9080038416e0b0050027c13a08b,16,0x1b7c3e309c88f0c278230987db0c6a1b44367486a8fa41f0644d07a98da7⟩,
⟨5304,0x67019209f04e8240116021,57,0xa0c0e7e2c804ec888b13f82e8c8bf9183146a52aca009396138437e88c48c081f0e3e307c80ac21dc836f86dc0d9d1b3c17ec2ef05d921a82d3c99f935928e2516840b946128b851605bf0db0170c51646d9144921fa1f1457c8810174200082f308ee1f0644d07a98da7⟩,
⟨5305,0x19209f048022c042019,69,0x4a20fb0202c6040a6217cc443c73f10eb220030307d888201b5437e86d49435184250ac9cb139527284e40a5c0c6a1b5836b46d10d9e28b651586d985fb0bbc178086a8fa421a851c4a2d1272102e5184a2e145816fc36c05c314591b64512487e87c515f220405d080020bcc3e0c293834b06aa11ac477144a0dac44d07a98da7⟩,
⟨5306,0x3757b2307f03f011608003c81a8092037,7,0x263040a07e41b6023b87a98da7⟩,
⟨5307,0x33a09f048022c042019,62,0x87a0e8523d82f98a5d110f1cfc44007d888201b5437e86d49435284e3084a15939627284e489c80c6a1b5836b46d10d9e0bf643547d210d428b449c840b946128b851605bf0db0170c51643e28af9102000082f30f830a4e0d2c1aa846b28941b5889a0971297236c8a2490fd174223b87a98da7⟩,
⟨5308,0xfc04001f20f4070835c1700b7,3,0x43d087111f0⟩,
⟨5305,0x9f048022c042019,48,0x9361f905f314bc284e4e606fd0f8c1dd836f86dc14bb12e252e47c18527069611ac1aa8d9d1b3c512836b05fb21aa43505a7881728c25170a2c0b7e1b602e18a2c8db2289243f43e28af910202e8400105e611dc44d07a98da7⟩,
⟨5304,0x1ae09f048022c0f2021,55,0x2fec44710da17a052e860409711f202b08a5c0dbe28764e449cd13971f5e37e86ce8d9e0bf617787d210d426b251c4a2d081728c25170a2c0b7e1b602e18a2c8db2289243f43e28af9102000082f30f83089c0d741a5846211dc52e4a2506d6174244d07a98da7⟩,
⟨5304,0x9f048022c0f2021,65,0x118315d425c454994ba10162e8c88787f21cfc44006060fb1159a36a86d49402286a50ac9cb139127284e406d40f8c297036b46d105fb21a82d3c939134c26c051c4a2d081728c25170a2c0b7e1b602e18a2c8db2289243f43e28af9102000082f30f83089c0d741a5846211dc52e4a2506d6174244d07a98da7⟩,
⟨5306,0x1b24d6484001f20e106b02dc14009f04e8240116037,24,0x21e847b07428e7e1f6220806d4942718424e589c913901b503e306350dac1b4443547d212721f0644d07a98da7⟩,
⟨5304,0x4f8240116021,46,0x77614bc1b70509c9c89398272e37e8a5d0be629703e0c227035d06961188a5c881728c22df8a2e145928b036c85c30b4f289243f486a90d40f8a2be44080db01b3a3678a2506d60bf6179847711341ea6369c5d08002⟩,
⟨5305,0xd9184001f20e106b82dc13e08b,24,0x185a45d481b0ef723f6509c9d213b61df84e6087111f01e183ebc6fd11f81b6031a86d60d9e1f4844d07a98da7⟩,
⟨5306,0xdd587f83f010007c83d81bc0d8067033017c08b03881a00a0021,19,0x269c4ec94ad1810448089b94561b661cec5ce073d0bcc176489a08ee1ea6369c99f9471⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨5306,0x6c8c33e10006f036016e09f04581e00c0021,53,0xb18120a2d585a110fe181848c087490e629742e5c5c0873b0e7a2b087348e67146a2db85770aeb21c82f886d685e60bb223b886a8fa422683d4c6d3933f28e251a85f3142c28644e5ca13939828764e68a009396174652c89be1399000452e02fd8db0⟩,
⟨5307,0x67c1a00c8050026012208b,14,0x7288c151b4034446350d9d1b3c44d07a98da726d24e609be1399⟩,
⟨5309,0x364622107c83dc1bc0dc06b035019c0b704581c406e021,32,0x178e27ec58c0a0a115c1f704558bfb1e9c22b05a10c0c246039fc87490e617b449b86d80da21b5e51586d985e60bc044d04770f531b4e4d80a38946a⟩,
⟨5310,0x1fc0fd07e03d810007f03f41f20f6078033016e08b,9,0x123720ce43a087f0dad1b5644d07a98da7⟩,
⟨5310,0x36462210fc04001fc0f907b03c01bc0dc06b035019c0cc05b822c0a0021,28,0x16dc52b487a89fb24da476c73f8f4e1b6252f86d10daf28ac36cc2f305d911dc435489a0f531b4e519ca35140e285850c85d18db0⟩,
⟨5306,0x364619f080037816e09f04581e006e021,60,0x13822f1c4ec8b1818102cc85c0120d16b81cfc39e8e7f210e2e709379120224452f8a5e8e691cce472c51a94bb23ca462ca5d0dac1b4451586d985e60bb223b85d08fa422683d4c6d3933f28e251a858b082a29722f989cb942727305058a1d939a174652c89be1399000452e02fd8db0⟩,
⟨5309,0x1b230fc0670320188080037c1a20b704f822c0f0021,38,0x6df09210bd03440a248c1520be40d85f114a3239c398c8e60a351b6031a86d60dad1b5636746cf05e60bc017644770ba121aa44d07a98da717cc52c8a5c05fb159a3ecc7d68002⟩,
⟨5306,0x1b230cf840016e09f04581e006e021,24,0x232843905f1118b297652f4a5d137c284e4da49c8939927304e5c6d805fb17420008a5c10d522683d4c6d38be6⟩,
⟨5309,0x6c8c4421f808003d81b40d806b02e0124078,5,0x11ec1cfe43d05f10be6⟩,
⟨5310,0x1b2311083e41be0d906b027c116021,24,0x1b7c3e0c2f4144920be516493a8e7f23fa47946d60dad1b5636886ce88ee22683d4c6d385fb17423ec40011391⟩,
⟨5311,0x6c8c44210007983c017808b03501980b8021,17,0x88b18102c608330bc31b5617982ef08ee22683d4c6d3935928e251a85d18db0⟩,
⟨5310,0x6c8c44210007b037c1ac0d005c027c11607f03c018006e021,40,0x1630222c4828c0823d039fca5f87db158424845d18aea1b4052c8a02937e285250a8a5e94be1b6036882fd85de29704d645f30acd1f6222b400105e60bc044d04770f531b4e4d80a38946a⟩,
⟨5310,0x1b23080034016e09f04581e006e021,36,0x232843905f1118b182a39446d00d11284c4da09bd14be1b6031a86ce8d9e174252e086a8b16105452e45f30da9181836a8001146a10403690a5d05fb1f4844d07a98da7⟩,
⟨5306,0xd91840016e09f04581e006e021,46,0x8f60e7e21e82f88a139392272036a07c185e82892417ca5191ce1cda473051a94be10403eb47d88acd1b4836a86d494ba29722f986d80dac1b5a36ac6d105fb0bcc17802ec88ee17420008a5c10d51f4844d07a98da7⟩,
⟨5310,0x3756100078837c16e09f04581e406e021,30,0x40a0b6e223042a87db141d27884df4a590e6d1cb417eca5c10d51f482e7045488150bc0179847711341ea6369c6060fb300044d80a388acd⟩,
⟨5310,0xd9184001be0b704f822c06e021,25,0xb1812161f6c5d194be177822ac40a8c0c115a3ecc5668db00bcc178089a08ee1ea6369c001134c26c051c4a3514ba⟩,
⟨5311,0xd9184001fc0b704f822c06e021,51,0x1b2833c88141ca23e407a205e82892417ca2c8b7e0e5a28d45770aeb152620143f98c0c1b5836b46d585e60bb223b85d090d5267e4d30a38946a162c20a8a5d1401272c2e8ca59137c273237e4a5f0fa422683d4c6cf0da7000452e02fd8db0⟩,
⟨5312,0x1b2307e022c0f2071035017006e021,18,0x4270b5310242c604458905181036c02f305db0bbc23b889a0f531b4e4d64a38946a⟩,
⟨5313,0x44a1fe0f704001fe0f006f03601ae0ce05f02dc15c09f,6,0x8bb108722403bf08718f0c⟩,
⟨5311,0xd91840016e09f04581a806e021,44,0x1cfe419888c14c123d04820a600ac21cd22bb85758a93100a36b06d58da20bcc23b858b082a29744e5c9cc141628764e68a009396174652c89be13991bf252f87d211341ea636786d38002297017ec6d814bf⟩,
⟨5306,0x6c8c2000b704f822c06e021,40,0x66c3ed836511180e8621a84868b8117001ca83828878297e2e8ca5913c426f84e689cc8df9297c52e86d80dad1b3c17ec2f305d911dc00081d214b821aa3e9089a0f531b4e4cfca38946a⟩,
⟨5289,0x364610005b827c116021,46,0xa518fad1b5436a49cb13901b503e30a5c8be629422e8c72d14a928b851606d90f83289211382f685f10bee17e429b847c15f21f14a5d0db01b3c512836b05fb0bcc17802ec88ee17420008a5c0fa422683d4c6d39467⟩,
⟨5289,0x1b2305b827c116021,37,0xb64115c22445de0b1816a62ccc40a88140f8a2be42f8890d12002f405d18be61818302089c913a227844eca54936026b251c4a350db00bcc17782f0113411dc3d4c6d38002⟩,
⟨5306,0x8083841a20be050027c13a08b,11,0x4e449cb8da81bf2473c8e80d9e1f0644d07a98da7⟩,
⟨5297,0x6c883220be050027c13a08b,9,0x11da23f047aca5894a726f8516ca2b0db3⟩,
⟨5310,0x1b2207082dc1600a004f827412208b,31,0x47687d88ee41e183d102918c26297436806350da21b3a516ca2b0db321aa512482f945828b851846d58dac1b5a15407c194b11f4844d07a98da7⟩,
⟨5311,0x3841b60be050027c13a08b,11,0x4e449cb8da81bf23e347d88d9e1f0644d07a98da7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨5295,0x1fc0fc078022c0f206a02f014009e04901b80a4042019,17,0x14af0d5a126c5f68db018d4516ca2b0db30bcc176c47711341ea6369c1148287⟩,
⟨5314,0x7e02000f907b03601aa0b8,2,0x87a11ec⟩,
⟨5295,0x1aa0d105b827c116021,70,0x35a94ad16e42f94a6114af104047305668f8b220036906d50da9286a509ca15939627284e489c80dc01f1236c06ce8c3418d417982ec90d5170e11907c187c515f217e46cf14b22962248c33f8e51297c52fc2f4144920be51606d58dac1b5a2e844770fa422683d4c6d385fb146a25c0731945c13f639a400114b828c252a4a2b0db3⟩,
⟨5315,0x1a9c07f03f01f00c804581c40a004f01b80a4042019,25,0x134910142ee496312c917ca12dc5e314b6295a1ad461a0c6a28b651582f305d9226823b87a98da7045225c06d98287⟩,
⟨5295,0xd105b827c116021,71,0x126c5b906ad29865304a5e0f9023963bb06df0db828765058a13939127344e649cc13971f5e37e88ed14af13f625c07348e63146a36c06ce8c3418d4516ca2b0db30bcc176c86a8b8708c83e0c3e28af90bf23678a5914b1124619fc72894be297052fc2f4144920be5160a2e1461295236ac6d60dad174223b87d211341ea6369c00105fb⟩,
⟨5313,0x1b2208003841bc0da06802f814009f04c0244116060,11,0x2bac577940129764e586fc8da71b3c516ca2b0db3⟩,
⟨5289,0x5b827c116021,46,0x5778aea182a50089b49391272437007c491da1f5e530468894af297e394449194be29623e0c2fc85e82892417ca2c145c28c252a47d20c6a1b5836b46d58d9d1b3c23b889a0f531b4e516ca2b0db30bf62e8400114b8⟩,
⟨5295,0x6f827c116021,34,0x9be1393296436a0a518b121f5a3ecc6d805fb0bcc17802ec94b80bee17b40010f83089c14dca2506d6226836c8a24846408f82be486a14a911dc3d4c6d38ba1⟩,
⟨5297,0xce827c116021,34,0x7348da029463e9c49114b21bf24df09cb1393272036c06cf05fb0bcc17802ec9134297017dc2f680021b645124232047c15f24350a5488ee1ea6369c5d094af⟩,
⟨5276,0xc8027c116021,41,0x149c12442e8c6d014b21b6052e07738db8161e2c30604145a17cc52887c80dbe296217ec7c191341b3a113829b944a0dac0008a30945c28b036c8a24846408f82be486a14a911dc3d4c6d38ba1⟩,
⟨2,0x27c116021,45,0xf1821e837d4a13939626f64de4a4e0be629443e307c80b0f16263bb07738dbe1b7052c4a57946128b851606d90b4f1f06512422704640a6e11f057c90d4295200085d08d9d1b3c512836b08ee22683d4c6d385fb⟩,
⟨2977,0xce022c0c2021,11,0x52902b285370ad411f036b08ee1ea6369c2fd8002⟩,
⟨5276,0x36a1a9d0fc05c01f20e907083601a20c104882000e2030,10,0x5060b4713f81cec39e8e69146a5184a2e0b6e⟩,
⟨5282,0xdd5ed4353a1f807c83a41c20df06c030410007102800f806e030,15,0x47104fe0c0c14181f6c5a3873b0e7a5184a2e133f26c051c45b70acd⟩,
⟨5282,0x3649a6f0c883e41c20d8048822c0d4021,47,0x476c8e00ae013f827084bb89752944481c5750aeb293825c45b7919421ca2fb42fd85e00bb2509c9bd940426f843505e21272267e51c4a2d081728c25170a2c0b7e28b236c03e28af917424e449bd05e611dc44d07a98da7⟩,
⟨5289,0x19d1070837c1ba08b03c81c406e021,25,0x11db23e647a060614c00fe423b87a98da7169e2df8a2c8db0170c5184a2e145826984d80a38945a1b642b345611207⟩,
⟨5295,0xda869bc3220e106e83601aa099048822c0f2021,44,0x10242ca042709d8131822344b88bd01ac2270860414a81a502b808f40ee00bf6176c2ef138626f650109be10d521a84d64a38945a102e5184a2e145828b21f1457c8ba127224de82f308ee22683d4c6d38ac2⟩,
⟨5297,0xd3786441c20df06c035c13209104581e40d4021,40,0x16882134506898c115225c440188151ac227f06060d2f238047cc78b92531b6017ec2f305db0bc044d0477138626f61f1457c8ba127224de87a98da728c25170a2c134c26c051c4a2d0acd⟩,
⟨5304,0x19107083601aa099048822c04201d,53,0x5432980261888c0ba312e2200c7db0e6d1acc358440f8aea138434a076094af15c03b802fd938626f64f109be940426f8435486a081716fc51646d807c515f22e849c8937a0bcc44d05f314a2170c2d3ca30945c28b036c82b3852a11dc3d4c6d38002⟩,
⟨5297,0xd9269bc3220e106f83601a8099048822c0d4021,36,0x174639b43f90aea1818481c90511db29622b342fd940426f84d309b0147128b4205c5bf14591b601f1457c8ba127224de82f308ee22683d4c6d38be629445184a2e1458⟩,
⟨5304,0xc883841b0099048822c04201d,57,0x112021c643745ce0a41295a1d044c6097f0fc627f05d18971100639a47368e63146a2baca5894b817cc52882fd85d9286e4de4a02137c21a82d3c99f934c28e2516840b946128b851605bf14591b6436c05c305670a5400083e28af917424e449bd05e611dc44d07a98da7⟩,
⟨5304,0x3344191070822c042018,30,0x4018be61e6e3d0054994b828c25170a2c0db2170c159c1a5852a06ba529023205fb0bcc23b889a00020f8a2be45d0939126f43d4c6d39447⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨5304,0x19a20c88384116021,63,0x42a48cb0b971cda25c4a5a888d1746126c2428bd0298052a05f314bc102e4d647c6146116fc51c4a2e0c0828b25168a2c0f9015843bb06d90b86169e36f86dc0f830ace43f42f38470097852e06d80d9d0dac17ec2f305de11dc0008a13937b283a4df43e290d521a82be45d0939126f444d07a98da7⟩,
⟨5313,0x6441c209d048822c0f2021,60,0x2110470086e90a5215a2bac7db0b971cda39684468ba315262f40a6014a818103e307c80ac21b7c3e0c6d60d9d0bf61778a099379278850749be940426f8435486a0b4f26b251c4a2d081728c25170a2c0b7e28b236c86d80b86289252e03e28af917424e449bd05e611dc44d07a98da7⟩,
⟨5315,0x34de0ea070834412208003c81a80b2030,23,0x2c604eb8a0c0e761d044c609fc13842e8c4b88e691cce39b47318a3517885164a30945c28b04cfca38945a⟩,
⟨5295,0x6441c209104581e40b2021,36,0x295e52c45750aeb29862a4c2fd85d928084df05a7881728c25170a2c0b7e28b236c86d80b86289252e03e28af917424e449bd05e62268179ca6088ee1ea6369c00106d6⟩,
⟨5295,0x3220e1048822c0f2021,45,0x12071a682ba857591961ac23cdc7368803100a52bc2f394c10dac17ec001137e270c4deca02137c21aa4350939081728c25170a2c0b7e28b236c86d80b86289252e03e28af917424e449bd05e611dc44d07a98da7⟩,
⟨5297,0x32ee19c050022c038018,11,0x36e076f0f830a4e11886ce944a0dac44d07a98da7⟩,
⟨5282,0xc88384116021,33,0xdbe1f063e302f391f01e8052885f314af069652c4a30945c28b011c01b1852a1b642e185a78565289252e09c8937a1b3a1b5847711341ea6369c2fd8002⟩,
⟨5295,0x67443380f00708274116021,53,0x10dc23e643746060aa6286e28eca128a6117f652f0a4f8ab017cc2764a600a791746205c9ac8f8c28c22df8604147113845170a2c945a28b036c85c30b4f1b6017984770ee71dd836e05610f901f0e36f82fd8f83226836743e290d415f22e847a98da7⟩,
⟨5304,0x19d004f0260082021,4,0x8e011902b39449⟩,
⟨5312,0x3757b24d4e87e02000f907083741700b704e82000e2041,13,0x149f17ac2764a5e09c218103e307c38f90158451709ac9471⟩,
⟨5276,0x36a1a9d0fc07802e010007c83841b80d806082dc14009104001c40c0030,5,0x149c15d44394a30945c⟩,
⟨5313,0x67443200a0048822c092009,7,0x52d4688022904bc0a1c6ce8d9e⟩,
⟨5276,0x3e41c2098048822c0c0021,52,0x238427f05768977146a52c0a6089711d0a462c549949c298036882ec8b4f2720509c9c91402272252bc2f386d624e44cfca38945a174652c8a5105fb102e1f145bf14591b602e18a30945c28b036c8a5c00020bcc23b886a90d415f244d07a98da7⟩,
⟨5312,0x1c2098048822c042019,31,0x3680a6194b5100a12145f3149c0f8a2be423e05e60bb244d0a5914a20bf651c4a2d0b7e28b236c05c3146128b851606d914b8000423b87a98da7⟩,
⟨5276,0xe104c0244116021,40,0x29522ba857594c31526201440b8be60f8a527057c856a0aca1190a600ba328c250085bf145c27225164a2c14af1b642e18a5c05e71b601b582f305d9226823b87a98da7000452c8a5105fb⟩,
⟨5289,0xd37822c0e206a01b80a4042008,5,0x14b60d8e4b24a38945a⟩,
⟨5295,0x67443200a004c8244116028,13,0x71a0cae1c8437c086a0d0036d0a5a8dac1b5a36ac6ce8d9e⟩,
⟨5289,0x1a6f0c8024411607103500dc052021,6,0x1148971295252dc1439458⟩,
⟨5281,0x69bf3a20e1048822c0d4021,40,0x12e252c06b0825e1a503d009c30be61dbc4e48a5085290aca2e842f685f10a6e15a857c87c5295252bc36b05e60bb223b80010f2f293844d07a98da717465184a2e1458296452882fd8db0⟩,
⟨5303,0xcc03841920b80500264128091,3,0x34a06b08f37⟩,
⟨5312,0x1b2307803a81c20d904c82000d4037,4,0x17cc20147a00a93⟩,
⟨5281,0x34de0e1048822c0d4021,50,0x6b30d2815d43e307db0f05103e3b04a60140227884e1840b939127284e4876f0f8321a81f14a52052915f214a82b50567289252845bf0db00bcc23b800114b2294417ec25e0f2f293844d07a98da728b25184a2e945c28b0516ca2b0db3⟩,
⟨5281,0x1a6f0708244116021,29,0xd111ac228d44b8873f0e722e045c014a117464cfca30947128b85168a2c0db01b3a36782f305d9226823b87a98da7296452882fd949c⟩,
⟨5313,0x1b230708244116021,49,0xbc728b82c604b806c20d6a1b14a5b067f1ac009789648d2828e253005d1946a1b6036cc2f314b229442e1c3e28af90ad452dc9c31392294812f076f05290a54159c00108ee2892417ca508dab1b5836b479791341ea6369ca4e05fb⟩,
⟨5316,0x37adba90be03841ba09d04001c40ca03c,4,0x180e222c7c80ac2⟩,
⟨5317,0x3c019007083701b00d00500244116060,7,0x248c5750da011dc44d07a98da7⟩,
⟨5316,0x6f582f8170070836012208b03881a00ca021,40,0x13ae270439d8e67146a5314a6205e60bbc176489a14a20ad414a4a011391294814a82b3800211dc3d4c6d3944920be52846d58dac1b5a12f0a4e05fb28c253045dc8bc628e2516ca2b0db3⟩,
⟨5318,0x6b23536170070834412208003881a00ce030,5,0xa0c13f61cf47348a35⟩,
⟨5316,0x37ac17c0b803841b009104581c40d0021,56,0x1cfc3e347c494c5298c2c9ca620f051d82368861a0c6a0bcc1764a510f2f2268435057c856a1dbc14a49c81386272450089c894a40a54159c00108ee1ea6369ca24905f1b5636b06d684bc293817eca3094c116fa49b09388b7e28e051c4a2d94561b6636c05c394a1⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨5316,0x1c209104582240e2021,61,0xbe50fec3d0054994c416fa49b09388b7e28e04d2499d935428e24b1896292c4259252d835a8db0186831a8a2d94560bcc2e1c3e28af90ad425c0a2e1461298252dc9c31392294812f076f05290a54159c00108ee2892417c79791341ea6369c2fd8db304bc19fc6b0149c1b5636b0a508dad⟩,
⟨5316,0xe1048822c112021,57,0x8201d8247ec7a0113a16e41ad85b714b6259251c45d294c40cfe358012f0db0186831a8a2d9456296452885c387c521a82be42b5142712e05170a3094c1296e4e189c914a409783b78294852a0ace0008477144920be52846d58dac1b5a3cbc89a0f531b4e52702fd8db3⟩,
⟨5299,0x26707c03c01160700350124052021,20,0xd9252cca388b72174a36c061a0c6a28b651586d985e60bb6176489a08ee1ea6369c1148287⟩,
⟨5276,0x708244116021,58,0x3f4134928e24b1896494b60d6a52cc1148aab0cfe3cfc7a00a931ca234a068814c412e05170a3094c1296e4e189c90ede0f8a52902948af90a5415a82b3944920be2e1ca508f2f09785270a590dac1b5a36ac1438d9d1b3c516ca2b0db30bf6179847711341ea6369c00114a2⟩,
⟨5281,0x19d004f0240082021,5,0x34b06c6511c2b39449⟩,
⟨5282,0x34de0e104001c40d406102480c0042008,3,0x52c02f685f1⟩,
⟨5299,0x3841160710300144092021,40,0x28042ba89c894c01f0e52c4231052708e014a82b2944713840d2c4ba839a146a512836b05fb175e205c3e28af916fc51646d80b8628c25170a2c0db22942527000105e611dc44d07a98da7⟩,
⟨5313,0xe106c0320116071030014004201f,72,0x169640145060b9c186027f03a091bc17cc2bb85750d73206c3e307db0c1410383c14410081f1a503b04a0113c4284e4da49c313cc1dbc3e0c9c8939427244e4029394b108c40d2c23803630a5431a8a2506d60bf617645a79272267e51c4a2d08170f8a2df8a2c8db0170c5184a2e14581b645284a4e00020bcc23b886a90d415f244d07a98da7⟩,
⟨5316,0x1c208b0388124042008,78,0x5a5900514182e7061809fc0e8246f05f30aee15d435cc81b0f8c1f6c305040e0f051040207c6940ec128044f10a139369270c4f309c8939427244e4076f0f83294814a41ae84bc069643f4a23856529822a4ca5814b321aa205c86a07c515f2528863506d60bf617982ec9134169e2df8a2c8db0170c5184939145c28b04cfca38945a1b645284a4e000211dc3d4c6d38998⟩,
⟨5299,0xe104581c4092021,33,0x14c029821f14a598af90ad415942311447069608f811394c4133036c0143944828941b582f31134170c5184a2e14581b645284a4e000211dc3d4c6d38baf⟩,
⟨5313,0x3841920b8045822004201f,19,0x4e1869413921dbc3cdca58852708c40d2c23803630a54512836b08ee1ea6369c2fd949c⟩,
⟨5313,0x1c20c905c022c110021,21,0x13861a504e4876f14a40a520d7479b84bc069643f4a23856529821b584770f531b4e17ec001149c⟩,
⟨2064,0x5c8240116021,8,0x15f2435040810d51e5e44d07a98da7⟩,
⟨5316,0x4c0240116021,12,0x8c40d2c23803630aca43f4a2506d611dc3d4c6d38002⟩,
⟨5318,0xe104581c404201f,52,0x103e3ed87140ec127884ec49c3139427264e4876f0f83102e52c429390d40f8a0d2c57c83630a5415a86d60dab28941b582fd85e622682df8a2c8db0170c5184a2e145809782ebc79b8d6c298853044080971296636c8a50949c000423b87a98da7⟩,
⟨5299,0x70822c0e2021,53,0x81f1f6c38a076093c427624e1840b939427264e4876f0f8321a81f14a52052915f20d741b6834b288e1594a630d6c1e6e53044b894b3175e36b06d586d60bf6179889a0b7e28b236c05c3146128b851606d914a1000423b87a98da7102012f0a62149c⟩,
⟨5313,0x6c935921e00e006603100f107083601700a004e8264116060,17,0xaea29583e307db0f05103e34a076091390f8a435057c8f8322683d4c6d38ede⟩,
⟨5318,0xcd10384116021,44,0x17cc200c79b8f4015265304a0113c426d24e189c8939427241f14a52052915f20d741b6834b288e17ec2f31134169e204025e14c416ec51a0a30945c28b036c0a2c8db2170c5284a4e000211dc3d4c6d394b3⟩,
⟨2064,0x384116021,48,0x17cc200c79b8f4015265304a0113c426d24e189c89394272452c429387c506962be41b1852a0ad41594a630b76296612f0a62081028d05184a2e145928b036c85c30b4f294252706d8144a0dac17ec2f308ee22683d4c6d38002⟩,
⟨5276,0x240116021,14,0xa238565069615a81b68af31b64528436b08ee1ea6369c0010810⟩,
⟨2977,0x22c0c2021,47,0x2c8035a06b3296c25c412f0e641a201c2472d0ba325925184a54947128b852bca2d145826f83e0c2320db2170c4e4c29485650ace2e8429b856a08f836c06ce8d9e0dac23b889a05fb00041f1491188101ea6369c1d2149c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨5289,0x3c4116021,58,0x59406b40d6652d84b8025e0cfe39906880db40e1239686ce8d9e0f8a488c1d2149c2970517057a92c928e251a85bf0bb815a8519c57a145b28ac36cc56c8c6a1b602e1c7c1852922684df09c994a40a545124238056720be2bcc5d088101b5636b06d6800211dc3d4c6d385fb⟩,
⟨5299,0x58022c092021,48,0x296c1ad412f067f1a2036d06ce8d9e0f8a488ca4e14b8259251c4a35137c27265290295144908e0159c82f8dab1b5836b400108ee1ea6369c2fd8b76295236c0a340b8715e62ee056a146715e8516ca2b0db315b22e844080c6a⟩,
⟨5289,0x22c092021,36,0x296c08a435a867f1ca252cc6d60dad1b560a1c89a07c524463d4c6d3949c259251c4a350b76295236c0a340b8715e62ee056a146715e8516ca2b0db315b22e844080c6a⟩,
⟨2,0x116021,55,0x2f98353867f1e702a4c7288d281a2035844b814a926f84e189c993921dbc5290294945c08e014a856a0af52970159ca24946720be2e1c57a0af31742527086a90d40f8a488c40800020bcc17ec6d80c6a1b5836b46d58d9d1b3c23b889a0f531b4e516ca2b0db3⟩,
⟨2064,0x6c8c1f00f004581a80b0037,8,0x100a24445f30ba31b6023b87a98da7⟩,
⟨2977,0x7c03c01c008b04001840bc05a02c014006e029,18,0x36507e817ca2e949a4147126444c982e48c3418d423b87a98da728b651586d98002⟩,
⟨5276,0x34dc0f007003381920b8050026411608802800dc05201c,41,0xb72120c241c5d08586155627ec8ed0af428c2204079c0f341e662a4c2b38d28294a4e189cb139227203b78a5205291b6030d063508ee1ea6369ca2d94561b662e1ca24905f1b5636b06d684bc⟩,
⟨5289,0x1f00f004582040d4061,9,0xb72120c241c6d80c3418d423b87a98da7⟩,
⟨5299,0xd9103c01c00d9064826411606a02e014006e029,26,0x36507e817ca2e949a4147126444c982e414a91556476879c0f341e662a4c61a0c6a11dc3d4c6d3800215e8516ca2b0db3⟩,
⟨5302,0xb802000e2068032814009a030,2,0x4eb873b⟩,
⟨5316,0x36016e0b104f8264116088,11,0x4e1869793981e04369448d8922226823b87a98da7⟩,
⟨5318,0x38011608003081780b805001f00e006001d,8,0x26484b842e5853a11dc3d4c6d38002⟩,
⟨5318,0x3645a6e078038019c0cc06482c413208b044014006e029,44,0x5d205f80c5000101f04ad89579471174a2418a6305860aee159ca6214b30a8827ec4e08af428c20a1ca2d94561b6600085c3905f1b5636b06d687cc0ee8435091185402938248048d913411dc3d4c6d383ba⟩,
⟨5319,0x36460ff07003241620990458220102071,39,0x481c8911114241a3a087828ee01a5e34a0a191437271250a4a131425285444dc8748f3818102f9856c8912122224186350da2123624884908923124044d047710d424463d4c6d3946a⟩,
⟨5276,0xd3703441920b104c8244116037,42,0x4080f38152653102b385770b3e531c606059b25c651c45d1946a298c1500a4e10d4244639887308e63146a36c00010b8720be1f303ba091b124023b872d067f1ca244d07a98da71b5636b06d68d61⟩,
⟨5318,0xd91e74033c0e006482c413208b04401c4078037,18,0x2bb859f0ace531ca5287cc123644d0606059b25c651c400108ee1ea6369c3ba146a⟩,
⟨5319,0x33c0ff07082c413e08b,9,0xfb31bf2367848d8922226823b87a98da7⟩,
⟨5318,0xd91e7403f019e07803241620990458220078037,25,0x5b221a82f9857c8911120c167c2bb8567298e3cdca630c0c0b364b8ca388ba328d436c000107cc11dc3d4c6d38774⟩,
⟨5320,0x3757b220f003841b00d406802c412e08b03880f8078038,22,0x8ed0f17241030205758aea122424182cf92e328e2516ca2b0db300041dd048d8923226823b87a98da7⟩,
⟨5321,0x375423007f83c81c20c9058822c102071,16,0x21d643a486a0be515f224444830db0186831a84918920226823b87a98da7⟩,
⟨5322,0x8a02000f207083601a80d0050025c124060,6,0x74092071e2e2bac5751404⟩,
⟨5323,0x1b22d3708c04501fe0cf066032c0ff07083501a00c905882641160880388140078037,48,0xe7a2e705b711201a683c6078b91f2185420a858b14ca26784b802cf94c924e22df8a3814c80aee159ca638db018d43688a2d94561b6600085c3905f1b5636b06d687cc0ee824884918920280834bc79b891b11dc44d07a98da7⟩,
⟨1324,0xd9169b83220fe07903841bc0d806a03401920b104b822c11007103080dc03a014,51,0x137c54083c50fe04d205be852c17ca4b7c9360d540b3e532078a85771854159c5610df91f7c36c06cf0c3418d4516ca2b0db300042e1c82f8dab1b5836b43e60774123624884919134272c4dfc9bc940426f8150048308ee1ea6369c4150b16⟩,
⟨1324,0x6c8b4dc19107f03c81c20d806a03401920b104b822c11007103080dc03a014,12,0x1f623a046150f170a5831a86d1137c26fe4de44150b16⟩,
⟨5320,0xd916b1c1e60d4,3,0x47688fc120c⟩,
⟨5323,0x6c8b4dc19107083501a00c90588264116088038814006e014,34,0x29614cb26fc4e589bf943726f21500a52139126f4512482f8dab1b5836b425e14ca2990516ca2b0db31a5e4e189bd8f3726f8248c48d88ee22683d4c6d38da2⟩,
⟨5324,0x50011607f03080f006e030,8,0xb3e1f7848480020f9823b87a98da7⟩,
⟨5323,0x1a6e0708324162099048822c0a0037,63,0x52a42cf90ee0aee30a82b394c718185330971947110542e9458b14cb299453207700eec080234bca5b8f3718d43688a2d94561b6600085c387cc0ee8248c490137c26fe4e18a63054029484e449bd14490978509c9bd939626f23444a4e091b11dc36746cf0d611cb444d07a98da720be36ac6d60dad⟩,
⟨5325,0x36442280fc06602000f007003601700a004c822c11006a01f00f006e030,37,0xa820fe02df45f2926c174a4d20a3892df25c6167c55594a91d0243d0a640f0510403b807760d2f1a5036c06d10c3418d400083e608ee15e8516ca2b0db321a8488c7a98da7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨2977,0xd370324162099048822c0a0037,51,0x2e842c4054a0a9252a4a598f38152653342bb856715e85294a65945b28ac36cc5c387741246248033f8e5126f84e18a63054029484e449bd14490978509c9bd939626f23444a4e091b11dc36746cf0d611cb444d07a98da720be36ac6d60dad⟩,
⟨5299,0x6c8b4dc2280fc067833010007803801920b8050026411608801e00dc060029,38,0x36487e817ca4d20a3892df25c6167c55594a91d02532079c0f341e662a4ca6685770ace2bd0a528db01b4430d0635145b28ac36cc0010b8720be36ac6d60dad0f9823b87a98da7⟩,
⟨1324,0xd370324162099048822c0e2037,60,0x13e0459461509fb298e28082960c6a1b5e4dfc9f21461174210044150b1629945320a2d94561b663b80a5b8d2f1e6e3688a5994c60a8052909c8937a2892417c25e1427270c4dec9cb137926f83444a4e0d9d1b3c358433f8e511b5636b06d68e5a1240248c48d88ee22683d4c6d38774⟩,
⟨1324,0x69b81920b104c8244116037,58,0x2b394c70aee30302cf94cc25c651c45d2852c14565328a640ee01a5e52dc79b94b3174253182a014a4284e4e189c8939626f84dec9bd13791a2252706b084bc1b4436746cf145b28ac36cc001144920be1f303ba091b124624804770e5a0cfe394489a0f531b4e36ac6d60dad⟩,
⟨2544,0x19a208c0260116037014807c03a014,12,0x2014c0c201e6050e00083e608ee1ea6369c23203ba⟩,
⟨2544,0x66881e0098045818406e030014807c03a014,18,0x483059f174a4b84a3892a0254427c02bb945b28ac36cc00107cc0a8023b87a98da7⟩,
⟨2977,0x10e838417c0b6050027c13008b,9,0xc291f5e36906fc8da718d436789cb137f⟩,
⟨5276,0xdeb03f01e008b03501840b804d01f00e0060029,22,0x39d86c52678241097012de13b2168860389cb120c2ee45d28bc628e223b87a98da728b651586d98002⟩,
⟨5318,0xcd1046013008b01b80a403e014,11,0x4029818403b20a1c4770f531b4e000823203ba⟩,
⟨2544,0x1a6e0c883c01c20be05e028013008b03080dc060029,35,0x2704a31149c28e24a88a630f871f202b086df052913e015dc2b38ba107e84e449bd13791b3a51586d98b870f9823b87a98da708c8512482f8dab1b5836b44150b16⟩,
⟨5276,0xdeb03c01c20dd04e822c0d406101f00e0060029,9,0x9c129383e1c7c80ac228ac36cca311471⟩,
⟨5323,0x369d9a20e603701a00cd04c022c0e203701800a403e008,23,0x7641ff92a00c0a4b1c96202030d8418505968b9722c2252c4dc09b213d036746d78c3418d423b87a98da7⟩,
⟨5325,0x1baada76c843f010007283841920b804000f807003701800a402c008,9,0x20d082a2048363063217ca2c9c8750b42⟩,
⟨5276,0x1bd6d3704001e00e106803241780b804c022c0c203701800a403e008,47,0x4b2099f0203296c1b0830a0b2d299a272c4e094cb27c2509c9c993921b5052705be852924d8079c938890616fc2e94a31147028e236c061a0c6a28b651586d98b870f9815dc4770f531b4e109c232144920be36ac6d60dad⟩,
⟨5276,0xd3704001e00e106803241780b804c022c0c203701800a403e008,20,0x2064001a92c925445270213828700041f304770f531b4e1190a24905f1b5636b06d683ba⟩,
⟨5323,0x6f5f4dc0e1045818406e0300148064028008,28,0xe301ba443486f910e0167c21a81f101c00430546000103a0070c0c212e325924a886d60dad1b560a1c00107cc11dc3d4c6d383ba⟩,
⟨5325,0x369db2109401c40700300148064010005,5,0x6c2164e07ec072010c⟩,
⟨5326,0x1b4e094022c0e203701800a4032008,16,0x164e187036281f1041a065c00094cd050e30d063507cc11dc3d4c6d383ba⟩,
⟨2544,0xd3703841920b1048822c0c2037,77,0xe7b23ec464873d122b27364e609cb90ea155637d006b0a3a088e0004a4201f00386061095012c7299c2df4936127116fc2e94a35147028e2532c1fa142527202e842b3949c04bc34444f8082a162c36c06d102871b3a367861a0c6a28b651586d98002170e1f303ba091b12442484491892011dc396833f8e5122683d4c6d384640a58512482f8dab1b5836b473183ba⟩,
⟨5276,0x1bd6ce8050023010007903841b00d005f028013009104581c40c003701800a4010005,36,0x113c166c73f8c0b1f5e481c7d98aeb298a50049be1391272c4e649cb8df40ace111ca630035017636886cf00020f9823b87a98da708c851245dc8bc628e2516ca2b0db3⟩,
⟨5276,0x34dc12907083601920b1048822c06e008,57,0x5770ace167ca6394c9272c302c9ca93900b360fd01fe0184000252709388bb916fc2e945e3147025be4a80a3892c5258e4b246d8028728b651586d98002170e1f303ba091b1244248449188ee1cb419fc72891341ea6369c232052c2892417c6d58dac1b5a398c4f803ba⟩,
⟨5317,0x2500f004581a806e0300148064010007,20,0xd8a2c785d28bc60c3851c40f8820d25424a880cb819028b651586d980020f9823b87a98da7⟩,
⟨5276,0x1a6e07083601920b1048822c06e008,34,0xa670b7d174a2d40a3880e401aa0004a62949c1b600a1ca2d94561b6600085c387741cb419fc728913408c814b0a24905f1b5636b06d68af913e03d4c6d383ba⟩,
⟨5321,0x148064014009,4,0x205d002983ba⟩,
⟨5327,0xf004581a80b003701800a4032007,12,0x25404b1c0f094c5031000083e608ee1ea6369ca648287⟩,
⟨229,0x69b81c20c90588244116037,45,0xe5258c2e945e3129f28e2040406a8001299e5320408118723162a4ca4e0af913e036c061a0c6a28b651586d98002170e1f3047707741cb45324232052c2892417c33f8e5122683d4c6d38dab1b5836b414383ba⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨2544,0x34dc10007803801920be05c028013008b01b80c0052005,60,0x23b4438844f0e7a27224e6c9cc13971b482aac2b384471474167ca630035007a07c096f92a001ac4b1496394ce16fa49b0938890615e82df85d2946a28e051c405d80d501a836c06d10c3418d4516ca2b0db300042e1c3e608ee29921190a24905f1b5636b06d6828721a8488c7a98da7⟩,
⟨229,0x34dc0c90588244116037,67,0x39e88748aab181628e85f293952724533025304af24e20fd01f983fc17722bd05bf0184178c51a8a3812df254051c496292c72592533ca62800113e0435091180e529921190296067f1ca2396849009231242248848d87741b6036881438c3418d423b889a0f531b4e516ca2b0db300042e1ca24905f1b5636b06d683ba⟩,
⟨1324,0x66882300c905802441160370148064010007,21,0xd671a2036d49be13931b703e0c294949b080207800c20d9d1b3c23b889a0f531b4e00081d20188⟩,
⟨2544,0x10c081425008b03901a806e030014809802c008,17,0x2740e3e104c2078b54163c184830a0618041a07c414387cc11dc3d4c6d392d0⟩,
⟨5276,0x6f5b69d9d009404701e40f106482e016009104581dc0ce03c01d80dc052008,47,0xf142a289c10662301c85005bc1b6a429ca0e137e28502f90876113e247c48e060583f817ca2cb4409820a10242cc46d80d9d1b3c30d0635113400040e90a2487cc11dc3d4c6d3946217722f18a38945b28ac36cc7320bda⟩,
⟨1324,0x1a6e06482441160370148064010007,68,0x272236e09bd0f831b4014a4a4d83f108020f5c59a01f30c282c64a4e10d50324104c3c10e6404ee2dd4345068c0d401d683ab09f016fa49b09388b7e178c51c096312aa25a051c4950929f253a4a70951052c0310065c6d802871b3a44d0a330c3418d4516ca2b0db307482e1ca24905f1b5636b06d687cc11dc3d4c6d380e5⟩,
⟨1468,0x19d010286401e20c9058024411603e01d80b802c006,14,0xa883330b7836d46ce8d9e22683d4c6d3800207484ac09448e64⟩,
⟨5276,0x19d0050826011603b01b8058020005,10,0x628333066244d000114490f9823b87a98da7⟩,
⟨5317,0x11903380ec070037014809002c008,7,0x104c105063225a04a70963129f⟩,
⟨1468,0x69b82320c9048822c06e031014806402c008,67,0x491885510f621f045045f28c07016a02cc5a50b19298a5074a13919326fa4dec9bc85bc17ac0f5c3c10e6404ee2dd4345068c0d401d683ab113428cc30d0635105f1b5636b06d687cc11dc3d4c6d380e5021802ec000852c050e4a7094e929f25402ee45e30b7d24d849c45bf147028e24a88a2d94561b6636c05c383ba⟩,
⟨1468,0x34dc1190648244116037014806402c008,57,0x1246215443aca0e937e26fa3684725113e21f039900a30be516ea2cd03618b6e169453380ff01fb03f227c02de113428cc30d063500020f9823b87a98da701ca043005d80010a580a1c94e12a1258c4a7c5e30b7d24d849c45bf147028e24a88a2d94561b6636c05c383ba⟩,
⟨2544,0x20910284a011606a03280dc06002900c805c010005,16,0x4e81be443803d7166810d007001fb03e20a1c3e608ee1ea6369c08600bb⟩,
⟨5328,0x4641920b0050027c12208b035019406e02900c805c010005,66,0x588122315f243c46fa90f821a8509c9cb0be517ac30989bd9379016a0f5c89f91181b401e0860391911cc809dc0598b750d141a30350075613e048cc5988b421b440a1c6cf113428cc30d063507cc11dc3d4c6d3810c01764a7094e92a0258c4a7c5dc8bc616fa49b09388b7e28e051c4951145b28ac36cc6d80447⟩,
⟨1468,0x1a6e08c832412208b01b80a4032008,57,0x13961b484de47d20da0040839903c10b7504ee1a30350075a01bc07f858f14d00ace0ccc21384470b7849b09388b7e178c51c096312d028e24a8494f929c254436c047711341ea6369ca330c3418d4516ca2b0db307482e1c82f8dab1b5836b4072810c000214b014383ba⟩,
⟨5328,0x3200c9058028012208b,5,0xd671a2036d46ce8d9e⟩,
⟨5329,0x358e07301e00e0048014,3,0x51c41f08bc6⟩,
⟨455,0x40a0e105b022c0e406a03201580a803e01d80dc05202400e8064028008,15,0x71c10204e416320ec896800020f9823b857c90d41ea6369c3c103ba⟩,
⟨455,0xd37038416c08b03c01900b805602a00dc06202900e8064010005,39,0x2abc27b06e214900f1807c83d6265a4d4c95481c729a21e0843487180dd21a2834606a00ec41d683ab0dac1b5a36ac89a145b28ac36cc0010b870f9823b808600bb15f243507a98da7⟩,
⟨455,0x1a6e07082d811608003c01900b805602a00f806e02900e8064010005,20,0x16324b740f6853a038e00085c38af921a853442a000bb02181f304770f531b4e516ca2b0db3⟩,
⟨2544,0x11608003501940c203e01b80c005201d00c805c010005,10,0x96289f025be4b7896e853a0f9823b87a98da7⟩,
⟨5330,0x1ba910283f80e405602a00f807803b019008003a014,7,0x21d82618c0b09c80f281d903ba⟩,
⟨455,0xd37032412208b01b80a4032008,96,0x1364270477484aa1d9213905eb03c601f20f5895494d20f0421a438c06e90d141a304f8146b16fc3a045dc0f1a1fc62d085dc81c729a2150054608c30a5236a05428b1203e012bc57c8e63218443507d78fb11f523e9c7d20924124c37d46fa13df27224e589be137a26f253402b38333088e531801b8035007a16f005d810c000214b025e0db01b440a1c6ce8d9e1b5e44d0a2d94561b6600081d20b872892417c6d58dac1b5a1f304770f531b4e039436783ba⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨1324,0x34dc20406482fc13e09104581840ac05401b80a4030005,73,0x7d117c421a454f0e810e301a308d991b10dd2533048489c100d83030a388a41053c51a8a338ac228ca3ef85200f031e1c3b8069794b71e6e398c7d394a51b443cbc6b0939626f24e18a13937b28084df096e8bb929a202f02a0010c0f98516ca2b0db3125003e400114a427224de8a6800e51c781190a24905f1b5636b06d6913411dc3d4c6d392a9⟩,
⟨1468,0x4081fc05f822c0c205602a00f8076037012007c03a014,30,0x5fd9113098e30201db146a0a9415242a60ac217ac0f141eb04de0f04000895494d10a801f30a2d94561b6624a049308ee22683d4c6d383ba⟩,
⟨2544,0xa001c40c204101f00e005201d,3,0x14e848306a0⟩,
⟨5318,0x36462040fe07c01e20d006682fc16008b03080f807803701800a4048008,20,0x214c2db86028c08181807ec2d114cc1b6000083e612dd258624a049308ee22683d4c6d3946a⟩,
⟨5318,0x8103f81f006482fc16009104581c80e006a03081680ac05402600f807803a01b80a4048008,20,0x4f01a2834614c6174639844e08a3b28ce0ed851d0db0050e23b87a98da728b651586d983ba⟩,
⟨1324,0x34dc20406482fc12208b03081580a803e01b80a4010005,41,0x3c50a94137ca6305bc0ace14b05c39432283a4df4a6880bc0a800430a2d94561b6603e400112a913e04b74a52139126f453400728e3c08c8071ca24905f1b5636b06d691340f9823b87a98da7⟩,
⟨1468,0x4a008203701780a4048008,4,0x3e218bc34607cc⟩,
⟨5318,0x8100c204802080f807002d0148074010005,17,0x94712d4241c154801903f607e429d006c0d1415009619327021802f04f812dd⟩,
⟨5331,0x10201d40c204802080f8070030014809003a008,10,0x59a096a120e07ec0fc853a25864c9c4f812dd⟩,
⟨5332,0x20404582000fa06c03080ec03a014,10,0x27b0aaf078c15304770f531b4e00089549353⟩,
⟨5332,0x4081f008002c012208b04001c00d4069030815007603701600a403a005,37,0xe59181027045a8146116fa1a9c35606c607a41b2452414d40dc42cd05b70db0186831a89a3132d29a2516ca2b0db301f2000895483d60f0402f03e6054011dc3d4c6d3810c⟩,
⟨5333,0x5e010007903401840ae037,2,0x53707f9⟩,
⟨5334,0x6eac330196070832417e0a004c822c11006102b80f806e032,19,0x30303ff0fa7083230a8223882a1a5e2c5879b8c6a22681f304770f531b4e29e496b1471⟩,
⟨5335,0xdd5e7403f81c00cc06581920bf058028013208b04401840ae03e01d80dc03a005,15,0x159c07b0fa91f6e535800107cc1e5e24a049308ee22683d4c6d38782⟩,
⟨1324,0x1a6e102032417e09104581840a803e01b80a4010005,63,0x43c479c1195174a2f94a6b94d529a814b061a0c6a28b651586d98b871e5e35849bf937928644e18a13937b278850749be9346125027c096e8bd60ec4534c1eb078210d21c6037494c60b784b0c05e0540021852909c8937a29a0039471e0464038e512482f8dab1b5836b44cc07cc11dc44d07a98da7⟩,
⟨5335,0x37541f808003d01b00c905c022c0f0070,9,0x10f1232a2e945f28c3418d4516ca2b0db3⟩,
⟨1324,0xd3708101920bf048822c0c203e01b80a4010005,72,0x23b42f9890414aa1810535c7df0f0e1e0634bc79b8e631f4e3e90a52856709bc0f185308a6014b829882960bd607ac1e0843487180dd253184f8145b28ac36cc00107cc13303cbc6b09396283e4de49c3142726f650109be054025ba4aa405e14a427224de8a6800e51c7811900e3944920be36ac6d60dad0b7804309618928226823b87a98da7⟩,
⟨1324,0x69b84080c905f824411603e01b80a4010005,36,0x122a30303540be628d42bd079c0f37152634bc86e881f21a82be42960db011dc516ca2b0db31ac24e189bd94d01c7811900e3944920be36ac6d60dad22683d4c6d380e5⟩,
⟨5336,0x94036419209904581c80d406001b80a4048008,18,0x109876216301a9c1028be615e83ce079b8a931b6023b889a0f531b4e516ca2b0db3⟩,
⟨5336,0xd3708c04081c00cc032417c0b00500264116088039018007c03c01b80a4048008,27,0x167c60807631f6c20807740d2f1a50536086a0af91b6036880010b8720be36ac6d60dad0f9823b879791341ea6369c96e92c3⟩,
⟨5337,0x33a023005f02f016e0a004b822c06e031,8,0xec620806d80da211dc44d07a98da7⟩,
⟨5338,0x33a02300e006601b00be058028013208b04401c007c03c01d80dc062029,25,0x86b0d5a2e8c89d913a2272488c86a14d91f6c3ba06978d281b6031a8a2d94561b661f30797876211dc44d07a98da7⟩,
⟨5332,0x2040f803e017a0b0048822c10007c03801a80c205a02c015007603701600a403a005,13,0x7e829a83020493911811dc44d07a98da728b651586d99346⟩,
⟨1213,0x1ba908083f01f00e004582000f807002e816007c037014807c03a01a,18,0x25e92b6228051a860386ad181036c0635113428b651586d980020f9823b87a98da7⟩,
⟨1213,0x34dc204064824411603e01b80a4010005,77,0x56916e42e8c5d29143227e12f47db14d40a8c15282a603c509bc159ca528f381e6e2a4ca6d076229a60f583c108690e301ba4a6309f029b014b06d80c3418d400085c389981e5e35849bf139626f24e189bd93c4283a4df496e92a91772534405e054029484e449bd14d001ca38f023201c72892417c6d58dac1b5a44d03e6145b28ac36cc2de010c258623b87a98da7⟩,
⟨1213,0x1a6e102032412208b01b80a4010005,54,0x58c11da1dc02cd07d894b707ac3c0c6fc8df4294a18f42b381fb03f207c42bb875a118612f4a6880bc021836c06cf145b28ac36cc5c387cc1e5e4e589bc938626f61500a52139126f453400728e3c08c8071ca24905f1b5636b06d6913411dc3d4c6d392c3⟩,
⟨1324,0x1a6ecfe822c07e037,9,0x8690e301f5438f8dac1b5a23b87a98da7⟩,
⟨1385,0x3f01f008b04081c80d4069032012007c03701900c005e02600b0038010007,19,0x25a45b68b6612c0103c17a816d25ac24605dc8c3418d4516ca2b0db30f9823b87a98da7⟩,
⟨1385,0x1a6e06482f413209104582040d206401f00dc0640300178098010007,46,0xa338af70e6228e85200bc6154a29d852f856902fa159c2238f381e683ccca528d261a5052dc88c0ee828b651586d98b872892417c6d58dac1b5a1f3047709981e5e35849cb1379270c4deca680e3c22683d4c6d380e5⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨5318,0x7e033c1980a003a01920bf04f826412208b04080f006e030,21,0xc0c17ca53308788bec15f23bb086a14b71e6e3e9c7d214a5186831a87978e3c22683d4c6d38c10⟩,
⟨5331,0x37ae16804302040d206402400f807003701900c005e02600b0038010007,8,0x12d42db45b30960081e0bd40b692d6⟩,
⟨1385,0x34dc1680a0032413209104581a40c803e01e00dc0640300178098010007,50,0xb502f112c02d485938b7d24d849c45bf147028e2534c0be818a0ace53187db05691b6030d0635145b28ac36cc5c3905f1b5636b06d689981e5e4e589bc9386284e4dec9e2137d29a038f089a00e516dc30402cf80020f9823b87a98da7⟩,
⟨5331,0x47021803c01d80b004001f00e8050020004,5,0x2d200100f1414e84de⟩,
⟨1385,0x1a6e102032412208b01b80c0052008,60,0x1dd03ed8a5b94c6294a159ca6988690e3015a4608059f0a581ba45b706120c2818601fc020d03e200081d207cc1e5e4e589bc9386284e4dec9e2137d0a8052909c8937a29a0039471e0464038e512482f8dab1b5836b489a08ee1ea6369c96e92a925864a109938197000212f414383ba⟩,
⟨5318,0xd3705e02380c904f824411603701880a404c018,71,0x2a0435584e429ae0d08a3503c628e22b0896b0fbe15d610404940f0e103e111c776040129b434bca5b8f371cc65294a2d94561b6600081d20b870f9826607978d6126fc4e589bc9386284e4dec9e2137d28084df02a014a427224de8a6800e51c781190a24905f0eb41d8889a06a00f0421a438c06e90d1436ac34608ee1ea6369c6d60dad⟩,
⟨5332,0x6ea82f00f806b035011608003a01600a8037,15,0x1ff4520084928ca2f94a350c3418d4516ca2b0db30f9823b87a98da7⟩,
⟨1213,0xd37081019209104580dc052008,89,0x14d80a982ef044684c9181051c4a6a0b972152399035689272230536440f90d41e703cd07998a9324462db86930d28296e07cc1fb040107fe0fe0a6984de0ace53183c108690e301ba4345068c0d401d883ad0569032e000425e928425864d189a992a91b6031a8143945b28ac36cc00103a40f983cbc6b0937e270c4dec9e2141d26fa1500a52139126f453400728e3c08c8071ca24905f1b5636b06d6913411dc3d4c6d383ba⟩,
⟨1385,0x8140ee05401f00f0076032010007c03a016,9,0x3b214e4103820304c309bc4ac05dd83ba⟩,
⟨5336,0x45020507003581a808b03b817c0a801f,10,0x56c8e810b162aac1d90a7218d436885dd83ba⟩,
⟨5336,0xd37032412208b01b80a402a008,68,0x28e24b245f281f10ffa1a281d9027409be05f420302e929b015a45dd81950aee159c0cb84471e703cd079994a50002349869414b707ec02f020083f807f20a1c61a0c6a00042e1c3e60f2f1ac24df09cb1379270c4dec2a014a427224de8a6800e51c7811900e3944920be36ac6d60dad226823b87a98da725a04ac025e83ba⟩,
⟨5338,0x10287e019209904581a80ae03c01d00dc06402900f8050010007,42,0x87a05a61e702f585f292df07ae51c496292c4259207c434502740c2805f458c81690ff8257c3fe8287186831a800107cc1e5e44d00cb818a17b42ee45dd81950aee23b87a98da725a0516ca2b0db3⟩,
⟨5338,0x8143f00c904c822c0d405401b80c805201f00e8050010007,29,0x1f10c241a289628274255605f41e302e60818137c1d914da0ad22eec0ca818a032e0a1c00107cc0a804b40958057711dc3d4c6d383ba⟩,
⟨5339,0x11e087022c0b6037014807c03a01600a0040010006,16,0x25544b101e305bc08180544001057711dc3d4c6d3810c00020a1c26f83ba⟩,
⟨5340,0x12506601920a004c82200ee017,5,0xf37244634bc2230447⟩,
⟨5341,0x1b20c904c822c0f007703280f00700320148090028008,14,0x59a01f307b84b24a38864a17ca488c79c0f371ea6369c61a0c6a⟩,
⟨5341,0x69b84602050e0066032c0c9058028013208b04401dc0a803701900a403e01d00a0040010006,47,0x4b80963059f03e23040a6c8fb6103e190c6150ee81a5e34a0a6e8b190ff81ff453c83b229b653706350002170e417c6d58dac1b5a3cbc89a12b0251216402bb94d10218000414385400f9823b87a98da728b651586d983ba⟩,
⟨5342,0xd3708c040a1c00cc03601600a004c822c11007601b80c805201f00e8050020006,47,0xaa859d12de00d80f382cf827418201378a6c8fb602a22c6440f862f0c64106420784471dd034bc6940002170e417c6d58dac1b5a3cbc89a12d025604a242bb94d10218000414385400f9823b87a98da728b651586d983ba⟩,
⟨5343,0x1bd703280e006002d0148030010005,4,0x3f60094964810c⟩,
⟨5344,0x35ea20507c0380116076035016006e032014809c03e01d00a0040010006,37,0x90707aa2cf857b0be528d451c4a6f806c0d1409d026f0151163210e43178632186831a800112b0251215dca68810c00020a1c2a007cc11dc516ca2b0db324463d4c6d383ba⟩,
⟨5338,0x34dc23010287e03801980cb03241600a004c822c11005401b80c805201f00e8050020008,40,0x120e1a9c5788be628ce39cca328aab14800ec8219040f29c0294079c0f341e663cdc54994de29ba5344086000129b436c06d1028728b651586d98b870f981500968057711dc3d4c6d383ba⟩,
⟨5341,0x3e01b20c904c822c10205401c00cc052008,23,0x241c57b0be528d451c496481f10c8029409118f331e6e30d0635145b28ac36cc30c076211dc44d07a98da7⟩,
⟨5339,0x2050e0066032c10006c02c014009904582200e405401b80a403e01d00a0040010006,19,0x29e461503b2103e536c7db04471dd034bc6940c6a1e5e44d07a98da725604a242c803ba⟩,
⟨5341,0x1b20c904c822c10205401c00cc052008,2,0xa6e8f38⟩,
⟨5339,0x40a1f80e006f833019606482c0140099045822010205401b80cc05201f00e8050020008,34,0x5f290ee17d851c47db8c2a21a84b247ca081f03e23ed80cb8ee81dd8536c6978d2829ba1d886080dac1b5a30d063507cc11dc3cbc89a0f531b4e16403c60618⟩,
⟨5341,0x40a19605b025c11607202a00f803e01d,16,0x80c162c26f83b214f22be461510d418d43d4c6d380022560164022383ba⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨5341,0x33a0230102866032c0d80500264116088040015006e033014807c03a008,22,0xf8863f258c4b802cf94d9103e53747740d2f1a5000083e60f2f226815002bb88ee1ea6369c3c60618⟩,
⟨5342,0x11608001f00f00700300148098048008,8,0x258c4b800f8859f11dc3d4c6d38002⟩,
⟨5338,0x34dc23010287e03801be0cc06581920b0050026411608802a00dc05201f00e8050020008,24,0x4e81a2834614de0c80488c79b94dd29b61e0830c14da0aee0a1c5c3905f1b5636b06d687cc0a8023b87a98da7⟩,
⟨5339,0x40a08b03500e8062029,7,0x9d0345068c050e23b87a98da7⟩,
⟨5341,0x8b04001a807c03a01b80c005202400f0074028008,18,0x360001053609dc0cb862f25c24b80a6f059f050e00083e6054011dc3d4c6d383ba⟩,
⟨5345,0x2660fc07001e80d806482f01700b0050027c116081,13,0xfa71818535c7db0909120c2fb060808ee22682be47a98da7⟩,
⟨5346,0x70033c0e105f02f01700b0050027c116061,7,0x2c507db0df91b3c44d07a98da7⟩,
⟨5347,0x20507f02d8116080035015007c03701800a404801e00e8058028008,20,0x18161ff820c92e329a41e082cf94dd00044b405dc94d10a801f304770f531b4e516ca2b0db3⟩,
⟨5335,0x10287e033019607f03d01c20c905f82d8140099045822010006a02a00dc05202400f0074028008,30,0xa6b94d60ffa1064a69078229b61a80a718bb929a2516ca2b0db300041f30797854025a0111c6978f3715f243504618928226823b87a98da7⟩,
⟨5335,0xd37032412208b02a00dc052008,59,0x65c000841002181860a6b8fa711865388a708af921a83c082238ee81dd834bca5b8f37294a159ca6d028707482e1c3e608ee1e5e35849bf139626fe4ee89bc9386284e4dec9e2137d29484e449bd14d001ca38f023201c72892417c6d58dac1b5a44d07a98da725a012f4a6c03ba⟩,
⟨5338,0x40a0b603901a807c03801b80a404a016,6,0x3190b190820185030c12d0⟩,
⟨834,0x8141c20b6058026411608804001a80aa04801f00f006e0320148058028010,21,0x3420d4051c41e7012814bc000458c81970c641040143800225a0536852f87cc11dc3d4c6d383ba⟩,
⟨5338,0x1a6e064824411603e01b80a403c008,51,0x5374a6d878206845368a7090d41e04111c7740eec1a5e52dc79b94a50ace0e905c387cc13303cbc6b0939626f24e18a13937b27884df42a014a427224de8a6800e51c7811900e3944920be36ac6d60dad226823b87a98da7097a536052f94d7⟩,
⟨5341,0x20506482d816009e04c824411606a02a80f80780370148090028008,42,0x96312e00406167ca6d8782068452a48c98b6e1aa834d078a91f823e430a82238d2f1e6e398c9118af921a836c0635000207481f3047709981e5e35849bf137f26f24e189bd94d01c7844d07a98da7⟩,
⟨5347,0x1bd6dd487e03800c905c02dc1600a004b822c102037,14,0x48c10ec2230446c7db081f104030d063508ee22683d4c6d38c10⟩,
⟨5348,0x10287e038019806482dc1600a004c822c11006a02a80f807803701980a4048008,31,0x23cc5f28af41e703cdc69794e328d44d24a3892c6259253780f894db0f0c18fc3c10c3418d41f304770f2f22683d4c6d38bb914be516ca2b0db3⟩,
⟨5349,0x37adba907f03e0116081,9,0x91517ca302ca388c3418d423b87a98da7⟩,
⟨5344,0x1af513388141f00e004581a80b003701900a404e01f00e8050020008,3,0x53803250197⟩,
⟨5350,0x1b2108e83e00aa03c01c00c8048014,6,0x5300be507b051c495592af⟩,
⟨5351,0xdd567401f00e005e02dc14008b02c015407c03c01c00c8048014,20,0x17b41da41ea83ce120e298057a0be528d436c061a0c6a11dc44d07a98da728b651586d98002⟩,
⟨5351,0x1a6e10286601920b7050026412c08b044015407c03701900a404801f00e8050020008,39,0x13781e314db14b807c41ee12c928e2539ca7314e014d43ba079c0f341e6e2a4c6930d2f186831a8a2d94561b6600085c3905f1b5636b06d687cc1e5e44d02a008ee1ea6369c529882a⟩,
⟨5352,0xdeb88140ee06a02a80f00700320148090028008,6,0x58c8a5e04140f709648a5f⟩,
⟨5342,0x10287e03800f806c832416e0b0050026412e08b035015407c03701900a404801f00e8050020008,36,0x78c13782a314db15e85378a3514e328e253a020794e01e6e2a4c0010f2f22684b405dc8a5f1054111c5350f0514a6516ca2b0db329cc15003e608ee1ea6369c61a0c6a⟩,
⟨5344,0xd3708c040a1c005e02e016e0b0050025c11605501f00f006e0320148090028008,20,0x14bc2c641e701ed18203ed8a6c913400042e1c82f8dab1b5836b43e608ee1ea6369c52f881f⟩,
⟨5341,0x1a6e064824411603e01b80a4048008,44,0x29bc34a087609271dd0446ca70082029ce5390a6e83a4170e3cbc6b0937e270c509c9bd93c426fa1500a52139126f453400728e3c08c8071ca24905f1b5636b06d6913411dc3d4c6d384bd29b0535c2c814da⟩,
⟨1213,0xd37032412208b01f00dc052008,76,0x2284437086e8be5181651c495783c614b627ac5668a9a17f6101826184de04e805f80be81690820204c4b10812032a06280cb8b190002184830a010c0c305374a6d0287186831a80010b870f9850dc9bc854029484e449bd14d001ca38f023201c72892417c6d58dac1b5a44d04770f531b4e4b40958131b269a12f4a6c0a5a14a62ee452f94d728b651586d983ba⟩,
⟨455,0x69b819209104580dc052008,32,0x29c42be477410d4296e3694a5285670aee230c25e93c4270c4e589be937b26f2534071e0f2f08c8071c47711341ea6369ca24905f1b5636b06d680e5⟩,
⟨1213,0xce80324160099048822c07e037,23,0x538857c8ee821a852dc6d294a50ace15dc46188ee1e5e4e589bc938626f64f109be94d01c7844d07a98da7⟩,
⟨834,0x81416c0b004c822c11008003501700aa04801f00dc05201e00e8058028010,18,0x95512de078c167c27414db0f040d0852d00020f981500477122321a83d4c6d392a3⟩,
⟨5335,0x40a0d606a022c10006a02e00f8074038014807803a014,20,0x155613a08ed03c528d44aa8a3892de25c6167ca6d945b28ac36cc001054011dc3d4c6d392a3⟩,
⟨834,0x8143f01980cb03f81e80d606a032417e0b6058028013208b04402000e406a02e00f806e02900f0074028010,32,0x1e862f945ed14d60ffa1064a69078229ae0d089680c3418d400083e609980a802be42238d2f1e6e488c86a0928226823b87a98da71772516ca2b0db3⟩,
⟨5318,0x1a6e102032413e091045820006e029,29,0x24c298c167c9a312a925ba00083e6054029484e449bd14d01c7844d04770f531b4e12f423214c9038e0a1ca2480e520be36ac6d60dad⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨834,0xd37032416c09104580dc05201e,63,0x10645dd87820684535c96814c615843ef87870fa71250538478194e20ace0e905c387cc11dc4e589bf9379284e4f109be940426f852909c8937a097a2be473184011dd83ba077014b71e5e111c6978f37244643509c3137b29a0039471e046429920a1ca24905f1b5636b06d691341ea6369c12f01c7⟩,
⟨5318,0xff07e83c01be07b03b81bc0da06c034019a0bf05b028013c08b,15,0x2fc05fd91b324343ef87ca09281b5836b44771134244643507a98da7⟩,
⟨834,0x69b81920b6048822c06e029,69,0x9b820d82c4c89d8fb6298c49044f4122a22aa45808c98e401a683c6078a8f1723f047c8615059006843b807740d2f296e3cdc731922315f243506d80c6a1b3a36bc12f0f2f26fc4dfc9dd142b286e4de49e393df281c4de89c313d426f64f109be940426f8534071e04642992071c143944920be36ac6d60dad22683d4c6d380e5⟩,
⟨5318,0x369c1410808384116037,22,0x4880815174a302c5f2913b227244f089d0c3418d423b889a0f531b4e2ee45e3147125c6516ca2b0db3⟩,
⟨5334,0x6f5832210106e036c19209104581840be01f,22,0x4fc8e6224d0302c4fd8f4e0b1a16185668da71b3c36bc9bd13e426f251885dc8bc628e2516ca2b0db3⟩,
⟨5334,0x6f5b69c1910bc047823810107b03701b60d8064824411606101f00dc05201f00e8058028009,46,0xa6a86c2165a2f945d2914e226e44fc4d90e61180e15244e082a1053c03e4027000102de0ba4a6b02871b3a36bc61a0c6a226800089ef937a284e4dec2a008ee1ea6369c608146a28c42ee45e3147128b651586d983ba⟩,
⟨5334,0xd37036019209104580dc05201f,94,0x3480be5169445088b309f21cc4302c4fd858d0b0c0ba40b78001009c0a789038ac229ac2bd0a630b7d24d82ee48ed14c8178c5188a351348258a4aa8958147125be4b7896e92e30b3e30407db14d91e0a207c41004471dc03ba02008d2f1a5036c06cf0daf186831a8a2d94561b6600085c387cc04bc3cbc9bf13e426f24e189bd93c426fa1500a52139126f4534071e113411dc3d4c6d384bd08c853240e382872892039482f8dab1b5836b41a103ba⟩,
⟨5335,0x14107c0350116080035016006e029,16,0x16fa49b035614c817ca51a89a4147125be4b8c6d80c3418d4516ca2b0db3⟩,
⟨5336,0x1bd6dd484041f008b03b01c00b003c01c00c8048014,16,0x180e2f4089f83d5174a2f94a388c3418d444d07a98da728b651586d98c10⟩,
⟨564,0x1a6e11806602020d906482f816e0a004580f806e02900f8074020009,58,0x2600234256c536057b025009bc1e089089212155653444348e7308021c605ed126e1a4c1ba4125876329b21a2834606a00a5a535c4938c101b603688a2d94561b6600085c387cc04bc3cbc89a054011dc3d4c6d3882a15263cdc7998f3808c85324143944920be36ac6d60dad⟩,
⟨4625,0x1bd7d3707f82000f807b02f811608002c00f806e02900f807402c009,36,0x181844885668acb17f61fa020304c90814104c26f078210d21c60374824c0d14094c346052d1b5836b46d5945b28ac36cc00107cc0a8023b87a98da7256c4b58971934c⟩,
⟨5336,0xdeb822c07c01f00e806802c009,11,0xa6402700bc000205bc173028700044abc95b03ba⟩,
⟨5299,0x1b22d3708c04501f80cf06602000f6070032417a0a004c822c11008101f00f006e029,22,0x5f209070e6252cc57a0db028b651586d9944920be36ac6d60dad0f983cbc88d876211dc44d07a98da7⟩,
⟨5299,0xd3708c04501f80cf06602000f606c832417a0a004c822c11008101f00f006e029,12,0x122830205f3146a296623b879b8f38223044d07a98da7⟩,
⟨564,0xd37032417c09104580dc05201f,82,0x4468b9726a82f4c2a610a9268e301c8c988ff17722bd0a640e6417ca2f18a3506ad28e2094c35012110a5a535ca598820088e349888c0ee81f6c08d06d8145b28ac36cc1d20b7f170e30d063507cc04bc3cbc9be137e272c50dc9bc9386284e4dec9e2141d26fa1500a52139126f4534071e113411dc3d4c6d384bd01ca0d085498f371e663ce0a6b04642992071c143944920be36ac6d60dad⟩,
⟨4625,0xdd569b81f00f607003501780b7050022c0b003e01b80a403e01d,23,0x14b4a6b89070ed22bd05f2946a1b6030d0635113428b651586d98b8720be36ac6d60dad0f9823b87a98da7⟩,
⟨5299,0xd20022c062029,9,0x6e90e301a283460dac1b5623b87a98da7⟩,
⟨564,0x69b819209104580dc05201f,58,0x5f3091515e8167ca6614b310d24b8c60603c928e2484477604011a4c20a486e881f124c24a011a0f381e663cdc54994d628b651586d980020f9809787979432270c4dec2a014a427224de8a680e3c226823b87a98da7097a1190a6481c7050e5124072905f1b5636b06d68342⟩,
⟨455,0x34dc0c9048822c06e029,22,0x7d20da50ace08d01a1139626f2534071e04642992071c14391341ea6369ca24905f1b5636b06d680e5⟩,
⟨564,0xc905802a414009f04c8244116037,25,0x1041185e34f069d0ee5103452dc79b94a518d436b06ce8d9e206e44d07a98da71aca4e589d11379270c4ea89bd94d0⟩,
⟨834,0xc8832416c0b00548290116088,14,0x8208c2f1a7834e86350dac206e44d07a98da727444de49d5137b⟩,
⟨1213,0x32210007f03a41920bc054822c100037,17,0x81417cc51a8a64106623d64118821904516dc36c06d5945b28ac36cc9bd137e⟩,
⟨4625,0x6442000fe06c03401920bc05b02c01520a004f822c110037,23,0x40646178d531a8412f4a708c6a1b5840dc89a0f531b4e4e889bc93aa27a8509c9bd93c426fa43507fe0342⟩,
⟨4625,0xc905b02c01520a004f8244116037,25,0xdf518522c408c492111f4e24984940ba11cc6488c57c90d418d4367847711341ea6369c6b2939626fe4de4a680234⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨564,0x34dc0c9048822c06e01e,69,0xc0c1b54166c23792e30a8012bc54994710a5220405f3146a16ee36e0a6c94c824e247ac82310451dca3fd49150d421a74308c40e0df41f484844232023427544e449cb137e26f64de89bc8c2529a0159c1998db018d436886ce8d9e11dc516ca2b0db300040e905c3944920be36ac6d60dad01ca40dc89a0f531b4e359433c81c7⟩,
⟨4625,0x32416e0b0054828013c09804b8244116037,16,0x2454308c8fc081c185036c0612903722683d4c6d38da218d44dfc9bc94d0⟩,
⟨5334,0x8741fc0fc07c03c01cc0e404582000d4037,14,0x40a0b6817cc51a85bb94c824e247ac91512531b60516ca2b0db3⟩,
⟨5335,0x73832416e0b0054828012208b,4,0x184640406350da2⟩,
⟨4625,0x33a00fe06c032417c0bc05b82c01520a0048822c06e01f,55,0x2f9889b88151810103c44a878b0b3e4b8c96b0c0c28e2192ca3507631dec5320867126e23d648a8a6b9211084e119040d0db01b3a3678a2d94561b660008a2487cc0b2015dc4770c251b4431a89bf13b426f2509c9bd8c101f6c40dc89a0f531b4e4f109be94d0⟩,
⟨4625,0x34dc0fe06c032417c0bc0500244116037,37,0x10191aa6308c82094d6227244e889d8e63244643509088b8720be36ac6d60dad1aca08d06128da218d44de49ea137b18203ed881b8679038e44d07a98da727884df4a6800e5⟩,
⟨2074,0x1a6e06c032417c0bc0500244116037,62,0x246040d16d016905f3146a16ee1d8c56c94c824e249dc937120c23d6109c915046429ae206886a1223228445008a1913c242230407db0d9d1b3c494c6d8145b28ac36cc0010b872892417c6d58dac1b5a1f302bb823411dc309481b91341ea6369c33c81c71b4431a89bc937e27884df4a6800e5⟩,
⟨2074,0xd3703601920be0500244116037,56,0x210e47108918e752244205048894bd28d42ddca64127124de47e090611eb208641145b7101010480d0869e0d3a124e44607fa881a1b6036b06d108ee28b651586d98b87206e44d07a98da71aca19e40e3859004684de89bf13fb282650dc9bc93aa284e4deca6800e5⟩,
⟨4625,0x668832211806c03581920b605802a414008b04401e406e01f,23,0x12bc23404640a5234bc6df8af918540d0886a0c6a1b5a36747a98da70b204dfc9c5137927224de89c3137b⟩,
⟨1213,0x19a20c883cc1b00c905f82c01520a0045822006e01f,31,0x245460604bd1a8443744119211254451c4a5e946a299049b88fc120c23d63688a2d94561b6640dc9bd13aa284e4dec494092611dc44d07a98da7⟩,
⟨1213,0x69b81b00c90500244116037,33,0x12232926435080c94d71846410c91504bd103436c0a24905f1b5636b06d68d650468309481b91341ea6369c33c81c71b4431a89bc937e27a84deca6800e5⟩,
⟨834,0x69b81920b60500244116037,83,0x2e948550b6222541fa07a8104317d84768a640be528d44d28a3883bd25404a7095114d11f28109c23403f10a803ed8232052923162c3c8c3918916222c4079b8e631b7e18807fa922315f20d0886a0db01b3a36bc61a0c6a28b651586d98002170e512482f8dab1b5836b43e610372268359433c81c70b2015dc11a08ee1ea6369c9be137e27144ee89bc939126f44f10a0e937d29a0039454984bd⟩,
⟨2074,0x6c8c3f01a807b03d01920bf05b82c015208b04401a80b0037,11,0x41144080d4221d8208c49408ee206e44d07a98da7⟩,
⟨4625,0xd9183a41920a904581a80b0037,3,0x20408231045⟩,
⟨834,0x34dc0c90500244116037,51,0x119069304791dca3fd440e0d3c1a84484440d12a228e251a8a64126e24da47ac91514d706842a4c25e942727544e189bd9379184a53406d80c6a1b4423b8a2d94561b6600085c3944920be36ac6d60dad01ca40dc89a0f531b4e359433c81c7⟩,
⟨1213,0x1baa0b003801a20c9048822c0b001f,18,0x2e48586120c27ec5d28e621cc828d44770f531b4e0008a310af428d4516ca2b0db3⟩,
⟨1213,0x1a6e06482c01520a1048822c0b001f,37,0xd4427544df89bd8d12097a411c5be926c24e22df8a38132228e24a789510a7e1b6036746cf0c3418d4516ca2b0db3170e417c6d58dac1b5a359486a12231c9444d07a98da7⟩,
⟨2074,0xc883c81d40c905b82c0152088,5,0xd4420864df89d5137b⟩,
⟨4625,0x32210007003241600a904582200b2019,25,0x4af297a532056c926e23f048308f5881a284e4dec9bd0db018d43688a2d94561b6640dc89a10d424463d4c6d38a93⟩,
⟨5334,0x1e60f0070033819808b035014003e01d,24,0x264c172ca3889060b0c1510a350b7713f62704a640ad924e249c88f58db018d423b87a98da728b651586d98002⟩,
⟨5335,0x6c8c2000f207503601920b705802a4110078,10,0x6a11010275a48a8a12942a1a8a40d85f31044⟩,
⟨5338,0x8003c819c0c905b82c015208b04401840b203700f8074032014,22,0x95812a908ce0f1826f89fb14741524a3094d7094612982578db011dc3d4c6d3945b28ac36cc0010a93⟩,
⟨229,0x1a6e0648244116037,54,0x1e30543255e137c4e0947109582bd4a6b946a28ce2bd0a6d14d61cc439847320a351a24484454984bd21a811909118331293638f0725091f068408d06b28679038e03946d80d9d1b3c23b889a0f531b4e516ca2b0db300040e905c3944920be36ac6d60dad⟩,
⟨564,0x19a2070032013008b03000dc03e014,18,0x1e6847812e04a88a2e147115ea51a8a338af411dc3d4c6d3945b28ac36cc0010464⟩,
⟨834,0x36479d0064028412208b03080f8070016,24,0x954517026f897029b012680e18a7e254451c4a3514671b660008a4d833106660e902320e3c22683d4c6d39449⟩,
⟨1213,0x248064014009,4,0x201500ba83ba⟩,
⟨4625,0x34819a20a0027013008b038818407c038,6,0x3998771120c23b87a98da7⟩,
⟨5334,0x16007002000c2058027812404001f,3,0x17242c30976⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨5338,0x3644160070022c10006102c014003e01d,8,0xb1015242e485c828b651586d98002⟩,
⟨5341,0xdeb04001e20e8068033c16008b030817c09c01f,13,0x11c8181627c42c68acd1b3c36bc5dc8bc628e2516ca2b0db3⟩,
⟨5342,0x369dac8d3769002000e006802c013809804582000c204901b807c020006,44,0x29e0c4817494dd13f6535882e067917ca52cc3fb0733186831a821392b025124a709a51322253c2e9490892e1254015dc3e61471254411e024d000211dc3d4c6d384642892417c6d58dac1b5a516ca2b0db3⟩,
⟨5344,0xd3703c814209104580e806e006,80,0x285043a0853905b0cf2038013a10e90072301c6058be512102424483876229bc39a04e080f9000230d0635091f12360cc486a122325384aa894e92c6253e2ee45e30b7d24d836c05c384bd050e2e94908886925c24a807221471254411e024d000212e05170a3083420468526c72504270aee0ccc1d207cc01ca23b82320e3c22683d4c6d3944920be36ac6d60dad28b651586d983ba⟩,
⟨5345,0x6b202c00f1070034412208b030816003e01d,11,0x171c2c3054413f627047350e68146a51586d98002⟩,
⟨5346,0x6f5b5902050b005202000f1070034016008b03081680b004d024807c03a008,18,0x5b7021f29ba24d44fd83b20b0c16202e389740a8800085e3147128b651586d983ba⟩,
⟨5347,0x37adb4ed9169b825011c08604001e20d0058022c0c205f02600e003e01d00a0040010004,27,0x19fc0fd82d605a8416c5b7000829ba0a784fd85490b0c16206d60dad1b5630d0635145b28ac36cc001054011dc3d4c6d39461⟩,
⟨5348,0x37ada6e0b004a023810007903c41c00d0058022c0c205e02e016007002d0130074028008,36,0x285043a0853905b21d219e46038c0b17ca07c44840909120e0b5816a05cd053c30d063500020a8023b886a12231ea6369c5dc8bc616fa49b0a38945b28ac36cc6d80b87⟩,
⟨5344,0x69b81e40a1048822c074037,94,0xa1390f624f24f809ef0be513701ff45ed11b8083e301c2a4854c15845390007818002fe05f417494e313825388a70801429c02e9490888691b3a36bc61a0c6a288e247c48d891c1c880ef42a0033125604a709551285253a4b18979129f25c24a80991129e17722f185be926c28e24a8823c049a0004516ca2b0db0170e12f44b8145c28c20d0811a149b1c94109c2bb833307481f3047700e51b66119071e11341ea6369ca24905f1b5636b06d68287⟩,
⟨5276,0x34dc0f20508244116037,37,0x14d329381be0a70128525544a7423c049a12e05170a3083420468109c2bb854008c80ccc198949b1c7839286d9913400040e90a24905f1b5636b06d687cc11dc3d4c6d380e5⟩,
⟨5344,0xda769b82320e004c024411606102480f807002c00f807402c004,53,0x14e229c6538472d02e910882e940be921104e821a4a69913428b651586d983a4170e126825e92b025384aa8942929d258c4bc894f92e125404c8894f146a28c451c49510550077a00081f884642892417c6d58dac1b5a15004770f531b4e000414383ba⟩,
⟨5344,0xd3704641e40e0050026012208b030812407c03800f807402c004,70,0x8dc0c071370153056114e402fe0ba49ef94e313824de8a710da029c239684220ba5242221a437c14e0000236746d791340748126825e828725604a709551285253a4b18979129f25c24a80991129e28d451885dc8bc616fa49b0a3892a228b651586d98db0170e15401de800207e21190a24905f1b5636b06d6854011dc3d4c6d383ba⟩,
⟨5342,0x69b81e40e004c024411606102480dc03e01d,58,0x88c0fb7180e302c9e2090812124df4a6f0da029c239684220ba5242221a4062801429c015401d207cc293815dc21390d521a8488c89a12e125404c8894f146a28c42ee45e30b7d24d851c49510478093400084770f531b4e1190a24905f1b5636b06d6945b28ac36cc6d80b87⟩,
⟨5344,0x37adb4e0c885e01e20e0058028013a08b0308160092037,35,0x265c400890917c8302c4148eec1f6e3ed86dc13c427224df89be937a1b60367486a90d424462ee45e3147128b651586d98f830f9444d061a0c6a0f9823b87a98da7⟩,
⟨1031,0x6f5b69da6e10488142f0148078838014009d048822c0c205802480e806e01f00b0050010005,36,0xde09d000d0407026427ec4e0810f1cd439a051a8db529c039681438d9d1b3c30d063514561b6644d00010b8720be36ac6d60dad0b2015dc4770f531b4e4ac0a311471⟩,
⟨1031,0x1a6e079038013a091045818409203a01b807c032005,69,0x105e21d24e5493c8c0b1b7c301c2c68ac20b4c19e424385c90b902f94a66877112f424183f80ba5080e21a46ce8c3418d41f30a4e0577084e435091184bd050e4a7094e92c625e44a7c970934a25404c8894f0bb9178c2df49361471254411e024d000211dc512482f8dab1b5836b4a2d94561b6636c05c38f8322683d4c6d380bb⟩,
⟨5325,0x1bd6da7674040a1780b005001c00bc0500278116071030816007c03c01b80b002c006,24,0x21d2052c3ae859f17ca24183f80db0050e30d0635113428b651586d980020f9823b886a12231ea6369ca351471⟩,
⟨1031,0xd3703c81c009d048822c0c204901b807c032005,69,0x668043c2cd0099099407ae2704025810f023839a051a8db529c039685d294cd08121e0843806f8080e02ec00a0d9d1b3c30d063507cc293816402bb8427097a0a1c94e129d258c4bc894f92e126944a80991129e28c42f185be926c28e24a8823c049a000423b8a24905f1b5636b06d6945b28ac36cc6d80b871f0644d07a98da7⟩,
⟨5325,0x8f018409e03e010007c02c007,3,0xba40bf0586⟩,
⟨5344,0x37adb4e0bc03c41c00cf050027412208b0308160092037,7,0x3680a700e6a1cb444d07a98da7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨1031,0x34dc0f2070026012208b030812406e01f,76,0x16dc43a010f8c07284e43a48a1094414b64e4860583b21b7c16342c4040c158417242e40be512f424183f80ba529c027eca668001080e3e0c29494de16fa2ee49360bc628c44c889a512f2256051c494f12a0253e4a709510478097a12686d802871b3a30d0635113428b651586d98002170e52702bb88ee084e1190a24905f1b5636b06d690d424463d4c6d383ba⟩,
⟨5342,0xd64e74013008b030816006e01f,30,0x51d84fd05de0ba4173016f00020fcc06901ea07800a1c00105900aee23b87a98da7084e1190a24945d28b651586d992a2256c51c4a3103ba⟩,
⟨5344,0x3757b23d3703c81b00bc05b828011607a03c01c80b803a01c006402c008,29,0x1fb0e9619fc5b78b6e206c4390a13939215640fd01ff83f8038636c04770f531b4e00085c3944920be36ac6d60dad25444b24a388be6⟩,
⟨1031,0x1a6e0790380130091045818406e01f,61,0xd4427544df89bd8d10176419f033c94c904bc53807c1852910d2137c2be0406081810382c584aa095e2a4ca6f0b7e256c2ee0a38945d178e5188a30945c12e0101c6d802871b3a367889a145b28ac36cc0010b870f980394a4e057711dc109c232144920be36ac6d60dad21a8488c7a98da7⟩,
⟨390,0xd3703c81c0098048822c06e01f,52,0x29c01028206040e15260618124849b08f025c07c192b625445170000852928e22bd456a00bb07e20ff01fc946a28ce08d057a040721a8488c63502872268516ca2b0db300041f30072949c0aee23b87a98da7084e1190a24905f1b5636b06d683ba⟩,
⟨564,0x8f016c09e03e010007c02c007,3,0xba40bf0585⟩,
⟨1031,0xd64668823c1180708320140098048822c0c005b01f00e003e016,34,0x60a8e511a22368073489fb04684df09b4939327240fd07c180010a5200d40f001da18d436746cf145611dc44d07a98da7000412f44b8145c1b66119014383ba⟩,
⟨5345,0x6741a00c8050026012208b,14,0x60a8e511a2236809be136927264e486350d9d1b3c44d07a98da7⟩,
⟨5346,0x1af60ce03e41c20d8068033c14009d04581800ac054,21,0x140528522baca5e11c014803b907760db81f063674a2d94561b66435486a0af9227444d07a98da7⟩,
⟨5347,0x8c822c0b603e00f8074032016,7,0xef41f8854011dc3d4c6d38002⟩,
⟨5346,0x35ec0f9070836019e0c8050027413009104581800ac054,3,0x5388a708e69⟩,
⟨5348,0x84409a0490168050010005,4,0x3801bc099010d⟩,
⟨5350,0x7083341900a004e826012208b,8,0x29c236a07338f871f0644d07a98da7⟩,
⟨1031,0x1ac8d3704781c20a004c024411606002d816406e01f,49,0x14e4138202eca73027409d60c34000840605d208d02c289fb29c414a4a719465096e51a8a38929f25384a88203945600042e1c3e6057711dc3d4c6d38427097a0a1c5498495092c1190a24905f1b5636b06d6897028b803946d983ba⟩,
⟨5351,0x69b81e4098048822c0c005a02c812406e01f,50,0x35001900cfe2e8c81b0e6d284e53849c903f41f064b240008529227451c401a81e003b42f98a3503a9093036c089a145b28ac36cc00107cc11dc0394a4e0427030c435057c8f531b4e12f41438a9309361190a24905f1b5636b06d683ba⟩,
⟨1031,0x3591a6e079026012208b030016406e01f,50,0x17c09731336067c0bf0585138227eca7314e2000214a4a32803503c012dca351306253c51c495992b2256c101ca738496092a2a4ca2b00020f9823b87a98da72938109c0c304bd12e051700728db308c8512482f8dab1b5836b414383ba⟩,
⟨5352,0x35edac808f03e41c20d8064028013a098048822c0c005b01f007c02c007,8,0x13f6538811a0a7014b451586d98002⟩,
⟨5353,0x1b220a4047811605a02c013c09a04901b807c010007,15,0x24d451d021a05d625cc0cf817e28b651586d980020aee23b87a98da7⟩,
⟨5354,0x35919a2070832014009d04c024411605a02c00dc03e007,47,0xf9c49a8a61148a29e46038a9d23b43e407c68ac21dc80fd06df0db829c239a44fd94e91b3a12f4143929d25604a70979129f28d42ee45e31471254411e0001097028b823b8232145b1f0644d07a98da713825398a2b0db3⟩,
⟨5355,0x1bd6da705e01f80f80458160092037,14,0x3fb091817ca30d063508ee1ea6369c5dc8bc628e2516ca2b0db3⟩,
⟨5352,0x6d3b5919a2070832014009d04c024411606002c00dc03e007,35,0x53a08fe14eb1f2036f8a708e6913f608d055594ea1b3a516ca2b0577084e4ac094e134a25405194a351471254411e0001097028b836cc47704641f0644d07a98da7⟩,
⟨5346,0xd7b6b2040a14c0a403e41c20d8064028013a098048822c0e406a030016c0b004401f007c02c008,20,0x16642c64496821e043a25cc4cd89fb29c410305380a5a000425c0a2e12b013825398a2b0db3⟩,
⟨5356,0x6eab4dc2050a404a01f20f2070836016e091045816009e04d02480dc010005,31,0x4df8a59142a174a2de44c810e616322d2833c821e023808744b98c3418d452705e30b7d24d8516ca2b0db31b602e1c0990bed227444d07a98da7⟩,
⟨5346,0xd6469b81f20f206c0274130091045818006e01f,68,0x26029845280c07153a3e407c68ac21dc836f86dc14e11cd227eca7614e21b3a15dc21390d415f212f494e12a125fa4a7496312f2253e5194a350bb9178c3e0c89a0132000253a05be926c28e24a8823c000211dc3d4c6d3846428b636c05c384072892417c6d58dac1b5a0a1c4e094e6030c5270a2b097028b803946d983ba⟩,
⟨5356,0x1bd6da705e02900f8070832014009d04c0244116058024811006e008,15,0x538451a8da8043e3e404cb94eb17ca30d063514711f0644d07a98da7⟩,
⟨5346,0x3591a6e0790274130091045818006e01f,56,0x13202c645d2821e043e39b451a94e11b503e348fe14e229d804c800094e8138253987c191342938061825e828725384bc894f934a254051a85e30b7d24d851c49510478080e00084b8145c01ca23b87a98da708c8512482f8dab1b5836b4a2d94561b6636c05c383ba⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨5350,0x34dc0f204c024411607802c013409204401b807c03a005,60,0x26fc3f645d28da016f444605968975146a19f033c8c070222043c08606200a8a006814f086900da031461a0c6a22681f30072949c084e061825e828725544a74979129f17722f185be926c28e24a8823c000228b651586d98db0170e15004770f531b4e0fc4232144920be36ac6d60dad⟩,
⟨5352,0x10e83781ac0d0067832011604e,9,0x1176186227e44f913e4279831a86cf0daf⟩,
⟨5356,0x35900e106d83581900a004c024411604e,18,0x60a8e511a2236809b3937929d0470873489fb18d436746cf14561b6644d07a98da7⟩,
⟨5350,0x1a6e079026012208b03c016009e04d02480dc03e01d,28,0x29cc04c800094e9097a0a1c958129c25e44a7ca3514712544538c23c0002084e15dc4770f531b4e1190a24905f1b5636b06d683ba⟩,
⟨5353,0x11083701a80d0066832011604c,8,0x22c2452c4d909b827be4f1c6ce8daf⟩,
⟨5356,0xd6469b81f20f206c826012208b02c00dc03e01d,42,0x60a8e511a2236809b4137a29d2399c8d889c129cc53b08fe11f023ca2fb46350d9d1b3c44d0a2d945629380618a351471254411e0001097028b803946d988ee1ea6369c232144920be36ac6d60dad⟩,
⟨5357,0x8c83e01e40e105b828012208b0350160092037,34,0x9e20fb626fa4374a590e5a29ca2e9488c07f60fe053ac4238be5186831a83e608ee21aa44d07a98da726944a805dc8bc616fa49b0a3892a228b651586d98db0⟩,
⟨2976,0x3755b4e0c884001f20f206c02dc116070,20,0x246643bc873124917402e946d80c3418d4516ca2b0db321aa44d07a98da717da4de4a13937b⟩,
⟨5327,0x34dc21d0fc04001f20f6079036011607102c012406e019,35,0x1a80a6780010cfe04f85bc8287186831a889a129d17722f185be926c28e24a8823c000211dc3d4c6d3944920be36ac6d60dad28b651586d98db0170e2fb45d783ba⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<84 then (if page<42 then (if page<21 then (if page<10 then (if page<5 then (if page<2 then (if page<1 then 0x7e00f801e803c007600e801c8038006e00d4a720034006600c80188030005e00b8016802c005600a80140027004c0094a6f8024004600880108020003e007800e801c0036006800c8018002e005800a8014002600480088010001e0038006800c00160028a6980090010001c00300050008000c0008000 else 0x10001fc03f007d00f801ec03d007900f001dc03b007500e801cc039007100e001bc037006d00d801ac035006900d0019c033006500c8018c031006100c0017c02f005d00b8016c02d005900b0015c02b005500a8014c029005100a0013c027004d0098012c02500490090011c02300450088010c0210040) else (if page<3 then 0x18002fc05f00bc017602e805c80b8016e02d805a80b4016602c805880b0015e02b805680ac015602a805480a8014e029805280a40146028805080a0013e027804e809c0136026804c8098012e025804a809401260248048809028e4023c047008d0118022c04500890110021c04300850108020c0410081 else (if page<4 then 0x20604080808100290603f407e00fb01f403e407c00f701ec03d407a00f301e403c407800ef01dc03b407600eb01d403a407400e701cc039007180e201c2038006f80de01ba037006d80da01b2036006b80d601aa035006980d201a2034006780ce019a033006580ca0192031c06300c50188030c06100c1 else 0x28605080a08140027e04f809e813c027604e809c8138026e04d809a8134026604c80988130025e04b8096812c025604a80948128024e04980928124024604880908120023e047808e811c0236046808c0117022c045408a011302240444088010f021c5204086810c021604280848108020e04180828104))) else (if page<7 then (if page<6 then 0x30406040c0017f02fc05f40be017b02f405e40bc017702ec05d40ba017302e405c40b8016f02dc05b40b6016b02d405a4a4b816802ce05980b2816402c605880b0816002be05780ae815c02b605680ac815802ae05580aa815402a605480a88150029e05380a6814c029605280a48148028e05180a28144 else 0x38207000df81be037a06f00dd81ba037206e00db81b6036a06d00d981b2036206c00d781ae035a06b00d581aa035206a00d381a6034a06900d181a2034206800cf819e033a06700cd819a033206600cb819629d406540ca0193032406400c7818e031a06300c5818a031206200c394cd046806140c20183) else (if page<8 then 0x3fa07f00fd81fa03f207e00fb81f603ea16f00f981f203e252880f801ef03dc07b40f601eb03d407a40f401e703cc53380f281e403c60788a6294e003c207800ef81de03ba07700ed81da03b207600eb81d603aa532c0ea01d203a20740a4201cf039c07340e601cb039407240e401c6038a07100e181c2 else (if page<9 then 0x47608e811c8238046e08d811a8233046408c4118022f045c08b4116022b045408a41140227097a0898a6482250448088c11102210440087c10f021d0438086c10d0219043052c00c894ae042e085810a021304240844108020f041c0834106020b041408241040207040a08101018202040208000ff81fe else 0x4f009dc13b027504e809cc139027104e009bc137026d04d809ac135026904d0099c1330265291e0990131826229340984130025f04bc097412e025b04b4096412c025704ac095412a025304a40944128024f049c0934126024b049409241240247048c09141220243048453601208240047e08f811e823c)))) else (if page<15 then (if page<12 then (if page<11 then 0x56e0ad815a82b405660ac815882b0055e0ab815682ac05560aa815482a8054e0a9815282a405460a8815082a0053e0a7814e829c05360a6814c8298052e0a5814a829405260a481488290051e0a38146828c28f20a2c145028905100a1c143028505080a0c1410281050009fc13f027d04f809ec13d0279 else 0x5ec0bd417a02f305e40bc417802ef05dc0bb417602eb05d40ba417402e705cc0b9417202e305c40b8417002df05bc0b7416e02db05b40b6416c02d705ac0b5416a02d305a40b4416802cf059c0b3416602cb05940b2416402c7058c0b1416202c305840b0416002bf057c0af415e02bb05740ae4a4502b8) else (if page<13 then 0x6620cc0197832e042a0cb4196032b06540ca46dc870906500c9c193032529360c90191832206420c8018f831e063a0c7018d831a06320c6018b8316062a0c50189831206220c40187830e061a0c30185830a06120c201838306060a0c10181830206020c00a3d02ff05fc0bf417e02fb05f40be417c02f7 else (if page<14 then 0x6e40dc41b8036f06dc0db41b6036b06d40da41b4036706cc0d941b2036306c40d841b0035f06bc0d741ae035b06b40d641ac035706ac0d541aa035306a40d441a8034f069c0d341a6034b06940d241a40347068c0d141a2034306820d0019f833e067a0cf019d833a06720ce019b8336066a0cd01998332 else 0x7640ec41d803af075c0eb41d603ab07540ea41d403a7074c0e941d203a307440e841d0039f073c0e741ce039b07340e641cc0397072c0e541ca039307240e441c8038f071c0e341c6038b07140e241c40387070c0e141c2038307040e041c0037f06fc0df41be037b06f40de41bc037706ec0dd41ba0373))) else (if page<18 then (if page<16 then 0x7e00fbc1f703ed07d80fac1f503e907d00f9c1f303e507c80f8c1f103e129a20f801ef83de07ba0f701ed83da07b20f601eb83d607aa0f501e983d207a20f401e783ce079a0f301e583ca29a40f241e403c7078c0f141e203c307840f041e003bf077c0ef41de03bb07740ee41dc03b7076c0ed41da03b3 else (if page<17 then 0x85a10b0215842a085210a02138426084a109021184220842108020f8342083c107420e041b0834106420c0417082c105420a041308241044208040f0d3e1038206840c0816102820484080ad21018202840408061008a71840108000ffc1ff03fd07f80fec1fd03f907f00fdc1fb03f507e80fcc1f903f1 else 0x8d0119c233046508c8118c231046108c0117c22f045d08b8116c22d045908b0521c22b845608aa1150229845208a21140227844e089a5290a58844c089611282248448088e1118a6e04450888110c2210441088051d821f843e087a10f021d843a087210e021b8436086a10d02198432086210c0217842e)) else (if page<19 then 0x94e129825284a40946128825084a0093e127824e849c0936126824c8498092e125824a8494092612482488490091e1238246848c299e122c24504890910121c24304850908120c2410481090011fc23f047d08f811ec23d047908f011dc23b047508e811cc239047108e011bc237046d08d811ac2350469 else (if page<20 then 0x9ce139827284e409c6138827084e009be137826e84dc09b6136826c84d809ae135826a84d409a6134826884d0099e133826684cc0996132826484c8098e131826284c40986130826084c0097e12f825e04bb097412e425c04b7291612d825a84b4096612c825884b0095e12b825684ac095612a825484a8 else 0xa4c149429205230a441484290051f0a3c147428e051b0a34146428c05170a2c145428a05130a241444288050f0a1c1434286050b0a14142428405070a0c141428205030a04140428004ff09fc13f427e04fb09f413e427c04f709ec13d427a04f309e413c4278149109de13b827684ec09d613a827484e8))))) else (if page<31 then (if page<26 then (if page<23 then (if page<22 then 0xac415842b0055f0abc15742ae055b0ab415642ac05570aac15542aa05530aa415442a8054f0a9c15342a6147d0a9615282a485480a8e15182a285440a8615082a085400a7e14f829e853c0a7614e829c853813e014dc29b05350a6814cc299053129b414c0a7614e60a5e14b8296852b0a5414a42940527 else 0xb38166c2cd05990b30165c2cb05950b28164c2c905910b20163c2c7058d0b18162c2c505890b10161c2c305850b0853742c185820b0216002bf857e0afa15f02bd857a030c538820394de0af2539c2bc05770aec15d42ba05730ae415c42b8056f0adc15b42b6056b0ad453582b405670acc15942b20563) else (if page<24 then 0xbb8176c2ed05d90bb0175c2eb05d50ba8174c2e905d10ba0173c2e705cd0b98172c2e505c90b90171c2e314740b8a17102e185c20b8217002df85be0b7a16ec2dd05b90b7016dc2db05b50b6816cc2d905b10b6016bc2d705ad0b5816ac2d505a90b50169c2d305a50b48168c2d105a10b40167c2cf059d else (if page<25 then 0xc2e185830a86140c26184830886100c1e1838306860c0c16182830486080c0e181830286040c0621b830106010c0017fc2ff05fd0bf817ec2fd00020bf217e02fb85f60bea17d02f985f20be217c02f785ee0bda17b02f585ea0bd252e02f405e7294243f42f305e50bc8178c2f105e10bc0177c2ef05dd else 0xcac195432a06530ca41944328064f0c9c1934326064b0c94192432406470c8c191432206430c841904320063f0c7c18f431e063b0c7418e431c06370c6c18d431a06330c6418c4318062f0c5c18b4316062b0c5418a431406270c4c189431206230c441884310061f0c3c187430e061b0c34186430c1482))) else (if page<28 then (if page<27 then 0xd261a4834886900d1e1a38346868c0d161a2834486880d0e1a1834286840d061a0834086800cfe19f833e867c0cf619e833c94b5295e19e033b86760cea19d033986720ce219c0337866e0cda19b0335866a0cd219a033386660cca1990331866228f01984330065f0cbc197432e065b0cb4196432c0657 else 0xd9c1b3436606cb0d941b2436406c70d8c1b1436206c30d841b0436006bf0d7c1af435e06bb0d741ae435c06b70d6c1ad435a06b30d641ac435806af0d5c1ab407f01c70d581aac35506a90d501a9c35306a529661a9035186a20d421a8001480360d3c1a74a6d869c0d361a6834c86980d2e1a5834a8694) else (if page<29 then 0xe181c2c38507080e0e1c1838287040e061c0838087000dfe1bf837e86fc0df61be837c86f80dee1bd837a86f40de61bc837886f00dde1bb837686ec0dd61ba837486e80dce1b9837286e40dc61b8837094860dc01b7ca3f86de290a1b7436e06db0db41b6436c06d70daa1b5036986d20da2522036806cf else (if page<30 then 0xe8a1d103a1874229861d043a0073f0e7c1cf439e073b0e7452b4a5b07390e701cdc39b0735294652d0a5307340e661cc839887300e5e1cb839694cc0e581cac39507290e501c9c39307250e481c8c39107210e401c7c38f071d0e381c6c38d07190e301c5c38b07150e281c4c38907110e201c3c387070d else 0xf061e083c087800efe1df83be877c0ef61de83bc87780eee1dd83ba87740ee61dc83b887700ede1db83b6876c0ed61da83b487680ece1d983b287640ec61d883b0876028ee1d7c3af075d0eb81d6c3ad07590eb01d5c3ab07550ea81d4c3a907510ea01d3c3a7074d0e981d2c3a5074929b21d203a38746)))) else (if page<36 then (if page<33 then (if page<32 then 0xf861f083e087c00f7e1ef83de87bc0f761ee83dc87b80f6e1ed83da87b40f661ec83d887b00f5e1eb83d687ac0f561ea83d487a80f4e1e983d287a40f461e883d087a00f3e1e783ce879c0f361e683cc87980f2e1e583ca87940f261e483c887900f1e1e383c6878c0f161e283c487880f0e1e183c28784 else 0xffa1ff0a6a87fb0ff41fe43fc14d40fee53ac3fb07f529da1fd03f987f20fe21fc03f787ee0fda1fb03f587ea0fd21fa03f387e60fca1f903f187e20a581f843f007df0fbc1f743ee07db0fb41f643ec07d70fac1f543ea07d30fa41f443e807cf0f9c1f343e607cb02321f283e487c80f8e1f183e287c4) else (if page<34 then 0x106e20d841a8834106620c84188830105e4844417082d105820aca4e80bd105420a44140827104c2094412082310442084410081f103c207440e081b298c0394a4e08191030205c40b08152980205040988121022203c407080d1018202c40508091010201c4030810100a20104018802100220003ff87fe else (if page<35 then 0x10ee21d843a948d10e821cc439087110e021bc436886c10d621a8434886810ce2198432886410c62188430886010be217842e885c10b6216842c885810ae215842a885410a621484288850109e2138426884c109621284248848108e21184228844108621084208840107e20f841e883c107620e841c8838 else 0x116c526045a88b4116622c845888b0115e22b845688ac115622a845488a8114e229845288a41146228845088a0113e227844e889c1136226844c8898112e225844a8894112622484488890111e2238446888c111622284448888110e2218442888411062208440888010fe21f843e887c10f621e843c8878))) else (if page<39 then (if page<37 then 0x11ec23d447a08f311e423c447808ef11dc23b447608eb11d423a447408e711cc239447208e311c4238447008df11bc237446e08db11b4236446c08d711ac235446a08d311a4234446808cf119c233446608cb1194232446408c7118c231446208c31184230446008bf117c22f445e08bb117422e445c08b7 else (if page<38 then 0x126424c4498092f125c24b4496092b125424a44940927124c2494492092312442484490091f123c247448e091b1234246448c148028ea245c48b0915122851ec489891212222440487890e121a2430485890a121224204838906120a527c48209031204240448008ff11fc23f447e08fb11f423e447c08f7 else 0x12e425c44b8096f12dc25b44b6096b12d425a44b4096712cc25944b2096312c425844b0095f12bc25744ae095b12b425644ac095712ac25544aa095312a425444a8094f129c25344a6094b129425244a40947128c25144a20943128425044a0093f127c24f449e093b127424e449c0937126c24d449a0933)) else (if page<40 then 0x136226c0a7489af135c26b44d609ab135426a44d409a7134c26944d209a3134426844d0099f133c26744ce099b133426644cc0997132c26544ca0993132426444c8098f131c26344c6098b131426244c40987130c26144c20983130426044c0097f12fc25f44be097b12f425e44bc097712ec25d44ba0973 else (if page<41 then 0x13e253a04f789ee13da27b04f589ea13d227a04f389e613ca27904f189e213c227804ef89de13ba27704ed89da13b227604eb89d613aa27504e989d213a227404e789ce139a27304e589ca139227204e389c6138a27104e189c2138227004df89be137a26f04dd89ba137226e04db89b6136a26d04d989b2 else 0x146228c05178a2e145a28b05158a2a145228a05138a26144a28905118a221442288050f8a1e143a287050d8a1a1432286050b8a16142a28505098a12142228405078a0e141a28305058a0a141228205038a06140a28105018a02140228004ff89fe13fa27f04fd89fa13f227e04fb89f613ea27d04f989f2)))))) else (if page<63 then (if page<52 then (if page<47 then (if page<44 then (if page<43 then 0x14de29b85368a6c14d629a85348a6814ce29985328a6428e6298c5310a6114c0297c52f0a5d14b8296c52d0a5914b0295c52b0a5514a8294c5290a5114a0293c5270a4d1498292c5250a491490291c5230a451488290c5210a41148028fc51f0a3d147828ec51d0a39147003fc51b8a36146a28d05198a32 else 0x155c2ab45560aab15542aa45540aa7154c2a945520aa315442a845500a9f153c2a7454e0a9b15342a6454c0a97152c2a5454a0a9315242a445480a8f151c2a345460a8b15142a245440a87150c2a145420a8315042a045400a7f14fc29f453e0a7b14f452a053c8a7814ee29d853a8a7414e629c85388a70) else (if page<45 then 0x15d62ba85748ae815ce52ac5730ae515c82b8c5710ae129942b8056f94c115bc2b7456e0adb15b42b6456c0ad715ac2b5456a0ad315a42b445680acf159c2b345660acb15942b245640ac7158c2b145620ac315842b045600abf157c2af455e0abb15742ae455c0ab7156c2ad455a0ab315642ac45580aaf else (if page<46 then 0x16522ca05938b26164a2c905918b2216422c8058f8b1e163a2c7058d8b1a16322c6058b8b16162a2c505898b1216222c405878b0e161a2c3058594a016142c245840b07160c2c145820b0316042c045800aff15fc2bf457e0afb15f452a457c8af815ee2bd857a8af415e62bc85788af015de2bb85768aec else 0x16d42da45b40b6716cc2d945b20b6316c42d845b00b5f16bc2d745ae0b5b16b42d645ac0b5716ac2d545aa0b5316a42d445a80b4e169a2d305a58b4a16922d205a38b46168a2d105a18b4216822d0059f8b3e167a2cf059d8b3a16722ce059b8b36166a2cd05998b3216622cc05978b2e165a2cb05958b2a))) else (if page<49 then (if page<48 then 0x17562ea85d48ba8174e2e985d28ba417462e885d00b9f173c2e745ce0b9b17342e645cc0b97172c2e545ca0b9317242e445c80b8f171c2e345c60b8b17142e245c40b87170c2e145c20b8317042e045c00b7f16fc2df45be0b7b16f42de45bc0b7716ec2dd45ba0b7316e42dc45b80b6f16dc2db45b60b6b else 0x17d22fa05f38be617ca2f905f18be217c22f805ef8bde17ba52f4a6b8bdc17b62f685ec8bd817ae2f585ea8bd417a62f485e88bd0179e2f385e68bcc17962f285e48bc8178e2f185e28bc417862f085e08bc0177e2ef85de8bbc17762ee85dc8bb8176e2ed85da8bb417662ec85d88bb0175e2eb85d68bac) else (if page<50 then 0x1850309c6130c251848308c6110c211840307c60f0c1d1838306c60d0c191830305c60b0c151828304c6090c111820303ca728c0e181a30306058c0a181230206038c06180a30106018c02180230005ff8bfe17fa2ff05fd8bfa17f22fe05fb8bf617ea2fd05f98bf217e22fc05f78bee17da2fb05f58bea else (if page<51 then 0x18d0319c6330c6518c8318c6310c6118c0317c62f0c5d18b8316c62d0c5918b0315c62b0c5518a8314c6290c5118a0313c6270c4d1898312c6250c491890311c6230c451888310c6210c41188030fc61f0c3d187830ec61d0c39187030dc61b0c35186830cc6190c31186030bc6170c2d185830ac6150c29 else 0x194e32986528ca4194632886508ca0193e327864e8c9c1936326864c8c98192e325864a8c94192632486488c90191e32386468c8c191601046450c891910321c6430c851908320c6410c81190031fc63f0c7d18f831ec63d0c7918f031dc63b0c7518e831cc6390c7118e031bc6370c6d18d831ac6350c69)))) else (if page<57 then (if page<54 then (if page<53 then 0x19ce33986728ce419c633886708ce019be337866e8cdc19b6336866c8cd819ae335866a8cd419a633486688cd0199e33386668ccc199633286648cc8198e33186628cc4198633086608cc0197e32f865e8cbc197632e865c8cb8196e32d865a8cb4196632c86588cb0195e32b86568cac195632a86548ca8 else 0x1a4a34906918d22292634846900d1f1a3c347468e0d1b1a34346468c0d171a2c345468a0d131a2434446880d0f1a1c53106868d0c1a1634286848d081a0e34186828d041a0634086808d0019fe33f867e8cfc19f633e867c8cf819ee33d867a8cf419e633c86788cf019de33b86768cec19d633a86748ce8) else (if page<55 then 0x1ac635886b08d601abe35786ae8d5c1ab635686ac94ac1ab0355c6ab0d551aa8354c6a90d511aa0353c6a70d4d1a98352c6a50d491a90351c6a30d451a8820686a18d421a82350069f8d3e1a7a34f069d8d3a1a7234e069b8d361a6a34d06998d321a6234c06978d2e1a5a34b06958d2a1a5234a06938d26 else (if page<56 then 0x297653846cf0d9d1b38366c6cd0d991b30365c6cb0d951b28364c6c90d911b20363c6c70d8d1b18362c6c50d891b10361c6c30d851b0851f8a480d831b0436040640d801afe35f86be8d7c1af635e86bc8d781aee35d86ba8d741ae635c86b88d701ade35b86b68d6c1ad635a86b48d681ace35986b28d64 else 0x1ba8374c6e90dd11ba0373c6e70dcd1b98372c6e50dc91b90371c6e30dc51b88370c6e10dc11b8036fc6df0dbd1b7836ec6dd0db81b6e36d86da8db41b6636c836b0db11b6036bc6d70dad1b5836ac6d50da92972531c6d414a7297e52e86d38da6294a36945d08da41b463688a590da11b4053406cf94be))) else (if page<60 then (if page<58 then 0x1c28384c7090e111c20383c7070e0d1c18382c7050e091c10381c7030e051c08380c7010e011c0037fc6ff0dfd1bf837ec6fd0df91bf037dc6fb0df51be837cc6f90df11be037bc6f70ded1bd837ac6f50de91bd0379c6f30de51bc8378c6f10de11bc0377c6ef0ddd1bb8376c6ed0dd91bb0375c6eb0dd5 else (if page<59 then 0x1ca639487288e501c9e39387268e4c1c9639287248e481c8e39187228e441c8639087208e401c7e38f871e8e3c1c7638e871c8e381c6e38d8a5b8e351c6838cc7190e311c6038bc7170e2d1c5838ac7150e291c50389c7130e251c48388c7110e211c40387c70f0e1d1c38386c70d0e191c30385c70b0e15 else 0x1d263a487488e901d1e3a387468e8c1d163a287448e881d0e3a187428e841d063a087408e801cfe39f873e8e7c1cf639e873c8e781cee39d873a8e741ce639c87388e701cde39b87368e6c1cd639a87348e681cce39987328e641cc639887308e601cbe397872e8e5c1cb6396872c8e581cae395872a8e54)) else (if page<61 then 0x1da63b487688ed01d9e3b387668ecc1d963b287648ec81d8e3b187628ec41d863b087608ec01d7e3af875e8ebc1d763ae875c8eb81d6e3ad875a8eb41d663ac87588eb01d5e3ab87568eac1d563aa87548ea81d4e3a987528ea41d463a887508ea01d3e3a7874e8e9c1d363a6874c8e981d2e3a5874a8e94 else (if page<62 then 0x1e263c487888f101e1e3c387868f0c1e163c287848f081e0e3c187828f041e063c087808f001dfe3bf877e8efc1df63be877c8ef81dee3bd877a8ef41de63bc87788ef01dde3bb87768eec1dd63ba87748ee81dce3b987728ee41dc63b887708ee01dbe3b7876e8edc1db63b6876c8ed81dae3b5876a8ed4 else 0x1ea43d447a80f4f1e9c3d347a60f4b1e943d247a40f471e8c3d147a20f431e843d047a00f3f1e7c3cf479e0f3b1e743ce479c0f371e6c3cd479a0f331e643cc47980f2f1e5c52a87968f2c1e563ca87948f281e4e3c987928f241e463c887908f201e3e3c7878e8f1c1e363c6878c8f181e2e3c5878a8f14))))) else (if page<73 then (if page<68 then (if page<65 then (if page<64 then 0x1f203e3c7c70f8d1f183e2c7c50f891f103e1c7c30f851f083e0c7c10f811f003dfc7bf0f7d1ef83dec7bd147c1ef23de07bb8f761eea3dd07b98f721ee23dc07b78f6e1eda3db07b58f6a1ed23da07b38f661eca3d907b18f621ec23d807af8f5e1eba3d707ad8f5a1eb23d607ab8f561eaa52647aa0f53 else 0x1f9c3f347e60fcb1f943f247e40fc71f8c3f147e20fc31f843f047e00fbf1f7c3ef47de0fbb1f743ee47dc0fb71f6c07d07da8fb429243ecc7d90fb11f603ebc7d70fad1f583eac7d50fa91f503e9c7d30fa51f483e8c7d10fa11f403e7c7cf0f9d1f383e6c7cd0f991f303e5c7cb0f951f283e4c7c90f91) else (if page<66 then 0x201c4034806100b201440248041007200c40148021003200440048000fff1ffc3ff47fe0ffb1ff43fe47fc0ff71fec3fd47fa0ff31fe43fc47f80fef1fdc3fb47f60feb1fd43fa47f40fe71fcc3f947f20fe31fc43f847f00fdf1fbc3f747ee0fdb1fb43f647ec0fd71fac3f547ea0fd31fa43f447e80fcf else (if page<67 then 0x209a4130825904a209252308241047208c4114822104320844104820103f207c40f481e103b207440e481c1037206c40d481a1033206440c4818102f205c40b4816102b205440a48141027204c4094812102320444084810101f203c407480e101b2034406480c1017202c405480a101320244044808100f else 0x2118422c84510892110421c84310852108420c8411081210041fc83f107d20f841ec83d107920f041dc83b107520e841cc839107120e041bc837106d20d841ac835106920d0419c833106520c8418c831149620c2418082f905e20ba417082d905a20b2416082b905620aa4150829905220a24140827904e))) else (if page<70 then (if page<69 then 0x2198432c86510c92190431c86310c52188430c86110c1218042fc85f10bd217842ec85d10b9217042dc85b10b5216842cc85910b1216042bc85710ad215842ac85510a92150429c85310a52148428c85110a12140427c84f109d2138426c84d10992130425c84b10952128424c84910912120423c847108d else 0x220e4418882910422064408880910021fe43f887e10fb21f443e487c10f721ec43d487a10f321e443c4878148921de43b887694c221d843ac87510e921d0439c87310e521c8438c87110e121c0081886f81d321bc437486e10db21b4471486c90d821ae435886a94bc21a8434c86910d121a0433c86710cd) else (if page<71 then 0x228c45148a21143228445048a0113f227c44f489e113b227444e489c1137226c44d489a1133226444c4898112f225c44b4896112b225444a48941127224c4494892112322444484890111f223c447488e111b2234446488c1117222c445488a111322244444a4a1110221e4438886910c221644288849108 else (if page<72 then 0x230c46148c21183230446048c0117f22fc45f48be117b22f445e48bc117722ec45d48ba117322e445c48b8116f22dc45b48b6116b22d445a48b4116722cc45948b2116322c445848b0115f22bc45748ae115b22b445648ac115722ac45548aa115322a445448a8114f229c45348a6114b229445248a41147 else 0x238e47188e211c3238447048e011bf237c46f48de11bb237446e48dc11b7236c46d48da11b3236446c48d811af235c46b48d611ab235446a48d411a7234c46948d211a3234446848d0119f233c46748ce119b233446648cc1197232c46548ca1193232446448c8118f231c46348c6118b231446248c41187)))) else (if page<78 then (if page<75 then (if page<74 then 0x240c481490212032404480490011ff23fc47f48fe11fb23f447e48fc11f723ec47d48fa11f323e447c48f811ef23dc47b48f611eb23d447a48f411e723cc47948f211e3299047888f091e023be47788ee91dc23b647688ec91d823ae47588ea91d423a647488e891d0239e47388e691cc239647288e491c8 else 0x2488490c9211241248048fc91f123d247848ec91d1239247048dc91b149e246a48d09199232246248c0917922e245a48b0915922a245248a09139226244a489091192222442488090f921e243a487090d921a2432486090b9216242a485090992122420483c907148e241a4830905920a241248209039495) else (if page<76 then 0x25084a0c9411281250049fc93f127d24f849ec93d127924f049dc93b127524e849cc939127124e049bc937126d24d849ac935126924d0499c933126524c8498c931126124c0497c92f125d24b8496c92d125924b0495c92b125524a8494c929125124a0493c927124d2498492c92512492490491c9231245 else (if page<77 then 0x25884b0c96112c125804afc95f12bd25784aec95d12b925704adc95b12b525684acc95912b125604abc95712ad25584aac95512a925504a9c95312a525484a8c95112a125404a7c94f129d25384a6c94d129925304a5c94b129525284a4c949129125204a3c947128d25184a2c945128925104a1c9431285 else 0x26084c0c981130126004bfc97f12fd25f84bec97d12f925f04bdc97b12f525e84bcc97912f125e04bbc97712ed25d84bac97512e925d04b9c97312e525c84b8c97112e125c04b7c96f12dd25b84b6c96d12d925b04b5c96b12d525a84b4c96912d125a04b3c96712cd25984b2c96512c925904b1c96312c5))) else (if page<81 then (if page<79 then 0x26884d0c9a1134126804cfc99f133d26784cec99d133926704cdc99b133526684ccc999133126604cbc997132d26584cac995132926504c9c993132526484c8c991132126404c7c98f131d26384c6c98d131926304c5c98b131526284c4c989131126204c3c987130d26184c2c985130926104c1c9831305 else (if page<80 then 0x27084e0c9c1138127004dfc9bf137d26f84dec9bd137926f04ddc9bb137526e84dcc9b9137126e04dbc9b7136d26d84dac9b5136926d04d9c9b3136526c84d8c9b1136126c04d7c9af135d26b84d6c9ad135926b04d5c9ab135526a84d4c9a9135126a04d3c9a7134d26984d2c9a5134926904d1c9a31345 else 0x27884f0c9e113c127804efc9df13bd27784eec9dd13b927704edc9db13b527684ecc9d913b127604ebc9d713ad27584eac9d513a927504e9c9d313a527484e8c9d113a127404e7c9cf139d27384e6c9cd139927304e5c9cb139527284e4c9c9139127204e3c9c7138d27184e2c9c5138927104e1c9c31385)) else (if page<82 then 0x2808500ca01140128004ffc9ff13fd27f84fec9fd13f927f04fdc9fb13f527e84fcc9f913f127e04fbc9f713ed27d84fac9f513e927d04f9c9f313e527c84f8c9f113e127c04f7c9ef13dd27b84f6c9ed13d927b04f5c9eb13d527a84f4c9e913d127a04f3c9e713cd27984f2c9e513c927904f1c9e313c5 else (if page<83 then 0x2888510ca211441288050fca1f143d287850eca1d1439287050dca1b1435286850cca191431286050bca17142d285850aca1514292850509ca1314252848508ca1114212840507ca0f141d2838506ca0d14192830505ca0b14152828504ca0914112820503ca07140d2818502ca0514092810501ca031405 else 0xa38947028de51b8a36946c28d651a8a34946828ce5198a32946428c65188a30946028be5178a2e945c28b65168a2c945828ae5158a2a945428a65148a289450169e513ca27144d2898512ca2514492890511ca231445))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 46, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<5358) : wantedMask i=outRhs i := by
  by_cases hh42 : i<2688
  · by_cases hh21 : i<1344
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
        · by_cases hh18 : i<1152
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
          · by_cases hh19 : i<1216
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
    · by_cases hh31 : i<1984
      · by_cases hh26 : i<1664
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
            · by_cases hh30 : i<1920
              · have h := outPg1856 ⟨i-1856,by omega⟩
                rw [show 1856+(i-1856)=i by omega] at h
                exact h
              · have h := outPg1920 ⟨i-1920,by omega⟩
                rw [show 1920+(i-1920)=i by omega] at h
                exact h
      · by_cases hh36 : i<2304
        · by_cases hh33 : i<2112
          · by_cases hh32 : i<2048
            · have h := outPg1984 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
            · have h := outPg2048 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
          · by_cases hh34 : i<2176
            · have h := outPg2112 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
            · by_cases hh35 : i<2240
              · have h := outPg2176 ⟨i-2176,by omega⟩
                rw [show 2176+(i-2176)=i by omega] at h
                exact h
              · have h := outPg2240 ⟨i-2240,by omega⟩
                rw [show 2240+(i-2240)=i by omega] at h
                exact h
        · by_cases hh39 : i<2496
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
          · by_cases hh40 : i<2560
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
  · by_cases hh63 : i<4032
    · by_cases hh52 : i<3328
      · by_cases hh47 : i<3008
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
      · by_cases hh57 : i<3648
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
        · by_cases hh60 : i<3840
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
    · by_cases hh73 : i<4672
      · by_cases hh68 : i<4352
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
      · by_cases hh78 : i<4992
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
        · by_cases hh81 : i<5184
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
          · by_cases hh82 : i<5248
            · have h := outPg5184 ⟨i-5184,by omega⟩
              rw [show 5184+(i-5184)=i by omega] at h
              exact h
            · by_cases hh83 : i<5312
              · have h := outPg5248 ⟨i-5248,by omega⟩
                rw [show 5248+(i-5248)=i by omega] at h
                exact h
              · have h := outPg5312 ⟨i-5312,by omega⟩
                rw [show 5312+(i-5312)=i by omega] at h
                exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<5234, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Bank16890) j)) : ∀ i<5358, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  exact U25CarryPilot.exactCore
