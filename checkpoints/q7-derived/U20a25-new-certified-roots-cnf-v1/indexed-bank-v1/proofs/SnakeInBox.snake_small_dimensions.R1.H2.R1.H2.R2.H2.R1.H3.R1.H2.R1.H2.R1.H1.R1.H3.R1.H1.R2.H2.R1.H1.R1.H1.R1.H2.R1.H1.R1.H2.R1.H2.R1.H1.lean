import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
    let pair : Nat × Nat := if page<84 then (if page<42 then (if page<21 then (if page<10 then (if page<5 then (if page<2 then (if page<1 then (0x1af143c031e0502318a018040200404318a0180411f1818060230dd59304f0908030d02160a02070802022a0a09030909032eab028b30027e4f0908100904019d0c40030d031507025a33841202083e031a1f0606300c0301c020180711050201e01807030e050203c4041c1904032ed802b237493b3409010b0c0a02161c1c05050e0407070a0a0230e002cb20510f072907033782082913040332d00c2f20204020210f090332dc01c0160a10010e070301af220711020110070403c520020518031d070c05031b02a201d920010f040b080332dc01cf0220040a09070203cd08180808080408080214111c030c05045b33a10401a4040c030306090236ee04350321050336f22d0803041d06032f8d02b449082f2908101409032ed802a148496f09010211090302bd33d2205b39050401af260a0c1a05042d33cf01800e140d2507053793010603d5010603d1010603cd010603c9010603c5010603c0010610080705201008070301b333990f1119074f312107080b0433fa0c250702080c04010603050c0403120b050b0305040309010205020031be018602010183010101e0100807040201f008040341050104b43284380c0228060103ad010503a9010503a038040321050131cc201805057a0414080101952b3906180d06011001d0010f0c010209040c0a0101c020100f040201c0201c030905011001d70a0e10080706080101c02010080705060132c201023698018c0202018501020804020201c02018070302040700,554) else (0x33b10280240304338d03d8380319010408080271018007071206060201872d02a52d32a8045c350803378a042510030502180d04081d0b07010c090101a9107061020d0f090335100b0c0136ef01083801a80208349910102510080729080401c020100304019f2127090f050333c4360c251d050608042511070504030c09030425040c030309070133e5040801c80402380102202002021801023001031010020208010233d21c030c0d1c018f070333e5091728030185060333e50642030e7706033c01031c01030c0408030103db2fb103a310542018070203bc08111404070d070234af01f807033d0451070330a402e1018021120e1508080204b5328a431d14040f070332dc507f071a050630fa01b60804360705040106080b03260a09081505040c080703120305070801060101061ad20202061ad102023c01022ed903b308670403202002021c0102300103101002020c0102380103180103080802020404020101cf140d0305018732ff01e0030701a708020e020806042d33d901e003071b028301ce121001070741090232860408340417390702432eac02b37a0640203008023192740c2f181928070236d70324042825060230ff01f00708063b58070532fe204027122006043485120807110f060334aa0e2a291b2517060a082103050d00,487)) else (if page<3 then (0x328804018303024001023001020801020410020133cd0411076e08100202420a0233f20c0a080302020807350a0201852f34bd0265020c35010301230c0236da0107038c180206039b142904061e060201b35d33d5020a0204260c022c01021d1f030205061d1402019c0b08042a05075b33ae1b027c0f10230204010902180e020f0385070f121c04010509150b0204b531eb1f241c1c0401170c0a0230b503953302030520030f0901328a0e1808060c17110705040e0c02018e320f121707070d08012f30871b028301804e121001460a0232f1060805234828093e090201a708020707020f070301e0100b030401e001100a0438060231863b0410018c050333d43003040c1406032d01f92fd601b0301c0606780b0a030199070f0918083007022f8502b301804020050332b102b121780e0802100f11270b0231b8372020690126070236da0c35030436e605300f1c050201c027020431c61b213807180818080302ea6018072612060302a301af1237040401c130070718050201f008070315050201c30419100403600197080c04320f070333b62f09172803462007090f0b02318a7b085d0118060332dc01af180f0a110603318a0180600117010e070232d05c643e0d050233af01fc0d375b20060401c01b0204019f300c24040337241b0a0e0c06031008070520070603348601893a031a1c03070332d001db1012040401e101061c0e1b01020c060204b52ebc1c03a90188050302eb308503bf67040435aa08385030050401c01728030332c202e901bd0226050302a72801980f040602a728019f083005230703318a01e11806040301e535b12404080c050700,609) else (if page<4 then (0x30a102bb01802f04052f853f02fc26091819100802318a018040200f0503600e080903060807120e090b0202d22eac03a310441c13051b0901318a0180370a1f18011a080133d16116380402318a0180410e0824060236da250335040301bb140c21040301bb14111c040332a55940241b091803080232e14e01fc0242018103011701020b0202a101ed0f0d020118070103953804061203031508010189018734c8020606171108033001cf12120c30060201e0130c032d0502160a08781f050332d37128072105043384502047091728070201f92f8503ea0921050301e302a42f8502d80192200a1e080233ac303817141406022f8502b301b7092f05032d33fb01b73018050333ac095d1903020211080302eb33ab0a43330a050908032d33fb01b345040401c137020407091711040436a05f210707050332c401e70a08040401f1070106040371412317040401c12614041005025729040f05030d070232d5504f1f01390603019f3029030302d001072d02a5318a01cf0821060301c0012017040336de24190a12050302ff30f931019738050432f004b7020504a80f0709070502019901020b3601030109020d0b0301c02117030404b532ae380505120106080201b55b01f72f8502eb018a39070304872f8503ea0c38050336fb0417030436f60c14030402d2318a2501aa082406032d3488713e2e020208070c0a0330a1028b30027e4f210304140a012f9002f8041f14240f1a1309010601900a060107010612210a02318a01801f221622090702328a5d030117010207080201db100e01020304070201c00f111f0311060101b11ac6020201b31ac510050400,608) else (0x1b3018733bd145324500701018933a31812025a180408490a0136de080c030336da150318040236e3130903084806012d2d2e2d3284141101f807030c1217780e0236da0c0c030336e30305071c4406011b02834e01890910030c080301e0100807040301d709100b04034107011010020218010308040c04090503080802021c01030c0103040440030136e308040321050203a41804031105021b02834e018909100f03023f0a0132b20608380801020c080231b87710390f083c070132d458062208381e35080131ef4041250333060136da0c090324090603038c0c090329050436f210020510038c1c09031904062d090101f730cf01801031372b070132f003e707181805032d5b2d32d357204039080433e701f00f0a373c0f0d0f090301e30d080720050232f003a641071424060301b728020414040b0d0818060201c11e020401ef010801bd2001b608120807120e0902338d03ca0f0a0e29060330a403e10207070a071907240a012d33f901df120e050301af1138030430fc0190084f11050430fc01900858040501c03008070321060101b11ab6020201b31ab502024001022d33a901f807213306022d33d901f0080724060220010232a96e0c090402080102042002010c038408020b02151e13090236da28020636fa081904060e1f07013191792618110504318a0180400f082106022d01f931866f1c042c251c09024330df7a064021060331850185241802021c0401171b050c00,542)))) else (if page<7 then (if page<6 then (0x31e6094e3222220408080201e1170705030a0601380102180102300103101002020801023e01031e01030e020803010401013e01021e0102300103101002020e010238010318010308080202060202012f33fb42027c30080721090236d1010703930107038b01070387010702ff40201008060107080002d21920070413060302eb010702e7010702e3010702df010702da010702d720100804040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f008060141050101c0300807040230030606040201c0300e030301c038020401f008060121050131f5150f111509016918090132ac2a56402a15090810090a0201c0201807040201c0201e030301c038020401e018060111050102d75028060105040612100a011001d0100e010504060a090101c020100f040201c0201e030301c030020401e0100e01090501042c040802051d070201b45b01f72fcb01a5621e421e281a0d050c0a0c100202b1396c0a410203100a040a0101c0201008070306013796020f0705040502050c0a0230b630024e304f050408100212040d0202ea6c0a4102030407050a0202060d0001e132f6040b0f23180712166c0b01018701e132f6106c0c0b61050900,455) else (0x5a019f2ed13402e012023f0187090201e001180605050301d7190f03023306022d31d301b81f09100f3a08670a036001970809073206046001900f091f1a0f0f080202d030e61f101001a110030c090a0101e019040205050707010a290609060516070201c02010030401c00f18090f0306070130e60180402010050303d730dd2702065a1e0809340d140c023487320631070185060433f701c31d251008060201b828100f3a08670704019f28082104042d31fd018e11411e010925410a0501c020020501c11f10030432ac3050018404090f0f0803080e0a0711050401c10629010e05030a764019120f050a05090201c0201f030401c030020501e0100f0302040601318a0180053b200117160802018e322117070504018e3220180106070802080a0010100202180802021e01030e0103060240030136ef1008071108060332c56801fe060c01860130050207220c0120010230100202380103080802023e01030e0103060220030102a631c1192803050706310221180c0201c0380705090a1807015b33e76001271d03010e090102160d0102b201c30c111f05020180780705091006021001e10707090706020601da030319020412080130010220200202100102380103180802023e01031e0103060210030101bd12020601c30c111e01090f070101c02018030401e10e0907050d0601082f018029081106080a070a00,515)) else (if page<8 then (0x1af300206348f01b011070811060401c001060f03020430050501c12f0205348701b52c030534a83501aa110405180703020c0806042e34fd061e5a180e051e07070b0301e70a080605050201c0300f030401c038020501f0080703021c0601338e610f070918190f190901318a0180370c14210602318a7b083d2018060235ab021c29371807060b1401040e0d04192603020c050502eb33b5373f0a050632db01913f030707070504180a01318a01800d3339050234880180570a180502348801804f200901170701328a183f0a07110603318a0180600117010215080134a6019d1a3a070710070232f004aa0d070907060232d401853b38040402b301c02018040431a702b301cf2009010611080101b22c03010e050e0702018801b532fc1a1c0517151102061622021f0f0301c0201807040301d72404030e050101c11e1907140d060131b80180370c1d2406022f339177330214300f0a1f1f120e150e02318a01804020180503329302ad48086007090c08022ed802b201803828190603318a0180570a180b06022f33a5353248050331b841401046050401b718082804031e625f19070519070302e9338d562a2a070710080310570a4f270a0e050b090334a9780a021c172107042d33af01bb25040501c020020501c11f18030436d608490705050543380510030407070301b70a3803044601ed01a61129050502b301c0020602cf040806105a1006020e0220190d04517f050c100106070301d90719040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c0601018a45181e0513040705020a080c00,599) else (if page<9 then (0x4a201032018020230010310100202018d333f03033001031008080301400103200103211ab20204231ab11e0206050120100e01077d0602400103200402020202040301308a01e0180d6a05034a0104201f02022e30ce019005035116031c090231e84702043001036a0104100f02022f30bd018801b608330707019009046110070804024a3802037a08070109050061480c0305073507420f0f410c0101e0100807033e060101e010020501e10f0807040301e010090605050201e0100f030401e018020501f0080703023c060132d32603486739060102e931c3113f78050233ef0f020734b96a0e010712060536d70f0a0f080719280801348701bf02080720060201e1170106051b060234b82a291b052017060a080a0201af1435030335ed571a111028060302a301c0012f08050301952b310707050202339f38018a2e0b060332ff01b808030421060101c0300807031e0601329702a8040201972006027131e601832718050301b1102f03040503191709050435ad7e12070920060535ad7e1909150b060f080301af12300e04030e724f29070509070301c027020501c126020533df01dd0206348301b90206348f01ad020601a70806231107051c080900,452) else (0x3aa010503a7010503a20105039f0105039b0105300c0222203006040385012120040c0222080136a0241a142e05043e5722281205040e2807050c2c04252b01290707071f0f0104b5328a052209100f111809022f01cb318a1f1808465c0803318a4f36020831210703318a0180053218120603318a0180053b0f110117160901318a0180053b0f2a15070131a237400e1a184314080101952b01370710060232f003d463030536c42b380709050301c03305070f0501318a0180053b0f11180c0a0901018e32210e090106070335af7229091724040708090101f008070302130602318a0180053b380c03070801318a770e5c0e0a0f060a0900339a0711032d1015018a0801018001011010020218010308084003012001035919fa02045b19f91e030308023e030120043c030134ef71370301048220020238010320085810040334a7112a0180060a060331bc02fd29283f1906040608200b011e1ab802031e1ab7020340010308021e03010804020202021c0301103002022020020204a2010320100202380103180810030140010308020e030136cc4d1f0203040d07014004020202020c030101cb2fa1018801b608320107019707090b0142010308380202202008090400,457))))) else (if page<15 then (if page<12 then (if page<11 then (0x180601c030502b301f0020601807002065101801f030601e0100c03030638070134b00f15036410080102040517210d0130e3039d2b070a020a0702038c0c41030436eb010603ad010603a8010603a5010603a00106039d01060398300c030918060133af02a0071504403b0908030904140d01348401bb0b15210311070101c0201c03030e0601048931e1045c41050331b47e02611b0c06025b651b101405032d358d5b045c0505019f1c41030401c13b020401c11a21030401c0201c03040301e11b020532d07477110102060302fb5e021a020109070201c0201f030401fc0303060402048731e304253741080408090101cf1c02181c050501eb021804140403070402ae01aa1c0218021a02010902060c0135cb0c080a0e0513070233ad323707170b154e040106080c0202ae01817e03043a03d4020802b101dd021a0201090305090101c020100f040301e00709070803020c080034e10101019d33c6020133b001017132c30c01a3040133b40c0201a1040133dc0102038b018702010180010160010140010130010124010136b84423030122010133c601801d030110010101fc030909040101c020100f060501040101020b0200032119040f24060103af300c02220a0600,459) else (0x36e60a290f061b060136e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a19071712080160673701111027070460673701111f18070435ad4737120d23060501c7081107170111070101c0201e01050c060101c0201e010905022f864503c7041a010306080201c03e020501e01e01050408060101c00f14100c050230b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e030120083803012f8502b3018040202b060133b1040c04080601290f0a5a0b024001021001020420020102a432a3020208180201318a6120105e0913070110300202201010030132880a02065d0c06070240010320010304020e0301400802020206080301043c020220200202201c020230010310100202300103100c04030101c020100c0305014001032001031002020d0400018060100c03033e07012d32cf0180610f18060233d1611b0c0402027e6010020d0603018060100c03050301fe01eb060c020906022d32cf7b08382522070332d16b10086d120603018060100f0306380c0800,410)) else (if page<13 then (0x31e1010431c320200185040231f9200183030301c0201f03020c06011731c2202066200b07012eef02ea40090180050232810e7b030202a52dfe03a22071050230a302f32f090c0e6e070201c0201f0306050231b11041030531b1210f051c156f070301c0201f05040301c03f020501e01f02051a061903020408070131e120018c05040131802017097106021008000180010160200202700103101002027e01031e01030e024003010180010320010310043c0301018001032001031001030208020204043803014001021001020220020108180201103002022020020208180202201010030140010320010302040c0301200802020404080301202002022d31fd019f411e0109670803201e02021010020230010332ac01c03f0a07110603100103020e020f040030ff01f00f0504384c0614090233a16a060e060502018060100e01053c070130b71b01fd542c5d0310180902018060100e010906020180600d120404018060100f04040180601e0305018070020601e0100e010504380e0800,387) else (if page<14 then (0x32ef010331d9023b400402103002022f85048a020330b801c03f0355050320200202200103101010030133c42807122603020517090230b61801a83f0a0806090f090132e002cd02027a07180939090232dc7d32180f0a06030180403f0a071106020180403f1210050240010320020e030103db2f8502af5b045c44070201c00f3003061b06020180403f090b100602348f69671d0705024001032004020232ce020189371e07061101020c0b012f8602ac7d043c1236070201e00718032d050232ac0180403f0502210702018d33170a1e05022f8504aa02034001032008020232d401853b39040335e6030704030a0603020602020e571b172a1a06030401030201914d030a12020408090101bd12111e0109050701018d33201807050307017032d63737091f0111080031e601022f31b702018004012f851a02c739081f7a07012ed2181b516a018f202011280a022f8501bb01af141d100603318a1c03110c03090418780a012eea1b01bb0196193128017709012eea0198340a01960c0d110303100a2927140f0201e0100f03023c060101e01f020501f00f03020438060134c4500a26262a060131907f20211f200a0720090101c0300f03021c060130e901d501b70709290609080301e331c2018d482f1030194e021806020708191001019e2f85038a10018905023381107613040201c0300f0303020a02290a0906023381100183030401c03f020501f00f030204180601328f200183030230a20390030710041559060a0e100c00,558) else (0x393010518040242201804024209010612060103020c3608010b040c0411330601039803041f0405039807051a02041d0702067e7b06110703041c0403250c01011a020b1a1b0d070133af01fc024232113b0201030105090901020b110132d4516e0304038c071801400502039318011030050233ae21060c0264180e231e07120c0034843b040201ca0501018001011b02d10189200402101040030120010310023e03012001031004020202023c03015b01f730f00180600102250f09021b03d12903032001031008020202060202040438030132f91b3708213037070101ff060a20040232c51b02ce7c10201030080133c401032e338006127705023392023b400402202002023392026b0303339867020333b54a02033010020233b2126e030332914f37030334ab0104019d339007092005014330b70180403f0a071f080140010310021e03011b01db767a0f05043b080240010310041c03012f8502b36120105e060230861b02d8018230180602028a60601f26120602348d01033392027b0303400103100103019d3397020408783e0908050233d701e52d07070502020602020404020233f8482a0186040433f801ee0307040318070136f018110e010915110800,455)))) else (if page<18 then (if page<16 then (0x40020203014201b607122907210115090001872d0187019e2d5b2fce01af490722730c0103871c09030436e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007011206050711032d0701018830b0018037090f080908023585064d2d3c0424070136e4010534d437020432fc7d0334040407061b1c0414060203953802020212060201872d34e248030203300f090336e3010603a5010603a00106039c0106039901060395010603903802050703021c040607050307121c04060e090236960a3e050c270a0e0803070801101d0a09070302eb308503f30c2711070510090132ac245c5f081a070107100a024c3303020202020608040c3303020406020c040c0a012ed802b201803f102a0602318a018708022f21180b0801038c0441060e07060236fc1d03030533a40287018c1c021602010912030b0233af01fc020a14247e031b0102090c0136e339031409070601601f0302041724070301c01b21030401c0201c03030606012d31c2018d6001980708074a090301e32d34c70711480603019f222017070502402817050518060301c021020535ab473707071a1a07170106050c01318a0180370a1f180a070201be1d021c010207070201c0201803040707080210170a17070302140c001301000391010603860d11020b050203a6010503a30105039e0105039b0105039718040242120600,521) else (if page<17 then (0x2040403012d31aa02d423180601500803201e02023808020201c03e01050c0187060338010318010302060217040036e1010603a20106039f0106039a01060397010603920106038f1806011130060102d332882710062a230622090136a136072101190707020180350b35040621070135901b7e070708120705019907120f1a0706034001883601051c1e060418600b05018040380601051c070132f11b03d21230070713080132b6018078030312060201804137030401a907030e2a0706030180403806040401c03b0301110502018040380704040180403e0305018078020601c0380601050c10070136f0290601050207050e090101a320020532e102c901881e040501c1021d1e040361241d02011b060336fc010801be0108241d0201091201090801038e2316020109120102070a0101c0201e010504060134c612640a230e10070260019807120f38060332d42501b22107050201c02018030403018e301d1f0204031608000180010131b81a1603071007080a720a016001010801020440020128010124010135ad7e0711312206011e010110010103e01637090401380802010402060301308601e01c157205023c0102380802020404150300,448) else (0x1c021180204050101bd120e0a1701050119090030a201a21001c0012e01910701338801b71811180301850701328a010231e101022d31df02022eef02f04303022eef03902303022eac03ad0204018005012ed702f4407f04012f8501b301c01709220579080133a5200e127105012ed701b3019f22371806022f8501b301c01709220e700801308a01c020180316060231b0180202021c18030c0a6f0b012eef03b33d43040101e0180703023c060101e0180711040201e01f020501f80703020c3006012ffa1001c0171803100f4609022eea01ce7c442030012c1a290a012f85028b43250b370c02083f030608180e0130a303a3170861050203903807030e1006013288010431db047c0302308601052fdb01fc156f040201c0201f0302040601329f035d20040231d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f0010201b201cf29071111600701200102080102024002011030020104a82802012d32cf01f8071110202108014331d9066104024040020278010338082003010180010340010308041c030104c0010201c03807019004020180010340010308100202040c1003012f8501eb01e01f0908032d090901200103081808030130a102d82a281009600c050901400103200404170400,476))) else (if page<19 then (0x20010308023e030101ff030e13040220010308043c03010233cf019e0105050233cf060e0401860103023b090101f8010612040301f807030f1e0502359901032d34ee02032f34b43a03032001030801035b34ef02045b34ed020434c206018001100502020e0202040c30030134b80a087804030a0851271f28060132f9033047201b25070132ac01b0103f03020221080133ae06126f040203b2524103024001020820020134b3770e19194107110e230a0230d12501f80703041a4d1a190f120c022d01b733c60f0c02234820180302050d02021e020134a21709200180101807013298710b052057060201c31c20030e1706015001a807120f0f20070201872d31bc03a6483818070210010201952c28120410060133ac019f020232ef01032f8503ea400302083802022f85048a02032eef03bb4f0303202002022018080301348859104e2120060231b85a020c101533170804318a018d330f080a17070202be2e32cb437a160707016001980703152a060332d4254a680a180602018040350a0513060232d401851a18380a0602081801c0030340010320020603010a08781f23050201b334c41f201b261f071c050a012f34b4320520041b070240010320040202358f022e200a170603029034b4322303030609090304190c00,478) else (if page<20 then (0x403e020220200202600103201e02023285432d020f05023c01031c0402027c01033c01031c020203012d01ca31dc610403018040201e0402018931bc206f1005025a31cb040d610e040c08024331dc020431df407d03030180403c0303018060020401c0201c02011b060004b1010101c0201c03040201c0201e030301c03c020401e01c02010181050136dd0106039e0106039b010603920106038f0106038b1c02011130060136dd0106039f0106039a01060396010603920106038f0106038b3c02052f35830672031c061d020109180c012cd6067a06040101bd0a020601c007160a170105070102831e1e031b03031a0800018001012f2f2d33e10264070807510a012d32cf01f80711014e070101fb0411074805012e2d33e701870402028e2f32f5306f05025a3385014050050230f501ff061337232d070234f901032d34ce020334817a2003022d34e602033481019202032f34b43203031808020235b2050199030334c6126e03035d33e7671f040335bf01045b34e80204358f3207030334b113370346060140190900,399) else (0x31a21827031503060105040203750d0130861001a12f1c060604740901308601e01c06010d060231a24206081006060870090131a23f0306081001050402040a6a0d0101e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060101f731b70180240401319c1b0180061e050131b60401830303039d0106039801060394010603900106038d010603883c03030e10060131b7186806120c06011a0109090c050601328f01044331b62001830402309001c0013e0908100182080231f920087b040231d2021c220205170d75090231d9401003033299080873040231d03f0505071a060a6809022eac03e0020302f0704d03023e02b13c021f023e030914021c0c0003af0102202002023c01031c0402023e01031e010302020180030120010201fe010908130502040102024002010180601f06030835070110300201338f6007050c0c0402060c290b0101f731b724015b25060101fc0309191f21060140010201fc03091821050240010331f81a2503050a2c200802040102022002010818020131df403a20200606014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02040301018040201c031b0600,453)))))) else (if page<31 then (if page<26 then (if page<23 then (if page<22 then (0x338201be054a73050130b201bd0624210870070130b201bd0624170613070230b201c3242604032f861902b1490710040b080330b201c31d28050a06022f8601a101f20710040b09080330c001cf111f0504016908012f02bb432eac02eb018006022f02bb2eef02eb255b42070101e01e01050438060101e01f020501fe0105040830060102e9019e2ee903bf070e322320090101c03e01050418060101c03e01050c050201c03f020501fe01050408101e07000180010133af01fc0d375b05032d33ad01fc0c0344060433af01fc0c0f384c06031c0440030103f0010220010304023e03015b34e6040739050134af01ff12160402200103040838030120010304100202020e020208083003014001020420020136d703221d031e060135bb0704282a1a3b070802018633ac28083820011a080135af135658040335ab040b03073011132e04260a140d0101c01f20030608060206050c07200a071308011010020101cf102003060f0c0701202004030133b301f807030e0829371f033e0b022f02a5328a05161c2918080201b501b633d4053209200117090234885828086c0403070104ac010201c03f1468040233c20180550b1f09083108026003031903061a031c09025a32f507194107063321090332fc5a07061320090204120a03038d02420418050236d7251d0e040301c03f0306081106024001032002021d04003286010231dd01022d31db01801c0400,529) else (0x35aa08380180040501c10e30050404100452130e340205080332e15201ff050c313942040107100c010180403f0504090f0701019d319101804044040c0c080130851c02d85b5718060201c10e3005050e060235ad7c071226030707070902028b01c03f030f0609070132ac0180403f0908090708011801b70a062003150306200a0001800101328108087204012ebc0391081d0b0507080306690b011e0240030120010302043c030101f8318a5030053b390701200103020838030120010302100202040c0202080830030135d60f0918011f252a02112f0b0135ad01930a20220501318a02880206010f5507033e0220030132e102cc01850e2d05022d31ab727e0f090731012f01090f290e0234e8437e0a080d060332e102c901880e0a231f070135f7661f1a0605020204020235b2024037031c23031c090132fc124807065406025a32fc550507062b2908025a32fc5a07062b0722080201f932b80d2a0921060201ff06082218050232fc5a07062b0601101209024001030208020234e8437e0f040635ab027c040b0a0623080335ad01840c171907060201ff0216062604060236d70102162b01030118090101091b1d020109130801018934a4021c4d2e2a0a12090101c31c200a0711060140010302100202080810030131d902cc146a07211a150a090120200203010180601f090906290702019d3191018040480810011f090032b20102328701021732850180030130b201c01d0a1706047808012fb3029f1e2207170d751e0900,559)) else (if page<24 then (0x2021c03010180010340081803010180010340100202020e0202040c0202080810030130b858681709270a2620110f210c0002860180600f10063b070101b5328d01800f401107203909015b32e75f210f52022508022d31ab0190600f0306083030031c090d0232e8750b3010030c0a071f03060c025f30700504030180601f030204380701018732f304180a08027c08020180601f03020c060203db30b201a01e221e060c0e1f090b030180601f030605030180601f05040401807f020601e01f0302040806020180601f0505073007010180601f060b01022d08012d32e90180601f030e07032d01f92fd6026a740c061633111f0c05070f020180601f0a080606020180601f0c080429070135901d019b030204080f21090131aa0e4e0405181a05031d0a0235ec10102638051c070131b2018d020826061d03080235f760031c060b12070401b55b33e7600324100b02011b0b0132ac01c708300302021a080132ac018047083505032f02a532860405161c2508030180403f030204180701018040013e04040180411e200505060202bf338b21101109050917350a0433b301ff2121361030050401170b011c01806309031005041c09031c0180630c100903190b090235f7630c10061d02010a0902019d2f3286040503173b0706110b0130e701a52024291320401f09080f110d020180403f030401c7041c18030e060235aa01072d34e93f081801a0060430a1028b01c03f0404018040033c0905032d34e93f08380180060535b03b450a30050534b07d0207359815019b030601c31c20030605030180403f05040401807f020601c03f0302040503028a6060450308060232ac0180403f0a0710200800,624) else (if page<25 then (0x400102380102040802013c0102380802020404020140020225040037040c04080703020c640a0136de0d07030403941503180425060101892d32d901f0080741010a0c0b220c0235ba044045040434e04d0190030536e3010603a4010603a00106039d0106039901060395010603900804032120060136d703110403101918080101b532c601801805190e2a03130a0136fe041904060e0601028f2d328b01e0100f030617350c03090d01338d03ca0711132c060202cd3e0503300a0e070234a908067211050501c00130070705060101c030080703022407000180010101f83197053d027b06016a010131e40718050c2d06022f8501b301d70a1a16264008010180010320023e0301018001032001032f8501cd01ff140a04060202023c030101800103200802020206020204043803010180010320100202020e0202040c0202080830030132b206020332860104329c020457040232b20e0203328a084f0302404002022f8503ea02032eef03b337030332880c2f03033280180817080a26070320202003010180010340021e03010180010340041c210400,411) else (0x2f3290102065050230d601f0080406021c5c08023291186814040232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f0302042807000180010103f05002013c1a9802023c1a970202100102080102024002012020020140400202780103380810030104b401020180010340010308040c0301041ad00202041acf0202400102100102300802020208020143329235018d04023b1a9602043d1a95043c040230100202300e02023808020238010308060202019d329b7c0e0302270700432ce70180030136e1050a180623060136e1010603a20106039e0106039b010603970106038f0806012120060133c4070e54081106010180403803055b339301c11b011b0601050c0a012f048530a03835542f070401c0032d0807032607000180010150010135af7c1546040108010204400201202002011801011401010e010132936e0c09250500,349)))) else (if page<28 then (if page<27 then (0x38d01065001a8071230050336a03707142e05035001af1206200a070708014330e570503807051b1424120b0201af14240a0805024001031002060301400103100404290400018731fa100189040133c4010232d40102019d01032d32a90202329301023383010331e643020201b430a302f5022c05027132a3020433b40c02040180050133bb010332cf40020332ff1020030231ac01c03f03021c0f690801339001c00f210f0366070133c61d020232a020020330c101f007080663060131c401c335030431ab01cf2911040532ec030c0c092004080a1e600b0131c401b70c240a30060231c401f1070c1c050330d002c42107170504339421070c04071107033288380401050203190c015f0b0132ff1046030233c60103339801030390133d03021d2043030102d3329010043d050302d33290102021093f070101f0080703040602060103023c07015a33a026182f1029070101f0080721040201f00f020501f80703021c20060132ec3f05050710010302134c130c0133ab070977040231fa10100265050233c6160c4c040234c43822262612060132cf3010018304022e319601c01f19290603339701046f32aa20590605014531fa0204328d01052f31e030100185050232d201042f32a5047c04280600,470) else (0x5b34b37703032f34bd026b10050234dd018202032f34bd027304030808020233d70671030401b63383224f0f050333fe070140040110010308023e03010233d70a027a01033d080110010308043c030101b432bb0718040301b432c20810040332ee1007295709060333ef070f020705035b32d101f80712060731080134af0206066407070206120a0234b96a070708040e2f080135e3010302be32f4020431d9018f020334a8080187030310010308200202021e0202041c020236d30c2003012d33a901f807051c1718080130cb01f00f050418161108014001020810020133cb0408066406101820090234b86b07051c17090f080133a538065404022d33a901f80721050301f807120f21050201f80106210f12060234a5146a07070c25070334a5146a0721050434b96a07070812170a0802020e020101803d1229070509070133b55a02025b32b101f015018205030838020233fd010333eb4002033010020234a7112a0180040434a7112a2957060a070233fb010432ca37020302fa2130030334ab0104019d3390020433de4f07090402300808030104b52ebb03cb04056306025b31bc020d0230e001ef083018380671130520110d0201852f34bd022d370742080336d70712300707290700,465)) else (if page<29 then (0x1c03e010504082e070033d40101018001012e33d301840602066a030308450b0131ba021e7404020c044003013e010132c2140202100103040838030101f0030c03061823070110010304200202081820030101891ac60202018b1ac50202400102300102041002010e010132c9018002022f976e01b60a460a660a0909012c1ad802052c1ad70e023e05023c0102301002022c1ad802052c1ad73e020e05020c0402015b01b531c43801800a2e080a0224030f3e0e0201f0030c031f0619030801022d02002fb30390018f030133ab040f0182040132d001022d32a5020245328f01800301030c0c0920020a0222025e0b0101f00c030938050101f00c0321040201f00f020401fc030918200501019d3290040183040232857502050e050134ab0104019d3390020432fa02080b040133842b0d07165d060232857c040a04013592051a40050501349001020187338d02027131e601bd03027131e030100183050201cb2ed803ad700402338f0818630402318001c03f0505170f5112090234b20103019d339702033381010332910180060c040271329b02043285018008022c05000180290200,425) else (if page<30 then (0x3299170d6304012d2e31d902d10e340e2851090101f00f0302043806015b01872f31f5080187043c29071206310d01338509104011070f112909015b33b301866a0708060433b301866a0906031e070201f00f03021c05020192020b0109050301f00f020501f106080306050301f00f05030401ff0302041820060135ad7e0f0918011f070101f00f090315031d070101f00f06221905011b01db762b4f0f030621170a0101811e213f040201ff060a030401ff050407180811070132f10e061c4e220e12080201b432f10e061c4e1f030f090333856a010e130e01110e09012f86028a019f08191f29070230e201a404183f0504018041023c0404048931e1045c20030607021c028a01c12e1305040180403f03020408070132e15201ff212136103a08022d33ab0801f10608210f0a090201b50c1e250507300700018001010e024003013c0101100103020838030110010302200202081820030101f00c03211d05013001023e021003010c010140010302080803013e0102301002020e022f03003390010232d301024332d102024332cf0180030132bf0e28200a18060232d83107070907050d59090101f00e010938050101f00e0121040201f00f020401fe01091820050134ab040f0301338a010432c901044532c7087804023397022051082e0600,487) else (0x380802020404020103df010303da010303d6010303d3010303cf010303cb040333040003ad041d03040236d703041e0405038c030919040536da1e04030536d822021d0201090701452d99067a060501595b33c64048090f081d010405320d000180010133be02047704012fa002ba3505050e096f080133b51a40030110023e03011004020202023c0301100802020206020204043803015b01b530a402c91b0203270c023320280d0102d231da0c290505174827090110200202021e0202041c0202081820030101ea01807f0603081f07012fa002ba0c29030205170e510a02404002023392023b030333983702032f8a02c930080c3306031030020231f201d429020c0c24070234ac0c2905051748070335aa1030030534a2172948211710070101800103400103018701e332bb0e161a020e080134b96b06030507012b0d0901018001034004020202020c03012f33a70196026502030902330a0201b532ee020406020c64080631050b0d01012e2d2d34a02020501917060a0c0135b208061032301e20080233c467020301f831ce184f040333fb0104019d32e0020433c63730070905010180010340080803012fa002f2020517090c54080234a2170920483806032d34a0170920070c02340e290a0c0202eb33cb0806550706310800,481))))) else (if page<36 then (if page<33 then (if page<32 then (0x3388010232cb01024332c902024332c70202019d32970401800401019d329b077904017132c30408780501338a010433b404080276050101b430bd02ca3b030271070101c0380601050c70070132f91b1e0a071063070101c0380601051c060231b601c3390212050301c0380711040301c03e020601f80601050c050302bb0e31030601c80f2c0707070310080231b601f51209040431b601f5150305318a01f8100206010f60080131b601c03828015f060130cf02df2b030231b601cf290625050201cf290724040233842b141604022a07070703021107020f331707065d060101b12a070e03100e52080101c0380601052b060201c03b03011c14060201a33f070710050302b803152a040501cb38071704041e21070704053f070304090712070201b7182906012106037a01c0043b0a080f0f080201c038072808050201c038072e0205022e213e0801b6030702151906040401090107080805090151170102a72d31d0154b0d1b42080171329b4b35040101f8060121040201f807020401fe011110200501010d1806130505070a1004520c02070f02270302050707220a030a3503020505121908030a350307170b0e470a0901712fb203957c040201b430a302f520601c04360800018001014201014001010a010101a50102400102040802010601014040020201c1370721210502780804330400,506) else (0x22002021010020201f80711030401ff050c070a050201f8030421040301f807111001200601368036110b1f050134b201802202490b0c1c041d0a015b32cf01f8070817110702018833d67c046d3306032d33a901f803052f33a901920264072107032106112a170f062112090301ff050d0f0f12060135ad01850e2a04022d33a50601f90608131d080234a20f0e23482106032d33a901ff0819050334a20f31480f12060334a217294804052d33a901f80711050433d801857a0809050434b96a070f040501990707080210060334a5146a07130e060301e332cf018078180e0217080234ad01807e1514050335ad01930a0a1605023485018006731e0c14070234b96a070f120f060301ff081a0e080a060103db31d0060c0d410d5408027132f24c0302400103083802022d31d902c9177404082b08023e0208030134e8437e06040501fe0105090a29060201fe010e0a0920060235aa2020500a0c1d07080135aa103048040536d802041e040434a00f0107294917061d02050b0101ff020c0a2c050204010235901b027c0e050534b96b020b0135060301b55b34c80216062507032e35ab027c040635aa404107040536d701061e1f05035934d202116b0708161a030201040d01400102080102780602030133ad02820b062a0a370711300a0201b533a9771030050434a20f01072969060334a2100729571220070201805f100c04035c33c6170a1f51171d010301370c0004b1010133b60180360300,545)) else (if page<34 then (0x34c90711010d0220070101f807050c111f060101f807030e131d060101990707080120060201f807140418050201f807140d0f11060134a20f0e03206917070201a00f02070a16090701039a02060105080404080414080c01019e30e201a4040d1a1023080234b96b0608070c0604010605060709061a06090133cb040e094e130606021125040c0134a00f0809204f021817060a025a33e8610304050c0725090301b630871c0382480304110f1d0103380d0003af01023808020206020180030140010308047c030102a3140d21070772070140010308100202040c700301029c07050c310707056d090140010308010302200202041c02021010600301048731ef400e5c0501348d402056040233a538020332fc51100654050102a62020210806015008010711101705050710010d0c4f0c012e2d34a220204149070101b72d33e810560503060240030134b306090840191633080135ad027c071131060108010302103003012d34b96b060807042f080134a20f01304227060235aa01062d34b1771030050435aa202048040335ad01062d34b17a027c050433af01847802040e303c07090301f902042104022d35a402052f34bd0265060819070234ab086521040334b3066a030531f302b0020c0e0a1e0203370a0533a73d0b070f05033484018e0140161a050a12090201f801061110050201f80711010f05025b32cf01f807110e02210801082020370400,529) else (if page<35 then (0x2f02bb2eef02eb0180250601040103022020030101cd01fe01020c13070b1109013c01023e0204030101fe0102071820060201fe011110031d030701040202012f33ff018406720311111f090201b331ab72027c0f103131021c0b045b32c90201fd0207152308035b30fd02c9170971171b02013b0b00338901022d338702022d338501800301019d329002080b1161070101807c020141050101807c03030301807e020401fc020121040201807f06081320060135af027a0212060a0219070a013383010431e62b0180030233ac01043381067a060401019d329b096c02053a07000180010171329b0e2f4005013c010135aa08385632050108100202020e30030108200202021e20030140400202380802010180020603010439020034be1c11080710061307073a0b0135af7c07030e050201f80703020c30060132fe20044d07142d07015b32d101f807050c070722090130d002b118394f21060201f80703021c050201f807061b040230fd02b11809060188060330fd02b1180f72070f07032f35a30703050706035b30fd02b1180191050434a50406020604660e0206120b0201f80705030401ff03020c040301ff060b030333ab018e6a070a07060302b11801880f0210060201f807050d040332fa01f807080a050301d201ff050c010f060234b96a070807040e070201ff030e030d05025b32cf7a027c07110e0220380b00,517) else (0x28d173085028b3321060133ad01fe061329430603041c020208180202101020030130a103a20266040240400202023e023f0400592dd90180030101fe0105040830060134ad019d02401f15060201fe01090b2d050101fe01050418050201fe01050c040301fe0109030401ff05040810050201fe0114030335ad01880b0d2005010601f8010612050406080a09061a060101fe0111150219060101fe01020f130c11070135af7d0c120818033e080031ae01c03e010182050101800101308601c736144e05015a3291041040050104023e0301380101020e3003015b31d902c91771030c2d080132df02ce0183030e2b06011010200301404002023c040201018001034002023d04002f33ff0184067203030e080201fc0303060830060101fc0303090c2906015b5b2d31ab01f0010e09031520300718250f0101fc03030618050201fc0309030401ff03060810050201fc030c0c0920060101fc01020918011f070135af01910f0719050101ff0408030401ff090310040301fc0318041411060136d701020702191d023c090034830101432eac049003010180010132cf301076040132ff10086e040132ff102003022eef02ea40105605017132c650030131b001d9070907030c0a4c09017c0402027e01030202400301303b0200,478)))) else (if page<39 then (if page<37 then (0x34a7126a07070e0c17080101ff05030911050234ad01800184010b100716080101ff03150c14050103880c11030d13060135af018912140c050101ff140418040201f708061b0708410700048a0101338301022d338102022f32ff0202019d3291020231fb0180020131b7057b030101c03f020601df200302040870070131fb146c0301030306082b0306070301c03f030204050301fd0f0729050202180802030306082b030717080201c03f030e040302a4070f1019070a0703030603052b05052d3001c00f05042709080401c03f05030501ff030204040402a4161019070208070306051c170a071007020301050a0e1b07070401fd16290502110960080133cb080202030306082b031e07080202a4161019070a150259090130f301f9261907050501991629050202180f080230fe01c03f1c080c51070132ec30140c0718034e08015d01c0112e090810164a090131ad01d00a0e030618070232ec490e1011050231d20201be02201f070a48090130a202d308030619030b0a470a0101ff030204083006013291552b0301180504080f050c1040090201ff03020418050201ff03020c040301ff0306030401ff05040810204007000180010132e15201f807141c12780801019d31d8112b060e16070204872eea03c50e0402338b010510060920220c0602048732af080654050102043c030103f001020404380301040c02020808300301048732af0e2111223f0700,532) else (if page<38 then (0x1e0100804030501200103100103080202450400070708120f1907051d430a01018060100c030306070101d70a0f09040301d7091001080605070101e01008070302440700038a0180020140027e03014004020202027c030140080202020678030140100202020e0202040c0202080870030140200202021e0202041c0202081802021010600301140d021518101207020e01cf22050405050401460a012d018834a50477050233d410644004015b34b60864023e060135b2185f04040202023c030102060202040438030131d2403302330501020e0202040c0202080802025b2d33e0450183030507022d33ab02062d33a901ff03020330070135af7c070e040235af7c0c092a050101ff03050c24050135ab027b200402021e0202041c020208180202101020030135af7c0d17040201fc0309081005020389030b0602040a070201fc0311030401ff040d07091b060101ff0c0c0a1a050134a70c066a0721060201b533a97c018304045c32fc0185730705042d33a901f9030533d801857406040435ab027e05040401fb0411030301f807050c04032f33ab01f8070a071007020199070f02020e17410800,430) else (0x33d2010233a701022f33a50180030133a106122a6f050133a1063c1e51050132f91b213f040232f91b322e04020e22351b30050101f0080703040602060103021c070101e0180703020c060131fe01e0030d50012610090901018a308d02d0072a10050a0306013b0c0233fc054039040301e0100f0302044807000180010110010208010202200201200102080102021002016020020270010310100202100802027e0208030101800103200103100404030110100202100e020218010308080202180103080103020602030101e010080601470600018060100e010504460800018001012d31f102bc0324293b24080134b906310744050210010208010204200201200102080102041002016020020270010310100202100802027c01031c01030c0408030101800206030110100202100c020218010308080202180103080103040404030101d1270403450500,335))) else (if page<40 then (0x1e7090c03041c21070202af0c0a0c03091f1940090102c5080403053d060201e0100f09393f06010f0c031d100f05053b0901181b03d12e040101f00c03091805011802ec019a14040101e01c0303060806012d33ba100183040233fa010433cd027e024c050001800101181b02d1018d22050120010120010204010202100201602004030101f00c03030160200202700103101002020c0202030101f00e020201fc02014b0400018001012d35a81003022f34bd0273040308080202038c07080120050110010308021e030110010308041c030101f708060a040201f807030f06180601308a01d92c1a2005021010020231d101fb0735095706032f34b4320303180802022eea01ce7c73222c02070233d413018603035b34d002045b34ce1f03035b34e60204348e070110040120010308020e03013680361c0d040120010308040c030130891b5101f94050200702081802021b03d1190303101002021001030808080301200103100206030120010310040202020204490400,380) else (if page<41 then (0xf03060a0e01051a22400a0102bf080601073d3d070102b5010a01b20d0f17180703020d090201f00e0105410239070101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e030120010310010304087803010909101a22025007012001031001030440020208384003012e52020201ad4f032e04010c0420030110010304081803016001031010020233af01fc0f0c295b06031c0410030120010304020e030120010304080803012d31cd01e010143c1d200802600103041c020210100202700103100103040c04030101806304180a0806022001031002024d0400181b02d101ae040133fa010233d101022d33cf0180030102c50f080403057c07012d31cf01e0100c06060301e0100c03030678070101e00b060b0309294f08012d31cf01db150c061d1c080231fa0201de100216270c0802121b033004084507012d31cf4001a01c0606181c440a0101e0100c03033e060231fa0201de10021606030201de10020d050401e0100c0309050301e0100f030501e01c020601f00c03030638404c0800,413) else (0x1004020202021c03011008020202060202040418030133f83e2f0302602002021b02d1018903035b31dd01e0100f0a16070310101003010180010320020e0301181b03d11d0402018001032004020202020c030101800103200802020206020204040851040001f00f03020418060130f0018048180718030e08010180601f0302040850080003af0102101002021e01030e020180030120010310047c0301200103100103020878030120010310010302404003010e022003011001030208180301600103101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e01050478070101e0100e01053c060231a902af100414050331f801e0100e0a050301e0100e0109050301ed060b010207060301e0100f030501e01e020601f00e01050438404e0800,340))))))) else (if page<63 then (if page<52 then (if page<47 then (if page<44 then (if page<43 then (0x1e0102180802020602570300349c01022d33f302022d33f10180030135cd69020235c838020335e818361c040101e333cf01800e14050101f806011110050132f37c150a0b05015b34cc1c0407050135b20e573207010356080001800101080102042002011e01011010020135aa0838560a0c06011801021c04080301060101018219d60209018219d52002085806021e09021c010233c801890d120402180802020404020102550200349e01022d33f502022d33f3018003012d33e8086124050104030b0103120601039c0105039801050394010503910105038d010503880403111005015b34c81e020b0501359c01022d34f102023499018502022f33ce180801830502349e01045b33f302042f33f1027e04022f319702b10d0102070702070f43300d0201e134e40f0302329401e01f0908032d013f0a0a0235c601035b34ef02035b34ed020302e015027a0403358f01045d34b43903035d33e70180030434c44d330604025407000180010130b71b02d12e5b050230b71b02fd540920060110021e510400,393) else (0x35af7c150f5c05002d34ee02012f8503f00201018001012eef039060030130a302da40084e05012f33ce20403e05017c04020202022003011801011c01021e020403011e01021c04020202025b0300022d5a34c704022d349d02022d349b02022d34990180030135ee5639030101d001fc020401807c02012105012f35831e621e0501022d358918740c06012d43328f0629110709070f0307070f090710012f349502042f3493067a065a06000180010108021e03010804020202021c030108100202020e0202040c1003016020020234817a02032f34b40204308a01e0180d1a05030818080301018001032002060301018001032004020202020403015b33e7671f04025b34ce020433f61807015905002d2ec5018003012f8602b277103905012e2360030201f807030e040233d701800806571f020802100a012f2ec1047c040232f3710b071d045807000180010106022003011c01d201f906051d06011c0101080103021010030101f8071101060a06011801021e0208030104570200,384)) else (if page<45 then (0x1e01f0306040401e01f05030501ff030204083006020705050806052407021404060b0708214008015b31e901e01f09040430013f0a0102ad0c130903080c243d090101e01f06030835060246019a1f07020902131a050a0201e01f03060833060301e00f1009010832023b09015d33e74d33040102a80e11090404300905320a0101e01f0903082d0f31080101ff03063803020a02022d0a015b31e920281001971009201803040e2b0e0107030908042918070205050731061128070101a001901f090f19100f08035001901f090f1913020a0a270b0134c20103135a26030130fc02d30e0a6818060134c201035d33e76d030234f00667030234c45a1313040132eb0e3249040301ff0302040810060134c45a1b0b040135a90f0829490602060a090106045a1c040435c00a6e080402046008000180010102041c0301040418030102100202040c02020808100301602002022d01cb31f80f0b1e07030f090401cd30b201e01e0a050a080803021e025f040001fe01050408105e07000180010159328101a30455030c1420090104021e030104080202020618030104100202020e02020808100301602002022d01f9308601e01c0c06052d31ff01e01c0309031408032d01f931e105230305090b0903041c0403011c03eb0202018001032002025d040032e102c9087f061806011257130d17050135af7c06030301fc03030e105c0600,519) else (if page<46 then (0x35e601022d35bd02022d35bb020234dd018d02023384018502022f34bd02042f34bb027e04022f34b0084043050231d901801203023485010334b90140310e050303a6010403a20104039f0104039b0104039701040393010434b9780204080402720804026408000386010202ea0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c0202080870030101ff03030903020b314f0901023e0202043c020208380202103040030120031f0204063207012a01b607090f05061f090f260b012d2d338401ff1230241220090102021c030135ab027b08040202060202040418030130a402d11e1b050408101f100a02020e0202040c02020808100301048931e1043d0403028e33ac04402d150a070108650a17096106001c03ea020134c001022d349702022d349502025b33e902025b33e70202338f010234af01035d33d4130180040101e01f030204087007015b33ed011069050101e01f03020438060201e01f020603010d0b03020c3040600a00,387) else (0x2d35aa02032d35a802032f34bd026b04030808080301100206030110040202020204030133d70b521a0f0502038c070107016906006f2ee50202592ee3018068040035be0101018735ba020101b733d4018c03010180010106021003010c01015b33d90180030234a9080672080906010801020e020803010401010e01020808020206026703005935bb02012d01b634e1030101e333d4018d030134e601022d34bf02022d34bd02022d34bb018003015b34b207012063060134ab0e6f060f05012d32ab01ff101117500407090133e25229030203ac31d90e720e05022f35aa020434b971040b046606000180010132aa2001c01c030a130318090133da01fc06021c20470702080102041002010e0101048931c5080854080c07012d31ab01f00f0a0631331009020801020c040803010601015b32b301f0153b371007026f19e802077119e7086806020e07020c010208080202040402010265020034e8010234c101022d34bf02022d34bd018003012d34b640310a0e060103860d01020b0501339e427d06640500,394)))) else (if page<49 then (if page<48 then (0x404020235b07a0602087106002d34e102022d34df02025b34b302025b34b1020201e333d70180030134b3057b030134b3067a03015b34b901403905015c33bd019107071a212c1b090132eb0e12204908060101b532a501fc0c0f0920400a090201b732eb404906027007000180010102040c0301040408030101e32d33ba02402e0602020e026f04000180010104020e030104080202020608030101e32d31ff01bb41030a220802040c0403011002026d04003481010133d30101019d32e6020132d001012f34b0018803010180010133d010205e04017132a30241040132ff10083e040133e3010232c620020104b431f0020233dc0c1b0301100101080101040101026b02005935b702012d34e702022d34e502022d34e30180030134b10107018934af0801400504018932a901f80a0408122f3106080b01358a010434e101042f34df02042f34dd02042d358b02067a05025d34b701202039060234a908067204035d31f102be0801403108080234b108012057050334b10801710602066a08000180010108020e03010804020202020c690400,407) else (0x35b00102358701022d3585020234ab0102018934a90180030101e3319702b00a02030732080233b2010632ab01f80d1b20400601338701f80d12482106013585010431d90e57030230f9124315040231d049170d1b050132822901f80a1c02021e261a0a0134a30e08120f12070721100a0101e3328601e70121180712080234ff0d12291807050d0f780a000180010132c401b11e01c0171810120e090202060277040001ad01bc040803040313130703760c000180010134fe023e030234fe10304c04012f3583067508050104020603012d31f702c331251a0602040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135d9010135ad010134ff010134d6010101e301022d34d4020133fc0101018001012f34b8780301018933e17303012e35a267030103dd2ed80391460401358f01025d34b42003010801010401010273020001e134d50201358d01022d358b02022d35890180030102983f0402142404081e09012f3583018003023585067a03022d34ba4031040232cd02b00e0a0707041e261a0a02338101fc0608064f210406720a000180010102020c030132ad181b02ff4b080602020608710400,446)) else (if page<50 then (0x1c038020401e01806011105013f050507100109040c09011c110803062d34da1207070906041e190703060e010b080102f9080703020c08070202df100e0109060a070101c020100f040201c0201e030301c030020401e0100e0109050131be0102039f0103039b01030397010303930103038f0103038b0804030101c020100f040201c02018030301c030020401e0100807030501020d23080709020302110201860c000180010135de41170d1205012d35ab066d0a01810600308101800180030001807f020035ad01022d35ab01807e04000180010101ff413b027d050035af01022d35ad018003012d33ad01fc0c092f060233af01fc0d261140060133af01fc0d024431060133af01fc0d12251f210701338702a40d261f131f0701338f029c0d262d07030e0c090135ab0d12251c0303140a090135d8010435ab027e027c05000384010202ec010202cf01020202018003010240400301018119d60205018319d504027c0406017c01030202027b040001fc020121600501181b02ff52040101fc020141040201fc03020401fe01212040050102ff330d103505011b6b01e01f05043813137a0a00018001011c03c902025b328602b333170d12080801020204790400,455) else (if page<51 then (0x3e0102221ab60203221ab50203202002021e0102300103101002020e01022d1ac602042f1ac5040c0402380103180103080802020602020101b7010901a70802040c040b07032d2f2d31ff01e010060501c1030b020807060301e0100801064106027501a8070708021007050106120f28050401910e0121160a06042d32fb01c0300405319601e704050807060301f107030421050201c0310e051c05022202af11010f3f06035b32af01b70723170707030703021a040803020c0e021e1a070502d7021e0218050211080201e11707050c050201e019060533050330a201b101dc1d040401af121f03052f8501bb019f2404062f8501bb01c0031d05052eea1b516a018f1030110805018d0401a229040d100f0803141104080703090c080302ca4603071001030b0803308d02d70208319501cf0a201005050a01b60a20030d050a08031001d010080a0706032e07090b020f05050f08071b08080806080c02319601f00807180207070211190e0703060111080312200601060b06035602eb0e0109100604029f1e170b180601020708060b0205170303010d040101870900359a010103ac318b65030101e0100807040201e0100e030301f008060141050101c0300807040201c0300e030301c038020401f0080601210501038215020101c0201807040201c0201e011101860600,497) else (0x2fd81b4f01fd020903090c20130b0301c0013703042eea1b01bb0196193107070301f10a0418040202ac03300f09150602380197110718050502bc010838019f091004063801a807090f05053801ab0d0b04191007030f05230305190f20030433ab04060e0404190f02060d0b041907090f070201c31a0a18040301c0200709010e0602028809100f19130603019f1034100403019f241d0305043401ac0c04040719100904018d01a63003070907030c09022d02e303180404038907030e0901030b08020c0804030c0a1507030a01b60d040f0a10050a0902510291100f30050301af121f17040302d90820030508060a201110060402e120070907050302ca3f05020307100106090301d70a1a04040302ca46030711030307031a1f050108050202e02902030517030403050a0b0138010201c03806010523060220200202180102300103101002020801023e01031e01030e0208030101c0200717011106020b029d07050c140e0a04060c02080e0e020e2306070b05021e190713040302b62611070c040308080201af181910040401c02007090f05030c2808030507080703200b020702b63707040507030503070a013801a81b04050330070301c020020501af18191004041c140c0309040f07030c018f20310b05030c08030289083007080505070104010102b30806015e0201870700,502))))) else (if page<57 then (if page<54 then (if page<53 then (0x1b001c33203040c12200a180502010c15270e0a060201c0350a050c07060201c00f1107170118070101c020020501c007191e010513070101f107030410050201f10707050b050201c80718013905030185019f071804360603019f243503036001980711102006041c0c110c180503019f30020501b718020501cf1811030501c00f1203041e01a201370717060302c9310e030402fa010602ee010633941702080406380707070404121e0307020509070301b71824050705020609060b1e050401c227200117010607020a07070507040602041724030112060130010220200202100102380103180802023e01031e010306021003010711010f1a07060401b718290601051c070201b001c33c03044902b304022d0e060301b001c03f0509050301f9070f02101a070707130a02029e152c070e040f070218070804111f06030804240804030f07010185019f07183a0504019f2237030407111335040407050a21040501b201bf1029040401c02018030401e10e090705050202a937040c0c0703020d09010c010131c401b60a1f120707170b090101e010090604031b01830401ca22040807040401ec0405030338070202aa0e3a080403029e18290e011e060232c503020c1005042d01e332be071f022f180a01870a00,475) else (0x201de020e0f053107020d0f0d04080716070201f807060b04010198019f05020a0e112907070a0b0101e007090f040401b1040c040b03350702019101ac142803050f070231d527074d40018f21090f0702130c0a0e030283111e0f0109050702300b040903030603090901019f1031030501c00106020b01091820060501c31d100f04030401ab02020829060602ec01070291040c040b050301d6070d130a150a0306090101c020100f04031907100502050305080201c0201f030401c030020501e0100f03042c0b05030c05040c141c0309030302040901210612060e03060101a701073011031c0201880900018419d40201018419d3020110100202180103080802021e01032419d202052419d1041c04030e010306024003015501d6010709090f070301e0100807053d060102aa110601210f30070101cf10190601052b070102af050901211728070102bd1008071905032001c01807051406032d32fb01df03052d34ad08071e050501c31c11080705022601ca0f071008071b0509022d32f901b7390b0422070120010201e0100f051d05023010020238010308080202221ab60203221ab502033e01030e0103060220030102ba0503071e2306022d32f901df030508020e0208071907031f0a0101c0300807051d060102ba15090111271801870800,489)) else (if page<55 then (0x30010310100202300103100808030102b30806011f2018070201c02010080705012001031002060301400103200402020202040301019710102026020189070002b00f05050f080741080102b201060401d10b100f050301cf14100c04030198070812040501e0100807040301e70c08030401e010090204050301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e300701018101d0140d2f0502061b0f031d050231f002d6020807110f070202a501075001a8071110050407140d280403018801b60802310504019f082112070721070101a708120807031f1f080101c0010507060b380404060b10030503110d280404061b0f1904042d34a10721210707031e090101c030080705050201c0300f030401f0080703021c0601182703020c07050418090101d9080106050913070132d801e00e0b06052b070201e1061206031d1007021b6b1801ce120703021303260b03019801a60a0e020807111807110b01321404030a04100701050304030e0504029c0312131c041f070301a201b20e310e030d070301c0010507061b38040418070804290504029c3f030e1007060301d72404030302e9600301030e060138060107070310010d090101c020180705050201c0201f030401e0180703020c01880700,492) else (if page<56 then (0x1cf010601cd0828080706060104010102018b020002bb0729070927060113029d0e0107021807052d01f00f0901170313080313029d0e01071d040f0a260a0102b329040f04022101fd020903070e200e240a0102ba2902080b0502210c01f0010209030502022c0c040d0202c7010502c2010502bf010502ba010502b7010502b3300c0222050101e130f6028f210807020f080202bb010602ac07300908050201e130be02e81108071f070107062a1907050301cd022e02080205031c090101051923040c020c0105040c0c0102be1e1903040289180705140717070202c91f19070314060202c9300206080403210407090c0318090c080705120a0201e92018030407060201e9201807050208070102b329070920050202d9081808100708070801070c02ab08010526040a0406180c0202ca0711101a011d010909032d02df041a01030608080202b329030d120207050304018a0b0010100202180103080840030108023e03012001031001030804020202023c030120200202380820030140010308021e03014001030804020202021c03011030020220100202380810030140020e03014004020202020c0301083802022020020220010308180801890400,451) else (0x300103100103040c020202bf0409131112050504090101a11f3c030201c0201c030201c030020301e010020301e7090c030401400103200103100202018d04007e01e0110b0309060201e0100c03030638070102c5010602c0010602bd010602b8010602b5010602b0300c030918060101c007191c03050201ae0201e01505020111080101c0201c03040d3807030603030e080101c020020501c11f1c0309050201c0201f030401e01c03030608060101c020010f010e05070101c007190718050301c020100f040301e0070907080302018c080033e10101019d32c6020132b0010101fc02017004016001014001010105041802011d330801300101240101220101019f1e2a030301bd0327030334a307180a20180602019f1e301214050101bb05201f0402019f340205061d02052010131e01021207011001010105041b2418060301be40020401e0071701060e060102bc23081601070d070101e01e01090b050101c0201f09090501080101019f10410303019f1031030401c020020401c7010501af1819100f050234c12a071001020c06018b0900,409)))) else (if page<60 then (if page<58 then (0x818020120200202201010030140010320010302040c0301200802020404080301023e020220200202201e020230010310100202300103100e02030101c020100e01018f060001b001e01e030501e0100e01050438070102b20e33030502c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101bd0a160a1811060101c0201e01050c060101c0201e010905022d02bf043a010306070201c0201f030401c03e020501e01e0105040806010183019f0d1e161e010904040a01141d0b05030c03018e0800101002021c01030c0440030120010310023e03012001031001030408020202063803014001021001020420020101c00b10081c05010818020110300202201002023c0410030101c020100f040101bb0c2406040240010320010302b13c060510050304020e0301400802020206080301043c020220200202201c0202301004018d0400,340) else (if page<59 then (0x10041c03014001031008020202060202040418030102b10d0208201917070131ef400202103002022f85038a020320200202200103101010030140010320020e0301400103200402021c0308042905031c030809081c030c080101d70907110f0a10050a090101e71803022b050201fb04030d040232af0103400103200802020206020204010301ae0201db120f0104070202ed060a0303050201c020190602080601328302ec12020705060101b7181118070503070102b32c011d010c060201cf2d020401ef0d030a040231eb3c10030301ef090706020191060001e0100f03023c060101e0100f0306050201e0100f05040301e01f020501f00f03020438060101c0300f03021c060101c0300f0306050201c0300f05040301c03f020501f00f03020418060102ea32f91b3711050101c0201f03020c060101c0201f09040201c03f020501e01f0302040806011c0103071101020408031c0407110303010306090102bb20190f040302d82008070603019007001e01030e0240030120010310010302043c030120083803014001021001020220018f0300,410) else (0x8010101c00f20100402019f18020411030441040302ad01064001a01828040401c020020401b718110304221a02010318060302a00f290a0204100808031f190705040706070104010102019302002d31b7020102a407110701470601040b040c0444060102be010502bb010502b6010502b3010502af010502ab18040242050102b7071801103706012d32fa01a907070a0e0220090202b007070a0707041e08020b02a50703040810070402b70302020a0e11112609012e308d02c91f19050330bb02c91f12070717070102a20d130b350d0601232001de01051a06040216200c0c0101f90309020c0c0429100b0a0102be010602af180110300706010f02ab041404060b032d03040b0101c80e113a070502019208001b02cc020c2005021b02d119030310010301f00f03020310060202b8050a100840060120010310023e03012001031004020202023c030102ee050a1008053b0701200103100802020206020204043803017e0201de10020d030633090101ff060a20300501050407200302042708012020020232fd0103018731fa0203301020030101f0030c091b1d1f070140010310021e030101f00f03060734060201f0030c091f1c060240041c01910400,453))) else (if page<61 then (0x524201bd030e3111100101950a0002bc010602b9010602b4010602b1010602ad010602a81804031130060102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e1006016a4402019a1f0504081103021a0c0301bb14200d0309060101c020020501cf111c030306060101c0201807030201940700358d01015b34b6020101e334b402012d029133d9030101fc020168040160010133df57020148010144010142010133ce0f012036050101fe014127040102b80429030302a103180920042507012e010202a93c0824040120010103030503092a07081c090102c72d0f1b0401020c0c29040f0602029e1533030303041230040302c7022b060e160601040e430302029030e03b0f02b301201110150a0101b718301104027301c00c32010b0613080102a4182d14040202a5043c0513110601029e020c0901301707020a380205070a0607020c360204080c040d0801019f1e231f04024001a01e221e050302b329030409110603030b10230f0f060302df0d0809010c06010f090304111206080c070a02019f1c020403120a41040302a51c241c04031001d00b0809050302a9172a030502a02129030502bd38050f08030a01930800,451) else (if page<62 then (0x40010308041c030140010308100202040c1003012020020233b50103200103081802023e02080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806010197060002ba010602b7010602b2010602af010602aa010602a718020507030e0a06011130080101050418060111082809014201b607031e1a0711080201c0380601050c0602080708012b07050903100a0102b30428070e03010f080102a7050901070801112008080b0101050c0d23050501c0201e010504060102b7031807112d06020711133507050202cb281703210503221a02010306120102040301960c0060010108010204400201103002012801012401011e01011001013801023c0408030140010304020603013c0102380802020404020102c841020302dd010402d9010402d4010402d1010402cd010402c83804030202c833060303050140010308020201950400,346) else (0x2b6010602b3010602ae010602aa010602a7010602a31c02011130060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d02010918070109090d033e0502221d030608110203019a090001f807030213050202b7030401070948070134910103180802025b33e6070140050120010308023e030120010308043c030101f80703052805023499010320010308010334c601045b33ef01100402020e0202040c30030132d801e00e0a07052b070101fb0403152028060140010208200201021e02010201f6020104180b150b1d0a01070503062211081708011010020131ef40020208380202202002022018020233ab10100804014001032002060301018b0201c03d0502040602110a02400103200404030101b90720190602060101bb061f1f03010199070001e0180703023c060101e0180711040201e01f020501f80703020c30060102b93807030e10060102ae37041408050201c0201f03020401980700200102080102024002011030020138082001970400,382)))))) else (if page<73 then (if page<68 then (if page<65 then (if page<64 then (0x1c0440030101fc030c0c093f060120010304023e03015b33e8040739050101fc0303250402200103040838030120010304100202020e020208083003014001020420020103901e020101fc03181028050210100201202004030160019c03091f280d070201bb06200304018101c11d03160503070103ac01022001030202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a8010602a53c03030e1006012eae03ad02019c04006d01fe0160040120010201fc031111040201fc030c0c0a05020401020240020110010202af1c020930050101fe01091b040301fe01180c1d230601400102040102022002010818020101b90719071906060120200202201c02023e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a5204033c01031c0402023c01031c0202030101b001c0201e040201c0201c0201019b060003b1019a0200,371) else (0x2008020202060202040438030120100202020e0202040c020208083003012f8502ea0203202020030140021e03014004020202021c030140100202020e0202040c020208081001a1040001e01f03020408300701018b01c31c2003060602018b01c03f0302040602018b01c03f060318060104111017030e06020703021c1703020c0802018b01c03f030501c0011f1f05050401c03f030204080602060e13170a07100701040708012805052d34a6042117030e070909011a02b1010b1f14050202140401a00c001e0240030120010302043c0301200103020838030120010302100202040c0202080830030101e0110806050429070102ea210202202002023e0220030102041c03014001030208180301018b01c03f05040811070140010302100202080810030133ab02130d040120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe0105040830060101e31c09080f21060101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e070001fc0309080b050201fc03120a44019d0600,413)) else (if page<66 then (0x808020231990103380103080602030101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a609050a1e0320070102ba0e0118061a09070102a3030e102805030711101b0d07060201b70a2f0b040301c0300803040301a6070034fb01015001010801020440020120010201f00c020301f8040320040101ff110709171c060118010114010101f8010611311206010e010102b00d23100c0501400102380102040802010c1ad802020c1ad702023c0102380802020404020102b445020202cd010402c8010402c5010402c1010402bd010402b8380403040140010308020201a5040002bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c18080102cc010602bc0c041904060e070102b00c0305070c10190c0901010e09181908060301c0300107010605070101c0300807030201a4070002be32f952030120023e030102023c03011c02f13801a10400,365) else (if page<67 then (0x2d2f2d31cf01f80706032d32ab01f8010605032d32ab01f8030421060201ff03020c10050201f807140d2f050131d101f8070f12012e07012d34ba02032d34b8020310010308010334b1010502be010502b70801200402021e0202041c020201f8070315040301ff03021318050202c007100c20050101f708062a04020c030507150c031808012e30c1028a02280f11070133b301024001020810020132ab01f807070812210702020e02016f31e0400302083802026f329002033010020233ab07090302300808030101f00f062204030c030c18041907070101f00f0302073606027d19d202037f19d10203400103100206030101f00f0302053a06027d19d202037f19d1020340010310040401a9040001f0080703023c060101f00807031e050201f0080705040301f00f020501f80703021c20060101c0300f03020401a807001001020801020240020120200201380810030140010308040c0301400102100102300802020208020130100202300e020238080201a70400,379) else (0x301002020e0201af030001f00e010938050101f00e0121040201f00f020401fe010918200501019d3290040f04016f32c30c030101c03e0105040801ae07006f32d202010c044003013e010101fc0303150402100103040838030101fc030903152f060101f00f030618230601100103042002020818200301400102300102041002010e01013c010237199202053919910208360502301002020c04020101f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101f00c020401f9030321040201f00f020401fc03091820050102a1030a0334050202b30a17101010060133ab02080b0401339001026f32a302022f851a02c73c040202d90804020e0226070233b20103019d32970c0201ac050002b007030202084107012d34aa02032d34a81003022d34b00203080802025b34aa0f030334aa070803035b34b2020402be010502ab01070140050110010308023e03014519d202034719d1020310010308043c030101e5020809073001a90700,384)))) else (if page<70 then (if page<69 then (0xa010140010204080201380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040010023e03011004020202023c03011008020202060202040438030110200202021e0202041c0202081820030132cd0103018731ca0203103010030140020e03014004020202020c030102060801b1040001f00f030204050201f00f060338050101f10608050537060101f00f03021c050201f00f061b04025b32b301f1020c09060301f00f0306040301f00f05030401ff030204040302aa010832b301f001020b01070218090201f00f0505172006010c060a14040201ff05040118021d070101f00f0302071c060201f00f0a1806050201f00f0c18041901b00700441a940202441a9302020e024003013c01011001030208380301100103022002020818200301300102551a820204571a814003033e021003010c010101ff050108040301fe010504053a060240010302080803013e0201af0300,356) else (0x401030220020201fc03110b0620060102f520080e04013c01023e02040301040201bb03006d01fc03030301fc0201212005014e0201fc01040d2b0701ba09003c0101020e300301021e02021010200301380802010401b902002501f807030202010732090101f80703020c30060101f80703021c050201f807061b04022d2f2d31cf01f80711070301f80705030401ff03020c040331d101f801060f0210070201f80711030d20060101f90605130a1f060101f80711070c050201f807031e031d060101f80703022b050202b00703040809060301f8071404181101b80700060240030101f80304030e31060108010302103003012d32ab01f80711050332ab01f8070708021021080108010302200202101020030101ff140e0e12050101ff060e2a040204030b032705020106050913170a0701083802023e0208030101fe0105011b20060202040b10061a060201fe01051c0719060201fe0105012a1107070140010302040403014c0401fb030b0a26070309014001020802020101f80705130a1f0101b7080003b1010101f806011130050101f8060121040201f807020401fe0111102001b606004201014001012501f8070315072701b30800,446)) else (if page<71 then (0x8020201c504007e01e0100c030306070101e0100807030201c4070002023c0301020602020404380301020e0202040c0202080830030101ff040e2a0401021e0202041c020208180202101020030101fc030315091b060101fb04031e17050101f50a11050b15060101dd041e0504080d01c10800038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c0202081802021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a080101fe0114141901be060004023e0301380101020e300301021e2003013c04020140020201bd040001fc0303060830060101fc03030e0729060101fc0303011d050201fc03030618050201fc0309030401ff03060810050201ff0405080b0520070101fc031216040201fc0303190c19060101ff090310141106011401eb0a0a0d03110c01bc09002f850102432eac03900301020240030130010102f02001bb0300,423) else (if page<72 then (0x2ec09200302081802021b02d119030310100202100103080808030120010310020603012001031004020202020401c9040001f0080703021c060101d00d0502080514070101e0180703020c060101e0100f03020401c807001001020801020220020101ed12060a1805012001020801020210020110100202100802021e01030e02080301200103100404030110100202100e020218010308080202180103080103020602030101e01008060101c706001001020801020420020120010208010204100201181b02d129040201d31008080c050110100202100802021c01030c0408030101e00711030201e01008070401200103100206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310020201c50400,303) else (0x10010302081803011e0210030120010302040c03012001030208080301021e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c04200301100103040818030101fc03030e0b140601101002021c0410030120010304020e03012001030408080301041c020210100202100103040c04030101f00f05040118060220010310020201cd0400181b02d12e040101f00c030918050102a4030a070c14060101e01c0303060801cc070020010120010204010202100201101004030101f00c030301101002020c0103020202030101f00e020201fc020101cb040034d301032d34aa1003022d34b202030808020234aa0708030302ab01070120050110010308021e030110010308041c030101ff0305101805012d33ce20030210100202180810030120010308020e030120010308040c01c90400,326))))) else (if page<78 then (if page<75 then (if page<74 then (0x8021e03010804020202021c030108100202020e0202040c100301081808030120020603012004020202020403015b33ce18070101d9060001f807030e1005015201ff050c010f01d8070006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d7030001f80601111001d60600080102042002011e0101101002011801021c040803010601011c010218080202040402010201d502005b33d41f030102b4010502b0010502ac010502a9010502a5010502a00403111005012d33f302025b33ef02035b33ed040201d405000390010210021e03011004020202021c030110080202020602020404180301101010030103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f030204050201f00f06031801d006000e022001cf0400,322) else (0x401010e010208080202060201e703005b34b6040301e60500080102041002010e01010801020c040803010601010c010208080202040402010201e5020034a40d01020b050134e601022d34bd02022d34bb02022d5c01b532fa0c05025b34b9020334b1010402be010402ba010402b7010402b3010402af010402ab08040201e4050002021c0301020602020404180301020e0202040c020208081001e104001c02ea020101ff030204081001e0070002041c030102080202040418030102100202040c02020808100301021e0201df040001fe010504081001de070004021e0301020618030104100202020e100301041c04030120020201dd040001fc03030e1001dc060001e133ec020131a901022f85010203ab0103432eac02f0030102022003011801011c01021e020403011e01021c040202020201db030030f201fd07030e070701da0800,329)) else (if page<76 then (0x1f7028d020002900101028801010284010101ff010101fb0289020002020201fb040002020401f90400020404030102060201f7040004020603010404020108020201f5040035b5010134db01015b34b0020134ad010133ff010133d60101018901022d33d402010801010401010201f302002d01b633d501f2040002020c03010206020204040801f1040002040c0301020802020404080301121ac60203121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed040034ba01013381010132d3010132960101019d31e6020131d001015b03db30de03011001010801010401010201eb020034e901ea020008020e03010804020202020c0301080808030110020603011004020202020403015b34aa08030302b7010502a40701070101e9060006021003010c01010801020e020801e70400,318) else (if page<77 then (0x1df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101f1010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc028d0200,278) else (0x1b9010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d0010101cc010101c8010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001da010101d5010101d1010101cd010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e402a90200,278)))) else (if page<81 then (if page<79 then (0x19d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a9010101a5010101a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101b1010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd02cf0200,278) else (if page<80 then (0x18303990200019a010101910101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c01010197010101940101018f038d020001a8010101a4010101a00101019c0101019701010193038902000197010101930101018f0101018b01010187010101830381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a102f70200,280) else (0x6b01016701016301015f01015b03c102007201016d01016901016501016101015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c0101018703990200,246))) else (if page<82 then (0x4701014301013f01013b03e102005101014e01014901014501014101013e03df02005301015001014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015301014b03d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015e01015901015601015203cb02006701016401016001015c01015701015303c902006901016601016201015e01015901015603c702006b01016801016401016001015c01015703c502007003c10200,216) else (if page<83 then (0x1804e702002d2ff404cb03003504ca02002f01012701012301011f01011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501013101012e03ef02004301013f01013c01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c03e10200,222) else (0x2b37ab02002b36ff02002b36fd02002b36d302002b36d102002b36cf02002b36a50200018701015901012b01010236a302002b36a102002b35f702002b35f502005f35f2020001e101015901012b35c902005901012b01015c0235c703002b359d02002b359b020002bb0101029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd02000382010102d40101019b01012b33d1020001b301014301011533bb02001533a502002d33a302002b32f902002b32f702002b2ff10200152df70200,209)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474).symm
def seedValue (i : Nat) : Nat := bankIn (if i<5358 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<5358, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨1187,0x1a6e0c884001f20f206c02dc11605802480f006e019,37,0x6ab0b7042ec63092ad22c045742518bf529444fd89fa0c8b19824d7098d8c0d18342f4897394ed263a123c31009371f803834a6210d11c2c385c70c14d729a4387c70d8bdc⟩,
⟨3061,0x369da6e09402c412208b03880dc032008,10,0x35581e61d7a1ec070b8e181c2c46b47e00e0d⟩,
⟨1352,0x1ac8d3703c8130091045818006e01f,50,0x2a40a49141e3b547698e0317ea2fe470284a30a9246cc62188330ab815082cd0bd225ce4d04a76931a263a123c2cc822b137a536070d828e126e46b4a6b94d21c3e18805ee085e10ba11eca6210d11c2c385c70c059b228e2d347e00e0d⟩,
⟨480,0x1a6e079026012208b030012406e01f,40,0x3c03fc820d041c083c150820584080b2c12cc57201de03b0123c115828e235a1880404885d0b2824dc21c847b2988434470b0e171c30451c5a68fc01c1a537460d931d266253b4a6f0548⟩,
⟨1430,0x1ac9d4ee6881c20c8050026012208b03000dc03e008,36,0x5e82a280bd818314943b546ff0e241fe400042a10402082000d80ef01d8051c37f08d686201012165049b8fc01c1a10e423d94d929ae534870f931d266253b4a6f03c7⟩,
⟨1433,0x3801a80ce06682000b705802a414009e04e822c110037,11,0x21a06ca10271c543fc870c0dfc229246b47e00e0d⟩,
⟨480,0xd3703c8130091045818006e01f,66,0x27b82460a84166454504bc097e2168424095b21962fd85e810c91b3e50fca12940c280a4fe49fc13f627ea4fd06b48ebd0d4a08a41318596137a07805e98c0c29da536460d94de29ba15208a38b4d1c360a386fe0dfd235a535ca690e1f17b8217842e85b30b2824dc7e00e0d087211eca6210d11c2c385c70c059b⟩,
⟨1352,0xd3703c813009104580dc03e009,42,0x6d0885a180c30f05e994a2284a2b742638ae418184fd82cc0c1b29ba35a4a6c0ebd137a1a94115822904c6386c1470dfc1bfa387c8d68fc01c1a2f7042f085d08f653108688e161c2e38602cd81e0⟩,
⟨1430,0xdeb838411606101b807c032008,23,0x5f021082f20002102056c00360382077c9a89331263a0a3831008090b2824dc7e00e0d087221bc5b603c7⟩,
⟨403,0x1a6e079026012208b01b807c01c007,62,0x2d30bf9179e21d835288b10d921ec027b07810ece150841a81931630145817902ef191633048d6880910ba30685e912e729ae386c5ee135c278a4c6c76a8a4903084cac98b848f096426f4a6c085e0872165049b8fc01c1a1880a6f14ed0b2c15200f0047b2988434470b0e171c30534870f859b⟩,
⟨1432,0x1baad3708142f014007b03c81c20cf048822c10005801f00f0074037,47,0x4a9091f12b9223a30e8a4c0bcf27f24fe09fa0bf90d4a380c8b887ad0d921ec03c08c3b0b8420d470b8e16191633048d68620101224dc7e00e0d10ba30685e912e729ae534870d8bdc137a5360a6f085e1c3e3b544588e18⟩,
⟨403,0xd3703c813009104580dc03e007,74,0x51f90cd248048f435406a517f231840f9895012a61e786338598116230b83df06410f8e1094210817c03263b5452481841bfa38686458cc1235a20242ca043910de2db06068c1a17a44b9ca6b94d21c362f709a5932b262e4d0498d135c278a4c6c24784b20c4026f4a6c14de29da16582a401e00b36217870f89371f80383423d94c421a2385870b8e18⟩,
⟨1432,0x37ada6e10285202500f20708244116081030816006e005,47,0x468888e902718745260a1f8bcf27f24fe035292f423223b647028ec622e2046062e8bf918c230ec53c895212a0254c6210c671c36322c6608937235a3f007068bdc10ba2db06068c1a29ae53484de94d829bc53b442f0e1f⟩,
⟨1433,0x1b4e0c883a01cc0b805b02c015208b,11,0x411082e0c86255a385c6458cc1283a4fd0a1293f6⟩,
⟨1434,0x6d381f20f1074038416c0b0054828012208b,19,0x41b4822116e21184b042cc911d29305288a1293f827ec3b647029171236646b47e00e0d⟩,
⟨1446,0x3755a6e08e03d81e40e106882a414009104581e00c2005,33,0xe291fe450402a114a501ec2f385078b6216c23b4c70d8dfc126e18805ee14c421a2385870b8e1829bc3068a6b94d21c3e46cc61d8c8b198246b47e00e0d⟩,
⟨1353,0x34dc0f607902c0152098048822c06e01f,65,0x5421c4815247ac119402744340a5113f927ec4fd07018dfe0b4c37f042e8c0d18344c9498c11b3187620d42cc000103260a389b6934126344c5c5e912e729ae534870d8bdc278a4c6c24784b20c4026f4a6c14de10bc387c49b8c8b198253b42cb054803c011eca6210d11c2c385c70c11ad1f8038342cd83c7⟩,
⟨1353,0x1a6e07902c0152098048822c06e01f,62,0x3d688b10b841ef83e3848b185c15245fc859a179e202442e859410de2db060d134b26b830ec41a85980002064c147136d26824c6898b8bd225ce535ca690e1b17b84f1498d848f096418804de94d829bc217870f89371f8038346458cc129da16582a401e00b3611eca6210d11c2c385c70c03c7⟩,
⟨1446,0x1b4e10285202500e104581c80d406102c012406e02900f8058020006,19,0x52c17909c314ea196008a8118191633043100594126e3f00706932b2608000414703c7⟩,
⟨403,0x69b81e4098048822c06e01f,41,0x5491d7a1a942d3019326da4d0498d1317091e12c84de8bd229b04b9c60d14de29da16582a401e00b3610e470d8937235a3f0070694d729a4387c31003b117b8217823d94c421a2385870b8e18⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨480,0x1b4ed6403e41d00e106402d81520a004f824411604e,18,0x93714a2147c16649fb13f41c063b5480e0a4929a4387c8540ebd236646b47e00e0d⟩,
⟨1352,0x1b4e0c883e41e40e807082d81600a9050027c13008b,20,0x1cc040806400ee724dc52889fd14110b324fe49fb13f4198238186fe90a8236646b47e00e0d⟩,
⟨1352,0x6eab4dc0f207082a4130091045818406e005,58,0x5b789dd12f208800970a0f1da6380c2a401e017f216685e78c3b106a16606458cc110ba16100c98c1a17a44b9ca6b94d21c362f70115828e1d7a46b44378b6c263a4c5c9a0936d26344f1498d848f096418804de94d829bc217870f89371f80383423d94c421a2385870b8e18⟩,
⟨480,0x37542050a403c81c20c805b02a414009f048822c0f006a0308160010007,27,0x2dbc4ef89dd044606744e18bf903c016685e78c3b1916330460d0bd225ce535ca690e1b137a5360a6f0e1f1d7a46b47e00e0d⟩,
⟨480,0x3755a6e0790384152098048822c0c2037,43,0x20d462101e0000215209e2936d26364c6898b848f10de12c85b60c8b198224dc7e00e0d0c4021742c2019317a44b9ca6b94d21c362f7011589bd29b0537842f0e1f08f653108688e161c2e386014703c7⟩,
⟨1352,0x34dc0f207082dc12208b03c812406e019,15,0x123c41984b3188624dc7e00e0d0c402f70a6210d11c2c385c70c085d⟩,
⟨1353,0x40a14803901c40d4058027812408c008,5,0xb6f13be277411189c4⟩,
⟨1432,0x6eab4dc0f20788384152098048822c0b0037,42,0x8100e6424ea37fc2518ed91c0a37f4a6b94d2202615702a10e000b08064ca73085d1d7a24dc8d98c3b0a90451c5a681e0137a5360a6f085e1c3e11eca6210d11c2c385c70c0c8b198246b47e00e0d⟩,
⟨1187,0x6c8b4dc19107c83c81c20b7050027c11605802480f006e019,15,0x408073212752822128c9fa0dfd29ae534870f9013236646b47e00e0d⟩,
⟨1187,0x3755a6e0790384152098048822c0b0037,58,0x11009dd025c2dbc000899d033a15245248a0f1daa3b4c70184a317f216609b6931a262e123c3100bdc1834535ca69022b051c15702a10e000b08064ca73085d1d7a46b449b8c3b0a90451c5a681e01f8038344de94d829bc217870f847b2988434470b0e171c30322c66083c7⟩,
⟨480,0x1baad3703c81c20a904c0244116037,44,0x1c105044430886620e241988ca085b15c8128c8d98bcf187615208099147169a078075e8e1b1c0c322c66091ad1f8038345ee085d08f653102c2019321a2385870b8e181834535ca6909bd29b0537842f0e1f⟩,
⟨1187,0x11883201600a8050026012208b,7,0x31b06b493e727f233046fe0dfd⟩,
⟨1352,0x1baada706401c20c805b82c01500a004f826012208b01e00dc052019,31,0x16e09ad0c611c2a4d009a2141103cc4f883670c6c17f235a47028cc11bf837f449b8fc01c1a18806068c1a29ae534811589bd29b0537870f828e⟩,
⟨1352,0x6eab69d9a207083201600a8050027c130091045816406e029,36,0x22c821949290e5f1cca50449fa0548294a128c2ae05421c0037f449b8ae422e246cc2680afc0960535ca6914e62026451c5a684b2137a5360a6f0e1f08f646b47e00e0d⟩,
⟨1432,0x334419108c03c817c0a004f822c032008,11,0x116c0ef0e5f0a84504470813f41bfa24dc7e00e0d⟩,
⟨1433,0xdeb6ea433c14008c038417c0b1050027c11607101b80a4032008,13,0x40b038216e022d8c611cbe38486fe8620101224dc7e00e0d⟩,
⟨1352,0xdd56d3b4dc0e1054028013e098048822c0b2037,71,0x31748d8094a22ba2dbc5d00216025c00040c08a49141e100c76a8ed315065288a060dff282650482cc935a26dc4c6c9e7934026844cfc99f134417ea2fe4763096e0a90404c8a38b4d096013402590ae41916330449b91ad1f8038343100bdc29cc303460d14d729a408ac4de94d829bc217870f847b2988434414706ab1c2c385c70c03c7⟩,
⟨1433,0xdd56d3b4dc19f09403841500a004c0244116037,28,0x17ea35a45fc8c6c1db24fdc9f20dff2828504c6608dfc1bfa535ca69022b137a5360a6f085e1c3e11eca6210d11c2c385c70c028e⟩,
⟨1187,0xdd56d3b4dc23109403841500a004c0244116037,20,0x17f22fd470284a327f2535ca69022b137a5360a6f085e1c3e11eca6210d11c2c385c70c028e⟩,
⟨1434,0x1baada769b82500b1048822c06e019,15,0x2fe45fa8ec6235a3f0070694d729a408ac4de94d829bc217870f828e⟩,
⟨1435,0xda704a011607101b80a4032008,5,0x1e60d9c24dc7e00e0d⟩,
⟨1446,0x118067823210007903c41c20b7050027c12208b0350160092037,13,0xee720404b147328e141066452470d8e061bfa46b47e00e0d⟩,
⟨1921,0x6f5b7539a20ce05001c20bc050026011608003080f8070030,10,0x7ff8e290ece317424f0dfc126e3f00706847b⟩,
⟨480,0xdd569b81e40e104c0244116037,86,0x960916f25484bd08250c5d20b222d488e111d0d921e44962878118761b644a98c61202c25c44b9890c169a38248a385a61bfc4fd49fa0ed91c0a22305fc859b0b345294a4c84a30b324f149ae1341279e4f5498d931a26304c5c98e848f0a901aac0f0022b137a2f4860694d825ce3068a6f14e61c360a386458cc1235a535ca690e1f0c402f7040489371f80383442f085d08f653102c2019321a2385870b8e18⟩,
⟨1187,0x23008b0308124032014,6,0xea022b051c24dc7e00e0d⟩,
⟨1352,0x6dfb649ac911807f03f41f80cf04602000fe07e83c81c20b8050027c11606101c0064028008,23,0x4af895d8ee7236045d880f0afc1878398026104c715c8116c0e701c11c3038186fe91ad1f80383431014dd⟩,
⟨1433,0x1b50d9187e02000fd05481840b2019,4,0x187842f42638ae4⟩,
⟨1352,0xdbf6b274dc23010e87f03f019e0ce047023010007f03f41e40e105e02e014009f045818406e019,42,0x154054215de38ac7750abb16d04078810004d1cc0000421e845b03040f242cc86a504521520703028e1bf837f43100809126e3f0070694a6080653108688e161c2e3860a6e94e717a6386c5ee03c7⟩,
⟨1446,0xdd5ec8f4dc2300cf04001fc0fc07903841700a004f8260116080039016006e014,30,0x602901e204043283528e60187808a422d884e03b40f2470d8e06051c37f43100809126e3f00706847b2988434470b0e171c304c74a7694e5⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨1352,0x6eaf593a6e11808743f81f80cf06702000fe07903841780b8050027c13008b039018406e031,41,0xc2e22da23cc6150af711a430f02610ad6098e2b6057205a618bc1520a738bd31818386c5ee131d26544f509ed94ed0f221e543cf0937235a3f00706840308f653108688e161c2e386063114dd⟩,
⟨1352,0x3757ac9d3708c043a1fc0fc067833810007f03c81c20bc05c028013e098045818406e031,2,0x60d8548⟩,
⟨1352,0x3757a6e11808743f81f80cf06701e40e106402fc14009f04c022c06e031,25,0x54829b026f42518b4d228e100c80b101312e225cc4ba8e1f126e46b47e00e0d08f653108688e161c2e386098e94ed⟩,
⟨1352,0x1a6e07903841a0098048822c06e031,39,0x365035290660452098c3c1886110c616607048e5f0a905288a1294ad27f24fd89fa93f41c0637f86ff8e0d051c37f442f085d08f653102c2019321a2385870b8e18263a53b40f007b0⟩,
⟨1446,0x1a6e0cf04601c20d105e82c014009f048822c06e019,33,0x14251b284fd83528d6910c208a4131914703bc2d3422d8b631cbe39901470dfd20cc14f07aa14c421a2385870b8e181bf825d04b98937235a3f007069170⟩,
⟨1921,0x1babd3708844381b60d403f01e40f006402f81700b705902a414c0a404b022c0ec05901b80c403a019,35,0x12c02ad89bd116253603d694dd178e30f04350896254a2f0c95f10441ec4386c70c0c8b1982535ca690e1f17b82024a7687b00f2a1e7849b91ad1f80383462f0ae4⟩,
⟨1921,0x3757a6e11808b044221c0db06a02000fc07a03c81e00e1066032017c0b805b82c81520a4050022c112037018807803a019,61,0x27e00d60f083a8829d15ee304047888b911e631888110b1e1684475c55891c2209e4a948408dce0f022db0228886f1c362f702c210d11c2e386099513db0f221e543cf11ad18bc073422d8ae4039c00040c301c104c6188098e94ed101224dc7e00e0d08000a38a23148121ba523470b03c7⟩,
⟨2099,0xdeb833019008b0308074032005,12,0x142026f407b04a31c3e24dc7e00e0d0c404c749950400⟩,
⟨1921,0x1a6e079038417a098048822c06e031,58,0x8a38781169a50584198001030c070463602631ae050949f2143128225054a0994120b4c100029e097312e83fc88c88f5420cc46508b8113f19820a386fe0dfd235a188040489371f80383442f085d08f653102c2019321a2385870b8e18263a53b40f007b01db23b4c2a403c7⟩,
⟨2139,0x67403820e105f02f014009f04c022c06e031,8,0xf06397c7049411288050ec7068dfd⟩,
⟨1168,0x6eaf3a00e106883381900be05e02e014009f04c022c06e031,43,0x23cc57b8a56185c12c03cf89bd282c451c52494d81cc831786310b4d29ba49208da11b516c81280813885b0920386c7030dfd29ae534870f862008f6531098e93db29da1ec03ca879e126e46b47e00e0d⟩,
⟨2139,0x6f5f34419f07083701980c805e02c0140091045818406e019,23,0x61800081c11066098c2a10d691c22100c9fb940c282850481470dfc1bfa188040489371f80383498e83c7⟩,
⟨2166,0xdeb838419c0cc064022c0c205001c0074032016,28,0x13d01308a6c830114202928a6c017402d826f456c0001094610480ef083308000a3849b8fc01c1a535ca690e1f0c404c749c203c7⟩,
⟨2166,0x6f5f3440e106883201780b6058028013e09104580f806e019,50,0x4f404c229b20c045080a4a29b006680be09bd08422b6025900010810077c01b01c104c635a49fb940e1c52150843b045b1cc0216c5b10b63169a451c1470dfc1bfa535ca690e1f0c40202449b8fc01c1a4c749a8938415063b4c76a83c7⟩,
⟨1168,0xd3703c81c2098048822c06e031,25,0x4902026452443b07811daa15203ca87b0126e46b47e00e0d10bc217423d94c40b08064c8688e161c2e3860a7681e0⟩,
⟨1352,0xcd104601e40e106882f81780b7058028013e09104580e0038019,19,0x704208045b04c614f063e8d691c1c38402a10cc11c0c37f06fe8620229246b47e00e0d⟩,
⟨1921,0x8c040017c0bc05b82c014009f048822c03a019,16,0x3bc098c22d8d6f18fa409c6608e161c0c37f449b9149235a3f00706856d⟩,
⟨1352,0xdd5e6881e40e106882f81780b7058028013e098048822c06e030,17,0x81b18c41d9c8da8c670f0215b42a411ad101224dc7e00e0d08f64c749af14ed⟩,
⟨1352,0xdd5e6881e40e1068832017c0bc058028013e098048822c06e030,13,0x85b1cc82d885b18b4d228e15206fe8fc01c1a11eca768ed3⟩,
⟨1352,0x6eaf3440f207083441900bc058028013e098048822c06e030,9,0x876202624302a411ad1f80383423d94ed⟩,
⟨1352,0x1a6e07903841a20b004c0244116037,65,0x116022da31885e3896112b8257c3b38454228e2d34419800115c806180e701c104c635c0a5104002822504c62f053c0b4c25cc4ba0ff223223d508ca11700a90386c1470dfc1bfa322c66091ad0c402f7040489371f80383442f085d08f653102c2019321a2385870b8e18263a4d78a7681e009203b6476983c7⟩,
⟨466,0xdebe9b81c208b01b80c0052019,14,0x5a681d201a602ec000818e04520a387e00e0d0c404c749a203c7⟩,
⟨1446,0xdd5e68833c19c0c883c81c20b705802a414009f04580dc060019,36,0x17ee537486405be29b03670473022804c621847778c622040166072f8e651c2a38508098e1b1c0c0a386fe8e1f126e46b47e00e0d0c404c749af14ed27f250949fb03c7⟩,
⟨466,0x69b81e40e104c0244116037,42,0x7ff8e110ece254c62f0c620b8a40584b9890c169a38248a385a627e8380c6ff0dff0a903af435281d209204d78a7681e0235a188040489371f80383442f085d08f653102c2019321a2385870b8e18⟩,
⟨480,0x1a6e08c03c81a00a904c0244116037,49,0x4c717a0121860d94dd15c853606ce04120a8408a0131942510c2116c708059827f24fd872f8e031bfe386c1470dfd1c3e18805ee0809126e217842e847b298840602c2019321a2385870b8e18228e4a740e90ebd235a3f0070683c7⟩,
⟨552,0x1a6e0c884601e40e005802a414009f04580e0032016,35,0x131c5a48bd029b2306ca6e841229b0367c2a1022804c65094708059827f24fd870d828e29ae534870f862017b853108688e161c2e386080c1147253a3f0070683c7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨480,0x3757a6e0cf03c8152098048822c06e030,54,0xa6c14dd137a30f02590a6a0b7e319c243053c15c8104020581df03bc07041318d690450116c58f0e5f1cc8386c6fe0dfd1c3e1880404893710bc217423d94c4203016100c990d11c2c385c70c1149228e4a740e913a11d7a46b47e00e0d1506078098e94ed⟩,
⟨1168,0x19a20ce046014008b01c006402c008,10,0x7f90542080607780e08937235a3f007068620⟩,
⟨1352,0xdd5e6881900b7058028013e09604581840b203e01c00c0032014,22,0xa6e94d8187826f48dd04c70946317863e85c50eca33047030e1f126e46b47e00e0d0c404c749af14ed⟩,
⟨480,0x1babd3703c8152098048822c06e030,44,0x90c152057200370176000422a018608b612401318d6927ee5030a0a141203c03af470d828e1bf837f48d68620101224dc42f085d08f653102c2019321a2385870b8e18228e4a740e90fc01c1a4c74a7683c7⟩,
⟨480,0xdd5e9b81e4098048822c06e030,21,0x101a6063835581e0051c188023d94c421a2385870b8e18253a07487e00e0d263a4d10a7683c7⟩,
⟨1352,0xdd5e9b81e40a804c0244116037,36,0x8b6124072f940c28224f8c9f10c6c1ad2166011486ab19820a386fe0dfd101224dc42f085d08f6531080c01d21f8038342c2019321a2385870b8e18263a53b43d801e0⟩,
⟨1432,0x67402300be05b828012e08b01b80c4032008,13,0x7831fe450402a1049003bc116c8d694c4101224dc7e00e0d⟩,
⟨1168,0x1babd3703c81c00c805482801160370188078032008,60,0x12942e1062f0bcb17a646dc43510a72056303061e0bd029c81308a6c8c1b29ba53604de84b2098e121857200370002061824814a228185044a0994121c10166070d828e235a535ca690e1f0c402f70a620809126e40602c210d11c2c385c70c1147253a3f00706931d27a853b43d803c7⟩,
⟨480,0x6eaf4dc0f204c0244116037,31,0x397c22d941104504fd06b48263092015203d801e0263a53b46fe0dfd101224dc42f085d08f6531080c01d21f8038342c2019321a2385870b8e18⟩,
⟨552,0x1ba908c84041e408b035016006e030,17,0x81b18c217248dd888f235a535ca690e1f0c40202449b8fc01c1a4c749ae131b⟩,
⟨1168,0x6f5b69c21c0e005e02000be05b82c01520a00458160092037,13,0x866219c20d88c890662328409c6458cc1229246b47e00e0d⟩,
⟨552,0x1b22d3704642020f204581c80b0037,21,0x8b110221e443d691bb237408a0446088f18ce38608d68bdc101224dc7e00e0d181a535ca690e1f⟩,
⟨1168,0x37adb4e10e05e02000be05b82c01520a00458160092037,2,0x248143b⟩,
⟨1352,0xd91674033c160070028013e08b03e816006e031,25,0x5421fe415a43d285f010ca2c7872f8e641c3637f431014c42030451c94e8b4829ae534870f879e126e46b47e00e0d⟩,
⟨1168,0xdeb6d3833e178080032017c0b705802801300910458160092037,11,0x31b06b4849027ee4f90a089414282633046fe0dfd⟩,
⟨1352,0x1bd6dd4ec8b3a019e0b0038014009f045816006e031,14,0x8c887a518ba152070d91ad10ca397c6fe9018228e4a747e00e0d⟩,
⟨1432,0x1baa0b004001fa0f607903801900be058028013009104581a80bc058,35,0x457c5e78c3b12a217b06360a831ad2380c9fc14a227c850fca1e90272322386c6fe0dfd1916330449b86202292451c94e91ad1f80383460d0b4829cc535ca690e1f⟩,
⟨403,0x34dc0f204c0244116037,62,0x524901d138631842f6076012a4237462e85980a90219458f0e5f1cc81240114059a273a4f149ae134126324c6c98d131d091e12c84de8bd2181a53605a412e718345378a7301e0228e406094e81d20b08064c23d8e1b1bfa24dc7e00e0d29ae534870f862017b853108688e161c2e386042f085d⟩,
⟨466,0xd370640140099048822c0e2031,9,0x6a51c401b383d80dfc1bfa24dc7e00e0d⟩,
⟨480,0xe703fc1e20e1068033c11604e,5,0xa47248048f46fe8e1a⟩,
⟨412,0x1bd703401600a004901c00c005200a,7,0x42000081fd03384d1011703c7⟩,
⟨552,0x1bd712502d80ce04901b80a402c008,12,0x84219043ca81f5041c196c37291ad26884d444048937⟩,
⟨1168,0x50010004101d80dc060020,4,0xb84204845b8809⟩,
⟨1352,0x19d011802f016e0a004b822c06e031,2,0x3c18864⟩,
⟨1432,0xdeb822c07c03b00f807402c011,10,0xbb000105de022827b132a26620a3831003c7⟩,
⟨1434,0x6df758e0fe07c03c80ee037,5,0x85818c4301c9738c0f⟩,
⟨1446,0x6c8b58e0f3,2,0x92d9264⟩,
⟨1290,0x7a03b,4,0x9d824dc28508b7⟩,
⟨1921,0x1a6ed1f87002000bc05c02c0140040,2,0x4928934⟩,
⟨1923,0x1b7eda7ec841e00e403801a80cc064,4,0x257e2de45e58bfd⟩,
⟨1965,0x34dc10007c83d41e20eb0580248114028,7,0x52646f1912221981abc8ba906d⟩,
⟨2099,0x8c41ea0d8050026412408a,5,0xd0b18e450108ba8f58⟩,
⟨2102,0x11603d81e20e8073831815e087,3,0x41e48868d4b⟩,
⟨2139,0x69044960fc04001d00d6041,6,0x8c208b117c653584ab08c0⟩,
⟨2166,0x668833011c06c02e01400960438170082018,9,0x358012032cc2a10d8908e0530823d8012⟩,
⟨2231,0xcd104701820a104c8170082005,6,0x48054206b03e3875414c2⟩,
⟨2278,0x1a6e04580e805c02c,6,0x3a5871d1162385870c0e17⟩,
⟨3022,0x7e01f20f60788324182099,2,0x7d391b7⟩,
⟨3061,0x71035013808203a01880b801e005,7,0x4c2013f814b0e4c0e6400a005a⟩,
⟨3582,0x34da0e106c82640f0048,6,0xa6e94d8187826f47d68fa4⟩,
⟨3598,0xfe84001f20ea07303601700a9,6,0x95210bb22d85288a5714ac⟩,
⟨3685,0x7f01fa0f907603841b80bc,2,0x8c492f4⟩,
⟨4699,0x358e0f307501a80cc064,4,0x16dc496c60b9264⟩,
⟨5337,0x11807101e80e907083601aa0d10678320128061,5,0x11d923863cf89108b62⟩,
⟨5358,0x6601f20e106a8304132087,2,0x69a0f95⟩,
⟨5359,0xdd5ea741c20dd06a82000e205c02d8140092005,11,0x27c04bd0b01025c289c5080c5e245049849be94ed⟩,
⟨5360,0xd37833010007d0388184092005,21,0x9d0044201344f80b76058825e85808aff144e288409c8c6026e04df4a7694d6138e04b850814d4⟩,
⟨5361,0xd3781c40d40580280124088008,7,0x2dd84ee822104444dc0a7694d6⟩,
⟨5362,0x1c20c10508070030010,5,0x35808c63ad87f70f95⟩,
⟨5363,0x3781a00cf06503181600a0048822010e04e,5,0x145f27e829006ba0cd4⟩,
⟨5364,0x1c107c83841b80bc05c028013a099,9,0xddf1c223bf4a061401287850f47d68f4a⟩,
⟨5364,0x9284420fd07c83841820be04e826412408a,34,0x73190221a343a00a088c4709d637b89ff8fde1faa3144728851f1a1646d88c60e271e5e31b8a5694a7281850187d68f4a25e8409ca7a0fff1f2a46cc7f91171⟩,
⟨5364,0x6c8c4940fd07c83841820be04e826412408a,22,0x95912aa231246d8a5612be18da45a88d8116c1a165284a0014f4236645c47ca8fad1fe43d287ff92f4⟩,
⟨5365,0x3f41f20e10500274132093,4,0x281850007830efd⟩,
⟨3158,0xdd583f41f20e1060827413208b,25,0x12a425644af88c4916a236052c0a51140f281a502c62b0e071982383470d91b322e23e547d68ff21e9431807ff92f4⟩,
⟨5366,0xce83601700a004c825012408a,5,0xd0b280231b4a06940b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨5367,0x49421d08003f41f20dc06c030417e0a004e826412408a,20,0x188e46947ef0c5123604630a5214ad280650006858c6d294c4bd07ea0f2f29ec45c47a50ff2⟩,
⟨3158,0xd9189281fa0f9070830413a099,25,0x13fb190231b87ba0f801f0846c06858f2d29404ffca7b8f2f29ec53d062b14f51ffe46cc8b894e61f2a3eb47f90f4a⟩,
⟨5364,0x1b230be03c81d40e907202000fa07803901a80b803c,7,0x2df84698bb117a62f109550c0c⟩,
⟨1923,0xdbf6c841e00e403801a80cc064,2,0x5c18783⟩,
⟨5365,0x1bd703a018007803b01c009c048014,5,0xb4d09d819a41ea83ea⟩,
⟨5367,0x6c8b58e073,4,0x15122bd85630aae⟩,
⟨5368,0x32ec0eb07202180cc064,8,0x29d42de89698c8a18e62e1470d92bf⟩,
⟨5369,0x36fdb2307201a80cc064,5,0x12bf17a62de85bf14ea⟩,
⟨5370,0x3757b7ed9184041c207903a81a80b0038,11,0x2ec04468c6217f64a8c94f8c5e18482e6863394ea⟩,
⟨5371,0x1babdbf6c8c2020eb07081e40b0029,11,0x53e844506e00dfc2f8095a92bf18ce4f1ca7694ea⟩,
⟨5370,0x1babdbf6c8c2020e103c81d40d4058,2,0xa7d08a1⟩,
⟨5372,0xcbb83ac180040,6,0x45394c41196530896a0937⟩,
⟨5373,0x1ac913303ac1c20dc068030014008003e81d00d006503001600ac04902000f0050024,51,0x1d503a608a50d021aa475f0c9d06b00140009026318e44fe41100a0e2468293050809f817f61cdc5130b8f0c5626185588a8a0a2043d088791811c364b48a6e8f2b25b2303060d92d126e04f50a7694de09d824dc4f2893629a824d096b94fc⟩,
⟨171,0x1ac908083ac1c20d906001fc0d0049,74,0xa2f93f41cdc35c866a07b006b01dd413189c4015629701101234149826c050809f8025628945fd8632253e04c062f0c73002653f477914fc29a824d070d92d025a4487096b924524f049dc5b3903f1e564b649b813ba29f624dc4a108980c842004405088a29f427946318ac829f22ec05668c6715c84f1ca7694de187849e45f012b51818306c96894dd⟩,
⟨171,0xd6484041d60e106c81fc0d0049,35,0x2a283158510171e31785fd91b4236402aca7c8ac817604ad496c93d4159a2260321088a09d824dc4a10c6729f4303060d92d115c82f8061e14dd24f24f1ca7694de⟩,
⟨171,0x6b242020eb07083640d0049,47,0x2a2809b8ac4135e2de809c80130a203bc862f0bfb29f84a8c95011b518c402ac70d92b5257e4b4879592d926e04f50a750acd113013b049b8942100220284450c6729f4303060d92d115c82f809e394ed29bc30f0a6e9279⟩,
⟨299,0xce8092c23009802c0124082005,4,0x92a040c23d94c4⟩,
⟨311,0xa401c40d00580248110022005,3,0x8881d38050⟩,
⟨5373,0xd6407301d60dc06201c40a2049,7,0x28344e10a83259e4870a6912d8⟩,
⟨5374,0x3757ac907e03ac0c205a020807403200a,5,0x4c204d0386c96c83c7⟩,
⟨5375,0x3ac1a20cc04881c009c04c,7,0x2fe076b14dd13e8283ca6912d8⟩,
⟨5376,0x1d60d106682440e004e,7,0x53745248bf81da43b50a6912d8⟩,
⟨5377,0x7803ac1820b703f01f00f0070,19,0x52c8a561156236c301c6310c5e29ee2ff05fc8bf825a24ab4a6d94d729a44b6095f92b5⟩,
⟨5378,0x6b241d60c105b81f80f8078,9,0x14b2295845588db0c6218bc30f0a6f14dd⟩,
⟨5379,0x6c8c1d60c105b81f80f8078,8,0x296452b08ab11b618c4317861e14e6⟩,
⟨5380,0x6f5f6a1a9c13387e02000f907b03c41d603801800a4040005,25,0x6e416f207f408d022e137a3e9c23d80d310024ad495f94db29ae534896c029121e8443c8c094c425aa53509a20108⟩,
⟨5381,0x24a07e03c41d60b704081f80f807803080e0060020,47,0x3ec08a100fd0fc22b74437929d2a081abc8569497294450d0a5a94b4296e53a498e916022ac454861d92e718ba315062f0c6722923028a7b8bd429b6535ca6912d817c04b440090c8a2984531096a94d429b05408a8191ad⟩,
⟨5382,0x19a20cc04702300f9070830416e0870408184082029,12,0x10ec3e5468d8fad09aa03f456e8b0b0c08226c8a48012⟩,
⟨5383,0x1a9cd36e68838019808804001f20f106082f81780b7050027013208703080c005200a,8,0x8a08b84de8ec61a62409c8a48012⟩,
⟨5380,0x6ea84940eb05b82040c2041,78,0xce0ad5137a2f0c5388f99224422dc4b415071e943cdc437086c08f654100698801253a5418995131d262041543578c61215a4558a4b94a229645100a0214af295c52b0a5891b625e853a461d92e7256a319c8a48c0a29ee2f50a6d94d729a44b605f012d1052243d0887918100243228a6114c425aa5350a6c15022a064644a82950112a01e7844d895212a6254430211ad⟩,
⟨5382,0x1fe0fd07c83ac1820b7,4,0x296452b08ab11b6⟩,
⟨5383,0xcd1076036c19808e03e01ea0dd06a030417c0b704c821c0c2041,13,0x11f224d42d9465d0d2d1e5a360045b8d1b229200485898f58⟩,
⟨5384,0x6f5f34424a04c02040c203801800a4040005,6,0x94e8add01a603f498e847b⟩,
⟨5383,0x9283fe0eb05b82040c2041,57,0x22b03a826f484f90a20d5e542005d847b2a0e463c8c4128d292e52b4a361434280852d4a5994b4296e4b3c96912d818ce0a4487a110f2302004864514c229884b54a6a14d82a04540c8c8931d265453b48a9150618c45410a82950112a01e7844d895212a6254430211ad⟩,
⟨5385,0x19d012504601fe0f8075837c1b609803080e0040005,17,0x4b9097603e806808010b084a74810928415f84ad496894d729a44b6023d94c4⟩,
⟨5384,0x9281d60b704c02040c2041,53,0x22b03a826f484f9497295e4620929150921441abc05d950808f6535ca6912d8052243d0887918100243228a6114c425aa5350a6c15022a06464498e94ed2a0c5414a8089500f3c226c4a909510c08466896912d0232c541c8a90c622a08254c8d68c67⟩,
⟨5385,0x1ac811287303501980c604701e20eb06a830416e0a904c821c0c2041,27,0x283c501056023ac49742a10e371d5422dc6c08d851a6e34a865c90a2259e4870a6912d82292531096a94d429b0004868d8f4c⟩,
⟨5385,0x6b2049411c08003f41ee0f1075837c1aa0b704c821c0c2041,25,0xf2d16cc3e5494e880110d83cdc82a950928b84fb4a141404295e52b8a5892661e98462087a12b5229246448d68d1b⟩,
⟨5386,0x1c008003c41820be05e02e0132091,3,0x409c7540ec6⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨5380,0x4940eb05b82040c2041,58,0x176830d075a0d6c1ac150a288052c45248584251a48f0810928124a45424a84119c232c4668a83915226624ca89880c6229da54108c895051de4342064514c229884b54a6a14d82a065408a809149259e4b4096914d729a44b60633860412a2254c4a8095211361e7847c91ad⟩,
⟨5381,0x1a6ecbb06702200fd07583841780a805002641200500180080038005,11,0xbb07138f4a1ffe06d02a1004f29881abc96a8358⟩,
⟨5383,0xd6486602000ff07e83ac1c20c105f026410e078,13,0x1253250846588cd14b2295853b88db0c3c29ba4b4096912d9⟩,
⟨5384,0x6c8f34424a07e838413207802e0104022005,8,0x12015089950c5629da30f0a7311ad⟩,
⟨5385,0xd9107f82000ff07583841a80be,9,0x1252250846588cd12d025a4535ca6912d8⟩,
⟨5387,0x8c43f810007e83ac1c20bc0500264124061,7,0x20cc5b2918f251a386c96792d2⟩,
⟨5384,0x197612508c41fe0fd07883ac17c0990408184082011,37,0x14ee228654248ce119629645268a56150b2a10531096a94d429b0541c0098c721de430d085110271c364afc96812d218ce25445858f9c1f2a4a748a39504280851008c891ad⟩,
⟨5388,0x49419a05d027813809b,2,0x274051f⟩,
⟨2912,0x26612508c43fa10007f83f41e20eb0580278132061,45,0xcb9212036249390d1c1ddc3ee8a860f4a1a64342c63912941df2470c5b18b6116c447fc891111f292e5210a2194b0295e52b8a5611811c364ad495f92d124383e707ca91ad280850285b012d0259e4b4888b929d⟩,
⟨5387,0x8c43f810007e83ac1c20bc05c0280132061,7,0x3be45b2950b251a4b3c9691404⟩,
⟨5384,0xcbb09284620ff07e83c41d60990408184082011,13,0xb60202c25bca84150b23223e547ce11ad253a451ca820c67⟩,
⟨5384,0x65d849423107e83c41d60990408184082011,41,0x132a10ec347063094c41f343eb46050c8a25aa30ec60d14e629ac3188a8414a2293452b8a56150b23224b445ea14db29ae534896c0be018ce25444a98b0b09aa3e707ca91ad253a451ca821404⟩,
⟨5384,0x32ec24a11883c41d60990408184082011,35,0x240995054208e0317400914c41f5a302864512d518763068a7314d618bc5420a0212d117a8536ca6b94d225b02f804a88952161613547ce0f95235a4a748a39504⟩,
⟨5387,0x32ec24a0f803f01e20eb04802040c2041,42,0x9130a0f248201985e181b4013c013c9a206af0b8c317400910ad1814322861d8c1a29bc5398a6b0c5e25a22f50a6d94d729a44b605f00c670c0825444a9089b0f3c23e48d68a79253a451ca820358⟩,
⟨5384,0x197612503c41d609904802040c2041,33,0x96f232c31888901252187830ec5b11282231046d894691912a1652dca5894992a104b3c96812d229b6535ca6912d818ce25444a991ad253a451ca820358⟩,
⟨5384,0xcbb09281d609904802040c2041,43,0x11c02a11404298852c496a80901f5a46d8a6a132a0024301ca6c0c5e29da3228a7b94dd17f82fe45fc15081f2a3e7026a92d1255a536ca6b94d225b04afc95a895112a025488d68b0b253a451ca820358⟩,
⟨5387,0xcbb03c01d60980380160082011,16,0x298811ec96a808529a84c7400914d829da3228a6e8bf917f0535ca6912d8⟩,
⟨5389,0x6c8b2ec10007e83c41d60e104c02400b80580280104060020,28,0x140c4898507945c00cc0bb0a5781b420003ffc986804726340138042847b29884b54a6a001229b03228a6e92cf2438534896c0358⟩,
⟨5390,0xcbb08c42000fd07883ac1c20c1059026012007e03c01700b005002080e0060020,47,0x25bc8cd00432508013c77506ae25aa3d40a62046408f6024004280131e6e3bc882c0c34215a4598a4b94a2296452bca5714ac26544c748b891b625e83188a768c3c29cc54348c890f41c364ad496892d025a4531496a0358⟩,
⟨5391,0x197607e03ac1c20980408184082011,25,0x8508f6178800914c41814322896a8c1a29cc535862f12d117a8536ca6b94d225b02f80302095216162c6056e8a79⟩,
⟨5384,0x65d84940eb04802040c2041,25,0x150e227452c48db0c3c2a1a543ca85950806b04604633860412a2254c4a8089b0f3c46b45858add14f24a748a39504⟩,
⟨5389,0x36461fc07583040f8078,4,0x236c317861e14e6⟩,
⟨5390,0x1fc0c604001fa0f1075838416008d,4,0x1c96400088b90f4⟩,
⟨5391,0x65d84940f107582040c2041,58,0x29400cc01a011ec67111711876178862e8c5418bc5438a6207f725aa535066300121814536064514f729ba5434a56944027da4fe4a4a94991d963b1876c90f4221e46049688bd429b6535ca6912d817c0319c302095112a625485858b1815ba29e475b1508253a451ca8211ad⟩,
⟨1256,0x33a024a08c03fc1fa0f9075838414009e043816006e020,29,0x4e80a3e11c07df128225083eb469a847b01a016108c092d125a4487000914ac29605010a0514b129884598a5114ae236c4bd08b891ad⟩,
⟨1256,0x32ec24a07582040c2041,49,0x119a202c408827414b20fee4b54a5614d4236c4c74a6c0c0718c43178a768c8a29ee53745fe0bf917f0543c75b150821e8443c8c092d125a04b4895694db29ae534896c12bf256a319c302095112a625404a911ad15ba4a748a39504⟩,
⟨5384,0x65dc4cc24a0fe84001fe0fd07c83c41d60bf0308160082038,27,0x11e41138b60008640584b794c525a80a3ca56001218e452c479594d829a84b5496c8e1b0d5c42b4a4b94af235a5310a6103c7⟩,
⟨1256,0x24a07582040c2041,48,0x44e00dc23c95072a101ab88568012292e0a3c6391404295e52b0a58950d18782fe098e8f2b29ba318862f14ed29b05358a6a12d5298853082740add253a451ca82089b235a386c96c94c525a8319c302095112a625404a903c7⟩,
⟨5384,0x7c42000ff07e83e41d60e806d02f8170092,15,0x4974775928d22d44658a5694a229645254a4b149425a24b3c96912f4⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨5384,0x32ee0fd07582f810206102c0104032005,43,0x13c407b00d0142020048fb91ff2482542086610a9137c1ab8115824c006e4b486338604050c13b077f8fc025104b502740c6212a64c7499514ed29ac2fe04a80c3c29ba5360a6a12d5298853084a884a5⟩,
⟨5384,0x197707e83ac17c0810308160082019,37,0x54018081000a58818218e400040091508094a386c96892cf25a4531496a0c670c0825444a9028609d83bfc7e004e818304c74a7694d629ca5374a6c14d425aa5310a6103c7⟩,
⟨5391,0x36fa10007f83f41f20eb06d02f813609904301f00f0072,28,0x1f523cb47ba8eed1f9c3d507e091962334463c602140727fe52dca588c7018de31b463911811c364b4496792d025a43bfc97a0f9d⟩,
⟨5392,0x8003fc1f20f4075835c17c099,7,0x52888b694b41f5646589390f9d⟩,
⟨5393,0x65dc3f810007e83ac1aa07c03c0184040005,26,0x50800f511ce48a42a0118f251a301096892cf25a4531496a0c18265453b4a6b14e525e830f0a6e94d829a84b54a6214c2⟩,
⟨5384,0xcbb83f41d60be04081840b0041,64,0x1e6e3f1482c113a1d2043308b00fce22d43a8c8ce119a29443440a59141c28145010a5714ac296254447d48f4c24a65440009150f1f3a11e4a8410f423024ad496892d025a44b64a628c670c0825487e0097616d64a2096a04e818303188a6b095329ca2fe04a812f418785374a6c14d425aa5310a610951⟩,
⟨5391,0x65dc3f010007f83f41f20f1075835416e0580208080014005,22,0x1b84a5045c1ab823c89be21983ea48b1915f22c845808a514c525a84c74a7694d625aa5310a6112f4⟩,
⟨5391,0x197707e83ac1ac0810308160082005,61,0x7200e381d043fe80d6151411e42b40d3509e23f342d990022a1e5288639143a280852b8a5614b12a2243d08878e1b25a25314633860412a425d814304ec1dfe3f0045908cb230253246310953263a53b4a6b0bf812a030f0a6e89512a102ac4929928825a813a0a6c14d425aa5310a6112d9⟩,
⟨5391,0xcbb83f41d60d604081840b0041,61,0x412094a061c23c8a8a1e5a3dd07e6856822e049747ab8fc10a80463c9468c04280e4ffca588c6f18da31c800080122a1e2ac492991811c364b4496792d225b25314633860412a40a182760eff1f804a2096a04e818304c74a7694d629ca4bd061e14dd29b0535096a94c429842544a8403c7⟩,
⟨5392,0xdbe84001fe0f607583681ae09b04301f00f0072,16,0x203e3f0494a0c04280e52dca588c6f18e4460470d92d1259e4b409690eff⟩,
⟨5394,0xdbe88902000ff07b03ac1b40d704d81f00f0072,12,0x203e3f0494a0c04296852b8a03918125a24b3c96812d2⟩,
⟨4119,0xcbb83ac1ae0bf04f82040c2041,48,0x1cdc48886b0123428c6284850814b601ea157094a114709e239ec80b90140b664b40969121c0c0813b099514ed17f02540009151024e430f0a7294dd29b0535063114d612a6306096a94c429844a2096a0fc009d025484a88c67⟩,
⟨4119,0x65dc1fa0eb04081840b0041,47,0x45b4934114a25284008a59143a295852c460205400a9a160880b94a22a2449c8a879508221e460496892cf25a04b48a628c6712a43f004bb128825a813a060c0c6229ac254ca7292f418785374a6c14d425aa5310a610951⟩,
⟨5384,0x348597708003fc1e80eb06d03601ae09b03e01e008200a,28,0x418089c08404790d5c2f0c7ce90a924e845b4a5100122a2454409390e1b298a4b5060c14e518785374a6c14d425aa5310a6103c7⟩,
⟨251,0xcbb892c44a10007c83d81e80eb06c0150082020,30,0x106022708f21ab807d8bc31f3a42a4451801224e845b463794a21c36531414304ec1dfe3f0045908cb25a84604a6c14d425aa5310a6103c7⟩,
⟨251,0xcbb892c2000ff07b03d01d60d803e01e0082020,34,0x7e80fc12528467060214b4295c501c07d92d1259e4b409690c1829ca30f0a6e8ab124a6542045908cb23020a182760fc025104b50a6c14d425aa5310a6112d9⟩,
⟨5391,0x197712587f02000fd07883ac1aa07c03c01840b2020,32,0x241c45a84df14a513a031c82b4001222e01500a88918f1808386c96892cf25a4531496a0eff1f803060a7292f418785374a6c14d425aa5310a610ae4⟩,
⟨5392,0x65dc1fa0eb040818408201d,59,0x4888503123424520bb05090a10054c03d405e055c259e4b4890e132a29da2b548a3916001f65170a57801218e452c4a8792532a102b9097a0c3c18c453584a988b21196460414304ec25104b5096c901717f05374a6c14d425aa5310a61095012a425443020c671dfe3f002740e1b⟩,
⟨251,0x32ee0fd07582040c2041,67,0x32b48ff920e1974401c23c89be233413084e810020a0e3fa827885402a20513ca59147618e450e8a5714ac2962543c8a3916001f6494ca840ae4202e4bd061e0bf829ba3188a6c14d629a84b5445914c42510232ca61110f2302386c96812d225b2531496a0c670c0825444a9895012a425d85b5828609d83bfc7e004e8⟩,
⟨4119,0x69bf37424b06402600c2059,4,0x8dc274025909be⟩,
⟨5391,0x6b244962250ce06681e80eb06e03541900bc04e82440c2059,21,0x4c208f62bf4a6212d5202e3a8c7158e3f23863cec5721181256a4b5096c851b09d83f007a81443⟩,
⟨5392,0x43a19807c83c81b40d604e8264122087,2,0x7530d35⟩,
⟨5393,0x19a208c03ac1900a804c01a00c205802080c0040005,5,0x6af137c0384081847b⟩,
⟨5391,0xd64e52044a21d0f806c033819a0cc03d01e20eb06e03541a00bc04e82040c2041,42,0x11701fd02101b7c4df06ae25aa5310a8895102a1e3a483d810cc241c2f0c890124121e8443c96892cf25a0319c3020976050c004c6398e1b0a3613b07e004e824b830f0a6e8951263a4d10a7694de⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨5393,0x12584001fe0fd07c83c41d60e006a834413a091,17,0x129422c0401c8a38ed61db64b407f5051b09d83f0092e1476296452b07fd12d2⟩,
⟨5395,0x1a9d0d006703180f107583801b80d106002f013a09b04c025012002000d8060022005,20,0x35201404df0a4a25aa48888fb94c41c760bb022e847b1c4e3a3c96a056d262053b4a6f14d8⟩,
⟨5396,0x11888942000ff07c83d01e20eb06a82f0132094,13,0xf3420b044e8866116022d445b47d48f9d21e8460495a94a2⟩,
⟨5391,0x1a9d07e83c41d60d504e82040c2041,50,0x79d8e5515c838ec0428e272a263a3ca8a03582a22543c98e8c6229da30f0a6f14dd29b018104a8895309d825d85b580131de403ec77f8fc009d0386c7f992661ea03fe4a5614ae28085028a0813ed283850b8a589497295e3fe863392d2⟩,
⟨5393,0x3539976116868033818c07a03c41d60e006e03541a20c005e027413009002080c0040005,22,0x818ae4263226f479e930c23ee39540da0e3b05d8389c0270e8f08f64b607a814c425aa53501ac0a83⟩,
⟨5393,0x353997611888b444a0f907a03c41d60dc06a834417809d04802040c2041,55,0x67036f89d118c21abc4de8af029cc43309070bc318c445a8a8a0fa91f3a54445418bd429b6535ca6912d817c0319c302095312ec2dac14300131de43bfc70d851b1ea050409f6941c29442bf41ce0358116214102c212d51fd413b07e004e82302535088790f4⟩,
⟨5393,0x353997611888b444a1f007c83d01e20eb06e035417809d04802040c2041,13,0xe9221984480920951121e8443c96792d018ce25d8274142e⟩,
⟨5395,0x1a9cd2007c02000f907883ac1a00910308104032005,12,0x96403844de86a90f6048385e1912024824b3c96812d8⟩,
⟨5393,0x353997611888b444a21d0f803e41e80f107583701aa0bc04e82040c2041,34,0x5670bc3025612c889109bd1d923b40a89847b2a20544496892d818ce004c6398ef21dfe386c28d925c2808531045885040b084b547f504ec1f8013a08c094d4⟩,
⟨5396,0x1b22d4e07c029010007883ac1a209103081680ae005,15,0x4d84ce0bc313a2292489109bd1dac3b247680a8329ae534896c14dd⟩,
⟨5397,0x7f83ec1be08003fc1f00eb06b030016c09e,8,0x2338450c801110f23024afc96812d2⟩,
⟨5398,0x3e01e80d806602000f807883ac1800b70500264128087,11,0x44888480e92197432cc6850ca021e8443c95a92bf⟩,
⟨5399,0x3fa10007c03c41d60c004c8240112087,15,0x44888480e92197432e487a110f256a4afca1714b1290852b8a4b94af⟩,
⟨5400,0xd646a734819760fe84402000f807883ac1b80da06a830016e09d04d8264082020,37,0xa02141e02604de8fa023ac3604a8b839c06b0391875195161a363e6c87a110f23024b3c90e14d225b0004c6398ef21dfe386c7a81404281450b8a589484295c5170a4b94af⟩,
⟨5391,0x7e83c41d60d504e82040c2041,58,0x25280fa08f65460a8a931d26202a24a6e8c6229da30f061d9511116214102c20afd29884b54a6a150f2302536ca6b94d225b018104a8895312ec004c77900fb1dfe386c7f50ff30a3613b07e004e8156249709330ff9295c52c0a1d14b1293452c8a561497295e3fe863392d2⟩,
⟨5393,0x19a208c02600c2057020808003e005,3,0x129407d047b⟩,
⟨5391,0x3f41d60d504e82040c2041,74,0x21705c30888165040487f707384580617035822da54407d48f9d2a2222c42820a890b082bf4a6212d529a84d789a8931d180e536063114ed29ee53745fe0bf917f0543ca511404295c52b0a588ffa24cc497055890f4221e460496892d2255a536ca6b94d225b04afc95a8c670c0825444a9895012ec004c6398ef201f63bfc70d8fea0a3613b07e004e8⟩,
⟨5401,0x34dd97609404001fa0f907583681ae0bc04d8264128041,29,0x9e0d5e2f0c1ac0cb922d43a8c6c094a21a205028a0214ae295852c48c78fab1f3a4bd08c092d1259e4b480098d1c18e63bc877f8e1b⟩,
⟨5398,0x8943fa10007f83e01e20eb06d035c18009e04d8264128087,25,0xd8124d0545c94a0ea322b454587cd9002232c525ca59142e28745028a5794ac2962443c8c092d025a43470a009484⟩,
⟨5398,0xdebeb2044a10007f83f41f00f107583681ae0c004f027413609904381840aa005,18,0x572013b1a16283c61511751f8c3fdc8c7928d2a2c500496792d229a44b607f98f4a⟩,
⟨5398,0x1bd7d9103f41d609d04c82040c2041,76,0x23fc369c6d591cf19745148a2309bd08e020cc8f589d115c84a5009d915a141e400861511751f8c3fdc8cb118f251a52d0a5714372a2c2fe86310c07187654649a2110f23024ad496892cf25a04b48a6d8c6712a2254c4a80976002631cc77900fb1dfe386c7f50ff309aa3d28a7b94c415122bf496a94d429b0537456492520a3613b07e004e82a1e535ca6912d8⟩,
⟨5398,0xd9103f41d609d04c82040c2041,32,0x294452b88b68c5c1f563e7497a127218763184a76951618144948a7b92d117a8536ca6b94d225b02f80633895112a625487f9851b09d83f00274150f⟩,
⟨5398,0x3f41d609d04c82040c2041,27,0x45b49390fab29443ba8a5714ac231e3e7497a0c6218785398a8b12d1259e4b48633895112a63bfc7f9851b09d83f00274150f⟩,
⟨5399,0xd9184001fa0eb06d03501800bc04f02480fc078,25,0x116d24d0452894a100224e44658a510eea296450e8a5714ac2962463c97a0c6218785398887918125a24b3c96812d2⟩,
⟨5401,0xdd4e9b81f20f7075835c0fc058010007c032005,9,0xd0263a1fdc630915924e443d08879181⟩,
⟨5402,0x3753a6e0fe84001d60d706002d813c07e02c0080032005,15,0x4c7463080d0232c1fdc80110f4221e46042c212d5287452c4a5914ac⟩,
⟨5401,0xdd4ea7049610007e83e41d60d705e027813007e02c0104040005,22,0x958ace137a2f0c8b1915f22945468a8c94a2295c463c97a12cf25a44b604bb058408f6531096a94d4⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨5391,0x1fa0eb04e82040c2041,66,0xa4c8de4213e42d86a307f70d521abc4de835801a0039c06b8085263a2fe8a768c071876546445884ca0a082bb823d858415fa531096a94d41814536092914f729ba545ca8b150f0a363fcc7f510f4221e46049688bd429b6535ca6912d817c0319c302095112a625402760976002631cc77900fb1dfe3f002740e1b⟩,
⟨5398,0x1b22cbb03e01d60d4040818408201d,63,0x49a86c49294280252c89fb13f41ad43b506598cd21d4e0d601760090054c11ec2b100cd1a3c407c54f925225a04b486338c7329882bb857e928a017816102a692d529a85360631095317f4301c96894f712a0283c07a932a29da30eca6d94d712a2004c7790eff1f8013a070d855c0c08534896c14dd⟩,
⟨5401,0x6c8b2901f00f4064029010007c03d01e20eb06e035419a09f04c82440c205a,22,0x8521090248235d06c38cb32a28334875392b5257e004ca6c14dd15122ac4a6b94d225b034686398e1b⟩,
⟨5402,0x6a7023811007e83ac1b80cd04802040c2041,43,0x26f402811c5036829c45030a02073801900480e3806b043d0887921c25b022c427e84ec230203d40098ef201f63bfc7e004e81c3615702a114c425aa5350a87860427da52c4a2e14af251a319c96792d2⟩,
⟨5398,0x6c881fa0f807582040c2041,61,0x9bd238c03e050615192a285468a4b945c29084fe4a5794ae29624a34544922924cc2ac4a8b0a0f01ea4dc0995131d26202fe8a768c0718764b4496792d22438536c633860412a225400098ef201f63bfc7e00e1b29ee535ca6912d815fa15702c2054d0a845310a8784e825aa5350a6c14dd⟩,
⟨5401,0x1bd7d9103f41d609804081840ae041,47,0x52888b514ae216e4528903128d0d5e1fdc4de8b1301ce035807c00cc263a43d08879181259e4b48633860400263bc807d8eff1f80386c2a1150f25e85458265047b29882bb857e928a25aa5350a6c14dd09d0535ca6912d8⟩,
⟨5403,0x1fd08003e41e80f107583601920c0,15,0x3a4876810a9224449048b51497294450b8a5794ae296243d0887920e⟩,
⟨5404,0x1b2207e83ac1aa0c904c02040c2041,55,0x20048ff80d61ab24c64a281326294603d88b50a0f22e0475c9149188251a546c9071206259e4b48633860412ec004c6398ef201f63bfc7e00e1b0a84543c97a1516099411eca620aee25142fe4a76951915122ac457e92d529a85360a6e84e812a0535ca6912d8⟩,
⟨5401,0xd9103f41d60d504c02040c2041,54,0xa4b9513295e3b50946951a2452283c07a93252630041009589bd2a382fe4a769519099411ec96792d218ce18104a800131de403ec77f8e1b29ee2bb8945055c116213f42a114c42a1e13b07e011812a2c2a245588afd25aa5350a6c14dd09d0535ca6912d8⟩,
⟨5402,0x6ea74dd97608003f41f20eb06e03681aa09f04d82640fc01d,40,0x3e042063080640d5e46681ac0cb904c63f387518fcd1330360469a8f3b29645028a0214ae295852c4946918125a24b3c96812d20178004c97a125c1e9834686398ef21dfe386c7ce8fa9⟩,
⟨5404,0xd916b1c2c014c0a5038019806102e01680ae04d0248080018005,7,0x294c4f605ea057a270409709d1⟩,
⟨5401,0x6c881fa0eb06a82040c2041,65,0x14a4280645a86c0920e197426f4a8e0bf927384de89b894ed264a4c9c992132a00d803d85079229162654687d48f9d1a343d30a8c8a891562319c302095312a02dac0098c731de403ec77f8fc01c363028a7b8bd429b6535ca6912d817c04b449450afd0b0815342a114c42a1e13a096a94d429b0537497a1516⟩,
⟨5404,0x3753a9c12584742000f907a03ac1ae09f03f01f0082005,24,0x2563eac57209bd22da458c8b80c5c295a5288a5994b42528407c939131918c24c9899512d025a44b6096a94d4⟩,
⟨5405,0x3753a9c07c83ac1ae0cd04882040c20550208074032005,29,0x1497296a544c94a0ed4203e49c85fc8c6129da032c96812d229ae534896c0c6712a625402c2054d25aa22c427e84ec1f8013a08c094d4⟩,
⟨5398,0x36440fd07582040c2041,65,0xe6321ee50d4a08926d22b249c89ff8ca31b1232cc7538fab08f654746690358141e024007a951c0ac4347854f92522a324bd0a8b05840a9a1570577054215fa4a28a6212d529a83028a6c14f729ba443c8c092d117a8536ca6b94d225b02f80633860412a625484bb001318e63bc807d8eff1f8013a070d950f⟩,
⟨5401,0x1b7d08003fc1f20f407583681ae09b04c81f00f0072,6,0xa51116d2a243eac9390f9d⟩,
⟨5404,0x65d843811c08003f41e20eb066827c132087020808003a005,17,0xd6a19663a9c76a0cd205d80d60153009016264a34a5613f4259e4b482ae00bc⟩,
⟨5405,0x21d08003fc1f20eb06d035013e092,8,0x2528407c9390eea29644b4496812d2⟩,
⟨5395,0x1a9c10e03f41d60cd040818408201d,39,0x544c76a047b2a3818106398bf812a030f04a888b1230213f427614c40b084b54a6a054d29280d600480b13251a52b063392cf25a44ca8a7694e62a2c004c7790eff1f8013a070d80fb⟩,
⟨5395,0xd4e03f41d60d4040818408201d,25,0xfe32a264a34a5614702a3a161094512d529a84b3c9690c6716d63bfc7e0150f1878254463114e62a2c254c2a684e8⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨5395,0x7e83ac1b40d4040818408201d,59,0x48388e2124114025250a2c951d1da816081760358288611ec15300902a24032c2b1151924e42a809298aef256a4b3c90e12d425b2319c4a914e517f02540631095325e830f04a880bc0a9a15a050800f5265453b4a73151600263bc807d8eff1f8013a070d855c0c08306ca6c1513⟩,
⟨5404,0x10007f83f41f20eb06d830013601b,16,0x200445808cd1294296450e8a5614b10a3a3f747ed910f23024b3c96812d2⟩,
⟨5406,0x2000fd07583681aa09e04e026c09801e,12,0x2452284094694d429604b54a0485841f82460496792d2⟩,
⟨5407,0x34dc12807c83c41d60e902080bc048008,5,0x6b8040a1abc8660bc3⟩,
⟨5408,0xcbb07f025011c08003f41f20f1075835409804101d008003a005,32,0x1d9244889209497294645a8a8f874b11621c74a6a006b009a01b41ac0a10054c02408b8125d24522c4c8c4128d21e8443c8c092cf25a44bd02ae00bc⟩,
⟨5407,0x1a6ed2065d83e012808003e41e20eb020807401a005,13,0xec922444904a8f874b0e3a0d600358064009a01b487a110f⟩,
⟨5409,0x1fd08003e41e80f107583541920c0,2,0xa8d9201⟩,
⟨5407,0x6a701fa0eb040818408201d,52,0x206546856a8b13054c547ca6208b125aa26f4a6a118125b053aca72931d017854782a6950f292e52bca90952001ea157027e9344265453b40098ef21dfe386c07d86042a26547063114e612a63f0027612f4187825445fc151612a025d82740c67⟩,
⟨5410,0x7f82000ff075828413e09b,5,0x119a1f9c3f3496812d2⟩,
⟨5411,0x9fc3e014808003c41d60cd030815c092005,9,0xbc3248204d8911099c138648d052609ce⟩,
⟨5412,0x7f82000ff07c83ac16e09f,5,0x119c2028458096812d2⟩,
⟨5395,0x1fa0eb040818408201d,66,0x2e188090f6024303fb911f233426f8911101d2a4648d050911472a482a2850814d82a3e5484a4b94b2295e52b0a90151e1562544c07a84fd0ad015342ae10f4221e460496812d225b218100098ef201f63bfc70d950f17f0254097a132a26884d789b814ed2a383188a730953187854584a889761f8013b02740c67⟩,
⟨225,0x7e83ac1aa0d006682040c2041,53,0x6ae01c2405c22e87b021982f0c69a05b3223e4904a910fc1292e52c8a0514042a4252bca5614b1251a48a48c092cf25a44b500098c731de403ec77f8e1b17f0254097a151c18c453984a98c3c2a2c25444bb0fc009d813a063392d529881508a89950f⟩,
⟨5406,0x3f41d60cf06682040c2041,45,0xcd71cdc3f04a31940a296c52dc94a123a1ac049c892980e12444460496812d224384b646398ef201f63bfc70d8bf812a0547063114e612a630f0a8b095112ec3f0027604e818ce5360a6a12d529881508a89950f⟩,
⟨5407,0x36fa26708c04001fe0f907a03ac1b40d704e026c0f80780390080038005,20,0x15a26f8572116322da528823215122a32386ca6292d425aa53102a10801229445808a383c7⟩,
⟨5406,0x1fa0eb0408184098041,51,0x54907e094b2281452b0a58928d2452494ca8f9147142448d0a8f0a1023024b3c96912d90c0825480098ef201f63bfc70d94e525e84c74a76951c18c453984a98c3c12a225d87e004ec09d0319c60b14cc2a2c5360a6a12d529881508a89950f⟩,
⟨5407,0x6c8c3fe10007e83d81d60da06a82e0124078,10,0x92e928d186452b4a5114b329684b3c969125c⟩,
⟨5407,0x6c8c2000ff07e83ac1b40d505b8270136078,18,0x92e928d22da52c0a511409280e3f04a92151f22c045288c092cf25a43bfc97a0c3c⟩,
⟨225,0x3f41d60d506682040c2041,47,0x4330357112207101ec004c1497137c0d60a5791ff1da84a340709229259e4b4830200131de403ec77f8e1b17f0254098814ed25aa53102a115132a3c451ca8f951c187825d82760c6229cc254ca8b150f1f8013a04a88c67⟩,
⟨5408,0x7f41fa0eb06a82040c2041,46,0x11581d408c802fc69a15221f8226f8a59140a28085484a5614b12302531496a0286002631cc77900fb1dfe386c5fc095025e84c74a76951c18c453984a98c3c2a2c25444bb0fc009d813a063392d529881508a89950f⟩,
⟨5409,0x334811804e02600c20490208070014005,4,0x456075023200bf⟩,
⟨5411,0x67472ec26612587f825010007f83f41f20f1075835419809f04e0264092041,36,0x198c3b6c3d8035803fa08b804f01080dbe392c35713f727d243305e1940228003d6c69a0f742334548887a12d0050c13b00098c731de43bfc7e00e1b203a48d091012d2⟩,
⟨5411,0x19d1cbb099849612808003fc1fa0f907883ac1b00d506602e013e09c04c8250092041,22,0x4f06ae06b02f0c65c8ea722d4360469a14a2280852d0a5b8d1a2a46004c6398ef21dfe3f0070d92f4⟩,
⟨225,0x3f41d60d50408184092041,56,0xbd427402d485070b04548ca9094c525a818105b5828600263bc807d8eff1c362fe04a8131d26884e84a7692d529881508a898a131498488007091472a3e547061e097609d83188a7309532a2c543c7e004e812a254785898f5724ba4a3496792d222e04620a900c67⟩,
⟨225,0x1fa0eb06a82040c2041,37,0x1497294649048b511ff241c26f8070917024ba46209469520228e547c96792d217f0254097a151c18c453984a98c3c2a2c25444bb0fc009d813a063392d529881508a89950f⟩,
⟨225,0xfd07582040c2041,48,0x24e8483890189be29445484a89151924e4494c07094d829a8305896a94cc29881508a89951c263a4bd063114ed18782fe0a7314e52a2c543c0098ef201f6386c96c94c525a8319c4a8895312a025484bb028609d83bfc7e004e8⟩,
⟨251,0x35919d008804001fe0f907883ac1b40d706a0324124020,30,0x186807506b029243d80ed0150648e889112410b084a50a4b951d2964528ca501274241c480c96812d229a44b600098ef22984531070d9272⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨5395,0x4001fe0f907b03c41d60e806d03601a80c004d826412c087,22,0x65c8e921b023b247a5112224823f04a4b951d285c5028a0214a32940529493a10f4221e460477f8f9d⟩,
⟨5395,0xeb06a02040c2041,80,0x19a805784d80a83149232cc09487b00ce8087c111022006b007f40fa822e013c042036f86af21982f0ca898fab08ea04ac06b812f13a226f407d9272153e4948633860412ec0a182760bf912a030ec4a894d829bc31504a98aee15fa4a28988131d26884dc062e8c0a18342f50a6d94d729a44b605f012d11914539800a00131de45308a6212d529ac317807089521dfe3f002740e1b⟩,
⟨5398,0x1d60e906c02040c2041,64,0x2a28447ca4c8ca1196604a43d80f9d06b007f4095822e013c042036f89d10d5e26f4866120e17864604633828609d82fe44a80c3b12a25360a6f128a263a4d109b80c5d181430685ea14db17c04b4464500131de45308a620eff1f80386c5448ab12a262bf496a94d609d0539862f00e112a4535ca6912d8⟩,
⟨5406,0x1d60d104882040c2041,50,0x69a8129025650104e89494293226f4a8a0ed018ce2fe44a80c3b12a25360a6f128a263a4dc062e8c0a18342f50a6d8be025a232280098ef22984531077f8fc01c3649705448ab12a262bf496a94d609d0539862f00e112a4535ca6912d8⟩,
⟨5406,0x3ac1b00d10408184092041,63,0x2924911030d141e01d404c07b00b084488a9114972964528ca50116a1a1c3e747a6012b13a2319c30214de17f2254057e8c5412a64c4098e8c5d181430685ea0be025a23228a7300131de43bfc7e004e81c364994a898c3b29b6535ca6912d812a2545854183582a3c5308a6212d529ac31780708952⟩,
⟨5406,0x1d60d806882040c2041,59,0x4a5080394b228ec3fa8a50054222c603d88b0114a141e451c8fc91f723fe26f4a8f12d025a4319c3020b6b17f22540a6c14de251431504a9932a18ba302860d0bd417c04b440098ef22984531096a94d61dfe3f002740e1b24b84994a898c3b18bc03844a914db29ae534896c0951⟩,
⟨5408,0x1a6e08c03e41d60b902b8080014005,11,0x89c01e847b0d5e3e7485488a31c36531096a83c7⟩,
⟨5398,0xeb06c02040c2041,45,0x1497294649048b5151e2a2c319c5fc895024ca54805448ab12a262bf4a7300131de45308a6212d51dfe3f0070d931d18ba302860d0bd417c04b4461d94db29ae534896c095129ac31780708952050c13b02740604⟩,
⟨225,0x7582040c2041,35,0x26f409592011f522b90a8b151300263bc898e94c218ba531060514d825aa30ec60d14de29ac31780708eff1f8013a04a909511c364b445ea14db29ae534896c0be0⟩,
⟨5395,0x37559d0cbb04601f20eb06c82a41220880240080032005,26,0xa128d9c282635182be00d0228e200475e929d235a4a2892912052406480490209bd29b03228a6f14e629ae534896c0ae4⟩,
⟨5398,0x32ec0e806d830416e0a904f8244114088,9,0x1425282636706780d4618e63bc87928ebd⟩,
⟨5406,0xf907583681b20c905b82c0152087,7,0x37907748d461a10386c9689205⟩,
⟨5408,0x6eaf3a197612504601f20eb06c83241780a90308104032005,31,0x149813411bb237430cc7790c732a3c545880c058401a0451c400929d240a481070d8c4300b4098c01b8493094a2b3c75e91ad06b0021457203c7⟩,
⟨5411,0x19d013389282300e80730320152096048822010e06102c0080032005,24,0x23cc35d08ee0e6327f0511ca088c9002c6509ca118cd2203036702c20d4601a02db08a3880100282b3c75e91ad⟩,
⟨5413,0x6f5f53b9d0cd109282300eb07403701ac0d4068032016e0a904c02440f006102c00e0040005,33,0x13b15602840a8691be23882a40a56945a288403e8a1205841b3854586a312b5259e4870131803708f63af48d694dd18e63bc879594c21c36494ca6c12d9⟩,
⟨5413,0xd37668849411807c83ac1d00d904c0184082005,59,0x3ee87e213f40a8433bc06585841520034006b07f72a4a494c5b08b6624bc49a45b2929d2a4643d08879181257e4b4890e0c4308b60f24a768acf1d7a31cc7790f2b29b026f4a9002ad235a013405d951304c600dc1ac00850d5e03f425292d50206124c23d8ae425b04b64a610e1b⟩,
⟨5414,0x6f5f593a6ecd109282300f9075836416c0a90308104032005,38,0x7dd0fc427e8150867780cb24a616105480b6116cc49789348b6501a0035894e87f7228e43d0887918125a448702498acf25aa3af48d68358010a2b906398ef21e564b64a610e1b⟩,
⟨5415,0x8003d81820bc05c02dc1600a9050027c110087,10,0x8318d941a785094a17943d2876409c8098d46⟩,
⟨5408,0x69bb34424a08c03e41d60d904c0184082005,62,0xa8185b0156017a409d8a1d1432284064c054201962a4092f1269253a200406800fa0b08549c6a3152617f049ec866127c2a4a31cc7790f2b29ba53604de9520055a3af456791ad1c364b6096c80e1188602ec02690a9274253b4a8986af01fa4b541318037094a0d60042810315c8124c23d94c2⟩,
⟨5413,0x35eda9dcd1092c2c011807c83ac1900b705802a413008003081680b003801b008003e005,35,0x1fb88660a0e17f0284053c0a83143a2c4c8ac8ab10bd817c055d8a8a088203e896912d908b60f2405d847b09d82dac6a30c731de43bfc7e014c21c365374a6c0801⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨5413,0xd3766882300f9075836416e0b004c0184082005,74,0xa4c145d223a43309720a0c24442fe08eb12340f3a2c4c5500a12142022c42e202680198032c07a84fd0ab815087f505842a4a200407514dd29b026f4a8f10f4221e460496792d025a4487096c00e100b44ca89af13a129da544c35780fd04c600dc2528358010a040c572049308f613b04bb0aef15fa4b6494512d518e63bc877f8fc02a40530870d83c7⟩,
⟨5414,0x33a19a2125850010004101c00c0040017,9,0xfea0a8416102ae04400b88173c2760976⟩,
⟨5395,0x34dd9a208c03e41d60d904c0184082005,41,0xcb1510150890192011fd426f42c214d801a003a806b07f72a4a1ec0a930afd2a404d78a7695130d5e4b5487a110f23024b6007083c90176040c07e8358010a530813180370926129423d8ae4⟩,
⟨5408,0x92c1b609f,3,0x14747e004ec⟩,
⟨5413,0x6f5f59211807583801b609f048821c0f00580208080032005,22,0x8308dd2a1a52b4a090a8a19e0113806b114710024a748d6952025b20f2405d84a504d60168a6e8afc⟩,
⟨5416,0x6f5f59224a08c03ac1d00e006482c013c08703c01680b00410140080032005,25,0x10611ba5434a588de41a8c1ab82c20a8a089c034006b114710024a748d68e1b079202ec252826b00b4537479592d9⟩,
⟨5416,0x3757ac9cd104601f20eb07403801ac0d406482c00c205802080a0032005,49,0x14991bc8427c9720d4617f01d0439300d60e162a2045905c40b7609a006584fd0ab8150835714c90a364a284bb0fc009d854a0887918101c2016825294dd26bc2bf0a928c731de43cac70d925325b253b41ac00852984124c62183c7⟩,
⟨5417,0x19a212585001b608002080e0060020,7,0x15702a105c40a3625d87e004ec⟩,
⟨5395,0x19a208c03e41d60d904c0184082005,39,0x161006806ae10023af494e91ad2a521ec0a94152518e63bc8929935e1e5648149019201240853b4a6c09be29ac5350a89835801fa040c04284a5092611ec70d92d901c2310c57214c2⟩,
⟨5413,0x35939a212503ac1c009903c01840b004902080c004001f,30,0x1ac03a619be50102f60542296216c02a2950d2a0616502c600e1235a451c4048801253a53749af13a129da53786398ef21e564b64a610e1b⟩,
⟨5416,0x1b23d37e7441d60c105882000c205802480e0022005,9,0x10a217f01ab810d004100a00e985f007b0⟩,
⟨5418,0xd64e9bf34424a07583801900b104f02640f006102c0104040005,24,0x2382fec3570ec61d7a0d60a9405842a4a26f807094c2235a2024400929d29ba303060d92d1268853b4a6f07b0⟩,
⟨5413,0xd64e6884940eb070036c1a80c804c81e00c205802080c004001f,37,0x9bd142046f88e20a1615063ff4a2e14430bd817c02a114af295c16c02a2950d2a063178a9285940b184ad4967921c25b003848d691471012200494e94dd26bc4e84a7694de⟩,
⟨5418,0xd64e6884940eb070032016209e04c81e00c2058020808003c005,3,0x4b542c2152a⟩,
⟨5416,0xd64e7472ec0eb064030416206102c0104070005,17,0x11c17f61ab87630ebd06b054a04df12d501c253746060c1b25a24d10a7694de⟩,
⟨5419,0xd6489281d60e006d82c413e09104382000f006102c0124040005,28,0x156626aca8681360bd817aca5689e3138e50485fd8cf01d8c4ad495f92d9235a451c94e94dd26e04e84a7694de29d4303060d92d1⟩,
⟨5419,0x35939a212503ac1c00db05f02c414009f04b02000f006102c0124040005,28,0x1f7650487e20e63163c2c4c022832d0bd817ac0280075074c0d60a9592d224384c409d094ed29bc31cc7790f2b25b2530870d87b0⟩,
⟨5420,0x1b23cd105802200eb070036c1820be050027c12c08003c01840b00500180080022005,16,0xa8415a47e2150d1f7652b4a090e63065a2c7858980750bd817ac969121c⟩,
⟨5420,0x3647a9dcd109282c011007583801b60be050027c12c08704001e00c20580180080022005,15,0x5188a0a0a471a76335c80d8a4a075a2a0ca9612d0243846b48a3929d⟩,
⟨5413,0xd64e6884940eb070036c1a80c805882640f006102c0104040005,55,0x498a8694f90cd252b431201110df80420a090bfb0d5033c076303582a5822c44de89be2a5654a8a9285c112de25a03d80be023024ad495f92d801c246b4404880129ba4c409a2135e274253b4a6f14ea1818306c9688d1b18e63bc879592d92984386c8a3929d⟩,
⟨5418,0xdb06082dc1600ac04f8264122087,10,0x6c28d7028025044a098cf019a4346c6598ea8⟩,
⟨5419,0x6c8c4942210b004701f20eb070036c1a80c404f027010006102c008003a014,23,0x3f947dd8e33163c2a0c17605f00bd60aa42b491b62a1a5430a56947128b450188c092cf25a4487062191ad⟩,
⟨5420,0x1b24d6483801ac0d404001fc0fa06102c008003a005,8,0x158217c0548056901ee4e84a7694de⟩,
⟨5375,0x1ac912508941f20eb07003581a80c8058027013209104382000c2058026008003a005,50,0x52b94ff0bd83b5054191201806423c8b7086e204e46e862f152c18c44558a599495287854ac7aa0f582388328069514a22908510ca0092b5257e4b3c9680f9d1002537499513a129da53786598ea82a54494c96c9147253a46b487a00bc⟩,
⟨5375,0x1ac9cd109281f20eb07003581a80c804e026412206102c0104040005,27,0x3188a9611562a1a52d0a5714ff01ea15702a100e1235a451c94e94dd265453b4a6f0c731de43caca610e1b2a4a494c96c8c43⟩,
⟨5419,0x32016007583801980c8058028013c091044021c10007f0308160098020,14,0x6ba0cd4150627d02f605860b60161096a89bd29a82840a6912d8⟩,
⟨5375,0xd64e6884940f907583801ac0d4064026412206102c0104040005,46,0x96a8584137c16c04e085f00bd62884a958e3f18c45434713115627ee52b4a0614b2280450009ff8cdf1e943fc8a7f952a1d5032cc87a00e1235a451c94e94dd274253b4a6f0c731de43caca610e1b2a4a494c96c8c43⟩,
⟨5418,0xdd5ec8c1f20eb06082dc16009d04c821c0f8037,18,0x4358f37204e41606959440296246e897a150d18bc43d095a8c431f3a3e387f90f4a⟩,
⟨5419,0x6b274820eb070032010007f03e81840b405802b00f0040011,15,0x22c44df08c1074c23582f58ab015662a288c092d927424f50a7694de⟩,
⟨5419,0x1ac9075838019007f03e81840b405802080dc040011,22,0x4df03a6116217b045c8ac1108054ac1ce05c5103643d0887918101c220249af13a127b653b4a6f08dd⟩,
⟨5419,0xd6489281f20eb070032016009d04c821c0c205a02c0104040011,17,0x1440296e40a08ab11bb18c454aca950ff21f1c3e748d68801228e4a74a6e94de⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨5375,0x6b2734424a07c83ac1c00d606a032013206102c0104040005,47,0x2a0c8900bf80bd8525c1b70ac1295e206c8dd0a902a1a540c62f05620552024003200bc0a8454ac1ac14ff2a4a4b3c96800e1188646b48a3880910024a74a6e8afc24a64ca89af13a129da53786398ef21e564b64a610e1b⟩,
⟨5375,0x35939a212503e41d60e006b03501900990308160082005,60,0x2341ab85bd10ad119c2fe050814f0137c535071f92d52a1a38982be1497295a5030a08940228004ffc66f8f4a0eca15081ac05870c0617f02a9037a0c021888a7f8c7329d44f509a20ef2181853b49298f2b18365378a6e8e1b256a4afc96892d901c2310ca6111ad228e2024400929d⟩,
⟨5413,0x674334424a07583801ac0d404c8184082021,24,0x1f883ba830f93ff19a4337c63990181de416103bf854206b0161c2fe055206f4188870d92d1298446b48a3929d⟩,
⟨5420,0xdd583f00c204101f00e0060020,4,0xb8a4d7862f14ed⟩,
⟨5421,0x6ea41fc0fc07002000f806102c014004001f,5,0x5ec274216c062e8c54⟩,
⟨5421,0x6b233440f907583801b60c105b827413209104382000c205802480dc040005,48,0x215a2fe43578a2702320b1460d137826e253b49ce139b274217ac584152d025c27045078e3f05d846d871311560af8525ca56940c29645044a01140027fe337c6598be025aa5350a6c0f8e1fe43d2868d8afc2518535ca6912d8⟩,
⟨5422,0x75838010007d030816009a04901e0080022005,19,0x2dc411088ce18344db09e794ed273a4e709d085eb144204b85f014d729a44b601d30050⟩,
⟨5423,0xd3705841f20eb06082dc14009904382000b0050024810407c03c01b8080022005,19,0x52588568d2a17f21abc1cc87b00232170860d135d29da4e809d08be029ae534896c0809⟩,
⟨5422,0x1ac807c83ac1c00db06a03201820b704e826410e07d0308160082037010007c022005,42,0x5fc122207322830a9611c429cc5168a210a89147a16ac58f0aaa149217b02f585862a5e3fd4507952e11ba318095a92cf2438535ca6900e11f3a2024a6a0f8e1e94346c57e03a6137a536096c0594⟩,
⟨2621,0x359016007c83ac1c00db06a03201820b704e826412008703e01840b0041010007c022008,48,0x35e2fe4988122218ba317850605e3236c471071d02ec151252b4a2d144227d23898a818a3d147816ac2d80b1e162629242f605eb0b0c43d095a92cf243803846218f9d1f1c3fc87a50d1b15f84a30a6b94d2074c26f4a6c12d8⟩,
⟨2621,0x1ac807c83ac1c00db06a03201820b704e82641200870308160082037010007c022005,23,0xc2c03a827b0f221cb4285130d2a5e4e789cd8a3d2a5c16505f000e100b453507c703a600a026f4a6c12d8⟩,
⟨5422,0x10e83f81d60e006b035019a0be05e02dc14009f04e826412c090,15,0x5004650140d19643cb872f8fc41dd43c2c63c110f25a23d28a089476⟩,
⟨2621,0xd64092843a0f9075836413a099048021c0c201f,22,0x51e8eea0024342096891ad15c83e944009147253a54947d58fa91f5a24dc1ac14c229884b54a6a14d8⟩,
⟨5422,0x1ac812508741f20eb06c833417c09d04c8258120061,35,0x17b4a730c741904322851e85842a5c443c2740ae41f1c3fc8a928fab1f5224dc1d303582984531096a94d4137a53607d292d828224fb88ab14b2228e4a747d691ad⟩,
⟨2621,0xd64092843a0f9075836419a09d04c8258120061,18,0x51e8c6d0b0830cc80c09752a5c386c6218937228e4a747d68f8e235a4b54a6a14d8⟩,
⟨5422,0x34dc24a0ce06601d60dc05b82741320610248080022008,35,0x2e94a7694e926202de40d686e507101b9004e86af1a1431cc0098ef205d83bfc7138f2f1c364ad495f94db29ae534896c09371f1c3fc88d68f4a2984531096a83a6⟩,
⟨2621,0x6b204940f9075836419a09d04c8258120061,35,0x53b4a7313a124a417ac7fa8b132a5c098c6c2940b27fe28f4a6b94d2235a13a05721147253a54947d58fa91f5a24dc1d303582984531096a94d4137a53607d292d8⟩,
⟨5423,0x3756198075838016e0a004c825010006102e014006e020,26,0x2d80c620b044660a6114b41de421904328f6e18de31cc7968d0b1df22c7857205ee0bd6386c96812d225a83e6c9d094ed⟩,
⟨5424,0xdd586601d60d806b035016e0a004d826412806101f00dc04001a,28,0xb60318820b11980b043f6ca610eed29683bc843208651edc116c6380c6f18e63cb46858e1b25a24b4096912d41f364cc4a768eff⟩,
⟨5419,0xdd589284380eb07003581a80b704e82641200890308140040011,41,0x10ad18d62fe0a9594dd147a47c83d00dc91b8c2b90a98079507321ec00d6826327c451a8a4a1310274253b428f8f2f05d838ec7138b132a5e200494e84e8126e4ffca058f4a1f1c3fc88d693e8⟩,
⟨5424,0x1bab0cc03ac1c00d606a02dc14009b04c8250110080030814006e020,29,0xc620b6046602c10fdb298417b077694b41de42b9043208651edc31c06378c731b0436006500e1b25a24b4096912d41f364e84a768eff⟩,
⟨5419,0x375624a10e03ac1c00d606a02dc13a09904801840a0020,38,0x2089be15c81ab896a8cba1a163428a620c73002653081ab83582a56098ca980eff1e5e2c4ca978be01c36530ca6292d41e944ffca058f9b09d03e387f911ad1012200494e8937⟩,
⟨5424,0xdd509284380eb07003581a80b704e8264120061,28,0x23e428f465d0d0b1940346c6450e3b29843898a62125225aa5378a7314d629ae534896c0f4a27d04ffca05946a1f363e387f911ad⟩,
⟨5425,0x9284380f907583801ac0d4064026412006102c0144022005,19,0x5310a7f92d5140e26f81d583a621e84b3c90e14d225b04fa0a2c893723884ad4a208a83⟩,
⟨5425,0x375624a10e03ac1c00d906b035016e09d04c821c0c2020,33,0xa0c1fea284092989c129b026f8a6a12d5298853081ac1531150647c8a9592cf24384b64a2c946a15c8004866f91c4256a510465d0ca01f1c46b47a513ff⟩,
⟨5426,0x1a6f06603200c2051,4,0x138228404df14d4⟩,
⟨5427,0xe603ac1a00cd062027413604c,5,0xe4914182804967921c⟩,
⟨5422,0x34dc24a10e03ac1b80c805b827413209004381840a0020,26,0xa6f14ed29b04c404de81ad2a5c0e201ac14c229881abc96a92d8126e0bb0713940b1fe434281318ca01f1c46b47a513ff⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨5428,0x9284380eb070035019009d04c824010e06102e81600a0020,30,0x9468c5e105e2acc61e0fab15925374a9594d829ac5350a970d0b256a4b4496792d225b23d289ff94ac126e3e707c711ad1002451c94e8b13⟩,
⟨5429,0x9284380eb070035019009d04c824812006102e81600a0020,30,0x417928d2a1a31785598ac929ba54aca6c14d629a84b54a6214c21de431cca9a0e1b256a4b4496792d225b252b049b91ad1002451c94e8b13⟩,
⟨5429,0x12508701d60e006402dc13a09b04c824010c06102e81600a0020,44,0x105a301c8cd115618c440605608fcb15142bc458f1260156217b0a9a8be023024b4496812d225b246b42740937280e52d06378c18274253b4a6b14e529ba5360a6a12d5298853087790c731c363bfc400929d⟩,
⟨5430,0xd6487f01d60c103081740b2049,6,0xa868ab313ac273896c94dd⟩,
⟨5431,0x1b7ed9186602200e106883341700a004c82500c2049020808002200c,6,0xd7826317f636089130b61⟩,
⟨5429,0x12508701d60dc068832013a09904802180c2020,43,0x54d8a9a952f228e200494e953726205374a7694d8137c5358a6a12d5298853081ab8ef225a631cc70d92d92986531496a13ff295813a049b8f9c1dfe3cbc1760e3b1c4e502c7a50f8e1fe446b49f40a83⟩,
⟨5422,0x9284380eb06e034419009d04c82400c2020,43,0x317841d918a180e2a28578925f1a682ac42f614e52a684f1c9d094dd2a5e53b4a6c0c1829ac5350a97114710024a745b08ae41a1654d454192d1259e4b4896c8f4a27fe52b027409371f383e387f911ad⟩,
⟨5422,0x49421c075837019009d04c82400c2020,59,0x2fec0d791b22620537481794ed29b04a744df14d629a8451c96a8f751edc53107e594c2280e0d5c77912d318de31cc1318f2d1a1636088eb1260238854cca970a361c760bb077f8e271e5e460470d92b525b2530ca6292d41e944fa09ff940b28825164a3e09371f383e387f911ad⟩,
⟨5423,0x10e02f01580a004e8268128090,5,0xe3a1c483cb89f4140b⟩,
⟨5428,0x3f810007e83ac19a09d,4,0x1fee4a3496792d2⟩,
⟨5429,0x9984960fa078834419a08d,4,0x246828489110a2b⟩,
⟨5431,0x3649ac906d0364192060,4,0x24a648089000b49⟩,
⟨5432,0x1a9c0a403ac190090034016009a005,8,0x29840d60a6200a925aa26f4a6a12d8⟩,
⟨5433,0x1a6e12584a01d60b60540278120068,23,0x4200fe8013071408fc4588ef206b01410a6106d50b0853103fb86af25aa43d088791811c3613b077f8fc0⟩,
⟨5434,0x1ac9cbb09984960eb04801a00b0049,26,0xa7c899d026004d811003a514982848054805000263bc81ac0be01c364ad49690eff1f8053746060c1b25a24dc0a7694de⟩,
⟨5435,0x19d008c027813005802080e0052005,3,0x3f430714c4⟩,
⟨5436,0x8c01f20f206d0364132092,3,0x3bbc7d48fab⟩,
⟨5437,0xcd1046013005801c007c028008,4,0x870070c0ed047b⟩,
⟨5438,0xce804641d60d9014808403e019,21,0x6e7137a2b3861d8b4324ea4a285a409370930121ca6d94d729a44b6057214e629b05378a76931d⟩,
⟨5439,0x2320eb06401e40b0029,8,0xdce26f456712d829b05378a76931d⟩,
⟨5440,0x1b5007581e40d2029,9,0xb790dee1bd095a92bf29b6535ca6912d8⟩,
⟨841,0x334411907583681b209d03c816808003a014809003200a,66,0x724928d198c52b49fc9495293244801a48ed017f21adc13d833f06b03174330038a0f6013480fa81fd2a802d0ca9f90f4221e4b3c96812d20ada2b9038002271c36126c98b934126904c689e2931b19145398a610c0a18342f50a6d8be029d24b9c96894d729a44b6049a12d71f8024dc458918129ac53b498e83c7⟩,
⟨5439,0x11907583200b0029,15,0x2dbc37206e5137a2b385f013171834535ca6912d829b05378a76931d⟩,
⟨219,0x12504641c006a034819405202000f8064010005,30,0x284814d04f60f941c402df01b607cc00d014613262e2800a005a0176126c98c132b26084c5c8d684390b2807d8400929d02104d0498d0937⟩,
⟨326,0x4641d606402080e006e0290120058014008,22,0x13d81e10d6c2de41000be0256a4afca6d9317183453a497394ed263a4b44a6b94d225b007d89a0931a⟩,
⟨326,0x19d008c83e41d60d904f00a4032005,55,0x3174a8300b3028e1ad83c881fd01b62e1c0a301f60b2810e48a38801253a13a08d68937251449485a51203240248109030014021002ec1138e1b00b4126c98b934126344e7498c94e618143068a76931d17a8536ca6b94d225b02f80968953e0b0854fc57203c7⟩,
⟨5438,0x33a0119075836413a07903300a4032005,45,0x3490f20142857e928a07ca31083338673111422045ca015916de2f8000a0ae4298802ec98c1338262e4f1498d8c1a0cc007d40fe954029d24b9ca76931d25a2535ca6912d802104d0498d049b044e386c02d03c7⟩,
⟨326,0xce803ac1b209e04e8260052005,51,0xd24a878b430a08317457e928a1f8013b06120c4211122b34400820b040e54f8aa00c3b028c54fca748c0a25ce3068a7313c5268253b498d931a263a54f424d8227017611ec2c214c41c364b445ea14db29ae534896c0be000b42b9008403c7⟩,
⟨841,0x674438010007582f01600a002000e806c02e,9,0x102922921d0445388b2221e4604a648937⟩,
⟨5391,0x19d107582c014009d03c81d80d005802000e006c02e,27,0x40a48a48742126c1c70385872c06925100a58918f1fe631786120c2a18ce222456690f4221e4b3c96913c729da535896a8937⟩,
⟨5438,0x19d107583681b20b0050027410207802000d805c02c,33,0xb5818c430105a39156295a3bc4a59143c287624948b88ff20e8424d838e070b21e8443c96892cf25a4535860c0f2b25b2539461e14dd29b0535096a8c67⟩,
⟨5438,0xce883ac1b40d9050027410207802000e006c03101700a4010005,18,0xa2014990692010c7f90bf8114e1adc396153e18ce2b903d80c3c29ba5360a6a12d5⟩,
⟨841,0x67441f20eb05002740b004001d00e006c03101700a4010005,17,0x144029320d2402191b717f01adc7f9070b114e22c88c094dd29b0535096a87b0⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨841,0x19d1075836414009d034019c0800380148078010005,45,0x1440296e24948ab11bb22e23fc86310742126c23d838e070b0a1e142c39603492a7c30f0a8784f01f8013b049b90f4221e4b502b68ae429ba5360a6a13db0cc01ec00fe820b0cb619bc0fa8108268853b4a6b12d5⟩,
⟨841,0xce883ac1b209d034019c0700290108078032005,44,0x29283bc42780043253c30f07e004ec17f02b345a38b4d0d9c17ec249834904164b4496a056d29ba3caca6c14d425b24f1c311044b038602ec98e8ae403ea1ec00fe82271c360168084134429da535896a83c7⟩,
⟨5365,0x67441d60d90340198082038014809004201e00e0064028008,34,0x5778a9e0a1a13c05568b9a1f8013b0a7a8b47169a22c82fc84930418460496a12d929985374a6c14d403fa112c0e1931d15c807d49a214ed29ac2dd85f012d5⟩,
⟨5391,0x3649ac907c83841b40d9,3,0x494c934925e⟩,
⟨5438,0x1a6f133092c1d606803281840b004901c00a4010005,11,0x284852609c1044004c00208be025a44dc0a7694d6⟩,
⟨5438,0x1a6f133092c1f20eb06d03640d006501c00a4010005,11,0x494c9019201137c54f85a3950f25b22b90a6c14d4⟩,
⟨841,0x33a39a2075836413a09803400e0052005,48,0x267a4f000ac87d208901160616088a11022e6861e153e09e03f00276093729ea2dd81a48660089607f40fa953d0386089c05d80fd08f62f8070d92d40ada005002d0ae402105330a6e94d829a84c749a213c729da535896a83c7⟩,
⟨5365,0x12584600b003800f8064010005,2,0xe400bb⟩,
⟨5438,0x1af6d4e83ac1b20d0058028013a091043819408a005,8,0x13f6497471f8aa0142004d009994d8⟩,
⟨5438,0x75836413c09d04c01a00cc04001c00a4010005,50,0x207012d003e54f8758004206b0084039382df07061c2c63987b00cc03bc80fe81f5008c386ca6b94d225b02b900840f2b29b0535098e934429da53585bb0be025aa2bbc28392d90a3622c88c088a70a0813b07e009370b040d2496a0146⟩,
⟨5441,0x1b52d7b6b241b20c903a81a80cc065,6,0x9008aa018782ab45cd14dd⟩,
⟨5442,0x69bf4859ff07583641aa0c906082800e80680308168080029,25,0x115212541ff46310c5e18ce20f05ab0b550dde30f0545125f24022ac45f012cf25a44b64a6e94d829a84f1ca7694d6⟩,
⟨5443,0x690b3a20eb06c832418209d048821c0e806d034016808804001880a4028005,27,0x3b344fd8e3f162628401fd813b1540550838e07270f6043d057214ed29ac2bbc758153729b0535096a851b1f8013b049b92d9⟩,
⟨5444,0x1a6f07583681b20d4064830413a09104381d00d005a02200a4028005,26,0x76309fb17f03b3471f8b510dde2c4c5080c3c07f604ec9018aa024a62f8057214ed29ac53745778eb02a6e5360a6a12d9⟩,
⟨5438,0x3ac1b209e04e82600d006602000e0052005,59,0xfa80ac072e10781c7061e0a8a2a84480455895440222550c096954118e654dc7790eb0137c11e402b00550498014402b953e114e22c8577851b0a08141c7e004ec126e43d08c08e1b298a005008414cc29ba3caca6c14d425b24d109e394ed29ac16081a492d416ec2f8096a8146⟩,
⟨5441,0x1ac907583641aa0c903a0104070029,9,0x6dd18780384900953725b22b90a6e9260⟩,
⟨5442,0xd3783ac13a07c03c01a00b004902080e0052005,29,0x14ad292a301089007b025c82a0c0fe8bf8008208b808e0be025a24b3c96812d200b4042060c134429da539461e14dd29b0535062f14d6⟩,
⟨5443,0x19d1075836413a09803a81a00cc04101c00a403e005,59,0x11e41138358003e38fc1760a06142051705418a16295e17b02f8118a0b5603842c38ffd168e2a409299204240648044df15421fe6317861e0b95155a26545cd0c2a081c386c96792d224384b64a6292d400b42b9008414cc29ba5360a6a13a116ec2f8004f134429da535896a83c7⟩,
⟨5445,0x1a6f07583a01820b704001f00f006d030814407c01f,22,0x5fd8a7e248223c4a4b8c2e0b6052bc8aa91ba2a04543462f14d527b653b4a6b0c3c29ba5360a6a0a83⟩,
⟨5446,0xce883ac18209803e81b40ca06102080dc05201f,18,0x3a608b20e381ae036607370b18318087a110f23025374a6c14d426bc53b4a6b12d5⟩,
⟨5445,0xce883ac1d00e006d82600f007403401940b0041014807c012005,27,0x17b02d815452a0455182ca114710024a748d68478025a089c02b8e1b25a80168a6c14d4274253b4a6b058701c22d1c96a83c7⟩,
⟨66,0x67441d60d9064827413007803a01a00ca04101c00a403e005,52,0x295a52546020215223646dc0210358235a2fe023c847811641b383d801a2041807f4aa28587168e494c9021205240630f05f011811c364b4496792d025a44b64a6292d400b42b900840c18263a5394a6e809e268853b4a6b154129b0535096a83c7⟩,
⟨66,0x33a20eb06c832413a09803a01a00ca04101c00a403e005,27,0x52c894a14ac250840006311537168e30b84b0095118ce317844089421286010896812d225b22b90a6c14d4278e53b4a6b12d5⟩,
⟨533,0x34de27e07883ac0f207403401940b004902080e0062027,16,0x222e48808d68b470ce61e7862f0939110225084a192d2278e53b4a6b07b0⟩,
⟨66,0x1d60d904f027413006803300e0052005,40,0xa083f0027611ad0080550861e02151164293010601fd03ea2fe01100130045c04704df00422a8654f85bb0be023020168572010829ba5360a6a134426e053b4a6b12d50b040d240a312d4⟩,
⟨533,0x33a20f907582600fa074034019c0b004902080e0052005,23,0x13b01ea91ad017a010010f88b20cda08300fe81f5045c460402d010829ba5360a6a134426e053b4a6b12d5⟩,
⟨5438,0x92c1b609d,3,0x146c7e004ec⟩,
⟨533,0x33a20f9075836413a09803e81d00d006702080e0052005,28,0x11641c2c36686b60d701890400929d235a54f89299204240655044df021518c0460496c8ae402105374a6c14d4268853b4a6b12d5⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨533,0x75836413c09d04c01e00e806802080e0052005,52,0x204e3ac043707b006b0455431201012880451c40091ba22e252c494e91ad2314161ca9f0ffd168e494c9021205240655044df12f41fe6550862f021518784b3c96912d915c80420a6e94d829a84c742c1034925a8010804f134429da535896a8146⟩,
⟨533,0x3ac1b209e04e82600e806802080e0052005,22,0x4df153700aa54f81058951110622244a1021525b22b9008414d829a84d109e394ed29ac4b540a30042⟩,
⟨5441,0x69bc4960eb06c830413a09803c81d00d006702d00e0052005,31,0x31cc779154408f226f85588056044e015402880571514082c56208891c36531496a005a15c8042079594d829a84b649a213c729da5358a9f03c7⟩,
⟨5443,0x3649ac907c83681b20c9,3,0x494c9019201⟩,
⟨533,0x1d60d904f027413007403400e0052005,39,0x293050908011386270408d0041045c26f8aa18b472a1e30f0aa088a70a08141ca9f0fc009d824dc10a8be025a44b6402d0ae429ba5360a6a134429da535896a85820692051896a0042⟩,
⟨5441,0x34de24b07c83ac1b40d903380e0052005,22,0x5260a121002270c4e0811a008208b84df0b472a86543c5f012d225b2016857214d829a84d10a7694d6⟩,
⟨5444,0xd3787c03d00f8075832010206802c00e0052005,22,0x5fc12410f482a0c0fe8041045c42404df0be0256a4afc02d070002105374a6c14d4268853b4a6b0c67⟩,
⟨5445,0x1f009404001e20eb06481e40d006701c00a4048008,7,0x47fc88f88010f60081c0fe92d2⟩,
⟨5441,0x19d112583ac1b209d04c01d40d006701c00a403e005,45,0x11201d8c3b4002b1545114e2fe04a88b512a6e5510a4b9484295e52b87fd0aa018bc319c5578c2410fe30f0aa08aef0a08141ca9f0fc009d84b3c96812d225b2531496a0ae402105374a6c14d4268853b4a6b12d5⟩,
⟨5444,0x12504a0102079034019c052024,6,0x31208010f3c310849b91ad⟩,
⟨5445,0x3649ac907083681b20c9,3,0x494c9011200⟩,
⟨5444,0x3649a6f12503640f206803380e0052005,19,0x1544df020b2a8a4a7457e080110fe2b3436d154415c80420a6c14d426884f1ca7694d6⟩,
⟨64,0x19d1075830413a09803c01a00b004902080e0052005,17,0x8b2008008300fe9542045c460402d0108268853b4a6b0c3c29ba5360a6a12d5⟩,
⟨66,0xeb06c827813a09803400e0052005,54,0x8db14ad04ac525445911201da046dc3858bf80d6c1ae03d803580b6807d431201010b28196c4008587253a2d1c90209be008030f0aa2009e235a24dcaa08215008416081a49181259e4b4096a12d915c80420a6e94d829a84c749a2135e29da535896a8146⟩,
⟨533,0x133092c3e019008003c41d60b00500274122087,8,0x2468488076b0cec22404b3c96812d2⟩,
⟨598,0x34859d107581c4062029,3,0x1c2c35b86b9⟩,
⟨841,0x1a42ce889984960f9075830417009d048821c062029,16,0x42a525c9fc143e287e40a48db8bf804ac1ec0a6e94d829a84b547f90eb0⟩,
⟨66,0x75836413c09d04c01a0052005,46,0x5260a121386270408b03492a7426f85a388a71164550ca87850418e611b8a9f0fc009d83bc82c10c3c100224dc23c847b0dc01b5436f849b114601085f011811c364b48a6292d415c8537479594d829a84b540a312d9⟩,
⟨841,0x1a6f03501a4092029,3,0x2dd837206e5⟩,
⟨5441,0x6b242c00f107583a01c00c105b82000f8078030816004001f,11,0x2a0c92085ec292e16c0a5795022a1a46dc61e14dd⟩,
⟨66,0x3ac1b209e04e8260052005,49,0x70b11641ad835c06cd0b8a3180aa085870b2816088a3880101c2544c36f929d235a24dca9f0b472a8648104df034918782fe037f06f8178601089d0935e263a5374a7694d829ac535096a94cc028c2f808c092b5257e4b5096c8ae4⟩,
⟨326,0x2000f107583a01820be05e02e01600a0,4,0x288052648139122⟩,
⟨5441,0xd3789281d60d906482f014009f04c01a4052005,51,0x1cb438585c211640de81c603580cd6196023c811201c03b183d801462988451c40080e12a264a7480c0b47240845c48db8c3c17f01bf89af1344263a5374a7514ed29b01be0a6a94d629a82f808c092b5257e531496a0ae4235a1b7c49b8bc3⟩,
⟨5446,0x1bd7ce8092813005801800a4010005,14,0x5a6844b093007cc0e180fd26884c7408406df126e02ec23d94c4⟩,
⟨322,0x33a024a075836419209803480c0052005,36,0x28407cc5c5134104004c6824c15131690481061d954029d24b9c60d14e629da55185f012d129b6535ca6912d800282b9008406df126e02ec113847b2988386c02d03c7⟩,
⟨322,0x9281d60d906482f014009f04c01a4052005,40,0x27f235d0a4c8cd2196a3b40369088c19142fe497394e629da4c741ac003e071017f036887b00284089c23d94c229884b54aa08be01c364b44a6d94d729a44b6002d0ae4235a1b7c49b83c7⟩,
⟨1746,0x1a6f06401a80d2029,2,0x4df0349⟩,
⟨322,0x4940eb06c82f014009f04c01a4052005,38,0x3730bf9137a3b28a6c0b4829bc5398809914929da451caa30b4d0bf8182824c022701fa11eca6212d50da454fc0a10bc317c0386c96794d729a44b6002d0ae4235a1b7c49b83c7⟩,
⟨5441,0xce804601d60d904e8260052005,53,0x14161f7e40802bd0ffc1f8849d461d8acd169032289e214e620264d04a76845a228e0814aa30b4d08b617f030506090930070c07e92d22438536ca6b94d225b02b9008405b30dbe24dc0a10ff2235a3fa07f50042298402ec113847b2988386c02d03c7⟩,
⟨5441,0x67401d60d904e8260052005,43,0x4fe4a4c8d74223e3b404460bf919a432d436707b006b032280fe809e29cc4d04a76953f26344c74aa0822708f65308a620be01c36535ca6912d800b42b9008406df126e05087f911ad1fd03fa802103c7⟩,
⟨5447,0x8c02280b00380148080032005,4,0x6e089c02d03c7⟩,
⟨5448,0x19d107583241820a004f82600b004101880a4020005,36,0x27f252646ba111f19a432d47680c7306b03bc823c954723701b30459070b17f017f035b06b80d9c1ec08c08e1b298a4b5036f94dd1e565360a6a12d9263a53b4a6b12d5⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨5449,0xc803c41920c1050024411c088,3,0x35d07680ec6⟩,
⟨5450,0x12508c41b20c9058029814009f048822010e006,9,0xd1d02c8451c8f0129d1ae8333066913f9⟩,
⟨5451,0x9284620d9068832414c09f047022010e006,6,0x8a38d1d253a05908fd11e0⟩,
⟨5452,0x34de24a0cf03ac1c00be050027c11c087038816009a020,12,0x163c33442f611471432038494e8b47126e4e84a7694d6⟩,
⟨5452,0x1a6f11883ac1b20c9053027c13a091044021c040006,26,0x73210201f885514aa60a101c7e35a8aa5896f2a942fecaa4941627f24b645720fe8126e46b47f514d529ba5360a6a0cd2⟩,
⟨5453,0xdd5ec8c3f80eb07083641920c104e81a0082038,11,0x250c62f0c3c200021e490212b525a22b909e394ed⟩,
⟨5452,0xda969bc1d60d9064827c13a091044021c0d0030014809c040006,25,0x5c52a1a19ac36091471002038494e8b472a9a52c4aa612b5257e46b436f89371fd45374a6c14d426bc53b4a6b0674⟩,
⟨5454,0xda969bc4941fc075836419209d04001a0078030014809c048014,23,0x2e54a868b7607d41b043120669228e200494e954d17c04ad495f91ad0dbe24dca6e94d829a84d10a7694d6⟩,
⟨5455,0x69bc4940eb07002000e206802680c0052024,17,0x14f90c481dc44008a19253a2d1c5f012b529aa5374a6c14d426884ee8a7694d6⟩,
⟨5448,0x3ac1b20c904e8260052005,61,0xe6420403f10aa2954f142038fc5fd896f1ad45524aa5954a282c4fe4a58954e0c021824aa60cd218e60d6077904790ce8089c028826302220814aa40e1b298a4b5000a005a15c8042036f94cc29aa537479594d829a84b6404f134429da535896a9541126e05087f911ad1fd03fa802103c7⟩,
⟨64,0x1d60d904e8260052005,28,0x10f42dd83cf154403fa010011709be2a904f1c9a214ed29ac4b54aa081421fe41b7c8d689371fd03fa8021010817c04b6402d0ae4⟩,
⟨66,0x1a6f13f03ac1820a9050027c13008003401940b004902080c4010005,45,0x150b02720d60856950d19de5260a5693f928c65180a320e6f19ae2a0c4d80a4a1878088810f822010f404c0968121c29ba4dc09e387b018e63bc823c8037263a53b4a6b05fc0f0a531496a0f2b29b0535096c8e1b⟩,
⟨322,0x9281f20f107583641780b0054828013e092,21,0x116e228849a48369013202c4060a51149a1bc60518a4b1494293246dc85690cc1c364afc85411ad⟩,
⟨5441,0x1a6f0c802c01520a004f824410e06802c0124010005,12,0x25c08885080a831ae433bca6a137029da535865a0cd2⟩,
⟨5448,0x1a6f06882440d006702c0124010005,12,0x1da42928508099d025c04d81110a8329a84dc0a7694d6⟩,
⟨5450,0x1a9d13f07381d60d0047019c092047,6,0x5250e6f133a26c0968121c⟩,
⟨5441,0x34df97607582a413e09d03881a00ce05802480c4010005,33,0xa011c7e28404cc0135043e5528aa4145a28be4fd49fa154119a40d601cc92cf24383fa0a5e89371fd44dc0a7694d60f6031cc7790f2b29b0535096c8e1b⟩,
⟨66,0x1a6f07583641900a904f827413008003400c4010005,45,0x1532222e04d85a6929d135e200462f0acd1084250c61e014217f05504a7c804208f200dc5f012b5298a4b505720fe8297a3fc8a6a94dd1e565360a6a12d9263a4dc09e394ed29ac26f83d807850bf824dc8d68fea⟩,
⟨5441,0x69bc3e00eb0660320182091034016008c005,14,0x7658bf8168e04d4a990a1029ba5360a6a0136137c4dc0a7694d6⟩,
⟨5451,0x1a6f07583641900b0054827c13a09104381a008c005,27,0x471092e8a01140c38fc51b154129305168a2113f827ea332c5418136256a4b3c90e0ae41fd046b47f5137029da53584df0cd2⟩,
⟨5450,0xd4e89f81d60cd058028012208e044019c092047,7,0x517caa513f41da435c8525099d⟩,
⟨5450,0xd3783ac1b20b0054827c13a09104702201000680338140092047,37,0x1018204e543ca200a2e296246e897a150d18bc289c508154a14d62fec0a10c3c159a26bc4d70ae41fd052f47f914d529ba3caca6c14d425b24ee89e394ed29ac42a08d68fea⟩,
⟨66,0xd3783ac1b20c8054827c13a09804001a0062005,57,0xef1145c406050810271ae451009fc94ac296246e897a150d18bc04e45fd8142187821e85bb154a04b8552c6690c7306b03bc823c822b00a0098c02107850f602f8070d92d1298a4b5002d0ae41fd024dc7f914d529ba3caca6c14d425b24f1ca7694d6137c42a08d68fea⟩,
⟨604,0x6a7439c0eb0470144092047,7,0x2928520899b15064b4090e09b0⟩,
⟨2606,0xd3782000f206a034016008e041,12,0x135e2e68566894229d45354a6e94d829a84f1ca7694d6⟩,
⟨322,0x4940f907883ac1b20bc054828013e092,3,0x50885111ad⟩,
⟨4018,0x1a6f07583641700b004f82740f8078,25,0xfb220403f107789018204e5100a5614b125e846e8a868c5e25a23fa07f911ad1fd4535879592d918785374a6c14d4⟩,
⟨5450,0x34de0eb06c82e016009f04e82000e2068024811c060005,33,0xfb120263f108a3901c2a1e02ac5a68b47138e1dd852509ae133a53e409c8fb2256a4b648d694d5277453b4a6b0c3c145c24dc7f50ae417c05374a6c14d4⟩,
⟨5451,0xd6483e41d60e106c82f813e09d,15,0x34e863914161f7e40807e20ffb2a1e49a470d92d224383fa079592d9⟩,
⟨66,0xd37e7441d60d9064027c13a09804001a008e005,37,0x4792a5008ac404821a1002271c94e8b472a9625bcaa50bfb028430f05170be0298a4b5002d0ae41fd024dc7f914d529ba3caca6c14d425b226f885411ad1fd401083570040⟩,
⟨5416,0x1a6f07c83ac1b20a904f82740a2049,18,0x80991472a962d345a389c717f605087f40ff2235a3fa8a6a94dd1e565360a6a12d9⟩,
⟨66,0x69bf3a20eb06c832013e09d04c02000d0005,40,0x296452b08ce118f202c46f06310bb0185c2e686150c5e159a25084a18c3c2a5004d80210be0259e4b409690ae4126e3fc88d68fea29d45354a6e94d829a84dc09e394ed29ac26f83570040⟩,
⟨66,0x34df9d1075836419009f04e82600d0005,38,0xa201027296242888000bf818bc256c4a18c3c0efc404c8a38b4d168e1e782740c67008442a03570ae400803fa049b8ff2235a3fa8a6a93c729da535895714dd29b0535095f92b5⟩,
⟨66,0x1a6f075836419009f04e82600d0005,28,0x1878552c566901308b4451c5a68b470c12126006104a5020611eca62004215c824dc8d68fea29ba5360a6a131d278e53b4a6b09be⟩,
⟨5416,0x1a6f03c81a80d2049,3,0x2dd84ef09e0⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨66,0xd3783ac1b20c804f8274130005,40,0x2026451c7650b4d168e1828a89810329881ab80a11171187854a05fc09e3178601084df0be0256a4afc9678ae400803fa049b8ff2235a3fa8a7514d529ba3caca6c14d425b24c74a7694d6⟩,
⟨5450,0x7583a01b60c906082dc15209f04c0184082021,9,0xdc12a2c0d6023c837a0926386ca6292d4⟩,
⟨4018,0x1a6f07c83ac1b209f04e8260122005,45,0x1061520113806b03c904d602ec46e84791f64545875e8dc11c36531496a005a15c8310c8b8920124062024400954a0d5c5310a89931d29da53580201147253a2d1c90212052a865360a6a12d9008446b449b8fea⟩,
⟨5451,0x6f5c1c007d03881840b005502080f8070020,6,0x2e985c511ba4d789d093d4⟩,
⟨5452,0x1a6f07583a01c00db06b035015209f04e82400f007102c0080032005,43,0x3d446530f2f28505040a588ffd2a1a3178aa58c7315201150131835701ac0f2401b80850176386ca6194c525a83fa07f911ad29ba3caca6c14d425b24c74a7694d6168e3f108a3880910024a7449b8fea⟩,
⟨4018,0xd3783e41d60d904f8274130005,60,0x282c3efc72f8b1e16260cb42f605eb00ea34741d7839918e60d6077904792a983ec8aa50bfb02841ab8a62114701c2544c7e2129d20302d1c90295432408480c9008c431c364b4890e14c525a82b900200fe8126e3fc88d68fea29aa537479594d829a84b64988131d274253b4a6b0042⟩,
⟨5450,0x34de24a07c03ac1c00d906b035017c0bc050027c134098,31,0x3b884260d3a295a31c8a0b082d28d651bc40080e11f164a745a38be01c364b4496792d215c824dc8d68f2b25b24f1ca7694d618785374a6c14d4⟩,
⟨5450,0x1a6f07c03ac1b60d905f027c13a098,21,0xd3a18e450587df90201ff855287e2126b24c0386c969121c1fd03fc88d68fea1e565360a6a12d9⟩,
⟨5452,0x36a5b230bc02000f206a0340160082037,3,0x2e684210942⟩,
⟨5454,0x66882300980480160082005,4,0x10a0d6023d94c2⟩,
⟨5455,0xd3783ac1b20b704f8274130005,43,0x1ab8a6210a22a9c3b180a30bf8177a2f0caa6082d1002038494e95372a8a5528809914917c04ad495f92d125b22b900200fe8126e3fc88d68fea29d4535498e93c729da53580210c3c1f645374a6c14d4⟩,
⟨66,0x69bc1d60d904f8274130005,40,0x177a2fecaa69120295852504b78fba2a943f108100ffc10f255148fd129d228e553c44d0c3c1f640108a6e94ea29b05354a6b14d4256a4afc96892cf25a04b4890e12d915c824dc8d68fea⟩,
⟨4018,0x6c8f4dc0f807803ac1700b004f82740b0038,34,0xa2014b1204e400043c9013253a1fdc4008c5e2a98250c5de94ea181822409e3895b29da30f05fc14e617c043d08879181256a4afc9688fe8126e3fc88d68fea⟩,
⟨5450,0x4cc10007c03ac1bc0d906082f016e0b0054828013e087,17,0x126724d446683f894b2293450bca1d902710de351868e9013257e4b4096910a8⟩,
⟨5455,0x36440eb070836416009f04e8260100079034018406e005,41,0xfc41cc04948a08920224004fd04de8cd219de116c1f9154e079020a05f00ae41fd01abc02000bb094a24dc7f514f729ae534896c14d829ba3bc86840c8a29842d985b0849808f6531096a8042⟩,
⟨5456,0x8741d60de06e036c13e09d,4,0x1f743f10969121c⟩,
⟨5457,0xcd1026010007903901a80d20580248104040005,4,0x10f8040c252847b⟩,
⟨5450,0x6c884cc0f8075836416009f04e82600f2005,52,0x1ea23cbc6f1940b1f7e55407e21252240448004de95511786553c3fb954a09302d9c5b28b6618842d3494e8be021e8443c8c08e1b25a448705720fe8126e3fc885406af008046b47f5047b29ee535ca6912d829b053746840c8a2984531096a8042⟩,
⟨5455,0x1b2207583a01c20d906482c01520a604f827410e060,10,0xa11955020403ff06ce0b431978535ca6912d8⟩,
⟨5458,0x36440f007583841b20b0054829813e09d04381e40d2060,19,0x2de45fe89de13c027884de954f17864ad495f94db29b0537460614f729ae534896c12d1⟩,
⟨5459,0x1b22cd1099c1e00eb07083201820b005482741300790340160082005,34,0x4e1022217f24db4a7693c4278e04b85668a0f08b4182464c0cb404560308081954e137a2b38a6b94d225b001687f910a8094a11eca6c14dd1a8c451c64514c2⟩,
⟨5458,0xd91099c1e00eb070836416009f04e82600f2005,30,0xa0b0fbf0afa40807fe0fc41686554caa90b6c25a44870a6b94d225b02b902d98fe8126e46b47f50d46228e1abc0200c8a2984531096a8042⟩,
⟨968,0xd91099c1d60e006c82c013e09d04c01e40d0005,52,0x23c636700b094252826334458f05f2273e4f1456689bd1968334822d03f22a9c0f204140be000282b907f400bb094a53dca6c14dd1de434204009013235a34746a311470d5e010064514c201c224dc7f504981690535ca6912d808f6531096a8042⟩,
⟨968,0x1f00f0075836416009f04e82600f2005,53,0x11e002be33bc669154e111e409ca1f13f8284c509ca118d9c197826f4aa88bc3079012600708b482aa4351868e9013228e55285f012d100283fa07f914f729ae534896c0c8a29845360a6e8fb2094a11eca6212d5126e42a03578040235a3fa80210ae4⟩,
⟨5457,0x6c8b3a016008c03ac1c00d905802a413e09d04c0244028006,36,0x23c636700b094252826334458f0d461a3a26f42f9114707e41260070929d20302d20a6b94d225b02b907f404a508f624dc7f514d829ba3bc86840cd219683228a6114c4⟩,
⟨5458,0x6a733a011807583841b20b0054827c13a098048821c0c2014,23,0x3ba8aa8120224004fd04de8cef07e42d945b08b6625a24b605720fe8094a11ec49b8fea1de43420a6114c4⟩,
⟨5455,0x1b2207583841b20c905802a413e09d048821c0c0006,12,0x23c60578aa791fa1fd0334865a0d1d1a8c451c5a68fea⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨968,0xf807803ac1b20b004f8274130005,57,0x9dd16f2088811089c2025c08ac4de954f141e32606a31147169a5548aa88cb42a9c4e849b8131d17f853a4a768c0718760f20a6c0c8a29ee53747d912d1255a536ca6b94d225b04afc95a801400b42b907f910a80d5e01008d694c20176129423d94c425aa010849b8fea⟩,
⟨4018,0x36440f907583841b20b004f8274130005,42,0x5670bc32a2645b85a68f58228e45107979013202c5278a50140b1f623ef8aa810201ff83f10934927524f2481095f92d22438535ca6912d815c83fa049b8ff229884b5485406af008401008d68fea⟩,
⟨5455,0x353811907583200e2058,16,0x16f227744ef8ace137a4ad495f94db29d24b9ca76931d25a2535ca6912d8⟩,
⟨4018,0x1b2207803ac1b20b004f8274130005,50,0x1968e5f036c0ebc1cc804e28220d60a1195161b383f109028cbc2a3c553c5fc930d29da351868e931a263a451c24c1513253a40605a40fb229b03228a6e8e1b29ae534896c0ae41fd024dc8d68fea0d5e0100a61047b29884b5402103c8⟩,
⟨5457,0xcbb03e41d60d9064830416e0b0054827c122060,13,0xc732a3c3bc8a8b0b341b8248149020e1b25b2535ca6912d8⟩,
⟨5458,0x7403981900be05b82c01520a004f824410e006,16,0x19de47988ee0cd127f0057ca239411284e508c6ce0c9019a432d068e8d46⟩,
⟨5459,0x1f20e606c83201820bc05b82c01520a004f824410e006,7,0x549c93e127b2aa432d08541013⟩,
⟨968,0x7803ac1b20b004f8274130005,36,0x24f230cc59a0ef218e6554caa89147169a544caa7131d29da53987d90c430790386c95f92d929ae534896c001415c83fa049b8ff2235a3fa835780402984531096a8042⟩,
⟨4018,0xd9104001d60d9064827c13a060,15,0x51f47dd8b4120403ff07e211fa16862d20969121c29ae534896c0fe8⟩,
⟨5456,0x6c881d60e106c833419209f04e82300c204c,14,0xa2c8a062aa049485b28b66240448008fd12cf2438535ca6912d8⟩,
⟨968,0x3c01d60d904f8274130005,58,0x38b8b880ef01dd82e2831e063a09ec2e09550141e019403302ec00ea06d01d780e11f64553ca6c14de29cc4d7098693b7275253b4a85804e26364c6898c1317263a0d60aa7060a1d7a25c03d803c817c0534896c005a15c846b435780402984129423d94c425aa010849b8fea⟩,
⟨5450,0x11907583a01b209f04e82600c2005,33,0xb6c2a94406061d81460284223079514e629da4c745f014db29ae534896c0ae41fd03fc885404a508f6531096a8937180642881e411ad1fd41abc0210040⟩,
⟨5456,0x75836419209f04e82600c2005,55,0x2da07c58f2f0b023c907918f51190c32086390d961b3833bca36142228505040a0b13f9292c5250a4c911b08b6370476803c92a265538aa510b6221e386c95f92cf25a02b902d98fe81fe442a005d84a5126e42881e411ad1fd41abc020049808f6531096a8042⟩,
⟨5459,0x6c8c1e20eb07083641820a9050024411c0880438184082038,9,0xcaa1aea2d8443c9181256a4b4457210a2⟩,
⟨5411,0x19d012504601e20eb06c83201520a004f82600c2005,43,0x2f0caa6152310024a74aa98cd218e653a89e38ef2181853b461e0f2b18365378a6e94d808b6098c4de83c9007c040ca89954e17c0386c95f92d125b04b6457211ad298402ec25280e1126e126023d94c4⟩,
⟨5411,0x3ac1b209f04e82600c2005,13,0xbc3159c5528a91955015c83fa87f412d50d5e010802003c8⟩,
⟨4018,0x2320f107583641700b004f82740c0038,23,0x2f0c56701461f642018a7313c529da4c6c98e94db29ae534896c0ae41fd03fc84009013228e2d348d68fea⟩,
⟨5450,0x364597607883ac1820a9050027c122060,14,0x6550d751db246c865a0cd2169032288c092d129ae534896c10a2⟩,
⟨5456,0x36460f107583a41b20c806082f81520a004e8260082037,22,0x8000f8a295a51b062f143c287a250c813882d187843305e18be025a22b907f910a821444f1ca7694e6⟩,
⟨5459,0xcbb03c41d60d906402a413e09d04c02440c0006,25,0xef2166831cc76515522aa0386c95f92cf25b2535ca6912d8126e3fc885410a21002404c8a38b4d2a9446b47f50fe8⟩,
⟨66,0x1d60d904f8274130005,34,0x4168c3c028c554485b15532a9455387d91013228e20045a6952321440f20252847b298442a0a6206af25aa01087f911ad126e3fa07f50be025a200505720040⟩,
⟨968,0xce8046013c09802c010406e005,5,0xd008f618382c214c4⟩,
⟨4018,0x1b2308003c41d60e106082dc15209d04902440b0041,20,0x1878250c8660bc318bc36708000cb41a8c52b46391428292a52647658e1b21444f1ca7694e6⟩,
⟨5411,0x36a5b2307883ac1d20d906082dc1520a004e8260082037,14,0x631096022a45530aa80c3c216c43305e18be015c84f1ca7694e6⟩,
⟨5411,0xd9183c41d60d906082a414009d04c0180082005,44,0x109630f062f116e200041b4a5694a21bc63188a4a9496293221b88a91122028c548c795887929b02d1ca6a12d529980f209e3931d29da539870d92b525a24b6457200421fe442a08511147101220045a68976⟩,
⟨5450,0xd4e04642000f107583a01820bc05b82a414c0a004901c80b0037,25,0xc3b13c245b84de8ace20da52886f20de3292c52644371122028c2f8070d94db29ae534896c10a821444c5ca76931d⟩,
⟨5450,0x6a7023210007883ac1820bc05b82a414c0a004901c80b0037,4,0x159c42d85e1954a⟩,
⟨5411,0x3c41d60d906082a414009d04c0180082005,25,0x154a1a8c342064514c20790531096a94d4236453605a414f729ba548c8a38801169a25d8a6b94d225b02b900210ff2⟩,
⟨5456,0x674023009e04c024006e005,6,0x1ac008108f653082c214c4⟩,
⟨5457,0x12584001e20eb06c83041520a004e826006e005,52,0x1878212c9e394dd18c43178a7694d829ac535096a9550252849a87c48e2b1c742b38800122624863b609220bc31f144480891109f215a525ca56940c27d25210a3614b2287c50f0a1e943b205243d095a92bf259e4b409690ae400843fc885410a2⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨2130,0x3c41d60d906082a414009d04c018006e005,14,0x631085229cc2d208dc91b22aa24b44a6b94d225b02b9049b9523⟩,
⟨5459,0x3647a9cce8092c2020f107583041520a604c016003e005,34,0xa4c911b1bc83b404de8bc306b008ac44500a3039030902530c5e187846e08db8c671c364b3c96812d800b4428877f8fc0263a4f1ca7694e6298402ec23d94c4⟩,
⟨5459,0x4960f107583801b20c105e02dc1520a004f02600c0005,30,0x7c5109f215a525ca36143e287a40a4aa98d4618e63bc8a6105842988536096a8b49168e2d2070d92d929ae534896c0ae42150428877f8fc0⟩,
⟨5460,0x4cc24b07883ac1c20c105e02e01600a0,12,0x244048d091312372240525ca1f102923644b3c96812d2⟩,
⟨2130,0x1e20eb06c83041520a004e82600c0005,15,0x1fdcaa98b472aa8200442909372a4642888540ff221e8443c8c08042⟩,
⟨5411,0x1e20eb070030015209e04c01800b0005,40,0x2932379088d8d461da042d863987f7137a3af877903c802065538a61131d0c1c5310a7694d812684b54a730b49168e2d2087a110f2302386c96792d025ae4b64a6b94d225b03bfc7e011ad⟩,
⟨5459,0x33a026612587c41d60e106d03641600a904c0180082005,33,0x9e1159c26f4a6c0b4318763068a6f14e629da4c5c98e954e19fa3bc49fc949429322f8096892d229b6535ca6912d815c831cc77914c229883bfc7e00e1b⟩,
⟨5461,0x6c8b3a024b07583841b40d904c0180082005,19,0x30ec4f094ed159c4c5c98e812b137a536093a8b4329ee53745f014db29ae534896c0ae4⟩,
⟨5459,0x33a026612583c41d60e106d03641600a904c0180082005,30,0x62f094318784a7c5e18ef1223e446c9fa0ed919fa55389e3931d29da5398aaa955318e63bc8a6114c41c364b4496792d025a42b9077f8fc0⟩,
⟨5459,0x13303c41d60d906002c015209d04c0180082005,34,0x8901237292e48d0a5792202000445c62f00ab128654a061e09be278e543caa294dd29da5360a6b14d425aa554c5f012cf25a04b4896c953e235a548c0210ae4⟩,
⟨5462,0x69bc1e20eb07083681b20b70580274082037,35,0x21b894a119a24884480a4b94b2295e52b08000c6218bc258005589432a9854a061e09be278e543caa294dd29d453b4a6c14d529ac53505f012cf25a04b4896c8ae4⟩,
⟨5463,0xce8092c1d60e106d036413c098030010406e005,6,0xa76931d29cc0f20aaa8ae4⟩,
⟨5459,0x3c41d60d906002c015209d04c0180082005,11,0x555896a91472aae2004aa9953e235a548c0210ae4⟩,
⟨5462,0xd3783c41d60e807083681b209d04c0240082005,34,0x23c822b06b00888054812e142048985419241292e52bc8000c5e0156250ca940c3c137c4f1c9b8150f2a8a5374a7694d829ac53505f012d9298a4b5002d0ae4⟩,
⟨5459,0x1e20eb06c830015209d04c0180082005,16,0x29da4c74a73154e2aaa531096a955621483af8aa9953e235a548c0210ae4⟩,
⟨5462,0xce883ac180040,5,0x70b0ea81cb04538936⟩,
⟨5411,0xf107583641800a904e82600c0005,28,0x390129811580bb08f61610a621556187826f898e950f2a8a5374a7694d829ac535049a15532a4654f88d692d725b201685720042⟩,
⟨2130,0x7883ac1b20a904e82600c0005,53,0x7ee293249a885690cc157430f05730d46094c2bf4a9f043a08b631cc3fb80a3126e070802700bb1de4554019f954e08f6530898e8584298853b496a94e616682d1c5a40eb01fdc188842910a22a4643d088791811c364b64a6b94d225b015b45720042⟩,
⟨5411,0xce8092c1e00eb060828413c09d04c01800b0005,38,0x17683b0062420040e11550263a4c401cf14ed11622fe0a73004e168e2d2019f8eb01fdc188887a110f23024b48a6b94d225b015b4282058409d83bc8a610eff1f8002ec23d94c4⟩,
⟨5459,0xd2065d84cc24b0a404401d609003881a00b004900f8064010005,10,0x3781b4026e0ec01cf035f06b043d088792d2⟩,
⟨5463,0xd7a03ac1c00d9058028012208804381a00c005a02b0124010005,21,0x14f314922a0c110022223d449a00978aba150a48705720b4925b24dc0a7694e61690535ca6912d8⟩,
⟨5464,0x4cc24b07d01c40a2049,4,0x149828484e209c2⟩,
⟨5463,0x1af4cbb092c2300eb07003641820a905001c40c005a00f8064010005,49,0x14f90260268011101362ab0555c65a0ebd2aa6278c4de92061878200425304a103902f8095a92bf25a42b9005d8c731de43bfc70d88b1168e460428204ec1f8053605a494ea18182c9c96c92d126204dc0a7694e61690535ca6912d8⟩,
⟨5463,0xce804601e00eb07003641820a905002740c0040014007c032005,53,0x3fb18542a7c589918f1ff44a34a56943c18bc24945ff8c6709a830f09030348137a013811580572aae53a8a768c0c29b02fe0a730ae6164e2d245a38b4817c04ad495f92d1259e4b4896c94d729a44b6002d0ae41fe442a0a9f0afd126e5308a6200bb⟩,
⟨5465,0xd91e7402300eb07083681b20c906082f01520a004c0100050005,35,0x213c400878106a40d2005194d428764fdc25314d81dd43bb461e0cbc2a8a4808900120425a24b4896b92d915c842a023d8c731de45308a620eff1f8024dc70d94e6⟩,
⟨5466,0x6c8f5399d008c03ac1c20da06c83201820bc05c02800e2040014007c032005,39,0xc2c03a867c06be02801a407b02a1a2494a56143b1de249e4aac0c3c100212982508898039008ac45889bd29a8460496892d225b001685720eff0a0813b07e0093701764c40a7694e6⟩,
⟨5467,0xce8092c3820f807803ac1c20c805802a4110010,20,0x1a8c451c6ce035223e84fe0a421425287e50f495a92bf25a431cc77914c229883bfc7e00e1b⟩,
⟨5465,0x1b23ce804601e00eb07083681b20c105e02a414009802000a003e005,35,0x2228a7d0c67124a556c75e826306b053d40518bbd094c53a861e0c0c2a1e306ca6c155a2ab24f1ca768bf829cc2f8095a92bf25a24b6457210a8126e530823d94c4⟩,
⟨3325,0xce809984960f807803ac1c20c805802a414c091,17,0x11f41b385210a1293f619fa32d095a92bf25a431cc77914c229883bfc7e00e1b⟩,
⟨5466,0x1b5007581c40d2049,9,0xb7913ba277c95a92bf29b6535ca6912d8⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨3325,0x67402300eb06c830415209d04c0180080005,60,0x19fa3af4aa9955a26e04c405fe14e929da35186038c3b0fee200425304a1039008ac45889bd29a8536093a8b4329ee5374aac955721e8443c8c092d1255a536ca6b94d225b04afc95a805a00803fc8a9f05040b0813b005d847b18e63bc8a6114c41dfe3f0070d9523126e21480210ae4⟩,
⟨4725,0x2320f007583681b2060,12,0x2a9e53605a18bf929bc5398a76931d29ae534896c0ae4⟩,
⟨5411,0x8003e01e00eb07083201820a904e824410e040,25,0x1220228e39746a30cd8246835046ce0c9d23e84fe0a421425287e50f44928cb41d7a4ad495f92d21fe442a049b8fee⟩,
⟨70,0x1babda96b2423010007c03c01d60e1064030415209e04e82600d00580248100032005,38,0x4968c5e22a430a85ff8c6211122b34424845a228e2004a9d152318e63bc80e18046094c08ac05d8e1b256a4afc96792d225a801688540eff1f8024dc7f713c729da2fe061e14dd⟩,
⟨70,0xeb06c830415209d04c0180080005,46,0x4d00a8a16ec04bc09b004c00a004dc1d383582a4631cc779046e08f201180559528187826f85fc13702a1e5514a6e94ed29b02d1ca6b14d425aa533067e92751dfe54f87e0093717c0386c96c94c525a82b900210852⟩,
⟨3325,0x3c01d60da06c832013c098030010406e005,23,0x55304ad8c3c13c62fe09e3950f29ba53b4a6c09be168e5358a6a12d529980f2093a8be0256a4afc96c8ae4⟩,
⟨5411,0x36a5b230bc01e40e206a0340160082037,2,0xaa6095b⟩,
⟨5459,0x1a6f04001c40d40580248104022005,4,0x4340e6402803a7⟩,
⟨5463,0x337411804f026012005802080dc020005,7,0x121c080847906b01608aa714c5⟩,
⟨5465,0x19bacbb846013c09802c010406e005,6,0x2438582020211e4a6114c5⟩,
⟨5467,0x34de17004001c40d4068028013408e030,4,0x16ec26b83b88776⟩,
⟨5468,0x6a741c20db06503181600a0048822010e04e,4,0x29e63b5491d8a4a⟩,
⟨5463,0x1ac907583841b60c1054829813c09d04c02000e2058024810406e005,58,0x5568a8a16ec26704ce955c07d41ef8459070b0e4c1d403c8955b00a201504d814f1026a27080970a10193032d075e95572aa62f808c0921c25b23fc8854080915f83fb89b813ba29a84b541e409e329ba4ad495f94ea1818306c9688c731de4556498e94ed29bc4b507928e1b⟩,
⟨5463,0x35920f0075836c1900c1054827813a0980300160082005,36,0xefc1e78aab8d4618e63bc8aac8c3c2a46278c4df12d5079053a89e3931d181853b45fc12ae1692306ca6f14dd17c0386c95a92bf25a24b5096c8801228e2d344bb0f25⟩,
⟨5463,0xeb06c83201820a904e82600c0005,20,0x17f253b4aa7931d07904b54a6a14d82aae33f4a6b94d225b02b90021085210022d344bb0046⟩,
⟨5465,0xf0075827813007002c010406e005,12,0x25aa53501e414d8263a5374a768bf817f2535ca6912d8⟩,
⟨5469,0x8c83ac1b20c90388180082037,17,0xbb71050256c61d920416903068a7314ed262e4c745f014db29ae534896c0ae4⟩,
⟨70,0x7583641820a904e82600c0005,28,0x2a982ef44ad8c3c278e537490214ed29b02d1ca6b14d425aa53301e4155d2ab2555c4008b4d12ec01185f012b5257e2b900210852⟩,
⟨3325,0x1e00eb06d036413c098030010406e005,9,0x14d429b04b54a9b83c819fa4b645721275⟩,
⟨5463,0x33a226612583ac1b40d90388180082005,24,0x145c04d84ad89e32ab030f04df13702a1e5514a6e94ed29b02d1ca6b14d425aa53305f012b5257e4b4896c8ae4⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<86 then (if page<43 then (if page<21 then (if page<10 then (if page<5 then (if page<2 then (if page<1 then 0x7a00f001d803a007200e001b94f501b600d801a8034006600c80188030005e00b8016802c005600a80148028004e00980128024004600880108020003e007800e801c0036006800c8018002e005800a8014002600480088010001e0038006800c001600280048008000e00180028004000600080008000 else 0xf801ec03d007917ea01e003b807600ea01d0039807200e201c0037806e00da01b0035806a00d201a0033806600ca0190031806200c2018002f805e00ba017002d805a2a42016402c005700ac015402a005300a40144028004f009c0134aa4004c009601280248048008e011402200430082551801f803e) else (if page<3 then 0x17602e805c80b8016e02d805a80b4016602c805880b0015e02b805680ac015402a40540137014e029805280a42aa6028c05100a10140027c04f009d0138026c04d00990130025c04b00950128024c04900910120023c047008d0118022c04500890110021c04300850108020c0410081010001fc03f007d else (if page<4 then 0x2a2203e807c80f801ee03d807a80f401e603c8a8280f101e003bc07700ed01d803ac07500e901d0039c07300e501c8038c07100e001be037806e80dc01b4036406c00d701ac035406a154701a6034806880d0019e033806680cc0196032806480c8018e031806280c40186030806080c0017e02f805e80bc else 0x258544caaa9557116e5538a7f812a025604a409401272aa2554067e83c8024c04940920123024401000908120023e047808e811c02365510a9d95420234046408c0117022c045408a011302240444088010f021c0434086010b021404240840107020c0414082010302040404a96810001fe03f807e80fc))) else (if page<7 then (if page<6 then 0x2cc55480b2816402c605880b0816002be05780ae815c02b605680ac815802ae05580aa815402a605480a88150029e05380a6814c029605280a48148028e05140a20143008405040a00852008c545009f813e027a04f0a9c013b027404e409c14f029de550409b0135026804cc0990131026004bc097012d else 0x350069c0d301a50348068c0d101a10340067c0cf019d033606680cc8198032e06580ca8194032406440c8018f031c06340c6018b031406240c40187030c06140c20183030406040c0017f02fc05f40be017b02f405e40bc017702ec05d40ba017302e405c40b8016f02dc05b40b6016b02d405a40b40167) else (if page<8 then 0xb3607980f2859603c8078c0f1022803c2077c0ef01dd03b8076c0ed01d903b054f40eb81d603aa07500e981d103a0073c0e701cd0398072c0e501c90390071c0e301c50388070c0e101c1038006fc0df01bd037806ec0dd01b9037006dc0db01b5036806cc0d901b1036006bc0d701ad035806ac0d501a9 else (if page<9 then 0x44a0890111854929e208881108220043e087810e821c0436086810c8218042e085810a021304240844108020f041c0834106020b041408241040207040c081410202030404080410001ff03fc07f40fe01fb03f407e40fc01f703ec07d40fa01f303e407c40f801ef03dc07b40f601eb03d407a40f401e7 else 0x4d0099c133026504c8098c131026104c0097c12f025d04b6096812c825804ae095412a025304a40944128024f049c0934126024b049409241240247048c0914122024304840904120023f047c08f411e023b047408e411c0237046c08d411a0233046408c4118022f045c08b4116022b045408a41138226)))) else (if page<15 then (if page<12 then (if page<11 then 0x54a0a9015182a205420a8014f829e053a0a7014d829a05320a6014b8296052a0a50149829205220a40147828e051a0a30145828a05120a201438286050a0a1014182822a100a04140027f04fc09f413e027b04f409e40ce027804ee09d813a827404e609c8138827004de09b8136826c04d653f81350269 else 0x5ca0b9017182e205c20b8016f82de05ba0b7016d82da05b20b6016b82d605aa0b5016982d205a20b4016782ce059a0b3016582ca05920b2016382c6058a0b1016182c205820b0015f82be057a0af015d82ba05720ae015b82b6056a0ad015982b205620ac015782ae055a0ab015582aa05520aa015382a6) else (if page<13 then 0x64a0c90191832206420c8018f831e063a0c7018d831a06320c6018b8316062a0c50189831206220c40187830e061a0c30185830a06120c201838306060a0c10181830206020c0017f82fe05fa0bf017d82fa05f20be017b82f605ea0bd017982f205e20bc017782ee05da0bb017582ea05d20ba017382e6 else (if page<14 then 0x6c80d8c1b1036106c00d7c1af035d06b80d6c2cc035a06b20d601ab835606aa0d501a9835206a20d401a7834e069a0d301a5834a06900d1c1a3034506880d0c1a1034106800cfc19f033d06780cec19d033906700cdc19b14f2066a0cd0199833206620cc0197832e065a0cb0195832a06520ca01938326 else 0x7460e88a8583a107400e7c1cf039d07380e6c1cd039907300e5c1cb039507280e4c1c9039107200e3c1c7038d07180e2c1c5038907100e1c1c3038507080e0c1c1038107000dfc1bf037d06f80dec1bd037906f00ddc1bb037506e80dcc1b9037106e00dbc1b7036d06d80dac1b5036906d00d9c1b30365))) else (if page<18 then (if page<16 then 0x7c60f881f083e007be0f781ee83dc07b60f681ec83d807ae0f581ea83d407a60f4825183d107a00f3c1e703cd07980f2c1e503c9078e0f181e283c407860f081e083c0077e0ef81de83bc07760ee81dc83b8076e0ed81da83b407660ec81d883b0075e0eb81d683ac07560ea81d483a8074e0e981d283a4 else (if page<17 then 0x84610882108420083e107820e841c0836106820c8418082e105820a8414082610482088410081e1038206840c081610282048408080e1018202840408061008200840007fe0ff81fe83fc07f60fe81fc83f807ee0fd81fa83f407e60fc81f883f007de0fb81f683ec07d60fa81f483e807ce0f981f283e4 else 0x8c41184230045f08bc117422e045b08b4116422c045708ac115422a045308a41144228044f089c1134226044b089411242240447088c1114a930444088611082208440087e10f821e843c087610e821c8438086e10d821a8434086610c82188430085e10b8216842c085610a82148428084e10982128424)) else (if page<19 then 0x9441284250049f093c127424e049b0934126424c0497092c125424a049309241244247848e091a1230245848a091212202438486090a121024184820902120023f847e08fa11f023d847a08f211e023b847608ea11d0239847208e211c0237846e08da11b0235846a08d221d8234046708cc11942320463 else (if page<20 then 0x9c4138427004df09bc137426e04db09b4136426c04d709ac135426a04d309a4134426804cf099c133426604cb099413242cc84c8098e131826284c40986130826084c0097e12f825e84bc097612e825c84b8096e12d825a84b4096612c825884b0095e12b825684ac095612a825484a8094e129825284a4 else 0xa46148829085200a3e547028f051d0a38146c28d05190a30145c28b05150a28144c28905110a20143c287050d0a18142c28485080a0e141828285040a061408280850009fe13f827e84fc09f613e827c84f809ee13d827a84f409e613c827884f009de13b827684ec09d613a827484e709cc139427204e3))))) else (if page<32 then (if page<26 then (if page<23 then (if page<22 then 0xaca15902b185620ac215802af855e0aba15702ad855a0ab215602ab85560aaa15502a985520aa215402a7854e0a9a15302a5854a0a8e15182a285440a8615082a085400a7e14f829e853c0a7614e829c85380a6e14d829a85340a6614c829885300a5e14b8296852c0a5614a829485280a4e14982928524 else 0xb5416a42d405a70b4a16902d185a20b4216802cf859e0b3a16702cb85950b28164c2c905910b20163c2c7058d0b18162c2c505890b10161c2c305850b08160c2c105810b0015fc2bf057d0af815ec2bd05790af015dc2bb05750ae815cc2b905710ae015bc2b7056d2a3415b02b5856a0ad215a02b38566) else (if page<24 then 0xbca17902f195180bc417842f005df0bbc17742ee154b0bb617682ec85d80bae17582ea85d40ba617482e885d00b9e17382e685cc0b9654a42e505c90b9054b02e385c60b8a17102e185c20b8217002df85be0b7a12402de05bb0b7416e42dc05b70b6c16d42da05b30b6416c42d805af0b5c16b42d605ab else (if page<25 then 0xc40187c30f061d0c38186c30d06190c30185c30b06150c28184c30906110c20183c307060d0c18182c30506090c10549430386060c0a181030186020c0218002ff85fe0bfa17f02fd85fa0bf217e02fb80fb2a5c54c42fb05f50be817cc2f905f10be017bca9585ee0bda17b02f585ea0bd217a02f385e6 else 0xcc0197c32f065d0cb8196c32d06590cb0195c32b06550ca8194c32906510ca0193c327064d0c98192c32506490c90191c32306450c88190c32106410c8018fc31f063d0c7818ec31d06390c7018dc31b06350c6818cc31906310c6018bc317062d0c5818ac31506290c50189c31306250c48188c3110621))) else (if page<29 then (if page<27 then 0xd401a7c34f069d0d381a6c34d06990d301a5c34b06950d281a4c34906910d201a3c347068d0d181a2c34506890d101a1c34306850d081a0c34106810d0019fc33f067d0cf819ec33d06790cf019dc33b06750ce819cc33906710ce019bc337066d0cd819ac33506690cd0199c33306650cc8198c3310661 else (if page<28 then 0xdbe1b7836e86dc0db61b6836c86d80dae1b5836a86d40da6095836886d00d9e1b3836686cc0d961b2836486c80d8e1b1836286c40d861b0836086c00d7e1af835e86bc0d761ae835c86b80d6e1ad835a86b40d661ac835886b00d5e1ab835686ac0d561aa835486a80d4e1a9835286a40d461eb435106a1 else 0xe321c6038b87160e2a1c5038987120e221c40387870e0e1a1c30385870a0e121c2038387060e0a1c1047307030e041c0438006ff2a801bf837e86fc0df61b4837d06f90df01bdc37b06f50de81bcc37906f10de01bbc377153f29f61bb437606eb0dd41ba437406e70dcc0d2437286e40dc61b8837086e0)) else (if page<30 then 0xeb21d603ab87560eaa1d503a987520ea21d403a7874e0e9a1d303a5874a0e921d203a387460e8a1d103a187420e821d0039f873e0e7a1cf039d873a0e721ce039b87360e6a1cd039987320e621cc0397872e0e5a1cb0395872a0e521ca039387260e4a1c9039187220e421c8038f871e0e3a1c7038d871a else (if page<31 then 0xf321e603cb87960f2a1e503c987920f221e403c7878e0f1a1e303c5878a0f121e203c387860f0a1e102a407820f001dfc3bf077d0ef81dec3bd07790ef01ddc3bb07750ee81dcc3b907710ee01dbcaad876e0eda1db03b5876a0ed21da03b387660eca1d903b187620ec21d803af875e0eba1d703ad875a else 0xfb21f603eb87d60faa1f503e987d20fa21f403e787ce0f9a1f303e587ca0f921f203e387c60f8a1f103e187c20f821f003df87be0f7a1ef03dd87ba0f721ee03db87b60f6a1ed03d987b20f621ec03d787ae03a41eb03d587aa0f521ea03d387a60f4a1e903d187a20f421e803cf879e0f3a1e703cd879a)))) else (if page<37 then (if page<34 then (if page<33 then 0x1032206040b8816102a2050409881210222040407880e101a2030405880a101220204038806100a20104018802100220003ff87fe0ffa1ff03fd87fa0ff21fe03fb87f60fea1fd03f987f20fe21fc03f787ee0fda1fb03f587ea0fd21fa03f387e60fca1f903f187e20fc21f803ef87de0fba1f703ed87da else 0x10b0215c42b085510a8214c4288850109e2138426884c1096552842508491090211c42308451088210c4210841108020fc41f083d107820ec41d0839107020dc41a8834106420c4aae8830105e20b8416882c105620a8aa608291050548c4138826104a209041188221042208040f881e103a207040d881a) else (if page<35 then 0x112c225444a089311242244448088f111c2234446088b111422244440887110c2214442088311042204440087f10fc21f443e087b10f4553443c887810ee21d443a087310e421c4438086f10dc21b4436086b10d421a4434086710cc2194432086310c42184430085f10bc21740c9885c10b454a82cd0859 else (if page<36 then 0x11aa2350a7a08d311a4234446808cf119c233446608cb1194232446408c7118c231446208c31184230446008bf117c22f445e08bb117422e445c050a116c22d445a08b3116422c445808af115c22b445608ab115422a445408a7114c229445208a311442284450089f113c227444e089b1134226444c0897 else 0x122c245448a091312242444488090f121c2434486090b121424244840907120c241448209031204240448008ff11fc23f447e08fb11f423e447c08f711ec23d447a08f311e423c447808ef11dc23b447608eb11d423a447408e711ca239047188e211c2238046f88de11ba237046d88da11b2236046b88d6))) else (if page<40 then (if page<38 then 0x12a225404a7894e129a25304a5894a1f6425244a40947128c25144a20943128425044a0093f127c24f449e093b127424e449c0a2e126e24d849a8934126624c8aab14fc126224c0497892e125a24b0495892a125224a049389260f022494492092312442484490091f123c247448e091b1234246448c0917 else (if page<39 then 0x131a26304c5898a131226204c38986130a26104c18982130226004bf897e12fa25f04bd897a12f225e04bb897612ea25d04b9897212e225c04b7896e12da25b04b5896a12d225a04b3896612ca25904b1896212c225804af895e12ba25704ad895a12b225604ab895610b625544aa04e801c254104a98952 else 0x29fa27284e489c8138e27184e289c4138627084e089c0137e26f84de89bc137626e84dc8dfe137026dc4db09b5136826cc4d909b1136026bc4d709ad135826ac4d509a91350269c4d309a51348268c4d109a1134009704cf899e133a26704cd899a133226604cb8996132a26504c98992132226404c7898e)) else (if page<41 then 0x1408280c5010a01140027fc4ff09fd13f827ec4fd09f913f027dc4fb09f513e827cc4f909f113e027bc4f709ed13d827ac4f509e913d0279c4f309e513c855684f189e22a50278405589e013be27784ee89dc13b627684ec89d813ae2758a9b09d513a8274c4e909d113a054e84e789ce139a27304e59558 else (if page<42 then 0x1482290051f81e0147c28f051d955c29e6540051d0a39147028dc51b0a35146828cc5190a31146028bc5168a2c145628a85148a28144e28985128a24144628885108a20143e287850e8a1c1436286850c8a18142e285850a8a14142628485088a10141e28385068a0c141654cc5050a091410281c5030a05 else 0x150029fc53f0a7d14f829eca990a7a14f229e053b8a7614ea29d05398a7214e229c05378a6e14da29b05358a6a14d229a05338a6614ca29905318a6214c2298052f8a5e14ba297052d8a5a14b2296052b8a5614aa29505298a5214a229405278a4e149a29305258a4a149229205238a46148a29105218a42)))))) else (if page<64 then (if page<53 then (if page<48 then (if page<45 then (if page<44 then 0x15802afc55f0abd15782aec55d0ab915702adc55b0ab515682acc5590ab115602abc5570aad15582aac5550aa915502a9c5530aa515482a8c5510aa115402a7c54f0a9d15382a6c54d0a9915302a5c54b0a9515282a4c5490a9115202a3c5470a8d15182a2c5450a8915102a1c5430a8515082a0c5410a81 else 0x15fa2bf057d8afa15f22be057b8af615ea2bd05798af215e22bc05778aee15da2bb05758aea15d22ba05738ae615ca2b905718ae215c22b8056f8ade202e2b7456e0adb15b42b6456c0ad715ac2b5456a0ad315a42b445680acf2a9e53e85670acd15982b2c5650ac915902b1c5630ac515882b0c5610ac1) else (if page<46 then 0x167a2cf059d8b3a16722ce059b8b36166a2cd05998b3216622cc05978b2e165a2cb05958b2a16522ca05938b26164a2c905918b2216422c8058f8b1e163a2c7058d8b1a16322c6058b8b16162a2c505898b1216222c405878b0e161a2c305858b0a16122c205838b06160a2c105818b0216022c0057f8afe else (if page<47 then 0x24b653e45ba8b7416e62dc85b88b7016de2db85b6878316d82dac5b50b6916d02d9c5b30b6516c82d8c5b10b6116be2d785ae8b5c16c053645ad9530147a2d685ac8b5816ae2d585aa8b5416a62d485a88b50169e2d385a68b4c16962d285a48b48168e2d185a29275168854dc5a18b4216822d0059f8b3e else 0x17682ecc5d90bb117602ebc5d70bad17582eac5d50ba917502e9c5d30ba517482e8c5d10ba117402e7c5cf0b9d17382e6c5cd0b9917302e5c5cb0b9517282e4c5c90b9117202e3c5c70b8d17182e2c5c50b8917102e1c5c30b8517082e0c5c10b8117002dfc5bf0b7d16f82dec5bd0b7916f053e05bb8b76))) else (if page<50 then (if page<49 then 0x2a022fcc5f90bf117e02fbc5f70bed17d82fac5f50be917d02f9c5f30be517c82f8c5f10be117c02f7c5ef0bdd17b82f6c5ed0bd917b02f5c5eb0bd517a82f4c5e90bd117a02f3c5e68bcc17962f285e48bc8178e2f185e28bc417862f085e08bc0177e2ef85de8bbc17762ee85dc8bb8176e2ed85da9539 else 0x2a1a540ca810c2e185a30b06158c2a185230a06138c26184a30906118c221842308060f8c1e183a307060d8c1a29ee306460c0c17182c305460a0c13182430446080c0f181c30346060c0b181430246040c07180c301460215122a32300c6010c0118002ffc5ff0bfd17f82fec5fd0bf917f02fdc5fb0bf4) else (if page<51 then 0x18d831ac6350c6918d0319c6330c6518c8318c6310c6118c0317c62f0c5d18b8316c62d0c5918b0315c62a8c5418a631486288c50189e31386268c4c189631286248c48188e31186228c44188631086208c40187e30f861e8c3c187630e861c8c382a3e30dc61b0c35186830cc6190c312a0e30c06179517 else (if page<52 then 0x195632a86548ca8194e3298a938ca51948328c6510ca11940327c64f0c9d1938326c64d0c991930325c64b0c951928324c6490c911920323c6470c8d1918322c6450c891910321c6430c851908320c6410c81190031fc63f0c7d18f831ec63d0c7918f031dc63b0c7518e831cc6390c7118e031bc6370c6d else 0x19d433a46740ce719cc33946720ce319c43384670151019be337866e8cdc19b6336866c8cd819ae335866a8cd419a633486688cd0199e33386668ccc199633286648cc8198e33186628cc4198633086608cc0197e32f865e8cbc197632e865c8cb8196e32d865a8cb4196632c86588cb0195e32b86568cac)))) else (if page<58 then (if page<55 then (if page<54 then 0x1a5434a46940d271a4c34946920d231a4434846900d1f1a3c347468e0d1b1a34346468c0d171a2c345468a0d131a2434446880d0f1a1c34346860d0b1a1434246840d071a0c34146820d031a0434046800cff19fc33f067d8cfa19f233e067b8cf619ea33d06798cf219e233c06778cee19da08546760ceb else 0x1acc3594a8b0d641ac635886b08d601abe35786ae8d5c1ab635686ac8d581aae20d86ab0d551aa8354c6a90d512a3c35406a78d4e1a9a35306a58d4a1a9235206a38d461a8a35106a18d421a82350069f8d3e1a7a34f069d8d3a1a7253b869c0d371a6c34d469a0d331a6434c46980d2f1a5c34b46960d2b) else (if page<56 then 0x1b4a36906d18da21b4236806cf8d9e1b3a36706cd8d9a1b3236606cb8d961b2a36506c98d921b2236406c78d8e1b1a36306c58d8a1b1236206c38d861b0a36106c18d821b0236006bf8d7e1afa35f06bd8d7a1af235e06bb8d762a9235d46ba0d731ae435c46b80d6f1adc35b46b60d6b1ad435a46b40d67 else (if page<57 then 0x1bc637886f088331bc0377ca7b0dde1bba37706ed8dda1bb237606eb8dd61baa37506e98dd21ba237406e78dce1b9a37306e58dca1b9237206e38dc61b8a37106e18dc21b8237006df8dbe1b7a36f06dd8dba1b7236e06db8db61b6a36d06d98db21b6236c06d78dae1b5a36b06d58daa1b5236a06d38da6 else 0x1c4a38907118e221c42388070f8e1e1c3a387070d8e1a1c32386070b8e161c2a38507098e121c2238407078e0d1c18382c7050e091c10381c7030e051c08380c7010e011c0037fc6fe8dfc1bf637e86fc8df81bee37d86fa8df41be637c86f88df01bde37b86f68dec1bd637a86f48de81bce37986f28de4))) else (if page<61 then (if page<59 then 0x1cc639887308e601cbe397872e8e5c2a6a396c72d0e591cb0395c72b0e551ca854387298e521ca239407278e4e1c9a39307258e4a1c9239207238e461c8a39107218e421c82390071f8e3e1c7a38f071d8e3a1c7238e071b8e361c6a38d07198e321c6238c07178e2e1c5a38b07158e2a1c5238a07138e26 else (if page<60 then 0x1d463a887508ea01d3e3a7874e8e9c1d363a6874c8e981d2e3a5874a8e941d263a487488e901d1e3a387468e8c1d1654bc7450e891d103a1c7430e851d083a0c7410e811d0039fc73f0e7d1cf839ec73d0e791cf039dc73b0e751ce839cc7390e711ce039bc7370e6d1cd839ac7350e691cd0399c7330e64 else 0x1dc23b80a9e0edf1dbc3b7476e0edb1db43b6476c0ed71dac3b5476a0ed31da43b447680ecf1d9c3b347660ecb1d943b247640ec71d8c3b147620ec31d843b047600ebf1d7c3af475e0ebb1d743ae475c0eb71d6c3ad475a0eb31d643ac47580eaf1d5c3ab4756150a1d563aa87548ea81d4e3a987528ea4)) else (if page<62 then 0x1e3e3c7878e8f1c1e363c6878c8f181e2e3c5878a8f141e263c487888f101e1e3c387868f0c1e163c287848f081e0e3c187828f041e063c087808f001dfe3bf877e8efc1df63be877c8ef81dee3bd877a8ef41de63bc87788ef01dde3bb87768eec1dd63ba87748ee81dce3b987728ee41dc63b88a8e8142 else (if page<63 then 0x1ebe3d787ae8f5c1eb63d687ac8f581eae3d587aa8f541ea63d487a88f501e9e3d387a68f4c1e963d287a48f481e8e3d187a28f441e863d087a08f401e7e3cf879e8f3c1e763ce879c8f381e6e3cd879a8f341e663cc87988f301e5e3cb87968f2c1e563ca87948f281e4e3c987928f241e463c887908f20 else 0x179c3e747ce0f9b1f343e647cc0f971f2c3e547ca0f931f243e4462b0f901f1e3e387c68f8c1f163e287c48f881f0e3e187c28f841f063e087c08f801efe3df87be8f7c1ef63de87bc8f781eee3dd87ba8f741ee63dc87b88f701ede3db87b68f6c1ed63da87b48f681ece3d987b28f641ec63d887b08f60))))) else (if page<75 then (if page<69 then (if page<66 then (if page<65 then 0x1fb83f6c7ed0fd91fb03f5c7eb0fd51fa83f4c7e90fd11fa03f3ca910fce1f9a3f307e58fca1f923f207e38fc61f8a3f107e18fc22a183f047e00fbf1f7c3ef47de0fbb1f743ee47dc0fb71f6c3ed47da0fb31f623ec07d78fae1f5a3eb07d58faa1f523ea07d38fa61f4a3e907d18fa21f423e807cf8f9e else 0x2032406080b10152a484050809901220224040807900e201a4030805900a2012402080390062a2a40148021003200440048000fff1ffc54f87fe8ffc1ff63fe87fc8ff82a683fdc7fb0ff51fe83fcc7f90ff11fe03fbc7f70fed1fd83fac7f50fe91fd03f9c7f30fe51fc83f8c7f10fe11fc03f7c7ef0fdd) else (if page<67 then 0x20ac415482a105320a44144828104f209c4134826104b209441248241047208c4114822104320844104820103f207c40f481e103b207440e481c1037206c40d481a1033206440c4818102f205c40b4816102b205440a4aaa1028204e051881310252048408c81115202042408080f901e203a407080d901a else (if page<68 then 0x212c425484a109321244244848108f211c4234846108b211442248441087210c4214842108321044204840107f20fc41f483e107b20f441e483c107720ec41d483a107320e441c4838106f20dc41b4836106b20d441a4834106720cc4194832106320c44184830105f20bc417482e105b20b4416482c1057 else 0x21aa435086990d221a2434086790ce219a433086590ca2192432086390c6218a431086190c22182430085f90be217a42f085d90ba217242e085b90b6216a42d085990b2216242c085790ae215a42b085590aa215242a070710a7214c429485210a321444284850109f213c427484e109b2134426484c1097))) else (if page<72 then (if page<70 then 0x222a4450889911222224440887910e221a4430885910a221244208839106220a441088191022202440087f90fe21fa43f087d90fa21f243e087b90f621ea43d087990f221e243c087790ee21da43b087590ea21d243a087390e621ca439087190e221c2438086f90de21ba437086d90da21b2436086b90d6 else (if page<71 then 0x22aa45508a9915222a245408a7914e229a45308a5914a229245208a39146228a45108a191422282450089f913e227a44f089d913a227244e089b9136226a44d08999132226244c0897912e225a44b0895912a225244a08939126224a449089191222242448088f911e223a447088d911a2232446088b9116 else 0x232646488c89190231e46388c6918c2316462873291892310461c8c311852308460c8c11181230045fc8bf117d22f845ec8bd117922f045dc8bb117522e845cc8b9117122e045bc8b7116d22d845ac8b5116922d0459c8b3116522c8458c8b1116122c0457c8af115d22b8456c8ad115922b0455c8ab1506)) else (if page<73 then 0x23a247408e791ce239a47308e591ca239247208e391c6238a47108e191c2238247008df91be237a46f08dd91ba237246e08db91b6236a46d08d991b2236246c08d791ae235a46b08d591aa235246a0a8d91a7234c46948d211a3234446848d0119f233c46748ce119b233446648cc1197232c54248ca9194 else (if page<74 then 0x241e4838906920c241648289049208240e481890292042a8655149019202240248008ff91fe23fa47f08fd91fa23f247e08fb91f623ea47d08f991f223e247c08f791ee23da47b08f591ea23d247a08f391e623ca47908f191e223c247808ef91de23ba47708ed91da23b247608eb91d623aa47508e991d2 else 0x249e4938926924c249649289249248248e49189229244248649089209240247e48f891e923c247648e891c9238246e48d891a9234246648c89189230245e48b8916922c245648a89149228244e48989129224244648889109220243e487890e921c2436486890c9218242e485890a9214242648489089210)))) else (if page<80 then (if page<77 then (if page<76 then 0x25204a3c947128d25184a2c945128925104a1c943128525084a0c9411281250049fc93f127d24f849ec93d127924f049dc93b150f24e849cc939127124e049bc937126d24d849ac935126924d0499c933126524c8498c931126124c0497c92f125d24b8496892c925824ae495892a925424a649489289250 else 0x25a04b3c96712cd25984b2c96512c925904b1c96312c525884b0c96112c125804afc95f12bd25784aec95d12b925704adc95b12b525684acc95912b125604abc95712ad25584aac95512a925504a9c95312a525484a8c95112a125404a7c94f129d25384a6c94d129925304a5c94b129525284a4c9491291) else (if page<78 then 0x261e4c38986930c26164c289849308260e4c18982930426064c08980930025fe4bf897e92fc25f64be897c92f825ee4bd897a92f425e64bc897892f025de4bb897692ec0b4c4bac97512e925d04b9c97312e525c84b8c97112e125c04b7c96f12dd25b84b6c96d12d925b04b5c96b12d525a84b4c96912d1 else (if page<79 then 0x269e4d389a6934c26964d289a49348268e4d189a2934426864d089a09340267e4cf899e933c26764ce899c9338266e4cd899a933426664cc89989330265e4cb8996932c26564ca89949328264e4c98992932426464c889909320263e4c7898e931c26364c6898c9318262e4c5898a931426264c489889310 else 0x271e4e389c6938c27164e289c49388270e4e189c2938427064e089c0938026fe4df89be937c26f64de89bc937826ee4dd89ba937426e64dc89b8937026de4db89b6936c26d64da89b4936826ce4d989b2936426c64d889b0936026be4d789ae935c26b64d689ac935826ae4d589aa935426a64d489a89350))) else (if page<83 then (if page<81 then 0x279e4f389e693cc27964f289e493c8278e4f189e293c427864f089e093c0277e4ef89de93bc27764ee89dc93b8276e4ed89da93b427664ec89d893b0275e4eb89d693ac27564ea89d493a8274e4e989d293a427464e889d093a0273e4e789ce939c27364e689cc9398272e4e589ca939427264e489c89390 else (if page<82 then 0x281e5038a06940c28165028a049408280e5018a02940428065008a00940027fe4ff89fe93fc27f64fe89fc93f827ee4fd89fa93f427e64fc89f893f027de4fb89f693ec27d64fa89f493e827ce4f989f293e427c64f889f093e027be4f789ee93dc27b64f689ec93d827ae4f589ea93d427a64f489e893d0 else 0x289e5138a26944c28965128a249448288e5118a22944428865108a209440287e50f8a1e943c287650e8a1c9438286e50d8a1a9434286650c8a189430285e50b8a16942c285650a8a149428284e5098a12942428465088a109420283e5078a0e941c28365068a0c9418282e5058a0a941428265048a089410)) else (if page<84 then 0x291e5238a46948c29165228a449488290e5218a42948429065208a40948028fe51f8a3e947c28f651e8a3c947828ee51d8a3a947428e651c8a38947028de51b8a36946c28d651a8a34946828ce5198a32946428c65188a30946028be5178a2e945c28b65168a2c945828ae5158a2a945428a65148a289450 else (if page<85 then 0x299e5338a6694cc29965328a6494c8298e5318a6294c429865308a6094c0297e52f8a5e94bc297652e8a5c94b8296e52d8a5a94b4296652c8a5894b0295e52b8a5694ac295652a8a5494a8294e5298a5294a429465288a5094a0293e5278a4e949c29365268a4c9498292e5258a4a949429265248a489490 else 0x14ed29d853aca7514e929d0539ca7314e529c8538ca7114e129c0537ca6f14dd29b8536ca6d14d829ae5358a6a94d429a65348a6894d0))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 29, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.u25Bank18085]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<5469) : wantedMask i=outRhs i := by
  by_cases hh43 : i<2752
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
    · by_cases hh32 : i<2048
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
        · by_cases hh29 : i<1856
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
      · by_cases hh37 : i<2368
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
        · by_cases hh40 : i<2560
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
          · by_cases hh41 : i<2624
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
  · by_cases hh64 : i<4096
    · by_cases hh53 : i<3392
      · by_cases hh48 : i<3072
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
      · by_cases hh58 : i<3712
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
        · by_cases hh61 : i<3904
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
          · by_cases hh62 : i<3968
            · have h := outPg3904 ⟨i-3904,by omega⟩
              rw [show 3904+(i-3904)=i by omega] at h
              exact h
            · by_cases hh63 : i<4032
              · have h := outPg3968 ⟨i-3968,by omega⟩
                rw [show 3968+(i-3968)=i by omega] at h
                exact h
              · have h := outPg4032 ⟨i-4032,by omega⟩
                rw [show 4032+(i-4032)=i by omega] at h
                exact h
    · by_cases hh75 : i<4800
      · by_cases hh69 : i<4416
        · by_cases hh66 : i<4224
          · by_cases hh65 : i<4160
            · have h := outPg4096 ⟨i-4096,by omega⟩
              rw [show 4096+(i-4096)=i by omega] at h
              exact h
            · have h := outPg4160 ⟨i-4160,by omega⟩
              rw [show 4160+(i-4160)=i by omega] at h
              exact h
          · by_cases hh67 : i<4288
            · have h := outPg4224 ⟨i-4224,by omega⟩
              rw [show 4224+(i-4224)=i by omega] at h
              exact h
            · by_cases hh68 : i<4352
              · have h := outPg4288 ⟨i-4288,by omega⟩
                rw [show 4288+(i-4288)=i by omega] at h
                exact h
              · have h := outPg4352 ⟨i-4352,by omega⟩
                rw [show 4352+(i-4352)=i by omega] at h
                exact h
        · by_cases hh72 : i<4608
          · by_cases hh70 : i<4480
            · have h := outPg4416 ⟨i-4416,by omega⟩
              rw [show 4416+(i-4416)=i by omega] at h
              exact h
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
      · by_cases hh80 : i<5120
        · by_cases hh77 : i<4928
          · by_cases hh76 : i<4864
            · have h := outPg4800 ⟨i-4800,by omega⟩
              rw [show 4800+(i-4800)=i by omega] at h
              exact h
            · have h := outPg4864 ⟨i-4864,by omega⟩
              rw [show 4864+(i-4864)=i by omega] at h
              exact h
          · by_cases hh78 : i<4992
            · have h := outPg4928 ⟨i-4928,by omega⟩
              rw [show 4928+(i-4928)=i by omega] at h
              exact h
            · by_cases hh79 : i<5056
              · have h := outPg4992 ⟨i-4992,by omega⟩
                rw [show 4992+(i-4992)=i by omega] at h
                exact h
              · have h := outPg5056 ⟨i-5056,by omega⟩
                rw [show 5056+(i-5056)=i by omega] at h
                exact h
        · by_cases hh83 : i<5312
          · by_cases hh81 : i<5184
            · have h := outPg5120 ⟨i-5120,by omega⟩
              rw [show 5120+(i-5120)=i by omega] at h
              exact h
            · by_cases hh82 : i<5248
              · have h := outPg5184 ⟨i-5184,by omega⟩
                rw [show 5184+(i-5184)=i by omega] at h
                exact h
              · have h := outPg5248 ⟨i-5248,by omega⟩
                rw [show 5248+(i-5248)=i by omega] at h
                exact h
          · by_cases hh84 : i<5376
            · have h := outPg5312 ⟨i-5312,by omega⟩
              rw [show 5312+(i-5312)=i by omega] at h
              exact h
            · by_cases hh85 : i<5440
              · have h := outPg5376 ⟨i-5376,by omega⟩
                rw [show 5376+(i-5376)=i by omega] at h
                exact h
              · have h := outPg5440 ⟨i-5440,by omega⟩
                rw [show 5440+(i-5440)=i by omega] at h
                exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<5358, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.u25Bank17474) j)) : ∀ i<5469, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  exact U25CarryPilot.exactCore
