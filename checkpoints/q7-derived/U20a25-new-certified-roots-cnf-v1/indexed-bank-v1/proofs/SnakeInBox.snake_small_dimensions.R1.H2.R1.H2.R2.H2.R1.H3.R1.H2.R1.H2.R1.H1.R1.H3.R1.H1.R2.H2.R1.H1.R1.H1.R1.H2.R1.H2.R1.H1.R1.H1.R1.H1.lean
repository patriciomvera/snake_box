import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
    let pair : Nat × Nat := if page<89 then (if page<44 then (if page<22 then (if page<11 then (if page<5 then (if page<2 then (if page<1 then (0x4872f8603b24028070603048631d0090e29018406053383224f1329100421080201af143c031e0502318a018040200404318a0180411f1818060230dd59304f0908030d02160a02070802022a0a09030909032eab028b30027e4f0908100904019d0c40030d0315070201c020180304161c1c05050e0407080302b301c020190611060201e01807030e050203c4041c190c050230e002cb20510f072907033782082913040332dc01c0160a10010e070303c520020518031d070c05031b02a201d920010f040b080332dc01cf0220040a09070203cd08180808080408080214111c030c05045b33a10401a4040c030306090236ee04350321050336f22d0803041d06030403211403091807032f8d02b449082f2908101409032ed802a148496f09010211090302bd33d2205b39050401af260a0c1a05042d33cf01800e140d2507053793010603d5010603d1010603cd010603c9010603c5010603c0201008040301b333990f1119074f312107080b0403120b050b0305040309010205020031be018602010183010101e0100807040201f008040341050104b43284380c0228060103ad010503a9010503a038040321050102e9019e2e31e1180809372024190b0131cc201805057a0414080101952b3906180d06011001d0010f0c010209040c0a0101c020100f040201c0201c030905011001d70a0e10080706080101c02010080705060132c201023698018c02020185010204010201c02018070302040700,546) else (0x71c0d0709031f0a080133a155081311033c070236ef01083801a80208349910102510080729080401c020100304019f2127090f050333c4360c251d050608042511070504030c09030425040c030309070133e5040801c80402380102202002021801023001031010020208010233d21c030c0d1c018f070333e5091728030185060333e50642030e7706033c01031c01030c0408030103db2fb103a310542018070201b531bc1b02e00b601f180d1c03110c0234af01f807033d0451070330a402e1018021120e150808021b02bb1601b11910060404b5328a431d14040f070332dc507f071a050630fa01b608043607050401060a0403b031021005080603260a09081505040c080703120504039b0832080705100305070a0106010102a101a9163201071003130902318c7c04371808251208027131e601832718100f050801061ad20202061ad102023c01022ed903b308670403202002021c0102300103101002020c01023801031801030808020204040201339e4029010f0f060301cf140d0305018732ff01e0030701a708020e020806042d33d901e003071b028301ce1210010707410902328604083404173907023192740c2f181928070236d7032404280503031c0c1025050230ff01f00708063b582008043485120807110f2103050900,485)) else (if page<3 then (0x19c0b08042a05075b33ae1b027c0f10230204010902180e020f0385070f121c04010509150b0204b531eb1f241c1c0401170c0a0230b503953302030520030f09012f30871b028301804e121001460a0201a708020707020f070301e0100b030401e001100a0438060201d709100f0533060231863b0410018c050333d43003040c1406032d01f92fd601b0301c0606780b0a030199070f0918050433ef0f07120f083007022f8502b301804020050332b102b121780e0802100f11270b0231b8372020690126070236da0c35030436e605300f1c050201c027020431c61b213807180818080302ea6018072612060302a301af1237040401c130070718050201f008070315050201c03008070513060201c30419100403600197080c04320f070333b62f09172803462007090f0b02318a7b085d0118060332dc01af180f0a110603318a0180600117050401c106190305461a20401f0917070620401f09080f1110010e0a0232d05c643e0d050233af01fc0d375b20060401c01b0204019f300c24040337241b0a0e0c0603100807052007060332d001db1012040401e101061c0e1b010205033a03d61a02010c060204b52ebc1c03a90188050302eb308503bf67040435aa08385030050401c01728030332c202e901bd0226050302a72801980f040602a728019f083005230703180d04081d0b0603318a01e11806040301e535b1020533b10280020535ed29204818240604338d03d8380319010408080271018007071206060201872d02a52d32a8045c350803378a042510040301b72c2d33d2111f030f2620051c0309030c100101a9107061020d0f090335100b050d00,610) else (if page<4 then (0x32e14e01fc024201810301170102180c0103953804061203031508010189018734c8020606171108033001cf12120c30060201e0130c032d0502160a08781f050332d37128072105043384502047091728070201f92f8503ea0921050301e302a42f8502d80192200a1e080233ac303817141406022f8502b301b7092f05032d33fb01b73018050333ac095d190302021108032d33fb01b345040401c137020436a05f210707050332c401e70a08040401f1070106040371412317040401c126140410050232d5504f1f01390603019f3029030301b501cb318a3e126e19070402d001072d02a5318a01cf0821060301c001200304018e320f1217050336de24190a12050302ff30f9310197380504018e32200f040432f004b7020504a80f0709070502019901020b3601030109020d0b0301c02117030404b532ae380505120106080201b55b01f72f8502eb018a39070304872f8503ea0c38050336fb0417030436f60c14030402d2318a2501aa082406032d3488713e2e020208070c0a0330a1028b30027e4f21070401b55b01f72f8502eb018821170304140b012f9002f8041f14240f1a1309010601900a060107010612210a02318a01801f221622090702328a5d030117010207080201db100e01020304070201c00f111f0311060101b11ac6020201b31ac50202328804018303024001023001020801020410020133cd0411076e08100202420a0233f20c0a080302020807350a0201852f34bd0265020c35010301230c0236da0107038c180206039b142904061e060201b35d33d5020a0204260c022c01021d1f030205061d0f051600,598) else (0x36f210020510038c1c09031904062d090101f730cf01801031370602030c09031507192b080132f003e707181805032d5b2d32d357204039080433e701f00f0a373c0f0d0f090301e30d080720050232f003a641071424060301b728020414040b0d0818060201b530a502f16011012f070331b87a064017090f070201c11e020401ef010801bd2001b60812080712080334e56b0708190f080a0e090201892d31ba1d03ca07490703338d03ca0f0a0e29060330a403e10207070a0719080356230187030434d6380501a2040501c01f0811040331bc1d02a227176a0e0107320807240d0130a402df3a0302040c343001110b022d33f901df120e050301af1138030430fc0190084f1105042f34ab0d01b3040530fc01900858040501c03008070321060101b11ab6020201b31ab502024001022d33a901f807213306022d33d901f0080724060220010232a96e0c09040208010204200201038c090309031c2507020c038408020b02151e13090236da28020636fa081904060e060202850804032d0807051f09013191792618110504318a0180400f082106022d01f931866f1c042c251c09024330df7a064021060331850185241802021c0401170a0230a102bb01802f04052f853f02fc26091819100802318a018040200f0503600e080903060807120e090b02328a0e1808060c17110705041b0c01318a0180370a16210603318a0180370a1f18011a080133d16116380402318a0180410e0824060201895b33c9021c601f0938090336da250335040301bb140c21040301bb14111c040332a55940241b09180318050a00,591)))) else (if page<8 then (if page<6 then (0x1e018060111050102d75028060105040612100a011001d0100e010504060a090101c020100f040201c0201e030301c030020401e0100e01090501042c040802051d04080101c0201008070306013796020f0705040502050c0a0230b630024e304f0504081002120c030201de020e020d050402060a0035bf010402e001041201030a083c01980401123c0203123a020501930501123c05187b05012f01b530a302a337062a1038740a0101e132f6040b0f23180712166c0b01018701e132f6106c0c0b610801123c05385b0501018631ac01a8480f061a40300703520c0101b3018733bd145324500701018933a31812025a180408490a0136de080c030336da150318040236e3130903084806012d2d2e2d3284141101f807030c1217780e0202e0123c030302e012033954050236da0c0c030336e30305071c050233a34c030c1018060231d802da062a2404410f0802028e33bc0408550f15010b07440b0101e0100807040301d709100b040341070101e1338440432105021010020218010308040c04090503080802021c01030c0103040440030136e308040321050203a4180403113f060131e5123c05570502318a1f0e12413720070231865b20083d1b06025b02a7318a0180082f0719080202a72ed802d10e0b0a020c2f410a03318a0180083817050232b20608380801020c08025b01f92f8502b301804f06032f8502b30180400f083c070132d458062208381e35080131b87a060859050201f92f8503b3370921060231b87a0640170a32070136da0c090324090603038c0c09032904062d050900,585) else (if page<7 then (0x100102380103180802023e01031e0103060210030101bd12020601c30c111e01090f070101c02018030401e10e0907050d0601082f018029081106070331b857206024050431e6094e3222220408080201e1170705030a0601380102180102300103101002020801023e01031e01030e020803010401013e01021e0102300103101002020e010238010318010308080202060202012f33fb42027c30080721090236d1010703930107038b01070387010702ff402010080601070800021e0a07070709010e0a0a0202d219200704130603019b01ad02082908080806080a0302eb010702e7010702e3010702df010702da010702d7201008040402b3182212060703040409040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f008060141050101bb350f030201c0300807040230030606040201c0300e030301c038020401f008060121050131f5150f111509016918090132ac2a56402a15090810090a0201c0201807040201c0201e030301c038060111060600,386) else (0x36d608490705050543380510030407070301b70a3803044601ed01a61129050502b301c0020602cf040806105a1006020e0220190d04517f050c100106070301d90719040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c060101e001180605050301d7190f03023306022d31d301b81f09100f3a08670a036001970809073206046001900f091f1a0f0f080202d030e61f101001a110030c090a0101e019040205050707010a290609060516070201c02010030401c00f18090f0306070130e60180402010050303d730dd2702065a1e0809340d140c023487320631070185060433f701c31d251008060201b828100f3a08670704019f28082104042d31fd018e11411e010925410a0501c020020501c11f10030432ac3050018404090f0f0803080e0a0711050401c10629010e05030a764019120f05070401c02011040a05030801d808070a04020503050a0201c0201f030401c030020501e0100f0302040601318a0180053b200117160802018e322117070503018e32201801060f0208090010100202180802021e01030e0103060240030132c56801fe060c01860130050207220c0120010230100202380103080802023e01030e0103060220030101c0380705090a1807015b33e76001271d03010e090102160d0102b201c30c111f05020180780705091006021001e10707090706020601da0303190204120801300102202010070400,535))) else (if page<9 then (0x33df01dd0206348301b90206348f01ad020601a7080623040501af300206348f01b011070811060401c001060f03020430050501c1010633c6404510052f060531d0172945040e042e0805348701b52c030534a83501aa110405180703020c0806042e34fd061e5a180e051e07070b0301e70a080605050201c0300f030401c038020501f0080703021c0601338e610f070918190f190901318a0180370c14210602318a7b083d2018060235ab021c29371807060b1401040e0d04192603020c050502eb33b5373f0a050632db01913f030707070504180a01318a01800d3339050234880180570a180502348801804f200901170701328a183f0a07110603318a018060011701021508012ee91d02b2776226060234a6019d1a3a0e050334a6019d1a3a070710070232f004aa0d070907060235f6562a2a18050332d401853b38040402b301c02018040431a702b301cf20090106110801338d03944f1e120e13070201b22c03010e050e070201c0201807040301d72404030e050132ee66051307071a1a07220a0201c11e1907140d06012f339177330214300f0a1f1f120e150e0231bc02bf3e78082e04080705100b02318a01804020180503329302ad48086007090c08022ed802b2018038280504318a01804020190503318a0180570a180b06020381318a2d0b1f0a1f27100908300104070f022f33a5353248050331b841401046050401b718082804031e625f19070519070310570a4f270a0e050b090334a9780a021c172107042d33af01bb25040501c020020501c11f18030402bf01c329040807090704018a45181e05130407050c080b00,600) else (if page<10 then (0x420103083802022020020204a201032018020230010310100202018d333f03033001031008080301400103200103211ab20204231ab11e0206050120100e01077d0602400103200402020202040301308a01e0180d6a05034a0104201f02022e30ce019005035116031c090231e84702043001036a0104610104100f02024a3802037a08070109050061480c0305073507420f0f410c0101e0100807040301bd01d60107120906033e0901767a19030533fe0712030501e010020501e10f0807040301e010090605050201e0100f030401e018020501f0080703023c060132d32603486739060102e931c3113f78050233ef0f020734b96a0e010712060536d70f0a0f080719280801348701bf02080720060201e1170106051b060201af1435030335ed571a111028060302a301c0012f08050301952b310707050202339f38018a2e0b060332ff01b808030421060101c0300807031e0601329702a80402019720060233ae29018803057131e601832718050301b1102f030435ad7e12070920060535ad7e1909150b060f080301af12300e04030e724f29070509070301c027020501c1261107051c080700,429) else (0x3aa010503a7010503a20105039f0105039b0105300c0222203006040385012120040c0222080136ef1008071108060336a0241a142e05043e5722281205040e2807050c2c04252b01290707071f0f0104b5328a052209100f111809022f01cb318a1f1808465c0803318a4f36020831210703318a01800532181217160801318a0180053b0f2a0602594016290702081001150a0131a237400e1a184314080101952b01370710060231bc02f75d6a040432f003d463030536c42b380709050301c03305070402018e32210e090106070201e233cd11018a0719060435af7229091724040f0801338d02b2018e3204180203170304020d0d012e2ed802b2770940172d0802318a0180053b0f11180c080202cf019807051c1c041807050a0b0101f00807030213060236fb1b0a170304080702318a0180053b380c03070a0900339a0711032d1015018a0801018001011010020218010308084003012001035919fa02045b19f91e023e050120043c030134ef71370301048220020238010320085810040331bc02fd29283f1906040608200b011e1ab802031e1ab7020340010308021e03010804020202021c030101cb2fa1018801b60832010701970902103002022020020204a2010320100202380103180810030140010308020e030136cc4d1f0203040d070102020c090400,495))))) else (if page<16 then (if page<13 then (if page<12 then (0x2b301f0020601807002065101801f030601e0100c03030638070134b00f15036410080102040517210d0130e3039d2b070a020a0702038c0c41030436eb010603ad010603a8010603a5010603a00106039d01060398300c030918060133af02a0071504403b0908030904140d0101c0201c03030e0601048931e1045c41050331b47e02611b0c06025b651b101405032d358d5b045c0505019f1c41030401c13b020401c11a21030401c020020501cf1c02181c050401eb021804140403070301e11b020532d07477110102060302fb5e020702ae01aa1c0218021a0201090a0201c0201f030401fc0303060402048731e304253741080408090135cb0c080a0e0513070233ad323707170b154e040106080c0202ae01817e03043a03d4020802b101dd021a0201090305090101c020100f040301e00709070803020c080034e10101019d33c6020133b0010132bd01017132c30c01a3040133b40c0201a1040133dc0102038b018702010180010160010140010130010124010136b84423030122010133c601801d030110010101fc030909040101c020100f060501040101020b020001cb30f7010b091102013c1f0437370d01032119040f24060103af300c02220a0600,454) else (0x3a6010603a30106039e01060397300e010918060131b201803d0a19071712080160673701111027070460673701111f18070435ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a1701060b070101c0201e010905022f864503c7041a010306080201c03e020501e01e01050408060101c00f14100c050230b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e030120083803012f8502b3018040202b060133b1040c04080601290f0a5a0b024001021001020420020102a432a3020208180201318a6120105e0913070110300202201010030132880a02065d0c06070240010320010304020e0301400802020206080301043c020220200202201c020230010310100202300103100c04030101c020100c0305014001032001031002020d0400018060100c03033e07012d32cf0180610f18060233d1611b0c0402027e6010020d0603018060100c03050302b301dd031d040401fe01eb060c020906022d32cf7b08382522070332d16b10086d120603018060100f04040180601c030306380c0800,418)) else (if page<14 then (0x2eef02ea40090180050232810e7b030202a52dfe03a2200403318020170971050230a302f32f090c0e6e070201c0201f0306050220200185030331b11041030531b1210f051c156f070301c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010160200202700103101002027e01031e01030e024003010180010320010310043c0301018001032001031001030208020204043803014001021001020220020108180201103002022020020208180202201010030140010320010302040c0301200802020404080301202002022d31fd019f411e0109670803201e02021010020230010332ac01c03f0a07110603100103020e020f040030ff01f00f0504384c0614090233a16a060e060502018060100e01053c070130b71b01fd542c5d0310180902018060100e0109060202b770040a01030607020180600d120404018060100f04040180601e0305018070020601e0100e01050438070136e60a290f061b060136e9010603ab300e0109180e0700,384) else (if page<15 then (0x101010030133c42807122603020517090230b61801a83f0a0806090f090132e002cd02027a07180939090232dc7d32180f0a06030180403f0a071106020180403f121005024001032002020222022a0d092641010e090103db2f8502af5b045c44070201c00f3003061b06020180403f090b100602348f69671d07050240010320040c030101e00718032d050232ac0180403f0502210702018d33170a1e05022f8504aa02034001032008020232d401853b39040335e6030704030a0603020602020e571b172a1a06030401030201914d030a12020408090101bd12111e0109060236cc4d031c0207050701018d33201807050311080031e601022f31b702018004012f851a02c739081f7a070131ad3708017905012ed2181b516a018f202011280a022f8501bb01af141d100603318a1c03110c03090418780a012eea1b01bb0196193128017709012eea0198340a01960c0d110303100a2927140f0201e0100f03023c060101e01f020501f00f03020438060134c4500a26262a060104872f8603a9096127060101c0300f03021c060130e901d501b7070929060908190a01019e2f85038a100189050230a3038a10206905023381107613040201c0300f0303020a02290a090602338110018303042eef038a10086f0c060401c03f020501f00f030204180601328f200183030234ae03100f040230a20390030710041559060a0e0b0131e1010431c320200185040231f9200183030301c0201f03020c06011731c2202066200b100800,557) else (0x180010104892fd901c91f07020305070f1a19274f0e011b02d1018903031b03d109200402101040030120010310023e03012001031004020202023c03015b01f730f00180600102250f09021b03d12903032001031008020202060202040438030132f91b3708213037070101ff060a20040231860553281817060232c51b02ce7c10201007025b32e901806001021c090f08300b0132ae552b1828442b070133c401032e338006127705023392023b400402202002023392026b0303339867020333b54a02033010020233b2126e030332914f02047032d63737040334ab0104019d3390070920050101f00f05051e1906024330b70180403f0a071f080140010310021e03011b01db767a0f05043b080240010310041c03012f8502b36120105e060230861b02d8018230180602028a60601f261206023392027b0303400103100103019d3397020408783e0908050233d701e52d07070502020602020404020233f8482a0186040433f801ee030704031807014337400917050136f018110e010915070132ef010331d9023b400402103002022f85048a020330b801c03f0355050320200202201010110400,430)))) else (if page<19 then (if page<17 then (0x24010135ad7e0711312206011e010110010103e01637090401380802010402060301308601e01c157205023c0102380802020404020140020203014201b607122907210115090001872d0187019e2d5b2fce01af490722730c0136e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c0424070136e4010534d437020432fc7d0334040407061b1c0414060203953802020212060201872d34e248030203300f090336e3010603a5010603a00106039c01060399010603950106039038020507050307121c04060e090236960a3e050c270a0e0803070801101d0a09070302eb308503f30c2711070510090132ac245c5f081a070107100a024c3303020202020608040c3303020406020c040c0a012ed802b201803f102a0602318a018708022f21180b0801038c0441060e07060236fc1d03030533a40287018c1c021602010912030b0201bb061f1c040433af01fc020a14247e031b0102090c0136e339031409070601601f0302041724070301c01b21030401c0201c0303060601018d2a183004022d31c2018d6001980708074a090301e32d34c70711480603019f222017070502402817050518060301c021170106050202a5318a01800532250517010204050c0101be1d021c010207070201c0201807030214070034843b040201ca110600,509) else (if page<18 then (0x180010340010308100202040c1003012f8501eb01e01f0908032d08022e2ed7028b01c03f090810090901200103081808030130a102d82a281009600c05090140010320010302040403012d31aa02d423180601500803201e02023808020201c03e01050c0187060338010318010302060217040036e1010603a20106039f0106039a01060397010603920106038f1806011130060136a136072101190707020180350b350406060236f00906011c030121080135901b7e070708120705019907120f1a0706034001883601051c1e060418600b05018040380601051c070132f11b03d21230070713080132b6018078030312060201804137030401a907030e2a0706030180403806040401c03b0301110502018040380704040180403e0305018078020601c0380601050c10070136f0290601050207050e090101a320020532e102c901881e040501c1021d1e040361241d02011b060336fc010801be0108241d0201091201090801038e2316020109120102070a0101c0201e010504060134c612640a230e10070260019807120f38060332d42501b22107050201c02018030403018e301d1f0204031608000180010131b81a1603071007080a720a016001010801020440020128150200,461) else (0x40010320020603010a08781f230506012f34b4320520041b070240010320040202358f022e200a170603029034b432230303060909030a0201c021180204050101bd120e0a1701050119090030a201a21001c0012e01910701338801b71811180301850701328a010231e101022d31df02022eef02f04303022eef03902303022eac03ad0204018005012ed702f4407f04012f8501b301c01709220579080133a5200e127105012ed701b3019f22371806022f8501b301c01709220e700801308a01c020180316060231b0180202021c18030c0a6f0b0101b501b52eef02f210694807012eef03b33d43040101e0180703023c060101e0180711040201e01f020501f80703020c3006012ffa1001c0171803100f460902308a7c4420180a0f2b1b09022eea01ce7c442030012c1a290a0130a303a3170861050203903807030e1006013288010431db047c0302308601052fdb01fc156f040201c0201f0302040601329f035d2004025b028f31e1102e050531d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f0010201b201cf29071111600701200102080102024002011030020104a82802012d32cf01f8071110202108014331d9066104024040020278010338082003010180010340010308041c030104c0010201c03807019010170600,490))) else (if page<20 then (0x34c6126e03035d33e7671f0403038c0718030335bf01045b34e80204358f3207030334b113370346060140080120010308023e030101ff030e13040220010308043c03010233cf019e0105050233cf060e0401860103023b090101f8010612040301f807030f1e0502359901032d34ee02032f34b43a03032001030801035b34ef02045b34ed020434c2060180030403931801100402020e0202040c30030134b80a087804030a0851271f28060132f9033047201b25070132ac01b0103f03020221080133ae06126f040203b2524103024001020820020133ae21060c026418070434b3770e19194107110e230a0201ff050d1e1205022d01b733c60f0c02234820180302050d02021e020134a21709200180101807013298710b052057060201c31c20030e1706015001a807120f0f20070201872d31bc03a6483818070210010201952c2812041006010830481f07120f070133ac019f020232bd72020232ef01032f8503ea400302083802022f85048a02032eef03bb4f0303202002022018080301348859104e21200602318a018d330f080a17070202be2e32cb437a160707016001980703152a180702018040350a0513060232d401851a18380a0602081801c00206190600,457) else (if page<21 then (0x20200202600103201c02023e01031e02040301018040201c030501403e020220200202600103201e02023285432d020f05023c01031c0402027c01033c01031c020203012d01ca31dc610403018040201e0402018931bc206f1005024331dc020431df407d03030180403c0303018060020401c0201c02011b060004b1010101c0201c03040201c0201e030301c03c02010181050136dd0106039e0106039b010603920106038f0106038b1c02011130060136dd0106039f0106039a01060396010603920106038f0106038b3c02052f35830672031c061d020109180c012cd6067a06040101bd0a020601c007160a170105070102831e1e031b03031a0800018001012f2f2d33e10264070807510a012d32cf01f80711014e070101fb0411074805012e2d33e701870402028e2f32f5306f05025a3385014050050230f501ff061337232d070234f901032d34ce020334817a2003022d34e602032f33f1027304032d32ab01f803544806032f34b43203031808020235b2050199030332d4516e0140190600,390) else (0x3286010231dd01022d31db0180030131a21827031503060105040203750d0130861001a12f1c060604740901308601e01c06010d060231a24206081006060870090131a23f0306081001050402040a6a0d0101e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060101f731b70180240401319c1b0180061e050131b60401830303039d0106039801060394010603900106038d010603883c03030e10060131b7186806120c06011a0109090c0506012f8504ad02022eef0390019d0302328f01044331b62001830402309001c0013e0908100182080231f920087b040231d9401003033299080873040230a3039f1b0271050231d03f0505071a060a6809022eac03e0020302f0704d03023e02b13c021f023e030914021c0c0003af01020102040e101b250702202002023c01031c0402023e01031e010302020180030120010201fe010908130502040102024002010180601f06030835070110300201338f6007050c0c0402060c290b0101f731b724015b25060101fc0309191f21060140010201fe0102071823060201fc03091821050240010331f81a2503050a2c200802042002010818020131df403a20200606014001032ed801ae01cf111c0c393c041b0a00,468)))))) else (if page<33 then (if page<27 then (if page<24 then (if page<23 then (0x338201be054a73050130b201bd0624210870070130b201bd0624170613070230b201c3242604032f861902b1490710040b080330b201c31d28050a06022f8601a101f20710040b09080330c001cf111f0504016908012f02bb432eac02eb018006022f02bb2eef02eb255b42070101e01e01050438060101e01f020501fe0105040830060102e9019e2ee903bf070e322320090101c03e01050418060101c03e01050c050201c03f020501fe0105040810060134ae010433a5018903100f1e06000180010102bb01f830f603040e0f02053604021b610e012d33ad01fc0c0344060433af01fc0c0f384c06031c0440030103f0010220010304023e030134af01ff12160402200103040838030120010304100202020e020208083003014001020420020136d703221d031e060102e9019d2f31e118080937200a0a0235bb0704282a1a3b070802018633ac28083820011a080135af135658040335ab040b03073011132e04260a140d012f85028b01c7182009060301c01f20030608060206050c07200a071308011010020101cf102003060f060202a13e3a7a0e0c0601202004030133b301f807030e0829371f033e0b022f02a5328a05161c2918080201b501b633d4053209200117090234885828086c0403070104ac010201c03f1468040233c20180550b1f09083108026003031903061a031c0902038d02420418050236d7251d0e040301c03f0306081106024001032002020233af01fc024232113b0201030105090901021d1100,556) else (0x32ac0180403f0a050335aa08380180040501c10e30050404100452130e340205080301c03f0604040332e15201ff050c313942040107100c010180403f0504090f0701019d319101804044040c0c080130851c02d85b5718060201c10e3005050e060235ad7c07122603070707090a0132ac0180403f0908090708011801b70a062003150306200a00018001013281080872040132c51c02cc01934c05015b33c5086d040333dd2219100f09012608031e0240030120010302043c030101f8318a5030053b390701200103020838030120010302100202040c0202080830030135ad01930a20220501318a02880206010f5507033e0220030132e102cc01850e2d05022d31ab727e0f090731012f01090f290e0234e8437e0a080d060332e102c901880e0a231f070132ee07010831680f08051d0a0135f7661f1a0605020204020235b2024037031c23031c0901011a020b1a1b060101ff0608221805024001030208020234e8437e0f040635ab027c040b0a0623080335ad01840c171907060201ff0216062604060236d70102162b01030118090101091b1d020109130801018934a4021c4d2e2a0a12090132ee10317f050c060201c31c200a0711060140010302100202080810030131d902cc146a07211a150a090120200203010180601f090906290702019d3191018040480810011f090032b20102328701021732850180030130b201c01d0a1706047808012fb3029f1e2207170d751e0900,541)) else (if page<25 then (0x40c0202080810030130b858681709270a2620110f210c0001f831c010010608061103030b37720d0102860180600f10063b070101b5328d01800f401107203909015b32e75f210f52022508022d31ab0190600f0306083030031c090d0232e8750b3010030c0a071f03060c025f30700504030180601f030204380701018732f304180a08027c08020180601f03020c060201eb01e01f060b050203db30b201a01e221e060c0e1f090b030180601f030605030180601f05040401807f020601e01f0302040806020180601f0505073007010180601f060b01022d08012d32e90180601f030e07032d01f92fd6026a740c061633111f0c05070f020180601f0a080606020180601f0c08042907010180400b34031e060131aa0e4e0405181a05031d0a0235ec10102638051c070131b2018d020826061d03080235f760031c060b12070401b55b33e7600324100b02011b0b0132ac01c708300302021a080135f7630c1009031403060902713191552b400f060432ac018047083505032f02a532860405161c2508030180403f030204180701018040013e0505060202bf338b21101109050917350a0433b301ff2121361030050401170b011c01806309031005041c09031c0180630c100903190b090235f7630c10061d02010a0902019d2f3286040503173b0706110b0130e701a52024291320401f09080f110d020180403f030401c7041c18030e06020180470830050c060235aa01072d34e93f081801a0060430a1028b01c003052ed7028b655b040535af3c403f0404018040033c0905032d34e93f08380180060535b03b450a30050535af010734b07d0207359815019b030601c31c20030605030180403f05040401807f020601c03f0302040503028a606045030810200800,651) else (if page<26 then (0x3941503180425060101892d32d901f0080741010a0c0b220c0235ba044045040434e04d0190030536e3010603a4010603a00106039d0106039901060395010603900804032120060136d703110403101918080101b532c601801805190e2a03130a0136fe041904060e0601028f2d328b01e0100f030617350c03090d01338d03ca0711132c060202cd3e0503300a0e070234a908067211050501b70a020501c0013003045601a801180920070707050a0101c030080703022407000180010101f83197053d027b06016a010131e40718050c2d4007010180010320023e0301018001032001032f8501cd01ff140a04060202023c030101800103200802020206020204043803010180010320100202020e0202040c020208083003014331d9025b040232b206020332860104329c020457040232b20e0203328a084f0302404002022f8503ea02032e2ed802df0b0a023b3808032eef03b337030332880c2f03033280180817080a26070320202003010180010340021e0301018001034004020202021c03010180010340081803010180010340100202020e10210400,414) else (0x32a96e0c030301c0300f0302042807000180010103f05002013c1a9802023c1a970202100102080102024002012020020140400202780103380810030104b401020180010340010308040c0301041ad00202041acf0202400102100102300802020208020143329235018d04023b1a9602043d1a95043c040201ff050d0f2f050230100202300e02023808020238010308060202019d329b7c0e0302270700432ce70180030136e1050a180623060136e1010603a20106039e0106039b010603970106038f080601212006010180403803055b339301c11b011b0601050c0a012f048530a03835542f070401c0032d0807032607000180010150010135af7c1546040108010204400201202002011801011401010e010132936e0c090401400102380102040802013c0102380802020404020140020225040037040c04080703020c640a0136de0d07180425240700,335)))) else (if page<30 then (if page<28 then (0x18731fa100189040133c4010232d40102019d01032d32a90202329301023383010331e643020201b430a302f5022c05027132a3020430a3039d020433b40c02040180050133bb010332cf40020332ff1020030231ac01c03f03021c0f690801339001c00f210f0366070133c61d020232a020020330c101f007080663060132ee070404063b1e0862090131c401c335030431ab01cf2911040532ec030c0c092004080a1e600b0131c401b70c240a30060231c401f1070c1c050330d002c42107170504339421070c04071107033288380401050203190c015f0b0132ff1046030233c60103339801030390133d03021d2043030102d3329010043d050302d33290102021093f070101f0080703040602060103023c07015a33a026182f1029070101f0080721040201f00f020501f80703021c20060132ec3f05050710010302134c130c0133ab070977040231fa10100265050233c6160c4c12050132cf3010018304022e6f30a901c01f083a07032e319601c01f19290603339701046f32aa20590605014531fa02042f31e030100185050232d201042f32a5047c04022f3290102065050230d601f0080406021c5c08023291186814040232ff0105713290020532d13010018304037132a97a03033381102063040333c66e0c0204280600,481) else (if page<29 then (0x34b96a070708040e2f080135e301032d35b8020302be32f4020431d9018f020334a8080187030334e501045b34b80182030310010308010301e334dd02043485010433d701800601200502021e0202041c020236d30c20030101e334d7060103021c1f08012d33a901f807051c1718080130cb01f00f050418161108014001020810020133cb0408066406101820090234b86b07051c17090f080133a538065404022d33a901f80721050301f807120f21050201f80106210f12060234a5146a07070c25070334a5146a0721050434b96a07070812170a0802020e020101803d1229070509070133b55a020233cd01037131e67a4004020838020233fd010332d501aa020333eb4002033010020233ae30500f040234a7112a0180040434a7112a2957060a070233fb010432ca37020302fa2130030334ab0104019d3390020433de4f0709040230080803015b31bc020d0230e001ef083018380671130520110d0201852f34bd022d370742080336d70106038d01065001a8071230050336a03707142e05035001af1206200a070708014330e570503807051b1424120b0201af14240a0805024001031002060301400103100404290400,440) else (0x301002022c1ad802052c1ad73e020e05020c0402015b01b531c43801800a2e080a0224030f3e0e0201f0030c031f0619030801022d02002fb30390018f030133ab040f0182040132d001022d32a5020245328f01800301030c0c0920020a0222025e0b0101f00c030938050101f00c0321040201f00f020401fc030918200501019d3290040183040232857502050e050134ab0104019d3390020432fa02080b040133842b0d07165d060232857c040a04013592051a40050501349001020187338d02027131e601bd03027131e030100183050201cb2ed803ad700402338f0818630402318001c03f0505170f5112090234b20103019d339702033381010333e351020332910180060c040271329b02043285018008022c0500018001015b34b377030334e57202032f34bd026b10050234dd018202032f34bd027304030808020233a75e020333d70671030401b63383224f0f050333fe070140040110010308023e03010233d70a027a050431d0172945040e01033d090110010308043c030101b432bb0718040301b432c20810040332ee1007295709060333ef070f020705035b32d101f8071206073108012e237003022d5b34a2160a6821070234af0206066407070206122f290c00,460))) else (if page<31 then (0x48931e1045c20030607021c028a01c12e1305040180403f03020408070132e15201ff212136103a08022d33ab0801f10608210f0a090201b50c1e250507300700018001010e024003013c0101100103020838030110010302200202081820030101f00c03211d05013001023e021003010c010101fe0126020818060240010302080803013e0102301002020e022f03003390010232d301024332d102024332cf0180030132bf0e28200a18060232d83107070907050d59090101f00e010938050101f00e0121040201f00f020401fe01091820050134ab040f0301338a010432c901044532c7087804023397022051040201c03e010504082e070033d40101018001012e33d301840602066a030308450b0131ba021e7404020c044003013e010132c2140202100103040838030101f0030c03061823070110010304200202081820030101891ac60202018b1ac50202400102300102041002010e010132c9018002022f976e01b60a460a660a0909012c1ad802052c1ad70e023e05023c042d0300,387) else (if page<32 then (0x404002027131e67a03033392023b030333983702032f8a02c930080c3306031030020231f201d429020c0c24070234ac0c2905051748070335aa1030030534a2172948211710070101800103400103018701e332bb0e161a020e080134b96b06030507012b0d0901018001034004020202020c03011001ec030a033406022f33a70196026502030902330a0201b532ee020406020c64080631050b0d01012e2d2d34a02020501917060a0c0135b208061032301e20080233c467020301f831ce184f040333fb0104019d32e0020433c63730070905010180010340080803012fa002f40517090c54070234a217092048380a070202eb33cb08065507063108003299170d6304012d2e31d902d10e340e2851090101f00f0302043806015b01872f31f5080187043c29071206310d01338509104011070f112909015b33b301866a0708060433b301866a0906031e070201f00f03021c05020192020b0109050301f00f020501f106080306050301e332d76f043c55060401f00f05030401ff03020418050235af7c0f09031520070135ad7e0f0918011f070101f00f090315031d070101f00f06221905011b01db762b4f0f030621090231ff01f00f0702180306170901019e31cf1623087f060201811e213f040201ff030607110f060201ff060a030401ff050407180811070102bd2f32fe050408010906121d0504181010100132f10e061c4e220e12080201b432f10e061c4e1f030f090333856a010e130e01110e09012f86028a019f08191f29070230e201a404183f0504018041023c030608300800,582) else (0x2b803152a040501cb38071704041e21070704053f070304090712070201b7182906012106037a01c0043b0a080f0f080201c038072808050201c038072e0205022e213e0801b6030702151906040401090107080805090151170102a72d31d0154b0d1b42080171329b4b35040101f8060121040201f807020401fe011110200501010d1806130505070a1004520c02070f02270302050707220a030a3503020505121908030a350307170b0e470a0901712fb203957c040201b430a302f520601c04360800018001014201014001010a010101a50102400102040802010601014040020201c1370721210502780103380802020404020103df010303da010303d6010303d3010303cf010303cb040333040003ad041d03040236d703041e0405038c030919040536da1e04030536d822021d0201090701452d99067a060501595b33c64048090f081d010405320d000180010133be02047704012fa002ba3505050e096f080131de01f00708061a40070110023e03011004020202023c0301100802020206020204043803015b01b530a402c91b0203270c023320280d0102d231da0c290505174827090110200202021e0202041c0202081820030101ea01807f0603081f07012fa002ba0c29030205170e5110310c00,472))))) else (if page<38 then (if page<35 then (if page<34 then (0x35aa2020500a0c1d070235ab02116b0f040f110f070a0135aa103048040536d802041e1d0205070101ff020c0a2c050204010235901b027c0e050534b96b020b0135060301b55b34c80216062507032e35ab027c040635aa404107040536d701061e1f050335ab16330707090d13071e1d0b045934d202116b0708161a030201040d01067e7b06110703041c04030b01400102080102780602030133ad02820b062a0a370711300a0201b533a9771030050434a20f01072969060334a2100729571220070233ab018d6b07210f11070201805f100c04035c33c6170a1f51171d010301370c0004b1010133b601023388010232cb01024332c902024332c702027131e6350302019d32970401800401019d329b077904017132c30408780501338a010433b404080276050101b430bd02ca3b030271070101c0380601050c70070132f91b1e0a071063070101c0380601051c060231b601c3390212050301c0380711040301c03e020601f80601050c050302bb0e31030601c80f2c0707070310080231b601f51209040431b601f5150305318a01f8100206010f60080131b601c03828015f060130cf02df2b030231b601cf290625050201cf290724040233842b141604022a07070703021107020f331707065d060101b12a070e03100603101a070707030d070408102b071105060198083b070e030607030e520b0101c0380601052b060201c03b03011c14060201a33f0707101251360800,538) else (0x35aa01062d34b1771030050435aa202048040335ad01062d34b17a027c050433af01847802040e303c07090301f902042104022d35a402052f34bd0265060819070234ab086521040334b3066a030533a73d0b070f12060201f801061110050201f80711010f05025b32cf01f807110e02210801080103022002021010020201f80711030401ff050c070a050201f8030421040301f807111001200601368036110b1f050131d94c018601800d0d7d0c1e090134b201802202490b0c1c0803039803041f0404039807051a02041d07015b32cf01f80708171107022d33a901f803052f33a9019202640721070301ff050d0f040334b86b0718090f12070135ad01850e2a0402018d1210301907112708022e121058111f06022d33a50601f90608131d080234a20f0e23482106032d33a901ff03052f33ab018d720819060334a20f31480f12060334a217294804052d33a901f80711050433d801857a080905042f33ab01f8030734b96a070f0405019907070804052f33ab01ff08070210070334a5146a07130e060301e332cf018078180e0217080234ad01807e1514050335ad01930a0a1605023485018006731e0c14070234b96a070f120f060301ff081a0e080a060103db31d0060c0d410d5408027132f24c0302400103083802022d31d902c9177404082b08023e0208030134e8437e06040501fe0105090a29060201fe010e0a09050335ab02116b040b0d062007370b00,534)) else (if page<36 then (0x30fd02b1180f72070f07032f35a30703050706035b30fd02b1180191050434a50406020604660e0206120b0201f80705030401ff03020c040301ff060b030333ab018e6a070a07060302b11801880f0210060201f807050d040332fa01f807080a050301d201ff050c010f060234b96a070807040e070201ff030e030d05022f8602e07208100906025b32cf7a027c07110e080334c90711010d0220070101f807050c111f060101f807030e131d060101990707080120060201f807140418050234860188056b07051c070301f807140d0f11060134a20f0e03206917090801039a02060105080404080414080c0134b96b0608070c0604010605060709061a06090133cb040e094e130606021125040c0134a00f0809204f021817060a025a33e8610304050c0725090301b630871c0382480304110f1d0103380d0003af01023808020206020180030140010308047c030102a3140d21070772070140010308100202040c700301029c07050c310707056d090140010308010302200202041c02021010600301048731ef400e5c0501348d402056040233a538020332fc5110030332fc5a070654050102a620202108060150080132f102040d234806022e2d34a220204149070101b633c906067b050201b72d33e81056050335ba070231070703060d1a0a03060240030134b306090840191633080132f102047818050235ad027c071131060108010302103003012d34b96b060807042f370900,541) else (if page<37 then (0x432eac049003010180010132cf301076040132ff10086e040132ff102003022eef02ea40105605017132c650030131b001d9070907030c0a4c09017c0402027e010302024003013001012f02bb2eef02eb0180250601040103022020030101cd01fe01020c13070b11090101fe011110031a06070134e46a02140505013c01023e0204030101fe0102071820060201fe011110031d0307010201012f33ff018406720311111f090201b331ab72027c0f103131021c0b045b32c90201fd0207152308035b30fd02c9170971171b02013b0b00338901022d338702022d338501800301019d329002080b1161070101d001fc020141050101807c03030301807e020401fc020121040201807f06081320060135af027a0212060a0219070a0133832b0180030233ac01043381067a030232fb4071060401019d329b096c02053a07000180010171329b0e2f4005013c010135aa08385632050108100202020e30030108200202021e2003015a318c224048050240400202380802010180020603010439020034be1c11080710061307073a0b0135af7c07030e050201f80703020c30060132fe20044d07142d07015b32d101f807050c070722090130d002b118394f21060201f80703021c050201f807061b040230fd02b118090601881220380900,481) else (0x338b010510060920220c0602048732af080654050102043c030103f001020404380301040c02020808300301048732af0e2111220601028d173085028b3321060133ad01fe061329430603041c020208180202101020030130a103a20266040240400202023e023f0400592dd90180030133cb090555040101fe0105040830060134ad019d02401f15060201fe01090b2d050101fe01050418050201fe01050c040301fe0109030401ff05040810050201fe0114030335ad7d080e040335ad01880b0d2005010601f8010612050406080a09061a060101fe0111150219060101fe01020f130c11070135af7d0c120818033e080031ae01c03e0101820501018001015a3291041040050104023e0301380101020e3003015b31d902c91771030c2d080132df02ce0183030e2b06011010200301404002023c040201018001034002023d04002f33ff0184067203030e080201fc0303060830060101fc0303090c2906015b30b655220937091f08025b5b2d31ab01f0010e09031520300718250f0101fc03030618050201fc0309030401ff03060810050233a7018a08010564030506080e0b0201fc030c0c0920060101fc01020918011f070135af01910f0719050101ff0408030401ff090310040301fc0318041411060136d701020702191d023c090034833b0200,489)))) else (if page<41 then (if page<39 then (0x199070f02020e060234a7126a07070e0c0702018d7206120917060101ff05030911050234ad01800184010b100716080101ff03150c14050103880c11030d13060135af018912140c050133d8510193030401ff140418040233846e041f11050201f708061b0708060133ef070f02101106410800048a0101338301022d338102022f32ff0202019d3291020231fb010231e60103318c2b0180030131b7057b030133ac067a030101c03f020601df200302040870070131fb146c0301030306082b0306070301c03f030204050301fd0f0729050202180802030306082b030717080201c03f030e040302a4070f1019070a0703030603052b05052d3001c00f0504270908042f30ff01c044040501c03f05030501ff030204040402a4161019070208070306051c170a071007020301050a0e1b07070401fd16290502110960080133cb080202030306082b031e07080202a4161019070a150259090130f301f9261907050501991629050202180f080230fe01c03f1c080c51070132ec30140c0718034e08015d01c0112e090810164a090131ad01d00a0e030618070232ec490e1011050231d20201be02201f070a48090130a202d308030619030b0a470a0101ff030204083006013291552b030101ff03020418050201ff03020c040301ff0306030401ff0504081020060134e4056502144006000180010132e15201f807141c12780801019d31d8112b060e16070204872eea03c50e543f0600,541) else (if page<40 then (0x1e01008070302440700038a01800201019e31cf1623087f060140027e03014004020202027c030140080202020678030140100202020e0202040c0202080870030140200202021e0202041c0202081802021010600301140d021518101207020e01cf22050405050401460a012d018834a50477050233d410644004015b34b60864023e060135b2185f04040202023c030133af02910a441c08060202060202040438030131d2403302330501019e5b318b22370918070234a50477100402020e0202040c0202080802025b2d33e0450183030507022d33ab02062d33a901ff03020330070135af7c070e040235af01052ff602cf7c0c092a060101ff03050c24050135ab027b03036a010302df3436200402021e0202041c020208180202101020030135af7c0d17040201fc0309081005020389030b0602040a070201fc0311030401ff040d07091b060101ff0c0c0a040201ff110704061a0601019c2ee902fd0920204818080134a70c066a0721060201b533a97c018304045c32fc0185730705042d33a901f9030533d801857406040435ab027e05040401fb0411030301f807050c04032f33ab01f8070a071017410900,436) else (0x31fe01e0030d500126100909013386204039060501018a308d02d0072a10050a0306013b0c0233fc054039040301e0100f0302044807000180010110010208010202200201200102080102021002016020020270010310100202100802027e0208030101800103200103100404030110100202100e020231cf01e35d3d040318010308080202180103080103020602030101e010080601470600018060100e010504460800018001012d31f102bc0324293b24080134b9063107440502100102080102042002010b040c04110501200102080102041002016020020270010310100202100802027c01031c01030c0408030101800206030110100202100c020218010308080202180103080103040404030101d127020301e0100804030501200103100103080202450400070708120f1907051d430a01018060100c030306070101d70a0f09040301d7091001080605440800,339))) else (if page<42 then (0x432f1003022d35b0020334e57a02032f34bd027304030808020201e333d7060180040333f60f0203038c07080120050133c8160a08711f060110010308021e030110010308041c030101f708060a040201f807030f061806011010020231d101fb0735095706032f34b43203031808020231cd02912a60040406022eea01ce7c73222c02070233d413018603035b34d002045b34ce1f03035b34e60204348e070110040102d32e901b02e05b28100f080101f80712060a050220010308020e03013680361c0d040120010308040c03011b02d10189030330891b5101f94050060331fa01e30d501d2006020818020231a301e10f186305031b03d119030310100202100103080808030120010310020603012001031004020202020449040033d2010233a701022f33a50180030133a106122a6f050101b533950140040201b5339301053b050233a1063c1e51050132f91b213f040232f91b322e0402338c08402104020e22351b30050101f0080703040602060103021c0701124026131805010b060140390612070101e0180703040612060103020c480800,410) else (if page<43 then (0x2d31cd01e010143c1d200802600103041c020210100202700103100103040c04030101806304180a0806022001031002024d0400181b02d101ae040133fa010233d101022d33cf0180030101e10f070503047d070102c50f080403057c07012d31cf01e0100c06060301e0100c03030678070101e00b060b0309294f08012d31cf01db150c061d1c080231fc01e10a44040331fa0201de100216270c0802121b033004084507012d31cf4001a01c0606181c440a0101e0100c03033e060201e41b020502850808080403053c080231fa0201de10021606030201de10020d050401e0100c0309050301e0100f030501e01c020601f00c03030638060201e7090c03041c21070202af0c0a0c03091f1940090102c5080403053d060201e0100f09393f06010f0c031d100f05053b0901181b03d12e040101f00c03091805011802ec019a14040101e01c0303060806012d33ba100183040233fa010433cd027e024c050001800101181b02d1018d22050120010120010204010202100201602004030101f00c03030160200202700103101002020c0202030101f00e020201fc02014b04000180010102be32f4652a04022d35a8020334e501045b34b8721020490600,450) else (0x1e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e0105047807010b0d0601070109304809015c2c339b070b04060c0f121113450d0101e0100e01053c060231a902af100414050331f801e0100e0a050301e0100e0109050301ed060b010207060301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22400a0101cf0e10110144060202bf080601073d3d070101f00e01054102060233bc061103080e01050416100f0901390a011a043c2122050101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e0301200103100103040878030101cb04111c03094707012001031001030440020208384003012e52020201ad4f032e04010c0420030110010304081803016001031010020233af01fc0f0c295b06031c041003015b34a70c76011d0f070120010304020e03012001030408084d0400,386))))))) else (if page<66 then (if page<55 then (if page<49 then (if page<46 then (if page<45 then (0x349e01045b33f302042f33f1027e04022f319702b10d0102070702070f43300d0201e134e40f0302329401e01f0908032d013f0a0a0235c601035b34ef02035b34ed020302e015027a0403358f01045d34b439030303a6010403a30104039e0104039b0104039701040393010418040242201806035d33e701800604025407000180010130b71b02d12e5b050230b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a30467030233f83e2f0302602002025b31dd01e0100f0a16070310101003010180010320020e0301181b03d11d0402018001032004020202020c030101800103200802020206020204040851040001f00f03020418060130f0018048180718030e08010180601f0302040850080003af0102101002021e01030e020180030120010310047c0301200103100103020878030120010310010302404003010e0220030110010302081803016001031010104f0400,358) else (0x2d5b34a22068040b1208012e2360030201f807030e040233d701800806571f020802100a012f2ec1047c040232f3710b071d045807000180010106022003011c01d201f906051d06011c0101080103021010030101f8071101060a06011801021e020803010401011e0102180802020602570300349c01022d33f302022d33f10180030135cd69020235c838020335e818361c040101e333cf01800e14050101f806011110050132f37c150a0b05015b34cc1c0407050135b20e573207010356080001800101080102042002011e01011010020135aa0838560a0c06011801021c04080301060101018219d60209018219d52002085806021e09021c010233c801890d120402180802020404020102550200349e01022d33f502022d33f3018003012d33e8086124050104030b0103120601039c0105039801050394010503910105038d010503880403111005015b34c81e03030391010503860d11020b0501359c01022d34f102023499018502022f33ce1808018302540700,378)) else (if page<47 then (0x2d01f931e105230305090b0903041c0403011c03eb0202018001032002025d040032e102c9087f061806011257130d17050135af7c06030301fc03030e10050135af7c150f5c05002d34ee02012f8503f00201018001012eef039060030130a302da40084e05012f33ce20403e05017c04020202022003011801011c01021e020403011e01021c04020202025b0300022d5a34c704022d349d02022d349b02022d349901800301210d0b186e050135ee010333de5639030101d001fc020401807c02012105012f35831e621e050102e0150261190501022d358918740c06012d43328f0629110709070f0307070f090710012f349502042f3493067a065a06000180010108021e03010804020202021c030108100202020e0202040c10030101b52eef0383303705026020020234817a02032f34b40204308a01e0180d1a050308180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f04025b34ce020433f61807015905002d2ec5018003012f8602b2771039050133832e235719580600,397) else (if page<48 then (0x2905110179050101e01f030204087007015b33ef02045b33ed011069050101e01f03020438060201e01f020603010d0b03020c070301e01f0306040401e01f05030501ff030204083006020705050806052407021404060b0708214008015b31e901e01f09040430013f0a0102ad0c130903080c243d090101e01f06030835060246019a1f07020902131a050a0201e01f03060833023b08015b33ed01403905011503020401070a260a360a015d33e74d33040102a80e11090404300905320a0101e01f0903082d0f31080101ff03063803020a02022d0a015b31e920281001971009201803040e2b0e010703090804291807020505073106112807015b33ca2304120c180712090201a001901f090f19100f08035001901f090f1913020a0a270b0134c20103135a26030130fc02d30e0a6818060134c201035d33e76d030234f00667030234c45a1313040132eb0e3249040301ff0302040810060134c45a1b0b040135a90f0829490602060a090106045a1c040435c00a6e080402046008000180010102041c0301040418030102100202040c02020808100301602002022d01cb31f80f0b1e07030f090401cd30b201e01e0a050a080803021e025f040001fe01050408105e07000180010159328101a30455030c1420090104021e030104080202020618030104100202020e02020808100301602002022d01f9308601e01c0c06052d31ff01e01c030903141c045d0b00,532) else (0x3384018502022f34bd02042f34bb027e04022f34b00840430502318b075e20040231d901801203023485010333df010433d409018003035b34bf7a030334b90140310e050303a6010403a20104039f0104039b0104039701040393010434b9780204080402720805035d34b10c740604026408000386010202ea0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c02020808700301023e0202043c02020838020210304003011c193401fd01020c063b1205380c016c01d00b08090304020734330b0120031f0204063207012a01b607090f05061f090f0a0202e022022a0d092607012d018834a5047720060102010301f92f8501eb482d0b172b150901021c0d0135ab027b08040202060202040418030134b82a0a36040330a402d11e1b050408101f100a02020e0202040c02020808100301048931e1043d0403028e33ac04402d150a070108650a17096106001c03ea020134c001022d349702022d349502025b33e902025b33e70202338f010234af01035d33d4130180600500,402)))) else (if page<52 then (if page<50 then (0x10040202020204030133d70b521a0f0502038c070107016906006f2ee50202592ee3018068040035be010101b733d4018c03010180010106021003010c01015b33d90180030234a9080672080906010801020e020803010401010e01020808020206026703005935bb02012d01b634e1030101e333d4018d030134e601022d34bf02022d34bd02022d34bb018003015b34b20701206306010d6e08030234ab0e6f060f05012d32ab01ff101117500407090133e25229030203ac31d90e720e05022f35aa020434b971040b046606000180010132aa2001c01c030a130318090101e333dd01403113060133da01fc06021c20470702080102041002010e0101048931c5080854080c07012d31ab01f00f0a0631331009020801020c040803010601015b32b301f0153b371007026f19e802077119e7086806020e07020c010208080202040402010265020034e8010234c101022d34bf02022d34bd018003012d34b640310a0e060103860d01020b0501339e427d06040135e601022d35bd02022d35bb020234dd018d02640400,397) else (if page<51 then (0x5b010334b301025b34b1020201e333d7018003015b34b9014039050131d70e2a0a171a16070132eb0e1220490502052a0a39020408070101b732eb404906027007000180010102040c0301040408030101e32d33ba02402e0602020e026f04000180010104020e030104080202020608030101e32d31ff01bb41030a220802040c0403011002026d04003481010133d30101019d32e6020132d001012f34b0018803010180010133d010205e04017132a30241040132ff10083e040133e3010232c620020104b431f0020233dc0c1b0301100101080101040101026b02005935b702012d34e702022d34e502022d34e30180030134b10107018934af0801403106080801358a010434e101042f34df02042f34dd02042d358b02067a05025d34b701202039060234a908067204035d31f102be0801403108080234b108012057050334b10801710602066a08000180010108020e03010804020202020c030101e532fa2b5704022d35aa02032d35a802032f34bd026b04030808080301100206690400,387) else (0x34a30e08120f12070721100a0132b101980102120a200325090301e3328601e70121180712080234ff0d12291807050d0f090134a30312110614041e0c14060b0132a702912a4504022d35be020634b8010633de2a0a3902047807000180010132c401b11e01c0171810120e090202060277040001ad01bc040803040313130703760c000180010134fe023e030234fe10304c04012f3583067508050104020603012d31f702c331251a0602040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135d9010135ad010134ff010134d6010101e301025b01022d34d4020133fc0101018001012f34b8780301018933e17303012e35a267030103dd2ed80391460401358f01025d34b42003010801010401010273020001e134d50201358d01022d358b02022d35890180030102983f0402142404081e09012f3583018003023585067a03022d34ba4031040202be33b50e080e1b060232cd02b00e0a0707041e261a0a02338101fc0608064f21070332d902a401090b11033c1f090334fd0106050911033c021d0406720d000180010102020c030132ad181b02ff4b080602020602020404020235b07a0602087106002d34e102022d34df0180700400,461))) else (if page<53 then (0x1c020100f040201c02018030301c030020401e0100807030501020d23080709020302110201860c00018001012d35ab066d0a0181060030810180020131d302040539040e280180090001807f020035ad01022d35ab01807e04000180010101ff413b027d050035af01022d35ad018003012d33ad01fc0c092f060233af01fc0d261140060133af01fc0d024431060133af01fc0d12251f210701338702a40d261f131f0701338f029c0d262d07030e0c090135d8010435ab027e027c05000384010202ec010202cf01020202018003010240400301018119d60205018319d504027c0406017c01030202027b040001fc020121600501181b02ff52040101fc020141040201fc03020401fe01212040050102ff330d103505011b6b01e01f05043813137a0a00018001011c03c902025b328602b333170d1208080102020479040035b00102358701022d3585020234ab0102018934a90180030101b633cf067a040101e3319702b00a02030732080233b2010632ab01f80d1b040332a601fd0c0307122040080134a3030a03181c040c34090134a301021211051e1b01230a01338701f80d12482106013585010431d90e57030230f9124315040231d049020403da31df3a17040303da309a01cf3011060d1b080132822901f80a1c02021e261a780b00,485) else (if page<54 then (0x2d32fb01c0300405319601e704050807060301f107030421050201c0310e051c05020a3505040107070901170a022202af11010f3f06035b32af01b70723170707030703021a040803020c0e021e1a070502d7021e0218050501b5338310110f02080703060502110d0201e11707050c050201e019060533050330a201b101dc1d040401af121f03052f8501bb019f2404062f8501bb01c0031d05052eea1b516a018f1030110805018d0401a229040d100f0803141104080703090c080302ca4603071001030b0803308d02d70208319501cf0a201005050a01b60a20030d050a080316121703070710070809031001d010080a0706032e07090b020f05050f08071b08080806080c02319601f00807180207070211190e0703060111080312200601060b06035602eb0e0109100604029f1e170b180601020708060b0205170303010d040101870900359a010103ac318b65030101e0100807040201e0100e030301f008060141050101c0300807040201c0300e030301c038020401f0080601210501038215020101c0201807040201c0201e030301c038020401e01806011105013f050507100109040c09011c110803062d34da1207070906041e190703060e010b080102f9080703020c08070202df100e0109060a070101c020100f040201c0201e030301c030020401e0100e0109050131be0102039f0103039b01030397010303930103038f0103038b080401860400,532) else (0x510291100f30050301af121f17040302d90820030508060a201110060402e120070907050302ca3f0502030710010609030185019f07180439060401d70a1a03040802a9092a190b04070302ca460307110303070331e80e0209060f021d0209031a1f050108050202e02902030517030403050a0b0138010201c03806010523060220200202180102300103101002020801023e01031e01030e0208030101c0200717011106020b029d07050c140e0a04060c02080e0e020e2306070b05021e190713040302b62611070c040308080201af181910040401c02007090f05030c2808030507080703200b020702b63707040507030503070a0101c9040b18090f03010609013801a81b04050330070301c020020501af18191004041c140c0309040f07030c018f20310b05030c08030289083007080505070104010102b30806015e05023e0102221ab60203221ab50203202002021e0102300103101002020e01022d1ac602042f1ac5040c0402380103180103080802020602020101b7010901a70802040c040b07032d2f2d31ff01e010060501c1030b020807060301e0100801064106027501a8070708021007050106120f28050401910e0121160a07210101870a00,453))))) else (if page<60 then (if page<57 then (if page<56 then (0x41724030112060130010220200202100102380103180802023e01031e010306021003010711010f1a07060401b718290601051c070201b001c33c03044902b304022d0e060301b001c03f0509050301f9070f02101a070707130a02029e152c070e040f070218070804111f06031f0804111b05040804240804030f07010185019f07183a0504019f2237030407111335040407050a21040501b201bf1029040401c02018030401e10e090705050202a937040c0c0703020d09010c010131c401b60a1f12070717080201ff0a0e0a07052b0703019801a618022f0907070b090101e010090604031b01830401ca22040807040401ec0405030338070202aa0e3a080403029e18290e011e060232c503020c1005042d01e332be071f022f07032fd81b4f01fd020903090c20130b0301c0013707040301f10a0418040202ac03300f09150602380197110718050508080613040602bc010838019f091004063801a807090f05053801ab0d0b04191007030f05230305190f20030433ab04060e0404190f02060d0b041907090f070201c31a0a18040301c0200709010e0602028809100f19130603019f1034100403019f241d0305043401ac0c04040719100904018d01a63003070907030c09022d02e303180404038907030e0901030b08020c0804030c0a1507030a01b60d040f0a10050a0a01870b00,504) else (0x5501d6010709090f070301e0100807053d060102a40b071e12050202aa110601210f30070101cf10190601052b070102b6010702af050901211728070102bd1008071905032001c01807051406032d32fb01df03052d34ad08071e050501c31c110804030e110110040508020e02080712070709022601ca0f071008071b0509022d32f901b7390b0422070120010201e0100f051d05023010020238010308080202221ab60203221ab502033e01030e0103060220030102ba0503071e23060234a307070404060c0f12110a022d32f901df030508020e0208071907031f0a0101c0300807051d060102ba1509011127060201b001c33203040c12200a180502010c15270e0a060201c0350a050c07060201c00f1107170118070101c020020501c007191e01051307015b319702bc0c0c02020f052b0a02019f180c1428050201f107030410050201f10707050b050201c80718013905030185019f071804360603019f243503036001980711102006041c0c110c180503019f30020501b718020501cf1811030501c00f1203041e01a201370717060302c9310e030402fa010602ee010633941702080406380707070404121e0307020509070301b718240507050201b7182903040609060b1e050401c227200117010607020a07070507041201870800,485)) else (if page<58 then (0x182703020c07050418090101d9080106050913070132d801e00e0b06052b070201e1061206031d1007021b6b1801ce120703021303260b03019801a60a0e020807111807110b01321404030a04100701050304030e0504029c0312131c041f070301a201b20e310e030d070301c0010507061b3804041807080429050434a3070708021021170804029c3f030e1007060301d72404030302e9600301030e060138060107070310010d090101c020180705050201c0201f030401e0180703020c06010201de020e0f053107020d0f0d04080716070201f807060b04010198019f05020a0e112907070a0b0101e007090f040401b1040c040b03350702019101ac142803050f070231d527074d40018f21090f0702130c0a0e030283111e0f0109050702300b04090303060309090131b71317240301030402080a01019f2808210404019f1031030501c00106020b01091820060501c31d100f040301c30429030c05030401ab02020829060602ec01070291040c040b050301d6070d130a150a070302f40403090403080306090101c020100f04031907100502050305080201c0201f030401c030020501e0100f03042c0b05030c05040c141c0309030302040901210612060e050201c0300f0603050101a701073011031c0702318e0d1a0a0e0a0e070201880a00018419d40201018419d3020110100202180103080802021e01032419d202052419d1041c04030e010306024001870400,537) else (if page<59 then (0x2023c030120200202380820030140010308021e03014001030804020202021c03011030020220100202380810030140020e03014004020202020c030108380202202002022001030818020230010310100202300103100808030102b30806011f2018070201c02010080705012001031002060301400103200402020202040301019710102026020189070002b00f05050f080741080102b201060401d10b100f050301cf14100c04030198070812040501e0100807040301e70c08030401e010090204050301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e300701018101d0140d2f0502061b0f031d050231f002d6020807110f070202a501075001a8071110050407140d280403018801b60802310504019f082112070721070101a708120807031f1f080108062a030401b7280818040301c0010507060b380404060b10030503110d280404061b0f1904042d34a10721210707031e090101c030080705050201c0300f030401f0080703021c01880700,397) else (0x61d1e01021206011001010105041b2418060301be40020401e0071701060e060102bc23081601070d070101e01e01090b050101c0201f09090501080101019f10410303019f1031030401c020020401c7010501af1819100f050234c12a071001020c070201cf0828080706060104010102018b020002bb0729070927060113029d0e0107021807052d01f00f0901170313080313029d0e01071d040f0a260a0102b329040f04022101fd020903070e200e240a0102ba2902080b050202c7010502c2010502bf010502ba010502b7010502b3300c0222050101e130f6028f210807020f080202bb010602ac07300908050201e130be02e81108071f070107062a1907050301cd022e02080205031c090102b82b0c091b050101051923040c020c0105040c0c0102be1e1903040289180705140717070202c91f19070314060202c9300206080403210407090c0318090c080705120a0202bc1d3807040301e92018030407060202d9010701e9010701c52018030502fa0e0907050208070102b329070920050202d9081808100708070801070c02ab08010526040a0406180c0202ca0711101a011d010909032d02df041a01030608080202b329030d120207050304018a0b0010100202180103080840030108023e030120010310010308043c01890400,485)))) else (if page<63 then (if page<61 then (0x10300202201002023c0410030101c020100f040101bb0c2406040240010320010302b13c060510050304020e0301400802020206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101a11f3c030201c0201c030201c030020301e010020301e7090c030401400103200103100202018d04007e01e0110b0309060201e0100c03030638070102c5010602c0010602bd010602b8010602b5010602b0300c030918060101c007191c03050201ae0201e01505020111080101c0201c03040d3807030603030e080103121e2d040401c020020501c11f1c0309050201c0201f030401e01c03030608060101c020010f010e05070101c007190718050301c020100f040301e0070907080302018c080033e10101019d32c6020132b0010101fc02017004016001014001010105041802011d330801300101240101220101019f1e2a030301bd0327030334a307180a20180602019f1e301214050101bb05201f0402019f341e010212018b0700,383) else (if page<62 then (0x2e0100c03030604070102bb20190f040302d82008070603019007001e01030e0240030120010310010302043c03012008380301400102100102022002010818020120200202201010030140010320010302040c0301200802020404080301023e020220200202201e020230010310100202300103100e02030101c020100e01018f060001e015020701053c070101b001e01e030501b001f0020601e0100e01050438070102b20e33030502c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060101c0201e010905022d02bf043a010306070201c0201f030401c03e020501e01e0105040806010183019f0d1e161e010904040a01141d0b05030c03018e0800101002021b02d1092004031c01030c0440030120010310023e030120010310010304080202020638030170018c030c060a312308014001021001020420020101c00b10081c05010818018d0300,355) else (0x18731fa0203301020030101f0030c091b1d1f070140010310021e030101f00f03060734060201f0030c091f1c060240010310041c03014001031008020202060202040418030102b10d0208201917070131ef400202103002022f85038a020320200202200103101010030140010320020e0301400103200402021c0308042905031c030809081c030c080101d70907110f0a10050a090101e71803022b050201c00f300302041f070201fb04030d040232af0103400103200802020206020204010301ae0201db120f0104070202ed060a0303050201c020190602080601328302ec12020705060101b7181118070503070102b32c011d040407030507091808030618010c0c0201cf2d020401ef0d030a040231eb3c10030301ef090706020501062219070314010191080001e0100f03023c060101e0100f0306050201e0100f05040301e01f020501f00f03020438060101c0300f03021c060101c0300f0306050201c0300f05040301c03f020501f00f03020418060102ea32f91b3711050101c0201f03020c060101c0201f09040201c03f020501e01f0302040806011c0103071101020408031c040711030301030601900a00,439))) else (if page<64 then (0x4001a01828040401c020020401b718110304221a02010318060302a00f290a0204100808031f1907050407060701308503cf05030104010102019302002d31b7020102a407110701470601040b040c0444060102b11805060402029d01140d040105070202be010502bb010502b6010502b3010502af010502ab18040242050102b70718030402af110701103706012d32fa01a907070a0e0220090202b007070a0707041e08020b02a50703040810070402b70302020a0e111126090102b007070a0e050502b007070a0707022001250a012e308d02c91f19050330bb02c91f1207071707010806031f08180603061b0719070314070102a20d130b0403029d01060e110635070202d10806121d1309010d0901232001de01051a06040216200c0c0101f90309020c0c0429100b0a0102b70718030402ab11070140050202be010602af180110300706010b02a60417060402040e300a020f02ab041404060b032d03040b010284010701c80e113a070502019208001b02cc020c20050210010301f00f03020310060202b8050a100840060120010310023e03012001031004020202023c030102ee050a1008053b0701200103100802020206020204043803017e0201de10020d030633090101ff060a20300501050407200302042708012020020232fd102001910400,491) else (if page<65 then (0x2b8010602b4010602b1010602ad010602a83804060e10060101990f06030d120d1c08036a4402019a1f0504081103021a0c0301bb14200d0309060101c020020501cf111c030306060101c0201807030201940700358d01015b34b6020101e301025b34b402012d029133d9030101fc020168040160010133df57020148010144010142010133ce0f012036050101fe014127040102b80429030302a103180920042507012e010202a93c0824040120010103030503092a07081c090102c72d0f1b0401020c0c29040f0602029e1533030303041230040302c7022b060e160601029030e03b0f02b301201110150a0101b718301104027301c00c32010b0613080102a4182d14040202a5043c0513110601029e020c09013017070201152e0507070907020a380205070a06032fa07a01c03f0e030607020c360204080c040d0801019f1e231f04024001a01e221e050302b329030409110603030b10230f0f060302df0d0809010c06010304110718082407020f090304111206080c070a02019f1c020403120a41040302a51c241c04031001d00b0809050302a9172a030502a02129030502bd38050f08030a070108010101c00f20100402019f18020411030441040302ad182818070601930700,464) else (0x3e02080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806010197060002ba010602b7010602b2010602af010602aa010602a718020507030e0a06011130080101050418060111082809014201b607031e1a0711080201c0380601050c0602080708012b07050903100a0102b30428070e03010f080102a7050901070801112008080b0101050c0d23050501c0201e010504060102b7031807112d06020711133507050202cb281703210503221a02010306120102040301960c0060010108010204400201103002012801012401011e01011001013801023c0408030140010304020603013c0102380802020404020102c841020302dd010402d9010402d4010402d1010402cd010402c83804030202c83306030305014001030802020301524201bd030e3111100101950a0002bc010602b9010602b4010602b1010602ad010602a81804031130060102b9370414040202bd3804060e1001940700,370)))))) else (if page<77 then (if page<71 then (if page<68 then (if page<67 then (0x2a33c0205029e241d020109180701221d030608110203019a090001f807030213050202b7030401070948070134910103180802025b33e6070140050120010308023e030120010308043c030101f80703052805023499010320010308010334c601045b33ef020401b5339301100402020e0202040c30030132d801e00e0a07052b070101fb04031520050201ff0305280828060140010208200201021e02010201f6020104180b150b1d0a01070503062211081708011010020131ef40020208380202202002022018020233ab1010080401400103200206030131d902cd041820240602018b0201c03d0502040602110a02400103200404030101b90720190602060101bb061f1f03010199070001e0180703023c060101e0180711040201e01f020501f80703020c30060102b93807030e10060102ae37041408050201c0201f030204019807002001020801020240020110300201380820030140010308041c030140010308100202040c1003012020020233b5010320010308180801970400,386) else (0x1fc03181028050210100201202004030103120a0704021321080260019c03091f280d070201bb06200304018101c11d03160503070103ac01022001030202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a8010602a53c03030e1006012eae03ad02019c04006d01fe0160040120010201fc031111040201fc030c0c0a0502040102024002015b33ec04033b050110010202af1c020930050101fe01091b040301fe01180c1d230601400102040102022002010818020101b90719071906060120200202201c020201fe01144a04033e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a5204033c01031c0402023c01031c0202030101b001c0201e040201b001e0020401c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c02011130060102b7010602b2010602ae010602aa010602a73c02010918019a0700,383)) else (if page<69 then (0x306071808030204080902060e13170a07100701040708012805052d34a6042117030e070909011a02b1010b1f14050202140401a00c001e0240030102f0010220010302043c0301200103020838030120010302100202040c0202080830030101e0110806050429070101e00502170128060102ea2102023e0220030102041c030101fe01060e3405024001030208180301018b01c03f05040811070140010302100202080810030133ab02130d040120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe0105040830060101e31c09080f210601083801be01070d15160a090201c03e01050418060101c03e01050c050201c03f020501fe0105040810019e070001fc0309080b050201fc03120a4405011c0440030101fc030c0c093f060102f0010220010304023e03015b33e8040739050101fc0303250402200103040838030101fc03121e040220010304100202020e0202080830030102b11c0308042c060103031e04031127070101ff120a202405014001020420020101ff1216191f050103901e019d0300,415) else (if page<70 then (0x1f8010611311206010e010102b00d23100c0501400102380102040802010c1ad802020c1ad702023c0102380802020404020102b445020202cd010402c8010402c5010402c1010402bd010402b8380403040140010308020201a5040002bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c18080102cc010602bc0c041904060e070102b00c0305070c10190c0901010e09181908060301c0300107010605070101c0300807030201a4070002be32f952030120023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c020208083003012f8502ea0203202020030140021e03014004020202021c030140100202020e0202040c020208081001a1040001e01f03020408300701018b01c31c2003060602018b01c03f0302040602018b01c03f060318060104111017030e06020703021c1703020c0802018b01c03f03051b02da060a20050501c0011f1f05050401c03f02060f060327030204081001a00a00,383) else (0x3010020233ab0104019d329007090402300808030101f00f062204030c030c18041907070101f00f0302073606027d19d202037f19d10203400103100206030101f00f0302053a06027d19d202037f19d1020340010310040401a9040001f0080703023c060101f0080721040201f00807031e050201f00f020501f80703021c20060101c0300f03020401a807001001020801020240020120200201380810030140010308040c0301400102100102300802020208020130100202300e02023801030808020231990103380103080602030101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a609050a1e0320070102ba0e0118061a09070102a3030e102805030711101b0d050302b30802022e0807070201b70a2f0b040301c0300803040301a6070034fb01015001010801020440020120010201f00c020301f8040320040101ff110709171c06011801011401a50200,357)))) else (if page<74 then (if page<72 then (0x1f00c030938050101fc03090731050101f00c020401f9030321040201f00f020401fc03091820050102a1030a0334050202b30a17101010060133ab02080b0401339001026f32a3020201f72eac039d03022f851a02c73c040202d90804020e0226070233b20103019d32970c0201ac050002b007030202084107012d34aa02032d34a81003022d34b00203080802025b34aa0f030334aa070803035b34b2020402be010502ab01070140050110010308023e03014519d202034719d1020310010308043c030101e5020809073006012d2f2d31cf01f80706032d32ab01f8010605032d32ab01f8030421060201ff03020c10050201f807140d2f050131d101f8070f12012e07012d34ba02032d34b8020310010308010334b1010502be010502b7010502ab0801200402021e0202041c020201f8070315040301ff03021318050202c007100c20050101f708062a04020c030507150c031808012e30c1028a02280f11070133b301024001020810020101fd070f040e200f070132ab01f807070812210702020e02016f31e0400302083802026f3290100801a90500,413) else (if page<73 then (0x5b32b301f1020c09060301f00f0306040301f00f05030401ff030204040302aa010832b301f001020b01070218090201f00f0505172006010c060a14040201ff05040118021d07017601f0060903061f070201f00f0302071c060201f00f0a1806050201f00f0c18041901b00700441a940202441a9302020e024003013c01011001030208380301100103022002020818200301300102551a820204571a814003033e021003010c010101ff050108040301fe010504053a060240010302080803013e0102301002020e0201af030001f00e010938050101f00e0121040201f00f020401fe010918200501019d3290040f04016f32c30c030101c03e0105040801ae07006f32d202010c044003013e010101fc0303150402100103040838030101fc030903152f060101f00f030618230601100103042002020818200301400102300102041002010e01013c010237199202053919910208360502301002020c04020101f00f0c15071906020703050c1518080308010201ad0200,379) else (0x2103003012d32ab01f80711050332ab01f8070708021021080108010302200202101020030101ff140e0e12050101ff06020402040e2a04020106050913170a0701083802023e0208030101fe0105011b20060202040b10061a060201fe01051c0719060201fe0105012a1107070140010302040403014c0401fb030b0a26070309014001020802020101f80705130a1f0101b7080003b1010101f806011130050101f8060121040201f807020401fe0111102001b606004201014001012501f8070315072707010a010140010204080201380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002c950020110023e03011004020202023c03011008020202060202040438030110200202021e0202041c0202081820030132cd0103018731ca0203103010030140020e03014004020202020c030102060801b1040001f00f030204050201f00f060338050101f10608050537060101f00f03021c050201f00f061b2001b00600,374))) else (if page<75 then (0x1fe01050c040301fe0109030401ff05040810200601010501030e0a061a080101fe01141419050132a401fe01140a0d1601be080004023e0301380101020e300301021e2003013c04020140020201bd040001fc0303060830060101fc03030e0729060101fc0303011d050201fc03030618050201fc0309030401ff03060810050201ff040d030401ff0405080b0520070101fc031216040201fc0303190c19060101ff090310141106011401eb0a0a0d03110c01bc09002f850102432eac03900301020240030130010102f001020401030220020201fc03110b0620060102f520080e04013c01023e02040301040201bb03006d01fc03030301fc0201212005014e0201fc01040d2b0701ba09003c0101020e300301021e02021010200301380802010401b902002501f807030202010732090101f80703020c30060101f80703021c050201f807061b04022d2f2d31cf01f80711070301f80705030401ff03020c040331d101f801060f0210070201f80711030d20060101f90605130a1f060101f80711070c050201f807031e031d060101f80703022b050202b00703040809060301f80714041811060101ff0819030c080901b80800060240030101f80304030e31060108103001b70400,462) else (if page<76 then (0x801020420020120010208010204100201181b02d129040201d31008080c050110100202100802021c01030c0408030101e00711030201e01008070401200103100206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c504007e01e0100c030306070101e0100807030201c4070002023c0301020602020404380301020e0202040c0202080830030101ff040e2a0401021e0202041c020208180202101020030101fc030315091b060101fb04031e17050101dd041e0504080d01c10800038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff0504081020060101fd07050306130f0901c0090002043c030102080202040438030102100202040c0202080830030102200202041c0202081802021010200301023e0201bf040001fe0105040830060101fe010504182001be0700,354) else (0x1f00c030301101002020c0103020202030101f00e020201fc020101cb040034d301032d34aa1003022d34b202032d34b002030808020234aa0708030302be010502ab01070120050110010308021e030110010308041c030101ff0305101805012d33ce20030210100202180802025b33d01f03035b33e8070110050120010308020e030120010308040c030102ec092003020818020210100202100103080808030120010310020603012001031004020202020401c9040001f0080703021c060101d00d0502080514070101e0180703020c060101e0100f03020401c807001001020801020220020101ed12060a1805012001020801020210020110100202100802021e01030e02080301200103100404030110100202100e020218010308080202180103080103020602030101e01008060101c70600102001c50300,318))))) else (if page<83 then (if page<80 then (if page<78 then (0x2ac010502a5010502a00403111005012d33f302025b33ef02035b33ed040201d405000390010210021e03011004020202021c030110080202020602020404180301101010030103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f030204050201f00f06031801d006000e0220030110010302081803011e0210030120010302040c03012001030208080301021e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c04200301100103040818030101fc03030e0b140601101002021c0410030120010304020e03012001030408080301041c020210100202100103040c04030101f00f05040118060220010310020201cd0400181b02d12e040101f00c030918050102a4030a070c14060101e01c0303060801cc07002001012001020401020210020110100401cb0400,334) else (if page<79 then (0x40c0202080810030101f8060111070501021e0201df040001fe010504081001de070004021e0301020618030104100202020e100301041c04030120020201dd040001fc03030e1001dc060001e133ec020131a901022f85010203ab0103432eac02f0030102022003011801011c01021e020403011e01021c040202020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c100301081808030120020603012004020202020403015b33d018070101d9060001f807030e1005015201ff050c010f01d8070006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d7030001f80601111001d60600080102042002011e0101101002011801021c040803010601011c010218080202040402010201d5020002b4010502b00403111001d40600,340) else (0x32d3010132960101019d31e6020131d001015b03db30de03011001010801010401010201eb020034e901ea020008020e03010804020202020c0301080808030110020603011004020202020403015b34aa08030302b7010502a40701070101e9060006021003010c01010801020e020803010401010e010208080202060201e703005b34b6040301e60500080102041002010e01010801020c040803010601010c010208080202040402010201e5020034a40d01020b050134e601022d34bd02022d34bb02022d5c01b532fa0c05025b34b9020334b1010402be010402ba010402b7010402b3010402af010402ab08040201e4050002021c0301020602020404180301020e0202040c020208081001e104001c02ea020101ff030204081001e0070002041c030102080202040418030102101001df0400,311))) else (if page<81 then (0x282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d020002900101028801010284010101ff010101fb0289020002020201fb040002020401f90400020404030102060201f7040004020603010404020108020201f5040035b5010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f302002d01b633d501f2040002020c03010206020204040801f1040002040c0301020802020404080301121ac60203121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed040034ba0101338101eb0200,305) else (if page<82 then (0x1d5010101d1010101cd010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101f1010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb02990200,276) else (0x1a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b9010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d0010101cc010101c8010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001da02bf0200,280)))) else (if page<86 then (if page<84 then (0x1890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a9010101a5010101a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101b1010101ad010101a902df0200,278) else (if page<85 then (0x1920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a010101910101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c01010197010101940101018f038d020001a8010101a4010101a00101019c0101019701010193038902000197010101930101018f0101018b01010187010101830381020034d80101019901010195010101910101018d02ff0200,276) else (0x5e01015901015601015203cb02006701016401016001015c01015701015303c902006901016601016201015e01015901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501016101015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a10200,225))) else (if page<87 then (0x3301012f01012b03f102004101013d01013a01013501013101012e03ef02004301013f01013c01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005101014e01014901014501014101013e03df02005301015001014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015301014b03d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016203cb0200,216) else (if page<88 then (0x2b359b020002bb0101029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd020003820101019b01012b33d1020001b301014301011533bb02001533a502002d33a302002b32f902002b32f702002b2ff10200152df702001804e702002d2ff404cb03003504ca02002f01012701012301011f01011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013803f10200,251) else (0x2b37ab02002b36ff02002b36fd02002b36d302002b36d102002b36cf02002b36a50200018701015901012b01010236a3020002018702012b36a102002b35f702002b35f502005f35f202005901012b35c902005901012b35c702002b359d0200,96)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320).symm
def seedValue (i : Nat) : Nat := bankIn (if i<5653 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<5653, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨5653,0xd3604642000b70500260126011,35,0x20184248cf61912240847d850218b00fa43ff8c471a061f7c81288e020684b4c26e84b32bda57cc4d90c081ff2432c80214ee2888583464b90302c2851186551400⟩,
⟨532,0xd3604641c809804982000f203e01e00ec06e008,62,0x89685c4227e113888113e8166615fc0dd8214086e10d400088af084000d0481068e18b04f546238ef705ae137426713c512da511466c960d1912225852808a32bfe40c88df8cbd113426c896991c80dfc1c9c28104b32bda57cc6040ff92196401064b90302c285118655140029dc511081a081f⟩,
⟨532,0x34d811905b026012608003c80f8062011,37,0x69618de1adc6178c5d0428207c1ef07f125a61374a3a144019b2583413182d7112c219428104b32bda57cc6040ff9206853b8a220c9720605850a230caa280026c88659004⟩,
⟨532,0x1a6c08c82d813009304001e407c011,51,0x48ec69a1537118c402c4810d3012b2181030087c104284c848df86fe14a032f464487271146226844b0502205c4b4c26e89b2099c12ccaf695f318104f147fc90cb200825b4a4294ee2888582481a15ff2064325c8181614288c32a8a000865⟩,
⟨5654,0x1a6c08c840013009304000f8060011,58,0xf5835f07e41a585280cf6201a47bc64a15390dfc402ca0e82301a601e7434608280c0818043e0902e25a6500065504dd1364133860413c51ff2432c8021474288051a8a1b1443290a5110b048cd92c1a57fc8190263096657b4af982d710ca343c10a161512da5850a231034⟩,
⟨5655,0x369da9a0a404d824c10007c838416c0b0054826012607603080f806e03201700a0032011,24,0x2b9c4a106a60a5022ee0ebc62386b60d6e312c0c306bd03761a5822f8de4206813744d903ff25284b4c8659004⟩,
⟨5656,0x1b4ed90e9b03500f107783a01740b805802a40ee027,6,0x91691f118cc462835c86bd⟩,
⟨5657,0x6d3843a1f00e407102000f107403601a00c905d02c0126066,11,0x4b8897993141dd631746330c4120543bdc81a123e⟩,
⟨5656,0x69b023210007c83c41d00c905b02c015209804981dc07c03b,47,0x44b48090d34118458642e2046e08ba586091f15c02af255acae615ca2b925544a9f932a265a4a14990902e09ba12ccaf695f313644f147fc94742880582481a0c9720605850a230caa2800219494a12d32196401049f0cf6⟩,
⟨5658,0x5200ee0670308124032011,3,0xebc51c8c6f⟩,
⟨5659,0x2320b603401940c204901f00e006e03200c8044014008,13,0x456039c06ec000815304ba0ebca3a1440292c510c27583f2⟩,
⟨532,0xd360464200098049820007c011,65,0x456039c06ec000803404b01a386270a1c2c363104b0d03f209d62940b0c1617103e32f464a03de07b20f881f483d00fe22044b0b0d0f04283bdc817103425a613744d904ce18104f147fc90cb20085184a3a1440292c510c66c960d2bfe40c864b90302c285118655140004c612ccaf695f305ae2194b0a896d⟩,
⟨5654,0x1b4ed63668822010007f83f41f20f107082801260660180080022008,28,0x3dc15fc91f117d2016570082015392b985728ae7129127d04f949f58c5d18cc31047fb9023206857ac94a12b525a6432c802141d⟩,
⟨532,0x69b023210004c024c07c011,56,0xd2c1a2863786a304780ab437f1020188e312cb0b12b5252834d06980cbd1a1e1ffc4ea09d313a2345810a08652c2a098c96982d709ba26c826704b32bda57cc60413c51ff2432c802096d28e85100a3514362886582481a103219b2583464b90302c2851186551400⟩,
⟨685,0x13304001fa0f90788394126091,23,0x30908c110262b964100adf15bf2b8448f49ef13db1fa23ef87fb902318104f1494a13e1256a4b4c8659004⟩,
⟨5653,0x34d811908003e413009303380f8060008,49,0x11770dfc40f411b95360d18402c30087c113a232f415692b51a6018107fb902309ba26c826704b318104f147fc896d28d4510ca4294442c120e8010a15eb2bda57cc94a12d3219640109f08c471896325c8181614288c32a8a001034⟩,
⟨5654,0x4001fa0f407403981ca0b805802a4140093,14,0x8d08d5922be5534aa3901320324ad46f212d3219640108129177⟩,
⟨5655,0x10007f83d01d00e605e02e016c0b00548290140093,13,0xd5922be4898aa69547202640f06f20ff720464b4c8659004⟩,
⟨5656,0x69b023210007c828013009304881c40ce031,64,0x1e263080a8e8ec91f2e3d942e20530065c102c17585a7086a15fc3bb89fa2204585c43c8d302c2c45dc64a07e70efe1ff077b8ff8205c57e026704b32bda57cc60413c51ff25138a20960919b2583463b8865204a345c94a13e1188e312c64b90302c2851186551400206820443ff87f125a626c88659004⟩,
⟨5659,0x69b049417c09b04c025011c05e82d80fa070033818407c0310100064020008,23,0x1a441210547103e1d7c1c4832108160bac2d384350f7215fc8f8929c22044824af695f310ca1ffc96989b2⟩,
⟨5660,0x4d826012805b01c00ce03e01d80dc06202e00c8040014008,7,0x408c01c404840e2440f8785⟩,
⟨5655,0x4001f20ea07403981ca0bc05802a4140093,16,0x24cc47bcae41617208045dc8158ff7204640b8812929425a6432c80213e1⟩,
⟨5653,0x1a6c08c84001f2098049819c07c008,48,0x2c381c083f486fe2c2e586c69802ad27b632f4b0c08112c2a26c816b84ce096630207fc90cb200825b4a3a1440289c53e0a20946a28e2510cb0483a0042857acaf695f318ee21948128c471896325c8181614288c32a8a001034⟩,
⟨5656,0x369c2660bc04d812607903380f806e019,17,0x69610541adc47b08c1112c140868b04dd136430208659004204a311c6259034⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨5653,0x69b023210004c024c0ce03e,39,0x4ca87470a500de61bf81340267053a5854687961810ca40946238c4b20680b5c25993c51ff2432c8021474288053b8a2215ff2064325c8181614288c32a8a0003a0042857acaf695f3⟩,
⟨5656,0x1f9074039c1b00d006482c0152088,7,0x469874e0e882af25544ae615ce⟩,
⟨5659,0x1baad3604001f20e704c024c122009,33,0x157a1ccc554098a8e8f239c58609950fc71928294037986fe04d0099c14e902e2068500065502d7096657b4af993c51ff2432c8020cd92c1a57fc8190d17⟩,
⟨5660,0x2000f9074039c1c20d806482c0152091,9,0x157a1ccc554098a8e8f239c58607e38eaf⟩,
⟨5661,0xd3607e03e011908003e41b00d0054826012603e,47,0x21e43f38cbd09aa254c91f09d71a604fa49f5941d27344a344d904b318103fe4a4294442c123198b0a8c9720604a504328d0312da325068b9034205c50006550cd92c1a5850a230fb525a6432c80203a0042857acaf695f3⟩,
⟨5662,0x6df3643ac60a403841a20910328160092008,9,0x25b14e6282c5798cbd15683f347e88fcb⟩,
⟨5663,0x1a6c0b8052026c0b603881940c204902080f8032008,16,0x8ba07380dd87e700021f1c0a98a1d04c209745398a5805ae137443284eb⟩,
⟨5664,0x26007001d80c4050010,3,0xe243d70785⟩,
⟨5665,0x3e210007c83a01ce0e106c03041600a9,9,0x115f235246089cd15cb2aa256fcae11294⟩,
⟨5661,0x1a6c08c84001f20d8054826012603e,79,0x45285e5111e0c5a449037809d415fe29508c5118d1a682bccad4959f2ad255448d413e826cc5734ae495ce247c5874b108cbd2c3e58782758a502c3840b081589b2099c12cc60413c51ff251d0a2014e0292c510ca6314422c1257fc8190c412528340c4b6961b18cc585464b90300eb0325068b9034205c50006550cd92c1a5850a230fb525a6432c80203a0042857acaf695f3⟩,
⟨5662,0x69b03f211908003c41d00dc06802c013009302c012407c037,56,0x166616845d5057f116018b481b896812ce275057f8a541dd234d0579922d27d04d9865b123e2b8054e4ae615c92b9c3bdc7fb89b225a6133825995ed2be630207fc90cb200825b4a2294fe28805318a21160920643364b068c662c2a40d064b90302c2851186551400⟩,
⟨5666,0x37adba9d6308603f01f00bf05f02c010007c83c41d00e706802e016007203281840b004902080f806e020,21,0xb3316b42728458062d1a60259c4ea0aff14a8507469a0af325224fa09b313e9196c32c491f1239⟩,
⟨5667,0x3f01a808003e41de0e807382e01600a9,5,0x118822be4a448d413e9⟩,
⟨5668,0x37ad9a20e6072833817c0a004701f20f506e0310140093032818407c019,27,0x2a8c658832e139a0bb455a05a7086a250826a89d312a615fc6981037283a4ae08160ff713644b4c86590042c1240d08191614⟩,
⟨5661,0xd3604642000f9054826012603e,102,0xd801860d520cd022d05ed08dc171089207c10de040dc8c089d422be462869a11a927d633d8948962425d2560cab6157c2ad25544a9c95be2b7e56f4ae116222c3c32f4b0f8a50184030909950b982c3a3ed464a075820543fdc81704dd136413382598c08278a3fe4a22946129fc51d0a2a1440289c53e0a2094e0292c510ca429444298c5108b048cd92c1a57fc8190c5d18824a5096990cb200821946818d1712da586c63316152068325c8180caa28000e8010a15eb2bda57ccb0a1446⟩,
⟨5662,0x1a6c08c84001f20f7074026012603e,72,0xafe10408058b5d1a60108005f80c708e40004a9c845f0388570840f923e1fa21c003f48811197a18042fb09d41a684fa49f58cf605ae137426704b318104f147fc947428805214a22160919b258343ce82300d0a3104b0d8c662c2a40d064b9030195450001d002142bd657b4b0a14460dfc58744328d031a2e57cc4b6946a288626c88659004⟩,
⟨52,0x1a6c0fc04642000f9074026012603e,62,0x1a0001103e07243f4822f09aa1cf46980a50283a33c89950b9825224e6877b82d709ba13382598c08278a3fe4a4294442c1257fc819129425a61e7411806851882586c63316152068325c8180caa28000e8010a15eb2bda5850a2306fe2c3a21946818d172be625b4a3514431364432c802161e⟩,
⟨5662,0x1a6c08c84001f20e804c024c07c031,61,0xd30242a02fc40800c7245a000491f12391fa2071065e881f0e001ff03f488112bf00b5c26e84b3278a3fe4a3a14402c123364b06879d04601a14620961b18cc585481a0c97206032a8a0003a0042857acaf69614288c1bf8b0e88651a06345caf9896d28d4510c4d910cb20085700ae60034⟩,
⟨52,0xd3604642000f9074026012603e,53,0x13e8247c3f447df0d34197a27504e886012c3c5700ae6003425a6137426704b318104f147fc9485288858243ce82300d0a3104b0d8c662c2a40d064b9030195450001d002142bd657b4b0a14460dfc58744328d031a2e57cc4b6946a288626c88659004⟩,
⟨52,0x69b023210007c826012603e,33,0x7fc197a08e49f28c8900681a1437f161d2c3657e026e84b31364432c802146a28860e8010a15eb2bda57cc6208c662c2a40d064b90302c2851186551400⟩,
⟨5661,0x37ada6c07883bc1d00e705802a414009304401e40ee031,17,0x80f10922194aa888c61d1034d08d413e825a6432c80215f32c12585081a0cf6⟩,
⟨5662,0x6f5b753a6c11884001e20e807383241820a004881e40ee028,18,0x69a129d118c47c4378086522ea46048ce91991d043a24ab495510de63abc8e406fe⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨52,0x34d8119080026012603e,59,0x219446307df1a6858749f4123e2b84587865e8fc71d5e1bcc37f0c83191229403970902137e26d862c05021a2c333c01a0c66188258541d00214192e57fc66c903020645824b0694ee2c285110a2312d32800326465510342bd6137425995ed2be626c860413c51ff2432c802096d⟩,
⟨532,0xf804001e20e807383501a00c905802a4140091,16,0x1e924bcc74b0e542af45484ab595502a9a3a2098a11a8247c48e49ec8eaf⟩,
⟨5653,0x69b04cc10007883a01ce0c90548280126091,44,0x15e02c406a50f4625e6309489206f01d2c39988ba9181234c46a08cc8e821d12395072f15782ad85620ab4951c2aa25488adf95bd2b840850757902a1bc857986040fbe25a63f449e290cb20084f643ac11c8⟩,
⟨5653,0xd4d69b023010007883a01ce0a90500260126091,28,0x225215f08ce85c4086a21940ea820809d60ac41340a502c2a3bdc7fb8ff825a60b5c26e89b2099c12ccaf695f318103fe48659004⟩,
⟨5661,0x6a6b4d811808003e01900b00540280130093,29,0x15652282401c88111290afe171093584350bd4219410404eb056229404d912d3099c30209e28ff92196401013286fe096657b4af982d7⟩,
⟨5662,0xd3604001e20e8073834017c0b0050024c06c029,16,0x245a1ddc91f11410e0056f4ab207df24d6213043289b225a6432c80215f3⟩,
⟨5661,0x6d3b645a6c08003e01e20e80540260126091033019407c037,57,0x16192b8055e0ab615372a6c54d0805857f1a62104406180c70002071040f893e0fd218043ce8230290e51e8a3696141a1e13e85c80502173007584700ef7206813744d904ce18103f449e28ff904ca12ccaf695f305ae1a1437f161d2bfe40c47df12d32196401001a096d⟩,
⟨5661,0x6df34d810007c03c41d00e704c024c12203e,32,0xb8813048948d032c3c2194b0e86fe2c2a57fc6239031192e583081a1400195412ccaf695f3181025b401a0fbe25a63f449e28ff9219640109ec8c77⟩,
⟨5663,0xd3604602000f1074039c14009804982440f2029,23,0x44a4b0f08650b88075c260826505ae13744d904ce1f7c4b4c7e893c50a0412ccaf695f318103fe48659004⟩,
⟨5666,0x34d80f6074039c1780b00548280126036,10,0x429080f233a1f7c4328ff825a6432c80215f3⟩,
⟨5668,0xd91e9b02300f6074039c17e0b0054828012609104001e40b0019,26,0x2bf8e61096e47c42e21226253a44b414e889003ac58884fd0ef71fee26c896990cb2008500016b95ed099c57cc63b91c8⟩,
⟨5669,0x6c8f4d811808003c41d00e406802f814009304882000f206602c00dc050019,24,0x23021bc074115692aa2570891f13d8053a22400eb0ef7205c26c8a0002d7099c57cc7df12d3219640108e406fe⟩,
⟨5653,0x34d810007c03c41d00e704c024c12203e,39,0x588842496252c4833d84810c5f206257fcb0a86fe2c3e53c02810d162c283418818161d18ee4f6465513f62800137425995ed2be626c8604096d00683ef89698fd1278a3fe48659004⟩,
⟨5661,0x1a6c08003a017c0a9050024c122036,8,0x2ac81bc0426084925a6432c8020758⟩,
⟨5663,0xd3604001e20e8073038417c0bc0548280126091,17,0x103c27be45dc9e615652ac83f083780ff7204640b896990cb200850003ac11c8⟩,
⟨5668,0x10007883bc1d40e807303401740b805782b01520a40500270126091,17,0xf3c1dd83c44aa8954c2a26547c8af918c23443dd877b902e1f7c4b4c8659004⟩,
⟨5663,0xd3604602000f1074039817c0a90500260126091,32,0x4180a742e20e821f2e5544ade95c2247c589021a857f23e24a7088112092302587cb0e89b2280012ccaf695f31f7c4b4c7e893c51ff2432c80211c8⟩,
⟨5669,0x1f107503a01cc0bf05c02c0152093,11,0x46846ac902523184f30aa595bf2b7a57086f2102e⟩,
⟨5670,0x8741da0ea07403981780b805802b8152093,13,0x154d22be40f06ac93df22ee40949e615461bc83fdc811902e⟩,
⟨5671,0xd3606a02300f807402fc1600a90530260126091,27,0x291828102b103aa17104328eaf053a44908fb8e8823143bdc969940005ae13744d904ce096657b4af98c081ff2432c80211c8⟩,
⟨5672,0x8701da0e505e02e0152093,5,0x103b27be45dc7fb9023⟩,
⟨5663,0xd3604602000f807883a01cc0a90500260126091,39,0x20188d287df0a043564683154b192e4f489e893d52c50589caa61626245248f891e962513f4587c8e40de4205c40d04d91400195412ccaf695f318103ef89698fd1278a3fe48659004⟩,
⟨1217,0x69b02300bf04c024c0f2029,18,0x89488650b88075826085021dee4b4c2670c081ff2432c8020265096657b4af982d7⟩,
⟨5673,0x69b043811807c03b41cc0bf05c0260126029,17,0x103b27be461c9ea8c971a0c13044fd0ff7204640d04d912d321964010a000caa⟩,
⟨5673,0x69b043811808003e01e20e807303401700b00500260126029,34,0x3128bb81a1e2e405c48502040610d42bf9102256a25708a09629196248f4ade956420684b4ca0004dd1364133860413c51ff2432c8020265096657b4af982d7⟩,
⟨1573,0x1a6c08003e01e20ed074039417c0b804c024c122059,27,0x254c3128d31177040309ef1187196226c8a0004ce1f7c4b4c7e88b8917204f146878502096657b4af98c081ff2432c8021034⟩,
⟨5674,0x3757a6c12502f4150080030816c07c038,12,0xb341fa42bf8d310f7e440895a89b225a657b4af99614⟩,
⟨1573,0x1a6c08003e01e20e807282f81780b804c024c122059,7,0x3f0831292d3278a3fe48659004⟩,
⟨5675,0xd3605002380a804e026010005c02d810407c020,10,0x29b07e9081610d43e0857f09ba12ccaf695f3⟩,
⟨5676,0xdd5e9b03380bf05b02a013a098049824407c026,24,0x8dc11742e207e92248181c7ca100b25a613744d904ce096657b4af98c08278a3fe4865900412da2194a3d1614⟩,
⟨1573,0x34d810007c03c41d00b804c024c12203e,58,0x81f93df230e48f4ae015382a6e58b0b1586252c541a8c633148728a62cd464b96141a2034186878b9009ee2e2428101d710ca40949e616291fee408c8171034280032a826e8fbe25a63f449e2822b04ca1bf8b0f961512da0b5c01a04ce096657b4af989b218103fe48659004⟩,
⟨5673,0x3757a6c07883b41ca0a804001840b805b02080f8070020,7,0x1fa449886071a622ee09ef0cb1⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨1573,0x1a6c08003e01e20e804c024c12203e,71,0x147440f8a8f0a9a1fa44a982fe065c2ad03038d3114423c507ca900b22d054e4adf95c2247a58a4b1593d5294c521ca298b352062325cb0a0d101a0c343c58b8b9009ee2e2428101d710ca49ac94c11802526189411582650dfc587cb0a8fd11f7c3fdc81a12d3280032a816b84dd1364133825995ed2be630209e28ff9219640104b68034⟩,
⟨5653,0x1a6c094046015006702080dc032011,6,0x300a707c81bf8afc02d7⟩,
⟨4108,0xd3604602000f807883a01cc0a004c024c0b2011,40,0x2c4c48a4b14123e247a58948061177237e4720b0a91020afe31989ea946d074c4c8464b961410ca29186830d0f1a0613ac281103413644b4ca000caa096657b4af98c08278a3fe48659004⟩,
⟨937,0xd3604602000a004c024c120058,26,0x2bc081122521f7c93588650b8810d40eb03a9053e379077b8ff71ff04b4c8659004099c098c1d015eb096657b4af982d7⟩,
⟨5653,0x34d811e08c027813009002f010406e020,11,0x6a800083350288171016b84b3074057acaf695f3⟩,
⟨5663,0x1babd6306701c20a004e824c100065,9,0xd3118b8402ca7e961422044b4c8659004⟩,
⟨5669,0x43a0bb050027c126090,8,0x1a9644b09128de41ff04b4c8659004⟩,
⟨934,0xd3604001f00f1074026012603e,55,0x586477696252b8055e0ab615382a6e54d8a9a161f2c2a15fca2d03a6188e4c848188c972c28219463b93d9148c34406830d0f1a0640305c804eb171614085cc03a90740189477b903413644b4ca000caa2bd6133825995ed2be630209e28ff9219640104b68034⟩,
⟨1573,0x358da6c0cf04001f00f004c024c12003e,44,0x22662bcc7a9835306e21e74b0a81eb0c02521ca2d143907c458504328c8d1a1e340c58b8b901716140813183a907403fe081a140019540b5caf584dd1364133825995ed2be630209e28ff9219640104b68034⟩,
⟨4108,0x3757b4ed3607802000e106c034014009f04982000e205e02800f807a037,30,0x62607d818821f403da088115e634d4899913a22944450698857f0fe21e744a9859b206826c896990cb200857b4af990312c16538ca821614⟩,
⟨5672,0x6eaf69da6c0ce84001f00e804f826012608002f016407c037,55,0x46986ac8f651ccc3a2072e8eaf0ff82044300900c191a2c5c2810b981bc840d0afc1400195413744d9096d2a8c5538abc15362a4054dcad3153511c03f1c52802b105ae133825995ed2be600d060415ff0c4a54e8a9a10312c160e989e28ff921964010a439614⟩,
⟨5677,0x37afb22d360700230100074028013e09804982440b0037,29,0x11241cc21bc08e411020dfc15fc13382b20b16075877b8ff725a613744d90a5005620b5c26704b32bda57cc6040ff921964010aff9031⟩,
⟨5672,0x1babda769b033a10007c03a013e098049817807c037,19,0x58a05c8162d2c2830209e28ff9219640104b680342ad054e0312953a2a6840c4b0583a6⟩,
⟨5678,0x34d81c00d404602000e8064828013e093048816006e019,19,0x4490378117523023a088e406f30dfc099c15901d61dee4b4c865900405ae57b426715f3⟩,
⟨5672,0x6d3b4d819d08003e01d009f04c024c07c037,31,0x58a06878b8b0a0458b881a13c512da5538a9b15682a701894a9d1534074c294015882d7099c12ccaf695f3006830207fc90cb200857fc818960b⟩,
⟨5678,0x3645a6c07c03c013009302c80f806e01f,35,0xd7c22b079d105018043f3853d08960cd4a43947a28b458506468d0f09f42e405c585022068500065504dd1364133860413c5219640104700ff908dc12ccaf695f3⟩,
⟨680,0x369da6c0ce84001f00e804c024c07c037,61,0xe9625e64c106ac91771e6035287ba8e820de0395072e8e882390440837986fe0afe0ac815404b72c5c1710b140fc714a00ac4470102a1bc83bdc96982d7099c12ccaf695f318104f147fc90cb200825b401a15ff2a2e5518aa7156c2af054d8a9015372ad054e0312953a2a6840c4b0583a6⟩,
⟨680,0x1b4ed3606742000f8074026012603e,34,0x8d4918a0dfc201828113d523ee13044fd09f61a061f7c812926b10982194154154e2a6c54d081a09b225a6500025995ed2be630207fc90cb200825b401a160b⟩,
⟨1217,0xd3606a023010007c03a01ce0a90500260126036,16,0x233a589cb0e88110fbe0ea42810d0310ca12ccaf695f318103fe48659004⟩,
⟨5671,0x1a6c078039015009303c81c80b0031,13,0x7400ff81bf881710342bf0500065507ff25a626c88659004⟩,
⟨1217,0x6d3b4d811808003e01e00e80500260126036,44,0x25e63cc874b0e541d5e3f1c2f5157a2a4255ac2e215502a9a4c548fb912909825888b0e88492c4e0ea4281081127aa340c3ef902510ca40a881a12d3096657b4af98c08278a3fe4865900419ce57fc818960b⟩,
⟨1514,0xce808843f41c80ce04602000f807403901c20c905f82e015a0a9050024c12208d030816006e019,31,0x346c69293b4225a30902e20e9826fc12dc979903c0afe3cc87a211751f284820815102c1fee408caf6956b2bac3f1c75789fa13644b4c8659004⟩,
⟨2121,0x1ac6d3608843f41c80ce04602000f807803a01c80bf0548280130093048823c11a080032816006e031,28,0x2c3e15fc81804b7197a17103fe91240bd43dd481a09b225a657e09e28a5005620b5c26704b32bda57cc6040ff921964010aff91c8⟩,
⟨5666,0x1a6c10e870023010005f02a4140093048816006e019,14,0x25b85c40afe3e5c8811141280057b4af991c81f6a4b4c8659004⟩,
⟨2121,0x1b4ed3606a42000f8074039015209804982000b003e,57,0x601109213744d90c47206811002021481066624f88f88f7508dc0dc472e84b70b8844902f50e541d5e3ed47e39521239055e8aa815cf2a9a294015882d7099c57fc15413c518103fe496990cb20085888312953a2062582cab3954f2a9812ccaf684c1074c00d04b695f3⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨1514,0xda769b035210007c03a01c80a904c024c0b003e,56,0x13ae2124805857f096e4a742e211f1224817a87ba9622136433446738c99195440d081702a82a9a573cabd15672a9e472072e8e541d5e3ed49698fc714a00ac426082d7099c12ccaf695f300683020aff93c51ff2432c80215212aa01894a9d154c2062582c1d3096d⟩,
⟨1514,0x6d3b4d81a908003e01d00e4054826012603e,60,0xb261ff42bf94871e643d94b0f961425e617106468d0f1d3058b85c80502173017a8623902a206857e0a000caa09ba26c8154156b2a9a55e872e8e541d5e3ed49698fc714a00ac426082d7099c12ccaf695f300683020aff93c51ff2432c80215212aa01894a9d154c2062582c1d3096d⟩,
⟨2121,0x3645a6c10e83e01e00e506482a4130093048816407c037,16,0x1f2e27e82e20e692c5c2e604d914002be625b48e40fb525a6432c8020eaf⟩,
⟨1514,0x369da6c0d484001f00e8054826012603e,58,0x2e20f66096e35702bf8e96206e4c00612103c1cd227e8b11084922ee4f642f50e5d1d5e3ed48e40de420563fdc81189b225a60aa0aa695702a4255e8aa815672a9e3f1c312953a2a98294015884c1074c25b416b84ce096657b4af98034181057fc818960b278a3fe48659004⟩,
⟨1514,0x1b4ed3606a42000f8074026012603e,49,0x601290e40303fe16140b883234687962e162e2e405c585021730075c13286fe0bd43f1c31295a92a745540aa610342bf0500065504dd13644f1452802b109820e984b682d7099c12ccaf695f3006830207fc90cb200857fc818960b⟩,
⟨1573,0x6c8b4d819c08c03e01e00a804c024c07c037,33,0x100b2c56181ca4394530ff858506468d0f09f42e405c4850203ae099437f10342bf0500065502d709ba26c826704b32bda57cc60413c51ff2432c802096d⟩,
⟨2121,0xdd5e6883380e1050026012608003080f8060020,10,0x80587c10c0e137425989b221964010a439614⟩,
⟨4108,0x1b4ed3606a03380f807803a01920a904c024c0b203e,34,0x8cc91f127aa45d48bb8e881d043abc1d0093e07c41f9c4088849191a343c5c80502206826c8a000caa2bd6133825995ed2be630209e28ff9219640104b691c8⟩,
⟨5672,0x6eaf645a6c0ce028013009304001940b0037,16,0xafe162cb0f961409ba26c826704b32bda57cc60413c51ff2432c8021031⟩,
⟨5672,0x369da6c0ce03e01e00ae0560260126080032816007c037,31,0x1f0480594860c0c53bc3fe889a197a333c81816282bf013744d904ce096657b4af98c08278a3fe4865900412da582c6688ce7193232a881a102e⟩,
⟨5678,0x34d826607c03c0126081,10,0x64689d11a2c40d04d91400195430208659004⟩,
⟨680,0xda769b02000f8074026012603e,37,0x16282332311c9ea917522ee3a207410fb505640ea480611c814a057fc31282b1206217a826082a82c1640d096982d7099c12ccaf695f31810432c802096d006858b81d30ff9⟩,
⟨1217,0xdd5e9b03380f0050026012608003c81c4078037,28,0x12882ad06989036201644082bf858b206222d47fb92d3280032a826e89b2099c4f1428104b32bda57cc6040ff921964010a7e9614⟩,
⟨450,0xd3606702000f8074026012603e,52,0x98000417701c2086a15fc10d8f940b8847dc894961d10ca13043fe07e70fe2212496995f805ae13389e2945328b40ea401a096d1922334c48094f02c2840c026e89b22c5c14086830c97096657b4af98c081ff2432c802102e28000aa065503a6⟩,
⟨539,0xd3608743500e8050024c0e2036,19,0x46748c507fc279847dc4fb07df204a49ac4260865205c26c896990cb200857e0a0015f3⟩,
⟨450,0x69b02000f8074026012603e,50,0x22b01a7087a0004202046e02841710b1681d6116a238010d95682a9c54e0a9b1534038432446698901075253c0a3d05022c2834188180c97055058b81d30ef7205c500065502d709ba26c826704b32bda57cc6040ff9219640104b68034⟩,
⟨539,0x34d819d08c04001f20e80500260126058,35,0x4a448d491881ab246847410e882c441bcc37f0267053a07581d48de41dee0b5c26704b32bda4a5096990cb200821946818d172be65518a9a154e2b9654d8ab41538⟩,
⟨680,0xdd5e9b01fc0fc03b01c40c205e02080f8070020,8,0x12561f9c69a8d310c0e5410b0a09d1⟩,
⟨934,0x6f5f753a6c07f03f010007603881940bc05b02080f8070020,12,0xc021e743f387b81264259c4b48d2813965410a7e9487⟩,
⟨934,0x3753a6c07f03f010007603881940bc05b02080f8070020,8,0x29fc25a4a7b8bae139634d069803a6⟩,
⟨934,0x34d80fe07e039013009303b01c40b203e,24,0x74c311c64b84fa20605824b0682a813a240d0a000caa09ba26c826704b32bda57cc5c58c08278a3fe48659004⟩,
⟨1217,0x69b01fc0fc078026012607603a01c00b203e,24,0x12821fc469a8d310c0e585081804fa197a32f881a12d309ba26c826704b32bda57cc5c80c08278a3fe48659004⟩,
⟨1514,0xdd589281fc0fc04001d80e806102d80f8070020,8,0x12821fc469a8d310c0e58504d912d3⟩,
⟨1573,0x4cc1f00e406202000fa07883b81d00d80648318130093,11,0x34f07df11bf1d3848d89908de425a64f148659004⟩,
⟨539,0x69b033a100074026012603e,61,0x5ea166840c8aff8a500c4a583864c04c119a62ee45c803a6205e4c549f493eb283a33c867b13cc251a4e6894504f409ee2e245cc021b2b80572cabc150d2b9e54dca9b1534205c500065504dd13644f1494a12d3056221946818d17038425b416b84ce096657b4af9803418103fe48659004⟩,
⟨4108,0x3649ac707f03f012608003b01d00c205602a00f8070020,5,0x5ea166840c88659004⟩,
⟨5661,0x69b02000f107703a01c20cd06483041780b8052028013e091,9,0xf1e241a3cc889215be227e48f87df1321⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨5661,0x1a6c112867023010007c83c41dc0e807203601920c60530280130093,39,0x457c8df8d3c2c3a1710110857f206c0a749798e9c25c44ae094691822b9655e0ab6154e2a1a40a86f20ff709ba26c826704b32bda4a5096988651a06345caf99321278a3fe48659004⟩,
⟨5661,0x69b02000fe07e03b81d00e4063029813009303b01d00b203e,51,0x43048f8921f13ea27d8817920f247c5744adf961d26422940aff900c0982408c96984dd13640ac44328d031a2e07084b682d7099c00d010d8b9809ee13d025995ed2be6583864c0cd317722e245c80c08278a3fe48659004205c500065503a6⟩,
⟨5666,0x1b7ed3603f01e00e404981d40e0066,7,0x34c48180c59197a30b081a0caa⟩,
⟨5661,0xd3604001fc0fc07b83a01ce09804981d80b203e,51,0x31646170d31206240c8aff8a500c4a588881795c02af2573ca8815cc2b9257389cc8cf22c3a4c549f491a919540ac44328d031a2e07084b682d7099c12ccaf695f300682e606698bb9171250005c80c08278a3fe48659004205c31dc1d313d9⟩,
⟨5672,0x6b1f4d80fc04981d40e4066,7,0x31646170d31206240c8a000caa⟩,
⟨5677,0xdd587c02000fe07e03c41d00d004001d80c205e02080f8070020,8,0x196c48f84b388112a0834d43039614⟩,
⟨5679,0xd3604001fc0fc074039c13009303b01d40b203e,58,0x91f0cb61022259c3009504290e34a06980c59188e325c818162d26422940aff96282c44256426e89b2056221946818d1712da0b5c26704b32bda57cc01a0b8b19a633445dc8b8928002e4060413c51ff2432c8020c99195440d08170c77074c4f64ae015cc273458745cc01c2⟩,
⟨5680,0x69b04cc2240f804001f40f107703a0192093,14,0x86091f1243e27d44fb120f246c408c4d912d326424f148659004⟩,
⟨5657,0x69b02000fe07e03a01ce09804981d80b203e,87,0x44b0b0c8f961f7c0e80016011e000217100dd8221042a15fc81b029d25e628848108e9c25c448b498a1630188e325c818162d26422940aff900c098258bc81795c02af255acae795cb2b985728ae495ce273458741d30c7727b240a87fb90342bd613744d9129425a60ac44328d031a2e07084b682d7099c00d010d8b98171613dc27a04b32bda57ccb070c9819a62ee45c48b9018104f147fc90cb200840b8a000caa⟩,
⟨5661,0x11888743900f407883bc1da0ea07403981ca0d80680324170093,16,0x2456357077492e220804bfc8c38de420563bdc7fb902325a6432c8021570⟩,
⟨4683,0x34d81f008003f81f80f107783a019209804981d80b203e,45,0x9222182492c4fa893d13ec48f4b0e902f2af2573cae595cc2b92573894213e127aa325c818162d204640d0afc1400195413744d904ce096657b4af9929403844b4c5cc0b8b17203020b0c9321278a3fe48659004⟩,
⟨5679,0x1f108003e41e40ea07303841920b8,5,0x12842b964f30adf95bd⟩,
⟨4683,0xd3604001fc0fc07883a019209804981d80b203e,38,0x82015ce230e4a109f093d513ea325c9b5123e2060492cb1693211fee408c81a0caa09ba26c826704b32bda57cc5c58b90181058bcb0c929425a607089e28ff921964010a00102e⟩,
⟨5677,0x69b046221d0e403e81e80e807303941b00c905c02c4130093,20,0x1cd434f08c28ecc237c410086209f513ec379077b8ff7204626c896990cb20085000a881570⟩,
⟨5680,0x6ea7535a6c11884001f80f907403981ca0bc0580280126080038819c07c019,24,0x1a60254c15502280e981a4814f07fc0dfc4100b0b8ff7204626c8afc140005ae1338af9929425a6432c80213e1⟩,
⟨5681,0x1a9ad3604602000f9074039415009304001c40ce03e01e00dc032014,16,0x204600db0228053c1ff037f09b22bf00b5c26715f325284b4c8659004⟩,
⟨934,0x69b02000fe07e03a013009303b01d00b203e,77,0x5c41d9208847b9829d22be3a08b1884350afe3ba44fd110223022570b18162d205e55e4ae795512b985724ae70c41192e4a109f08c5d20600e9815404c124962940aff900c1dee3fe026e89b225284b4c15888651a06345c0e1096d05ae133801a0b98171613dc27a04b32bda57cc6688c992068583864c0cd317722e245c80c08278a3fe48659004205c50006551619⟩,
⟨680,0xd4d69b02000fe07e03a013009303b01c40b203e,66,0x2e20ec9044215fc7b9829d1dd227e8881118d1d1c58c0b188c66192e40c01540ef71ff013744d90b8b19a22ee45c48b90278a3264655103408862564b168a50056221946818d1712da0b5c26704b32bda57cc01a0c081ff255e4ae615ce279840b8a00102f2b9e57249468cf2074c58645cc129403844b4c8659004⟩,
⟨680,0x6a6b4d810007f03f01d009804981d80b203e,33,0x969175c541069a8d312c2840c027d0cbd197c0aa09258a5020680ac44328d031a2e07084b682d7099c12ccaf695f300682e2c5c80c08278a3fe48659004⟩,
⟨680,0x34d810007f03f01d009804981d80b203e,30,0x4b48bae2a0834d46989614166840c8aff82a82c1c32606698bb9172013d027b8b8b171240b8a000caa096657b4af98c08278a3fe48659004⟩,
⟨934,0x1a9bd3604001f80e804c024c0b003e,55,0x31204a10e8e19302ac86120cd3206c40dc8810cd80afe1fc43ff94fd2c140a9869886072c2840c481915ff1fee40b89698caa205a500026e89b218104f147fc90cb2008086c14e86fe0de6099c0eb08651a06345c0e10ef7099c0b5c25995ed2be60ea401a096d⟩,
⟨934,0xd3604001f80e804c024c0b003e,35,0x3a3cae4954c27983a38b0e132a14a00e9837986fe04ce0a740eb03a91dee40b8a0013c5056221946818d17038425b416b84ce096657b4af9803418103fe48659004⟩,
⟨1217,0x7e41d00e707203841b00d406482c0152088,12,0x1d2e4bcc8d3131b1d105860aa895ce2ad65728abc95cc⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨4108,0xd3607e4338118074039c1b00c906202a414e0a004c024c120037,37,0x2210b8815fc7a990371a923088610931d20424b888cc91a61bc83fdc7fc140009ba26c82670c08278a3fe486590042a7e5470ae715792b98098c1d015eb096657b4af982d7⟩,
⟨4141,0xd3607e433811808003e41d00e406c03301920b00548280130093,43,0x8842bf85c41e28449079591412314463480612f320543fdc26e89b2099c4a5096988651a06345caa895162ad25738ab595ca04c60e80b0e13cc205c5724a0013c51ff2432c80215eb096657b4af982d7⟩,
⟨4683,0xd3608c433811808003e41d00d806682c01520a60500260126008,24,0x44217102bf9124206c45048c5118d1fee13744d904ce096657b494a12d3219640104328d031a2e57ccaa89569⟩,
⟨4108,0x69b03f219c08c04001f20e807203241600a90500260126059,46,0x620811e192e00b081800012c2806c815004350afe40d8510902120184664925902d04c60e80b0e0ff7206826c865502d72bd6133825995ed278a21946818d172be62e605c48ff921964010ae70c77279840b8ae49400⟩,
⟨4141,0x69b03f219c08c04001f40f907403901920a90500260126059,11,0x43108df09f513ec403081189b225a6432c80215ce⟩,
⟨4112,0xdd4e9b046221d08c03f01f40b104c024c07c037,30,0x81b5028817101d010101d98431030289f513ec204477b902325a6500016b95eb09ba26c826704b32bda57cc60413c51ff2432c802096d⟩,
⟨4683,0x1ba9d3606702300fc05e02a013009302800f806e011,25,0x1036401a421a857f1e280cb80f1060507d23fdc26e89b2099c30207fc90cb200825b413286fe096657b4af982d7⟩,
⟨5657,0xd3606702300fc05f82f016c0a804c024c122080039019807c007,39,0x250855a0c3029f034c0819147528f458b081b04560afe110021e8215039206d80dd8ff709ba26c82670c081ff2432c802096d10ca334464c8caa206840b813286fe096657b4af982d7⟩,
⟨5676,0x23105e02e015a0930468170070032012008003a014,13,0x41e19e4513c82002e81e800cb87fb90230b3626c88659004⟩,
⟨5677,0x1ba9d3603f815008003a01c80ac05402080f8070032012008003a014,5,0x4100fd2107020a859b⟩,
⟨3954,0x69b02000fe07e03a01c80c905e026012603e,90,0x2d822d0ff85888775912c2c5a43c88a50f721e2258b02bf8f9422481710241847e0418046001900c7000258647e383a024964504815102c1dee57e0af584dd1364133894a12d309ee13d058b8cd32a4455a4acd15ca2b805730ad495cd202057386688bb917122e4060413c51ff2432c8020c99195440d04328d031a2e31dc9e6102e2800099437f102d205e573cae4939a19ec0aa05cc03a60436070801a096d096657b4af982d7⟩,
⟨120,0x34d810007f03f01d00e4064826012603e,56,0xf00dc41d001181d923e5c00085c4036c088421a857f13f444087b902650dfc40b463b93cc1dee3fe081712d305ae57ac26e89b2099c12ccaf6803410ca340c68b95f312da086c5dc8b8928002e4060413c51ff2432c802102f2b9e57249cd0cf605502e601d301c2⟩,
⟨3953,0xfc84001f20ea07403981c20d806482f41500a004f8260126061,25,0xe9c1ab8308869e0f7120cc3b247cb8ee913f437908158ef71ff026c896990cb200854fca8815ce2ae05724abc95cc⟩,
⟨3953,0x69b03f211808003e41d00e506c03241600a004c024c052014,31,0x45ec892104022823dc42e2020c04ca1d607fb90231364500016b84b32bda30209e28ff925284b4c865900410ca340c68b95f32ad257389ec93e1⟩,
⟨3954,0x34d81f908c04001f20e807283601920b00500260126005,31,0x3b247b981441dd227e88af8eaf2c2e45dc74706fe1ee2031c77b8ff81364500025995ed25284b4c865900410ca340c68b95f32b925544ae713d9⟩,
⟨4141,0x1a6c08c04001f20e807283601600a9050024c032016,14,0x2bf821522040a74b0b8e8e13644b4c8659004280057b4af993d9⟩,
⟨120,0x1a6c08003f81f80e8064826012603e,52,0x118430c069a147528f4115821e81c91ee21bf881681bb00023dc862e807805ae137425995ed1364404081795cf2b9257389cd0cf605502e606688bb9171250005c803a618104f147fc90cb200832646551034205c21946818d17038457cc4b68034⟩,
⟨120,0xd3604001fc0fc074026012603e,47,0x58a04a308c20fe253f469a8d310c0e585059a10322bfe294003c02a825a613744d902b110ca340c68b81c212da0b5c267003409ee13d025995ed2be6583864c0cd317722e245c803a618104f147fc90cb200840b8a000caa⟩,
⟨680,0x1b50d91e9b02f810007f83e41d00d805802000fa072033017008203c,13,0x15c02484573065f0cb12734251c4e693eb185c319ca000caa⟩,
⟨4112,0x1a6c0f8067831c11e08c04001fe0f107603a01600a004c024c0bc037,21,0xf532c2a35246110fd124604d8091e92441bc83fe04d904ce096657b4af98c08278a3fe48659004⟩,
⟨4683,0x358fa6c08003f01ec0f1074026012603e,70,0x96091a21dd227e8692915f2c2e2ee08c396291962404077b803410ca340c68b896d17162cd027a160e09ee516863b953f2aa25470ae715db2b925700ae6128a1890312c15407f11022181c26704dd096657b4af994fd2c2834c48190078136440c464c0cd317722e245c80c08278a3fe4817140019542e601d3129425a6432c80201c2⟩,
⟨5653,0x6f5f4d810007c83a01cc0e5050024c10007d038816c07c031,15,0x15fc881059a2c2e1f9c3fe09b225a6432c80215f8280057b4af98811⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨4112,0xd63e9b02000fc074026012603e,69,0x6960d7a20a88af89cf19ec461cb148cb12496404065f16152b805470aa8953f2b9857389450c4818ee312c15407f1102253f4a3d145a1a62181cb0a0b34206240c826e89b2099c00d094a12d310ca340c68b81c212da2e605c584f709e812ccaf695f32c1c32606698bb917122e401d30c08278a3fe48659004205c50006550078⟩,
⟨680,0x3647a6c08003f01e20e8058026012603e,56,0x2af25874ae615c92b9c48f891e928427c258bc6240c7718960aa03f894fd1a62181cb0a160d09ba26c894a12d3173032606698bb917122e401d3102e280032a803c132114a057fc80802b110ca340c68b81c212da0b5c26704b32bda57cc01a0c08278a3fe48659004⟩,
⟨4683,0x3757a6c0ce04602000fc07c83c41d00e606482c0140098049816c0b2031,39,0x4408b0b900c0afe1fa4946840a0aa424c467904431770273c658923d2c5e40b8a0004ce096657b4af9929417302e245c80c0826424f147fc8d3128a653f4b0a07f125a626c88659004⟩,
⟨5653,0x10007f83e41e20e807383601a00b0,6,0xae015cc247c4e689f413eb⟩,
⟨680,0x3757a6c08003f01e20e8058026012603e,32,0x2496181c26e89b2043613e8154161526422940aff9010056221946818d1712da0b5c26704b32bda57cc01a0c08278a3fe4865900400f02e601d301c2⟩,
⟨680,0x1a6c08003f01e20e8058026012603e,47,0x408482015ce230e4a109f093d5192e40c01541230247c48f4b17961526423fdc811902e2068500065513c525284b4c5cc03a600f02940aff9010056221946818d17038425b416b84ce096657b4af9803418103fe48659004⟩,
⟨4129,0x34d810007e03a01cc0b004c024c0e003e,51,0x1fa422e902d039a06ec0008f72250831989ea929425a62e6052815ff20200ac44328d031a2e07084b682d7006832446550cd317722e24a000b90074c4f14817060718103fe426704dd096657b4af989b221964010a3d1614206032f41541034⟩,
⟨680,0x1a6c08003f01d00b004c024c0e003e,50,0xb15900c2c3e4e6862393eb27b24084a4394532c2840c027d0cbd192232f881a09b21954086c5cc0cd317722e24a000b90074c4f14817007814a057fc80802b110ca340c68b81c212da0b5c26704b32bda57cc01a0c081ff2432c80202a8⟩,
⟨4129,0x1a6c08003f01d00e7058026012603e,58,0xa7c09cb28d034c012082aa0d0a1d206238c9709f440c0b06860704ca1ff037f100c27344fac9ec95f809ba26c810d8b9819a22ee45c4940017200e989e28c99195440d0817007814a057fc80802b110ca340c68b81c212da0b5c26704b32bda57cc01a0c081ff2432c80202a8⟩,
⟨3954,0x1a6c0fc84001f80e8058026012603e,41,0x14740388519c21e81c31ee21ff037f102d037600047b913cc2b9240b84d915f828002e601d30a502bfe404015888651a06345c0e1096d05ae133825995ed2be600d06040ff9219640101541021⟩,
⟨680,0xd3604001f80e8058026012603e,48,0x23141ff06ac91f10c0e489894e90302282325caa3954c2acc4ae09ea93cd27984f38946928a1ee440841540de4205c40d0afc1400195413744d904ce096657b46040ff925284b4c86590041a06345c0e115f312da2e601d30078⟩,
⟨670,0xd3604001f80e8073026012603e,55,0x1100114020c053c1bf82e211770d244048820153f2b9c4a109f08c6627aa3fdc811903425282e401d313c500f02940aff9010056221946818d17038425b416b803413ec27d49698c972060181c40882a818103fe426704dd096657b4af989b2219640106551400⟩,
⟨3954,0x8c02d810004101f00dc060029010006402c00a,11,0x520ca3b060103880004220043d006407d013284dd⟩,
⟨120,0x69b02000fc074026012603e,54,0x81b502880e803788f7208dc1710809153f250a4fac14f060513ec20441540a502bfe404003c0cd117722e405c483a6205c57e0a000c99195440d0af584dd13644f1494a12d3056221946818d17038425b416b84ce096657b4af9803418103fe48659004⟩,
⟨670,0x364411c08c024c0c2037010007c03a019,8,0x9f4103c25b859b1364432c8020435⟩,
⟨670,0x1a6c08003a0152098049820007c030,49,0x100e228244902e2029e22ea4100ab495c92b9c4a349950a50289c57fca4110322c1a1f044248ff7204613744d91294056221946818d1705ae1338259803418104ad4969941d038415fc805807804364f147fc90cb200825b4af695f3⟩,
⟨670,0xd3604001d00a904c024c07c030,45,0x161627aa325cb0d90302c2803640008fb5036e07581d48bc217200a7877b9034280032a816b84dd13641338604003425284b4c4328d031a2e50740e104350afe402c03c021b278a3fe4865900412da12ccaf695f3⟩,
⟨670,0x69b02000e804c024c07c030,48,0x82a11f06270c312906336c818022d047209003e0884900b604605c8000103e8075c0db02650dfc0a788160caa05ae13742670c08006821946818d170384166c4d904350afe402c03c021b278a3fe4865900412da12ccaf695f3⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨680,0x1baad3604602000fd07c83a014009804980c4052014,43,0x3ee41d00cbd22de3dc41e807180eb040d04d915eb102240c0ae510402b9c4ad47fb90232b805730946932a14a057fc81902b110ca340c68b82d7099c12ccaf695f318104f147fc941d25284b4c8659004⟩,
⟨680,0xdd569b033811808003f41f20e80500260126031,41,0x3a92c3840309e611770dfc0aa082015c92b9c4a349950a502bfe40c87fb9023205c500094a02b110ca340c68b82d7099c302095a92d3283a10d42bf900b278a3fe48659004096657b4af98811⟩,
⟨934,0x37afa6c08c0400140098049824006e01d,14,0x5c482a007520e804d910cb20080b5caf584ce096657b4af98ff9⟩,
⟨1027,0x1a6c0ce04602000fd07c83a01600a90500260126059,38,0x20195ff0b882940892100c22ea45dc82015ce228c4a345cc0ff720464a5015888651a06345c16b84ce18104ad4969941d0b3626c821a857f20164f147fc90cb200812ccaf695f3⟩,
⟨677,0x1bd7d36067023010007e83e41d00b00548280130093,52,0x27a458709950c5d14a02d1caff840d165c2cd017002a50b48013006c00d92c14000423904280b1606dc22381d60552100c77b902e2800137415882d7099c3020699859b136410d42599453074c15fc80593c51ff2432c80215ed10ca340c68b95f3⟩,
⟨120,0x34d8100074026012603e,53,0xd0a25522ad065f0101173013e800081d7082212e040f81b604ca1fa43fe06fe054a514cb0a02a810220a7821a859b0afe402ca0e92b500f0086c4328d032528345c0e112d32bf0500016b84dd1364133825995ed2be630209e28ff9219640104b68034⟩,
⟨450,0x34d80f90748324126070,12,0x1922334c9ea8cd9265e4cc499a9334205c40d0a000caa⟩,
⟨539,0x358e09303080f8076032014808003a019,7,0x585025c103209ba26c88659004⟩,
⟨670,0x34d80e906482a4126078,7,0x341864b91d623ae40d0a000caa⟩,
⟨670,0x34d80e9054824c0f0048,8,0x206247a4aff8a4614a00a788171400⟩,
⟨677,0x3755a6c074824c0f0048,12,0x27aa4cbc9988a50192e57fc6879030206440d0a000caa⟩,
⟨680,0x1a6c0748260126059,35,0x4cd864b8c8d1a0c070852815ff206232283fe0bad05542e88b0a02a50dfc0a782758502205c40d04d915f8280032a816b84ce096657b4af98c081ff2432c8020c89⟩,
⟨934,0x34d811808003a414009303c0160090019,10,0x13281d60dfc219414f0d031dee0b5c26715f3⟩,
⟨1027,0x34d811804c02000f206802c00e0052020,16,0x28d853bc11788fb037e110c0008210042c042c13282a9096657b4af982d7⟩,
⟨937,0x1a6c08c04001400980498160050008,24,0xde05590881084c0afe44a421a85c410ca08400ea81d71dee4b4c16b84dd1364432c80204ce096657b4af983a9⟩,
⟨1208,0x3755a6c07482a4126048,9,0x11d714a0325caff9030206440d0a000caa⟩,
⟨934,0xd3604602000e90500260126048,48,0x2bfe40c45280ced23a254e0a9a100b0afe0ba40260001036e3260698844319a6143847d8901174453c0a29961409700ea48e406fe080634581d3102e280032a816b84dd1364133825995ed2be630209e28ff92196401064482a8⟩,
⟨52,0x1a6c080026012603e,26,0x20187ff1a061f7c43283a9056209a01d302a8191201e001a12d305ae13744d904ce096657b4af98c081ff2432c802096d⟩,
⟨120,0x34d810104c024c0f0049,26,0x53f02b4192e58506830d0f191a40d0a000caa05ae13744d904ce25ae4b6096993c509d612ccaf695f318103fe48659004⟩,
⟨120,0x1a6c04c024c09203e,38,0x81b857f2a6810d442602080562240caff9031139001e0275826815083fdca0002d709ba133825995ed2be625b469d09fc13f626c896c92d725a630a001a13c518103fe48659004⟩,
⟨680,0x34d809804981e407c036,42,0x3f387eb197a325c81802a60afe40dca9a07df1098219477b8ff705ae25b44fe09fb1850334466c89c80a0412ccaf695f31810500069d12d725b200d096993c51ff226c88659004193232a881a102e⟩,
⟨680,0x1a6c04c024c0f203e,36,0xfce1fac3030896190632f464b903011780aa06688cd9139014088171400193232a881a04dd1364133825995ed2be6302069d12d925ae4b6801a13c51ff24b4c8659004⟩,
⟨52,0xd36026012603e,44,0x1d5e39a41d007ec07c41ff04a98cd90c0e34c46880d0f191a29181540078184c4b6096d12d725b227e44fd92561a7400d0817103425a657e0a000caa2bd613744d904ce096657b4af98c08278a3fe48659004⟩,
⟨52,0x69b0130093,49,0x42018a8207417b00230232311c0008c97061e098c0d9843520600e802bf96141f5c43f44c007df204a1d7c43285ca0bb417542e2097f0fea254801a13c518103fe426704dd096640d04d912d321964010a000caa05ae57acaf695f3⟩,
⟨120,0xd36038412603f,13,0x5d510ca17103ef897f214257cc01a07f513644b4c8659004⟩,
⟨120,0x69b012603f,15,0x426c2e207df0baa49a443313c500f01fd44d912d321964010af98034⟩,
⟨680,0xd36092814209903a018407c03a01c00c806002400a0044010005,15,0x2c640a6003028a2107820a84200cd2166c2bf909725a657b4af989b2⟩,
⟨689,0x6c8b4d8215050824c0ec066032818407403000b0050010006,35,0x11a80c6035a166a2c500ab81e103c40eec0ec02e005d2053000e1491286e51444d906690b88426c034837e0a2215fc84b92d32196401001a15ed2be6047800082d7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨689,0x6eab4d826704981840740330180050010006,37,0xccc0dfc274805307c228d65214158848410461ac843788661364432c802037e0fbe57b4af985110068583466d902c188e31dc9ea8c97206032a8a00102524d240d000082d7⟩,
⟨680,0x3755a6c133824c0c203a0180050010006,37,0x75f002c009050f0c54189c0aa0158811e00d2000416b807810de21984d9037e0a2215fc84b95ed0b88426c3ef803425a6432c80215f3188e325c8180caa280040949349034⟩,
⟨689,0x6eab4d826704981d40c203a0180090010007,47,0x288c1dd833b074650dc0cd148d28a851aca3381c904721bf86660c4e18b0379003c086f136419a466d902c188e31dc9ea8c97206032a8a001025206806f443301aa0b88426c96990cb20080df83ef92692bda57cc2888034⟩,
⟨692,0x3a018408203e01e00e0064030012008003e01600a004401c008,7,0x2c7019a01eb28b050dc20a8420⟩,
⟨931,0x69b04ce21504981980c203a0180098010007,33,0x14830f84066c58e0a2306680cec1d181eb07765244a2c14371bc801e043789b20cd206f443301aa0b88426c96990cb20080df83ef92692bda57cc2888034⟩,
⟨689,0x3755a6c133824c0c203a0180090028008,44,0x19981bf84e9022d0f8451aca4283a30d640ad0158807810de19a42cd857f212e26c866d902c18ee4f5464b9030195450008129034037a21980d502a80b88426c96990cb20080df83ef92692bda57cc2888034⟩,
⟨680,0x1baad36099c12606101d00c0028008,32,0x290a1f081d189d2039633303af86fe0d0e1a1415882a8006821bc43309b2219640103ef95f319b640b06238c7727aa325c8180caa280040949349034⟩,
⟨689,0x3755a6c13388501260610180090010007,20,0x39208b437f0ccc13a41f08a359485006821bc43309b2219640103ef92692be6336c8161030⟩,
⟨680,0xdd569b04ce09303080e8060008,30,0x18b033103b05160a1b82b1035406f400080c808780aa016b807810cc19a41bf05110afe425caf685c421361f7c934803425a6432c80215f3⟩,
⟨692,0xdd569b04ce09303080c002a009,55,0x33d822a906b28e85560a40954c0f843a204e904b8233a333037f01a2034e06f400080c8087a3fe081190a600f021bc43309ef13e426c82bf90970b88426c96990cb2008336c81613d5192e40c06551400204a40d014e826406fc1f7c93495ed2be6144401a02d7⟩,
⟨931,0xdd569b04ce09303080c0012007,49,0x5ed066834d0a2a101f2902521caa607c21d10274825c119d19981bf80d101aa037a01e043788660cd227bc4d905c421364b4c86590042c12336c81613d5192e40c06551400204a40d014e826406fc1f7c93495ed2be6144401a02d7⟩,
⟨692,0x6eab4d82670498184060009,57,0xb9820062408a76152c1046520caa804150f843a2062c09d20970467466606fe009c047800083a305682940132029d05ae01e043788660cd20df828889ef0b3615fc84b87df25a600d0af695f31364432c8020cdb205857fc81913d5188e325c8180caa280040949349034⟩,
⟨931,0x19407803b01c00c804001f00e8044010005,8,0x143c107800d144f023c02500640069⟩,
⟨680,0x3755a6c070024c0c2030,51,0x103c5d009d4087818103e102b1290a1460a79144e28b0515419881aa037a00041d18530104e0aa015a0c47192e40c081a140019540b5c03c086f10cc4094334837e0a22171084d859b0afe425c3ef9269278a4b4c01a15ed2be626c88659004⟩,
⟨689,0x8f044010206101f00dc06002000f8044010007,5,0xb1c03d60cd00d501bd⟩,
⟨689,0xcd1092823c11c088028413208103080f806e03000f8044014008,11,0x2c640f1014c00d2000415889b20cd215fc84b92d3⟩,
⟨692,0xdebe9b02000ff05b82c012607803080e004001f00e8044012005,29,0x13d5192e4674214917f1d103a08ae4954c203e2e8837f040f009c01408171034280032a8853003425a640942cd89b221964010a29829d⟩,
⟨670,0x1a6c070024c0c2030,65,0x13d5192e4674214917f1d103a0818b15c92a980b6480f829e16381bf819a0331034406a80de80010568099014e82b11a6a27504e907c2290e5168a2994392c280aa08171034280032a816b90a600f021bc43310250cd20df828889f313de171084d859b0afe425c3ef9269278a4b4c01a15ed2be626c88659004⟩,
⟨680,0x3647a6c06482f816e0b0054824c110081,25,0xd0613cc49fc69a906b203e5560aa60e88233a47507fc10231364429801a12d321964010b06160d27a440b88129400⟩,
⟨680,0x3647a9ad3602f816e0b00498204022009,9,0x1009c068837f02a814a0099014e82d7⟩,
⟨529,0xd91e9b04ce07203280f00700300148074022008,13,0x10392032015082110d0a500065502d710cc51b4b0a160d⟩,
⟨692,0x6f5f4d806501e00c004001f00e8044010005,12,0x5f01d7c50e834f003c076008f0094019001a4a1c9453⟩,
⟨670,0xd360380126030,68,0x2984536856e8ade146a28c45e90b28033c0d040e5875f061e14c429801eb0668076019881aa037a000415a02a80c0230b8a43945a287257fc63b961417d82f709e9160d2c142f8814f059b0b8815fc84d909713e427bc1bf06690fbe4094437926910cc4f146f2102e13644b4c8659004280032a816b95ed2be6144401a0078⟩,
⟨680,0x6eaf4d80be058024c102030,43,0x4af89f213e6279848ec813162e184a308061210021ffc54a8aed95672aca5598ab211411a6a1efc303902e280057b485312d300f021bc4328d3a0c9427504d90c0824d21f7c850829e006857cc8659004⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨680,0x34d80be058024c102030,32,0x2570450494695682b9a4fb0a9615282172400865e8d0f20600aa08171034280042989698d3a1a2c274460412690fbe428414f00342be626c88659004⟩,
⟨790,0x1baad36024c102030,36,0x13ae4faca0e93cc251a400485d95cd27d854b4a9615282172400865e8d0f206058248171034280042989698d3a1a2c274460412690fbe428414f00342be626c88659004⟩,
⟨934,0x1a6c08003f41f20e105e02e815c093,24,0x27cc4a409e611822b9a3b6881f952c2a50507485c90021dee3fdc811902e2800429896990cb2008428401a15f3⟩,
⟨937,0xda769b02500f1074824c060008,11,0x1bf812691ec191240d043287df21420a7801a15f3⟩,
⟨1274,0x19908003fc1fa0f207883b01d40e807082fc160061,9,0x13b425903084922123b2b805758a959529⟩,
⟨680,0x34d80b00498204060008,75,0x8c037f075f1d5410f029801e905d00bc01970f220afe46208058ee82b7a5708a9b95d8247a48ec6100c241cd03ff827d03a9192e4854683162e074c1e588f885c4244c4a7489689fa05503bdc8171400195457acaf690a61a7434584aa12d317842c8030380780c9421bc4328d3513a826c860412690fbe428414f00342be6432c802143928a651b4b0a0316⟩,
⟨934,0xd3603fc1fa0f107082f0162093,15,0x4a9485f91f11efc481090f91bf1f7c408c01a09f625a626c88659004⟩,
⟨450,0x1a6c0498204060008,50,0x8d5902723da07089f3128d21523244ae695ae19a654b0a95952919b2507485c9002197c58b81d307bf055034d4303831613a827443250d3a205c40d0a000caa2bda42989698078181049a443788650fbe428414f00342be626c88659004⟩,
⟨680,0x1a6c07e83e41c2093,23,0x4f3081393e6251a42a4a0e92b5205c500085312d825a6432c80210b92a5054a4ae6952c20044284af98034⟩,
⟨1419,0x69b01f20e905e024c060008,50,0x62e057f185e34c02c98cdb206040c8b04948329f05850a34946828ce51b412686fe23ca31dc9e61027191240b08171034280032a8af690a625a601e0604126910de21943ef89b2219640100e115282a6a54a480110a12be600d0154029e⟩,
⟨2413,0x34d80ff07c83a01c2093,18,0x9f593cc27344004817140025b04b4c8659004217254a0ae6952c20044284af98034⟩,
⟨1419,0x69b01f20f0074824c060008,46,0x8d58a840bf816389f30c94054a336c818057f25201efc88112b812b8162c816102e2068500065515ed214c01e0604126910de21943ef89b20384345c96c12d32196401085c95ae2a565734a961002214257cc01a029e⟩,
⟨1532,0x1baad3603f01e00e404980c0052008,34,0x33189470c08254ca4194f81a6051a4a34146d049a1d206238cbd192e40c0b049034280032a803c0c0824d221bc43287df21420a7801a15f31364432c80201c2⟩,
⟨1532,0xd3603f81f80f0072024c0ec07403300c0052008,36,0x185831f86698c4c12ce2ee412689cf0cca198ca8214fd28da34d469886072c2817f08171034280032a803c0c0824d221bc43287df21420a7801a15f31364432c80201c2⟩,
⟨1419,0x34d80f9078024c060008,41,0x10bf13ec46f88af86fe0bf831dc81791a919ec4ae067913cc12da4e688c1128d2002162c811902e1364500085312d825a6432c80210b92b9e54a0aa7952b2b9a54b080110a12be600d0154029e⟩,
⟨1532,0xd403c41d00c105c02a414c0a4,2,0x8df915f⟩,
⟨1540,0x1a6c11603e81e20d805e02c4140093,11,0x3ff077689f61dee26c8a0010a600684b4c8659004⟩,
⟨1419,0x1a6c07c824c060008,60,0x1eaa352488c1208240040dc8fd935f184430849a70fd1247c49108a0860427d240bc95c13cc12da4a3480090bb27d8162c15415682b9a5700ad915352b9e5578a8b952d2a5854aca9495282172400896c0de420583fdc7fc102e280042989698c0824d21f7c850829e006857cc8659004⟩,
⟨1540,0x6642000fe07e03e01ea0f105c02c0140093,22,0x90d922926c048f4922102727b245049ef9380257040a896990cb200854a4adb95282b8054acab4152c⟩,
⟨2431,0x6642000fe07903c41d40e807302fc1600a5,11,0x486c9149360247a49108c393cc2b6e54a0ae0152b⟩,
⟨2519,0x1a6c0ce03f01e20d105e024c060008,28,0x3dc181481916090c0e15fc1e09037074030847e88ff7206857acaf68078181049a443788650fbe428414f00342be626c88659004⟩,
⟨2431,0x69b03320fe07e03c41d00bc058024c060008,56,0x6a207ac5908af30c0a40c8b048607074019482e20eaa22483a208d4136622f845d091f123d12fe40b881a14002bd657b403c0c0824d221bc43287df1364553cae0152b228255a081f860425ae162c850829e2be6429801a12d3219640107fb90232a58275ca9a9529⟩,
⟨1540,0x34d819907f03f01e20bc058024c060008,29,0x1239279845d081391e612fe275c81f8ff7204640b8a0015282a5854d4a9495c02a56181096b858b21420a78af990a600684b4c8659004⟩,
⟨1540,0x1a6c0cc83f81f80f1058024c060008,43,0x2d885b709460b4e33bca7c08bb1a6034d0a4114870c0c164c2c70d0f2c1215fc3df910212b8181081712d3280057b464c8caa206801e0604126910de21943ef90a1053c00d0af989b2219640100e1058b⟩,
⟨2431,0x6641fe0fc07c03c41d40e105e82d8160093,26,0x9f3123e24ca308896092bf246040a077489fa253840ac77b89b2181049a496b92d321964010ae195cf2bb654a0ae0152b⟩,
⟨2595,0xda76a6843a17807883a81d209304001e40c2037,10,0x5368a50112c4cc8644902e206826c88659004⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨1540,0xd3606641f80f1058024c060008,53,0x13cc24224fa091e923e1446325caff86061a1e40c081916090c0e171c8f885c4244c4a7489689d7228225fc302102e2068500065510a600f03020934886f10ca1f7c85080342be626c80e1058b25ae4b4c8659004053c54a0a9a95292b8054acab4152c⟩,
⟨2519,0x1a6c0cc83fc1fa0f107402c0126030,23,0x48548f884fa244c4a748171400181049a43ef9141256a429885080342be64b5c14f12d321964010ab4152c⟩,
⟨494,0x69b03320f1058024c060008,60,0x74007b87e8923e196c259c5a209ba118c34d04eb8a23192e57fc6878cdb206040c8b04943629d853f8b0a148429065204a4385930b1c15fc8058604205840d0a000caa2bd657b403c0c0824d221bc43287df214200d0af989b20384162c96b92d32196401014f15282a6a54a4ae0152b⟩,
⟨958,0x34d80f106c024c060008,49,0xc32077c09406878cdb206051a4b0a14842906521c2c9859b0afe1bf83260f80074046fc7df09f503dc40d48160ff71ff040d065515ee2bde57acaf690a625a601e0604126910de21943ef90a1053c00d0af989b2219640100e1058b⟩,
⟨494,0x34d8199078824c060008,41,0x727192e343c81814ec2c28520ca4385930afe1bf881b91bf13ea54d40f715291fee40d09699400195457b403c086f10ca26c80e1058b173030901df0c0824d21f7c85080342be6432c802029e⟩,
⟨1540,0x34d80f106e032016209304001e40b0030,37,0xc970e4e40c0a7616142906521c2c9857f206e54d47fd86fe237e27d44fb0ff72068500065515ed214c01e0604126910de21943ef90a1006857cc4d912d725a6432c802029e⟩,
⟨955,0x6eab4d80f104981e4060008,59,0x3d4c2e20371077607ac2fd953a07e40f04a9a03a0206e44087c9057f0dfc164c1269486286c51a8a7794ed11462a0c5280c972bfe40c08190ff71ff040d09699400195457acaf6807810de21944d901c20b162e608580c24184a0ef860412690fbe428414f00342be6432c80201ee⟩,
⟨2691,0xda705e019009304001e40b0037,6,0xaff8a502062228cb059034⟩,
⟨3164,0xd91e9b043a1f008003c41a00bf05e02c012608003c81c80b0037,19,0x22409f40c772c4c48a491e923e0dfc322439108931364500065510a600684b4c8659004⟩,
⟨3309,0x69b01e20a904981e4060008,64,0x6a62bcc3ce936603d61804b13122907e40f0491e923e074047987c9102e280057ac0f7143914a057fc8188c5c228255a0a9c10a62b8054dca9a10370afe164ca438ff7120253c0b0a07bf077601e0af6886f136418106120c20181049a45cc12d725a6432c80201c210ca1f7c85095f321600ef814f0034⟩,
⟨955,0x34d80f104981e4060008,49,0x737049a1bf86768a502bfe40c462e11412ad05700a9c15372a6840dc2bf89010b2653c0a43946d0f7e58501dd86041fee57b4853007810de21944d901c225ae4b4c5cc10b0184830801df0c0824d21f7c850829e006857cc8659004⟩,
⟨1540,0xda704a012604901b80c0052008,3,0x1cf41269034⟩,
⟨494,0x1a6c078824c060008,68,0x6a62bcc3ce936603d61804b13122907e40f048a0923d247c0e808df8f920dfc1810ab415c02a7054dca9a10370afe164c1d4948728da50e48188c970f7e58505230d101a0c343c1dd81ee1840309085803be25ae3fdc81a1400195457acaf690a625a601e0604126910de21943ef90a1053c00d0af989b2219640100e1058b⟩,
⟨937,0x6f5f69db2104001c40da0580280124060008,6,0x6208a1d04a60974a4c8a7e⟩,
⟨955,0x3757a6c04e824c0b2030,24,0x2a6a402ca948607206a197c5cc0ff71ff042989698078181049a443788650fbe428414f00342be626c88659004⟩,
⟨958,0x37afb4e04982000e206102c0124060008,9,0x3a90f8e296053f10341364432c80214e3⟩,
⟨1540,0x6703180e506c03241780a90500274132093,7,0x39a48040eb6214c4b4c8659004⟩,
⟨958,0x1a6c04981e0060008,50,0x3a6024d0dfc18106208c472c3e54d4a89152921603ff452803be077615fc2c995ff290e51b48188c970f7e58506468d101a0c343c81a1400195457b485312d300f03020934886f10ca1f7c850829e006857cc4d910cb200807082c581ee⟩,
⟨2300,0x6eaf69da6c0ce024c060008,37,0xc77188223f044d161f20160eec2bf859329e0521cb0a102e2068500065515ed00f03020934886f10ca1f7c850829e006857cc4d910cb200807082c581ee077c339c818960b⟩,
⟨1540,0xda769b019209d0498190060008,48,0x128853e469807090e14255837f08c10c0831046238865181049a43ef81c219a2339c64c8caa205c42c0a890c83197a40c047e01ee077c40d08058ab4206c44087fb95352a523ff485095f3053c429801a12d321964010818960b⟩,
⟨1540,0x6d3b4d80c904e824c060008,46,0x69809ce29bc538c56487cf1896181055e0ab4179440d8805903722043fdc4d90c0824d21f7c0e110312c1633446738c99195440b86418cbd206023f0a9a95291ffa4284af9829e214c00d096990cb200807b81df1034⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨3164,0x3753ac6d3603a019209303881a00ca05c02800c003a008,62,0x8af91be2310469895292af1d384ed096c92b526a84c6c69a0d30156816489e609470f9e316062e902e28000ef885815282bac54a4aa795792a563ff485312d30b36521ca7c14821d6c1bf81269469290632c43e994e02908164c604126900f021bc43287df21420a7801a15f31364432c80201c2⟩,
⟨1540,0x369da6c0498120060008,55,0x277880c88c122ee31046238c5c09702c5c5c486fe11340934a7614692906164c2bf8604190632f481808fc2a6a54a47fe8a502bfe33448188ce72c1640b8af68c99195440d085312d300f03020934886f10ca1f7c850829e006857cc4d910cb200807080f703be⟩,
⟨955,0x1a6c0498120060008,51,0x25103238ab41a62181c81b100b2a6a54a47fe8a50192257fc6699031120222d41dd857f0b2653f4a7814870f7e58508180c970c083fdc8171400195457b485312d300f03020934886f10ca1f7c850829e006857cc4d910cb200807080f703be⟩,
⟨1419,0x1b4fd36024c060008,48,0x2bb254e088b100b1a6233c8658857f13842df03e3859329e0538ca4388bd2c2829ec8180c91192e4b4caf6807810de162c0f70cd319b2222c4d901c210ca29b41dd8c0824d21f7c850829e006857cc8659004077c5000655102e⟩,
⟨450,0xd36024c060008,35,0x310450e8a3804ba09843e487c714b032f4818149629c05850a7694f01504228c2c58a6d07760ef80f701c2206826c84328c0824d21f7c850829e006857cc8659004⟩,
⟨494,0x6b1b4d8179049824410007103401940a0030,32,0x1f2a15fc55a05930f9e5218a7014ef29da57b403c0c0824d221bc43287df136454d4a948e6b053a07087fb90a625a6432c8020ff821420a7801a15f3⟩,
⟨955,0xda769b02e009304001c4092030,55,0xaa06878d302c28521c2c9857f1f2a2ad062987cf0f8e01e0a9a95291cd60a747fb90a625a63fe06688ce7193232a881708eb03dc296053f10312c1621bc43289b2188e3e4c1d002642bd657b437f026b03840b5c81a0c0824d21f7c850829e006857cc8659004⟩,
⟨494,0x6d3b4d809304001c4092030,53,0xe8f21724b6064a0d0f2c28538c1dd88eb03dc311c3788f9307401bf852c0a7e04c809ac81710342bf0500065502d72bd657b4604126910de21943ef89b22a9e54acae6952c1cd60a740e10ff7214c4b4c86590041ff0428414f00342be6339c818960b⟩,
⟨677,0xdd569b01c80c904981e0090030,31,0x4c6c74c8e9c262a4a1496c02a51a1e40a881a152d2af254ac85813cc205c54a0735829d03843fdc85312d3219640107fc10a1053c00d0af99400⟩,
⟨677,0xd6369b012608003c0194090030,32,0xb2615fca43961f2c280a9462e95ed00f03020934886f10ca1f7c4d915352a5239ac14e81c21fee429896990cb20083fe0850829e006857cc52815ff⟩,
⟨955,0x4421c80e303941b00c905e02e0126088,8,0x207846149800e6a204e3fdc81193d9⟩,
⟨958,0x6d3b4d809304001e0090030,41,0xd0f25081efc4fd83bb188e0a9481a15ed00f03020934886f10ca1f7c4d915292ae054a0abc952b2b9a54b0735829d03843fdc85312d3219640107fc10a12be642c052815ff2062582c14f0034⟩,
⟨1419,0x6d3b4d809304001c40c8030,48,0xb2615fc4ef1102256a23041dd8c41188e57b403c0c0824d221bc43287df136454a4ab815282af254ac735829d03843fdc85312d3219640107fc10a12be633446738c99195440d081710b014a057fc818960b053c00d01df01ee⟩,
⟨1540,0x1ba9cd109984940bd04001e40e206803280f8070030,18,0x62989cc171253e069808fb2904521c30305930b1c15fc88112b513644b4c6040c58⟩,
⟨1426,0x6d3b4d809304001c406001d,82,0x19702f0154e14c499f85c426ca44e88a5131b26a82ad06588d300f9e1f4c4a38b62162e2e2447d88ad25b45380a7614f8289c34d0b0a148429065208a4385920b2616382cd902c280001e0604126910de21943ef89b22af854a0ac195292b4e54a8735829d03843fdc85312d3219640107fc10a12be633446738c99195440b88580a502bfe40c4b05829e0068345c641903418b0162c1df01ee⟩,
⟨494,0x369da6c04982000e2030,61,0x4b822e23d0074c103c25e830849bf161f206c40dc737857a0afe16483020c5d0b16320c68b83be216029400f7102a204657b403c0c0824d221bc43287df136454d4ab595292af254ac735829d03843fdc85312d3219640107fc10a1053c00d0af98cd119ce32646551034205c57fc818960b⟩,
⟨1208,0x1ac6d3603e013a09304001c00ca030,45,0x11fb24723d008be8cbd207840c06140c2126fc587c81b0f14206e39bc881102a204640d060412690fbe54d4ad915292b8054ac9e60c5d205c54a0735829d03843fdc85312d3219640107fc10a1053c00d0af99400⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨1208,0x6d3b4d809304001e40ca030,66,0x81e117d13ea4df891f135926284bcc74e0e981d424c848580a2325ae294065e88eb206053b0b0a1483290e164c2bf84b81a2e40a881190342bda01e0604126910de21943ef89b22a5a55aca9495792b8054acaff90312c1607b89e60c5d205c54a0735829d03843fdc85312d3219640107fc10a1053c00d0af99400⟩,
⟨1419,0x6eab4d80f604981e00e0030,21,0x10bb197a343c818102e20685000a968e6b053a07087fb90a625a6432c8020ff821420a7801a15f3⟩,
⟨677,0x369da6c04982000ca030,57,0x5930afe521cb0f96140b1646a474406f119180e8037f026404d60a9425c13cc18ba40d0afc140019540b5caf595ed00f03020934886f10ca1f7c4d915282a5a54d4a94954f2a5639ac14e81c21fee429896990cb20083fe0850829e006857cc818960b19a6339c81701ee⟩,
⟨1208,0x1a6c072824c092009,10,0x7c983a00dfc099013582d72bd657b4af98034⟩,
⟨494,0x1b4ed36024c100030,60,0x1d041bf851186060bea32f42c710300afe1efc4fa9102256a46041dd90b0077c294025c0c41188e0a940f714002bda01e0604126910de21943ef89b22a5255c0a94154f2af254ac735829d03843fdc85312d3219640107fc10a1053c00d0af98cd119ce32646551034205c57fc818960b⟩,
⟨677,0xd36024c102030,41,0x26c148c1bf899911e613ae0e98b1702a80f7e34d4303831613a8192868b102e28000b5caf68078181049a443788650fbe26c8a940e6b053a07087fb90a625a6432c8020ff821420a7801a15f3⟩,
⟨450,0x69b0126030,49,0x11241e5e41981d005c4078c171c6138607206e39bc2bd057f0b26521c3df96142060325c0f702a52a6a54e8a9495281cd60a740e1086f1810219493487df21420a787fb8ff81364500065515eb2bda57cc853003425a6432c8020078⟩,
⟨494,0x36fdb4fd3604001f80d006602fc14009d049824411a088,32,0x23f648f48f30f93192220403fe8f751cba3cbc81709b22bf05000af98caa10220708a9415b22a525480ae0152b1cd63fdc853003425a6432c8020ff8⟩,
⟨494,0x1b4fd3603f01c20bc04e824c110061,45,0x11e61d0432448ba83e207d23cac1d001ee19a645045dc8c2818422f2881b0f14206e40b8a000caa2bd657b440887ff038426c8a9415122a6a54a4aa7952b2ad054b073590a12be63fdc853003425a6432c8020ff8⟩,
⟨670,0x1bd7d3609280fa05c0188074022009,13,0x54708860bc0176826f07bc1ffc3f8864225a626c8a2994fd⟩,
⟨677,0xdbf6d3f4d81f0076038412609103e81ec0e801b,22,0x91e8fd125ae32445d107e70a94152440887ff0fe2070896989b221964010a7e96142060325c6551400⟩,
⟨790,0x37afa6c070824c12206102e0074034009,41,0x45610ca17041988c220340069c0d20e5400020cb8064043d05e0102816b807810221fc43f20642038426c8a29945a28f454e8a9415202a5639ac85095f31fee429801a12d3219640107fc029d⟩,
⟨677,0x6dfb69fa6c0f8038412609103e81d00b801b,17,0xcb1054a273c4a587ff0fe2070896989b221964010a7e96142060325c6551400⟩,
⟨670,0xda7e9b01f80e1049818403a009,55,0x1a5843281a719ec340c000929021724b600260d0605da33b0679082a08860a9418b03a0053c334c5dc85a7205c0b5caf595ed00f01ffc3f201c21364514ca3d16142b8054acae6952c1cd64284af98ff7214c00d096990cb20083fe014e8d312060325c6551400⟩,
⟨494,0x6d3f4d80fc070824c0c2009,10,0xf711020afe0a7896990cb200857b4af9829d⟩,
⟨670,0x369fa6c07e838412609104401d40c205c,51,0x45f03fe92af19223dd46108fd11ca03950197103c05da334c679044319aa408c81709b22bf0514cb0a1030192e32a8a0015d62a4054ac8a092d92ad054b095a8811038415fc80595352a5239ac7fb90a625a6432c8020ff8214200d0af695f3⟩,
⟨677,0x1b7eda7e9b01c20bf049824401a009,43,0x117489487e71a9432440d381a41eea3f347e880011ca03950026032e1bc80b5c03c08110fc807084d9147a2c2840c064b8caa2800545ca9415202a5639ac85095f31fee429801a12d3219640107fc029d⟩,
⟨934,0x1b7eda7e9b033c0e1068824c1220610130074036016,24,0xb82117429807e7192230887e88ff800f01f900e109b225a6432c802147a2c2840c064b8caa2800428401a15f3⟩,
⟨958,0x69b026c0c105f80f80760380130074036016,5,0x11290b88117429815f3⟩,
⟨677,0x1b7eda7e9b01c209304881840b8009,59,0x46a074413cc247c47987c98c910fd21f9c1df03a6034e069000080c805da0a9481702d700f01f904d9145328f454e8a94154f2b8054ac8a092d92ad054b095a881103840c582bf900b03dc54d4a948e6b1fee429896990cb20083fe014e90a1006857b4af996142060325c6551400⟩,
⟨670,0xda7e9b01c209304881840b8009,46,0x34b08650d7a3a3474406fe052624185d1082919ac2eb466982a5053c40b803c08110ffe1f900e109b228f453c0b0a10302a5a553ca958e6b214257cc7fb90a600684b4c86590041ff00a7468302a803dc325c6551400⟩,
⟨677,0x1a6c0cc84001fa0e8073837017e0bc05c02c0152088,12,0x253c47c4958119922ea46207440e822bac54a4aa7952b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨670,0x6d3f4d80e104982440c2009,57,0xf3c242a39507de923d1fa2589c15293cc1744240481305a417102f2814f102e0ffe1f904d914f02c2840c0a9415122a405700a95914125b255a0a9612b5102207082bf900b2a6a54a47358ff7214c4b4c86590041ff00a7485080342bda57cc68302a803dc325c6551400⟩,
⟨677,0xdebe9b033210007e82fc15209304401840ba01d,18,0x15293cc174440982d20bca205c5000853003410220708a941529256a4b4c8659004⟩,
⟨494,0x369fa6c070824c0c2009,50,0x1df01a7034800041780099054a09bc1ef03e907400a782bf914120164b6495a81ee05ae57acaf6807810221fc43f20642038426c8a29947a2c2840c064b8caa280054d4a9495682a5839ac85095f31fee429801a12d3219640107fc029d⟩,
⟨670,0x34d80b70548280126088,24,0x20284f988ce8e8d2be620440e1152d2ab0553ca9593cc204a40b8a940e6b1fee429801a12d3219640107fc1400⟩,
⟨677,0x3757a6c0db03a41ce0b7050024c076037,27,0x173c46305c41a0634d489489fc203641ac8d393e617443fe081195f3214c00d003c07ff0fe2070896989b221964010b0a081f⟩,
⟨934,0x1babd3608a43f81b60ce06681fc0f605b829814009304880ec06e029,28,0xb0015fc2e20d031f3844a44fe09fa203441ac77b8ff820465000af695f3214c00d003c07f10fc819080e112d31364432c802081f⟩,
⟨958,0x1b7dd36038416e0a6049817006e009,56,0x980bb4000857f087c06908038d0608aa49fc67b03a620360b5c03c07ff0fc8514ca3d1614206054acaac152e2a6a5758a9493cc204a40b8a940e6b1fee42989698ff828000a3414986fe07400f90afc15eb2bda207c3f4829e214200d0af9829d038426c88659004⟩,
⟨958,0xdbee9b01c20b7049817006e009,41,0x7ec11862ee496c12da25ae4b648a08ee911b246801df0ef7206820443ff87f1136440c0ab4152c2798409481715281cd63fdc85312d3219640107fc140005261bf814f10a1006857cc14e81c2⟩,
⟨1419,0x6df74d8101070824c0d0037,13,0xd0611864b6096d12d928001ffc0e112d31364432c8021030⟩,
⟨1426,0x37562670fe07e82000fe06e02e812607903400c8062024,17,0x12b019e44ad421108c3087c4a6c81607ff0fe21f904d912d321964010b0a0866⟩,
⟨494,0x1b4fd360384126009,50,0x77491a02282406c93a05921a06162c5e503be103e24f8149828c0fd21bf814f13cc204a49a44330c0803dc55a0aeb15cf2ab054b0a9495281cd6428477b8ff71ff040b84d915f3214c00d096990cb200820440e11030192e32a8a00029d⟩,
⟨958,0x1b4fd3603c0126070,7,0x33646698cbe192240b8a000caa⟩,
⟨1426,0x21d07f83c41d00e705d02dc140093,7,0x405c93692d321964010ae795db⟩,
⟨652,0xdebe9b04ce09303f81e4064009,31,0x2cd42460455052222cc46308740ce050003ff87f10fc84b4ca3d14f00fd226c8865900405180a3414986fe053c49a43f0086600f000d014e81c2⟩,
⟨494,0xda7e9b0126009,42,0x96e0d031a0c0a3069a8592077c0a949e61558104e24f8a9407e90ff839ac14f10250fc049a443313c503dc0a747fb8ff8205c26c8afc15f3214c00d096990cb200801e00e116142060325c6551400⟩,
⟨652,0x1a6c05b8280126071,14,0x75503a0053c0f883fe09b221964010afc15eb2bda57cc01a01c2⟩,
⟨657,0x6df74d80f105b8280126078,8,0x25b8340c68312d321964010a0015f3⟩,
⟨1488,0x6eaf4d810107f03c41c80e004981e4076037,39,0x2f5c62605ed129e17404958cec126a17104618d3120224b744fe0de4280057cc65507ff0fe21f904d914fd2a08231869a953c2b42400068b87e000f058500e110a600684b4c8659004⟩,
⟨1540,0x6eac1fc0fc07503901c008604001e40d406901f00f0076037,17,0xbd7189831b45c3094f129625b04958cec126a22f069894fd2a0858504630d35⟩,
⟨2300,0x1babd3604001fc0fd07d03c41d00e005b824c0f2037,54,0x39206fe17c4203c2f68cd72a5a31dc4b3896c206a486c9b00cb61730491091e88ba242a171046f92211dce44b88a092b51bc83bdc7fb8ff8280057cc40887ff136453c0a8208c61a6a5598adc95bf2bae400068b87e000f058500e110a600684b4c8659004⟩,
⟨1488,0x1babd36099c1fc0f1070024c0f203b,31,0x181046188fc0ba04a6cae890001bc840b0a000caa214c1f8003c0034204a49a468b893e174421d04330d350fe21ffc0e112d31364432c8021614⟩,
⟨1540,0x3757a6c08003f81f80f104981e4076037,34,0xae012442a5632c465b1035129e25b05cc0cec126a22f06988ff71ff0429840894fd2a081f8003c0034118c2e8843a0d350fe21ffc0e112d31364432c8021614⟩,
⟨2300,0x37ae2090ac01e40d406903301800be05901e00e0064018,7,0x1a38618067216bc12845b68a70⟩,
⟨2300,0xdeb82000fe07a03c81d80e006a034818007c03c01c00c805c018,15,0x31606180902120223f0a5b94d829b61e786368b0012d825a4a781504⟩,
⟨2372,0x34d817807e83c41d00e105b828012607b03c81d80b0037,40,0x26d648f89580ffe27d25700aeb152a2798559cab295662ac8450446f87f8189031606790902214c00d040887ff0fc807084d9102525ae4ad49698d252196401064c0cd319ae40b8a000caa⟩,
⟨1408,0xdd5e9b033210007f03f41c20b704981e4076037,42,0x2c006fe0b88462846c91291dce15fc8a0900b2ad0553caeb15352a5454b0a9595291dee5000af695f3214c20443f206420fc001e001a081f174421d069a87f10ffe07084d91614256a4b4c8659004⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨1408,0xdd5e9b04ce0fe078824c0f203b,35,0x23f04a20b7d17303ff82c0060418564b5c2e80ba210e8207c3d70caa0a2242983ff87f10fc826c896990cb200853c014607e000f0585001a01c224d223184330d35⟩,
⟨1408,0x1b4fd36099c1fc093,26,0x1d00eaa053c0f783f4858005220ef814607e024d221984d910cb200857acaf695f3006801e00e116142060325c6551400⟩,
⟨1488,0x1a6c078838412603a,30,0x8d4123e1d105700aa791e6279854aca940f931fa23e4875503a007bc1fa481709b2280057acaf688110384428401a15f325ae4b4c8659004⟩,
⟨2300,0xd3603c41740a90530280126088,12,0x1c9639ac77b8ff71ff040b8a0010a600684b4c8659004⟩,
⟨2372,0x1babd3606641fc0fd07883a01c20a9053024c06e005,30,0x2e200ff224815fc8a0918a201655a0aa795d62a6a54b0a9595292bda429840887e40c8407084d910a1006857cc96b85d0256a4b4c8659004⟩,
⟨1540,0xdd5e9b01fc0f107082a412607903080dc04e006,38,0xa31018618601adc62c0b7d120424045c689440eb032a8af690a60fc853c085080342be61eb8463060425ae2e8843a05d01a6a1fc43ff81c225a626c886590042c281af400082d7⟩,
⟨1540,0x36fba6c07f03c41c20b604981e40c2037,35,0x2cd462f88ad120c1a8835186fe0c0806fc22f869610e822304630d17205c32a89fb140000f01ffc3f887e4038426c896990cb200851e8a7816141a6a40c040f85d0⟩,
⟨1540,0x1b7dd3603f81e20e105b024c0c2037,40,0x12962ef0679096919ec4a3449a90bb2b9a4fb0698952d2a5854a015410b92004341830205d025ae40b8a0010a600f01ffc3f881c225a626c8865900429fa5410b0a0d352060428401a15f3⟩,
⟨2372,0x3f01a807c839c1c20c105802a4132088,4,0x1d1e479485c92d8⟩,
⟨1540,0x1b4fd3603f8126037,52,0x1d101af45d1069610e8231868309442b9a553c9e6152c2a5654a07c98f921d540e8040f83e20ff81f9c1df060411c040b8afc15eb2bda01e040887ff0fe21f900e109b225a651e8b0a0d352060325c6551400181042849e285802196401001a15f3⟩,
⟨2519,0xd403a01ce0b805b82c015a0a9,2,0x8c5119d⟩,
⟨2123,0x69b04580f10740384126036,32,0x10a846a09f48fba07400f904eb91f710964f40ae095502ab83fe0811902e136457e0a0015eb2bda57cc853003410220708812886525ae4b4c8659004⟩,
⟨2595,0x1a6c0bc04001fc0f107403401900a004981e40cc06102c00d805201f,31,0x20184fd0cf62c3c2df461e8737136c2940aff90310b9040d0af98078102240944328c9819a624043f207ff03844b4c4d910cb200840b8a000caa⟩,
⟨1897,0x6f5f4d80fe07883a01c209303f81e40c2036,51,0x6a819b00010a6002542bf83a0206e3e483b486fe144625882f685c1184a30806120b8d1ffc3ff4a9c152c2a7c212c7fb8ff805ae57acaf690a600f020443ff8642038426c8a29945a29e0541085080342be6219496b92d3219640103c285d0⟩,
⟨2123,0xd3603d81e20e90548280126036,15,0x2150aae8ebc23ce0a787fc1023205c5000853003425a6432c8020865⟩,
⟨2595,0x3757a6c07b03c41d20e105e0298126036,38,0x90a8596247215fcae01007279a47dcaad9559202a21507fc1023205c42984089025108e2194a0012d725a617407e883a007c8212c85080341364432c80201c22bf057acaf695f3⟩,
⟨1408,0xda7e9b01fc093,53,0x685187a08bc8d386bd144658a837f084b18ec33d864c096919a624c85d58bad174432243b485d0077c34181460847204a219430210a1278a30202c00d35205c40d0af9803400f01ffc3f201c213644b4c865900428da5410b0a1030192e32a8a0001ee⟩,
⟨1540,0x369fa6c054024c0b6036,33,0x156422822130b1512741810219443310a600f020443ff87e42060325c655140006fc0f90af695f30a2200d096f03be0ff826c8afc01c20b004b4c8659004⟩,
⟨1897,0x369fa6c07482dc150093,42,0x15293cc2ab055908a092b51a62205c1489274204a40b8853007810221ffc3f8837e07c857b4af9851100684b781df07fc2bf01600969881f0c082e88b0a1030192e32a8a0007e9038426c88659004⟩,
⟨2123,0x34d810007f83a41c20be05e0280126061,23,0x4af861293e427cc3ff89e790272a54576cab395652acc55908a0902e2800429801a12d32196401040881c2⟩,
⟨494,0x1b4fd3603a4150093,73,0x15da25663b2c6790b98120c2df423f0d06045e485415401181a6200044988d25037a1474227853d10201710913112d10963f44b1513c5181049a43b4881f0c084b781bf03a0077c1fa41f207fc0dfc3bdcafc02d72bd657b4af98511214c00d003c08110ffe1fc43f2064203844b4c4d910cb200851b4a7801ee0b0032245d116142060325c6551400⟩,
⟨1540,0x36fba6c07883a41780a90520280126061,26,0x4e08cf2171a40eca940d0623cc47ac7fb9023205c5000af695f3214c00d03ff81c225a626c8865900429e058508180c89⟩,
⟨1540,0x6d3f4d810007482f0140093,37,0xfa2234e553c9e6152b2a503e4c7c903a007c40ef8302117523e2489894e884b278a30209349016205c26c896990cb200857acaf695f3006820440e10c97195450002c001ee⟩,
⟨1897,0x1b4fd36040412605b,21,0x7e710ea21981df0d06278a4b7897012da0ffe1fc40e112d31364432c8021030192e32a8a000580⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨494,0x1b4fd3603a4140093,30,0xa940f9223cc0e801df03de0fce16582bf9102256a181081709b225a6432c80215eb2bda57cc01a01c203dc1da45d116142060325c6551400⟩,
⟨1540,0xdebe9b0142093,10,0x43313c50fc0428486590042be600d003c01c2⟩,
⟨657,0x1b4fd36038016e093,34,0x7ff95932a504f30936929c256a4504aee95d12acc400081710a6006820440e1102524e84b782c012d32196401068b8291077c0a3030216142060325c6551400⟩,
⟨1897,0x21d07f83c41d40e805d02dc140093,4,0xb244f308171025⟩,
⟨657,0xda7e9b016e093,35,0x3f447bf123e22c048c03bb9181228256f4ab2154c0ed224f83c285d005224b781df12740518429801a12d32196401040881c20b0007b830216142060325c6551400⟩,
⟨2016,0x1b4fd3608701e2093,41,0x103b26fa45f090a921123e21ddc918123d247c30807ff15bd2a5040a87fb9023214c00d040881c218104b68969896d0b0007b830216142060325c65514000f0a24f82e813c524d20a448659004⟩,
⟨2123,0x8743e010007f83c81e20ea07403401600ad,5,0x13cc24224fa091e923e⟩,
⟨2595,0xda7e9b03e00f105e02b8148093,64,0x37a000422e80950d7a15fc8af90372a9e54d42e2152b2a523d4c1f490351a920e809af8c22184230807e8884b23e237907fb8ff8205c0b5caf595ed2be6429801a007810221f900e109b228a651e80f706042c2840c064b8caa2800219460412da0b004b4c49f05d0278a49a414890cb200854e8a8b87e0⟩,
⟨2630,0x6d3f4d81f007882f015e093,30,0x81a952a1840559891f1141246048987fb8ff8214c00d040881c203dc1810b0a1030192e32a8a000c0825b44f1493482910b004b4c8659004⟩,
⟨2123,0x369fa6c0f803c4178093,34,0x1d003e41fa245d44258a2323e2291881709b22bf057acaf695f3102207080f706042c2840c064b8caa28004b682c012d3127c17409e292690522432c80207e0⟩,
⟨2123,0x1b4fd3607c01e2093,31,0x308091f0ffe246025fc3bb92b51096429801a08110384302096d12d312da16000f706042c2840c064b8caa28001e142e813c524d20a448659004⟩,
⟨2595,0x1b4fd3603c415e093,36,0x20504ad495f91412460489840881c225b4160049f05d02b9e576c3f01569184a3ff8a9695c210961810b0a1030192e32a8a0010a625a600d09e28c0824d20a448659004⟩,
⟨2630,0x69b03ec1a80bc04d81f00f707403581700b605682000f205801f00e0064031,10,0x37f118a0d4446a45be869624ca33d84088865⟩,
⟨657,0xda7e9b01e2093,78,0x178032e0b4e3c7869892111db440989e613e827762918692851d0a6017102bf912d206e45048f88ee9144630946120b8d1ffc55a4aa895392a5a56f8ae1084b2bb6570c3f0081f127c17408158ef71fee40b8af695f3214c00d003c08110ffe1fc43f20642038426c8a29947a29e0219460412da25a634184b693c524d20a4486590040b0007b830216142060325c6551400⟩,
⟨494,0x6d3f4d8093,39,0x47c48cc91751d103a08aa793cc2a5654a07c98f921d540e8049f03e20ff81f9c1df029103dc1810b0a1030192e40b84d915f8280032a8af595ed2be6429801a12d32196401040881c2⟩,
⟨657,0x36fba6c0cc84a01e80e807382f015c0a80538280126024,42,0x5280e6504d80a7411787491a0c4e645cc07f8235235588d306bd20543790a0002d70fc84b4caff90312c165518a9415cd2a58311c9ec81ee20681bf81d003e41364432c80201c22bf057acaf695f3⟩,
⟨958,0x34d819907383441780b7053028013e093,21,0x1370228217002e0912920363fe0af990a600684b4c865900410220708a9d15582a5055a0a9605f2⟩,
⟨958,0x6df74d819907603a01ce0bc05702a014c0a5050024c118088,52,0x11861d248968d0622824abc8c10c23184230809e28c0810ca49a41df0d4a1ed639407320de42800429801a08110ffe4b4ca8b95282bac54a4a90152b2b9a55a0a960c4727b207b881a11880dfc0e801f209b2219640100e115f82bd657b4af99030⟩,
⟨1408,0x36fba6c13307e02f00f4074039c126049,15,0x4e6485c8d06136c4f1460409b221964010a000034188e4f640f71034⟩,
⟨657,0xdebe9b03320f0074039c15c0ad052828012603b,61,0xd0624fe04dc1d300012036072493488660b0008bc39e8a501d560a741df029120600e8065e83e40ff81bf88be0f4022ea1a488c415f828000b5caf595ed2be600d03ff87e4038426c8aff90312c16482496990cb200854acaac152e2a5054d4aeb15292b9a54b062393d903dc40d0a3694f0⟩,
⟨934,0x6f5f75624a0e002f01700b7058028010007903a01a00b603c01d80dc052024,7,0x49d08a0843e10ea10684d912d3⟩,
⟨790,0x6f5f757a6c0cc83c01c80bc05b82a014009303c81d007601d,49,0x22f062c1af45c493c51810215043303a60a6c2cd467b08ee120c19c03a496271ff0408c853003410221ffc3f887e425a6582c67395582a5055a0a96146d29e01a1437f0c4703dc40d01d003e41364432c80201c22bf057acaf695f3⟩,
⟨934,0x1bd7dbee9b03320f0074039c16e0ad050024c0e803b,39,0x17382e012e025b027f096f8d031a0c0c582bf8f9407400f904eb89b22bf05000af595ed2be6429801a08110384582c90492d321964010a9415352a52553ca958c4727b207b881a1030⟩,
⟨958,0x6eaf4d817c07c83d41d00e1049818407601d,15,0x252c2d389351a6a34c44b6941d0ffe1fc40e112d31364432c8020cf2⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨934,0xdebedf74d819907803a01ce0ae056828012603b,74,0x9820d4a225a3a7072e843e1d563f1c21103a00e921a141f206fe1ff442c08a08a5025b226d89bf0d06077c15fcb0f881f278a30204329269074c40c08150de42bf05000af595ed2be620443ff87f10fc807084d915ff2062582ca8b95282a6a5480abc952b2ad054b062393d903dc40d0a7814fd19e440f01488ff720464824a9490a600684b4c8659004⟩,
⟨657,0x6f5f4d819907803a01ce0ae056828012603b,23,0x3aa81d00e8207c41ff065e83a6052240d04d915f82bd657b4af990a600684b4c865900410220708aa7952b⟩,
⟨934,0x1a6c0cc83d41e20e807382b4152093,27,0x48549bf124421764b5c9e29269235046a44eb918a205440b8a0010a600684b4c865900410220708a94952d2a9e5700a9593d9⟩,
⟨1408,0x6641fa0f1074039c1740b00568270126091,23,0x4ed094d90f1278a4fa07e89244247a3ef490a92dd205440b096990cb2008573ca94159a2bac54a4ae0152b⟩,
⟨934,0x34d819907a83c41d00e705d02b4140093,34,0x9f48fba21764f149348d0325b8345c9bf05801f280e801f203a6205440b84d912d321964010afc14002bd657b4af9803410220708a9695352a525700a9593d9⟩,
⟨2016,0x1a6c0cc83e41e80f107603a01ce093,18,0x9f4924425244b708171400214c00d096990cb200820440e115282b8054acae6952c⟩,
⟨2123,0x69b03e017808003c41d80e8050024c122065,23,0x340c475926914a02f889e28fc81fa248f46f215f310221ffc3f201c213644b4c86590042bfe40c4b0581ee⟩,
⟨2413,0x37afa6c0cc83a01ce0ba057028012603b,70,0x59a88760ce01d2428a0d020a6017382e2126920222f889e2884c25ae4b784fe084b0b000e802bd0f1407c81bf88be0f4022ea1a4881e03a6052253c0a2d0de41fee408cafc15eb2bda57cc853003410221ffc3f88642038426c8b058cd119ce3264655102e241247c496990cb200854e8acf95282a6a54a4ae0152b188e4f640f71034⟩,
⟨2124,0x1bd6d3608742020f1050024c0fa07903a01a007601d,28,0x29d8161448305c4118c404469a084c25ae4b784fe15f30ffe1f900e109b225a6432c8020cd119ce07b864c8caa206840b8a9d159f⟩,
⟨934,0x6f5b4d819907883a01ce0ba056828012603b,59,0x19fc5280ab429da3f207e6084b247a21303a48c581a60343c2c003a00fc015e878a03e40dfc45f07a011750d2440f01d30ff7204626c8afc15eb2bda57cc8530034102207086688ce7193232a881715ff2062582c90492d321964010a9415352a525700a958c4727b207b881a1614⟩,
⟨2016,0x34819760d403a01700ad04c81c4082031,7,0x3aa81d00e8222ea0f883fe0811⟩,
⟨657,0x1a6c0cc83c01d00ba057028012603b,47,0x1c8068306fe27c2462840f903c1ab2219476d102518cc4f30148947a2c2840c065e8de41dee3fdc811902e2068500003c081103dc4824a9495462a501f80aa7952b23e2070885312d3006857acaf695f32bf026c88659004⟩,
⟨2016,0xd3606641e20e807302b815a093,32,0x1fa20e8091e83e425ae46289e28d5924d2484481293cc1bc840b84d915f8280057acaf695f3214c00d096990cb200820440e115462a50553cae0152b⟩,
⟨657,0xd3606641d00ba057028012603b,5,0x3a612da1f8014891f1⟩,
⟨657,0x69b03320e805d02b8140093,21,0xeaa07403a088ba83de0fd20a44aa7952b136457acaf695f3214c00d096990cb200820440e111f1⟩,
⟨934,0x1a6c0cc028012603a,12,0x7403e481ef07e91364432c80215eb2bda57cc01a01c2⟩,
⟨2016,0x9283e01a807883a01ce0d905c02c015a0a9,9,0x120f184030989e28c0824d246a04eb918a⟩,
⟨2123,0x369c1a607302b814e093,5,0x10251ab24f546f21034⟩,
⟨2124,0x69b04521a807403641900ae05682a4126070,30,0x54194f0191a585085c9030278a32f443292690fc0275c42595c02a9240d0a000caa0ffe26c80f70b982314429801a12d32196401040881c2⟩,
⟨2413,0x36fba6c0d403a01ce0d905682a4126049,25,0x10b91a0c4f144749269188e275c9ec90342800429801a08110ffe1f900e109b225a6432c80201ee173053c0b0a1030⟩,
⟨2413,0x69b03500f507803a01b20ad054824c0e0049,23,0x323447b13e118cc4f544b694f02c2840c065e9034280032a83ff87e4038426c896990cb200807b85cc0cf2⟩,
⟨2123,0xd3607603300f507883a01cc0ae056829c140093,23,0x48f461012d7181056f47ff92692a8c4f84908902510964f5481a0811038407b87ff10a625a6432c8020034⟩,
⟨2016,0xd3606a01d00ba05702a4140093,81,0xaea1620351c99f912d25c6346c7950d251e3c4ed090a937f206e450497490b9184830946100c262b0655b0ac4157c2a3854589e28c082b7c56fcade95c224d21f808d411a613ae4f64425896d207c5748acb15672a6e5760426118a205437908160ff720465798408920914a03adc7340ffe214c4b4caff90312c1607b88ba91f107c40e807c90291006857acaf695f3038426c88659004⟩,
⟨2123,0x69b04502210f807603300f807883a01c80ad0520280126090,23,0x4d38795123d1e3c402c90a92d726fe3ffc815081103845448a9a903c1fee408c90490a600684b4c8659004⟩,
⟨2124,0x34d819807c83c4140093,11,0x49a49e28d0325b8400868b92d321964010af98034⟩,
⟨2123,0x1a6c11408843e01d80cc03c41d00ad0520280126090,18,0x6100c08247a49a4908902525ae212c7ff884c102207087ff10a625a6432c8020034⟩,
⟨2124,0x1b4ed9085e010007903a0160092038,2,0x47d8a82⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨2016,0x69b01d00ba05702a4140093,53,0x12691a064f149d210021a0c2130a781614206032f44258cf22b7e565c81e154e2a9e5540aa687e007c40e807c911751fee408c81a14002bd657b4af987ff0fc807084d9120923e22e605280eb71cd03ff814890a625a6432c80200342bfe40c4b0581ee⟩,
⟨2123,0x34d819807c82f0140093,20,0x274a1fe06819269278a400868b89b2280057cc0e1160b03dc2e607ff10a625a6432c8020034⟩,
⟨2124,0xd3603e01e00c804981c00b0029,21,0x865204a2a0c3a00c8d29e058508180cbd205c40d0a000caa0ffe070896989b22196401067381ee⟩,
⟨309,0x1a6c06402d812607902c00ec052008,36,0x10d0096809a815300020724117868518821c80a4b146a28e853b4a750a83103e3020432926905ae01e03ff87e4038426c896990cb20081cf481a0a502bfe40c4b0581ee⟩,
⟨2413,0x2fc16e0a4051810007f03b01c00d0066032816009203e0170028010006,8,0x12ce28d40c7079e04b4096c0a98001⟩,
⟨2595,0x69b01900bc050024c0f207002c00ec052008,55,0x259c3cf0b4414a82838604026104b421980e701c912da08bca4b146a29ae5234a7f0d3429da53a8a78068511d231dc9400cf6188e4f543fc1025026a500016b80780ffe1f900e109b225a6432c8020cd119ce3264655102e0f5c1cf481a0a502bfe40c4b0581ee⟩,
⟨2630,0x34d80d9050024c0f0036,9,0xc261a064f14604086510cc432c80215f3⟩,
⟨1472,0x34d80f807883641900b7050024c0f003b,23,0x1700ac985ce262e4b5c96e92de13f8311c6819025205440ac4d912d321964010af981c22c1607b86879034⟩,
⟨2914,0x1babd6304001e20e806e03501a00c805802b412206803281840b003801b80a4014008,18,0x7990aa5156848f4529067d0270054c00081c9045e1a1462e8a502bfe51b4a4c9614⟩,
⟨657,0x34d80e805d02b8140093,68,0x225a34d42e208c2037a000434b0fc2043004c835192111882311c5b10c24184030989e28c0824d2170040f8a4628f451b4b0a0d0f1446213042583a00e7a0f903fe06fe0fc00e985280eb7053a2e607340ffe052240a881a15f805ae57acaf695f3214c00d003c08110fc807084d915ff2062582c0f7120923e24b4c8659004⟩,
⟨1472,0x1babd3604001e20e906402f016c0a0049819006e029,38,0x8968d350b8823080de80010d2c3fec10c01320d46409c6208c47206857cc853003400f01f90969875804d62940aff90312c1607b816b881f0e2207084d910cb200851b4a3d1614⟩,
⟨1809,0x1a6c07483841b20c80568280126029,60,0x1e642a9455a123914a419f409c01530002072411793d50d0a31742e00c2418105264a3692692c283f446818d0f191a238c85c902a205c40d0a000caa006820443f20ce719120e801e815eb2bda57cc5230a230e301c440e109b204d62940aff90312c1607b816b8b9824124b4c8659004⟩,
⟨2016,0x69b01d20bc05b8280126058,13,0x13e627aa1fe0812903413644b4c865900428000708b0581ee⟩,
⟨2124,0xd3603e01e00c804981c00b0037,16,0x29e058505419030191a32f481a140019541ffc0e112d31364432c80201ee⟩,
⟨1809,0x69b01d20d906402b4140093,31,0x469c9ea8fa21f26553ca958f9207400f8842611ec0dfc1c4481a09b22bd657b4af981c203dc219485c93c524d21f805cc120925a6432c8020034⟩,
⟨1809,0x34d80e906c82b4140093,11,0x42c038893c524d21f805cc003424124b4c8659004⟩,
⟨2630,0x34d80e90720324126058,17,0xc8d2c4e1ff099891d0266c26c886590042bf0500065501c219ce4f540f71034⟩,
⟨2914,0xd3603e01d20ad050024c0e0058,52,0x242a1658920857f1fa23e5068783a0026a09ac1f206fe25ae47b02e8084c136457e016b95eb2bda57cc40881c22a6a5700a9593e427aa40d043293c524d21f805280a46204e54a481a87111fee3fe0853003424124b4c86590042bfe40c4b0581ee⟩,
⟨2016,0x69b01d20ad050024c0e0058,38,0x2bf85961f2840c01d00cbd0fd20f9015413ec23da2d888171034136457e0a0015eb2bda57cc0e101ee2a5054d4a9490350e22429801a0ff71ff04f1493487e024124b4c8659004⟩,
⟨2914,0x1a40cbb06a015a0a604c81c4082031,4,0x7403e881f107fc⟩,
⟨3001,0x34d823007b03a41780a9050024c0e0059,22,0x6040a6d24d22940646080f23ae40d096990cb20085000af98caa0384334c673902e2bfe40c4b0581ee⟩,
⟨3164,0x69b01d20c80568280126079,58,0x879120d242a2fdc9208fd125ae2f888d70a6d1a2e40a86f2102c10225668ad715c02b4e54a89f20f9407400f905dc87e016c4469caa7952b27cc4f5481390342a5a48244d901c22bf057acaf695f32a6a54a481a8711214c4b4c865900400683fdc7fc0a502bfe40c4b0581ee⟩,
⟨677,0x1a6c13386d81d20e7050024c0f003b,6,0x68082a524d22198af991a7⟩,
⟨3289,0x99836c0f605c02dc14c093,4,0x10a823807fc1023⟩,
⟨3309,0x6eab4d821d074824c0f0070,7,0x4fb065e8d0f206040b881a1400⟩,
⟨677,0x34d80e906402b4140093,67,0x40e480c8045e1044a36961419da207c4328cd9166a298852f8c08054a31701358a5005ae01e03f206422bfe40c4b058c892ab054a03f486850dfc311c2bf8f9407400f905dc87e016c4469caa7952b27cc4f5481381ee206854b490489b2038457e0af595352a5240d438890a625a6432c80200341fee3fe0af695f3⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨657,0x1a6c05d02b8140093,64,0x65c39501780fc717124f149348536062c2e88a29961418b040c06468cbd1d564cc499b02a50afe3e501d007e907c82ee43f00b62234e4f9862393d52a9e548081395352a5a54aca9490350e220a4490491f11fee3fe081a15f8280032a8af595ed2be6429801a08110fe219080e112d31364432c80201ee⟩,
⟨657,0xd3602b8140093,51,0x46987330e8823a042c052809b629e058508180c8d197a25102e813c5181049a462393d5053c5734abc954f1f263aa8a96152b07400e981ef07e90fce24f8148903413644b4c8659004280032a8af595ed2be600d040881c22bfe40c4b0581ee⟩,
⟨657,0x69b015c093,53,0x11b4242a4fa4adf901820d65538aa68edb13ae46748f60d1727aa32f46661025206049a449f11752c284f141f283de07c40fa430209f2214227c44f9837e05223bdc7fc1023206826c8afc14002bda57cc28890a600684b4c86590041022070867381ee⟩,
⟨677,0xd3606a4142093,69,0x14ec11d651585280336246817b46a403711a6856fc7ac901f2a2e5538aa6140000f020443ff87e40c84334464c8caa205c57fc81889f31f4227c85f10de42c1614c02e2109b07bc15fc84b92d31998339c8cc03e9188e48b49ea902524d24f1485081ee052232f481816140c080f881bf15ed2be6144401a01c21364432c8021034⟩,
⟨677,0xd3603a0142093,57,0x1454066253a80d501bd11d6000452803a31d6c0a7474402a5188e466066610250a6049a443316140b8815fc4138be2278a0f781f486042136425c850837e1bc840d016b95ed2be6144401a007810221ffc3f887e40c84070896989b22196401067395ff2062582c0f70291⟩,
⟨790,0x6f5b4d80bc05b82801260790308124022008,48,0xf3c259c0e80b441a680004507128019ec535ca7f004a04c2097440314ea07e426dc53688eb280057cc16b80780ffe1f900e109b225a6432c802160b19a2339c64c8caa205c1ee41488d170518311c63b93d5204a2a080f71034⟩,
⟨790,0x1bd6d3606a01d00b70548298126079,62,0x95811fb26d64d3c922123e1ffc4a6cae015d62b6454a8ae795672aca5598ab21141202c4b5c5f10c08062c29401d0118123103ad8755029d22be23f06f2102c280057acaf695f3214c00d040881c22bfe40c4b05922523ee480096990cb200848b465e90302c280a30152829127aa40940f71034⟩,
⟨1488,0x37ada6c074032016e0a8053024c0f2060,65,0x58529d834c02e20a83256a15fc69a0f651730450480387691ebc3b2cab495be2b7a570891f0fd125ae21985f10c081bc83bdca0010a6006820443ff960b19a2339c64c8caa205c489468b91f724004b4c9168cbd2060585014602a505224f5481281ee20681fa41d003e41364432c80201c22bf057acaf695f3⟩,
⟨1488,0x1bd6d3603a01900b70540298126079,57,0x705e003f841305471296169c33f857f1a60440895a942929f0513851194ed29d629b447585d004d6294016b95ed2be61ffc3f887e40c844b4c6688ce7193232a881715ff2062582c14602a518b00f90afc07e90e0007084d910cb20081a143a486fe188e40940f71034⟩,
⟨1488,0xdeb69b01d00b70540298126079,41,0x101825ba27ec91f15c022de54aca948e6b1d563f202e803a007c83fdc7fc09b22bf057acaf695f3214c00d096990cb200820440e112001a2e48b465e90302c280a30152829127aa40940f71034⟩,
⟨790,0x6f5b4d80e805b8298126079,40,0x23f64ad49a79244228248f896b8fff2b7e559cacb952c2b645538aa795502a9a0c582e8122d197a40c0b0a10a6006820440e10d1705180a948fb920005224b4c865900427aa40940f71034⟩,
⟨1488,0xd3606a42f00b70530280126079,28,0x12042e6067b0ffe20d654b0aac15502a983fe081190a600681ffc3f201c2136447dc900029125a6432c8020c58188e40940f71034⟩,
⟨1809,0xd3605e016e0a6050024c0f2029,29,0x15582a5041ac81a8cf61730241839707491fee3fe081190a600681ffc3f201c2136447dc900029125a6432c8020c58188e40940f71034⟩,
⟨790,0x34d80e805b8298126079,41,0x152d101e40d467b0b98120c23a45410a5023023ad88b0029e0dfc1c442e814f0062c316062390251fee3fe081a15f3214c00d040887ff0fc807084d912d321964010aff90312c1607b814882a5⟩,
⟨1488,0x6a01d00c905802a414c099,2,0x75b0e88⟩,
⟨1897,0xd3608a423c0e8053024c0f2059,43,0x14f419b05c41eca0dc472e8fc71d560e803f483e40ba0294059a8b8b14da2db85aa15f82bd657b4af9803400f0204432101c225a626c8aff90312c1607b814882a518104f14934831621964010a90154f⟩,
⟨1897,0x6f5f4d82290740298126079,20,0xdfc17403938a830ed2553c81a003410221ffc0e112d31364432c80201ee10ca0c58a2d14f0⟩,
⟨1897,0x37afa6c0740298126079,23,0x2a0c7fe8b8d2a561da4a7815ed2be6429801a07ff03844b4c4d901ee054a219460413c524d20c588659004⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨2016,0x37ada6c0e004001520a5050024c0f20560248114076037,35,0x173c4630b350b8834d05071124244c311c8a09177230257cc853003400f020443ff87f103844b4c4d910cb2008582c6688ce703dc32646551034205c4800148881f⟩,
⟨2300,0x69b04500e80640298126079,87,0x18b45a20d340b3e28282bc922924602ad0795923e1dd856fca8915512a9c5534aa6115f0fc021a0130825d197a0fc81f103a01d541bf809a829d184030981d30e681ffc559ca958ef71fee5000af595ed2be6429801a08110fc819086688ce7193232a88171200244a0a4415293c5206058503b48a82206851d0a75149629da5320a770a8314da2940aff90312c16302093481ee10ca0c583ff81c225a626c88659004⟩,
⟨2595,0x69b03300e80640298126079,47,0x48f89168cbd27aa0f888bb83a022be3aa837f0135053a308061303a61cd03ff881a09b22bd657b4af990a600684b4c40881c205220a949e290302c281da45368a502bfe40c4b0581ee181049a418b10cb2008553cae008fc⟩,
⟨2016,0x69b01d00c80548298126079,54,0x43407e004c2097447183f207bc0f881d0029d22be3aa8744102e280057acaf695f3214c00d040887e419ce0a949e28769150440d0a3a14ea292c53b45418a6d14a057fc818960b181049a40f70865062c1ffc0e112d31364432c802154f11f855a0a960a23⟩,
⟨2016,0x34d80e80640298126079,19,0x9ac09a87e90dfc1f805368a5013640b5c0e115ff2062582c0f70c0824d20c588659004⟩,
⟨790,0x1a6c0740298126079,50,0x97f92f3247a3a607750eab1f904b5c1d00cbd07c81ff02e815c02af2553cab5952d2a5654a4a9410b01ffa1f8081816140ed24f14934831620543bdc8171034136457e0a0015eb2bda57cc853003425a6432c80208110384489414882a5⟩,
⟨1897,0x34d80c9054029c140093,38,0x803114124d244089e28f3c1f8e394072d8e5d2ad05480a89152c2a5654a47358eab07400f907fb8ff8136457e0af595ed2be6429801a12d32196401040881c2240046847b98291⟩,
⟨1897,0x1a6c074032414e093,12,0x27aa45dc8cc8ffa0ed240d001a0811038407b814882a5⟩,
⟨2016,0x34d80a9053824c0f2049,32,0xd2c51d040f94ea07bc29c41d008c11f26302063313d510ca49a48cc9198206857acaf695f3006801e03ff87e4038426c896990cb200807b814886bd⟩,
⟨309,0x69b01900b604981e4076029,13,0xa6d181004d493490cb200809ac52815ff2062582c0f702d7⟩,
⟨790,0xd3603a0126079,20,0x27aa468081281350fd21bf83f00a500ed20c5881a09b2219640100e115ff2062582c0f70291⟩,
⟨2016,0x34d80e807202a014e093,42,0xa9690bb200432f468790302c2851b49e2822f24d21a148d491a0188e4f54817140000681f909698291054a0c5835e87fc1364432c80215f8038409ac16b873d0dfc40d052807692bfe40c4b0581ee⟩,
⟨2016,0x1a6c07402a014e093,35,0x48f86100c26191a3ff880095bd2a584f1460415462a9449a46ac102527b21f803fe0de4206826c8afc14001954429801a12d32196401040881c2054a0c588d10291⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<89 then (if page<44 then (if page<22 then (if page<11 then (if page<5 then (if page<2 then (if page<1 then 0x7c00f401e003b007400e401c0037006c00d40198032006200c0017802e005a00b01d182b4005600a80148028004e00980128024004600880108020003e007800e801c0036006800c8018002e005800a8014002600480088010001e0038006800c001600280048008000e00180028004000600080008000 else 0xfe01f803e807c00f601e803c807700ec01d403a007300e401c4038006f00dc01b4036006b00d401a4034006700cc0194032006300c40184030005f00bc017402e005b00b4016402c005700ac015402a005300a40144028004f009c0134026004b009401240240047008c0114022004300840104020003f) else (if page<3 then 0x17e02f805e80bc017602e805c80b8016e02d805a80b4016602c805880b0015e02b805680ac015602a805480a8014e029805280a40146028805080a0013e027804e809c0136026804c8098012e025804a8094012602480488090011e0238046808c011602280448088010e02180428084010602080408080 else (if page<4 then 0x1fe03f807e80fc01f603e807c80f801ee03d807a80f401e603c807880f001de03b807680ec01d603a807480e801ce039807280e401c6038807080e001be037806e80dc01b6036806c80d801ae035806a80d401a6034806880d0019e033806680cc0196032806480c8018e031806280c40186030806080c0 else 0x28004fc09f013d027804ec09d0139027004dc09b0134026604c80988130025e04b8096812c025604a80948128024e04980928124024604880908120023e047808e811c0236046808c8118022e045808a8114022604480888110021e0438086810c021604280848108020e04180828104020604080808100))) else (if page<8 then (if page<6 then 0x2fe05f80be817c02f605e80bc817802ee05d80ba817412da05cc0b9017102e005bc0b7016d02d805ac0b5016902d0059c0b3016502c8058c0b1016102c0057c0af015d02b8056c0ad015902b0055c0ab015502a8054c0a9015102a0053c0a7014d0298052c0a501490290051c0a301450288050c0a10141 else (if page<7 then 0x37e06f80de81bc037606e80dc81b8036e06d80da81b4036606c80d881b0035e06b80d681ac035606a80d481a8034e06980d281a4034606880d081a0033e06780ce819c033606680cc8198032e06580ca8194032606480c88190031e06380c6818c031606280c48188030e06180c28184030606080c08180 else 0x3fe07f80fe81fc03f607e80fc81f803ee07d80fa81f403e607c80f881f003de08440f681ec03d607a80f481e803ce07980f281e403c607880f081e003be07780ee81dc03b607680ec81d803ae07580ea82b103a8074c0e901d103a0073c0e701cd0398072c0e501c90390071c0e301c50388070c0e081c0)) else (if page<9 then 0x4840904120023f047c08f411e023b047408e411c0237046c08d411a0233046408c4118022f045c08b4116022b045408a41140227044c0894112022304440884110021f043c087410e021a0432086010b8216042a084c1090210041e0838106820c041608281048208040e08181028204040608081008200 else (if page<10 then 0x5020a0013f827e04fa09f013d827a04f209e013b827604ea09d0139827204e209c0137826e04da09b0135826a04d209a0133826604ca0990131826204c2098012f825e04ba097012d825a04b2096012b82560752095412a025304a40944128024f049c0934126024b049409241240247048c09141220243 else 0x5900b1c16302c505880b0c16102c105800afc15f02bd05780aec15d02b905700adc15b02b505660ac815802af055c0ab015582aa05520a9c15302a405460a8815082a0053e0a7425c029c05360a6814c8298052e0a5814a829405260a48148028f051c0a34145828a05120a201438286050a0a101418282)))) else (if page<16 then (if page<13 then (if page<12 then 0x6100c1c183030506080c0c181030106000bfc17f02fd05f80bec17d02f905f00bdc17b02f505e80bcc17902f105e00bbc17702ed05d80bac17502e905d00b9c17302e505c80b8c17102e105c00b7c16f02dd05b80b6c16d02d905b00b5c16b02d505a80b4c16902d105a00b3c16702cd05980b2c16502c9 else 0x6920d201a38346068a0d101a1834206820d0019f833e067a0cf019d833a06720ce019b8336066a0cd0199833206620cc0197832e065a0cb0195832a06520ca01938326064a0c90191832206420c8018f831e063a0c7018d831a06320c6018b831506280c4c189031106200c3c187030d06180c2c1850309) else (if page<14 then 0x7120e201c38386070a0e101c1838207020e001bf837e06fa0df01bd837a06f20de01bb837606ea0dd01b9837206e20dc01b7836e06da0db01b5836a06d20da01b3836606ca0d901b1836206c20d801af835e06ba0d701ad835a06b20d601ab835606aa0d501a9835206a20d401a7834e069a0d301a5834a else (if page<15 then 0x7980f2c1e503c907900f1c1e303c507880f0c1e103c107800efc1de83bc07740ee41dc03b7076c0ed41da03b307640ec41d8161a075e0eb81d683ac07560ea81d403a7074a0e901d103a107400e7c1cf039d07380e6c1cd039907300e5c1cb039507280e4c1c9039107200e3c1c7038d2c400e301c5838a else 0x81a1030205840a081210202038406080a1010201040108000ffc1ff03fd07f80fec1fd03f907f00fdc1fb03f507e80fcc1f903f107e00fbc1f703ed07d80fac1f503e907d00f9c1f303e507c80f8c1f103e107c00f7c1ef03dd07b80f6c1ed03d907b00f5c1eb03d507a80f4c1e903d107a00f3c1e703cd))) else (if page<19 then (if page<17 then 0x89a1130225844a089211202238446088a111022184420882110021f843e087a10f021d843a087210e021b8436086a10d02198432086210c0217842e085a10b0215842a085210a02138426084a109021184220842108020f841e083a107020d841a0832106020b8416082a1050209841208221040207840e else (if page<18 then 0x91a1230245848a091212202438486090a121024184820902120023f847e08fa11f023d847a08f211e023b847608ea11d0239847208e211c0237846e08da11b0235846a08d211a0233846608ca1190231846208c2118022f845e08ba117022d845a08b2116022b845608aa1150229845208a21140227844e else 0x99c133426604cb0994132426404c7098c131426204c30984130025f84be097a12f025d84ba0972086c25b84b6096a12d025984b2096212c025784ae095a12b025584aa095212a025384a6094a129025184a20942128024f849e093a127024d849a0932126024b8496092a1250249849209221240247848e)) else (if page<20 then 0xa1e1438286850c0a16142828485080a0e141828285040a061408280850009fe13f827e84fc09f613e427c04f709ec13d427a04f309e413c427804ef09dc13b427604eb09d413a427404e709cc139427204e309c4138427004df09bc137426e04db09b4136426c04d709ac135426a04d309a4134426804cf else (if page<21 then 0xa9e15382a6854c0a9615282a485480a8e15182a285440a8615082a085400a7e14f829e853c0a7614e829c85380a6e14d829a85340a6614c829885300a5e14b8296852c0a5614a829485280a4e149829285240a46148829085200a3e147828e851c0a36146828c85180a2e145828a85140a2614482888510 else 0xb2216402c7858e0b1a16302c505890b10161c2c305850b08160c2c105810afe15f82be857c0af615e82bc85780aee15d82ba85740ae615c82b885700ade15b82b6856c0ad615a82b485680ace15982b285640ac615882b085600abe15782ae855c0ab615682ac85580aae15582aa85540aa615482a88550))))) else (if page<33 then (if page<27 then (if page<24 then (if page<23 then 0xba617482e885cf0b9c17342e605cb0b9417242e405c70b8c17142e205c30b8417042df85be0b7a16f02dd85ba0b7216e02db85b60b6a16d02d985b20b6216c02d785ae0b5a16b02d585aa0b5216a02d385a60b4a16902d185a20b4216802cf859e0b3a16702cd83be0b3416642cc05970b2c16542ca0593 else 0xc28184c42486120c221840307860e0c1a1830305860a0c12182030386060c0a180c30106010c0017fc2ff05fd0bf617e82fc85f80bee100c2fb05f50be817cc2f905f10be017bc2f705ed0bd817ac2f485e80bce17982f285e40bc617882f085e00bbe17782ee85dc0bb617682ec85d80bae17582ea85d4) else (if page<25 then 0xca8194c32906510ca0193c327064d0c98192c32506490c90191c32306450c88190c32106410c8018fc31f063d0c7818ec31d06390c7018dc31b06350c6818cc31906310c6018bc317062d0c5818ac31506290c50189c31306240c46188831086200bd4187c30f061d0c38186c30d06190c30185c30b0615 else (if page<26 then 0xd281a4c34906910d201a3c347068d0d181a2c34506890d101a1c34306850d081a0c34106810d0019fc33f067d0cf819ec33d06790cf019dc33b06750ce819cc33906710ce019bc337066d0cd819ac33506690cd0199c33306650cc8198c33106610cc0197c32f065d0cb8196c32d06590cb0195c32b0655 else 0xda81b4c36906d10da01b3c36706cd0d981b2c36506c90d901b1c36306c50d881b0c36106c10d801afc35f06bd0d781aec35d06b90d701adc35b06b50d681acc35906b10d601abc35706ad0d581aac35506a90d501a9c35306a50d481a8c35106a10d401a7c34f069d0d381a6c34d06990d301a5c34b0695))) else (if page<30 then (if page<28 then 0xe2a1c5038987120e201c3c387070d0e181c2c38507090e101c1c38307050e081c0c38107010e001bfc37f06fd0df81bec37d06f90df01bdc37b06f50de81bcc37906f10de01bbc37706ed0dd81bac37506e90dd01b9c37306e50dc81b8c37106e10dc01b7c36f06dd0db81b6c36d06d90db01b5c36b06d5 else (if page<29 then 0xea61d483a887500e9e1d383a6874c0e961d283a487480e8e1d183a287440e861d083a087400e7e1cf839e873c0e761ce839c87380e6e1cd839a87340e661cc839887300e5e1cb809a872d0e581cac39507290e50170039387260e4a1c9039187220e421c8038f871e0e3a1c7038d871a0e321c6038b8716 else 0xf261e483c887900f1e1e383c6878c0f161e283c487880f0e1e183c287840f061e083c087800efe1df83be877c0ef61de83bc87780eee1dd83ba87740ee61dc83b887700ede1db83b6876c0ed61da83b407670ecc1d943b207630ec41d843b0075f0ebc1d743ae075b0eb41d643ac07110eae1d583aa8754)) else (if page<31 then 0xfa61f483e887d00f9e1f383e687cc0f961f283e487c80f8e1f183e287c40f861f083e087c00f7e1ef83de87bc0f761ee83dc87b80f6e1ed83da87b40f661ec83d887b00f5e1eb83d687ac0f561ea83d487a80f4e1e983d287a40f461e883d087a00f3e1e783ce879c0f361e683cc87980f2e1e583ca8794 else (if page<32 then 0x10242044408080f101c2034406080b101420244040807100c201440208031004200440007ff0ffc1ff43fe07fb16c41fe83fc87f80fee1fd83fa87f40fe61fc83f887f00fde1fb83f687ec0fd61fa83f487e80fce1f983f287e40fc61f883f081c20fbe1f783ee87dc0fb61f683ec87d80fae1f583ea87d4 else 0x10aa2150429885210a22140427884e109a21284240847108c2114422084310842104420083f107c20f441e083b107420e441c0837106c20d441a0833106420c4418082f105c20b4416082b105420a44140827104c2094412082310442084410081f103c207440e081b1034206440c0817102c205440a0813)))) else (if page<38 then (if page<35 then (if page<34 then 0x112a2250449889211222240447888e111a2230445888a111222204438886110a221044188821102220043f887e10fa21f043d887a10f221e043b887610ea21d0439887210e221c0437886e10da21b0435886a10d221a0433886610ca2190431886210c2218042f885e10ba217042d885a10b2216042b8856 else 0x11a6234846888d0119e233846688cc1196232846488c8118e2318462858b1188230c46108c1118022fc45f08bd117822ec45d08b9117022dc42608b6116a22d045988b2116222c045788ae115a22b045588aa115222a045388a6114a229045188a21142228044f889e113a227044d889a1132226044b8896) else (if page<36 then 0x1228244c48909111220243c487090d1218242c48509091210241c48309051208240c4810901120023fc47f08fd11f623e847c88f811ee23d847a88f411e623c847888f011de23b847688ec11d623a847488e811ce58a847308e511c8238847088e011be237846e88dc11b6236846c88d811ae235846a88d4 else (if page<37 then 0x12a8254c4a9095112a0253c4a7094d1298252c4a509491290251c4a30945128625084a08940127e24f849e893c127624e849c8938126e24d849a8934126624c84988930125e24b8496892c125624a84948928124e249849289241246248849083a61240247c48f091d1238246c48d09191230245c48b0915 else 0x132a26504c98992132226404c7898e131a26304c5898a131226204c38986130a26104c1898200f026044c0097e12fa25f04bd897a12f225e04bb897612ea25d04b9897212e225c04b7896e12d825ac4b5096912d0259c4b3096512c8258c4b1096112c0257c4af095d12b8256c4ad095912b0255c4ab0955))) else (if page<41 then (if page<39 then 0x13aa27504e989d213a227404e789ce139a27304e589ca139227204e389c6138a27104e189c2138227004df89be137a26f04dd89ba137226e04db89b6136a26d04d989b2136226c04d789ae135a26b04d589aa135226a04d389a6134a26904d189a2134226804cf899e133a26704cd899a133226604cb8996 else (if page<40 then 0x142c285450a0a13142428445080a0f141c28345060a0b141428245040a07140c28145020a031404280450009ff13fc27f44fe09fb13f427e44fc09f713ec27d44fa09f313e427c44f809ef13dc27b44f609eb13d427a44f409e713cc27944f209e313c427844f009df13bc27744ee09db13b427644ec09d6 else 0x14b0295c52b0a5514a8294c5290a5114a0293c5270a4d1498292c5250a491490291c5228a44148629085208a40147e28f851e8a3c147628e851c8a38146e28d851a8a34146628c85188a30145e28b85168a2c145628a85148a28144e28985128a24144428845100a1f143c287450e0a1b1434286450c0a17)) else (if page<42 then 0x15322a6054b8a96152a2a505498a9215222a405478a8e151a2a305458a8a15122a205438a86150a2a105410a81150029fc53f0a7d14f829ec53d0a7914f029dc53b0a7514e829cc5390a7114e029bc5370a6d14d829ac5350a6914d0299c5330a6514c8298c5310a6114c0297c52f0a5d14b8296c52d0a59 else (if page<43 then 0x15b22b6056b8ad615aa2b505698ad215a22b405678ace159a2b305658aca15922b205638ac6158a2b105618ac215822b0055f8abe157a2af055d8aba15722ae055b8ab6156a2ad05598ab215622ac05578aae155a2ab05558aaa15522aa05538aa6154a2a905518aa215422a8054f8a9e153a2a7054d8a9a else 0x16322c6058b8b16162a2c505898b1216222c405878b0e161a2c305858b0a16122c205838b06160a2c105818b0216022c0057f8afe15fa2bf057d8afa15f22be057b8af615ea2bd05798af215e22bc05778aee15da2bb05758aea15d22ba05738ae615ca2b905718ae215c22b8056f8ade15ba2b7056d8ada)))))) else (if page<66 then (if page<55 then (if page<49 then (if page<46 then (if page<45 then 0x16b42d645ac0b5716ac2d545aa0b5316a42d445a80b4f169c2d345a60b4b16942d245a40b47168c2d145a18b4216822d0059f8b3e167a2cf059d8b3a16722ce059b8b36166a2cd05998b3216622cc05978b2e165a2cb05958b2a16522ca05938b26164a2c905918b2216422c8058f8b1e163a2c7058d8b1a else 0x17322e605cb8b96172a2ee45ca0b9317242e445c80b8f171c2e345c60b8b17142e245c40b87170c2e145c20b83170429185c08b8016fe2df85be8b7c16f62de85bc8b7816ee2dd85ba8b7416e62dc85b88b7016de2db85b68b6c16d62da85b48b6816ce2d985b28b6416c62d845b00b5f16bc2d745ae0b5b) else (if page<47 then 0x17b42f645ec0bd717ac2f545ea0bd317a42f445e80bcf179c2f345e60bcb17942f245e40bc7178c2f145e20bc317842f045e00bbf177c2ef45de0bbb17742ee05db8bb6176a2ed05d98bb217622ec05d78bae175a2eb05d58baa17522ea05d38ba6174a2e905d18ba217422e805cf8b9e173a2e705cd8b9a else (if page<48 then 0x1834306460c0c17182c305460a0c13182430446080c0f181c30346060c0b181430246040c07180c30146020c03180430046000bff17fc2ff45fe0bfb17f42fe45fc0bf717ec2fd45fa0bf317e42fc45f80bef17dc2fb45f60beb17d42fa45f40be717cc2f945f20be317c42f845f00bdf17bc2f745ee0bdb else 0x18b2316062b8c5618aa31506298c5218a231406278c4e189a31306258c4a189231206238c46188a31106218c421882310061f8c3e187a30f061d8c3a187230e061b8c36186a30d06198c32186230c06178c2e185a30b06158c2a185230a06138c26184a30906118c221842308027d0c1f183c307460e0c1b))) else (if page<52 then (if page<50 then 0x1932326064b8c96192a32506498c92192232406478c8e191a32306458c8a191232206438c86190a32106418c821902320063f8c7e18fa31f063d8c7a18f231e063b8c7618ea31d06398c7218e231c06378c6e18da31b06358c6a18d231a06338c6618ca31906318c6218c2318062f8c5e18ba587c62d8c5a else (if page<51 then 0x19b0335c66b0cd519a8334c6690cd119a0333c6670ccd199633286648cc8198e0a306630cc51988330c6610cc1198032fc65f0cbd197832ec65d0cb919da32e065b8cb6196a32d06598cb2196232c06578cae195a32b06558caa195232a06538ca6194a32906518ca21942328064f8c9e193a327064d8c9a else 0x1a34346468c0d17062c345868a8d141a2634486888d101a1e34386868d0c1a1634286848d081a0e34186828d041a0634086800cff19fc33f467e0cfb19f433e467c0cf719ec33d467a0cf319e433c46780cef19dc33b06758cea19d233a06738ce619ca33906718ce219c2338066f8cde19ba337066d8cda)) else (if page<53 then 0x1ab8356c6ad0d591aae35546aa0d531aa435446a80d4f1a9c35346a60d4b1a9435246a40d471a8c35146a20d431a8435046a00d3f1a7c34f469e0d3b1a7434e469c0d371a6c34d469a0d331a6434c46980d2f1a5c34b46960d2b1a5434a46940d271a4c34946920d231a4434846900d1f1a3c347468e0d1b else (if page<54 then 0x1b38366c6cd0d991b30365c6cb0d951b28364c6c90d911b20363c6c70d8d1b18362c6c50d891b10361c6c30d851b08360c6c10d811b0035fc6bf0d7d1af835ec6bd0d791af035dc6bb0d751ae835cc6b90d711ae035bc6b70d6d1ad835ac6b50d691ad0359c6b30d651ac8358c6b10d611ac0357c6af0d5d else 0x1bb8376c6ed0dd91bb0375c6eb0dd51ba8374c6e90dd11ba0373c6e70dcd1b98372c6e50dc91b90371c6e30dc51b88370c6e10dc11b8036fc6df0dbd1b7836ec6dd0db91b7036dc6db0db51b6836cc6d90db11b6036bc6d70dad1b5836ac6d50da91b50369c6d30da51b48368c6d10da11b40367c6cf0d9d)))) else (if page<60 then (if page<57 then (if page<56 then 0x1c38386c70d0e191c30385c70b0e151c28384c7090e111c20383c7070e0d1c18382c7050e091c10381c7030e051c08380c7010e011c0037fc6ff0dfd1bf837ec6fd0df91bf037dc6fb0df51be837cc6f90df11be037bc6f70ded1bd837ac6f50de91bd0379c6f30de51bc8378c6f10de11bc0377c6ef0ddd else 0x1cb8396c72d0e591cb0395c72b0e551ca8394c7290e511ca0393c7270e4d1c98392c7250e491c90391c7230e451c88390c7210e411c8038fc71f0e3d1c7838ec71d0e391c7038dc71b0e351c6838cc7190e311c6038bc7170e2d1c5838ac7150e291c50389c7130e251c48388c7110e211c40387c70f0e1d) else (if page<58 then 0x1d303a5c74b0e951d283a4c7490e911d203a3c74704c12c303a347460e8b1d143a247440e871d0c3a147420e831d043a047400e7f1cfc39f473e09441cf639e873c8e781cee39d873a8e741ce639c87388e701cde39b87368e6c1cd60eec734829e1cd0399c7330e651cc8398c7310e611cc0397c72f0e5d else (if page<59 then 0x1db43b6476c0ed71dac3b5476a0ed31da43b447680ecf1d9c3b347660ecb1d943b247640ec71d8c3b147620ec31d843b047600ebf1d7c3af475d8eba1d723ae075b8eb61d6a3ad07598eb21d623ac07578eae1d5a3ab07558eaa1d523aa07538ea61d4a3a907518ea21d403a7c74f0e9d1d383a6c74d0e99 else 0x1e343c6478c0f171e2c3c5478a0f131e243c447880f0f1e1c3c347860f0b1e143c247840f071e0c3c147820f031e043c047800eff1dfc3bf477e0efb1df43be477c0ef71dec3bd477a0ef31de43bc47780eef1ddc3bb47760eeb1dd43ba47740ee71dcc3b947720ee31dc43b847700edf1dbc3b7476e0edb))) else (if page<63 then (if page<61 then 0x1eb43d647ac0f571eac3d547aa0f531ea43d447a80f4f1e9c3d347a60f4b1e943d247a40f471e8c3d147a20f431e843d047a00f3f1e7c3cf479e0f3b1e743ce479c0f371e6c3cd479a0f331e643cc47980f2f1e5c3cb47960f2b1e543ca47940f271e4c3c947920f231e443c847900f1f1e3c3c7478e0f1b else (if page<62 then 0x1f323e601568f971f2c3e547ca05802c483e4c7c90f911f203e3c7c70f8d1f183e2c7c50f891f103e1c7c30f851f083e0c7c10f811f003dfcb128f7e1efa3df07bd8f7a1ef23de07bb8f761eea3dd07b98f701ede3db87b68f6c1ed43da47b40f671ecc3d947b20f631ec43d847b00f5f1ebc3d747ae0f5b else 0x1fae3f587ea8fd41fa63f487e88fd01f9e3f387e68fcc1f963f287e48fc81f8e3f187e28fc41f863f087e08fc01f7e3ef87de8fbc1f763ee87dc8fb81f6e3ed87da961c1f683ecc7d90fb11f603ebc7d70fad1f5808507d58faa1f523ea07d38fa61f4a3e907d18fa21f423e807cf8f9e1f3a3e707cd8f9a)) else (if page<64 then 0xc080a9442590170b24585cb0b1016202a404c8091011201e4038806900b2014402480410052008400c801100120003ffc7ff0ffd1ff400d03128ff81fee3fd87fa8ff41fe63fc87f88ff01fde3fb87f68fec1fd63fa87f48fe81fce3f987f28fe41fc63f887f08fe01fbe3f787ee8fdc1fb63f687ec8fd8 else (if page<65 then 0x20a44144828104f209c4134826104b209441248241047208c4114822104320844104820103f207c40f481e103b207440e481c1037206c40d481a1033206440c481801ee205c0aa0816102b205440a48141027204c4094812102312fe40881489020203e407880e962620381da43f0101b19b2406880c9018 else 0x21244244848108f211c4234846108b211442248441087210c4214842108321044204840107f20fc41f483e107b20f441e483c107720ec41d483a107320e441c4838106f20dc41b4836106b20d441a4834106720cc4194832106320c44184830105f20bc417482e105b20b4416482c105720ac415482a1053))))) else (if page<77 then (if page<71 then (if page<68 then (if page<67 then 0x21a2434086790ce219a433086590ca2192432086390c6218a431086190c22182430085f90be217a42f085d90ba217242e085b90b6216a42d085990b2216242c085790ae215a42b085590aa215242a085390a6214a429085190a20ba04284850109f213c427484e109b2134426484c1097212c425484a1093 else 0x22224440887910e221a4430885910a221244208839106220a441088191022202440087f90fe21fa43f087d90fa21f243e087b90f621ea43d087990f221e243c087790ee21da43b087590ea21d243a087390e621ca439087190e221c2438086f90de21ba437086d90da21b2436086b90d621aa435086990d2) else (if page<69 then 0x22a245408a7914e229a45308a5914a229245208a39146228a45108a191422282450089f913e227a44f089d913a227244e089b9136226a44d08999132226244c0897912e225a44b0895912a225244a08939126224a449089191222242448088f911e223a447088d911a2232446088b9116222a44508899112 else (if page<70 then 0x2320463c8c7118d2318462c8c511892310461c8c311852308460c8c11181230045fc8bf117d22f845ec8bd117922f045dc8bb117522e845cc8b9117122e045bc8b7116d22d845ac8b5116922d0459c8b3116522c8458c8b1116122c017f08af915e22ba45708ad915a22b245608ab915622aa45508a99152 else 0x239c47348e611cb239447248e411c7238c47148e211c3238447048e011bf237c46f48de11bb23745884b1191b9237046dc8db11b5236646c88d891b013ae46bc8d711ad235846ac8d511a92350469c8d311a52348468c8d111a12340467c8cf119d2338466c8cd11992330465c8cb11952328464c8c91191))) else (if page<74 then (if page<72 then 0x241c4834906120b241448249041207240c481490212032404480490011ff23fc47f48fe11fb23f447e48fc11f723ec47d48fa11f323e447c48f811ef23dc47b48f611eb23d447a48f411e723cc47948f211e323c447848f011df23bc47748ee11db23b447648ec11d723ac47548ea11d323a447448e811cf else (if page<73 then 0x249c4934926124a249249209239246248a491092192422482490091f923e247a48f091d923a2472585491c1237246c48d491a1233246448c4918122f245c48b4916122b245448a49141227244c4894912122324444884910121f243c487490e121b2434486490c1217242c485490a121324244844908120f else 0x251a4a30945928a25124a209439286250a58bc942128325044a04940127f24fc49f493e127b24f449e493c127724ec49d493a127324e449c4938126f24dc49b4936126b24d449a4934126724cc4994932126324c44984930125f24bc497492e125b24b4496492c125724ac495492a125324a44944928124f)) else (if page<75 then 0x259a4b3096592ca25924b2096392c6258a4b1096192c225824b0095f92be257a4af095d92ba25724ae095b92b6256a4ad095992b225624ac095792ae255a4ab095592aa25524aa095392a6254a4a9095192a225424a8094f929e253a4a7094d929a25324a6094b9296252a4a50949929225224a40947928e else (if page<76 then 0x261a4c30985930a26124c209839306260a4c10981930226024c0097f92fe25fa4bf097d92fa25f24be097b92f625ea4bd097992f225e24bc097792ee25da4bb097592ea25d24ba097392e625ca4b9097192e225c24b8096f92de25ba4b7096d92da25b24b6096b92d625aa4b5096992d225a24b4096792ce else 0x269a4d309a5934a26924d209a39346268a4d109a1934226824d0099f933e267a4cf099d933a26724ce099b9336266a4cd0999933226624cc0997932e265a4cb0995932a26524ca09939326264a4c90991932226424c8098f931e263a4c7098d931a26324c6098b9316262a4c50989931226224c40987930e)))) else (if page<83 then (if page<80 then (if page<78 then 0x271c4e349c6138b27144e249c41387270c4e149c2138327044e049c0137f26fc4df09bd937a26f24de09bb937626ea4dd09b9937226e24dc09b7936e26da4db09b5936a26d24da09b3936626ca4d909b1936226c24d809af935e26ba4d709ad935a26b24d609ab935626aa4d509a9935226a24d409a7934e else (if page<79 then 0x279c4f349e613cb27944f249e413c7278c4f149e213c327844f049e013bf277c4ef49de13bb27744ee49dc13b7276c4ed49da13b327644ec49d813af275c4eb49d613ab27544ea49d413a7274c4e949d213a327444e849d0139f273c4e749ce139b27344e649cc1397272c4e549ca139327244e449c8138f else 0x281c5034a06140b28145024a041407280c5014a02140328045004a0013ff27fc4ff49fe13fb27f44fe49fc13f727ec4fd49fa13f327e44fc49f813ef27dc4fb49f613eb27d44fa49f413e727cc4f949f213e327c44f849f013df27bc4f749ee13db27b44f649ec13d727ac4f549ea13d327a44f449e813cf)) else (if page<81 then 0x289c5134a26144b28945124a241447288c5114a22144328845104a20143f287c50f4a1e143b287450e4a1c1437286c50d4a1a1433286450c4a18142f285c50b4a16142b285450a4a141427284c5094a12142328445084a10141f283c5074a0e141b28345064a0c1417282c5054a0a141328245044a08140f else (if page<82 then 0x291c5234a46148b29145224a441487290c5214a42148329045204a40147f28fc51f4a3e147b28f451e4a3c147728ec51d4a3a147328e451c4a38146f28dc51b4a36146b28d451a4a34146728cc5194a32146328c45184a30145f28bc5174a2e145b28b45164a2c145728ac5154a2a145328a45144a28144f else 0x299e5338a6694cc29965328a6494c8298e5318a6294c429865304a6014bf297c52f4a5e14bb297452e4a5c14b7296c52d4a5a14b3296452c4a5814af295c52b4a5614ab295452a4a5414a7294c5294a5214a329445284a50149f293c5274a4e149b29345264a4c1497292c5254a4a149329245244a48148f))) else (if page<86 then (if page<84 then 0x2a1e5438a86950c2a165428a8495082a0e5418a8295042a065408a80950029fe53f8a7e94fc29f653e8a7c94f829ee53d8a7a94f429e653c8a7894f029de53b8a7694ec29d653a8a7494e829ce5398a7294e429c65388a7094e029be5378a6e94dc29b65368a6c94d829ae5358a6a94d429a65348a6894d0 else (if page<85 then 0x2a9e5538aa6954c2a965528aa495482a8e5518aa295442a865508aa095402a7e54f8a9e953c2a7654e8a9c95382a6e54d8a9a95342a6654c8a9895302a5e54b8a96952c2a5654a8a9495282a4e5498a9295242a465488a9095202a3e5478a8e951c2a365468a8c95182a2e5458a8a95142a265448a889510 else 0x2b1e5638ac6958c2b165628ac495882b0e5618ac295842b065608ac095802afe55f8abe957c2af655e8abc95782aee55d8aba95742ae655c8ab895702ade55b8ab6956c2ad655a8ab495682ace5598ab295642ac65588ab095602abe5578aae955c2ab65568aac95582aae5558aaa95542aa65548aa89550)) else (if page<87 then 0x2b9e5738ae695cc2b965728ae495c82b8e5718ae295c42b865708ae095c02b7e56f8ade95bc2b7656e8adc95b82b6e56d8ada95b42b6656c8ad895b02b5e56b8ad695ac2b5656a8ad495a82b4e5698ad295a42b465688ad095a02b3e5678ace959c2b365668acc95982b2e5658aca95942b265648ac89590 else (if page<88 then 0x2c1e5838b06960c2c165828b0496082c0e5818b0296042c065808b0096002bfe57f8afe95fc2bf657e8afc95f82bee57d8afa95f42be657c8af895f02bde57b8af695ec2bd657a8af495e82bce5798af295e42bc65788af095e02bbe5778aee95dc2bb65768aec95d82bae5758aea95d42ba65748ae895d0 else 0x16142c265848b089610))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 5, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<5637) : wantedMask i=outRhs i := by
  by_cases hh44 : i<2816
  · by_cases hh22 : i<1408
    · by_cases hh11 : i<704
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
        · by_cases hh8 : i<512
          · by_cases hh6 : i<384
            · have h := outPg320 ⟨i-320,by omega⟩
              rw [show 320+(i-320)=i by omega] at h
              exact h
            · by_cases hh7 : i<448
              · have h := outPg384 ⟨i-384,by omega⟩
                rw [show 384+(i-384)=i by omega] at h
                exact h
              · have h := outPg448 ⟨i-448,by omega⟩
                rw [show 448+(i-448)=i by omega] at h
                exact h
          · by_cases hh9 : i<576
            · have h := outPg512 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
            · by_cases hh10 : i<640
              · have h := outPg576 ⟨i-576,by omega⟩
                rw [show 576+(i-576)=i by omega] at h
                exact h
              · have h := outPg640 ⟨i-640,by omega⟩
                rw [show 640+(i-640)=i by omega] at h
                exact h
      · by_cases hh16 : i<1024
        · by_cases hh13 : i<832
          · by_cases hh12 : i<768
            · have h := outPg704 ⟨i-704,by omega⟩
              rw [show 704+(i-704)=i by omega] at h
              exact h
            · have h := outPg768 ⟨i-768,by omega⟩
              rw [show 768+(i-768)=i by omega] at h
              exact h
          · by_cases hh14 : i<896
            · have h := outPg832 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
            · by_cases hh15 : i<960
              · have h := outPg896 ⟨i-896,by omega⟩
                rw [show 896+(i-896)=i by omega] at h
                exact h
              · have h := outPg960 ⟨i-960,by omega⟩
                rw [show 960+(i-960)=i by omega] at h
                exact h
        · by_cases hh19 : i<1216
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
          · by_cases hh20 : i<1280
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
    · by_cases hh33 : i<2112
      · by_cases hh27 : i<1728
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
        · by_cases hh30 : i<1920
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
      · by_cases hh38 : i<2432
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
        · by_cases hh41 : i<2624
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
          · by_cases hh42 : i<2688
            · have h := outPg2624 ⟨i-2624,by omega⟩
              rw [show 2624+(i-2624)=i by omega] at h
              exact h
            · by_cases hh43 : i<2752
              · have h := outPg2688 ⟨i-2688,by omega⟩
                rw [show 2688+(i-2688)=i by omega] at h
                exact h
              · have h := outPg2752 ⟨i-2752,by omega⟩
                rw [show 2752+(i-2752)=i by omega] at h
                exact h
  · by_cases hh66 : i<4224
    · by_cases hh55 : i<3520
      · by_cases hh49 : i<3136
        · by_cases hh46 : i<2944
          · by_cases hh45 : i<2880
            · have h := outPg2816 ⟨i-2816,by omega⟩
              rw [show 2816+(i-2816)=i by omega] at h
              exact h
            · have h := outPg2880 ⟨i-2880,by omega⟩
              rw [show 2880+(i-2880)=i by omega] at h
              exact h
          · by_cases hh47 : i<3008
            · have h := outPg2944 ⟨i-2944,by omega⟩
              rw [show 2944+(i-2944)=i by omega] at h
              exact h
            · by_cases hh48 : i<3072
              · have h := outPg3008 ⟨i-3008,by omega⟩
                rw [show 3008+(i-3008)=i by omega] at h
                exact h
              · have h := outPg3072 ⟨i-3072,by omega⟩
                rw [show 3072+(i-3072)=i by omega] at h
                exact h
        · by_cases hh52 : i<3328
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
      · by_cases hh60 : i<3840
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
        · by_cases hh63 : i<4032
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
    · by_cases hh77 : i<4928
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
        · by_cases hh74 : i<4736
          · by_cases hh72 : i<4608
            · have h := outPg4544 ⟨i-4544,by omega⟩
              rw [show 4544+(i-4544)=i by omega] at h
              exact h
            · by_cases hh73 : i<4672
              · have h := outPg4608 ⟨i-4608,by omega⟩
                rw [show 4608+(i-4608)=i by omega] at h
                exact h
              · have h := outPg4672 ⟨i-4672,by omega⟩
                rw [show 4672+(i-4672)=i by omega] at h
                exact h
          · by_cases hh75 : i<4800
            · have h := outPg4736 ⟨i-4736,by omega⟩
              rw [show 4736+(i-4736)=i by omega] at h
              exact h
            · by_cases hh76 : i<4864
              · have h := outPg4800 ⟨i-4800,by omega⟩
                rw [show 4800+(i-4800)=i by omega] at h
                exact h
              · have h := outPg4864 ⟨i-4864,by omega⟩
                rw [show 4864+(i-4864)=i by omega] at h
                exact h
      · by_cases hh83 : i<5312
        · by_cases hh80 : i<5120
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
        · by_cases hh86 : i<5504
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
          · by_cases hh87 : i<5568
            · have h := outPg5504 ⟨i-5504,by omega⟩
              rw [show 5504+(i-5504)=i by omega] at h
              exact h
            · by_cases hh88 : i<5632
              · have h := outPg5568 ⟨i-5568,by omega⟩
                rw [show 5568+(i-5568)=i by omega] at h
                exact h
              · have h := outPg5632 ⟨i-5632,by omega⟩
                rw [show 5632+(i-5632)=i by omega] at h
                exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<5653, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.u25Bank19320) j)) : ∀ i<5637, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  exact U25CarryPilot.exactCore
