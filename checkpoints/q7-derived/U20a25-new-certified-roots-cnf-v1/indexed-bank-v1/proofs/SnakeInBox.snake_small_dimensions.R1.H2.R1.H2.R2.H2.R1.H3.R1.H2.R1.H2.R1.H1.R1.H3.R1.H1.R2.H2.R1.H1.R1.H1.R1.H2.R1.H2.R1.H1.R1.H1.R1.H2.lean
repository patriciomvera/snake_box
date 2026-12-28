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
    let pair : Nat × Nat := if page<89 then (if page<44 then (if page<22 then (if page<11 then (if page<5 then (if page<2 then (if page<1 then (0x48631d0090e29018406053383224f1329100421080201af143c031e0502318a018040200404318a0180411f1818060230dd59304f0908030d02160a02070802022a0a09030909032eab028b30027e4f0908100904019d0c40030d0315070201c0201807040302b301c020190611060201e01807030e050203c4041c190c050230e002cb20510f072907033782082913040332dc01c0160a10010e070303c520020518031d0704042901030612050602eb3487290c1001020c08031b02a201d920010f040b080332dc01cf0220040a09070203cd08180808080408080214111c030c05045b33a10401a4040c030306090236ee04350321050336f22d0803041d06030403211403091807032f8d02b449082f2908101409032ed802a148496f09010211090302bd33d2205b39050401af260a0c1a05042d33cf01800e140d2507053793010603d5010603d1010603cd010603c9010603c5010603c0201008040301b333990f1119074f312107080b0403120b050b0305040309010205020031be018602010183010101e0100807040201f008040341050104b43284380c0228060103ad010503a9010503a038040321050102e9019e2e31e1180809372024190b0131cc201805057a0414080101952b3906180d06011001d0010f0c010209040c0a0101c020100f040201c0201c030905011001d70a0e10080706080101c02010080705060132c201023698018c02020185010204010201c02018070302040700,544) else (0x71c0d0709031f0a080133a155081311033c070236ef01083801a80208349910102510080729080401c020100304019f2127090f050308042511070504030c09030425040c030309070133e5040801c80402380102202002021801023001031010020208010233d21c030c0d1c018f070333e5091728030185060333e50642030e7706033c01031c01030c0408030103db2fb103a310542018070201b531bc1b02e00b601f180d1c03110c0234af01f807033d0451070330a402e1018021120e150808021b02bb1601b11910060404b5328a431d14040f070332dc507f071a050630fa01b608043607050401060a0403b031021005080603260a09081505040c080703120504039b0832080705100305070a0106010102a101a9163201071003130902318c7c04371808251208027131e601832718100f050801061ad20202061ad102023c01022ed903b308670403202002021c0102300103101002020c01023801031801030808020204040201339e4029010f0f060301cf140d0305018732ff01e0030701a708020e020806042d33d901e003071b028301ce1210010707410902328604083404173907023192740c2f181928070236d7032404280503031c0c1025050230ff01f00708063b582008043485120807110f060304872f8603b24028072103050900,488)) else (if page<3 then (0x19c0b08042a05075b33ae1b027c0f10230204010902180e020f0385070f121c04010509150b0204b531eb1f241c1c0401170c0a0230b503953302030520030f09012f30871b028301804e121001460a0201a708020707020f070301e0100b030401e001100a0438060201d709100f0533060231863b0410018c050333d43003040c1406032d01f92fd601b0301c0606780b0a030199070f0918050433ef0f07120f083007022f8502b301804020050332b102b121780e0802100f11270b0231b8372020690126070236da0c35030436e605300f1c050201c027020431c61b213807180818080302ea6018072612060302a301af1237040401c130070718050201f008070315050201c03008070513060201c30419100403600197080c04320f070333b62f09172803462007090f0b02318a7b085d0118060332dc01af180f0a110603318a0180600117050401c106190305461a20401f0917070620401f09080f1110010e0a0232d05c643e0d050233af01fc0d375b20060401c01b0204019f300c24040337241b0a0e0c0603100807052007060332d001db1012040401e101061c0e1b010205033a03d61a02010c060204b52ebc1c03a90188050302eb308503bf67040435aa08385030050401c01728030332c202e901bd0226050302a72801980f040602a728019f083005230703180d04081d0b0603318a01e11806040301e535b1020533b10280020535ed29204818240604338d03d8380319010408080271018007071206060201872d02a52d32a8045c350803378a042510040301b72c2d33d2111f030f2620051c0309030c100101a9107061020d0f090335100b050d00,610) else (if page<4 then (0x32e14e01fc024201810301170102180c0103953804061203031508010189018734c8020606171108033001cf12120c30060201e0130c032d0502160a08781f050332d37128072105043384502047091728070201f92f8503ea0921050301e302a42f8502d80192200a1e080233ac303817141406022f8502b301b7092f05032d33fb01b73018050333ac095d190302021108032d33fb01b345040401c137020436a05f210707050332c401e70a08040401f1070106040371412317040401c126140410050232d5504f1f01390603019f3029030301b501cb318a3e126e19070402d001072d02a5318a01cf0821060301c001200304018e320f1217050336de24190a12050302ff30f9310197380504018e32200f040432f004b7020504a80f0709070502019901020b3601030109020d0b0301c02117030404b532ae380505120106080201b55b01f72f8502eb018a39070304872f8503ea0c38050336fb0417030436f60c14030402d2318a2501aa082406032d3488713e2e020208070c0a0330a1028b30027e4f21070401b55b01f72f8502eb018821170304140b012f9002f8041f14240f1a1309010601900a060107010612210a02318a01801f221622090702328a5d030117010207080201db100e01020304070201c00f111f0311060101b11ac6020201b31ac50202328804018303024001023001020801020410020133cd0411076e08100202420a0233f20c0a080302020807350a0201852f34bd0265020c35010301230c0236da0107038c180206039b142904061e060201b35d33d5020a0204260c022c01021d1f030205061d0f051600,598) else (0x38c0c090329050436f210020510038c1c09031904062d090101f730cf01801031370602030c09031507192b080132f003e707181805032d5b2d32d357204039080433e701f00f0a373c0f0d0f090301e30d080720050232f003a641071424060301b7280818040201b530a502f16011012f070331b87a064017090f070201c11e020401ef010801bd2001b60812080712080334e56b0708190f080a0e090201892d31ba1d03ca07490703338d03ca0f0a0e29060330a403e10207070a0719080356230187030434d6380501a2040501c01f0811040331bc1d02a227176a0e0107320807240d0130a402df3a0302040c343001110b022d33f901df120e050301af1138030430fc0190084f1105042f34ab0d01b3040530fc01900858040501c03008070321060101b11ab6020201b31ab502024001022d33a901f807213306022d33d901f0080724060220010232a96e0c09040208010204200201038c090309031c2507020c038408020b02151e13090236da28020636fa081904060e060202850804032d0807051f09013191792618110504318a0180400f082106022d01f931866f1c042c251c09024330df7a064021060331850185241802021c0401170a0230a102bb01802f04052f853f02fc26091819100802318a018040200f0503600e080903060807120e090b02328a0e1808060c17110705041b0c01318a0180370a16210603318a0180370a1f18011a080133d16116380402318a0180410e0824060201895b33c9021c601f0938090336da250335040301bb140c21040301bb14111c040332a55940241b09180318050a00,593)))) else (if page<8 then (if page<6 then (0x1e018060111050102d75028060105040612100a011001d0100e010504060a090101c020100f040201c0201e030301c030020401e0100e01090501042c040802051d04080101c0201008070306013796020f0705040502050c0a0230b630024e304f0504081002120c030201de020e020d0504080210260201c60109060802010d0f0b1024020206120035bf010402e001041201030a083c01980401123c0203123a020501930501123c05187b05012f01b530a302a337062a1038740a0101e132f6040b0f23180712166c0b01018701e132f6106c0c0b610801123c05385b0501018631ac01a8480f061a40300703520c0101b3018733bd145324500701018933a31812025a180408490a0136de080c030336da150318040236e3130903084806012d2d2e2d3284141101f807030c1217780e0202e0123c030302e012033954050236da0c0c030336e30305071c050233a34c030c1018060231d802da062a2404410f0802028e33bc0408550f15010b07440b0101e0100807040301d709100b040341070101e1338440432105021010020218010308040c04090503080802021c01030c0103040440030136e308040321050203a4180403113f060131e5123c05570502318a1f0e12413720070231865b20083d1b06025b02a7318a0180082f0719080202a72ed802d10e0b0a020c2f410a03318a0180083817050232b20608380801020c08025b01f92f8502b301804f06032f8502b30180400f083c070132d458062208381e35080131b87a060859050201f92f8503b3370921060231b87a0640170a32070136da0c09032409062d050900,595) else (if page<7 then (0x100102380103180802023e01031e0103060210030101bd12020601c30c111e01090f070101c02018030401e10e0907050d0601082f018029081106070331b857206024050431e6094e3222220408080201e1170705030a0601380102180102300103101002020801023e01031e01030e020803010401013e01021e0102300103101002020e010238010318010308080202060202012f33fb42027c30080721090236d1010703930107038b01070387010702ff402010080601070800021e0a07070709010e0a0a0202d219200704130603019b01ad02082908080806080a0302eb010702e7010702e3010702df010702da010702d7201008040402b3182212060703040409040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f008060141050101bb350f030201c0300807040230030606040201c0300e030301c038020401f008060121050131f5150f111509016918090132ac2a56402a15090810090a0201c0201807040201c0201e030301c038060111060600,386) else (0x36d608490705050543380510030407070301b70a3803044601ed01a61129050502b301c0020602cf040806105a1006020e0220190d04517f050c100106070301d90719040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c060101e001180605050301d7190f03023306022d31d301b81f09100f3a08670a036001970809073206046001900f091f1a0f0f080201b7308503f50d290408070c0c090b0101e019040205050707010a290609060516070201c02010030401c00f18090f0306070130e60180402010050303d730dd2702065a1e0809340d140c023487320631070185060433f701c31d251008060201b828100f3a08670704019f28082104042d31fd018e11411e010925410a0501c020020501c11f10030432ac3050018404090f0f0803080e0a0711050401c10629010e05030a764019120f05070401c02011040a05030801d808070a04020503050a0201c0201f030401c030020501e0100f0302040601318a0180053b200117160802018e322117070503018e32201801060f07022ed802ac020c6f081820230707110e070208100010100202180802021e01030e0103060240030132c56801fe060c01860130050207220c0120010230100202380103080802023e01030e0103060220030101c0380705090a1807015b33e76001271d03010e090102160d0102b201c30c111f05020180780705091006021001e107070907120701300102202010070400,544))) else (if page<9 then (0xe724f29070509070301c027020501c126020533df01dd0206348301b90206348f01ad020601a7080623040501af300206348f01b011070811060401c001060f03020430050501c1010633c6404510052f060531d0172945040e042e0805348701b52c030534a83501aa110405180703020c0806042e34fd061e5a180e051e07070b0301e70a080605050201c0300f030401c038020501f0080703021c0601338e610f070918190f190901318a0180370c14210602318a7b083d2018060235ab021c29371807060b1401040e0d04192603020c050502eb33b5373f0a050632db01913f030707070504180a01318a01800d3339050234880180570a180502348801804f200901170701328a183f0a07110603318a018060011701021508012ee91d02b2776226060234a6019d1a3a0e050334a6019d1a3a070710070232f004aa0d070907060235f6562a2a18050302b301c02018040431a702b301cf20090106110801338d03944f1e120e13070201b22c03010e050e070201c0201807040301d72404030e050101c11e1907140d06012f339177330214300f0a1f1f120e150e02318a01804020180503329302ad48086007090c08022ed802b2018038280504318a01804020190503318a0180570a180b06020381318a2d0b1f0a1f27100908300104070f022f33a5353248050331b841401046050401b718082804031e625f19070519070310570a4f270a0e050b090334a9780a021c172107042d33af01bb25040501c020020501c11f18030402bf01c329040807090704018a45181e05130407050c080b00,583) else (if page<10 then (0x36cc4d1f0203040d070102020c0301420103083802022020020204a201032018020230010310100202018d333f03033001031008080301400103200103211ab20204231ab11e0206050120100e01077d0602400103200402020202040301308a01e0180d6a05034a0104201f02022e30ce019005035116031c090231e84702043001036a0104610104100f02024a3802037a08070109050061480c0305073507420f0f410c0101e0100807040301bd01d60107120906033e0901767a19030533fe0712030501e010020501e10f0807040301e010090605050201e0100f030401e018020501f0080703023c060132d32603486739060102e931c3113f78050201892d35a10f0415060533ef0f020734b96a0e010712060536d70f0a0f080719280801348701bf02080720060201e1170106051b060201af1435030335ed571a111028060302a301c0012f08050301952b310707050202339f38018a2e0b060332ff01b808030421060101c0300807031e0601329702a80402019720060233ae29018803057131e601832718050301b1102f030435ad7e12070920060535ad7e1909150b060f080301af12300e051c080700,433) else (0x33c601801d030110010101fc030909040101c020100f060501040101020b020001cb30f7010b091102013c1f0437370d01032119040f24060103af010503aa010503a7010503a20105039f0105039b0105300c0222203006040385012120040c0222080136ef1008071108060336a0241a142e05043e5722281205040e2807050c2c04252b01290707071f0f012f01cb318a1f1808465c0803318a4f360208312117160901318a0180053b0f2a0602594016290702081001150a0131a237400e1a184314080131bc02f75d6a040432f003d463030536c42b380709050301c0330507040201e233cd11018a0719060435af7229091724040f08012e2ed802b2770940172d0802318a0180053b0f11180c080202cf019807051c1c041807050a0b0101f00807030213060236fb1b0a170304080702318a0180053b380c03070a0900018001013387524a03021010020218010308084003012001035919fa02045b19f91e023e050120043c030134ef71370301048220020238010320085810082006011e1ab802031e1ab7020340010308021e030102021c030101cb2fa1018801b60832010701970902103002022020020204a2010320100202380103180810030140010308020e090400,458))))) else (if page<16 then (if page<13 then (if page<12 then (0x33d1611b0c0402027e6010020d0603018060100c03050302b301dd031d040401fe01eb060c020906022d32cf7b08382522070332d16b10086d120603018060100f04040180601c030502b301f0020601807002065101801f030601e0100c03030638070134b00f15036410080102040517210d0130e3039d2b070a020a0702038c0c41030436eb010603ad010603a8010603a5010603a00106039d01060398300c030918060133af02a0071504403b0908030904140d0101c0201c03030e0601048931e1045c41050331b47e02611b0c06025b651b101405032d358d5b045c0505019f1c41030401c13b020401c11a21030401c020020501cf1c02181c050401eb021804140403070301e11b020532d07477110102060302fb5e020702ae01aa1c0218021a0201090a0201c0201f030401fc0303060402048731e304253741080408090135cb0c080a0e0513070233ad323707170b154e040106080c0202ae01817e03043a03d4020802b101dd021a0201090305090101c020100f040301e00709070803020c080034e10101019d33c6020133b0010132bd01017132c30c01a3040133b40c0201a1040133dc0102038b018702010180010160010140010130010124010136b844230301220b0200,462) else (0x18060100e0109060202b770040a01030607020180600d120404018060100f04040180601e0305018070020601e0100e01050438070136e60a290f061b060136e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a19071712080160673701111027070460673701111f18070435ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a1701060b070101c0201e010905022f864503c7041a010306080201c03e020501e01e01050408060101c00f14100c050230b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e030120083803012f8502b3018040202b060133b1040c04080601290f0a5a0b024001021001020420020102a432a3020208180201318a6120105e0913070110300202201010030132880a02065d0c06070240010320010304020e03014008080301043c020220200202201c020230010310100202300103100c04030101c020100c0305014001032001031002020d0400018060100c03033e07012d32cf0180610f18380c0800,409)) else (if page<14 then (0x1c03f020501f00f030204180601328f200183030234ae03100f040230a20390030710041559060a0e0b0131e1010431c320200185040231f9200183030301c0201f03020c06011731c2202066200b07012eef02ea40090180050232810e7b030202a52dfe03a2200403318020170971050230a302f32f090c0e6e070201c0201f0306050220200185030331b11041030531b1210f051c156f070301c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010160200202700103101002027e01031e01030e024003010180010320010310043c0301018001032001031001030208020204043803014001021001020220020108180201103002022020020208180202201010030140010320010302040c0301200802020404080301202002022d31fd019f411e0109670803201e02021010020230010332ac01c03f0a07110603100103020e020f040030ff01f00f0504384c0614090233a16a060e060502018060100e01053c070130b71b01fd542c5d031018380e0b00,390) else (if page<15 then (0x20602020404020233f8482a0186040433f801ee030704031807014337400917050136f018110e010915070132ef010331d9023b400402103002022f85048a020330b801c03f0355050320200202200103101010030130b61801a83f0a0806090f090132e002cd02027a0718093909020180403f0a071106020180403f121005024001032002020222022a0d092641010e090103db2f8502af5b045c44070201c00f3003061b06020180403f090b100602348f69671d07050240010320040c030101d110061830050201e00718032d050232ac0180403f0502210702018d33170a1e05022f8504aa02034001032008020235e6030704030a0603020602020401030201914d030a12020408090136cc4d031c0207050701018d33201807050311080031e601022f31b702018004012f851a02c739081f7a070131ad3708017905012ed2181b516a018f202011280a022f8501bb01af141d100603318a1c03110c03090418780a012eea1b01bb0196193128017709012eea0198340a01960c0d110303100a2927140f0201e0100f03023c060101e01f020501f00f03020438060134c4500a26262a060104872f8603a9096127060101c0300f03021c060130e901d501b7070929060908190a01019e2f85038a100189050230a3038a10206905023381107613040201c0300f030301c0350204020a02290a090602338110018303042eef038a10086f0c020418100a00,527) else (0x36e339031409070601601f0302041724070301c01b21030401c0201c0303060601018d2a183004022d31c2018d6001980708074a090301e32d34c70711480603019f222017070502402817050518060301c02117010605060101be1d021c010207070201c0201807030214070034843b040201ca05010180010104892fd901c91f07020305070f1a19274f0e011b02d1018903031b03d109200402101040030120010310023e03012001031004020202023c03015b01f730f00180600102250f09021b03d12903032001031008020202060202040438030132f91b3708213037070101ff060a20040231860553281817060232c51b02ce7c10201007025b32e901806001021c090f08300b0132ae552b1828442b070133c401032e338006127705023392023b400402202002023392026b0303339867020333b54a02033010020233b2126e030332914f02047032d63737040334ab0104019d3390070920050101f00f05051e1906024330b70180403f0a071f080140010310021e03011b01db767a0f05043b080240010310041c03012f8502b36120105e060230861b02d8018230180602028a60601f261206023392027b0303400103100103019d3397020408783e0908050233d701e52d070718110700,466)))) else (if page<19 then (if page<17 then (0x241d0201091201090801038e2316020109120102070a0101c0201e010504060134c612640a230e10070260019807120f38060332d42501b22107050201c02018030403018e301d1f0204031608000180010131b81a1603071007080a720a016001010801020440020128010124010135ad7e0711312206011e010110010103e01637090401380802010402060301308601e01c157205023c0102380802020404020140020203014201b607122907210115090001872d0187019e2d5b2fce01af490722730c0136e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c0424070136e4010534d437020432fc7d0334040407061b1c0414060203953802020212060201872d34e248030203300f090336e3010603a5010603a00106039c01060399010603950106039038020507050307121c04060e090236960a3e050c270a0e0803070801101d0a09070302eb308503f30c2711070510090132ac245c5f081a070107100a024c3303020202020608040c3303020406020c040c0a012ed802b201803f102a0602318a018708022f21180b0801038c0441060e07060236fc1d03030533a40287018c1c021602010912030b0201bb061f1c040433af01fc020a14247e031b010209140d00,483) else (if page<18 then (0x80102024002011030020104a82802012d32cf01f8071110202108014331d9066104024040020278010338082003010180010340010308041c030104c0010201c03807019004020180010340010308100202040c1003012f8501eb01e01f0908032d08022e2ed7028b01c03f090810090901200103081808030130a102d82a281009600c05090140010320010302040403012d31aa02d423180601500803201e02023808020201c03e01050c0187060338010318010302060217040036e1010603a20106039f0106039a01060397010603920106038f1806011130060136a136072101190707020180350b350406060236f00906011c030121080135901b7e070708120705019907120f1a0706034001883601051c1e060418600b05018040380601051c070132f11b03d21230070713080132b6018078030312060201804137030401a907030e2a0706030180403806040401c03b0301110502018040380704040180403e0305018078020601c0380601050c10070136f0290601050207050e090101a320020532e102c901881e040501c1021d1e040361241d02011b060336fc010801be1d020109120109160900,431) else (0x32bd72020232ef01032f8503ea400302083802022f85048a02032eef03bb4f0303202002022018080301348859104e21200602318a018d330f080a17070202be2e32cb437a160707016001980703152a180702018040350a05130602081801c0030340010320020603010a08781f230506012f34b4320520041b070240010320040202358f022e200a17060334b432230309090903080201c021180204050101bd120e0a1701050119090030a201a21001c0012e01910701338801b71811180301850701328a010231e101022d31df02022eef02f04303022eef03902303022eac03ad0204018005012ed702f4407f04012f8501b301c01709220579080133a5200e127105012ed701b3019f22371806022f8501b301c01709220e700801308a01c020180316060231b0180202021c18030c0a6f0b0101b501b52eef02f210694807012eef03b33d43040101e0180703023c060101e0180711040201e01f020501f80703020c3006012ffa1001c0171803100f460902308a7c4420180a0f2b1b09022eea01ce7c442030012c1a290a0130a303a3170861050203903807030e1006013288010431db047c0302308601052fdb01fc156f040201c0201f0302040601329f035d2004025b028f31e1102e050531d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f0010201b201cf290711116007012040170300,514))) else (if page<20 then (0x2d32cf01f80711014e070101fb0411074805012e2d33e701870402028e2f32f5306f05025a3385014050050230f501ff061337232d070234f901032d34ce020334817a2003022d34e602032f33f1027304032d32ab01f803544806032f34b43203031808020235b2050199030332d451020434c6126e03035d33e7671f0403038c0718030335bf01045b34e807030334b113370346060140080120010308023e030101ff030e13040220010308043c03010233cf019e0105050233cf060e0401860103023b090101f8010612040301f807030f1e0502359901032d34ee02032f34b43a03032001030801035b34ef02045b34ed020434c2060180030403931801100402020e0202040c30030134b80a087804030a0851271f28060132f9033047201b25070132ac01b0103f03020221080133ae06126f040203b2524103024001020820020133ae21060c026418070434b3770e19194107110e230a0201ff050d1e1205022d01b733c60f0c02234820180302050d02021e020134a21709200180101807013298710b052057060201c31c20030e1706015001a807120f0f20070201872d31bc03a6483818070210010201952c2812041006010830481f07120f070133ac019f08190400,457) else (if page<21 then (0x24002010180601f06030835070110300201338f6007050c0c0402060c290b0101f731b724015b25060101fc0309191f21060140010201fe0102071823060201fc03091821050240010331f81a2503050a2c200802042002010818020131df403a20200606014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02040301018040201c030501403e020220200202600103201e02023285432d020f05023c01031c0402027c01033c01031c020203012d01ca31dc610403018040201e0402018931bc206f1005024331dc020431df407d03030180403c0303018060020401c0201c02011b060004b1010101c0201c03040201c0201e030301c03c02010181050136dd0106039e0106039b010603920106038f0106038b1c02011130060136dd0106039f0106039a01060396010603920106038f0106038b3c02052f35830672031c061d020109180c012cd6067a06040101bd0a020601c007160a170105070102831e1e031b03031a0800018001012f2f2d33e1026407080751190b00,391) else (0x1010020101cf102003060f060202a13e3a7a0e0c0601202004030133b301f807030e0829371f033e0b022f02a5328a05161c2918080234885828086c0403070104ac010201c03f1468040233c20180550b1f09083108026003031903061a031c0902038d02420418050236d7251d0e040301c03f0306081106024001032002021d04003286010231dd01022d31db0180030131a21827031503060105040203750d0130861001a12f1c060604740901308601e01c06010d060231a24206081006060870090131a23f0306081001050402040a6a0d0101e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060101f731b70180240401319c1b0180061e050131b60401830303039d0106039801060394010603900106038d010603883c03030e10060131b7186806120c06011a0109090c0506012f8504ad02022eef0390019d0302328f01044331b62001830402309001c0013e0908100182080231f920087b040231d9401003033299080873040230a3039f1b0271050231d03f0505071a060a6809022eac03e0020302f0704d03023e02b13c021f023e030914021c0c0003af01020102040e101b250702202002023c01031c0402023e01031e010302020180030120010201fe01090813050204401b0300,481)))))) else (if page<33 then (if page<27 then (if page<24 then (if page<23 then (0x35ab027c040b0a0623080335ad01840c171907060201ff021606260418070101091b1d020109130801018934a4021c4d2e2a0a12090132ee10317f050c060201c31c200a0711060140010302100202080810030131d902cc146a07211a150a090120200203010180601f090906290702019d3191018040480810011f090032b20102328701021732850180030130b201c01d0a170604780801338201be054a73050130b201bd0624210870070130b201bd0624170613070230b201c3242604032f861902b1490710040b080330b201c31d28050a06022f8601a101f20710040b09080330c001cf111f0504016908012f02bb432eac02eb018006022f02bb2eef02eb255b42070101e01e01050438060101e01f020501fe0105040830060102e9019e2ee903bf070e322320090101c03e01050418060101c03e01050c050201c03f020501fe0105040810060134ae010433a5018903100f1e06000180010102bb01f830f603040e0f02053604021b610e012d33ad01fc0c0344060433af01fc0c0f384c06031c0440030103f0010220010304023e030134af01ff12160402200103040838030120010304100202020e020208083003014001020420020102bf31f00183040d074e3226090236d703221d031e060102e9019d2f31e118080937200a0a0235bb0704282a1a3b070802018633ac28083820011a080135af135658040335ab040b03073011132e04260a140d012f85028b01c7182009060301c01f20030608131d0800,551) else (0x19d2f3286040503173b0706110b0130e701a52024291320401f09080f110d020489308601bb410805131f2309030180403f030401c7041c18030e06020180470830050c060235aa01072d34e93f081801a0060430a1028b01c003052ed7028b655b040535af3c403f0404018040033c0905032d34e93f08380180060535b03b450a30050535af010734b07d0207359815019b20030606030180403f05040401807f020601c03f0302040503028a6060450308060232ac0180403f0a050335aa08380180040501c10e300505050301c03f0604040332e15201ff050c313942040107100c010180403f0504090f0701019d319101804044040c0c080130851c02d85b5718060232d4018018071110200f080201c10e3005050e060235ad7c07122603070707090a0132ac0180403f0908090708011801b70a062003150306200a00018001013281080872040132c51c02cc01934c05015b33c5086d040333dd2219100f09012608031e0240030120010302043c0301200103020838030120010302100202040c0202080830030135ad01930a20220501318a02880206010f5507033e0220030132e102cc01850e2d05022d31ab727e0f090731012f01090f290e0234e8437e0a080d060332e102c901880e0a231f070132ee07010831680f08051d0a0135f7661f1a0605020204020235b2024037031c23031c0901011a020b1a1b060101ff0608221805024001030208020234e8437e0f0a062307181f0a00,543)) else (if page<25 then (0x32860104329c020457040232b20e0203328a084f0302404002022f8503ea02032e2ed802df0b0a023b3808032eef03b337030332880c2f03033280180817080a26070320202003010180010340021e0301018001034004020202021c03010180010340081803010180010340100202020e0202040c0202080810030130b858681709270a2620110f210c0001f831c010010608061103030b37720d0102860180600f10063b070101b5328d01800f401107203909015b32e75f210f52022508022d31ab0190600f0306083030031c090d0232e8750b3010030c0a071f03060c025f30700504030180601f030204380701018732f304180a08027c08020180601f03020c060201eb01e01f060b050203db30b201a01e221e060c0e1f090b030180601f030605030180601f05040401807f020601e01f0302040806020180601f0505073007010180601f060b01022d08012d32e90180601f030e07032d01f92fd6026a740c061633111f0c05070f020180601f0a080606020180601f0c08042907010180400b34031e060135ec10102638051c070131b2018d020826061d03080235f760031c060b12070401b55b33e7600324100b02011b0b0132ac01c708300302021a080132e102cc027c0a0213061d090335f7630c1009031403060902713191552b400f060432ac018047083505032f02a532860405161c2508030180403f030204180701018040013e0505060202bf338b21101109050917350a0433b301ff2121361030050401170b011c01806309031005041c09031c0180630c100903190b090235f7630c10061d02010a11200b00,594) else (if page<26 then (0x2f048530a03835542f070401c0032d0807032607000180010150010135af7c1546040108010204400201202002011801011401010e010132936e0c090401400102380102040802013c0102380802020404020140020225040037040c04080703020c640a0136de0d07030403941503180425060101892d32d901f0080741010a0c0b220c0235ba044045040434e04d0190030536e3010603a4010603a00106039d0106039901060395010603900804032120060136d703110403101918080101b532c601801805190e2a03130a0136fe041904060e0601028f2d328b01e0100f030617350c03090d01338d03ca0711132c060202cd3e0503300a0e070234a908067211050501b70a020501c0013003045601a801180920070707050a0101c030080703022407000180010101f83197053d027b06016a010131e40718050c2d4007010180010320023e0301018001032001032f8501cd01ff140a04060202023c030101800103200802020206020204043803010180010320100202020e0202040c020208083003014331d9025b040232b2065720210500,407) else (0x33ab070977040231fa10100265050233c6160c4c12050132cf3010018304022e6f30a901c01f083a07032e319601c01f19290603339701046f32aa20590605014531fa02042f31e030100185050232d201042f32a5047c04022f3290102065050230d601f0080406021c5c08023291186814040232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f0302042807000180010103f05002013c1a9802023c1a970202100102080102024002012020020140400202780103380810030104b401020180010340010308040c0301041ad00202041acf0202400102100102300802020208020143329235018d04023b1a9602043d1a95043c040201ff050d0f2f050230100202300e02023808020238010308060202019d329b7c0e0302270700432ce70180030136e1050a180623060136e1010603a20106039e0106039b010603970106038f080601212006010180403803055b339301c11b011b0601050c260b00,375)))) else (if page<30 then (if page<28 then (0x34a7112a2957060a070233fb010432ca37020302fa21300303019d3390020433de4f0709040230080803015b31bc020d0230e001ef083018380671130520110d0201852f34bd022d370742080336d70106038d01065001a8071230050336a03707142e05035001af1206200a070708014330e570503807051b1424120b0201af14240a0805024001031002060301400103100404290400018731fa100189040133c4010232d40102019d01032d32a90202329301023383010331e643020201b430a302f5022c05027132a3020430a3039d020433b40c02040180050133bb010332cf40020332ff1020030231ac01c03f03021c0f690801339001c00f210f0366070133c61d020232a020020330c101f007080663060132ee070404063b1e0862090131c401c335030431ab01cf2911040532ec030c0c092004080a1e600b0131c401b70c240a30060231c401f1070c1c050330d002c42107170504339421070c04071107033288380401050203190c015f0b0132ff1046030233c60103339801030390133d03021d2043030102d3329010043d050302d33290102021093f070101f0080703040602060103023c07015a33a026182f1029070101f0080721040201f00f020501f80703021c20060132ec3f05050710010302134c13280d00,478) else (if page<29 then (0x2f34bd027304030808020233a75e020333d70671030401b63383224f0f050333fe070140040110010308023e03010233d70a027a050431d0172945040e01033d090110010308043c030101b432bb0718040301b432c20810040332ee1007295709060333ef070f020705035b32d101f8071206073108012e237003022d5b34a2160a6821070234af0206066407070206120a0234b96a070708040e2f080135e301032d35b8020302be32f4020431d9018f020334a8080187030334e501045b34b80182030310010308010301e334dd02043485010433d701800601200502021e0202041c020236d30c20030101e334d7060103021c1f08012d33a901f807051c1718080133a412231a3e12060130cb01f00f050418161108014001020810020133cb0408066406101820090234b86b07051c17090f080133a5380654040202bf32ec0f08210c06160d2f2d0b022d33a901f80721050301f807120f21050201f80106210f12060234a5146a07070c25070334a5146a0721050434b96a07070812170a0802020e020101803d1229070509070133b55a020233cd01037131e67a4004020838020233fd010332d501aa020333eb4002033010020233ae30500f040234a7112a0180060a08290800,460) else (0xc044003013e010132c2140202100103040838030101f0030c03061823070110010304200202081820030101891ac60202018b1ac50202400102300102041002010e010132c9018002022f976e01b60a460a660a0909012c1ad802052c1ad70e023e05023c0102301002022c1ad802052c1ad73e020e05020c0402015b01b531c43801800a2e080a0224030f3e0e0201f0030c031f0619030801022d02002fb30390018f030133ab040f0182040132d001022d32a5020245328f01800301030c0c0920020a0222025e0b0101f00c030938050101f00c0321040201f00f020401fc030918200501019d3290040183040232857502050e050134ab0104019d3390020432fa02080b040132857c040a04013592051a40050501349001020187338d02027131e601bd03027131e030100183050201cb2ed803ad700402338f0818630402318001c03f0505170f5112090234b20103019d339702033381010333e351020332910180060c040271329b02043285018008022c05000180010131f401c111060d1a5007015b34b377030334e57202032f34bd026b10050234dd01820840290500,419))) else (if page<31 then (0x1f00f05030401ff03020418050235af7c0f09031520070135ad7e0f0918011f070101f00f090315031d070101f00f06221905011b01db762b4f0f030621090231ff01f00f0702180306170901019e31cf1623087f060201811e213f040201ff030607110f060201ff060a030401ff050407180811070102bd2f32fe050408010906121d0504181010100132f10e061c4e220e12080201b432f10e061c4e1f030f090333856a010e130e01110e09012f86028a019f08191f29070230e201a404183f0504018041023c0404048931e1045c20030607021c028a01c12e1305040180403f03020408070132e15201ff212136103a08022d33ab0801f10608210f0a090201b50c1e250507300700018001010e024003013c0101100103020838030110010302200202081820030101f00c03211d05013001023e021003010c010101fe0126020818060240010302080803013e0102301002020e022f03003390010232d301024332d102024332cf0180030132bf0e28200a18060232d83107070907050d59090101f00e010938050101f00e0121040201f00f020401fe01091820050134ab040f0301338a010432c901044532c7087804023397022051040201c03e010504082e070033d40101018001012e33d301840602066a030308450b0131ba021e74402d0600,487) else (if page<32 then (0x595b33c64048090f081d010405320d000180010133be02047704012fa002ba3505050e096f080131de01f00708061a40070110023e03011004020202023c0301100802020206020204043803015b01b530a402c91b0203270c023320280d0102d231da0c290505174827090110200202021e0202041c0202081820030101ea01807f0603081f07012fa002ba0c29030205170e510a02404002027131e67a03033392023b030333983702032f8a02c930080c33060301ca2fce01fb070d2806031030020231f201d429020c0c24070234ac0c2905051748070335aa1030030534a2172948211710070101800103400103018701e332bb0e161a020e080134b96b06030507012b0d0901018001034004020202020c03011001ec030a033406022f33a70196026502030902330a0201b532ee020406020c64080631050b0d01012e2d2d34a02020501917060a0c0135b208061032301e20080233c467020301f831ce184f040333fb0104019d32e0020433c63730070905010180010340080803012fa002f40517090c54070234a217092048380a0631090033d901023299170d6304012d2e31d902d10e340e2851090101f00f0302043806015b01872f31f5080187043c29071206310d01338509104011070f112909015b33b301866a0708060433b301866a0906031e070201f00f03021c05020192020b0109050301f00f020501f106080306050301e332d76f043c55041820300a00,534) else (0x1c0380711040301c03e020601f80601050c050302bb0e31030601c80f2c0707070310080231b601f51209040431b601f5150305318a01f8100206010f60080131b601c03828015f060101cf29072404022a07070703021107020f331707065d060101b12a070e03100603101a070707030d070408102b071105060198083b070e030607030e520b0101c0380601052b060201c03b03011c14060201a33f070710050302b803152a040501cb38071704041e21070704053f070304090712070201b7182906012106037a01c0043b0a080f0f080201c038072808050201c038072e0205022e213e0801b6030702151906040401090107080805090151170102a72d31d0154b0d1b42080171329b4b35040101f8060121040201f807020401fe011110200501010d1806130505070a1004520c02070f02270302050707220a030a3503020505121908030a350307170b0e470a0901712fb203957c040201b430a302f520601c04360800018001014201014001010a010101a50102400102040802010601014040020201c1370721210502780103380802020404020103df010303da010303d6010303d3010303cf010303cb040333040003ad041d03040236d703041e0405038c030919040536da1e04030536d822021d0201090701452d99067a06320600,484))))) else (if page<38 then (if page<35 then (if page<34 then (0x33d801857a080905042f33ab01f8030734b96a070f0405019907070804052f33ab01ff08070210070334a5146a07130e060301e332cf018078180e0217080234ad01807e1514050335ad01930a0a1605023485018006731e0c14070234b96a070f120f060301ff081a0e080a060103db31d0060c0d410d5408027132f24c0302400103083802022d31d902c9177404082b08023e0208030134e8437e06040501fe0105090a29060201fe010e0a09050335ab02116b040b0d0620090235aa2020500a0c1d070235ab02116b0f040f110f070a0135aa103048040536d802041e1d0205070101ff020c0a2c050204010235901b027c0e050534b96b020b0135060301b55b34c80216062507032e35ab027c040635aa404107040536d701061e1f050335ab16330707090d13071e1d0b045934d202116b0708161a030201040d01067e7b06110703041c04030b01400102080102780602030133ad02820b062a0a370711300a0201b533a9771030050434a20f01072969060334a2100729571220070233ab018d6b07210f11070201805f100c04035c33c6170a1f51171d010301370c0004b1010133b601023388010232cb01024332c902024332c702027131e6350302019d32970401800401019d329b077904017132c30408780501338a010433b404080276050101b430bd02ca3b030271070101c0380601050c70070132f91b1e0a071063070101c0380601051c060231b601c33902121060360800,540) else (0x41c02021010600301048731ef400e5c0501348d402056040233a538020332fc5110030332fc5a070654050102a620202108060150080132f102040d234806022e2d34a220204149070101b633c906067b050201b72d33e81056050335ba070231070703060d1a0a03060240030134b3060908401916330801029132eb204e2b050232f102047818050235ad027c071131060108010302103003012d34b96b060807042f080135aa01062d34b1771030050435aa202048040335ad01062d34b17a027c050433af01847802040e303c07090301f902042104022d35a402052f34bd0265060819070232f40828352318060234ab086521040334b3066a030533a73d0b070f12060201f801061110050201f80711010f05025b32cf01f807110e02210801080103022002021010020201f80711030401ff050c070a050201f8030421040301f807111001200601368036110b1f050131d94c018601800d0d7d0c1e090134b201802202490b0c1c0803039803041f0404039807051a02041d07015b32cf01f80708171107022d33a901f803052f33a9019202640721070301ff050d0f040334b86b0718090f12070135ad01850e2a0402018d1210301907112708022e121058111f06022d33a50601f90608131d080234a20f0e23482106032d33a901ff03052f33ab018d720819060334a20f31480f12060334a217294804052d33a901f8071110170a370900,523)) else (if page<36 then (0x71329b0e2f4005013c010135aa08385632050108100202020e30030108200202021e2003015a318c224048050240400202380802010180020603010439020034be1c11080710061307073a0b0135af7c07030e050201f80703020c30060132fe20044d07142d07015b32d101f807050c070722090130d002b118394f21060201f80703021c050201f807061b040230fd02b11809060188060330fd02b1180f72070f07032f35a30703050706035b30fd02b11801910612070201f80705030401ff03020c040301ff060b030333ab018e6a070a07060302b11801880f0210060201f807050d040332fa01f807080a050301d201ff050c010f060234b96a070807040e070201ff030e030d05022f8602e07208100906025b32cf7a027c07110e080334c90711010d0220070101f807050c111f060101f807030e131d060101990707080120060201f807140418050234860188056b07051c070301f807140d0f11060134a20f0e03206917090801039a02060105080404080414080c0102bf30a2038d15281f061d080234b96b0608070c0604010605060709061a06090133cb040e094e130606021125040c015a33e8610304050c0725090301b630871c0382480304110f1d0103380d0003af01023808020206020180030140010308047c030102a3140d21070772070140010308100202040c700301029c07050c310707056d0901400103080103022060370400,526) else (if page<37 then (0x404002023c040201018001034002023d04002f33ff0184067203030e080201fc0303060830060101fc0303090c2906015b30b655220937091f08025b5b2d31ab01f0010e09031520300718250f0101fc03030618050201fc0309030401ff03060810050233a7018a08010564030506080e0b0201fc030c0c0920060101fc01020918011f070135af01910f0719050101ff090310040301fc0318041411060136d701020702191d023c090034830101432eac049003010180010132cf301076040132ff10086e040132ff102003022eef02ea40105605017132c650030131b001d9070907030c0a4c09017c0402027e010302024003013001012f02bb2eef02eb0180250601040103022020030101cd01fe01020c13070b11090101fe011110031a06070134e46a02140505013c01023e0204030101fe0102071820060201fe011110031d0307010201012f33ff018406720311111f090201b331ab72027c0f103131021c0b045b32c90201fd0207152308035b30fd02c9170971171b02013b0b00338901022d338702022d338501800301019d329002080b1161070131d401f80d59040101d001fc020141050101807c03030301807e020401fc020121040201807f06081320060135af027a0212060a0219070a0133832b0180030233ac01043381067a030232fb4071060401019d329b096c02053a07000180390200,509) else (0x30306082b031e07080202a4161019070a150259090130f301f9261907050501991629050202180f080230fe01c03f1c080c51070132ec30140c0718034e08015d01c0112e090810164a090131ad01d00a0e030618070232ec490e1011050231d20201be02201f070a48090130a202d308030619030b0a470a0101ff030204083006013291552b030101ff03020418050201ff03020c040301ff0306030401ff0504081020060134e4056502144006000180010132e15201f807141c1278080133d90102019d31d8112b060e16070204872eea03c50e040210060920220c0602048732af080654050102043c030103f001020404380301040c02020808300301048732af0e2111220601028d173085028b3321060133ad01fe061329430603041c020208180202101020030130a103a20266040240400202023e023f0400592dd90180030101fe0105040830060134ad019d02401f15060201fe01090b2d050101fe01050418050201fe01050c040301fe0109030401ff05040810050201fe0114030335ad7d080e040335ad01880b0d2005010601f8010612050406080a09061a060101fe0111150219060101fe01020f130c11070135af7d0c120818033e080031ae01c03e0101820501018001015a3291041040050104023e0301380101020e3003015b31d902c91771030c2d080132df02ce0183030e2b06011010203d0400,513)))) else (if page<41 then (if page<39 then (0x2df3436200402021e0202041c020208180202101020030135af7c0d17040201fc0309081005020389030b0602040a070201fc0311030401ff040d07091b060101ff0c0c0a040201ff110704061a0601019c2ee902fd0920204818080134a70c066a0721060201b533a97c018304045c32fc0185730705042d33a901f9030533d801857406040435ab027e05040401fb0411030301f807050c04032f33ab01f8070a071007020199070f02020e060234a7126a07070e0c0702018d7206120917060101ff05030911050234ad01800184010b100716080101ff03150c14050103880c11030d13060135af018912140c050133d8510193030401ff140418040233846e041f11050201f708061b0708060133ef070f02101106410800048a0101338301022d338102022f32ff0202019d3291020231fb010231e60103318c2b0180030131b7057b030133ac067a030101c03f020601df200302040870070131fb146c0301030306082b0306070301c03f030204050301fd0f0729050202180802030306082b030717080201c03f030e040302a4070f1019070a0703030603052b05052d3001c00f0504270908042f30ff01c044040501c03f05030501ff030204040402a4161019070208070306051c170a071007020301050a0e1b07070401fd16290502110960080133cb0859400400,495) else (if page<40 then (0x70010310100202100802027c01031c01030c0408030101800206030110100202100c020218010308080202180103080103040404030101d127020301e0100804030501200103100103080202450400070708120f1907051d430a01018060100c030306070101d70a0f09040301d7091001080605070101e01008070302440700038a01800201019e31cf1623087f060140027e03014004020202027c030140080202020678030140100202020e0202040c0202080870030140200202021e0202041c0202081802021010600301140d021518101207020e01cf22050405050401460a012d018834a50477050233d410644004015b34b60864023e060135b2185f04040202023c030133af02910a441c08060202060202040438030131d2403302330501019e5b318b22370918070234a50477100402020e0202040c0202080802025b2d33e0450183030507022d33ab02062d33a901ff03020330070135af7c070e040235af01052ff602cf7c0c092a060101ff03050c2405016a2020410400,383) else (0x10100202100103080808030120010310020603012001031004020202020449040033d2010233a701022f33a50180030133a106122a6f050101b533950140040201b5339301053b050233a1063c1e51050132f91b213f040232f91b322e0402338c08402130050101f0080703040602060103021c0701124026131805010b060140390612070101e0180703040612060103020c070131fe01e0030d500126100909013386204039060501018a308d02d0072a10050a0306013b0c0233fc054039040301e0100f0302044807000180010110010208010202200201200102080102021002016020020270010310100202100802027e0208030101800103200103100404030110100202100e020231cf01e35d3d040318010308080202180103080103020602470400018060100e010504460800018001012d31f102bc0324293b24080134b9063107440502100102080102042002010b040c0411050120010208010204100201602008450400,363))) else (if page<42 then (0x181b03d12e040101f00c03091805011802ec019a14040101e01c0303060806012d33ba100183040233fa010433cd027e024c050001800101181b02d1018d22050120010120010204010202100201602004030101f00c03030160200202700103101002020c0202030101f00e020201fc02014b0400018001012d35a8020334e501045b34b8720303432f1003022d35b0020334e57a02032f34bd027304030808020201e333d7060180040333f60f0203038c07080120050133c8160a08711f060110010308021e030110010308041c030101f708060a040201f807030f061806011010020231d101fb0735095706032f34b43203031808020231cd02912a60040406022eea01ce7c73222c02070233d413018603035b34d002045b34ce1f03035b34e60204348e070110040102d32e901b02e05b28100f080101f80712060a050220010308020e03013680361c0d040120010308040c03011b02d10189030330891b5101f94050060331fa01e30d501d2006020818020231a301e10f186305031b03d1191008490600,393) else (if page<43 then (0x101002021c01030c040180030110027e0301200103100103040878030101cb04111c03094707012001031001030440020208384003012e52020201ad4f032e04010c0420030110010304081803016001031010020233af01fc0f0c295b06031c041003015b34a70c76011d0f070120010304020e030120010304080803012d31cd01e010143c1d200802600103041c020210100202700103100103040c04030101806304180a0806022001031002024d0400181b02d101ae040133fa010233d101022d33cf0180030101e10f070503047d070102c50f080403057c07012d31cf01e0100c06060301e0100c03030678070101e00b060b0309294f08012d31cf01db150c061d1c080231fc01e10a44040331fa0201de100216270c0802121b033004084507012d31cf4001a01c0606181c440a0101e0100c03033e060201e41b020502850808080403053c080231fa0201de10021606030201de10020d050401e0100c0309050301e0100f030501e01c020601f00c03030638060201e7090c03041c21070202af0c0a0c03091f1940090102c5080403053d060201e0100f09393f06010f0c031d100f05053b4c0a00,430) else (0x2004020202020c030101800103200802020206020204040851040001f00f03020418060130f0018048180718030e08010180601f0302040850080003af0102101002021e01030e020180030120010310047c0301200103100103020878030120010310010302404003010e022003011001030208180301600103101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e0105047807010b0d0601070109304809015c2c339b070b04060c0f121113450d0101e0100e01053c060231a902af100414050331f801e0100e0a050301e0100e0109050301ed060b010207060301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22400a0101cf0e10110144060202bf080601073d3d070101f00e01054102060233bc061103080e01050416100f0901390a011a043c2122050101f00e010918050101e01e010504084e070003b20102039a010202fd01804d0300,388))))))) else (if page<66 then (if page<55 then (if page<49 then (if page<46 then (if page<45 then (0x1c04080301060101018219d60209018219d52002085806021e09021c010233c801890d120402180802020404020102550200349e01022d33f502022d33f3018003012d33e8086124050104030b0103120601039c0105039801050394010503910105038d010503880403111005015b34c81e030303910d11020b0501359c01022d34f102023499018502022f33ce180801830502349e01045b33f302042f33f1027e04022f319702b10d0102070702070f43300d0201e134e40f0302329401e01f0908032d013f0a0a0235c601035b34ef02035b34ed020302e015027a0403358f01045d34b439030303a6010403a30104039e0104039b0104039701040393010418040242201806035d33e701800604025407000180010130b71b02d12e5b050230b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a30467030233f83e2f0302602002025b31dd01e0100f0a16070310101003010180010320020e0301181b03d11d04020180040c510400,381) else (0x2f3493067a065a06000180010108021e03010804020202021c030130bc02ba0d2d13090d2317090108100202020e0202040c10030101b52eef0383303705026020020234817a02032f34b40204308a01e0180d1a050308180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f04025b34ce020433f61807015905002d2ec5018003013383051b363b05012f8602b2771039050133832e23571905012d5b34a22068040b1208012e2360030201f807030e040233d701800806571f020802100a012f2ec1047c040232f3710b071d045807000180010106022003011c01d201f906051d06011c0101080103021010030101f8071101060a06011801021e020803010401011e0102180802020602570300349c01022d33f302022d33f10180030135cd69020235c838020335e818361c040101e333cf01800e14050101f806011110050132f37c150a0b05015b34cc1c040756060001800101080102042002011e01011010020135aa0838560a0c06011808550300,386)) else (if page<47 then (0x1ff0302040810060134c45a1b0b040135a90f0829490602060a090106045a1c040435c00a6e080402046008000180010102041c0301040418030102100202040c02020808100301602002022d01cb31f80f0b1e07030f090401cd30b201e01e0a050a080803021e025f040001fe01050408105e07000180010159328101a30455030c1420090104021e030104080202020618030104100202020e02020808100301602002022d01f9308601e01c0c06052d31ff01e01c0309031408032d01f931e105230305090b0903041c0403011c03eb0202018001032002025d040032e102c9087f0618060135af7c06030301fc03030e10050135af7c150f5c05002d34ee02012f8503f00201018001012eef039060030130a302da40084e05012f33ce20403e05017c04020202022003011801011c01021e020403011e01021c04020202025b0300022d5a34c704022d349d02022d349b02022d349901800301210d0b186e050135ee010333de5639030101d001fc020401807c02012105012f35831e621e050102e0150261190501022d358918740c06012d43328f0629110709070f0307070f090710012f3495067a065a0600,433) else (if page<48 then (0x6c01d00b08090304020734330b0120031f0204063207012a01b607090f05061f090f0a0202e022022a0d092607012d018834a5047720060102010301f92f8501eb482d0b172b150901021c0d0135ab027b08040202060202040418030134b82a0a36040330a402d11e1b050408101f100a02020e0202040c02020808100301048931e1043d0403028e33ac04402d150a070108650a17096106001c03ea020134c001022d349702022d349502025b33e902025b33e70202338f010234af01035d33d413018004012905110179050101e01f030204087007015b33ef02045b33ed011069050101e01f03020438060201e01f020603010d0b03020c070301e01f0306040401e01f05030501ff030204083006020705050806052407021404060b0708214008015b31e901e01f09040430013f0a0102ad0c130903080c243d090101e01f06030835060246019a1f07020902131a050a0201e01f03060833023b08015b33ed01403905011503020401070a260a360a015d33e74d33040102a80e11090404300905320a0101e01f0903082d0f31080101ff03063803020a02022d0a015b31e920281001971009201803040e2b0e010703090804291807020505073106112807015b33ca2304120c180712090201a001901f090f19100f08035001901f090f1913020a0a270b0134c20103135a26030130fc02d30e0a6818060134c201035d33e76d030234f00667030234c45a1313040132eb0e32490810600700,542) else (0x80102041002010e0101048931c5080854080c07012d31ab01f00f0a0631331009020801020c040803010601015b32b301f0153b371007026f19e802077119e7086806020e07020c010208080202040402010265020034e8010234c101022d34bf02022d34bd018003012d34b640310a0e060103860d01020b0501339e427d06040135e601022d35bd02022d35bb020234dd018d02023384018502022f34bd02042f34bb027e04022f34b00840430502318b075e20040231d901801203023485010333df010433d409018003035b34bf7a030334b90140310e050303a6010403a20104039f0104039b0104039701040393010434b9780204080402720805035d34b10c740604026408000386010202ea0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c02020808700301019901020b0105020207220f4f0c01023e0202043c02020838020210304003011c193401fd01020c063b120538610d00,368)))) else (if page<52 then (if page<50 then (0x5935b702012d34e702022d34e502022d34e30180030134b10107018934af0801403106080801358a010434e101042f34df02042f34dd02042d358b02067a05025d34b701202039060234a908067204035d31f102be0801403108080234b108012057050334b10801710602066a08000180010108020e03010804020202020c030101e532fa2b5704022d35aa02032d35a802032f34bd026b04030808080301100206030110040202020204030133d70b521a0f0502038c070107016906006f2ee50202592ee3018068040035be010101b733d4018c03010180010106021003010c01015b33d90180030234a9080672080906010801020e020803010401010e01020808020206026703005935bb02012d01b634e1030101e333d4018d030134e601022d34bf02022d34bd02022d34bb018003015b34b20701206306010d6e08030234ab0e6f060f05012d32ab01ff101117500407090133e25229030203ac31d90e720e05022f35aa020434b971040b046606000180010101e532aa01bb41030a131b080101e333dd01403113060133da01fc06021c204710650900,411) else (if page<51 then (0x5d34b42003010801010401010273020001e134d50201358d01022d358b02022d35890180030102983f0402142404081e09012f3583018003023585067a03022d34ba4031040232cd02b00e0a0707041e261a0a02338101fc0608064f21070332d902a401090b11033c1f090334fd0106050911033c021d0406720d000180010133b5170d22040102020c030132ad181b02ff4b080602020602020404020235b07a0602087106002d34e102022d34df02025b010334b301025b34b1020201e333d7018003015b34b9014039050131d70e2a0a171a16070132eb0e122049050202be30cf02b4561b0502052a0a39020408070101b732eb404906027007000180010102040c0301040408030101e32d33ba02402e0602020e026f04000180010104020e030104080202020608030101e32d31ff01bb41030a220802040c0403011002026d04003481010133d30101019d32e6020132d001012f34b0018803010180010133d010205e04017132a30241040132ff10083e040133e3010232c620020104b431f0020233dc0c1b0301100101080101040101026b0200,409) else (0x1fe01212040050102ff330d103505011b6b01e01f05043813137a0a00018001013384551a03011c03c902025b328602b333170d1208080102020479040035b00102358701022d3585020234ab0102018934a90180030101b633cf067a040101e3319702b00a02030732080233b2010632ab01f80d1b040332a601fd0c0307122040080134a3030a03181c040c34090134a301021211051e1b01230a01338701f80d12482106013585010431d90e57030230f9124315040231d049020403da31df3a170d1b060132822901f80a1c02021e261a0a0134a30e08120f12070721100a0132b101980102120a200325090301e3328601e70121180712080234ff0d12291807050d0f090134a30312110614041e0c14060b0132a702912a4504022d35be020634b8010633de2a0a3902047807000180010132c401b11e01c0171810120e090202060277040001ad01bc040803040313130703760c000180010134fe023e030234fe10304c04012f358306750805010402060301040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135d9010135ad010134ff010134d6010101e301025b01022d34d4020133fc0101018001012f34b8780301018933e17303012e35a267030103dd2ed8039146730500,478))) else (if page<53 then (0x1e0100807040201e0100e030301f008060141050101c0300807040201c0380601210501038215020101c0201807040201c0201e030301c038020401e01806011105013f050507100109040c09011c110803062d34da1207070906041e190703060e010b080102f9080703020c08070202df100e0109060a070101c020100f040201c0201e030301c030020401e0100e0109050131be0102039f0103039b01030397010303930103038f0103038b0804030101c020100f040201c02018030301c030020401e0100807030501020d23080709020302110201860c00018001012d35ab066d0a0181060030810180020131d302040539040e280180090001807f020035ad01022d35ab01807e04000180010101ff413b027d050035af01022d35ad018003012d33ad01fc0c092f060233af01fc0d261140060133af01fc0d024431060133af01fc0d12251f210701338702a40d261f131f0701338f029c0d262d07030e0c090135d8010435ab027e027c05000384010202ec010202cf01020202018003010240400301018119d60205018319d504027c0406017c01030202027b040001fc020121600501181b02ff52040101fc020141040201fc032120407a0600,448) else (if page<54 then (0x1c020020501af18191004041c140c0309040f07030c018f20310b05030c08030289083007080505070104010102b30806015e05023e0102221ab60203221ab50203202002021e0102300103101002020e01022d1ac602042f1ac5040c0402380103180103080802020602020101b7010901a70802040c040b07032d2f2d31ff01e010060501c1030b020807060301e0100801064106027501a8070708021007050106120f28050401910e0121160a06042d32fb01c0300405319601e704050807060301f107030421050201c0310e051c05020a3505040107070901170a022202af11010f3f06035b32af01b70723170707030703021a040803020c0e021e1a070502d7021e0218050501b5338310110f02080703060502110d0201e11707050c050201e019060533050330a201b101dc1d040401af121f03052f8501bb019f2404062f8501bb01c0031d05052eea1b516a018f1030110805018d0401a229040d100f0803141104080703090c080302ca4603071001030b0803308d02d70208319501cf0a201005050a01b60a20030d050a080316121703070710070809031001d010080a0706032e07090b020f05050f08071b08080806080c02319601f00807180207070211190e0703060111080312200601060b06035602eb0e0109100604029f1e170b180601020708060b0205170303010d040101870900359a010103ac318b6501860400,520) else (0x29e18290e011e060232c503020c1005042d01e332be071f022f07032fd81b4f01fd020903090c20130b0301c0013707040301f10a0418040202ac03300f09150602380197110718050508080613040602bc010838019f091004063801a807090f05053801ab0d0b04191007030f05230305190f20030433ab04060e0404190f02060d0b041907090f070201c31a0a18040301c0200709010e0602028809100f19130603019f1034100403019f241d0305043401ac0c04040719100904018d01a63003070907030c09022d02e303180404038907030e0901030b08020c0804030c0a1507030a01b60d040f0a10050a0902510291100f30050301af121f17040302d90820030508060a201110060402e120070907050302ca3f0502030710010609030185019f07180439060401d70a1a03040802a9092a190b04070302ca460307110303070331e80e0209060f021d0209031a1f050108050202e02902030517030403050a0b0138010201c03806010523060220200202180102300103101002020801023e01031e01030e0208030101c0200717011106020b029d07050c140e0a04060c02080e0e020e2306070b05021e190713040302b62611070c040308080201af181910040401c02007090f05030c2808030507080703200b020702b63707040507030503070a0101c9040b18090f03010609013801a81b04050330050501870a00,516))))) else (if page<60 then (if page<57 then (if page<56 then (0x1c0350a050c07060201c00f1107170118070101c020020501c007191e01051307015b319702bc0c0c02020f052b0a02019f180c1428050201f107030410050201f10707050b050201c80718013905030185019f071804360603019f243503036001980711102006041c0c110c180503019f30020501b718020501cf1811030501c00f1203041e01a201370717060302c9310e030402fa010602ee010633941702080406380707070404121e0307020509070301b718240507050201b7182903040609060b1e050401c227200117010607020a07070507040602041724030112060130010220200202100102380103180802023e01031e010306021003010711010f1a07060401b718290601051c070201b001c33c03044902b304022d0e060301b001c03f0509050301f9070f02101a070707130a02029e152c070e040f070218070804111f06031f0804111b05040804240804030f07010185019f07183a0504019f2237030407111335040407050a21040501b201bf1029040401c02018030401e10e090705050202a937040c0c0703020d09010c010131c401b60a1f12070717080201ff0a0e0a07052b0703019801a618022f0907070b090101e010090604031b01830401ca22040807040401ec0405030338070202aa0e3a081e0a01870700,482) else (0x20b01091820060501c31d100f040301c30429030c05030401ab02020829060602ec01070291040c040b050301d6070d130a150a070302f40403090403080306090101c020100f04031907100502050305080201c0201f030401c030020501e0100f03042c0b05030c05040c141c0309030302040901210612060e050201c0300f0603050101a701073011031c0702318e0d1a0a0e0a0e070201880a00018419d40201018419d3020110100202180103080802021e01032419d202052419d1041c04030e010306024003015501d6010709090f070301e0100807053d060102a40b071e12050202aa110601210f30070101cf10190601052b070102b6010702af050901211728070102bd1008071905032001c01807051406032d32fb01df03052d34ad08071e050501c31c110804030e110110040508020e02080712070709022601ca0f071008071b0509022d32f901b7390b0422070120010201e0100f051d05023010020238010308080202221ab60203221ab502033e01030e0103060220030102ba0503071e23060234a307070404060c0f12110a022d32f901df030508020e0208071907031f0a0101c0300807051d060102ba1509011127060201b001c33203040c12200a180502010c15270e0a1801870800,470)) else (if page<58 then (0x1e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e300701018101d0140d2f0502061b0f031d050231f002d6020807110f070202a501075001a8071110050407140d280403029101030309040b07040291010f0807190603018801b60802310504019f082112070721070101a708120807031f1f080108062a030401b7280818040301c0010507060b380404060b10030503110d280404061b0f1904042d34a10721210707031e090101c030080705050201c0300f030401f0080703021c0601182703020c07050418090101d9080106050913070132d801e00e0b06052b070201e1061206031d06035001af12062011071008021b6b1801ce120703021303260b03019801a60a0e020807111807110b01321404030a04100701050304030e0504029c0312131c041f070301a201b20e310e030d070301c0010507061b3804041807080429050434a3070708021021170804029c3f030e1007060301d72404030302e9600301030e060138060107070310010d090101c020180705050201c0201f030401e0180703020c0601590201e10d0f0d042508020d0f0d04080716070233b50e090d040201f807060b04010198019f05020a0e112907070a0b0101e007090f040401b1040c040b03350702019101ac142803050f070231d527074d40018f21090f0702130c0a0e030283111e0f0109050702300b04090303060309090131b71317240301030402080a01019f2808210404019f1031030501c020100f030601880700,562) else (if page<59 then (0x2b82b0c091b050101051923040c020c0105040c0c0102be1e1903040289180705140717070202c91f19070314060202c9300206080403210407090c0318090c080705120a0202bc1d3807040301e92018030407060202d9010701e9010701c52018030502fa0e0907050208070102b329070920050202d9081808100708070801070c02ab08010526040a0406180c0202ca0711101a011d010909032d02df041a01030608080202b329030d120207050304018a0b0010100202180103080840030108023e03012001031001030804020202023c030120200202380820030108021e03014001030804020202021c03011030020220100202380810030140020e03014004020202020c030108380202202002022001030818020230010310100202300103100808030102b30806011f2018070201c02010080705012001031002060301400103200402020202040301019710102026020189070002b201060401d10b100f050301cf14100c04030198070812040501e0100807040301e70c08030401e010090204050301b1040c040803033e01880900,406) else (0x1c0201c03040d3807030603030e080103121e2d040401c020020501c11f1c0309050201c0201f030401e01c03030608060101c020010f010e05070101c007190718050301c020100f040301e0070907080302018c080033e10101019d32c6020132b0010101fc02017004016001014001010105041802011d330801300101240101220101019f1e2a030301bd0327030334a307180a20180602019f1e301214050101bb05201f0402019f340205061d1e01021206011001010105041b2418060301be40020401e0071701060e060102bc23081601070d070101e01e01090b050101c0201f09090501080101019f10410303019f1031030401c020020401c7010501af1819100f050234c12a071001020c070201cf0828080706060104010102018b020002bb0729070927060113029d0e0107021807052d01f00f0901170313080313029d0e01071d040f0a260a0102b329040f04022101fd020903070e200e240a0102ba2902080b050202c7010502c2010502bf010502ba010502b7010502b3300c0222050101e130f6028f210807020f080202bb010602ac07300908050201e130be02e81108071f070107062a1907050301cd022e02080205031c018a0a00,449)))) else (if page<63 then (if page<61 then (0x2b2010602af30020502b80a290e010918070101c0201e01050c060101c0201e010905022d02bf043a010306070201c0201f030401c03e020501e01e0105040806010183019f0d1e161e010904040a01141d0b05030c03018e0800101002021b02d1092004031c01030c0440030120010310023e030120010310010304080202020638030170018c030c060a312308014001021001020420020101c00b10081c05010818020110300202201002023c0410030101c020100f040101bb0c2406040240010320010302b13c060510050304020e0301400802020206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101a11f3c030201c0201c030201c030020301e010020301e7090c030401400103200103100202018d04007e01e0110b0309060201e0100c03030638070102c5010602c0010602bd010602b8010602b5010602b0300c030918060101c007191c03050201ae0201e01505020111018c0900,371) else (if page<62 then (0x328302ec12020705060101b7181118070503070102e60304080c52060202b32c011d040407030507091808030618010c0c0201cf2d020401ef0d030a0402019c0c09012d0a031108030f02050202161602090303050404090f0231eb3c10030301ef090706020501062219070314010191080001e0100f03023c060101e0100f0306050201e0100f05040301e01f020501f00f03020438060101c0300f03021c060101c0300f0306050201c0300f05040301c03f020501f00f03020418060102ea32f91b3711050101c0201f03020c060101c0201f09040201c03f020501e01f0302040806011c0103071101020408031c0407110303010306090102e0100c03030604070102e21b010c040202bb20190f040302d82008070603019007001e01030e0240030120010310010302043c03012008380301400102100102022002010818020140010320010302040c030120080202040408030120200202201e020230010310100202300103100e02030101c020100e01018f060001e015020701053c070101b001e01e030501b001f0020601e0100e01050438070102b20e33030502c3010602be010602bb010602b6300e010918018e0700,439) else (0x2af180110300706010b02a60417060402040e300a020f02ab041404060b032d03040b010284010701c80e113a070502019208001b02cc020c20050210010301f00f03020310060202b8050a100840060120010310023e03012001031004020202023c030102ee050a1008053b0701200103100802020206020204043803017e0201de10020d030633090101ff060a20300501050407200302042708012020020232fd0103018731fa0203301020030101f0030c091b1d1f070140010310021e030101f00f03060734060201f0030c091f1c060240010310041c03014001031008020207110106090f1907080202060202040418030102b10d0208201917070131ef400202103002022f85038a020320200202200103101010030101f00f09011304071907090f0b0140010320020e0301400103200402021c0308042905031c030809081c030c080101d70907110f0a10050a090101e71803022b050201c00f300302041f070201fb04030d040232af0103400103200802020206020204010301ae0201db120f0104070202ed060a0303050201c0201906020801910700,414))) else (if page<64 then (0x2eb33cb02023384470e030131d4019f3d1c0402029e020c0901300603029e0e09012d03170702070f020201290c070403090c02012d08070401152e0507070907020a380205070a0607020c360204080c040d0801019f1e231f04024001a01e221e0503030b10230f0f060302df0d0809010c0601030411071808240702019f1c020403120a41040302a51c241c04031001d00b0809050302bd38050f08030a070108010101c00f20100402019f18020411030441040302ad01064001a01828040401c020020401b718111804031f190705040706070133d40102762840018806090306100f032e050d0104010102019302002d31b7020102a407110701470601040b040c0444060102b11805060402029d01140d040105070202be010502bb010502b6010502b3010502af010502ab18040242050102b70718030402af110701103706012d32fa01a907070a0e0220090202b007070a0707041e08020b02a50703040810070402b70302020a0e111126090102b007070a0e050502b007070a0707022001250a012e308d02c91f19050330bb02c91f1207071707010806031f08180603061b0719070314070102a20d130b0403029d01060e110635070202d10806121d1309010d0901232001de01051a06040216200c0c0101f90309020c0c0429100b0a0102b70718030402ab11070140050202be180110300701920700,511) else (if page<65 then (0x2c841020302dd010402d9010402d4010402d1010402cd010402c83804030202c83306030305014001030802020301524201bd030e3111100101950a0002bc010602b9010602b4010602b1010602ad010602a81804031130060102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e10060101990f06030d120d1c08036a4402019a1f0504081103021a0c0301bb14200d0309060101c020020501cf111c030306060101c0201807030201940700358d01015b34b6020101e301025b34b402012d0291020201e333d9020160010132ef04184e040148010144010142010133ce0f012036050101fe014127040102b80429030302a103180920042507012e010202a93c08240401200101019a03040707092407061d0a0103030503092a07081c090133be1b0201020c0c29040f0602029e1533030303041230040302c7022b060e050202b00302022a04080205160a01029030e03b0f02b301201110150a0133841f2203023384400114040101b71830030301b001c03e011105027301c00c32010b0613080102a4182d14040202a5043c05131101930700,420) else (0x1e01f020501f80703020c30060102b93807030e10060102ae37041408050201c0201f030204019807002001020801020240020110300201380820030140010308041c030140010308100202040c1003012020020233b50103200103081802023e02080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806010197060002ba010602b7010602b2010602af010602aa010602a718020507030e0a06011130080101050418060111082809014201b607031e1a0711080201c0380601050c0602080708012b07050903100a0102b30428070e03010f080102a7050901070801112008080b0101050c0d23050501c0201e010504060102b7031807112d06020711133507050202cb281703210503221a02010306120102040301960c0060010108010204400201103002012801012401011e01011001013801023c0408030140010304020603013c010238080202040401950300,360)))))) else (if page<77 then (if page<71 then (if page<68 then (if page<67 then (0x1c0402023c01031c0202030101b001c0201e040201b001e0020401c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c02011130060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d020109180701221d030608110203019a090001f807030213050202b7030401070948070134910103180802025b33e6070140050120010308023e030120010308043c030101f80703052805023499010320010308010334c601045b33ef020401b5339301100402020e0202040c30030132d801e00e0a07052b070101fb04031520050201ff0305280828060140010208200201021e02010201f6020104180b150b1d0a01070503062211081708011010020101c01f1907030d060131ef40020208380202202002022018020233ab1010080401400103200206030131d902cd041820240602018b0201c03d0502040602110a02400103200404030101b90720190602060101bb061f1f03010199070001e0180703023c060101e01807113001980600,388) else (0x20010304023e03015b33e8040739050101fc0303250402200103040838030101fc03121e040220010304100202020e0202080830030102b11c0308042c060103031e04031127070101ff120a202405014001020420020101ff1216191f050103901e020101fc03181028050210100201202004030103120a0704021321080260019c03091f280d070201bb06200304018101c11d03160503070103ac01022001030202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a8010602a53c03030e1006012eae03ad02019c04006d01fe0160040120010201fc031111040201fc030c0c0a0502040102024002015b33ec04033b050110010202af1c020930050101fe01091b040301fe01180c1d230601400102040102022002010818020101b90719071906060120200202201c020201fe01144a04033e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a5204033c0402019b0400,391)) else (if page<69 then (0x40021e03014004020202021c030140100202020e0202040c020208081001a1040001e01f03020408300701018b01c31c2003060602018b01c03f0302040602018b01c03f060318060104111017030e06020703021c1703020c0802018b01c03f03051b02da060a20050501c0011f1f05050401c03f02060f06032704060306071808030204080902060e13170a07100701040708012805052d34a6042117030e070909011a02b1010b1f14050202140401a00c001e0240030102f0010220010302043c0301200103020838030120010302100202040c0202080830030101e0110806050429070101e00502170128060102ea2102023e0220030102041c030101fe01060e3405024001030208180301018b01c03f05040811070140010302100202080810030133ab02130d040120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe0105040830060101e31c09080f210601083801be01070d15160a090201c03e01050418060101c03e01050c050201c03f020501fe0105040810019e070001fc0309080b050201fc03120a4405011c0440030101fc030c0c093f060102f03e019d0300,441) else (if page<70 then (0x2a609050a1e0320070102ba0e0118061a09070102a3030e102805030711101b0d050302b30802022e0807070201b70a2f0b040301c0300803040301a6070034fb01015001010801020440020120010201f00c020301f8040320040101ff110709171c060118010114010101f8010611311206010e010102b00d23100c0501400102380102040802010c1ad802020c1ad702023c0102380802020404020102b445020202cd010402c8010402c5010402c1010402bd010402b8380403040140010308020201a5040002bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c18080102cc010602bc0c041904060e070102b00c0305070c10190c0901010e09181908060301c0300107010605070101b70927090f050301c0300807030201a4070002be32f952030120023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c020208083003012f8502ea020320202001a10400,368) else (0x1f8070315040301ff03021318050202c007100c20050101f708062a04020c030507150c031808012e30c1028a02280f11070133b301024001020810020101fd070f040e200f070132ab01f807070812210702020e02016f31e0400302083802026f329002033010020233ab0104019d329007090402300808030101f00f062204030c030c180419060201f10711010609171108025001a8070a07012f0807090101f00f0302073606027d19d202037f19d1020340010310020603017d19d202037f19d102034001031004020201c0012f0107030401a9080001f0080703023c060101f0080721040201f00807031e050201f00f020501f80703021c20060101c0300f03020401a807001001020801020240020120200201380810030140010308040c0301400102100102300802020208020130100202300e02023801030808020231990103380103080602030101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a7080601212001a60700,375)))) else (if page<74 then (if page<72 then (0x100103042002020818200301400102300102041002010e01013c010237199202053919910208360502301002020c04020101f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101f00c020401f9030321040201f00f020401fc03091820050102a1030a0334050202b30a17101010060133ab02080b0401339001026f32a3020201f72eac039d03022f851a02c73c040202d90804020e0226070233b20103019d32970c0201ac050002b007030202084107012d34aa02032d34a81003022d34b00203080802025b34aa0f030334aa070803035b34b2020402be010502ab01070140050110010308023e03014519d202034719d1020310010308043c030101e5020809073006012d2f2d31cf01f80706032d32ab01f8010605032d32ab01f8030421060201ff03020c10050201f807140d2f050131d101f8070f12012e07012d34ba02032d34b8020310010308010334b1010502be010502b7010502ab0801200402021e0202041c2001a90400,383) else (if page<73 then (0x21e0202041c02020818200301018731ca0203103010030140020e03014004020202020c030102060801b1040001f00f030204050201f00f060338050101f10608050537060101f00f03021c050201f00f061b04025b32b301f1020c09060301f00f0306040301f00f05030401ff030204040302aa010832b301f001020b01070218090201f00f050517050201060809010f082008010c060a14040201ff05040118021d07017601f0060903061f070201f00f0302071c060201f00f0a1806050201f00f0c18041901b00700441a940202441a9302020e024003013c01011001030208380301100103022002020818200301300102551a820204571a814003033e021003010c010101ff050108040301fe010504053a060240010302080803013e0102301002020e0201af030001f00e010938050101f00e0121040201f00f020401fe010918200501019d3290040f04016f32c30c030101c03e0105040801ae07006f32d202010c044003013e010101fc0303150402100103040838030101fc030903152f060101f00f0306182301ad0700,402) else (0x1f80705030401ff03020c040331d101f801060f0210070201f80711030d20060101f90605130a1f060101f80711070c050201f807031e031d060101f80703022b050202b00703040809060301f10707080405060301f80714041811060101ff0819030c080901b80800060240030101f80304030e31060108010302103003012d32ab01f80711050332ab01f8070708021021080108010302200202101020030101ff140e0e12050101ff06020402040e2a04020106050913170a0701083802023e0208030101fe0105011b20060202040b10061a060201fe01051c0719060201fe0105012a1107070140010302040403014c0401fb030b0a26070309014001020802020101f80705130a1f0101b7080003b1010101f806011130050101f8060121040201f807020401fe0111102001b606004201014001012501f8070315072707010a010140010204080201380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002c950020110023e03011004020202023c03011008020202060202040438030110202001b10400,408))) else (if page<75 then (0x1fd07050306130f0901c0090002043c030102080202040438030102100202040c0202080830030102200202041c0202081802021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a080101fe01141419050132a401fe01140a0d1601be080004023e0301380101020e300301021e2003013c04020140020201bd040001fc0303060830060101fc03030e0729060101fc0303011d050201fc03030618050201fc0309030401ff03060810050201ff040d030401ff0405080b0520070101fc031216040201fc0303190c19060101ff090310141106011401eb0a0a0d03110c01bc09002f850102432eac03900301020240030130010102f001020401030220020201fc03110b0620060102f520080e04013c01023e02040301040201bb03006d01fc03030301fc0201212005014e0201fc01040d2b0701ba09003c0101020e300301021e02021010200301380802010401b902002501f807030202010732090101f80703020c30060101f80703021c050201f807061b04022d2f2d31cf01f80711102001b80a00,429) else (if page<76 then (0x100802021e01030e02080301200103100404030110100202100e020218010308080202180103080103020602030101e01008060101c706001001020801020420020120010208010204100201181b02d129040201d31008080c050110100202100802021c01030c0408030101e00711030201e01008070401200103100206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c504007e01e0100c030306070101e0100807030201c4070002023c0301020602020404380301020e0202040c0202080830030101ff040e2a0401021e0202041c020208180202101020030101fc030315091b060101fb04031e17050101dd041e0504080d01c10800038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c00700,331) else (0x100103040c04030101f00f05040118060220010310020201cd0400181b02d12e040101f00c030918050102a4030a070c14060101e01c0303060801cc070020010120010204010202100201101004030101f00c030301101002020c0103020202030101f00e020201fc020101cb040034d301032d34aa1003022d34b202032d34b002030808020234aa0708030302be010502ab01070120050110010308021e030110010308041c030101ff0305101805012d33ce20030210100202180802025b33d01f03035b33e8070110050120010308020e030120010308040c030102ec092003020818020210100202100103080808030120010310020603012001031004020202020401c9040001f0080703021c060101d00d0502080514070101e0180703020c060101e0100f03020401c807001001020801020220020101ed12060a1805012001020801020210020110100801c70400,339))))) else (if page<83 then (if page<80 then (if page<78 then (0x60201d7030001f80601111001d60600080102042002011e0101101002011801021c040803010601011c010218080202040402010201d5020002b4010502b0010502ac010502a50403111005012d33f302025b33ef02035b33ed040201d405000390010210021e03011004020202021c030110080202020602020404180301101010030103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f030204050201f00f06031801d006000e0220030110010302081803011e0210030120010302040c03012001030208080301021e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c04200301100103040818030101fc03030e0b140601101002021c0410030120010304020e03012001030408080301041c020210100401cd0400,316) else (if page<79 then (0x2b3010402af010402ab08040201e4050002021c0301020602020404180301020e0202040c020208081001e104001c02ea020101ff030204081001e0070002041c030102080202040418030102100202040c0202080810030101f8060111070501021e0201df040001fe010504081001de070004021e0301020618030104100202020e100301041c04030120020201dd040001fc03030e1001dc060001e133ec020131a901022f85010203ab0103432eac02f0030102022003011801011c01021e020403011e01021c040202020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c100301081808030120020603012004020202020403015b33d018070101d9060001f807030e1005015201ff050c010f01d8070006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080201d70400,352) else (0x2020c03010206020204040801f1040002040c0301020802020404080301121ac60203121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed040034ba01013381010132d3010132960101019d31e6020131d001015b03db30de03011001010801010401010201eb020034e901ea020008020e03010804020202020c0301080808030110020603011004020202020403015b34aa08030302b7010502a40701070101e9060006021003010c01010801020e020803010401010e010208080202060201e703005b34b6040301e60500080102041002010e01010801020c040803010601010c010208080202040402010201e5020034a40d01020b050134e601022d34bd02022d34bb02022d5c01b532fa0c05025b34b9020334b1010402be010402ba010402b708040201e40500,311))) else (if page<81 then (0x1ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d020002900101028801010284010101ff010101fb0289020002020201fb040002020401f90400020404030102060201f7040004020603010404020108020201f5040035b5010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f302002d01b633d501f20400,291) else (if page<82 then (0x1c1010101be02c7020001d0010101cc010101c8010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001da010101d5010101d1010101cd010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101f1010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef029d0200,278) else (0x1ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b9010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c602c70200,278)))) else (if page<86 then (if page<84 then (0x1a4010101a00101019c0101019701010193038902000197010101930101018f0101018b01010187010101830381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a9010101a5010101a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af02e90200,278) else (if page<85 then (0x18001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a010101910101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c01010197010101940101018f038d020001a803890200,270) else (0x5301014b03d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015e01015901015601015203cb02006701016401016001015c01015701015303c902006901016601016201015e01015901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501016101015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b1020001880101018303a90200,219))) else (if page<87 then (0x2203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501013101012e03ef02004301013f01013c01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005101014e01014901014501014101013e03df02005301015001014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015803d10200,216) else (if page<88 then (0x2b36cf02002b36a50200018701015901012b01010236a3020002018702012b36a102002b35f702002b35f502005f35f202005901012b35c902005901012b35c702002b359d02002b359b020002bb0101029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd020003820101019b01012b33d1020001b301014301011533bb02001533a502002d33a302002b32f902002b32f702002b2ff10200152df702001804e702002d2ff404cb03003504ca02002f01012701012301011f01011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012603fb0200,268) else (0x2b37ab02002b36ff02002b36fd02002b36d302002b36d10200,25)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809).symm
def seedValue (i : Nat) : Nat := bankIn (if i<5637 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<5637, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨665,0xd3603a014e093,70,0x80a92b32002572cadf95192a3040885bf025f1a34315451088ad19b61a04a45146b25922030b020ca407ca0f441ea8cf319d40e5c7f402991eec45989db0bed18984f18427925a2310461c8028a37200c46408c886a81fbe3f8081093f12bb65774af190941fc425ac3e807cc13384b1485c8feb2bde4078afd901c242c40347ff0cfb⟩,
⟨4101,0x1a6c0740394152093,61,0xae5122e22b456c8d1a2438488491814f4180c58109648fe51a2c33cc639951c20023fa01e883d52a8054f49db0bed2b5e0e5c8a6884f24b445ec6138f7622cc40489e50c43203640849f88c902bb65774af190941fc425ac3ff07ec0f984b144ce10b91fd64078afd901c201a3ff867d8299⟩,
⟨2316,0x34d819807402d8152093,71,0x6f4000843d0a4000b42ec05b11a34444890b912f22e015bc8a68c422ab25504a9495b22460512c90f160419480f546798cea072e203014d0c0618183fa47ba890c1c963f949f882ce2bb65774af190941fc425ac3ff07ec0fba1f4031687cc258a267080f15fb23e240347ff0cfb05324f186169005203840844278bed276c496885c8feb⟩,
⟨3306,0x34d82300fc07d83e01c60e003c41d00e706402d814a093,27,0x461492c0d3d22e24d446031217246044bc90f12c91b8e406084a0fe2258a1ff83e6100d1ffc0a645f693b624b442e47f59170⟩,
⟨2316,0x1a6c07402d8152093,44,0x24fe429c9650c7319d40f541cb91771d204534736908f2ab056f4ad8153f2b665580a8e951c2a36546048613b624b426709f88c902bb65774af190941fc44b1485c8feb0ffc1f3067d8299278c401480e1021⟩,
⟨3306,0x34d8101070824c0f0070,9,0xc7325924b2881092c521723fac9f88c90⟩,
⟨4102,0xd3603e41ce0bc05b82a4140093,9,0x7fc2a3a49c07fe92c521723facaf187cc⟩,
⟨2316,0xd3603a0152093,43,0x16c47fa05bb2b2254b096812cf1fce31cc679900619d40f441cb8e9013c839308f40ce7195c243061693c6200a40844ce13f11920576caee95e321283f8896290b91fd61f30afd901c23e240347ff0cfb⟩,
⟨1467,0x1a6c07883a016e093,34,0x7fa05b12b2254b02dd8fe725a04b3c9670ce621283f88afd87d523d047c480692c5185a404880e102119d4339caf18ffe0fd224304ce10b91fd657a03e60cfb⟩,
⟨665,0xd3603a016e093,34,0xaa410582a3049c07fe8c730b7627909e311e819ce40487f0101020424fc4af18c9021283f88962901c23e240347ff0cfb05321fa4486099c21723facaf407cc⟩,
⟨1416,0xd3603c01d0093,43,0x16202b7938a188456f4a9294ed185a4f18a8e15192c08429c7f40fe9203a31cc652102127e23240aee95e31fc41fb0962901e2bf640707ff0cfb0fd257a03ea890c0f9826705f693b624b40a6485c8feb⟩,
⟨1467,0xd3603e41d0093,32,0x24604878ad813c62a363fa07f490211fc41ff880e100d1ffc33a83f48cfb1f7216201cb83d7121826703e615e82bb65774af193b624b40a6485c8feb⟩,
⟨619,0xd3603a01ce093,73,0xb1b10a4100c12c00c802a404f800081c804581ca42b78a3716fc31081358fe41d6054a4a8e95b20ce048c0616921e27943b7016710941fc425ac3ff07ec0fba1f4031692c52bde4078afd901c201a3ff8374880c109e1f5467507e91f7216201cb83d7121826703e615e82bb65774af193b624b40a6485c8feb28bc51aca45160419e616ec67d9021⟩,
⟨619,0x69b01d0093,55,0x4ac060595cb1d6056b4ad912302442485c68d08ad19b61a043470c4c04d651acb020cf30b763ee42c40cea10184ed85f6884f24b40a641cb87d507ae1fa4374890c19f63ff876e10212bd0576caee95e321283f884b587fe0fa01f304ce12c521723fac80e100d⟩,
⟨665,0xd3603c41ca093,37,0x8d20e242e206751604276c2fb46798719109e49689e61012188625ac3f607d0258a32bc99406e90faa0dd01eb91dd04d64070810899c21723fac3e615e82bba578c2808fe2⟩,
⟨1416,0x6eaf4d8231078838416c093,57,0xc8082815bc66b8c42205a4588a948fdf202042503ee91f1201a0dd01eb95e82bba578c2808fe210181f544690bed24b41fb04b58b8800020720427822c28bc58103e807cc13384b1485c8feb04d228dc99415ef203c57ec3380c2d05321ba48ee901c204231bc13582ce⟩,
⟨1416,0x3757a6c078838416c093,70,0x815115f2a4c15a81920403003c335c21a8666192e48acad9058802a4000446901c810182fb4427925a1fbe404084a096b0ffc1fb031691f1201a1f541ba05011fc44f189648fb9072e0f5caf415db2bba578c5c4022c28bc58103e807cc13384b1485c8feb04d228dc99415ef203c57ec1670670185a0a6437491dd20384084637826b⟩,
⟨1416,0x1babd3603c41c2093,26,0x3a20ce70b105380b0206e906e80f5c8ee899c0f9857a0aee95e30a023f888cb13c605324070810826b25924b1485c8feb⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨1416,0xd3603c41c2093,66,0x49d8921192e3464915925e2b9a56c0ae014e81a2a4a9caa5154b2a92536ca700ff720b01d108f4071919e616207dc92c91fc0404084a07fe0fd81f749628cb8199a31fc648101b23e2485880693280dd21f541cb95db06e80f5c8ee899c21723fac3e615e82bba578c2808fe227ae46589eb13c605324070810826b⟩,
⟨665,0x69b01e2093,35,0x3f98ac3951c2a9841608f4125a276c16209eb119627ae4f1814c837407ae47747f0101020422670af415dd2bc6140484a0fe2258a42e47f587cc203847c4806826b⟩,
⟨1416,0xd360380140093,29,0xce719f84e4c7f30fe52b0e5470aa61058232c4f5c9e311e8202449689db0fe020204084af190941fc44b1485c8feb203847c4806826b⟩,
⟨1467,0xd3602dc140093,44,0x11aa31cc51b8b7e1fd23f907f2951c29c05530b021058203a46589eb8ca4185a4f188f40cae20243f80808102127e2324084a0fe20fd81f403e6099c258a42e47f595ef203c57ec80e11f1201a09ac14c8588⟩,
⟨1810,0x1a6c0cc03e0140093,23,0xe5c7ba83d50fd222845bf0fe41fca2670af415db2bba578c84a0fe2258a42e47f587cc0532162042785bb⟩,
⟨1817,0x34d8199072031017c0a90530280126071,59,0x3eb079091f01c6e40909658c09181c1b6c8b813310d643d38748039707aa1dac80c8fdf13385798af415db2bba578c84a0fe2258a0a642c40bed24b416ec85c8feb2ad85408a9295732b445464a88153f2ab0547075795182a36406ca8e93f1242c09ac8f8900d1db81ff83e60745⟩,
⟨1817,0xd3603e01c80c805f0298140093,28,0x14a822846398719233a4b6c51b901720424fc464815ef203c57ec80e026b0532213c5f6925a0b7642e47f5955b2a325678a8d8712⟩,
⟨1817,0x69b01f00e705f0298140093,42,0x4690b1b225e2d4859c88b0203a31cc65207e916cc470438c90212bd04fc464810941fc425ac3ff07ec0fa01f304ce12c52bf64070637826b053216204278bed24b416ec85c8feb27945560a8e0712⟩,
⟨1860,0x69b01fc0f8054024c0ca037,27,0x10502181604187c40744060c73194819c03ea87e90dd24084af413f119201fb03ee87d00f98267096290b91fd631bc1358299⟩,
⟨2209,0xd3603e01ec0bc0548280126070,11,0x2de84508299109e16eca8e871223904070810826b⟩,
⟨1817,0x34d80f80738298140093,43,0x301c8120e401c703a401cb83d511421d107ab921713c61c64a8815252a34546ca8c87121fbe267096295db2bba578c7f107fe0f9847c48068588109e2fb492d05bb21723fac9eb826b185a4f2880e1021⟩,
⟨1817,0x1a6c0738298140093,32,0xade160c6211525193e1f543f495192a3040688ef0fe919f81c6461693ca204257a0aee95e31fc41fb03e612c5133842e47f5901e2bf640701358588⟩,
⟨1416,0x1a6c07c8394140093,29,0xb8811a4581080a0c9f0fd25464a8c11de1fd233f081095e821283f884b587ec0fa01f304ce12c5203809ac2c40bed24b416ec85c8feb⟩,
⟨1413,0x69b01f00e505e824c0e0037,17,0x585203a31cc652102127e232404b5826b053215bc87812c521723facaee95e3⟩,
⟨1413,0xd360394140093,23,0xe5c7bb03d50fd2161480a15190e2416204ce15e82bb65774af190941fc44b1485c8feb0f9809ac42785bb⟩,
⟨619,0x69b0140093,7,0x1c648cb13c60b0a408480e026b⟩,
⟨619,0x34d8093,17,0x101d194858101ea8fff06e809ac14c87cc0a023f88aee95e32042267085c8feb⟩,
⟨665,0xf1074839c1c0093040008003e01d,25,0xa540c4028d467a05920bac312c9ef8b872974581080f95f0204032e865f901b17a257e880f15ef2bd409ac9ec0c5d⟩,
⟨1413,0x6f5c1c0080030816c07c031010007c03a011,8,0x6960cb030f05210b241758a2594ba⟩,
⟨1416,0x33a00e004f024c0bc058018808003a011,26,0x58d03310b1e0d2c310061b289652e842813b60b0a16c45e895fa203c1f843f612c5133842e47f59604203e57bcaf5026b⟩,
⟨1416,0x19d00700278126058018808003a011,30,0x185861a05c8163c2160b230ba8162080b9018288852e85c605850b622f443f087ec258a267085c8feb2c08407cafd101e2bde57a81359019⟩,
⟨1467,0xce803c41ce0a104c824c062011,59,0xcb01a385200bb42b5c35592251fd456c0a8e95bc2b7c49b814c93d82030512caf609dc13b049689db03c307980f245bf0a3514aa57c08100cf216e616205c605850ade577484205b121102f4484607e10fd84b144ce10b91fd61950b02101f2bf44064afe101e203657bcaf5026b⟩,
⟨1413,0x67401e20a104c824c062011,46,0xa8e8fea2b641b9091a93c3171016ec51a8b7e14aa16205c605850ade16c4aee90192036581080f95ec2be0408032a09dc13b01fb03f0908421102f44afd101e2bde57a8135901224b44ed884612c50786267085c8feb⟩,
⟨1416,0x1bd701f00ec06e02000f807402200a,8,0x64e06a80de800101281480a22144b⟩,
⟨1467,0x1e20ea07403241740a90508264126080,32,0x19e821e884f8b7e20163940a9e0e2e211e3a7076e0fdf1fc027644ec099c10a0463062e93c320364078af795ea04d6404892d13b621184b1485c8feb⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨1413,0x14209904981c0062011,63,0x2df8311917d2b60487876015482a96345882c100a24e033a446b8a350b7630b88c60ca218fc24a89e186e7191c0f409f7058507863b707f0101029745380b02101f197432fc80d95ec2be0408032a09dc13b227604ed8ca50fd81f404ce0bd12bf44078af795ea04d6404892d13b621184b1485c8feb⟩,
⟨1410,0xf907883a81d00b7054828412606503080ec06201d,27,0x4878760058220b040288c60edc1fc0404080f89dc13b227604ed899c258a42e47f5892a24e04f0c80d901e2bde57a81359012⟩,
⟨1410,0x19d113383c41d00a1049818409203b01900c403e01d,49,0x13e1634000422081c808e608b038e82690ce01b9c2c10ce911ae5178a7007ec0fba1f843e812c5059a30b863f0c8e197432fc80d93ee2bd857c081015fa2024496880f05040a40512cb02101f2bde57a813588500ca8267085c8feb⟩,
⟨1810,0x33a20f907883a01920a104c824c0f603b,46,0x4908d161a3448188f092b3246c463c8cb90582b60572caa695bc2b7256f884b12701fc0404080f89dc13b227604ed899c27864fb8af615f0204057e880d901e2bde57a8135901224b44ed884612c51254342885c8feb⟩,
⟨1410,0x19d1078828413209301d80c403e01d,54,0x350022c11e21cd46248cf40e240a3833806e70b7628d42c1050d0a402050495145e29c0581080f87dd0fc21f405e8885018ba0a649e187ec133819506170c7e191c32e865f901b27dc57b0af810202bf4404892d13b621184b1485c8feb203c57bcaf5026b⟩,
⟨1810,0x3e01e20ea07402a4142099049819406201f,44,0x12a8176068508b51a3442b4805953c211e16ec51a89a019e84040afe14e029e8581080f95f0204027684ec09db0fd81f844ce0bd12bf421408c613c320364078af795ea04d6404892d13b621184b1485c8feb⟩,
⟨665,0xa104c824c0e0031,59,0x3a6c739117d2a7e5534aa4154b20b049c0389118c0dce1bec2c10c2e053231f89e18c8e27dc16bcaee856d06e80e5c2c2901224b44ed87c29088210842302808fe0202032e865f901b2bbc5784af615f0204057e832a09d913b0276c652901e2bde57a813587ec258a267085c8feb⟩,
⟨1410,0x19d1070028413009301880a403c01d,26,0x7c803970b5e128c25284aa10281bec1e195de2bc257b0af810200ca81f844ce12c521723fac5e895fa203c57bcaf5026b⟩,
⟨1413,0x3e41d40e805b82a4142093,26,0x8bb914d23c054fcaa6954b20b046307f0101013b827644ec09db13384b1485c8feb24e04f0c809101b203c57bcaf5026b⟩,
⟨1571,0x1b707c83c41d40e807002dc142098049820007c03b,49,0x95315ca248456b8c9c1a344894311925e1a2c41f85bf127224dc5734adc95872b605700aa515482a98552caa49017203052e8a7a1604203e408032a09dc13b0267096290b91fd649c09e19012203624a85e895fa203c57bcaf5026b⟩,
⟨1810,0x3e00f107703a015a0a104981940c2031,24,0x125c345854c1206268248d891814ed2c08407c81015fa203c57bcaf5026b13b827603f607dd258a267085c8feb⟩,
⟨1571,0x33a20f907883a01c00b70508260126031,73,0x3970ada3c8c78b85951e0624d88ff092115303468497125e1a2c45dc66b9272250856ecae595bf2b5c56bcad6871223c2463c8cb90580c462f447f0101029da581080f95de2bc227704ed09d913b0276c3f607dd0fc24b146170c7e191c32e865f92702786404880d83c312541bec373858527dc57b0af810202bf44078af795ea04d6267085c8feb⟩,
⟨1571,0x19d107c83c41d00b70508260126031,44,0x10a011e85b701f407fa075413184270b5e0dd825195db072e3e5488883790c461bec1e186e70b0a3b70a1b94442c08407caef15e10ca81f404ce12c521723fac9f702cd2bd857c081015fa203c57bcaf5026b⟩,
⟨1810,0x32ee26604f026012603b01c00dc04001d,26,0x5b703fd0a4010e421385af08f4128caed899c21723faca1b94442c08407caef15e12bd857c081015fa203c57bcaf5026b⟩,
⟨1810,0x19d1133028413009301d80dc06201d,30,0x2c305af0dce16201e183970e24581080f95e10ca81f843e8099c059a57b0af810202bf44078af795ea04d62fb48888f95276c4b1485c8feb⟩,
⟨1810,0x674416c0a104c024c076031,47,0x2e3027a844103aa098423005af091a0de42b7871210181d1c3cd0771202e406480c0edc286e581080f95e92bbc578432a07dd0fc21f404ce02cd2bd857c081015fa203c57bcaf5026b17da43ac88893b624b44b1485c8feb⟩,
⟨1810,0x33a20b60508260126031,43,0x118458d04390b1e13cc2570b8c0802109c2d784a32bb60e5c1bc83d00e243e5488893b617da496880c94372888581080f95de2bc257b0af810202bf44078af795ea04d619503ee87d013384b1485c8feb⟩,
⟨1817,0x33a226605b828413009303c80e003e010,40,0x3aa0a20279153f09465534aa58397106c3e5446613b617da3b70a1b9604203e5778af0865413b227604ed899c258a42e47f582cd2786404880d93ee2bd857c081015fa203c57bcaf5026b⟩,
⟨1860,0x3a81d00c905b82c015209804982000f205801b807c03a010,29,0xe951cda0e5ca9e04a3201612a443d099c21723faca1b9604203e5778af095ec2be04080afd0c5d23184f0c809101b203c57bcaf5026b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨1860,0x1d40e805b82a414209804982000f206503080f807803700f807402000a,31,0x6f4000843d019014842eb040117182dcc3a20a3513404064a22144b29c0581080f95f0204057e880f15ef2bd409ac32a09d813384b1485c8feb⟩,
⟨1860,0x67441d00b7054828413009304001e407c03c01c007c03a010,46,0x1fe84430a422c6827303f80952109c23d04a3072e3e545e8874410a01c642ee899c258a42e47f594372888512cb02101f2bbc578432a02cd185c404863f0c8e197432fc80d93ee2bd857c081015fa203c57bcaf5026b⟩,
⟨1535,0x33a20e1050827013009303c80dc06201e,19,0x17fc2d78f9522225784af615f0204057e880f15ef2bd409ac32a07e113384b1485c8feb⟩,
⟨1414,0x33a2267050826012607901d00c403c01d,48,0x53c13c821384a3072e3e402d7858617a217fc42814372c08407caef15e10ca81fb03ee87d0258a0b346228c8e2c0232e865f8c5d27864048389101b27dc0f4037386fb133842e47f595ec2be04080afd101e2bde57a81358599⟩,
⟨1414,0x19d1074028413009303c80e806201d,30,0x15393b617da16183a214372c08407caf087ec0fba1f843e812c5059a1c481e806e70df6267085c8feb2bd857c081015fa203c57bcaf5026b⟩,
⟨1860,0xf807503a016e0a9050824c0c2037018807c03200a,31,0x54f0736900b053422d40ea84f209683b70afe143729c0581080f865413b01fb03e8099c258a42e47f58cf423184f0c809101b203c57bcaf5026b⟩,
⟨1414,0xce883e01d00a104c024c074031,32,0x1f1c0e5c24684a30e8821405e893b606f00de42c306e70df60f404ce12c521723facaef15e127dc0b34af615f0204057e83890cf4203c57bcaf5026b⟩,
⟨1860,0x1420980498070030010,17,0xf8e072e123425192c521723facaef15e12bd857c081015fa203c57bcaf5026b⟩,
⟨1996,0x2dc12607903a019407603701880a404001f,25,0x44108f22c6847888da0cb61cd433815fa203c5380b02101f2bde57a813587ec0fba1f843e8099c258a42e47f5880c⟩,
⟨2005,0x3e01e20ea07402dc1520a104981dc0ca03b01b80c403e00a,52,0x33c000414d0367144404f87368f4123062c68a9e0ec02a96110480593d920b011e435008b51132336c6e38edc1fc04040b02101f2bf857e832a09d913b0276c3ee87e10fa0267096290b91fd633d0495080c23184f0c809101b203c57bcaf5026b⟩,
⟨2209,0x50826012607902c815007c03c01d80c803e016,29,0x48d0a4043ac21e8bd109d22d445b98b1a1718110480c92c521723faca259604203e5778af095ec2be04080afd101e2bde57a81358654⟩,
⟨2005,0x19d107883a014209804980dc06201f,62,0xae6954a256640109ec92711a143468286885e0a5a2c6823588a10cba19e447688f10faa463037387cc10185380b02101f0ca827704ed87ec0fba1f843e8099c258a42e47f582cd185c31f86228cf4191c580465d0cbf18ba4f0c809101b27dc57b0af810202bf44078af795ea04d616183118712⟩,
⟨1817,0xce883c41d00a104c024c06201f,44,0x243c3b1c918119f0dce56c0a9f83c31802552caa48719276c2fb441b08500faa3b704ee09d913b0276c3e8099c258a42e47f593c32024406c9f715ec2be04080afd0cf4203c57bcaf5026b125416183118712⟩,
⟨679,0x4cc0a104981e403c00a,17,0x2a7276c2fb485c8feb286e581080f95e12bd857c081015fa203c57bcaf5026b⟩,
⟨2005,0x13386dc1e20ea07403801920ba05b82a4142093,52,0x25444a3486f927121ca46148f60d2d1d504d0474611772460489491b0e72229e3d0490f11f12b6054fca8515c62b805688ac50ec02a9a552caa490171b8e406476e09dc13b427644ec09db13384b1485c8feb23184f0c809101b203c57bcaf5026b⟩,
⟨2224,0x26707883a81d00c905b82a414209303c8184076031,36,0x16342d4842f09a410f4346866d900420b01f548c60fe0202057e8a701604203e27644ed87ec0fba4b144ce10b91fd631749e1901220364078af795ea04d624a84280c11⟩,
⟨1410,0xce883c41d00a104c024c0c2031,39,0x1d102c103c309881b9c4580a35134030444ce12c521723faca701604203e30b88090c7e191c32e865f901b27dc1618153871919e8188c38902cd2bd857c081015fa203c57bcaf5026b⟩,
⟨1410,0x67441e20e80508260126031,22,0x2ff90eb17a2160842802a70e3233d031192c521723fac16695ec2be04080afd101e2bde57a81358712⟩,
⟨1410,0x19d1050824c0e0031,48,0xd4e08b05f688f104d2235c3380c45146a1b9c6380c4b194431bc2c10c5d185c4f0c809071218fc0b3464713ee28bc5380b02101f2bd857c08101601197432fcafd101b194a4078af795ea04d61fb03e8099c258a42e47f58299⟩,
⟨1414,0x3a414209303c81c006e031,34,0x65106cc191621f82790bd1078622f41c514e02c08407caf615f02040580465d0cbf2bf44078af795ea04d6406c3f612c5133842e47f584a52bba160814c8c6f⟩,
⟨1414,0x1d20a104981e40e0031,33,0x401086a16c42b788e7222243ac27913b617da21402c3144429c0581080f86540fd81f743e8099c258a42e47f584a52bba160814c8c6f170e57bcaf5026b⟩,
⟨1414,0xe9050824c0e0031,31,0x243c38206ff19d01b9094b13df23b833c82c3099c258a42e47f595fc197432fc80d95ec2be04080afd0ca5203c57bcaf5026b0532576caee8582⟩,
⟨1535,0x65d81d60a804c024c0f0031,18,0x48787040dfe33a0372129613384b1485c8feb2bd857c081015fa203c57bcaf5026b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨1571,0x19d00508260126010,15,0x4ed87ca8850072e0e2896290b91fd6581080f95ef2bd409acaed95dd⟩,
⟨436,0x67404cc0a1049806402200a,17,0x1b40ade00048758091276c267096290b91fd650dcb02101f2bde57a813595dd⟩,
⟨1440,0x33a00a80508260126031,42,0x22084601718168027a8bd103ae203045e88500368098415f87d4202e406480c14372c08407caf615f0204057e880f15ef2bd409ac32a07dd0fc21f4096295db094a57741f903c30c46267085c8feb⟩,
⟨1817,0x67404ce0f107402a414209804982000f003e01e00e005c02c,62,0x29d0cd70a1a2e3093f89211a3413d45bf0cdf24d2075c40615c62b76572c130890f2b5c56bcad682c90f201d8891a9296244048145e88585117a4968428101720324060a1b94ed2c08407caf615f0204057e832a09dc13b227604ce12c521723fac25295dd0c4633c8afe101e203657bcaf5026b⟩,
⟨2224,0x33a02660548284130093,23,0x15bc00610eb01224ed85f6899c258a42e47f59604203e57b0af810202bf44078af795ea04d61294aee8623⟩,
⟨665,0x50824c0e0031,51,0x1fb813d8b1a0852085044c83f608c012d02aa800c029013c85e888bd0e32214045805a007920f301f906230b0c1294aee858205321f403f087dd0fd8267096290b91fd650dca5d14e02c08407caf615f0204057e832a0ca5203c57bcaf5026b⟩,
⟨1410,0x2dc1520a104982040e0061,17,0xcf20b0a32884de09bf133842e47f595fc197432fcafd101e2bde57a8135901b⟩,
⟨1365,0x6740142098049820006e030,37,0x32705760af80008460028606c82aa90e4086416003d685ec258a50dca2594780ca80fc831184ce094a57744ce10b91fd625845e888bd197e57e880f1604203e57bcaf5026b⟩,
⟨1414,0x33a02670508260126070,53,0x123622d64588ad8102d2b7856f8939140e27ac4f649380d1a19e44f0c2c109be137826fc2aa85f112c22f4480908bd24b421407ef90102036581080f95fc197e57e832a09dc13b427644ec12c5194a4078af795ea04d60a6426704a52bba267085c8feb⟩,
⟨436,0x19d00508260126070,23,0xb3c15f82bb057422c00da0586094a188caee942a2c08407caf615f0204057e880f15ef2bd409ac32a0299⟩,
⟨1414,0x19a2133028413009301800a402200a,27,0x7ac57e81ad0420084c000842704c602442b784a5285450dcb02101f2bde57a8135865417da43ac9db12c50e2c267085c8feb⟩,
⟨1440,0x19d1133024c060029010007c032011,41,0x9150bd805e0035834d068a11800f1007a006803c00530afd16ea00040ea81b504c63b70a15143728bc51e0b02101f191c0b34af615f0204057e880f15ef2bd409ac5f693b60e2c267085c8feb⟩,
⟨1817,0x133024c0600290100074022005,17,0xb0003c40264035004f133850a8a221604203e57bcaf5026b17da4ed885c8feb⟩,
⟨1414,0xce8899814209804980c0052011,41,0x74b0b6e17182c00b06060c07ac0ec01aa0344000438c848d0b4016bc2c3142a28f0581080f95de2bc2195016695ec2be04080afd101e2bde57a81358bed21d644449db12c50e2c267085c8feb⟩,
⟨1414,0x67444cc0a104c024c060029,39,0x2c6827284010404080c13185af084e162425195db06f20e5c2c30716133850dca221604203e5778af08654059a57b0af810202bf44078af795ea04d62fb48888f95276c4b1485c8feb⟩,
⟨1440,0x2660508260126010,40,0x163411842c78439095c13cc5c60401099c16bc21385890946576c1bc839720322670a1b94442c08407caef15e12bd857c081015fa203c57bcaf5026b0ca82fb48888f95276c4b1485c8feb⟩,
⟨134,0x19d107082841260610180074032011,29,0x1ad000207ac0430afd0406084c21392c5285450dcb02101f0ca84fb8267099c21723fac13082cd2bd857c081015fa203c57bcaf5026b⟩,
⟨134,0x33a20e807082a414209303080c0032011,43,0x1d1c03583450b0a11800f1007a19d200d057e84f2000207540da85af0ade021813084ce1db82670a1514372c08407caf495e10ca84fb816695ec2be04080afd101e2bde57a813590eb22224b1485c8feb⟩,
⟨1817,0x19d1133024c0b2038018007c03a011,30,0x19301aa0e9600042db85c60132160057e8b6e16ea2670a15144428f0581080f82cd2bd857c081015fa203c57bcaf5026b17da4ed885c8feb⟩,
⟨2224,0x24c07602000f807402c00e,12,0x64e14802e3099c21723faca259604203e57bcaf5026b⟩,
⟨2224,0xce8838412606102800e006002000f8074022007,26,0x5da032a0b0016dc3a588b003480c980f5899c21723faca15144b28f0581080f95ec2be04080afd101e2bde57a813581aa⟩,
⟨2258,0xce883841520a104981c00c205101c007c03a011,41,0x7861090402cad6923026b434682db85cd0b822b5c2c003ec160c51e0b02101f2bd227704ec099c258a42e47f58ca5053257886008ca2197432fc80d93ee2bd857c081015fa203c57bcaf5026b⟩,
⟨2224,0x4cc0a104c024c0e0038,50,0x2c0034f174e0b5c03d009900d4032c00088b011a42670a15144428f0581080f8654059a1234aef10eb0b5e129404305a0194432e865f901b27dc1b9c2c30bed03680a6488893b6258a42e47f595e12bd857c081015fa203c57bcaf5026b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨2224,0x2660508260126070,34,0x3b287610f0c47e4424084c10921614674885911ec22c065106e70b0c267085c8feb197432fc80d95e9053257889f701b42bd857c081015fa203c57bcaf5026b⟩,
⟨2258,0x7382ec16e0a6050824c102079,19,0x55288579004252e346868b09cf139c404080f95ef2bd409ac4ed09db13384b1485c8feb⟩,
⟨2316,0x7f83f41ce0bb05b8298142093,11,0x55288579004252e40404ed09db13384b1485c8feb⟩,
⟨2401,0x7c01dc0e8073832414209303800bc022008,24,0x3d60d245888ad724604894a151604203e4080afd065413b827604ce12c521723fac652901e2bde57a81358299⟩,
⟨2401,0x22505d82a414209804981c005e011,90,0x8888bd11a582bec568131003d62b5c1ac0ae61774255c4aa0d0a2af042c8a8615ad2b64258414d130727b439b482c153e2a94371c7f01010285453d04ed09d913b0276c9628ca50f4a346851a8a5711e222d4afe14e0187c30b863f0c8e10f4243068b093e0bd851e0b020654053221643cb901f133842e47f588d2231831749e1901210a033d02c2925a1160328865d0cbf20364fb80da15ec2be04080afd101e2bde57a813583f2⟩,
⟨2411,0x11203c41ce0c905d828412608003f81d807c02f,25,0x7a012ae2b5c6851225215e56bc80814f42c08407c81015fa203c57bcaf5026b13b827684ec09db13384b1485c8feb⟩,
⟨2401,0x2ec1520a104c024c0e002f,63,0x12d05e8874406f00de44b0896b146a295c478887a116a34684860d16127c16242f608d2258a57f0a1b947829c0581080f95de2bc21950652829910b231748c613c3187c33d02c28ca2185c404892d0c7e27dc32e865f901b191c06d0af615f0204057e880f15ef2bd409ac3cb88501160267085c8feb⟩,
⟨2401,0x1520a104c024c0e002f,47,0x481891b15af20004f68a9f153d20b045908cf8ec023c225843d28edc1fc040404ee09da13b227604ed899c258a42e47f58ca50b0a328865d0cbf23184f0c809101b27dc06d0af615f0204057e880f15ef2bd409ac92d08b0⟩,
⟨2468,0x67441d00b705702b41520a104980dc06002e,34,0x68d09cf2008179c760074b23f21e0876e14782c08407c32a09d913b0267096290b91fd646309e19012203633d02c293ee2bd857c081015fa203c57bcaf5026b⟩,
⟨2258,0x15c0a90508260126070,55,0x4d048f61230246c56b4ad0890c2792402c68d086e0bd823483b911e10ec226903c894782c08407caf4865413b827609628ca505322164428099c21723fac8c613c3202433d02c2925a1160328865d0cbf20364fb80da15ec2be04080afd101e2bde57a81358961⟩,
⟨2005,0x1520a104c024c100070,61,0x131324601f54ad68a352008402c52b8d1a11da23c443709650bd81dc83a585e728f05380b02101f0ca827704ec12c505322164428099c21723fac8c60c3e19e816146510c2e18fc32e865f8c8e12c2485890f08d22786404892d08b020364fb80da15ec2be04080afd0ca5203c57bcaf5026b⟩,
⟨2005,0xa90508260126070,50,0x7540d22230648c0736954b2b5a54f0a7d9004201649c47ca8d1a17a2273c4de07d5243c234867a118c0b0a32886e3901f197432fc4ee09d813384b1485c8feb194a4f0c809125a1160406c9f701b42bd857c081015fa203c57bcaf5026b⟩,
⟨616,0xcd1e5d816e0a104c024c07e03701800a404800a,24,0x1f2009a011505af0d3e1704962945e2c08407caef15e12bd857c081015fa203c57bcaf5026b10b2267085c8feb⟩,
⟨2258,0x33a20a104c024c10003e01b80c0052018,27,0xec43a587440ee416242f605e728bc51e0b02101f0ca821644ce10b91fd6128caef15e12bd857c081015fa203c57bcaf5026b⟩,
⟨2401,0xa104c024c0e002f,64,0x245a56f068d1272137c17c45e88fb01f2a28d41cb826a053a08b4345945e13b827609628ca510b2267085c8feb18e049c067482ae2786234813404a32bbc57842528670185c404863f13ee197432fc80d8c8e24b40a9432a02cd2c08407c37387d52bd857c081015fa203c57bcaf5026b10a022c00da0299⟩,
⟨2258,0xa104c024c0e0061,65,0x123622d64588ad813c9205a56f0adf0d1a281c49c84df05f11fbe40404ee09da13b227609628ca510b2267085c8feb18e049c067482ae2786234813404a32bbc57842528670185c404863f13ee197432fc80d8c8e24b40a9432a02cd2c08407c37387d52bd857c081015fa203c57bcaf5026b10a022c00da0299⟩,
⟨436,0x508260126070,58,0x1300ab009e000418301c80e960a742c403970b5e12347ca911121d62f44469096104d0128c2528670054a1b9c3ea8c2e2024216492d0850116031f81668c8e27dc06d04ce12c521723faca2f1604203e32e865f901b2bbc5784af615f0204057e880f15ef2bd409ac32a0299⟩,
⟨2005,0x33a20ea0530284126070034819805200a,41,0x154d2b7c416084b1270146a33a438e82ae183832387f010102c08407c65d0cbf2bd857c081015fa13b2276c4ce0ca5053221409e1901b203c57bcaf5026b202449689db108c03684b1485c8feb⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨468,0xce8028412607001f0044014008,27,0x7502d887ae2bba50a8a22144b28f0581080f829921102f44afd101e2bde57a8135885910a04ed884601b4258a267085c8feb⟩,
⟨2005,0x50824c0e003e014809c02200a,28,0xfaa4fb80ea00ab009e000434701c80d502670a2f1604203e57b0af810202bf44078af795ea04d621409db108c03684b1485c8feb⟩,
⟨2005,0x28412607001f00a402200a,42,0x64701d418fc26fc0d10c2e0bd800043380677014c0a743ea945e28f0581080f8cba197e406caf615f02040195014c8bd12bf44078af795ea04d62164428099c202449689db108c03684b1485c8feb⟩,
⟨2224,0x1500a104981c007c010,63,0x48d08b591622b6040b4ade15be24e450389380d1a18e033a49e189be137832389f705802bba15b41ba03971fbe404080d94782c0832fcaef15e12bd857c081009dc13b427644ec0ca50a0242107c2901224b417c45e895fa203c216442813b6211806d0962899c21723fac32a101f2bde57a81358299⟩,
⟨2258,0x14209303800f802200b,34,0x1960b020b621eb815e02cd05760af8a15144b28f0581080f95ec2be0408032a029921102f44afd101e2bde57a8135885910a04ed884601b4258a267085c8feb⟩,
⟨468,0xa8050824c0e003e,49,0x151d2b7c394084b109f24e028d46790262053426f09e181d40f5c1b9037387d511a422c07ef8fe0203657f0a3c1604203e57b0af8102013b2329414c8bd12bf44078af795ea04d62164428099c202449689db108c03684b1485c8feb⟩,
⟨468,0x50824c0e003e,59,0x25ac45a8d1a2a7c243084785bb146a268067a0c2e201446306510c7e27861d2c64713ee0ee41eb82f605e70b0407502f895fc28f05380b02101f197432fc80d95ec2be0408032a09dc13b0329414c8bd12bf44078af795ea04d62164428099c202449689db108c03684b1485c8feb⟩,
⟨436,0x284126070,60,0x19d2402868b08f10dce1df06190c3a053a0bbc3390306185c0dd063f13c30b5e15481668c8e27dc1a7c3ab85c112ca259c4ad093d03a8404842c925a10a04ed8844108c0a0206d014c945e29c0581080f8cba197e406caf095ec2be04080afd101e2bde57a813589dc13384b1485c8feb⟩,
⟨468,0x33a20a104c824c07e030,40,0x5de0c183bd867206e830b82d7855220241d5c2e0925a10a04ed8844108c0a02581080f95e1036831f89f70cba197e406c64715ec2be04080afd101e2bde57a8135893d258a267085c8feb⟩,
⟨610,0x33a20b70548284126078,15,0x161463d8ce9203632fc9f70c8e2bd857c081015fa203c57bcaf5026b⟩,
⟨665,0x674416e0a9050824c07e030,44,0x91a1c6487584f2054e16809db0bed12ca237c4e0826218ba30b89e1901229c0581080f95de2bc206d01668c7e27dc32e865f901b191c57b0af810202bf44078af795ea04d623d44ad099c258a42e47f581d4⟩,
⟨1410,0x19d105b024c07e01f,17,0x786109016dc2e0899c21723facaf495ec2be04080afd101e2bde57a813595e2⟩,
⟨134,0x33a20a9050824c07e030,30,0x4304a518f616bc1538582222216809db0bed24b40a6480d92c521723fac65f95e127dc323816695ec2be04080afd101e2bde57a813581d4⟩,
⟨134,0x19d1050824c07e030,29,0x66e04d01d5c25184a524b4214015305860dce02180ea099c21723facaef15e10ca832bc0da02cd2bd857c081015fa203c57bcaf5026b⟩,
⟨468,0x28413009301f00a4030010,25,0xbd11f2a15f81cb874409464b14a3c1604203e5778af095ec2be04080afd101e2bde57a813581b40e2c267085c8feb⟩,
⟨468,0x33a20a10498194060029,39,0x15b42bf039717a23e14842108c03a8013c00081a7054808f832a87340ce01c584ce12c521723faca2f14782c08407caef15e10ca806d016695ec2be04080afd101e2bde57a81358086⟩,
⟨616,0xcc03601520a104c824c0f2065,19,0x268051a8bd11fd442304ce12c521723faca701604203e57c081015fa203c57bcaf5026b⟩,
⟨665,0x7502dc1520a104981e40d0065030816405e01c,45,0x29a1ce407c08e28744146a13c84d0142a29a657c081015fa0ca82760aa6953f2a9609a0a8e154c20b0336c4e094e02c08407c0da09db202027644ce12c521723fac7f0118c2786404880d901e2bde57a81358b7e⟩,
⟨468,0x19d105b8284126030,67,0x7d0130848d06f243ac2410bd117da0a64134151c2a981d2c82c07720b1210c848a8b7e19b617b046f89c118d4272047b118c04c41b9c0ea0c5d185c4f0c8090fe0202050dca3c14e02c08407caef15e10ca827644ed899c258a42e47f581b4059a31f89f70cba197e406c64715ec2be04080afd101e2bde57a81358086⟩,
⟨616,0x3a813809804981e40e206a033018407c030,22,0x24684f20b00237c47b14782c08407caef15e12bd857c081015fa203c57bcaf5026b1376267085c8feb⟩,
⟨665,0xd37674416c036,9,0x7650ec21e188fc884810982124af495e2⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨134,0xce88284126030,42,0xfa046004c216bc219048d0f5a17b02c008590532168088890eb211826ec9db0bed24b4075004302cd13384b1485c8feb286e51e0b02101f2bbc5784af615f0204057e880f15ef2bd409ac32a01b4⟩,
⟨468,0x266050824c070030,20,0xade43ac2c009bb12d24ed85f6899c258a42e47f594782c08407caf795ea04d606d0aee8086⟩,
⟨468,0x50824c070030,20,0xf5c15544dd8bd1117a21400ea099c21723facafd101e28f0581080f95ef2bd409ac0da0086⟩,
⟨134,0x284126030,13,0x13b6211821402528859099c0750aee808613384b1485c8feb⟩,
⟨468,0x6740142093,10,0x28083740c4657741ea80860368267085c8feb⟩,
⟨679,0x284132093,62,0x5c6044516e611e4286889f138230b82900262202415b492d08500b5e0e5c40a0bd1276c0dd07c2908821084230280901928965380b02101f2bbc578432a0caf0fd81f743f092c507aa1f483738702010c06d04ce10b91fd631f89f70cba197e406c64701d42bd857c081015fa203c57bcaf5026b⟩,
⟨884,0xcd18284126091,50,0x59c88a117a216bc7ca8f902bc21f743f0880c0fa4227c65787ec258a11e44e082620dce1c08617101218fc4fb865d0cbf20363238af615f0204057e880f14e02c08407caf795ea04d621402d003d50368267085c8feb0e240a9c0ea0086⟩,
⟨468,0x284126019,65,0x3780426228414404e6286e57844ec07dd0fc220303e9089f195e1fb023c954d20b0336c4ed901013b24b147f0118c278654f080588b5138230b88090c7e197432fc64714e02c08407cafe0cfc04c421402d003d520361b9c38101b4133842e47f593ee2bd857c081015fa203c57bcaf5026b0e240a9c0ea0086⟩,
⟨134,0x142093,22,0x1cb8374094612940ea02a707aa02180da099c21723facaef15e12bd857c081015fa203c57bcaf5026b⟩,
⟨436,0x19d105b827c12609103c81c40a8031,58,0x9630f4b225e414c79b92a72aa8564ca970d162a9055304da90581634336c46d09c1187c463061713c3222e404880c90181fc04040a7014ed2c08407c04307fe0fd81f408db86e70e04267096290b91fd631a863f13ee197432fc80d8c8e2bd857c081015fa203c57bcaf5026b⟩,
⟨468,0x19d105b02c015209f04982440f205901f00e0064016,35,0x39b4a9f0e95238a54b051a8ff52236295035408b5276c2fb422404510532496880d92c521723facafe146b2c08407c9f715ec2be04080afd101e2bde57a81358cfc⟩,
⟨610,0x19d105b827c12609103c81c40b2031,48,0x1fee4a9c3e688501a2c2f445f68cdb1264463059c0b3911b230b89e181b4222e4048a7014ed2c08407c04307fe0fd81f743e812c50dce1c084ce10b91fd631a863f13ee197432fc80d8c8e2bd857c081015fa203c57bcaf5026b⟩,
⟨468,0x19d104f824c1220790388164062016,22,0x40601d4053209883ff07e10fa04b143e906e70e04267085c8feb2bd857c081015fa203c57bcaf5026b⟩,
⟨436,0xce8827c12609103c81c4062016,31,0x6d05a2029916c021ec0ea0c6a19f8267085c8feb2bf65380b02101f2c0231f89f70cba197e406c64715ec2be04080afd101e2bde57a81358caf⟩,
⟨468,0x1f20ea07402e816e0b0054827c126091,24,0x1e6e3d28a970ec02a984160938118c2786445c8090edc1fc0404080d901e2bde57a81358086236e4b1485c8feb⟩,
⟨679,0x33c0f907503a01c20be058027c12607103080f0076037,19,0x345843111341a34302c7fa90531fc04b1485c8feb203e32fcafd101e2bde57a81358086⟩,
⟨884,0x67c2000f907b03c81d40e805c02c01520a6,6,0x8bb914d23c054f8a97952c⟩,
⟨436,0x674413e09304881c4062016,61,0x140e1a2c40a4a9e886222c845e468d11e1223644504f182a706e81aa066d844808a2203045b13b617da0a6492d01d418f633a40da0fdf202051acb02101f18fc4fb865d0cbf203632383ff07ec0fba1f843e8092a0fa446dc3738702133857b0af810202bf44078af795ea04d64b1485c8feb⟩,
⟨468,0xd483d81c20bf04c024c0f00710328184062018,47,0x1654246893220483458605140e27164780ade15252a8254fca9e8fdf29da581080f95de2bc202183f607dd19d231ec64713ee197e1b9c38115ec2be04080afd101e2bde57a813595dd094a406c4f189e5258a267085c8feb⟩,
⟨1365,0x7082fc13009304881e00e206101b80c4030016,71,0x28888c0025f2b72296852a8a3f250628d490d11771d2a0a688f0914d1cda45e40ea0c4d18281a903540cdb089011444660c1128d6522863f0cba0ffc1f4049511b719d231ec64713ee197e1b9c381101b13ca2e30220880c0fa41f742d781b42bba1294af095ec2be04080b02101f0c5a1f844ce12c521723facafd101e2bde57a81359019⟩,
⟨1413,0x1f20ea05f82dc15209303880f0076037,20,0x1a2c21888050d1a27864994809101b203e32fcafd101e2bde57a813589e5258a267085c8feb⟩,
⟨1365,0x17e09804982440f007101b80c4030016,25,0x555276c2fb492d05850fba4b143e906e70e04267085c8feb19d24fb8af615f0204057e880f15ef2bd409acaee84a5⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨1365,0xbf04c024c12207803880c4030016,41,0x119f03a849c08f08c2e2786484880913b617da0a64428055518fc32e83ff092a0fa446dc9628ce918f632389f70cbf0dce1c084ce10b91fd657b0af810202bf44078af795ea04d65774252901b⟩,
⟨1414,0xce883e41d00be05802a4126036,25,0x11701fee20d4938118c27864b2880913b60532214080d92c521723fac04313ee2bd857c081015fa203c57bcaf5026b⟩,
⟨1440,0xce883e41d00be05d02dc1600a904c024c122080,44,0x116c41f89418e9522ee39b48a7917d2b72561ca9f8ec02a905530aa5905824e046309e19012202e406076e0fe0202031f89f70cba197e406c64715ec2be04080afd101e2bde57a813591b7258a42e47f58586⟩,
⟨1467,0x10007c83d81d40be05802a414a093,11,0x556489791e022e045dc80d8086236e4b1485c8feb⟩,
⟨1365,0x4c024c12207803880c4030016,52,0x255444bc8f015572a8254fc8a685bb25941aa066d93b60890114492d05a0101816182aa8c7b19d2406ca359604203e32fc04313ee191c1ff83f607e10fa024a83e911b70dce1c084ce15ec2be04080afd101e2bde57a813595dd094a4b1485c8feb⟩,
⟨1571,0x8003a81780b0054824c0f207702c80f807803b01b808003e016,22,0x5f68b7324b42e307fc0441116a203080c901b21723facb02101f2bf857e880f15ef2bd409ac0430cfc⟩,
⟨1810,0x1e00bd04c024c10007903400f807803b01c008003e018,33,0x3fc08662ce058d052016a6161c24688f21364345887812a713384b1485c8feb2888581080f95de2bc24fb8aee84a52bd857c081015fa203c57bcaf5026b⟩,
⟨1817,0x8083a81c209303c80c403e016,20,0x16e62fb45c6085008881f883e69019203e57e880f15ef2bd409ac3f0862d258a267085c8feb⟩,
⟨1817,0x4041d409303c80c403e016,19,0x2dcc5e88b8c0e3211103f11019203e57e880f15ef2bd409ac3f0862d258a267085c8feb⟩,
⟨1860,0xce883c01c009304001e407c03c01d808003e016,23,0x2dcc5c6089f0882214040a0bd1276c406485c8feb2c08407c9f70c8e2bd857c081015fa203c57bcaf5026b⟩,
⟨1571,0x33a226705e024c0f207102c80c403e016,35,0x30b84e090120c46496842814e02c08407c63f0cba197e406c64707fe0fba1f8431692c50fa41b9c381099c21723fac38c93ee2bd857c081015fa203c57bcaf5026b⟩,
⟨1571,0x19d105e024c0f207102c80c403e016,30,0x296843d17182dc05b98bed0c464064a259604203e1d103e915ec2be04080afd101e2bde57a8135862d0fc21f743f612c5133842e47f58caf⟩,
⟨436,0x26012609103880c4030016,44,0x185c4048618829911be21ec311871218d415542d781b429c0581080f96012bc231f89f70cba197e406c6470caf0fd81f743f087d00c5a4b143e915dd094a267085c8feb2bd857c081015fa203c57bcaf5026b⟩,
⟨1365,0x33a209303c81c40b0031,31,0x30b88090c310532237c43d94e02c08407cb0087ec0fa0267096290b91fd631a863f13ee197432fc80d8c8e2bd857c081015fa203c57bcaf5026b⟩,
⟨1817,0xce882c015209304881e40b203e01d80d804001f,33,0x3671c8039c41960faf1d2a14b451a8b8c16e029505b993b617da0a644281019203642e47f5944b2c08407c04313ee2bd857c081015fa203c57bcaf5026b⟩,
⟨1860,0x6d4016e09303c81c406e017,14,0x4e08c2e08f240484ce10b91fd64078a701604203e57bcaf5026b⟩,
⟨1810,0x4c024c12207903880c403e018,75,0x408c065952515301050a870164023c30f87200c2e06ce39341960faf1d2a14b451a8b8c16e029505b993b617da49683a20001037a203038c871220323f7ca259604203e5778af08086059a32bc3ff07ec0fba1f843e8062d0fa446dc373870213384b1485c8feb036831a863f13ee197432fc80d8c8e2bd857c081015fa203c57bcaf5026b16fc1554aee84a5⟩,
⟨610,0x26012609103c81c4062018,58,0xaac152e225e4a9c7fa911b1a2c3468402088617181f345b80b7310184ed85f6829924b409882d787120aaa4064a7014f42c08407caf0808618fc4fb865d0cbf203632383ff07ec0fba1f843e911b70dce1c084ce15ec2be04080afd101e2bde57a813595dd094a4b1485c8feb⟩,
⟨679,0x4cc0f907503a017c0bc05c02c013e09303880f0076037,11,0x54a8aaa02a7225e02185f692ca276c4b1485c8feb⟩,
⟨1810,0x19d113303e41d00bc05802a413e09304001c40bc05b01f00f0076037,37,0x102d23c0336ca0709541a2c247843111641a34478488d9114054e3f7c808101b29e8581080f8cbf27dc57b0af810202bf44078af795ea04d624a88db92ca276c4b1485c8feb⟩,
⟨1817,0x19d108003e41d00d805e827c126091,19,0x3d28757120a13c63b707f0099c258a42e47f595ec2be04080afd101e2bde57a81358086⟩,
⟨679,0xce889981f20e805802a413e09304882000e205901f00f0076037,38,0x7ce0c4d146a21ac52a8d1a1718446c38902a70e324064a7a1604203e31f89f70cba197e406c64715ec2be04080afd101e2bde57a813591b716fc2dc05f692ca276c4b1485c8feb⟩,
⟨1810,0x6d402000f905802a412609103081680b205601e00e0064005,19,0x39d474a8c2e146a04f852a8b1a17184064b02101f2be04080afd101e2bde57a81358b7e⟩,
⟨679,0x19a313303e41d00b0054824c122080038816407c03c01d80e006e017,54,0x8b2102d254e3b2c90b91342b7c4734a070d1a1a2c247848e850d0a5a1c4800081bd0b5e0a9c96513b617da3b707ef90102c08407caf08086059a31f89f70cba197e406c64715dd2bd857c081015fa203c57bcaf5026b125446dc96290b91fd62df823f080c⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨679,0x19a307c83a01600a904c024c122080038816407c03c01d80e006e017,15,0x16802c2925a054e4fb8aee95ec2be04080afd101e2bde57a8135892a⟩,
⟨679,0xcd183e41d00b0054826012609104001c40b203e01e00ec070017,28,0x107856f88c6127024dc4f0c4f290120b0c0a641538b7e1fc0406c4ce12c521723fac9f715dd2bd857c081015fa203c57bcaf5026b⟩,
⟨1810,0x26012607803880d8062018,41,0x1d4233e49c08f08c2e2786484880913b617da161814c885018fc32e83ff092a0fa446dc9628ce918f632389f70cbf0dce1c084ce10b91fd657b0af810202bf44078af795ea04d65774252901b⟩,
⟨1817,0x15209304882240e2065030816002e00a,20,0x205480e0825b04be296851f8a351d2a0a68a451604203e57c081015fa203c57bcaf5026b⟩,
⟨1860,0x34dd9d10d403a017e0ba05c02c0152088,5,0x11e1232045907368e67⟩,
⟨468,0x7202fc13009304881c4062018,76,0x254634286050954239a2ca809f0d1628aa00044310186037e346834093dc19b656f0ae301d42a7e54f43a2071918ba30b89e1946b29e8581080f82cd18fc32e83ca892a236e0a9c63d8c8e197e406c0da07d00fc21fb03ff080c13c627945f693b624b416143890ce904c41b9c38107d20fba4b144ce13ee2bba1294af615f0204057e880f15ef2bd409ac85c8feb⟩,
⟨468,0x2fc13009304881c4062018,30,0x7fd13ca03a827944f192c5010c1ff86748c7b04c432389f70cbf0dce1c084ce10b91fd657b0af810202bf44078af795ea04d65774252901b⟩,
⟨2005,0x19a30d483e41ca0be05e82d815209304881c40b003e01c00dc064017,46,0x350815914b828fc0008681146a06f466d92750b5e4780ade0f7c2a8254fca9e101b28d65228b02101f2bc202189f702cd236e2fb496513b624b44b1485c8feb188e3238aee95ec2be04080afd101e2bde57a813593d2⟩,
⟨2005,0x19a307c83a01ca0be05b02c015209304881c40b003e01c00dc064017,40,0x1442097c52e0a3f0d0228d43540e950534453473387d51ff4311c8b313ca28d65228b02101f010c4fb864715dd2bd857c081015fa203c57bcaf5026b236e2fb496513b624b44b1485c8feb⟩,
⟨2101,0xbd04c024c1000710328184078018,22,0x2ca8932091a345887812a7258a42e47f594ed2c08407caef15e12bd857c081015fa203c57bcaf5026b⟩,
⟨436,0x13009304881c4062018,57,0xe6d233054f82dd95561cc844bc41a8719185c4f0c3ea92ca276c2fb492d05a003a8203038902a718f633a413101b4236e24a837387d20e041f403f087dd0fd81ff84ce12c521723fac04302cd18fc4fb865d0cbf20363238aee84a52bd857c081015fa203c57bcaf5026b⟩,
⟨468,0xcf04001d40e105f027c12607103080f0070030,29,0x7c512a4191864c8bba1a3417b08298ff512d03f80962947829a653d0b02101f204057e880f15ef2bd409ac0430caf1376267085c8feb⟩,
⟨610,0x19a307c83a01c20be05e02c01520930388184078030,32,0xbd817042da05af03a854a8aaa0859225e161896514782c08407caf0808627dc5774af615f0204057e880f15ef2bd409ac4dd899c236e4b1485c8feb⟩,
⟨679,0xce883901c20bc05802a41260790388184078030,45,0x2991ff01d5c68d077b259625883df87bd0f8c17b057e864a11be270463508f6258a51e0a6994e02c08407c0430c2e18fc32e865f8c8e18ba4f0c80d93ee2bd857c081015fa203c57bcaf5026b1376267085c8feb⟩,
⟨1810,0x19d107c83a01ce0bf05802a4126036,23,0x3b0041f118c24e0484892f82991db83f8080813ee2bd857c081015fa203c57bcaf5026b236e4b1485c8feb⟩,
⟨610,0xe807203841780b0054826012607103080f0060018,55,0x54a081611641fe050388f08d162228446849905af091a19382da05800bd82164389096d04c43f7c808147829da581080f95de2bc202189e18c2e18fc32e865f901b191c26ec4ce11b7258a42e47f58ce9054e4fb8af615f0204057e880f15ef2bd409acaee84a5⟩,
⟨610,0x7203841780b0054826012607103080f0060018,17,0xc7b04c40a9c80d8cbf27dc3238aee84a52bd857c081015fa203c57bcaf5026b⟩,
⟨679,0x33a20e4070824c0f207103080f0060029,51,0x5e03ce077b10241a6c2f607c50ccc105057e864a138230f8395947829a6538062e93c31376014402b8001034e195438b02cd047c1cd03380c2e18fc4fb865d0cbf20363238af615f0204057e880f099c21723faca2f1604203e57bcaf5026b⟩,
⟨2005,0x13303e41d40e706482dc14c093,11,0x553493b900324e0406c94312ca258a4ed885c8feb⟩,
⟨2120,0x3e41ec0ea07203841920bc05802a012609104401c40d006503080f0070030,33,0x7bd0c8c50382f6102912da391c89795ba2ab254489c592771fbe404080d94782c08407c04309bb13383ebc94312ca258a42e47f590162bde57a8135931c⟩,
⟨2120,0x9981c80bc05802601260910388184078018,66,0xa07102c1c8e1ef4ab515670f5421b87418e841a344c1c9ee084805321f5498e1016250c33a41538faf146a09a814d06a8047c195439a06700e2c1b9c1310fdf20204b14a2f14782c08407c04302cd03684f0c6170c7e27dc32e865f901b191c577425295ec2be04080afd101e2bde57a813589bb13384ed885c8feb⟩,
⟨679,0x4cc0e405e02601260910388184078018,52,0x5de1dec345004d0faa000451a81a704d41aa0674823e0caa24a815387340ce01c588f086e71f463e7c7ce8848276c267096290b91fd65178b02101f059a06d09e18c2e18fc4fb865d0cbf20363238aee84a52bd857c081015fa203c57bcaf5026b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨296,0x26707c83d81d00bc05402601260710328184060018,46,0xadf0fec24e450382468d16025015f80a000010d3e1a740d3865504941cd033806e728bc51e0b02101f197e5778af0808627dc323816695dd094a57b0af810202bf44078af795ea04d626ec92d085910a0267085c8feb⟩,
⟨586,0x3e41c80c905e02601260910388184078018,54,0x722063e0bd03b3088b8d1a20b0402caa4153e2a7839b474a918c1f3a04a080b0edc1fbe3f80808099c28f0581080f95e1010c06d06170c7e197432fc647085024b84b1485c8feb24e04f0c80d93ee2bba1294af615f0204057e880f15ef2bd409ac92d02a7⟩,
⟨586,0x1f20e405e02601260910388184078018,40,0x20144b443de86e714b428fc1568a3504944b14a2f1604203e0b340da13c3185c31f89f70cba197e406c64715dd094a57b0af810202bf44078af795ea04d626ec4ce10b91fd6214092d02a7⟩,
⟨586,0xe405e02601260910388184078018,50,0x736953c1d2a47148c60f9d20161b9c51a88b50df026804e08cf40494496842802a713384b1485c8feb2bf85178a3c14d329c0581080f8caf036830b863f0cba197e323862e93c320364fb8aee84a52bd857c081015fa203c57bcaf5026b⟩,
⟨679,0xf6074039c1760b705802a4126088,12,0x2a9054f082c0e6d24be46307f01010236e4b1485c8feb⟩,
⟨2120,0xce883f41f00e706482f015c0a904e824c122077,34,0x8569524252e4a3c7f808b5276c0a6492d02a723c2391074a91c51f3a46dc7ef901020364b1485c8feb2bf802189f715ec2be04080afd101e2bde57a81358cdb⟩,
⟨1784,0x33a20fd07202f013a09304881e40e206101c00c005e024,43,0x1f1457e8697276c195437c06e7109028d446f89a0138231a867e145e28f0534ca701604203e32bc6170c7e197432fc6470c5d2786406c9f715ec2be04080afd101e2bde57a813589bb133842e47f587a5⟩,
⟨296,0x7e83e41c80c905e02741300930388184060018,29,0x128201449c092d13b61fe240589e18c2e18fc4fb865d0cbf20363238aee84a52bd857c081015fa203c57bcaf5026b25a24b1485c8feb⟩,
⟨296,0x7202f013009304881c40c2018,62,0x8f015290dce4f70811867e1a342a6034b87a40f761f0852d0a3f146a04a0a0712d119d21be068b074b091a24f83b905890cee23d048a824a13763f7c4ce12c521723faca2f14d32c08407caef15e1010c06d09e18c2e18fc4fb865d0cbf20363238aee84a52bd857c081015fa203c57bcaf5026b⟩,
⟨586,0x19d107c83901c20bc05b82c015209303881a006e030,43,0x1e903c807c9121e30e44310cad127c484892f8d1a1a2c3fdc7fc100a24e04b284ce12c521723faca699604203e0218af10c2e18fc32e865f8c8e23184f0c80d93ee2bd857c081015fa203c57bcaf5026b⟩,
⟨586,0x67441c80e105e02dc126091038812406e030,37,0xff8116a22d84e089c819e809287ce86e7055a29684ce12c521723facafe145e29c0581080f8086059a30b863f13ee197432fc80d8c8e2bd857c081015fa203c57bcaf5026b⟩,
⟨1784,0x33a20e7070832416e0a904982440e2037,36,0x24e049dc67488b61156272868d100b2a8254f0736918c1d2a47147ce899c203e31f89f70cba197e406c64715ec2be04080afd101e2bde57a81358c5d24b84b1485c8feb⟩,
⟨296,0x39017809804982440e2018,65,0x10291c8e5038add15121a2c4e2c93b81402638405893812ca000233a414d01c80d3a0ab811f06550e6819c037386f81f5e28d4125125c10b249684280bd117da04a07ef901013384b1485c8feb28bc581080f8086059a06d09e18c2e18fc4fb865d0cbf20363238aee84a52bd857c081015fa203c57bcaf5026b⟩,
⟨2120,0x9303a01c40d806501b80c005200a,18,0x80570390199811f06550e6819c0a2f1604203e57bcaf5026b10b2267085c8feb⟩,
⟨296,0x1c809804982440e2018,59,0x21d067a0a350b401be0373884824b421405e88bed16342e2041a8590187224c84da8c3f1392123468b09de13c64a3887812a7128e04a061713c313384b1485c8feb29c053b4b02101f2bbc57841668c7e27dc32e865f901b191c577425295ec2be04080afd101e2bde57a813581b4⟩,
⟨2120,0x1e00e505802a413009304001f4060018,47,0x3fe863d8ce921e0227c246864a0b0017b04b405af0b7224f8a3c1604203e5778af0808627942fb442c899c116c4ed892d029920244b1485c8feb18fc4fb865d0cbf20363238aee84a52bd857c081015fa203c57bcaf5026b⟩,
⟨1992,0x15209804982440e2018,45,0x7c818f63fe49e98d1610903e748db94d329c0581080f8086195e06d09e50c47116c26ec5f6899c276c496814c901202504b1485c8feb18fc4fb865d0cbf20363238aee84a52bd857c081015fa203c57bcaf5026b⟩,
⟨296,0x9804982440e2018,38,0x22401a40eae0004123866e023019d439c068e0cb01b9c3e408590532311c80901280368267085c8feb28bc51acb02101f191c0b34aee84a52bd857c081015fa203c57bcaf5026b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨436,0x3d01e20e8073034016c0b004c024c0fa06701f00c0052018,53,0xc97245e24d493b0817146a1a0438f0c55055843c0246864e0b0017b080d946b28f053b4aef15e1059a216496493b60d1c4a1867486f128bc0a64a701604203e4fb8af615f0204057e880f15ef2bd409acaee84a5258a24f84de8bed24b4267085c8feb⟩,
⟨436,0x39413009304880c0052018,56,0x2ab044bca97120a1fea3fcc68d086e12da06d02d785b91a2c3df49e9128618e033a4378901b13385178a3c14e02c08407c65f95e1010c4fb87d313ca188e323814c95dd094a57b0af810202bf42fb496492c51f724ed892d101221723fac6528128203c57bcaf5026b⟩,
⟨436,0x1ca0980498244052018,54,0x91812212b604784ade0d1a23e44a0c9e91286115a336c6380ce90d021c28406092a0df61f840da068e203651acb02101f197e4fb87d30c47191c216414c95dd094a57b0af810202bf4267096492c51f724ed892d101221723fac6528128203c57bcaf5026b⟩,
⟨1992,0xce883e41e20e807282a4126091,48,0x2562302c92b927c25084054add95cb2b7e56ccad795ad24603ddc90509e3251c43c08fd0ffa1efa4f4880c101b133802189f715ec2be04080afd101e2bde57a81358fa627942fb49648fb9276c496880911b7258a42e47f59166⟩,
⟨436,0xe504c024c122018,60,0x126a325c5b68cd2127c48bc4d40d162b5e4004a9f153d1cce3a5451a8a58137822b067a07c822cc32888db86e703683ee496493b617da0a6492d0c472024310c4ce14e029da581080f8cba197e406c9f70c8e2bba1294af615f0204057e87d30ca502504078af795ea04d64b1485c8feb⟩,
⟨1992,0xf804001e20ea07403901a00a904982440f2065,35,0x22cc92d085011e22fb44e78a5b1340346851a93c9232e3e48918101729c0581080f95f0204057e80430fa6258a4f0c80d901e2bde57a813588f6133842e47f58c3e⟩,
⟨2120,0x99c3e20f107503a01ce0a904982440f2065,34,0x52d8a3511e23a544598e6d19f2463092d085029c0581080f95f0204032e865f95fa203c57bcaf5026b203602187d312c511ec267085c8feb187c56b4aa095b2⟩,
⟨2209,0x33a210007883a01c80d0054824c122079,63,0x2294948128f16fc3cb897291e11d0639f414c912f231046548c6116422e038dc7370e671d2a28d446b8cfa17da2120ae315682ab85564aa095122b5c56bcad907c8202e5380b02101f010c3e989e18c2e18fc4fb865d0cbf20363238af615f0204057e880f15ef2bd409ac8db92c511ec267085c8feb⟩,
⟨2224,0x1e20d104982440f2065,18,0x4d00bd1146a3ee47d8099c21723faca701604203e57c081015fa203c57bcaf5026b⟩,
⟨2209,0xce883c41d00e4054824c122079,41,0xb1a16a4219c4370876114824f84280d1a1a2c2f449db12d0259e4b2445088b019f8267096290b91fd657f0a701604203e30b863f13ee197432fc80d8c8e2bd857c081015fa203c57bcaf5026b⟩,
⟨2237,0x19d10f804001ec0f1074039c1a00cd05b82c014c093,20,0x24be3fdc8f0920a23fc48789159230258a42e47f595ec2be04080afd101e2bde57a81358086⟩,
⟨2258,0xce883e41e20e8073834016e0b0054824c0ca061,36,0x22ee4a108a715bb2a8256bcad695b2117a2a6049709bd127c345880512702318406c4ce14ed2c08407c9f715ec2be04080afd101e2bde57a813591b7259c4b1485c8feb⟩,
⟨2316,0x1f107a03c41dc0e407083781b80d0066832018c0bc049824411208003281840b001d,41,0xad026623a2412c8fac151628186190c97136e165468b129b158040644ce10b91fd65228a769604203e55b0abc15ad2ae65718ad70a352be04080afd101e2bde57a813592db202e5570ad7829a⟩,
⟨2316,0x1f106802a414c09804982440c2018,78,0x56b0ad715ca18602c68a39265a2a6048609be0af83468246930727b84090941917022ee39b48a710191fbe2670a5d1604203e5778af080862a5255b0abc15ad16fc302c60511a92b7656bcaa095b2236e28d498e11aa259c4ed892d08d2185c31f864713c31f4c4b1485c8feb19d222846510cba197e406c0da0ca502504fb8af615dd094a57c081015fa203c57bcaf5026b⟩,
⟨2316,0xf8834015209804982440c2018,91,0x2b409988e8904b23eb05458a061864325c54c09b7125c16544de893e0534123468b0e67204850388bb920a250846208cc119512184b6c51a91a9263830286058b7e2ae656ecaae15782ad85504a9491aa2b5c56bcad695b2202e40647ef899c291453b4b02101f2bbc578404311b7259c4ed892d08d219d222846510c2e18fc32e865f8c8e278606d080d93ee2bd857c081015fa1f4c4b146528128203c57bcaf5026b2bba129485c8feb⟩,
⟨2401,0x24c10007d03601940c2056,16,0x16342cfc4da09b9187e267085c8feb2bf44078a769604203e57bcaf5026b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨2316,0x34015209804982440c2018,76,0x1dec34bc790911a1fe042c8a8615062a5254488f011e1281c3e949030d1612c22268685095212a621b84df0ae51a342b5c9050c9727b44f249ac121e193848ac918090c276c0a6492d08d21b8e40404ce14f42c08407c0430fa6278630b863f0c8e259c33a44508ca2197432fc80d81b427dc57b0af810202bf457742528ca502504078af795ea04d64b1485c8feb⟩,
⟨2407,0x6802a413009304881740aa018,45,0x15292b643de845e848d1530164055395de2bc202187d3118c24e03458805125a17da24309670ce91142328865d0cbf194a04a096290b91fd64f0c0da101b27dc577425295ec2be04080afd101e203e57bcaf5026b⟩,
⟨2409,0x1f107c83d81e20ea07402a414c093,14,0x8bb9284229c56ecaa095af2b5a56c880d91b7259c4b1485c8feb⟩,
⟨2411,0xbf02000fe06e02b813c07c037,3,0x2b884a9089a⟩,
⟨884,0x3401520980498244100018,61,0x967163426e44b5894a133853b4a7a160410a025801ba11b72bc230fc64e0ad726b034689e49230187625a4938118c1a2c402892d0bed203e3e986170c7e191c4f0c9670ce91142328865d0cbf203606d09f715ec2be04080aee84a5194a04a096290b91fd62f4448615fa203c57bcaf5026b⟩,
⟨884,0x1a00a904c024c122018,41,0x9d106e834689e4923012d234588051270231849685f6890c1338407c7d313c3259c33a44508ca2197432fc80d81b427dc57b0af810202bf457742528ca502504078af795ea04d64b1485c8feb⟩,
⟨884,0xa904c024c122018,44,0x125c26f449f0d16201449685e893b615303ee47da0374259c33a44508ca213384b1485c8feb29da581080f8ca502504f0c61701b418fc4fb865d0cbf20363238aee84a52bd857c081015fa203c57bcaf5026b⟩,
⟨2316,0x3c41a209304882000fa065,18,0x4970bd115303ee47da14ed2c08407c81015fa203c57bcaf5026b127c267085c8feb⟩,
⟨2407,0x19d108003f01ec0f107783a01ce0e0068024c12204c,35,0x2a48871933123c23fb8ac515732ad8497cad715ad1fee22f49051358232e487880b90192bd857c00430fa6258a2a6081015fa203c57bcaf5026b24b44ed885c8feb⟩,
⟨2468,0x33a209304001fc0fa07b03080dc05201d,19,0x248437d858010dc51e0b02101f2bd857c081015fa203c57bcaf5026b0e2c267085c8feb⟩,
⟨2407,0x4001f20e8070026012609104001f40c2018,65,0xd1a200826904628936225e1654955048d25083de8add95592a525534ad795ad2b6448c04b392702bbc57840430fa627861b9c1ba0d18187e24306528128153024b8a769604203e30b80da0c7e27dc32e865f901b191c577425295ec2be024f84ce10202bf44078af795ea04d6214092e125a276c4b1485c8feb⟩,
⟨2495,0x19d1133824c10007d03c81940c2029,30,0x402080c17181bec3f08b73055c1c3080c92c52c08407c65f93ee191c0b34af615f0204057e880f15ef2bd409ac49f099c21723fac428125a⟩,
⟨2407,0x70026012609104001f40c2018,31,0x31c04b392ce19d226fc9db12c521723fac6528128185c06d063f13ee197432fc80d8c8e0dce0dd0af615f0204057e880f15ef2bd409acaee84a5⟩,
⟨2495,0x1bd704001f40e805b01f00f0076032,4,0xa1a247429d14ed⟩,
⟨2648,0x4c024c12208003e81e80c2018,46,0xa948f7a2b64123461d8595127424d8aef15e1010c3e989e18c3f153024b8a769604203e30b80da0c7e27dc32e865f901b191c577425295ec2be024f84ce10202bf44b244b392c521723fac6528128203c57bcaf5026b⟩,
⟨2706,0x7f83e81f20f1074039c1c80e106802c0126061,17,0x15cb275856b4605923027b848a89e4901b203c57bcaf5026b25924b1485c8feb⟩,
⟨2468,0xf904c024c12208003e818406e018,63,0x44688978ed12ab054a4a9415240b5e3de887805b9091a269076e14782bbc57840430a98125c53b4b02093e25924a1837d89211a342a489ef8d0a12ce24306170c7e197432fc64713c320364fb80da0fa6258a3294094101f14b01b9c1ba15ec2be04080afd101e2bde57a8135899c21723facaee84a5⟩,
⟨2843,0x19a305f82dc12608003080f0070030,21,0x5b40b5e17b088b896d13384b1485c8feb28f0581080f95e12bd857c081015fa203c57bcaf5026b⟩,
⟨2468,0x7c826012609104001f40c2018,58,0x8cb88bd246056c0aa58841163649c014c89a40df6248468d0a9227be4a187f010101f4c4f0c38b06e706e8243054c092e29da581080f8c2e036831f89f70cba197e406c64715dd094a57b0af8093e13384080afd12c912ce4b146528128203c57bcaf5026b1a14296085c8feb⟩,
⟨2407,0x26012609104001f40c2018,51,0x1a582f606550df61d2c48e877c171825845b98b520c941cd43958cf4134829604b3901928bc51e0b02101f18ba4f0c38b06700dce0dd061701b418fc4fb865d0cbf20363238aee84a52bd857c081015fa203c57bcaf5026b127c267085c8feb⟩,
⟨2468,0x4001fe0fa07b03c41d00e406802f8160093,10,0xae595ad256648c09e4901b203c57bcaf5026b⟩,
⟨2648,0x1f107c83d81e20ea05f02c0126060,23,0x4aa8942112f2b765564ad795ad2b64406c04312c917a257e880f15ef2bd409ac92e125a17da4b1485c8feb⟩,
⟨2648,0x33a20f907883a01ce0d005f02c0126060,24,0x1fee48288cb921e2460296004313ee2bd857c081012c917a257e880f15ef2bd409ac962927024b42fb485c8feb⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨2706,0x3401600ad04e824c122088,6,0x71b95102a4e3de478a0086⟩,
⟨2858,0x26012609104001f4060018,65,0xd2424ee53f4a94952615243de4246857212da16bc8f09212222e497c52c127018e033a41570dc728f0581080f95de2bc202181668fa627861c5837383741338243061701b418fc4fb865d0cbf20363238aee84a52bd857c0810085025922f44afd0ca502504078af795ea04d6497092d0bed12ce4b1485c8feb⟩,
⟨1996,0x3c41ce0d005e02c013009304001f40ca06001880a403e018,51,0x54a4ad91024091a30ec5d78520127424d828689211a34499452c0ce90f983f7ca7695de2bc202189f7125a25922f443168b88137e20304280bed0df657b0af810202bf44078aee84a50fc24b1461f893e133842e47f59604203e57bcaf5026b⟩,
⟨1996,0x2b813009304882000fa018,61,0x10002aaa45ac8978faa14b0445c2d787cc23c24828af080861f4c4f0c68c090c25922f44652812824b849684950b88137e20304280bed12ce1bec37383740fc22ca89628c3f185c06d063f13ee197432fc80d8c8e2bba1294af615f0204057e880f093e133842e47f59604203e57bcaf5026b⟩,
⟨1996,0x13009304882000fa018,57,0x70e1ff633d0ad68a582460484890f07cc171026fc406092a0df61f8459512c924b421405e88bed12ce243061f893e1338581080f80861f4c329409412c521723fac6170c7e197432fc6470c5d278606d080d93ee0dce0dd0af615f0204057e880f15ef2bd409acaee84a5⟩,
⟨2407,0x10007b039c17c0bc05b82c015e093,3,0x3fdc8c78086⟩,
⟨2407,0xfd07883901a00be05802bc13009304001e4052018,74,0x2898a6d0a422b5c2469357153016bc7f812b025363fd4a9395ce2b9054b4685128a245a26908969329146a2dc046b870e16dc4ed85f6829924b4259c58d0cdb0cb623c446d07350e5630f8a701604203e5778af0808618ba1c584ce0670185c31f865d0cbf191c4a9c96792c521723fac90f13c320364fb8aee84a52bd857c081015fa203c57bcaf5026b⟩,
⟨2407,0x7e83901a00be05802bc13009304001c0052018,31,0x5564ad9112f24604a186380ce912ce32fc0430c8e254e4b3c96290b91fd648789e1901b27dc577425295ec2be04080afd0ca5203c57bcaf5026b⟩,
⟨2407,0x3f41c80d005802bc15009804982000e0018,41,0x102d22c456c8918140e18e033a43870299242e48484f08967243c47c47ef9010133832fc6470c5d2786406c9f706e72bd857c081015fa2bba129495392cf194a4078af795ea04d64b1485c8feb⟩,
⟨2858,0x1f107e83e41e20ea07202e0150093,28,0x27b84a2c8fc928422d64588ae315bb2b7e40b4ad715af2b5a56c87ef90102786406c80f15ef2bd409ac95392cf258a42e47f5940e⟩,
⟨2858,0x1fa0f907883a81c80d005c02c0150093,27,0x458881695be250648189ed122b24602ca8a0713df1fbe404065d0cbf2bf44f0c80d901e2bde57a813592a7259e4b1485c8feb⟩,
⟨2912,0x19d107e83c41de0e807202fc15c09304882000f2029,47,0x3e8451a95b023c2235caa5925f17da20f814c88500e1c4f248cb8fe0202031749e192cf13c24b1466d88f10e6a5380b02101f187c30b863f13ee197432fc80d8c8e2bd857c081015fa203c57bcaf5026b0e2c267085c8feb⟩,
⟨2918,0x19d10e406d81d00e706802e012608003c819406c029,40,0x1d060a6851a822c11ae46543540bed107c0a644280fe0202051783380b7e0e564fb864715ec2be0408062e8cbf2bf4407866d88f10e6a5380b02101f2bde57a81358c3e0e2c267085c8feb⟩,
⟨2938,0xce02b413c09804982440c205b01f00dc05c018,33,0x1037a032c2208401101818f83a58589091a3de43c1099c21723faca221604203e577804302cd2bba16bc25295e12bd857c081015fa203c57bcaf5026b⟩,
⟨2912,0x74034017e0980498244100018,65,0x11e1251e2de85f6925a22364994377870e16cc55a0a94954d2b5e56c89180b6028bc31749e192cf12ce25b458d065b0ce0236839a94e02c081c583738c3e19e82ca84f0899c1a2c1f3080f83741f4c4b1485c8feb194a04a061701b418fc4fb865d0cbf20363238aee84a52bd857c081015fa203c57bcaf5026b⟩,
⟨2912,0x34017e0980498244100018,50,0x353822c17da09a44d00a3518e22d804788735187c33d059509e128bc5380b0202cd1f4c329409412c50e2c267085c8feb0ce01b9c1ba0c2e036831f89f70cba197e406c64715dd094a57b0af810202bf4407868b07cc203e57bcaf5026b⟩,
⟨2918,0x1fa0ea074839c17c0b004981c00d4065,29,0xbed24b426807fb8a35232c4f5c6380c7120362670a701604203e32fcaf810202bf4021895392cf194a4078af795ea04d64b1485c8feb⟩,
⟨3138,0x26707e83c41d40e806802f816009304001e40cc029,21,0x1557225e48b492e070e24b4214080d899c197e57e880f15ef2bd409ac04312a7259e4b1485c8feb⟩,
⟨3231,0x3f41ec0f1074039c1c20c905f02dc160093,10,0x8cb912d1fee497004312a7259e4b1485c8feb⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨2407,0x34013009304882000f2018,69,0xb7a10c83fd48f0890f2a4e54b494b8790245a2690377870e0532327c51a88d7276c2fb46210b1a19b6196c47888da0e6a30f8a2f14e02c08578862e8716133819c037392cf12ce0dd05b30b601a2c1f3080f8c2e18fc32e865f93c30368406c7d30ca5258a42e47f58128191c4fb8aee84a52bd857c081015fa203c57bcaf5026b⟩,
⟨1996,0x1a00980498244100018,26,0x595128619d2259c9f715dd094a57b0af810202bf43e986528128203c4b1485c8feb03680dd068b07cc203e57bcaf5026b⟩,
⟨1996,0x980498244100018,53,0x616171818b452a823e04b209a438e89f417a22b5c51a8a981f723ed87d80fb416221f3080c899c258a42e47f5945e291452e8b02101f059a329409406700dce0dd061701b418fc4fb865d0cbf20363238aee84a52bd857c081015fa203c57bcaf5026b⟩,
⟨2407,0x12606502480c005200a,13,0x23e04d21c744ce10b91fd65178b02101f2bde57a81358670⟩,
⟨2912,0x19d107883901c00d005802a0126081,27,0x2ca8674925c0be226f092d0bd1276c407c9f707160dce57b0af810202bf44078af795ea04d618ec4ad07ec258a267085c8feb⟩,
⟨2918,0x19d107883901a00b0054024c102061,24,0x16544a1867485f11378407c9f707160dce57b0af810202bf44078af795ea04d618ec4ad07ec258a267085c8feb⟩,
⟨296,0x4c024c122018,50,0x68d09d124ca345852c0b2a19d20ab892e125a10a02fb45b30fb0265228d44b387ec0f981b9c1ba0c2e278606d07d30ca5025031f81668c8e27dc5774252899c258a42e47f59604203e32e865f901b2bd857c081015fa203c57bcaf5026b⟩,
⟨436,0xce883901920a80498244102019,34,0x7d30b66194a3ebc39a13b617da0a9015286e72c08407c31d87ec258a267085c8feb059a30b863f13ee197432fc80d8c8e2bd857c081015fa203c57bcaf5026b⟩,
⟨884,0x19d108003c41c80d006482a4126091,31,0x49689db118c263839b473b954119d256bcad908a11f24405c04313c31f3a4b1485c8feb1d2a471480d93ee2bd857c081015fa203c57bcaf5026b⟩,
⟨1996,0x10007c83a01ce0e106482c0152091,2,0x98e0f9c⟩,
⟨2938,0xce8839c1920a90498244102071,22,0x3e60ce917a227204dd899c1a3e3e7496290b91fd6471480d93ee2bd857c081015fa203c57bcaf5026b⟩,
⟨436,0x67441c80c90498244102019,17,0x3741f6032945bd01b427864fb880d95ec2be04080afd101e2bde57a81358d1f⟩,
⟨436,0x1c80c90498244102019,35,0x48a87d3131c27be4f0c68d0ca519e43ebc4e009be137633e89db0bed24b41f2c0da101f2bf832e865f95fa203c57bcaf5026b2036021868f87ec258a267085c8feb⟩,
⟨2938,0xe50498244102038,24,0x1efa329467905f1137633e85f6925a2024406c80f95fc203c57bcaf5026b1a3e18ec4ad07ec258a267085c8feb⟩,
⟨3138,0x3e41e209304882040c2038,37,0xfb9226048b4aac95bc2b7c4a0c9ee13df278650389538d1a138017c44df101f197432fcafd101e2bde57a8135901b010c347c31d895a0fd826705bd0fa6250c4b1485c8feb⟩,
⟨3138,0x1f20f10498244102019,42,0x4e88d161a34402893286e714b00a949ef93c3059a4fb83e58fb924b42f445f68c422c08407c65d0cbf203657b0af810202bf44078af795ea04d6021868f863b0fd82de8267099c1f4c4b1485c8feb⟩,
⟨3246,0x9304081e4092019,27,0x75813302cd0f96496842804dd19f43b70a1b9604203e57b0af810202bf44078af795ea04d6021831d87ec258a267085c8feb⟩,
⟨436,0x498244102019,34,0x3e5824a254e49684280d1617a22fb44e489bb194a31086790cae146a06d05bd07ec20364b1480f95fc2be04080afd101e2bde57a81358086099c267085c8feb⟩,
⟨586,0x13383e41c209304881c4092030,35,0x478080492aa04944b2896290b91fd6214093813c318f61b9c4b38c2e18fc32e880902cd191c4fb83e5925a010c57b0af81020197e57e880f15ef2bd409ac67e101b⟩,
⟨2938,0x12606102480dc03200a,14,0xeb04dc09723b704ce10b91fd650dcb02101f2bde57a81358266⟩,
⟨586,0x99c1f20930488124060019,64,0x163425ac5538aa91a342b5c4b689b915304f249ac0c9c14b030ec45e9230187e3ee44b48d16194a402812512ca17a22de88c60c7b1f3a1b9c4b3899c258a42e47f594ed29e8581080f81b419f821401669270278630b863f0c8e197432fc80d93ee0f960218af615f0204057e8809125a203c57bcaf5026b⟩,
⟨2237,0xce883e41e20c905b824c122060,38,0x8861117244a48a852c0fa620324060ac795b92b6056f05ee95992b7a4e2c80b127027864fb8af615f02040406c80900861f5e4b2896290b91fd64c705e895fa203c57bcaf5026b⟩,
⟨3138,0x99c1f20930488180060019,39,0x8f839a02630ce01b9c37c0ca5117a2f444ce10b91fd65178b02101f10a00b349e18c2e18fc323865d0cbf20364fb83e580862bd8404892d0a35049457c081015fa203c57bcaf5026b⟩,
⟨586,0x4ce0f904c024c122030,41,0x100a0be227944b685a0054e3a547ce86e7054a12e46211016146a092893813c3059a4fb83e5901224b4406c9629604203e57b0af810202bf44078af795ea04d60218267099c21723fac0da0128⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨679,0xce889981f20c905b824c060019,32,0x454098c33806e723181aa03ea8c2e27864048a2f1604203e13384ce10b91fd60b3463f0c8e197432fc80d93ee2bd857c081015fa203c57bcaf5026b⟩,
⟨3138,0x19d105b024c0ca03a01800a4040019,31,0x11b820a07720068031c3450001045430d00e10263054819c0a1b945e2c08407c267099c21723fac16682992bd857c081015fa203c57bcaf5026b⟩,
⟨3246,0x67441f20e7070832416c09304880c0040019,32,0xf983e743738c42185c4f2896512c518fc323865d0cbf203640589f705e7053257b0af810202bf440780da14782c08407caf795ea04d6267085c8feb⟩,
⟨3302,0x8003e41ca0d80648304152091,3,0x39d474a8f9d⟩,
⟨3246,0xce889981f20c90498244060019,38,0x80f003841b9c6730c4d278632b814c82a7263850dca2f1604203e12e45f6899c25944ed896290b91fd60b3463f0c8e197432fc80d93ee2bd857c081015fa203c57bcaf5026b⟩,
⟨3246,0x67444cc0f90498244060019,43,0x161863d8f9d0dce259c4b68c2e0bd84048219029904142de81330a35195c31f81668c8e27dc4b14a3c1604203e32e865f901b2bd857c081015fa203c57bcaf5026b099c06d067e04b917da267085c8feb⟩,
⟨1388,0x1f20ea07382a4130093048812406000a,46,0x91811aa232e302c2b60fb9215625b44b4056f0bd816c4213843205520a7c7ef8fe0286e51e0b02101f010c13380da12860972267096513b62bba32b826e0bed049404a07ce92c521723fac8ed101e2bde57a8135901b⟩,
⟨3305,0x19a2080038417c0b8058024c122080032818407801c,25,0xff01a2c54944971555153044bc78a90f00ad215bc7ef92c521723faca769604203e4080afd101e2bde57a81358086⟩,
⟨3306,0x11c010007403200b,2,0x21382bd⟩,
⟨3323,0x66882000e105c02c012609104001940c203c01c00c004001c,12,0x12da33a42f6099c21723faca3c1604203e57bcaf5026b⟩,
⟨3373,0x1f20ea07382a4130093048816007a030,39,0x39b48cc153e23c054a4a93140e053417f468b0203127a24f821914372c08407c04304ce036812e45f6899c25944ed8aee8cae049404a07ce92c521723fac8ed101e2bde57a8135901b⟩,
⟨1388,0xf907503901520980498244092030,36,0x183833ec1628d2d19d415b062e93c32888581080f8cba197e57e880f15ef2bd409ac80d84ce03684a1825c899c25944ed8aee8cae09b82fb412501281f3a4b1485c8feb⟩,
⟨3373,0x1d60b60498184092019,14,0x5bd02c9108a4a5891012052bd857c081015fa203c57bcaf5026b⟩,
⟨1388,0x3e41520980498244092030,37,0xcea054215bc8780ff91ff44f489e5056c23b43e7476e101b203c5110b02101f2bde57a813592860972267096513b6258a577426e0d2d0f9632b80430bed049442e47f58128⟩,
⟨3660,0x72832015009303080c003200b,18,0x10502120508311c15f82c528bc581080f95ec146a57c081015fa203c57bcaf5026b⟩,
⟨3660,0x3e41ca0c804c024c122030,52,0x22ec3ea87fb13df1f4c43c04b689680ade17b02d8842708640aa414f8e4c27a450dca3c1604203e32e865f901b099c06d094304b913384b289db12c52bba137069687cb195c02185f6824a21723fac094056c146a57c081015fa203c57bcaf5026b⟩,
⟨3661,0x19d008003841700a804c024c122066030812406000a,46,0x60a0ce90d983e984b6822a12d017b00df85b1084e10c810a000105520a7c1518266258a5178a3c0cbf2bd857c081015fa203c13380da0111286e581080f95ef2bd409ac25c95dd09b8267085c8feb1a5a1f2c0430128⟩,
⟨1388,0x1f20c804c024c122030,40,0x47c1c74142067018280afc1628e4d18ba4f0c726056c1a5a28d480d899c28bc581080f8cbf2bd857c081015fa203c57bcaf5026b250c2fb496513b6258a42e47f587cb195c09280940086⟩,
⟨3373,0x33a0100075038416c0b1049824407e00b,23,0x17042d887860ec425a07d18f9f1f4c267096290b91fd657a4af615f0204057e880f15ef2bd409ac16002c2⟩,
⟨3660,0x33a00f9075038419209304882000c2038018008003800b,35,0x56ec93a9556185c44bc67d8d2d12da24f82f88d161fe231f880b099c203e32e865f95fa203c57bcaf5026b20364a1896507cb010c0b14878056f2bba4b1485c8feb⟩,
⟨3660,0x33a00f9070832412609103080c003200b,23,0xb2494b1220240a393067514442c08407caf615f0204057e880f15ef2bd409ac26701b40972267085c8feb⟩,
⟨3304,0xce865d82000eb07082a012607803080e0060020,23,0x17c4439884519d04fac9f49296244048144ce10b91fd6407caf615f0204057e880f15ef2bd409ac3e58086⟩,
⟨3661,0x1f20ea05d02b81580a804c024c122030,52,0x8e8105049e8cd70068046006385fd24fe0004a9395ba0384098c7648ec7108a1b7c76e143728bc581080f95ec2be04080afd101e099c06d094304b913384b2896295dd0f96021898e0e4c195c4ed85f6824a21723fac09410160ad857bcaf5026b⟩,
⟨3724,0x33a00f907503841920bb049824407e037,27,0x42b89fd152b225a3dec7d30ff512d034682d8886e0b8240404ce101f010c4a1896510162bde57a8135928e258a42e47f5896d⟩,
⟨3958,0x7e81f60f907783a81c20c905f02f0160093,20,0x27f449dc6819559226844bc80c901b010c4a1896512c526384058af795ea04d6342885c8feb⟩,
⟨676,0x67402000f0075038415c0ac054024c07e036018008003200a,31,0x1cd060a02a409841df837407620f0c16dc2d88968194a267096290b91fd65178b02101f197e57a4af615f0204057e880f15ef2bd409ac3e58086⟩,
⟨1218,0x4420f907783a81c20c905f02ec160093,8,0x1eec42b8ae01010251c4b1485c8feb⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨1218,0xce803e41d40e106482ec15c0ac054024c12203f018008003200a,19,0x5554261112f225a3e981520e8c12da021894312ca202c57bcaf5026b251c4b1485c8feb⟩,
⟨3724,0x3e41d0098049824407c030,24,0x1fe21eb42f894782c08407caf795ea04d613380da04b917da267096513b6258a42e47f595dd195c0928094056c⟩,
⟨1218,0x67401f20ea07083241760ac054024c12203f018008003200a,2,0x2611216⟩,
⟨3323,0xcd103e41d40e106482f816009d049824410006101e00e0060020,35,0x31f86170b9c24ea2aacadd8a982aac3c54897856919f643c02cc8fdf204032e865f95fa203c406c94312ca1a2c44d0043131c258a42e47f59016203e57bcaf5026b⟩,
⟨1218,0x7c83a81580a804c024c122030,53,0xead2a1a3d2877c05b1064814845c602e207f8165421386070ade33ec68b11341f46393426110191db83f80afd101e2888581080f8086099c06d025c95dd1f5e4c707260cae276c2fb4125012812da24f474610160ad857bcaf5026b258a267085c8feb⟩,
⟨1218,0x65d81f20a804c024c122030,52,0x19ae14e893f8b8c07f8165421395bb0c0e15bc68b155619f644d08978f9f23f4130849e896d1d18405867410192bf44078a2214ed2c08407caf795ea04d6021826701b419f84a1825c8bed13384b2896295dd195c04a098e056c276c092885c8feb⟩,
⟨1218,0x32ec0f904c024c122030,36,0x10e621149f593e9252c488090293c30f983a3067311c71f3a130898e056c0f9632b896513b60494406c96290b91fd6407caf615f0204057e880f15ef2bd409ac0430128⟩,
⟨1388,0x24c0fa061018807403200c,13,0x2e40b2a109c4ce12c521723faca221604203e57bcaf5026b⟩,
⟨683,0x7c83ac1c20a90498244062019,73,0x5040aa62c6868d0539123a24845a28b9e125e2e986498a9121e015bc2b6090f0fd4329419212cd19be48c871b95c72b5e55d0aab15262a1e39dc8e38e951f5e28d41558b7a17da211492d0ce725943f7ca1b944b29da581080f8086036833f094307fe0fba18b4962899c21723fac1649296240a4880aee93ee2bd857c081015fa203c57bcaf5026b⟩,
⟨683,0x32ec0f90758260126091,45,0x939184224844328d161a34243c96892d20fd4339c650925a10a04ed815585ff27dc4f3894b1220240a371ca7694f42c08407caf615f0204057e880f15ef2bd409ac04301b4025033f03ee84c2258a267085c8feb⟩,
⟨1388,0x67404ce0f9075024c0fa031,42,0xaa690580ff8463035588620e041e543b58d1a194a4b4896709e413ca339c7f01010203e32fcaf615f0204057e80430cfc250c1f74962899c21723fac42812702786404880d901e2bde57a8135925a⟩,
⟨1535,0xce884041f20ea04981f406e031,21,0x8620fa4346865292d2259c407c65f95ec2be04080afd101e2bde57a813587dd258a267085c8feb⟩,
⟨1413,0x26707c83a813009304881f40e2031,38,0x2d00b880b0a24a837389b50fa41c08a769604203e06d009407fe0fba4b144ce10b91fd6214060e0c8e0ad857b0af8102018ba4f0c809125a197432fcafd101e2bde57a8135901b⟩,
⟨1246,0x6bd812604901b808003200a,10,0xeb04de04cc3b70a1b9604203e57bcaf5026b⟩,
⟨1246,0x6bdb3a226708003e41e20d00498244040019,24,0x3ac098c27986e7117a0dd051a84de1db850dcb02101f10a0404892d02cd2bd857c081015fa203c57bcaf5026b⟩,
⟨1440,0x33a210007c83c41a00c905b824c12208003e81d00b6031,24,0x123a24d837d8b8f0dce22f41ba14ed2c08407caf615f0204057e880f15ef2bd409ac3ee92c5133842e47f59012⟩,
⟨1246,0x13383e41d409804982440fa031,61,0xc3b127456c05ca15bc1a3449bc9328b7e14b02f440eb0b7a04cc28d42d00b8c09bc24306380ca50b0a17fc61f8c1c18fc0b34647056c20323b70a1b94ed2c08407c65d0cbf2bd857c081015fa036804a067e07fe0fba18b4962899c21723fac4280c5d2786404892d101b203c57bcaf5026b⟩,
⟨1246,0x99c1f20ea04c024c122031,38,0x5bd0bd1146a3ee47d80b2a054c1b9c166900a19ce4b4468b04de2786404892d08502036407caf615f0204057e880f15ef2bd409ac043012819f84a183ff062d258a267085c8feb⟩,
⟨1413,0x33a226607e83e41e20ea06482c0126091,10,0x1ba0b2a1efa4a1896512c51f5e4ed885c8feb⟩,
⟨1413,0x19d113303f41f20ea064824c122031,32,0xe883a5449506e70fa41c0865285852a8256f893f9134281c2670af615f0204057e880f0086250c1ff896512c5202c57bcaf5026b26384ed885c8feb⟩,
⟨1440,0x7c83a81c20c905802a4126091,14,0x9e187cc19cc406c80f12ca258a42e47f590162bde57a8135931c⟩,
⟨1413,0x19d113303e41d409304880dc062019,49,0xc14047e30fc08c09bf00022e300e184f31018075837d82630dce168068b0585146a2de846610191db850dca2f146b2c08407c65f81b40ffc1f743f0862d258a26705f693b621723fac64702cd2bd857c081015fa203c57bcaf5026b⟩,
⟨2237,0xce883e41d40c904c024c122031,50,0x7f08ca5202256c0ab488410e0456ecade15002a9a1b9c9379195232e49dc2d0131c0faa40587f0101013384a183ff12ca276c4b1485c8feb18fc323865d0cbf24e04f0c809101b0532161426f01282bd857c081015fa203c57bcaf5026b⟩,
⟨2316,0x9401940920380148098048008,2,0x116071d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨1413,0x67441f20ea04c024c122031,47,0x1c482c311da0dce24300df800104280a8c01b04dc04cc28d445e8c2e2786404814c858518fc0b34647143728bc581080f8cba197e406caf615f0204057e880f15ef2bd409ac26701280ffc18b4962899c17da137885c8feb⟩,
⟨1817,0x66881f20ea07082d81600a904f824c12208003281840b003c01b007002e00a,35,0x3e888d48ca52b6056eca9f07192a4e54987220f79108a445088d13c319d2310c7ef95ec2be04080afd0086250c4b2896290b91fd6476880f15ef2bd409ac80d856f⟩,
⟨1817,0x6d433a00f907503841600a904c024c12206102480f004000a,35,0x3fe89e50c2e0e3243c02b785b1084e0850154829f16f40998a1b9604203e13384ce01b42bba339c96512c521723fac67e008609b804a08ed101e2bde57a8135901b⟩,
⟨2237,0x8003e41d40e505e02c0152093,9,0xffa279402188ed101e2bde57a8135901b⟩,
⟨2648,0x2fc16c09f04980e806c02e,15,0x1e20487911422344b1485c8feb2bd857c081015fa203c57bcaf5026b⟩,
⟨3304,0x93030815007c02000f806402e00b,14,0x58d05d608c20cb0afd101e2896581080f95ef2bd409ac15f02bb⟩,
⟨3323,0xce803e417e0b605802a413009304881940c205801f0080016008,50,0x68b09b4281c325c8150f052a4e549858d0f141ef2459023202c914b0445088d05b119d008501140fdf202050dca7695ec2be04080afd101e010c13384ce128605860b08878056f19d404a0a221604203e57bcaf5026b2bba4b1485c8feb⟩,
⟨714,0x19fd05f827c12600b,14,0x165111422344b1485c8feb2bd857c081015fa203c57bcaf5026b⟩,
⟨714,0x36a19d013303e41d40b0054826012609102480f8078020,49,0x9f708462d08674027e17440c9c19605b105941d88722029a19f633a461708bd21e015bc67502bb05800af838c8fdf2888512cb02101f03684a18aee8ce725944ed89628cfc010c13705f690b91fd604a08ed101e2bde57a8135901b⟩,
⟨1817,0x33a010007082e016c0b004c024c12206b030812407c020,28,0x2156255852c056f0b62109c154829f16f40b143d18920258a50dca7a1604203e57bcaf5026b099c267085c8feb0368577426e0128⟩,
⟨3323,0x1b50cd103e41c20be058027c126091040018407801c,22,0x93e10142b76302c61715552aac42ac674912f203c57bcaf5026b010c4a1896510f00ade4b1485c8feb⟩,
⟨273,0x6d433a00f907082c015009804982440c204901f00f004000a,56,0x1838311c48602410dd02e444238d1a2228446c88d0cfb163406fc0de05b1084e0850114000105520a7c1518b7a04cc517865d0cbf203657b0af810202bf4407826701b4022250dcb02101f2bde57a813595dd09b804a04ce071919ce33f004312ca250c4b1485c8feb⟩,
⟨273,0x3e41d40c804c024c122031,64,0x29fa3490a930a921ef20b2488a111a19f616c46740fb9042808a0652856f05081f4467502bf058604441650c7e0e32137051a8dc7286e5110b02101f197432fc80d95ec2be04080afd101e2bde57a813584ce036804a094307fe0fba1f84316899c17da5774673858525944ed826f12c521723fac67e0086⟩,
⟨577,0x6741fc0f907883a81c20d006482d8160093,20,0x27b4495c91812772b6056cca9495272a48406080d928625944b1485c8feb202c57bcaf5026b⟩,
⟨681,0xfe07c83a81c20d006482e816c0ae05602a0126031,30,0x9ed12572460329493b95b22b6a1c087658ec80dbe406076e101b133857b0af810202bf4407894307fe25944b1485c8feb202c57bcaf5026b⟩,
⟨577,0x36a19a207c83a81c20c905b027c126091040018406201c,40,0x185c1f9493a8ca52b760904a930f790552346868b1114223644687f88cfb0ade53b4b02101f2bd857c081015fa203c021894307dd13384b2896290b91fd63ebc80b15ef2bd409ac2d007fe⟩,
⟨681,0xb605702a012607103080c403a019,38,0x58d04640b1e10e425704f51718100c40607860dd01f443810795202e406480c14372c08407caf495ec2be04080afd101e2bde57a813584ce0fba1f8431692c5133842e47f58427⟩,
⟨714,0x4cc0fd07c83c41d40d005802a0126091,8,0x1efa2ca894312ca276c4b1485c8feb⟩,
⟨681,0x1b5007c83a817e09f04c024c122031,58,0x6140c58187e25504a9853a0a842e301fe0b700af416541508d16059432941548d1a2228446c80c8edc2bf44078a7694f4099c1f743f08faf0b401ff82138cea0482044467392ca19f80218aee8585276c2fb426f01b40c5a4b144ce10b91fd604a0a221604203e57bcaf5026b⟩,
⟨577,0xda803e41d409f04c024c122031,60,0x2b6056f0917927f194a325c66b87d1173c14e82c3854217180ff02bd05951a2c44d0154842704824064a2214ed2c08407caf615f0204057e880f04ce036804a094307dd0fc218b44ce0bed2bba339c2c292ca258a33f00430faf202c57bcaf5026b2638168008893b609bc42e47f587fe⟩,
⟨681,0x4cc0f9075034015009304881ac062019,31,0x80c5b704351738270c1650ca504c61f4436602c5124050dcb02101f2bd857c081015fa203c57bcaf5026b099c06d03ff062d258a267085c8feb⟩,
⟨1198,0x133024c0fa05d010007c032014,19,0x11841fa0b1a167e2db85c795fa203c50dcb02101f2bde57a813584ce13382fb485c8feb⟩,
⟨1402,0xdeb84001e20e806c03401920b004402000fa05c02c0154078014,10,0xad8956a245e39fc64b8a0a126a108c5a294ed⟩,
⟨1402,0x334410007e03c41d00d8068032416c0b0054024c12206102e016007c03c010007c032014,38,0x90b0786121e1d943b886b510962a48374056f04ca0a84674057a10980a681fb03f404063b70a1b96042bd257b0af810202bf44078267099c21723fac0da0d16203e57bcaf5026b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨2858,0x7e02a012608002f01700b6059018807c032009,28,0xed81aac1328b9e0a5a0d5815d8445087a0ca8140944b2c08407caf615f0204057e880f15ef2bd409ac3f0862d258a267085c8feb⟩,
⟨3323,0x34dc0b605400e806c028,10,0x3b286b50f0c47e490b090f10961ba042615e9⟩,
⟨3652,0x3e41e20ea07083401920bc05b02a012607d03500e80700360188050014005,44,0x22c648bc81692762b7456f89e5127f185c335c061841110120ad408c06eb0dda33ec7ef90102c08407caf615f020404a183ff07dd13384b2896290b91fd6405898e0c7e197432fcafd101e2bde57a8135901b⟩,
⟨1402,0x7c83c41d40980498244062014,66,0x40b850d126c24742968e44000233a00dd01f404182ca8878056f08022e302728b7009e615e82571019286e5110a769604099c06d03ee87e10c5a26705f695dd19ce4b289628cfc010c405898e05b1048231f81548128197432fcafd101e2036161468b02ca0b403ebc08893b621723fac26f07fe203e57bcaf5026b⟩,
⟨2858,0x9304001f40e806101f00f0076032010007c032008,19,0x13cc5c601d5137e0b0c80c8edc2bf44078a1b9604203e57bcaf5026b099c267085c8feb⟩,
⟨3652,0x99812608003e816407c03c010007c032015,20,0x88a2e3049b042609e62db880c95fa203c512ca769604203e57bcaf5026b17da42e47f58435⟩,
⟨3660,0x9303081600a803e010007c032008,14,0x67401d504283b70a1b9604203e57bcaf5026b099c267085c8feb⟩,
⟨3661,0x23c03e010007c02c00b,3,0xc9c15d82be⟩,
⟨638,0x3e41e20ea04c024c122031,63,0x14dc5d10cfb064e0ca822401a0034e00041328e4d04fc393072200c7085210d4217857a1a2c0b28a25946b29da581080f95ec2be0408026701b40fba1f84316899c17da339c96512c519f802182d8824118fc0aa42d007fe1f5e04449db10b91fd613780940cba197e57e880f15ef2bd409ac80d8585⟩,
⟨714,0xcd103e41d00e1064824c10006101f00f007602000f806402a00a,28,0x65417500d00b1a1654110468b01ba1fe200042b780c7084e10a421a842f2bf44078a259604203e57bcaf5026b25944b1485c8feb⟩,
⟨1402,0x1c209303080f807602000f806402c014,20,0xa5a10f45c60b7009e60fd080c95fa203c50dca259604203e57bcaf5026b099c267085c8feb⟩,
⟨273,0x197607c8260126091,56,0x23e21ad43c3084c08c015e816506e8057e1f4438107950ed6329413f05b1048231f815485a0202c3ebc0888ce72bba161496513b617da1378155862d0fc21f743ff04c219f8267096290b91fd632e865f901b2bd257b0af810202bf44078af795ea04d602180da0128⟩,
⟨577,0xd0054024c12208801d80d806202800f806402800c,46,0x6170ce920244970909084c0dbe1ad45490c7e09900b94aee86e40dce32e865f901b2bd257b0af810202bf440780da05dd0ffc1f749628bed276c21403b8892012540b70a221604203e57bcaf5026b0960267085c8feb⟩,
⟨638,0x4001d40d006482f016e0a9049824411007903080ec070031012008003e014,31,0xcb01ff83670bb030f87200d1a185c39c47fc10122896581080f80860ffc1f844ce12c521723fac63f0cba197e57e880f15ef2bd409ac80d8920⟩,
⟨103,0x334410007503a01c20d005782a412609104001e40d4065030816007003100e0050018005,26,0xad7953e2460019c6529190243426ac46f8ce9187c30c480f14e02c08407caf795ea04d61ff83ee899c236e4b1485c8feb⟩,
⟨103,0x19d0075024c12207901d80d806202400f8064028005,59,0x3fe49e993ca185c26a0033884704fc471463f04c8197432fc80d95ec010c06d0490092a05b846dc12080e11db80b98aee92c50ec42a4817285dd009a511014d020309e42fb42670faf146a03a4258099c286e581080f95f0204057e880f15ef2bd409ac9db085021723fac3ff0771⟩,
⟨681,0x99812608003e81e407803b012007c032014,16,0x102624d820a04ae19a453b4b02101f2bde57a813584ce0960267085c8feb⟩,
⟨103,0xce8024c12207901d80d806202400f8064028005,29,0xfef00ce0b94a2200860bba013410184f217da12c0a1b9604099c4b2c68b02a90fba26700da101f2bde57a813592c5276c214085c8feb⟩,
⟨103,0x24c12207901d80d806202400f8064028005,40,0x4fc0a649f7006725964a9c68b02a9048257b00da07dd258a3ebc51a80e92be04080afd101e276c038476e029a009a080c2790bed10a012c0a1b9604203e57bcaf5026b099c267085c8feb⟩,
⟨577,0x33a210006482a412609103c816006c031,18,0x1ba0ca52024155414c95ec2be04080afd101e2bde57a81358faf276c214085c8feb⟩,
⟨638,0x9981fa0ea074034016e0a9049824411007902c00e006201f,35,0x56bc3e4153e194a39b460e08d10bb0463062e85db1a344f0c7fc1012203e32e865f95fa203c57bcaf5026b203602183ff07e113382fb495392cb258a4ed885c8feb⟩,
⟨681,0x66881fa0f1074039c1c20c9054824c12208803080c4040005,36,0x253645dc79081101cce3fc071b95c62a0c5504a9495122b5c56c87c910172888581080f90202bf44078af795ea04d602183ff07dd13383ebc95392cb236e4b1485c8feb⟩,
⟨683,0xd2106a01d00e705c02d81600a904400d805c02c,6,0x3c30762231045907368e67⟩,
⟨638,0xfd075039c1920a9049824411008003c8160070036018808003e005,52,0x1d904a3c7ab8110225e38dc72015572a2254f8a9f95400556176c3ca876b11be32941548c5d1db85110b02101f2bd257b0af810202bf402183ff07dd13382fb495391b72bba090496592c504fc471480d901e2bde57a81358faf276c42e47f58850⟩,
⟨638,0x7e83a81920a9049824411008003c8160070036018808003e005,19,0x3fe49e993c304fc471480d901e2bde57a813580860ffc4b2c9db0850236e4b1485c8feb⟩,
⟨714,0x93030815807801f00e8064028005,15,0x2c6806c04012bf44078a221604203e57bcaf5026b0960267085c8feb⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨638,0xfd064827412609104402000f205801d00e006c031014008003e005,47,0x34bc9091225225e4f1c652901224b831f872007d119f61b30aac15b02a20541c13f15282a4e54907f78ff01b8e267065d0cbf203657b0af810202bf44078af795ea04d602182ee87fe1f5e4a9c96592c5276c214085c8feb⟩,
⟨577,0xfd064824c12208804001e40b003a01c00d8062028010007c038005,19,0x90437395dd0ade09f896592c52bd857c081015fa203c57bcaf5026b276c214085c8feb⟩,
⟨103,0x9304881e406201f00c805c02800a,50,0x6190c1c188e24d447104ae19a413f84e20d1604820b28033829a01c20a8c10184f2146a2fb407488500002118423001ba1db850dca7014ed2c08407caf81020197432fcafd101e2bde57a8135901b099c06d025807dd258a267085c8feb⟩,
⟨577,0x5f010007d03d01e40b803c,2,0x49b0cd2⟩,
⟨638,0x19d108003c41c80d0064824c122028,10,0x1ba06e72bd857c081015fa203c57bcaf5026b⟩,
⟨884,0x4001fa0d80680274126060,12,0x2b2c2f70a9291021fe002185e895fa203c57bcaf5026b⟩,
⟨1198,0x33a210007203401920bc04982440f205901880a003e016,7,0x188c652827e203c57bcaf5026b⟩,
⟨103,0x4982440f203100f806402800a,50,0x1fe05210ade57742570374254e3458120901224b43ebc221844508882f445f68a351634099427904dd09d213985bf01f407e8019ca1b9444289653b4b02101f2be04080afd101e2bde57a813584ce036812c03ee87e113384b1485c8feb⟩,
⟨103,0x24c122079018807c032014,39,0x30706238a05084623884d58b4419d013c85d10bed10a011801960e4d05760b1415f00670fc24b14a2594e02c08407c65d0cbf2bf44078af795ea04d6406c26701b40960267085c8feb⟩,
⟨1198,0x24c0e8069033016007c01f00c805c02800b,28,0x84628145d10c1c188e0cb067402bb058a0af8a259604203e32e865f95fa203c57bcaf5026b203612c04ce0bed10a0118085c8feb⟩,
⟨1218,0xcbb039013009304401c407c03601800a003e010,58,0xa92953d0bfa0aacaee8ff8236e0e042ed8c8e0d981e8c60a13d8186631a0b008cba197e406caf495ec2be04080afd0086128e1dc896585f1258a4ed84710c6f135625102f61478099c12c02790bed10a05380b02101f036804a04ce10b91fd633d00888397203c57bcaf5026b⟩,
⟨1218,0xcbb0390192098049822007c03601800a003e010,52,0x1f2456c09e195271fde33ec2fe87ad0f96577413f0fa6194a130880b901b2bd857c081015fa010c245496585f1258a31bc4d589440bd851e026704b009e42fb4a701604203e06d0094099c19e8044480f15ef2bd409ac7d78397276c214085c8feb⟩,
⟨1218,0xcbb026012603e00f805c028010,53,0xff91f3a46dc67d93d320244f282610a3504ca09982570c6f11c426ac9658944122a17c42f612c528f05380af615f0204057e804301b400ce4ed814d020309e42fb4428046019e8044480f04b0286e581080f95ef2bd409ac2670128072e267085c8feb⟩,
⟨1246,0x4001ca0c9049824410007902c00e806c028,26,0x7fc91c51f3a46dc9e98cfb135040489e50c43279c406c4ce12c521723fac65f95ec2be04080afd101e2bde57a81358086⟩,
⟨1365,0x75824c06c030,15,0x1f2c42293ee252c488090295ec2be04080afd101e2bde57a81358086⟩,
⟨1402,0x19d108003a81c80d0064824c12208003c8160070028,15,0x329446f827e191c57b0af810202bf431749e1901b203c57bcaf5026b⟩,
⟨1246,0x2000be04982440f205601e00e806c01f00c8050014006,49,0x15251fe055544d4112f19d23e748db8cfb05cc15bc3e595dd0af413787d78a3505940134132826600024b1465f95ec2be04080afd101e010c06d09db020309e42fb442804b0286e581080f95ef2bd409ac267099c21723fac2aa8067⟩,
⟨1440,0x4001d40e407082f816009304882000f206102c00f003800b,25,0x2bf236e1cac6748c5d185c4f0c96290b91fd631f81628cba197e406caee82cd2bd857c081015fa203c57bcaf5026b⟩,
⟨1218,0x65d813009300f805c028010,69,0x7c91354318c6528c9722024a84ae4952822043fc09e989a81886168069682e60ade1f2caee8cea059a0ae816284de0aaa4b3068d05cd0b8c24f44b684c209e44ed85f6885008c211800dd12c52888534ca701604203e57b0af810202c0232e865f95fa203602180da04b0133842e47f5806719e8044480f15ef2bd409ac0940397⟩,
⟨103,0x32ec098049807c028010,49,0xca50df009f837393c3054a4fb82220e4d0f9640482e0925a10a03ebc5e88bed146a2c6827904dd09d213981fa04c200ce12c080d94372896581080f95ec2be04080afd0086099c04a04ce10b91fd633d00888397203c57bcaf5026b⟩,
⟨1218,0x75024c100079035012406e019,9,0x87509ba267085c8feb203c57bcaf5026b⟩,
⟨1246,0x19d1075039016e09304881e406e019,33,0xbd109e41be044f8ca51142471451a84c20dce131063f0c8e13384b1485c8feb2c08407c65d0cbf2bd857c081015fa036823309e1901b203c57bcaf5026b⟩,
⟨1440,0x8003fc1b00d005f027c126060,12,0x2b2a54a85ee8ff5225002185e895fa203c57bcaf5026b⟩,
⟨1571,0xfd075039c1c20c905f02dc16009303f81e40d4037,22,0x89693da193e31c465288ab18fc32e865f95fa203c57bcaf5026b2036021892e0c5d254e4b1485c8feb⟩,
⟨1784,0xea073832416e09f04982440f205902b00dc062019,28,0x1112188c68b08661a3416807d784c817a22c6827904e616fc581080f95fa203c57bcaf5026b0ffc1f743f0899c222e4b1485c8feb⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨2257,0x75039016e09304001e40b00370188080032014,36,0x1ff04a9c3660d16051e31106690b6111da11e41fa020310f42214962943729c0581080f95ec2be04080afd0086099c267085c8feb18ba4f0c80d901e2bde57a813587fe⟩,
⟨2257,0x1d40e405b824c12207901b8078032014,23,0x28d437c04dd11a20fe02d887cb097e13789e1901b286e581080f95f0204057e880f15ef2bd409ac04301b4⟩,
⟨2858,0x3ac12608003c812406e019,13,0x85309ba4078a701604203e57bcaf5026b099c267085c8feb⟩,
⟨3171,0x4ce0eb07202f81700b004982000f205801e00dc032014,39,0x4a9c68b112e19a431bc652829e10fc220c44292c5286e5380b02101f2c0232e865f901b010c13384ce10b91fd6322c16492962440481425f93ee2bd857c081015fa203c57bcaf5026b⟩,
⟨1226,0xe405b824c12207901b8078032014,60,0x238c44b865286e4254e1fa83820d16121e219842f0d1a1d7c2f4458d04ca09e413986318a351654445c3f087dd0ffc0fe02d887cb097e4fb89f593d8252c488090288d11198497076e0fe013384b1485c8feb286e581080f8cba197e406caf615f0204057e880f15ef2bd409ac04301b4⟩,
⟨2257,0x1d60e405b024c12208804001e40b0037,37,0xd3c1cda54ecaa095b20dc848d47d3074118de329443f088327b048806458dc729c0581080f95ec2be04080b008cba197e57e844292c52036267085c8feb203c57bcaf5026b⟩,
⟨3171,0x19e07f838413e093,5,0xff522364b1485c8feb⟩,
⟨3305,0xf107503a01c80e1058024c12208003c816006e01e,29,0x70c0dce228464705b118c654bcad91230197e57b0af810202bf4221496293c910f431749e1901b133842e47f5901e2bde57a81358fb9⟩,
⟨3305,0xea072038416009304881e40e006101b8078032006,30,0x82c501f021f89910ca218de33a4652899c21723faca1b94e02c08407caf810202c0232e865f95fa036813c89e1901b203c57bcaf5026b⟩,
⟨3305,0xea072038416009304881e40c203700f0064012006,37,0x15582a5c44bc8db8c6322361b302d88265254e323816289b211be32bc67495ec2be04080afd0086099c2214962887a18ba4f0c80d899c21723fac27901b4203c57bcaf5026b⟩,
⟨1226,0x72024c12207901b8078032014,34,0x13182c50d98227c7ce8fa619d2234414d01b7040613c825c93b617da496826512c5286e581080f95ec2be04080afd101e2bde57a813584ce133842e47f581b4⟩,
⟨3305,0x3a816c0b104982441000790330160070036,21,0x7860ec41e8c3bf08df194a3e8c7cf8fa6258a42e47f595e92bd857c081015fa203c57bcaf5026b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<88 then (if page<44 then (if page<22 then (if page<11 then (if page<5 then (if page<2 then (if page<1 then 0x7e00f801e803c007600e801c8038006e00d801a8034006600c80188030005e00b8016802c005600a80148028004e00980128024004600880108020003e007800e801c0036006800c8018002e005800a8014002600480088010001e0038006800c001600280048008000e00180028004000600080008000 else 0x10001fc03f007d00f801ec03d007900f001dc03b007500e801cc039007100e001bc037006d00d801ac035006900d00198032806400c60188030806000be017802e805c00b6016802c805800ae015802a805400a601480288050009e0138026804c009601280248048008e01180228044008601080208040) else (if page<3 then 0x18002fc05f00bd01780b2805d80ba017202e005b80b6016a02d005980b2016202c005780ae015a02b005580aa015202a005380a6014a029005180a20142028004f809e013a027004d809a0132026004b8096012a0250049809201220240047808e011a0230045808a0112022004380850108020c0410081 else (if page<4 then 0x20003fc07f00fd01f803ec07d00f901f003dc07b00f501e803cc07900f101e003bc07700ed01d803ac07500e901d0039c07300e501c8038c07100e101c0037c06f00dd01b8036c06d00d901b0035c06b00d501a8034c06900d101a0033c06700cd0198032c06500c90190031c06300c50188030c06100c1 else 0x282050009f813e027a04f009d813a027204e009b8136026a04d00998132026204c0097812e025a04b0095812a0252049c09301250248048c09101210240047c08f011d0238046c08d01190230045c08b01150228044c0890110021e0438154810d0218042c08501090210041c08301050208040c0810101))) else (if page<8 then (if page<6 then 0x30206000bf817e02fa05f00bd817a02f205e00bb817602ea05d00b9817202e205c00b7816e02da05b00b5816a02d205a00b3816602ca05900b1816202c205800af815e02ba05700ad815a02b205600ab815602aa05500a9815202a205400a7814e029a05300a5814a029205200a38146028a05100a18142 else (if page<7 then 0x38407040e001bf037c06f40de01bb037406e40dc01b7036c06d40d981b2036206c00d781ae035a06b00d581aa035206a00d381a6034a06900d181a2034206800cf819e033a06700cd819a033206600cb8196032a06500c98192032206400c7818e031a06300c5818a031206200c38186030a06100c18182 else 0x4060808100820003fe07f80fe81fc03f607e80fc81f803ee07d80fa81f403e607c80f881f003de07b80f681ec03d607a80f481e803ce07980f281e403c607880f081e003be07780ee81dc03b607680ec81d803ae07580ea81d303a407440e801cf039c07340e601cb039407240e401c7038c07140e201c3)) else (if page<9 then 0x4860908120023f047c08f411e023b047408e411c0237046c08d411a0233046408c4118022f045c08b4116090c045608a81148228044e08981128224044608881108220043e087810e821c0436086810c8218042e085810a8214042608481088210041e0838106820c041608281048208040e08181028204 else (if page<10 then 0x5100a1c143028505080a0c1410281050009fc13e827c04f609e813c827804ee09d813a827404e609c8138827004de09b8136826c04d409a4133826604ca0990131826104c0097c12f025d04b8096c12d025904b0095c12b025504a8094c129025104a0093c127024d0498092c1248248048e09181228244 else 0x58a0b1016182c205820b0015f82be19d433a072682bd095c0af015d82ba05720ae015b82b6056a0ad015982b205620ac04b382af055c0ab415602aa05502de815202a6054a0a8c15102a105400a7c14f029d0b100a7014d829a05300a5c14b029505280a4c149029105200a3c147028d05180a2c1450289)))) else (if page<16 then (if page<13 then (if page<12 then 0x60c0c14182030306040c0418002ff05fc0bf417e02fb05f40be417c02f705ec0bd417a02f305e40bc417802ef05dc0bb417602eb05d40ba417402e705cc0b9417202e305c40b8417002df05bc0b7416e02db05b40b6416c02d705ac0b5416a02d305a40b4416802cf059c0b3416602cb05920b2016382c6 else 0x68c0d141a2034306840d041a0033f067c0cf419e033b06740ce419c0337066c0cd419a033306640cc4198032f065c0cb4196032b06540ca41940327064c0c94192032306440c84190031f063c0c7418e031b06340c6418c0317062c0c5418a031306240c44188030f061c0c34186030b06140c241840307) else (if page<14 then 0x70c0e141c2038307040e041c0037f06fc0df41be037b06f40de41bc037706ec0dd41b9837206e20dc01b7836e06da0db01b5836a06d20da0033836706cc0d941b2036306c40d841b0035f06bc0d741ae035b06b40d641ac035706ac0d541aa035306a40d441a8034f069c0d341a6034b06940d241a40347 else (if page<15 then 0x78c0f141e203c307840f041e003bf077c0ef41de03bb07740ee41dc03b7076c0ed41da03b307640ec41d803af075c0eb41d603ab07540ea41d403a7074c0e941d203a307440e841d0039f073c0e741ce039b07340e641cc0397072c0e541ca039307240e441c8038f071c0e341c6038b07140e241c40387 else 0x80a10102018402080210001ff83fe07fa0ff01fd83fa07f20fe01fb83f609940fd41fa03f307e40fc41f803ef07dc0fb41f603eb07d40fa41f403e707cc0f941f203e307c40f841f003df07bc0f741ee03db07b40f641ec03d707ac0f541ea03d307a40f441e803cf079c0f341e603cb07940f241e403c7))) else (if page<19 then (if page<17 then 0x88a111022184420882110021f843e087a10f021d843a087210e021b8436086a10d02198432086210c0217842e085a10b0215842a085210a02138426084a109021184220842108020f841e083a107020d841a0832106020b8416082a1050209841208221040207840e081a1030205840a081210202038406 else (if page<18 then 0x90a121024184820902120023f847e08fa11f023d847a08f211e023b847608ea11d0239847208e211c0237846e08da11b0235846a08d211a0233846608ca1190231846208c2118022f845e08ba117022d845a08b2116022b845608aa1150229845208a21140227844e089a1130225844a089211202238446 else 0x986130426004bf097c12f425e04bb097412e425c04b7096c12d462104b4096612c825884b0095e12b425604ab095412a425404a7094c129425204a309441284250049f093c04a024e849c0936126824c8498092e125824a8494092612482488490106a0988247848e091a1230245848a091212202438486)) else (if page<20 then 0x9fe13f827e84fc09f613e827c84f809ee13d827a84f409e613c827884f009de13b827684ec09d613a827484e809ce139827284e409c6138827084e009be137426e04db09b4136426c04d709ac135426a04d309a4134426804cf099c137826684cc1654130826584c909901be01538cae098e131826284c4 else (if page<21 then 0xa7c14f429e053b0a7414e429c05370a6c14d429a05330a6414c4298052f0a5c14b4296052b0a5414a429405270a4c149429205230a441484290051f0a3c147428e051b0a34146428c05170a2c145428a05130a241444288050f0a1c1434286050b0a14142428405070a0c141428205030a0414040da0500 else 0xb0216002bf857e0afa15f02bd85790af015dc2bb05750ae815cc2b905710ae015bc2b7056d0ad615a82b485680ace15982b285640ac615882b085600abe15782ae855c0ab615682ac85580aae15582aa05530aa415442a8054f0a9c15342a6054b0a9415242a405470a8c15142a205430a8415042a0053f))))) else (if page<33 then (if page<27 then (if page<24 then (if page<23 then 0xb8e17182e285c40b8617082e085c00b7e16f82de85bc0b7416e42dc05b70b6c16d42da05b30b6416c42d805af0b5c16b42d605ab0b5416a42d405a70b4c16942d205a30b4416842cf859e0b3a16702cd859a0b3216602cb85960b2a16502c985920b2216402c7858e0b1a16302c5858a0b12161c2c20583 else 0xc0e181830286040c06180830086000bfc17f42fe05fb0bf417e42fc05f70bec17d42fa05f30be417c42f805ef0bdc17b42f605eb0bd417a42f405e70bcc17942f205e30bc417842f005df0bbc17742ee05db0bb417642ec05d70bac17542ea05d30ba417442e805cf0b0417382e685cc0b9617282e485c8) else (if page<25 then 0xc8e191832286440c86190832086400c7e18f831e863c0c7618e831c86380c6e18d831a86340c6618c831886300c5e18b8316862c0c5618a831486280c4e189831286240c441884310061f0c3c187430e061b0c34186430c06170c2c185430a06130c241c6430886100c1e1838306860c0c1618283048608 else (if page<26 then 0xd0e1a1834286840d061a0834086800cfe19f833e867c0cf619e833c86780cee19d833a86740ce619c833886700cde19b8336866c0cd619a833486680cce199833286640cc6198833086600cbe197832e865c0cb6196832c86580cae195832a86540ca6194832886500c9e1938326864c0c9619283248648 else 0xd8a1b1036186c20d821b0035f86be0d7a15e867d86bc0d761ae835c86b80d6e1ad835a86b40d661ac835886b00d5e1ab835686ac0d561aa835486a80d4e1a9835286a40d461a8835086a00d3e1a7834e869c0d361a6834c86980d2e1a5834a86940d261a4834886900d1e1a38346868c0d161a283448688))) else (if page<30 then (if page<28 then 0xe0a1c1038187020e021c0037f86fe0dfa1bf037d86fa0df21bdc37b06f50de81bcc37906f10de01bbc37706ed0dd81bac37506e90dd01b9c37306e50dc81b8c37106e10dc01b7c36f06dd0db81b6c13f06da0db21b6036b86d60daa1b5036986d20da21b4036786ce0d9a1b3036586ca0d921b2036386c6 else (if page<29 then 0xe8e1d1815587450e861d083a087400e7e1cf839e873c0e761ce839c87380e6e1cd839a87340e661cc839887300e5e1cb8396872c0e561ca839487280e4e1c9839287240e461c8839087200e3e1c7838e871c0e361c6838c07170e2c1c5438a07130e221c40387870e0e1a1c30385870a0e121c203838706 else 0xf0c1e1452c07840f061e083c087800efe1df83be877c0ef61de83bc87780eee1dd83ba87740ee61dc83b887700ede1db83b6876c0ed61da83b487680ece1d983b287640ec61d883b087600ebe1d783ae875c0eb61d683ac87580eae1d583aa87540ea61d483a887500e9e1d383a6874c0e961d283a48748)) else (if page<31 then 0xf841f043e007bf0f7c1ef43de07bb0f741ee43dc07b70f6c1ed43da07b30f6409a03d887b00f5e1eb83d687ac0f562c6c0ea07aa0f521ea03d387a60aaa1e943d207a30f441e843d0079f0f3c1e743ce079b0f341e643cc07970f2c1e543ca07930f241e443c8078f0f1c1e343c6078b0f141e243c40787 else (if page<32 then 0x100220003ff87fe0ffa1ff02c2856c0ff61fe83fc87f80fee1fd83fa87f40fe61fc83f887f00fde1fb83f687ec0fd61fa83f487e80fce1f983f287e40fc61f883f087e00fbe1f783ee87dc0fb61f683ec87d80fae1f583ea07d30fa41f443e807cf0f9c17fc3e687cb04941f283e487c70f8c1f143e207c3 else 0x107c20f441e083b107420e441c0837106c1c482c30834106620c84188830105e20b8416882c105620a84148828104e20984128824104620884108820103e207840e881c1036206840c8ce91030205c40b08151028204c40908111020203c407080d1018202c40508091010201c4030805100826fc4018802)))) else (if page<38 then (if page<35 then (if page<34 then 0x10fa21f043d887a10f221e043b887610ea21d0439887210e221c0437886e10da21b0435886a10d225ac434086710cc2194432086310c42184430085f10bc217442e085b10b4216442c085710ac215442a085310a42144428084f109c2134426084b053221284248847108c2114422084310842104420083f else 0x117c22f045d88ba117222e045b88b6116a22d045988b21162188c45788ae115a22b045588aa115222a045388a6114a234445208a31144228044f889e113a227044d889a1132226044b8896112a2250449889211222240447888e111a2230445888a111222204438886110a221044188821102220043f887e) else (if page<36 then 0x120023fc47f08fd11f823ec47d08f911f023dc47b08f511e823cc47908f111e023bc47708ed11d823ac47508e911d0239c47308e511c8238c47108e111c0237c46f08dd11b8236c46d08d911b0235c46b08d511a8234c46808cf119c233446608cb1194232446408c7118c231446208c31184230446008bf else (if page<37 then 0x128024fc49f093d127824ec49d0939127024dc1208936126a24d04998932126224c0497892e125a24b0495892a125224a04938926124a249049189221242248048f891e123a247048d891a1232246048b8916122a2450489891212222440487890e121a242c48509091210241c48309051208240c4810901 else 0x1308260c4c10981130025fc4bf097d12f825ec4bd097912f025dc4bb097512e825cc4b9097112e025bc4b7096d12d825a84b4096612ca25904b1896212c0257c4af095d12b8256c4ad095912b0255c4ab095512a8254c4a9095112a0253c4a7094d1298252c4a509491290251c4a309451288250c4a10941))) else (if page<41 then (if page<39 then 0x138c27144e209c3138427044e009be137a26f04dd89ba137226e04db89b6136a26d04d989b2136226c04d789ae135a26b04d589aa135226a04d389a6134a268c4d109a11340267c4cf099d1338266c4cd09991330265c4cb09951328264c4c909911320263c4c7098d1318262c4c509891310261c4c30985 else (if page<40 then 0x140c28145020a031404280450009ff13fc27f44fe09fb13f427e44fc09f713ec27d44fa09f313e427c44f809ef13dc27b44f609eb13d427a44f409e713cc27944f209e313c427844f009df13bc27744ee09db13b427644ec09d713ac27544ea09d313a427444e809cf139c27344e609cb139427244e409c7 else 0x148c29145220a43148429045200a3f147c28f451e0a3b147428e451c0a37146c28d451a0a33146428c45180a2f145c28b45160a2b145428a45140a27144c28945120a23144428845100a1f143c287450e0a1b1434286450c0a17142c285450a0a13142428445080a0f141c28345060a0b141428245040a07)) else (if page<42 then 0x150e2a185428a8415062a085408a8014fe29f853e8a7c14f629e853c8a7814ee29d853a8a7414e629c85388a7014de29b85368a6c14d629a85348a6814ce29985328a6414c629885308a6014be297852e8a5c14b6296852c8a5714ac295452a0a5314a429445280a4f149c29345260a4b149429245240a47 else (if page<43 then 0x15902b1c5630ac515882b0c5610ac115802afc55f0abd15782aec55d0ab915702adc55b0ab515682acc5590ab115602abc5570aad15582aac5550aa915502a9c5530aa515482a8c5510aa115402a7c54f0a9d15382a6c54d0a9915302a5c54b0a9515282a4c5488a90151e2a385468a8c15162a285448a88 else 0x16102c1c5830b0516082c0c5810b0116002bfc57f0afd15f82bec57d0af915f02bdc57b0af515e82bcc5790af115e02bbc5770aed15d82bac5750ae915d02b9c5730ae515c82b8c5710ae115c02b7c56f0add15b82b6c56d0ad915b02b5c56b0ad515a82b4c5690ad115a02b3c5670acd15982b2c5650ac9)))))) else (if page<66 then (if page<55 then (if page<49 then (if page<46 then (if page<45 then 0x16922d204b08b47168c2d145a20b4316842d045a00b3f167c2cf459e0b3b16742ce459c0b37166c2cd459a0b3316642cc45980b2f165c2cb45960b2b16522ca05938b26164a2c905918b2216422c8058f8b1e163a2c7058d0b1916302c5c58b0b1516282c4c5890b1116202c3c5870b0d16182c2c5850b09 else 0x17182e2c5c50b8917102e1c5c30b8517082e0c5c10b8117002dfc5bf0b7d16f82dec5bc8b7816ee2dd85ba8b7416e62dc85b88b7016de2db85b68b6c16d62da85b48b6816ce2d945b20b6316c42d845af8b5e16ba2d705ad8b5a16b22d605ab8b5616aa2d505a98b5216a22d405a78b4e169a2d305a58b4a) else (if page<47 then 0x17982f2c5e50bc917902f1c5e30bc517882f0c5e10bc117802efc5df0bbd17782eec5dd0bb917702edc5db0bb517682ecc5d90bb117602ebc5d70bad17582eac5d50ba917502e9c5d30ba517482e8c5d10ba117402e7c5cf0b9d17382e6c5cd0b9917302e5c5cb0b9517282e4c5c90b9117202e3c5c70b8d else (if page<48 then 0x1810301c6030c051808300c6010c0118002ffc5ff0bfd17f82fec5b30bfa17f22fe05fb8bf617ea2fd05f98bf217e22fc05f78bee11a42fb45f60beb17d42fa45f40be717cc2f945f20be317c42f845f00bdf17bc2f745ee0bdb17b42f645ec0bd717ac2f545ea0bd317a42f442d0037417a02f3c5e70bcd else 0x188c31146220c43116021203e40c41188030fc61f0c3d187830ec61d0c39187030dc61b0c35186830cc6190c31186030bc6170c2d185830ac6150c291850309c6130c251848308c6110c211840307c60f0c1d1838306c60d0c191830305c60b0c151828304c6090c111820303c6070c0d1818302c6050c09))) else (if page<52 then (if page<50 then 0x190e32186428c84190632086408c8018fe31f863e8c7c18f631e863c8c7818ee31d863a8c7418e631c86388c7018de31b86368c6c18d631a86348c6818ce31986328c6418c431846300c5f18bc317462e0c5b18b4316462c0c5718ac315462a0c5318a431446280c4f189c31346260c4b189431246240c47 else (if page<51 then 0x199233206638cc6198a33106618cc21982330065f8cbe197a32f065d8cba197232e065b8cb6196a32d06598cb2196232c06578cad195832ac6550ca91950329c6530ca51948328c6510ca11940327864e8c9c1936326864c8c98192e325864a8c94192632486488c90191e32386468c8c191632286448c88 else 0x1a1a34306858d0a1a1234206838d061a0a34106818d021a02340067f8cfe19fa33f04508cfa19f233e067b8cf619ea33d06798cf219e233c06778cee19da33b06758ce719ca33906718ce219c2338066f8cde19ba337066d8cda19b2336066b8cd619aa33506698cd219a233406678cce199a33306658cca)) else (if page<53 then 0x1a9a35306a58d4a1a9235206a38d461a8a35106a18d421a82350069f8d3e1a7a34f069d8d3a1a7234e069b8d361a6a34d06998d321a6234c06978d2e1a5834ac6950d291a50349c6930d251a48348c6910d211a40347c5b00d1e1a3a347068d8d1a1a32346068b8d161a2a34506898d121a2234406878d0e else (if page<54 then 0x1b1a36306c58d8a1b1236206c38d861b0a36106c18d821b0236006bf8d7e1afa35f06bd8d7a1af235e06bb8d761aea35d06b98d721ae235c06b78d6e1ada35b06b58d6a1ad235a06b38d661aca35906b18d621ac235806af8d5e1aba35706ad8d5a1ab235606ab8d561aaa35506a98d521aa235406a78d4e else 0x1b9a37306e58dca1b9237206e38dc61b8a37106e18dc21b8237006df8dbe1b7a36f06dd8dba1b7236e06db8db61b6a36d06d98db21b6236c06d78dae1b5a36b06d58daa1b5236a06d38da61b4a36906d18da21b4236806cf8d9e1b3a36706cd8d9a1b3236606cb8d961b2a36506c98d921b2236406c78d8e)))) else (if page<60 then (if page<57 then (if page<56 then 0x1c1a38307058e0a1c1238207038e061c0a38107018e021c0238006ff8dfe1bfa37f06fd8dfa1bf237e06fb8df61bea37d06f98df21be237c06f78dee1bda37b06f58dea1bd237a06f38de61bca37906f18de21bc237806ef8dde1bba37706ed8dda1bb237606eb8dd61baa37506e98dd21ba237406e78dce else 0x1c9e39387258e4a1c9239207238e461c8a2a487218e421c82390071f8e3e1c7a38f071d8e3a1c7238e071b8e361c6a38d07198e321c6238c07178e2e1c5a38b07158e2a1c5238a07138e261c4a38907118e221c42388070f8e1e1c3a387070d8e1a1c32386070b8e161c2a38507098e121c2238407078e0e) else (if page<58 then 0x1d1e3a387468e8b1d143a247440e871d0c3a147420e831d043a047400e7f1cfc39f473e0e7b1cf439e473c0e771cec39d473a0e730e8839c87388e701cde39b87368e6c1cd639a87348e681cce39987328e641cc639887308e601cbe397872e8e5c1cb6396872c8e581cae395872a8e541ca639487288e50 else (if page<59 then 0x1d9e3b387668ecc1d963b287648ec81d8e3b187628ec41d863b087608ec01d7e3af875e8ebc1d763ae875c8eb81d6e3ad875a8eb41d663ac87588eb01d5e3ab87568eac1d563aa87548ea81d4e3a987528ea41d463a887508ea01d3e3a7874e8e9c1d363a6874c8e981d2e3a5874a8e941d263a487488e90 else 0x1e1e3c387868f0c1e163c287848f081e0e3c187828f041e063c087808f001dfe3bf877e8efc1df63be877c8ef81dee3bd877a8ef41de63bc87788ef01dde3bb87768eec1dd63ba87748ee81dce3b987728ee41dc63b887708ee01dbe3b7876e8edc1db63b6876c8ed81dae3b5876a8ed41da63b487688ed0))) else (if page<63 then (if page<61 then 0x1e9e3d387a68f4c1e963d287a48f481e8e3d187a28f441e863d087a08f401e7e3cf879e8f3c1e763ce879c8f381e6e3cd879a8f341e663cc87988f301e5e3cb87968f2c1e563ca87948f281e4e3c987928f241e463c887908f201e3e3c7878e8f1c1e363c6878c8f181e2e3c5878a8f141e263c487888f10 else (if page<62 then 0x1f283e4c7c90f911f203e3c7c70f8d1f183e2c7c50f891f103e1c7c30f851f083e0c7c10f811f003dfc7bf0f791ef03dd40888f741ee63dc87b88f701ede3db87b68f6c1ed63da87b48f681ece3d987b28f641ec63d887b08f601ebe3d787ae8f5c1eb63d687ac8f581eae3d587aa8f541ea63d487a88f50 else 0x1fa83f4c7e90fd11fa03f3c7e70fcd1f983f2c7e50fc91f903f1c7e30fc51f883f0c7e10fc11f803efc7df0fbd1f783eec7dd0fb91f703edc7db0fb51f683ecc7d90fb11f603ebc7d70fad1f563ea87d48fa81f4e3e987d28fa41f463e887d08fa01f3e33987cf0f9d0f983e6c7cd0f991f303e5c7cb0f95)) else (if page<64 then 0x4d6406c80c9018202e405880a90142026404880809a4193e403c807100c2016402845e9008200e40103ea9003200425a42dd9001200002187fe0ffa1ff23fe07fb8c631fe83fcc7f90ff11fe03fbc7f70fed1fd83fac7f48fe81fce3f947f20fe31fc03f7c7ef0fdd1fb83f6c7ed0fd91fb03f5c7eb0fd5 else (if page<65 then 0x20bc417482e105b20b4416482c105720ac415482a105320a44144828104f209c4134826104b209441248241047208c4114822104320844104820103f207c40f481e103b207440e481c1037206c40d481a1033206440c4818102f205c40b4816102b205440a48141027204c409481210232044408080f901e else 0x213c427484e109b2134426484c1097212c425484a109321244244848108f211c4234846108b211442248441087210c4214842108321044204840107f20fc41f483e107b20f441e483c107720ec41d483a107320e441c4838106f20dc41b4836106b20d441a4834106720cc4194832106320c44184830105f))))) else (if page<77 then (if page<71 then (if page<68 then (if page<67 then 0x21bc437486e10db21b4436486c10d721ac435486a10d321a4434486810cf219c433486610cb2194432486410c7218c431486210c32184430486010bf217c42f485e10bb217442e485c10b7216c42d485a10b3216442c485810af215c42b485610ab215442a485410a7214c429485210a321444284850109f else 0x223c447488e111b2234446488c1117222c445488a111322244444888110f221c4434886110b221444248841107220c441488211032204440488010ff21fc43f487e10fb21f443e487c10f721ec43d487a10f321e443c487810ef21dc43b487610eb21d443a487410e721cc439487210e321c4438487010df) else (if page<69 then 0x22bc45748ae115b22b445648ac115722ac45548aa115322a445448a8114f229c45348a6114b229445248a41147228c45148a21143228445048a0113f227c44f489e113b227444e489c1137226c44d489a1133226444c4898112f225c44b4896112b225444a48941127224c4494892112322444484890111f else (if page<70 then 0x233c46748ce119b233446648cc1197232c46548ca1193232446448c8118f231c46348c6118b231446248c41187230c46148c21183230446048c0117f22fc45f48be117b22f445e48bc117722ec45d48ba117322e445c48b8116f22dc45b48b6116b22d445a48b4116722cc45948b2116322c445848b0115f else 0x23bc47748ee11db23b447648ec11d723ac47548ea11d323a447448e811cf239c47348e611cb239447248e411c7238c47148e211c3238447048e011bf237c46f48de11bb237446e48dc11b7236c46d48da11b3236446c48d811af235c46b48d611ab235446a48d411a7234c46948d211a3234446848d0119f))) else (if page<74 then (if page<72 then 0x243c487490e121b2434486490c1217242c485490a121324244844908120f241c4834906120b241448249041207240c481490212032404480490011ff23fc47f48fe11fb23f447e48fc11f723ec47d48fa11f323e447c48f811ef23dc47b48f611eb23d447a48f411e723cc47948f211e323c447848f011df else (if page<73 then 0x24bc497492e125b24b4496492c125724ac495492a125324a44944928124f249c4934926124b249449249241247248c4914922124324844904920123f247c48f491e123b247448e491c1237246c48d491a1233246448c4918122f245c48b4916122b245448a49141227244c4894912122324444884910121f else 0x253e4a7894e929c25344a6494c1297252c4a5494a129325244a44948128f251c4a34946128b25144a249441287250c4a14942128325044a04940127f24fc49f493e127b24f449e493c127724ec49d493a127324e449c4938126f24dc49b4936126b24d449a4934126724cc4994932126324c44984930125f)) else (if page<75 then 0x25be4b7896e92dc25b64b6896c92d825ae4b5896a92d425a64b4896892d0259e4b3896692cc25964b2896492c8258e4b1896292c425864b0896092c0257e4af895e92bc25764ae895c92b8256e4ad895a92b425664ac895892b0255e4ab895692ac25564aa895492a8254e4a9895292a425464a8895092a0 else (if page<76 then 0x263e4c7898e931c26364c6898c9318262e4c5898a931426264c489889310261e4c38986930c26164c289849308260e4c18982930426064c08980930025fe4bf897e92fc25f64be897c92f825ee4bd897a92f425e64bc897892f025de4bb897692ec25d64ba897492e825ce4b9897292e425c64b8897092e0 else 0x26be4d789ae935c26b64d689ac935826ae4d589aa935426a64d489a89350269e4d389a6934c26964d289a49348268e4d189a2934426864d089a09340267e4cf899e933c26764ce899c9338266e4cd899a933426664cc89989330265e4cb8996932c26564ca89949328264e4c98992932426464c889909320)))) else (if page<82 then (if page<79 then (if page<78 then 0x273e4e789ce939c27364e689cc9398272e4e589ca939427264e489c89390271e4e389c6938c27164e289c49388270e4e189c2938427064e089c0938026fe4df89be937c26f64de89bc937826ee4dd89ba937426e64dc89b8937026de4db89b6936c26d64da89b4936826ce4d989b2936426c64d889b09360 else 0x27be4f789ee93dc27b64f689ec93d827ae4f589ea93d427a64f489e893d0279e4f389e693cc27964f289e493c8278e4f189e293c427864f089e093c0277e4ef89de93bc27764ee89dc93b8276e4ed89da93b427664ec89d893b0275e4eb89d693ac27564ea89d493a8274e4e989d293a427464e889d093a0) else (if page<80 then 0x283e5078a0e941c28365068a0c9418282e5058a0a941428265048a089410281e5038a06940c28165028a049408280e5018a02940428065008a00940027fe4ff89fe93fc27f64fe89fc93f827ee4fd89fa93f427e64fc89f893f027de4fb89f693ec27d64fa89f493e827ce4f989f293e427c64f889f093e0 else (if page<81 then 0x28be5178a2e945c28b65168a2c945828ae5158a2a945428a65148a289450289e5138a26944c28965128a249448288e5118a22944428865108a209440287e50f8a1e943c287650e8a1c9438286e50d8a1a9434286650c8a189430285e50b8a16942c285650a8a149428284e5098a12942428465088a109420 else 0x293e5278a4e949c29365268a4c9498292e5258a4a949429265248a489490291e5238a46948c29165228a449488290e5218a42948429065208a40948028fe51f8a3e947c28f651e8a3c947828ee51d8a3a947428e651c8a38947028de51b8a36946c28d651a8a34946828ce5198a32946428c65188a309460))) else (if page<85 then (if page<83 then 0x29be5378a6e94dc29b65368a6c94d829ae5358a6a94d429a65348a6894d0299e5338a6694cc29965328a6494c8298e5318a6294c429865308a6094c0297e52f8a5e94bc297652e8a5c94b8296e52d8a5a94b4296652c8a5894b0295e52b8a5694ac295652a8a5494a8294e5298a5294a429465288a5094a0 else (if page<84 then 0x2a3e5478a8e951c2a365468a8c95182a2e5458a8a95142a265448a8895102a1e5438a86950c2a165428a8495082a0e5418a8295042a065408a80950029fe53f8a7e94fc29f653e8a7c94f829ee53d8a7a94f429e653c8a7894f029de53b8a7694ec29d653a8a7494e829ce5398a7294e429c65388a7094e0 else 0x2abe5578aae955c2ab65568aac95582aae5558aaa95542aa65548aa895502a9e5538aa6954c2a965528aa495482a8e5518aa295442a865508aa095402a7e54f8a9e953c2a7654e8a9c95382a6e54d8a9a95342a6654c8a9895302a5e54b8a96952c2a5654a8a9495282a4e5498a9295242a465488a909520)) else (if page<86 then 0x2b40567cacf159d2b38566cacd15992b30565cacb15952b285648ac895902b1e5638ac6958c2b165628ac495882b0e5618ac295842b065608ac095802afe55f8abe957c2af655e8abc95782aee55d8aba95742ae655c8ab895702ade55b8ab6956c2ad655a8ab495682ace5598ab295642ac65588ab09560 else (if page<87 then 0x2bc0577caef15dd2bb8576caed15d92bb0575caeb15d52ba8574cae915d12ba0573cae715cd2b98572cae515c92b90571cae315c52b88570cae115c12b8056fcadf15bd2b7856ecadd15b92b7056dcadb15b52b6856ccad915b12b6056bcad715ad2b5856acad515a92b50569cad315a52b48568cad115a1 else 0x2c08580cb0116012c0057fcaff15fd2bf857ecafd15f92bf057dcafb15f52be857ccaf915f12be057bcaf715ed2bd857acaf515e92bd0579caf315e52bc8578caf115e1))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 36, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<5604) : wantedMask i=outRhs i := by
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
      · by_cases hh82 : i<5248
        · by_cases hh79 : i<5056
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
        · by_cases hh85 : i<5440
          · by_cases hh83 : i<5312
            · have h := outPg5248 ⟨i-5248,by omega⟩
              rw [show 5248+(i-5248)=i by omega] at h
              exact h
            · by_cases hh84 : i<5376
              · have h := outPg5312 ⟨i-5312,by omega⟩
                rw [show 5312+(i-5312)=i by omega] at h
                exact h
              · have h := outPg5376 ⟨i-5376,by omega⟩
                rw [show 5376+(i-5376)=i by omega] at h
                exact h
          · by_cases hh86 : i<5504
            · have h := outPg5440 ⟨i-5440,by omega⟩
              rw [show 5440+(i-5440)=i by omega] at h
              exact h
            · by_cases hh87 : i<5568
              · have h := outPg5504 ⟨i-5504,by omega⟩
                rw [show 5504+(i-5504)=i by omega] at h
                exact h
              · have h := outPg5568 ⟨i-5568,by omega⟩
                rw [show 5568+(i-5568)=i by omega] at h
                exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<5637, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Bank19809) j)) : ∀ i<5604, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  exact U25CarryPilot.exactCore
