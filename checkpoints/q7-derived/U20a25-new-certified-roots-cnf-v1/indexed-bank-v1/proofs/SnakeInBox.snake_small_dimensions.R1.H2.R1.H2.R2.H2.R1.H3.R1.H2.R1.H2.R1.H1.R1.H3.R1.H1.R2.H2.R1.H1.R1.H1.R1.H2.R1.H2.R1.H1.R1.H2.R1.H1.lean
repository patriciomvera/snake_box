import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
    let pair : Nat × Nat := if page<88 then (if page<44 then (if page<22 then (if page<11 then (if page<5 then (if page<2 then (if page<1 then (0x48631d0090e29018406053383224f1329100421080201af143c031e0502318a018040200404318a0180411f1818060230dd59304f0908030d02160a02070802022a0a09030909032eab028b30027e4f0908100904019d0c40030d0315070201c0201807040302b301c020190611060201e01807030e050203c4041c190c050230e002cb20510f072907033782082913040332dc01c0160a10010e070303c520020518031d0704042901030612050602eb3487290c1001020c08031b02a201d920010f040b080332dc01cf0220040a09070203cd08180808080408080214111c030c05045b33a10401a4040c030306090236ee04350321050336f22d0803041d06030403211403091807032f8d02b449082f2908101409032ed802a148496f09010211090302bd33d2205b39050401af260a0c1a05042d33cf01800e140d2507053793010603d5010603d1010603cd010603c9010603c5010603c0201008040301b333990f1119074f312107080b0403120b050b0305040309010205020031be018602010183010101e0100807040201f008040341050104b43284380c0228060103ad010503a9010503a038040321050102e9019e2e31e1180809372024190b0131cc201805057a0414080101952b3906180d06011001d0010f0c010209040c0a0101c020100f040201c0201c030905011001d70a0e10080706080101c02010080705060132c201023698018c02020185010204010201c02018070302040700,544) else (0x1a9107061020d0f090335100b0c01071c0d0709031f0a080133a155081311033c070236ef01083801a80208349910102510080729080401c020100304019f2127090f050308042511070504030c09030425040c030309070133e5040801c80402380102202002021801023001031010020208010233d21c030c0d1c018f070333e5091728030185060333e50642030e7706033c01031c01030c0408030103db2fb103a310542018070201b531bc1b02e00b601f180d1c03110c0230a402e1018021120e150808021b02bb1601b11910060404b5328a431d14040f070332dc507f071a050630fa01b608043607050401060a0403b031021005080603260a09081505040c080703120504039b0832080705100305070a0106010102a101a9163201071003130902318c7c04371808251208027131e601832718100f050801061ad20202061ad102023c01022ed903b308670403202002021c0102300103101002020c01023801031801030808020204040201339e4029010f0f060301cf140d0305018732ff01e0030701a708020e020806042d33d901e003071b028301ce1210010707410902328604083404173907023192740c2f181928070236d7032404280503031c0c1025050230ff01f00708063b582008043485120807110f060304872f8603b24028072103050900,492)) else (if page<3 then (0x1b35d33d5020a0204260c022c01021d1f030205061d1402019c0b08042a05075b33ae1b027c0f10230204010902180e020f0385070f121c04010509150b0204b531eb1f241c1c0401170c0a02320b1a1d020405070230b503953302030520030f09012f30871b028301804e121001460a0201a708020707020f070301e0100b030401e001100a0438060201d709100f0533060231863b0410018c050333d43003040c1406032d01f92fd601b0301c0606780b0a030199070f0918050433ef0f07120f083007022f8502b301804020050332b102b121780e0802100f11270b0231b8372020690126070236da0c35030436e605300f1c050201c027020431c61b213807180818080302ea6018072612060302a301af1237040401c130070718050201f008070315050201c03008070513060201c30419100403600197080c04320f070333b62f09172803462007090f0b02318a7b085d0118060332dc01af180f0a110603318a0180600117050401c106190305461a20401f0917070620401f09080f1110010e0a0232d05c643e0d050233af01fc0d375b20060401c01b0204019f300c24040337241b0a0e0c0603100807052007060332d001db1012040401e101061c0e1b010205033a03d61a02010c060204b52ebc1c03a90188050302eb308503bf67040435aa08385030050401c01728030332c202e901bd0226050302a72801980f040602a728019f083005230703180d04081d0b0603318a01e11806040301e535b1020533b10280240304338d03d8380319010408080271018007071206060201872d02a52d32a8045c350803378a042510040301b72c2d33d2111f030f2620051c0309030c051100,620) else (if page<4 then (0x32a55940241b091803080232e14e01fc024201810301170102180c0103953804061203031508010189018734c8020606171108033001cf12120c30060201e0130c032d0502160a08781f050332d37128072105043384502047091728070201f92f8503ea0921050301e302a42f8502d80192200a1e080233ac303817141406022f8502b301b7092f05032d33fb01b73018050333ac095d190302021108032d33fb01b345040401c137020436a05f210707050332c401e70a08040401f1070106040371412317040401c126140410050232d5504f1f01390603019f3029030301b501cb318a3e126e19070402d001072d02a5318a01cf0821060301c001200304018e320f1217050336de24190a12050302ff30f9310197380504018e32200f040432f004b7020504a80f0709070502019901020b3601030109020d0b0301c02117030404b532ae380505120106080201b55b01f72f8502eb018a39070304872f8503ea0c38050336fb0417030436f60c14030402d2318a2501aa082406032d3488713e2e020208070c0a0330a1028b30027e4f21070401b55b01f72f8502eb018821170304140b012f9002f8041f14240f1a1309010601900a060107010612210a02318a01801f221622090702328a5d030117010207080201db100e01020304070201c00f111f0311060101b11ac6020201b31ac50202328804018303024001023001020801020410020133cd0411076e08100202420a0233f20c0a080302020807350a0201852f34bd0265020c35010301230c0236da0107038c180206039b142904061e0f050800,585) else (0x31b87a0640170a32070136da0c090324090603038c0c090329050436f210020510038c1c09031904062d090101f730cf01801031370602030c09031507192b080132f003e707181805032d5b2d32d357204039080433e701f00f0a373c0f0d0f090301e30d080720050232f003a641071424060301b7280818040201b530a502f16011012f070331b87a064017090f070201c11e020401ef010801bd2001b60812080712080334e56b0708190f080a0e090201892d31ba1d03ca07490703338d03ca0f0a0e29060330a403e10207070a0719080356230187030434d6380501a2040501c01f08110724060130a402df3a0302040c343001110b022d33f901df120e050301af1138030430fc0190084f1105042f34ab0d01b3040530fc01900858040501c03008070321060101b11ab6020201b31ab502024001022d33a901f807213306022d33d901f0080724060220010232a96e0c09040208010204200201038c090309031c2507020c038408020b02151e13090236da28020636fa081904060e060202850804032d0807051f0901319179261811082107022d01f931866f1c042c251c09024330df7a064021060331850185241802021c0401170a0231a50c09010618201602092730110d0230a102bb01802f04052f853f02fc26091819100802318a018040200f0503600e080903060807120e090b02328a0e1808060c17110705041b0c01318a0180370a16210603318a0180370a1f18011a080133d16116380402318a0180410e0824060201895b33c9021c601f0938090336da250335040301bb140c21040301bb14111c0318050700,595)))) else (if page<8 then (if page<6 then (0x1c0201e030301c038020401e018060111050102d75028060105040612100a011001d0100e010504060a090101c020100f040201c0201e030301c030020401e0100e01090501042c040802051d04080101c0201008070306013796020f0705040502050c0a0230b630024e304f0504081002120c030201de020e020d0504080210260201c60109060802010d0f0b1024020206120035bf010402e001041201030a083c01980401123c0203123a020501930501123c05187b05012f01b530a302a337062a1038740a0101e132f6040b0f23180712166c0b01018701e132f6106c0c0b610801123c05385b0501018631ac01a8480f061a40300703520c0101b3018733bd145324500701018933a31812025a180408490a0136de080c030336da150318040236e3130903084806012d2d2e2d3284141101f807030c1217780e0202e0123c030302e012033954050236da0c0c030336e30305071c050233a34c030c1018060231d802da062a2404410f0802028e33bc0408550f15010b07440b0101e0100807040301d709100b040341070101e1338440432105021010020218010308040c04090503080802021c01030c0103040440030136e308040321050203a4180403113f060131e5123c05570502318a1f0e12413720070231865b20083d1b06025b02a7318a0180082f0719080202a72ed802d10e0b0a020c2f410a03318a0180083817050232b20608380801020c08025b01f92f8502b301804f06032f8502b30180400f083c070132d458062208381e35080131b87a060859050201f92f8503b337092132050800,586) else (if page<7 then (0x1001e10707090712070130010220200202100102380103180802023e01031e0103060210030101bd12020601c30c111e01090f070101c02018030401e10e0907050d0601082f018029081106070331e6094e3222220408080201e1170705030a0601380102180102300103101002020801023e01031e01030e020803010401013e01021e0102300103101002020e010238010318010308080202060202012f33fb42027c30080721090236d1010703930107038b01070387010702ff402010080601070800021e0a07070709010e0a0a0202d219200704130603019b01ad02082908080806080a0302eb010702e7010702e3010702df010702da010702d7201008040402b3182212060703040409040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f008060141050101bb350f030201c0300807040230030606040201c0300e030301c038020401f008060121050131f5150f111509016918090132ac2a56402a15090810090a0201c020180711060600,382) else (0x1c020020501c11f18030402bf01c329040807090704018a45181e0513060536d608490705050543380510030407070301b70a3803044601ed01a61129050502b301c0020602cf040806105a1006020e0220190d04517f050c100106070301d90719040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c060101e001180605050301d7190f03023306022d31d301b81f09100f3a08670a036001970809073206046001900f091f1a0f0f080201b7308503f50d290408070c0c090b0101e019040205050707010a290609060516070201c02010030401c00f18090f0306070130e60180402010050303d730dd2702065a1e0809340d140c023487320631070185060433f701c31d251008060201b828100f3a08670704019f28082104042d31fd018e11411e010925410a0501c020020501c11f10030432ac3050018404090f0f0803080e0a0711050401c10629010e05030a764019120f05070401c02011040a05030801d808070a04020503050a0201c0201f030401c030020501e0100f0302040601318a0180053b200117160802018e322117070503018e32201801060f0208090010100202180802021e01030e0103060240030132c56801fe060c01860130050207220c0120010230100202380103080802023e01030e0103060220030101c0380705090a1807015b33e76001271d03010e090102160d0102b201c30c111f05020180780705091012070800,540))) else (if page<9 then (0x1b1102f030435ad7e12070920060f080301af12300e04030e724f29070509070301c027020501c126020533df01dd0206348301b90206348f01ad020601a7080623040501af300206348f01b011070811060401c001060f03020430050501c1010633c6404510052f060531d0172945040e042e0805348701b52c030534a83501aa110405180703020c0806042e34fd061e5a180e051e07070b0301e70a080605050201c030020501c31c110f040401c038020501f0080703021c0601338e610f070918190f190901318a0180370c14210602318a7b083d2018060235ab021c29371807060b1401040e0d04192603020c050502eb33b5373f0a050632db01913f030707070504180a01318a01800d3339050234880180570a180502348801804f200901170701328a183f0a07110603318a018060011701021508012ee91d02b2776226060234a6019d1a3a0e050334a6019d1a3a070710070232f004aa0d070907060235f6562a2a18050302b301c02018040431a702b301cf20090106110801338d03944f1e120e13070201b22c03010e050e070201c0201807040301d72404030e050101c11e1907140d06012f339177330214300f0a1f1f120e150e02318a01804020180503329302ad48086007090c08022ed802b2018038280504318a01804020190503318a0180570a180b06020381318a2d0b1f0a1f27100908300104070f022f33a5353248050331b841401046050401b718082804031e625f19070519070310570a4f270a0e050b090334a9780a021c172107042d33af01bb251807050c080900,582) else (if page<10 then (0x1cb2fa1018801b60832010701970902103002022020020204a2010320100202380103180810030140010308020e030136cc4d1f0203040d0701420103083802022020020204a201032018020230010310100202018d333f03033001031008080301400103200103211ab20204231ab11e0206050120100e01077d06024001032004020202020403014a0104201f020231e84702043001036a0104610104100f02027a08070109050061480c0305073507420f0f410c0101e0100807040301bd01d60107120906033e0901767a19030533fe0712030501e010020501e10f0807040301e010090605050201e0100f030401e018020501f0080703023c060132d32603486739060102e931c3113f78050201892d35a10f0415060533ef0f020734b96a0e010712060536d70f0a0f080719280801348701bf02080720060201e1170106051b060201af1435030335ed571a111028060302a301c0012f0807060202339f38018a2e0b060332ff01b808030421060101c0300807031e0601329702a80402019720060233ae29018803057131e601832718051c080800,410) else (0x60010140010130010124010136b84423030122010133c601801d030110010101fc03040e0401320d161e0106020c080101e01e01090b050101fc030903021f0b030e1a1f060203090a0101c020100f060501040101020b020001cb30f7010b091102013c1f0437370d01032119040f24060103af010503aa010503a7010503a20105039f0105039b0105300c0222203006040385012120040c022208012e1c19030336ef1008071108060336a0241a142e05043e5722281205040e2807050c2c04252b01290707071f0f01318a4f360208312117160901594016290702081001150a013218121e040231d010060933020415540906100c0331bc02f75d6a040432f003d4630709050301c0330507040201e233cd11018a0719060435af7229091724040f08012e2ed802b2770940172d0802318a0180053b0f11180c080202cf019807051c1c041807050a0b0101f008070302130602379903041701020c070236fb1b0a170304080702318a0180053b380c03070a0900018001011010020218010308084003012001035919fa02045b19f91e023e050120043c030134ef71370301048220020238010320085810082006011e1ab802031e1ab7020340010308021e030102021c090400,458))))) else (if page<16 then (if page<13 then (if page<12 then (0x100c04030101c020100c0305014001032001031002020d0400018060100c03033e07012d32cf0180610f18060233d1611b0c0402027e6010020d0603018060100c03050302b301dd031d040401fe01eb060c020906022d32cf7b08382522070332d16b10086d120603018060100f04040180601c030502b301f0020601807002065101801f030601e0100c03030638070134b00f15036410080102040517210d0130e3039d2b070a020a0702038c0c41030436eb010603ad010603a8010603a5010603a00106039d01060398300c030918060133af02a0071504403b0908030904140d0101c0201c03030e0601048931e1045c41050331b47e02611b0c06025b651b101405032d358d5b045c0505019f1c41030401c13b020401c11a21030401c020020501cf1c02181c050401eb021804140403070301e11b020532d07477110102060302fb5e020702ae01aa1c0218021a0201090a0201c0201f030401fc0303060402048731e304253741080408090135cb0c080a0e0513070233ad323707170b154e040106080c0202ae01817e03043a03d4020802b101dd021a0201090305090101c020100f040301e00709070803020c080034e10101019d33c6020133b0010132bd010133b40c0201a1040133dc0102038b0187020101800b0200,478) else (0x32ac01c03f0a07110603100103020e020f040030ff01f00f0504384c0614090233a16a060e060502018060100e01053c070130b71b01fd542c5d0310180902018060100e0109060202b770040a01030607020180600d120404018060100f04040180601e0305018070020601e0100e01050438070136e60a290f061b060136e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a19071712080160673701111027070460673701111f18070435ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a1701060b070101c0201e010905022f864503c7041a010306080201c03e020501e01e01050408060101c00f14100c050230b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e030120083803012f8502b3018040202b060133b1040c04080601290f0a5a0b024001021001020420020102a432a3020208180201318a6120105e0913070110300202201010030132880a02065d0c06070240010320010304020e03014008080301043c020220200202201c020230010310100202300c040d0400,428)) else (if page<14 then (0x30a3038a10206905023381107613040201c0300f030301c0350204020a02290a090602338110018303042eef038a10086f0c060401c03f020501f00f030204180601328f200183030234ae03100f040230a20390030710041559060a0e0b0131e1010431c320200185040231f9200183030301c0201f03020c06011731c2202066200b07012eef02ea40090180050202a52dfe03a2200403318020170971050230a302f32f090c0e6e070201c0201f0306050220200185030331b11041030531b1210f051c156f070301c0201f05040301c03f020501e01f02051a061903020408070131e120018c05040131de05740b041006000180010160200202700103101002027e01031e01030e024003010180010320010310043c0301018001032001031001030208020204043803014001021001020220020108180201103002022020020208180202201010030140010320010302040c0301200802020404080301202002022d31fd019f411e0109670803201e020210100202300e020f0400,382) else (if page<15 then (0x28a60601f261206023392027b0303400103100103019d3397020408783e0908050233d701e52d07070502020602020404020233f8482a0186040433f801ee030704031807014337400917050136f018110e010915070132ef010331d9023b400402103002022f85048a020330b801c03f0355050320200202200103101010030130b61801a83f0a0806090f090132e002cd02027a0718093909020180403f0a071106020180403f121005024001032002020222022a0d092641010e090103db2f8502af5b045c44070201c00f3003061b06020180403f090b100602348f69671d07050240010320040c030101d110061830050201e00718032d050232ac0180403f0502210702018d33170a1e05022f8504aa02034001032008020235e6030704030a0603020602020401030201914d030a12020408090136cc4d031c0207050701018d33201807050311080031e601022f31b702018004012f851a02c739081f7a070131ad3708017905012ed2181b516a018f202011280a022f8501bb01af141d100603318a1c03110c03090418780a012eea1b01bb0196193128017709012eea0198340a01960c0d110303100a2927140f0201e0100f03023c060101e01f020501f00f03020438060134c4500a26262a060104872f8603a9096127060101c0300f03021c060130e901d501b7070929060908190a01019e2f85038a10018918100700,516) else (0x318a018708022f21180b0801038c0441060e07060236fc1d03030533a40287018c1c021602010912030b0201bb061f1c040433af01fc020a14247e031b0102090c0136e339031409070601601f0302041724070301c01b21030401c0201c0303060601018d2a183004022d31c2018d6001980708074a090301e32d34c70711480603019f222017070502402817050518060301c021170106050251021842190505070101be1d021c010207070201c0201807030214070034843b040201ca05010180010104892fd901c91f07020305070f1a19274f0e011b02d1018903031b03d109200402101040030120010310023e03012001031004020202023c03015b01f730f00180600102250f09021b03d12903032001031008020202060202040438030132f91b3708213037070101ff060a20040231860553281817060232c51b02ce7c10201007025b32e901806001021c090f08300b0132ae552b1828442b070133c401032e338006127705023392023b400402202002023392026b0303339867020333b54a02033010020233b2126e030332914f02047032d63737040334ab0104019d3390070920050101f00f05051e1906024330b70180403f0a071f080140010310021e03011b01db767a0f05043b080240010310041c03012f8502b36120105e060230861b02d80182301818110800,497)))) else (if page<19 then (if page<17 then (0x1a320020532e102c901881e040501c1021d1e040361241d02011b060336fc010801be0108241d0201091201090801038e2316020109120102070a0101c0201e010504060134c612640a230e10070260019807120f38060332d42501b22107050201c02018030403018e301d1f0204031608000180010131b81a1603071007080a720a016001010801020440020128010124010135ad7e0711312206011e010110010103e01637090401380802010402060301308601e01c157205023c0102380802020404020140020203014201b607122907210115090001872d0187019e2d5b2fce01af490722730c0136e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c0424070136e4010534d437020432fc7d0334040407061b1c0414060203953802020212060201872d34e248030203300f090336e3010603a5010603a00106039c01060399010603950106039038020507050307121c04060e090236960a3e050c270a0e0803070801101d0a09070302eb308503f30c2711070510090132ac245c5f081a070107100a024c3303020202020608040c3303020406020c040c0a012ed802b201803f102a0b140800,455) else (if page<18 then (0x329f010631dc037a0201031807000180010103f0010201b201cf29071111600701200102080102024002011030020104a82802012d32cf01f8071110202108014331d9066104024040020278010338082003010180010340010308041c030104c0010201c03807019004020180010340010308100202040c1003012f8501eb01e01f0908032d08022e2ed7028b01c03f090810090901200103081808030130a102d82a281009600c05090140010320010302040403012d31aa02d423180601500803201e02023808020201c03e01050c0187060338010318010302060217040036e1010603a20106039f0106039a01060397010603920106038f1806011130060136a136072101190707020180350b350406060236f00906011c030121080135901b7e070708120705019907120f1a0706034001883601051c1e060418600b05018040380601051c070132f11b03d21230070713080132b6018078030312060201804137030401a907030e2a0706030180403806040401c03b0301110502018040380704040180403e0305018078020601c0380601050c10070136f0290601050207050e160a00,423) else (0x101002010830481f07120f070133ac019f020232bd72020232ef01032f8503ea400302083802022f85048a02032eef03bb4f0303202002022018080301348859104e21200602318a018d330f080a17070202be2e32cb437a160602329b232e2b0a07090708016001980703152a180702018040350a05130602081801c0030340010320020603010a08781f2305060140010320040202358f022e200a17060334b432230309090903080201c021180204050101bd120e0a1701050119090030a201a21001c0012e01910701338801b71811180301850701328a010231e101022d31df02022eef02f04303022eef03902303022eac03ad0204018005012ed702f4407f04012f8501b301c0170922050702050279030133a5200e127105012ed701b3019f22371806022f8501b301c01709220e700801308a01c020180316060231b0180202021c18030c0a6f0b0101b501b52eef02f210694807012eef03b33d43040101e0180703023c060101e0180711040201e01f020501f80703020c3006012ffa1001c0171803100f460902308a7c4420180a0f2b1b09022eea01ce7c442030012c1a290a012505130f0c042524080103250c0711052210250c180b0130a303a3170861050203903807030e1006013288010431db047c0302308601052fdb01fc156f040201c0201f0302040601329f035d2004025b028f31e1102e050531d90c0804030c1f7d020103180c00,526))) else (if page<20 then (0x2d32cf01f80711014e070101fb0411074805012e2d33e701870402028e2f32f5306f05025a3385014050050230f501ff061337232d070234f901032d34ce020334817a2003022d34e602032f33f1027304032d32ab01f803544806032f34b43203031808020235b2050199030332d451020434c6126e03035d33e7671f0403038c0718030335bf01045b34e807030334b113370346060140080120010308023e030101ff030e13040220010308043c03010233cf019e0105050233cf060e0401860103023b090101f8010612040301f807030f1e0502359901032d34ee02032001030801035b34ef02045b34ed020434c2060180030403931801100402020e0202040c30030134b80a087804030a0851271f28060132f9033047201b25070132ac01b0103f03020221080133ae06126f040203b2524103024001020820020131e7062d24021842070233ae21060c026418070434b3770e19194107110e230a025813073004035713070f21050301ff050d1e120502021e020134a21709200180100602031e12180c021820031f06180c012eeb02ed3012246306022eeb02ed66026105023298710b052057060201c31c20030e1706015001a807120f0f20070201872d31bc03a648381810190900,462) else (if page<21 then (0x180601f06030835070110300201338f6007050c0c0402060c290b0101f731b724015b25060101fc0309191f21060140010201fe0102071823060201fc03091821050240010331f81a2503050a2c200802042002010818020131df403a20200606014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02040301018040201c030501403e020220200202600103201e02023285432d020f05023c01031c0402027c01033c01031c020203012d01ca31dc610403018040201e0402018931bc206f1005024331dc020431df407d03030180403c0303018060020401c0201c02011b060004b1010101c0201c03040201c0201e030301c03c02010181050136dd0106039e0106039b010603920106038f0106038b1c02011130060136dd0106039f0106039a01060396010603920106038f0106038b3c02052f35830672031c061d020109180c012cd6067a06040101bd0a020601c007160a170105070102831e1e031b03031a08000180010102106803012f2f2d33e1026407080751190b00,392) else (0x2f85028b01c7182009060301c01f200306081307011010020101cf102003060f060202a13e3a7a0e0c0601202004030133b301f807030e0829371f033e0b0234885828086c0403070104ac010201c03f1468040233c20180550b1f09083108026003031903061a031c0902038d02420418050236d7251d0e040301c03f0306081106024001032002021d04003286010231dd01022d31db0180030130861001a12f1c060604740901308601e01c06010d060231a24206081006060870090131a23f0306081001050402040a6a0d0101e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060101f731b70180240401319c1b0180061e050131b60401830303039d0106039801060394010603900106038d010603883c03030e10060131b7186806120c06011a0109090c0506012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080231f920087b040231d9401003033299080873040230a3039f1b0271050231d03f0505071a060a6809022eac03e0020302f0704d03023e02b13c021f023e030914021c0c0003af01020102040e101b250702202002023c01031c0402023e01031e010302020180030120010201fe01090813050204010202401b0300,473)))))) else (if page<33 then (if page<27 then (if page<24 then (if page<23 then (0x35f7661f1a0605020204020235b2024037031c23031c0901011a020b1a1b060101ff0608221805024001030208020234e8437e0f040635ab027c040b0a0623080335ad01840c171907060201ff021606260418070101091b1d02010913080132ee10317f050c060201c31c200a0711060140010302100202080810030131d902cc146a07211a150a090120200203010180601f090906290702019d3191018040480810011f090032b20102328701021732850180030130b201c01d0a170604780801338201be054a73050130b201bd0624210870070130b201bd0624170613070230b201c3242604032f861902b1490710040b080330b201c31d28050a06022f8601a101f20710040b09080330c001cf111f0504016908012f02bb432eac02eb018006022f02bb2eef02eb255b42070101e01e01050438060101e01f020501fe0105040830060101c03e01050418060101c03e01050c050201c03f020501fe0105040810060134ae010433a5018903100f1e06000180010102bb01f830f603040e0f02053604021b610e012d33ad01fc0c0344060433af01fc0c0f384c06031c0440030103f0010220010304023e030134af01ff12160402200103040838030120010304100202020e020208083003014001020420020136d703221d031e0601018633ac28083820011a080135af1356580a141d0700,502) else (0x2f02a532860405161c2508030180403f030204180701018040013e0505060202bf338b21101109050917350a0433b301ff2121361030050401170b011c01806309031005041c09031c0180630c100903190b090235f7630c10061d02010a110a0130e701a52024291320401f09080f110d020489308601bb410805131f2309030180403f030401c7041c18030e06020180470830050c060235aa01072d34e93f081801a0060430a1028b01c003052ed7028b655b040535af3c403f0404018040033c0905032d34e93f08380180060535b03b450a30050535af010734b07d0207359815019b20030606030180403f05040401807f020601c03f0302040503028a6060450308060232ac0180403f0a050335aa08380180040501c10e300505050301c03f0604040332e15201ff050c313942040107100c010180403f0504090f0701019d319101804044040c0c080130851c02d85b5718060232d4018018071110200f080201c10e3005050e060235ad7c07122603070707090a0132ac0180403f0908090708011801b70a062003150306200a00018001013281080872040132c51c02cc01934c05015b33c5086d040333dd2219100f09012608031e0240030120010302043c0301200103020838030120010302100202040c0202080830030135ad01930a20220501329b23540302318a02880206010f5507033e0220030132e102cc01850e2d05022d31ab727e0f090731012f01090f290e0234e8437e0a080d060332e102c901880e0a231f070132ee07010831680f08051d1f0b00,572)) else (if page<25 then (0x4043803010180010320100202020e0202040c020208083003014331d9025b040232b206020332860104329c020457040232b20e0203328a084f0302404002022f8503ea02032e2ed802df0b0a023b3808032eef03b337030332880c2f03033280180817080a26070320202003010180010340021e0301018001034004020202021c03010180010340081803010180010340100202020e0202040c0202080810030130b858681709270a2620110f210c0001f831c010010608061103030b37720d0102860180600f10063b070101b5328d01800f401107203909015b32e75f210f520225080232e8750b3010030c0a071f03060c025f30700504030180601f030204380701018732f304180a08027c08020180601f03020c060201eb01e01f060b050203db30b201a01e221e060c0e1f090b030180601f030605030180601f05040401807f020601e01f0302040806020180601f0505073007010180601f060b01022d08012d32e90180601f030e07032d01f92fd6026a740c061633111f0c05070f020180601f0a080606020180601f0c080429070131d01f290206180502260a180b0c020180400b34031e060135ec10102638051c070131b2018d020826061d03080235f760031c060b12070401b55b33e7600324100b02011b0b0132ac01c708300302021a080132e102cc027c0a0213061d090335f7630c1009031403060902713191552b400f060432ac01804708350418200800,535) else (if page<26 then (0x36e1010603a20106039e0106039b010603970106038f080601212006010180403803055b339301c11b011b0601050c0a012f048530a03835542f070401c0032d0807032607000180010150010135af7c1546040108010204400201202002011801011401010e010132936e0c090401400102380102040802013c0102380802020404020140020225040037040c04080703020c640a0136de0d07030403941503180425060101892d32d901f0080741010a0c0b220c0235ba044045040434e04d0190030536e3010603a4010603a00106039d0106039901060395010603900804032120060136d703110403101918080101b532c601801805190e2a03130a0136fe041904060e0601028f2d328b01e0100f030617350c03090d01338d03ca0711132c060202cd3e0503300a0e070234a908067211050501b70a020501c0013003045601a801180920070707050a0101c030080703022407000180010101f83197053d027b06016a010131e40718050c2d4007010180010320023e0301018001032001032f8501cd01ff140a04060202023c03010180010320080202020638210400,417) else (0x602060103023c07015a33a026182f1029070101f0080721040201f00f020501f80703021c20060132ec3f05050710010302134c130c0133ab070977040231fa10100265050233c6160c4c12050131d116061407360211072120100c0133b80e6e040e050132cf3010018304022e6f30a901c01f083a07032e319601c01f19290603339701046f32aa20590605014531fa02042f31e030100185050232d201042f32a5047c04022f3290102065050230d601f0080406021c5c08023291186814040232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f0302042807000180010103f05002013c1a9802023c1a970202100102080102024002012020020140400202780103380810030104b401020180010340010308040c0301041ad00202041acf0202400102100102300802020208020143329235018d04023b1a9602043d1a95043c040201ff050d0f2f050230100202300e02023808020238010308060202019d329b7c0e0302270700432ce70180030136e1050a180623260700,404)))) else (if page<30 then (if page<28 then (0x33fd010332d501aa020333eb4002033010020233ae30500f040234a7112a0180040434a7112a2957060a070233fb010432ca37020302fa21300303019d3390020433de4f0709040230080803010230e001ef083018380671130520110d0201852f34bd022d370742080336d70106038d01065001a8071230050336a03707142e05035001af1206200a070708014330e570503807051b1424120b0201af14240a0805024001031002060301400103100404290400018731fa100189040133c4010232d40102019d01032d32a90202329301023383010331e643020201b430a302f5022c05027132a3020430a3039d020433b40c02040180050133bb010332cf40020332ff1020030231ac01c03f03021c0f070231d10f0d14073602690801339001c00f210f0366070133c61d020232a020020330c101f007080663060132ee070404063b1e0862090131c401c335030431ab01cf2911040532ec030c0c092004080a1e600b0131c401b70c240a30060231c401f1070c1c050330d002c42107170504339421070c04071107033288380401050203190c015f0b0132ff1046030233c60103339801030390133d03021d2043030102d3329010043d050302d33290102021093f070101f0080703023c280700,465) else (if page<29 then (0x71329b0204328501800203319a01c0012f020607215208022c0c00018001015b34b377030334e57202032f34bd026b10050234dd018202032f34bd027304030808020233a75e020333d70671030401b63383224f0f050333fe070140040110010308023e03010233d70a027a050431d0172945040e01033d090110010308043c030101b432bb0718040301b432c20810040332ee1007295709060333ef070f020705035b32d101f8071206073108012e237003022d5b34a2160a6821070234af0206066407070206120a0234b96a070708040e2f080135e301032d35b8020302be32f4020431d9018f020334a8080187030334e501045b34b80182030310010308010301e334dd02043485010433d701800601200502021e0202041c020236d30c20030101e334d7060103021c1f08012d33a901f807051c1718080130cb01f00f050418161108014001020810020133cb0408066406101820090234b86b07051c17090f080133a538065404022d33a901f80721050301f807120f21050201f80106210f12060234a5146a07070c25070334a5146a0721050434b96a07070812170a0802020e020101803d1229070509070133b55a020233cd01037131e67a400402083808290400,456) else (0x4532c7087804023397022051040209170c59040301c03e010504082e070033d40101018001012e33d301840602066a030308450b0131ba021e7404020c044003013e010132c2140202100103040838030101f0030c03061823070110010304200202081820030101891ac60202018b1ac50202400102300102041002010e010132c9018002022f976e01b60a460a660a0909012c1ad802052c1ad70e023e05023c0102301002022c1ad802052c1ad73e020e05020c0402015b01b531c43801800a2e080a0224030f3e0e0201f0030c031f0619030801022d02002fb30390018f030133ab040f0182040132d001022d32a5020245328f01800301030c0c0920020a0222025e0b0101f00c030938050101f00c0321040201f00f020401fc030918200501019d3290040183040232857502050e050134ab0104019d3390020432fa02080b040132857c040a04013592051a40050501349001020187338d02027131e601bd03027131e030100183050201cb2ed803ad700402338f0818630402318001c03f0505170f5112090234b20103019d339702033381010333e351020332910180060c022c0600,424))) else (if page<31 then (0x1f00f020501f106080306050301e332d76f043c55060401f00f05030401ff03020418050235af7c0f09031520070135ad7e0f0918011f070101f00f090315031d070101f00f06221905011b01db762b4f0f030621090231ff01f00f0702180306170901019e31cf1623087f060201811e213f040201ff030607110f060201ff060a030401ff050407180811070102bd2f32fe050408010906121d050418101010014e04051a0807040523090232f10e061c4e220e12080201b432f10e061c4e1f030f090333856a010e130e01110e09012f86028a019f08191f29070230e201a404183f0504018041023c0404048931e1045c200306070231e40824131f0504019e1609231f0c22102509031c028a01c12e1305040180403f03020408070132e15201ff212136103a08022d33ab0801f10608210f0a090201b50c1e2505070601585d06300400018001010e024003013c0101100103020838030110010302200202081820030101f00c03211d05013001023e021003010c010101fe0126020818060240010302080803013e0102301002020e022f03003390010232d301024332d102024332cf0180030132bf0e28200a18060232d83107070907050d59090101f00e010938050101f00e0121040201f00f020401fe01091820050134ab040f0301338a010432c90878082e0500,494) else (if page<32 then (0x36d822021d0201090701452d99067a060501595b33c64048090f081d010405320d000180010133be02047704012fa002ba3505050e096f080131d80f5205026006012ee902ee0f57164c060131de01f00708061a40070110023e03011004020202023c0301100802020206020204043803015b01b530a402c91b0203270c023320280d0102d231da0c290505174827090110200202021e0202041c0202081820030101ea01807f0603081f07012fa002ba0c29030205170e510a02404002027131e67a03033392023b030333983702032f8a02c930080c33060301ca2fce01fb070d2806031030020231f201d429020c0c24070234ac0c2905051748070335aa1030030534a2172948211710070101800103400103018701e332bb0e161a020e080134b96b06030507012b0d0901018001034004020202020c03011001ec030a033406022f33a70196026502030902330a0201b532ee020406020c64080631050b0d01012e2d2d34a02020501917060a0c0135b208061032301e20080201f831ce184f040333fb0104019d32e0020433c63730070905010180010340080803012fa002f40517090c54070231d0080f571646060234a217092048380a063109003299170d63040102ee6105026105012d2e31d902d10e340e2851090101f00f030204380601338509104011070f112909015b33b301866a0708060433b301866a0906031e070201f00f03021c05020192020b01091820300800,537) else (0x1c03e020601f80601050c050302bb0e31030601c80f2c0707070310080231b601f51209040431b601f5150305318a01f8100206010f60080131b601c03828015f060101cf290724040231d81101280f050431d8112a0e071606020f331707065d060101b12a070e03100603101a070707030d070408102b071105060198083b070e030607030e520b0101c0380601052b060201c03b03011c14060201a33f070710050302b803152a040501cb38071704041e21070704053f070304090712070201b7182906012106037a01c0043b0a080f0f080201c038072808050201c038072e0205022e213e0801b6030702151906040401090107080805090151170102a72d31d0154b0d1b42080171329b4b35040101f8060121040201f807020401fe011110200501010d1806130505070a1004520c02070f02270302050707220a030a3503020505121908030a350307170b0e470a0901712fb203957c040201b430a302f520601c04070134051e021107130e2002360b00018001014201014001010a010101a50102400102040802010601014040020201c1370721210502780103380802020404020103df010303da010303d6010303d3010303cf010303cb040333040003ad041d03040236d703041e040536d70108038c030919040536da1e041d020109320800,487))))) else (if page<38 then (if page<35 then (if page<34 then (0x34b96a070f0405019907070804052f33ab01ff08070210070334a5146a07130e060301e332cf018078180e0217080234ad01807e1514050335ad01930a0a1605023485018006731e0c14070234b96a070f120f060301ff081a0e080a060103db31d0060c0d410d5408027132f24c0302400103083802022d31d902c9177404082b08023e0208030134e8437e06040501fe0105090a29060201fe010e0a09050335ab02116b040b0d0620090235aa2020500a0c1d070201fe0111170811060235ab02116b0f040f110f070a0135aa103048040536d802041e1d0205070101ff020c0a2c050204010235901b027c0e050534b96b020b0135060301b55b34c80216062507032e35ab027c040635aa404107040536d701061e1f050335ab16330707090d13071e1d0b045934d202116b0708161a030201040d01067e7b06110703041c04030b01400102080102780602030133ad02820b062a0a370711300a0201b533a9771030050434a20f01072969060334a2100729571220070233ab018d6b07210f11070201805f100c04035c33c6170a1f51171d010301370c0004b1010133b601023388010232cb01024332c902024332c70202019d329b02027131e6350302019d329704018004017132c30408780501338a010433b404080276050101b430bd02ca3b030271070101c0380601050c70070132f91b1e0a071063070101c0380601051c060231b601c3390212050301c03807111060360700,538) else (0x1010600301348d402056040233a538020332fc5110030332fc5a070654050102a620202108060150080132f102040d234806022e2d34a220204149070101b633c906067b050201b72d33e81056050335ba070231070703060d1a0a03060240030134b30609084019160702130306180b07071d14060f330c0132f102047818050235ad027c071131060108010302103003012d34b96b060807042f080135aa01062d34b1771030050435aa202048040335ad01062d34b17a027c050433af01847802040e303c0804072e2302090807070301f902042104022d35a402052f34bd0265060819070234ab086521040334b3066a030533a73d0b070f12060201f801061110050201f80711010f05025b32cf01f807110e02210801080103022002021010020201f80711030401ff050c070a050201f8030421040301f807111001200601368036110b1f050131d94c018601800d0d7d0c1e090134b201802202490b0c1c0803039803041f0404039807051a02041d07015b32cf01f80708171107022d33a901f803052f33a9019202640721070301ff050d0f040334b86b0718090f12070135ad01850e2a0402018d1210301907112708022e121058111f06022d33a50601f90608131d080234a20f0e23482106032d33a901ff03052f33ab018d720819060334a20f31480f12060334a217294804052d33a901f80711050433d801857a080905042f33ab01f8070f0210170a370a00,532)) else (if page<36 then (0x180010171329b0e2f4005013c010135aa08385632050108100202020e30030108200202021e2003015a318c224048050240400202380802010180020603010439020034be1c11080710061307073a0b0135af7c07030e050201f80703020c30060132fe20044d07142d07015b32d101f807050c070722090130d002b118394f21060201f80703021c050201f807061b040230fd02b11809060188060330fd02b1180f72070f07032f35a30703050706035b30fd02b11801910612070201f80705030401ff03020c040301ff060b030333ab018e6a070a07060302b11801880f0210060201f807050d040332fa01f807080a050301d201ff050c010f060234b96a070807040e070201ff030e030d05022f8602e07208100906025b32cf7a027c07110e080334c90711010d0220070101f807050c111f060101f807030e131d060101990707080120060201f807140418050234860188056b07051c070301f807140d0f11060134a20f0e03206917090801039a02060105080404080414080c01010605060709061a06090133cb040e094e130606021125040c015a33e8610304050c0725090301b630871c0382480304110f1d0103380d0003af01023808020206020180030140010308047c030102a3140d21070772070140010308100202040c700301029c07050c310707056d090140010308010302200202041c60370400,512) else (if page<37 then (0x1010200301404002023c040201018001034002023d04002f33ff0184067203030e080201fc0303060830060101fc0303090c2906015b30b655220937091f08025b5b2d31ab01f0010e09031520300718250f0101fc0303011d050201fc03030618050201fc0309030401ff03060810050233a7018a08010564030506080e0b0201fc030c0c0920060101fc01020918011f070135af01910f0719050101ff090310040301fc0318041411060136d701020702191d023c090034830101432eac049003010180010132cf301076040132ff10086e040132ff102003022eef02ea40105605017132c650030131b001d9070907030c0a4c09017c0402027e010302024003013001012f02bb2eef02eb0180250601040103022020030101cd01fe01020c13070b11090101fe011110031a06070134e46a02140505013c01023e0204030101fe0102071820060201fe011110031d0307010201012f33ff018406720311111f090201b331ab72027c0f103131021c0b045b32c90201fd0207152308035b30fd02c9170971171b02013b0b00338901022d338702022d338501800301019d329002080b1161070101d001fc020141050101807c03030301807e020401fc020121040201807f06081320060135af027a0212060a0219070a0133832b0180030233ac01043381067a030232fb4071060401019d329b096c02053a0700,509) else (0x2a4161019070208070306051c170a071007020301050a0e1b07070401fd16290502110960080133cb080202030306082b031e07080202a4161019070a150259090130f301f9261907050501991629050202180f080230fe01c03f1c080c51070132ec30140c0718034e08015d01c0112e090810164a090131ad01d00a0e030618070232ec490e1011050231d20201be02201f070a48090130a202d308030619030b0a470a0101ff030204083006013291552b030101ff03020418050201ff03020c040301ff0306030401ff0504081020060134e4056502144006000180010132e15201f807141c12780801019d31d8112b060e16070210060920220c54070102043c030103f001020404380301040c02020808300301028d173085028b3321060133ad01fe061329430603041c020208180202101020030130a103a20266040240400202023e023f0400592dd90180030101fe0105040830060134ad019d02401f15060201fe01090b2d050101fe01050418050201fe01050c040301fe0109030401ff05040810050201fe0114030335ad7d080e040335ad01880b0d2005010601f8010612050406080a09061a060101fe0111150219060101fe01020f130c11070135af7d0c120818033e080031ae01c03e0101820501018001015a3291041040050104023e0301380101020e3003015b31d902c91771030c2d080132df02ce0183030e2b3d0700,521)))) else (if page<41 then (if page<39 then (0x2d33ab02062d33a901ff03020330070135af7c070e040235af01052ff602cf7c0c092a060101ff03050c2405016a200202021e0202041c020208180202101020030135af7c0d17040201fc0309081005020389030b0602040a070201fc0311030401ff040d07091b060101ff0c0c0a040201ff110704061a0601019c2ee902fd0920204818080134a70c066a0721060201b533a97c018304045c32fc0185730705042d33a901f9030533d801857406040435ab027e05040401fb0411030301f807050c04032f33ab01f8070a071007020199070f02020e060234a7126a07070e0c0702018d7206120917060101ff05030911050234ad01800184010b100716080103880c11030d13060135af018912140c050133d8510193030401ff140418040233846e041f11050201f708061b0708060133ef070f02101106410800048a0101338301022d338102022f32ff0202019d3291020231fb010231e60103318c2b0180030131b7057b030133ac067a030101c03f020601df200302040870070131fb146c0301030306082b0306070301c03f030204050301fd0f0729050202180802030306082b030717080201c03f030e040302a4070f1019070a0703030603052b05052d3001c00f0504270908042f30ff01c044040501c03f05030501ff030204081060400800,487) else (if page<40 then (0x80102042002010b040c04110501200102080102041002016020020270010310100202100802027c01031c01030c0408030101800206030110100202100c020218010308080202180103080103040404030101d127020301e0100804030501200103100103080202450400070708120f1907051d430a01018060100c030306070101d70a0f09040301d7091001080605070101e01008070302440700038a01800201019e31cf1623087f060140027e03014004020202027c030140080202020678030140100202020e0202040c0202080870030140200202021e0202041c0202081802021010600301140d021518101207020e01cf22050405050401460a012d018834a50477050233d410644004015b34b60864023e060135b2185f04040202023c030133af02910a441c08060202060202040438030131d2403302330501019e5b318b22370918070234a50477100402020e0202040c0202080802025b2d33e0450183030530410900,362) else (0x8040c03011b02d10189030330891b5101f94050060331fa01e30d501d2006020818020231a301e10f186305031b03d119030310100202100103080808030120010310020603012001031004020202020449040033d2010233a701022f33a50180030133a106122a6f050101b533950140040201b5339301053b050233a1063c1e51050132f91b213f040232f91b322e0402338c08402130050101f0080703040602060103021c0701124026131805010b060140390612070101e0180703040612060103020c070131fe01e0030d500126100909013386204039060501018a308d02d0072a10050a0306013b0c0233fc054039040301e0100f0302044807000180010110010208010202200201200102080102021002016020020270010310100202100802027e0208030101800103200103100404030110100202100e020231cf01e35d3d040318010308080202180103080103020602470400018060100e010504460800018001012d31f102bc0324293b24080134b90631074405021020450300,386))) else (if page<42 then (0x1e0100f030501e01c020601f00c03030638060201e7090c03041c21070202af0c0a0c03091f1940090102c5080403053d060201e0100f09393f06010f0c031d100f05053b0901181b03d12e040101f00c03091805011802ec019a14040101e01c0303060806012d33ba100183040233fa010433cd027e024c050001800101181b02d1018d22050120010120010204010202100201602004030101f00c03030160200202700103101002020c0202030101f00e020201fc02014b0400018001012d35a8020334e501045b34b8720303432f1003022d35b0020334e57a02032f34bd027304030808020201e333d7060180040333f60f0203038c07080120050133c8160a08711f060110010308021e030110010308041c030101f708060a1805011010020231d101fb0735095706032f34b43203031808020231cd02912a60040406022eea01ce7c73222c02070233d413018603035b34d002045b34ce1f03035b34e60204348e070110040102d32e901b02e05b28100f080101f80712060a050220010308020e03013680361c0d040120040c490400,405) else (if page<43 then (0x1f00e01054102060233bc061103080e01050416100f0901390a011a043c2122050101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e0301200103100103040878030101cb04111c03094707012001031001030440020208384003012e52020201ad4f032e04010c0420030110010304081803016001031010020233af01fc0f0c295b06031c041003015b34a70c76011d0f070120010304020e030120010304080803012d31cd01e010143c1d200802600103041c020210100202700103100103040c04030101806304180a0806022001031002024d0400181b02d101ae040133fa010233d101022d33cf0180030101e10f070503047d070102c50f080403057c07012d31cf01e0100c06060301e0100c03030678070101e00b060b0309294f080131fc01e10a44040331fa0201de100216270c0802121b033004084507012d31cf4001a01c0606181c440a0101e0100c03033e060201e41b020502850808080403053c080231fa0201de10021606030201de10020d050401e0100c030938404c0800,413) else (0x33a30467030233f83e2f0302602002025b31dd01e0100f0a16070310101003010180010320020e0301181b03d11d0402018001032004020202020c030101800103200802020206020204040851040001f00f03020418060130f0018048180718030e08010180601f0302040850080003af0102101002021e01030e020180030120010310047c0301200103100103020878030120010310010302404003010e022003011001030208180301600103101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e0105047807010b0d0601070109304809015c2c339b070b04060c0f121113450d0101e0100e01053c060231a902af100414050331f801e0100e0a050301e0100e0109050301ed060b010207060301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22400a0101cf0e10110144060202bf080601073d3d4e0800,374))))))) else (if page<66 then (if page<55 then (if page<49 then (if page<46 then (if page<45 then (0x1f806011110050132f37c150a040213031107040b06015b34cc1c040756060001800101080102042002011e01011010020135aa0838560a0c06011801021c04080301060101018219d60209018219d52002085806021e09021c010233c801890d120402180802020404020102550200349e01022d33f502022d33f3018003012d33e8086124050104030b0103120601039c0105039801050394010503910105038d010503880403111005015b34c81e020b0501359c01022d34f102023499018502022f33ce180801830502349e01045b33f302042f33f1027e04022f319702b10d0102070702070f43300d0201e134e40f0302329401e01f0908032d013f0a0a0235c601035b34ef02035b34ed020302e015027a04035d34b439030303a6010403a30104039e0104039b0104039701040393010418040242201806035d33e701800604025407000180010130b71b02d12e5b050230b71b02fd540920060110021e03011004020202021c03011008020202060202040418510400,379) else (0x2d349d02022d349b02022d349901800301210d0b186e050135ee010333de5639030101d001fc020401807c02012105012f35831e621e050102e0150261190501022d358918740c06012d43328f0629110709070f0307070f090710012f349502042f3493067a065a06000180010108021e03010804020202021c030108100202020e0202040c10030101b52eef0383303705026020020234817a02032f34b40204308a01e0180d1a050308180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f04025b34ce020433f61807015905002d2ec5018003012f8602b2771039050133832e23571905012d5b34a22068040b1208012e2360030201f807030e1005012f2ec1047c040232f3710b071d045807000180010106022003011c01d201f906051d06011c0101080103021010030101f8071101060a06011801021e020803010401011e0102180802020602570300349c01022d33f302022d33f10180030135cd69020235c838020335e818361c040101e333cf01800e14560600,393)) else (if page<47 then (0x703090804291807020505073106112807015b33ca2304120c180712090201a001901f090f19100f08035001901f090f1913020a0a270b0134c20103135a26030130fc02d30e0a6818060134c201035d33e76d030234f00667030234c45a1313040132eb0e3249040301ff0302040810060134c45a1b0b040135a90f0829490602060a090106045a1c040435c00a6e080402046008000180010102041c0301040418030102100202040c02020808100301602002022d01cb31f80f0b1e07030f090401cd30b201e01e0a050a080803021e025f040001fe01050408105e07000180010159328101a30455030c1420090104021e030104080202020618030104100202020e02020808100301602002022d01f9308601e01c0c06052d31ff01e01c0309031408032d01f931e105230305090b0903041c0403011c03eb0202018001032002025d040032e102c9087f0618060135af7c06030301fc03030e10050135af7c150f5c05002d34ee02012f8503f00201018001012eef039060030130a302da40084e05012f33ce20403e05017c04020202022003011801011c01021e020403011e01021c04020202025b0300022d5a34c701805a0600,440) else (if page<48 then (0x20e0202040c02020808700301019901020b0105020207220f4f0c01023e0202043c02020838020210304003011c193401fd01020c063b1205380c016c01d00b08090304020734330b0120031f0204063207012a01b607090f05061f090f0a0202e022022a0d092607012d018834a50477050231e00d142008151220080102010301f92f8501eb482d0b172b150901021c0d0135ab027b08040202060202040418030134b82a0a36040330a402d11e1b050408101f100a02020e0202040c02020808100301048931e1043d0403028e33ac04402d150a070108650a1709050131d808090117190707162e04610c001c03ea020134c001022d349702022d349502025b33e902025b33e70202338f010234af01035d33d413018004012905110179050101e01f030204087007015b33ef02045b33ed011069050101e01f03020438060201e01f020603010d0b03020c070301e01f0306040401e01f05030501ff030204083006020705050806052407021404060b0708214008015b31e901e01f09040430013f0a0102ad0c130903080c243d090101e01f06030835060246019a1f07020902131a050a0201e01f03060833023b08015b33ed01403905011503020401070a260a360a015d33e74d0302012708121f0c0602032508330a33060102a80e11090404300905320a0101e01f0903082d0f31080101ff03063803020a02022d0a015b31e920281001971009201803040e2b600f00,534) else (0x3ac31d90e720e05022f35aa020434b971040b0466060001800101203e02047602800702013e060501f00f0702041427160218140b0101e333dd01403113060133da01fc06021c20470702080102041002010e0101048931c5080854080c07012d31ab01f00f0a0631331009020801020c040803010601015b32b301f0153b371007026f19e802077119e7086806020e07020c010208080202040402010265020034e8010234c101022d34bf02022d34bd018003012d34b640310a0e060103860d01020b0501339e427d06040135e601022d35bd02022d35bb020234dd018d02023384018502022f34bd02042f34bb027e04022f34b00840430502318b075e20040231d901801203023485010333df010433d409018003035b34bf7a030334b90140310e050303a6010403a20104039f0104039b0104039701040393010434b9780204080402720805035d34b10c740604026408000386010202ea0180020120027e03012004020202027c030120080202020602020404780301201070610400,384)))) else (if page<52 then (if page<50 then (0x33e3010232c620020104b431f0020233dc0c1b0301100101080101040101026b02005935b702012d34e702022d34e502022d34e30180030134b10107018934af0801403106080801358a010434e101042f34df02042f34dd02042d358b02067a05025d34b701202039060234a908067204035d31f102be0801403108080234b108012057050334b10801710602066a08000180010108020e03010804020202020c030101e532fa2b5704022d35aa02032d35a802032f34bd026b040308080803011002060301100402020202040301038c070107016906006f2ee50202592ee3018068040035be010101b733d4018c03010180010106021003010c01015b33d90180030234a9080672080906010801020e020803010401010e01020808020206026703005935bb02012d01b634e1030101e333d4018d030134e601022d34bf02022d34bd02022d34bb018003015b34b20701206306010d6e08030234ab0e6f060f05012d32ab01ff101117500407090133e2522904660500,376) else (if page<51 then (0x34d6010101e301025b01022d34d4020133fc0101018001012f34b8780301018933e17303012e35a267030103dd2ed803914604015d34b42003010801010401010273020001e134d50201358d01022d358b02022d35890180030102983f0402142404081e09012f3583018003023585067a03022d34ba4031040232cd02b00e0a0707041e261a0a02338101fc0608064f21070332d902a401090b11033c1f090334fd0106050911033c021d0406720d000180010102020c030132ad181b02ff4b080602020602020404020235b07a0602087106002d34e102022d34df02025b010334b301025b34b1020201e333d7018003015b34b9014039050131d70e2a0a171a16070132eb0e1220490502052a0a39020408070101b732eb404906027007000180010102040c0301040408030101e32d33ba02402e0602020e026f04000180010104020e030104080202020608030101e32d31ff01bb41030a220802040c0403011002026d04003481010133d30101019d32e6020132d001012f34b0018803010180010133d010205e04017132a30241040132ff10083e6b0500,411) else (0x35ab027e027c05000384010202ec010202cf01020202018003010240400301018119d60205018319d504027c0406017c01030202027b040001fc020121600501181b02ff52040101fc020141040201fc03020401fe01212040050102ff330d103505011b6b01e01f05043813137a0a000180010131e009043b16021807011c03c902025b328602b333170d1208080102020479040035b00102358701022d3585020234ab0102018934a90180030101b633cf067a040101e3319702b00a02030732080233b2010632ab01f80d1b040332a601fd0c0307122040080134a3030a03181c040c34090134a301021211051e1b01230a01338701f80d124821060131d049170d1b050132822901f80a1c02021e261a0a0134a30e08120f12070721100a0132b101980102120a200325090301e3328601e70121180712080234ff0d12291807050d0f090134a30312110614041e0c14060b0132a702912a4504022d35be020634b8010633de2a0a3902047807000180010132c401b11e01c0171810120e090202060277040001ad01bc040803040313130703760c000180010134fe023e030234fe10304c04012f358306750805010402060301040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135d9010135ad010134ff730200,489))) else (if page<53 then (0x308d02d70208319501cf0a201005050a01b60a20030d050a080316121703070710070809031001d010080a0706032e07090b020f05050f08071b08080806080c02319601f00807180207070211190e0703060111080312200601060b06035602eb0e0109100604029f1e170b180601020708060b0205170303010d040101870900359a010103ac318b65030101e0100807040201e0100e030301f008060141050101c0300807040201c0380601210501038215020101c0201807040201c0201e030301c038020401e01806011105013f050507100109040c09011c110803062d34da1207070906041e190703060e010b080102f9080703020c08070202df100e0109060a070101c020100f040201c0201e030301e0100e0109050131be0102039f0103039b01030397010303930103038f0103038b0804030101c020100f040201c02018030301c030020401e0100807030501020d23080709020302110201860c000180010131e00d04102008151208012d35ab066d0a0181060030810180020131d302040539040e280180090001807f020035ad01022d35ab01807e04000180010101ff413b027d050035af01022d35ad018003012d33ad01fc0c092f060233af01fc0d261140060133af01fc0d024431060133af01fc0d12251f210701338702a40d261f131f0701338f029c0d262d07030e0c090135d8027e027c0500,511) else (if page<54 then (0x1e01030e0208030101c0200717011106020b029d07050c140e0a04060c02080e0e020e2306070b05021e190713040302b62611070c040308080201af181910040401c02007090f05030c2808030507080703200b020702b63707040507030503070a0101c9040b18090f03010609013801a81b04050330070301c020020501af18191004041c140c0309040f07030c018f20310b05030c08030289083007080505070104010102b30806015e05023e0102221ab60203221ab50203202002021e0102300103101002020e01022d1ac602042f1ac5040c0402380103180103080802020602020101b7010901a70802040c040b07032d2f2d31ff01e010060501c1030b020807060301e0100801064106027501a8070708021007050106120f28050401910e0121160a06042d32fb01c0300405319601e704050807060301f107030421050201c0310e051c05020a3505040107070901170a022202af11010f3f06035b32af01b70723170707030703021a040803020c0e021e1a070502d7021e0218050501b5338310110f02080703060502110d0201e11707050c050201e019060533050330a201b101dc1d040401af121f03052f8501bb019f2404062f8501bb01c0031d05052eea1b516a018f1030110805018d0401a229040d100f0803141104080703090c080302ca4603071001030b090101870b00,503) else (0x7111335040407050a21040501b201bf1029040401c02018030401e10e090705050202a937040c0c0703020d09010c010131c401b60a1f12070717080201ff0a0e0a07052b0703019801a618022f0907070b090101e010090604031b01830401ca22040807040401ec0405030338070202aa0e3a080403029e18290e011e060232c503020c1005042d01e332be071f022f07032fd81b4f01fd020903090c20130b0301c0013707040301f10a0418040202ac03300f09150602380197110718050508080613040602bc010838019f091004063801a807090f05053801ab0d0b04191007030f05230305190f20030433ab04060e0404190f02060d0b041907090f070201c31a0a18040301c0200709010e0602028809100f19130603019f1034100403019f241d0305043401ac0c04040719100904018d01a63003070907030c09022d02e303180404038907030e0901030b08020c0804030c0a1507030a01b60d040f0a10050a0902510291100f30050301af121f17040302d90820030508060a201110060402e120070907050302ca3f0502030710010609030185019f07180439060401d70a1a03040802a9092a190b04070302ca460307110303070331e80e0209060f021d0209031a1f050108050202e02902030517030403050a0b0138010201c03806010523060220200202180102300103101002020801023e020801870400,514))))) else (if page<60 then (if page<57 then (if page<56 then (0x221ab60203221ab502033e01030e0103060220030102ba0503071e23060234a307070404060c0f12110a022d32f901df030508020e0208071907031f0a0101c0300807051d060102ba1509011127060201b001c33203040c12200a180502010c15270e0a060201c0350a050c07060201c00f1107170118070101c020020501c007191e01051307015b319702bc0c0c02020f052b0a02019f180c1428050201f107030410050201f10707050b050201c80718013905030185019f071804360603019f243503036001980711102006041c0c110c180503019f30020501b718020501cf1811030501c00f1203041e01a201370717060302c9310e030402fa010602ee010633941702080406380707070404121e0307020509070301b718240507050201b7182903040609060b1e050401c227200117010607020a07070507040602041724030112060130010220200202100102380103180802023e01031e010306021003010711010f1a07060401b718290601051c070201b001c33c03044902b304022d0e060301b001c03f0509050301f9070f02101a070707130a02029e152c070e040f070218070804111f06031f0804111b05040804240804030f07010185019f07183a0504019f223707050d01870700,466) else (0x1e0180703020c0601590201e10d0f0d0425080201f807060b04010198019f05020a0e112907070a0b0101e007090f040401b1040c040b03350702019101ac142803050f070231d527074d40018f21090f0702130c0a0e030283111e0f01090507022003100a0209060131b71317240301030402080a01019f2808210404019f1031030501c00106020b01091820060501c31d100f040301c30429030c05030401ab02020829060602ec01070291040c040b050301d6070d130a150a070302f40403090403080306090101c020100f04031907100502050305080201c0201f030401c030020501e0100f03042c0b05030c05040c141c0309030302040901210612060e050201c0300f0603050101a701073011031c0702318e0d1a0a0e0a0e070201880a00018419d40201018419d3020110100202180103080802021e01032419d202052419d1041c04030e010306024003015501d6010709090f070301e0100807053d060102a40b071e12050202aa110601210f30070101cf10190601052b070102b6010702af050901211728070102bd1008071905032001c01807051406032d32fb01df03052d34ad08071e050501c31c110804030e110110040508020e02080712070709022601ca0f071008071b0509022d32f901b7390b0422070120010201e0100f051d05023010020238010308082001870400,504)) else (if page<58 then (0x2b30806011f2018070201c02010080705012002060301400103200402020202040301019710102026020189070002b201060401d10b100f050301cf14100c04030198070812040501e0100807040301e70c08030401e010090204050301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e300701018101d0140d2f0502061b0f031d050231f002d6020807110f070202a501075001a8071110050407140d280403029101030309040b07040291010f0807190603019d30a901c0290502080703018801b60802310504019f082112070721070101a708120807031f1f080108062a030401b7280818040301c0010507060b380404060b10030503110d280404061b0f1904042d34a10721210707031e090101c030080705050201c0300f030401f0080703021c0601182703020c07050418090101d9080106050913070132d801e00e0b06052b070201e1061206031d06035001af12062011071008021b6b1801ce120703021303260b03019801a60a0e020807111807110b01321404030a04100701050304030e0504029c0312131c041f070301a201b20e310e030d070301c0010507061b3804041807080429050434a3070708021021170804029c3f030e1007060301d72404030302e9600301030e060138060107070310010d090101c020180705050201c0201f03020c01880700,521) else (if page<59 then (0x13029d0e01071d040f0a260a0102b329040f04022101fd020903070e200e240a0102ba2902080b050202c7010502c2010502bf010502ba010502b7010502b3300c0222050101e130f6028f210807020f080202bb010602ac07300908050201e130be02e81108071f070107062a1907050301cd022e02080205031c090102b82b0c091b050101051923040c020c0105040c0c0102be1e1903040289180705140717070202c91f19070314060202c9300206080403210407090c0318090c080705120a0202bc1d3807040301e92018030407060202d9010701e9010701c52018030502fa0e0907050208070102b329070920050202d9081808100708070801070c02ab08010526040a0406180c0202ca0711101a011d010909032d02df041a01030608080202b329030d120207050304018a0b0010100202180103080840030108023e03012001031001030804020202023c030120200202380820030108021e03014001030804020202021c03011030020220100202380810030140020e03014004020202020c03010838020220200202200103081802023001031010020230010310080801890400,424) else (0x1c030020301e010020301e7090c030401400103200103100202018d04007e01e0110b0309060201e0100c03030638070102c5010602c0010602bd010602b8010602b5010602b0300c030918060101c007191c03050201ae0201e01505020111080101c0201c03040d3807030603030e080103121e2d040401c020020501c11f1c0309050201c0201f030401e01c03030608060101c020010f010e05070101c007190718050301c020100f040301e0070907080302018c080033e10101019d32c6020132b0010101fc02017004016001014001010105041802011d330801300101240101220101019f1e2a030301bd0327030334a307180a20180602019f1e301214050101bb05201f0402019f340205061d1e01021206011001010105041b2418060301be40020401e0071701060e060102bc23081601070d070101e01e01090b050101c0201f09090501080101019f10410303019f1031030401c020020401c7010501af1819100f050234c12a071001020c070201cf0828080706060104010102018b020002bb0729070927060113029d0e0107021807052d01f00f09011703130a26018a0b00,424)))) else (if page<63 then (if page<61 then (0x20200202201e020230010310100202300103100e02030101c020100e01018f060001e015020701053c070101b001e01e030501b001f0020601e0100e01050438070102b20e33030502c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060101c0201e010905022d02bf043a010306070201c0201f030401c03e020501e01e0105040806010183019f0d1e161e010904040a01141d0b05030c03018e0800101002021b02d1092004031c01030c0440030120010310023e030120010310010304080202020638030170018c030c060a312308014001021001020420020101c00b10081c05010818020110300202201002023c0410030101c020100f040101bb0c2406040240010320010302b13c060510050304020e0301400802020206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101a11f3c030201c0201c03018d0500,362) else (if page<62 then (0x200103101010030101f00f09011304071907090f0b0140010320020e0301400103200402021c0308042905031c030809081c030c080101d70907110f0a10050a090101e71803022b050201c00f300302041f070201fb04030d040232af0103400103200802020206020204010301ae0201db120f0104070202ed060a0303050201c020190602080601328302ec12020705060101b7181118070503070101ef0d030a0402019c0c09012d0a031109090201ef090706040230fd6105020401062219070314010191080001e0100f03023c060101e0100f0306050201e0100f05040301e01f020501f00f03020438060101c0300f03021c060101c0300f0306050201c0300f05040301c03f020501f00f03020418060102ea32f91b3711050101c0201f03020c060101c0201f09040201c03f020501e01f0302040806011c0103071101020408031c0407110303010306090102e0100c03030604070102e21b010c040202bb20190f040302d82008070603019007001e01030e0240030120010310010302043c03012008380301400102100102022002010818020140010320010302040c030120080202040408018f0400,432) else (0x2ab18040242050102b70718030402af110701103706012d32fa01a907070a0e0220090202b007070a0707041e08020b02a50703040810070402b70302020a0e111126090102b007070a0e050502b007070a0707022001250a012e308d02c91f19050330bb02c91f1207071707010806031f08180603061b0719070314070102a20d130b0403029d01060e110635070202d10806121d1309010d0901232001de01051a06040216200c0c0101f90309020c0c0429100b0a0102b70718030402ab11070140050202be010602af180110300706010b02a60417060402040e300a020f02ab041404060b032d03040b010284010701c80e113a070502019208001b02cc020c20050210010301f00f03020310060202b8050a100840060120010310023e03012001031004020202023c030102ee050a1008053b07012001031008020202060202040438030101ff060a20300501050407200302042708012020020232fd0103018731fa0203301020030101f0030c091b1d1f070140010310021e030101f00f03060734060201f0030c091f1c060240010310041c030107140d0f081806024001031008020207110106181907070202060202040418030102b10d0208201917070131ef400202103002022f85038a020320201001910400,475))) else (if page<64 then (0x33d9010160010148010144010142010133ce0f012036050101fe014127040102b80429030302a103180920042507012e24020120010101050405090414120e09020705090106180b07070902019a03040707092407061d0a0103030503092a07081c0901020c0c29040f0602029e15330303030412300e0502070f05290c07060202b00302022a04080205160a01029030e03b0f02b301201110150a0101b71830030302ed0f031e12050301b001c03e011105027301c00c32010b06070201f8030507023f0313080107030c2c0e070412080102a4182d14040202a5043c05131106010e0101029e020c090130170702070f020201290c070403090c02012d08070401152e0507070907020a380205070a060d0801019f1e4203024001a01e221e0503030b10230f0f060302df0d0809010c0601030411071808240702019f1c020403120a41040302a51c241c04031001d00b0809050302bd38050f08030a0701080101019f18020411030441040302ad1828030401c020020401b718111804031f190705040706070104010102019302002d31b7020102a407110701470601040b040c0444060102b11805060402029d01140d040105070202be010502bb010502b6010502b3010502af1804024201920600,467) else (if page<65 then (0x2af010602aa010602a718020507030e0a06011130080101050418060111082809014201b607031e1a0711080201c0380601050c0602080708012b07050903100a0102b30428070e03010f080102a7050901070801112008080b0101050c0d23050501c0201e010504060102b7031807112d06020711133507050202cb281703210503221a02010306120102040301960c0060010108010204400201103002012801012401011e01011001013801023c0408030140010304020603013c0102380802020404020102c841020302dd010402d9010402d4010402d1010402cd010402c83804030202c83306030305014001030802020301524201bd030e3111100101950a0002bc010602b9010602b4010602b1010602ad010602a81804031130060102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e10060101990f06030d120d1c08036a4402019a1f0504081103021a0c0301bb14200d0309060101c020020501cf111c030306060101c02018070302019407005b34b6020101e301025b34b401930300,401) else (0x8010334c601045b33ef020401b5339301100402020e0202040c30030132d801e00e0a07052b070101fb04031520050201ff0305280828060140010208200201021e02010201f6020104180b150b1d0a01070503062211081708011010020101c01f1907030d060131ef40020208380202202002022018020233ab1010080401400103200206030131d902cd041820240602018b0201c03d0502040602110a02400103200404030101b90720190602060101bb061f1f03010199070001e0180703023c060101e0180711040201e01f020501f80703020c30060102b93807030e10060102ae37041408050201c0201f030204019807002001020801020240020110300201380820030140010308041c030140010308100202040c1003012020020233b50103200103081802023e02080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806010197060002ba010602b7010602b2180601113001960700,370)))))) else (if page<77 then (if page<71 then (if page<68 then (if page<67 then (0x2a8010602a53c03030e1006012eae03ad02019c04006d01fe0160040120010201fc031111040201fc030c0c0a0502040102024002015b33ec04033b050110010202af1c020930050101fe01091b040301fe01180c1d230601400102040102022002010818020101b90719071906060120200202201c020201fe01144a04033e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a5204033c01031c0402023c01031c0202030101b001c0201e040201b001e0020401c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c02011130060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d020109180701221d030608110203019a090001f807030213050202b7030401070948070134910103180802025b33e6070140050120010308023e030120010308043c030101f80703052805023499010320103001990400,367) else (0x1e0110806050429070101e00502170128060102ea2102023e0220030102041c030101fe01060e3405024001030208180301018b01c03f05040811070140010302100202080810030133ab02130d040120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe0105040830060101e31c09080f210601083801be01070d15160a090201c03e01050418060101c03e01050c050201c03f020501fe0105040810019e070001fc0309080b050201fc03120a4405011c0440030101fc030c0c093f060102f0010220010304023e03015b33e8040739050101fc0303250402200103040838030101fc03121e040220010304100202020e0202080830030102b11c0308042c060103031e04031127070101ff120a202405014001020420020101ff1216191f050103901e020101fc03181028050210100201202004030103120a0704021321080260019c03091f280d070201bb06200304018101c11d03160503070103ac01022001030202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830019c0700,424)) else (if page<69 then (0x2bd010402b8380403040140010308020201a5040002bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c18080102cc010602bc0c041904060e070102b00c0305070c10190c0901010e09181908060301c0300107010605070101b70927090f050301c0300807030201a4070002be32f952030120023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c020208083003012f8502ea0203202020030140021e03014004020202021c030140100202020e0202040c020208081001a1040001e01f03020408300701018b01c31c2003060602018b01c03f0302040602018b01c03f060318060104111017030e06020703021c1703020c0802018b01c03f03051b02da060a20050501c0011f1f05050401c03f02060f06032704060306071808030204080902060e13170a07100701040708012805052d34a6042117030e070909011a02b1010b1f14050202140401a00c001e0240030102f0010220010302043c0301200103020838030120010302100202040c0202080830019f0400,410) else (if page<70 then (0x1f0080703023c060101f0080721040201f00807031e050201f00f020501f80703021c20060101c0300f03020401a807001001020801020240020120200201380810030140010308040c0301400102100102300802020208020130100202300e02023801030808020231990103380103080602030101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a609050a1e0320070102ba0e0118061a09070102a3030e102805030711101b0d050302b30802022e0807070201b70a2f0b040301c0300803040301a6070034fb01015001010801020440020120010201f00c020301f8040320040101ff110709171c060118010114010101f8010611311206010e010102b00d23100c0501400102380102040802010c1ad802020c1ad702023c0102380802020404020102b445020202cd010402c8010402c5010402c138040301a50500,339) else (0x2d34a81003022d34b00203080802025b34aa0f030334aa070803035b34b2020402be010502ab01070140050110010308023e03014519d202034719d1020310010308043c030101e5020809073006012d2f2d31cf01f80706032d32ab01f8010605032d32ab01f8030421060201ff03020c10050201f807140d2f050131d101f8070f12012e07012d34ba02032d34b8020310010308010334b1010502be010502b7010502ab0801200402021e0202041c020201f8070315040301ff03021318050202c007100c20050101f708062a04020c030507150c031808012e30c1028a02280f11070133b301024001020810020101fd070f040e200f070132ab01f807070812210702020e02016f31e0400302083802026f329002033010020233ab0104019d329007090402300808030101f00f062204030c030c180419060201f10711010609171108025001a8070a07012f0807090101f00f0302073606027d19d202037f19d1020340010310020603017d19d202037f19d102034001031004020201c0012f0107030401a90800,395)))) else (if page<74 then (if page<72 then (0x208380301100103022002020818200301300102551a820204571a814003033e021003010c010101ff050108040301fe010504053a060240010302080803013e0102301002020e0201af030001f00e010938050101f00e0121040201f00f020401fe010918200501019d3290040f04016f32c30c030101c03e0105040801ae07006f32d202010c044003013e010101fc0303150402100103040838030101fc030903152f060101f00f030618230601100103042002020818200301400102300102041002010e01013c010237199202053919910208360502301002020c04020101f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101f00c020401f9030321040201f00f020401fc03091820050102a1030a0334050202b30a17101010060133ab02080b0401339001026f32a3020201f72eac039d03022f851a02c73c040202d90804020e0226070233b20103019d32970c0201ac050002b007030202084107012d34aa104001a90500,381) else (if page<73 then (0x4c0401fb030b0a26070309014001020802020101f80705130a1f0101b7080003b1010101f806011130050101f8060121040201f807020401fe0111102001b606004201014001012501f8070315072707010a010140010204080201380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002c950020110023e03011004020202023c03011008020202060202040438030110200202021e0202041c02020818200301018731ca0203103010030140020e03014004020202020c030102060801b1040001f00f030204050201f00f060338050101f10608050537060101f00f03021c050201f00f061b04025b32b301f1020c09060301f00f0306040301f00f05030401ff030204040302aa010832b301f001020b01070218090201f00f050517050201060809010f082008010c060a14040201ff05040118021d07017601f0060903061f070201f00f0302071c060201f00f0a1806050201f00f0c18041901b00700441a940202441a9302020e024003013c010110083801af0400,392) else (0x1ff040d030401ff0405080b0520070101fc031216040201fc0303190c1906011401eb0a0a0d03110c01bc09002f850102432eac03900301020240030130010102f001020401030220020201fc03110b0620060102f520080e04013c01023e02040301040201bb03006d01fc03030301fc0201212005014e0201fc01040d2b0701ba09003c0101020e300301021e02021010200301380802010401b902002501f807030202010732090101f80703020c30060101f80703021c050201f807061b04022d2f2d31cf01f80711070301f80705030401ff03020c040331d101f801060f0210070201f80711030d20060101f90605130a1f060101f80711070c050201f807031e031d060101f80703022b050202b00703040809060301f10707080405060301f80714041811060101ff0819030c080901b80800060240030101f80304030e31060108010302103003012d32ab01f80711050332ab01f8070708021021080108010302200202101020030101ff140e0e12050101ff06020402040e2a04020106050913170a0701083802023e0208030101fe0105011b20060202040b10061a060201fe01051c0719060201fe0105012a1107070140010302040401b70400,449))) else (if page<75 then (0x8080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c504007e01e0100c030306070101e0100807030201c4070002023c0301020602020404380301020e0202040c0202080830030101ff040e2a0401021e0202041c020208180202101020030101fc030315091b060101fb04031e17050101dd041e0504080d01c10800038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff0504081020060101fd07050306130f0901c0090002043c030102080202040438030102100202040c0202080830030102200202041c0202081802021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a080101fe01141419050132a401fe01140a0d1601be080004023e0301380101020e300301021e2003013c04020140020201bd040001fc0303060830060101fc03030e0729060101fc0303011d050201fc03030618050201fc0309030401ff030608102001bc0700,404) else (if page<76 then (0x1ff0305101805012d33ce20030210100202180802025b33d01f03035b33e8070110050120010308020e030120010308040c030102ec092003020818020210100202100103080808030120010310020603012001031004020202020401c9040001f0080703021c060101d00d0502080514070101e0180703020c060101e0100f03020401c807001001020801020220020101ed12060a1805012001020801020210020110100202100802021e01030e02080301200103100404030110100202100e020218010308080202180103080103020602030101e01008060101c706001001020801020420020120010208010204100201181b02d129040201d31008080c050110100202100802021c01030c0408030101e00711030201e01008070401200103100206030110100202100c020218080401c50400,310) else (0x200802020206020204040801d1040001f00f030204050201f00f06031801d006000e0220030110010302081803011e0210030120010302040c03012001030208080301021e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c04200301100103040818030101fc03030e0b140601101002021c0410030120010304020e03012001030408080301041c020210100202100103040c04030101f00f05040118060220010310020201cd0400181b02d12e040101f00c030918050102a4030a070c14060101e01c0303060801cc070020010120010204010202100201101004030101f00c030301101002020c0103020202030101f00e020201fc020101cb040034d301032d34aa1003022d34b202032d34b002030808020234aa0708030302be010502ab01070120050110010308021e030110010308041c01c90400,334))))) else (if page<82 then (if page<79 then (if page<78 then (0x2022003011801011c01021e020403011e01021c040202020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c100301081808030120020603012004020202020403015b33d018070101d9060001f807030e1005015201ff050c010f01d8070006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d7030001f80601111001d60600080102042002011e0101101002011801021c040803010601011c010218080202040402010201d5020002b4010502b0010502ac010502a50403111005012d33f302025b33ef02035b33ed040201d405000390010210021e03011004020202021c030110080202020602020404180301101010030103a0010220020e03012004020202020c01d10400,320) else (0x5b34aa08030302b7010502a40701070101e9060006021003010c01010801020e020803010401010e010208080202060201e703005b34b6040301e60500080102041002010e01010801020c040803010601010c010208080202040402010201e5020034a40d01020b050134e601022d34bd02022d34bb02022d5c01b532fa0c05025b34b9020334b1010402be010402ba010402b7010402b3010402af010402ab08040201e4050002021c0301020602020404180301020e0202040c020208081001e104001c02ea020101ff030204081001e0070002041c030102080202040418030102100202040c0202080810030101f8060111070501021e0201df040001fe010504081001de070004021e0301020618030104100202020e100301041c04030120020201dd040001fc03030e1001dc060001e133ec020131a901022f85010203ab0103432eac02f001db0400,333)) else (if page<80 then (0x1f9010101f6028f0200028c01010284010101ff010101fc010101f7028d020002900101028801010284010101ff010101fb0289020002020201fb040002020401f90400020404030102060201f7040004020603010404020108020201f5040035b5010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f302002d01b633d501f2040002020c03010206020204040801f1040002040c0301020802020404080301121ac60203121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed040034ba01013381010132d3010132960101019d31e6020131d001015b03db30de03011001010801010401010201eb020034e901ea020008020e03010804020202020c0301080808030110020603011004020202020401e90400,311) else (if page<81 then (0x1d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101f1010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd028f0200,278) else (0x1b302d102003588010101c9010101c6010101c2010101bd010101b9010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d0010101cc010101c8010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001da010101d5010101d1010101cd010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d702b10200,278)))) else (if page<85 then (if page<83 then (0x19f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a9010101a5010101a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b702d10200,278) else (if page<84 then (0x18601010182039b02000198010101940101018f0101018c010101870101018303990200019a010101910101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c01010197010101940101018f038d020001a8010101a4010101a00101019c0101019701010193038902000197010101930101018f0101018b01010187010101830381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de02f90200,280) else (0x6b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501016101015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d01010189039b0200,239))) else (if page<86 then (0x4701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005101014901014501014101013e03df02005301015001014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015301014b03d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015e01015901015601015203cb02006701016401016001015c01015701015303c902006901016601016201015e01015901015603c70200,214) else (if page<87 then (0x4301011533bb02001533a502002d33a302002b32f902002b32f702002b2ff10200152df702001804e702002d2ff404cb03003504ca02002f01012701012301011f01011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501013101012e03ef02004301013f01013c01013701013401012f03ed0200,232) else (0x2b37ab02002b36ff02002b36fd02002b36d302002b36d102002b36cf02002b36a50200018701015901012b01010236a3020002018702012b36a102002b35f702002b35f502005f35f202005901012b35c902005901012b35c702002b359d02002b359b020002bb0101029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd020003820101019b01012b33d1020001b333bb0200,166)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262).symm
def seedValue (i : Nat) : Nat := bankIn (if i<5604 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<5604, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨5604,0x10007803a81ce0b6058027c12608003c80d8032009,46,0x39e951e234c4660a8606c6206828b812f877d12aa294415f879c0eec247846f096519383f2c7ff12a529665350af190012b90572cae790022bb24000ae715c91ffe3f882678997272c13c85f1085121343f481480c56⟩,
⟨662,0x8003c41ce0b60580260126091035816006c014,42,0xa9095910e7a3df48cc13020d8c28b812f8296057e1e703bb0ffb254a57207f1029003fe12d85f114172bc64004267849a132e56f042595cb2b9e4008aec90002b9c57247ff8fa4272c214484d0fd2⟩,
⟨5605,0x41213004982000fe07003500e005c02c014008002000a,14,0x2f2891612260de0154899721343f48a2c15e320025738ae48fff⟩,
⟨1526,0x10007e83c41d00e706482d8160098049824411007f01b00bc050005,31,0x54242fb1591021a3df435a87940f263fec8008fe20a0212d85f10997093456f042595cb2b9e4008aec90002b9c57247ff8fa4272c214484d0fd2⟩,
⟨0,0xcbb03a81c80b604c024c028010,74,0x208076a0ed257942fb005d10400000a5c144227ee503ca06140e1a10060059e8a2e18ce11e83388c29133626944760723181630f814b0ca52bc820602d5084b2980572cae790022bc032c065a95d90a0206d01f688d3254a4e5814801ff09e412d85f1085107de0d846730f65282e578c80084cf09340e404cb909a1fa431589d18ffe20005738ae48fff⟩,
⟨662,0x7883a81c80e105b82c012609104001e40d406102c00e003c017,39,0x43e07f985aa1a101b5459e8a2e18ce11e86688c29133626944760723181630f8a6015e32002573c80115e0196032d4aec88d3132e4a9484d0fd218ac4e8c7ff10002b9c57247ff8fa4⟩,
⟨269,0x3c41d40e407082dc16009304881e40c201e00c805c012006,33,0x10d26041b1851707c82b78000412f8260137a321815f82962002572cae790022bb23f882678501096c265c84d0fd209e40a409d18ffe20005738ae48fff⟩,
⟨269,0xea07202dc16009304881e406c01e00c805c012006,36,0x2a6c54a8888083721f016a8643128711bc26b064e010d2b96573c80115d91fc4140446984f217c4133c4cb939610a231589d18ffe20005738ae48fff247a4a9484d0fd2⟩,
⟨0,0x65d81d40e404c024c028010,42,0x46f0c8619381f207c907fc021a000062b13a31ffc4a94ae595cf200457647f1050103fe06d01f684f2099e12d85f1085107de0d846730f652000265c84d0fd2282e578c80095ce2b923ffc24d0390⟩,
⟨0,0x32ec0e404c024c028010,62,0x9af07fa2b2454e4a9a111005be3ab802686df21f048f4000825f0ff816a8ade084605861e7c9e713cb277049dc90091e60000234c0da01ff09e412d89cb0be210a20fbc7fe0ecc1f963ff895294172bc64004ae595cf200457647f104cf0934265c84d0fd219cc3d941c810002b9c57247ff8361⟩,
⟨269,0x3f41ca0be05c02c013e093,18,0x60210341fee5428a9a953422203f2c7f10be2250e4aac952939624763fd884d0fd2⟩,
⟨662,0x19e07282f813e09304001e40b003e,21,0xc40129825545d68d0c20683f707e594c029a8578c80095ce2b923ffc7f1139624763fd884d0fd2⟩,
⟨1007,0x19a207282f816009f04982000f203e01b0064012006,46,0x35685900ed2036035a800104be0adc2b70fd72b4a5414a85829623300434a1215e320023f8825b12ab254a4e589d989a209e42f8891d8c3c196a265c84d0fd2275c2134ae415cb2b9e4008aec90002b9c57247ff8ff6⟩,
⟨1526,0x1fa0e505f827c126036,33,0xcf219f84794ad315a02016452c42310f521f843ec4ed0ffd1f943fd44cb95cb2b9e4008aec90002b9c57247ff928725564a949cb123b1fec42687e913b3⟩,
⟨1749,0x66881a00b605802b415009304880d8032009,26,0x12e82b70dc615b84240e3623b44748a1215e32002572cae790022bb24000ae715c91ffe12d85f1123b132e42687e90290⟩,
⟨2072,0xd3702d815c0ac05400d8032009,9,0x77f0eb40af015d025d0d6a24a042315c8⟩,
⟨1007,0x66881ca0b004f824c12207901b0064012006,39,0x53c0a868e321e4e3ce840c06d51f4825948cc03ef021a17d87e595cb2b9e40087f10290255626882790be2187832d4aec90002b9c57247ff89970a024eb8952939624763fd884d0fd2⟩,
⟨662,0x19e07282f813e09304001e40b0037,14,0x4380d0c052c3f704cb90012b9c57247ff939624763fd884d0fd2⟩,
⟨1526,0x4981840ac01d00c8050012006,18,0x58882d901ae013400082b72bb24000a1215e320025738ae48fff096c265c84d0fd2⟩,
⟨662,0x19d007282c012609103c8078032014,50,0x6790cfc21f64a0814b0fdc2b505678a8515082a08438c7eb856e0bec0fc81f785aa2b783ff47f101ff0368505caf19001096c133c94392ab254a4e589d989a209e42f8891d8ff6187832d4aec90002b9c57247ff899721343f4828093ae⟩,
⟨662,0x7282c012609103c8078032014,41,0xfdf23301b8863387061100212c64302962980578c80095cb2b9e4008af00cb01ffc3f889d512ab254a4e589d989a209e42f8891d8ff6187832d4aec90002b9c57247ff899721343f4828093ae⟩,
⟨0,0x197604c024c028010,40,0x4be1b1815f88a110303e3c7c58f881f240a580ff84f2096c2f8891d8ff6275c00001b092a5282e578c80095cb2b9e4008aec84cf132e42687e90501093433987b2839020005738ae48fff⟩,
⟨662,0x16209304882000f20690330160070037,26,0x36308de110a1cec64e0f881f24265c952909a1fa45300af190012b96573c80115e0196032d4aec90002b9c57247ff8ffe⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨672,0x3e01d40a804c024c12207402c00dc05001c,68,0x1fae41886840e7013664b185d11004200a5594aa4153c2a125638ac890d124220a802b70c3b18524ea451704bc2b7822106098c401142132837102b90d8c3fec7fe0fca254a505ca668cb0196a572cae790022bb23f8863388b72bb623b07ff0296134a2384a6015e32002339880015ce2b923ffc28084cf0934265c84d0fd2⟩,
⟨865,0x75024c10007902c00dc052019,22,0xe904bc04be321815f87061d98265c84d0fd2282e578c8008cb52b96573c80115d920005738ae48fff⟩,
⟨1007,0x3fc1d40b0054826012608003c81ac0b00370190070032004,40,0x2a7054208880fd712d04e58221123b034a3f780e9856e03704acc94384bc2b7800044de8c86057e505ca2595e32002572cae790022bb24000ae715c91ffe3f88267899723304a9484d0fd2⟩,
⟨672,0x7c03a813009304881d00b605801b80c8038004,57,0x3240b9e0d802aa0e3417c454e4a790c3a2b2212f07428c3919da3e6c51713a71108304c62008a1099431d81f7919805400d84952942b2b9e40086580cb52bb23f8863388b72bb623b07ff0296134a2384a6015e32002339880015ce2b923ffc28084cf0934265c84d0fd2⟩,
⟨662,0x65d813009304881d00b005401b80c8038004,55,0x49184530ff41d0a30ec64e0a2e0db4221060c070d110a132c9e593ae24ee48048f30c8305400a5858888b7113636e495295db2b96573c80115e0196032d4aec8ffe11c2334447604cf18ce2694a6015e32002140424d099721343f486730f6520005738ae48fff⟩,
⟨672,0x1976075824c12208003c81a40cc05801e00e006c01c,38,0x4960a891a10554c7eb158d0adc30b83fe15bc11a630603cf93ce275c36e44cb92a5299a578c8008cb0196a3ff8ae595cf2004576480015ce2b923ffc7f10be2272c214484d0fd2⟩,
⟨1007,0x6701c209d04982000e806c,18,0x4d98d0817443f5c8028fca132e5334af190012b9c57247ff8fe221a24a9484d0fd2⟩,
⟨1212,0x4001d40e4058024c12208003c81d00ca05802a00e006c01c,58,0x7f3923d1f1a1ad46840919167a2c445a88adc1a184ea48bc0c94159c48449030c392b1e54a0a83950407de15b8ade06b61f3432705170c2a0e5a30a44cd92a529a8572cae790022bb233444760c67134a5300af19001132e2f889cb085121343f489d18ffe20005738ae48fff⟩,
⟨1227,0x45210007e83a81ce0b004982440f206e03481840b004a0148064014007,37,0x33a15262b700d58a8f159c34301080f91240c48387cd8a2e04be1cec38d941728fc578c80095cf200432c065a95d920005738ae48fff1ffc133c63384b6132e42687e9158f⟩,
⟨1212,0x4001d40e4058026012609103c81d00b005401e00d8038004,65,0xa2e1d0a182839e87fa0bca25a088811980d8c132ca9c151e2a125420a83950607de15b8ade0001190c29b863c8c78057e1e703bb12871816268825e13a31ffc4a94a2c0cb52b90572cae790022bb240007f108e119a223b02678c67134a5300af190012b9c57247ff8501272c12d85f10851132e42687e9049a⟩,
⟨1212,0x2000ea058026012609103c81d00b005401e00d8038004,53,0x1198201a1ab439d915723c8438894095a82a10438c1f7856e2b784ecc9438c780eec213442589a218803fd861e04bc1f943fd49528cb0196a3ff8ae415cb2b9e4008aec900011c2133c4d294c02bc64004ae715c91ffe140424d0997272c214484d0fd2⟩,
⟨1227,0x4041d40e104982000f2058,11,0x26b095592a9132e4a9484d0fd220005738ae48fff⟩,
⟨662,0x65d813009304881d00b005401e00c8038004,44,0x53a1b8815c873b0bca3e3c7c58f881f241ff025e04cb054012d89cb0be210a20a584d288e1254a5160a6015e3200232c065a8ffe2b96573c80115d9099e265c84d0fd20a0212686730f6520005738ae48fff⟩,
⟨669,0x75024c12207903a016c0b203c0100070032016,43,0x24d0684043d087e2f102d504c70fba15b826307c82b784e8c2670ffe132e4a94a1594cd2bc640047f1050116e213a47cd0a2e09bc573c8010bc62bb24000ae715c91ffe21447fb123b17c413c884d0fd2⟩,
⟨672,0x4001d60e406482c012609103c81a40b203e01c00dc064016,29,0xe5d2a421a80ac884411d0a485836f8c9c0e7231805b60c672896578c80095cb2b9e4008af00cb0196a576480015ce2b923ffc7ff13b8⟩,
⟨0,0xcbb0260126010,71,0x56a8ac608581f2e32704d782a01830342020f8fd60fe01f743fe056e0f9056f09e713b824ee48048f3029d1fec48ec4288bc617c428b85888422084013c826f04e9052c03182108423085e10b0214800019cc3d9428084cf09340e406dc8997254a42687e9144b29805334af19001196032d47ff15cb2b9e4008aec90002b9c57247ff8fe2⟩,
⟨662,0x33a209304881e40b2019,17,0x4ce1fec48ec4288be209e442687e913ce2b96573c80115d920005738ae48fff⟩,
⟨669,0x197707c8260126091,17,0x4c40f8e1fe425015bd2b804f38ade15ba2b96573c80115d920005738ae48fff⟩,
⟨672,0xce8824c12208003c81d00b0038,26,0x6768c9c0dc4319c46f0c400e462694470899721343f48a6015e3200232d49e70c862b96573c80115d920005738ae48fff⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨662,0xcbb8260126091,52,0x1fbe46609800f920dc428b84508361117013289cb084b24763fd862b0c251a1030f461a8cc8199a0a8014b0ce6053a140495290011fc4133c25015bd2b80265c84d0fd218ec32186580cb51ffc4f38ade15ba2b96573c80115d920005738ae48fff⟩,
⟨669,0x33a20e504981e40b0019,38,0x7ef919827664c008c886e2145c26884508361117013286761396109648ec7fb13aa1878265c952909a1fa43f8863b0c86196032d47ff13ce2b96573c80115d920005738ae48fff⟩,
⟨672,0x19d113303c412608003c816006e019,60,0x24e0398c8871521250e5644684121105202cf49d481d2113621f076614171fc40b184760c671852269461a919823221b883918c5627464a9425b0be209964bcc9cb0a2e11a8309414e8c76190c32c065a8ffe279c572ca6015e32002133c4cb909a1fa4573c80115d920005738ae48fff⟩,
⟨672,0xce889981e209304001e40b0019,59,0x3f7475e11eb230047fca8f92112a5454acac8883f107a45b442582a025e6132c9cb0ecc1f963fd47f10a2e11a8334447604cf18ce2694a6015e3200230d46128c761960265c8cc11910dc41c8c6430c5627460a747ff13ce196a572cae790022bb24000ae715c91ffe4a9484d0fd2⟩,
⟨672,0x67441e209304001e40b0019,39,0x45b445a923b10a20a808c88c670dc426944760723254a5300af190011fc4133c4cb909a1fa431589d18c35184a0a7463b0c86196032d47ff13ce2b96573c80115d920005738ae48fff⟩,
⟨672,0x33a20f104981e40b0019,32,0x1fbc464494386e21a18342091d829b1390271c67607e80c6634481500997254a42687e915e320023f889e702c62b96573c80115d920005738ae48fff⟩,
⟨669,0x19d104981e40b0019,22,0x46f09c119380a8062b13a3053a3ff8267899721343f489e70c862b96573c80115d920005738ae48fff⟩,
⟨672,0x19d107082dc15209303c81c40b6037,44,0x24f0423c8c795291fbc3fa89231287116e342045c09ba135e27047fa8997254a42687e915db29805334af190011fc433b86128c76190c32c065a916d27463fd87ff13ce2b96573c80115d920005738ae48fff⟩,
⟨865,0x65dc1fa0bc04982000f2019,68,0x1de833388a291e7063a470816c8421095249008f9856c11642f10a1214c02b7a57005b8923d25e622d48b693a31fec469851704de1a183f789548fe2232232701500851178c2c4427304e90dc41300af18c76190c32c065a8ffe132e4a9491d8be209e40a7484d0fd2279c56f0add15cb2b9e4008aec900020025738ae48fff⟩,
⟨865,0x32ee0bc04982000f2019,45,0x867127a34201b088701a183f787f112a923223270150123b10a22f1858884e609d21b882600be209e40a74af1900118ec32186580cb51ffc4f384cb95cb2b9e4008aec90002b9c57247ff95bc2b744a9484d0fd2⟩,
⟨865,0x197704982000f2019,61,0x58d126615b068410d1250e25181b08c2911e05300a6695bd2b80133c61a8c25116a464464e02a0178c2c4427304e922da4e8c7fb123b1fc4469837104c02bc6400463b0c86196032d44cb92a51ffc28b826f085117c413c814e909a1fa44f38ade15ba2b96573c80115d920005738ae48fff⟩,
⟨865,0xcbb824c0f2019,45,0xfde250e343068409c8138e0d848c892a919380a8037104c0247621445e30be2162213c827484e6053a265c952909a1fa4578c8008fe218ec32186580cb51ffc4f38ade15ba2b96573c80115d920005738ae48fff⟩,
⟨1055,0x33a20fd07c83a01780b0054824c102019,32,0x24164bcc97e0d0c193828b84dc09b5053c4e585f1084b24763fb89d18fed1ffc265c84d0fd220024f3816315cb2b9e4008aec90002b9c57247ff8d12⟩,
⟨1055,0xce883f41780a904982040f0019,41,0x159a0bbe424091d885124f02f8868609b5138632708c7919113b0107c6398ff5200232d426793ce190c572cae790022bb218cc49f07e8254a265c84d0fd227dc3390aed90001ffc5738ae48fff⟩,
⟨1178,0x9304080a403200a,26,0xde0001044c0840070029a16d24e585f1029b04be3b30a0b943e2bc64004ae715c91ffe133c31987e8254a265c84d0fd2⟩,
⟨1055,0x33a20bc04982040f0019,34,0x7ef11912476343064e0be2139427082f50d08083e40047f104cf279c344831989590fd04a944cb909a1fa41b8824d02c62b96573c80115d920005738ae48fff⟩,
⟨1055,0x19d104982040f0019,41,0xff12476343064e0be2139427082f50d0823d62770943928a083e31cc371049a0fd0256431992a5200232d4267899721343f489e70c86058c572cae790022bb23390aed90001ffc5738ae48fff⟩,
⟨1178,0x668c1ec0b8053024c0c003f,20,0x2a54543081c895f12d03f2c7fa95c02b96573c80115d920005738ae48fff24762f8884d0fd2⟩,
⟨1212,0x7c83a81d00be05802a4126060,28,0x11884a28a940fe51fba40e47e58ff51fc4499c42892aa178c5764952916d24a24e8c7fb0ffe20005738ae48fff24762f8884d0fd2⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨1220,0x67441f20e8054824c12008003000f8040019,52,0x3a409845b88a2e249e4960acd95212a3e46008e1124023e612f03fe05e51d98505ca2c15e32b7656f4ae004cf058c499c4289251127a34207f713a31fec3ff89e715cb2b9e400891d8be225542f18aec9000254a4004ae715c91ffe265c84d0fd2⟩,
⟨1222,0x32ee0a904982400c0019,49,0xf52230254a025e103921a243e02b605a8095212b0262049a24a245b49d18ff624762f887e50fcb1fea265cade95c01fc4499c67215db254a42687e9041f18e632189e715bc2b74572cae79002196a576480015ce2b923ffc1b08ffe⟩,
⟨1226,0xcbb86dc16e0b1054824c0c2019,43,0xa602b60b711fa8493c7f709d724503b304cb92a521343f4880095bd2b803f881630ce42bb631cc6430cb506c24e8c7fb0ffe279c56f0add15cb2b9e4008aec90002b9c57247ff94e22a0a54a4acc1528⟩,
⟨1226,0x65dc17c0b7054824c0c2019,46,0xe90b7104fe457841a84ca2a3e54b4a94152b20723b307e58ff5282e578c80082c624ce4a946398c86196a12d84cb909a1fa445b492893a31fec4f38ade15ba2b96573c80115d919c80d84aed90001ffc5738ae48fff⟩,
⟨1226,0x32ee0b7054824c0c2019,55,0x15e42b6159b1faa547ca8e91800ba2302068611c20b5023347f71246248047cc87c083613bc27704ec04ca24a24e8c7fb10012b7a57007f1126719c8576c952841f18e632189e715bc2b74572cae79002196a576480015ce2b923ffc1b08ffe096c265c84d0fd2⟩,
⟨1227,0xcbb867815209804980f803a008,55,0x25483c78d0c0e863f7018805430a4e11d016c03f7041e15f8210858328485160a6a04cf083e0d845b10b64272c48ec5bf84f303a40b1825b099721343f4876614172bc6400442584ca2b7856e82630296094056f4ae015cb2b9e4008aec90002b9c57247ff8ffd⟩,
⟨1227,0x32ee0f605f82a4130093,66,0x496093d151e34208020fd70ad8132c14815092a1e399492c11a01ff63f28a6695e320023f88933841f18e64bf0517029e10960b184b413a3184a3fb44ec12aa272c48ec26504c6052c27704cb92a521343f486720361094056f4ae015db18ec32186580cb51ffc4f38ade15ba2b96573c80115d920005738ae48fff⟩,
⟨1230,0xf907403841780b0054827412608003f81d80ca06101f00dc03200a,40,0x52039a00e9150609ea40105bf8a8f125630d8496093d1a103f607fd8ffd1ff83b307e51417299a578c8008fe2096c265c95512a521343f4897e0a2e053c573c80115d920005738ae48fff⟩,
⟨1281,0x3a01c80e106c03501920c605802a414c088,9,0x12c525da39bc73a154a2a765480a8e8e5d⟩,
⟨1227,0x197705f82a4130093,73,0x54316fe254c1fb84f316c82d880e902900a0210842b604ce1a184ef08bc92e719a2132c61293a31fda27704ec09681ff63ff4766141728485350af1900118ec32c020f8c73190c4f3865a84b6132e4aa895292fc145c0a7842582c62b7856e89cb123b0994131814b109a1fa433901b084a02b7a5700ae595cf20045764aed90001ffc5738ae48fff⟩,
⟨1230,0x3e41ee0ea07403841b00be05e02c0152093,20,0x22a444b88bc959a2a3c4e8ca9b0fed22203ff880015ce2b923ffc7f1126725544a9484d0fd2⟩,
⟨1401,0x65dc1ee0b00548260126008,52,0x8e83a781078f450ad845748f590d1099c3b307e58997282e578c8008fe218e632189e70cb525544a9497e0a2e053c212c16315bc2b744e5891d84ca098c0a5884d0fd219c80d8425015bd2b80572cae790022bb2576c8000ffe2b9c57247ff84cb⟩,
⟨1526,0x65dc1620a904c024c03a008,41,0x96508e815f8107941728b0578c80084cf132e4f3820f884b2b7856e8955139624761328263029619c80d8425015bd2b80572cae790022bb2576c8000ffe2b9c57247ff87fc23224a9484d0fd2⟩,
⟨1526,0x32ee0b10548260126008,52,0xb5016c87ec8d081ea43f602b605f62302275c3fe0fca132e5160af190011fc431cc64313ce196a4aa89cb123b254a42687e90ce406c2576c7ff0a2e053c212c26504c6052c0b18ade15ba094056f4ae015cb2b9e4008aec90002b9c57247ff84cb⟩,
⟨1401,0x19770548260126008,59,0x11d074f020f1e8a15b08f590d12220348ca9c8fe524b015e42fb0db91d983f2c4cb94172bc640047f1126718e632189e70cb525544a9497e0a2e053c212c16315bc2b744e5891d84ca098c0a5884d0fd219c80d8425015bd2b80572cae790022bb2576c8000ffe2b9c57247ff84cb⟩,
⟨1526,0x6a02000f907b03a81d00be05802a4126088,6,0x72b8fe524ce4a9484d0fd2⟩,
⟨1526,0x197707c83d81d00e106482f81520930440200070037,39,0x15c42dc856c0b503f507ec89d70ff817d8a7315212a12566092c11a01ffc265ca2c15e3200256f4ae00fe2279c56f0add15cb2b9e4008aec90002b9c57247ff926725544a9484d0fd2⟩,
⟨1546,0x65dc46210005f02d81620a904982000c2038,37,0x5a80b8e1e942bf05830ad83f50a7315092a1e5160af190012b7a57007f113ce2b7856e8ae595cf200457649cb123b0ff8275c4cb8c9c23224a9484d0fd220005738ae48fff⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨1546,0xcbb83e41b00be05b02c41520930400184070020,33,0x8701a1817a88d791ae2b3a18283fe0997200231d86430cb0196a3ff89e7084b2b7856e8ae595cf2004576480015ce2b923ffc955139624764a9484d0fd2⟩,
⟨1222,0xcbb82a4130093,49,0x117922ba4e8c2670e660c1417d8148057909964bf051712aa053c4e58425923b099412d82630c73254a32d4267899721343f489e70c86058c0a5867215db1ffc107c1b095bc2b741280ade95c02b96573c80115d920005738ae48fff⟩,
⟨1226,0x1b50049824010007d02e016c06e029010007403200a,26,0x7806f4000214ec29381b307ee1084a0b9424287c5334af190012b96573c80115d920005738ae48fff127a265c84d0fd2⟩,
⟨662,0x65dc1c20be05b02c0130093,75,0x24b05478c25200838f868a15052a905374aa015352a6c54d088810d10ad8132849e8d0816fe44542798b621ff44bf00e90a2e096c0a785f1084b247636e47fe8ecc1f94265ca0b94cd2bc640047f10c76190c32c065a93ce052c499c20f825f0dc4131816315bc2b744aa8952909a1fa433901b084a02b7a5700ae595cf20045764aed90001ffc5738ae48fff⟩,
⟨1226,0x197707082f816e0b00498184032008,38,0x2b6042121a2081888812582a6854b4a940837119a3020ade95c01fc4499c95512a521343f4892893a31fec4f38ade15ba2b96573c80115d919c80d84aed90001ffc5738ae48fff⟩,
⟨1227,0x7c83a81c20be05e02dc16009303280e0052008,28,0x145c496011415390d4044407ee943e2bc64004ae790022bb23f8893392aa254a42687e9125127463fd87ff10002b9c57247ff8668⟩,
⟨662,0x32ee0e105f02c0130093,52,0x8e010381078421186c15b068410d1250e2518265885117c413283340c251fec0a5895294172bc64004267899721343f4863b0c86196032d49e70ce406c2576c7ff025f0dc4131816315bc2b741280ade95c02b96573c80115d920005738ae48fff⟩,
⟨186,0x197704f026012601d,36,0x1742f880008851036e11d00ff020f0842160ca0b95e32002133c12f86e2098c0b18ade04ac0b5056e84cb909a1fa41280ade95c02b96573c80115d920005738ae48fff⟩,
⟨1226,0x19d107c83841780b7054027412608003f81840b2019,39,0x33344978d081fa61f647ec12581ff413145bf8a2e09e613745b08c081ffa265ca6695e320023f8893392aa254a42687e9125127463fd87ff13ce2b96573c80115d920005738ae48fff⟩,
⟨186,0x32ee0e105f82dc130093,58,0x5a48b11038610ec0008423101600d00f806f50fb211d014d885117c413282b600ba03a212b068605a8248c43e076614172896578c80084cf19c8576c7ff041f06c2097c37104c6058c56f0add04a02b7a5700ae595cf2004576480015ce2b923ffc4b409dc132e4a9484d0fd2⟩,
⟨1226,0x67441f80b604982000b603e01c00a4040008,31,0x302c11e0c360ce8200840586f5127a17a86840997287c512caf19001196a4f38643084b2b96573c80115d920005738ae48fff17c448ec84d0fd2⟩,
⟨186,0x197707082fc130093,57,0x5270dea0fdc2bf04210ad83f602650b7f09e62d887fd01d2145c12d814f0be2109648ec05d09681ffa3b30a0b942428b0578c80084cf132e4f3820f825f0dc4131816315bc2b744aa8952909a1fa433901b084a02b7a5700ae595cf20045764aed90001ffc5738ae48fff⟩,
⟨1201,0x674416c09304000c0052019,30,0x778c0b000212c40df85e0096c2f88425923b132e42687e91417287c5160af19001196a4f3864302c62b96573c80115d920005738ae48fff⟩,
⟨186,0xcbb8384130093,55,0x54b481c92580d4028b811302a50cd0494461293a31fec12c43fe029601744aa87e58ff5287c578c80084cf132e31d86430cb0196a4f389338ce42bb63ff8952909a1fa4107c1b0825f0dc4131816315bc2b741280ade95c02b96573c80115d920005738ae48fff⟩,
⟨186,0x65dc130093,59,0x4fb87ea8fd321a215b0acc959d094e494040993bf255c1bd43ee8b7105380a6c0e904b6247621445e313960174097c37104c619c80d8463b02c6190c4f38ade04a02b743b304cb92a521343f48aed94172bc640046580cb51ffc56f4ae015cb2b9e4008aec90002b9c57247ff8fe2⟩,
⟨607,0x33a20e005b82a412608003800f807803b0100064014008,42,0x4010c361a103fb85bf8ce410a413cc27901d210a2204c5e313961ffa3b3095295db282e578c80084cf132e42687e913a3184a31d86430cb0196a3ff89e715cb2b9e4008aec8ff620005738ae48fff⟩,
⟨662,0xce884001f20f1074038416e0b0054824c12008001f00f0040019,27,0x2a3c49613201a102f8c7f704c4299a578c80093a3184a31d86430cb0196a3ff89e715cb2b9e4008aec8ff620005738ae48fff⟩,
⟨607,0x674416e093018806402200a,43,0x214442f0be2162213c827484e6053a339814b04c704be32643710c9c07920ef01e707dd0fb21fa03fe12a5200232c065a8ffe1fc40fac1cb899721343f4812e13ce2b96573c80115d920005738ae48fff⟩,
⟨662,0xf107503a01a00b7058024c102079,20,0x242456306860d0819d627204e3899721343f488008cb0196a576480015ce2b923ffc7ff0fe2⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨668,0x4001fa0ea07083601a00c905b82c015209804982000f206a03000c0032008,40,0x8b407c02d4042c21f01ea42f288b210e034307ef0bc4250e4a94a0b94582bc64004ae015cb2b9e4008aec8fe2099e0e5c4cb800001744e8c7ff10002b9c57247ff8ff610a22f8884d0fd2⟩,
⟨662,0x33a20e105b82a413009303c80c0032008,57,0xb83127226c449e8d08053830a44780296116a4bcc954919119380a8042891a617c428b858884f209bc2dc427484e6187c0a7495294c0299a578c80095e01fc4133c4cb909a1fa431586128c76190c32c065a916d27464f38ae595cf200457647ff10002b9c57247ff8ff6⟩,
⟨662,0x19d107082dc15209804980c0032008,56,0x19f824e08480c9c231e4644a950fdd207225984b405e5127a34207f712aa24a231cc20f8ce4052c3f2c7fa95db28b05334af190011fc4133c1cb8997000002e891e92a521343f486128c76190c32c065a916d27464f38ae595cf200457647ff10002b9c57247ff8ff6⟩,
⟨668,0x1fa0f907382dc152093,5,0xfee25624a9484d0fd2⟩,
⟨662,0x674416e0a904c024c03200a,46,0x3ba074f167a17a8684029c083e339027404f203a421445e31396052c3b30aed94172bc640042678397132e42687e9025c2746309463b0c86196032d47ff13ce2b96573c80115d91fec4000ae715c91ffe097c00000ba⟩,
⟨607,0x33a20b704c024c03200a,36,0x145c131467202a505360920371029604be309463b0c86279c576ca1f15e3200232c065a8ffe2b96573c80115d920005738ae48fff072e265c84d0fd21fec097000000ba⟩,
⟨662,0x19d007c83c416e093,7,0x33709570cee254a42687e90fe2⟩,
⟨657,0x40016e098049816003200a,32,0x21f015a02d5042103a20a446dc8ecc1f943f2ca0b95e320025738ae48fff07d6133c1cb8997247a4a9484d0fd204b8000005d15bc0ff81f2012f8fe2⟩,
⟨667,0x70832416e0b0054024c100079038016c07c03c01b80b8058028,34,0x7f98d0824a449184010d0c1016217c6348c3e18ac4e8c36306a30dbe4a9484d0fd22bc64004ae595cf200457806580cb52bb23ff87fb0c9c20005738ae48fff⟩,
⟨669,0x1fa0f1074039c1c20c905f02dc160093,9,0x13ba221c3fcc9438fe2247a4a9484d0fd2⟩,
⟨672,0x3a812608003e81e40ec06a033016c078038,23,0x2e0c49c89b1185223c061f0c0b132e42687e914c0299a578c80095e0196032d4aec90002b9c57247ff8ffe⟩,
⟨865,0x3c41d40e106482f816e0b0054824c10007902d80f0070037,20,0x137a0a80684029d116a45b462b13a31ffc265c84d0fd220024000ae715c91ffe3f887fb11a7⟩,
⟨865,0x67402000e106482f816e09302d80e006e011,42,0x4010cc810163420486928707a2443c93b920123cc0d84af190012b96573c80115d9247a469c14d8ce6052c0f081e283bc0fba1f643f412a50ff832701e707c81fc4265c84d0fd220005738ae48fff⟩,
⟨657,0x2000b704c024c03200a,66,0x2b58ebb04344514a7315090b54348c3fd124023e643e046308cc13b80d8414d885116222f185f10a2e09d2139827904de052236e47660fca282e578c80095cf200457641f584cf072e48f412e15bc0ff81fa03ec87dd254a0ef01e283c219cc0a5864e03ce0f903f8800000ba132e42687e9025f20005738ae48fff⟩,
⟨607,0xb704c024c03200a,24,0x9e42f183ef92a90522339814b0c9c079c1f2012f8997254a42687e910012bb24000ae715c91ffe3f8800000ba⟩,
⟨657,0x7882dc126090030808003200b,42,0x15989a511c22ce421182b6056a153c3ef84f21b723f2ca1594c0099e1ff03f407dd0f903f884cb90d10adc0adca1215e3200256f0952909a1fa4339814b02c62b96573c80115d920005738ae48fff⟩,
⟨607,0x5b8260126019,42,0x22d02b50a9e4aa44288bc617c40a4464e10d1079c1f743fe056e0f9056f015b82c604be36e47e592a5284850acaf190012b96573c80115d920005738ae48fff1fc40fac1cb899721343f4800000ba⟩,
⟨657,0x6688130093018807c03200b,58,0x486878124e047e08870a2e267409b45bd8ace1a1808902e785cb0ba20ad822d0325056a505ca158fe217c44e5891d825f0ff81f741e28c9c079c0af415c02b123300ae4ae595cf2004576480003bc21a215b815b8397132e000005d14242bc64004ae715c91ffe4a9484d0fd2⟩,
⟨667,0x3c419a0b0056829013a093,11,0x3bd8a8411df1e2640107e50fe221a24a9484d0fd2⟩,
⟨657,0x33a009804980c403200b,69,0xf1924203ba4ac7150525e65478a8e8a2e1cae09b414801d507c62a3c14d8c99228a479816190f521f615a02d5029121a246602b702b9056e0ac41580db91f943f2ca0514242bc640046580cb51ffc572cae790022bb23f881f5839717c41ff01de12a919380f3800000ba132e4000ae715c91ffe4a949cb123b04be42687e915bc⟩,
⟨691,0x19c05e02d815a0a904e8260126031,54,0x6970d232a363158ac88c0b24202e3c4960f1917fc2e886840ee9200a3f5c6dc8fca299a578c8008fe207d62f883f407d925524e5891d9198254a474864c91e6196032d47ff0a8f0536451464e03ce000002e84cb909a1fa41ff080115d920005738ae48fff⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨691,0x5e02d815a0a904e8260126031,42,0x97992111a2a45e06970e57225c563ca8f14dd2a2c541ca831504056632648a291d223cc36e46580cb52bb23ff81f587fc255232701e700000174265c80015ce2b923ffc9cb123b23304a9484d0fd2⟩,
⟨694,0x67f73a021d0ce82f015c0a904c024c062019,52,0x27743fb092c1211242033908c691a725e613c851701d3053c1dfc7ff15db282e578c80095c82b96573c80115d9099e0e5c5f107fc078a4aa464e03ce132e4000ae715c91ffe4e5891d825f2b780970148800001744660952909a1fa45424ac79507⟩,
⟨697,0x67f73a021d0ce82f01520a404c024c062019,33,0x112f193245c490082b6222054e0a8f15082a0c32c065a95d91ffc3f883fe12a919380f3800000ba132e4000ae715c91ffe4e5891d825f23304a9484d0fd2⟩,
⟨697,0x19d005e02a414809d04c024c062019,48,0x2420323c64c83ef24263334ac8100b29ca538c7800bfe1dd2401080282b91fea32c065a95d91ffc2f883fe07e8255232701e710002b9c57247ff939624764660952875a0784265c84d0f520566097c1f5800001743f287e90fe2⟩,
⟨707,0x13306701e20e405e02c015809d049824010003c,36,0x242631d8ac80c2529ca2e3c4960f00151e2ff85d10d081dd240108028fd71f945334af19001200432c065a95d920005738ae48fff1ffc3f885f112a9254a4e5884d0fd2⟩,
⟨694,0xce802f015209d04c024c062019,52,0x1a2a4bcc72e921122e247ec64c9110240254e0ac7951e29ba0ad8a8415072a0c0b0c8a382b91ea41d6815991981b723f286580cb52bb23ff87f103eb0ff81fa03ec83c2255232701e700000174265c80015ce2b923ffc95293962476097c84d0fd2⟩,
⟨697,0xce802f015809d04c024c062019,72,0x21ea15a02d50208085e20086840fd824ce2dfc672130409e613c8517080b03a60a784268f520db41ab46dc8ffd1f943f2c7ff15db282e578c80095c81fc40fac267839717c41ff03f407d90fba4aa464e03ce254a4e5891d825f2b78097014885930dbe24a035182b6078a572cae790022bb24000ae715c91ffe0f081de00000174265c84d0fd2⟩,
⟨694,0x674017809d04c024c062019,76,0x201c3abcacc159d184a498061b0ccd100434207ec126716fe339063484f309e42dc4517080b03a60a783bf91d2057231d849406c60d461b7c37182b61ffa3b307e50ff52bb6505caf19001196032d47ff15c82b96573c80115d9099e0e5c5f107e80fb21f741de03c507844aa464e03ce132e4000ae715c91ffe4a949cb123b04be42687e915bc04b80a4400000ba⟩,
⟨518,0x33a00bc04c024c062019,63,0x4960a9c84ce221e44403be87d10b54149c983926707f60fdc1490ce416222d882790b71040c07f810604210adc0ad87ff15db2848572cae790022bb23f881f584cf0ff81f641e292a919380f3880012a5272c089012e02912b780e5c00000ba282e578c80095ce2b923ffc4cb8be22476097c84d0fd2⟩,
⟨518,0x19d004c024c062019,43,0x2434426058205242dfc2c785ff0adc1d68684126f21a2476c9438206052256f07fe95e32002572cae790022bb24000ae715c91ffe133c1cb8be22476097c3f407d90fba4a941e1099721343f4800000ba⟩,
⟨657,0x67441f20f107403841b00c905e82c0152093,22,0x908925722e445a48ae91eb1ffc4aa49e715cb2b9e4008aec90002b9c57247ff9198254a42687e912f3⟩,
⟨518,0x4c024c062019,63,0x245064a0d0c2422482c8c593a31fda0a445bf8ce425e62d9027984f216e228b80e9029e04b8326437103c910960b189e70206255232701de03ce0fba1fa03fe0ffd1d984a94aed941729a8578c8008cb0196a3ff8ae595cf2004576480015ce2b923ffc1cb8997000002e85f113962476097c84d0fd2⟩,
⟨657,0x69bb3a204f01d004401e00d,6,0x35074300020d080d502c6⟩,
⟨694,0x19d107c836019e0c905e02d81600a904982000b605001c00c004000f,49,0x7c20cf20d441a707430ed420502f28968221634204d78c9c240c462c61293a31fda512ca5994cd1fc41780a2c15e32002265c45c13962476212c952909a1fa431d86580cb51ffc32187fd13ce2b96573c80115d920005738ae48fff⟩,
⟨697,0x674416c09304001c40a003801800b004000f,27,0x19e440a07c20bca0d441a7074f0e86512ca5993ce0bc0212cae595cf2004576480014582bc64004ae715c91ffe265c84d0fd2⟩,
⟨694,0x67441780b604980c0032011,74,0xa848ee92b3a15b88d785a81a1825942e385e10bca1da815c8c9c23220ad85670291063a1b880ef01e705242dfc45c05e00962339057a0b6209e62da42790b71145c074814f025c18ec212c1630c86279c3ff47660fca254a576ca05141728b0578c8008cb0196a3ff8ae015cb2b9e4008aec90002b9c57247ff8fe2099e0e5c4cb8be2272c48ec84d0fd2⟩,
⟨865,0x33a019e049823807e037,9,0x5aa1e4e16e44b40fcb132e42687e90fe2⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨670,0x2f013009302800dc032008,55,0x3fe87ec10cb0bd40d84a8515041dd215b8955029219c82d882790a2e063a0d800e9829e03bc079c1590ffb1ffa3ff07e50ffe254a576ca0514172bc64004ae790022bb24000ae715c91ffe3f882678397132e2f889cb123b21343f48ade02b6040c097c00000ba⟩,
⟨670,0x17809804980dc032008,27,0x75015882b003a62bd014f140a282e578c80095ce2b923ffc2678397132e2f889cb123b21343f48ade02b6040c097c00000ba⟩,
⟨865,0x19a207082f01260610180064022009,47,0x4e7c9031213240a563ca83950620081a989548a8f19382b381f183e707ca2c202b70a2e05640adc15e02ba04da09b012e0fca1ffc4a94a0514242bc64004ae415cb2b9e4008aec90002b9c57247ff8fe2072e265c84d0fd2⟩,
⟨1055,0x2200300100044016008,3,0x75015882b0⟩,
⟨1191,0x19d007082f012606102880c0032011,42,0x81a11020b540744a851504200825a02b705e5084210b00ff8a8f159c2bd01f183e515fa3b307e50fcb282e516080115d920003f88267841f06c256f01cb899721343f48a0515e320025738ae48fff⟩,
⟨1201,0x24c0b0019008803c014008,15,0x6ac00082100118505caf190012b9c57247ff84cf072e265c84d0fd2⟩,
⟨1220,0x7c83a81c20d806482f013a09304602000b805b,32,0x1a1824bc9de093d1a1033347ec13a324c0496092b159a2a1254187748fca1ffc265c80014cd2bc640047f1126725544a9484d0fd21ff45738ae48fff⟩,
⟨433,0x5e0260126019,52,0x201a40d887a90adc13105170b7f19c82d8826e84f316d213c85b884b1063a07780f384a7083e1e7c14f03612b780ad87fe8ffe2bb65028a2c15e32002573c80115d920005738ae48fff099e0e5c4cb800001742f889cb123b04be42687e90206⟩,
⟨670,0x7c83601920bd05b024c11c05b01b00c0040019,33,0x3fb0b54108474f056e1ff456f03cf884b1d983f2ca1215e32002572cae790022bb24000ae715c91ffe3f885f1123b128c43444ee89dc132e4a9484d0fd2⟩,
⟨670,0x2f416c09302c80c0032011,54,0x7fd0e9e279c16a0ade056e052416c814f036003ce09701590a2e16fe339057a0b6209ba13cc2790b711ffa3b307e58ffe2bb65028a2c15e32b80572cae790022bb240007f1039717c44e5891d90d113ba27704cb8d08250e4a9484d0fd220025738ae48fff⟩,
⟨467,0x9e04c024c06e019,35,0x74c12e02c60b5016a8a0b95c02b96573c80115d92000133c1cb829e000002e82d9020617c448ec12f94582bc6342094381b1254a4004ae715c91ffe265c84d0fd2⟩,
⟨604,0x4001fe0fc075038417c0ba056027c12603f,10,0x75b8fda12ca3b30952909a1fa43f88a858fdc⟩,
⟨467,0x4c024c06e019,34,0x75713cb240209700e98d0c10e03b307e58fe2272c476c93789dd13b817a894381b1254a2f8891d825f099e0e5c4cb909a1fa4000005d10012b9c57247ff8206⟩,
⟨433,0x260126019,33,0x298056e15b8ade084b03a60a788689287036208185f1123b04be0e5c7660997254a42687e914242bc64004ae595cf2004576480015ce2b923ffc00000ba⟩,
⟨467,0xbd04c024c0fa036,48,0x1864563c4d8952b0b1e327041b84870916275c4ee09dd21a24a94a6695e3200256f4ae01396274630947fb084b18ec32186580cb51ffc4f38ade04a20362572cae790022bb24000ae715c91ffe24f44db8be210a2265c84d0fd2⟩,
⟨10,0x3c416209804981a0058004,24,0x141d2035712a521343f48a1f15e320025718ae415cb2b9e4008aec90002b9c57247ff8000017456f025101b1⟩,
⟨10,0x13009303e80d806001d,61,0xbe30dc431a0672070f11ea1e9841b952d2b2248300051320255230a43ba0c8f1938025c4d889300b1e4a94aed9424000002e89cb13a3151e24b0a6695e3200230947fb084b18ec32186580cb51ffc4f38ade04a20362572cae789b717c4214449e899721343f4880115d920005738ae48fff⟩,
⟨10,0x9804981f406c030,54,0x41b0c730dc4339038788f50f4c276041b95282a084010243800a1f944a94aed95bd2b803f889d18a8f12585334af19001184a3fd84258c76190c32c065a8ffe279c56f025101b12b96573c4db8be210a224f44cb909a1fa44008aec90002b9c57247ff81d3⟩,
⟨10,0x7e0260126036,57,0x91f11a034305f18fde23744c8095486e219380f241de03ce0f9a1ff000501d3151e30d849609b7127a34204cb92a5299a578c8008fe2000002e85f1139610a242687e913a3184a3fd84258c76190c32c065a8ffe279c56f025101b12b96573c80115d920005738ae48fff⟩,
⟨467,0x1600a904c024c06c031,54,0xac7151e241846008f391c223e64bcc14e892819380f241e70000017448f495592a5272c4688517099b19cc0a700050be210a25300af19001184a31d86430cb0196a265c84d0fd227463fd84258ffe279c56f025101b12b96573c80115d920005738ae48fff⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨467,0x1600a904c024c078036,45,0xc9c053a12283d31396250e4a9447a89b6234428b84cd8ce6053800285f108512980578c8008c2518ec32186580cb5132e42687e913a31fec212c7ff13ce2b7812880d895cb2b9e4008aec90002b9c57247ff81d3⟩,
⟨467,0xb00548260126036,59,0x3ae49201180106e5478a9415072a0c54107eb879e090e1d0c3b505831226074c8d10a2e1336339814e0ecc132e5300af190012b7a57007f10be2272c214491e92a521343f489d18c251fec212c63b0c86196032d47ff13ce2b7812880d895cb2b9e4008aec90002b9c57247ff800a⟩,
⟨518,0x4c024c06c029,44,0x2013c0d0024819cc3fa43500a2e05280a9433403bc0e1e265c84d0fd2287c578c800800001740b1842893a3184a3fd84258c76190c32c065a8ffe279c56f025101b12b96573c80115d920005738ae48fff⟩,
⟨10,0x260126036,66,0x3ca0d0c0d4e1eb893c07731ea4423c3de03e718c454a0a948c9c106e26d88c0918f232227603fe0ce603a60a703710206250e002862b0c2527463fd85f1084b10a23f287fa8997254a42687e914b32bc64004ae40fe207d6000005d0c76190c32c065a8ffe279c56f025101b12b96573c80115d920005738ae48fff⟩,
⟨467,0x39c16e0b10548260126079,51,0x121c7a903a21fde258c68609ba115a270464e11812322275c7e512a528b05300af190012b7a57007f103eb000002e842d099721343f4862b0c25275431d86430cb0196a3ff89e715bc094406c4ae595cf2004576480015ce2b923ffc466800a⟩,
⟨518,0x99c13009303c81c40ca01d,18,0x4b183a213742704a2c14c02bc64004ae715c91ffe000005d085a0014265c84d0fd2⟩,
⟨607,0xe002f01700b004c024c0ec03f,25,0x111010e225a0952909a1fa43f8863b0c86196032d47ff13ce2b7812880d895cb2b9e4008aec90002b9c57247ff800a⟩,
⟨607,0x21c07883a016e0b0054829813009303c80f0060020,34,0x6860fde139034482f2825f22a244bca9a151c28b0578c42d099723304a9484d0fd2116a40040050fe2279c56f025101b12b96573c80115d920005738ae48fff⟩,
⟨518,0x16e0b0054829813009303c819406001d,38,0x43805e51a1833ac7f7825f19323270103039e0b065160af19001196032d47ff0fe2000002e89e715bc094406c4ae595cf2004576480015ce2b923ffc42d099721343f48466800a⟩,
⟨607,0x8741e20e806482f01700b70580260126021,31,0x3d20691110e1e4e43e05e305a8075a0e946dc8fcb132e4a9484d0fd22b80572cae790022bb24000ae715c91ffe3f881f58000017412880d8950a⟩,
⟨670,0x7c039c16e0ac0548260126030,79,0x17444a98bc60b5033f014e8f51211c490048695c51a101d6449e876a0bca178012f8a2e1938294c63388ad10e023c045b8d0c19d63fbc7a90fca1fea576ca2c14c029a8578c8008fe207d6000005d085a0014265c8cc0c3e18ac57808688487040c074c673116d184a4ea863b0c86196032d47ff13ce2b781288ade95c02b96573c80115d920005738ae48fff03624a9484d0fd2⟩,
⟨667,0x7c03c41ce0b70548260126030,68,0x7c60bd85d10bc6063a27f861490051fae3ba44780fe32a0a33ac547951d2a3822d414d915b23743f28a3b94c02bc640047f10000017421680050997233030f862b15e021a2121c10301d319cc45b461293aa18ec32186580cb51ffc4f38ade04a22b7a5700ae595cf2004576480015ce2b923ffc0d892a521343f488a2829e⟩,
⟨518,0x3e01ce0b70548260126030,44,0x1faa54a495992ac1fd43f7868608ad19380a6c8688487040c4a9484d0fd2200256f4ae00fe20014315861293aa18ec32186580cb51ffc4f38ade04a20362572cae790022bb245b40e98ce620005738ae48fff⟩,
⟨667,0xe005b82c015209804982000f207002c80f807803b,26,0x5bf885e16ce21485e30ffd254a40047f113ce2b7812880d895cb2b9e4008aec90002b9c57247ff885a0014265c84d0fd2⟩,
⟨670,0x4001d40d806802dc1600a904e824c100076030017807c03b,16,0x122a34206860bc41fbc4344952909a1fa45350af190012b9c57247ff8fe2⟩,
⟨467,0x1f00e705b82a4130093,77,0x9151a10343014e8bc521f016a01498487053c2d1c588885e25e61f24604029b0caa28b83388a5316e223c047608b51016326464e03c9079c18943ee87d90fd008180e98c3e19cc4a94a6014d42bc64004af015bd2b803f8800000ba058c21684cb909a1fa4315861293aa18ec32186580cb51ffc4f38ade04a20362572cae790022bb24000ae715c91ffe2334005116d⟩,
⟨518,0x4ce10007c83c41d40e707082dc1600a904982000ca03b,28,0x1a18247c9230939097830c860412a5299a578c80115d9200024f44cb909a1fa430d8684029c20025738ae48fff1fcc45b48db9251⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨518,0x39c16e0b00548260126031,67,0x2b7030a0d0c149c48545670a2e26424c709770a8f161024b05f18bc6040c2dfc7f30802101632703e503c9079c18943ee87e81ffa4a94a4d14cd2bc6000005d08cd001445b492891b7127a265c84d0fd2186c342014e01d3200230949d50c76190c32c065a8ffe279c56f025101b12b96573c80115d920005738ae48fff⟩,
⟨667,0x7e03e41ec0e805b82c01520a604c024c0c2030,29,0xfdd12cc25a02f105ea075a4a94ae595cf200457648000fe2000002e8ade04a203622168005093d1a104004ae715c91ffe265c84d0fd2⟩,
⟨518,0x1ce0b705802a4130093,43,0x17944e503a51a1816a092310f8093412f014d820628b0578cae0000001744f38ade04a20362572cae790022bb2400042d000a23304a948b69251236e24f4684029c03a64004ae715c91ffe265c84d0fd2⟩,
⟨467,0xe705b82a4130093,47,0x33f08478938138454a464e1039231e46444eb89d8040c24f4684029c24a2074c8b68fcb1fea265ca6695e3200230949d50c76190c32c065a8ffe279c56f025101b12b96573c80115d920005738ae48fff23304a9484d0fd2⟩,
⟨518,0x334610007802d812603f,19,0x16a04b285c7254a57009e715bc2b96573c80115d920005738ae48fff272c48ec84d0fd2⟩,
⟨667,0xb60588260126028,48,0x884071c0d1000103ce01e415c86a70ed420502f2820607ce26d464e119124501ff0952940a28965160af190012b900b1842d000a0dc4572cae790022bb24000ae715c91ffe56f025101b1075a2f8891d80000174265c84d0fd2⟩,
⟨669,0xb604c024c0e203d,42,0x22101c7034400040f3807905720f9ca05144b2bc64004163085a00140eb45f1123b000002e840a093c127c1f6495287430ed4265c84d0fd2122656f025101b12b96573c80115d920005738ae48fff⟩,
⟨670,0xdeb82d80a003e01c00dc0640300178080022007,7,0x68822101e7038e06a4a05144b⟩,
⟨694,0xe104c024c07a00f,38,0x8810f28159c16a01a1033e06c03f2c00000ba0e861da848995bc09445428a820fd7090e160cade95c02b96573c80115d9200006c4684093d132e42687e910012b9c57247ff8fe2⟩,
⟨670,0x1bd705b014007c03801b80c806002f010004401c00a,4,0x201e414f140a⟩,
⟨670,0xe704c024c07a028,62,0x9958a8f24180f8c584029e056c327014e958f2a0e3f5c45c0d080e86121c3ec893e127824f43b505831028244c95295e3200256f4ae00fe2058c31d86430cb0196a3ff89e7085a00144e581d68be22476000005d099721343f4814d81d30dc4572cae790022bb24000ae715c91ffe56f025101b1⟩,
⟨694,0xe405b02c015209804980fc078030,54,0x64782e8242e0bfcac784872a1a42308dd0fdc275244241030d0c0cd416a045c08700e9e171c4ac8968132e578c80095bd2b80000005d000a184a31d86430cb0196a3ff89e715bc094406c4ae595cf2004576480015ce2b923ffc8cc12a5272c48ec84d0fd2⟩,
⟨694,0xe704c024c060028,58,0x75d927023f04514888100e2a7247049de13ee1a1833904dc0cec25564a1c2f285ea056c3b307e50ff51ffc576ca2c15e320023f889e7085a00144ea88cc12a5272c0eb45f1123b000002e84cb909a1fa40a6c0e986e22b96573c80115d920005738ae48fff2b7812880d8829e⟩,
⟨697,0x3fc17e0b60548260126031,37,0x48705660a4c8e105a823f043f04ee15e3200256f4ae002c600140eb45f1123b0fba4a9449403c92b7812880d880000174572cae790022bb24000ae715c91ffe265c84d0fd2⟩,
⟨865,0xf107703a01c20be05e02c015209804982000ca061,47,0x2ff47340ce42422345446b158f29ba28b8a9b9536221c44406dc95db2980578c8008fe207d6000005d085a132e466045c000a254a42687e90c76190c32c065a8ffe279c56f025101b12b96573c80115d920005738ae48fff⟩,
⟨697,0x7f839016c0b00548260126031,51,0x16a01498fda090e47ac868928706c20ae49d495e3200256f4ae00fe2058c00286128c76190c4e581d68be224761fa03ee92a50792327064c83ce000002e84cb909a1fa432c065a8ffe279c56f025101b12b96573c80115d920005738ae48fff⟩,
⟨1162,0xbd04c024c10007f032818407803b,25,0x934123e163c61b04871a10434494392a521343f48a6695e3200256f4ae015cb2b9e4008aec90002b9c57247ff81b1⟩,
⟨865,0xe705f0260126028,55,0x456c8e1151e22f047fca9b036122203f888cc08b8272c002864e0c99079c24a02450d0c05720a6c80083c9000002e83f402b6254a265c14f0be22476074c371109a1fa430949d50c76190c32c065a8ffe279c56f025101b12b96573c80115d920005738ae48fff⟩,
⟨1163,0xef0738260126028,67,0x34209f7091f116e40284a909512a3a2b708ad1145159c47088bc133823fe32507e50ff52bb65350af1800a23301f7464e0c99079c24a02450d0c05720a6c80083c9000002e83f402b6254a265c14f0be22476074c371109a1fa430949d50c76190c32c065a8ffe279c56f025101b12b96573c80115d920005738ae48fff⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨1178,0x2000f107703a01c20b005702b41520a604f8260126061,22,0x7940d2017fe4cc490894e72a145644a8e0d2322b436e47e58fe207d6000005d1198254a42687e91145⟩,
⟨1191,0x35210007c83d81e20ee0740384160061,7,0x2ff4908936b2b1c566ca8f151f⟩,
⟨1201,0x7883b415a09304001940c2056,8,0x1a102cf48f38c8f20025738ae48fff⟩,
⟨691,0xe70570260126028,80,0x1a2a4bf0a70118b2b22485c2588e63094e227045b867922f21a8024d05a80526121c15991c21b72576ca2595e32b7a57001f582c610b446601d687dd11704e5864e0c99079c24a0405800a0914343015c829b20020f2400000ba0fd00ad89528997053c2f8891d81d30dc442687e90c25275431d86430cb0196a3ff89e715bc094406c4ae595cf2004576480015ce2b923ffc1b0848b⟩,
⟨467,0x738260126028,72,0x25e634549088e632b1e5478a6e95072a0c0b0c24382930b5043d48e902b309160d842450d0c057224a064c8c9c11700f241e707dd0fd00ad814f029b075a4e585f1123b03a646603710db9132e4a9484d0fd22bc64004ade95c007d6000005d02c6001430949d50c76190c32c065a8ffe279c56f025101b12b96573c80115d920005738ae48fff⟩,
⟨670,0xdeb819407003001680a4022005,3,0x94035004f⟩,
⟨607,0x738260126080,69,0x150404be48ec1f790d1178c2f8824383ad073c1780a2c15bd2b8028b81528c67185230ac9338ce40490013caed87430e900a7834195c819381cb00548001038a0a50334085a077800281630000017450f8af19001132e30949d50c76190c32c065a8ffe279c572cae790022bb2074c80015ce2b923ffc952909a1fa456f025101b1⟩,
⟨467,0x39c130093,73,0x123b15962f8897e133817e234445670b0803ba0778319825f00de103840589130e901d0c14f12ae193833903960c2b049002a402780010d0607143500a2e05280a9433403bc0e78074c61293aa254a576ca05143e2bc64004ae4000001740b1863b0c86196032d47ff13ce2b7812880d895cb2b9e4008aec90002b9c57247ff885a0014265c84d0fd2⟩,
⟨607,0x4c024c076030,60,0x189c19e415086860dc43fc093393b3250e343064e0c6819c817a84dc09b519d8344840588650bc04a94aed943e28965160af19001058c21680050c4618ec32186580cb5075a2f8891d8ff62746074c7ff13ce2b7812880d895cb2b9e4008aec90002b9c57247ff80000174265c84d0fd2⟩,
⟨673,0x4c024c102030,59,0x19e43368c4e05280a8434306e21fe0499c9d992871a1832706340ce40bd426e04da8cec12b2344895295db287c512caf19001058c21680050c4618ec32186580cb5075a2f8891d8ff62746074c7ff13ce2b7812880d895cb2b9e4008aec90002b9c57247ff80000174265c84d0fd2⟩,
⟨607,0x4c024c060029,43,0x19983a1829407541a18a1f14582bc64004163085a0014311863b0c86196032d41d68be224763fd89d181d31ffc4f38ade04a20362572cae790022bb24000ae715c91ffe000005d099721343f4812f82a1⟩,
⟨269,0x4c024c06002d,58,0xa9a11101ea249bc12e010d1a1816a043805c712d017943b5077a28b0578c80095c01fc40fac42d03ad17c4000005d099711700a849cb123b001431d86430cb0196a0a6c7fb13a303a63ff89e711980dc4097cae595cf2004576480015ce2b923ffcade04a203624a9484d0fd2⟩,
⟨269,0x260126030,50,0x64c829d1fbe4ecc2f285ea0e9e04348cc029b0dc4097c45c02a1254a5160af190011fc431d86430cb0196a21680051396075a2f8891d8ff62746074c7ff13ce2b7812880d895cb2b9e4008aec90002b9c57247ff80000174265c84d0fd2⟩,
⟨607,0x3f4130093,42,0x7ef93b31fc41ff045c07e8272c48ec7fb000a18ec32186580cb5236432701e713a303a63ff89e711980dc40ef008680000174265cae595cf2004576480015ce2b923ffcade04a203624a9484d0fd2⟩,
⟨667,0x2f4130093,63,0x19e445781c91a1800047ed00970b50163c149848723d6277086894242896578cade95c01fc40b1842d0c4618ec32186580cb5272c0eb45f1123b1fec4e8c0e98ffe279c1f749528c9c079c202c1e4810d2b7812880d880000174572cae790022bb240004cb909a1fa40028684025f20025738ae48fff⟩,
⟨0,0x130093,57,0xb7f16ce200c4d10ce61fc00a6c684025f2364202c3710c9c11700f241de03ce0fba1f643f407fc021a4e585f1123b1fec30f09d181d3001431d864313ce2b7812880d8800001743ff44cb92a521343f48af19001196032d47ff15cb2b9e4008aec90002b9c57247ff8fe2⟩,
⟨10,0xd7b024c0fa07903501940c2037,21,0xc29167a220044b8b672980578c80095e0196032d4aec90002b9c57247ff8ffe136e265c84d0fd2⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨186,0x13303a81c809303e80f8076037,48,0x172824d048a891f1a184ef0668936b2b3853f08440fd119c800285bf8b7b100430d861293a31ffa576ca6694d42bc640047f10000127a202c45c0c76123c4e586580cb52bb23ff895289b717c4265c84d0fd220005738ae48fff⟩,
⟨269,0xf90728384178093,10,0x7fc14f91fa03f447f1107500004a9484d0fd2⟩,
⟨186,0x13303f01d40bc04980f8076037,26,0x5bf8b6710062688673010d187802e87fe95e3196a5764800093d272c26dc5f10d0820025738ae48fff132e42687e9080b⟩,
⟨433,0x72024c0fa07903080f8076037,27,0x23846098b6700142dfc66408031ffa5300af19001196032d4aec90002b9c57247ff8ffe127a21684db899721343f4848f080b⟩,
⟨467,0x67fb3a00f9074039816c0ac053024c0fa06701f00dc06402c,41,0x7fc225c16c835685aa0d0c3f7033c923819a245489b58ffc28965160af190012b9c57247ff907510b4265c5f112aa254a4220a85159229f0547ca7d959c29f83f447f10000272c48ec84d0fd2⟩,
⟨607,0x9983e019c0c603f01d60bc049816c07c03b,31,0x32707cb8c8b0ad615b85c8858212362e087e512a52bc63f889cb09b717c43420800899721343f48ade13ce2b96573c80115d920005738ae48fff⟩,
⟨186,0x3f01780b604980f8076037,74,0x588813c08ca00042d501bc1fb819e42258c18247033440e9936b16f6097c697159c2b1e5414a7115922a2c5428a7e14fb29f253e08440fd1255433900d895ba2b781e289e713b8275c48048f300ba10160af43c987691b723ff07ff12a52bb6512caf195c82b96573c80115d920003f88000093d1a104004ae715c91ffe21684cb8be2272c48ec84d0fd2⟩,
⟨467,0x1a4011483e41d60e805b024c0fa037,49,0x6da225c1bf83fe05b20b543f7091c115226d65670ac9150a29f853e08440fd125543ff04cb94582bc640047f1107500004a945f11396247642687e911e624ee4f38ae595cf2004576480015ce2b923ffca8f8d2e2a3248046dc93b8⟩,
⟨607,0x6bd81d609303e81e40c2037,23,0x23846098b6700143320a6015e3200232c065a95d920005738ae48fff1ffc21684db899721343f4864193ae⟩,
⟨467,0x69001d60b604981f40b4037,24,0x29f6074c7e88ce404be2dfc5bd8ffd1ffc578c80095db2bb24000ae715c91ffe3f880000be2272c48ec84d0fd2⟩,
⟨667,0xd2067404cc19e05702b012607d03a016c07c037,31,0x1e243ad034f0ec80c942d905ad0b543f705c28d0c126824cc497853b28565160a6695e320025738ae48fff127a4e584db899717042f8884d0fd2⟩,
⟨669,0x1a4007c83ac1780b604981f407c037,53,0x5b20fcc16a864e0fdc233a48e08a112632014333414d959c2b1e5648a8514fc29f653e4a7c10881fa24aa87fe0fca1fea265ca2c15e320023f8883a8000254a2f889cb123b21343f488f31201275c4ee09e715cb2b9e4008aec90002b9c57247ff81d3⟩,
⟨467,0x7582f016c09303e80f8074037,40,0x10a828b85b30fcd29f4543014d8cc819cc0a740e995bc121a4f3893b920123cc5300af190012b96573c80115d920005738ae48fff1fc441d400012a510b44e584db8be22476265c84d0fd2⟩,
⟨669,0x6601d40e104982000d4037,21,0x877145c33985b88fcd1fa23f384cb95cf2004576480015ce2b923ffc7f1107500004a9484d0fd2⟩,
⟨673,0xfc075024c10007903681a80b0037,18,0x61488801344265c84d0fd22980578c80095e0196032d4aec90002b9c57247ff8ffe⟩,
⟨691,0x3e0100075038416009303e81b40ca05b,18,0x6190c9c274626bc61e0ffe132e42687e914cd2bc6400480115d920005738ae48fff⟩,
⟨694,0xcbb08843901c607e03a81ca0bc04981e40da06a03080e806e031,28,0xfa23a044790e3e145c29345b882a1196a572cae790022bb2400083a8000254a21684db8d0820025738ae48fff132e42687e907fc⟩,
⟨694,0x33a026607e03a817809303a016c074037,48,0x19c8043415b0c2505661ff02d905aa2b7456f0aed9458117031d86580cb52bb23ff8952900029f25500aa4958f29f624cc7ee150a29f00a745c78d0c125e24f44db8997299a578c5c10d0817c44004ae715c91ffe4e5884d0fd2⟩,
⟨697,0x13303fc1f80ea05e024c0e806d035019007c037,47,0x24d897987fc193817a851709bf0c84293445702a119cc3fe00868c0b184a5300af195cf200441d4000093d10b422e063b0cb0196a57647ff12a5200053e4ac794fb053a26dc5f10d0820025738ae48fff132e4e5884d0fd2⟩,
⟨691,0x67f84cc0fc07502f012607402d80f8074037,38,0x8eb0c9c0eb20acc4d7877405720ad86860933125e5334af1893d117031d86580cb52bb23ff895290002b1e53ec14e8b8f170426dc5f10d0820025738ae48fff132e4e5884d0fd2⟩,
⟨694,0x6d404420e105e024c0fa075,22,0x7e81156184a33908050c36199033347e50ff51ffc576c80015ce2b923ffc7f1107500004a9484d0fd2⟩,
⟨691,0x26607e03a817809302d80f8074037,40,0x211c49c048695c519f834301598934125e0ad8a7c94f8053a31d85c78b821fea4a94a6695e3196032d47ff15cb2b9e4008aec9000127a4e584db8be21a104004ae715c91ffe265c84d0fd2⟩,
⟨697,0x4cc1f008003a816009303e81b40ca05c,22,0x6190c9c274624c061e0ffe299a578c80090022bb24000ae715c91ffe24f49cb09b717c4265c84d0fd2⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨707,0x6bd84cc0ea05e02ec12607d03a01a80b8037,43,0x2d9c4760ce6115e04346058c250572343093809d8211c33f049a09331fea5300a6695e3200224f442d08b818ec32c065a95d91ffc4a9480015ce2b923ffca7c158f29f60a744db8be2132e4e5884d0fd2⟩,
⟨865,0x2660fc06a033810007e02f012605d02d00f8074037,48,0x1cce3a001c806e221100f2437a8ce42b781ff044b856e0bd42c442b610050c8c2cd02c78b6217443f287ff15db298056f4ae015cb2b9e4008aec90001fc4000042d1396136e2f88684099721343f485bd95e320025738ae48fff⟩,
⟨673,0x1af607e03a812607903681a80c2037,11,0xa845b389b71a104004ae715c91ffe265c84d0fd2⟩,
⟨673,0x26607e03a817809303a00f8074037,50,0x7610c9c057224c06128fd019c80a84161893306c25670ac7951f2a0a53f0a7d94f911700a7463b09bc1d984a94aed94cd196032d47ff0fe2000024f49cb09b717c434204cb909a1fa42decaf1900116fe0accaec90002b9c57247ff8ffd⟩,
⟨186,0x1f80bc05b024c07c037,31,0x567093014fc21103f449550ce4199033341508b7b0566074c05d0ffe2bc6576c8000fe220ea00009528d0820025738ae48fff272c48ec84d0fd2⟩,
⟨467,0xf9074038417a093,14,0xace126029f842207e88fe220ea000094509dd132e4a9484d0fd2⟩,
⟨673,0x9981f80ea05e824c0b4037,24,0x13442d9c00509bd19cc074c5bf8b7b1ffa578c65a95d920004e584db8be21a104004ae715c91ffe265c84d0fd2⟩,
⟨691,0x3f01f00ea05b024c07c037,43,0x22b84df8c0b19380ae47f909331a1833204338ce629805334af1893d13ba275c9528c76196032d4aec90001ffc563ca7d829d171e2e0815080ba136e2f8868410012b9c57247ff8997272c48ec84d0fd2⟩,
⟨697,0x4cc19e07502f412607d03880f806e030,26,0x2d407a70b641e94a2c15e320025700ae595cf2004576480015ce2b923ffc49e885a17c44e584ee89dc132e4a9484d0fd2⟩,
⟨691,0x1f80ea05b024c07c037,41,0x15bc0adc1b882c106fc0f9c0ae46340c7303a633b8159950a29f00a745c78b8205423ff8af18cb52b96573c80115d920004e584db8be22476342080095ce2b923ffc4cb90d101744a9484d0fd2⟩,
⟨697,0x3f01f20eb07082f4126031,34,0x7cb8c9c07201f981e8890d2b1e1600a7d81d31fa2265c8008fe20000476c93792012b7415b8ade13ce2b96573c80115d920005738ae48fff21a24a9484d0fd2⟩,
⟨186,0xfc05b024c07c037,50,0x7400e450dbe54281c806fe05360f445bf890d04be06c46640ce605721e9cadd15bc279c4eb890082b313ae27704ee926f23b602e87fe8fcb254a572cae790022bb240007f100001a104004ae715c91ffe21684cb8be2272c48ec84d0fd2⟩,
⟨667,0xeb070824c07e037,21,0x875279c4f2c9e495cb2b9e4008aec90001fc44ab06860870132e4004ae715c91ffe4a9484d0fd2⟩,
⟨691,0x36a019907f83f01d40bd05b024c0f2076,20,0x19383fc84df8cc819dc4000a6015e31a104004ae715c91ffe4e5891d89d7254a265c84d0fd2⟩,
⟨673,0x1f80ee05e82d8126037,61,0x2a2145c1b889850c68235e074c67202b31804334494892932bb650f8af187dd058c16a812e09682558343043811db0b72572cae7900218ec32c065a95d920003ff8ad5159c29f83fe4acf14f8053a2e3c5c102a1053602e84db8be21a104004ae715c91ffe265c9cb123b24de4a9484d0fd2⟩,
⟨604,0xfc05e82d8126037,45,0x7c115aa1ddc5670c9c23fc480864a02a123d61d0c2d5025c24de476ca5995e32b96573c80115d9200026dc5f10d0812d01f7443285b90f204ab06860870132e4004ae715c91ffe4a9414d80ba272c48ec84d0fd2⟩,
⟨518,0x2f016c09303e81c407e037,46,0x2c7856e12660fbc15b150529f21ddc14e8c760e8632182d50965040c3294a6695e3196032d47ff15cb2b9e4008aec9000127a26dc5f108650b721e409560d0c10e0265c80095ce2b923ffc952829b272c48ec84d0fd2⟩,
⟨673,0x67441fe0f1075038417c0bc04982000fa03a01b80c005c01e,56,0x18161dd03430939052833f0333039021241b88add0ec2232216a07ba11101fb854e015b150a29f853e4a7c029d18ec1d0c1630c861d983fd4a1f14cd2bc640046580cb51ffc5700ae595cf2004576480015ce2b923ffc7f11075000024f442d099725584a9484d0fd2⟩,
⟨186,0x7e02d8126037,38,0x5c7829d0b1e53e82b7150c17ea3f702d515bc05423270103025c053634303c808700b7221943ee8968017426dc9cb0be22476265c952909a1fa440000000d0820025738ae48fff⟩,
⟨518,0xce803f01e20ea07082f0126037,58,0x990121016f62a3c8a60b830b1015b875e093912660fbc8880c322a70563c7f1950529f453f0a7d94f918160a7466409bd0fd01ff066e02960f9056f076614cd2bc6400865a95d91fc441d4000093d1a1040044cb8c5627463ff880015ce2b923ffc7fb00ba25524a9484d0fd2⟩,
⟨604,0x8c01f20f1075038416e093,10,0x928908a00004e8c7ff10002b9c57247ff8ff6⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨518,0x7e03c41d40e105e024c100037,44,0xdc41c208ad8ebc248c2318888114d1fc6339812e15382a3e53f4a7d14fc29f653e414e8ecc132e32d47f11075000031589d18ffe1fec02e895492a521343f4864302062b96573c80115d920005738ae48fff⟩,
⟨518,0x3f01e20ea07082f0126037,20,0x29fa09707e88ce4138e08187ff099721343f48aed90001fc4000068410012b9c57247ff80ba⟩,
⟨673,0xcc83e41d40e105b824c0e2037,36,0x5441bf037102c6145c465866e125824a242209550cee132e50f8af190012b96573c80115d91fc441d400012a521343f489d18ffe20005738ae48fff1fec53f4ace14fc⟩,
⟨691,0x6641f80ea07082f0126037,40,0x1622195c44d8c30135e31884df8c0b18ec19d466409bd1fc6339815094f929805334af18cb0196a576449e8c5627463ff87fb00ba1384327010310001a104004ae715c91ffe265c84d0fd2⟩,
⟨518,0x1f80ea07082f0126037,19,0x26f4673029d1fa20acc4e10c9c040c265c84d0fd220003f880000d0820025738ae48fff⟩,
⟨691,0x6601f80ea070824c100037,14,0x4de8ce6053a3f444cb909a1fa4400480015ce2b923ffc7f10000⟩,
⟨673,0x1f80ea070824c0e2037,40,0x137e334463b1039199026f48b80ce61d7c54a015094f8056627087660fcb1fea5300af18cb0196a576483a80001a1040049d18ffe20005738ae48fff1fec02e84ee0206132e4a9484d0fd2⟩,
⟨518,0x3320fc0750384126037,60,0x25e628b89088a53276e23c060589c7199040e445b888b19cc47fc8b8123f04b8563c75f15aa2b3c54a0a7e94fb29f03b307e58ff52bb65300af18cb52b9e4008aec907500003420800885a18ac4e8c7ff0ff6017449bc4ee89dc13ae0818952899721343f4864e02a120005738ae48fff⟩,
⟨518,0xfc0750384126037,16,0x138e33981598fd1040c265c84d0fd220003f880000d0820025738ae48fff⟩,
⟨604,0x3300eb070824c100037,25,0x854145c33985b88fcd1fa23f38a6015e32002573c80115d920005738ae48fff1fc441d400012a510b4265c84d0fd2⟩,
⟨673,0x1fe08003e81f00ee05b824c0ee037,13,0x1293248c22dc6688ffe254a42687e915db20005738ae48fff⟩,
⟨673,0x1fe0f804001f00eb05b824c0e8037,36,0x193848586300c6711e00a84a6015e3200257806580cb51ffc21687fb13b827924f2c3fe07e80f904f38ae595cf200457647f112a5132e42687e90ce620005738ae48fff⟩,
⟨691,0x3e01d60e105b824c0fa037,35,0x1fc046982a1199033986580cb51ffc21687fb11e6240249dc9dc15aa29f0563ca7d825c0fd01f209e715cb2b9e4008aec90002b9c57247ff8fe2254a265c84d0fd2⟩,
⟨518,0x7e0384126037,21,0xcdc255433b815993ce040c4a9484d0fd22b96573c80115d920003f8868410012b9c57247ff80ba⟩,
⟨691,0x3e41d60b704982000fa037,38,0x49c0c18123e2198686090d25641f9866e0c9819dc36e495294cd29a8578c800893d132e42687e90ff623cc480493b87c81fc456e8ade13ce2b96573c80115d920005738ae48fff⟩,
⟨433,0x1d60e005b824c0fa037,41,0xc9c0fcc21a05bf890d054256b0ac7025f036233207e78ce605661f743e413ce24ee48048f30ffd2002572cae790021fc441d400012a5127a3fd84db8bc62bb24000ae715c91ffe265c84d0fd2⟩,
⟨10,0x7e03e0126037,52,0x25264ea4923086819f822dc4b18cd1193824d015009af17042dfc0050c0b2b5833204de8fcf19cc3ff4aed94cd2bc632d47f1107500004a9449e885a119a26dc5e315d9132e42687e90c56274606c41030d0820023ff880015ce2b923ffc7fb00ba⟩,
⟨607,0x3fc10007b03c416e09303e81d00c205b,23,0x4a4c9d492461a1833f0497893417043ff89529000299a578c80095ce2b923ffc49e8ff6136e265c84d0fd2⟩,
⟨672,0x22407f83f01e20ec066824c07c037,36,0xc5e40102f50f9213ae1ff090a958e2a0c3f2895295bd2b80572cae790021fc421684cb909a1fa42f18aec93a30362081868410011ffc4000ae715c91ffe3fd805d000a⟩,
⟨672,0x7f82000ff07e03c4126037,60,0xdc408a48b686a005203fa871e952a29f40a803a7867218521dd0647893919f84a4c9d49246254a50f8000085a24a230d8547892c1816321866e0cee00143f88ae595cf196a31589d181b11ffc3fd805d14cd2bc626dc5e30206127a3420800899721343f4880115d920005738ae48fff⟩,
⟨691,0xce888941ec0f1074039c16e0930368194092038,36,0xdc408a08b686a022c64ce05670a1b04a8094c33909ff185250f8a3515e32002572cae790022bb24000ae715c91ffe2dc47e71075254a42687e902901c7a53e87f10000⟩,
⟨694,0x33a20930328124074029,14,0x37a82a5132e42687e902c62b96573c80115d920005738ae48fff⟩,
⟨697,0x22508003e41e20e807382dc12608003f81f40ca038,37,0x112e22da464437102b6123e24e41599158145c499083b959a2a3c5334af190012b96573c80115d920005738ae48fff20ea0000952893d132e42687e9125119b833b87f10c36⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨697,0x4001f20e005b82a412607f03e81c00b4037,57,0xb11166821a85770c9415b8293890b8ace145c4c8498e12ee16102f8c8c892a529345350547892c299a578c800893d16fe3ff4438158e057231a064e0c0b190c33706770fe22b96573c8010cb518ac4e8c0d88ffe1fec26dc5e315d920005738ae48fff10b4265c84d0fd2⟩,
⟨707,0x1af60f804001e20e704981d00ca06102480dc05200a,19,0x40e2813604501ff013182a5149c50f8af190012b9c57247ff885a132e42687e90668⟩,
⟨865,0xf907b03c4192093,13,0x14fd2006567484010771f943f2c7f1107500004a9484d0fd2⟩,
⟨672,0x3f210007e024c0e0037,43,0x1b8815c82c31a182dfc150025f2b1e56a8acd95981ffa2f181630c361816321866e0cee1fc4572c65a8c56145c0d8464e1251274606c41030d0820023ff87fb00ba0014573c80115d920005738ae48fff⟩,
⟨691,0x67442000f607883a01ce0b704981d00ca05802480f006e029,32,0x56656380a681360190000420701c510161ff011402b60e2a098c1528668287c578c800885a132e42687e902c62b96573c80115d920005738ae48fff⟩,
⟨607,0x10007e024c0e0037,55,0x97cad502b92a3834308970fde22da464437102b322b04a285b8926426d60a80517036118d0327083a8000254a24f44cb909a1fa42f189288c361816321866e0cee00143f88ae595cf200432d4aec8c56274606c41030ffe20003fd805d0d0820025738ae48fff⟩,
⟨672,0xce8838012607d0388194092037,45,0x1a508822d3012d080b0c2807340de87cf0c4a1f7400087b0149c057051c0a52254a512ca35149a2966216816315cb2b9e40085bf89af299a578c8008ffd167a30c04db899721343f485e315d920005738ae48fff⟩,
⟨607,0x8003f0126037,44,0x2b3853f09279003210028b81500b7b135e097c6058c8619b83f287e58997299a578c65a95cb2b9e4008aec8fe220ea0000952909a1fa431589d181b1040c34208008ffe20005738ae48fff1fec02e8677000a⟩,
⟨672,0xcc83f0126037,58,0x2b705a80afc16c83e7116d1fb640e47ea956f2a505428a7c94f81f963fd4a2c15e32b80572cae790021fc441d4000085a136e2f1892893a31ffc3fd84ef09dd10e0218c68612b2196a576464e12ae04be00289529000127a265c84d0fd20362081805d0d0820025738ae48fff⟩,
⟨691,0xea04982000e20580280124060008,11,0x1edc12614b32bc6400465a95d920005738ae48fff⟩,
⟨10,0x3f0126037,43,0x1f3c3fc02b3147028b8148108016e238f47e702a010c6343064e12b2255c097c00501b1136e2f1810308cd017432d4ae595cf200457648000fe220ea0000952893d1a104004ae715c91ffe265c84d0fd2⟩,
⟨186,0x7e03c01b2093,32,0x14be26944d60cc8145c339883f908816e25300af195cf200432c065a95d920003ff80001396136e2f88428800a1a104004ae715c91ffe265c84d0fd2⟩,
⟨433,0x67f41f80eb072024c0d0058,27,0x208c4d308d31ffc5300af18fe21a1040049cb0851279c572cae790022bb24000ae715c91ffe1f343cf800a132e4a9484d0fd2⟩,
⟨518,0xfc07803a816e093,42,0x4978b7f16c434305b389ac19904918673083710684e8c7fe8ffe2bb24000a6695e3127a26dc5f108510014342080095ce2b923ffc4cb952829f0400c05d1075254a42687e900001fc43f287e58ff6⟩,
⟨607,0xfc04981e40b203b,23,0x246c5bf893516ce3ff4aec9000299a578c49e89b717c4342080095ce2b923ffc4cb8b6210a2002884d0fd2⟩,
⟨672,0x19fd075824c0f0036,20,0x2554208c6720ffe254a576c7f1139610a242687e913ce2b96573c80115d920005738ae48fff⟩,
⟨433,0x7e02dc126071,32,0x362097c63002a00eb424343b187e60f3e4ee093b920123cc08187fb099721343f48ae595cf200457806580cb52bb24000ae715c91ffe3ff80050ca5⟩,
⟨518,0xfc04981e40e2058,26,0x63013b8275c26984d614c02bc657806580cb52bb240007ff09b717c421440050d0820025738ae48fff132e42687e90ca5⟩,
⟨672,0xd3703ac16c036,4,0x108c49dc90091e6⟩,
⟨691,0x1f80f9074039c126071,51,0x15b82c7900412602a3c605892d137833349b501d3299a578c65a893d272c26dc5f108511a1040044cb950529f25670a7e10030174329483a92a521343f480000fe21f943f2cade084b054006c400515cb2b9e4008aec90002b9c57247ff8c56⟩,
⟨691,0xfc072024c0f0071,32,0x12622e3c5c10b7a05664e8ca6695e3196a24f44db8be210a23420800899721343f4815001b10014572cae790022bb23390aed90001ffc5738ae48fff⟩,
⟨518,0x7e024c0e2058,62,0x2e785aa0c223f702bd0a38170448e02b70a2e16f4498c868925624ba4ec808693aa05664aa867202061ff83ff8aed949a2bc64e584db8be210a2342080089972a145648a7c159c29f8400c05d0ca520ea4a9484d0fd200003f887e50fcb2b78212c0d8800a2b96573c80115d920005738ae48fff⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨186,0x7e03e4126071,75,0x21303ad090d0eee246c4d98934085e0fec2d50fdc247015b85bd126324de43448ed925d276404349550ffc28485428ac914f82b3853f080180ba194a41d495280001fc43f287e595bc109619089cb0c2518ec32c07ff0c5618162e3c65a82a00362572cae790022bb240004980b62040c26dc5f1085100145334af1893d1a104004ae715c91ffe265c84d0fd2⟩,
⟨186,0x3f0126071,52,0x11e41f383fe07c218a228b84df825f149a332047a8ce6017430946058c7612602e3c57a0b62040c0a800d894b329805334af18cb0196a3ff8ae595cf20045764800107500004a9449e9396136e2f88428800a1a104004ae715c91ffe265c84d0fd2⟩,
⟨433,0x7e0394126079,60,0x211e3b084eb89d82420563c98212f3191e53f0a7d94f929f028b84d99003149a2d885b88cfc1344234061e13ae1d983f287e58ff51ffc5334af18cb52b9e4008aec8fe220ea000049e89b717c44aa464e00ba20004a949cb0851001433b847a899721343f486640d0820025738ae48fff⟩,
⟨518,0xfc04981e40b8059,53,0x79f0ff84c1490a133c27523430ac7892f25e653f4a7d8b7f145c400c5b38a4d16e23ff47e50fcb1ffc573c80115d91fc441d4000093d2552327005d1000254a4e580d88c8f13665334af189b717c42144005099721343f486640d0820025738ae48fff⟩,
⟨518,0x7e024c0f205c,30,0x6098c2911c2269810309b329805334af18cb0196a57648000ffe11ea26f44db8be210a200284cb909a1fa4332068410012b9c57247ff81b1⟩,
⟨433,0x3f0126079,62,0x4ec12082526563cad514fb29f033f07e693a9127228b86860c2913362d446688c13162223b047089a616f62cd05b10b82040c06c466409bd11ea5300a6695e32b9e40086580cb52bb23ff87f11075000024f44db8be21a1040044cb92a9193802e880015ce2b923ffc952939610a2002884d0fd2⟩,
⟨518,0x3f012605d,47,0x212cade08340adc4cec802932003a62a3c5bd8aa20b1e2e085d10fca2bc6572cae790022bb234208008be22552327005d12a52a0a53e4ac794fb1fa233900d895db20003ff8ae715c91ffe3f88000139610a2002884d0fd2⟩,
⟨467,0xfc07503a01c8093,56,0x211e3b084ec0c32184a4e8c63b0ecc1fea40086580cb52bb253e4ac794fb171e074c4d98cfc1268333493010752552327005d12a52b3853f07e88fe221104e580000ce40362576c8000ffe127a5334af18206136e2f88428800a1a104004ae715c91ffe265c84d0fd2⟩,
⟨518,0x3f01d6093,22,0x64c02a0279c36e4952909a1fa4572cae790022bb23f8800500ba19c806c4aed90001ffc5738ae48fff⟩,
⟨10,0x1f8093,24,0x1fa0074c9df820619c806c464e00ba272c2144005109a1fa4576c6580cb52bb24000ae715c91ffe3ff87f10000⟩,
⟨186,0x1e20e5058824c0ce036,47,0x254c2e885c518aa343093c0cfc0b5442386910f50108c47587c911f1232227606dc8fcb1fea265ca6a15e320023f880000be219d833980869396250e0028952909a1fa448ec4258ff62b96573c80115d920005738ae48fff⟩,
⟨433,0x3e00f10740394160093,23,0x3fdc7a78bfe1f484bcc7ef92101fc441d4000128727544ecc5f112ab272c48ec7fb12a521343f489d7800a⟩,
⟨186,0xf107282c4126036,21,0x77f0eb41e703bb0c40017447588f892a521343f48ae415cb2b9e4008aec90002b9c57247ff8ff6⟩,
⟨467,0x7c41ca093,19,0x30047e70ff729fa5634ac88fe220ea00009438be225564e5891d8ff6254a42687e9000a⟩,
⟨186,0xf10740394126036,3,0x6c405d01d3⟩,
⟨518,0xcff66884420e505802a0126071,45,0x7630d5a17942be0968222054e0a7e057a0b06400c2b70c0122963f5c7fb8fe42a0a3f287e594582bc640047f1107500002f8895588f5132e33b0673010d272c4a1c00512a520005738ae48fff21343f4891d8ff6⟩,
⟨607,0x19a20cc0394126071,39,0x2868620025a16ac294452d0a38145c0a405b30fcd1c7a51a8a5994c02bc64004ae790022bb23f8883a800017c433b0673010d272c4a1c00512a520005738ae48fff21343f4891d8ff6⟩,
⟨186,0xea0740394126036,70,0x68612900b8a32502d5057e0f861e9454c89d80ff8160c54782060adc301099311471fae48dc7fb8fe42a0a56a8ac9150a29f253e012f8c9c017456f0426884b1ff85160a5995e3200232c065a8ffe2b90572cae790022bb23f8883a800027542f8895588f5132e33b0673010d272c4a1c00512a520005738ae48fff21343f4891d8ff6⟩,
⟨518,0x4420fb07502fc158093,11,0x47e06790eb724e23ff476612a52b3e33f084d0fd2⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨518,0x4420ea072824c0e2037,63,0x34303d0929018ec325063c87c30ff8444010312372a7056a8ac914fc29f02a648018a8f250a3004602132622ae452c7fb8fe42b4a3ff07e50fcb132e52cca6015e3200240086580cb52bb23ff87f1107500004ea89d98be2255633b0673010d272c4a1c00512a520005738ae48fff21343f4891d8ff6⟩,
⟨518,0xea072824c0e2037,31,0x2944517029d1f9a53e410314b32bc64004ae790022bb23f8883a800017c433b0673010d272c4a1c00512a520005738ae48fff21343f4891d8ff6⟩,
⟨186,0x7503a01ca093,55,0x22005b20c4c12a625586200870116e222c6860cfc24f0423875b0f5023ac3e488f8919113b006c464e02060174074c6760ce6021a4e585f1123b1fec3b307fa89972bb65300a6a15e3200257806580cb52bb24000ae715c91ffe3ff8000128700144a9484d0fd2⟩,
⟨433,0x6641e20ea07082c412608003c81980c2037,31,0x2d904a9887010f822dc6860cfc24f0423876109d81d983fd47ff09972bb64000a6a15e320025738ae48fff250e0028952909a1fa433b8a7c14fc⟩,
⟨433,0x1e20ea074038412608003c81a80c2037,49,0x95115b8325045b8d0c12d02b38908920e222048180d892f3145c54e0ac7899b29f853ec605829d132e576ca6014d42bc6400465a95cf200457647f1107500004a1c62b13a301743ff880015ce2b923ffc957800a254a42687e90cee⟩,
⟨467,0x3c41d40e807082fc16009304001e40c2037,91,0x2b1c98881da15162adc8bb03901dfe347c8ad0f660d8c0c7438d8ef7134a456066691e225763f5c5170290180230085fe95a52aa654f0aac154c29d85398a90950916cc3f3471e8fce2b1a5638ac6159117f8485c8f3875a0b5a1e242d5090d21f849c08fc0ffb1b723ff4a0514c02bc63f8883a8000250e4e8c957800a254a24783bb079c2752222c4cb909a1fa440047ff00ba2b7456f064301b12b96573c80115d920005738ae48fff⟩,
⟨467,0x1e20ea074038416009304001e40c2037,25,0xbfd1f9c4838a7d15372a6c44400e98ffe1fc441d40001287255e0028952888b0362265c84d0fd220025738ae48fff⟩,
⟨433,0xf107503a01c209304001e40c2037,25,0x1278211c3ad87a811d61f2447c48c889d803a6222c0d88ecc1fea265c80095ce2b923ffc000128700144a9484d0fd2⟩,
⟨467,0xf1075039c1c20b104982000f2036,50,0x7a98b710adc16b82b885c50b5456f0686084b24f01ad441b908e125054a075b0d221ea047587c911f1232227603fe0db91d983f2c7fa94582bc64004ae595cf2004576480015ce2b923ffc7f1107500004a1c00512a511ea265c84d0fd2⟩,
⟨607,0xf107503a01c20be04982000f2061,53,0x5d4182616a846b1034241a28b86010bfd10963f347e708372b1e53e8a94150a2a6e54d8a9a11101f965300af19001196032d4ae595cf200457647f1107500004a1c62b12af00144a9460408f5132e42687e901d303624e8c05d0ffe20005738ae48fff⟩,
⟨691,0xcf03f81c80e106c82fc12608003c81980c2036,35,0x1df42d385aa0ba832183ce091e182623585170c0220fe3f2c95294c02bc640046580cb51ffc572cae790022bb24000ae715c91ffe3f880000c0811ea265c84d0fd2⟩,
⟨694,0x43a19907883a01ce0e105f82c013e09303c818406c01d,39,0x3ca86900bff2670484090b8f6723ce211887c10fb0c1036e47fe8fcb2002572cae790022bb24000ae715c91ffe4abc95294e72b1e53ec7eb950529f200287f105830af4265c84d0fd2⟩,
⟨697,0x7883a81d00e106c0324160093,31,0x4b1495a132b25cc483090892f31ff64e8c05d0ffe20005738ae48fff255e0028a9d94f92a92563ca7d900320ea4a9484d0fd200003f887e50fcb⟩,
⟨691,0x43a0fe07883a81d00e104982000f2061,48,0x56c15b82d515bc0ba8321860988d6145c0ae47eb950529f2400c159950a1f943f2ca6015e3200232c065a95cb2b9e4008aec8fe220ea0000952800a18ac302047a899721343f480e981b1274602e87ff10002b9c57247ff825f⟩,
⟨691,0xfe07883a81d00e104982000f2061,46,0x56e094f159c304c99c08d6242228b85fe8fcd1f9c5630a7c02b31a185300a6a15e32002573c8010cb0196a57647f1107500003158957800a254a23d44cb909a1fa4074c0d893a301743ff880015ce2b923ffc4b4025f⟩,
⟨433,0x7883a81d00e104982000f2061,45,0x781121a1e7048f0c1311ac28b87e68bfc23ce211893811f8248c0acc12f81d3036223d44cb94c02bc640046580cb52b96573c80115d91fc441d40000c56274602e87ff10002b9c57247ff92af00144a9484d0fd2⟩,
⟨467,0xf9074039c1c2093,11,0x56709b514fc27dc42207e8909a1fa43f88000000a⟩,
⟨433,0x1e20ea0740384126061,14,0xd88cec181042687e90ce603a64e8c05d0ffe20005738ae48fff⟩,
⟨607,0x3f81e20ea0740384126080,45,0x6e20f9046443fe02b9145c29405b888f0187c21f038408b711164a94aed94c02bc64004ae595cf200457806580cb52bb23f8862b08f519cc074c9d180ba1ffc4000ae715c91ffe265c428923b17c406c484d0fd2⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨691,0x3fc1e20e8073838416e093,16,0x1ea046447ba11102a683f849230fe220ea000094392af00144a9484d0fd2⟩,
⟨433,0xf107503a01c2093,20,0x1390097c68602b324762f880d88ce603a6265c84d0fd220024e8c05d0ffe20005738ae48fff⟩,
⟨607,0x1ee0f1075039c1c0093,37,0x6e20f9046443fe11100e1054d84db0fcf19cc494892888cc132e32d4ae595cf20043f8883a8000250e3158957800a254a2f18aec90002b9c57247ff885124764e5884d0fd2⟩,
⟨691,0x10007f03e41ec0ec07402e816e093,10,0x93615a52b3c5664acc1253254a42687e9000a⟩,
⟨694,0x67441e20ea07402fc126080,46,0x7e611450dc428b8384099b19cc0acc8f391c2248047cc92309d8132e5300af190011fc40000957800a254a2f18428923b272c42687e9025f0362302c64315cb2b9e400865a95d918ac4e8c05d0ffe20005738ae48fff⟩,
⟨694,0x67443800f107503a0126080,43,0xd845170ce4054a1bb437111910ff8444015b15e32002576c7f1107500004a1c957800a254a214491d939621343f4812f81b1058c302c64315cb2b9e400865a95d918ac4e8c05d0ffe20005738ae48fff⟩,
⟨697,0x7b03c41d00e705b824c102061,21,0x15981fc2494c6860ce4137026d87ff09972002576c80015ce2b923ffc7f112af00144a9484d0fd2⟩,
⟨707,0x44a10007b03a01c0093,12,0x24a63f3cacd0fe220ea0000952800a24764e5884d0fd2⟩,
⟨433,0x7883a81d0093,50,0x64a0951242e17448f385aa116e343075e10fd222244403ee87fc0f900a5815b158e2a6c0b0c15c825f247621445e3139603624abc76609972bb65764a6a15e320023f8883a8000250e0028952909a1fa44e8c05d0ffe20005738ae48fff⟩,
⟨607,0x1ee0e707202dc126071,33,0x7dd0f9025506430c13137427046860ce624a449446688997254a42687e914c029a8578c8008cb0196a3ff8ae595cf2004576480015ce2b923ffc7f10c56⟩,
⟨662,0xce884001d40e805f82dc126037,43,0x40388a6159d0566494c9f70ce4115a4708686124023e649187e50ff52002576c83a8000250e0028952909a1fa4315812f8c9c03624e8c05d0c76190c572cae79002196032d4aec90002b9c57247ff8ffe⟩,
⟨668,0x4001f20ea07402dc162093,26,0x8a51143201c5674929829c27dc3f287fa907500004a1c00512a521343f4812f8c9c03624e8c7ff10002b9c57247ff80ba⟩,
⟨662,0x19d10e004001d40e805b824c100037,48,0x29f03fbc80186e216e222dc15188de1374339814e07fc22200a5842d0fca1f96265caed94c02bc640047f1107500004a1c00512a521343f4864e01b1058c302c64315cb2b9e400865a95d918ac4e8c05d0ffe20005738ae48fff⟩,
⟨668,0xce883d81d40e705b824c0e2036,46,0x33b06fc0dc445b4350083f2a5053e07e68a2e18c423d44cd8ce6272c2f8841a08511f963fd44cb943e2980578c8008fe220ea0000952909a1fa431d86580ffe18163218ae595cf200432d4aec90002b9c57247ff8c56⟩,
⟨662,0x67442000ea07402dc126080,21,0x29d058653e8a9b0296190c572cae790022bb20a7012f8c9c03624e8c05d0ffe20005738ae48fff⟩,
⟨675,0x7503a0126081,19,0x74c6720bc6138226d44cb909a1fa4576caec93a301743ff864e01b120005738ae48fff⟩,
⟨662,0x19d107503a016e093,35,0x26e845b8ce625664ac46058296053832184cb92a521343f48aed94c02bc6400465a95cb2b9e4008aec800a18ac0a8c12f8c9c03624e8c7ff10002b9c57247ff80ba⟩,
⟨668,0x3f81d409303c81c40cc037,19,0x302c4dd088b116e3ff84cb909a1fa4576ca6015e3200232d4aec90002b9c57247ff8cee⟩,
⟨691,0x8003fc1d40b7058024c1000790388198070028,25,0xfce16e253e846f15360d8c44407ef12462b96573c80115d920005738ae48fff1fc441d4000128700144a9484d0fd2⟩,
⟨694,0x2000ea07402dc12606a,57,0x1176107e38ecaa495281d0253eca7c0a2e16cc2dc44cd88de18163f2c7fa94c02bc6400465a95cf2004576483a800004be0e401e715ba2b782f889cb085105380acc37e07cd132e4a943fe07c80546337014b0fe2193806c462b13a301743ff880015ce2b923ffc84d0fd2⟩,
⟨607,0x10007503a016e093,37,0x83d0ff445b436302b605380acc66e0fcb2b96573c80115d9250e002862b02a304be4e8c7ff00ba0ff81f3495286fc0f900a587f10c9c03624000ae715c91ffe265c84d0fd2⟩,
⟨662,0x101075024c0e2066,15,0x214414e139619cc4acc95592b1254a42687e910002b9c57247ff800a⟩,
⟨694,0x67443fc10007f83d81c20b104982000e2068032814006e020,28,0x159c4cdc3cc12900e8632503b987bf0f7817804ec07fc132e4a9484d0fd228b052ccaf190012b96573c80115d920005738ae48fff⟩,
⟨697,0x19d10d403a01920bf05d02c0152093,15,0x398c74615cb2b9e4008aec90002b9c57247ff907500004a9484d0fd2⟩,
⟨694,0xce883a81d0093,71,0x1d0c2f006ea0df81b8815c877a238449c08fc1110056c54e0a8f95aa145c3344a7e14fb29f02bd0321099b1374318814e829c11bc302c63b084b190c50f8a2c14c02bc640046580cb52b96573c80115d91fc441d4000128700144a941518be211ea33980e993962476097c14b0c9c036231589d180ba1ffc4000ae715c91ffe265c84d0fd2⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨697,0x33a0266075024c10007903881a80cc037,53,0x103740ac0063843705c00fec29105830b7215b82d50fd71fb85414a850b1129f253e05b20b2e0c842d8846c8c62053a237861f0c76284850aca6015e3200257806580cb52bb24000ae715c91ffe3ff87f1000a17c44e5847a899721343f48ade029c⟩,
⟨707,0x7503a0126037,58,0x5020ad50b9616a85670fdc25ac286ca850e3a29f03a0483f8fcd072028b81ed0a5114dc31e415c829c1ff6265ca3f14b32bc64004ae790022bb23f8883a8000254a0a8c5f10ce603a64e5891d825f052c32700d88c5621343f489d180ba1ffc4000ae715c91ffe56e8ade02b6⟩,
⟨865,0x24c10007f03b81c40d005001e00e0060020,13,0x9600bca1efc4cb909a1fa45160a5995e320025738ae48fff⟩,
⟨865,0xea074024c0fe06a,79,0x3c1c96286ad1c5239c039e8f9a1d020e401e706fc0ec61e383fe03610b0615b87eb95492a3e53c0a9d950529f653e45170af416cc19085b8899b1374318846f0c0b18ec3feca6015e3200232c065a8fe220ea0000952800a05462f8847a8ce603a64e5891d899721343f48add15bc056c213416195c82b96573c80115d904be0a5864e01b118ac4e8c05d0ffe20005738ae48fff⟩,
⟨865,0x7f03a81d0093,49,0x150a29f040d07e6877d12aa259451705aa14a217503ce091e06c234307e594b329a8578c80095cf200457647f1107500004a941518be219cc074c9cb123b04be0a5864e01b118ac42687e913a301743ff880015ce2b923ffc15b02c3⟩,
⟨1007,0x43209304001c40d40680328140078038018008003e00a,16,0x55a16c02df07730bca1ef04cb909a1fa45160a5995e320025738ae48fff⟩,
⟨1007,0x67404cc0ff075024c10007903881a80cc036,64,0x35610dc19287dd07de000403782b007ec0b802c185220adc16a87eb8fdc2a0a5428a5c94f929f02dfc4100b6415e82d985b3864216c423644dd0c6211bc30f86058c761ffa5090a1594c02bc64004af00cb0196a576480015ce2b923ffc7ff0fe220ea0000952800a17c44e5847a899721343f48ade0d0d⟩,
⟨186,0x3a81d0093,59,0x281056a85cb0b542b387ee12d61436542871d14f81d0241fc7e68390145c0f685288a6e18f20fbc1b082c32b7456f015b0ce603a64e585f1123b04be0a581518c9c036231589d180ba1ff63ff84cb947e2966578c80095cf2004576480015ce2b923ffc7f1107500004a9484d0fd2⟩,
⟨433,0x3ac126078,27,0x4e587e8923b29fa3370ad492b119aa33907ff12a521343f48aed8fe20000342800513ce2b96573c80115d920005738ae48fff⟩,
⟨467,0x1f108003ac126080,23,0x2f886008851270a09707e715a51f9e53f4ac6958e2b223f8883a8000254a42687e9000a27904f2c67701b1⟩,
⟨607,0x7883a0126080,46,0x5268a2e11004bd45f1073924761b7c3e4079f23221ff099e121703a6265ca6015e3200257806580cb51ffc3f8864193ae27704f209e493cb279c572cae790022bb24000ae715c91ffe06c405d12af00144a9484d0fd2⟩,
⟨675,0x3ac126081,19,0x48ec3e40cec0fd0265c952909a1fa43f889e715cb2b9e4008aec90002b9c57247ff81b1⟩,
⟨694,0x3a016e093,45,0x11102566491c9af07fa2a705648a7e94fc29f03d981c806df079c1bf03fe07c81ff8265c7f1107500004a1c00512a521343f489dc15ba2b784f38ae595cf2004576467701b11938097c15180ba20005738ae48fff⟩,
⟨186,0x1d0093,60,0x20e034b83fe06df2a3e54582bf057c145c53eca7c056e149a0a6c12e10cb255622149cb0be2054048ec15b0c9c04be0a8c47a81b12b784f389dc120101743fec6dc8ffd1ff8265c952909a1fa45160a6015e32002572cae790022bc032c065a95d920005738ae48fff1ffc3f88000000a⟩,
⟨607,0x10007582dc126037,42,0x666928505425694ad514f929f0400c5b888801f943f2c4cb94c02bc64004af00cb0196a576480015ce2b923ffc7ff0fe220ea0000943800a254a42687e90c670174320c9e413cb19dc06c40e982a3⟩,
⟨607,0x7883ac16e093,37,0x15a529f24e148018bfe17fa4e585f1085104be48503fe07c81f943f2c7f1107500004f209e493cb279c572cae790022bb24000ae715c91ffe074c957800a254a42687e902a3⟩,
⟨467,0x3c41d6093,53,0x6df234e0ef02bf0a2e072015b85268f970536432c440139617c40a8091d825f03a64abc7fd8ffd1ff84a94a2c14c02bc64004af00cb0196a3ff87f1000a18ce02e864182a311ea06c44cb909a1fa456e8ade13ce2b96573c80115d920005738ae48fff⟩,
⟨607,0x3ac16e093,43,0x4440959924726bc1fe8a9c159229fa53f0a7c0f6607201b7c1e706fc0ff81f207fe09971fc441d4000128700144a9484d0fd2277033b80d895ba2b784f38ae595cf2004576464e01d320005738ae48fff⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨433,0x1d6093,63,0x456072a8e80250a34b83fe06df0720547cad295160afc15f01d114fb29f253e02b7029b04b8432c955939617c40a8091d825f1938074cadd08f52b780a8c0d893ce27964f209dc12011ff636e47fe8ffc132e5160af190012b96573c80115d920005738ae48fff1fc441d4000128700144a9484d0fd2⟩,
⟨467,0xce8839c126070,45,0x8f00d3e1fa05f10229054a19a04cd8263187c302c37102c6190c4a94a1f14c02bc64004ae595e018ce326447a8ce6277e06c46580cb51ffc265c84d0fd218ac28b89810c9c0174573c80115d920005738ae48fff⟩,
⟨467,0x2dc126070,54,0x42888b717c423c04cd8c3e181617102d510f8248c3f743ee87e80ff81f200e98a2e22ee4edc9810c5627463fd8aed94c02bc64004ae790022bc03f889438c67255e002895288f519cc4efc64e01b1196032d4aec8ffe01744000ae715c91ffe265c84d0fd2⟩,
⟨604,0x6744126070,34,0x5268a2e110031a44258c86132e5300af190012b96573c80115e018ce2f88676123b03a642687e90ce6277e32700d88cb0196a57647ff00ba20005738ae48fff⟩,
⟨607,0x4981c00d4037,31,0x2934517088018d2265ca6015e32002573c80115e018ce2f88676123b03a642687e90ce6277e32700d88cb0196a57647ff00ba20005738ae48fff⟩,
⟨667,0x3320f406802c0126070,30,0x90611442746563c8050ff829f653e47e50ff520ea00009438c99196032d4aec8ffe017406c49578c9c20005738ae48fff00144a9484d0fd2⟩,
⟨673,0x10007a03981b8093,25,0x15a620164a048ab13b427463f287fa8cb0196a576480015ce2b923ffc7ff107500004a1c00512a521343f4805d01b1⟩,
⟨675,0x21d04981c006e031,80,0x2a123da0ad4856e1d7a3ad81fd91f824e216a8948138c1fb856a8a850ecc28484a1c5bd088b19a22d5821787d90c4a30089da82a118023f3814d8fa40fa22478ae595ba2b78097064c87fc1fc441d40001396199a26945268a2e1888313c12f95cf20042f88676123b03a65300af1900119cc4efc0d88cb0196a57647ff099718ce4abc64e10002b9c57247ff800a254a42687e900ba⟩,
⟨604,0x4981c006e031,62,0x89f11e22012569015193aa054230047e7029b1f481f443fe0fca1fea572c7f1107500004a1c64c92af00144a949cb15ba2b78097048f0ccd134a29345170c44189e097cae7900217c433b091d81d32980578c8008ce6277e32700d88cb0196a57647ff10002b9c57247ff899721343f4863380ba⟩,
⟨604,0x24c0e0037,35,0x91c12e0263149a28b862206c6189e0afc12f95e32002572cae7900218ce326467313bf193806c46580cb52bb23ff805d10002b9c57247ff8be22476074c84d0fd2⟩,
⟨607,0x24c0e006a,47,0x3f3860094f905423fe09d98c56184a302c46b0a2e18d231d8a6015e32002573c8010fe220ea000094392af00144a9447a899717c44e58676123b03a642687e90ce6277e32700d88cb0196a57647ff00ba20005738ae48fff⟩,
⟨667,0x4981fc0e003e,26,0x4a78b8429a8578c8008b7a17c433b091d81d321343f4867313bf193806c46580cb52bb23ff805d10002b9c57247ff825f⟩,
⟨675,0x844126070,55,0x48519025304b4072800a818828b850d4a350b3316f4097061782290ce826945268be219d848ec0e994c011ea33989df899721343f48633943e2bc640041318a2e1888313c64e02bf0d8c097c64c8cb0196a3ff805d01b12b96573c80115d920005738ae48fff⟩,
⟨467,0x126070,47,0xa6c41007dd296e091c1518b5604c629345170c440d8c313c15f825f04b833b05f1123b03a633989df8c991938265c952909a1fa45300af19001196032d47ff15cb2b9e4008aec900018ce2d285bd00ba2b9c57247ff81b1⟩,
⟨583,0x7c83d81c2093,10,0xace14fc20f03f44952909a1fa43f88000000a⟩,
⟨604,0x24c0f0037,40,0x5441bf037102c619b848ec9cb0247276e4e8c1030997287c578c80095cb1fc4074c95892a521343f4800511bc196032d4517130619c8576c0d880ba1ffc573c80115d920005738ae48fff⟩,
⟨269,0x126078,21,0x13b72746091c086939610a209706720ffe2bb64000ae715c91ffe4a1c00512a521343f4805d01b1⟩,
⟨583,0x93035018406e031,40,0x234428b83710a4d05722200a6015e32002572cae790022bc032c065a95d918ce02e891d82b30df80a5847a829c18ac4e8c1030ffe20005738ae48fff021a26d44cb909a1fa4074c3fe01b1⟩,
⟨583,0x49818406e031,27,0x468851706c614a2091c37e099721343f48a5995e32002572cae790022bb202e808693a3040c074c7ff10002b9c57247ff81b1⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨604,0x4981a80c2037,57,0x7430ee61ba83de05e00dc42bd032102b9272c3fac8d314fc29f028b88018a4d16e2302c4400fca1f9650f8a2c14b32980578c80095cb2b9e4008af00cb0196a57647f1107500004a9463380ba021a26d44cb909a1fa431589d1820603a63ff880015ce2b923ffc0d88247⟩,
⟨583,0x24c0c2037,18,0x3e28c7918f0097012394b32bc64004ae715c91ffe319c05d09b503a6265c84d0fd2⟩,
⟨604,0x398126061,26,0x7e70c0129f20a847fc13b327463ff880015ce2b923ffc7f1107500004a1c05d01b125564e584288247254a42687e9000a⟩,
⟨607,0x4981840b2031,44,0xd5a4748426877f1fd01b8ca9411a629f028b88018a4d16e23f287e58ffe2b90572cae790022bb24000ae715c91ffe3f8883a8000254a06c40868851048e4edc8bb825c01741e383b186fc03a6265c84d0fd2⟩,
⟨607,0x24c0c2031,29,0x11a2145c1b1852888de04be1bf0a5995e32002572cae790022bb24000ae715c91ffe02e80d888f5021a26d40e9899721343f4862b025c⟩,
⟨0,0x24c0d4061,72,0xae21714686056e0b540fbcade0c91109644647f4100425da4c98abb15052a502a3ca7d14f929f01ee03e18a2e20062bd05268b71181623787e50fcb28b052ccaf19001196032d47ff15cb2b9e4008aec90002b9c57247ff8fe220ea00009438c67036223d408689b503a6265c955939610a2091c952909a1fa4002862b13b722ee097005d025f⟩,
⟨0,0x126061,18,0x3e28c7918f0000012f89b5132e42687e914b32bc64004ae715c91ffe319c05d01d3⟩,
⟨0,0x93,42,0x643029d0f9053f03fe152c1fba3fa8923029c22ee4edc62b13a3040c4aac91d8851178c2f884e08000021a074c0d880ba250e00287f115cb2b9e4008aec90002b9c57247ff92a5132e42687ff0fd2⟩,
⟨10,0x2000f907883ac1d00d805b82c0080037,19,0x26449c1098d1f824d7094508cc249a49809b5959a2a725638ac892162794265c91f0000⟩,
⟨186,0x6eaf53a0f907883ac1d00c905b82c01400800308164080037,44,0xc2e2b705510acf15204bc09770b08241e0ec8ac883901a9636a46b284a21a3c13ac7e48b8d270456f06860d08132026449ef13dd255c00285b892771dc04f209e493d22934578c84d0c07132e48f8ae78000⟩,
⟨269,0xd6484001f20f107583a01920b70580280080037,17,0x125911984a284c3098113224e08acd153925f65638ac8800a242c4f484cb923e⟩,
⟨186,0x3757a6f07c83c41d60e805b82c01400800308120080037,35,0x2a4055112ee0c34483cac794fb076437901c801401b52005068f12fb1f924e08684099013224f74957010d0174573c51795cb1dc04f209e493d22934578c4cb8000⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<85 then (if page<42 then (if page<21 then (if page<10 then (if page<5 then (if page<2 then (if page<1 then 0x82010001f803e007a00f001d803a007200e001b8036006a00d00198032006200c0017802e005a00b0015802a005200a00138026004a009001180220042008000f801e003a007000d801a0032006000b8016002a0050009801200220040007800e001a003000580090010001c00300050008000c0010001 else 0x102020003f807e00fa01f003d807a00f201e003b807600ea01d0039807200e201c0037806e00da01b0035806a00d201a0033806600ca0190031806200c2018002f805e00ba017002d805a00b2016002b805600aa0150029805200a20140027804e009a0130025804a009201200238046008a01100218042) else (if page<3 then 0x182030005f80be017a02f005d80b9017002dc05b00b5016802cc05900b1016002bc05700ad015802ac05500a90150029c05300a5053c029005180a20142028004f809e013a027004d809a0132026004b8096012a0250049809201220240047808e011a0230045808a011202200438086010a02100418082 else (if page<4 then 0x202040007f80fe01fa03f007d80fa01f203e007b80f601ea03d007980f201e203c007780ee01da03b007580ea01d203a007380e601ca039007180e201c2038006f80de01ba037006d80da01b2036006b80d601aa035006980d201a2034006780ce019a033006580ca0192032006380c6018a031006180c2 else 0x28405040a0013f027c04f409e013b027404e409c0137026c04d409a0133026404c4098012f025c04b4096012b025404a40940127024c0494092012302440484090011f023c047408e011b0234046408c0117022c045408a011302240444088010f021c0430085810a021204200838106020a04100818102))) else (if page<7 then (if page<6 then 0x30406040c0017f02fc05f40be017b02f405e40bc017702ec05d40ba017302e405c40b8016f02dc05b40b6016b02d405a40b4016702cc05940b2016302c405840b0015f02bc05740ae015b02b405640ac015702ac05540aa015302a405440a8014f029c05340a6014b029405240a40147028c05140a20143 else 0x38607080e081c0037e06f80de81bc037606e80dc81b8036e06d80da81b4036606c80d801af035c06b40d601ab035406a40d401a7034c06940d201a3034406840d0019f033c06740ce019b033406640cc0197032c06540ca0193032406440c8018f031c06340c6018b031406240c40187030c06140c20183) else (if page<8 then 0x4060808100820003fe07f80fe81fc03f607e80fc81f803ee07d80fa81f403e607c80f881f003de07b80f681ec03d607a80f481e803ce07980f281e403c607880f081e003be07780ee81dc03b607680ec81d803ae07580ea81d4083e07480e881d0039e07380e681cc039607280e481c8038e07180e281c4 else (if page<9 then 0x488090c1210241048008fc11f023d047808ec11d0239047008dc11b0235046808cc1190231046008bc117022d045808ac11502290450089c11302250448088c11102210440087c10f021d0438086c10d02190430085c10b02150428084c10902110420083c107020d0418082c10502090410081c1028204 else 0x5100a1c143028505080a0c1410281050009fc13f027d04f809ec13d027904f009dc13b027504e809cc139027104e009bc137026d04d809ac135026904d0099c133026504c80988130826004bc097412d825a04b2096012b825604aa0950129825204a20940127824e049a0930125824a049209201230245)))) else (if page<15 then (if page<12 then (if page<11 then 0x5b00b5c16b02d505a80b4c16902d105a00b3c16702cd05980b2c16502c905900b1c16282c405840b0416002bf057c0af415e02bb05740ae015b82b505680ac815882b0055e0ab815682ac05560aa815482a8054e0a98152029f05340a6414c0297052a0a50149829205200a3c147028d05180a2c1450289 else 0x62e0c5818a831406260c481888310061e0c38186830c06160c281848308060e0c18182830406060c08180830005fe0bf817e829105f80bec17d02f905f00bdc17b02f505e80bcc17902f105e00bbc17702ed05d80bac17502e905d00b9c17302e505c80b8c17102e105c00b7c16f02dd05b80b6c16d02d9) else (if page<13 then 0x6ae0d581aa835406a60d481a88350069e0d381a6834c06960d281a48348068e0d181a2834406860d081a08340067e0cf819e833c06760ce819c8338066e0cd819a833406660cc81988330065e0cb8196832c06560ca81948328064e0c98192832406460c881908320063e0c7818e831c06360c6818c8318 else (if page<14 then 0x7300e5c1cb039507280e4c1c9039107200e3c1c7038d07180e2c1c5038907100e1c1c3038507080e0c1c1038107000dfc1bf037d06f80dec1bd037906f00ddc1bb037506e80dcc1b9037106e00dbc1b7036d06d80dac1b5036906d00d9c1b3036506c80d8c1b1036006be0d781ae835c06b60d681ac8358 else 0x7b00f5c1eb03d507a80f4c1e903d107a00f3c1e703cd07980f2c1e503c907900f1c1e303c507880f0c1e103c107800efc1df03bd07780eec1dd03b907700edc1db03b507680ecc1d903b107600ebc1d703ad07580eac1d503a907500e9c1d303a507480e8c1d103a107400e7c1cf039d07380e6c1cd0399))) else (if page<18 then (if page<16 then 0x832106020b8416082a1050209841208221040207840e081a1030205840a081210202038406080a10102018402080210001ff83fe07fa0ff01fd83fa07f20fe01fb83f607ea0fd01f983f207e20fc01f703ed07d80fac1f503e907d00f9c1f303e507c80f8c1f103e107c00f7c1ef03dd07b80f6c1ed03d9 else (if page<17 then 0x8b4116422c045708ac115422a045308a41144228044f089c1134226044b089411242240447088c1114222044308841104220043f087c10f421e043b087410e421c0437086c10d421a0433086410c4218042f085c10b4216042b085410a42140427084c1094212042308441084210041e083a107020d841a else 0x93a127024d84990930125c24b04950928124c24904910920123c247048d091812242440487090c1214242048309041204240047f08fc11f423e047b08f411e423c047708ec11d423a047308e411c4238046f08dc11b4236046b08d411a4234046708cc1194232046308c41184230045f08bc117422e045b)) else (if page<19 then 0x9cc139427204e309c4138427004df09bc137426e04db09b4136426c04d709ac135426a04d309a4134426804cf099a133026484c8098e130c26104c1098012fc25f04bd097612e825c84b8096e12d825a84b4096612c825804af095c12b425604ab095412a425404a6094a129025184a20942128024f849e else (if page<20 then 0xa50149c29305250a48148c29105210a40147c28f051d0a38146c28d05190a30145c28b05150a28144c28905110a20143c287050d0a18142c28505090a10141c28305050a08140c281050009fe13f827e84fc09f613e827c84f809ee13d827a84f409e413c427804ef09dc13b427604eb09d413a427404e7 else 0xad2159c2b305650ac8158c2b105610ac0157c2af055d0ab8156c2ad05590ab0155c2ab05550aa8154c2a905510aa0153c2a7054d0a98152c2a505490a90151c2a305450a88150c2a105410a8014fc29f053d0a7814ec29d05390a7014dc29b05350a6814cc29905310a6014bc297052d0a5814ac2950529))))) else (if page<31 then (if page<26 then (if page<23 then (if page<22 then 0xb5616a82d485a80b4e16982d285a40b4616882d085a00b3e16782ce859c0b3616682cc85980b2e16582ca85940b2616482c885900b1e16382c6858c0b1616282c485880b0e16182c285840b0616082c0857f0afc15f42be057b0af415e02bb85760aea15d02b985720ae215c02b7856e0ada15b02b5856a else 0xbdc17b42f605eb0bd417a42f405e70bcc17942f205e30bc417842f005df0bbc17742ee05db0bb417642ec05d70bac17542ea05d30ba417442e805cf0b9c17342e605cb0b9417242e405c60b8a170c2e105c10b8016fc2df05bd0b7816ec2dd05b90b7016dc2db05b50b6816cc2d905b10b6016bc2d685ac) else (if page<24 then 0xc6218c0317862e0c5a18b0315862a0c5218a031386260c4a189031186220c42188030f861e0c3a187030d861a0c32186030b86160c2a185030986120c221840307860e0c1a183030586090c10181c30306050c08180c30106010c0017f82fe85fc0bf617e82fc85f80bee17d42fa05f30be417c42f805ef else (if page<25 then 0xce219c0337866e0cda19b0335866a0cd219a033386660cca199033186620cc2198032f865e0cba197032d865a0cb2196032b86560caa195032986520ca21940327864e0c9a1930325864a0c92192032386460c8a191032186420c82190031f863e0c7a18f031d863a0c7218e031b86360c6a18d03198632 else 0xd621ac035786ae0d5a1ab035586aa0d521aa035386a60d4a1a9035186a20d421a8034f869e0d3a1a7034d869a0d321a6034b86960d2a1a5034986920d221a40347868e0d1a1a30345868a0d121a2034386860d0a1a1034186820d021a0033f867e0cfa19f033d867a0cf219e033b86760cea19d03398672))) else (if page<28 then (if page<27 then 0xde61bc837886f00dde1bb837686ec0dd61ba837486e80dce1b9837286e40dc61b8837086e00dbe1b7836e86dc0db61b6836c86d80dae1b5836a06d30da41b4436806cf0d9c1b3436606cb0d941b2436406c70d8c1b1436206c30d841b0436006bf0d7c1af435e06bb0d741ae435c06b70d6a1ad035986b2 else 0xe661cc839887300e5e1cb8396872c0e561ca839487280e4e1c9839287240e461c8839087200e3e1c7838e871c0e361c6838c87180e2e1c5838a87140e261c4838887100e1e1c38386870c0e161c2838487080e0e1c1838287040e061c0838087000dfe1bf837e86fc0df61be837c86f80dee1bd837a86f4) else (if page<29 then 0xee81dcc3b907710ee01dbc3b7076d0ed81dac3b507690ed01d9c3b307650ec81d8c3b107610ec01d7c3af075d0eb81d6c3ad07590eb01d5c3ab07550ea81d4c3a907510ea01d3c3a7074d0e981d2c3a507490e901d1c3a307450e881d0c3a107410e801cfc39f073c0e761ce839c87380e6e1cd839a8734 else (if page<30 then 0xf721ee03db87b60f6a1ed03d987b20f621ec03d787ad0f581eac3d507a90f501e9c3d207a30f441e843d0079e0f3a1e703cd879a0f321e603cb87960f2a1e503c987920f221e403c7878e0f1a1e303c5878a0f121e203c387860f0a1e103c187820f021e003bf877e0ef81dec3bd07790ef01ddc3bb0775 else 0xffe1ff83fe87fc0ff61fe83fb87f60fea1fd03f987f20fe21fbc3f707ed0fd81fac3f507e90fd01f9c3f307e50fc81f8c3f107e10fc01f7c3ef07dd0fb81f6c3ed07d90fb01f5c3eb07d50fa81f4c3e907d10fa01f3c3e707cd0f981f2c3e487c60f8a1f103e187c20f821f003df87be0f7a1ef03dd87ba)))) else (if page<36 then (if page<33 then (if page<32 then 0x108a211042188421082210041f883e107a20f041d883a107220e04198832106220c0417882e105a20b0415882a105220a04138826104a209041108211040207c40f081d1038206c40d0819102e205840a8814102620484088810101e2038406880c101620284048808100e20184028804100620084008800 else 0x110c2214442088311042204440087f10fc21f443e087b10f421e443c087710ec002805d087410e621c8438086f10dc21b4436086b10d421a4434086710cc2194432086310c42184430085f10ba217042d885a10b2216042b885610aa2150429885110a0213c427084d1098212c150084a109221204238846) else (if page<34 then 0x1192232046388c6118a231046188c21182230045f88be117a22f045d88ba117222e045b88b6116822cc45888b0115e22b845688ac115622a845488a8114e229445208a311442284450089f113c227444e089b1134226444c0897112c225444a089311242244448088f111c2234446088b111422244440887 else (if page<35 then 0x1218242c48509091210241c48309051208240c4810901120023fc47f08fd11f823ec47d08f911f023dc47b08f511e823cc47888f011de23b847688ec11d623a847488e811ce239847288e411c6238847088e011be237846e88dc11b6236846c88d811ae235446a08d311a4234446788ce119a233046588ca else 0x129c25344a6094b129425244a40947128c25144a20943128425044a0093f127c24f449e093b127424e449c0937126a24d04998932126224c0497892e125824ac49509291250249c49309251248248c49109211240247c48f091d1238246c48d09191230245c48b09151228244c48909111220243c487090d))) else (if page<39 then (if page<37 then 0x132426444c8098f131c26344c6098b131426244c40987130c26144c20983130426044c0097f12fc25f44be097b12f425e44bc097712ec25d44ba097312e425c44b8096f12dc25b44b6096b12d425a44b4096712c8258c4b1096112c025784ae895c12b625684ac895812ae25584aa095312a425444a8094f else (if page<38 then 0x13a427444e809cf139c27344e609cb139427244e409c7138c27144e209c3138427044e009bf137c26f44de09bb137426e44dc09b7136c26d44da09b3136426c44d809af135c26b44d609ab135426a44d409a7134c26944d209a3134426844d0099f133c26744ce099b133426644cc0997132c26544ca0993 else 0x142428445080a0f141c28345060a0b141428245040a07140c28145020a031404280450009ff13fc27f44fe09fb13f427e44fc09f713ec27d44fa09f313e427c44f809ef13dc27b44f609eb13d427a44f409e713cc27944f209e313c427844f009df13bc27744ee09db13b427644ec09d713ac27544ea09d3)) else (if page<40 then 0x14a8294c5290a50149e29345260a4b149429245240a47148c29145220a43148429045200a3f147c28f451e0a3b147428e451c0a37146c28d451a0a33146428c45180a2f145c28b45160a2b145428a45140a27144c28945120a23144428845100a1f143c287450e0a1b1434286450c0a17142c285450a0a13 else (if page<41 then 0x15282a4c5490a9115202a3c5470a8d15182a2c5450a8915102a1c5430a8515082a0c5410a81150029fc53f0a7d14f829ec53d0a7914f029dc53b0a7514e829cc5390a7114e029bc5370a6d14d829ac5350a6914d0299c5330a6514c8298c5310a6114c0297c52f0a5d14b8296c52d0a5914b0295c52b0a55 else 0x15aa2b505698ad215a22b405678ace159a2b305650ac915902b1c5630ac515882b0c5610ac115802afc55f0abd15782aec55d0ab915702adc55b0ab515682acc5590ab115602abc5570aad15582aac5550aa915502a9c5530aa515482a8c5510aa115402a7c54f0a9d15382a6c54d0a9915302a5c54b0a95)))))) else (if page<63 then (if page<52 then (if page<47 then (if page<44 then (if page<43 then 0x162c2c5458a0b1316242c405878b0e161a2c305858b0a16122c205838b06160a2c105818b0216022c0057f8afe15fa2bf057d8afa15f22be057b8af615ea2bd05798af215e22bc05778aee15da2bb05758aea15d22ba05738ae615ca2b905718ae215c22b8056f8ade15ba2b7056d8ada15b22b6056b8ad6 else 0x16ae2d585aa8b5416a62d485a88b50169e2d385a68b4c16962d285a48b48168e2d185a28b4416862d085a08b40167e2cf859e0b3b16742ce459c0b37166c2cd459a0b3316642cc45980b2f165c2cb45960b2b16542ca45940b27164c2c945920b2316442c845900b1f163c2c7458e0b1b16342c6458c0b17) else (if page<45 then 0x17362e685cc8b98172e2e585ca8b9417262e485c88b90171e2e385c68b8c17162e285c48b88170e2e185c28b8417062e085c08b8016fe2df85be8b7c16f22de05bb8b7616ea2dd05b98b7216e22dc05b78b6e16da2db05b58b6a16d22da05b28b6416c62d885b08b6016be2d785ae8b5c16b62d685ac8b58 else (if page<46 then 0x17bc2f745ee0bdb17b42f645ec0bd717ac2f545ea0bd317a42f445e80bcf179c2f345e60bcb17942f245e40bc717862f085e08bc0177e2ef85de8bbc17762ee85dc8bb8176e2ed85da8bb417662ec85d88bb0175e2eb85d68bac17562ea85d48ba8174e2e985d28ba417462e885d08ba0173e2e785ce8b9c else 0x184430846100c1f183c307460e0c1b1834306460c0c17182c305460a0c13182430446080c0f181c30346060c0b181430246040c07180c30146020c03180430046000bff17fc2ff45fd8bfa17f22fe05fb8bf617e82fcc5f90bf017de2fb85f68bec17d62fa85f48be817ce2f985f28be417c42f845f00bdf))) else (if page<49 then (if page<48 then 0x18ce31986328c6418c631886308c6018be317862e8c5c18b6316862c8c5818ae315862a8c5418a631486288c50189e31386268c4c189631286248c48188e31186228c44188631086208c3f187c30f461e0c38186e30d861a8c34186630c86188c30185e30b46160c2b185430a46140c27184c30946120c23 else 0x1950329c6530ca51948328c6510ca11940327c64f0c9d1938326c64d0c991930325c64b0c951928324c6490c911920323c6470c8d191832286448c88190e32186428c84190632086408c8018fe31f863e8c7c18f631e863c8c7818ee31d863a8c7418e631c86388c7018de31b86368c6c18d631a86348c68) else (if page<50 then 0x19d833a86748ce819ce33986728ce419c633886708ce019be337866e8cdb19b4336466c0cd719ac335466a0cd319a433446680ccf199a33306658cca199233206638cc6198a33106618cc21982330065f8cbe197a32f065d8cba197232e065b8cb6196832cc6590cb1196032bc6570cad195832ac6550ca9 else (if page<51 then 0x1a5c34b46960d2b1a5434a46940d271a4c34946920d231a4434846900d1f1a3c347468e0d1b1a34346468c0d171a2c345468a0d131a2434406878d0e1a1a34306858d0a1a1234206838d061a0a34106818d021a02340067f8cfe19fa33f067d8cfa19f233e067b8cf619ea33d06798cf219e233c06778cee else 0x1adc35b46b60d6b1ad435a46b40d671acc35946b20d631ac435846b00d5f1abc35746ae0d5b1ab435646ac0d571aac35546aa0d531aa435446a80d4f1a9c35346a60d4b1a9435246a40d471a8c35146a20d431a8435046a00d3f1a7c34f469e0d3b1a7434e469c0d371a6c34d469a0d331a6434c46980d2f)))) else (if page<57 then (if page<54 then (if page<53 then 0x1b5e36b86d68dac1b5636a86d40da71b4c36946d20da31b4436846d00d9f1b3c36746ce0d9b1b3436646cc0d971b2c36546ca0d931b2436446c80d8f1b1c36346c60d8b1b1436246c40d871b0c36146c20d831b0436046c00d7f1afc35f46be0d7b1af435e46bc0d771aec35d46ba0d731ae435c46b80d6f else 0x1be037bc6f70ded1bd837ac6f50de91bd0379c6f30de51bc8378c6f10de11bc0377c6ef0ddd1bb8376c6ed0dd91bb0375c6eb0dd51ba8374c6e90dd11ba0373c6e70dcd1b98372c6e50dc91b90371c6e30dc51b88370c6e10dc11b8036fc6df0dbd1b7836ec6dd0db81b6e36d86da8db41b6636c86d88db0) else (if page<55 then 0x1c6038bc7170e2d1c5838ac7150e291c50389c7130e251c48388c7110e211c40387c70f0e1d1c38386c70d0e191c30385c70b0e151c28384c7090e111c20383c7070e0d1c18382c7050e091c10381c7030e051c08380c7010e011c0037fc6ff0dfd1bf837ec6fd0df91bf037dc6fb0df51be837cc6f90df1 else (if page<56 then 0x1ce639c87388e701cde39b87368e6c1cd639a87348e681cce39987320e631cc439847300e5f1cbc397472e0e5b1cb439642808e581cae395872a8e541ca639487288e501c9e39387268e4c1c9639287248e481c8e39187228e441c8639087208e401c7e38f071d8e3a1c7238e071b8e351c6838cc7190e31 else 0x1d663ac87588eb01d5e3ab87568eac1d563aa87548ea81d4e3a987528ea41d463a887508ea01d3e3a7874e8e9c1d363a6874c8e981d2e3a5874a8e941d263a487488e901d1e3a387468e8c1d163a287448e881d0e3a187428e841d063a087408e801cfe39f873e8e7c1cf639e873c8e781cee39d873a8e74))) else (if page<60 then (if page<58 then 0x1de83bcc7790ef11de03bbc7770eed1dd83bac7750ee91dd03b9c7730ee51dc83b8c7710ee11dc03b7c76f0edd1db83b6c76d0ed91db03b5c76b0ed51da83b4c7690ed11da03b3c7670ecd1d963b287648ec81d8e3b187628ec41d863b087608ec01d7e3af875e8ebc1d763ae875c8eb81d6e3ad875a8eb4 else (if page<59 then 0x1e683ccc7990f311e603cbc7970f2d1e583cac7950f291e503c9c7930f251e483c8c7910f211e403c7c78f0f1d1e383c6c78d0f191e303c5c78b0f151e283c4c7890f111e203c3c7870f0d1e183c2c7850f091e103c1c7830f051e083c0c7810f011e003bfc77f0efd1df83bec77d0ef91df03bdc77b0ef5 else 0x1ef63de87bc8f781eee3dd87ba8f741ee63dc87b88f701ede3db87b68f6c1ed63da87b48f641ec63d887b08f601ebe3d787ae8f5c1eb63d687ac8f581eae3d587aa8f541ea63d487a70f4d1e983d2c7a50f491e903d1c7a30f451e883d0c7a10f411e803cfc79f0f3d1e783cec79d0f391e703cdc79b0f35)) else (if page<61 then 0x1f783eec7dd0fb91f703edc7db0fb51f683ecc7d90fb11f603ebc7d70fad1f583eac7d50fa91f503e9c7d30fa51f483e8c7d10fa11f403e7c7cf0f9d1f383e6c7cd0f991f303e5c7cb0f951f283e4c7c90f911f203e3c7c70f8d1f183e2c7c50f891f103e1c7c30f851f083e0c7c10f811f003dfc7bf0f7c else (if page<62 then 0x206840cc8191031206040bc817102d205840ac81510292050409c81310252048408c81110212040407c80f101d2038406c80d10192030405c80b10152028404c80910112020403c807100d2018402c80510092010401c80310052008400c0000fc91f903f1c7e30fc51f883f0c7e10fc11f803efc7df0fbd else 0x20e841cc839107120e041bc837106d20d841ac835106920d0419c833106520c8418c831106120c0417c82f105d20b8416c82d105920b0415c82b105520a8414c829105120a0413c827104d2098412c82510492090411c82310452088410c8211041208040fc81f103d207840ec81d1039207040dc81b1035))))) else (if page<74 then (if page<68 then (if page<65 then (if page<64 then 0x216842cc85910b1216042bc85710ad215842ac85510a92150429c85310a52148428c85110a12140427c84f109d2138426c84d10992130425c84b10952128424c84910912120423c847108d2118422c84510892110421c84310852108420c8411081210041fc83f107d20f841ec83d107920f041dc83b1075 else 0x21e843cc87910f121e043bc87710ed21d843ac87510e921d0439c87310e521c8438c87110e121c0437c86f10dd21b8436c86d10d921b0435c86b10d521a8434c86910d121a0433c86710cd2198432c86510c92190431c86310c52188430c86110c1218042fc85f10bd217842ec85d10b9217042dc85b10b5) else (if page<66 then 0x226844cc8991131226044bc897112d225844ac89511292250449c89311252248448c89111212240447c88f111d2238446c88d11192230445c88b11152228444c88911112220443c887110d2218442c88511092210441c88311052208440c8811101220043fc87f10fd21f843ec87d10f921f043dc87b10f5 else (if page<67 then 0x22e845cc8b9117122e045bc8b7116d22d845ac8b5116922d0459c8b3116522c8458c8b1116122c0457c8af115d22b8456c8ad115922b0455c8ab115522a8454c8a9115122a0453c8a7114d2298452c8a511492290451c8a311452288450c8a11141228044fc89f113d227844ec89d1139227044dc89b1135 else 0x236846cc8d911b1236046bc8d711ad235846ac8d511a92350469c8d311a52348468c8d111a12340467c8cf119d2338466c8cd11992330465c8cb11952328464c8c911912320463c8c7118d2318462c8c511892310461c8c311852308460c8c11181230045fc8bf117d22f845ec8bd117922f045dc8bb1175))) else (if page<71 then (if page<69 then 0x23e847cc8f911f123e047bc8f711ed23d847ac8f511e923d0479c8f311e523c8478c8f111e123c0477c8ef11dd23b8476c8ed11d923b0475c8eb11d523a8474c8e911d123a0473c8e711cd2398472c8e511c92390471c8e311c52388470c8e111c1238046fc8df11bd237846ec8dd11b9237046dc8db11b5 else (if page<70 then 0x246848cc9191231246048bc917122d245848ac91512292450489c91312252448488c91112212440487c90f121d2438486c90d12192430485c90b12152428484c90912112420483c907120d2418482c90512092410481c90312052408480c9011201240047fc8ff11fd23f847ec8fd11f923f047dc8fb11f5 else 0x24e849cc939127124e049bc937126d24d849ac935126924d0499c933126524c8498c931126124c0497c92f125d24b8496c92d125924b0495c92b125524a8494c929125124a0493c927124d2498492c92512492490491c92312452488490c9211241248048fc91f123d247848ec91d1239247048dc91b1235)) else (if page<72 then 0x25684acc95912b125604abc95712ad25584aac95512a925504a9c95312a525484a8c95112a125404a7c94f129d25384a6c94d129925304a5c94b129525284a4c949129125204a3c947128d25184a2c945128925104a1c943128525084a0c9411281250049fc93f127d24f849ec93d127924f049dc93b1275 else (if page<73 then 0x25e84bcc97912f125e04bbc97712ed25d84bac97512e925d04b9c97312e525c84b8c97112e125c04b7c96f12dd25b84b6c96d12d925b04b5c96b12d525a84b4c96912d125a04b3c96712cd25984b2c96512c925904b1c96312c525884b0c96112c125804afc95f12bd25784aec95d12b925704adc95b12b5 else 0x26684ccc999133126604cbc997132d26584cac995132926504c9c993132526484c8c991132126404c7c98f131d26384c6c98d131926304c5c98b131526284c4c989131126204c3c987130d26184c2c985130926104c1c983130526084c0c981130126004bfc97f12fd25f84bec97d12f925f04bdc97b12f5)))) else (if page<79 then (if page<76 then (if page<75 then 0x26e84dcc9b9137126e04dbc9b7136d26d84dac9b5136926d04d9c9b3136526c84d8c9b1136126c04d7c9af135d26b84d6c9ad135926b04d5c9ab135526a84d4c9a9135126a04d3c9a7134d26984d2c9a5134926904d1c9a3134526884d0c9a1134126804cfc99f133d26784cec99d133926704cdc99b1335 else 0x27684ecc9d913b127604ebc9d713ad27584eac9d513a927504e9c9d313a527484e8c9d113a127404e7c9cf139d27384e6c9cd139927304e5c9cb139527284e4c9c9139127204e3c9c7138d27184e2c9c5138927104e1c9c3138527084e0c9c1138127004dfc9bf137d26f84dec9bd137926f04ddc9bb1375) else (if page<77 then 0x27e84fcc9f913f127e04fbc9f713ed27d84fac9f513e927d04f9c9f313e527c84f8c9f113e127c04f7c9ef13dd27b84f6c9ed13d927b04f5c9eb13d527a84f4c9e913d127a04f3c9e713cd27984f2c9e513c927904f1c9e313c527884f0c9e113c127804efc9df13bd27784eec9dd13b927704edc9db13b5 else (if page<78 then 0x286850cca191431286050bca17142d285850aca1514292850509ca1314252848508ca1114212840507ca0f141d2838506ca0d14192830505ca0b14152828504ca0914112820503ca07140d2818502ca0514092810501ca0314052808500ca01140128004ffc9ff13fd27f84fec9fd13f927f04fdc9fb13f5 else 0x28e851cca39147128e051bca37146d28d851aca35146928d0519ca33146528c8518ca31146128c0517ca2f145d28b8516ca2d145928b0515ca2b145528a8514ca29145128a0513ca27144d2898512ca2514492890511ca2314452888510ca211441288050fca1f143d287850eca1d1439287050dca1b1435))) else (if page<82 then (if page<80 then 0x296852cca5914b1296052bca5714ad295852aca5514a92950529ca5314a52948528ca5114a12940527ca4f149d2938526ca4d14992930525ca4b14952928524ca4914912920523ca47148d2918522ca4514892910521ca4314852908520ca411481290051fca3f147d28f851eca3d147928f051dca3b1475 else (if page<81 then 0x29e853cca7914f129e053bca7714ed29d853aca7514e929d0539ca7314e529c8538ca7114e129c0537ca6f14dd29b8536ca6d14d929b0535ca6b14d529a8534ca6914d129a0533ca6714cd2998532ca6514c92990531ca6314c52988530ca6114c1298052fca5f14bd297852eca5d14b9297052dca5b14b5 else 0x2a6854cca9915312a6054bca97152d2a5854aca9515292a50549ca9315252a48548ca9115212a40547ca8f151d2a38546ca8d15192a30545ca8b15152a28544ca8915112a20543ca87150d2a18542ca8515092a10541ca8315052a08540ca8115012a0053fca7f14fd29f853eca7d14f929f053dca7b14f5)) else (if page<83 then 0x2ae855ccab915712ae055bcab7156d2ad855acab515692ad0559cab315652ac8558cab115612ac0557caaf155d2ab8556caad15592ab0555caab15552aa8554caa915512aa0553caa7154d2a98552caa515492a90551caa315452a88550caa115412a8054fca9f153d2a7854eca9d15392a7054dca9b1535 else (if page<84 then 0x2b6856ccad915b12b6056bcad715ad2b5856acad515a92b50569cad315a52b48568cad115a12b40567cacf159d2b38566cacd15992b30565cacb15952b28564cac915912b20563cac7158d2b18562cac515892b10561cac315852b08560cac115812b0055fcabf157d2af855ecabd15792af055dcabb1575 else 0xaf195e22bc25780aef95de2bba5770aed95da2bb0575caeb15d52ba8574cae915d12ba0573cae715cd2b98572cae515c92b90571cae315c52b88570cae115c12b8056fcadf15bd2b7856ecadd15b92b7056dcadb15b5))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 46, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<5422) : wantedMask i=outRhs i := by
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
    · by_cases hh74 : i<4736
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
        · by_cases hh71 : i<4544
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
      · by_cases hh79 : i<5056
        · by_cases hh76 : i<4864
          · by_cases hh75 : i<4800
            · have h := outPg4736 ⟨i-4736,by omega⟩
              rw [show 4736+(i-4736)=i by omega] at h
              exact h
            · have h := outPg4800 ⟨i-4800,by omega⟩
              rw [show 4800+(i-4800)=i by omega] at h
              exact h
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
        · by_cases hh82 : i<5248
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem exactCore (f : Nat → Bool) (h : ∀ j<5604, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Bank20262) j)) : ∀ i<5422, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  exact U25CarryPilot.exactCore
