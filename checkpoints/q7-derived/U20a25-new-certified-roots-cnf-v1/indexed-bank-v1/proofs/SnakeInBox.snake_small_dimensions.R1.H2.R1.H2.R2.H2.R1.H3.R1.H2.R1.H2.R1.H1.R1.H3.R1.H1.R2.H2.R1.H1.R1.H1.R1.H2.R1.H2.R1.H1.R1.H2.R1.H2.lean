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
    let pair : Nat × Nat := if page<85 then (if page<42 then (if page<21 then (if page<10 then (if page<5 then (if page<2 then (if page<1 then (0x3485120807110f060304872f8603b24028070603048631d0090e29018406053383224f1329100421080201af143c031e0502318a018040200404318a0180411f1818060230dd59304f0908030d02160a02070802022a0a09030909032eab028b30027e4f0908100904019d0c40030d0315070201c0201807040302b301c020190611060201e01807030e050203c4041c190c050230e002cb20510f072907033782082913040332dc01c0160a10010e070303c520020518031d0704042901030612050602eb3487290c1001020c08031b02a201d920010f040b080332dc01cf0220040a09070203cd08180808080408080214111c030c05045b33a10401a4040c030306090236ee04350321050336f22d0803041d06030403211403091807032f8d02b449082f2908101409032ed802a148496f09010211090302bd33d2205b39050401af260a0c1a05042d33cf01800e140d2507053793010603d5010603d1010603cd010603c9010603c5010603c0201008040301b333990f1119074f312107080b0403120b050b0305040309010205020031be018602010183010101e0100807040201f008040341050104b43284380c0228060103ad010503a9010503a038040321050102e9019e2e31e1180809372024190b0131cc201805057a041408011001d0010f0c010209040c0a0101c020100f040201c0201c030905011001d70a0e10080706080101c02010080705060132c201023698018c0202018501020402040300,547) else (0x378a042510040301b72c2d33d2111f030f2620051c0309030c100101a9107061020d0f090335100b0c01071c0d0709031f0a080133a155081311033c070236ef01083801a80208349910102510080729080401c020100304019f2127090f050308042511070504030c09030425040c030309070133e5040801c80402380102202002021801023001031010020208010233d21c030c0d1c018f070333e5091728030185060333e50642030e7706033c01031c01030c0408030103db2fb103a310542018070201b531bc1b02e00b601f180d1c03110c0230a402e1018021120e150808021b02bb1601b11910060404b5328a431d14040f070332dc507f071a050630fa01b608043607050401060a0403b031021005080603260a09081505040c080703120504039b0832080705100305070a0106010102a101a9163201071003130902318c7c04371808251208027131e601832718100f050801061ad20202061ad102023c01022ed903b308670403202002021c0102300103101002020c01023801031801030808020204040201339e4029010f0f060301cf140d0305018732ff01e0030701a708020e020806042d33d901e003071b028301ce1210010707410902328604083404173907023192740c2f181928070236d7032404280503031c0c1025050230ff01f00708063b58200f2103050c00,500)) else (if page<3 then (0x38c180206039b142904061e060201b35d33d5020a0204260c022c01021d1f030205061d1402019c0b08042a05075b33ae1b027c0f10230204010902180e020f0385070f121c04010509150b0204b531eb1f241c1c0401170c0a0230b503953302030520030f09012f30871b028301804e121001460a0201a708020707020f070301e0100b030401e001100a0438060201d709100f0533060231863b0410018c050333d43003040c1406032d01f92fd601b0301c0606780b0a030199070f0918050433ef0f07120f083007022f8502b301804020050332b102b121780e0802100f11270b0231b8372020690126070236da0c35030436e605300f1c050201c027020431c61b213807180818080302ea6018072612060302a301af1237040401c1300707040336f22d08030418060201f008070315050201c03008070513060201c30419100403600197080c04320f070333b62f09172803462007090f0b02318a7b085d0118060332dc01af180f0a110603318a0180600117050401c106190305461a20401f0917070620401f09080f1110010e0a0232d05c643e0d050233af01fc0d375b20060401c01b0204019f300c24040337241b0a0e0c0603100807052007060332d001db1012040401e101061c0e1b010205033a03d61a02010c060204b52ebc1c03a90188050302eb308503bf67040435aa08385030050401c01728030332c202e901bd0226050302a72801980f040602a728019f083005230703180d04081d0b0603318a01e11806040301e535b1020533b10280240304338d03d8380319010408080271018007071206060201872d02a52d32a8045c35030c050b00,608) else (if page<4 then (0x1bb140c21040301bb14111c040332a55940241b091803080232e14e01fc024201810301170102180c0103953804061203031508010189018734c8020606171108033001cf12120c30060201e0130c032d0502160a08781f050332d37128072105043384502047091728070201f92f8503ea0921050301e302a42f8502d80192200a1e080233ac303817141406022f8502b301b7092f05032d33fb01b73018050333ac095d190302021108032d33fb01b345040401c137020436a05f210707050332c401e70a08040401f1070106040371412317040401c126140410050232d5504f1f01390603019f3029030301b501cb318a3e126e19070402d001072d02a5318a01cf0821060301c001200304018e320f1217050336de24190a12050302ff30f9310197380504018e32200f040432f004b7020504a80f0709070502019901020b3601030109020d0b0301c02117030404b532ae380505120106080201b55b01f72f8502eb018a39070304872f8503ea0c38050336fb0417030436f60c14030402d2318a2501aa082406032d3488713e2e020208070c0a0330a1028b30027e4f21070401b55b01f72f8502eb018821170304140b012f9002f8041f14240f1a1309010601900a060107010612210a02318a01801f221622090702328a5d030117010207080201db100e01020304070201c00f111f0311060101b11ac6020201b31ac50202328804018303024001023001020801020410020133cd0411076e08100202420a0233f20c0a080302020807350a0201852f34bd0265020c35010301230c0236da182904061e0f050800,590) else (0x32d458062208381e35080131b87a060859050201f92f8503b3370921060231b87a0640170a32070136da0c090324090603038c0c090329050436f210020510038c1c09031904062d090101f730cf01801031370602030c09031507192b080132f003e707181805032d5b2d32d357204039080433e701f00f0a373c0f0d0f090301e30d080720050232f003a641071424060301b7280818040201b530a502f16011012f070331b87a064017090f070201c11e020401ef010801bd2001b60812080712080334e56b0708190f080a0e090201892d31ba1d03ca07490703338d03ca0f0a0e29060330a403e10207070a0719080356230187030434d6380501a2040501c01f08110724060130a402df3a0302040c343001110b022d33f901df120e050301af1138030430fc0190084f1105042f34ab0d01b3040530fc01900858040501c03008070321060101b11ab6020201b31ab502024001022d33a901f807213306022d33d901f0080724060220010232a96e0c09040208010204200201038c090309031c2507020c038408020b02151e13090236da28020636fa081904060e060202850804032d0807051f0901319179261811082107022d01f931866f1c042c251c09024330df7a064021060331850185241802021c0401170a0230a102bb01802f04052f853f02fc26091819100802318a018040200f0503600e080903060807120e090b02328a0e1808060c17110705041b0c01318a0180370a16210603318a0180370a1f18011a080133d16116380402318a0180410e0824060201895b33c9021c601f0938090336da2503350318050700,595)))) else (if page<7 then (if page<6 then (0x31f5150f111509016918090132ac2a56402a15090810090a0201c0201807040201c0201e030301c038020401e018060111050102d75028060105040612100a011001d0100e010504060a090101c020100f040201c0201e030301c030020401e0100e01090501042c040802051d04080101c0201008070306013796020f0705040502050c0a0230b630024e304f0504081002120c030201de020e020d0504080210260201c60109060802010d0f0b1024020206120035bf010402e001041201030a083c01980401123c0203123a020501930501123c05187b05012f01b530a302a337062a1038740a0101e132f6040b0f23180712166c0b01018701e132f6106c0c0b610801123c05385b0501018631ac01a8480f061a40300703520c0101b3018733bd145324500701018933a31812025a180408490a0136de080c030336da150318040236e3130903084806012d2d2e2d3284141101f807030c1217780e0202e0123c030302e012033954050236da0c0c030336e30305071c050233a34c030c1018060231d802da062a2404410f0802028e33bc0408550f15010b07440b0101e0100807040301d709100b040341070101e1338440432105021010020218010308040c04090503080802021c01030c0103040440030136e308040321050203a4180403113f060131e5123c05570502318a1f0e12413720070231865b20083d1b06025b02a7318a0180082f0719080202a72ed802d10e0b0a020c2f410a03318a0180083817050232b20608380801020c08025b01f92f8502b301804f06032f8502b30180400f083c050800,587) else (0x1c0380705090a1807015b33e76001271d03010e090102160d0102b201c30c111f05020180780705091006021001e10707090712070130010220200202100102380103180802023e01031e0103060210030101bd12020601c30c111e01090f070101c02018030401e10e0907050d0601082f01802908110608080201e1170705030a0601380102180102300103101002020801023e01031e01030e020803010401013e01021e0102300103101002020e010238010318010308080202060202012f33fb42027c30080721090236d1010703930107038b01070387010702ff402010080601070800021e0a07070709010e0a0a0202d219200704130603019b01ad02082908080806080a0302eb010702e7010702e3010702df010702da010702d7201008040402b3182212060703040409040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f008060141050101bb350f030201c0300807040230030606040201c0300e030301c038020401f008060121060600,383)) else (if page<8 then (0x1e625f19070519070310570a4f270a0e050b090334a9780a021c172107042d33af01bb25040501c020020501c11f18030402bf01c329040807090704018a45181e0513060536d608490705050543380510030407070301b70a3803044601ed01a61129050502b301c0020602cf040806105a1006020e0220190d04517f050c100106070301d90719040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c060101e001180605050301d7190f03023306022d31d301b81f09100f3a08670a036001970809073206046001900f091f1a0f0f080201b7308503f50d290408070c0c090b0101e019040205050707010a290609060516070201c02010030401c00f18090f0306070130e60180402010050303d730dd2702065a1e0809340d140c023487320631070185060433f701c31d251008060201b828100f3a08670704019f28082104042d31fd018e11411e010925410a0501c020020501c11f10030432ac3050018404090f0f0803080e0a0711050401c10629010e05030a764019120f05070401c02011040a05030801d808070a04020503050a0201c0201f030401c030020501e0100f030204060101e0100f06030501018e322117070503018e32201801060f0208090010100202180802021e01030e0103060240030132c56801fe060c01860130050207220c0120010230100202380103080802023e01030e0103060220070400,529) else (if page<9 then (0x32ff01b808030421060101c0300807031e0601329702a80402019720060233ae29018803057131e601832718050301b1102f030435ad7e12070920060f080301af12300e04030e724f29070509070301c027020501c126020533df01dd0206348301b90206348f01ad020601a7080623040501af300206348f01b011070811060401c001060f03020430050501c1010633c6404510052f060531d0172945040e042e0805348701b52c030534a83501aa110405180703020c0806042e34fd061e5a180e051e07070b0301e70a080605050201c030020501c31c110f040401c038020501f0080703021c0601338e610f070918190f190901318a0180370c14210602318a7b083d2018060235ab021c29371807060b1401040e0d04192603020c050502eb33b5373f0a050632db01913f030707070504180a01318a01800d3339050234880180570a180502348801804f200901170701328a183f0a07110603318a018060011701021508012ee91d02b2776226060234a6019d1a3a0e050334a6019d1a3a070710070232f004aa0d070907060235f6562a2a18050302b301c02018040431a702b301cf20090106110801338d03944f1e120e13070201b22c03010e050e070201c0201807040301d72404030e050101c11e1907140d06012f339177330214300f0a1f1f120e150e02318a01804020180503329302ad48086007090c08022ed802b2018038280504318a01804020190503318a0180570a180b06020381318a2d0b1f0a1f27100908300104070f0231b841401046050401b7180828050c080700,580) else (0x34ef71370301048220020238010320085810082006011e1ab802031e1ab7020340010308021e030102021c030101cb2fa1018801b60832010701970902103002022020020204a2010320100202380103180810030140010308020e030136cc4d1f0203040d0701420103083802022020020204a201032018020230010310100202018d333f03033001031008080301400103200103211ab20204231ab11e0206050120100e01077d0602400103200402020202040301201f020231e8470204300103610104100f0109040061480c0305073507420f0f410c0101e0100807040301bd01d60107120906033e0901767a19030533fe0712030501e010020501e10f0807040301e010090605050201e0100f030401e018020501f0080703023c060132d32603486739060102e931c3113f78050201892d35a10f0415060533ef0f020734b96a0e010712060536d70f0a0f080719280801348701bf02080720060201e1170106051b060201af1435030302a301c0012f0807060202339f38018a2e0b0421080900,389))))) else (if page<15 then (if page<12 then (if page<11 then (0x1c020020501cf1c02181c050401eb021804140403070301e11b020532d07477110102060302fb5e020702ae01aa1c0218021a0201090a0201c0201f030401fc0303060402048731e304253741080408090135cb0c080a0e0513070233ad323707170b154e040106080c0202ae01817e03043a03d4020802b101dd021a0201090305090101c020100f040301e00709070803020c080034e1010133b0010132bd010133dc0102038b018702010180010160010140010130010124010136b84423030122010110010101fc03040e040101e01e01090b050101fc030909040101c020100f060501040101020b020001cb30f7010b091102013c1f0437370d01032119040f24060103af010503aa010503a7010503a20105039f0105039b0105300c0222203006040385012120040c0222080136ef1008071108071f0801594016290702081001150a0101c0330507040201e233cd11018a0719060435af7229091724040f08012e2ed802b2770940172d080202cf019807051c1c041807050a0b0101f008070302130602379903041701020c070236fb1b0a17030408070a0900018001011010020218010308084003012001035919fa02045b19f91e023e050120043c090400,453) else (0x180010320023e030120083803012f8502b3018040202b060133b1040c04080601290f0a5a0b024001021001020420020102a432a3020208180201318a6120105e0913070110300202201010030132880a02065d0c06070240010320010304020e03014008080301043c020220200202201c020230010310100202300103100c04030101c020100c030501400103019d3382152904032001031002020d0400018060100c03033e07012d32cf0180610f18060233d1611b0c0402027e6010020d0603018060100c03050302b301dd031d040401fe01eb060c020906022d32cf7b08382522070332d16b10086d120603018060100f04040180601c030502b301f0020601807002065101801f030601e0100c03030638070134b00f15036410080102040517210d0130e3039d2b070a020a0702038c0c41030436eb010603ad010603a8010603a5010603a00106039d01060398300c030918060133af02a0071504403b0908030904140d0101c0201c03030e0601048931e1045c41050331b47e02611b0c06025b651b101405032d358d5b045c0505019f1c41030401c13b020401c11a210309080c0700,425)) else (if page<13 then (0x10043c0301018001032001031001030208020204043803014001021001020220020108180201103002022020020208180202201010030140010320010302040c0301200802020404080301202002022d31fd019f411e0109670803201e02021010020230010332ac01c03f0a07110603100103020e020f040030ff01f00f0504384c0614090233a16a060e060502018060100e01053c070130b71b01fd542c5d0310180902018060100e0109060202b770040a01030607020180600d120404018060100f04040180601e0305018070020601e0100e01050438070136e60a290f061b060136e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a19071712080160673701111027070460673701111f18070435ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a1701060b070101c0201e010905022f864503c7041a010306080201c03e020501e01e01050408060101c00f14100c050230b801c020100906030e080001800101700103101002027c01031c01030c04400d0400,402) else (if page<14 then (0x4001032008020235e6030704030a0603020602020401030201914d030a12020408090136cc4d031c0207050701018d33201807050311080031e601022f31b702018004012f851a02c739081f7a070131ad3708017905012ed2181b516a018f202011280a022f8501bb01af141d100603318a1c03110c03090418780a012eea1b01bb0196193128017709012eea0198340a01960c0d110303100a2927140f0201e0100f03023c060101e01f020501f00f03020438060134c4500a26262a060104872f8603a9096127060101c0300f03021c060130e901d501b7070929060908190a01019e2f85038a100189050230a3038a10206905023381107613040201c0300f030301c0350204020a02290a090602338110018303042eef038a10086f0c060401c03f020501f00f030204180601328f200183030234ae03100f040230a20390030710041559060a0e0b0131e1010431c320200185040231f9200183030301c0201f03020c06011731c2202066200b07012eef02ea40090180050202a52dfe03a2200403318020170971050230a302f32f090c0e6e070201c0201f0306050220200185030331b11041030531b1210f051c156f070301c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010160200202700103101002027e01031e01030e024003010180010320043c0f0400,509) else (0x32c51b02ce7c10201007025b32e901806001021c090f08300b0132ae552b1828442b070133c401032e338006127705023392023b400402202002023392026b0303339867020333b54a02033010020233b2126e030332914f02047032d63737040334ab0104019d3390070920050101f00f05051e1906024330b70180403f0a071f080140010310021e03011b01db767a0f05043b080240010310041c03012f8502b36120105e060230861b02d8018230180602028a60601f261206023392027b0303400103100103019d3397020408783e0908050233d701e52d07070502020602020404020233f8482a0186040433f801ee030704031807014337400917050136f018110e010915070132ef010331d9023b400402103002022f85048a020330b801c03f0355050320200202200103101010030130b61801a83f0a0806090f090132e002cd02027a0718093909020180403f0a071106020180403f121005024001032002020222022a0d092641010e090103db2f8502af5b045c44070201c00f3003061b06020180403f090b100602348f69671d07050240010320040c030101d110061830050201e00718032d050232ac0180403f0502210702018d33170a1e05022f8504aa0808110500,459)))) else (if page<18 then (if page<16 then (0x399010603950106039018040311050236e313090308093007013585064d2d3c0424070136e4010534d437020432fc7d0334040407061b1c0414060203953802020212060201872d34e248030203300f090336e3010603a5010603a00106039c01060399010603950106039038020507050307121c04060e090236960a3e050c270a0e0803070801101d0a09070302eb308503f30c2711070510090132ac245c5f081a070107100a024c3303020202020608040c3303020406020c040c0a012ed802b201803f102a0602318a018708022f21180b0801038c0441060e07060236fc1d03030533a40287018c1c021602010912030b0201bb061f1c040433af01fc020a14247e031b0102090c0136e339031409070601601f0302041724070301c01b21030401c0201c0303060601018d2a183004022d31c2018d6001980708074a090301e32d34c70711480603019f222017070502402817050518060301c02117010605060101be1d021c010207070201c0201807030214070034843b040201ca05010180010104892fd901c91f07020305070f1a19274f0e011b02d1018903031b03d109200402101040030120010310023e03012001031004020202023c03015b01f730f00180600102250f09021b03d12903032001031008020202060202040438030132f91b3708213037070101ff060a2004023186055328181730110800,512) else (if page<17 then (0x18010302060217040036e1010603a20106039f0106039a01060397010603920106038f1806011130060136a136072101190707020180350b350406060236f00906011c030121080135901b7e070708120705019907120f1a0706034001883601051c1e060418600b05018040380601051c070132f11b03d21230070713080132b6018078030312060201804137030401a907030e2a0706030180403806040401c03b0301110502018040380704040180403e0305018078020601c0380601050c10070136f0290601050207050e090101a320020532e102c901881e040501c1021d1e040361241d02011b060336fc010801be0108241d0201091201090801038e2316020109120102070a0101c0201e010504060134c612640a230e10070260019807120f38060332d42501b22107050201c02018030403018e301d1f0204031608000180010131b81a1603071007080a720a016001010801020440020128010124010135ad7e0711312206011e010110010103e01637090401380802010402060301308601e01c157205023c0102380802020404020140020215040001872d0187019e2d5b2fce01af490722730c0136e3010603a4010603a10106039c1804031130140700,453) else (0x2eac03ad0204018005012ed702f4407f04012f8501b301c01709220579080133a5200e127105012ed701b3019f22371806022f8501b301c01709220e700801308a01c020180316060231b0180202021c18030c0a6f0b0101b501b52eef02f210694807012eef03b33d43040101e0180703023c060101e0180711040201e01f020501f80703020c3006012ffa1001c0171803100f460902308a7c4420180a0f2b1b09022eea01ce7c442030012c1a290a0130a303a3170861050203903807030e1006013288010431db047c0302308601052fdb01fc156f040201c0201f0302040601329f035d2004025b028f31e1102e050531d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f0010201b201cf29071111600701200102080102024002011030020104a82802012d32cf01f8071110202108014331d9066104024040020278010338082003010180010340010308041c030104c0010201c03807019004020180010340010308100202040c1003012f8501eb01e01f0908032d08022e2ed7028b01c03f090810090901200103081808030130a102d82a281009600c05090140010320010302040403012d31aa02d423180601500803201e02023808020201c03e01050c01870603380602170400,471))) else (if page<19 then (0x20010308043c03010233cf019e0105050233cf060e0401860103023b090101f8010612040301f807030f1e0502359901032d34ee02032001030801035b34ef02045b34ed020434c2060180030403931801100402020e0202040c30030134b80a087804030a0851271f28060132f9033047201b25070132ac01b0103f03020221080133ae06126f040203b2524103024001020820020133ae21060c026418070434b3770e19194107110e230a0201ff050d1e120502021e020134a21709200180101807013298710b052057060201c31c20030e1706015001a807120f0f20070201872d31bc03a64838180702101002010830481f07120f070133ac019f020232ef01032f8503ea400302083802022f85048a02032eef03bb4f0303202002022018080301348859104e21200602318a018d330f080a17070202be2e32cb437a160707016001980703152a180702018040350a05130602081801c0030340010320020603010a08781f2305060140010320040202358f022e200a1703070201c021180204050101bd120e0a1701050119090030a201a21001c0012e01910701338801b71811180301850701328a010231e101022d31df02022eef02f04303022eef0390230180180500,456) else (if page<20 then (0x600103201e02023285432d020f05023c01031c0402027c01033c01031c020203012d01ca31dc610403018040201e0402018931bc206f1005024331dc020431df407d03030180403c0303018060020401c0201c02011b060004b1010101c0201c03040201c0201e030301c03c02010181050136dd0106039e0106039b010603920106038f0106038b1c02011130060136dd0106039f0106039a01060396010603920106038f0106038b3c02052f35830672031c061d020109180c012cd6067a06040101bd0a020601c007160a170105070102831e1e031b03031a0800018001012f2f2d33e10264070807510a012d32cf01f80711014e070101fb0411074805012e2d33e701870402028e2f32f5306f05025a3385014050050230f501ff061337232d070234f901032d34ce020334817a2003022d34e602032f33f1027304032d32ab01f803544806031808020235b2050199030332d451020434c6126e03035d33e7671f0403038c0718030335bf01045b34e807030334b113370346060140080120010308023e030101ff030e133c190600,402) else (0x31a24206081006060870090101e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060101f731b70180240401319c1b0180061e050131b60401830303039d0106039801060394010603900106038d010603883c03030e10060131b7186806120c06011a0109090c0506012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080231f920087b040231d9401003033299080873040230a3039f1b0271050231d03f0505071a060a6809022eac03e0020302f0704d03023e02b13c021f023e030914021c0c0003af01020102040e101b250702202002023c01031c0402023e01031e010302020180030120010201fe010908130502040102024002010180601f06030835070110300201338f6007050c0c0402060c290b0101f731b724015b25060101fc0309191f21060140010201fe0102071823060201fc03091821050240010331f81a2503050a2c200802042002010818020131df403a20200606014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02040301018040201c030501403e02022020021b0400,429)))))) else (if page<31 then (if page<26 then (if page<23 then (if page<22 then (0x19d3191018040480810011f090032b20102328701021732850180030130b201c01d0a170604780801338201be054a73050130b201bd0624210870070130b201bd0624170613070230b201c3242604032f861902b1490710040b080330b201c31d28050a06022f8601a101f20710040b09080330c001cf111f0504016908012f02bb432eac02eb018006022f02bb2eef02eb255b42070101e01e01050438060101e01f020501fe0105040830060101c03e01050418060101c03e01050c050201c03f020501fe0105040810060134ae010433a5018903100f1e06000180010102bb01f830f603040e0f02053604021b610e012d33ad01fc0c0344060433af01fc0c0f384c06031c0440030103f0010220010304023e030134af01ff12160402200103040838030120010304100202020e020208083003014001020420020136d703221d031e0601018633ac28083820011a08012f85028b01c7182009060301c01f200306081307011010020101cf102003060f060202a13e3a7a0e0c0601202004030134885828086c0403070104ac010201c03f1468040233c20180550b1f09083108026003031903061a031c0902038d02420418050236d7251d0e040301c03f0306081106024001032002021d04003286010231dd01022d31db0180030130861001a12f1c060604740901308601e01c06010d701c0800,504) else (0x35af3c403f0404018040033c0905032d34e93f08380180060535b03b450a30050535af010734b07d0207359815019b20030606030180403f05040401807f020601c03f0302040503028a6060450308060232ac0180403f0a050335aa08380180040501c10e300505050301c03f0604040332e15201ff050c313942040107100c010180403f0504090f0701019d319101804044040c0c080130851c02d85b5718060232d4018018071110200f080201c10e3005050e060235ad7c07122603070707090a0132ac0180403f0908090708011801b70a062003150306200a00018001013281080872040132c51c02cc01934c05015b33c5086d040333dd2219100f09012608031e0240030120010302043c0301200103020838030120010302100202040c0202080830030135ad01930a20220501318a02880206010f5507033e022003012d31ab727e0f090731012f01090f290e0234e8437e0a080d060332e102c901880e0a231f070132ee07010831680f08051d0a0135f7661f1a0605020204020235b2024037031c23031c0901011a020b1a1b060101ff0608221805024001030208020234e8437e0f040635ab027c040b0a0623080335ad01840c171907060201ff021606260418070101091b1d02010913080132ee10317f050c060201c31c200a0711060140010302100202080810030120200203010180601f09090629011f0900,515)) else (if page<24 then (0x2e2ed802df0b0a023b3808032eef03b337030332880c2f03033280180817080a26070320202003010180010340021e0301018001034004020202021c03010180010340081803010180010340100202020e0202040c0202080810030130b858681709270a2620110f210c0001f831c010010608061103030b37720d0102860180600f10063b070101b5328d01800f401107203909015b32e75f210f520225080232e8750b3010030c0a071f03060c025f30700504030180601f030204380701018732f304180a08027c08020180601f03020c060201eb01e01f060b050203db30b201a01e221e060c0e1f090b030180601f030605030180601f05040401807f020601e01f0302040806020180601f0505073007010180601f060b01022d08012d32e90180601f030e07032d01f92fd6026a740c061633111f0c05070f020180601f0a080606020180601f0c08042907010180400b34031e060135ec10102638051c070131b2018d020826061d03080235f760031c060b12070401b55b33e7600324100b02011b0b0132ac01c708300302021a080132e102cc027c0a0213061d090335f7630c1009031403060902713191552b400f060432ac018047083505030180403f030204180701018040013e0505060202bf338b21101109050917350a0433b301ff2121361030050401170b011c01806309031005041c09031c0180630c100903190b090235f7630c10061d02010a110a0130e701a52024291320401f09080f110d020180403f030401c7041c18030e06020180470830050c060235aa01072d34e93f081801a0060430a1028b01c003052ed7028b655b3f090810200900,608) else (if page<25 then (0x4400201202002011801011401010e010132936e0c090401400102380102040802013c0102380802020404020140020225040037040c04080703020c640a0136de0d07030403941503180425060101892d32d901f0080741010a0c0b220c0235ba044045040434e04d0190030536e3010603a4010603a00106039d0106039901060395010603900804032120060136d703110403101918080101b532c601801805190e2a03130a0136fe041904060e0601028f2d328b01e0100f030617350c03090d01338d03ca0711132c060202cd3e0503300a0e070234a908067211050501b70a020501c0013003045601a801180920070707050a0101c030080703022407000180010101f83197053d027b06016a010131e40718050c2d4007010180010320023e0301018001032001032f8501cd01ff140a04060202023c030101800103200802020206020204043803010180010320100202020e0202040c020208083003014331d9025b040232b206020332860104329c020457040232b20e0203328a084f0302404002022f8503ea2020210500,401) else (0x339701046f32aa20590605014531fa02042f31e030100185050232d201042f32a5047c04022f3290102065050230d601f0080406021c5c08023291186814040232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f0302042807000180010103f05002013c1a9802023c1a970202100102080102024002012020020140400202780103380810030104b401020180010340010308040c0301041ad00202041acf0202400102100102300802020208020143329235018d04023b1a9602043d1a95043c040201ff050d0f2f050230100202300e02023808020238010308060202019d329b7c0e0302270700432ce70180030136e1050a180623060136e1010603a20106039e0106039b010603970106038f080601212006010180403803055b339301c11b011b0601050c0a012f048530a03835542f070401c0032d0807032607000180010150010135af7c154604010840250300,362)))) else (if page<28 then (if page<27 then (0x30080803010230e001ef083018380671130520110d0201852f34bd022d370742080336d70106038d01065001a8071230050336a03707142e05035001af1206200a070708014330e570503807051b1424120b0201af14240a0805024001031002060301400103100404290400018731fa100189040133c4010232d40102019d01032d32a90202329301023383010331e643020201b430a302f5022c05027132a3020430a3039d020433b40c02040180050133bb010332cf40020332ff1020030231ac01c03f03021c0f690801339001c00f210f0366070133c61d020232a020020330c101f007080663060132ee070404063b1e0862090131c401c335030431ab01cf2911040532ec030c0c092004080a1e600b0131c401b70c240a30060231c401f1070c1c050330d002c42107170504339421070c04071107033288380401050203190c015f0b0132ff1046030233c60103339801030390133d03021d2043030102d3329010043d050302d33290102021093f070101f0080703040602060103023c07015a33a026182f1029070101f0080721040201f00f020501f80703021c20060132ec3f05050710010302134c130c0133ab070977040231fa10100265050233c6160c4c12050133b80e6e040e050132cf3010018304022e6f30a901c01f083a07032e319601c01f19295906280900,497) else (0x1b63383224f0f050333fe070140040110010308023e03010233d70a027a050431d0172945040e01033d090110010308043c030101b432bb0718040301b432c20810040332ee1007295709060333ef070f020705035b32d101f8071206073108012e237003022d5b34a2160a6821070234af0206066407070206120a0234b96a070708040e2f080135e301032d35b8020302be32f4020431d9018f020334a8080187030334e501045b34b80182030310010308010301e334dd02043485010433d701800601200502021e0202041c020236d30c20030101e334d7060103021c1f08012d33a901f807051c1718080130cb01f00f050418161108014001020810020133cb0408066406101820090234b86b07051c17090f080133a538065404022d33a901f80721050301f807120f21050201f80106210f12060234a5146a07070c25070334a5146a0721050434b96a07070812170a0802020e020101803d1229070509070133b55a020233cd01037131e67a4004020838020233fd010332d501aa020333eb4002033010020233ae30500f040234a7112a0180040434a7112a2957060a070233fb010432ca37020302fa21300303019d3390020433de4f070908290600,450)) else (if page<29 then (0x100103040838030101f0030c03061823070110010304200202081820030101891ac60202018b1ac50202400102300102041002010e010132c9018002022f976e01b60a460a660a0909012c1ad802052c1ad70e023e05023c0102301002022c1ad802052c1ad73e020e05020c0402015b01b531c43801800a2e080a0224030f3e0e0201f0030c031f0619030801022d02002fb30390018f030133ab040f0182040132d001022d32a5020245328f01800301030c0c0920020a0222025e0b0101f00c030938050101f00c0321040201f00f020401fc030918200501019d3290040183040232857502050e050134ab0104019d3390020432fa02080b040132857c040a04013592051a40050501349001020187338d02027131e601bd03027131e030100183050201cb2ed803ad700402338f0818630402318001c03f0505170f5112090234b20103019d339702033381010333e351020332910180060c040271329b02043285018008022c0500018001015b34b377030334e57202032f34bd026b10050234dd018202032f34bd027304030808020233a75e020333d706710f0140290700,418) else (if page<30 then (0x35ad7e0f0918011f070101f00f090315031d070101f00f06221905011b01db762b4f0f030621090231ff01f00f0702180306170901019e31cf1623087f060201811e213f040201ff030607110f060201ff060a030401ff050407180811070102bd2f32fe050408010906121d0504181010100132f10e061c4e220e12080201b432f10e061c4e1f030f090333856a010e130e01110e09012f86028a019f08191f29070230e201a404183f0504018041023c0404048931e1045c20030607021c028a01c12e1305040180403f03020408070132e15201ff212136103a08022d33ab0801f10608210f0a090201b50c1e250507300700018001010e024003013c0101100103020838030110010302200202081820030101f00c03211d05013001023e021003010c010101fe0126020818060240010302080803013e0102301002020e022f03003390010232d301024332d102024332cf0180030132bf0e28200a18060232d83107070907050d59090101f00e010938050101f00e0121040201f00f020401fe01091820050134ab040f0301338a010432c901044532c7087804023397022051040201c03e010504082e070033d40101018001012e33d301840602066a030308450b0131ba021e7404020c044003013e010132c214382d0400,476) else (0x36d822021d0201090701452d99067a060501595b33c64048090f081d010405320d000180010133be02047704012fa002ba3505050e096f080131de01f00708061a40070110023e03011004020202023c03011008020202060202040438030102d231da0c290505174827090110200202021e0202041c0202081820030101ea01807f0603081f07012fa002ba0c29030205170e510a02404002027131e67a03033392023b030333983702032f8a02c930080c33060301ca2fce01fb070d2806031030020231f201d429020c0c24070234ac0c2905051748070335aa1030030534a2172948211710070101800103400103018701e332bb0e161a020e080134b96b06030507012b0d0901018001034004020202020c03011001ec030a033406022f33a70196026502030902330a0201b532ee020406020c64080631050b0d01012e2d2d34a02020501917060a0c0135b208061032301e20080201f831ce184f040333fb0104019d32e0020433c63730070905010180010340080803012fa002f40517090c54070234a217092048380a063109002d2e31d902d10e340e2851090101f00f030204380601338509104011070f112909015b33b301866a0708060433b301866a0906031e070201f00f03021c05020192020b0109050301f00f020501f106080306050301e332d76f043c55060401f00f05030401ff03020418050235af7c0f09031520300800,521))))) else (if page<36 then (if page<33 then (if page<32 then (0x1b430bd02ca3b030271070101c0380601050c70070132f91b1e0a071063070101c0380601051c060231b601c3390212050301c0380711040301c03e020601f80601050c050302bb0e31030601c80f2c0707070310080231b601f51209040431b601f5150305318a01f8100206010f60080131b601c03828015f060101b12a070e03100603101a070707030d070408102b071105060198083b070e030607030e520b0101c0380601052b060201c03b03011c14060201a33f070710050302b803152a040501cb38071704041e21070704053f070304090712070201b7182906012106037a01c0043b0a080f0f080201c038072808050201c038072e0205022e213e0801b6030702151906040401090107080805090151170171329b4b35040101f8060121040201f807020401fe011110200501010d1806130505070a1004520c02070f02270302050707220a030a3503020505121908030a350307170b0e470a0901712fb203957c040201b430a302f520601c04360800018001014201014001010a010101a50102400102040802010601014040020201c1370721210502780103380802020404020103df010303da010303d6010303d3010303cf010303cb040333040003ad041d03040236d703041e040536d70108038c030919040536da1e041d020109320800,488) else (0x2d33a901ff03052f33ab018d720819060334a20f31480f12060334a217294804052d33a901f80711050433d801857a080905042f33ab01f8030734b96a070f0405019907070804052f33ab01ff08070210070334a5146a07130e060301e332cf018078180e0217080234ad01807e1514050335ad01930a0a1605023485018006731e0c14070234b96a070f120f060301ff081a0e080a06010708060310210770080202bc32f6080603310710201f1908090d017132f24c0302400103083802023e0208030134e8437e06040501fe0105090a29060201fe010e0a09050335ab02116b040b0d0620090235aa2020500a0c1d070201fe0111170811060235ab02116b0f040f110f070a0135aa103048040536d802041e1d0205070101ff020c0a2c050204010235901b027c0e050534b96b020b0135060301b55b34c80216062507032e35ab027c040635aa404107040536d701061e1f05035934d202116b0708161a030201040d01067e7b06110703041c04030b01400102080102780602030133ad02820b062a0a370711300a0201b533a9771030050434a20f01072969060334a2100729571220070233ab018d6b07210f11070201805f100c030137070004b1010133b601023388010232cb01024332c902024332c70202019d329b0202338301037131e6350302019d329704018004017132c30408780501338a010433b404080276360600,518)) else (if page<34 then (0x8047c030102a3140d21070772070140010308100202040c700301029c07050c310707056d090140010308010302200202041c02021010600301348d402056040233a538020332fc5110030332fc5a070654050102a620202108060150080132f102040d234806022e2d34a220204149070101b633c906067b050201b72d33e810560503060240030134b306090840191633080132f102047818050235ad027c071131060108010302103003012d34b96b060807042f080135aa01062d34b1771030050435aa202048040335ad01062d34b17a027c050433af01847802040e303c07090301f902042104022d35a402052f34bd0265060819070234ab086521040334b3066a030533a73d0b070f12060201f801061110050201f80711010f05025b32cf01f807110e02210801080103022002021010020201f80711030401ff050c070a050201f8030421040301f807111001200601368036110b1f050131d94c018601800d0d7d0c1e090134b201802202490b0c1c0803039803041f0404039807051a02041d07015b32cf01f80708171107022d33a901f803052f33a9019202640721070301ff050d0f040334b86b0718090f12070135ad01850e2a0402018d1210301907112708022e121058111f06022d33a50601f90608131d080234a20f0e234821170a370900,489) else (if page<35 then (0x2d338501800301019d329002080b1161070101d001fc020141050101807c03030301807e020401fc020121040201807f06081320060135af027a0212060a0219070a0133832b0180030233ac01043381067a030232fb4071060401019d329b096c02053a07000180010171329b0e2f4005013c010135aa08385632050108100202020e30030108200202021e2003015a318c224048050240400202380802010180020603010439020035af7c07030e050201f80703020c30060132fe20044d07142d07015b32d101f807050c070722090130d002b118394f21060201f80703021c050201f807061b040230fd02b11809060188060330fd02b1180f72070f07032f35a30703050706035b30fd02b11801910612070201f80705030401ff03020c040301ff060b030333ab018e6a070a07060302b11801880f0210060201f807050d040332fa01f807080a050301d201ff050c010f060234b96a070807040e070201ff030e030d05022f8602e07208100906025b32cf7a027c07110e080334c90711010d0220070101f807050c111f060101f807030e131d060101990707080120060234860188056b07051c070301f807140d0f11060134a20f0e03206917090801039a02060105080404080414080c01010605060709061a0609015a33e8610304050c0725090301b630871c0382480304110f1d0103380d0003af01023808020206020180030140047c370400,525) else (0x35ad7d080e040335ad01880b0d2005010601f8010612050406080a09061a060101fe0111150219060101fe01020f130c11070135af7d0c120818033e080031ae01c03e0101820501018001015a3291041040050104023e0301380101020e3003015b31d902c91771030c2d080132df02ce0183030e2b06011010200301404002023c040201018001034002023d04002f33ff0184067203030e080201fc0303060830060101fc0303090c2906015b30b655220937091f25090101fc0303011d050201fc03030618050201fc0309030401ff03060810050233a7018a08010564030506080e0b0201fc030c0c0920060101fc01020918011f070135af01910f0719050101fc0318041411060136d701020702191d023c090034830101432eac049003010180010132cf301076040132ff10086e040132ff102003022eef02ea40105605017132c650030131b001d9070907030c0a4c09017c0402027e010302024003013001012f02bb2eef02eb0180250601040103022020030101cd01fe01020c13070b11090101fe011110031a06070134e46a02140505013c01023e0204030101fe0102071820060201fe011110031d0307010201012f33ff018406720311111f090201b331ab72027c0f103131021c0b045b32c90201fd0207152308035b30fd02c9170971171b02013b0b00338901022d338701803a0400,505)))) else (if page<39 then (if page<37 then (0x31fb010231e60103318c2b0180030131b7057b030133ac067a030101c03f020601df200302040870070131fb146c0301030306082b0306070301c03f030204050301fd0f0729050202180802030306082b030717080201c03f030e040302a4070f1019070a0703030603052b05052d3001c00f0504270908042f30ff01c044040501c03f05030501ff030204040402a4161019070208070306051c170a071007020301050a0e1b07070401fd16290502110960080133cb080202030306082b031e07080202a4161019070a150259090130f301f9261907050501991629050202180f080230fe01c03f1c080c51070132ec30140c0718034e08015d01c0112e090810164a090131ad01d00a0e030618070232ec490e1011050231d20201be02201f070a48090130a202d308030619030b0a470a0101ff030204083006013291552b030101ff03020418050201ff03020c040301ff0306030401ff0504081020060134e4056502144006000180010132e15201f807141c1278080102043c030103f001020404380301040c0202080830030133ad01fe061329430603041c020208180202101020030130a103a20266040240400202023e023f0400592dd90180030101fe0105040830060101fe01090b2d050101fe01050418050201fe01050c040301fe0109030401ff05040810050201fe01140d203e0600,504) else (if page<38 then (0x81802021010600301140d021518101207020e01cf22050405050401460a012d018834a50477050233d410644004015b34b60864023e060135b2185f04040202023c030133af02910a441c08060202060202040438030131d2403302330501019e5b318b22370918070234a50477100402020e0202040c0202080802025b2d33e0450183030507022d33ab02062d33a901ff03020330070135af7c070e040235af01052ff602cf7c0c092a060101ff03050c2405016a200202021e0202041c020208180202101020030135af7c0d17040201fc0309081005020389030b0602040a070201fc0311030401ff040d07091b060101ff0c0c0a040201ff110704061a0601019c2ee902fd0920204818080134a70c066a0721060201b533a97c018304045c32fc0185730705042d33a901f9030533d801857406040435ab027e05040401fb0411030301f807050c04032f33ab01f8070a071007020199070f02020e060234a7126a07070e0c0702018d7206120917060101ff05030911050234ad01800184010b100716080103880c11030d13060135af018912140c050133d8510193030401ff140418040233846e041f11050201f708061b0708060133ef070f02101106410800048a0101338301022d338102022f32ff0202019d32910180400400,480) else (0x10100202100802027e0208030101800103200103100404030110100202100e020231cf01e35d3d040318010308080202180103080103020602470400018060100e010504460800018001012d31f102bc0324293b24080134b9063107440502100102080102042002010b040c04110501200102080102041002016020020270010310100202100802027c01031c01030c0408030101800206030110100202100c020218010308080202180103080103040404030101d127020301e0100804030501200103100103080202450400070708120f1907051d430a01018060100c030306070101d70a0f09040301d7091001080605070101e01008070302440700038a01800201019e31cf1623087f060140027e03014004020202027c030140080202020678030140100202020e0202040c0202080870030140200202021e0202041c60410400,324))) else (if page<40 then (0x8021e030110010308041c03011010020231d101fb0735095706031808020231cd02912a60040406022eea01ce7c73222c02070233d413018603035b34d002045b34ce1f03035b34e60204348e070110040102d32e901b02e05b28100f080101f80712060a050220010308020e03013680361c0d040120010308040c03011b02d10189030330891b5101f94050060331fa01e30d501d2006020818020231a301e10f186305031b03d119030310100202100103080808030120010310020603012001031004020202020449040033d2010233a701022f33a50180030133a106122a6f050101b533950140040201b5339301053b050233a1063c1e51050132f91b213f040232f91b322e0402338c08402130050101f0080703040602060103021c0701124026131805010b060140390612070101e0180703040612060103020c070131fe01e0030d500126100909013386204039060501018a308d02d0072a10050a0306013b0c0233fc054039040301e0100f03020448070001800101100102080102022002012001020801020210020160200202701008470400,410) else (if page<41 then (0x2001031002024d0400181b02d101ae040133fa010233d101022d33cf0180030101e10f070503047d070102c50f080403057c07012d31cf01e0100c06060301e0100c03030678070101e00b060b0309294f080131fc01e10a44040331fa0201de100216270c0802121b033004084507012d31cf4001a01c0606181c440a0101e0100c03033e060201e41b020502850808080403053c080231fa0201de10021606030201de10020d050401e0100c0309050301e0100f030501e01c020601f00c03030638060201e7090c03041c21070202af0c0a0c03091f1940090102c5080403053d060201e0100f09393f06010f0c031d100f05053b0901181b03d12e040101f00c03091805011802ec019a14040101e01c0303060806012d33ba100183040233fa010433cd027e024c050001800101181b02d1018d22050120010120010204010202100201602004030101f00c03030160200202700103101002020c0202030101f00e020201fc02014b0400018001012d35a8020334e501045b34b8720303432f1003022d35b0020334e57a02032f34bd027304030808020201e333d7060180040333f60f0203038c07080120050133c8160a08711f060110021e490400,447) else (0x10100202700103100103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e0105047807010b0d06010701093048090101e0100e01053c060231a902af100414050331f801e0100e0a050301e0100e0109050301ed060b010207060301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22400a0101cf0e10110144060202bf080601073d3d070101f00e01054102060233bc061103080e01050416100f0901390a011a043c2122050101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e0301200103100103040878030101cb04111c03094707012001031001030440020208384003012e52020201ad4f032e04010c0420030110010304081803016001031010020233af01fc0f0c295b06031c041003015b34a70c76011d0f070120010304020e030120010304080803012d31cd01e010143c1d200802600103041c020210100202700103100103040c04030101806304180a08024d0800,386))))))) else (if page<63 then (if page<52 then (if page<47 then (if page<44 then (if page<43 then (0x329401e01f0908032d013f0a0a0235c601035b34ef02035b34ed020302e015027a040303a6010403a30104039e0104039b0104039701040393010418040242201806035d33e701800604025407000180010130b71b02d12e5b050230b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a30467030233f83e2f0302602002025b31dd01e0100f0a16070310101003010180010320020e0301181b03d11d0402018001032004020202020c030101800103200802020206020204040851040001f00f03020418060130f0018048180718030e08010180601f0302040850080003af0102101002021e01030e020180030120010310047c0301200103100103020878030120010310010302404003010e022003011001030208180301600103101002021e0210030120010302040c03012001030208080301600103021e024f0400,336) else (0x2e2360030201f807030e1005012f2ec1047c040232f3710b071d045807000180010106022003011c01d201f906051d06011c0101080103021010030101f8071101060a06011801021e020803010401011e0102180802020602570300349c01022d33f302022d33f10180030135cd69020235c838020335e818361c040101e333cf01800e14050101f806011110050132f37c150a0b05015b34cc1c040756060001800101080102042002011e01011010020135aa0838560a0c06011801021c04080301060101018219d60209018219d52002085806021e09021c010233c801890d120402180802020404020102550200349e01022d33f502022d33f3018003012d33e8086124050104030b0103120601039c0105039801050394010503910105038d010503880403111005015b34c81e020b0501359c01022d34f102023499018502022f33ce180801830502349e01045b33f302042f33f1027e04022f319702b10d0102070702070f43300d0201e134e40f02540500,374)) else (if page<45 then (0x808100301602002022d01f9308601e01c0c06052d31ff01e01c0309031408032d01f931e105230305090b0903041c0403011c03eb0202018001032002025d040032e102c9087f0618060135af7c06030301fc03030e10050135af7c150f5c05002d34ee02012f8503f00201018001012eef039060030130a302da40084e05012f33ce20403e05017c04020202022003011801011c01021e020403011e01021c04020202025b0300022d5a34c704022d349d02022d349b02022d349901800301210d0b186e050101d001fc020401807c02012105012f35831e621e050102e0150261190501022d358918740c06012d43328f0629110709070f0307070f090710012f349502042f3493067a065a06000180010108021e03010804020202021c030108100202020e0202040c10030101b52eef0383303705026020020234817a020308180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f04025b34ce020433f61807015905002d2ec5018003012f8602b2771039050133832e23571905012d5b34a22068040b12580900,409) else (if page<46 then (0x5b33e902025b33e70202338f010234af01035d33d413018004012905110179050101e01f030204087007015b33ef02045b33ed011069050101e01f03020438060201e01f020603010d0b03020c070301e01f0306040401e01f05030501ff030204083006020705050806052407021404060b0708214008015b31e901e01f09040430013f0a0102ad0c130903080c243d090101e01f06030835060246019a1f07020902131a050a0201e01f03060833023b08015b33ed01403905011503020401070a260a360a0102a80e11090404300905320a0101e01f0903082d0f31080101ff03063803020a02022d0a015b31e920281001971009201803040e2b0e010703090804291807020505073106112807015b33ca2304120c180712090201a001901f090f19100f08035001901f090f1913020a0a270b0134c20103135a26030130fc02d30e0a6818060134c201035d33e76d030234f00667030234c45a1313040132eb0e3249040301ff0302040810060134c45a1b0b040135a90f0829490602060a090106045a1c040435c00a6e080402046008000180010102041c0301040418030102100202040c02020808100301602002022d01cb31f80f0b1e07030f090401cd30b201e01e0a050a080803021e025f040001fe01050408105e07000180010159328101a30455030c1420090104021e030104080202020618030104100202020e105d0400,518) else (0x3860d01020b0501339e427d06040135e601022d35bd02022d35bb020234dd018d02023384018502022f34bd02042f34bb027e04022f34b00840430502318b075e20040231d901801203023485010333df010433d409018003035b34bf7a030334b90140310e050303a6010403a20104039f0104039b0104039701040393010434b9780204080402720805035d34b10c740604026408000386010202ea0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c02020808700301023e0202043c02020838020210304003011c193401fd01020c063b1205380c016c01d00b08090304020734330b012a01b607090f05061f090f0a0202e022022a0d092607012d018834a5047720060102010301f92f8501eb482d0b172b150901021c0d0135ab027b08040202060202040418030134b82a0a36040330a402d11e1b050408101f100a02020e0202040c02020808100301048931e1043d0403028e33ac04402d150a070108650a17096106001c03ea020134c001022d349702022d34950180600400,404)))) else (if page<49 then (if page<48 then (0x180010108020e03010804020202020c030101e532fa2b5704022d35aa02032d35a802032f34bd026b040308080803011002060301100402020202040301038c070107016906006f2ee50202592ee3018068040035be010101b733d4018c03010180010106021003010c01015b33d90180030234a9080672080906010801020e020803010401010e01020808020206026703005935bb02012d01b634e1030101e333d4018d030134e601022d34bf02022d34bd02022d34bb018003015b34b20701206306010d6e08030234ab0e6f060f05012d32ab01ff101117500407090103ac31d90e720e05022f35aa020434b971040b046606000180010101e333dd01403113060133da01fc06021c20470702080102041002010e0101048931c5080854080c07012d31ab01f00f0a0631331009020801020c040803010601016f19e802077119e7086806020e07020c010208080202040402010265020034e8010234c101022d34bf02022d34bd018003012d34b640310a0e640700,376) else (0x338101fc0608064f21070332d902a401090b11033c1f090334fd0106050911033c021d0406720d000180010102020c030132ad181b02ff4b080602020602020404020235b07a0602087106002d34e102022d34df02025b010334b301025b34b1020201e333d7018003015b34b9014039050131d70e2a0a171a16070132eb0e1220490502052a0a39020408070101b732eb404906027007000180010102040c0301040408030101e32d33ba02402e0602020e026f04000180010104020e0301040802020206080301040c0403011002026d04003481010133d30101019d32e6020132d001012f34b0018803010180010133d010205e04017132a30241040132ff10083e040133e3010232c620020104b431f0020233dc0c1b0301100101080101040101026b02005935b702012d34e702022d34e502022d34e30180030134b10107018934af0801403106080801358a010434e101042f34df02042f34dd02042d358b02067a05025d34b701202039060234a908067204035d31f102be0801403108080234b108012057050334b10801710602066a0800,406)) else (if page<50 then (0x1c03c908030102020479040035b00102358701022d3585020234ab0102018934a90180030101b633cf067a040101e3319702b00a02030732080233b2010632ab01f80d1b040332a601fd0c0307122040080134a3030a03181c040c34090134a301021211051e1b01230a01338701f80d124821060132822901f80a1c02021e261a0a0134a30e08120f12070721100a0132b101980102120a200325090301e3328601e70121180712080234ff0d12291807050d0f090134a30312110614041e0c14060b0132a702912a4504022d35be020634b8010633de2a0a3902047807000180010132c401b11e01c0171810120e09020206027704000180010134fe023e030234fe10304c04012f358306750805010402060301040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135d9010135ad010134ff010134d6010101e301025b01022d34d4020133fc0101018001012f34b8780301018933e17303012e35a267030103dd2ed803914604010801010401010273020001e134d50201358d01022d358b02022d35890180030102983f0402142404081e09012f3583018003023585067a03022d34ba4031040232cd02b00e0a0707041e261a06720c00,459) else (if page<51 then (0x1c0300807040201c0380601210501038215020101c0201807040201c0201e030301c038020401e01806011105013f050507100109040c09011c110803062d34da1207070906041e190703060e010b080102f9080703020c08070202df100e0109060a070101c020100f040201c0201e030301e0100e0109050131be0102039f0103039b01030397010303930103038f0103038b0804030101c020100f040201c02018030301c030020401e0100807030501020d23080709020302110201860c00018001012d35ab066d0a0181060030810180020131d302040539040e280180090001807f020035ad01022d35ab01807e04000180010101ff413b027d050035af01022d35ad018003012d33ad01fc0c092f060233af01fc0d261140060133af01fc0d024431060133af01fc0d12251f210701338702a40d261f131f0701338f029c0d262d07030e0c090135d8010435ab027e027c05000384010202ec010202cf01020202018003010240400301018119d60205018319d504027c0406017c01030202027b040001fc020121600501181b02ff52040101fc020141040201fc03020401fe01212040050102ff330d103505011b6b01e01f05043813137a0a000180790200,452) else (0xc018f20310b05030c08030289083007080505070104010102b30806015e05023e0102221ab60203221ab50203202002021e0102300103101002020e01022d1ac602042f1ac5040c0402380103180103080802020602020101b7010901a70802040c040b07032d2f2d31ff01e010060501c1030b020807060301e0100801064106027501a8070708021007050106120f28050401910e0121160a06042d32fb01c0300405319601e704050807060301f107030421050201c0310e051c05020a3505040107070901170a022202af11010f3f06035b32af01b70723170707030703021a040803020c0e021e1a070502d7021e0218050501b5338310110f02080703060502110d0201e11707050c050201e019060533050330a201b101dc1d040401af121f03052f8501bb019f2404062f8501bb01c0031d05052eea1b516a018f1030110805018d0401a229040d100f0803141104080703090c080302ca4603071001030b0803308d02d70208319501cf0a201005050a01b60a20030d050a080316121703070710070809031001d010080a0706032e07090b020f05050f08071b08080806080c02319601f00807180207070211190e0703060111080312200601060b06035602eb0e0109100604029f1e170b180601020708060b0205170303010d040101870900359a010103ac318b65030101e0100807040201e0100e030301f00806014101860600,520))))) else (if page<57 then (if page<54 then (if page<53 then (0x2d01e332be071f022f07032fd81b4f01fd020903090c20130b0301c0013707040301f10a0418040202ac03300f09150602380197110718050502bc010838019f091004063801a807090f05053801ab0d0b04191007030f05230305190f20030433ab04060e0404190f02060d0b041907090f070201c31a0a18040301c0200709010e0602028809100f19130603019f1034100403019f241d0305043401ac0c04040719100904018d01a63003070907030c09022d02e303180404038907030e0901030b08020c0804030c0a1507030a01b60d040f0a10050a0902510291100f30050301af121f17040302d90820030508060a201110060402e120070907050302ca3f0502030710010609030185019f07180439060401d70a1a03040802a9092a190b04070302ca460307110303070331e80e0209060f021d0209031a1f050108050202e02902030517030403050a0b0138010201c03806010523060220200202180102300103101002020801023e01031e01030e0208030101c0200717011106020b029d07050c140e0a04060c02080e0e020e2306070b05021e190713040302b62611070c040308080201af181910040401c02007090f05030c2808030507080703200b020702b63707040507030503070a0101c9040b18090f03010609013801a81b04050330070301c020020501af18191004041c140c0309040f050501870a00,514) else (0x1c00f1107170118070101c020020501c007191e01051307015b319702bc0c0c02020f052b0a02019f180c1428050201f107030410050201f10707050b050201c80718013905030185019f071804360603019f243503036001980711102006041c0c110c180503019f30020501b718020501cf1811030501c00f1203041e01a201370717060302c9310e030402fa010602ee010633941702080406380707070404121e0307020509070301b718240507050201b7182903040609060b1e050401c227200117010607020a07070507040602041724030112060130010220200202100102380103180802023e01031e010306021003010711010f1a07060401b718290601051c070201b001c33c03044902b304022d0e060301b001c03f0509050301f9070f02101a070707130a02029e152c070e040f070218070804111f06031f0804111b05040804240804030f07010185019f07183a0504019f2237030407111335040407050a21040501b201bf1029040401c02018030401e10e090705050202a937040c0c0703020d090131c401b60a1f12070717080201ff0a0e0a07052b0703019801a618022f0907070b090101e010090604031b01830401ca22040807040401ec0405030338070202aa0e3a080403029e18290e011e060232c503020c102f180a01870900,488)) else (if page<55 then (0x1c31d100f040301c30429030c05030401ab02020829060602ec01070291040c040b050301d6070d130a150a070302f40403090403080306090101c020100f04031907100502050305080201c0201f030401c030020501e0100f03042c0b05030c05040c141c0309030302040901210612060e050201c0300f0603050101a701073011031c0702318e0d1a0a0e0a0e070201880a00018419d40201018419d3020110100202180103080802021e01032419d202052419d1041c04030e010306024003015501d6010709090f070301e0100807053d060102a40b071e12050202aa110601210f30070101cf10190601052b070102b6010702af050901211728070102bd1008071905032001c01807051406032d32fb01df03052d34ad08071e050501c31c110804030e110110040508020e02080712070709022601ca0f071008071b0509022d32f901b7390b0422070120010201e0100f051d05023010020238010308080202221ab60203221ab502033e01030e0103060220030102ba0503071e23060234a307070404060c0f12110a022d32f901df030508020e0208071907031f0a0101c0300807051d060102ba1509011127060201b001c33203040c12200a180502010c15270e0a060201c0350a050c071801870800,471) else (if page<56 then (0x1e70c08030401e010090204050301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e300701018101d0140d2f0502061b0f031d050231f002d6020807110f070202a501075001a8071110050407140d2804030291010f0807190603019d30a901c0290502080703018801b60802310504019f082112070721070101a708120807031f1f080108062a030401b7280818040301c0010507060b380404060b10030503110d280404061b0f190404040309040b031607042d34a10721210707031e090101c030080705050201c0300f030401f0080703021c0601182703020c07050418090101d9080106050913070132d801e00e0b06052b070201e1061206031d06035001af12062011071008021b6b1801ce120703021303260b03019801a60a0e020807111807110b01321404030a04100701050304030e0504029c0312131c041f070301a201b20e310e030d070301c0010507061b3804041807080429050434a3070708021021170804029c3f030e1007060301d72404030302e9600301030e060138060107070310010d090101c020180705050201c0201f030401e0180703020c06010198019f05020a0e112907070a0b0101e007090f040401b1040c040b03350702019101ac142803050f070231d527074d40018f21090f0702130c0a0e030283111e0f01090509080131b71317240301030402080a01019f2808210404019f1031030501c00106020b01091820100f030601880b00,561) else (0x2ac07300908050201e130be02e81108071f070107062a1907050301cd022e02080205031c090102b82b0c091b050101051923040c020c0105040c0c0102be1e1903040289180705140717070202c91f19070314060202c9300206080403210407090c0318090c080705120a0202bc1d3807040301e92018030407060202d9010701e9010701c52018030502fa0e0907050208070102b329070920050202d9081808100708070801070c02ab08010526040a0406180c0202ca0711101a011d010909032d02df041a01030608080202b329030d120207050304018a0b0010100202180103080840030108023e03012001031001030804020202023c030120200202380820030108021e03014001030804020202021c03011030020220100202380810030140020e03014004020202020c030108380202202002022001030818020230010310100202300103100808030102b30806011f2018070201c02010080705012002060301400103200402020202040301019710102026020189070002b201060401d10b100f050301cf14100c04030198070812040501e0100807033e01880700,419)))) else (if page<60 then (if page<58 then (0x2b8010602b5010602b0300c030918060101c007191c03050201ae0201e01505020111080101c0201c03040d3807030603030e080103121e2d040401c020020501c11f1c0309050201c0201f030401e01c03030608060101c020010f010e05070101c007190718050301c020100f040301e0070907080302018c080033e10101019d32c6020132b0010101fc02017004016001014001010105041802011d330801300101240101220101019f1e2a030301bd0327030334a307180a20180602019f1e301214050101bb05201f0402019f340205061d1e01021206011001010105041b2418060301be40020401e0071701060e060102bc23081601070d070101e01e01090b050101c0201f09090501019f10410303019f1031030401c020020401c7010501af1819100f050234c12a071001020c070201cf0828080706060104010102018b020002bb0729070927060113029d0e0107021807052d01f00f0901170313080313029d0e01071d040f0a260a0102b329040f04022101fd020903070e200e240a0102ba2902080b050202c7010502c2010502bf010502ba010502b7010502b3300c0222050101e130f6028f210807020f080202bb073009081f018a0700,449) else (if page<59 then (0x2b20e33030502c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060101c0201e010905022d02bf043a010306070201c0201f030401c03e020501e01e0105040806010183019f0d1e161e010904040a01141d0b05030c03018e0800101002021b02d1092004031c01030c0440030120010310023e030120010310010304080202020638030170018c030c060a312308014001021001020420020101c00b10081c05010818020110300202201002023c0410030101c020100f040101bb0c2406040240010320010302b13c060510050304020e0301400802020206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101a11f3c030201c0201c030201c030020301e010020301e7090c030401400103200103100202018d04007e01e0110b0309060201e0100c03030638070102c5010602c0010602bd300c030918018c0700,361) else (0x20020e0301400103200402021c0308042905031c030809081c030c080101d70907110f0a10050a090101e71803022b050201c00f300302041f070201fb04030d040232af0103400103200802020206020204010301ae0201db120f0104070202ed060a0303050201c020190602080601328302ec12020705060101b71811180705030701062219070314010191080001e0100f03023c060101e0100f0306050201e0100f05040301e01f020501f00f03020438060101c0300f03021c060101c0300f0306050201c0300f05040301c03f020501f00f03020418060102ea32f91b3711050101c0201f03020c060101c0201f09040201c03f020501e01f0302040806011c0103071101020408031c0407110303010306090102e0100c03030604019008001e01030e0240030120010310010302043c03012008380301400102100102022002010818020140010320010302040c030120080202040408030120200202201e020230010310100202300103100e02030101c020100e01018f060001e015020701053c070101b001e01e030501b001f0020601e0100e01050438018e0800,417))) else (if page<61 then (0x2d32fa01a907070a0e0220090202b007070a0707041e08020b02a50703040810070402b70302020a0e111126090102b007070a0e050502b007070a0707022001250a012e308d02c91f19050330bb02c91f1207071707010806031f08180603061b0719070314070102a20d130b0403029d01060e110635070202d10806121d1309010d0901232001de01051a06040216200c0c0101f90309020c0c0429100b0a0102b70718030402ab11070140050202be010602af180110300706010b02a60417060402040e300a020f02ab041404060b032d03040b010284010701c80e113a070502019208001b02cc020c20050210010301f00f03020310060202b8050a100840060120010310023e03012001031004020202023c030102ee050a1008053b07012001031008020202060202040438030101ff060a20300501050407200302042708012020020232fd0103018731fa0203301020030101f0030c091b1d1f070140010310021e030101f00f03060734060201f0030c091f1c060240010310041c030107140d0f081806024001031008020207110106181907070202060202040418030102b10d0208201917070131ef400202103002022f85038a020320200202200103101010030140020e01910400,464) else (if page<62 then (0x1c0201e010504060102b7031807112d06020711133507050202cb281703210503221a02010306120102040301960c0060010108010204400201103002012801012401011e01011001013801023c0408030140010304020603013c0102380802020404020102c841020302dd010402d9010402d4010402d1010402cd010402c83804030202c83306030305014001030802020301524201bd030e3111100101950a0002bc010602b9010602b4010602b1010602ad010602a81804031130060102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e10060101990f06030d120d1c08036a4402019a1f0504081103021a0c0301bb14200d0309060101c020020501cf111c030306060101c0201807030201940700019301002d31b7020102a407110701470601040b040c0444060102b11805060402029d01140d040105070202be010502bb010502b6010502b3010502af010502ab18040242050102b70718030402af110701103701920700,375) else (0x21e02010201f6020104180b150b1d0a01070503062211081708011010020101c01f1907030d060131ef40020208380202202002022018020233ab1010080401400103200206030131d902cd041820240602018b0201c03d0502040602110a02400103200404030101b90720190602060101bb061f1f03010199070001e0180703023c060101e0180711040201e01f020501f80703020c30060102b93807030e10060102ae37041408050201c0201f030204019807002001020801020240020110300201380820030140010308041c030140010308100202040c1003012020020233b50103200103081802023e02080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806010197060002ba010602b7010602b2010602af010602aa010602a718020507030e0a06011130080101050418060111082809014201b607031e1a0711080201c0380601050c0602080708012b07050903100a0102b30428070e03010f080102a7050901070801112008080b0101050c0d231e01050401960a00,403)))))) else (if page<74 then (if page<68 then (if page<65 then (if page<64 then (0x2af1c020930050101fe01091b040301fe01180c1d230601400102040102022002010818020101b90719071906060120200202201c020201fe01144a04033e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a5204033c01031c0402023c01031c0202030101b001c0201e040201b001e0020401c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c02011130060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d020109180701221d030608110203019a090001f807030213050202b7030401070948070134910103180802025b33e6070140050120010308023e030120010308043c030101f80703052805023499010320010308010334c601045b33ef020401b5339301100402020e0202040c30030132d801e00e0a07052b070101fb04031520050201ff03052808280601400102082001990300,364) else (0x80810030133ab02130d040120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe0105040830060101e31c09080f210601083801be01070d15160a090201c03e01050418060101c03e01050c050201c03f020501fe0105040810019e070001fc0309080b050201fc03120a4405011c0440030101fc030c0c093f060102f0010220010304023e03015b33e8040739050101fc0303250402200103040838030101fc03121e040220010304100202020e0202080830030102b11c0308042c060103031e04031127070101ff120a202405014001020420020101ff1216191f050103901e020101fc03181028050210100201202004030103120a0704021321080260019c03091f280d070201bb06200304018101c11d03160503070103ac01022001030202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a8010602a53c03030e1006012eae03ad02019c04006d01fe0160040120010201fc031111040201fc030c0c0a0502040102024002015b33ec04033b05011030019b0300,422)) else (if page<66 then (0x2cc010602bc0c041904060e070102b00c0305070c10190c0901010e09181908060301c0300107010605070101b70927090f050301c0300807030201a4070002be32f952030120023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c020208083003012f8502ea0203202020030140021e03014004020202021c030140100202020e0202040c020208081001a1040001e01f03020408300701018b01c31c2003060602018b01c03f0302040602018b01c03f060318060104111017030e06020703021c1703020c0802018b01c03f03051b02da060a20050501c0011f1f05050401c03f02060f06032704060306071808030204080902060e13170a07100701040708012805052d34a6042117030e070909011a02b1010b1f14050202140401a00c001e0240030102f0010220010302043c0301200103020838030120010302100202040c0202080830030101e0110806050429070101e00502170128060102ea2102023e0220030102041c030101fe01060e3405024001030208180301018b01c03f050408110701400103021010019f0400,418) else (if page<67 then (0x40010308040c0301400102100102300802020208020130100202300e02023801030808020231990103380103080602030101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a609050a1e0320070102ba0e0118061a09070102a3030e102805030711101b0d050302b30802022e0807070201b70a2f0b040301c0300803040301a6070034fb01015001010801020440020120010201f00c020301f8040320040101ff110709171c060118010114010101f8010611311206010e010102b00d23100c0501400102380102040802010c1ad802020c1ad702023c0102380802020404020102b445020202cd010402c8010402c5010402c1010402bd010402b8380403040140010308020201a5040002bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c1801a40900,329) else (0x4719d1020310010308043c030101e5020809073006012d2f2d31cf01f80706032d32ab01f8010605032d32ab01f8030421060201ff03020c10050201f807140d2f050131d101f8070f12012e07012d34ba02032d34b8020310010308010334b1010502be010502b7010502ab0801200402021e0202041c020201f8070315040301ff03021318050202c007100c20050101f708062a04020c030507150c031808012e30c1028a02280f11070133b301024001020810020101fd070f040e200f070132ab01f807070812210702020e02016f31e0400302083802026f329002033010020233ab0104019d329007090402300808030101f00f062204030c030c180419060201f10711010609171108025001a8070a07012f0807090101f00f0302073606027d19d202037f19d1020340010310020603017d19d202037f19d102034001031004020201c0012f0107030401a9080001f0080703023c060101f0080721040201f00807031e050201f00f020501f80703021c20060101c0300f03020401a80700100102080102024002012020020138081001a70400,408)))) else (if page<71 then (if page<69 then (0x40010302080803013e0102301002020e0201af030001f00e010938050101f00e0121040201f00f020401fe010918200501019d3290040f04016f32c30c030101c03e0105040801ae07006f32d202010c044003013e010101fc0303150402100103040838030101fc030903152f060101f00f030618230601100103042002020818200301400102300102041002010e01013c010237199202053919910208360502301002020c04020101f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101f00c020401f9030321040201f00f020401fc03091820050102a1030a0334050202b30a17101010060133ab02080b0401339001026f32a3020201f72eac039d03022f851a02c73c040202d90804020e0226070233b20103019d32970c0201ac050002b007030202084107012d34aa02032d34a81003022d34b00203080802025b34aa0f030334aa070803035b34b2020402be010502ab01070140050110010308023e03014519d2043c01a90500,383) else (if page<70 then (0x2501f8070315072707010a010140010204080201380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002c950020110023e03011004020202023c03011008020202060202040438030110200202021e0202041c02020818200301018731ca0203103010030140020e03014004020202020c030102060801b1040001f00f030204050201f00f060338050101f10608050537060101f00f03021c050201f00f061b04025b32b301f1020c09060301f00f0306040301f00f05030401ff030204040302aa010832b301f001020b01070218090201f00f050517050201060809010f082008010c060a14040201ff05040118021d07017601f0060903061f070201f00f0302071c060201f00f0a1806050201f00f0c18041901b00700441a940202441a9302020e024003013c01011001030208380301100103022002020818200301300102551a820204571a814003033e021003010c010101ff050108040301fe010504053a0801af0800,375) else (0x220020201fc03110b0620060102f520080e04013c01023e02040301040201bb03006d01fc03030301fc0201212005014e0201fc01040d2b0701ba09003c0101020e300301021e02021010200301380802010401b902002501f807030202010732090101f80703020c30060101f80703021c050201f807061b04022d2f2d31cf01f80711070301f80705030401ff03020c040331d101f801060f0210070201f80711030d20060101f90605130a1f060101f80711070c050201f807031e031d060101f80703022b050202b00703040809060301f10707080405060301f80714041811060101ff0819030c080901b80800060240030101f80304030e31060108010302103003012d32ab01f80711050332ab01f8070708021021080108010302200202101020030101ff140e0e12050101ff06020402040e2a04020106050913170a0701083802023e0208030101fe0105011b20060202040b10061a060201fe01051c0719060201fe0105012a1107070140010302040403014c0401fb030b0a26070309014001020802020101f80705130a1f0101b7080003b1010101f806011130050101f8060121040201f807020401fe0111102001b606004201014001b30200,449))) else (if page<72 then (0x1e0100807030201c4070002023c0301020602020404380301020e0202040c0202080830030101ff040e2a0401021e0202041c020208180202101020030101fc030315091b060101fb04031e17050101dd041e0504080d01c10800038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff0504081020060101fd07050306130f0901c0090002043c030102080202040438030102100202040c0202080830030102200202041c0202081802021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a080101fe01141419050132a401fe01140a0d1601be080004023e0301380101020e300301021e2003013c04020140020201bd040001fc0303060830060101fc03030e0729060101fc0303011d050201fc03030618050201fc0309030401ff03060810050201ff040d030401ff0405080b0520070101fc031216040201fc0303190c1906011401eb0a0a0d03110c01bc09002f850102432eac03900301020240030130010102f0010204202001bb0400,420) else (if page<73 then (0x818020210100202100103080808030120010310020603012001031004020202020401c9040001f0080703021c060101d00d0502080514070101e0180703020c060101e0100f03020401c807001001020801020220020101ed12060a1805012001020801020210020110100202100802021e01030e02080301200103100404030110100202100e020218010308080202180103080103020602030101e01008060101c706001001020801020420020120010208010204100201181b02d129040201d31008080c050110100202100802021c01030c0408030101e00711030201e01008070401200103100206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c504007e01e0100c03030601c40800,306) else (0x2001030208080301021e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c04200301100103040818030101fc03030e0b140601101002021c0410030120010304020e03012001030408080301041c020210100202100103040c04030101f00f05040118060220010310020201cd0400181b02d12e040101f00c030918050102a4030a070c14060101e01c0303060801cc070020010120010204010202100201101004030101f00c030301101002020c0103020202030101f00e020201fc020101cb040034d301032d34aa1003022d34b202032d34b002030808020234aa0708030302be010502ab01070120050110010308021e030110010308041c030101ff0305101805012d33ce20030210100202180802025b33d01f03035b33e8070110050120010308020e030120010308040c030102ec09200801c90500,334))))) else (if page<79 then (if page<76 then (if page<75 then (0x2021c030108100202020e0202040c100301081808030120020603012004020202020403015b33d018070101d9060001f807030e1005015201ff050c010f01d8070006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d7030001f80601111001d60600080102042002011e0101101002011801021c040803010601011c010218080202040402010201d5020002b4010502b0010502ac010502a50403111005012d33f302025b33ef02035b33ed040201d405000390010210021e03011004020202021c030110080202020602020404180301101010030103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f030204050201f00f06031801d006000e0220030110010302081803011e0210030120010302040c01cf0400,320) else (0x5b34b6040301e60500080102041002010e01010801020c040803010601010c010208080202040402010201e5020034a40d01020b050134e601022d34bd02022d34bb02022d5c01b532fa0c05025b34b9020334b1010402be010402ba010402b7010402b3010402af010402ab08040201e4050002021c0301020602020404180301020e0202040c020208081001e104001c02ea020101ff030204081001e0070002041c030102080202040418030102100202040c0202080810030101f8060111070501021e0201df040001fe010504081001de070004021e0301020618030104100202020e100301041c04030120020201dd040001fc03030e1001dc060001e133ec020131a901022f85010203ab0103432eac02f0030102022003011801011c01021e020403011e01021c040202020201db03005001fc020121050130f201fd07030e070701da080008021e030108041c01d90400,341)) else (if page<77 then (0x1fb0289020002020201fb040002020401f90400020404030102060201f7040004020603010404020108020201f5040035b5010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f302002d01b633d501f2040002020c03010206020204040801f1040002040c0301020802020404080301121ac60203121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed040034ba01013381010132d3010132960101019d31e6020131d001015b03db30de03011001010801010401010201eb020034e901ea020008020e03010804020202020c0301080808030110020603011004020202020403015b34aa08030302b7010502a40701070101e9060006021003010c01010801020e020803010401010e010208080202060201e70300,313) else (if page<78 then (0x1e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101f1010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d020002900101028801010284010101ff02890200,278) else (0x1c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d0010101cc010101c8010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001da010101d5010101d1010101cd010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea02a70200,278)))) else (if page<82 then (if page<80 then (0x18e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a9010101a5010101a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b9010101b602cf0200358a010101cb010101c802cd0200,280) else (if page<81 then (0x189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c01010197010101940101018f038d020001a8010101a4010101a00101019c0101019701010193038902000197010101930101018f0101018b01010187010101830381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d01010199010101960101019102f70200,278) else (0x5b03c102007201016d01016901016501016101015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a010101910101018e03970200,252))) else (if page<83 then (0x3b03e102005101014901014501014101013e03df02005301015001014b01014701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015301014b03d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015e01015901015601015203cb02006701016401016001015c01015701015303c902006901016601016201015e01015901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f03c10200,216) else (if page<84 then (0x2f01012701012301011f01011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501013101012e03ef02004301013f01013c01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014301013f03e10200,214) else (0x2b37ab02002b36ff02002b36fd02002b36d302002b36d102002b36cf02002b36a50200018701015901012b36a3020002018702012b36a102002b35f702002b35f502005f35f202005901012b35c902005901012b35c702002b359d02002b359b020002bb0101029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd020003820101019b01012b33d1020001b301014301011533bb02001533a502002d33a302002b32f902002b32f702002b2ff10200152df702001804e702002d2ff404cb03003504ca0200,216)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672).symm
def seedValue (i : Nat) : Nat := bankIn (if i<5422 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<5422, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨2093,0x1b2307c83ac1d00b705802801000700308120080037,22,0x82189331fcc5210a27016c29b800444171161185e47e49668941263220b48e1131b2a4c30cc7f28944⟩,
⟨5422,0x19d108c04001f20f107583a01600a00308120080037,36,0x9e6122c01980de04e61b4424086aa248c2c5c71b11ab1f7a42708ea951a125c46c84ee1516127c4c6498c131d09de3f944a2148429ca53640088cae29b845847358f4d⟩,
⟨5423,0x1f80cc04001f20e806c0280132087,2,0x6ba8fc1⟩,
⟨5424,0x3649a6fce8092c3f019808003e41d00a00438184090037,12,0x988121009e952f248c54684ee15160022541c9668b31⟩,
⟨5422,0x11808003e41e20eb07402d81600a00308120080037,33,0x1183208e4ab07f311af235640708ea8933125c46c84a09530259a54b8a7294dd195c5210a27144829b2535ca6e1161238439ac981931b263a3f944a20f4d⟩,
⟨5424,0x4620f906d03601920ba050026c132087,3,0x337067b0fc1⟩,
⟨2093,0xd9183e41d60e805802801000700308120080037,38,0x262013d090854c0a6e115a248c004865792402a343d3059892cd2a0e2770a8b093d127c25048fc952e230c20b48e10e6b26264c5098b131b263a30cc9b1152d2a4c3f944a20f4d⟩,
⟨5425,0x67441f20f107583a01600a00308124080037,34,0x53d8a3d13c2277c01f86d104fc46183550882162e38d88d791ab213847540088933125c5394657148429b253708b091f9236424f898c8c1b1cd64c584a20f4d⟩,
⟨5426,0x2000f907883ac1d00da0580280132087,11,0x3f446bb8d7529ca5120a6c94d729b8458498a8fc1⟩,
⟨5427,0x11808842020f907b83c81b40bc05b8290132037,8,0x1edc3d547a39338233022007e08f4d⟩,
⟨5428,0x37afaf6d6483e41ea07d0308160092005,7,0x100c0a60add018e2b4c9538c63⟩,
⟨5429,0x35eda9dce808c02c00f907a03c41d60e807003681b00b7058028013208003f81f40c2058,32,0x1a580ddc51d8544073229342b1943b0bc42a60a230af31aec2bb47a39198156446a88ad14e829b84c549899314195e3d30a8295071cd654687e08f4d⟩,
⟨5430,0x37afb24d7b6b241ae07d0308160092005,8,0x806053057180c715ca2b4c57d929e⟩,
⟨5431,0x3757a6fce8092c1f20f107583a01600a00400184092037,38,0x8c191aa2a6a539ca6e9448288e510c7e78d76253054d8a9a0c9e19344ca499415321f8204f4a8d09f32a2c4c0c9f2952d17482c8c598931d259a32bc0090f4c2a0a541c7358f4d⟩,
⟨2093,0x6c8c1f20eb07402c01400800380184080037,28,0x6812d812c049b09481210a9911f9128254dc0090caf1e98541496695072a6220b4735931b18664d88a969526054413bc4a20f4d⟩,
⟨5431,0xd6483e41e20eb07403241820b00308164080037,40,0x1ac438006e60cf6090213105981298256840c849d104224803de88ea9186256c46ac8d0082e162e45308e1131626304c744a211b2289051f8a420cae29b839aca4994e529b245848fc8f4d⟩,
⟨5432,0x4001f20f107583a01920b80580264080037,19,0x38009200d62230c37307bd082e19ec3ef47e59316289032b8a6e0e6b292653648b08f4d⟩,
⟨2094,0x19d108c03e41e20eb07403601920b002c010006e020,38,0x240929801bc1b4495a06aa206438d849d10422146475495b11ab234020b88a611c226304c744a2151a2a2c4c64a3f148429ca53640088cae29b84584735953823f246c849f0f4d⟩,
⟨2094,0xd91e7441e20eb07402c00f0061024010006e020,45,0x2c209e6012c1eb01ce09020320923016c105c54e0a9b8c6a002253c065714d829b84584a8d11f923642770a8b093e263239ac98e950826304d889b7952d2a4c31e0a9293152a32545098e0fe5054413bc4a20f4d⟩,
⟨5431,0x2000f907883ac1d00c90580264080037,2,0xa9c0fc1⟩,
⟨5432,0xd926b273a024b04c018406e005,5,0x4c4090804f4a838b31⟩,
⟨5433,0x6a742c00f1070034419208003f81f40c2020,8,0xbca2a185268a79147648ec91c8ab2⟩,
⟨5434,0x3757a6fce803e41e20eb07402c0100061024010006e020,39,0x3db86e612981ac43694700149328905364a6e115a2a72327864d1329265054dc67b0fc12a704918a8d09dc2a2c4c4c98a131d27ca54b45d212cd128832bc0090f4c2a0a541c7358f4d⟩,
⟨5435,0x6681b40c105d0284136099,3,0x3f987da0fb0⟩,
⟨2094,0xd9183c41d60e805802841000780308120080037,40,0x71414b88210085027c1210a9d9484289c53701bb91611e0847e48d909412a7400487a61505259a541c41711c21cd64c6c9b1136f2a5a549863c1525262a5464a8a131c1fca251030d0f4d⟩,
⟨5434,0xd37892c334160075830414209904001f40c2049,21,0x52a0b3c158c57285e10bc40f144f9837725962cc077a153b23844c6098e8fe517481868a8d1516⟩,
⟨5436,0x3647a6f12583c41d60e806082c014208003c0184092037,51,0x17842b189e708d84860800815a253046aca9b1534164611d824080e1162054e8635001129e05278a728cae289c5360a6c94dc22c247e48d90e6b263a542098c136227ca54b4a930c782a4a4c54a8c951426383f945d2061a141a5468a8b0f4d⟩,
⟨5437,0xd926b273a024b03e81840be05d,4,0xa5c16782b18ae5⟩,
⟨5436,0xd91e9bc1e20eb07402c014208003c0184080037,41,0x14da29e445849681328193454f45a305e10bc40f141bb8ef6027a00484f98f4c166224f449f153c2a3454587359313262c4c749f2952d2a4c31e0a9293152a32545098e0ba4128818684170f4d⟩,
⟨2093,0x36460eb07402c01000780380184080037,37,0xe1096c1210a9d944e29b800488b08f4c23f24b34a83911112824c64a9e082e0c3420b4898914c238439ac98d8c3326c454b4a930c782a4a4c54a8c951426383f944a20f4d⟩,
⟨2094,0xd64e7444962310fc04602000f907883ac1d00c905e82e0160061,23,0x122c27980de006609cc24f04810d54491858b8e3623563ef484e11d526304c742778fe5002232b87358f4d⟩,
⟨5436,0xf907883ac1d00d00648304160099,19,0x35886e60e001ef433d87e58fbd289032b8a6e0e6b292653648ad1313262846c88fc8f4d⟩,
⟨5438,0x6f81f20f7075835c17e09e,5,0x103223304ad08a611c2⟩,
⟨5439,0x6b244961f80df03e41e20eb07403241820bf04f02600c2059,12,0x988120459812982a7c4ad88d00b1726304c748d911f9⟩,
⟨5440,0xd6487e037c0f907883ac1d00da064830417e09e,8,0x2a7c4a6095b11a0248c4c748d911f9⟩,
⟨222,0x4601140580148080032005,2,0x24f00de⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨2094,0xd64e7444cc11807c83c41d60e806482c00c2040,56,0x147a49e452b0ec01b6c48406c98d151b363cdc35500de19e23b78240900320584a88aa0153f2a78186849d1042125c20b88fc91b2127c4be493093181fca2e904a2143d28fc51b0a3014842946535ca43949329ca53640088cae29b84568920131626264c507358f4d⟩,
⟨5440,0x6b242000f907883ac1d00da0680324160099,18,0x6d292981c004a9c67b0fbd1f8232b8a6e0e6b292653648ad13132628491898e8f4d⟩,
⟨5441,0x1babd7b6b241f20f50308160088014,8,0x8062b7464d0ad326724a9c631952d⟩,
⟨5442,0xdd5eb242000f907883ac1d00c90580184080036,45,0x75d116a1d244008943231246c88d595410d5e03c426200c409085500898914c23845394008950716462cc46ce09b01b444918966882e26c454b44a2131d2926536465714dc22b44c4c98a0e6b24804c584060f4d⟩,
⟨5443,0xd6489984961c807583a01b40d80680324110087,10,0x9041265253049e46d28ce91c004c5898e8da2⟩,
⟨2959,0xdd5e9bc1f20f107583a01600800308120080036,51,0x19c00e052e051e131006205a7073212105c7837419ec0a1caa18c9e19344ca4994154213603688923150516624b34a83882e0022524c65714d929b84568920151a13b85458735931326284c5898e936227ca54b45d202a209de25104060f4d⟩,
⟨5444,0x1f20f107583a01b40c1058026c132087,7,0x54eca9911c2289c53708b091f9⟩,
⟨5445,0x34dc0f907883ac1d00e005b82c0080028,36,0x1dbc33c0821092f02d837b084e11ab1b16361434e86ab23640048a36146029085370a7294d922c247e4aa20caf1e984444898914c1cd64b3498c894126363f944a20f4d⟩,
⟨5446,0x34dc11807c83c41d60e80580184080036,34,0x7a112a7233046ac95b0b1701e25514242154429ca5364a6b8012195e45847a611f923644b34a8388052222250498c9131229839ac98a931b1fca2e904a20f4d⟩,
⟨5447,0x3647a6fce883e41e20eb07402c013208003e8184092040,49,0xabd137005305d9825004a804c8374027e0d5438d84f3909c13e64818497100216604a88a9d154418364be498e93b527ca54b4a930fe51288545ca8d1516141a46c8a271484290e5364a4f14d8002232b8a6e116123f224f87358f4d⟩,
⟨5448,0x1ac90fc070037c10007c83ac1d00da06c0304160040,11,0x54f894c093a20844a9c8ea91ab256c4c744a211b2⟩,
⟨5449,0x1b23d37e7444621f80e604001f20eb07403681600800308160092040,46,0x4dc0bb3157a0950099051613ce486057206e804fc400494c06aa255838d88d7909c23aa41087f3016c2a90306c8e1131d276a4f94a96952609de3f945d209442a2e5468a8b11b2127c5138a3f1484002232b87358f4d⟩,
⟨5447,0xd91e9bf3a20f107583a016008003c0184092040,45,0xde0d54186871b092e214647548d58faa09024ab495115491620551c635001129e05278a7294b0195c5210a6c14d929b845848fc91b2127c39ac98c13622a5a549863c1525262a5464a8a131c174825105068f4d⟩,
⟨5449,0x6eaf5939d012584001f20f107583a016009904001840b0049,27,0x3268968153d168c17842f103c506ee3bd830d153226264c5898e93e52a5a2e909668caf1e985414a838e6b29e053608b08f4d⟩,
⟨5428,0x1babd7b6b241f20f50308160092005,4,0x193454d099c952d⟩,
⟨5450,0x6eaf5939d0133092c2000f907883ac1d00b004001840b0049,40,0x14f628f42ed00fe15da1510956016c235e46ac45908a603f6096024d80c409085524a7294d922c24c589b1136f27ca54b45d202a209de54d00090f4c2a0a541c7358b2316624c749668f4d⟩,
⟨1500,0x6bdb5939d00b0038014209904001840bc049,7,0xf141bb85dc1dec1868a829507⟩,
⟨5429,0x1af6d4ee7402c00fe07c83d01e20eb07403801b40d6058026410007f03e81840b0049,18,0x8c191aa2a6a53a0a710e310bb83f3c7b70fc11cd64c0c94c131d15e62bb4a8d0f4d⟩,
⟨2093,0x1b2307583a016008003c01c00c2040,51,0x158c29705e703ea096024d80c4090854d45798aed2a6c327864d132926505528a9a00121e9827cc591950516624b34a8395472a342e3ca8b1546101820b4735931d18664d889f2952d2a4c31e0a9293152a32545098e0ba4054413bc4a20f4d⟩,
⟨2959,0x33a21f80e006f833410007c83ac1d00da0580278080005,10,0xb60fe62a9047087f28944127c5468a8b1319⟩,
⟨5429,0x6a7439c0eb06f031811c04e,4,0x14e029e498a1261⟩,
⟨2094,0x37af9d108003fc1f20f107583a016007d0308170080037,64,0x2002af42798a820b3854d46c98d151bd833d4355070113e43bd024085e001c2279c4f992062596400c8010b3025442e3c7fa861a2a62306c97c9318263a4f942778fe517482510a27147e2908528ca4394e529b25278a6c0011195c537073589dc105c46188ca893e29ea535c8b0951a2a2c4d8898c8f4d⟩,
⟨2094,0x36479d107883ac1d00b004081e00c2040,30,0x3a507240eba1cd04608804105c465464f0b3a172031a849f113122984708a96952618f0549498a95192a284c70a7a94d729e053608b08ca3⟩,
⟨2959,0xdd5eb273a010007c83c41d60e806482c00c2040,11,0x54e0a9b9542263a25100088cae29b845847358f4d⟩,
⟨5425,0x1b24d6487e02000f907a03a01b4099,5,0x12981fa23f3c8d58fc1⟩,
⟨5431,0x6eaf4df9d008003e41e20eb07402c00c2040,54,0x7570a2a146c28ec90c00fe20024a602a212ac02d846bc8d588b2114c07ec12c049b0188203024215382a6254d04f989dc171e5468a8b1313262c49849b1136f2a5a3f9415104ef29ca5364a4f14d8002232b8a6e11611cd6541c5918b31263a4b344a20f4d⟩,
⟨5442,0xce8092c3fc11808003fc1d60c1050826006e005,4,0x27c3fd47820fe5⟩,
⟨2093,0xd9183ac1d00b003c01c00c2040,42,0x7084b62a5c55088ca849b193c12105c8154418d455184a09537259a541c417001129e053d465714d829ae53708b08ca3105a39ac98d8c3326c454b4a930c782a4a4c54a8c951426383f944a20f4d⟩,
⟨2094,0x1bd703401940880310168090010005,5,0x4140c58007039782f8⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨5422,0x6c8f3a210007c83c41d60da060826c132068030812406e031014806c010005,41,0xe3129b83f3c7b7004015a604e429509f316461f2c27f85060a1c23184608714105c05343288bb0044804b408a0c1b238439ac97c9318263a4e24a9695260f78545c8d9151a2a2c4c643688f4d⟩,
⟨5431,0x1b23d3784001e20eb06082c01000780340184092037014806c010004,28,0x4a807284f98bb30a242ac831b06420c7a31a88af022429e853700e08cae0000004460d8e6b27124ed4a0c152d2a4c0a883688f4d⟩,
⟨5442,0x1bd7d37892c1d60c804c01a00c204401d80e0052005,21,0xcb08ce114851e8a7b13be093801f8b1018364c5898c1362276a13bc7f2822402284e2413f09dc⟩,
⟨2094,0x6c8f3a224b08003e41e20eb06403040d006101b80c4052005,28,0x2a5c13ccaa104ff0a0c230438a082e029a19445d80224025a045060d91c225f24c609c4952d2a4c13bc7f2951704fc277098c86d1⟩,
⟨2094,0x36479d112584001e20eb06403040f006803080dc062029,51,0x49e49328f241e4446181bb1195073e327838a0b900c6e2304635115e04482370a7d14f429b807047a60cae2a6e00000090011105c1b448e10e6b262c5418a841318271254b4a930c782a4a4c54a8c951426381ef015104ef04fc277098c8f4d⟩,
⟨5422,0x5f810007f03d017806202f,3,0x240c3ab8759⟩,
⟨5431,0x1babce883e41e20eb04c82000c2059024810006c031,32,0x12624ce459a872f0e2854b864f10581008230429505090a1c145c28d05180ac427cc58b91c226264c5898c141f2a5a1ef02778fe512884c648d9093e⟩,
⟨5442,0x3647af6d3788c01e20eb07483041600780308160052005,28,0x13702ecc576813202a854d85590c6a22bc53d0a6e0c1b263a4ed4a96952617fe4c384ee125218f0549498a95192a284c70a8d1516⟩,
⟨5444,0x19d111884001f20eb06d02c0132040,21,0xd4f25303dd86bb092e2a7632b8a42144e28904708735931d1fca25108d9093e2a34545898c8f4d⟩,
⟨5431,0x1b23ce883c41d60e906d02641000780308100062005,34,0x28908b0114c2c8c63500402a8453d0a6e15442a6e4c74a0c152d2a4c1ef0277827e13b84c6441706aa221024f8987125218f0549498a95192a284c705ff8944⟩,
⟨5442,0xd3789984961f00a404001f20f107582c013006802c0124052005,15,0x1284f90bb3090404c824f0ab20080457860d9508263009f8a8d1516⟩,
⟨5446,0xce883ac16c036,9,0x74a0e481d7439a08c1100844c48a611c2⟩,
⟨5447,0x70033410006d03041740b805b82c0140040,7,0x3f98821901c126624b87f28944⟩,
⟨5448,0x133092c2c00fa04001fc0fa06102c015c092020,7,0x28f453d8a4d0bb4179c5798ba4⟩,
⟨5431,0xd91e7441e20eb07483681000780308100062005,56,0x806053057180c715ca2af423b154801bc1868aa38c9e18d44654a7814f529085138a6c14d729b855085881537238439ac98b1318263a4d889da93e52a5a54983de09dc23645468a8b13191018551841706aa221024f8987125218f0549498a95192a284c705ff8944⟩,
⟨74,0x1b23d3788c02000f107583701a80c805802440d006102c00a4010005,16,0x176004c802509e722bc4818a6e14a22914306c97c93b52a5a5498a8b89dc⟩,
⟨5450,0x70033010006082e016e0b004c824410e040,6,0x7bb092e1b96357077a0cef⟩,
⟨74,0x1b23d3789982000f1075836c1900c105c02dc1600680308100052005,34,0x279848b03e6127806f00c809025528a421448009432bc4f90f4c13e64b2c801102c16604a88735950826304d88a96952609de3f9413f094413b85468a8b0f4d⟩,
⟨5451,0xd9188c01d60c105b82040f0061,13,0xc9e1720465463514fa29e8549863c1525262a5464a8a131c⟩,
⟨5431,0x36479d107883ac1d20780308100062005,38,0x5c80c9e18d44654a7814f529b0535caa10b102a88552ca9b804a26304ed4a9695260f78277098c91b21018551841706aa221024f8987125218f0549498a95192a284c705ff8944⟩,
⟨2094,0x1b23ce883c41d60e903c0184080031,58,0xdd020b093c09502410b102a741868559154718d44578965944b28fe552ca7a14dc1e9832ac6548cae0000004800895372a8c20b813f11b213b81aa849f1319238439aca84131826c44ed49f2952d2a4c1ef015104ef12882ffc929130e221031e0a9293152a32545098e0f4d⟩,
⟨5431,0xd4ee7402c00f1070034410006102c015c092047,10,0x1bb8f24073229e42f109b313865414a838ab2⟩,
⟨5442,0x3757b7dd4ee74049623008003c41d60b004c82000f007203401840b0049,46,0x8058f2225a027c861f8c9a230c54d88cc0ae415da2af4a9b8154156446b88af0f3029e853a0a6e14b926264c589da93e52a5a2e90a9a0b2316624c7496680121e985414a838e6b2a343f0463c13152a32545098e0f4d⟩,
⟨5452,0x6a773a02310b005201f20f107583801b40d104d826410006803081680b0049,26,0x777837719b8013814382501fa205305768abd2a6e055055911c216464c7465780121e985414a838e6b2a343f04a270f4d⟩,
⟨5453,0x7e02000f907a035c16e099,4,0x235c46607e88fc1⟩,
⟨1500,0x3757af6d64e74043a1f80cc04001f20f407583801b40b704c82000c2049,21,0xc9e15e6467c2ee11a51f9e35dc57692982a9a4c5498e93e52a5a32bc7a615052a0e39ac7e08f4d⟩,
⟨5452,0x1babdbeea773a024b08003c41d60b004001e00e40680308160092037,41,0x47b1aee33bc77b09f2230c1770a7294d929ae457caa614482a844c4c98a13b527ca54b47f28ba4195e54d05918b31259a31e098a95192a284c70a9c131d01e800487a615052a0e39aca8d0f4d⟩,
⟨5454,0x1b7ed91ebdb53b9a20fe07e02000f707883ac1a20b704c82040f007203401840b0049,38,0x4903770a883c9008d014d187e29e45d80b90136626e064f0aed233e553460d92f926264c58a9a151a18f0549498a95192a284c700aa0ab200243d30a828e6b276a54b4a930f4d⟩,
⟨5454,0xdbf6c8f5eda9dcd1092c46010007883ac1b40b004c82040f007203401840b0049,29,0x127924ca3c9079109f2230c55388d7115e1e6053d0a7414dc262c54d00090f4c2a0a39aca8d15261f8231e0a9293152a32545098e0f4d⟩,
⟨5455,0x3649af6d64e6884961980a403e41b40a004c821c0d00580280124030005,7,0x940143814c08f62b4c94c0d76⟩,
⟨5455,0xd37e68849619a0cc05201f20eb06d02640d005a02c0140092018,24,0x13702af45d9814c029a094002703771dde553c0aa0c1b23843f94591931d195e00487a615051cd65468a8b0f4d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨5452,0x1b23d37e74049610007883ac1900b003c01a00c2037,40,0x19ac33bc77b037715520f14aa7944e287a5120aa7154c01e854e09da952d2a4c31e0a9293152a32545098e0b23263a4b3465780121e985414a838e6b18a2545ca8d151613e627705988f4d⟩,
⟨5442,0x1b7ed91ea773a024b11804001e20eb05802640f007203401840b0049,9,0x154e2a845494a93150716462cc498e92cd⟩,
⟨5442,0x1b7ed91ea773a024b08003c41d60b004c82440f007203401840b0049,23,0x4a6023d8d76289055086778ef609b24c7463c1525262a5464a8a131c259a32bc7a615052a0e39aca8d0f4d⟩,
⟨5454,0x4cc24b07d03c41a2091,4,0x24f249947920f22⟩,
⟨5455,0xd64899849616007582000c205a0248114040005,9,0xa7b0bb428f455e814b02984c5898e8ba4⟩,
⟨5456,0x4cc24b0a403e80d006102c0124088008,5,0xa3d14f6277c1270250⟩,
⟨5442,0xd91e9bf3a024b08003c41d60c805801e00d0061,39,0x27840aa0a7b08b828f455e814b029855400f6825809360310242154213e42030aa609f32a342770a8b8c512a2c4c5898e9362276a54b4a9302a209de2cc40090f4c2a0a541c7358f4d⟩,
⟨5452,0x674049603b,5,0x52e09fe14182778fe5⟩,
⟨5457,0x6b2734410007883ac1b40c105c02c014009103081680b2040,26,0xaa394832892511ca218dd51ab84618aa7115e29b83370677848409882c5c8e11316263a3f944a20caf1e9854147358f4d⟩,
⟨5458,0x1b23d4e892c46010007883ac1820b004881e00c2058,29,0xa861530327852691952a9629e451d91861e483c88aa70ab218d44578a7d14f429b84c589f2952d2a4c31e0a9293152a32545098e0ba4⟩,
⟨5458,0x1b23d4ee7402000f1075830416009103c0184080029,32,0x253011ec6bb14482aa433bc24200f12aa2546898e93622a5a54989668b31195e00487a615052a0e39ac8d90c782a4a4c54a8c951426383c104a20f4d⟩,
⟨5457,0x36479a208003c41d60da06082c014009103c01a00c205a02c8124080029,57,0xc4b1208311c543066d0cca2ec064f022402bc4654aa5812d0da229e051d118610183c90791154e18d44578a7d14f429b8337067784842aa212d858b8c1b23844be498b1389283e54b4a930fe5195e46c863c1525262a5464a8a131c022800487a615051cd609f84a20f4d⟩,
⟨2094,0x6c8c1d60780380184080031,68,0x22be5368aa71446230c35408218f76126624bc6de0dbb1a1e15f827d054419de055824200f12aa2276caa90f0406ee0e94460154c23641aac4a09542002432bc7a6150516624b34a83882e22104c389290bff105a3f942778944226245308e10e6b26264c5098b131b18664d88a96952618f0549498a95192a284c703de0f4d⟩,
⟨5440,0x6b242000f907883ac1d00da06c0324160099,16,0x1ab837308c30f7a24803ef4aa00cf61f824c58a240cae29b845847358f4d⟩,
⟨5459,0x1b24d6487e02000f907403681b00b7,6,0x9539298235646608c492b6⟩,
⟨5460,0xce8892c2000f907883ac1d00da06c0324082031,29,0x8dc11820dd038a03a30d681ac83550d9c2a8649008c3155323844c5898c131d2a34545898c8cae29b839aca4994e529b245843de0f4d⟩,
⟨5461,0xce8892c2000f907883ac1d00c90308164082031,35,0x38006b10f1e1b983b807bd152f1f7a33d87e084810988414c8160b302aa82c5c98c131d2a34545898c944828c032b8a6e0e6b29265394a6c91610f7826345d20f4d⟩,
⟨5460,0x674449610007c83c41d60e806d0324082031,6,0xaaa1246263a5468a8b1319⟩,
⟨5462,0x375624b0f883f01d60db04c01840b0041,28,0x88c13cc2e703d4051a12a006404812a104d889d1952d12cc0aa8a6b8011195c5370735898d205814282778fe5263023b864d0f4d⟩,
⟨2280,0xdd5e74449610007c83c41d60e80648184082031,41,0xe001ac43c786e60ee01ef454bc7de8fcb1f82555847408ee19344014965905320585550aaa931326304e8ca9689662890518065714dc1cd6524ca7294d929e053608b087bc1fca26345d20f4d⟩,
⟨5460,0x34df9ba12587e033016008003e41d00c804382000c2059,8,0xc341790a9789f31620278c58b89dc⟩,
⟨5461,0x1babd926b241f20f506d02000c20580248104036005,9,0x51211dc2c8c64d15342672318ca0c152d⟩,
⟨5455,0x6f5f3a224b0fc04001f20f407583a01b40d804001a00c205a02c0124040005,15,0x9f8aa806aa2a9e43908c311ab2aa64c5898e93b527ca5468a8b1319⟩,
⟨5463,0x35921f107583681b20d6066827013604c,15,0x3a507448a3614544860800929822624c4c930931d28625370a4f14d8⟩,
⟨5463,0x6eaf5eda9d12587c42000f907583a01b40d90308160092041,37,0x11d0236232688d795362558555c51d80ff00b205b098993162a104d889b7952d0554535ca7814d81fca17f8a98955509de004465714dc1cd62598a8d14e529b24c7498c0f4d⟩,
⟨5455,0x1babce8892c3e210007c83ac1d00da06401840b4041,30,0x355070121c8553c8d595571646306c2ff15312aaa5550a2413e52a5a27702778011195c537073589662a34545898c94e529b24c7498c0f4d⟩,
⟨512,0x4600c20490208064014005,3,0x80012c00c4⟩,
⟨5455,0xdd5e7444961f108003e41d60e806d03200c2041,27,0x11d8a98954f2aaa4c74a8d151609de5550a7294d9289025989f293180400277098c8011195c537073582aa29ae4d88a968f4d⟩,
⟨2280,0x6eaf3a224b08003e41e20eb0740184082031,43,0x13cc2cf056315ca17842f109e719344818802850a20044a88aa7955413b823a05d20fe509de4be49899318263a4f94a9689662a34545898c9448195c5370735948729ca5364a4f14f029b045843de0f4d⟩,
⟨5460,0xd91e7441f80eb0608104062029,6,0x46087140d8c1ad035911c2⟩,
⟨3895,0x24a08003e41e20eb07403241600a9,16,0x25c2491c8c30df31b1633e079b946c195c537073594e529b245848f80f4d⟩,
⟨2535,0x6f5f4de1f80e604001f20f407583a01b40d906b01f40c20490208080014005,19,0x17842b189e700b2486094f9531256e4a6098e950826304d889f289662a34545858b816b⟩,
⟨5463,0x12503e41e20eb06c82a4132087,7,0x46186c592e11bd83f4c67a91f0⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨2280,0x36479d108003c41d60e803c0184082031,61,0xa3b240003fc5cf0b9a00b23ea8aab92062544279c956016b13b846bc8d58f3721463614355155418d447e02f991b223e023a000894f0293c5394a581487055432b8a3614d829b2535ca6e11611cd64be498992612a104c609b1136f2a5a549863c1525262a5464a8a131c0f78545898c8f4d⟩,
⟨5464,0x353b9ba0b003c41c00d1064826c10007f03e818408201b,7,0x13d01bb85810a9e0e50a9c8f1e⟩,
⟨5465,0x19d10a003c41d60e806c03401920c00400104078031,28,0xc3434e42e703770a182370460871407461ad035906db0d5436708e1131809de47c0a6c94db195c53708ad13130f784c507358f4d⟩,
⟨5462,0x37579d107e03e41e20eb07403801920c003f8184082031,24,0x2aac49187e58b172ab24568aac131326284c6098e93a327ca54b43de09662a34545898c84ef1fca47c04770c9a⟩,
⟨5465,0xdd5e7441f80eb04d82000fe06102c812406201b,19,0x1c5039788c12a5c2cd4287051a0a302b944f989ef23844c74a0f952d2a34545898c8c9a⟩,
⟨5466,0xd4ee6e82c00f1070034413608003e81840bc0580208078036010,9,0xf2206ee28ec27a0a4d0a9e2a602f10ab2⟩,
⟨958,0xdebea741e20eb07003681a209b03f81f40c2058024810403c01b,22,0x1bb00121e4854d853c8aed150c2bccaad0b230a2c2ac873595062a104c601df13e52a34259898e8f4d⟩,
⟨5466,0x1bd7d7b6b2443a19807c83ac1b40c004c821c0fe07d0308160092041,16,0x101855202e6861a1aee2bb4a9b1315262c4c749d193e512cc47c04770011⟩,
⟨5467,0x37579d107e03ac13608003f816c06201b,12,0xe281cbc4608b352a5c143828b851a0a304708a0f952d⟩,
⟨958,0x37afa9d07c83c41d60e807003681800b003f81f40c205a02c012408201e,31,0x158c2f38af308c817f8576955a2a6c2c8c1000011195c5120a6b94dc22b40ef8735931326284c6098e936227ca2598a8d0fe5054413bc8f80f4d⟩,
⟨2280,0x1b23ce883c41d60e803c0184082031,43,0x29ec51e89e113be20302f085cd0ac6142827983be2ab6164caac89dc2aac23b87f284ef193c32688f8132926504b888fc88e8262c4c609d193e52a5a549863c1525262a5464a8a131c0f782598a8b1319⟩,
⟨2534,0x1babd37892c2000f907883ac1600610248104076029,44,0x1aee5534a729448230c5364a6b94dc13cc010001f95550bfc18680090caf09e627cc2e70f4c09fe1418287050c0a2223704c68fe509de306c735931526304c749d1952d12cc5468a8b06db118c09681530f4d⟩,
⟨5462,0x6eac43a1f80cc03e41e80eb060826410e08003b01840b605001f00ec04001b,18,0x6bb91a7193c14a82f289040a0a13f828b85180a224c5498c13e5283e54b48d90b30⟩,
⟨5465,0x6f5f59224a07583800f807802d80f807601a,8,0x119e319c27291860fa64b8446311f0⟩,
⟨5462,0x3647a9d12503f41e20eb05802640f0076030816c0a004101f00ec040010,36,0xa8403fc1bb8a3b1a4445547d98fb82ab25558a84131826de54b4a9309662a34327099c94ef28905394a788011195c53d08fc0c782a4a4c54a8c9514263847c07358f4d⟩,
⟨2280,0xd91e7441e20eb03c0184082031,64,0xbba28ec53c8f221e483c9c1bb84822aac31984fd89f315640100100115e00225368a728cae29e453c4a7a11f80d8c1e802f991b223e0279812d02a611821c501d186b40d641b6c35509dc22104c3892908e82a34545898c91c21cd6542098c136227ca54b4a930c782a4a4c54a8c951426381ef04b30f4d⟩,
⟨2534,0xd37e74049611808003e41e20eb0580184090041,25,0x154319e23c784061493028a54e0a6c954022c24918929151a13b8545898e8caf00243d30a8295071cd64b345988f4d⟩,
⟨5462,0x69bb3a024b08c04001f20f10758184082031,33,0xef61aa0051c7b98df41c6c5120a6c94d729b8458488410e419e01aac1bb86ca07702300898914c23844c543de0caf00243d30a8295071cd64b34aa60f4d⟩,
⟨5449,0x1b2312584001e20eb03c0184082031,30,0x5ff95492a8427cc0a08a0d2a342798a8b155616624c749b1152d2a4c31e0a9293152a32545098e07bc12cc00487a615052a0e23a07358f4d⟩,
⟨5436,0x6601f20f107583601920c10580264128087,9,0x11861ab849006e60cf62a784c588d91252⟩,
⟨1490,0xdd5eb2734424a08003e41e20eb06482c010006102c80f8070020,32,0x25682b0c2e904c1097c1310242153c18cc3de863192b62356468058b931d195e3d30a828e6b23645120a6e14e529b247e0a7814d822c249488f80f4d⟩,
⟨5436,0x10007c83c41d60c906082c0132087,9,0xf7a2a783ef47e591b2289053708b09252⟩,
⟨1490,0x6eaf4df9d012504001f20f107582c00c204802080f8070020,26,0x69c0b020286051ca9e05d2292650f4a6c94dc22c24948a8d09dc2a2c4d88a968966195e00487a615052a0e39ac8f80f4d⟩,
⟨5465,0xd91e9b81f80eb0608104062029,4,0x11801b1836511c2⟩,
⟨5466,0xd91e9bb34424a08003e41e20eb0740184082031,24,0x28e555c8d5869d0d5655648fc14f029ca5360a6c916126c454b4a9307bc195e00487a615051cd646c88f80f4d⟩,
⟨328,0x6c8f3a024a08003e41e20eb0308120082031,51,0x22088f9105b029034741ad054401fe46184060a3b25c23c8878d115e29b45394a4214f229e253bca7a11f8267247481bb955907461aac4ed910824a455682e9131c26de54b4a9307bc195e00487a615052a0e39ac8d905f30f401e408f80f4d⟩,
⟨5468,0xd64e6883f81f80cc04702000f907583a01820990308164092041,11,0x5186ba89f9162e32bc0090f4c2a0a39ac8d90f4d⟩,
⟨5469,0x19a208e030414209903e8184082005,4,0xac615100a30fb0⟩,
⟨5468,0x1b23d64e68849410007883ac1d00b003c0184092041,37,0x1441fa64ab46bb152f2a645574aae0c6a29e05394a2414d829b253708b0936f18f0549498a95192a284c7065791f0141a121010000121cd60ab07a6150526c454b4a930f4d⟩,
⟨5470,0xdd589283fc0f9075838010006102e016c0a0020,9,0xc9e232a2ca08c305e525c24f94a9691f0⟩,
⟨5471,0xd91ea7734424a11803c41d60d105801e00c205b02c8124082020,40,0x5aa2840034814b14f228ec1bb927c24d63488aaf155d13f231a8a7d14f426de4f0863c1525262a5464a8a131c12cc32bc8f804840400004873582ac1e9854149b1152d2a4c54684f18f4d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨2553,0xd91eb273441fc0cc03ac1820780308164092041,31,0x2b0c6ae8d7608e055744fc8c6a263a4dbc65791b218f0549498a95192a284c702420200002439ac1560f4c2a0a4d88a969526162e27b04f78f4d⟩,
⟨5472,0x334421d0cc04701f20f206c02e0140087030816c082018,8,0x8e015806ae85441aee11e42420b30⟩,
⟨5473,0x19a208e0304142099030816c082005,4,0xac015100a30fb0⟩,
⟨5471,0xd91ea7734424a11804001e20eb05801e00c205b02c8124082020,3,0x4578aaf94dc⟩,
⟨2553,0x3647a6fcd109282000f107582c00f006102c8124082020,31,0x53bcab009f92890557cab089f3162e4dbc65791b223e031e0a9293152a32545098e04840400004873582ac1e9854149b1152d2a4c5468a8b0f4d⟩,
⟨5471,0x6a772ec14807c83c41d60e106883041600a004c81a00b0049,10,0x5a8a3b06ee49ac6910caf00243d307358f4d⟩,
⟨5472,0xd91ea773a023008003c41d60c105801e00d006102c0124082020,35,0x2b94a9b85e12abe0550aae8ab218d44578a7a14dc263a4dbc9da93e518f0549498a95192a284c704b304840400004873582ac1e9854149b1152d2a4c541ca8d0f4d⟩,
⟨5474,0x6a773a01600a403e41e20eb06883041600a004c82000fa0680308160092020,14,0x57295370bc20550aaf8ab2263a00487a615052a0e39aca8d0f4d⟩,
⟨5475,0x19a211884701b00d005c02c014008a03e8184082018,13,0x950ac60ddc2a20e2c08f232bc0090f4c2a0a1210a240f4d⟩,
⟨5474,0x6a773a024a118858029011c07c83c41d60b003e81a00c20580248104040018,21,0x1441fa63f44ab195621aec55744b30caf00243d30a828e6b236447c050684842a0e5468a240f4d⟩,
⟨5471,0x353b9a212507e03801be0cc05202000f907a03c41d60d105e02c01400990340160092041,20,0x2a9a40c882e01442090557c82d8d762298470865780121e98541473591b223e02834a8d0f4d⟩,
⟨2553,0x1b23d37e74049410007883ac1600780308124082020,54,0x55e855d2a6e1510ab081461f703ec0aaf815415644578a6d14e529e453c499c91d218d43268ab1148428fc5120ab009f917fe5570a8d1516263a4dbc9da93e518f0549498a95192a284c704b311f0090808000090e6b05583d30a8293622a5a5498a838f4d⟩,
⟨328,0xd9184001e20eb03c0184082031,63,0x5104fd8a3a2a9a220879100ff230c20308af05441df035d897094da1a3a5394a4214481a4453c8a7894ef29e83bd88fc133923a40ddcaac83a30d564420aad09f90908080050681480be646c88f8154926c44dbca96952618f0549498a95192a284c703de02ac195e00487a615052a0e23a07358f4d⟩,
⟨5431,0x69bf34426612585802300f907883ac1d00e006d02c00fe07d0308168090041,25,0x14519ec33c4aa1949329b2456892315582a342770a8b131326284c6098e8966195e00487a615051cd613bc7f28f4d⟩,
⟨5449,0x1a6ece804041e20eb060010406c031,21,0xd8b1dd81aac1bb86ca07702014460098c226245308e107bc195e3d30a8295071cd655308f80f4d⟩,
⟨328,0x36460eb03c01c00c2031,39,0xef82c989f32a6e5458aa4880c0b9a23b85988600259a327864d11f0261c4ca499412e223f20520a8388e812cc20b83de131618664d889d193e52a5a549863c1525262a5464a8a131c⟩,
⟨958,0xcd1092c2000f907583a01920b804c82400c2021,29,0x12071c0037f46a70dfb292c11e47b60b9219b813cc2a20cf6070c0e3465783771e9854148e10e6b25f24c602778fe509b23f2c30d0f4d⟩,
⟨1427,0x49623008003e41e20eb0648304140099,21,0x1062110438c08c3080c1ef4475492011ab1f844a1ca7414dc1cd64c4c98a1316236449487e58f4d⟩,
⟨2094,0x92c2000f907883ac1920c104c82400c2021,18,0x1c683770af84b2c8299530195c164c1df061a238439ac98c0fe5236449487e58f4d⟩,
⟨1427,0xd4ee68849623008804001f20f1075832418209904800c0040008,18,0x378a3b03c2151091c8ab21f604a1c2c994dc26264c5092900121e9854147358f4d⟩,
⟨2280,0x19808003e81f20f10648280132087,12,0x1c0052509200d6229cc46186ea952f1ae649487e58cf6⟩,
⟨1427,0x6c8f53b9a212584001e20eb064830413209003c0184060029,35,0x5368a79128618d42ac816101e100ce03142a20fb011d051202c98269002432bc1bb8f4c2a0a39ac98b135526de54b4a931252105c31e0a9293152a32545098e0f4d⟩,
⟨5431,0xd91ea7446010007883ac1c00c906081e00c2020,24,0x193c54e48ca954b230c4900635128729f453d0a6e131326284c589f2952d2a4c494863c1525262a5464a8a131c⟩,
⟨5449,0x33010007c83c41d60d006482e0132087,12,0x1b983de86b111ab1c005394a4994d9250c49487e58cf6⟩,
⟨1427,0x3647a9d12584001e20eb064830413209003c0184060029,36,0x65029e40f1923b1564552413483770af84b2c7da153b11d032b8a2714482a6e164c41711c21cd64c5898c13552a5a54987f28ba4236431e0a9293152a32545098e0f4d⟩,
⟨2094,0x1b23d4e892c46010007883ac1920c104c01e00c2021,40,0x902554c24c8b1715302a1864f0a4d232a552c53c8a3b230c48ec91c9240156431a894394fa29e853a0a6e131326284c5898c131d27ca54b4a930ba42a34494863c1525262a5464a8a131c⟩,
⟨5466,0x19a204c02400c2021,4,0x6fe0ddc2421505⟩,
⟨5471,0x337424b04c0184042011,6,0x2320386071a0dfc2778fe5⟩,
⟨2094,0x3647a9d12584001e20eb064830413009003c0184052021,21,0x4f4091600cc24c849e09040ddcaaf8054002232b84170e6b2a104c609b1152d2a4c13bc7f28f4d⟩,
⟨5472,0xdebe74734424b08003e41e20eb064826012006101800a4040005,38,0xaa9954629ca1944a6c8714250c230405192400a1c2cc058b811e176603742620034093c03b41bb84842a0a306c8e11316263a4d889c484ef1fca5468a8b131924a40150a841318⟩,
⟨5474,0x6f5c4961dc0e606301f80eb07003501a00cd04f82601200440120044010005,13,0x69003828c074480c8201e4048829913126264984a841318⟩,
⟨5439,0x6f5f5939a30e006f834018c08003e41e20eb0680324182098048021c0c20590200090022008,43,0x2b4c0178b231460120474b8fec1dbc131049b05092a7e15f0ab111d5242026c08d591a01b442c5c97c931324c24c6098e84ef1fca2e904a211b20022521ca4994e529b25278a5a91f829e053609431252⟩,
⟨5474,0x1bd7d64892c2000f907883ac1a00c9060826010e07d0308160052020,25,0x403018e2b7463189b015a646ac8d00da216464918240847601bc39ac98c131d26c446c8008949329ca53649431252⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨5439,0x1b23d64e68c3801be0d006302000f107583401920c104c024010e0780308100052020,30,0x27a05090ac4131024103772a7e558863514f029b04a1898e952d2a4c13bc7f2925218f0549498a95192a284c7008a005400222510a841318⟩,
⟨1427,0x1b23ce884001d60780380184090040,49,0x6903c20ddc2410a3b01ba48e49200ab22a7e558002a0011195c5210a30143128fc54dc41705930d543c5486e082d24a454684ee1516127c4c6473593162a104c6061993552a5a549863c1525262a5464a8a131c02902e904a20f4d⟩,
⟨2094,0x4620f906d03601920c105d026c132087,3,0x54c0a9d944e⟩,
⟨5439,0xd91ea773a024b08003c41d60c906082c40f0061,45,0x1541136046ac6d114e5292653649431240101813100621538090820b8a9b839906ee3c548d911c2262c54987f28ba416462cc465780121e985414a838e6b24a44918a8d0c782a4a4c54a8c951426384b3498e8f4d⟩,
⟨5472,0x23008003e41e20eb06d03601920b8,11,0x49008c312871e76537098a931326284c589290f4d⟩,
⟨5474,0x8003e41e20eb06d03601920c0058826c132087,22,0x6e60f731ab833888c30ee224803bbcaa4953028e451b0a2714482ac033d87e091312298470898b1252⟩,
⟨2959,0x3647a6fce804001e20eb03c0184090040,40,0x29b4539894315532480200440615382ac422d4a9f9246171e4948a8d09dc2a2c44c48a611c2262c4c74a930c782a4a4c54a8c951426383f94966954c128832bc0090f4c2a0a541c7358f4d⟩,
⟨5439,0x69bb48197611804a022010007c83c41d60e806d02e013209001800a4040008,22,0x392865900d008840f086d1156420149438f3b1e605370898931526264c501bb811400243d307358f4d⟩,
⟨5439,0x6a774dda40cd1092c25011008003e41e20eb074036818209904800c0052020,38,0xec95351fee019ca5190621fcc1510a718cfb19dc3dd823c8d7508f6353c7e892981aec54eca42144e289054fc8e1131d1fca32bc0090f4c1cd646c826c951a04d20ddca828f4d⟩,
⟨5475,0xdebe5d83380e005e028013a09404802000c205e02800c0040008,7,0x39dc5a303050bca07849aa93e5⟩,
⟨5476,0x4cc24b07d01840a2011,4,0x147a29ec1e503cc⟩,
⟨5439,0x6a774dd9d012584a022010007c83c41d60c105882640c2030,33,0x7250ea601a019b01e100ee559040606d1044408b85ff953f073209a408a03770d563c5486e113122984c5896680121e985414a838e6b118055308e10f4d⟩,
⟨5439,0x6c8f53ba6ece804001d609903c01c00c2040,48,0xe4a1d4c034033603c201dcab2080c04441b4413480a107320ddc08a15520d5644205ff882d2a7e44c48a6131618664d549c4952d2a4c31e0a9293152a32545098e014800243d30a8295071cd6250498d88c02a9825108e10f4d⟩,
⟨5439,0x1b2308003ac1320780380184090040,27,0x20b8ab00fcb13b654fc8e10fe5259a25106578f4c2a0a541c73591b212822e3c2c98c33263631e0a9293152a32545098e0f4d⟩,
⟨5458,0x6f5f4dd9d012583c41d60c105882600c2030,28,0xa5c019c0f281e100ee559006e849e00a80ddc3558f1521b84c58a84131826aa4d8827780c400243d30a828e6b09361210a838f4d⟩,
⟨1427,0xd9184001d60780380184090040,35,0x1310078951a0d56276c8841252105a5548242153f12822e3c0090f4c2a0a2cc4a8385931cd64c6c98e8c3326c454b4a930c782a4a4c54a8c9514263805204a20f4d⟩,
⟨2959,0x1ac9ce865d849610107c83c41d60c905882640c2021,43,0x3a64a998e9c19ba482095392981b6a369468c1186101850ec845142d1c003688aa18f0c288c5110a4b03771bb454c01cc861a2262470897c93151fca4c388b61246259a4c747e08cf6195e3d307358f4d⟩,
⟨5439,0x1b24d4e87202c00e807003681b00d0064822010e08003f81f40c2020,13,0x5e5149a28f851d920825302a186d28a791c0033a46d1151a⟩,
⟨5477,0x35019807403601700b70548264110087,4,0x1ee637306710d5c⟩,
⟨5478,0xce809984960fa008803c01a005,6,0x1940a7b0a5c28f40338069⟩,
⟨2959,0x353b9d0cbb092c2c011c08804041f20f1075832416209903f81f40c2030,52,0x14de29e45c903280a8814b8161004f03c255981a400772ac84618ab28ee206ee3bbca51953028e451b0a27144829225258a9f8b8f19ec3f04898914c23844c5098b12611fca2e9065191f9261c541c8b612462a344b3498e8caf00243d307358f4d⟩,
⟨1427,0x6c8c1d60780380184090040,55,0x55980f181e12ac801301bb86a401bc2030262049b2a7012105c78012116a54687a6154c1662541c4ee1516105a327864d093d127c25049871329265047e42c991c21cd64c5898d931d18664d549b1136f27ca54b4a930c782a4a4c54a8c9514263805204a20f4d⟩,
⟨5479,0x33759771258184042011,5,0x4f4070c0e342778fe5⟩,
⟨5480,0x1a6f12584a00d406801c00c0052008,4,0x176618d8120822e⟩,
⟨5481,0x34859d108803c41820b103081240600270100044014008,8,0xd01c4c00003360356078c0ed03c5⟩,
⟨5482,0x11804001f20f2074036816e099,4,0x1e763cc07e08f4d⟩,
⟨5481,0xd91e7472ec0f107582c41320780308124080030,63,0x3f987b6144e20863ca8a7a0937267231a864d05120c1e55a429508c10a1214382b10b3013e627c81bb91c226264c5898c135528303f947e091f918f0549498a95192a284c70a8d15161e2a229845802220c782030aa306d12ad0096815104ef0dd0545c98c8944271254b4a930c1b0d54437049f0f4d⟩,
⟨5483,0x4cc24b07d01840a2049,4,0x14f628f44f089df⟩,
⟨5484,0xcdd65dc49605b,5,0x4f40a1215882778fe5⟩,
⟨5481,0x6c8f3a20f107582c41320780308124080030,30,0xe3000004a8049c4f9956c2ad655a440602220da218f0ab4025a0dd01aa886e0c1b262c4c609c493b52a5a549815104ef128824f8a8b9319⟩,
⟨74,0x1b23ce883c41d609903c01a00c204902000c0052005,36,0xa2431a8aa594f42a8801280939418141a3f048fc893e18f0549498a95192a284c70ab488a611605518ab5880c0da255a012d02a209de4c649c4952d2a4c306c4a21316⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨74,0xd91e7441d609903c01c00c2040,49,0x15472a7431a8965944b28fe552ca7a0f4c195632a4657001200220128aa306d12ad00968355110817fe20b4ab491f9127c4c6460d91c21cd64c60619938927ca54b4a930148054413bc4a205931f8231e0a9293152a32545098e0f4d⟩,
⟨347,0x6c8f3a024b075830413209003c0184092030,39,0x558caa583311c5e38c48c3052e1ed8056c7d8101c2acc019c02181e303c201381cc83c506ee4c589aa952d2a4c13bc5d20fc118f0549498a95192a284c700090f4c2a0a541c7358f4d⟩,
⟨347,0xd9183ac18209903c01c00c2040,65,0x18b29b2343c8af857e1ab855382a688011018151033706d102ac088811715510228096835588c02a8444205ff882d19de3c1078a815b23f244c48a611c226264c5098b0c33271254b4a930148054413bc50685931f8231e0a9293152a32545098e12cd166255304a20caf002600487a615052a0e01287358f4d⟩,
⟨5444,0x3647a6f12583ac0c205a02480c0052005,15,0x2030368956b2ad0049c12d06e818364c589c4952d2a4c0a882779517⟩,
⟨5451,0x1a40ce8092c2200eb0480184092030,20,0x64c1d4c297072500ce01a00f181e1009c0e641e28377226245300090f4c2a0a541c7358f4d⟩,
⟨74,0x6c8c1d609903c01c00c2040,35,0x55089870bff105a1a90aa59544116a25040ad80121e985414aa60b312a0e01288e10e6b263630cc9aa952d2a4c31e0a9293152a32545098e0148128828342c98f4d⟩,
⟨347,0x6c8f3a224b07883ac1820b104c0160092030,23,0x27c8241080c093c1b44ab4025a0dd01aa878a90dc1836542098c13892a5a549815104ef2a2e5468a8b1319⟩,
⟨347,0x6c8f3a20eb03c01c00c2040,38,0x90f4c2a88120823b049e2ad00968355110817fe20b40ad8b10127c4c6460d8e6b2a104c6061993892a5a549863c1525262a5464a8a131c02900a882778944141a164c0250f4d⟩,
⟨5457,0x67404cc24b08803e81200500180080010005,6,0xab301e303c20ddca829507⟩,
⟨5481,0x6c8c1d60c103c01c00c2040,42,0x355954222102ffc4168f1523f230cc63c1525262a5464a8a131c141a0378aa8956b101807389b104b600243d30a828e6b04b0164c15104ef09361210a83804a02b625100a413552a5a549898b0f4d⟩,
⟨74,0x36460eb03c01c00c2040,46,0xaa1130e17fe20b435208b5128255a4aa8956b1018037800901ce04b012d824d8f4c09085414aa6150702b601285068593054413bc4a211c21cd64c5898d8c3326aa4d88a96952618f0549498a95192a284c700a40f4d⟩,
⟨347,0x6eaf2ec0f907883ac1d00d806002e01620900308104060029,14,0x8d59339265053942df946f07283b881bb91312298259838406db⟩,
⟨1427,0x8003e41e20eb0680324132087,6,0xa6d1446250c55249290fc1⟩,
⟨347,0x3757ac9cbb092c1f20f107583241620990308104060029,33,0x1543292c2030a9808290ede142830d0c9e0b7e326899493280b263c600ad86db23844c609d1952d12cc13bc7f2898d24a43f047e58cf6195e3d307358f4d⟩,
⟨2093,0x353a24b08e04402000f907883ac1920b104c821c0c204101f80c0022005,15,0x13cc07f8330147601dc91c8ab20b26558898c04ef1fca26347e58394⟩,
⟨347,0x1babce8e5d84960f907883ac1920b104c8184082030,39,0x51cc3fc14671ee855946e607f11ab8362caa308140b7e4ca041689150b8c0e501bb8f0c0d54056c67b0012195e3d30735935526de4e8ca9689662a34545898c898d24a43f047e58f4d⟩,
⟨2093,0x2000f907883ac1b40c906002c4136099,7,0x32b8ab015621cd63f047e58f4d⟩,
⟨347,0xdd5e7444960f907883ac1920b104c8184082030,34,0x17d08e505841c5045804100ebc16fc2e305630a9e13d02c308ee193c32689949328105a230496588dc02b6470898c136f27465060a968966263213bc7f2898d⟩,
⟨5442,0x1bd7d2167441d60c004c024010004101800a4040005,11,0x1c5039a865c0b70048036d950826304e242e313a3⟩,
⟨5449,0x37579d112584001f20f1075832410004101c00c0040011,28,0x9e649181c711ea0e28474039a855711ee4ce42dc05bf26264c5898c131d2a34545898c8fe5118214302e3098d274654b427791c2⟩,
⟨5442,0x6eaf3a397612584001f20f107583241300900400104060020,36,0x29ce5254aa9954324804918aa3080c09022050254154919f01aa8aa10377262c4c6098e951a2a2c4c6492908c10a1817184c693a32a5a13bc8e10caf00243d307358f4d⟩,
⟨5449,0x6eaf3a397612584001f20f107583241620980400104060020,19,0x474047b93390b7016fca7806db29b01aa89430f0c1e3055089899316274654b44c69252⟩,
⟨5449,0xdd5e7472ec24b07c83c41d60c90588184082030,32,0xdc0b0838a04640ebc165c2540410193c16fc64d1329265055240090f4c1cd64dbc7f288c10a1817182ff015b263026349d1952d12cc13bc8e10f4d⟩,
⟨347,0x6eaf3a224b07c83c41d60c90588184082030,26,0x8e811ea11ee4ce499405b80b7e12a09230482259655242ff015b26264c5898e950826304e8ca9689662a34545898c898d⟩,
⟨5440,0xd64892c2000f907883ac1c00c906002c0132087,16,0x1dc0518071994dc20a640b078f0fbd22c255002c98e6b24a43f047e58f4d⟩,
⟨5440,0xdd5e7444960f907883ac1920990438184082030,36,0xc3416fc6ea86db1ac41aa87000d9c29265120a6c94dc22b4556064f0c9a26524ca0aa00cf626264c5098c13e52a5a2598a8d1516263213bc7f2898d174849480ad8fcb⟩,
⟨5449,0x6eaf53a24b0f803e41e20eb06482c00c2041,17,0x1558193c3268994932822b44588989931426304f94a96896609de3f945d21252⟩,
⟨5474,0x6eac3f810007c83ac18008002080e0060020,9,0x11d011ee4ce42dc05bf26264c589d1952d⟩,
⟨5442,0x37579d1cbb092c44a1fc08003e41e20eb06482c01300870400104060020,16,0x248c37d024086aa09501b6cab10cf12a844c6098e951a2a2c4c644c69252⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨5481,0x6eaf3a224b08083e41e20eb0648184082030,34,0x9230d9c09021aa8aac04a80db632782df8c9a26524ca098e93e52a5a2598a8d04ef1fca26345d2125229b217f8aa00cae29b855240ad9516263239ac98c0f4d⟩,
⟨347,0x37579d112583e41e20eb0648184082030,22,0x24104a82a845588ab485fe2a8053c065714d829b25370aa4815b1cd6542098c09662a2c4c644c68f4d⟩,
⟨5440,0xdbf6c8c1d604902080c0052005,5,0x1240dd04e24a969526⟩,
⟨5442,0xd91e7472ec0f10758300162061024810406001b,27,0x1c5046080680a180ce00f085c600ee01381ca03c506ee3c30355154000243d308e10e6b26aa4e8ca96952612cc545c98c8f4d⟩,
⟨5481,0x33759771258184082021,5,0x4f40b02153c2778fe5⟩,
⟨5485,0xd91e9bc4960eb0248104060029,11,0x55a012d06e80db6306c9c4952d2a4c545c15104ef⟩,
⟨5486,0xd4ee5dc2c00f107583801a209b04001840b405802480fc04001b,15,0x29e493385da14762af42ad855d09e8141c2f085e215644c6098e951a⟩,
⟨5487,0x1babce8892c2000f907883ac1d00da06803200c2041,2,0x943154f⟩,
⟨5486,0x6eaf3a397712583e41e20eb0740184082030,33,0x5e10ac655ac27a080c0b2e205064f05bf19344ca4994156f2adc1718ab489f32ad84b2c98b131827464f94a9689662a2c13bc7f2898d174827700ad9319⟩,
⟨5455,0xdd5e74449610007c83c41d60b00548184082030,33,0xd8b2a8c37a840a0cf52ac4120428514f028d8553ca6c14dc22c24c604b30fe5131a32bc10000121e9855b88840e6b13b8056c98c82a209de4d88a968f4d⟩,
⟨5487,0xce8892c1e20eb07402c01520a004c824410e036,9,0x14d922b435b0aa7154610184c4c98a1316⟩,
⟨5488,0x50018007f03e810406e030,3,0x1dbc4148814⟩,
⟨5487,0xce8e5d84960f107583a01600a9030810406c021,10,0x1bb956f072817f830d1318195e3d307358f4d⟩,
⟨347,0x1b23ce8892c1f20f10758184082030,34,0x57295480bc227cc2f2156f2ad62030ab80c9e19344ca4994154f2a8455b888406aa2ada27700ad8ba4131a13bc98b131d27464f94a96952612cc5468a8b1319⟩,
⟨5442,0x1babd4e83e41e20eb06483040c204402080f80700300120044010005,19,0x48e451d928700d2536800e14f2082247e02db05bb26264c509d1952d12cc47e49290394⟩,
⟨5442,0x1babce8e5d81f20f107583241820b103c0184082030,41,0xc6711d4551846508c90b622304389865c11da55084d58bc601462f205d982350228028802680a8072800481bb8f4c18364708735938927465060a9689662a34545898c8f150db61aa886e0f4d⟩,
⟨1533,0xcbb83e41e20eb06483041780a00480184082021,20,0x2ac03d4c7188d4b195e3f2c7b60376090417f41ca04961cd65418a841318236447e49290f4d⟩,
⟨3923,0x3647a9d11803c41d60c906081e00c2020,14,0x91f12872a6e5370989931423f2494863c1525262a5464a8a131c⟩,
⟨1533,0x36479d107883ac1920b103c0184082030,54,0xa780c6a29b025809430bc6179008d89200bb31614095806e80ed01bc120808a005b11d0004465714481ea617f4aa106aa1e2a43704c2097e183639ac98b150826304d889c494182a5a54984b31516263247e48f8015b24a431e0a9293152a32545098e0f4d⟩,
⟨5431,0x19760e406401e20eb07403241600980438184082021,12,0x2ce34e023603770a9e0e5024b061a2a104c604b30011⟩,
⟨5442,0x1bd7ce8e5d81d609804802000fa04101f80c0052005,22,0x46088ca0e2823a80518bc617902ecc33400a80cb80ddc0900c1b2384542098c138928304c6436d88ee⟩,
⟨5455,0x375624a07c83c41d60c905f02c014009103080c0052020,27,0xad806e80c8060a4b8480e0d021a744168a8413182a5a46c8a1e949329b20044a9e0cae29b845849290e6b23f247c078f0f4d⟩,
⟨5431,0x1babce8e5d84940f907883ac1920b003e8184082030,36,0xaf812102c280dd10184b847818eff2a9e550848a85bb2a6e4c609d1952d12cc50f4a4994d90db61aa879b80112a7832b8a6e0e6b23f053c0a6c116124a447e48f80f4d⟩,
⟨1533,0x1b23ce883c41d60c903c0184082030,49,0xbc612b608d85d984c404ac03b406f0496090454dc08a0c6a2a780044a7802aa195c1aa8a6c14d729b83cdc8b085fd24a4306c735931d2a104c609b11389283054b4a93151a2a2c4c648fc91f002b631e0a9293152a32545098e0f4d⟩,
⟨5431,0x36479d107883ac1820b10308124082030,28,0x66814f026807280f141bb00122a801ba036d86aa1e2a437073592f926065418a84131826aa4e24a9695262a1c545c98c8f4d⟩,
⟨3891,0x36479d1cbb03c41d60780308104060021,40,0x1e6642706fa0e360af85364a6e155c19e043a088406aa2a80004865783771e9839ac98c15172a3454588d911f92a6e27702fe931923e0056c63c1525262a5464a8a131c0c340e502c08f4d⟩,
⟨5442,0x49410007883ac1780b804f8264020004,16,0x20903be078d147f29b80dd86548cae0024004473595062a104c608f80f4d⟩,
⟨3891,0x1b23ce883c41d60780308104060021,37,0x14dc21d038c4355016b2a8055087b6101c0af8150824115051e6616042a78394092c186873595082630545c8d911f923e0056c63c1525262a5464a8a131c13b817f498c8f4d⟩,
⟨2535,0x1b23ce8e5d81e20eb03c0184082030,65,0xe841e440ddc9030a3b060a025495100ff0584158c4f3846c01904ab0aab816b235e46ac63510a329e05278a7294871c6c5360a6c94dc21d0442035515400400004865782ac1e9839ac97c93132a104c609b1136f2a5a5498a8b1517236447e4a9b89dc0bfa4c648f8015b18f0549498a95192a284c707998f4d⟩,
⟨5442,0xda96c8c1d606802801240700300148080022004,10,0x19a053c09a097c930326aa4e24a969526⟩,
⟨5442,0x6dfb6a5b23d4e84001e20eb06082c00c204902080c0052020,31,0x2af42ee85d90bb428ec53c8f221e483c681bb154215644578a6e0cae00240044aa006e80db639ac98e95062a104c609f2952d2a4c2598a8d0f4d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨347,0xd91e7441e20eb03c0184082030,43,0x555c24111ab0400428c00894e5055438d865714d929ae537087411080d5455084f38f332a6e27702fe91f9236447c00ad95172a2c4c64a870e6b2a104c609b1152d2a4c31e0a9293152a32545098e0f4d⟩,
⟨1533,0x6f5f649ac9ce8092c10006102080c0032005,10,0x1ea044b0988031025413622746541c3000b31⟩,
⟨2535,0xdd5e9bf3a024b07c83c41d60b10308120082030,26,0x5c78c9e19344ca4994082d090817f4a8d09dc2a2c4c749aa936f27ca54b44b300121e985414a838e6b1fca26349668f4d⟩,
⟨2959,0x6eaf34410007c83c41d60da064830016209b0308104060020,16,0x23d44ce4ab105bf0950051c242082d26c454b44b300121e9854147358f4d⟩,
⟨3891,0x1babd20674049610107c83c41620800308104060005,20,0x12a158c1bb852e0d48165c36d8c9e0b7e3268994932826de5414a8385c60c0026349d1952d⟩,
⟨4586,0x69033a024b075810407e03d,8,0xea6160c392852e0e6a155c898914c⟩,
⟨2535,0x6eaf3a024b07c83c41d60b10308120082030,46,0x67107f328d851e0ab50d5c1b1633d488408050d56205036d85b823d412102fe951a13b62e3c79988c013ce44c48a611c2262a4c7098e8caf00243d30a8295071cd63f94966954c122a1718300098d274654b44b30f4d⟩,
⟨1533,0x6eaf4df9d012583e41e20eb0308120082030,37,0xcf62a7e5560a498484193c3268a6c92460bfa4c3899493282a9254684ee09e62a2c4c6098e936227ca54b44b30caf00243d30a8295071cd613bc7f28ba4259a18004f38f4d⟩,
⟨1533,0x37579d012583e41e20eb0308120082030,36,0x28d83cc06f507f01ab8362c67a9108100a1210355881409501b6c2dc11ea118017f44f391c2262a32bc7a615052a0e39ac966954c122a1718300098d274654b44b30f4d⟩,
⟨1500,0xdd5e9bf3a024b08003e41d60610248104070030,46,0x3a485dc0b061630a7294480e4a14b8a7894ef29e81cd42ab95620b7044c48a60ba416461718300098d27462304aa611c20908080015613622a5a55544f98b3100243d30a8295071cd613bc966951a2a2c259898e8f4d⟩,
⟨2534,0x69bf3a026612585801d6080030812407e020,19,0x29ec2ed0a3d157a156c2ae852e0a0e17842f1156b262c4c742778ba413e62cc4a8d1516⟩,
⟨1500,0x3757a6fce8092c1f20f10758184082030,14,0x99405dc0b7e205040609e627ca1718300098d274654b44b305fd⟩,
⟨1500,0x1babce8092c1f20f10758184082030,35,0x54c888406a40d561b6c2dc0ef623d4552c3bd08c00bb812101000a0d0bfa1718aa60600259a26348e1135526c44e8ca968966055832bc0090f4c2a0a541c7358f4d⟩,
⟨1533,0x1babce803e41e20eb0308104060021,29,0x105b209038c80b58d221e2a15f83b7054406ee12102c085fa0a9e0e5024d85f50c3432bc0090f4c2a0a541c73591b223f247c02ee0f4d⟩,
⟨2534,0x4001fa0f907583a01b00c1,6,0xa7294f1235647e099c91b2⟩,
⟨2535,0x3757a9dcd109283300f907883ac1920b10308104060020,41,0xa30016428eca4f0069060a53600ed1286153c4900970845b0b76279801904a80098051c242014306ee23a078a897e26264c58930935526c44dbca968caf00243d30a828e6b23f247c09290f4d⟩,
⟨1490,0x1b23d3783c41d60780308120082030,61,0xc9e256823845618b26098212f8262028c20b4475463188ed122a4ad88d591a019341748a7289e6018812a0a6c814709084584a9e09e728903d4c92909dc263a4d88a0c152d12cc0ab065780121e985414a838e6b236447e48f805dc0bfa056c63c1525262a5464a8a131c2a4c5468a8b0f4d⟩,
⟨1490,0xd91e9bc1e20eb03c0184082030,53,0x9f32abc17840590b4629f439dc7188e2f02d63db01828a3b00860768050004e078a0ddc78a898412fc12104fc82000ba454589aa936226de4f94a968966055800487a615052a0e39ac8d911f923e017702fe815b18f0549498a95192a284c70a930f4d⟩,
⟨2535,0x6eac1f20f107583a01920c104c821c0c204101c00c004e020,10,0x3329186101816ec92009e60b263f2c98b11f9⟩,
⟨2553,0x1babcd104001f20eb07403040c204101f00e0060020,13,0x16b0a8827982a985bb274654b44b300121e9854147358f4d⟩,
⟨2959,0xdebeb274dc0eb06082000f0070024010407e0300148080022005,29,0xc6711d4201446508c90b6223003a9872501462f185e409d218aa306c898914c23844e8ca0c00a8046a045002688ed0cb802889c486db⟩,
⟨2535,0x6c8c1d60b103c01c00c2048,58,0x5e3095e13a432681fc8b0a13cc03740620143028e12104f389db2a342e3c47689f917fe08d4051004d0150045036d83770d563c5486e0c1b26c44e24a0c152d12cc32bc0090f4c2a0a541c73591f923e017702fe815b18f0549498a95192a284c70a9305d2009405206198f4d⟩,
⟨3891,0xd9183ac1920780380184090038,53,0xbc612bc274811b0c9a16140fe408a09e604ac037407680de018823b43558147090827e479b953c24a4306c9b11389283054b44b302ac195e00487a615052a0e39ac8fc91f00bb817f40ad8c782a4a4c54a8c9514263854982e9004a029030cc4f38f4d⟩,
⟨3923,0x19a212503e41e20eb07403201600a004c81e0090041,23,0x5104ea0b172a5e5394a2412ad25445364a6e153222c232bc0090f4c2a0a39ac8fc91f02a34276c98e0f4d⟩,
⟨3923,0x34dd9d012505002500f907883ac1900b004c81e00c204802080e0060020,32,0xe6a1c942db07530cca19444601186101816d49708d2206ee047405406ab22102ffc7a98771226245308e10966195e00487a615052a0e39ac8f80f4d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨2959,0xd9183ac1d00780380184090038,57,0x3dd06b405c45850b8f04ac0374084011420b41a748ea91ab29ca536448a916113f24dbc4b302ac002646c88fc91f02a34276c0a39362018812107a98f3313ce17482fe85dc18f0549498a95192a284c709d193892a5a54980090f4c2a0a541c0ad804a029030cc7358f4d⟩,
⟨2959,0x6c8c1d60780380184090038,35,0x8d812b01140d5644205ff8b8f09083d4c7999389274654b415600121e985414a838e6b0bb817f40ad8c782a4a4c54a8c9514263854982e9004a029030cc4f38f4d⟩,
⟨2535,0x36460eb03c01c00c2048,33,0xdf429b233d4aab90e82210121035584a80db62e3c4f38caf1e985414a838e6b23f247c02ee015b2a4c31e0a9293152a32545098e05d2009405206198f4d⟩,
⟨2959,0x1b23d3766881f20f107583041620610248104060020,31,0x23b41fa006d13f21f5462481da17fe311c1e2812402280968aa006db06ee1aac78a90dc262a4d549c4952d2a4c0ab00090f4c2a0a39ac8fc8f4d⟩,
⟨3891,0x36460f107583a00f00610248104070030,47,0x311c4b095400ac61aac2a20e3618d440708e9109c29e04168a6c14dc122a45844fc91b223f22e3c2e905fd23e01dc49d185dc18f0549498a95192a284c704b304840400004873582ac1e9854149b1152d2a4c541c0ad8f4d⟩,
⟨3923,0x34dc12807c83c41d60e90248104060005,4,0xd5604908840bff⟩,
⟨74,0x1b2307581e00e0061,40,0x1be833d4aab86ab0db6536479991611ea62e3c242020013ce17482fe91f923e017700090caf05583d30a82950702b601280a40c781cd64c54a8c9514263854946199362271254b4a930f4d⟩,
⟨328,0x3757a6fce8892c3e210007583041600a004c81e40c2048,33,0x12d710c2400c5c611822a8c3f184ec8b171934336871891d21eec41787e00cf626064c5098b131d19003f944ee1448290832b8a6e0e6b29ba53d4a6b8f4d⟩,
⟨347,0x334424b0e406401e20eb07403241600980438184042005,7,0x5b02a20d3809165568242061a⟩,
⟨1490,0x334624b11883c41d60c906082800b6010,14,0x6878dc30af80dd01bb85092ad84c602778fe5287a32b87358f4d⟩,
⟨1500,0xf884001fa0eb06082c0140040,10,0x8db092e23a04748989931629085370a7814d8⟩,
⟨1533,0x24b11884001d00c105802a414008a,6,0x84e105e1c6c438ca420f4d⟩,
⟨1490,0xd91e9bf3a224b08003c41d60e806082c01000790308120042005,25,0x6f40ba41c140ad955f0d54052060d92f926064c60a9309dc2a54545ca1e8cae292653642fe94dc22c218687358f4d⟩,
⟨347,0x3647a6f08003c41d60e806082c00f20610240100042005,26,0x69c837713b2056ca828399259a541c2e90b8c19341770a498cae287a536ca6c94dc22c239ac98e9526128818684ee0f4d⟩,
⟨1490,0x3647a6f08003c41d60c105801e40c204802000e0042005,25,0x14808ec2cc445104d618bc2e3064d05dc22be48fc5ff815b26264c5098c131d281654b4a9309440c342770a8d1516⟩,
⟨2535,0x6f5f4de0eb04001fc0fa0790308168070005,17,0x403018e26ac5728abd17662be844a88a011442c1060d931d28165468a8b0c5e⟩,
⟨1490,0x1b23d3783c41d60c103c818409004001c00c4042005,15,0x556c59889e7193c32688fd91fa19461748a96952609de3f944a207bc⟩,
⟨2959,0x34de24b07883ac1920b003c8184042004,26,0x35506f4194643c85ff915f22b43c781bb15072ace55b0a8294dc1e9832b80090011183639ac98993142a0c542098c0f4d⟩,
⟨3891,0xd91e9bc2000f107583401820b805801e40c204802000a0042018,20,0x1c6227647bb048420bc4b34a8394840d545370879115e02b639ac98e861a171e27704a20f4d⟩,
⟨5431,0x67441e20eb06482c006c028,15,0x32b8a6e0d8b22b43cd887915460d5439ac98993142480203098b0f4d⟩,
⟨1490,0x6c8f4de0f107583040f20610240100062021,60,0x1aba2bb423e8afa288a2bf8a1d0bff19a8550ca77149619b832bc4ec837406ee3d3059184842a0a0e6496695072a6e2c102890c9e193447ec8fd0ca31e66490040604a9102a1b7045908b0114c17485c7951a13b854588e10e6b262c4c74a0594182a5a54982778fe512881ef030d0f4d⟩,
⟨2959,0x19d011884001e20eb06082c0140099048821c080005,20,0x2a9c34088c30e9c02d8551c66b0cdc290850c4a27143d2262470898b0fe5259a25107e00cef⟩,
⟨3891,0x19d008003e01e20eb06082c0140099048821c080005,22,0xaa39481289635b08c310c72a9c3c788b1115f29b853285c791c225f24c0c9899314262c4b344a20fc0⟩,
⟨5439,0x7883ac1d00da06482e01600a004d8264122087,12,0x1e5a3370a6c14dc22b43c788e1131526264c506778f4d⟩,
⟨2624,0xdebec9353a0f1070034412207d03c81840b4005,9,0xa40157a29e40b08a3b1e483c889f2951a⟩,
⟨2624,0x1bd7ce8092c1e20eb07402e01600a004c824410e07d03c8184090005,25,0xe9c02d8340866b0cdc287850b4a6e14db29b0456852009db2a7e44c48e1131326284c7098e8fe517484b345988cef⟩,
⟨5442,0x1a6e133092c2f010107883ac1d20c906082dc1600a004c82440f2074,26,0xa1d8cd4288c53b86b80cdc162e226836e06ab21e447087f292cd26323f006778caf1e984444898914c1cd6328c5ff8f4d⟩,
⟨1490,0x36460f107583040f20610240100062021,50,0x66a143a29dc35b069086ab0db82288a8d09db2a842014406086825242ffc5200c5e193447ec8fd0ca31e6633bc7e00012195e12101bb8f4c07321268598950722224c642e91131229839ac98e131d281654b4a930c8012881ef030d0f4d⟩,
⟨1178,0x1b2307883ac0f20610240100062021,46,0x3a987280d5e19ec37a0bff194645688af94dc1a4634c8a880fc8195e22d42420f1e2a340ddc7a603990934553059892cd2a0e2770a8b093d127c25042e9061a183644c48a611c21cd64c4c98a131b263a25103de0f4d⟩,
⟨1490,0x4700fa0610100074022005,3,0x19c16100c5⟩,
⟨5449,0x1babce8892c3e2100075830416009903c8184090020,41,0x118223224b5c8ee03900a5417485c60c9a06ee2c10802900325964ab4598153b1de805208e1130326264c5098b131826de54b46400fe526325138a6e94f529ae53c0a6c0011195c53707358f4d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨5455,0x1b23ce887c42000eb07403041600a004c01e40c2040,21,0x47609ac1bd03828b8c0d5432682fe85dc183639ac97c93032630502ca9695261288543898c94dc⟩,
⟨5461,0x36479d1cd103ac1920c105082600e006102000c4040005,29,0x55d08062b8855a856227140d68221953706c8015402603d401bc07ec26584a9018812107358c3326c454b4a93004a12881ef0627950e⟩,
⟨5464,0xd91e7441d608003c81840b4029,7,0x1bd03828c1b25f24c0ca871319⟩,
⟨5468,0x1b23ce8892c2000f107583a01920c1058028413009004001e40c2018,32,0x2ce550c9200ede230c41086c5909c19f038dc71b10e30d54556098b0ba42a34545898c94602908524ca6c8011195c53708b08e6b08ec120498c0f4d⟩,
⟨5474,0x1bab12587f83f81a008003ac14209804802040f2061,12,0x1dbc3fb07fa92d0193c32685c68b8c26264c587f28ba4⟩,
⟨5468,0xd91e74449610007883ac1d00c906082c014209803c8184040011,22,0xfd804c099612a4062155c2ac40f489b1152d2a4c5180a7a94d729e053600088cae29b845847358f4d⟩,
⟨5485,0x12586681d60c10508260030010,10,0x7f30eff1dfa0ddc24104812384542098c0fe5⟩,
⟨5461,0x6c8f3a210007583a01820700308120080031,35,0x41082be109c07ac38d887195370d54037826580c42ada5570aaa954f2a9200446571484289c53708b08e6b26304d88a96952612881ef024d004a1866277098c8f4d⟩,
⟨5486,0x6c8f3a224b08083c41d60c906081e40c2031,14,0xa9b88642ab02c10aad8c9e23f647e8651952609de3f943de1319⟩,
⟨5487,0x34de24b0bc03ac13007d03c81a00c2029,6,0x23b06f409ac2e3060d9318⟩,
⟨5461,0x1b23ce883ac1820700308120080031,38,0x8210fe6236c3fb02ee11d025a040148e90c9a2ade53c0a42144e2a925360a6e06aa22bc43c891f8bff2aaa55b84ee131923844c4c98b140b2a5a54987f289440f7812680250c33⟩,
⟨5486,0x1ac911883ac1b40c9060826c132087,8,0x19b854ec7e40cf61f80470898e944e⟩,
⟨5489,0x69bf3a024b11887202300f107583a01820b003c8184090020,35,0x3a700b60d0219ac3c10aa18377050e02b492000340952203024215382adc546858209dc2a2c44c498b131d1fca4b345988caf00243d30a8295071cd650f4a188f4d⟩,
⟨5490,0x69bb3a010007c03c41d60e80608264080031,25,0x3a50d560ddc2fe8f332a7644c48a60fe5259a32bc0090f4c2a0a541c735944e29b845843de08c02a9825108e10f4d⟩,
⟨5489,0x19d008c04001e20eb07403040f20610240100062020,24,0x1e0817f41bb86ab015a037826584a9090855c8ab8949329b253708b08c8012881ef00090f4c2a0a541c7358f4d⟩,
⟨5490,0x1babd37e7402000f107583a41820b003c8184090040,31,0x3c102ee0377193402b426b04a9090855b8a6e115e247e546858209dc2a2c4d88a05952d1fca4b345988944195e00487a615052a0e39ac5ff8f4d⟩,
⟨5491,0x34dc10007583041600a004e8264080005,9,0x92f1c6405b080e0e6b263625107e00f4d⟩,
⟨5492,0x3757a6ece804001f00f107583041400990308100062020,39,0x372c7bd1445126252046ad8c9a125e15f82e9038a0a9a1510ab98cf50d560e941bb8f3322624530989931626364dbca9687bc195e00487a615052a0e39ac460154c128847087e00f4d⟩,
⟨5492,0x1babd3767402000f807883ac1820990308100062020,8,0xa9a15f82a20fb41f6055d04a21507⟩,
⟨5489,0xdd5e7402000f107583040f20610240100062020,39,0x2030aa7153822be54682ee09db1e0843c81bb8c9a0d5602b426b00de099612a424215742ae42ffcab8931326284c5898e131d26c4502ca968c8012881ef00090f4c2a0a541c7358f4d⟩,
⟨5433,0x37afa6fcd1092c1e20eb07403681820b004001fc0fa0790308168090020,21,0x156e29b812108ad04a92a7254684f389dc2a2c4c4c98a13e51fca2e9065780121e9854147358f4d⟩,
⟨5493,0x1bd7d3767401fc0f107583a01820a004c81f40f20610240100062020,38,0x6c58dea206451a8a3c892d288c510c719047902d840702d38cf50a8814b835585d2074a0ddc520113122984dbc3de0caf00243d30a8295071cd62300aa60944238413647e00f4d⟩,
⟨5493,0xdebe9bb3a00fe07883ac1d00c104c81f40f20610240100062020,14,0x2e9054406ee3ec0782157526de25100090f4c2a0a541c7358f4d⟩,
⟨5433,0xdd5e7401e20eb07403040f20610240100062020,44,0xfee1ee86c5835a100a319816102c608c41aac43208a0015a0bf01ea00de099612a406204842aea54e49b1136f281654b43de12cd1662251065780121e985414a838e6b194632788fd8c5e193447e8ab88f4d⟩,
⟨5493,0x6f5f4de0eb04001fc0fa07903401840b4005,17,0x15108062ecc55e8ae517da2be82080afe2a34279c582151618364c74a058c5e⟩,
⟨5494,0x6eaf3a024b07f03f01e20eb07482000f206102400c4040011,38,0x572951a0bca2bc04ed85a2072043c829706ab2ac817481d2913122984c5898e131d26de4f945d2080c10d02300aba8bff193c32680090f4c2a0a541c7358b312a5a55308e10f4d⟩,
⟨5442,0x69bb3a026612585e02020f107583a41820b7058028013209103c81d00c2048,24,0x19a850e8a770d6c1a421aac36e08a22a34276caa1131c263a2cc46518bff252433bc6578f4c2a0a541c7358f4d⟩,
⟨5442,0x34dd9d0133092c2f010107883ac1d20c105b82c013209103c81d00c2048,2,0x7821542⟩,
⟨5433,0xd9183ac1820700308120080031,34,0xaa103772aec2014aba8484101813584340bff2a72317864f0c9a23f647e8651957100243d30a828b312a0e5554735940b2a5a54984a207bc093401286198f4d⟩,
⟨5461,0xd6489984961c807883ac1d00da06c0324110087,3,0x550c9201316⟩,
⟨5489,0xdd5e9bf3a197612587f039019808003c41d60e804c8184090020,33,0x5d2193415108e803771ede3dd87bd0ef61b9835c06ae0fbf230c555467b09d926264c5898e936f2a5a3f944ee1507259a5468a8b0caf00243d307358f4d⟩,
⟨5494,0x3757a6fce865d849610007883ac1d00b003c8184090020,44,0x25a04a7c64d0ad30584035c2a2016c2aaa0a1c17e080c006812a40621538090855c4a78149328905360a6c94dc22c24c4c98b136226de54b44ee15072a345458591931d259a2c105988caf00243d307358f4d⟩,
⟨5495,0xd64892c3e20f107583a01b40d80648280132087,8,0x230c35c0aaa944829265364a6e0cf6⟩,
⟨5496,0x37afb24d4e83c41c00d106482000f206102d0160040005,10,0x5410abd14f205842f1123b24722ac89f2951a⟩,
⟨5497,0xd37892c39019807883ac1d00da068026410e048,15,0x3db86e612981f7e35886d291861c00555467b09d9263a2770a8d1516⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨2713,0xd9183ac1d00700308120080031,82,0x5218a360bce2a6474e129f243011786db0ad302fa343c06b854d1fcc15109ab016c271455541bb8364050e02b440603d401bc00d025480c42a701210abc949e292650c4a27143d28905360a6c94dc22b455e0651957622624708989931424c24d889f2952d2a4c3f945d207bc093430cc4ee15072a345458591931d259a2c10598893e1288250498d804a195e004c0090f4c127a54e47358f4d⟩,
⟨5498,0x3757af6d64e9004621fc08003ac1b40d8064828013609904381e40c2058,23,0x21405c60aed1934357440091d0236237546b80e3319b844c48a611c21cd64c4c98b140b2a5a512067b0f4d⟩,
⟨5499,0xd2003ac150028,7,0x1ca03a9867b0d5e44c48a61510⟩,
⟨1178,0x6c8c1d60700308120080031,46,0x8af14dc1946348c77b09d906ee042037a03a50db855ec879123f17fe2a640090caf116a2c107a6154c16624b34a8389dc127a24f84a095390934306c898914c238439ac98d931d18664d88a969526009425103de0f4d⟩,
⟨2713,0xd91e7443e210007583a01700b005001e40c2040,19,0x55602890c5e171823dc3550c9a20bc17f42ee0e6b283054b4a9304ef128824f8a4214dc⟩,
⟨2713,0xd91e7443e210007583a016009903c8184092040,20,0x2a742e3064d10052a762a647e011c226264f94a9695261fca251098c893e289c5370a7814d8⟩,
⟨2713,0x6c8f3a210007883ac1d00b003c8184092040,36,0x101821144f9156207a455b424100e60c34553c54c801129e053d46571460289c5360a6b94dc22c239aca84131826c454b4a93094413f424f85018c1b2a34545898c8f4d⟩,
⟨5433,0x6eaf3a224b08083c41d60c103c8184092031,31,0x267428a0abd15ca2eccab58afa2ab631785f6880c193c326857f086423f647e86519316263a502ca9684ef1fca2e904fd0a0318365468a8b1319⟩,
⟨5434,0x36479d112583c41d60d106082c013208003c8184092021,43,0x3f98a25904302ac35b06b50012195e0dd8ab392cb13e41aa8aa715582a8c20306330516108a2bf88e10e6b262c5418a84131827ca502ca96952609de3f945d209fa1406306ca8d1516263218685590f4d⟩,
⟨3912,0x1bab08003c41d60c806082c014009904081e40c2040,28,0x1e904aa8802923429e052c07181480290251fc9540f7a20bc24c48e90c9e19342e345c60e6b26264c586400fe5174825107e00f4d⟩,
⟨5434,0xd91e7442000f107582c01320790308124080021,23,0x431c6b694c7195c5364a6e115e2a8c54e84228f480c3439ac97c93032a4c32004a20a0d13f424f854c8f4d⟩,
⟨5500,0x6c8f53a10007883ac1820b005002640f20680308124080020,32,0x24ce49e48af8a3b147a17702ec8c9a157a2b9457a05e10bc41790ab5880c108a2bf87a4131326284c5898e93e5281654b4a930ba4128828344fd151a⟩,
⟨5501,0xd91e9bc4960eb04e02401000790308140092020,24,0xaba150855e89f215e820302f085e20bc8211457f131d2a104c609f2940b2a5a54985d209fa1406306ca8d1516⟩,
⟨5502,0x34df9760a403c41d60d104801e40b0049,18,0x53c89b424ce2ecc51d804902a802d4027001206ee3d3073595161406306c5590f4d⟩,
⟨5503,0x19bacbb892c13c09c,5,0x54d0af81508a829508⟩,
⟨5434,0x6c8f3a210007883ac16009903c8184092040,39,0x28a4744949e286226c0a6c14dc147609408af00b5009c0f14009157e06ee3d30abf8fb41f603bd0abe153a226239ac989926126304ed4a969526128827e849f151614064c6460d8f4d⟩,
⟨5500,0x37afa9dcbb092c1e20eb07003441300790340160092010,24,0x8ec096055e82501366052c53c8161147605507920f2200240ddc7a60e6b26304c749da82a209de54685590f4d⟩,
⟨5504,0x337597712582600c2021,7,0x13d0247048b090454202778fe5⟩,
⟨5505,0x6c8f3a210007883ac1600790308124080021,39,0x551caa30481108a438c26b0b8c218e3268a639484289c1770a6c94dc22bc55f0ac0155f0c34470897c93032630502ca96952619002e904a20a0d13f424f8a8b0a032632306c54c953a⟩,
⟨5500,0xdebe9bf2ec24b07883ac1c00d104c01e40b0049,7,0xf48abe157e276a54585018c1b⟩,
⟨5506,0x19bacbb892c23009803c8160092020,11,0x101827a01fb041e12a412c04822a103f9415104ef⟩,
⟨5507,0x1b23ce887c42000eb06d02e01600a003c8184092040,16,0x101c20545c615461934551c2ee11c2281654b4a9309fa127c5138a4214dc⟩,
⟨2713,0x1b23ce883c41d60790308124080031,49,0x80c108a27c8ab103d22ada560c87190c729e0531ca7a9460289c1204a6c14d929ae5370073115e002455f07a615822b0254e854c95392a34280ca8b093e2632306c73592f926064c609b1152d2a4c32005d209440f7828344fd0f4d⟩,
⟨3912,0x6c8c2000f107583041320790308124080031,26,0xabe957407320f141bb8f481e663ed02bf054d0a880558a930c8012881ef050689fa195e00487a615052a0e2a647358f4d⟩,
⟨5433,0x1bd7d926a741e20e006882440f206802d0160092005,10,0x4d98abd14f205840aa0f241e442ac89da951a⟩,
⟨5492,0x37afa9dce8092c2000f107582c01320790340184092021,26,0x74e016c19ac34086919431287a53708af153919de0ddc1cc861a22624c745d209fa166232bc0090f4c2a0a541c7358f4d⟩,
⟨5433,0x6f5f4df97607883ac1c00d103c81680b0049,11,0x54e4abf131d276a00487a60e6b2a2c280c60d8f4d⟩,
⟨5501,0x1ac9d2065d849623107582801320900340160092031,13,0xd6d2af646181d289f206ee44c48a607bc195e3d307358f4d⟩,
⟨5501,0x3593a40ce8092c4620f107583401400990340160092031,18,0xb60e9c19ac348c6810cef2afa44c43de0caf00243d30a8295071cd650f4a188f4d⟩,
⟨3912,0x364610007883ac1320790308124080031,49,0x1911b1633d44e40d5c069055ec0aa118600f40e941e289f206ee3bd8abe94dc22bc54e4aba151a1406545845a89411e90306c898914c23844c6c9da952d2a4c2e903de09fa166255304a20caf002600487a615052a0e2a647358f4d⟩,
⟨5492,0x67402300790308124032005,2,0x73049b⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨5501,0x6c8f34424b08083c41d60c104c81e40c2049,34,0x5050afe188e2d3c62588e61530158c2ac0c5e193c32682a211fb23f4055898a93e528165060a969526174800487a615051cd655ac4060845194627e898b0f4d⟩,
⟨1178,0x36460eb0380184080031,57,0xcd5287405846b60abd19de3bd8abd89c413e4055037a0afe2a342004a9c8a032a2c22d44a0957d2ad620304228ca31e901210aba0012195e3d30a82954c1662541c54c89fa09341ef060d913122984708735931626364c746199362276a502ca96952600942e904a20f4d⟩,
⟨2713,0x1b23ce8892c2000f107583241820b104c81e40c2030,49,0x40315a6318c5a311c823a04b408e90c9a29e82e3002a804f2adc55605820b23002432bcab612cb06ec0ddc13495680e0a1b703550f1521b8306c73592f926064c4c98b131d2a0c542098c13892a5a54987f2950e2a34545898c8f4d⟩,
⟨3912,0x3e010007883ac1920b0,5,0x123f22c4457c9899314⟩,
⟨328,0x1babd37e7444961f108003ac1820b004c81e40c2048,3,0x1868aa48148⟩,
⟨328,0xd91e74449610007883ac18209903c8184090030,6,0xa40f48153254984ee1319⟩,
⟨2713,0x36479d112583c41d60c105882600f2030,23,0x481bb005404d255a038286dc0d543c5486e0c1b1cd64be498195062a104c609c4952d2a4c543898c8f4d⟩,
⟨5449,0x69bf37424b04c01e40c2059,3,0x11d858204cb⟩,
⟨5455,0xd91e7442000f107583241600a004c01e40c2040,14,0x355156f21e42ffc64d154f0bb8502ca96952612884c6449f0f48⟩,
⟨5487,0x6c8f3a224b08003c41d60c906082841300790340184060011,17,0xa102281b7035510f22ab84e24a969526002232b8a6e0f48153239ac30d0f4d⟩,
⟨5468,0x36479d112584001e20eb06483041600a104c01e40d2061,43,0x326816111d006b0012c84e10a3018803680e70d8521c655b4a9b86aa2ab81c145ff92f926064c4c98b136226de54b4a9302a209de5438a27146c29e053600088cae29b83d20735954926324c6030d0f4d⟩,
⟨328,0x36479d108003c41d60790308120080030,39,0x428c8e811d21b0a43c88718c9a0d54135806f156d2ade557030d154f2a920044a780cae28d85138a6c14dc1e902a640a40e6b26264c5898c1362281654b4a930944127c277098c8f4d⟩,
⟨2713,0x6c8f3a20fe07e03c41d60c9058026c100079034018406001b,27,0x240c32e865c0e28186c39b863d1182144828d05180a1c556036e153710d247089c49418283e54b46401319193c317864d1526⟩,
⟨328,0x1b23ce883c41d60790308120080030,43,0x2f185d98b3517c81468572851916082bc043688642a6e1c1454c8c9e193447ec8fd1167194605204ee0c1b25f24c0c98a931d2a32545098e1525283e54b4a930c8009de3f944a2150e127c5468a8b1319⟩,
⟨2713,0xd37892c2500790350124060029,4,0x2ad009f836e0a03⟩,
⟨5434,0x6c8f3a210007883ac1700b003c8184092040,38,0x422880c2ac427c81e9156d2b0653c0a7a9460289c1204a6c14d729b803988af00122af83d30ac115812a7439ac98c13622a5a54985d20944127c5468a8b09fa1406306c98c8f4d⟩,
⟨328,0xd91e7441e20eb03c8184080030,41,0x99d157a145028b0bb315ca55ac62f0bed15f4203064f0c9a15fc21908fd91fa194654e886e10e30d542a6450189fa02905468a8b093e2632306c98b131d27124f94a05952d2a4c13bc5d20944⟩,
⟨5434,0x4a00f206801800a4022005,3,0x28408a06dc⟩,
⟨2210,0x3757a6f12587f82000eb03e81e40d006102d0080022005,23,0x17885a8956425ae203064f081518cc55d44510afe18bc2e3098a1316263a4f94a05952d17482c10a8d1516⟩,
⟨5455,0x37afaf6d4e88c02000fd07883ac1c00da06c032418208804381e40b0005,23,0x37e44d812391b4a100c06381611e8e2b4c6318b462390474096811d2262a4c4c98b131d2a345258a7a0f4d⟩,
⟨2210,0x1babd37892c2000f1075836818209904381e40c205a0240080022005,21,0x128617fe55e04510b8c1934553ca7d14dc2adc33d84ec952d1fca2e90591931d16082770a8d1516⟩,
⟨2210,0xdd5e9bf3a024b08003c41d60c103c8184090011,17,0x4a9015a1210451039926c454b49668caf00243d30a8295071cd62c105988f4d⟩,
⟨347,0x6c8f4df9d008003c41d60c103c8184090040,14,0xad95762ae43c541bb88a22a4c25100090f4c2a0a541c7358f4d⟩,
⟨2210,0x37afac8ce8092c1e20eb07403601920c1053026412008003080c0038008,36,0x2ac6169091d8ab21a1838000f494961c5e33705c90f6c1f6040702a2052e2384545098e13551fca2e9059192cd263a2cc47e0039906ee33d86578f4c2a0a541c7358f4d⟩,
⟨5455,0x6f5f2ec10007883ac1d00da0648264120030012008003a008,16,0x1a8e4a184d80ab20038078403380c5262a4d5465780121e9839ac1bb8f4d⟩,
⟨358,0x1b23d37674049610007883ac1820b103c8184090030,54,0x58e10281a1832680f48b8c29e852584510cdc02d83ec02a2154f19ec276ca8d0bff0cdc31541cc953a009a045005106dc188e3f001bb86ab2a54554878a90dc02cc470898a93162a284c709aa93892a5a54987f292cd166232bc0090f4c2a0a541c7358f4d⟩,
⟨5455,0x3757a6ece804001e20eb06082c01400990440184080011,29,0xdcb1ef4511449894811ab63268497857e0ba40e282a685442ae64c4c98b131b26de54b44a20caf00243d30a8295071cd63f001cc8f4d⟩,
⟨5468,0x19d01258304142099,6,0x2a6857e0a883ed07d81507⟩,
⟨5474,0x1babd3767402000f807883ac1820b004c8184080030,28,0x22be2ac82ee01e119340a1c2e900672a9e0e642a203772ae63cccaae131326284d549b7952d128832bc0090f4c2a0a541c7358f4d⟩,
⟨347,0x364610007883ac1820790308120080030,45,0x80c2a9c54e08af951a29b4276ca410d35125e3c1087182c606ee1aac17e00ad0188037826584a909361210ab1016602b64c4c98a131626384c6c98e93622a5a54986400944195e00487a615052a0e05207358f4d⟩,
⟨358,0x6eaf4df9d012584041e20eb06081e40c2048,36,0x2aee4568aae09d9248012104060bff09522190a8d157513ce2770582151626264c5098b131d2a5a4b345988caf00243d30a8295071cd6328c8b38c9a23f432788fd8f4d⟩,
⟨2535,0xd403c41920c105b82a4110087,2,0x6c58deb⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨912,0x1babd3767404960fe07e03c41d60c105802641000790308120060011,50,0x4510bff0cdc54e802680a20db81aac4f38cf61f64276ca3514792a345118a218abd08f238c856b8af002d840701c805440a5c17481cc83d22298470898b131c263a4dbc9c4952d166232bc0090f4c2a0a541c7358c9a09b23f00aae0f4d⟩,
⟨912,0xdd5e74049610107883ac18209903c8184090030,26,0xaa10805101821a05ff8a4006ee0e40aae0fc0281654b465780121e985414a838e6b1946459c8fd8c5e193447e80b30f4d⟩,
⟨347,0x1b2307883ac1820790308120080030,47,0x53708ad07f72a9c11886c58c66100a20301bb8bff07a81aac4500864015a135806200de099612a424d84840720059862f0c9a23f4459c651815b26264c5098b1362281654b4a930944195e00487a615052a0e05207358f4d⟩,
⟨254,0x1bd7d4ee7404960f107583441920790340184060011,30,0x7f08f40a5c21441940abd14f2058451d880c00ee48ec91c924015644c5898e935526de502c5d20b3100243d30a8295071cd654681cc8f4d⟩,
⟨254,0x6eaf4dfa40ce8092c2000f107582640f20680308120060011,23,0x55c4a78149328905360a6c94dc250c03f8879157b2a744e24a9680121e985414a838e6b2a2c27701cc8f4d⟩,
⟨358,0x37afb24d4ee7404960f106883240f206102c00c0022005,19,0x156c2f0052e15040ca055e8a7902c228ec03b923b24722ac89aa93e517482cc4a8d0399⟩,
⟨254,0x3757a6fd20674049610007883ac1320790308120060011,24,0x2ae253c0a49944829b05364a6e128602cc2ffc07f0399263a54b40090f4c2a0a541c735951616082cc44ee0f4d⟩,
⟨912,0x6f5f5eda9d0fe04001fa0eb07002740f2005,7,0x584569902520504c5898e951a⟩,
⟨2129,0x22406803301580a004e024411c088,4,0x1d3836d4a17143a⟩,
⟨912,0xdebea773a024b11804001fa0eb07003601a00c90530264122079,31,0x5114428926e1e8e34306ea8d0f1ab615f82a6854407204b40a7a1131262a4c4c98b0b23259a4c74598801219ec32bc7a615052a0e39ac77b0f4d⟩,
⟨912,0x6c8f4dfa40ce8092c2000f1075830016209903c8184090030,53,0x103529ea53746ad8d5d29de37546b8157a28fc51201c80c9e19342e345c6066e0de8047c38286dc1e3c1a9077b037701fc33d84ec8c1b25f24c0ca96952619003f945d20b23259a4c7465780121e985414a838e6b16082cc44ee151a2a2c54a8a8b8f4d⟩,
⟨912,0x3647a6fd20674049610007883ac1800b103c8184090030,19,0xddc35200ad01bc12a424d848407204d88a96952600243d30a8295071cd62c105988f4d⟩,
⟨254,0x1babd37e9033a024b08003c41d60790308120060011,14,0x25480ad090803f89b1152d00243d30a8295071cd62c105988f4d⟩,
⟨2624,0x1babd7b69bf4819d011887f02000eb06d026c13209103c81840b0048,13,0xef62af4276498e8caf1e985414a838e6b13b85468a8b0f4d⟩,
⟨254,0x1b23d37e9033a024b08003c41d60c003c8184090030,30,0x879157b2aec037824d848414800ddc07f14f029b053707a4039026c454b4a930fe516464b3498e80121e985414a838e6b16082cc44ee0f4d⟩,
⟨912,0x1af6d64892c39017807583a01b40d8068032411008704001e40d0058,6,0x576884f1b4a20307001543⟩,
⟨912,0x1b52d91ebdb593a4012583ac1d00da06c034019209904382000f206802c00c0022005,21,0xbd71134215c40a88012aca51b0a24149607203ef0abd953a183644c48a61389281654b4a930cf6⟩,
⟨2624,0xd7b6a7439016007403801b00d0064822010e0800308160040011,9,0x5e215040f305768a791b4a33a4700151a⟩,
⟨912,0x36a5b23d4ee9033a024b07583a01b00d006482641000790308160060011,52,0x146028ec744855b0ace14b81988b460bc4178403b9564230c5594a4f143128d85120a49149614803ef0abd8705072044c497c930326264c58930935527ca54b4a9304ef17482c8c966931d16620048a8d03d2073233d86578f4c2a0a541c7358f4d⟩,
⟨2624,0x348012807883ac1d20c903c80c0022005,4,0x2af654e88790bff⟩,
⟨912,0x6c8f4dfa40ce8092c1d60e806802641000790308120060011,10,0x1c809d9263a4b34a8b0b0416622770a951517⟩,
⟨358,0x1b23d37e9033a024b07883ac1000790308120060011,21,0x4a9015a12101c80a4002cc4c749b113892a5a54980090f4c2a0a541c735951616082cc44ee0f4d⟩,
⟨912,0xd91e9bc1d608003c81840b4029,7,0x1bd03828c1b25f24c0ca951517⟩,
⟨254,0xd9183c41d60790308120080030,44,0x2af254e0a49944810025364a6e0d8b22b43bb087906a42af60e4078f037702cc328c07f151a13b8545845a894102b644c48a611c226264c5098d931d259a2cc4aa60944195e00487a615052a0e05207358f4d⟩,
⟨347,0xcd1044013806102480c0022005,3,0x10c02703d2⟩,
⟨358,0x1b23ce804001f00f1075830413206102c0124080030,17,0xf331e2a0ddc0ad955c02ac4d54a969526128832bc0090f4c2a0a541c7358f4d⟩,
⟨4149,0xd91e9bf48197612584001e20eb05002641220790308168092030,16,0x29b834848af06a42af654e4aa2152d2a4c2e9065780121e9839ac4fd0f4d⟩,
⟨358,0xd9184001e20eb03c8184080030,27,0x250481a8ef62a9622d40b311c226364d546400b312a9825104fd04842ae803f80090f4c2a0a39ac9b1152d2a4c541c0a40f4d⟩,
⟨254,0x1b2307581c00c2040,54,0x7f30d2f289650e80b60d6c0fd031983520ef615fc55ecaa595391406551040088b512822114abe8ca302cc1210aba09fa01fc00486578f4c2a0a553059892cd2a0e052024d0ba41fca251060d913122984708735931b18664d549b1140b2a5a54980250f4d⟩,
⟨328,0x19d112585001d608002080e0062011,11,0x173828608c611821c501c903a907584708277898d⟩,
⟨358,0x1b23ce8892c1d60790308104062029,10,0x460850e0e28556035a06b2238425982778fe5⟩,
⟨1178,0x69bc4960f1075832415209903c81840b2010,15,0x34d02940caf06ee3d30284956c0ac42c1058b8e6b263013bc7f28f4d⟩,
⟨4149,0xdd5e9bf2ec24b07883ac1800b0054826410007902c012006e010,45,0x11da10c2460881891cb200640087e30ef32138428cabc94f01b38524ca7a94dd1a4238d8a3f144829b05364a6b94dc1b1645687760f1e195e0ddc7a6114c238439ac981931326284c586400fe521e427707de0f4d⟩,
⟨5433,0xdebea741e20eb07003601920b0054821c10007903081680b0020,9,0x14d91b384568abc001126264c5098e90f2⟩,
⟨5442,0x3c41d60e806482c010c010,13,0xf1e22b40dd8a6e0caf195c39ac98993142a0c542098c0f4d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨4149,0x3757a6f12583c41d60b005482640f2061024010406e010,17,0x153913b255a4ab612cb206a126898c131d2a5a2598a8b098d1748550887909dc⟩,
⟨5433,0x92c1f00f107583801920b00548260122087,31,0x49e451e8ec314ac3eb49080e7224303670a581487294650f48c30e3829b2535ca6e0d151b1645687760f1e1cd64be49899314262c49848790f4d⟩,
⟨1534,0xdd5e7444960f107582c00f20610240104050010,30,0x6a84f4157a036807104822ad80ddca9c95490bfc40d4008954221e454dc4ee131d2a104c609b1152d19005468a8b131909de3f945d206aa⟩,
⟨4149,0xd91e9bc4960eb03c8184092041,21,0x5162ad622384060bb3140621144fd094818364c589f2940b2a5a54984b308a82a3454582778ba4⟩,
⟨328,0x1b23ce8892c1e20eb03c8184082031,11,0x17f80b301480f784e8ca96952612cc22a081a9319⟩,
⟨358,0x33a224b0a004401d606102080e0060011,26,0x3b80122ac83d3040604f406701d681c7071411821cd42ab850c0b7017181ca11c21cd64c5898c096609de3f944c68f4d⟩,
⟨5442,0xd91e90b3a20eb06001e40c204101b80c0052027,20,0xed8199039a88a40e282f5c32886b818364e249d1940b2a5a54984b308a80e0a4be4981950e⟩,
⟨5474,0x5f010007d03c816c08201b,3,0x144862f08ee⟩,
⟨5487,0x1fc08003f41d60b3,5,0x11d0230245f89899316⟩,
⟨5489,0x6eac36c0b805b82c814c09604001e80bc036,9,0xc9e1208464848a8c660ff01fe4a0f952d⟩,
⟨1178,0x36479d112583c41d609903c81840b2041,79,0x3a7074d0d261a0445bc8e5956f230245f8ab88c9a2ac45554a1d942d289251cca7a1496288c5110a218cdc1ae035707df95461018550833701210a503c780090caf0e0a23041ba03771e981aa828d05180a121438ab60562166012685820b172262470873592f926064c4c98b1318271250604b3150e2a3454582778fe5131a277081a931902cc052045413a326aa54b4a930f4d⟩,
⟨5442,0x19d1cbb892c2800eb0308104070030,16,0xb061c5027a07350aae16e02e308c12ad223708e1131812cc13bc7f2898d⟩,
⟨5461,0x36a5b2307582000f205802080c0052005,14,0x3350afe17ae047c38286d918364be4981940b2a5a549864008a8⟩,
⟨1534,0xdd5e7444960f107582440f20610240104050010,3,0x3c302ff06aa⟩,
⟨328,0xd91e7444960f107581e40c2041,22,0x24d15492aaa17f800903771e9855080b30148206a39ac98c1355274654b4a9309661150543898c8f4d⟩,
⟨1178,0x12504001e20eb06482c0152099,20,0x1f944b846e611861ee635804f38e361c6e32b8a36144829b83d2070c10f21cd63f008f80f4d⟩,
⟨1534,0x35920fd07883ac1b40d80648304160099,21,0xd5d1b984a607bd11c823a033d8a780cae28905360a6e0f4823f447487359313262c4c747e00f4d⟩,
⟨5490,0x36479d107883ac1320790308164082031,20,0x10421268a9b86aa2aa817f859809dc160827e858b95262a34545898c87bc0f381e808f80148⟩,
⟨636,0xd91e7442000eb060826410007902c0104062029,32,0x20b652108c8827c29e8327811d11d02a8c2fb45eb8c630c8420e457f11d20db21c14aaa0c1b25f24c0c98993162712502ca969526115054383de0fc0⟩,
⟨636,0x1b23ce883c41d609903c8184082031,40,0x2908416ca7a119123a032788e90fb818c62fb464d12e111342bf84a9954610182ecc50188451290277024d06aa04f81e88ab90fc018364c4c98b140b2a5a54984b308a8263247c00a407bc⟩,
⟨5490,0x36479d1cbb03c41d60da06c032418209802080e0062029,50,0x1fa00c80fa6409493892111bf2369494c0c632390474096814f02926521ca6c14d91e903c7846091fa23a40dd01bb8714022855501d186b40d64470897c9313262c4c74a8413182a5a5498a8d151626321ef03ce0caf00243d307358f4d⟩,
⟨636,0x1b23ce883c41d60790308164082031,37,0x11862480279c6ce146c29b253708b0882119f043c8a9b86aa2ae432bc7a60b3013b8120858209fa09962c5c73593162a104c60a9308a826321ef03ce07a023e0052013e0f4d⟩,
⟨5460,0x6c8f3a2100075830410007902c0104062029,28,0x23bc4644a7a8c9e29de2fb48e8154618cc2f5c631883915fc474836c87052aa8306c97c930326264c5098b140b2a5a5498454150e⟩,
⟨2125,0x1b23ce889282000f1075832416008003c81840b0028,42,0x561884d248649045cf88501b38326892012e123a0461884e10a31b1653c0a7a8e361c6e32b8a6c14d929ae537087915371e9039ac9899316263a502ca96952619005468a8b131921c61aa88f80f4d⟩,
⟨636,0xd91e7441e20eb03c8184082031,37,0x14f523bc53bc8c891d023a432786318c6619342fb444d0afe12a655185d98a03108a25204ee084d2aa81e8813e07bc18364c4c98a1316281654b4a93096611504c648f80148⟩,
⟨5431,0x6c8f3a224a07581e40c205902080dc060029,30,0x38a08c10e6a16c42db06100cc84b8435b0644114846185d98bd70d7a1ae060d91c227124e8ca05952d2a4c259845413190e0a4be4981950e⟩,
⟨5460,0x6d4b6460eb034014008203801800a4040011,11,0x6680ce800001500a7897c930326aa4e24a969526⟩,
⟨5490,0x1bab12503c41d60d806482dc16208003c81a008203601800a4030010,32,0x114a3198ab787fa0ff053c0a39866e2888510c08e8d701ab80048657848206ec0ddc4c18f1512fc26148b98e6b2a0c542098c13892a5a22a08f80f4d⟩,
⟨5431,0x1b23ce883c41d60790308164082029,56,0xb762454817905b08d80ad86b803590580012c027823602280044a780cae29085120a6c14dc22bc47d08c415722aa82a78308124025c2551840615370e0a39ac97c9303262c542098c136f271254b4a930966115054388f8014804f82c5c2658b0413b827e898c8f4d⟩,
⟨5490,0x3757ac912503c41d60d806482a4132079030816c0ac041,16,0x193c23845728c5e11dc47ec64d049a0bfc4c74a0c152d12cc2cc086e11f0⟩,
⟨5493,0xf883e81e20d80648304152087,10,0x8c3124013ce3670a3614d929b843708790cf8⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨5431,0xd91e7441e20eb03c81840b2041,41,0x8e115ca31784770c9e193447ec8fd11622aea32bc7a604822ae443c886e06aa2a6e27705820af013f4132c58b8e6b26264c5098b131d2a104c60a0c152d2a4c2598a8d1516263247c00a40f4d⟩,
⟨5494,0x1b52d9183ac10007902c0104060029,15,0x19a830d8bd70c842bf836c870518364be49819389281654b4a9308a8⟩,
⟨636,0xd91e7442000f107581e40c2041,39,0x53d48ef14ef232247408e90c9e18c6319864d0bed11342bf84a995461766280c422894813b8213460d931326284c58a05952d2a4c22a098c90dc0d5455d8a9b827c2a1c25988f80148⟩,
⟨328,0x6c8f3a20f107581e40c2041,12,0x10184b8441e888804f854dc8f8014818364be498a88a8⟩,
⟨636,0x34819d012585001d608002080e0060020,4,0x23d416e02e3098d⟩,
⟨2125,0x19d012585001e20eb03c81840b2041,34,0x69a0ef60d560ddc36503b804f8276ca8d08c0157a12105820ad715e027e82658b17226245308e1131c263a25984540caf1e985414a838e6b0c002cc4aa60f4d⟩,
⟨5431,0x36460eb03c81840b405802080e8052005,13,0x6ca118055541c811c212cc54a8623894e281654b4a931315⟩,
⟨5461,0x36a5b23d6482000f206a03401680b0038,6,0x5eb888e1134502ca969526⟩,
⟨5497,0x1b23d37892c1e20eb05801e40c2041,60,0x147228ec5698b4601fe035406b054402d8550c678880c02861210a9c1579293c524ca2414d829b253708ad0bff2aaa55e04ee151a206a545860d931326284d889b78966115032bc0090f4c2a0a541c7358ba40c002c8c966931d166254a8623894e109a05209d1940b2a5a549898a8f4d⟩,
⟨5498,0x674049610007c03c41d60e006482c0152091,10,0x77b0d352a724c4c6578f4c2a0a541c7358f4d⟩,
⟨5498,0x1b52d91e9bb3a024b08003c41d60b005482441000790308160090038,33,0xef61b8254e0aa70805230c34546c58dea28d850f4a6e116117fe5554a8d09db2af4306c98b131c263a32000090ba4166233c06578f4c2a0a541c7358f4d⟩,
⟨5500,0x33a024b07c03c41d60e006482c0152091,13,0x153f1dec3ef0a9c90f2195e3d30a8295071cd63f949668f4d⟩,
⟨2117,0x1b2312583ac0f206102c0124082005,20,0x2a855ac4e38afe10182ec050508451290306c97c9316276a2598623894e281654b4a931315⟩,
⟨153,0x33a024b0a003c41d60b103c8184082028,30,0x33d8f0c0ea80ddc2c180990e6a14b82dc05c60aa81ef0898914c262c259845400121e985414a838e6b131a2e9030008c12a9847084268f4d⟩,
⟨153,0x6c8c4960f107581e40c2041,39,0x2630abd157c06ee0ee013e06ab118055e404c88452a6e54a8623894e109a5530598860017482634898914c23844c549d1940b2a5a54986400966115000487a615052a0e05207358f4d⟩,
⟨2117,0x1b23d3783c41d60790308164082029,50,0x8fd8c9e22be23845728c5e11dc537064d0e2c0bfc3c7878a837701501c14ab08b302a5454684ee0b042a2e545897c930326264c5098e936f27125060a96952612cc00487a615051cd62c5c4fd0af01f8012102659507029047c004c8f4d⟩,
⟨2125,0x2000f107583601920b00500264122087,4,0x29b8348c7a40f1e⟩,
⟨2376,0xdd589282000e006c02f01600a004c822010e08003c816c07803b,13,0x1483288e41706ea8c9e1ab820608c3080c25c254b47e011f0⟩,
⟨5431,0x1b2307883ac0f206102c8104062029,46,0xa6d943c1e3437084a405d6157a54684ed884d1dec33bc8fd11d206ee2300aac83a30d941e802f9879c0f78470898e131d26ec54b4a930966195e3d30a828e6b23e0026458b89fa15e02b5c24204cb2a0e05204228f4d⟩,
⟨5497,0x34dd97612505002500eb070020008203801800a4040011,21,0x7350e4a16d83a98665072223008c3080c0b6a4b84898914c23840a28156011400243d307358f4d⟩,
⟨5498,0x1b2307883ac1620790308164082029,49,0xe781ed828e82a20069060a02544b081da16122a78abc8c55188e54a8382804d01500e501bb8f1522e64be498193152a284c709aa936f271200487a615051cd647c042287712a6e4e8ca9695260908132ca8381481150259804c8f4d⟩,
⟨5501,0x69bb34424a0a004a023810007883ac1600a004c81840b204101c00c0052011,22,0x7b60e310a88537004a916216122ffcabc80a807284c4c98a096600243d30a828e6b162e3f008f80f4d⟩,
⟨5502,0xda96c8c4ce0eb04001e4060029,7,0x1af48c3080c25f24c0ca969526⟩,
⟨2117,0x1b2308003c41d60790308164082029,46,0xa6d14461e3411bc970957e2a54311c55e8c552a34276c4268cef06ee55f498a931c263a4dbc9c48caf1e9854147358b1713f42bc056b8fc023e021143b89537274654b4a9304840996541c0a408a812cc0264abd0f4d⟩,
⟨2117,0xd9183c41d60790308164082029,18,0x62388f92a5420a4abf080c193c4b848fd91fa23e82114a9b93152a4c25988f80099⟩,
⟨2297,0xdd5e9bf34424a07883ac0f206102c8104062028,45,0x377075821343aa08c123f619ec4670c9e0e5e239c4708960164c317864d05fe2ae45584598151a13b82c10a8b1131229847089b794182a5a259865780121e9854147358b1713f42bc024204cb0f781e708f80f4d⟩,
⟨5431,0xdd589282000e006c02c0140099044021c10007902d80f807803b,7,0x32683e191d20fa62520a9691f0⟩,
⟨2181,0x364610007883ac0f206102c8104062011,57,0x88518bc2ffc64d1161205e5368a780544288c511004a846f16122e94a9b88c0077044c48a611c212cc22a058b8fc00f381e8067a8caf2ac22af4a8d09db09341aac47c88450f7827e898e131d15ae2bc00090f4c2a0a39ac8f800990908132ca83814826de54b4a930f4d⟩,
⟨5490,0x1a9d12505802000f107583801600a9050026412208704001840b6020,13,0x5dd14f228ec7920f221564457ca6c8d6c230c4b849899314⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨2181,0x1b2308003c41d60790308164082031,39,0x3484a6e0f271e3455c81bb88852ac22af4a8d09db09344c7098e936f27ca54b44b30caf00243d30a828e6b13f42bc056b848409961ef02f991f00d5623e404c9507029054984228f4d⟩,
⟨2181,0xd9183c41d60790308164082031,35,0x51a8a230dea1baa2ffc6ae0d8b10d0461840612e123f647e88fa0982110a33d435588f90f7854984b30caf1e98541473591f001322c5c24204cb2a0e05204228f4d⟩,
⟨2297,0xdd587f83e010007e03c41d60e006082dc0f206102d810406e020,15,0x17945590b29250c239c5ff8b2611dc204864d13e5283054b44b308a8⟩,
⟨5498,0x6eaf6fb9a212504001e20eb07003601920be05e0280132079030816c082011,50,0x5ff8dfd1148409443685441b4a476004a8f4718c62d188e411d025a023e4a6d14f029ea5120a231444288635c08c3080c25c24be498a9313262c5464a8a131c26de502ca968c8012cc22a000911f007282cc067b0caf1e9854147358f4d⟩,
⟨5498,0x1babdbee7404940f107582c40f206102c8104060028,62,0x82a0c9e1d6c356c4708c5e11dc3fc464d0541205e3db0a781450285a5124a2a854406905110a21809500ee11bc5848a9e174a55e867b0b300728277058203770d563c5486e0984130a45cc8e1135526de506065780121e9854147358b1713f43f008f80771274654b424204cb2a0e22a04b30f4d⟩,
⟨1534,0xdd5e9bf3440f107583041600a003c81840b2041,37,0x4790a8851202e9039429b80ddc7a4084d23f632784708b2618bc23b864d05fe166054684ee0b042a2c4dbca0c152d12cc32bc0090f4c2a0a39ac58b89fa1f8012102658f4d⟩,
⟨2297,0x1bab12504001e20eb07003601600a9050026410e079030816c082020,22,0x6bc90a328d447408e9144611f23518a7b94f129b235b46b6118610184b8498a9313262c47c05980f4d⟩,
⟨2297,0x37579d012504001e20eb05802a40f206102c8104060011,44,0x122a16ec82d902f2038520ca780544288e511004a846f16122e9447c839426de004858b8fc023e01dc49d1952d1150259867a8caf1e9854147358abd2a34276c24d04840996541c4fd131c263a2b5c5780f4d⟩,
⟨5490,0x1babd4ee74049410007883ac1c00b0054826412206102d8104070030,21,0xd200edc15f82fd0581230c55c897091c227ca32bc7a615052a0e39ac8f80771274654b44b30f4d⟩,
⟨2297,0x1babce809282000f107582c01520790308164082030,30,0x69094dc1e4e3c68ab9037711f22af4a8d09db09344c7098e8caf1e98541473591f013f42bc056b8771274654b424204cb2a0e22a04b30f4d⟩,
⟨1534,0x6c8c1e20eb03c81840b2041,40,0x28d451186f50dd517fe35706c58868230c203097091fb23f447d047c8cf50d5617f8abd0771110a211424204cb162e54949d1952d2a4c25984540caf1e985414a8381481cd647c004c8f4d⟩,
⟨1753,0xda96c8f2ec24a07883ac10007902c0104062029,26,0xa6d0f1a29e44b848e811d2101832681bb883918bc318c1d187050db2306c97c930326264c58a05952d11501e88a9311f0⟩,
⟨2117,0x37579a20fe06602000eb064830416e06102c0104040011,22,0x9680c9a168c174804a85441ba033d86ae014307a44c4c98b136226de54b465780121e9854147358f4d⟩,
⟨2181,0x1b23d37899c1e20eb03c8184082031,72,0x158615747e31208057e0314189013c1bf43a702a203051a1e34601a4016b1a04370c78f0d3816040dd01bb884529e0524ca18943d28905360a6c94dc1e902ffc4ee0839101c46184060c1b22624c749b1136f26ec25984540caf00243d30a829507029039aca950c47129c502ca9693150f781e702f987a00f4417f8a9311f001325468a8b0f4d⟩,
⟨2297,0xd3789982000f107583841600a004c821c0f2069,18,0x6b10dd51c00524ca240cf61f944900a6c94dc13b845885018bff18364c4c98a1316⟩,
⟨5490,0x1b23d3783c41d60790308104062011,53,0xd6713b82e54a24007f193c53d051d8bed23a045548e90bd718c6190820a0c9a11342bf84a988f91f74050c1e90c1b26264c589b10966115032bc0090f4c2a0a541c0a40e6b2a54311c4a7140b2a5a4c543de07a20bfc54988f8151625c2221404c8f4d⟩,
⟨2181,0xd91e9bc1e20eb03c8184082031,45,0x54402d40a3469c848413b823e45018bff12a632687528d0229e050c4a1e94db29b053707938f1a16040ddcab912e1110a306c9b1140b2a5a0ab065780121e985414a8381481cd61ef03d105fe2a4c47c004c8f4d⟩,
⟨5490,0x19a208c02a411208702c00e0040005,3,0xe867a8287⟩,
⟨5498,0x36a5b2313384001e20eb05802a411008704001e40b0041,15,0x5364a3491621bd42ffc6c58839230c203060d93132628502ca969526⟩,
⟨5501,0xda96c8f4dc23107582e01600a9050026411008704001e40b0041,17,0xdcb1ac03dcc6f50e3617fe20e44028d6d28d8512060d8e6b281654b4a930f4d⟩,
⟨5505,0x6eac46010007883ac1c20b003c81840b0041,14,0x64d095325a02ffc5cd916122be53d0a6e131326284c58a05952d⟩,
⟨5506,0xda96c8f4dd9d011883ac1c20b805802a413208804001e40b0041,8,0x2afa3ee86578f4c2a0a541c7358f4d⟩,
⟨1753,0x6c8c1e20eb03c8184082031,50,0x4a98c9a17fe3a946f514f01a2a53606840d021e4e3c6858101432b0450c4a36143d2b024b84abd157221c61aac44286d90f4417cc3de136212cc22a065780121e985414a8381481cd647c004c952a188e25382ff140b2a5a549898a8f4d⟩,
⟨2181,0x1bd7d926a741e20e006883241000790308160040005,7,0x2a1053c85e22af048ec55913e5⟩,
⟨2117,0x1b2308003c41d60e005881e40c2041,43,0x2114a78144829b05370943088517fe277041c880e230c20309708c1b263a22a00090f4c1cd6545835590dc2aec1b64a950c47129c17f8a05952d2a4c4c544b3039406ee3c548f800992a0a541c0a40f4d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨2181,0x6d4b64610007582f817808003c81a00b0041,21,0x11de29ea3278a778bed23a02f5c6318c661934226857f095318364c4c98a1316281654b4a9308a8⟩,
⟨2117,0xd9184001e20eb05881e40c2041,48,0x1ac438006ea949328905364a6e128619ec3f2892009dc14062ffc4428ba5108a050c3558f1521b826104bf098518364c589b10caf00243d30a829507029039ac8f800992aec1b64a950c47129c17f8a05952d2a4c4c544b30f4d⟩,
⟨2143,0x37579d012507f038019808003ac1c00c905802641000790308160070030,23,0x217c82e0f761b9633d86ae077126264c589d1940b2a5a32bc7a615052a0e39ac4061188230c4b848f80f4d⟩,
⟨2143,0x1b23d3784001e20eb07001e40c2041,37,0xd0f1b8633c4581013c0286217ca781484287a5120a6c14dc1e902770407080c25c24d88a05952d2a4c25984540caf00243d30a829507029039ac8f800990bfc1b644228f4d⟩,
⟨2297,0x1b23d3784001e20eb04c81e40c2041,43,0x2e548238c9e20b62fb48e811d217ae318c64d089a15fc254c47c8fba1f80306c989931612cc22a06578f4c2a0a541c0a40e6b23e00264a950c47129c502ca969315174a5210ac0885f108a17f8a930f4d⟩,
⟨2143,0xd91e9bc2000f107581e40c2041,42,0x69c816717fe15104a9828d19343a94a780d0229b653604ee0f271e342c081000143090823e4a18943d2b02217c9b1140b2a5a54984b302ac195e00487a615052a0e052073591f0013217f84228f4d⟩,
⟨2297,0xcd104601520890438160082005,3,0x50c6780cf5⟩,
⟨328,0x6c8c2000f107581e40c2041,52,0xb762454752905b29e00b1868114d800963c9c78d0b020068031024b014309085608a421431287a5604970957a11f2438c355885f108a4d884540caf00243d30a829507029039ac8f800992aec1b64a950c47129c17f8a05952d2a4c4c544b30f4d⟩,
⟨153,0xd9183ac0e0061,15,0x2030970883d111005202ff11f0013222a007f004a1866306c97c9315⟩,
⟨254,0x33a026612584401f409003080c0010005,6,0xaa8956407320ddca829507⟩,
⟨328,0xd3708c02000f107583601920b803c0184080005,45,0x7250ea6028c3288bb701440290368880c01fc01349c4935506ee1aaca9695291e2a43703de0c7918f03d20ab0113122984be49819315262c5470a8c951426385414a83894126364b34460154c12884c648e114dc⟩,
⟨1534,0x364426707883ac1b00c90580264080031,56,0x1eb021fc90d092d1a563db080e0df91d3834606810d261b863c781bb83a521141aac4f3946a287650b4a249447288c5110a218d711ae04618406113122984be498a88c02a985228a4b0cdc19ec3f947e00cc32a0a541c8e1155c12824c6c966894426325458a8d151e⟩,
⟨1753,0x19d012586441b00c105d022010e018,14,0x7f30d5b08f211e8a229449287450e07f292cd1f8055702421507⟩,
⟨2117,0x364419008083c41d60d80648264080031,35,0x1aac1d290f206ee456866a12400bfc44c48a6131326284c58460154c29b853b866e0cf61fca3f0066195052a0e4708aae12cd12884c648b3894126365458a8d151e⟩,
⟨2143,0xdebeb201e20eb06c032413209004001f40c204001c00c0052005,20,0x11442ffc33700a1014401342e9039906ee5414a8393191288250498d95162a344dbc9c48114⟩,
⟨2210,0x37afb50d64099c3200f107583601920b004c821c10007d0308100070030,35,0x2edc0af061d14742ffc66b153f10be045035589e728d451186b8118610184be4981951c2a32545098e00111fca4b347e0155c12824c6c98c95162a34251067b1389⟩,
⟨2143,0xdebed4359019008083c41d60d8064826410e07d0308100070030,28,0xd5643c842f915a19a84900451131326284c5800894dc29dc337067b0fe51f804708aae12cd12884c64651916712824c6ca8b151a⟩,
⟨2210,0x364426707883ac1b00c90608280132039,16,0x28d4279ca2306ab1ae01b448c3080c19ec330ca82950726325458a8d151e⟩,
⟨2965,0x6c881e20eb03c01840b2040,58,0x355826921e403f81bb915a19a84900451085f108a1b649aa952d2a52326863c8c7823f4459c8fc814829dc537066e0cf62ab83f004ed848413e8135458b91c2262a4c4c98a13162a385464a8a131c0022330ca82950712824c6c7f28ba416442cc4966894426325458a8d151e⟩,
⟨5472,0xd9104001e20eb05b8264080031,47,0x11f47980377218e0e948b086ab29b435b0a6394451ae25210a4114811266410c898914c25f24c0c98a92cd118055308e104d91f80356c2bf054d0a8855cc3de155c0022250498d894419865414a8393192a2c5468a8f0f4d⟩,
⟨2959,0x1b2213304001e20eb0580264122040,17,0x14dc22bc2e3caa713160022330ca8295072ab8250498d93192a2c5468a8f0944⟩,
⟨5455,0x1b2208003c41d609903c0184080031,33,0x11082a6431e4aa78cf50d560e941bb8b8f230c5580aae113122985470a8c95142638330ca82950712824c6c96688c02a98251098c95162a3454788e107bc⟩,
⟨5472,0x6bd34819d012584001e20eb060821c0f006102c00c4052019,23,0x34e4924925229b631e47820f482a5a0ddc3791362074a03c4898914c2a385464a8a131c2a0a541c00887bc⟩,
⟨5445,0x1a6e07c83c41d60e005b82c0080028,3,0x4420aa286ab⟩,
⟨5445,0xd91099c1e20eb07002c00f005802000a0040019,22,0x29700da01a24d88a968c792a8a4618406151c2a32545098e001119865414a8393192a2c5468a8f0944⟩,
⟨5496,0x9981e20eb06482c01520a6,4,0x1e6c490098b0f4d⟩,
⟨5506,0x1bd7d91099849610007883ac1600a904c02400c2058,54,0x55e045c15c8092c90309b014625278a43943129b05364a6e115e24ce49e451e8a3a00fe276cabc0d8b100a07b4252004c2ac802b41bb913125f24c4c98b12612a32545098e0b31018800446619505276a0a3c9b1049b05561210a8393192a2c5468a8f0f4d⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨5506,0xdebec884cc10007883ac1600a904c01840b0040,33,0x15472908513840294dc01c245784ed954e1a6a3c10ac11362238439ac9899316263800446619505259a251024d84842a0e4c64871894126365458a8d151e⟩,
⟨5455,0xd9104001e20eb03c0184080031,52,0x1dbc05b482111ab1e084270a7285fd2908518071b14d929b8442034e90e818f254b4ac110e32a8a1aacab0049b0908553c3de0e6b2a385464a8a131c0022330ca82950712824c6c5d20b2216624b34460154c12884c64a8b151a2a3c47085ca8f4d⟩,
⟨328,0x1b2208003c41d60c904c81e00c2040,21,0xcdc029033d87e391c22638004466195052a0e3f949668fc02ab8250498d93192a2c5468a8f0944⟩,
⟨5472,0xd2067404960eb04801c80c205802480c0052005,24,0xcce088812a06e5175a54b4099135326aa4ec49c283c52a96042460d95192a284c7008a004d07320ddca829507⟩,
⟨5458,0xd9104001e20eb05881e00c2040,63,0xa5039b80ea03f220305d48c9901fc03b44f31352270c4924929135f26b831e4078849e018854b424215520290276cab00399009a0ddc3558f1521b84c586228c53181e5470a8c95142638306c98a82ab0022330ca82950712824c6c5910b31259a2300aa6094426325458a8d151e23842e54aa78f4d⟩,
⟨2959,0xd9104001e20eb0580264122040,28,0x2a8e51246dd8dbc230c343c5c78cef226247089668fc00afc15342a215732ab80044661950512824c6ca83894426325458a8d151e⟩,
⟨328,0xd9104001e20eb04c81e00c2040,35,0x4420a990c792a5a1aac9aa95602a962e3c4ed81482ab8547062995192a284c700088cc32a0a541c4a0931b259a2300aa6094426325458a8d151e23842e54aa79552⟩,
⟨2959,0x1af4ce8092c2000f1075830416007803901840b00300148064014005,37,0x14915ba2b4864c91a013562f204f314e51752492492911b229b208b80768c791e904e18a9686f226c24d7c9ae136201e2127812b0114188a303ca8e15192a284c7060d9315⟩,
⟨328,0x6c882000f107581e00c2040,52,0x1dbc05b482111ab21383c10a728e360bfa5210a3014d929b8442034e90e818f254b4ac110e32a8a1aac5c7849b09080520aa9154f1cd6547062995192a284c70155801119865414a83894126362e905910b31259a251098c95162a3454785ca8f4d⟩,
⟨1534,0x1b2213383c41d60c90580264080031,9,0xfc70bfc4c70966894426325458a8d151e⟩,
⟨1534,0x1bd7da86c884ce0f807883ac16009903e8100062029,38,0x39287530e7e05280a6865a17b62edc112012d04fc1ba44ed85fe0da22030898914c25f24c0ca8e15192a284c70460154c128847089c481140022330ca82950726325458a8d151e⟩,
⟨2959,0x1b2208083c41d60c904c8220080031,17,0x8450db23f1c8e1131c19865414a83894126364b344a213192a2c5468a8f04d9⟩,
⟨1534,0x1bd7da86c882020f107582640fa06102c0100062029,43,0x2af04dc014c176e0950128013204fc1ba4ab589db171e17f86778377074a44c48a612f926064c58a8e15192a284c700088cc32a0a541c59888c02a98251098c91c223f2459c4a0931b2a2c5468a8f13b5⟩,
⟨5455,0xdebec8b58e0e004001fc0fa06102c0134092005,9,0x403018e2b8c5648a980296277c52693e5⟩,
⟨1534,0x1bd7da86c882020f107582640fe07d0308160080031,54,0x4e00a9824f229ec0aa0563147a55ac5ff8544230c45680b60d6c29b81b64a1d0d2119ac3c8851d154f06ee0f204ed8b8f19ea1aac2ff155c09b247089899314262c5464a8a131c0022330ca82950726322e904a20ca322ce250498d95162a3454789da93e5⟩,
⟨2959,0x6c881e20eb03c0184080019,45,0x9db2af055ac6c585e2100a16881eb052e2a8a1aac08080de0188126c73593160022330ca82950726322e904a20b951946459c8fd0c9e23f64d889f2952d18f247e40a4094126365458a8d151e2a385464a8a131c⟩,
⟨2143,0xdebed4364410107883ac19207d0308100060018,39,0x1aac13490f201fc0ddc8ad0cd424802288a7714dc10be337036c8cf61f8e47089899314262c4c700088cc32a0a3f94966916726aa3f00aae04842a0e250498d93192a2c5468a8f0944⟩,
⟨328,0x36440f107581e00c2040,64,0x201e28e07b70dcb1ab63f980b61445296a512436c943d287450e4a1c0cd61e4428e8677954f2a96276c42f85fe2ab83f002420b8f26aa54b4a948c9e193431e463c11fb23f4459c8fc8ca302902e5498a951c2a32545098e001119865414a83894126363f945d212cd118055304a213192a2c5468a8f11c2⟩,
⟨364,0x1b2208003e41d60b004c81840b2040,52,0x216434308799183235633788ea8ece208e4178499954729065184a249447288653a0a710dd5105c33d84ed89f4162e45308e113032a32545098e0fe5259a2cc48d90d5b0afc15342a215732ab800444a0931b1288330ca82950726325458a8d151e⟩,
⟨1534,0x1af408003e41d60da06483041600a004f826410e040,33,0x10b21a1843cc8c191ab19bc4754767104720bc24ccaa3948328c25124a23944329d053886ea882e19ec49248a611c226065464a8a131c1fca25108d90d5b⟩,
⟨2143,0xda869032ec14808003ac1b40c105c028013e09c04c821c0c20580248100062029,27,0x5504e4156b03184618859154728c251246dd8dbc1a1e33bc1bb86e9074a1c20898914c23844c0c98b0013002225103de0d5b⟩,
⟨2210,0x6eaf4dc10007c83ac1600990308100022005,19,0x53c08fc1480193424bc2e9038a073246c89b7952d0a8855ccaae094412824c6ca839319⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨364,0x3757b50d9104001f20eb04c8184080031,44,0x1aee11eca228db91b78343c1bb88a219ea1aac42f89db0bfc05b02bf054d0a8855ccaae04d922624c5498e001119865414a838b2216624b34460154c12884c648e111b212824c6ca8b151a2a3c4ed4a9687bc⟩,
⟨2143,0x4001f20eb06d03601920b805b82c0152087,7,0x38dc79d8d8b1cd64c548798f4d⟩,
⟨209,0x6f5f645ac7ce8092c1c005801b8080032005,5,0x52e01a20f589b100c4⟩,
⟨2143,0x6bd02000f907583681920b805b82c0152087,5,0x85f24925464a8a131c⟩,
⟨2210,0xd3704001fa0f907582c0140040,8,0x290853d049791f823a446c84a0931b⟩,
⟨2959,0x33a024b0b004700fa06102c014009e049010005c022005,8,0xbc02ce822385800a5c17482778ba4⟩,
⟨361,0x3757af4d3709982000f907582c01300900308124080005,50,0xa9f11f215d805a40fa8ede0afc410849d14e529085180a3f14f129e822888fc11d219342e3c53d8a3d00fe0ddca828ba42364250498d936f27ca0a3cab58944262c07b412c02ab099c5464a8a131c26c454b4062049b0908541c98c8f4d⟩,
⟨125,0x4cc24b10485802a00eb03f81f40e006102c0124040010,19,0x2af0aa4007d17204c58a8c95142638004466195052a0e2e9059893192a2c5468a8f0099⟩,
⟨125,0x1babda804001f20eb0380184080031,52,0x290824cca7d1191232a327803e93ce19344e389c588a206c83c101e9016913b6217c402880c01a21aac06f04ce093612100b607bc1cd65464a8a131c0022330ca82950717482c8859892cd12884c648d9094126365458a8d151e01324d889f2952d⟩,
⟨361,0x33a011c07803ac1b00b805882a014009004381f40c2018,13,0x4790a8851142e9039928de0ddc771913122985414a838011⟩,
⟨364,0x3645a4013388c02000f907803ac1b409903e81c0060029,39,0x1c9439f814a17a41d4c5d300550ca21874117061b17fe55a836891861018306c898914c25f254706238c53262a4e24a968c312a32545098e01140022330ca82950726325458a8d151e⟩,
⟨2959,0x6c884cc24b0c803ac1920a004e824411004c,15,0x344493c8dbe147a28e898b15142638330ca82950726325458a8d151e⟩,
⟨2965,0x5f810007f033817807c027,3,0x2408334866a⟩,
⟨5445,0xdebed436442660e006402000eb06482dc14009104402000fe07d03401780b804001800a404201c,42,0x3b283180e201cf047288b0114c186c5ca8bb702bc2e3c80e0503065e151029712f926065470a8c95142638250498d84ef118055304a211c227125060a0f81140022330ca82950726325458a8d151e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<86 then (if page<43 then (if page<21 then (if page<10 then (if page<5 then (if page<2 then (if page<1 then 0x7c00f401e003b007400e4aa88038006e00d801a8034006600c80188030005e00b8016802c005600a80148028004e00980128024004600880108020003e007800e801c0036006800c8018002e005800a8014002600480088010001e0038006800c001600280048008000e00180028004000600080008000 else 0xf801ec03d007900f001dc03b007500e801cc039007100e001bc037006d00d801ac035006900d0019cab3006600ca0190031806200c2018002f805e00ba017002d805a00b2080002c005700ac015402a005300a40144028004f009c0134026004b009201200238046008a011007f004300840104020003f) else (if page<3 then 0x17402e405c00b7016c02d405a00b3016402c405800af015c02b405600ab1480056c05500a90150029c053153a014a029005180a20142028004f809e013a027004d809a0130025c04b00950128024c04905d201220240047808e011a0230045808a011202200438086010a021004180820102020003f807e else (if page<4 then 0x1f403e407c00f701ec03d407a00f301e403c407800ef01dc03b407600eb01d403a407400e701cc039407200e301a2038807080e001be037806e80dc01b6036806c80d801ae035806a80d401a6034806800cf019c033406600cb0194032406400c7018c031406200c30184030406000bf017c02f405e00bb else 0x26c3d4c09a8134026604c80988130025e04b8096812c025604a809481282a88049c0931540024a049009181220242048008f811e023a047008d811a0232046008b8116022a0450089811202220440087810e021a55c8086010b021404240840107020c041408201030204040408000ff01fa03f007d9574))) else (if page<7 then (if page<6 then 0x2e405c40b8016f02dc05b40b5816a02d0059c0b2816402c605880b0816002be05780ae815c02b405640ac015702ac54d0a9b01552a9e05500a9815202a205400a7814e029a05300a5814a0292051caae81462ac205140a2014311f205080a081402ae63ccc09f813e2a7004f409e013b027404e409c0137 else 0x36406c40d801af035c06b40d601ab035406a40d401a7034c06940d201a3034406840d0019f033c06740ce019b033406640cc0197032c06540ca0193032406440c8018f031c06340c6018b031406240c40187030c06140c20183030406040c0017f02fc05f40be017b02f405e40bc017702ec05d40ba0173) else (if page<8 then 0x3e407c40f801ef03dc07b40f601eb03d407a40f401e703cc07940f201e303c407840f001df03bc07740ee01db03b407640ec01d703ac07540ea01d303a407440e801cf039c07340e601cb039407240e401c7038c07140e201c3038407040e001bf037c06f40de01bb037406e40dc01b7036c06d40da01b3 else (if page<9 then 0x46408c4118022f045c08b4116022b045408a41140227044c0894112022304440884110021f043c558c10e821c0436086810c8218042e085810a8214042608481088210041e0838106820c041608281048208040e081810282040406080810081ff03fc07f40fe01fb03f407e40fc01f703ec07d40fa01f3 else 0x4e009bc137026d04d809ac135026904d0099c133026504c8098c131026104c0097c12f025d04b8096c12d025904b0095c12b025504a8094caa8025204a20940127824e049a0930125824a049209201238246048a091012182422ad00904120023f047c08f411e023b047408e411c0237046c08d411a0233)))) else (if page<15 then (if page<12 then (if page<11 then 0x5620ac015782ae055a0ab015582aa05520aa015382a6054a0a9015182a205420a8014f829e053a0a7014d829a05320a6014b8296052a0a50149829205220a40147828e051a0a30145828a05120a201438286050a0a10141828205020a0013f827e04fa09ec13d027904f009dc13b027504e809cc1390271 else 0x5e20bc017782ee05da0bb017582ea05d20ba017382e605ca0b9017182e205c20b8016f82de05ba0b7016d82da05b20b6016b82d605aa0b5016982d205a20b4016782ce059a0b3016582ca05920b2016382c6058a0b1016182c205820b0015f82be057a0af015d82ba05720ae015b82b6056a0ad015982b2) else (if page<13 then 0x6620cc0197832e065a0cb0195832a06520ca01938326064a0c90191832206420c8018f831e063a0c7018d831a06320c6018b8316062a0c50189831206220c40187830e061a0c30185830a06120c201838306060a0c10181830206020c0017f82fe05fa0bf017d82fa05f20be017b82f605ea0bd017982f2 else (if page<14 then 0x6e00dbc1b7036d06d80dac1b5036906d00d9c1b3036506c80d8c1b1036106c00d7c1af035d06b80d6c1ad035906b00d5c1ab03552ada0d501a9835206a20d401a7834e069a0d301a5834a06920d201a38346068a0d101a1834206820d0019f833e067a0cf019d833a06720ce019b8336066a0cd01998332 else 0x75a0eb01d583aa07520ea01d383a6074a0e901d183a207420e801cf839e073a0e701cd839a0732559c1cc155f072e0e581ca839407260e48abc955407220e3c1c7038d07180e2c1c5038907100e1c1c3038507080e0c1c1038107000dfc1bf037d06f80dec1bd037906f00ddc1bb037506e80dcc1b90371))) else (if page<18 then (if page<16 then 0x7d80fac1f503e907d00f9c1f303e507c80f8c1f103e107c00f7c1ef03dd07b80f6c1ed03d907b00f5c1eb03d507a80f4c1e903d107a00f3cab203ce079a0f301e583ca07920f201e383c6078a0f101e183c207820f001df83bd07780eec1dd03b907700edc1db03b507680ecc1d903b107600ebc0b303ae else (if page<17 then 0x85610a82148428084e10982128424084610882108420083e107820e841c0836106820c8418082e105820a8414082610482088410081e1038206840c081610282048408080e101820284042a82100c201040108000ffc1ff03fd07f80fec1fd03f907f00fdc1fb03f507e80fcc1f903f107e00fbc1f703ed else 0x8d611a8234846808ce1198232846408c61188230846008be117822e845c08b6116822c845808ae115822a845408a611482288450089e1138226844c089611282248448088e11182228444088611082208440087e10f821e843c087610e821c8438086e10d821a8434086610c82188430085e10b8216842c)) else (if page<19 then 0x95412a425404a7094c129425204a309441284250049f093c127424e049b0932126024b8496092a1250249849209221240247848e091a1230245848a091212202438486090a121024184820902120023f847e08fa11f023d847a08f211e036c816908ee11d823a847408e611c8238847008de11b8236846c else (if page<20 then 0x9d413a427404e709cc139427204e309c4138427004df09bc137426e04db09b4136426c04d709ac135426a04d309a4134426804cf099c133426604cb0994132426404c7098c131426204c30984130426004bf097c12f425e04bb097412e425c04b7096c12d425a04b3096412c425804af095c12b425604ab else 0xa50149c29305250a48148c29105210a40147c28f051d0a38146c28d05190a30145c28b05150a28558828985120a221440287850e0a1a1430285955b0a14142428405070a0c141428205030a04140428004ff09fc13f427e04fb09f413e427c04f709ec13d427a04f309e413c427804ef09dc13b427604eb))))) else (if page<32 then (if page<26 then (if page<23 then (if page<22 then 0xace15982b285640ac615882b085600abe15782ae855c0ab615682ac85580aae15582aa85540aa615482a885500a9e15382a6854c0a9615282a485480a8e15182a285440a8615082a085400a7e14f829e853c0a7614e829c85380a6e14d829a85340a6614c829885300a5e5514297052d0a5814ac2950529 else 0xb50169c2d305a50b48168c2d105a10b40167c2cf059d0b38166c2cd05990b30165c2cb05950b2816482c885900b1e16382c6858c0b1616282c485880b0e16182c285840b0616082c085800afe15f82be857c0af615e82bc85780aee15d82ba85740ae615c82b885700ade15b82b6856c0ad615a82b48568) else (if page<24 then 0xbcc17942f2155e0bc617882f085e00bbe17782ee95480bb617682ec85d80bae17582ea85d40ba617442e805cf0b9c17342e605cb0b9417242e405c70b8c17142e205c30b84170413e05c00b7e16f82de85bc0b7616e82dc89f90b7016dc2db05b50b6816cc2d905b10b6016bc2d705ad0b5816ac2d505a9 else (if page<25 then 0xc48188c31106210c40187c30f061d0c38186c30d06190c3056001df155a0c2e185830a86140c26184830886100c1e1838306860c0c16182830486080c0e181830286040c06180830086002ad217fc2fe05fb0bf417e42fc05f70bec17d42fa05f30be417c42f805ef0bdc17b42f605eb0bd417a42f405e7 else 0xcc8198c33106610cc0197c32f065d0cb8196c32d06590cb0195c32b06550ca8194c32906510ca0193c327064d0c98192c32506490c90191c32306450c88190c32106410c8018fc31f063d0c7818ec31d06390c7018dc31b06350c6818cc31906310c6018bc317062d0c5818ac31506290c50189c3130625))) else (if page<29 then (if page<27 then 0xd461a8835086a00d3e1a7834e869c0d361a6834c86980d2e1a5834a86940d261a4834886900d1e1a38346868c0d161a2834486880d0e1a1834286840d061a0834086800cfe19f833e867c0cf619e833c86780cee19d833a86740ce619c833886700cde19b8336866c0cd619a833486680cce2e543330665 else (if page<28 then 0xdbc1b7436e06db0db41b6036b86d60daa1b5036986d20da21b4036786ce0d9a1b3036586ca2ab21b2436406c70d8c1b1436206c30d841b0436006bf2afc05b054c86be2aec1af435e06bb0d741ae435c06b70d6c1ad435a06b30d641ac435806af0d5c1ab435606ab2af61aa835486a80d4e1a9835286a4 else 0xe381c6c38d07190e301c5c38b07150e281c4c38907110e201c3c387070d0e181c2c38507090e101c1c38307050e081c0c38107010e001bfc37f06fd0df81bec37d06f90df01bdc1c815580dec1bd437a06f30de41bc437806ef0ddc1bb437606eb0dd41ba437406e70dcc1b9437206e30dc41b8437006df)) else (if page<30 then 0xeb61d683ac952e0eb01d5c3ab07550ea81d4c3a907510ea01d3c3a7074d0e981d2c3a507490e901d1c3a307450e881d0c3a107410e801cfc39f073d0e781cec39d07390e701cdc39b07350e681ccc39907310e601cbc397072d0e581cac39507290e501c9c39307250e481c8c39107210e401c7c38f071d else (if page<31 then 0xf301e5c3cb07950f281e4c3c907910f201e3c3c7078d0f181e2c3c507890f101e1c3c307850f081e0c3c107810f001dfc3bf077d2a961df03bd877a0ef21de03bb87760eea1dd03b987720ee255083b8076f0edc1db43b6076b2ae01da83b487680ece1d983b287640ec61d883b087600ebe1d783ae875c else 0xfaa1f503e987d20fa21f403e787ce0f9a1f303e587ca0f921f203e387c60f8a1f103e187c20f821f003df87be0f7a1ef03dd87ba0f721ee03db87b60f6a1ed03d987b20f621ec03d787ae0f5a1eb03d587aa0f521ea03d387a60f4a1e90aab07a30f441e84422807d0f401e7c3cf079d0f381e6c3cd0799)))) else (if page<37 then (if page<34 then (if page<33 then 0x102620484088810101e2038406880c101620284048808100e201840288042a8c200c401080110001ffc3ff07fd0ff81fec3fd07f90ff01fdc3fb07f50fe81fcc3f907f10fe01fbc3f707ed0fd81fac3f507e90fd01f9c3f307e50fc81f8c3f107e12ae21f803ef87de0fba1f703ed87da0fb21f603eb87d6 else 0x10b0215c42b085510a8214c4290850109e2138426084b109421244240847108c211042188421082210041f883e107a20f041d883a107220e041b8836106a20d04198832106220c0417882c105620a84148828104e20984128824104620884108820103e207840e881c1036206840c8818102e205840a8814) else (if page<35 then 0x1130225c44b08951128224c44908911120223caaa888e111a2230445888a1112222044388861108220c4410881110021fc43f087d10f821ec43d153310f221e043b887610ea21d0439887210e221c0437886e10da21b0435886a10d221a0433886610ca2190431886210c2218042f085d10b8216c42d0859 else (if page<36 then 0x11ae235846a88d411a6234846888d0119e233846688cc1196232846488c8118e23184a408c51188230ca9b88c21182230045f88be117a22f045d88ba117222e045b88b6116a22d045988b2116222c045788ae115a22b045588aa115222a045388a6114a229045188a11140227c44f089d1138226c44d0899 else 0x122e245848a8914122624484888910121e2438486890c121624284848908120e2418482890412062408480890011fe23f847e88fc11f623e847c08f711ec23d447a08f311e423c447808ef11dc47a847688ec11d623a847488e711cc239447208e311c4238447008df11bc2374aa608dc11b6236846c88d8))) else (if page<40 then (if page<38 then 0x12a0253cac0894e129a25304a5894a206a25244a38946128a25104a189421282250049f893e127a24f049d893a127224e049b8936126a24d045105dc126624c84988930125e24b8496892c1256551c49509291250249c49309251248248c49109211240247c48f05fe123a552848e091b0290246848c8918 else (if page<39 then 0x131a26304c5898a131226204c38986130a26104c18982130226004bf897e12fa25f04bd897a12f225e04bb897612ea25d04b9897212e225c04b7896e12da25b04b5896a12d225a04b3896612ca25904b1896212c225804af895e12ba25704ad895a12b255e8abe895812ae22144ab095512a8254c4a90951 else 0x139a27304e589ca139227204e389c6138a27104e189c2138227004df89be137a26f04dd89ba137226e04db89b6136a26d04d989b2136226c04d789ae135a26b04d589aa135226a04d389a6134a26904d189a2134226804cf899e133a26704cd899a133226604cb8996132a26504c98992132226404c7898e)) else (if page<41 then 0x141e28385068a0c141628285048a08140e28185028a04140628085008a0013fe27f84fe89fc13f627e84fc09f713ec27d44fa09f313e427c44f809ef13dc27b44f609eb13d427a44f4156b13ca27904f189e213c227804ef89de13ba27704ed89da13b227604eb89d613aa27504e989d213a227404e789ce else (if page<42 then 0x149e29385268a4c149629285248a48148e29185228a44148629085208a3f147c28f451e0a3b147428e451c0a37146c28d451a0a33146428c45180a2f145c28b45160a2b145428a45140a27144c28945120b8f144628885108a20143e287850e8a1c1436286850c8a18142e285850a8a14142628485088a10 else 0x151c2a345460a8b15142a245440a87150c2a145420a8315042a045400a7f14fc29f453e0a7b14f429e453c0a7714ec29d4a9a8a7414e629c85388a7014de29b85368a6c14d629a85348a6814ce29985328a6414c629885308a6014be297852e8a5c14b6296852c8a5814ae295852a8a5414a629485288a50)))))) else (if page<64 then (if page<53 then (if page<48 then (if page<45 then (if page<44 then 0x159e2b385668acc15962b285648ac8158e2b185628ac415862b085608ac0157e2af855e8abc15762ae855c8ab8156e2ad855a8ab415662ac85588ab0155e2ab85568aac15562aa85548aa8154e2a985528aa415462a885508aa0153e2a7854e8a9c15362a6854c0a97152c2a5454a0a9315242a445480a8f else 0x161c55245868b0c16162c285848b08160e2c185828b0416062c085808b0015fe2bf857e8afc15f62be857c8af815ee2bd857a8af415e62bc85788af015de2bb85768aec15d62ba85748ae815ce2b985728ae415c62b885708ae015be2b7856e8adc15b62b6856c8ad815ae2b5856a8ad415a62b485688ad0) else (if page<46 then 0x16982d2c5a50b4916902d1c5a30b4516882d0c5a10b4116802cfc59f0b3d16782cec59d0b3916702cdca9e8b36166a2cd05998b32166255b05980b2f165c2cb45960b2b16542ca45940b27164c2c945920b2316442c845900b1f163c2c7458e0b1b16342c6458c0b17162c2c5458a0b1316242c445880b0f else (if page<47 then 0x17142e245c40b87013201285c30b8517082e0c5c10b8117002dfc5bf0b7d16f82dec5bd0b7916f02ddc5bb0b7516e82dcc5b90b7116e02dbc5b70b6d16d82dac5b50b6916d02d9c5b30b6516c82d8c5b10b6116c02d7c5af0b5d16b82d6c5ad0b5916b02d5c5ab0b5516a82d4c5a90b5116a02d3c5a70b4d else 0x17982f2c5e50bc917902f1c5e30bc517882f0c5e10bc117802efc5df0bbd17782eec5dd0bb917702edc5db0bb517682ecc5d90bb117602ebc5d70bad17582eac5d50ba917502e9c5d30ba517482e8c5d10ba117402e7c5cf0b9d17382e6c5cd0b9917302e5c5cb0b9417262e485c88b90171c2e345c60b8b))) else (if page<50 then (if page<49 then 0x1818302c6050c091810301c6030c051808300c6010c0118002ffc5ff0bfd17f82fec5fd0bf917f02fdc5fb0bf517e82fcc5f90bf117e02fbc5f70bed17d82fac5f50be917d02f9c5f30be517c82f8c5f10be117c02f7c5ef0bdd17b82f6c5ed0bd917b02f5c5eb0bd517a82f4c5e90bd117a02f3c5e70bcd else 0x1898312c6250c491890311c6230c451888310c6210c41188030fc61f0c3d187830ec61d0c39187030dc61b0c35186830cc6190c31186030bc6170c2d185830ac6150c291850309c6130c251848308c6110c211840307c60f0c1d1838306c60d0c191830305c60b0c151828304c6090c111820303c6070c0d) else (if page<51 then 0x1918322c6450c891910321c6430c851908320c6410c81190031fc63f0c7d18f831ec63d0c7918f031dc63b0c7518e831cc6390c7118e031bc6370c6d18d831ac6350c6918d0319c6330c6518c8318c6310c6118c0317c62f0c5d18b8316c62d0c5918b0315c62b0c5518a8314c6290c5118a0313c6270c4d else (if page<52 then 0x1998332c6650cc91990331c6630cc51988330c6610cc1198032fc65f0cbd197832ec65d0cb9197032dc65b0cb5196832cc6590cb1196032bc6570cad195832ac6550ca91950329c6530ca51948328c6510ca11940327c64f0c9d1938326c64d0c991930325c64b0c951928324c6490c911920323c6470c8d else 0x1a1234206838d061a0a34106818d021a02340067f8cfe19fa33f067d8cfa19f233e067b8cf619ea33d06798cf219e233c06778cee19da33b0675954319d433a44f38ce819ce33986728ce419c633886708ce02aca337c66f0cdd19b8336c66d0cd919b0335c66b0cd519a8334c6690cd119a0333c6670ccd)))) else (if page<58 then (if page<55 then (if page<54 then 0x1a8c35146a20d431a8435046a00d3f1a7c34f469e0d3b1a7434e469c0d371a6c34d469a0d331a6434c46980d2f1a5c34b46960d2b1a5434a46940d271a4c34946920d23109a34886908d201a3e347868e8d1c1a3654fc68d15391a32346068b8d161a2a34506898d121a2234406878d0e1a1a34306858d0a else 0xb2635f06bd953c2aae35e86bc8d782a5e35dc6bb08e82aee35d46ba0d731ae435c46b80d6f2a6435b86b68d6c1ad635a86b48d681ace35986b28d642adc20b8a980d631ac435846b00d5f1abc35746ae0d5b1ab435646ac0d571aac35546aa0d531aa435446a80d4f1a9c35346a60d4b1a9435246a40d47) else (if page<56 then 0x1b7436e46dc0db71b6c36d46da0db31b6436c46d80daf1b5c36b46d60dab1b5436a46d40da71b4c36946d20da31b4436846d00d9f1b3c3674aba8d9c1b3636686cc8d981b2e365842f8d951b28364c6c90d911b20363c6c70d8d1b18362c6c50d891b10361c6c30d851b08360c6c10d811b0035fc6bf0d7d else (if page<57 then 0x1bf237e06fb8df61bea37d06f98df21be237c06f78dee1bda37b06f58dea1bd237a06f38de61bca37906f18de21bc237806ef8dde1bba37706ed8dda1bb237606eb8dd61baa37506e98dd21ba237406e78dce1b9a37306e58dca1b9237206e38dc61b8a37106e18dc21b8237006df8dbe1b7a21446de0dbb else 0x1c7238e071b8e361c6a38d07198e321c6238c07178e2e1c5a38b07158e2a1c5238a07138e261c4a38907118e221c42388070f8e1e1c3a387070d8e1a1c32386070b8e161c2a38507098e121c2238407078e0e1c1a38307058e0a1c1238207038e061c0a38107018e021c0238006ff8dfe1bfa37f06fd8dfa))) else (if page<61 then (if page<59 then 0x1cf039dc73b0e751ce839cc7390e711ce039bc7370e6d1cd839ac7350e691cd0399c7330e651cc8398c7310e611cc0397c72f0e5d1cb8396c72d0e591cb0395c72b0e551ca8394c7290e511ca0393c7270e4d1c98392c7250e491c90391c7230e451c88390c7210e411c8038fc71f0e3d1c7838ec2fe8e3a else (if page<60 then 0x1d703adc75b0eb51d683acc7590eb11d603abc7570ead1d583aac7550ea91d503a9c7530ea51d483a8c7510ea11d403a7c74f0e9d1d383a6c74d0e991d303a5c74b0e951d283a4c7490e911d203a3c7470e8d1d183a2c7450e891d103a1c7430e851d083a0c7410e811d0039fc73f0e7d1cf839ec73d0e79 else 0x1df03bdc77b0ef51de83bcc7790ef11de03bbc7770eed1dd83bac7750ee91dd03b9c7730ee51dc83b8c7710ee11dc03b7c76f0edd1db83b6c76d0ed91db03b5c76b0ed51da83b4c7690ed11da03b3c7670ecd1d983b2c7650ec91d903b1c7630ec51d883b0c7610ec11d803afc75f0ebd1d783aec75d0eb9)) else (if page<62 then 0x1e703cd879a8f341e643cc47980f2f1e5c3cb47960f2b1e543ca4794154e1e4e3c987928f241e463c887908f201e3e3c7878e8f1c1e363c6878c8f181e2e3c5878a8f141e263c487888f101e1e3c387868f0c1e163c28abe0f091e103c1c7830f051e083c0c7810f011e003bfc77f0efd1df83bec77d0ef9 else (if page<63 then 0x1ef43de47bc0f771eec3dd47ba0f731ee43dc47b80f6f1edc3db47b60f6b1ed43da47b40f671ecc3d947b20f631ec43d847b00f5f1ebc3d747ae0f5b1eb43d647ac0f571eac3d547aa0f521ea23d407a78f4e1e9a3d307a58f4a1e923d1c7a30f451e883d0c7a10f411e803cfc79f0f3d1e783cec79d0f39 else 0x1f703edc7db0fb51f683ecc7d90fb11f6020b47d7953b1f5c3eb47d60fab1f543ea47d40fa71f4c3e947d20fa31f443e847d00f9f1f3c3e747ce0f9b1f343e647cc0f971f2c3e547ca0f931f243e447c80f8f1f1c3e347c60f8b1f143e247c40f871f0c3e147c20f831f043e047c00f7f1efc3df47be0f7b))))) else (if page<75 then (if page<69 then (if page<66 then (if page<65 then 0x1fe63fc87f88ff01fde3fb87f68fec1fd63fa87f48fe81fce3f987f28fe41fc63f887f08fe01fbe3f787ee8fdc1fb63f687ec8fd81fae3f587ea95311fa83f4c7e90fd11fa03f3c7e70fcd1f983f2c7e50fc91f903f1c7e30fc51f883f0c7e10fc11f8055a8aa68fbf1f7c3ef47de049a1f763ee87dc955c else 0x206440c4818102f205c40b4816102b205440a48141027204c4094812102320444084810101f203c407480e101b2034406480c1017202c405480a101320244044808100f201c4034806100b20144024804157f200e401880290042006400880090001ffe3ff87fe8ffc1ff63fe87fc8ff81fee3fd87fa8ff4) else (if page<67 then 0x20e441c4838106f20dc41b4836106b20d441a4834106720cc4194832106320c44184830105f20bc417482e105b20b4416482c105720ac415482a105320a44144828104f209c4134826104b209441248241047208c4114822104320844104820103f207c40f481e103b207440e481c10372a7c40d881a1033 else (if page<68 then 0x216242c085790ae215a42b085590aa215255e085410a7214c429485210a321444284850109f213c427484e109b2134426484c1097212c425484a109321244244848108f211c4234846108b211442248441087210c4214842108321044204840107f20fc41f483e107b20f441e483c107720ec41d483a1073 else 0x21e043bc87710ed21d843ac87510e921d0439c87310e521c8438c87110e121c0437c86f10dd21b8436c86d10d921b03cdc86b90d621aa435086990d221a2434086790ce219a433086590ca2192432086390c6218a431086190c22182430085f90be217a42f085d90ba217242e085b90b6216a42d085990b2))) else (if page<72 then (if page<70 then 0x226044bc897112d225844ac89511292250449c89311252248448c89111212240447c88f111d2238446c88d11192230445c88b11152228444c88911112220443c887110d2218442c88511092210441c88311052208440c8811101220043fc87f10fd21f843ec87d10f921f043dc87b10f521e843cc87910f1 else (if page<71 then 0x22de45b88b6916c22d645a88b4916822ce45988b2916422c645888b0916022be45788ae915c22b645688ac915822ae45588aa91541e90454c8a9115122a0453c8a7114d2298452c8a511492290451c8a311452288450c8a11141228044fc89f113d227844ec89d1139227044dc89b1135226844cc8991131 else 0x235a46b08d591aa235246a08d391a6234a46908d191a2234246808cf919e233a46708cd919a2aa646648cc1197232c46548ca1193232446448c8118f231c46348c6118b231446248c41187230c46148c21183230446048c0156f22fe45f88be917c22f645e88bc917822ee45d88ba917422e645c88b89170)) else (if page<73 then 0x23dc47b48f611eb23d247a08f391e623ca47908f191e223c247808ef91de23ba47708ed91da23b247608eb91d623aa47508e991d223a247408e791ce239a47308e591ca239247208e391c6238a47108e191c2238247008df91be237a46f08dd91ba237246e08db91b6236a46d08d991b2236246c08d791ae else (if page<74 then 0x245a48b0915922a245248a09139226244a489091192222442488090f921e243a487090d921a2432486090b9216242a4850909921224224840907920e241a4830905920a241248209039206240a48109019202240248008ff91fe23fa47f08fd91fa23f247e08fb91f623ea47d08f991f213cc47c48f811ef else 0x24da49b0935926a24d249a0933926624ca4990931926224c2498092f925e24ba497092d925a24b2496092b925624aa4950929925224a24940927924e249a4930925924a249249209239246248a491092192422482490091f923e247a48f091d923a247248e091b9236246a48d09199232246248c0917922e)))) else (if page<80 then (if page<77 then (if page<76 then 0x255a4ab095592aa25524aa095392a6254a4a9095192a225424a8094f929e253a4a7094d929a25324a6094b9296252a4a50949929225224a40947928e251a4a30945928a25124a209439286250a4a10941928225024a0093f927e24fa49f093d927a24f249e093b927624ea49d0939927224e249c0937926e else 0x25da4bb097592ea25d24ba097392e625ca4b9097192e225c24b8096f92de25ba4b7096d92da25b24b6096b92d625aa4b5096992d225a24b4096792ce259a4b3096592ca25924b2096392c6258a4b1096192c225824b0095f92be257a4af095d92ba25724ae095b92b6256a4ad095992b225624ac095792ae) else (if page<78 then 0x265a4cb0995932a26524ca09939326264a4c90991932226424c8098f931e263a4c7098d931a26324c6098b9316262a4c50989931226224c40987930e261a4c30985930a26124c209839306260a4c10981930226024c0097f92fe25fa4bf097d92fa25f24be097b92f625ea4bd097992f225e24bc097792ee else (if page<79 then 0x26da4db09b5936a26d24da09b3936626ca4d909b1936226c24d809af935e26ba4d709ad935a26b24d609ab935626aa4d509a9935226a24d409a7934e269a4d309a5934a26924d209a39346268a4d109a1934226824d0099f933e267a4cf099d933a26724ce099b9336266a4cd0999933226624cc0997932e else 0x275a4eb09d593aa27524ea09d393a6274a4e909d193a227424e809cf939e273a4e709cd939a27324e609cb9396272a4e509c9939227224e409c7938e271a4e309c5938a27124e209c39386270a4e109c1938227024e009bf937e26fa4df09bd937a26f24de09bb937626ea4dd09b9937226e24dc09b7936e))) else (if page<83 then (if page<81 then 0x27da4fb09f593ea27d24fa09f393e627ca4f909f193e227c24f809ef93de27ba4f709ed93da27b24f609eb93d627aa4f509e993d227a24f409e793ce279a4f309e593ca27924f209e393c6278a4f109e193c227824f009df93be277a4ef09dd93ba27724ee09db93b6276a4ed09d993b227624ec09d793ae else (if page<82 then 0x285a50b0a15942a285250a0a139426284a5090a11942228425080a0f941e283a5070a0d941a28325060a0b9416282a5050a09941228225040a07940e281a5030a05940a28125020a039406280a5010a019402280250009ff93fe27fa4ff09fd93fa27f24fe09fb93f627ea4fd09f993f227e24fc09f793ee else 0x28da51b0a35946a28d251a0a33946628ca5190a31946228c25180a2f945e28ba5170a2d945a28b25160a2b945628aa5150a29945228a25140a27944e289a5130a25944a28925120a239446288a5110a21944228825100a1f943e287a50f0a1d943a287250e0a1b9436286a50d0a199432286250c0a17942e)) else (if page<84 then 0x295a52b0a5594aa295252a0a5394a6294a5290a5194a229425280a4f949e293a5270a4d949a29325260a4b9496292a5250a49949229225240a47948e291a5230a45948a29125220a439486290a5210a41948229025200a3f947e28fa51f0a3d947a28f251e0a3b947628ea51d0a39947228e251c0a37946e else (if page<85 then 0x29da53b0a7594ea29d253a0a7394e629ca5390a7194e229c25380a6f94de29ba5370a6d94da29b25360a6b94d629aa5350a6994d229a25340a6794ce299a5330a6594ca29925320a6394c6298a5310a6194c229825300a5f94be297a52f0a5d94ba297252e0a5b94b6296a52d0a5994b2296252c0a5794ae else 0x2a5a54b0a95952a2a5254a0a9395262a4a5490a9195222a425480a8f951e2a3a5470a8d951a2a325460a8b95162a2a5450a8995122a225440a87950e2a1a5430a85950a2a125420a8395062a0a5410a8195022a025400a7f94fe29fa53f0a7d94fa29f253e0a7b94f629ea53d0a7994f229e253c0a7794ee))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<5504) : wantedMask i=outRhs i := by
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
theorem exactCore (f : Nat → Bool) (h : ∀ j<5422, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Bank20672) j)) : ∀ i<5504, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  exact U25CarryPilot.exactCore
