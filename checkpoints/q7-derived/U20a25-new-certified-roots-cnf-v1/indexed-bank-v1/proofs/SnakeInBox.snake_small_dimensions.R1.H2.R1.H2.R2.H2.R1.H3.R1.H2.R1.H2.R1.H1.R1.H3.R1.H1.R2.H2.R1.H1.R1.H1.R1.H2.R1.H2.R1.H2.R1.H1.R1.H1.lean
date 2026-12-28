import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
    let pair : Nat × Nat := if page<86 then (if page<43 then (if page<21 then (if page<10 then (if page<5 then (if page<2 then (if page<1 then (0x4872f8603b24028070603048631d0090e29018406053383224f1329100421080201af143c031e0502318a018040200404318a0180411f1805032eea1b02bb166a40201018090230dd59304f0908030d02160a02070802022a0a09030909032eab028b30027e4f0908100904019d0c40030d0315070201c0201807040302b301c020190611060201e01807030e050203c4041c190c050230e002cb20510f072907033782082913040332dc01c0160a10010e070303c520020518031d0704042901030612050602eb3487290c1001020c08031b02a201d920010f040b080332dc01cf0220040a09070203cd08180808080408080214111c030c05045b33a10401a4040c030306090236ee04350321050336f22d0803041d06030403211403091807032f8d02b449082f2908101409032ed802a148496f09010211090302bd33d2205b39050401af260a0c1a05042d33cf01800e140d2507053793010603d5010603d1010603cd010603c9010603c5010603c0201008040301b333990f1119074f312107080b0403120b050b0305040309010205020031be018602010183010101e0100807040201f008040341050104b43284380c0228060103ad010503a9010503a038040321050102e9019e2e31e1180809372024190b0131cc201805057a041408011001d0010f0c010209040c0a0101c020100f040201c0201c030905011001d70a0e10080706080101c02010080705060132c201023698018c0202018501020402040300,550) else (0x71c0d0709031f0a080133a155081311033c070236ef01083801a80208349910102510080729080401c020100304019f2127090f050308042511070504030c09030425040c030309070133e5040801c80402380102202002021801023001031010020208010233d21c030c0d1c018f070333e5091728030185060333e50642030e7706033c01031c01030c0402022eea1b02d101e9020208070103db2fb103a310542018070201b531bc1b02e00b601f180d1c03110c0230a402e1018021120e150808021b02bb1601b11910060404b5328a431d14040f070332dc507f071a050630fa01b608043607050401060a0403b031021005080603260a09081505040c080703120504039b0832080705100305070a0106010102a101a9163201071003130902318c7c043718082512080201b718082804037131e601832718100f050801061ad20202061ad102023c01022ed903b308670403202002021c0102300103101002020c0102380103180103080802020404020101cf140d0305018732ff01e0030701a708020e020806042d33d901e003071b028301ce1210010707410902328604083404173907022eea1b02bb166a2f3107033192740c2f181928070236d7032404280503031c0c1025050230ff01f00708063b582008043485120807110f2103050900,486)) else (if page<3 then (0xf0385070f121c04010509150b0204b531eb1f241c1c0401170c0a0230b503953302030520030f09012f30871b028301804e121001460a0201a708020707020f070301e0100b030401e001100a0438060201d709100f0533060231863b0410018c050333d43003040c1406032d01f92fd601b0301c0606780b0a030199070f0918050433ef0f07120f083007022f8502b301804020050332b102b121780e0802100f11270b0231b83720206901260702329837060220504907033192743b18191f060236da0c35030436e605300f1c050201c027020431c61b213807180818080302ea6018072612060301af1138030402a301af1237040401c1300707040336f22d08030418060201f008070315050201c03008070513060201c30419100403600197080c04320f070333b62f09172803462007090f0b02318a7b085d0118060332dc01af180f0a110603318a0180600117050401c10619030520401f09080f1110010e0a0232d05c643e0d050233af01fc0d375b20060401c01b0204019f300c24040337241b0a0e0c06031008070520070603019f1c4103040332d001db1012040401e101061c0e1b010205033a03d61a02010c060204b52ebc1c03a90188050302eb308503bf67040435aa08385030050401c01728030332c202e901bd0226050302a72801980f040602a728019f083005230703180d04081d0b0603318a01e11806040301e535b1020533b10280240304338d03d8380319010408080271018007071206060201872d02a52d32a8045c350803378a042510040301b72c2d33d2111f030f2620051c0309030c051100,593) else (if page<4 then (0x189018734c8020606171108033001cf12120c30060201e0130c032d0502160a08781f050332d37128072105043384502047091728070201f92f8503ea0921050301e302a42f8502d80192200a1e080233ac303817141406022f8502b301b7092f05032d33fb01b73018050333ac095d190302021108032d33fb01b345040401c137020436a05f210707050332c401e70a08040401f1070106040371412317040401c126140410050232d5504f1f01390603019f3029030301b501cb318a3e126e19070402d001072d02a5318a01cf0821060301b55b01f72f8502eb018821070401c001200304018e320f1217050336de24190a12050302ff30f9310197380504018e322f030432f004b7020504a80f0709070502019901020b3601030109020d0b0301c02117030404b532ae380505120106080201b55b01f72f8502eb018a39070304872f8503ea0c38050336fb0417030436f60c14030402d2318a2501aa082406032d3488713e2e020208070c0a0330a1028b30027e4f210304140a012f9002f8041f14240f1a1309010601900a060107010612210a02318a01801f221622090702328a5d030117010207080201db100e01020304070201c00f111f0311060101b11ac6020201b31ac50202328804018303024001023001020801020410020133cd0411076e08100202420a0233f20c0a080302020807350a0201852f34bd0265020c35010301230c0236da0107038c180206039b142904061e060201b35d33d5020a0204260c022c01021d1f030205061d1402019c0b08042a05075b33ae1b027c0f10230204010902180f051000,593) else (0x30c0903150719070232c62f08060201a008112b090132f003e707181805032d5b2d32d357204039080433e701f00f0a373c0f0d0f090301e30d080720050232f003a641071424060301b7280818040201b530a502f16011012f070331b87a064017090f070201c11e020401ef010801bd2001b60812080712080334e56b0708190f080a0e090201892d31ba1d03ca07490703338d03ca0f0a0e29060301b430a402e0018a0711060430a403e10207070a071908035623018703045b34b8020634d6380501a2040501c01f08110724060130a402df3a0302040c343001110b022d33f901df120e050301af1138030430fc0190084f1105042f34ab0d01b3040530fc01900858040501c03008070321060101b11ab6020201b31ab502024001022d33a901f807213306022d33d901f0080724060220010232a96e0c09040208010204200201038c090309031c2507020c038408020b02151e13090236da28020636fa081904060e060202850804032d0807051f0901319179261811082107022d01f931866f1c042c251c0902318a6f20022f201807024330df7a064021060331850185241802021c0401170a0230a102bb01802f04052f853f02fc26091819100802318a018040200f0503600e080903060807120e090b02328a0e1808060c17110705041b0c01318a0180370a16210603318a0180370a1f18011a080133d16116380402318a0180410e0824060201895b33c9021c601f0938090336da250335040301bb140c21040332a55940241b091803080232e14e01fc024201810301170102180c01039538040612030315080131b8019f18183014050700,603)))) else (if page<7 then (if page<6 then (0x1c0201008070306013796020f0705040502050c0a0230b630024e304f0504081002120c030201de020e020d0504080210260201c60109060802010d0f0b1024020206120035bf01041201030a083c01980401123a020501930501123c05187b050101e132f6040b0f23180712166c0b01018701e132f6106c0c0b610801123c05385b0501018631ac01a8480f061a40300703520c0101b3018733bd145324500701018933a31812025a180408490a0136de080c030336da150318040236e3130903084806012d2d2e2d3284141101f807030c1217780e0202e012033954050236da0c0c030336e30305071c050233a34c030c1018060231d802da062a240441070301b52d33d0040194050401b32e2d33f25a1c090f0802028e33bc0408550f15010b070a0201b55b33e76001021c090b04440b0101e0100807040301d709100b040341070101e1338440432105021010020218010308040c04090503080802021c01030c0103040440030136e308040321050203a4180403113f0601318a1f0e124137060331865b20081c1c20070231865b20083d1b060231865b200838061a07025b02a7318a0180082f0719080202a72ed802d10e0b0a020c2f410a03318a018008380403318a6f20022f17060232b20608380801020c08025b01f92f8502b301804f06032f8502b30180400f083c070132ee152a1110030459080231d00807062a111007080a473b0c0132d458062208381e35080131b87a06085905025b01f92f8503b3372a060201f92f8503b3370921060231b87a0640170a32070136da0c090324090603038c0c090329050436f210020510038c1c09031904062d090101f730cf01801031372b050800,623) else (0x1bd12020601c30c111e01090f070101c02018030401e10e0907050d0601082f01802908110608080201e1170705030a0601380102180102300103101002020801023e01031e01030e020803010401013e01021e0102300103101002020e010238010318010308080202060202012f33fb42027c30080721090236d1010703930107038b01070387010702ff402010080601070800021e0a07070709010e0a0a0202d219200704130603019b01ad02082908080806080a0302eb010702e7010702e3010702df010702da010702d7201008040402b3182212060703040409040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f008060141050101bb350f030201c0300807040230030606040201c0300e030301c038020401f008060121050131f5150f111509016918090132ac2a56402a15090810090a0201c0201807040201c0201e030301c038020401e018060111050102d75028060105040612100a011001d0100e010504060a090101c020100f040201c0201e030301c030020401e0100e01090501042c040802051d04060900,413)) else (if page<8 then (0x2cf040806105a1006020e0220190d04517f050c100106070301d90719040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c060101e001180605050301d7190f03023306022d31d301b81f09100f3a08670a036001970809073206046001900f091f1a0f0f080201b7308503f50d290408070c0c090b0101e019040205050707010a290609060516070201c02010030401c00f18090f0306070130e60180402010050303d730dd2702065a1e0809340d140c023487320631070185060433f701c31d251008060201b828100f3a08670704019f28082104042d31fd018e11411e010925410a0501c020020501c11f10030432ac3050018404090f0f0803080e0a0711050401c10629010e05030a764019120f05070401c02011040a05030801d808070a04020503050a0201c0201f030401c030020501e0100f030204060101e0100f06030501018e322117070503018e32201801060f0208090010100202180802021e01030e0103060240030132c56801fe060c01860130050207220c0120010230100202380103080802023e01030e0103060220030101c0380705090a1807015b33e76001271d03010e090102160d0102b201c30c111f05020180780705091006021001e10707090712070130010220200202100102380103180802023e01031e0103060210070400,504) else (if page<9 then (0x348f01ad020601a7080623040501af300206348f01b011070811060401c001060f03020430050501c1010633c6404510052f060531d0172945040e042e0805348701b52c030534a83501aa110405180703020c0806042e34fd061e5a180e051e07070b0301e70a080605050201c030020501c31c110f040401c038020501f0080703021c0601338e610f070918190f190901318a0180370c14210602318a7b083d2018060204e12fda01bc241c030904101f030e20100e0235ab021c29371807060b1401040e0d04192603020c050502eb33b5373f0a050632db01913f030707070504180a01318a01800d3339050234880180570a180502348801804f200901170701328a183f0a07110603318a018060011701021508012ee91d02b2776226060234a6019d1a3a0e050334a6019d1a3a070710070232f004aa0d070907060235f6562a2a18050302b301c02018040431a702b301cf20090106110801338d03944f1e120e13070201b22c03010e050e070201c0201807040301d72404030e050101c11e1907140d06012f339177330214300f0a1f1f120e150e02318a01804020180503329302ad48086007090c08022ed802b2018038280504318a01804020190503318a0180570a180b06020381318a2d0b1f0a1f27100908300104070f0231b8414010462806031e625f19070519070310570a4f270a0e050b090334a9780a021c172107042d33af01bb25040501c020020501c11f18030402bf01c329040807090704018a45181e0513060536d608490705050543380510030407070301b70a3803044601ed01a61129050502b301c0201906050c080800,602) else (0x180810030140010308020e030136cc4d1f0203040d0701420103083802022020020204a201032018020230010310100202018d333f03033001031008080301400103200103211ab20204231ab11e0206050120100e01077d0602400103200402020202040301201f020231e8470204300103610104100f0109040061480c0305073507420f0f410c0101e0100807040301bd01d60107120906033e09011b02834e019207090f0703767a19030533fe0712030501e010020501e10f0807040301e010090605050201e0100f030401e018020501f0080703023c060132d32603486739060102e931c3113f78050201892d35a10f0415060533ef0f020734b96a0e010712060536d70f0a0f080719280801348701bf02080720060201e1170106051b060201af1435030330a402a301be0230050402a301c0012f0807060202339f38018a2e0b060332ff01b808030421060101c0300807031e0601329702a80402019720060233ae29018803057131e601832718050301b1102f030435ad7e12070920060f080301af12300e04030e724f29070509070301c027020501c126020533df01dd0206348301b9231107051c080800,434))))) else (if page<15 then (if page<12 then (if page<11 then (0x2b101dd021a0201090305090101c020100f040301e00709070803020c080034e1010133b0010132bd010133dc0102038b018702010180010160010140010130010124010136b84423030122010110010101fc03040e040101e01e01090b050101fc030909040101c020100f060501040101020b020001cb30f7010b091102013c1f0437370d01032119040f24060103af010503aa010503a7010503a20105039f0105039b0105300c0222203006040385012120040c0222080136ef1008071108071f0801594016290702081001150a0101c0330507040201e233cd11018a0719060435af7229091724040f08012e2ed802b2770940172d080202cf019807051c1c041807050a0b0101f008070302130602379903041701020c070236fb1b0a17030408070a0900018001011010020218010308084003012001035919fa02045b19f91e023e050120043c030134ef71370301048220020238082003011e1ab802031e1ab7020340010308021e030102021c030101cb2fa1018801b60832010701970902103002022020020204a2010320100202380810090400,410) else (0x40010320010304020e03014008080301043c020220200202201c020230010310100202300103100c04030101c020100c030501400103019d3382152904032001031002020d0400018060100c03033e07012d32cf0180610f18060233d1611b0c0402027e6010020d0603018060100c03050302b301dd031d040401fe01eb060c020906022d32cf7b08382522070332d16b10086d120603018060100f04040180601c030502b301f0020601807002065101801f030601e0100c03030638070134b00f15036410080102040517210d0130e3039d2b070a020a0702038c0c41030436eb010603ad010603a8010603a5010603a00106039d01060398300c030918060133af02a0071504403b0908030904140d0101c0201c03030e0601048931e1045c41050331b47e02611b0c06025b651b101405032d358d5b045c0505019f1c41030401c13b020401c11a21030401c020020501cf1c02181c050401eb021804140403070301e11b020532d07477110102060302fb5e020702ae01aa1c0218021a0201090a0201c0201f030401fc0303060402048731e304253741080408090135cb0c080a0e0513070233ad323707170b154e040106080c0202ae01817e03043a03d4021a02010903050c0a00,460)) else (if page<13 then (0x40010320010302040c0301200802020404080301202002022d31fd019f411e0109670803201e02021010020230010332ac01c03f0a07110603100103020e020f040030ff01f00f0504384c0614090233a16a060e060502018060100e01053c070130b71b01fd542c5d0310180902018060100e0109060202b770040a01030607020180600d120404018060100f04040180601e0305018070020601e0100e01050438070136e60a290f061b060136e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a19071712080160673701111027070460673701111f18070435ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a1701060b070101c0201e010905022f864503c7041a010306080201c03e020501e01e01050408060101c00f14100c050230b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e030120083803012f8502b3018040202b060133b1040c04080601290f0a5a0b024001021001020420020102a432a3020208180201318a6120105e0913070110300202201010030132880a02065d0c060e0d0900,436) else (if page<14 then (0x2eea1b01bb0196193128017709012eea0198340a01960c0d110303100a2927140f0201e0100f03023c060101e01f020501f00f03020438060134c4500a26262a060104872f8603a9096127060101c0300f03021c060130e901d501b7070929060908190a01019e2f85038a100189050230a3038a10206905023381107613040201c0300f030301c0350204020a02290a090602338110018303042eef038a10086f0c060401c03f020501f00f030204180601328f200183030234ae03100f040230a20390030710041559060a0e0b0131e1010431c320200185040231f9200183030301c0201f03020c06011731c2202066200b07012eef02ea40030401b101af2a20090180060202a52dfe03a2200403318020170971050230a302f32f090c0e6e070201c0201f0306050220200185030331b11041030531b1210f051c156f070301c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010160200202700103101002027e01031e01030e024003010180010320010310043c03010180010320010310010302080202040438030140010210010202200201081802011030020220200202081802022010100f0400,445) else (0x40010310021e03011b01db767a0f05043b080240010310041c03012f8502b36120105e060230861b02d8018230180602028a60601f261206023392027b0303400103100103019d3397020408783e0908050233d701e52d07070502020602020404020233f8482a0186040433f801ee030704031807014337400917050136f018110e010915070132ef0103432eac03ea030331d9023b03032eef03b337400402103002022f85048a020330b801c03f0355050320200202200103101010030101f82eac028a183d0b603f08062f34b80183180f090807080330b61801a83f0a0806090f09010180403f0a071106020180403f121005024001032002020222022a0d092641010e090103db2f8502af5b045c44070201c00f3003061b06020180403f090b100602348f69671d07050240010320040c030101d110061830050201e00718032d050232ac0180403f0502210702018d33170a1e05022f8504aa02034001032008020235e6030704030a0603020602020401030201914d030a12020408090136cc4d031c0207050701018d33201807050311080031e601022f31b702018004012f851a02c739081f7a070131ad3708017905012ed2181b516a018f202011280a022f8501bb01af141d100603318a1c03110c0309041878100b00,477)))) else (if page<18 then (if page<16 then (0x36960a3e050c270a0e0803070801101d0a09070302eb308503f30c2711070510090132ac245c5f081a070107100a024c3303020202020608040c3303020406020c040c0a012ed802b201803f102a0602318a018708022f21180b0801038c0441060e07060236fc1d03030533a40287018c1c021602010912030b0201bb061f1c040433af01fc020a14247e031b0102090c0136e339031409070601601f0302041724070301c01b21030401c0201c0303060601018d2a183004022d31c2018d6001980708074a090301e32d34c70711480603019f222017070502402817050518060301c02117010605060101be1d021c010207070201c0201807030214070034843b040201ca05010180010104892fd901c91f07020305070f1a19274f0e011b02d1018903031b03d1092004021b02d101990303101040030120010310023e03012001031004020202023c03015b01f730f00180600102250f09021b03d12903032001031008020202060202040438030132f91b3708213037070101ff060a20040231860553281817060232c51b02ce7c10201030080132ae552b1828442b070133c401032e338006127705023392023b400402202002023392026b0303339867020333b54a02033010020233b2126e030332914f02047032d63737040334ab0104019d3390070920050101f00f05051e1906022f86028b3025018a20090808024330b70180403f0a071f110900,526) else (if page<17 then (0x180403806040401c03b0301110502018040380704040180403e0305018078020601c0380601050c10070136f0290601050207050e090101a320020532e102c901881e040501c1021d1e040361241d02011b060336fc010801be0108241d0201091201090801038e2316020109120102070a0101c0201e010504060134c612640a230e10070260019807120f38060332d42501b22107050201c02018030403018e301d1f0204031608000180010131b81a1603071007080a720a016001010801020440020128010124010135ad7e0711312206011e010110010103e01637090401380802010402060301308601e01c157205023c0102380802020404020140020215040001872d0187019e2d5b2fce01af490722730c0101b52d33d00401940914070236e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c0424070136e4010534d437020432fc7d0334040407061b1c0414060203953802020212060201872d34e248030203300f090336e3010603a5010603a00106039c01060399010603950106039038020507050307121c04060e10140b00,431) else (0x31db047c0302308601052fdb01fc156f040201c0201f0302040601329f035d2004025b028f31e1102e050531d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f0010201b201cf29071111600701200102080102024002011030020104a82802012d32cf01f8071110202108014331d9066104024040020278010338082003010180010340010308041c030104c0010201c03807019004020180010340010308100202040c1003012f8501eb01e01f0908032d08022e2ed7028b01c03f090810090901200103081808030130a102d82a281009600c05090140010320010302040403012d31aa02d423180601500803201e02023808020201c03e01050c0187060338010318010302060217040036e1010603a20106039f0106039a01060397010603920106038f1806011130060136a136072101190707020180350b350406060236f00906011c030121080135901b7e070708120705019907120f1a0706034001883601051c1e060418600b05018040380601051c070132f11b03d21230070713080132b6018078030312060201804137030401a907030e2a071110160900,424))) else (if page<19 then (0x3b2524103024001020820020133ae21060c026418070434b3770e19194107110e230a0201ff050d1e120502021e020134a21709200180101807013298710b052057060201c31c20030e1706015001a807120f0f20070201872d31bc03a64838180702101002010830481f07120f070133ac019f020232ef400202083802022f85048a02032eef03bb4f0303202002022018080301348859104e21200602318a018d330f080a17070202be2e32cb437a160707016001980703152a180702018040350a05130602081801c0030340010320020603010a08781f2305060140010320040202358f022e200a1703070201c021180204050101bd120e0a1701050119090030a201a21001c0012e01910701338801b71811180301850701328a010231e101022d31df02022eef02f04303022eef03902303022eac03ad0204018005012ed702f4407f04012f8501b301c01709220579080133a5200e127105012ed701b3019f22371806022f8501b301c01709220e700801308a01c020180316060231b0180202021c18030c0a0a022f8501ba01b9170732016f080131b42c05132007090810090a1c490d0101b501b52eef02f210694807012eef03b33d43040101e0180703023c060101e0180711040201e01f020501f80703020c3006012ffa1001c0171803100f460902308a7c4420180a0f2b1b09022eea01ce7c442030012c1a290a0130a303a3170861050203903807030e1006013288047c04180500,541) else (if page<20 then (0x39e0106039b010603920106038f0106038b1c02011130060136dd0106039f0106039a01060396010603920106038f0106038b3c02052f35830672031c061d020109180c012cd6067a06040101bd0a020601c007160a170105070102831e1e031b03031a0800018001012f2f2d33e10264070807510a012d32cf01f80711014e070101fb0411074805012e2d33e701870402028e2f32f5306f05025a3385014050050230f501ff061337232d070234f901032d34ce020334817a2003022d34e602032f33f1027304032d32ab01f803544806031808020235b2050199030332d451020434c6126e03035d33e7671f0403038c0718030335bf01045b34e807030334b113370346060140080120010308023e030101ff030e13040220010308043c03010233cf019e0105050233cf060e0401860103023b090101f8010612040301f807030f1e0502359901032d34ee02032001030801035b34ef02045b34ed020434c2060180030403931801100402020e0202040c30030134b80a087804030a0851271f28060132f9033047201b25070132ac01b0103f03020221080133ae06126f20190600,421) else (0x3299080873040230a3039f1b0271050231d03f0505071a060a6809022eac03e0020302f0704d03023e02b13c021f023e030914021c0c0003af01020102040e101b250702202002023c01031c0402023e01031e010302020180030120010201fe010908130502040102024002010180601f06030835070110300201338f6007050c0c0402060c290b0101fc03041e1a26060101f731b724015b25060101fc0309191f21060140010201fe0102071823060201fc03091821050240010331f81a2503050a2c200802042002010818020103da31d511501b01242a16090131df403a20200606014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02040301018040201c030501403e020220200202600103201e02023285432d020f05023c01031c0402027c01033c01031c020203012d01ca31dc610403018040201e0402018931bc206f1005024331dc020431df407d03030180403c0303018060020401c0201c02011b060004b1010101c0201c03040201c0201e030301c03c02010181050136dd1c020111301a0700,404)))))) else (if page<32 then (if page<26 then (if page<23 then (if page<22 then (0x180010102bb01f830f603040e0f02053604021b610e012d33ad01fc0c0344060433af01fc0c0f384c06031c0440030103f0010220010304023e030134af01ff12160402200103040838030120010304100202020e020208083003014001020420020136d703221d031e0601018633ac28083820011a08012f85028b01c7182009060301c01f200306081307011010020101cf102003060f060202a13e3a7a0e0c0601202004030134885828086c0403070104ac010201c03f1468040233c20180550b1f09083108026003031903061a031c0902038d02420418050236d7251d0e040301c03f0306081106024001032002021d04003286010231dd01022d31db0180030130861001a12f1c060604740901308601e01c06010d060231a24206081006060870090101e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060101f731b70180240401319c1b0180061e050131b60401830303039d0106039801060394010603900106038d010603883c03030e10060131b7186806120c06011a0109090c050201872e31bc01a6300190152212170f09080102150a021c1007080517012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080231f920087b040231d9401073021c0600,483) else (0x1801b70a062003150306200a00018001013281080872040132c51c02cc01934c05015b33c5086d040333dd2219100f09012608031e0240030120010302043c0301200103020838030120010302100202040c0202080830030135ad01930a20220501318a02880206010f5507033e022003012d31ab727e0f090731012f01090f290e0234e8437e0a080d060332e102c901880e0a231f070135f7661f1a0605020204020235b2024037031c23031c0901011a020b1a1b060101ff0608221805024001030208020234e8437e0f040635ab027c040b0a0623080335ad01840c171907060201ff021606260418070101091b1d02010913080132ee10317f050c060201c31c200a0711060140010302100202080810030120200203010180601f090906290702019d3191018040480810011f090032b20102328701021732850180030130b201c01d0a170604780801338201be054a73050130b201bd0624210870070130b201bd0624170613070230b201c3242604032f861902b1490710040b080330b201c31d28050a06022f8601a101f20710040b09080330c001cf111f0504016908012f02bb432eac02eb018006022f02bb2eef02eb255b42070101e01e01050438060101e01f020501fe0105040830060101c03e01050418060101c03e01050c050201c03f020501fe0105040810060134ae010433a5018903100f1e0600,511)) else (if page<24 then (0x18732f304180a08027c08020180601f03020c060201eb01e01f06040332e14c02850e0b601f05010b0a0203db30b201a01e221e060c0e1f090b030180601f030605030180601f05040401807f020601e01f0302040806020180601f0505073007010180601f060b01022d08011b01eb667a01021c09010e0a022d01f92fd6026a740c061633111f0c05070f020180601f0a080606020180601f0c08042907010180400b34031e060135ec10102638051c070131b2018d020826061d03080235f760031c060b12070401b55b33e7600324100b02011b0b0132ac01c708300302021a080135f7630c1009031403060902713191552b400f060432ac018047083505030180403f030204180701018040013e0505060202bf338b21101109050917350a0433b301ff2121361030050401170b011c01806309031005041c09031c0180630c100903190b090235f7630c10061d02010a110a0130e701a52024291320401f09080f110d020180403f030401c7041c18030e06020180470830050c060235aa01072d34e93f081801a0060430a1028b01c00305702f85028b556b05052ed7028b655b040535af3c403f0404018040033c0905032d34e93f08380180060535b03b450a30050535af010734b07d0207359815019b0306048931a2070e0327602003060a030180403f05040401807f020601c03f0302040503028a6060450308060232ac0180403f0a050335aa08380180040501c10e300505050301c03f0604040332e15201ff050c313942040107100c010180403f0504090f0701019d319101804044040c0c080130851c02d85b5718060232d4018018071110200f080201c10e3005050e060235ad7c07122603070707090a0132ac0180403f09080907200900,643) else (if page<25 then (0x1b532c601801805190e2a03130a0136fe041904060e0601028f2d328b01e0100f030617350c03090d01338d03ca0711132c060202cd3e0503300a0e070234a908067211050501b70a020501c0013003045601a801180920070707050a0101c030080703022407000180010101f83197053d027b06016a0101432eac03b33704022ed702cb070e031f111f090903328a082f030231e40718050c2d4007010180010320023e0301018001032001032f8501cd01ff140a04060202023c030101800103200802020206020204043803010180010320100202020e0202040c020208083003014331d9025b040232b206020332860104329c020457040232b20e0203328a084f0302404002022f850104432eac03ea03032e2ed802df0b0a023b3808033280180817080a26070320202003010180010340021e0301018001034004020202021c03010180010340081803010180010340100202020e0202040c0202080810030130b858681709270a2620110f210c0001f831c010010608061103030b37720d0102860180600f10063b070101b5328d01800f401107203909015b32e75f210f520225080232e8750b3010030c0a071f03060c025f30700504030180601f03020438200800,456) else (0x380810030104b401020180010340010308040c0301041ad00202041acf0202400102100102300802020208020143329235018d04023b1a9602043d1a95043c040201ff050d0f2f050230100202300e02023808020238010308060202019d329b7c0e0302270700432ce70180030136e1050a180623060136e1010603a20106039e0106039b010603970106038f080601212006010180403803055b339301c11b011b0601050c0a012f048530a03835542f070401c0032d0807032607000180010150010135af7c1546040108010204400201202002011801011401010e010132936e0c090401400102380102040802013c0102380802020404020140020225040037040c04080703020c640a0136de0d07030403941503180425060101892d32d901f0080741010a0c0b220c0235ba044045040434e04d0190030536e3010603a4010603a00106039d0106039901060395010603900804032120060136d703110403101918240900,360)))) else (if page<29 then (if page<27 then (0x32ff1020030231ac01c03f03021c0f690801339001c00f210f0366070133c61d020232a020020330c101f007080663060132ee070404063b1e0862090131c401c335030431ab01cf2911040532ec030c0c092004080a1e600b0131c401b70c240a30060231c401f1070c1c050330d002c42107170504339421070c04071107033288380401050203190c015f0b0132ff1046030233c60103339801030390133d03021d2043030102d3329010043d050302d33290102021093f070101f0080703040602060103023c07015a33a026182f1029070101f0080721040201f00f020501f80703021c20060132ec3f05050710010302134c130c0133ab070977040231fa10100265050233c6160c4c12050133b80e6e040e050132cf3010018304022e6f30a901c01f083a07032e319601c01f19290603339701046f32aa20590605014531fa02042f31e030100185050232d201042f32a5047c04022f3290102065050230d601f0080406021c5c08023291186814040232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f0302042807000180010103f05002013c1a9802023c1a970202100102080102024002012020020101fe0118092017060140400202780810270400,474) else (if page<28 then (0x2d33a901f807051c1718080130cb01f00f050418161108014001020810020133cb04080664061018200f0a0133a538065404022d33a901f80721050301f807120f21050201f80106210f12060234a5146a07070c25070334a5146a0721050434b96a07070812170a0802020e020101803d1229070509070133b55a020233cd01037131e67a4004020838020233fd010332d501aa020301b532f2112a0180050333eb4002033010020233ae30500f040234a7112a0180040434a7112a2957060a070233fb010432ca37020302fa21300303019d3390020433de4f0709040230080803012f31bc02fc6b0749060201e22fd93702b007090511411c0d400c0230a402a301af0f211906020230e001ef0830183806711305200c032f34b86b07211711070201852f34bd022d370742080336d70106038d01065001a8071230050336a03707142e05035001af1206200a070708014330e570503807051b1424120b0201af14240a0805024001031002060301400103100404290400018731fa100189040133c4010232d40102019d01032d32a90202329301023383010332d5010331e643020201b430a302f5022c05027132a3020430a3039d020433b40c02040180050133bb010332cf402069280500,462) else (0x32857502050e050134ab0104019d3390020432fa02080b040132857c040a04013592051a40050501349001020187338d02027131e601bd03027131e030100183050201cb2ed803ad700402338f0818630402318001c03f0505170f5112090234b20103019d339702033381010333e351020332910180060c040271329b02043285018008022c0500018001015b34b377030334e57202032f34bd026b10050234dd018202032f34bd027304030808020233a75e020333d70671030401b63383224f0f050333fe070140040110010308023e03010233d70a027a050431d0172945040e01033d090110010308043c030101b432bb020501b43384020602d231e66b0718050301b432c20810040332ee1007295709060333ef070f020705035b32d101f8071206073108012e237003022d5b34a2160a6821070234af0206066407070206120a0234b96a070708040e2f080135e301032d35b8020302be32f4020431d9018f020334a8080187030334e501045b34b80182030310010308010301e334dd02043485010433d701800601200502021e0202041c020236d30c20030101e334d7060103021c1f290900,427))) else (if page<30 then (0x40010302080803013e010201fe01051c2d0502301002020e022f03003390010232d301024332d102024332cf0180030132bf0e28200a18060232d83107070907050d59090101f00e010938050101f00e0121040201f00f020401fe01091820050134ab040f0301338a010432c901044532c7087804023397022051040201c03e010504082e070033d40101018001012e33d301840602066a030308450b0131ba021e7404020c044003013e010132c2140202100103040838030101f0030c03061823070110010304200202081820030101891ac60202018b1ac50202400102300102041002010e010132c9018002022f976e01b60a460a660a0909012c1ad802052c1ad70e023e05023c0102301002022c1ad802052c1ad73e020e05020c0402015b01b531c43801800a2e080a0224030f3e0e0201f0030c031f0619030801022d02002fb30390018f030133ab040f0182040132d001022d32a5020245328f01800301030c0c0920020a0222025e0b0101f00c030938050101f00c0321040201f00f020401fc030918200501019d32900401830e2c0600,407) else (if page<31 then (0x2f33a70196026502030902330a0201b532ee020406020c64080631050b0d01012e2d2d34a02020501917060a0c0135b208061032301e20080201f831ce184f040333fb0104019d32e0020433c63730070905010180010340080803012fa002f40517090c54070234a217092048380a063109002d2e31d902d10e340e2851090101f00f030204380601338509104011070f112909015b33b301866a0708060433b301866a0906031e070201f00f03021c05020192020b0109050301f00f020501f106080306050301e332d76f043c55060401f00f05030401ff03020418050235af7c0f09031520070135ad7e0f0918011f070101f00f090315031d070101f00f06220402702f8502bb255b2f181908011b01db762b4f0f030621090231ff01f00f0702180306170901019e31cf1623087f060201811e213f040201ff030607110f060201ff060a030401ff050407180811070102bd2f32fe050408010906121d0504181010100132f10e061c4e220e12080201b432f10e061c4e1f030f090333856a010e130e01110e09012f86028a019f08191f2907025a2eac028b55018a2009070230e201a404183f0504018041023c0404048931e1045c20030607021c028a01c12e1305040180403f03020408070132e15201ff212136103a0802018041023c04032d33ab0801f10608210f0a090201b50c1e250507300700018001010e024003013c0101100103020838030110010302200202081820030101f00c03211d05013001023e021003010c010101fe0126020818082f0800,569) else (0x4001010a010101a50102400102040802010601014040020201c1370721210502780103380802020404020103df010303da010303d6010303d3010303cf010303cb040333040003ad041d03040236d703041e040536d70108038c030919040536da1e04030536d822021d0201090701452d99067a060501595b33c64048090f081d010405320d000180010133be02047704012fa002ba3505050e096f080131de01f00708061a40070110023e03011004020202023c03011008020202060202040438030102d231da0c290505174827090110200202021e0202041c0202081820030101ea01807f0603081f07012fa002ba0c29030205170e510a02404002027131e67a03033392023b030333983702032f8a02c930080c33060301ca2fce01fb070d2806031030020231f201d429020c0c240702019e2f8502b318070806018a20090234ac0c2905051748070335aa1030030534a217294821171007013392018f1006130f305908025b34d0070e7b0f210f080101800103400103018701e332bb0e161a020e080134b96b06030507012b0d0901018001034004020202020c03011001ec030a03340b310800,428))))) else (if page<37 then (if page<34 then (if page<33 then (0x780602030133ad02820b062a0a370711300a0201b533a9771030050434a20f01072969060334a2100729571220070233ab018d6b07210f11070201805f100c030137070004b1010133b601023388010232cb01024332c902024332c70202019d329b02023383010371010431e6350202019d329704018004017132c30408780501338a010433b404080276050101b430bd02ca3b030271070101c0380601050c70070132f91b1e0a071063070101c0380601051c060231b601c3390212050301c0380711040301c03e020601f80601050c050302bb0e31030601c80f2c0707070310080231b601f51209040431b601f5150305318a01f8100206010f60080131b601c03828015f060101b12a070e03100603101a070707030d070408102b071105060198083b070e030607030e520b0101c0380601052b060201c03b03011c14060201a33f070710050302b803152a040501cb38071704041e21070704053f070304090712070201b7182906012106037a01c0043b0a080f0f080201c038072808050201c038072e0205022e213e0801b6030702151906040401090107080805090151170171329b4b35040133f501fe01050c1016061c280a0101f8060121040201f807020401fe011110200501010d1806130505070a1004520c02070f02270302050707220a030a3503020505121908030a350307170b0e470a0901712fb203957c040201b430a302f520601c043608000180010142330200,538) else (0x1f801061110050201f80711010f05025b32cf01f807110e02210801080103022002021010020201f80711070a050201f8030421040301f807111001200601368036110b1f050134b201802202490b0c1c0803039803041f0404039807051a02041d07015b32cf01f80708171107022d33a901f803052f33a9019202640721070301ff050d0f0f12060135ad01850e2a0402018d1210301907112708022e121058111f06022d33a50601f90608131d080234a20f0e23482106032d33a901ff03052f33ab018d720819060334a20f31480f12060334a217294804052d33a901f80711050433d801857a080905042f33ab01f8030734b96a070f0405019907070804052f33ab01ff08070210070334a5146a07130e060301e332cf018078180e0217080234ad01807e1514050335ad01930a0a1605023485018006731e0c14070234b96a070f120f060301ff081a0e080a06017132f24c0302400103083802023e0208030134e8437e06040501fe0105090a29060201fe010e0a09050335ab02116b040b0d0620090235aa2020500a0c1d070201fe0111170811060235ab02116b0f040f110f070a0135aa103048040536d802041e1d0205070101ff020c0a2c050204010235901b027c0e050534b96b020b0135060301b55b34c80216062507032e35ab027c040635aa404107040536d701061e1f05035934d202116b0708161a030201040d01067e7b06110703041c04030b014001020802370300,539)) else (if page<35 then (0x1ff060b030333ab018e6a070a07060302b11801880f0210060201f807050d040332fa01f807080a050301d201ff050c010f060234b96a070807040e070201ff030e030d05022f8602e07208100906025b32cf7a027c071107042f5a34c9070f020e070334c90711010d0220070101f807050c111f060101f807030e131d060101990707080120060234860188056b07051c070301f807140d0f11060134a20f0e03206917090801039a02060105080404080414080c01010605060709061a06090101b630871c0382480304110f1d0103380d0003af01023808020206020180030140010308047c030102a3140d21070772070140010308100202040c700301029c07050c310707056d09010f02a0080205181e05130b620b0140010308010302200202041c02021010600301348d402056040233a538020332fc5110030332fc5a070654050102a620202108060150080132f102040d234806022e2d34a220204149070101b633c906067b050201b72d33e810560503060240030134b306090840191633080132f102047818050235ad027c071131060108010302103003012d34b96b060807042f080135aa01062d34b1771030050435aa202048040335ad01062d34b17a027c07060301f902042104022d35a402052f34bd0265060819070234ab086521040334b3066a030533a73d0b070f1221370800,505) else (if page<36 then (0x2eef02ea40105605017132c650030131b001d9070907030c0a4c09017c0402027e010302024003013001012f02bb2eef02eb0180250601040103022020030101cd01fe01020c13070b11090101fe011110031a06070134e46a02140505013c01023e0204030101fe0102071820060201fe011110031d03070102010132e102ca20081c0c1007110107071e0d032f33ff018406720311111f090201b331ab72027c0f103131021c0b045b32c90201fd02071523080332e102ca2008281007110107071e1d0d035b30fd02c9170971171b02013b0b00338901022d338702022d338501800301019d329002080b1161070101d001fc020141050101807c03030301807e020401fc020121040201807f06081320060135af027a0212060a0219070a0133832b0180030233ac01043381067a030232fb4071060401019d329b096c02053a07000180010171329b0e2f4005013c010135aa08385632050108100202020e30030108200202021e2003015a318c224048050240400202380802010180020603010439020035af7c07030e050201f80703020c30060132fe20044d07142d070130d002b118394f21060201f80703021c050201f807061b040230fd02b11809060188060330fd02b1180f72070f07032f35a30703050706035b30fd02b11801910612070201f80705030401ff03020c1020380700,502) else (0x1ff0504081020060134e4056502144006000180010132e15201f807141c1278080102043c030103f001020404380301040c0202080830030133ad01fe061329430603041c020208180202101020030130a103a20266040240400202023e023f0400592dd90180030101fe0105040830060101fe01090b2d050101fe01050418050201fe01050c040301fe0109030401ff05040810050201fe0114030335ad7d080e040335ad01880b0d2005010601f8010612050406080a09061a060101fe0111150219060101fe01020f130c113e080031ae01c03e0101820501018001015a3291041040050104023e0301380101020e3003015b31d902c91771030c2d080132df02ce0183030e2b06011010200301404002023c040201702f8502e001aa0403018001034002023d04002f33ff0184067203030e080201fc0303060830060101fc0303090c29060101fc0303011d050201fc03030618050201fc0309030401ff03060810050233a7018a08010564030506080e0b0201fc030c0c0920060101fc01020918011f070135af01910f0719050101fc0318041411060136d701020702191d023c0900348301012f850102432eac049003010180010132cf301076040132ff10086e040132ff1020563b0500,464)))) else (if page<40 then (if page<38 then (0x199070f02020e060234a7126a07070e0c070232fb02b00f060a3137180803018d7206120917060101ff05030911050234ad01800184010b100716080103880c11030d13060135af018912140c050101b430a402e07218050333d85101930418050233846e041f11050201f708061b0708060133ef070f02101106410800048a0101338301022d338102022f32ff0202019d3291020231fb010231e60103318c2b0180030131b7057b030133ac067a030101c03f020601df200302040870070131fb146c0301030306082b0306070301c03f030204050301fd0f0729050202180802030306082b030717080232ee03040e3b050301f103122a11050301c03f030e040302a4070f1019070a0703030603052b05052d3001c00f0504270908042f30ff01c044040501c03f05030501ff030204040402a4161019070208070306051c170a050426019a2619070201071009020301050a0e1b07070401fd16290502110960080133cb080202030306082b031e07080202a4161019070a150259090130f301f9261907050501991629050202180f080230fe01c03f1c080c51070132ec30140c0718034e08015d01c0112e090810164a090131ad01d00a0e030618070232ec490e1011050231d20201be02201f070a48090133f4070e11110811100106120b0230a202d308030619030b08032801983f09010717080a470a0101ff030204083006013291552b030134b106731721050101ff03020418050201ff03020c040301ff0306081020400700,557) else (if page<39 then (0x38a01800201019e31cf1623087f060140027e03014004020202027c030140080202020678030140100202020e0202040c0202080870030140200202021e0202041c0202081802021010600301140d021518101207020e01cf22050405050401460a012d018834a50477050233d410644004015b34b60864023e060135b2185f04040202023c030133af02910a441c08060202060202040438030131d2403302330501019e5b318b22370918070234a50477100402020e0202040c0202080802025b2d33e0450183030507022d33ab02062d33a901ff03020330070135af7c070e040235af01052ff602cf7c0c092a060101ff03050c2405016a200202021e0202041c020208180202101020030135af7c0d17040201fc0309081005020389030b0602040a070201fc0311030401ff040d07091b060101ff0c0c0a040201ff110704061a0601019c2ee902fd0920204818080134a70c066a04042f31bc02e70f063b072108062f01b530bd02c6330807090711010707210e0201b533a97c018304045c32fc01857304052f34a3152d023c0707042d33a901f9030533d801857406040435ab027e05040401fb0411030301f807050c04032f33ab01f8070a071017410900,452) else (0x31fe01e0030d500126100909013386204039060501018a308d02d0072a10050a0306013b0c0233fc054039040301e0100f0302044807000180010110010208010202200201200102080102021002016020020270010310100202100802027e0208030101800103200103100404030110100202100e020231cf01e35d3d040318010308080202180103080103020602470400018060100e010504460800018001012d31f102bc0324293b24080134b9063107440502100102080102042002010b040c04110501200102080102041002016020020270010310100202100802027c01031c01030c0408030101800206030110100202100c020218010308080202180103080103040404030101d127020301e0100804030501200103100103080202450400070708120f1907051d430a01018060100c030306070101d70a0f09040301d7091001080605070101e01008070302440700,340))) else (if page<41 then (0x1f00e020201fc02014b0400018001012d35a8020334e501045b34b8720303432f1003022d35b0020334e57a02032f34bd027304030808020201e333d7060180040333f60f0203038c07080120050133c8160a08711f060110010308021e030110010308041c03011010020231d101fb073509570603180802022eea01ce7c73222c02070233d413018603035b34d002045b34ce1f03035b34e60204348e070110040102d32e901b02e05b28100f080101f80712060a050220010308020e03013680361c0d040120010308040c03011b02d10189030330891b5101f94050060331fa01e30d501d200602081802021b02d10199030310100202100103080808030120010310020603012001031004020202020449040033d2010233a701022f33a50180030133a106122a6f050101b533950140040201b5339301053b050233a1063c1e51050132f91b213f040232f91b322e0402338c08402130050101f0080703040602060103021c0701124026131805010b060140390612070101e0180703040612060103020c480800,395) else (if page<42 then (0x1010020233af01fc0f0c295b06031c041003015b34a70c76011d0f070120010304020e030120010304080803012d31cd01e010143c1d200802600103041c020210100202700103100103040c0403012001031002024d0400181b02d101ae040133fa010233d101022d33cf0180030101e10f070503047d070102c50f080403057c07012d31cf01e0100c06060301e0100c03030678070101e00b060b0309294f080131fc01e10a44040331fa0201de100216270c0802121b033004084507012d31cf4001a01c0606181c440a0101e0100c03033e060201e41b020502850808080403053c080231fa0201de10021606030201de10020d050401e0100c0309050301e0100f030501e01c020601f00c03030638060201e7090c03041c21070202af0c0a0c03091f1940090102c5080403053d060201e0100f09393f060131bc1b01bb01a52229030c093c0a010f0c031d100f05053b0901181b03d12e040101f00c03091805011802ec019a14040101e01c0303060806012d33ba100183040233fa010433cd027e024c050001800101181b02d1018d22050120010120010204010202100201602004030101f00c03030160200202700103101002020c02024b0400,448) else (0x20010310010302404003010e022003011001030208180301600103101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f040004b1010133f8010233cf01022d33cd0180030101e0100e0105047807010b0d06010701093048090101e0100e01053c060231cf01e30d18040331a902af100414050331f801e0100e0a050301e0100e0109050301ed060b010207060301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22400a0101cf0e10110144060202bf080601073d3d070101f00e01054102060233bc061103080e01050416100f0901390a011a043c2122050101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e0301200103100103040878030101cb04111c03094707012001031001030440020208384003012e52020201ad4f032e04010c0420030110010304081803016010104d0400,366))))))) else (if page<64 then (if page<53 then (if page<48 then (if page<45 then (if page<44 then (0x39c0105039801050394010503910105038d010503880403111005015b34c81e020b0501359c01022d34f102023499018502022f33ce180801830502349e01045b33f302042f33f1027e04022f319702b10d0102070702070f43300d0201e134e40f0302329401e01f0908032d013f0a0a0235c601035b34ef02035b34ed020302e015027a040303a6010403a30104039e0104039b0104039701040393010418040242201806035d33e701800604025407000180010130b71b02d12e5b050230b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a30467030233f83e2f0302602002025b31dd01e0100f0a16070310101003010180010320020e0301181b03d11d0402018001032004020202020c030101800103200802020206020204040851040001f00f0302041806010180601f0302040850080003af0102101002021e01030e020180030120010310047c03012001031001030208784f0400,364) else (0x34817a020301b52eef03b31f040308180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f04025b34ce020433f61807015905002d2ec5018003012f8602b2771039050133832e23571905012d5b34a22068040b1208012e2360030201f807030e1005012f2ec1047c040232f3710b071d045807000180010106022003011c01d201f906051d06011c0101080103021010030101f8071101060a06011801021e020803010401011e0102180802020602570300349c01022d33f302022d33f10180030135cd69020235c838020335e818361c040101e333cf01800e14050101f806011110050132f37c150a0b05015b34cc1c040756060001800101080102042002011e01011010020135aa0838560a0c06011801021c04080301060101018219d60209018219d52002085806021e09021c010233c801890d120402180802020404020102550200349e01022d33f502022d33f3018003012d33e8086124050104030b010312540700,374)) else (if page<46 then (0x808100301602002022d01cb31f80f0b1e07030f090401cd30b201e01e0a050a080803021e025f040001fe01050408105e07000180010159328101a30455030c1420090104021e030104080202020618030104100202020e02020808100301602002022d01f9308601e01c0c06052d31ff01e01c0309031408032d01f931e105230305090b0903041c0403011c03eb0202018001032001035b01f92f8503ce1c02025d080032e102c9087f0618060135af7c06030301fc03030e10050135af7c150f5c05002d34ee02012f850102432eac03f00301018001012eef039060030130a302da40084e05012f33ce20403e05017c04020202022003011801011c01021e020403011e01021c04020202025b0300022d5a34c704022d349d02022d349b02022d349901800301210d0b186e050101d001fc020401807c02012105012f35831e621e050102e0150261190501022d358918740c06012d43328f0629110709070f0307070f090710012f349502042f3493067a065a06000180010108021e03010804020202021c030108100202020e0202040c10030101b52eef038330370502602008590400,423) else (if page<47 then (0x30a402d11e1b050408101f100a02020e0202040c0202080810030134b87b020234b873080f0401048931e1043d0403028e33ac04402d150a070108650a17096106001c03ea020134c001022d349702022d349502025b33e902025b33e70202338f010234af01035d33d413018004012905110179050101e01f030204087007015b33ef02045b33ed011069050101e01f03020438060201e01f020603010d0b03020c070301e01f0306040401e01f05030501ff030204083006020705050806052407021404060b0708214008015b31e901e01f09040430013f0a0102ad0c130903080c243d090101e01f06030835060246019a1f07020902131a050a0201e01f03060833023b08015b33ed01403905011503020401070a260a360a0102a80e11090404300905320a0101e01f0903082d0f31080101ff03063803020a02022d0a015b31e920281001971009201803040e2b0e010703090804291807020505073106112807015b33ca2304120c180712090201a001901f090f19100f08035001901f090f1913020a0a270b0134c20103135a26030130fc02d30e0a6818060134c201035d33e76d030234f00667030234c45a1313040132eb0e3249040301ff0302040810060134c45a1b0b040135a90f0829490602060a090106045a1c040435c00a6e080402046008000180010102041c0301040418030102100202040c105f0400,513) else (0xc040803010601016f19e802077119e7086806020e07020c010208080202040402010265020034e8010234c101022d34bf02022d34bd018003012d34b640310a0e060103860d01020b0501339e427d06040135e601022d35bd02022d35bb020234dd018d02023384018502022f34bd02042f34bb027e04022f34b00840430502318b075e20040231d901801203023485010333df010433d409018003035b34bf7a030334b90140310e050303a6010403a20104039f0104039b0104039701040393010434b9780204080402720805035d34b10c740604026408000386010202ea0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c02020808700301023e0202043c02020838020210304003016c01d00b08090304020734330b012a01b607090f05061f090f0a0202e022022a0d092607012d018834a5047720060102021c030135ab027b08040202060202040418030134b82a0a361010610700,367)))) else (if page<50 then (if page<49 then (0x2d34e30180030134b10107018934af0801403106080801358a010434e101042f34df02042f34dd02042d358b02067a05025d34b701202039060234a908067204035d31f102be0801403108080234b108012057050334b10801710602066a08000180010108020e03010804020202020c030101e532fa2b5704022d35aa02032d35a802032f34bd026b040308080803011002060301100402020202040301038c070107016906006f2ee50202592ee3018068040035be010101b733d4018c03010180010106021003010c01015b33d90180030234a9080672080906010801020e020803010401010e01020808020206026703005935bb02012d01b634e1030101e333d4018d030134e601022d34bf02022d34bd02022d34bb018003015b34b20701206306010d6e08030234ab0e6f060f05012d32ab01ff101117500407090103ac31d90e720e05022f35aa020434b971040b046606000180010101e333dd01403113060133da01fc06021c20470702080102041002010e0101048931c5080854080c07012d31ab01f00f0a0631331009020808650300,406) else (0x3dd2ed803914604010801010401010273020001e134d50201358d01022d358b02022d35890180030102983f0402142404081e09012f3583018003023585067a03022d34ba4031040232cd02b00e0a0707041e261a0a02338101fc0608064f21070332d902a401090b11033c1f090334fd0106050911033c021d0406720d000180010102020c030132ad181b02ff4b080602020602020404020235b07a0602087106002d34e102022d34df02025b010334b301025b34b1020201e333d7018003015b34b9014039050131d70e2a0a171a16070132eb0e1220490502052a0a39020408070101b732eb404906027007000180010102040c0301040408030101e32d33ba02402e0602020e026f04000180010104020e0301040802020206080301040c0403011002026d04003481010133d30101019d32e6020132d001012f34b0018803010180010133d010205e04017132a30241040132ff10083e040133e3010232c620020104b431f0020233dc0c1b0301100101080101040101026b02005935b702012d34e702022d34e501806a0400,400)) else (if page<51 then (0x240400301018119d60205018319d504027c0406017c01030202027b040001fc020121600501181b02ff52040101fc020141040201fc03020401fe01212040050102ff330d103505011b6b01e01f05043813137a0a00018001011c03c908030102020479040035b00102358701022d3585020234ab0102018934a90180030101b633cf067a040101e3319702b00a02030732080233b2010632ab01f80d1b040332a601fd0c0307122040080134a3030a03181c040c34090134a301021211051e1b01230a01338701f80d124821060132822901f80a1c02021e261a0a0134a30e08120f12070721100a0132b101980102120a200325090301e3328601e70121180712080234ff0d12291807050d0f090134a30312110614041e0c14060b0132a702912a4504022d35be020634b8010633de2a0a3902047807000180010132c401b11e01c0171810120e09020206027704000180010134fe023e030234fe10304c04012f358306750805010402060301040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135d9010135ad010134ff010134d6010101e301025b01022d34d4020133fc0101018001012f34b8780301018933e17303012e35a267730400,461) else (if page<52 then (0x1001d010080a0706032e07090b020f05050f08071b08080806080c02319601f00807180207070211190e0703060111080312200601060b06035602eb0e0109100604029f1e170b180601020708060b0205170303010d040101870900359a010103ac318b65030101e0100807040201e0100e030301f008060141050101c0300807040201c0380601210501038215020101c0201807040201c0201e030301c038020401e01806011105013f050507100109040c09011c110803062d34da1207070906041e190703060e010b080102f9080703020c08070202df100e0109060a070101c020100f040201c0201e030301e0100e0109050131be0102039f0103039b01030397010303930103038f0103038b0804030101c020100f040201c02018030301c030020401e0100807030501020d23080709020302110201860c00018001012d35ab066d0a0181060030810180020131d302040539040e280180090001807f020035ad01022d35ab01807e04000180010101ff413b027d050035af01022d35ad018003012d33ad01fc0c092f060233af01fc0d261140060133af01fc0d024431060133af01fc0d12251f210701338702a40d261f131f0701338f029c0d262d07030e0c090135d8010435ab027e027c05000384010202ec010202cf0102020201807b0400,486) else (0x1af181910040401c02007090f05030c2808030507080703200b020702b63707040507030503070a0101c9040b18090f03010609013801a81b04050330070301c020020501af18191004041c140c0309040f07030c018f20310b05030c08030289083007080505070104010102b30806015e05023e0102221ab60203221ab50203202002021e0102300103101002020e01022d1ac602042f1ac5040c0402380103180103080802020602020101b7010901a70802040c040b07032d2f2d31ff01e010060530e31b018301dd030e060601c1030b020807060301e01008010641060201b728080a0e05037501a8070708021007050106120f28050401910e0121160a06042d32fb01c0300405319601e704050807060301f107030421050201c0310e051c05020a3505040107070901170a022202af11010f3f06031001b01020010e1007035b32af01b70723170707030703021a040803020c0e021e1a070502d7021e0218050501b5338310110f02080703060502110d0201e11707050c050201e019060533050330a201b101dc1d040401af121f03052f8501bb019f2404062f8501bb01c0031d05052eea1b516a018f1030110805018d0401a229040d100f0803141104080703090c080302ca4603071001030b0803308d02d70208319501cf0a201005050a01b60a20030d050a0803161217030707100708090101870c00,511))))) else (if page<58 then (if page<55 then (if page<54 then (0x19801a618022f0907070b090101e010090604031b01830401ca22040807040401ec0405030338070202aa0e3a080403029e18290e011e060232c503020c1005042d01e332be071f022f07032fd81b4f01fd020903090c20130b0301c0013707040301f10a0418040202ac03300f09150602380197110718050502bc010838019f091004063801a807090f05053801ab0d0b04191007030f05230305190f20030433ab04060e0404190f02060d0b041907090f070201c31a0a18040301c0200709010e0602028809100f19130603019f1034100403019f241d0305043401ac0c04040719100904018d01a63003070907030c09022d02e303180404038907030e0901030b08020c0804030c0a1507030a01b60d040f0a10050a0902510291100f30050301af121f17040302d9082003050f06130f19050508060a201110060402e120070907050302ca3f0502030710010609030185019f07180439060401d70a1a03040802a9092a190b04070302ca460307110303070331e80e0209060f021d080406030e11110810050209031a1f050108050202d307060b1719071107090202e02902030517030403050a0b0138010201c03806010523060220200202180102300103101002020801023e01031e01030e0208030101c0200717011106020b029d07050c140e0a04060c02080e0e020e2306070b05021e190713040302b62611070c0403080701870a00,523) else (0x708061b073006025b319702bc0c0c02020f052b0a02019f180c1428050207080622081117070202d108061230050301f107030410050201f10707050b050201c80718013905036001980711103806030185019f071804360603019f24350303019806010828050430fe5a028006030e020f2909036001980711102006041c0c110c180503019f30020501b718020501cf1811030501c00f1203041e01a2013707170603070806030e2a10070302c9310e030402fa010602ee010633941702080406380707070404121e0307020509070301b718240507050201b7182903040609060b1e050401c227200117010607020a07070507040602319802c611110826060302b81f020f08071f070302b81f020f0f1a05020802041724030112060130010220200202100102380103180802023e01031e010306021003010711010f1a07060401b718290601051c070201b001c33c03044902b304022d0e060301b001c03f0509050301f9070f02101a070707130a02029e152c070e040f070218070804111f06031f0804111b05040804240804030f07010185019f07183a0504019f2237030407111335040407050a21040501b201bf1029040401c02018030401e10e090705050202a937040c0c0703020d090131c401b60a1f12070717080201ff0a0e0a07052b070b01870a00,492)) else (if page<56 then (0x1d6070d130a150a070302f40403090403080306090101c020100f04031907100502050305080201c0201f030401c030020501e0100f03042c0b05030c05040c141c0309030302040901210612060e050201c0300f0603050101a701073011031c0702318e0d1a0a0e0a0e070201880a00018419d40201018419d3020110100202180103080802021e01032419d202052419d1041c04030e010306024003015501d6010709090f070301e0100807053d060102a40b071e12050202aa110601210f30070101cf10190601052b070102b6010702af050901211728070101f709190f0818060202bd1008071905032001c01807051406032d32fb01df03052d34ad08071e050501c31c110804030e110110040508020e02080712070433f4070e11111101070709022601ca0f071008071b0509022d32f901b7390b0422070120010201e0100f051d05023010020238010308080202221ab60203221ab502033e01030e0103060220030102ba0503071e23060234a307070404060c0f12110a022d32f901df030508020e0208071907031f0a0101c0300807051d060102ba1509011127060201b001c33203040c12200a180502010c15270e0a060201c0350a050c07060201c00f1107170118070101c020020501c007191e01051301870800,478) else (if page<57 then (0x1f0080703023c0601060b100f030e300701018101d0140d2f0502061b0f031d050231f002d6020807110f070202a501075001a8071110050407140d2804030291010f0807190603019d30a901c0290502080703018801b60802310504019f082112070721070101a708120807031f1f080108062a030401b7280818040301c0010507060b380404060b10030503110d280404061b0f190404040309040b031607042d34a10721210707031e090101c030080705050201c0300f030401f0080703021c0601182703020c07050418090101d9080106050913070132d801e00e0b06052b070201e1061206031d06035001af12062011071008021b6b1801ce120703021303260b03019801a60a0e020807111807110b01321404030a04100701050304030e0504029c0312131c041f070301a201b20e310e030d070301c0010507061b3804041807080429050434a3070708021021170804029c3f030e1007060301d72404030302e9600301030e060138060107070310010d090101c020180705050201c0201f030401e0180703020c06010198019f05020a0e112907070a0b0101e007090f040401b1040c040b03350702019101ac142803050f070231d527074d40018f21090f0702130c0a0e030283111e0f01090509080131b71317240301030402080a01019f2808210404019f1031030501c00106020b01091820060501c31d100f040301c30429030c05030401ab02020829060602d40420030602ec01070291040c040b030601880800,557) else (0x2be1e1903040289180705140717070202c91f19070314060202c9300206080403210407090c0318090c080705120a0202bc1d3807040301e92018030407060202d9010701e9010701c52018030502fa0e0907050208070102b329070920050202d9081808100708070801070c02ab08010526040a0406180c0202ca0711101a011d010909032d02df041a01030608080202b329030d120207050304018a0b0010100202180103080840030108023e03012001031001030804020202023c030120200202380820030108021e03014001030804020202021c03011030020220100202380810030140020e03014004020202020c030108380202202002022001030818020230010310100202300103100808030102b30806011f2018070201c02010080705012002060301400103200402020202040301019710102026020189070002b201060401d10b100f050301cf14100c04030198070812040501e0100807040301e70c08030401e010090204050301b1040c040803033e080101e010080705050201e0100f030401e0180703023c01880700,404)))) else (if page<61 then (if page<59 then (0x3121e2d040401c020020501c11f1c0309050201c0201f030401e01c03030608060101c020010f010e05070101c007190718050301c020100f040301e0070907080302018c080033e10101019d32c6020132b0010101fc02017004016001014001010105041802011d330801300101240101220101019f1e2a030301bd0327030334a307180a20180602019f1e301214050101bb05201f0402019f340205061d1e01021206011001010105041b2418060301be40020401e0071701060e060102bc23081601070d070101e01e01090b050101c0201f09090501019f10410303019f1031030401c020020401c7010501af1819100f050234c12a071001020c070201cf0828080706060104010102018b020002bb0729070927060113029d0e0107021807052d01f00f0901170313080313029d0e01071d040f0a260a0102b329040f04022101fd020903070e200e240a0102ba2902080b050202c7010502c2010502bf010502ba010502b7010502b3300c0222050101e130f6028f210807020f080202bb010602ac07300908050201e130be02e81108071f070107062a1907050301cd022e02080205031c090102b82b0c091b05011a02b1182711070916080101051923040c020c0105040c018a0d00,463) else (if page<60 then (0x2b80a290e010918070101c0201e01050c060101c0201e010905022d02bf043a010306070201c0201f030401c03e020501e01e0105040806010183019f0d1e161e010904040a01141d0b05030c03018e0800101002021b02d1092004031c01030c0440030120010310023e030120010310010304080202020638030170018c030c060a312308014001021001020420020101c00b10081c05010818020110300202201002023c0410030101c020100f040101bb0c2406040240010320010302b13c060510050304020e0301400802020206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101a11f3c030201c0201c030201c030020301e010020301e7090c030401400103200103100202018d04007e01e0110b0309060201e0100c03030638070102c5010602c0010602bd010602b8010602b5010602b0300c030918060101c007191c03050201ae0201e01505020111080101c0201c03040d3807030603030e018c0900,378) else (0x1c00f300302041f070201fb04030d040232af0103400103200802020206020204010301ae0201db120f0104070202ed060a0303050201c020190602080601328302ec12020705060101b71811180705030701062219070314010191080001e0100f03023c060101e0100f0306050201e0100f05040301e01f020501f00f03020438060101c0300f03021c060101c0300f0306050201c0300f05040301c03f020501f00f03020418060102ea32f91b3711050101c0201f03020c060101c0201f09040201c03f020501e01f0302040806011c0103071101020408031c0407110303010306090102e0100c03030604019008001e01030e0240030120010310010302043c03012008380301400102100102022002010818020140010320010302040c030120080202040408030120200202201e020230010310100202300103100e02030101c020100e01018f060001e015020701053c070101b001e01e030501b001f0020601e0100e01050438070102b20e33030502c3010602be010602bb010602b6010602b2010602af300e010918018e0700,403))) else (if page<62 then (0x30bb02c91f120707170701061b0719070314070102a20d130b0403029d01060e1106350d0801232001de01051a06040216200c0c0101f90309020c0c0429100b0a0102b70718030402ab11070140050202be010602af180110300706010b02a60417060402040e300a020f02ab041404060b032d03040b010284010701c80e113a070502019208001b02cc020c04031b02d10920040210010301f00f03020310060202b8050a100840060120010310023e03012001031004020202023c030102ee050a1008053b07012001031008020202060202040438030101ff060a20300501050407200302042708012020020232fd0103018731fa0203301020030101f0030c091b1d1f070140010310021e030101f00f03060734060201f0030c091f1c060240010310041c030107140d0f0818060240010310080202071101061805042f8502d307060b171907080202060202040418030102b10d0208201917070131ef400202103002022f85038a020320200202200103101010030140010320020e0301400103200402021c0308042905031c030809081c030c080101d70907110f0a10050a090101e71803022b0801910700,433) else (if page<63 then (0x60010108010204400201103002012801012401011e01011001013801023c0408030140010304020603013c0102380802020404020102c841020302dd010402d9010402d4010402d1010402cd010402c83804030202c83306030305014001030802020301524201bd030e3111100101950a0002bc010602b9010602b4010602b1010602ad010602a81804031130060102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e1006016a4402019a1f0504081103021a0c0301bb14200d0309060101c020020501cf111c030306060101c0201807030201940700019301002d31b7020102a407110701470601040b040c0444060102b1180506040202be010502bb010502b6010502b3010502af010502ab18040242050102b70718030402af110701103706012d32fa01a907070a0e0220090202b007070a0707041e08020b02a50703040810070402b70302020a0e111126090102b007070a0e050502b007070a0707022001250a012e308d02c91f19071701920800,384) else (0x202002022018020233ab1010080401400103200206030131d902cd041820240602018b0201c03d0502040602110a0240010320040403010708061111090f16080201b90720030401c01907190602060101bb061f1f03010199070001e0180703023c060101e0180711040201e01f020501f80703020c30060102b93807030e10060102ae37041408050201c0201f030204019807002001020801020240020110300201380820030140010308041c030140010308100202040c1003012020020233b50103200103081802023e02080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806010197060002ba010602b7010602b2010602af010602aa010602a718020507030e0a06011130080101050418060111082809014201b607031e1a0711080201c0380601050c0602080708012b07050903100a0102b30428070e03010f080102a7050901070801112008080b0101050c0d23050501c0201e010504060102b7031807112d06020711133507050202cb281703210503221a02010306120102040301960c00,412)))))) else (if page<75 then (if page<69 then (if page<66 then (if page<65 then (0x1e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a5204033c01031c0402023c01031c0202030101b001c0201e040201b001e0020401c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c02011130060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d020109180701221d030608110203019a090001f807030213050202b703040107094807015b31d101f807050c0e41080134910103180802025b33e6070140050120010308023e030120010308043c030101f80703052805023499010320010308010334c601045b33ef020401b5339301100402020e0202040c30030132d801e00e0a07052b070101fb04031520050201ff030528082806014001020820020102b007070a0e23060201f807051d200502021e02010201f6020104180b150b1d0a010705030622110817080110010202ca0f0622190710070101c01f1907030d060131ef400202083802022f85038a200801990500,394) else (0x1c03f020501fe0105040810019e070001fc0309080b050201fc03120a4405011c0440030101fc030c0c093f060102f0010220010304023e03015b33e8040739050101fc0303250402200103040838030101fc03121e040220010304100202020e0202080830030102b11c0308042c060103031e04031127070101ff120a202405014001020420020101ff1216191f050103901e020101fc03181028050210100201202004030103120a0704021321080260019c03091f280d070201bb06200304018101c11d03160503070103ac01022001030202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a8010602a53c03030e1006012eae0103432eac03ad02019c05006d01fe0160040120010201fc031111040201fc030c0c0a0502040102024002015b33ec04033b050110010202af1c020930050101fe01091b040301fe01180c1d230601400102040102022002010818020101b90719071906060120200202201c020201fe01144a04033e0204019b0400,394)) else (if page<67 then (0x40438030120100202020e0202040c020208083003012f8502ea0203202020030140021e03014004020202021c030140100202020e0202040c020208081001a1040001e01f03020408300701018b01c31c2003060602018b01c03f0302040602018b01c03f060318060104111017030e06020703021c1703020c0802018b01c03f03051b02da060a20050501c0011f1f05050401c03f02060f06032704060306071808030204080902060e13170a07100701040708012805052d34a6042117030e070909011a02b1010b1f14050202140401a00c001e0240030102f0010220010302043c0301200103020838030120010302100202040c0202080830030101e0110806050429070101e00502170128060102ea2102023e0220030102041c030101fe01060e3405024001030208180301018b01c03f05040811070140010302100202080810030133ab02130d040120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe0105040830060101c5020c1418050201e31c09080f21060101c03e01050418060101c03e01050c10019e0700,420) else (if page<68 then (0x2ba010602b6010602b3010602af010602aa010602a708060121050202a609050a1e0320070102ba0e0118061a09070102a3030e1028050302f506221904030711101b0d050302b30802022e0807070201b70a2f0b040301c0300803040301a6070034fb01015001010801020440020120010201f00c020301f8040320040101ff110709171c060118010114010101f8010611311206010e010102b00d23100c0501400102380102040802010c1ad802020c1ad702023c0102380802020404020102b445020202cd010402c8010402c5010402c1010402bd010402b8380403040140010308020201a5040002bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c18080102cc010602bc0c041904060e070102b00c0305070c10190c0901010e09181908060301c0300107010605070101b70927090f050301c0300807030201a4070002be32f952030120023e030102023c03011c02f102022008020202063801a10400,371) else (0x2be010502b7010502ab0801200402021e0202041c020201f8070315040301ff03021318050202c007100c20050101f708062a04020c030507150c031808012e30c1028a02280f11070133b301024001020810020101fd070f040e200f070132ab01f807070812210702020e02016f31e0400302083802026f329002033010020233ab0104019d329007090402300808030101f00f0622040302ca070806031f06030c030c180419060201f10711010609171108025001a8070a07012f0807090101f00f0302073606027d19d202037f19d1020340010310020603017d19d202037f19d102034001031004020201c0012f0107030401a9080001f0080703023c060101f0080721040201f00807031e050201f00f020501f80703021c20060101c0300f03020401a807001001020801020240020120200201380810030140010308040c0301400102100102300802020208020130100202300e02023801030808020231990103380103080602030101c03008060101a70600,376)))) else (if page<72 then (if page<70 then (0x1fc0303150402100103040838030101fc030903152f060101f00f030618230601100103042002020818200301400102300102041002010e01013c010237199202053919910208360502301002020c04020101f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101f00c020401f9030321040201f00f020401fc03091820050102a1030a0334050202b30a17101010060133ab02080b0401339001026f32a3020201f72eac039d03022f851a02c73c040202d90804020e0226070233b20103019d32970c0201ac050002b007030202084107012d34aa02032d34a81003022d34b00203080802025b34aa0f030334aa070803035b34b2020402be010502ab01070140050110010308023e03014519d202034719d1020310010308043c030101e5020809073006012d2f2d31cf01f80706032d32ab01f8010605032d32ab01f8030421060201ff03020c10050201f807140d2f050131d101f8070f12012e07012d34ba02032d34b8020310010308010334b10801202001a90600,396) else (if page<71 then (0x1008020202060202040438030110200202021e0202041c02020818200301018731ca0203103010030140020e03014004020202020c030102060801b1040001f00f030204050201f00f060338050101f10608050537060101f00f03021c050201f00f061b04025b32b301f1020c09060301f00f0306040301f00f05030401ff030204040302aa010832b301f001020b01070218090201f00f050517050201060809010f082008010c060a14040201ff05040118021d070101f00f062204027601f0060903061f070201f00f0302071c060201f00f0a1806050201f00f0c18041901b00700441a940202441a9302020e024003013c01011001030208380301100103022002020818200301300102551a820204571a814003033e021003010c010101ff050108040301fe010504053a060240010302080803013e0102301002020e0201af030001f00e010938050101f00e0121040201f00f020401fe010918200501019d3290040f04016f32c30c030101c03e0105040801ae07006f32d202010c044003013e01ad0200,393) else (0x1f807061b04022d2f2d31cf01f80711070301f80705030401ff03020c040331d101f801060f0210070201f80711030d20060101f90605130a1f060101f80711070c050201f807031e031d060101f80703022b050202b00703040809060301f10707080405060301f80714041811060101ff0819030c080901b80800060240030101f80304030e31060108010302103003012d32ab01f80711050332ab01f8070708021007025b31d101f807110e0221080108010302200202101020030101ff140e0e12050101ff06020402040e2a04020106050913170a0701083802023e0208030101fe0105011b20060202040b10061a060201fe01051c0719060201fe0105012a1107070140010302040403014c0401fb030b0a26070309014001020802020101f80705130a1f0101b7080003b1010101f806011130050101f8060121040201f807020401fe0111102001b6060042010140010101fc03123804012501f8070315072707010a010140010204080201380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002c950020110023e03011004020202023c01b10400,426))) else (if page<73 then (0x1ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c0202081802021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a080101fe01141419050132a401fe01140a0d1601be080004023e0301380101020e300301021e2003013c04020140020201bd040001fc0303060830060101fc03030e0729060101fc0303011d050201fc03030618050201fc0309030401ff03060810050201ff040d030401ff0405080b0520070101fc031216040201fc0303190c1906011401eb0a0a0d03110c01bc09002f850102432eac03900301020240030130010102f001020401030220020201fc03110b0620060102f520080e04013c01023e02040301040201bb03006d01fc03030301fc0201212005014e0201fc01040d2b0701ba09003c0101020e300301021e02021010200301380802010401b902002501f807030202010732090101f80703020c30060101f80703021c2001b80700,420) else (if page<74 then (0x801020210020110100202100802021e01030e02080301200103100404030110100202100e020218010308080202180103080103020602030101e01008060101c706001001020801020420020120010208010204100201181b02d129040201d31008080c050110100202100802021c01030c0408030101e00711030201e01008070401200103100206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c504007e01e0100c030306070101e0100807030201c4070002023c0301020602020404380301020e0202040c0202080830030101ff040e2a0401021e0202041c020208180202101020030101fc030315091b060101fb04031e040203040e031017060101dd041e0504080d01c10800038a010101ff030204083001c00700,319) else (0x408080301041c020210100202100103040c04030101f00f05040118060220010310020201cd0400181b02d12e040101f00c030918050102a4030a070c14060101e01c0303060801cc070020010120010204010202100201101004030101f00c030301101002020c0103020202030101f00e020201fc020101cb040034d301032d34aa1003022d34b202032d34b002030808020234aa0708030302be010502ab01070120050110010308021e030110010308041c030101ff0305101805012d33ce20030210100202180802025b33d01f03035b33e8070110050120010308020e030120010308040c030102ec092003020818020210100202100103080808030120010310020603012001031004020202020401c9040001f0080703021c060101d00d0502080514070101e0180703020c060101e0100f03020401c807001001020801020220020101ed12060a180501201001c70300,341))))) else (if page<80 then (if page<77 then (if page<76 then (0x401011e010218080202060201d7030001f80601111001d60600080102042002011e0101101002011801021c040803010601011c010218080202040402010201d5020002b4010502b0010502ac010502a50403111005012d33f302025b33ef02035b33ed040201d405000390010210021e03011004020202021c030110080202020602020404180301101010030103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f030204050201f00f06031801d006000e0220030110010302081803011e0210030120010302040c03012001030208080301021e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c04200301100103040818030101fc03030e0b140601101002021c0410030120010304020e030120080801cd0400,314) else (0x2be010402ba010402b7010402b3010402af010402ab08040201e4050002021c0301020602020404180301020e0202040c020208081001e104001c02ea020101ff030204081001e0070002041c030102080202040418030102100202040c0202080810030101f8060111070501021e0201df040001fe010504081001de070004021e0301020618030104100202020e100301041c04030120020201dd040001fc03030e1001dc060001e133ec020131a901022f85010203ab0103432eac02f0030102022003011801011c01021e020403011e01021c040202020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c100301081808030120020603012004020202020403015b33d018070101d9060001f807030e1005015201ff050c010f01d8070006022003011c0101080103021010030101f8071101060a06011801021e020801d70400,353)) else (if page<78 then (0x401010201f302002d01b633d501f2040002020c03010206020204040801f1040002040c0301020802020404080301121ac60203121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed040034ba01013381010132d3010132960101019d31e6020131d001015b03db30de03011001010801010401010201eb020034e901ea020008020e03010804020202020c0301080808030110020603011004020202020403015b34aa08030302b7010502a40701070101e9060006021003010c01010801020e020803010401010e010208080202060201e703005b34b6040301e60500080102041002010e01010801020c040803010601010c010208080202040402010201e5020034a40d01020b050134e601022d34bd02022d34bb02022d5c01b532fa0c05025b34b9020334b108040201e40500,316) else (if page<79 then (0x1f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d020002900101028801010284010101ff010101fb0289020002020201fb040002020401f90400020404030102060201f7040004020603010404020108020201f5040035b5010134db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801f30200,288) else (0x1ce010101ca010101c6010101c1010101be02c7020001d0010101cc010101c8010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001da010101d5010101d1010101cd010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a1020035b8010101fa010101f6010101f1010101ed010101e9010101e6029f020035ba010101fc029d0200,278)))) else (if page<83 then (if page<81 then (0x19c0101019702ed020001af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b9010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be010101ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d102c70200,280) else (if page<82 then (0x1940101018f038d020001a8010101a4010101a00101019c0101019701010193038902000197010101930101018f0101018b01010187010101830381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a9010101a5010101a20101019d010101990101019602ef020001ab010101a7010101a40101019f02ed0200,278) else (0x6b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a010101910101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a20101019e0101019a01010195010101910101018e038f020001a4010101a00101019c01010197038d0200,269))) else (if page<84 then (0x5f01015c01015801015301014b03d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015e01015901015601015203cb02006701016401016001015c01015701015303c902006901016601016201015e01015901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501016101015e03bf02007a01017501017101016e01016901016603b70200018001017b01017801017301016f03b10200,215) else (if page<85 then (0x3101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501013101012e03ef02004301013f01013c01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005101014901014501014101013e03df02005301015001014b01014701014401013f03dd02005701015401014f01014c01014701014303d90200,214) else (0x2b37ab02002b36ff02002b36fd02002b36d302002b36d102002b36cf02002b36a50200018701015901012b36a3020002018702012b36a102002b35f702002b35f502005f35f202005901012b35c902005901012b35c702002b359d02002b359b020002bb0101029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd020003820101019b01012b33d1020001b301014301011533bb02001533a502002d33a302002b32f902002b32f702002b2ff10200152df702001804e702002d2ff404cb03003504ca02002f01012701012301011f01011b048102003101012d01012901012501012101011e03ff02003301012f01012b01012701012401011f03fd02003503fb0200,278)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293).symm
def seedValue (i : Nat) : Nat := bankIn (if i<5504 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<5504, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨5504,0xd9104001f20eb070032416e09c04c8244080036,52,0x1c3c38087b212c925d237588048823244e473877e89641a8a42408191180240834b0a88153a1b2a36b89b391e62a9836788189214292e529ca62949b292a36b494d956b2acc4db85a98b63263e33d8aab9559200025bc9b6936b2ad055b0ab80972⟩,
⟨1350,0x6eaf6a1b2213304001f20eb06482dc1320910308100060029,61,0xa9f1a8e37a45548a6f15c417f82a305b916de151452a0fb120d215fcac00bc429443344619149623cc36b88050dad11544d9c9b312b317ae50dcabf9000091a13b869614fa2a98333492515461b3c40c467b15572ab24a6cab5956626dc2d4c5b1931f12e44dac90a096f26da55a0ab61570⟩,
⟨5504,0xd9109984960f907583241820b60540274132091,50,0x5460ebe1c7e3b5c5450dea1afa3e3897c8f9d21ae4710a4c9496292a39d452a048f1f6241a48c00eb226964d9c9b41204200012342770d2c29b853a06cf103119ec555caac929b2ad655989b70b5316c64c7c9b595682ad855c090a0f93⟩,
⟨1350,0x4001f20f007583241620a804c81c00c2040,73,0x16e17d418e06190a6e1f844b2c9748de91a84066488014b3292a386c6a28d940b2c15942ae15801062151836f048c02341b208cd934b26aa4da0ab7001300222398482920427824f6cabf87c818d231e8643136709dc40006960ccd249455186cf103119ec555caac929b16a62d8c98f897226d648504b7936d2ad055b0ab80bbb18c855acab3136e⟩,
⟨1350,0x2000f907803ac1920b104c81c00c2040,54,0x84185be1f1c25902a294d529964be491380942932525498411fd0c620dd86bf91421ea61cac2a30ccd24945518a9d0d9e200048509b3801119ec555caac9031240825bc9b693c12afe319094d956b2acc4db85a98b63263e25c89b595682ad855c05dd8f93⟩,
⟨1585,0x1bd7d91092c1d60c10588184060019,31,0x11402688380d7e0dd807380e209c612c075913682ad655989b7001119ec555caac8bd716a62d8c98f88e6120a4dacab4156c2ae048509d393b4⟩,
⟨1350,0x8003e41e00eb05881c00c2040,52,0xd062fa80b1013a143020e0379822f04760a30385011a0d7e1e8c5128a0d0a8c1268318934b26aa4da0ab7001119ec555caac896f26da2d8c473090512e44dacab4156c2ae048509d393db280e55fc3e40c6418d231e86430bbb2ad655989b71367⟩,
⟨1758,0xd9104001f20eb06482c0132040,20,0xaca16582ae0948029640000088cf62aae55644b7936d16a62d8c98f897226d655a0ab61570⟩,
⟨2376,0x1bd7d9104001f20eb06482c00c2040,30,0x6ec88310d90039c07104e30960126836f0eb22ad655989b7001119ec555caac8bd716a62d8c98f897226d648104b7936d2ad055b0ab813b4⟩,
⟨5505,0xdd5ec882000eb05c02c013209103e8184092040,40,0x1c0a29aca46816329302f107088cd11f764250855895f1c0035146ca05960aca1570692814b2300004467b15572ab22f5cabf8a2516c655acab3136e1e9625bc9b6936b2ad055b0ab80972⟩,
⟨5506,0x6bd04cc24b0b003ac0fe07d0308160092020,11,0x2c3457b85f90be82f10ab5956626dc2f5c50c1368⟩,
⟨1350,0x4001f20f007581c00c2040,54,0xa6b095f2a9847888f30cd12b0420c441c00e509601268ac08ccd12c23d2c3d18a25141a25202a307c81d64004467b15572ab22d4c5b1931f11cc24144b9136b242831a463d0c8626ce48104b7936d2ad055b0ab80bbb274e4ed0a1b957f18c855acab3136e⟩,
⟨1992,0x19d012584701f20f007583601920c105e02c414009004381f40c2018,34,0x75f0ee824c649647208e46294451fc7d8839a292c15702a28d7f228402501d5848c070c4d2c9b395570022481069614dc29d03678818849a2ab24c7c90a0f93⟩,
⟨5507,0x11806641f20f607583a01b40d806482f81700b704b0244110087,11,0x37587070fc925f247487c1934b26ce5314a4a8f93⟩,
⟨5508,0x6c8b48026711806642020f907803ac1b40d806482f81780b805b829013209103e81c0060029,42,0x5ec80c50c701d683a4077600a019f8336023b0c6c30c8ac186f3114020e0627118023364d2cab70c7a190c4d9c9ed957f18c855acab3136e1a5804680088d9519ec555caac936b2ad055b0ab81496⟩,
⟨5509,0xd9109984962300cc84041f20eb074032417c0b805b8274132091,27,0x362c97492b723d24e2896595831aa648509b41031253655acab3136e16a62d8c98f8d2c1b2a33d8aab955926d655a0ab61570⟩,
⟨5510,0x37afb50d9109984962300c804041f20eb06482f81700b7050026412207f03e816404201c,47,0x248c55d8aec15582c5095b8d7d1c082fa8407816e26c630c8ac28a540a3015702a2934b26aa4da0ab700110a0851c466b0d2c29b853a0a6294951b5a4a6cab5956626dc2d4c5b1931f19ec555caac936b2ad055b0ab808aa⟩,
⟨5507,0x36442300cc83f81f20eb07403801be0da06c032417c0b805b826c132091,15,0x47a496495831aa6485069615101b2a33d8aab955926d655a0ab61570⟩,
⟨5511,0x998496224075837c1980a004e024411c088,5,0x12e0256e38088c01368⟩,
⟨5510,0x1b2212588c032010107f03e41e00eb070032417c0bc05c02dc1500a004c82440fa07002c80c0052021,59,0x4b2c84c0a6e1f1c2a1871f8e1e1bf43d8cac38dd61034560c77e8d45206415fcac308aa2b08435ca4d94a7292e5258a4a8dad1b2a46009a5936820622398482921418d231e864313672afe3344632129b2ad655989b70b5316c64c7c6960cf62aae55649b595682ad855c0a740f93⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨5504,0x364424b07f03e41d60e0064830417c0b60540280132091,40,0x259237a46a1019922003bf4a5994a7292a386c6a28d940b2c15942ae158023ae466c9aa8013002234b0a880d9e206233d8aab9559253655acab3136e16a62d8c98f936b2ad055b0ab81214⟩,
⟨2644,0x364426612588c032010107c83ac1920be05c02dc14009d04c82440c2051,34,0x7848dd6101e2aa4556081a26c629bcac28a5426cc4acc69614fa1b2a5314a4a8dad253655acab3136e16a62d8c98f8cf62aae55649b595682ad855c04550ae2⟩,
⟨5509,0x364426612588c032016008e04041f20eb06482f81700b7050026412207d03081780b8020,33,0xdfa0626351416800ca2064157052a0ae20bfc4850008903117ae3358696149b292a36b494d956b2acc4db85a98b63263e33d8aab955926d655a0ab61570⟩,
⟨2644,0x49610107c83c01d60c906082c40e0061,83,0x1058581005611ac387811786361bac1a2840d0c322b06380877e8d45019440c82ae0a5415c42b24ac315851154561086b949b294e525ca4b149516dc2df46d68d952b0004687a986bf0f9012346cf0d2c253646009a5801119ec555c8188bd716a62d8c98f88e6120a485090213c127b650dc66b0ccd249c334492790b5236a46d824d06310fcc55fc632156b2acc4db8aac936b2ad055b0ab80bbb⟩,
⟨2644,0x24b08083e41e00eb06082c40e0061,55,0x27985f50aac02c404e85370a1810701bcc11d828c0e14046835f81630f4628945068a540fcc4d2c9aa93682adc004467b15572ab22f5c5b188e6120a4dacab4156c2ae048506348c7a190c2eec9b393a727b6501cabf8cd6199a4938668924f18c855acab3136e⟩,
⟨5504,0x34dc24b08e03e41d60d8064830413209004381f40c2031,42,0x75f0ed224c64964a3f8e751c823918a4b0fb120d20e686bf91420ab815143640094076e0eac1c3118023363ac89a593672aae556400888e6120a48108000d2c29b853a06cf1031263e4dac90a0f93⟩,
⟨5508,0x11806642020f907a83ac1b40d80648244110087,8,0x1bd438387c7136225f24d2c9b38f93⟩,
⟨5509,0x11087003340f406d03041780ba05c02dc1600a40500264080037,8,0x1f623e6881908a6212025648188972⟩,
⟨5508,0x6c884ce10107c83ac1920b00540264122040,45,0x58b0aca3b8c2ae10692b0a56106af90d728fe526ca4b14951b5c36b48eb883823004d2c9b3920420003678818848d09dc4a6cab5956626dc2d4c5b1931f1a5825bc9b6897219ec555caac936b2ad055b0ab81214⟩,
⟨5510,0xc8033c1920b00500244110087,3,0x381c6a38f64⟩,
⟨5511,0x33a024b0c803341920b00500244110087,2,0x6840f63⟩,
⟨5508,0x1b2208083e41d60c90580264122040,35,0x52f08019498228436b46e7158423ae4adcac392cb2b0c4da0800048d09dc4a6cab5956626dc2d4c5b1931f1a5825bc9b6897219ec555caac936b2ad055b0ab81214⟩,
⟨5512,0x6f5f4dc2210e406682020f907583601920c605b82c015009d04c824011006102f0100060005,34,0x9b10e462b0a2b8841c022a008a013886b86c8230048509a5936817ae4c7c9d38cd607560e18aab955920d239e073a8fb11d644810800096f26da4dac4b90f93⟩,
⟨939,0xdebec882020f9075832416009903f81f40c2040,54,0x8018dce228456207fc94bc2996526ca4c1496292a39e024790690b720e682ae054501280eacac003862b0853a06cf0d2c200013b88cd92141d64004467b15572ab240c490213c1249e25bc9b6929b2ad655989b70b5316c64c7c4b9136b2ad055b0ab80f93⟩,
⟨939,0x1babd9104041f20eb06482c00c2040,53,0x125a160429ac7210b0d14fa53a03000e7d0b7237388a10d2e0a8a20c43640603020c039c07104e3096012681d5929b1d6455acab3136e002233d8aab955917ae2d4c5b1931f12e44dac9da14372afe3358666924e19a2493c4b7936d2ad055b0ab80f93⟩,
⟨2711,0x92c32016007583341820b004c824410007f03e81c00c2058,26,0x8348b6e0ab82b242b28ab70b162a5c5710ece1a903420702956626dc2f5c7a58d2519ec555caac936b2ad055b0ab80bbb⟩,
⟨2711,0x92c2c00f907583341820b004c824410007f03e81c00c2058,18,0x7bc848d291e2a5c69284ee24284d9c67b15572ab24c7c9b595682ad855c05dd8f93⟩,
⟨1350,0xeb03c01c00c2040,49,0x8382b040394258049a152e29ac1c3016307b4289450683ab14a83344666924f249c33582a31437276855fc6558c6418ca250c5a98b63263e2f5c4b789721d644d9c9b6956e2ad655989b7001119ec555caac936b2ad055b0ab80bbb⟩,
⟨2371,0x37afa40ce8092c1e20eb0588184092041,9,0x6fc0d8017643d193f5274e266030c07e6⟩,
⟨2644,0xdeb6c8849610007c83ac1320900308124082030,48,0xafc2be45810ccc16f215d404a05fa0bf216582a294342778026c9d213a207ae1e8c1c30c78190c3108ab70c4e26ce004467b15572ab2266081889bf17ae18605a9931f11cc241490a0a2516c64dacab4156c2ae055acab3136e⟩,
⟨2711,0x364424b08003e41e20eb05882640c2041,26,0x2ec812d0df81b0052a0943141a3fd83f3136e002233d8aab9559133040c44df931f0c302398482936b2ad055b0ab81214⟩,
⟨2809,0x364410007c83c41d60da0580264082039,18,0x71814be1b9c40288ab8d2b10621b2042006fc26ce33d8aab955926d655a0ab61570⟩,
⟨4086,0x37afa6e12584001f20f10758184082038,10,0x2ec87cd27ea4ed04cc061811cc24149b59214⟩,
⟨4102,0x1b2212584001f20f10758324160099,29,0x4941c243e24a4d12f91f7e54a4a970d2c200c4a6c8d193672ad655989b70cf62aae55645a98b63263e4dacab4156c2ae013b88060f93⟩,
⟨2644,0x6f5b64424b08003e41d60990480184092041,14,0x1e58a54070c46008cd95572ab22398482936b2ad055b0ab81214⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨2644,0x1b2212584001f20f107582640c2041,34,0x2ec812d0f9a1b205979157186436ac79e8a54144a28348030ff615f22a5cab5956626dc004467b15572ab2266098f861816c62398482936b2ad055b0ab81214⟩,
⟨2711,0x364424b07883ac1620980400160082020,21,0x6c001c405409d813f10bb21f98759001119ec555c4730905242812f424d155926d655a0ab61570⟩,
⟨2809,0x1b2212583ac1300900400160082020,21,0x13f30bb24ec81e58150070c46008cd801119ec555c4730905242812f424d155926d655a0ab61570⟩,
⟨1997,0xdeb6ea75e9a9c12584001f20f107582c01220870308160082031,48,0x143017e48eb857b141a15706e70ccb253605e88748e302a8438e873e14be2a5454aca9711b2286634988ab913327601ae436407cd0dd83ac89b2936626d055acab3136e2ab200444cc0bd70c302398482936b2ad04850abf8f93⟩,
⟨1997,0xd91092c2000f907883ac0c2041,46,0x6f0152b0d903d9895211a301c4055807513b027e217643e68af9152e3fd827184bd093429507590c78190c3108ab7156b2acc4db86271367002233d8aab9559133018605a98b63263e2398482936b2ad055b0ab81214⟩,
⟨128,0x6eaf5e9ac812583c41d60b104c821c0c2041,39,0x151419f008000f436541f08386106220e036008400df823604660424141a177c2ec89430fcc4da0ab3136e2aae556400889980a0826fc30c08e6120a4dacab4156c24284e9c9fa957f⟩,
⟨2371,0x6a7049614008803c41d60b0048021c0c2041,25,0xdce21ec20c441c03d0141a210046607a30bb20f2c1c3118023364db8aab9559133026fc30c08e6120a4dacab41214⟩,
⟨370,0xd916bd03e01600a404001e20eb07002c01220800308168092020,19,0x17c45358af71ed405c88d7936526cc55acab3136e002233d8aab955926d655a0ab61570⟩,
⟨2644,0x364424b0b005202000f107582c015209904882000c2020,23,0x3dc08eb8d591b5254b80b90a0d1adc4d949b4136e19ec555caac8bd716a62d8c98f8f3d26d655a0ab61570⟩,
⟨4086,0x1a40ce8092c2800eb0400104052020,3,0x176437606fc⟩,
⟨128,0x1babd91092c2000f107582640c2041,25,0xa541286020067b15572ab22d4c5b1931f274e501ca1b86c81fec4fd4abf88e6120a485030c099826d655a0ab61570⟩,
⟨128,0xd91092c2000f107581e00c2041,35,0x3d4457c8a9701d4138c24d00800d903fd89fa93b42afe32b03e6956e2ad655989b7001119ec555caac899817ae18605a98b63263e2398482936b2ad055b0ab81214⟩,
⟨1997,0x353824b08804001f20f0075830016e0b10548264120061,17,0x114220142834a6207a31e5a46008cd936726dc4c7c473090526d655a090a07e6⟩,
⟨2371,0xd7a04001f20eb06d032416e0a9050026c132087,11,0x3e088a10d9d253648509b3956b2acc4db88998f93⟩,
⟨1997,0x6f5f64424b08003e41e00eb05882640c2041,48,0xce0bfc2a2851c0bf417e450c0a25141a250c79e87cd106220e042008cc0bbe17643f313682ad655989b7001119ec555caac8504206226fc5eb8b5316c64c7c9d394370d903fd89fa88e6120a485030c099826d655a0ab61570⟩,
⟨2371,0x1af4d4e092c28011008003e41d60b0048021c0c2041,24,0x1bb220c450688400f4617641e583862300466c9b715572ab24c7c89986c81fec239848292140c3026609b59568⟩,
⟨2644,0x364424b08003e41d60c905802a4132091,29,0x1587256e523096591d71c74354c6ec9142253648509b4156b2acc4db88188b5316c64c7c8998d2b19ec555caac8f3d26d655a0ab61570⟩,
⟨4102,0x6eaf5e9ac808003e41d60e006d02dc1600a904d826412208704001840b0020,39,0x18005918b7019a22c7066691f1201248886888fb821d243c06dc94bc2930528c6bf8f792a8c54e86d40da924284d9c9b293682ad655989b71559286e55fc6958f3d26d655a0ab60f93⟩,
⟨5504,0x19d0125850010007d0308174082037,8,0xb4815142f3857b122e26fc30c0840⟩,
⟨1997,0x3757b2212584001f20f007582640c2041,51,0x12446db149a2a8255189910ccd2b002de42fc8a181062475c8030a25141a295079e89430f9a34ac277136726ca4da0ab5956626dc33d8aab955920622f5c5a98b63263e4e9ca1b86c81fec4fd4abf88e6120a485030c099826d655a0ab61570⟩,
⟨1251,0x49610007581e00e0061,44,0x1bb21f9841885d901d4039c27184bd09341f3489986c81fec4fd49da157f19563190632808011cc2d4c4828b630c304c7c5eb921426ce55b8ab5956626dc004467b15572ab24dacab4156c2ae02eec4cc0546⟩,
⟨1560,0x8003e41e20eb0708324132087,2,0x6df9290⟩,
⟨1560,0xdebeb2049410007c83c41d60b104c821c0c2041,41,0xb71d7c39d41898a6b1f62079c051004407ae283430c101e07424fd49ed93c1274e3ac8ab3136e1330402c3f309b0136c1bf002706c8225600441d203861eba4904aab955926d655a0ab60f93⟩,
⟨1997,0x37adba9d6404001f20f107583241820a004c824010e06102080e0060008,30,0x42a85d119a007b88f3006c2a8e29ac8eb8838292a4a2c9490ae2248636d06df901625484da0ab3136e00220e901c315572ab24dacab4156c⟩,
⟨1560,0xdd4eb2049410007c83c41d60b104c821c0c2041,65,0xfd223d236585c211d71f1c17f899989fa20dc02dc75e8e751cee08d053581791f6201d418980a20088079c9d2943527782de49ec93d6015402ac38503d7141a1f34abd937d2afe18601d2004e02341bf01c306c81eba44ac4db09b00fcc3ac89b3956b2acc4db8aab955926d655a0ab600111330402c9208f93⟩,
⟨1997,0x34dc24a09404001f20f107582c01320870308124082021,20,0x206c354484a8dab02f235682cb013e0ab80e182cc860c0ace0e9031a95572ab24dac0089241⟩,
⟨2371,0x24a08003e41e20eb05802a4132087,7,0x54ac71d0dbb1a56455c89b9241⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨2644,0x37afa6e12504001f20f107582c01320870308124082011,32,0x1d7a39d41898dab1f6241a480f01e7027c02b83cb83a1076a0f5c75915572ab24dac00889982016490437e02690d90250c15c93a727ea1f349ed8f93⟩,
⟨370,0x364424a0b005202000f907883ac1b40d8058026412208003080f0076020,52,0x2e42d4c1148ae2235e4824a9615422a765260a4b14951c36429490a136526cc31e06430c422adc55acab30c4e26ce046800882690d90250c5068dbc26dc0ae469288381b2a475c9998d5a248230c86d58cf62aae556479e936b2ad055b0ab80f93⟩,
⟨370,0x1b22125058029010007c83c41d60da058026412208003080f0076020,7,0x4ba480e101a02e455acab3136e⟩,
⟨3508,0x1ac80cc85802000f107583801b60b7058024410e0800308160092020,16,0x15523db02cc11af0b1e54b0a539498292a4d949b3156626dc4dacab4156c⟩,
⟨370,0x6f5f64424a08003e41e20eb04c8184082031,59,0x2de452983ef1ed40c4c2868a6b05a61658082042a1aa815706868d561b6828945b0817211cc1bb03e192140022266036409432782501ca1b87cd27b634948eb93331ab43cf41c30a54141a36f0920861818f03218621156e2ad655989b70c4e26ce33d8aab955926d655a0ab61570⟩,
⟨370,0x37afb2212504001f20f107582640c2041,44,0xba01a00383022e025404f80b911d710704ccc6ad0f3d070c29503e693db0df8046800882690d90250c5068dbc0c3031e06430c422adc55acab30c4e26ce490467b15572ab24dac9b702b92ad055b0ab80f93⟩,
⟨1997,0xce809282000f907883ac1600990438184082021,20,0x1e7e425473c017920d235682cb055c070c16642b383a40c6a3ac8aab95590022402c9208f93⟩,
⟨2644,0x359024a08003ac1900b004c821c0d006102080a4040011,46,0x81f1095293602dc85414951d7a3aec73a8a6b1cf0123c0bc8fb120d20c4c05100ae03ce02a89d293bc0f2e4f649eb012d01560ed41eb8eb22acc55649b58011133013b880592410df809a4506936e057255a0ab60f93⟩,
⟨3508,0x10007883ac19e0b00500244110087,6,0xa47952e1c0e46b86a38f6c⟩,
⟨4102,0xd7b674049410007c83ac1c00d906702c013209104382000e40610280124052020,15,0x4302dd85961aa805e480e0b48189c4850ab3136e002220e08eb9333⟩,
⟨268,0x1b2212504001f20f107582640c2041,75,0x4f89eb86ec286623982fa822914d6245c5128f6a199804308d891af24122adca9615422a763340a4c1496292a429470d900614262aa46da0d9523ae20e09998d5a1a4a3cf41c30a540f9a1c18abf817204d204683640943141a36f030c121426ca4d98ab98c78190c3108ab7156b2acc4db862713670572004467b15572ab24dacab4156c2ae026609208f93⟩,
⟨370,0x36a1a9c125050025010007883ac16209904381e00c2041,36,0x1b36391870d94e5293454aca9712d91a584a485068a0617b01c2861903a101560e9037e03860d903d7489589b00fcc4d949b3136826dc555caac936b2ad000444cc1241⟩,
⟨1560,0xdd5e74049410007882e81600990438184082021,18,0x99991d71ede356030a87930b2c0e1830706130b3218301d206352aae55648059241⟩,
⟨1997,0x19d011807002000c105e02e016e0b0054828006e031,3,0x22a485407e4⟩,
⟨1997,0x33a026708003041600a9050026410e031,13,0x1499297a360c6dc8fbb21d21f34a698da81b52475c41c100b⟩,
⟨745,0x1b2212507c029814808003c41d60e10580184092011,25,0x2e9144a056405d006c14d62aa461912bd259c46c48d7936526cc55acab3136e002233d8aab955926d655a0ab61570⟩,
⟨1684,0x19fe0d406601b00b805802b0140099044021c058028,5,0x6941f7036647098e1b⟩,
⟨745,0xdd5ec8b3fc24a08003c41d60b005002640c203101600a0040011,37,0xccd01284c882ae0bd102f01a50aa114be293454a8a9702e926661f348c0136526d0004480592412782501ca0a157f1a5633d8aab955926d6283480206c82ad055b0ab8136e⟩,
⟨745,0xdd5ec8849410007883ac1600990308104062011,28,0x12416582ae0ffb1fee0ba43bb88e607760ef81da83cb2300466cab2801124824f04abf861819ec555caac936b2ad055b0ab81214⟩,
⟨2371,0x36a1b22125050025010007883ac1600a004c82000f004101800a4040011,28,0x1b36386c72314e529344a40696152b2a5c281850691b20e1430c805583a10df84d949b3136e002233d8aab955926d655a0ab61570⟩,
⟨2371,0x6c8849410007883ac14009903c0184082011,58,0x84a80b7207c526c75f10a8292a3af475d8e75062629ac73c048f02f23ec483481e7014402b802783d7141a401036409431d6400444cc04ee201649049d393c10c304850174817227ea4f6cabf957b19564d9c67b15572ab24dacab4156c2ae032b0086156e2ad655989b70f93⟩,
⟨745,0x364424a08003c41d609903c0184082011,29,0x838266621007ff879712860ba44cc124102e44fd49ed957f195855b8abd8cab02184d9cab5956626dc33d8aab955926d655a0ab61570⟩,
⟨2371,0x6c8823c10007883ac1920c105b82c013209103080f8076020,25,0x31b06ac14342dd0e090ab8163ca56148f02f24048a970d5b23464db80088f3d1a4a33d8aab955926d655a0ab61570⟩,
⟨1518,0x1b50d91099c29012808f04001e20eb06082c01320910308104062020,51,0x670a4c09fa0bdc386c12d0a251690056c09d068a17d408c409a8a1304d21c28506894311cc1bb008d06c81b2a1f348eb883824284d2c9aa956e2ad60ae40098011155236d06928f3d19ec555caac936b2ad055b0ab3136e2ae01f1c3db8f93⟩,
⟨376,0x1b2212503c41d60e10580264122061,43,0x29985491258205c3b8c80c8bd117a405e080a901d1a7053c0a6c8e722906523ca96152a2a5654b87b78f6223003ac89a5936526d04accab5956626dc004467b15572ab2402c9208f3d26d655a0ab61570⟩,
⟨2371,0xce8092828010007883ac1920b70580264122087030810406e030,13,0x5a40ad616382ae01792a5c356c8d195590022266079e8840⟩,
⟨2597,0xda804a01d604902080c0052005,2,0x95070a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨268,0x1b2212504001e20eb04c81e00c2041,55,0x2bb02fa85f114d63da88d7952e1b521b202f90a13144a28344a185ee23ae20e09998178155236d06928f3d070c0ba430c0172286e501c9fa93db279055fcabd8cac1956043090a136726ca4d98ab7156b2acc4db80088cf62aae55649b595682ad855c04cc1241⟩,
⟨370,0x6f5f59024a08003c41d60b104c0184082005,45,0xa6129e002dca950a6b25b201b0189929003ce30c85068ace074202ac02d003f27ea4f6c9e093b4274e4d949b312b32acc4db84cc04bd09581f981c30f5d2aae0994364112b24821268aac936b057255a0ab60f93⟩,
⟨374,0x1bd6dd4ea7049414008003e41e20eb07002600c204101800a4022005,25,0xa0d2548016892193b202ec33309ec8795096c0e849b702b92aae266092084bd01c04ccc256049a2ab24dacab40f93⟩,
⟨374,0xdeb6ea753824a08003e41e20eb07002600c204101800a4022005,18,0x19008327604f5c9f8817623ae20e099984bd0958099424d155926d60ae4ab40f93⟩,
⟨745,0x14009404001e20eb05881e00e0061,72,0x27a010240c888f110aa3340914867723e412d848b95372a8e3330a95952924864b6494c929017f628346190a04144a02ac09300f226ca4d98aad136a002612f4064849a136e26d408d157b26fa05d8656157f02e40e187ae86c8225649043f3010c09c615180088cf62aae55649b5956818f03218621156e2ad655989b70c4e26ce55b0ab80bbb⟩,
⟨1518,0x359021508003e41e20eb070826012006102080c0010005,32,0x29e054a853092d920e04a409520a6b0ab82834036006a0626016801093b226ca4d98959956626dc0ae425e84ac09340e18aab955926d655a0ab60f93⟩,
⟨370,0x4001e20eb05881e00e0061,39,0xba49ec93f30bdc05d8656157f02e409941c306c81eba44ac3f30c78190c3108ab7156b2acc4db862713670572004467b15572482126808604e30a8c55649b595682ad855c05dd8f93⟩,
⟨745,0x6c883e211807883ac1920c104c0240082031,15,0x37843640b48076a05401c31368002233d8aab955926d655a0ab61570⟩,
⟨1521,0xdebec884ce24a0d406401e20eb0648260122041,26,0x107859604ca35143640e091a3a0de48eb883805724904064849a00224ed01f28d2719ec555caac936b2ad055b0ab80f93⟩,
⟨745,0x6f5f64424a08003c41d60b004c0184082031,45,0x9e21c7e00705a40265023404d83640d451a9c0c4c6b70e081a6e3d2899985f11ecc349c17494e5297c523ca95952e2346283402d13b426ca4db815c9241097a032424d001119ec555caac936b2ad055b0ab80f93⟩,
⟨1522,0x6f5b753a9c12504001f20f107582c00c20410188064022005,32,0x1284ef02ae13af02f2016866591fd21d22834aa115371cf84498a95152b2a5c455c89b86b90d900ed4759136e057255649b59568095848109208f93⟩,
⟨1560,0xce807203200f907883ac1920c10580280130091044021c0fe07d039018408203c01d80dc05c02c,12,0x1be16580ab0d451ae238240088998097a1268aac92a4⟩,
⟨223,0x1bd6ce8099c2000f907883ac1920c1058026010e072030810407803b01700b0020008,38,0x10780df06d818606660cd024944798aa114e52a8e523ca95152b2a5254b81c191a31d6431e0621156e2ad655989b70c4e26ce266025e80c9093400441c315572ab220e08eb8f93⟩,
⟨1560,0xd4e03ac19006102080a4032005,8,0xe26132c02d0a0d26dc0ae4ab40f93⟩,
⟨223,0x6f5b53824a08003e41e20eb058026010e0720308104062029,37,0xd731e945394a4793332a5654b806f92a42346186047306d10d9e1bb0132921405721f0c92083860be412680088c78188455b8ab5956626dc31389b395572ab24dacab40f93⟩,
⟨223,0x364424a08003c41d60b003c0184082031,41,0xe0821844ccc8eb8d4b1b9c523c71d0e322a5654b86931157226e1b2006f83860be432b0abf82e918f03218621156e2ad655989b70c4e26ce004467b155724821268086155926d655a0ab61570⟩,
⟨745,0xdebeb204941f107883ac1300900438184082030,43,0x298405b8a6b00d80c4c0f70ace25240e8407086c81bc22d200268150070c4d949b412b32acc555c4cc1241097a12b09d393c127b64fd4506805a2768004415c849a2ab24dacab4156c26dc53c0a950f93⟩,
⟨745,0x6f5c2000f107581e00e0061,49,0x9dd1408007011d80f204ca046836403131adc34dc7a513330be20ba4a5f148f2a5c468c506805a27b64ed06271365190c55acab3136e0572490425e80c9093404300088cf62aae55649b595682ad855c006f817209c615185dd8f93⟩,
⟨374,0xdeb6ea759024a08003e41e20eb058026012006102080c0052005,39,0x19ec0c884050cee325825b091723fa04980790ccc2a6e4f649f993d3248654ac94c85ee2548468c0bb0618023455689b50013097a03249021241009a0e18aab849a2ab24dacab4156c⟩,
⟨374,0x6f5b753ac812504001f20f107582c01300900308104060005,28,0x274802b89d8817900b447f45069537224c54ac8ab91370d721b200bb03861d644db815c9557093455649b595682ad848109208f93⟩,
⟨1206,0xda8099c1d608002080f00600290100064010005,16,0x40c4f5c5f513f104501734070134b26aa55b8ab5956626dc12f4064811a⟩,
⟨1518,0xdeb6ea753824a08003e41e20eb058024410e06102080c0052019,31,0x35cc7a51333096c245c666124a2a845394a47952a2a5654b895211a30c30099415c95680022266092084ac2af64df4abf956b2acc4db89b38f93⟩,
⟨370,0x2000f107581e00e0061,45,0xe0821844ccc8eb8d4b1b9c523c71d0e322a5654b86931157226e1b202f70176195855fc17480df02e412680860c78190c3108ab7156b2acc4db86271367002233d8aab955926d655a0ab615701776151892084e3⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨374,0x37579d007c83c01d60d806082c41500a0048021c0c2018,11,0x4928aa10ccd298012307951180233648109e0957f⟩,
⟨745,0x99c1f20f007583041620990380184082029,64,0x14d638104840d4517b215702cb06370ad6167448b8b7d10aa3334668924a23cc5234aa1154729305258a4a8dad1b2a475c41c0c4e269655b84cc13f528d451c44db86fc023434b00bb1016141a04ac0088c7a190c4d9c3f313db2afe1cac4d804ee18c855acab3136e19ec555caac936b2ad055b0ab80bbb⟩,
⟨1164,0x12504001f20f007582c41320700308104052008,52,0x16e039d44c90fbf199a2fe45fd91fd248635785ec8c32048408ec6270eb2269655b84cc120428d426d837e011a02ec4058506812b002231e864313670fcc4f6cabf872b136013b8632156b2acc4db89208cf62aae55649b595682ad855c05dd8f93⟩,
⟨1437,0xd91099849410007c83ac1d00c905f0280132091,35,0x208c45511d4245237586cd8dea298a5530a9a0e0e292a39e48e911f81b6e4c208fe8d5e1d644d2c9aa9204248240586960cf62aae55649b595682ad855c09998f93⟩,
⟨1518,0x19d011805001f20f207483401920c105882981320910438184082021,31,0x3e8497c8f8e1dc249546a10dfa0b1a5234a538cfb1aa235146ca0fb129305258a4a85960ab8181c2cc85672ab248103f309b7136040586960f93⟩,
⟨1518,0x6eaf6a1ac811803e41d60e907083241820b104c824410e06102080a402800c,69,0x74805ba1dd862b08e6080e2de84788b7d1002334441191e61b2a20c434286860cde2fa8a628908292a2994247855c0cee0b402e985ee122e3334925154c2a8c53d08c0119b24284d2c9aa93672adc55acab3136e2ab24dacab4156c133048109e093f528d451c427709b7136040587b2868a0c6c30c808d001127b655fc3f306fc⟩,
⟨299,0x9282000f907803ac1620990380184082029,49,0x5a40ad616582ae08311b46123c6d6949a0bdc1674026005009184ccc1748176202c283409586fc0e56004467b15572ab24dacab4156c2ae026606348c7a190c2eec9b3920427b64fd4abf8c642ad655989b704ee0fcc26dc4d81241⟩,
⟨374,0xdd5e6884ce10007c83ac1d00c105482801320870308104060020,9,0xcd123cc2154aa605d01b54475c4200838⟩,
⟨374,0x6eaf53826708003e41d60c105482801320900438184082030,35,0x27e80cc825a292a0d5803a848f02f201e80f70044009e0f5c5069142186405d86e70d9523ae4db8009801124084e9ca03957f09dc34ac1d203862aae55649b59568⟩,
⟨745,0x6eaf34410007c83ac1c20c906082a41400990438184040011,30,0x92c8e431c8c37546eb0e2821d452f0a9d14e82930361c73b848f1f62157004a0ccd24864508759134b002248109e0957f09dc34ac80f0f93⟩,
⟨68,0x49410007c83c01d60b104c81c00c2041,44,0x1d7c39d405b83131f6229ac0f700440144013c1eb8a0d05d24078999817607480e187a986c8025626d84d807e61d64004467b15572ab24dacab4156c2ae02eec9021241274e4f04abf8c642ad655989b70f93⟩,
⟨183,0x7903681ac0d403901680ac054,2,0x5720f93⟩,
⟨299,0x22807903681ac0d4,2,0x7c60f93⟩,
⟨374,0x23007903681ac0d4,2,0x7c70f93⟩,
⟨1164,0x1a6c0cd06601b40d805c0264110040,2,0x4a48f93⟩,
⟨1387,0x4420ff079037c1a809f,2,0x7be8f93⟩,
⟨1437,0x32ed949,2,0x7c90f93⟩,
⟨1518,0x21d07903681ac0d4,2,0x7c48f93⟩,
⟨1521,0x22107903681ac0d4,2,0x7c50f93⟩,
⟨1522,0x22507903681ac0d4,2,0x7c58f93⟩,
⟨1560,0x22d07903681ac0d4,2,0x7c68f93⟩,
⟨2312,0x8b4114086,2,0x6700f93⟩,
⟨2371,0x874114086,2,0x66e0f93⟩,
⟨2377,0x884114086,2,0x66e8f93⟩,
⟨2644,0x8a4114086,2,0x66f8f93⟩,
⟨2788,0x894114086,2,0x66f0f93⟩,
⟨3292,0x8c4114086,2,0x6708f93⟩,
⟨901,0xcbc6524120010,2,0x1c28f93⟩,
⟨3293,0x7283241700b00548280122086,2,0x6750f93⟩,
⟨3294,0x7383241600a90530280122086,2,0x6740f93⟩,
⟨3295,0x11087f83bc10007f83e81c00da06b035017c09e,2,0x7bd8f93⟩,
⟨3296,0x44219e07f83c81a80be050027c12c08e,2,0x77c0f93⟩,
⟨3143,0x69b810c06b,2,0x6238f93⟩,
⟨1696,0x1a6e0540218074028,2,0x3500f93⟩,
⟨3297,0x36a1b230d484001f20f207403681b00b8,2,0x7c30f93⟩,
⟨3304,0x44a0e706482c015208a,2,0x73f8f93⟩,
⟨3306,0x8c41d00c905802a414c08a,2,0x73e8f93⟩,
⟨3443,0x8c41d00b805802a414808a,2,0x73e0f93⟩,
⟨696,0x43a00b,2,0x15c0f93⟩,
⟨865,0x32920c90548224030010,2,0x1b08f93⟩,
⟨3702,0x7041b00b8050026412808a,2,0x73b0f93⟩,
⟨3305,0x1b50d91832416e0b00548280122086,2,0x6748f93⟩,
⟨2055,0x10007f83c81b40d406082f016e0b00530258080036,2,0x4038f93⟩,
⟨768,0xcd2027012008a016808403600d,2,0x1800f93⟩,
⟨3307,0x10006082f016e0b0050027c12c086,2,0x6758f93⟩,
⟨3708,0xf883a01a00c906202c015208a,2,0x73f0f93⟩,
⟨3709,0x4420f206d0364192099,2,0x7bb0f93⟩,
⟨3710,0x69b04620e806482dc1600a9,2,0x7bf8f93⟩,
⟨3711,0x69b347c23107403241600a9,2,0x7c00f93⟩,
⟨3832,0x4600f907903681b20c9,2,0x7c40f93⟩,
⟨3704,0x7041b00b8050027413208a,2,0x73c0f93⟩,
⟨3938,0x46022508003e41ec0f207503681920b8,2,0x7c20f93⟩,
⟨3958,0x23008003e41e40e807083681ac0b8,2,0x7c28f93⟩,
⟨3187,0x6df446010007903a01c20da06b02e00f0072,2,0x6398f93⟩,
⟨3963,0x1f20f507503981b40d6,2,0x7c80f93⟩,
⟨3965,0x23007c83d81e80f207403681920b8,2,0x7c18f93⟩,
⟨3967,0x43a0f907903841b40d9,2,0x7c88f93⟩,
⟨3962,0x3f210007e83d01e40e606d035815a09d,2,0x7bd0f93⟩,
⟨706,0x1ac608c839c1600a904381c804802000f806402200c,2,0x1610f93⟩,
⟨2006,0x67404600f6075030417c0bc05b8280082031,2,0x3eb0f93⟩,
⟨3600,0x8c03300f907a03c81d00da0648280132088,2,0x7080f93⟩,
⟨3956,0x8c04420f607903781b40d40648318132096,2,0x7ba0f93⟩,
⟨3959,0x4600f206d0364192099,2,0x7bb8f93⟩,
⟨3891,0x3c41d60c905802a414c091,2,0x7998f93⟩,
⟨3703,0x8c41b00b8050026412808a,2,0x73b8f93⟩,
⟨3701,0x6741b00b8050026412808a,2,0x73a8f93⟩,
⟨3968,0x46010007c83c81d00e106d03601700b7,2,0x7c08f93⟩,
⟨3969,0x23008003e41e40e806d03601700b7,2,0x7c10f93⟩,
⟨3235,0x36462210fc04001ec0da06c0358170078,2,0x6518f93⟩,
⟨3961,0x4600f907903681b2099,2,0x7bc8f93⟩,
⟨3707,0x1e80ec07403941880b805802a414808a,2,0x73d8f93⟩,
⟨3966,0x3c41d60d006482c01520a6,2,0x7bf0f93⟩,
⟨2,0x6ea800c004,2,0x10f93⟩,
⟨1721,0x1a6e08003e41ea0f107582c0114028,2,0x35c8f93⟩,
⟨3230,0x6c8c2000fd07583681a80c005e02780fc078,2,0x64f0f93⟩,
⟨1542,0x1ac8ce804402000ff07c83c41d60da06b8350192020,2,0x3030f93⟩,
⟨3955,0x7f41f20eb06d0280132094,2,0x7b98f93⟩,
⟨3954,0x7041f20eb06d0280132094,2,0x7b90f93⟩,
⟨2970,0x45010007903841b00d4068028012e060,2,0x5cd0f93⟩,
⟨3964,0x10e84001fe0f907583681a809f,2,0x7be0f93⟩,
⟨3705,0x4620f506c028013208a,2,0x73c8f93⟩,
⟨3700,0x8c416e0a9050026412808a,2,0x73a0f93⟩,
⟨3706,0x3f41e80e807283341880b805802a414808a,2,0x73d0f93⟩,
⟨697,0x34dc00b,2,0x15c8f93⟩,
⟨3457,0x1a6c0d403c81d00c905b82c0152087,2,0x6c08f93⟩,
⟨621,0x3401600a0048822801a009,2,0x1368f93⟩,
⟨899,0x19760648228112010,2,0x1c18f93⟩,
⟨2468,0xd37e7472ec0eb06482240e2041,2,0x4d20f93⟩,
⟨408,0x11283c81b40b80530280132096047022010e006,2,0xcc0f93⟩,
⟨3594,0x33440eb06c030413a09a04c8258120088,2,0x7050f93⟩,
⟨3970,0x4420f207083681b20c9,2,0x7c38f93⟩,
⟨3455,0x2300cc03c81b40d80548280132087,2,0x6bf8f93⟩,
⟨3960,0x43a0f207083681b2099,2,0x7bc0f93⟩,
⟨3957,0x8c044a0ff07d83901bc0da06c035018c096,2,0x7ba8f93⟩,
⟨3971,0x22807b837c1b40d4,2,0x7c78f93⟩,
⟨3456,0x1f107903a01b40d00648310132087,2,0x6c00f93⟩,
⟨3090,0x364a0e6,4,0x18244d909b78c23⟩,
⟨3062,0x364a064,3,0x2fd89a38c12⟩,
⟨3090,0x36ffb25,5,0xc7a18062fd89ac0c12⟩,
⟨3062,0x1b25,6,0x620957926de30485ff0bf6⟩,
⟨3090,0x34d8004,6,0x9059d2aae5564aaf8eb6⟩,
⟨3107,0x34d8086,6,0x671059d2aae5564aaf8eb6⟩,
⟨3972,0xcd1038413009003381840600290100030010005,7,0x849ec824202341bf04b90bd7⟩,
⟨3973,0x6c802300980308168082008,12,0x68136825604bd09345564aaf9566002255ac67b956e⟩,
⟨3974,0x6c8023806102b010403a00c,9,0x57515dc0b3416700ca002233dc2b3856f⟩,
⟨3975,0x6eac1f807f03981840b2041,86,0x9b011aa235e32bca948d740d801bf04670c4125720e186e905d617de319803d11610f8033880090aec14d60d5455e08e60ed04dac4190731288216749dc05090a0a55acab3155f25962ab02a2054514a426fc75290310a084ccc41c08550b5c1e084788c5e127a2de84960acb166e2ce4312857b18b2244848b899312f03334a38946a27ea4e9cabf955d1910321063f0c7d18f8311460f8c0316b62ca05888997⟩,
⟨2853,0x4640f206a03401840ae041,6,0x592897f28b64ec85900995⟩,
⟨720,0xdd5830417a061010007402800c,5,0x2d0199a4f04abf9224⟩,
⟨3976,0xcd104401380900308124060005,3,0x2b81c31557⟩,
⟨3977,0x1af6d64838010006102f0140092020,10,0x5b20aed144028742fd14372afe55e0ab80bf6⟩,
⟨1242,0x6c800c806102d00c0052019,16,0x46c084c26d04b000a2032408d15592abe5598008956b19ee55b825984ee⟩,
⟨3978,0xd6482000f207403401840b4038,9,0xaed160e22cc460945d2afe55e0ab80bf6⟩,
⟨3979,0x34d80f305301840b2019,4,0x140e13802658b48⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨265,0x6c8023006102d00dc03e019,16,0x15dc134c08483e701925564aaf9566002255ac67b956e08a6129025c84ee⟩,
⟨3980,0x358d9d008f024411e08703080f806e019,9,0x3190b662aac22985960960351c6a28356⟩,
⟨3981,0x4780c204f01f007c02c011,4,0x6320cd82d9839c⟩,
⟨3982,0x8f018409e03e017808003e016,3,0xc641a005b3⟩,
⟨3983,0x6f581fc0e005401840be01f,7,0x322858d157519a033442dc85b5⟩,
⟨3984,0x67402300980308154070008,6,0x109841c09a612c024d1559⟩,
⟨21,0x1b4dd4d04041e40e106403040e404100c8044018005,3,0x54026838d⟩,
⟨3985,0x4001e40ca06102b0124052005,16,0x32c096c12e140427f65168a2b88c11808056c5fc005400261c2037e8a2a⟩,
⟨3986,0x24b0bc01e80f2071030815c0a2031,8,0x10f220e052907d815582b545580a74⟩,
⟨3987,0xd4d00c4052011,3,0x55981e7872b⟩,
⟨4102,0x6eac1fc079035818407c01f,6,0x49405b917843344a38957f⟩,
⟨4390,0xdd583f810007a03c81b80c2057,6,0x5bd0b2316543344a38957f⟩,
⟨4975,0xce8092814209d030813c032011,48,0x14f417f80038ae60faa0eec26b01de03e010701c801a9037400480000c862ad6559860900872af050c49d213b0272e55fc9e113c527884f0c9e4031a10704ccc832124112e416cc19b059605741674aab955920ba15fc1ef0635⟩,
⟨5497,0xce8047812208f04381840b603b,10,0x18d851a0b5216dc2cc897216c616586a28356⟩,
⟨5506,0xd4d052019006702c0140088008,2,0x507825d⟩,
⟨5508,0xdeb892c3e010007883ac19209003c8184060029,45,0x3950a8a079c0f0806b15c40a9c96c066c17c220e005780a404a008e402293db274e31389b402b00a083218ab5956626dc2398482936b24281bf413c0386023400482ce91602ad055b0ab80bbb18de466c8c00eb2⟩,
⟨5508,0x49610007883ac1920c105882640f2061,61,0x10af23c448906680bc5178436b843e91d710700114a2d13a527b04f6405407292af631e4abf95842a5c343c696101226ce4da0ab71031196631ec643131f19ec2cd85b1956b2acc4db85eb80120b3a3ac8805900026d61f9813c06c2225648501c30f5d22c055a0ab61570177631bc8cd9180⟩,
⟨5508,0x24b08003c41d60c105882640f2061,28,0x27ae4e8c05407a314722834ac203860d843d7489587e626dc2398482936b242800482ce91602ad055b0ab80bbb18de466c8c00eb2⟩,
⟨5512,0x6c882000f107583681920c105802a4132087,5,0xde12024468c9b4136e⟩,
⟨5513,0xdd584001e20eb04c82200c2040,45,0xfbf1c222574a4b8ccd29a602504ad93c105a855fc9b29368201603281ca806a070c05286598d940b2c15942ae014b2b081518009059d1d6440004b7936d2ab24dac67b11602ad055b0ab80972233646005dd8c6f⟩,
⟨103,0x2660cc84001d60b004c81c00d0061024810004000c,51,0x4ef0168945800ce22d85e18841212820c4912092012be255884794d529365264a4a921418f6321898f8b3616c655acab3136e17ae151880580ca0b2c15942ae014b002416748b0119b23003ac8800096f26da55644b9136b2ad055b0ab80bbb⟩,
⟨103,0x4001e20eb04c8184080031,67,0x5010130841302b415d45890b021f6638440338a3b2af631e4ac4804f141a56203e68d2b0d900edc9b39368190c2cd8ab5956626dc2f5c5a9931f16c623984829214201603281ca806a070c05286598d940b2c15942ae014b2b081518009059d1d6440004b7936d2ab24dac67b11602ad055b0ab80972233646005dd8c6f⟩,
⟨5513,0xd9104001e20eb06d03241700b0050026c132087,7,0x343ca970d2c2024468c90a136e⟩,
⟨103,0x2000f107582640c2040,57,0xaec13d405685ee026304bc012c51914032742043802787a307ae2834ac48067072a15701c3014b029456106271031190c32ccaac931f19ec2cd85b1956b2acc4db85eb854611cc241490a00120b3a45808cd91801d64402c800096f26da25c89b595682ad855c05dd8c6f⟩,
⟨1993,0xd9104041e20eb0648264080031,19,0x12343e48d2c202448509b7096f26da4c7c9b58cf622c055a0ab6157012e4466c8c004ee⟩,
⟨5508,0x6eaf645ac7ce803f81f80e00400160092011,5,0x3da286e3344666957f⟩,
⟨5513,0x6c8b58f9d00bc83f81f80e00400160092011,8,0x7b450d46680ccc28b6517463d8c86⟩,
⟨5508,0x1b22d2004041fc0fc07583801820b0050026410e07902d0124062011,29,0x12231b4c1f906d48c9910562cb843e9589147655ec63c95840d900edc8c0119b24284d9c643136b2ad055b0ab80b362ad655989b70cd6⟩,
⟨363,0x364424b07f03f01d60c104c82441000790308124062029,57,0xe7516de41a40b58fb7165615705810aec0af62c3448707520e9c0a8833a823119224f60a328ccc28b45160a2b945d116c1c2008d028c0dfa3138158050418f63218aac8905166c55acab3136e17ae2d4c98f8b63002416748b0119b23003ac8805900026d655a0ab61570⟩,
⟨363,0x1e20eb04c8184080031,50,0x9118da60fc836a464c882b165c21f4a2c8a3227bc4f701b986c802d60e18ac20a0d0f9231386430cf622c0466c8c00b3616c655acab3136e17ae15184730905242840004b9136b19ac493092691b700ce25bcab4156c2ae02eec637936d⟩,
⟨1993,0x37579d012584041f40f106082400f206102c00c0010005,5,0x4510704e9c445157f⟩,
⟨1993,0x49610107883ac18209003c8184060029,35,0x51709ed08b601501ca4abd8c790f9209e037e936726d0321859b0b6326d655acab3136e17ae00482ce8eb219ac4930926838622c055a0ab61570177631bc8cd9180⟩,
⟨5508,0x11803c41d60da06c03241820b00548280132087,14,0x68e91d729784a48a4c11aa1afe45049b3936526cc4da0696152e⟩,
⟨1993,0x49610107883ac1920c104c81e40c2030,54,0x53e8ac9286a33302d9945b28ba29bc2cb08b614d635146190aa91a1238246a915860f921bf43611584091a343c6961012242840c463d8c86263e33d88b0119b23002cd85b1956b2acc4db85eb84ee201640009b595682ad855c05dd8c6f19ac493092691b7⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨3410,0x6c884960fe07e03ac1200800308160092030,24,0x7b450d06680ccc27484e9c3d1838617ae31ec643156b2acc4db88b0119b23002398482936b242855a0ab61570⟩,
⟨5513,0x1b22d63892c1fc0fc04001e40b405802480c0052005,8,0x27b4517011d88b60e10046814606fd⟩,
⟨5514,0x69b849610107883ac1820a904c824410e036,14,0x683948c2a8036a06d4882b107046008cd921420004dac8db8d25⟩,
⟨5515,0x1ac8d4d858029814a0a4038019808003f81f40d006102d0160092005,10,0x52202e3156e0130564825e14fa28440ac8a6b⟩,
⟨103,0xf107582640c2040,85,0xaa915502adc5c209fa159205882bd8a180ab8475c0bc8da829ea1234a46148a1ed43424ac594352808503ca040cd01998516ca2d145828ae51744380a3b2af631e4445158a0d9056246928d52141a1f240b591b7249a493066b0067200013b890a134b26aa4d9c9b31368256655b863d8c8612de4db4aac8cf6166c2d8c9b5956b2acc4db85eb8546002416748b015682ad855c05dd8c6f12e4466c8c00eb2⟩,
⟨363,0x92c2000f107583681920c105802a410e005,16,0x211e43a48190d7302f245046f0913224283ac89b4103129405358a9711a3⟩,
⟨1993,0x4001e20eb0648184080031,51,0x13ac666037712c0516c9ef8f4b27644ec49d713b4070c03881db86c202d6468c63d8c8612de4db498f8cf6166c2d8cab5956626dc2f5c2a308e6120a4850009059d22c025c88cd91801d6412c024d00672ab24dacab4156c2ae02eec63787e6⟩,
⟨3410,0x1a9c07583801900790308168032005,7,0x4005a88a0d26dc32cc9b59568⟩,
⟨5514,0xda804a01d607901800a4022005,2,0x39480a8⟩,
⟨363,0x49610007883ac1b40c906082a410e005,2,0xb5912b⟩,
⟨1993,0x10007883ac0c2040,46,0x5ee13ae04a008e4071805101c40468361016b0f92313890a156e190c32cc4b7936d263e33d859b156b2acc4db825804be1aa412680339559002416748b0119b23003ac85b1936b2ad055b0ab80bbb0a8c31bc5eb8972⟩,
⟨5516,0x1e20eb0308100062029,44,0x6ee13aca2d93df19984ec89d893ae276803881db8c7b190c2cd85b1956b2acc4db85eb854611cc241490a00120b3a45804b9119b23003ac8258049a00ce55649b5924c0f9225bcab4156c2ae02eec637936d⟩,
⟨1539,0x364424b08083f81f80f107583801920b005482600f2020,38,0x6e70f7e1056180c442943328b6334066613b027644ed005903861aa048506598c7b190c33d859b0b632ad655989b700120b3a45808cd91801d6412f824d155926d655a0ab61570⟩,
⟨103,0x7883ac0c2040,48,0x17b8094011c93ae2b18038c02880e202341b0830191b7249a49303e48d52097c12c024d006700242cd82ce8b632ab245809b5896f2ad055b06598c862ae015185dd8c6f189c46008cd92141d644db4ab7156b2acc4db85eb8972⟩,
⟨1539,0x10007583681920c105c02dc1600a004c824410e040,7,0x5270a4b0956128c36b890a1367⟩,
⟨1993,0xd37e7442000eb064830416009903c018408002e01600a4020005,53,0x47315da198821d81170cde1bcc3b6860317cc24445de8c9d2a8c367c6710508070c16742a0851b1208149c29205220a281ff447708e70e6e1d1c627118023364850759136a0a0840c45eb84e312e44fa0a35157f2ad4481065695702ad855a008d0bf6⟩,
⟨5516,0x67402000eb06c03241820b80580264080010,20,0x256e4b2c8eb95872b0c180c2468ce207060e182ce955720004c7caac92141d644da04b904ee⟩,
⟨1993,0x34de10007583241820b004c81e00c204001700b0052010,17,0x59d1208004847387c90e6e563080b12141d644da84b91204195a55c0ab61568⟩,
⟨5517,0x1a6fce883e41d60d806082c014007d03d01c40c205a01f00f0070032014805c010005,27,0x4294123082f08e41a143378aed17cc045c4888bbd189c51a8118811a27b655fcab507262af855a49a595702ad855a09aa8bf6⟩,
⟨5517,0x69bf3a224b08003ac1920c105802600f006101700b0052010,45,0x10ab29ac4890aa30ccd193a56340fd80c9253000481b385080b3a099825984d90a36241029385240a4414503fe847b11dc239c39b92141d644da881882b00a082f5c27193b42afe55a89020cad2ae055b0ab40bf6⟩,
⟨1993,0x34de10007583241820780308100062029,23,0x4807b04d90b3a1268aab8b632ab256343e486d20da00ed875907e609c625c8ab61568276855fcab50bf6⟩,
⟨5517,0x92c38010007c83a01b00c105802a414008a,6,0x8fe92272a7442ac7409204⟩,
⟨5518,0x19d112584701d60c105082640fa07103080c4022005,12,0xa36239c2a0873701280efc1de121426d414108188635⟩,
⟨5518,0x37579d112584001f20eb06483041520990388184062005,19,0xe1882a158e1fee3cec7fd958d199a534c9218e3a1cbc4058759136a0fcc4f04abf9142⟩,
⟨5519,0x1ac9ce8892c23010007c83ac1920b8054826010e07103080c4022005,28,0x19d437387c0882f2530076c284004d09b2146c292051408f6239c39b83bf07780ea090a0eb226ce4da881882b00a081f988a10bf6⟩,
⟨5520,0x92c2000f907403601820b00548280114088,3,0x534cac68e3a⟩,
⟨5521,0x1babd4ee7443fc0f907583801920c105802a414009104382000e206102c007c032005,19,0x2aa855815860bf452382dc94bd19a238c08f30dce105e037825213b4286e55fc8a10d2e⟩,
⟨5521,0xd37e74449610007583241820b0054828013009104381e00c2005,47,0x2984536031314e82b8816685f9094215c02bd85082b22033424b904d02f23be094b0b482b202ef464e954c2a8c53d07408eb226ce4d94959955a26d414108188bd709c64f04a1b957f2ad4450865695702ad855a06970bf6⟩,
⟨5522,0x1ac912584001f20eb07403041600a9050827813809804401840b2010,10,0x5b084d920640d8ca4e8e3a169048508188bf6⟩,
⟨5523,0x3757a9dce887f81f20eb07003601920c105802a412208704001c40c2058010007c032005,17,0xab0155417e86bf05b929d0334467511e61b9c20bc06f0eb2276850dcabf9142⟩,
⟨5523,0x3757a9dce8892c2000f907583601920c105482841220870388184062005,44,0x40e23580260aed0bc60b3408285700af61420ac98b61177a40c81b18ccd2a9252749218e3a242814108188bd7278250dca350635019a55689b515921e883d18ac79204276855fc697158e228455b03f30bf6⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨5524,0x37579d112583e41d60c906082c015208704001c40c2058010007c032005,21,0xaac14dc2ac053a05fa0b7233448f3154c19d43738417883801bc3ac89b40bd7276850dcabf9142⟩,
⟨5525,0xdd5eb273a224b07c83ac1b60c906082a410e07d03881840b00310100064028005,24,0x40e23580260aed0bc60b3408285700af61420aca0bbd26d414108188bd70fcc4ed09e0943728d455fc5b08bf6⟩,
⟨5519,0xd37e7472ec10007583241820780308100062005,67,0xb342ba87fe00981420576866203b6037807304b9105e24f464c8dce0d1425a0900953719d45358912138b2a8655186668c9d2b2a125c5b092982b2656480668f441e8c18d4ac883862b1e34b8671059d1d6455689b51031056014103f313b427824fa0abf92042284563836307c9195a55c0ab615682ad4138c4b90bf6⟩,
⟨5522,0x34859d107581c4062011,3,0x1cdc1df83bc⟩,
⟨5523,0xce8892c23010007c83ac1d00da06c03041600a90500160040019,11,0x76c41782951f0256407408eb226ce0ac02821204⟩,
⟨1507,0x69bc1c007d03881840b40310100074032005,20,0x40e23580260aed0bc60b3408285700af64ed09e0943728d455fcab504d92ad855a00648bf6⟩,
⟨5518,0x69bf3a210007583241820780308100062005,44,0x70a33887a215940ab414242f195932b242ef4666924325301364473931d09302d8848206322b1e563890a0eb22ab055689b5050420622f5c3f304e312e44ed0abf956a22841b183e48cad2ae055b0ab40bf6⟩,
⟨5518,0x34df9d108003ac1920c103c0184080031,31,0x395c1c28e392b244a60473931d120852f4a9c859d12100048008958e22841b1890a0eb22ab055689b507e609c625c865695702ad855a03e48bf6⟩,
⟨5519,0xce804001f20eb06c03241820990388100062028,14,0x8a11590075a34b0ac6100012e41f989020ce20b3a555caac8eb2⟩,
⟨5523,0x348410007c83ac1b40d806482e010e07101b00c4050011,14,0x6750dce1f021db03a41142077e0ef01d6918023363ac89b387e6⟩,
⟨5526,0x9984961c107583681920b00500244110087,11,0x4b2c95b95861abe5238a4d94d529a248509b41031⟩,
⟨1993,0x1a6f08003ac1920c103c0184080031,41,0x5e30ab833348349224215656587a58383070c564c41c04b0028e1268ac78ce20024167447392982aae241498f8b632ab256383e492141d642f5c3f304e312e455a89020cad2ae055b0ab40bf6⟩,
⟨5518,0x1a6fce8892c1d60710308124062011,33,0x9ea15da2f980ad015b02c402e0009059d1448241029208e72b24313890a0eb226d4141081894072afe55a850b8a362ae055b0ab4134b26aa55f0ab48bf6⟩,
⟨5519,0x34df9d112583ac0e206102480c4052005,29,0xaed13d405685f3025f02740588512052411ce1bbc1460c4e2428141081894072afe55a850b8a362ae055b0ab4134b26aa55f0ab48bf6⟩,
⟨5523,0xd37892c2000eb06d03601820b0054826412208703c0184092005,27,0x389c8748d4b21563814a6a94bc291a05a05de9499293032746bf95461a1e48509b3903109c6481065695702ad855a06930f3b⟩,
⟨5527,0x34de0eb06f02c0140091044021c0fa071030812408e005,14,0x54c0f68155427985f3016802d42ef462712b32ad055fcab509fa⟩,
⟨5528,0x1a6f12584001d60c105802800f8078,12,0x215653589121546199a3274ab51204195a55c0ab61568⟩,
⟨5527,0x34de0eb06d82c014009b048822010e07d0388184092005,17,0x1622b2e28908278b61280e55fcab50a17146c55c0ab6156826964d54abe1569⟩,
⟨5523,0x34de24b08003ac1820b0054826412208703c0184092005,15,0x4ba880d101c2b26565cacc0f3b2062138c65695702ad855a06930bf6⟩,
⟨5529,0x69bc49610007583041600a0048822010e0780308160092005,30,0x58e816513d42d505f3052d2b2e05a85de9598189c14108188bd7286e058851b15702ad855a09a593552af855a450b84e3280e55fcab50bf6⟩,
⟨5530,0x359216007001f40e206102c014008e020,6,0x58a89f50bf217e85de8bf6⟩,
⟨5519,0x69bf3a397612584001d60c806081e00c2031,56,0x15da11c00ad01fa04be099c5b0836320645280aa30c9d2b3403347a20f460c6a56640b10b412b263498363158f19c400481c3059d189c4850759155a26d440c4158050417ae1f989da1407286e55fcab50a17146c55c0ab6156826964d54abe15692b1c28382718bf6⟩,
⟨5529,0x35eda6f03e81c40d406102c012408e005,10,0x4f50b1d17cc05940b5156c2ad055fcab50bf6⟩,
⟨5531,0x34df9a312584001d60da06082c00f006102d0124020005,44,0x2b42bb412f820204ce03242ca03631fe8423ca5014d624485518acc0ccd193a56640b10c4e24284da881882b00a084ed0a03957f2ad448106568a17146c55c0ab6156809c64d2c9aa957c2ad228905aa0bf6⟩,
⟨5532,0x19770b004001d60c105c02c01520a0048821810007d03081600a0040,26,0x31905f91ca415ec713855a19e441a487489562156466c90a13552ab42f5c98e936a12e452dca5e94d5121052745720eb2⟩,
⟨5519,0x1a6fce884001d60c103c0184080031,41,0x10541e883d18ace0bbd193a55141c2890800240044acd86c60dde2890473931d16c42410aab958f2b1c485075915582ab44da83f314372afe55a89020cad2ae055b0ab40a17141c1f242718972⟩,
⟨1993,0xd3784001d60c103c0184080031,37,0x8381446051c7a590002b3056640b100120b3a2d505121557263e2d8caac958f146c285c50707c9280e55c0abe157f2ad855a4ab51568189c3ac89a593550fcc138c4b90bf6⟩,
⟨5519,0x33a010007583241820b004c81e0080010,8,0x195a404880b158c20164db898f8972⟩,
⟨5531,0x1a4007581c4062029,6,0x3bb07480da41b408c0119b⟩,
⟨5532,0x92c2000f907583681920c105802a4140088,6,0x77c0e812b2045087591367⟩,
⟨5533,0x69b82000eb06483041600a903c0184080010,43,0x52ec713949d21d225584ad8dce2b2c20ac41c00e709d455fc5a98cac195a5670258049a2b1e0e0c90a136d2adc55acab3136e17ae55645b1931f002433882ce8eb21e960e188b0119b230025c89b59132⟩,
⟨5534,0x1a6e08003ac1820b00548264122040,26,0x7dd8e1112b6525c7000dfe1b2835142cb05650ab8052c9b6955900243d2c9b591321a4c33882ce916012e4466c8c00eb2⟩,
⟨5535,0x34da0c803081680b2019,5,0x156c141a13642658bf6⟩,
⟨5536,0x35939d0125858010007d03081600a0020,5,0xb690bf217e85eb8bf6⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨5537,0x6b273a024b0b003e813007d03881840b0005,12,0x155829b85580a742b4020e00a384b0093455645de8bf6⟩,
⟨5538,0x6c8f4dc10007583201600a004c01e00c2040,39,0x151422d857b03f417e42fd0267142e2834ab615a1177a3334a1b93b412c255fc656957826d00ac02820bd709c612c006480120b3a45808cd91801d64567c24d155916c64dac4b9136e⟩,
⟨1506,0x37afb22d6383800fa07103081680b005001e00c4040017,7,0x11c857605fa0bc451a8a1b8bbd⟩,
⟨608,0x364416107581f40e807103401680b00500248090010005,15,0x2bb04f5016202b42f78a01811904c050cca190c4e190c55acab3136e⟩,
⟨608,0x1b2207583800fa07403881840b405802480f0062024010005c010005,18,0x5760b0d08e417e42fd0260146e55ec63c957f0bc42ef49b38c862ad655989b70a17⟩,
⟨220,0x37afb22d63e7404960e002f806402e005,5,0x54501b8116c2390504⟩,
⟨5539,0x1bd7d916b1f3a024b03881840b0049018806402e005,17,0xaec02b411c012f01620fbe17e806e1437280e2f5c5b184b0142e099c1580504⟩,
⟨1993,0x4001d60c103c0184080031,56,0x12c22d38666157f2b46098046b08cc03f40820133829d141a2cc463d956c190c55c0ad1159f019212c024d159e2b3a1b20acd8f4b070c0f3400908e60b3a241498f8b632ab245809b587c92300466c90a0eb2188455b8ab5956626dc3138158050417ae1f982718972⟩,
⟨5540,0x674049619008003e41d60e806c03241700b004c8244110087,13,0x12b723ae4b2c80515871aa6367479e921426ce4da0818931f⟩,
⟨5540,0x3593a40ce8092c2000f907583241600a9048821c0c2005,18,0x6750f811b9c20b00a395a4291838e88a112982300466c7591367263e44cc6930bf6⟩,
⟨5541,0x69bc0d405a024811c08a005,8,0x13d42bb45f3015a02b655b0ab40bf6⟩,
⟨5542,0xdbe86642000fd07a03ac1700b0054828013209104381f00f0072,16,0x1a96389c6ff10e918e44888a5e1542292e5260a4b118026ce4d949b40d26⟩,
⟨5543,0x6b273a024b08003f41e80eb05802a413209104381f00f0072,14,0x97504911b6a569879e84ee2ab24c7cabb9133195a55c06930bf6⟩,
⟨1993,0x2000eb03c0184080031,55,0x126813395a704bc5694666959902c428d80b30a24142e2838ad206c7070c32b4acd83cd280e55c0671001211b62d50abe157f2ad81674482931f16c65564ab48c842ad455a04b5896c12de1f242718c4e2300466c90a0eb226964d549b682b00a0825c83f30bf6⟩,
⟨5540,0x10007583041320700308100062011,50,0x7df92221c225508a4b94d229a634ac4ad8ccd0d900e6404a0395076e4d949b4136d278255fc632156b2acc4db847309052428402c6ca05960aca15700a580120b3a3ac83f310002ab24dac67b11602ad055b0ab80972233646006330067⟩,
⟨5540,0x8003ac1820990380184080031,51,0x221c5e18831212848904ab095f12b6526c7000e011a8a34941c315a40b2c15942ae014b2000402c90a136d0fcc3190abe8c652adc556498f8cf6166c2d8c9b5956b2acc4db85eb87c9002416748b015682ad855c0633006712e4466c8c00eb2⟩,
⟨5540,0x4001d60c10380184080031,47,0x56584ad8f4b23b20b501c3082b10700e0c18500b201ce03246a904be09601268ad20012166c33d82ce931f16c655648b0136b2ad055b09da15702afe3198632118023364850759136d2ad655989b70bd712e4019c3f307c9⟩,
⟨5518,0x67472ec24b075830413209003c81c40c2031,46,0x40b0d7f105e32646cf8841165c11e82a08508116a2cd028d85240a28283847386c62b1c56481db0ce2070c167462712141d644d9c9b5050420621f985de145d2afe55a861595702ad855a09b5956026964d542770bf6⟩,
⟨5518,0x33a224b075830413209003c81c40c2031,42,0x6d310901ff6415070b0d2b1b2a2058671082f19320e144208b2e0d8c564845a8b340e30239c5b109042b1c313890a0eb22ab055689b507e617785174abf956a185655c0ab6156826d655809a59355⟩,
⟨5544,0xce8892c1d60790388184062029,12,0xa48239c38c86ef242814108188bbc2ae055b0ab4136b⟩,
⟨1539,0x1a6f08003ac1820b0054826412208703c81840b2040,27,0x4b2c95b95861abe5234a4d9498292a475c6bf86031b3e2d845070b3414542d2090a136726d040c44b9156c2ad0402c79d8e52⟩,
⟨1539,0x19d108003ac1820b0054826412208703c81c40c2040,25,0x14d3128c36a040b082f1932210459708b70c0625c85de145d2afe55a861595702ad855a09b5956026964d548058f3b⟩,
⟨2374,0xce884001d60c104c8184080031,36,0x108220bc45a8b3412ac4c745b1149d29aa1674572090819c4180c79d958e2016313890a0eb226d41f985de0c2b2ae055b0ab4136b2ac04d2c9aa86c62b5056903e48972⟩,
⟨5545,0xe004001b40c105d02dc1600a90530280110040,8,0x2976389ca4e90e912ac42ac4b91132⟩,
⟨5546,0x4cc10007c03c01d60da06082dc1600a9050024410e040,13,0xe3025105464a5d959629a656a490a134b26aa25c86e70d26⟩,
⟨2374,0x67442000eb0608184080031,37,0x565090016507a20f462b540e18ac90ce211ce167441788380934125c23d8498108212f845b8b3e128c1b18ad4136b24283ac8aad136a0a0840c44b900670fcc32cc3e495a4⟩,
⟨5547,0xd37e90b2ec24b07b03ac1b40a004c82400e206802c00d8062028,19,0x204c3b6074814160eb41df83bc14460e188c0119b0fcc33882ce8eb22ad855a041c0bf6⟩,
⟨5548,0x35939d008003ac1920c10580264080010,6,0xac61013263e25c88058bf6⟩,
⟨5548,0xd3784001d60c104c8184080031,61,0x154229a44c888558b79244814ac66689f62b4a56640b10a17141c56b01f295ab1932210446b0b2e116a1c64615945d280e55c0abe157f2ad82cd0ab4956a2ad031389a5935526ca4da02820bd70fcc2ef0ad207c916a84c7c5b188e7120a4850009059d2aae5564759100b200025c84a30bf6⟩,
⟨5548,0x4001d60c104c8184080031,17,0x159e070c1b1cacd83cd11cc56b08c0119b24281f98ad2090512e4555caac8946⟩,
⟨5549,0xd3783ac10007903881680b0038,10,0x61588b52ae055f0ab615692ad031389a59355⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨5550,0x34dc10007c03c01d60da06082c01520a0048821c080036,6,0xad5082b107046008cd9214⟩,
⟨5551,0xdd5e9bb3a010007583041700b004c024411006102c0100070037,23,0x38006a2905f12b6165816a03e906144ed0abf918026da338825800c9093400482ce95572ab23ac87a58972⟩,
⟨5552,0x36459d012583ac100079034018406e019,29,0x4110aea2c48576054500ac516007303e9041021f425e134b26aa4d9cab5956626dc32cc5b184b009c012f806480120b3a555caac8eb2⟩,
⟨2374,0x2000eb0608184080031,48,0x17d42fe860c15b02af64df4abc15af2b5c34987a59132070c1b1cacd83cd11cc56b425f04e0093456b0671059d2aae241498f8b632ab225185de15a42300466c90a0eb226964d549b3956e2ad655989b7097200ce1f9865987c9⟩,
⟨1993,0x1000758184080031,55,0x35146ff103202f252744098da81e7a20b024d0d261932210425f06c7070c2cb8ad6959b079a30ac5de0bbb28ba55c0671001211b62cd0abe157f2ad81674482931f16c65564ab4956a2ad025ac4b6096f128c1f248c0119b24283ac89a5935526da40c44b907e6⟩,
⟨2374,0x1babda86c882020eb06082c015209903c8160080037,55,0x48744439263246249644ac8e4621d243c06ea8dd61b90400ca6a94bc293252606bf954629d0537068790121864283443e887024284d2c9aa936726ca4da0ab7156b2acc4db88188cd628ba55fc5b1931f201640009b58d2b19ec4580ab4156c2ae025c88cd9180⟩,
⟨5540,0x1babce808c01820b705482801000790340160070031,9,0x1224199a1f906488c9911822cb8a2e957f⟩,
⟨5548,0xda86c881d60da05b82c01520a004c821c0f2069,13,0xdad29324048a5e8a0d1c6028ec619136e2ad855c06958dce⟩,
⟨5553,0xdd5ed43644101075830415209903c8160080031,25,0x12231b4c1f9064c8b2e2b5836a4415894624281f9866b145d2afe4c7c67b116023364600800097226d655a0ab61570⟩,
⟨5554,0x7803ac10007903801680b0029,23,0x2c985ec8aec18082c4859708c10e521bf4627134b2adc5174abf8c6418d231e86430c662ad655989b71367⟩,
⟨5553,0x1d60c10380184080031,63,0x29ac684148e14e22b88a5e8f4b0c0017e87180dce070c0370619082b022402c81f383ec01ce032425f04b0093456c436415b200242d4c59b0cf60b3a4c7c5b1955922c04dac634956818f455b0a1b93b4190c55c0abf854618cc31908c0119b24283ac89b3956b2acc4db85eb897200ce1f9866b07c9⟩,
⟨5555,0x69bc1d608003f81f40e206102d00ec06201b,25,0x52516262c545768b2717cc24b848887bf0a4e14884770c4e26964d54abe15692ae055b0ab4146a28e255fcab50bf6⟩,
⟨5556,0x24b07583a01b40d806482e01600a90500264122087,20,0x23ae373895b90031abe52f0a46949b25965260a4a8d7e1afe53a0687921426ce4da08188e5e⟩,
⟨5557,0xe806c032416e0b00548280132087,6,0xa5e14981c6036b46e70e5e⟩,
⟨5558,0x6a41b00b005602a414009c04c8244110087,6,0x6a40e1b1bfc5264a5d94bd⟩,
⟨5559,0xcbb092c1d60e806c03241700b00548280132010,16,0x1c1c386c6eb0d99200656d883c92f42b6833881c3059d23003ac89a58e5e⟩,
⟨5560,0x359224b07f03e41d60da06c03241700b00548280132087,26,0x97811d41c86344092c90f01baa37586e41003297852606900d7f2a6853a08eb8d0f2b6a48509a5935526ce40c48a10e5e⟩,
⟨5561,0x1ac912583f81f20eb06c03241700b00548280132010,14,0x7dc0e131c525254a5e8943121056e098e95b71d644da88a10e5e⟩,
⟨5562,0x337424b0608284132010,5,0x1054070c3fdc7fd8f3b⟩,
⟨5563,0x34de24b07f03e41d60b805802a414009903081680b2010,6,0x50715b914482d20ab61568⟩,
⟨5564,0x1ac912583f81f20eb06d03241700b00548280132010,3,0x56e494c0bf6⟩,
⟨5563,0x1a6f12583f81f20eb06d02e01600a905002640fa0710308168020005,20,0x2b32058851b0a17141c56f05aa0c4e26964d54abe15692ae055b0ab414072afe55a8add8bf6⟩,
⟨5561,0xd64892c1fc0f907583241700b00548280132010,2,0xadc9016⟩,
⟨5561,0xd37e5d84960fe07c83ac1700b0054828013207d03881840b4010,13,0x15972b7634986710012070c16747591031141c56e4ab61568⟩,
⟨5564,0x1a6fce883e41d60c104c8184080031,48,0x1e26380482a09591f623eec7098e1b1ca43de4a4a94d5070a33704a1890800240044add931d2b7256e836315920dde239cad985202300485075913672ab055689b50504206225c83f30cd62b62402c668924f199a49383e4956a⟩,
⟨5565,0x34df9d012583041740b0050024411008704001fc0fa07103401840b2018,17,0xaca15782a0c53a0aaa14d85618ac38a0e091a28905a4156828a055fcab50b63⟩,
⟨5566,0x69bf3a024b07c83241820ba058028012208804382000fe07d03881840b0018,18,0x5648ab714fa29d05550a6c2b0c561c246929817ae55b0ab414372afe55a898f8bf6⟩,
⟨5567,0x34df9d012583e41d60c104c82000fe07d0388184062029,28,0x2b32058850b8a0e2b7c56f469283860ddc0ed862712140fcc13b8a03957f2ad440005aa131f16c60048671059d2aae55647590bf6⟩,
⟨5568,0x69bc4960fe07c83ac1b40b805802a414009904381840b4059,6,0x50715b814482d20ab61568⟩,
⟨5568,0xd37e7404960fe07c83ac1700a004c82000fa07103080c4050011,20,0xa8a0e701ca95a02b800eb41f007e62ad855a0a1b957f2ad42d8c98f8ce20b3a555caac8eb2⟩,
⟨5569,0xce808c044219a0a704041f20eb07003381920c105b82c014809d04c81b80bc050027810006e021,28,0x13f40cb87ba12f9067a2280ac290870a8a41a482f857f24281410805924f2a2036546d70ce20b3a555caac8eb220004d9c98f8972⟩,
⟨5561,0x1a6f07c83ac1820990308164080031,66,0x2c585be1dc640c8ae090d728fe526ca4b14951b5a17f88eb8838156e4adc53e8aaa259629b0ac315870fbc1f605070d0f091a56f45120b48230048509a5936820622f5c2771568283650dcabf931f2b722d8c3f30d25070c5700adf8cd120003334927156a249e402cad88cd60f9225c8671059d2aae5564ade0eb2⟩,
⟨5561,0xd3783e41d60c104c8184080031,46,0xacc8162146c285c50715be2b7234941c315c02b7e3388009059d16a8555c800131f16c65564ade0ccd19a249389278c4e24283ac89a5935512e41f9866b07c92b6213b8805957c2ad255c0ab61568280e55fcab50bf6⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨5564,0x34de24b08083c01d60c105802a413209103c81c40c2059,50,0x2980cd11574223041c125017cc4adc53e016f15544b2c53615861abe5234a4d9498292a35fc6cf8ce2002416742988b620a5c2d845070b3414542d2062712141d644d9c9b4136a0a0840c466b15692ae055b0ab414712afe55a879d8e52⟩,
⟨5565,0x8083e01ec0f007583801820b705802a414009b04c822010e036,23,0x413890e903226643efcaa79543293a424091892231c2205e46d40d951b4c2058409801124284d949b4100b⟩,
⟨5566,0x337597712586601b00b805b8280132088,5,0x10541f623f547098e1b⟩,
⟨5518,0xd37e7441d60c104c8184080031,57,0xfe31c2225647dc10e91c5238c09440f772b7c4c74a4a951b29aa52f42ce8cdc1286242067115bd105e32644208b2e116e56f07290f3b0d8c5638ad40eb226ce4da88188bd712e4019c3f30cd60f92402ca2e957f2ad430ac65695b92ae055b0ab415b126964d54abe1569⟩,
⟨5567,0x35939d0133092c1d60c906082c0132091,18,0x96592b72b0c561c246901324284da0277131f20003494671059d2aae55647590bf6⟩,
⟨1817,0x69bc1d60c104c8184080031,66,0x7b40a6325961570537057502e205bc5768beb0a5633344fb09f92b4a56640b10a17141c56fcad588381932210446b0012165c56b42ce88e716a81c6459a15572000241498f8b632ab256386158cad2b725174a0395702af855fcab615692ad455a062712141d644d2c9aa93680a082f5c4b907e619ac1f24ad88bf6⟩,
⟨5518,0xcbb092c1f20eb06c03241700b00548280132010,2,0xadb9142⟩,
⟨5547,0xce808c035010107c830416e0a9050026410e031,8,0xfc84d8c8748e301b7237383f30d2b⟩,
⟨5561,0x24b0cc83f81d60c105b02c013a099,8,0x1ff241a48cd921429965254a6a9499⟩,
⟨5567,0x6641d60da05802a414009c04d8264122087,9,0xd45206437f88c012141a56525ca4d9495⟩,
⟨5568,0x3ac1b00c104c8184080031,62,0x6be9587107041a094408a9266438c03f215ab1b9c41fc918895920d2417cadf94d52978532ca4c9498292a35fcaa895462a3853a0a6e0d0f091a4d2c9aa936726d040c45eb80670fcc1f24277100b263e40001c303cd1a561b1cacd88e6120a4dac90a15b119c416748b0071912e4466c8c00eb2⟩,
⟨1817,0x1d60c104c8184080031,48,0x251040708088e290be45464a5d8fb31f7037f87088d451b2816582b295bf0ab805e4ae00d2b070c1b1cacd83cd19c40048473059d2000241498f955922c04dac38c900b2300466c90a0eb226964d549b3903112e4019c3f315b1⟩,
⟨5544,0x19d112584041d60c10388184062029,19,0x56cc6668cd1249c493c2920cad11ce56a037792140a0840c466b156a2ae055b0ab4136b⟩,
⟨5568,0x92c3320eb07403681920b00548280122087,16,0x23ae4adc6e712cb1c60357cac314bc291a526ca4c149524284da08188d26⟩,
⟨5569,0x35edac9cdd08743bc1c00bf05381fc0e006d036019c0c105c02dc1600a004e826010007f03701780a004f02000dc042018,18,0x7e689fa163a0cb842788a9113c0cf42d28959210e11e0834905f0afe14108188972⟩,
⟨5569,0x19d107c83ac1b40c105b82801220870308164080031,67,0x37e46a28ee3206457042ff0a7d107029b055e0ab715604adc6af8aaa25965350a47147f293635f8a5e14bd297452e4a8814e81c6033a86e7118024283ac89b40bd70fcc506ca1b94712afe44c86668b541a4c2d2026c852019a2493c818850419ac4938ab5156c2ad045085a0936a0e324dac36315a82b621f244b90bf6⟩,
⟨5570,0x133092c44a0fa07403601920b0054829c122087,6,0x93492cb1baa35f86f014e5⟩,
⟨5571,0x99849622407583681920b00500244110087,9,0x12b72596357cac3149d291848509b41031⟩,
⟨5569,0xce883e41d60da06082801220870308164080031,20,0x1c605708a5d95c323ae57048a10b4116904da09b507e60e324dac69306c62b5056c43e48972⟩,
⟨5572,0x1a9d0b003ac1d00e006d03601920b0054829814009b048821c10007f03e81c40c2058,18,0x53e8ac914d82adc5580d5f15545238a4d8d7e297a52e4a740e3019d448507590d26⟩,
⟨5572,0x6a7449616007c83ac1b40d806482c01520a0048821c10007f03e81c40c2058,10,0xae115c323ae3738ae2114226d040c45eb8d26⟩,
⟨5573,0x1af6ce883ac0fa0710308160092005,15,0x56640b10a36142e31389a593552ac055c0ab61568280e55fcab5136b⟩,
⟨5569,0x67441f20eb06d03041400910438184080031,28,0x2b884a6050715c52b821f98ab61568286e55fc36315a82b6233345aa052019a2493c818850412e4335892707c92ad44dac0088bf6⟩,
⟨5569,0x33a20f907583681820a00438184080031,39,0x565050705092b8a178c26c84980c640e18ae080112ab44da85eb87e60e3255b0ab406c62b50564847395b3199a4850ad88b540a40334492790310a0825c866b124e0f9255a89b58bf6⟩,
⟨5572,0x3e41d60da06483041600a9050024410c040,20,0x221c25647be90e921e033c87148e301cae45088cd935526ce44c866e14b7297a53544840eb2⟩,
⟨5569,0x19d107c83ac1b40c10500184080031,51,0x98cacd0267146c285c50715c409b2126031903850b3a3388ae08eb226964d54aac155a26d40ac05eb87e60e325580ab8156c2ad0501ca1b957f0d8c56a0ac908e72b6633342900cd1249e40c4927156a26d633583e4850412e44850ad88bf6⟩,
⟨5569,0xce883e41d60c10500184080031,42,0x28404a4094256545071597019234986710012070c167426c931d092e5704ac908e72b6614806668cd1249c493c90a0eb226d4141081887e619ac1c64ab5156c2ad04dac36315a82b621f244b90bf6⟩,
⟨5574,0x3757af6d6488942020c105b82c015208804381e40ee036,14,0x5950cd1163a48c46cd08181048439871394bb298e44c864c8dce⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨5569,0x67441d60c10500184080031,66,0x6a392cb1c0a29b80b8816f15da2fac4fb09f902c4285c50715c32918571869303862b2433880090b5411ce16744178838092e11ec24c048a108212f859708b7167c30ac65695c124283ac89a5935526d055689b5050420622f5c3f30cd60e325580ab8156c2ad0501ca2e957f2ad44dac36315a82b621f244b90bf6⟩,
⟨5575,0x1af6ce8e5dc4960f9075830415209804382000fa0710308168062020,19,0x565050705092b8a178c26c84982ab44da8282103117ae1f98ab5156c2ad04dac0088bf6⟩,
⟨5576,0x337424b04f0270130018,5,0x5650b28120024d155a⟩,
⟨5524,0x1af6ce8892c1f20eb06082a414209804382000fa0710308168062010,21,0x1594141c0d9cae285e309b257207a20f46070c571c9b50bd70fcc55a8ab6156826d618d40088bf6⟩,
⟨1507,0xce8892c1f20eb06082a414209804382000fe07d03881840b4031,30,0x2fd0a170b7228381b395950bc61364066849720f22d50aca00112ab44da85eb956c2ad050dcabf956a0c6a564847395b326d6141090a0bf6⟩,
⟨1507,0x674449610107c83ac1820a104c01c40c2031,30,0x8190f441e8c4c74a4e83850b3a2b9067105e32b24239cad98520199a3344927124f24283ac8aac155a26d414108188cd62ad44dac36315a8⟩,
⟨1507,0x33a20eb0608184080031,49,0x15c61a4c52741c303632b2433885aa08e70b3a20bc24b847b0930122842084be165c22dc59f0c2b195a178cae086c62b505174ab8157f2ad855a8ab4136b2ac04850759134b26aa55689b50504206225c83f30cd60f9256c438c8bf6⟩,
⟨5524,0x1a6fce8092c1f80fa04c01c40c2005,12,0x2b4250dc26c8ccd2afe55b0ab5156816c61268aac8bf6⟩,
⟨5525,0x1ac80b003ac1d00e006d03601920b0054829814009b048821c10007f03e81c40c2020,20,0x14fa17f85358ab715ac357c554948e293635f8a5e94b929d038c067512141d6455989b70d26⟩,
⟨5544,0x4960fe07e03e41d60da05802a414009104382000e206102d0164040019,25,0x15c22b86475c6e71595286e3334668957f2af04508576159f09a6135826c8b4826d055acab3136e20622f5c6930bf6⟩,
⟨3547,0xd6405801f20eb07003681920b705802a414009b048821c10007f03e81c40c2020,4,0x2b2a37386ed9142⟩,
⟨5525,0xdd5e7404960fe07e03e41d60c905802a414009804882000e2061,34,0x16685700af6151402600de03b620c46ed95a1286e4f049da0ccd19a255fc81882b00a082f5c064959400244da0ad40ce20b3a555c75904b00934556498f8b63⟩,
⟨3547,0x359024b07c83ac1b40c905b82c01520a0048821c10007f03e81c40c205a02c0080032005,34,0x176005600982a0c53e81db14d620e06af95c3291c526c9d8140f281052eca5e94b9286650c8a188e301bb6373890a0eb22acc4db881882b00a082f5c6931142⟩,
⟨5569,0x67404cc24b07583a01b00c905802a4140091,12,0x1c605708a5d95c326d04c7c6930ce20b3a555caac8eb2⟩,
⟨3547,0x67404960fe07e03e41d60c905802a414009804882000e2061,30,0x6ed8ccc19a0039c8eb88382b824a6c5a995702aea55e0aca91422adc55acab3136e17ae0048ad40ce20b3a555c75904b00934556498f8b63⟩,
⟨5525,0x35939d012583f01f409803881840b0005,6,0xad09437199a55fcabc1570⟩,
⟨526,0x37579d012584601f80eb06082601000710308160092031,32,0xa8a15ec10705f92b4650dc666957f2ad655989b70bd7142e07e813382b00a08032441580e5096012688c012142b2800482ce95572ab23ac89b4119b⟩,
⟨526,0x674049610107c83ac1820a004c01c40c2031,51,0x333013015a32aea55e010708d6119807e801a029d04ce2cc4506956c2b2a376cad406c8070c566c1e688e62b2849389279180233648509b4156e2ad655989b702b00a082f5c3f30cd616c64c7c48284b019c40324009059d2aae3ac824d1559⟩,
⟨608,0x3e01d60e003081680b2019,8,0x9a2134c26b134b26ce55acab3136e⟩,
⟨1233,0xd3783e01d608003881680b0019,6,0xad684be195a55c0ab61568⟩,
⟨5537,0xd6483e01d608003881680b0019,12,0x116a30acabe04be18f432b46441570189c4d2c9aa9367⟩,
⟨5544,0x3591a6dce8092c32016006482c0140091044021c10007d03881840b0020,7,0x29f42fc8a6b15ac561cab30bd7⟩,
⟨5570,0x1bab07583241820a003e8184080031,56,0x106212e46e7030a1c4e0b50874895924624cc8aa814d529765234a47148c2b50333c9b700670fcc12c006480121a4c0e181e69180233633882ce95571d6444c8364159b11cc485048284d12b4209805eb820e0934556438c8b630bc625c8ad88cd60f924ed0a1b957f⟩,
⟨5575,0x1b230bc03e01d608003f81c40b0019,14,0x6050c201182230c615957c18f4231825f0cad189c4d2c9aa9367⟩,
⟨5577,0x35919a212585801d60b0050024410007f030816004001f,9,0x6020ab816e42b28bd719c41674aab8eb2⟩,
⟨5570,0xdd583ac1920c10500184080031,53,0x596212020acae489592b2c20e007395c719a248909280ccd2b845174a1b957f2ad655989b707e6263e12c00090d26070c0f348c0119b19c41674aab8eb222641b20acd88e62428241426895a104c02f5c107049a2ab21c645b185e312e456c466b07c9⟩,
⟨5578,0x36459d012588c41d60c905802a414009104001e40c2019,19,0x38c06190dce2b60475c41c12b725965618ac394be291e4da06930ce20b3a555caac8eb2⟩,
⟨5579,0xdebed435e80eb04001e40e807102c0080032014,12,0x17d42fe845e03ec28ba4d2c9aa956e2ad655989b704be⟩,
⟨5580,0x19106082f81600a90530280110040,8,0x21d2256471394d529765238a461132⟩,
⟨5544,0x1ac8ce8092c3200eb06482c014009104402000fc07d03881840b0020,21,0x8e216cc5194a2f0a8314fa50c8a188a6b2b50561c9b4156626dc2d8c4828ce20b3a555caac8eb2⟩,
⟨5581,0x1baa0c883ac1820be0500184080031,50,0x6190e292b6043a441889591b9c5354a5d95cc291c52303f30d26070c0f348c0119b19c41674aab8eb222641b20acd88e624282414268826017ae1268aac8cd62af02d385b1820e0e3256c43e48c422adc55acab3136e189c4c7c2f18972⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨5544,0x7e03ac1920c10500184080031,58,0x41c00e7256e333096595a82b0c561cae6923119a44cc89b40067096000486930ce20b3a3ac8ad095752aa257285a70c422adc55acab3136e189c4c7cabc15c20d90566c1c303cd11cc13441300bd7041c2d8c90a0905230056c48cd95570934556438c85e319ac1f243f30972⟩,
⟨5579,0x6ea76a1b22ce8092c3ec0fe07c03dc1d60b0050024410007903901c40c2019,39,0x6281f395c92b604ec8a1a8c262750516ca2b8cd0118e572c5890b0216564bc097d8c99189c4d54ab5956626dc12c000980c900241674aab95591d6456841300bd716a64c7c5b184be⟩,
⟨5544,0x3ac1920c10500184080031,53,0xbea17f43060ad808310fc8572c91212502b5054d0ae5157b2aea321c9be8b4e2af057089a5935526ce3108ab7156b2acc4db862707e6263e0e181e691802336555c364159b11cc485048284d104c02f5c107049a2ab21c645b185e312e456c466b07c9⟩,
⟨526,0x1d60c10500184080031,36,0x2b4607e8abf8267195832b45068d5216a256a0ab615a104c00838ab7156b2acc4db8158050417ae33583e495b116c625c825800c900241674aab8eb2093455642f18719⟩,
⟨526,0xeb0608184080031,30,0xad084d9249c55b0aca156811cc0f341c30f4b041c00482ce849a2aae24145b195590bc61c64ad8918023364850759136812e433583e48bf6⟩,
⟨1507,0x1a6fcd165d84960f907582c01520a003081680b2010,10,0xac70a0e0934289026c8b482ad855a08998bf6⟩,
⟨1817,0x32ec24b07c83ac1920b00548280132010,4,0x2b6e40588a11133⟩,
⟨2897,0x49610107f03e41d60da06002dc1600a90500264122087,19,0x36989b190801c60417ca5e15bf293035fc7bc94cd1b9c36a46d4119b24284d9c8188d26⟩,
⟨5518,0xd483e41e40da0548280132087,5,0xd7f1ef25264a5f14bd⟩,
⟨5539,0x674049616008083f41f20f407582c01520a6050026412208703081600a0021,25,0x5190a8a2b242bf8b792b7e48746c20f731f7043a49880e271c604d949b4050420622f5c66b0d262266563898f9367⟩,
⟨5544,0x1fa0f907a03ac1b40b0054829c14a0a004d8264122087,16,0x1bf2523477095bf293048747088f731f7043a49b293681a4c44cc6cc8d4b⟩,
⟨5544,0x4041fa0f907a03ac1b40b605802a414e0a004d8264122087,17,0xf9d20d43ec48e215bf2932525470d93101c5256a06cc92141a4c44ccac71367⟩,
⟨5539,0x34df9d0cbb092c2020f907583001600a905002640c2010,52,0x243a2de47b985f91f7043a4ad18e272b5056385a8938f199a56640b10a3602cc285c5070719189c4d2c9aa936726ca4da08188bd719ac55f0ab48b54263e0048a0394372afe55a85dd95702ad855a0693038619c4167475911330bc62d8caac8bf6⟩,
⟨5544,0x6b273a026612583e41d60c905802a4140091,5,0x15c12530450898f8bf6⟩,
⟨1507,0x1a6fce865d849610107c83ac1800b005482800c2010,34,0xad2816204be28d81338a17141c56a041c01470934568c2f18c4e26964d5415805042ab22d8cabe15690024167475914072afe55a85dd95702ad855a01c30bf6⟩,
⟨5539,0xd6489984960f907583681920b00548298122087,13,0x12b71ec64b2c6900d7e29d033a894c11421d644da06930bf6⟩,
⟨5553,0x1a6fd2067432ec24b08083e41d60c005802a40c2010,41,0x15a502c4097c51b0267142e2838ad18dce105820e026c814709343cf42f18c4e2300466c9a5935505601410aac8b63263e55f0ab4801219c4167475914072afe55a85dd95702ad855a01c30bf6⟩,
⟨526,0x758184080031,60,0x212240c891e81792a9e52744098da61b503cf464c882c09342cb842084d1185656b459a0cad2b621b1c1c3159b079a2eeca2e957019c4004846d957c2afe55b02ce8905263e2d8caac95692ad455a04b5896c12de083866b07c90fcc46008cd92141d644d2c9aa936d20622f5c4b90067⟩,
⟨1993,0x69bc4960fc04001c40d406101800a4048011,12,0xd0a2f9811787a70f5809e01f013db28a055fcab50721⟩,
⟨5570,0x19d112583e41e00eb06082c41500a004c82400c2030,37,0xe1b1a5836585070db61ef204bc98e8b62070c1f245de811a249432740089542292e250ca6214c0298252fc3630f2a189c46008cd8eb226ce4da85dd95702ad855a09b58cb3⟩,
⟨5578,0x1ac912584001f20eb06d03601920b80548280132087,22,0x92c8e431baa37587140d2025f243c08eb91fd1f0254e8a740d7f1a1e563890a134b26ce40c46959142⟩,
⟨5579,0x23807d0308074022005,2,0x4a0395⟩,
⟨5581,0xce8892c2000f907583601920c1054828013208703080c0022005,29,0xad0eb41cdc19a007a11ce0e7028d85082b9657286669243228448509b5050420624e9c9e0957f2ad448101f00bbb2ae055b0ab4136b⟩,
⟨5582,0x674449610007c83ac1820a9050026410e06102c80c0022005,41,0x7370f101d945f307ac16cc05a85de8c9d2a8c239c68785240a6214b85b08a3614482838ae68b48189c48509a593550a0840c4ab0145028d455fcab50cb324080f805dd95702ad855a09b58d2b⟩,
⟨5578,0xd64892c2000f907583681920b80548280132087,2,0xae51016⟩,
⟨5583,0x6d4b4df97612583ac1820900308160092030,18,0x8eb8bc01446095451b004f189c4d2c9aa80120b3a3ac81f00386177655c0ab61568⟩,
⟨5581,0x19d1cbb092c2000f907583041520a004c82400c2030,12,0x2b9a405850715cf2b9c55809b58386002433882ce8eb2⟩,
⟨5584,0x24b0e4071033818c07583a01b00c905e028013a099048022010e061,10,0x75f12631da449647208e46178c3ec48c0134b⟩,
⟨5585,0x1a6f07e02000fe07103501a00a0030,7,0x2f9860d87a70f585140abf956a⟩,
⟨5586,0x353a2300a603f01e80e006d03601aa0cc04e02500fa07102e0140022005,8,0x13c40bac7d28a8300d8416c536150b⟩,
⟨5587,0x3bc1c80cf03f81d00e006d03601ac0d5066832417c0b7050027c110087,7,0x35109648d4e251239046f3925a⟩,
⟨5586,0x1a9d11806d835019e0a603f81f80f907403801b40d806482f81700b7054828013e09c04b022010e07d0388184022005,17,0xa7d2ba429b0ae992ea23d23f247dc10f021cc34586e7156c07c053a0a880bf6⟩,
⟨5588,0x39019907403901b00d70688324110087,5,0x12591c82390c6f512f0⟩,
⟨5586,0x1a6f12583f81f80f907583a01b40d806482f81780b805482801320900438184022005,40,0x1a204be48ea12ea2ba834808eb95d21b2840c8ae814a228fe526ca6294a7292c5254a9a14e829b835fc687958e24284d2c9aa936720622f5ca0a157f177655c0ab615681a563334ab50bf6⟩,
⟨5589,0x37ae07d03880b4022005,2,0x56875a⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨5586,0x19d1cbb092c1f20eb06082c41520a004c82400c2030,47,0xcd039b807a11ce0e7028d85082ba44058aea8a0e146c30c8ae895cb199a33448da91b6249c493c66b15cd07c0338800903860b3a313890a0eb226964d549b50504206255809d393c12afe55a85dd95702ad855a09b59204⟩,
⟨5582,0x674449610007c83ac1b40c105482801320870308168060011,23,0x569412f8162146c013c50715ca2b9c0044627134b26aa5580a03957f2ad448101f00bbb2ae055b0ab4136b⟩,
⟨5590,0x19d1cbb892c1d607d03080c0022005,23,0xcd039b85092baa572c03d050420624e9c9e0957f2ad4239c482121407c02eecab8156c2ad04dac1d5136a⟩,
⟨5591,0xd6487e033010007c83681b00c905c02a4140099,6,0x7df8e13204039788a10bf6⟩,
⟨5582,0x19d1cbb892c2000f907583041520a004c8184060011,33,0x1ab04aa289050715d7000057585de8c9d1ef25254aa2953919b8250c48415ce189c3ac89b382b00a0832cc9020b62263a4da81f00bbb2ae055b0ab4136b⟩,
⟨5582,0xce8e5dc4960f907583041520a004c8184060011,37,0xfbf1c20384ca4a8e5e19b8250c5058a0e002228d861915d62ba23334668924e249e3358ae703e0189c3ac89a5935526ce5580ab50bbb2ae055b0ab4136b24084c749b50bf6⟩,
⟨5591,0x3fa0f907583681700a004d8264110087,8,0x203836d8687949a2a82551890a1367⟩,
⟨5592,0xd7b67441d607d0308168092005,7,0x57145120bbb2ae055b0ab4136b⟩,
⟨5593,0x35eda6f0d406641f20e805f02e016e0a904b022010e08003f81b80b202f,16,0x163a47a44918fc90efe439840e0d161b9c55b0ab414712afe55a8a629495⟩,
⟨5593,0x6bdb4dfa42125872035019907c83ac1b40d8064830417c0b1054825811008704001fc0fa07103701b40b2010,16,0x25964a245370d2023ae57641b80a6c0eca2a0c9b4156c2ad048103959142⟩,
⟨5594,0x353a1c8074036019208804381c40c2051,4,0x155434785580ae2⟩,
⟨5570,0xce8892c1f20f007583041620a004c82400c2030,71,0x2aa86d10ab717082b24aec87ae2bb4306c5f3090b1b2815c02bd90540ab45740a51147f19a25258a7414dc236a46d89278d7f1b3e57288a10a0b141c57605de8c9d2bae56386958ce200240e14ae70b5411ce4c745b109042ba4570862712141d644d9caac155a26d440c45eb943728a051a8abf956a177655c0ab6156826d632cc9020bf6⟩,
⟨5586,0xce887f81f80f9075830410007102800c0052024,13,0x82f0c7247985f30cd10f4e57449ed957f2ad41c84627136b⟩,
⟨5593,0x67472900fc07c83ac1b40c9060826c1320910400184060029,22,0x7848d471bd22aa85560ab015c45748aa614fa1b3e4d989598bbb2ae055b0ab4136b19c404680090eb2⟩,
⟨5593,0x19d1ca4092c1f20eb06d03041400990488184060029,32,0xd0a2f9811787ac02d40a3050b8a0e2bb22ef49250c9d2bae40c49ed94502afe55a865992040e422eecab8156c2ad031389b5811a002434946710eb2⟩,
⟨5595,0x67441f80f907583241820a004c821c10007102800c0052024,15,0x36b4417949a0c7255305f315d20f4e4f6cabf956a0e4231389b59016⟩,
⟨5596,0xd4e892c1d60de06c0324140099048821c0c2051,18,0xa4d14fa1b5a2a808eb8d471bd229b85550aac156029d09b3136825662eecab8156c⟩,
⟨5595,0x33a20f907583241820a004c821c0fa06102800c0052024,8,0x2bb62ef46678bbb2ae055b0ab4136b⟩,
⟨5593,0xce8e5204960f907583041400990488184060029,45,0xa6e150c4b2c71f8f071bf43d8c6be91d71b3635206d68e1b29ca5364a7a948f2934550caa09546193a576caee1016141c04bc8278b6125e85764692811a19c40048759136626d04acc81895702ad855a09b58cb3⟩,
⟨5595,0xce8892c1f20eb06082801320910438184060029,32,0x1e12351c6f48aaa15582ac057114fa2bb6367c64e8a0e2bae04bc08d0d2500224d989599031177655c0ab6156826d632cc9020b62263a1674aec936a⟩,
⟨5596,0x35939bacbb892c3300d805c0280132088,9,0xfd620a84ba87d88fb31c36384c98e8bf6⟩,
⟨5570,0x67444960f907803ac1820b105002640c2030,34,0x12a8a24142e283872982952bb82ef464e8f79292a551466e09431210576c98e8b620b3a57643630f532b843138759136726d42eecab8156c2ad04dac6599204⟩,
⟨5597,0x19d112583e41e00eb06082c415009003080c0022005,18,0x3e48bbd24943274aa1011a29801b187950c4e2300466c5dd95702ad855a09b58cb3⟩,
⟨5598,0x19d112583ac13007d030806002200f,24,0x6681cdc23c15d52b964f04abf956a177655c0ab6156826d6239c23d90310a084850009059d093055689b50eb2⟩,
⟨5599,0xd6483f41f20eb06d03241820a9,5,0x124322844a609270bf6⟩,
⟨5597,0xce8892c1f20f007583041620980480184060018,27,0x573c5a08a0e2bbe3334aef15dd00f40ea01f003862ac04e9cabf956a177655c0ab6156826d6125c009059d093055689b50eb2⟩,
⟨5600,0x1a42ce883ac10007d03881a00a0030,13,0x7880e6e2f983b287a70f521eb062714502afe55a89b58ccf⟩,
⟨5601,0x1a42ce8892c1d607d03080c0052005,30,0xac0bff180a01585f5823b0c701bcc41c0a6e15582ac053a15e0177a4d2c9aa93682ac04f6cabf956a0e422eecab8156c2ad031389b5811a⟩,
⟨5602,0x35939ba12588941f20f707a030417e0bc05b8290130018,10,0x7db8f9b25d457208e591e92120481024b8bf6⟩,
⟨5602,0xce883e41d60b10500184080018,71,0x247416e81580ec21cdc02b004c0cd82fac11d81230c701bcc41795e2248854dc86d95432a8c25949c59224249c327466695e125302838097811a0e421b187a995dd0024239c2ce849708f612602450c4e23004850759134b26aa4d949b4155a26d41410818956027b655fcab50bbb2ae055b0ab4136b19664810ae1096c041c019c4b90bf6⟩,
⟨5603,0x69bc4960eb03880c0052019,11,0x93c13304b30e42313875902b00a084f6cabf956a⟩,
⟨5604,0x1a6fcbb092c1d609804801f40c2019,27,0x11c858a81fa0bf417e426c85fd019201341d403e000240e182ce8eb226d42f5c9da14372afe55a85de8bbb2ae055b0ab40bf6⟩,
⟨5605,0x34df9bacbb892c10007d03081600a0020,15,0x16d42848b150af617e82fc850420622f5cab61568286e55fcab50bf6⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨5590,0x19d1cbb892c1f20eb054826012007d0308160060005,49,0x1a01b9c044455414f51bd2538ca7415da1a5c450894c0ce2141c0e14ae295d600263ac89b312b32ab0556881893b42afe55a85aa131d16c42b88555083823ae29b85560ab026d029d0af28632177a4da85dd95702ad855a09b58bf6⟩,
⟨5590,0x33a224b07c83ac13009003e8184060019,22,0x1c2801207c05758af284d90c642d88af20bbd1d645560aad136a0d8c578c5dd95702ad855a09b58bf6⟩,
⟨5604,0x69bf37424b06d818404001c00c805001e008,13,0x1fa067613642840b610a0840c4ab61568276855fcab50bf6⟩,
⟨5604,0x6d4b4df97612583f41f20eb06082a413009003080c0032005,21,0x15cf16822838aef95e400d4079c03d004d07500f801c3136a274e55fcab50bbb2ae055b0ab400c9⟩,
⟨5604,0x33a224b07c83ac1820980480184060019,40,0x2b4a097c0b10a3604d0285c50715df09b24c745b115e400223370aa30c9d199a57586270eb226964d54aac155a26d40ac02821560280e55fcab50cb30d8c578c5dd95702ad855a09b58bf6⟩,
⟨5570,0x67441f20eb05882800c2040,15,0x3d4caf206c62bc65788ae1097200ce08384b60bbb2ae055b0ab4136b⟩,
⟨5602,0x1a6fcbb092c1d609003e8184060029,13,0x11a0f9200481c3059d189c3ac86678bbd177655c0ab61568⟩,
⟨5606,0xce8892c1d609003e8184060029,21,0x38507c00048af015e111ce2410af10bbd24283ac8aac155a26d41c845dd95702ad855a0627136b⟩,
⟨5528,0xd37892c1f20eb06082c014007c,5,0x124e199a5660ab50cb3⟩,
⟨5581,0xce8e5d84960f907583041600a004c82400c2030,46,0x19a073700f4239c1ce051b0a1056e080b0a0e146c5744668924f2baa572c1f00ce2002457341c3059d189c4850759134b26aa4da828210312ac04e9c9e0957f2ad448106678bbd177655c0ab615680d8c5798acc136b⟩,
⟨5581,0x67444960f907583041600a004c82400c2030,28,0x2b3828389278d2b2bb056ec6710012070a2d50ae7131d16c4573436315e61d645560aad136a177655c0ab61568240856609b58bf6⟩,
⟨5582,0xce8892c1f20eb060828013209103e8184060029,28,0x141c285c72995e02bb8239c7bc9495263a241066e09430b3a576caec8721189c4850759136726d448105de8bbb2ae055b0ab4136b⟩,
⟨5523,0x36a5a6fcbb092c1f20eb06082c01520a004c82440c2030,25,0xcd1249e574451b1593142e283867100120e3216746270eb226964d54ab50cb3199e2ef4acc0bbb2ae055b0ab403e5⟩,
⟨5532,0x67444960f907583681820b005482801320880308168020005,14,0xace0a0e249e5760add8bbb2ae055b0ab412042b304dac5aa0bf6⟩,
⟨5523,0x33a224b07c83ac1820b005002640c2030,24,0x2bb83de4a4a8cdc12860044ace131d16c4564c72906c62b9c0f94ae68eb226ce4da8ab0156c2ad04810acc136b⟩,
⟨5532,0x19d112583e41d609804801f40c2030,20,0xf457781d403e000240e182ce84982bac3ac8aad136a274e55fcab50bbb2ae055b0ab4136b⟩,
⟨5563,0xce8892c1d609803e8184060029,18,0xaf0801211ce167423d84982bc64850759155a26d414108188bbb2ae055b0ab4136b⟩,
⟨5581,0x34859d112583ac19c07f03e81840a0030,29,0x92a0efe20e060c873714dc2f983b28a8317f21eb855e0ab715544b2c9b4145028e255fcab515d1177a333c5dd95702ad855a09b58c4e⟩,
⟨5582,0xe806c033c1920b00548280122087,5,0x148c1bc056187b20d26⟩,
⟨5590,0x19d1ca4092c1f20eb06d03241820b005001840a0030,35,0x24ac293852211ce2af055b95cd15545738668924f25304508ac892140a0851c4abf956a19662ef45dd95702ad855a0ace06c62b76564cacc136b002433887590bf6⟩,
⟨5573,0xce8e5204960f907583681820b005001840a0030,23,0x2d50ae2852d16822838aeb136a0a082f5ca1b957f2ad42ef4acc0bbb2ae055b0ab4136b2b2600487590bf6⟩,
⟨5590,0xcdd092c1b603b,5,0x5080a3614502821031⟩,
⟨5521,0x674729024b07c83ac1820b005001840a0030,38,0xa7a8f07291437a46a395861ec8573447395d619a2493cac88a0e2b2e413cae2921426cc4acc9b510312ad42eecab8156c2ad032cc0090d2619c43ac836315bb2b38564cacc136b⟩,
⟨5521,0x33a394812583e41d60c105802800c2030,27,0x53d454f948a1bd2351cac30a0e1554285c5580ae22b2234986710eb226cc4acc5dd95702ad855a0ace06c62b76564cacc136b⟩,
⟨5521,0x33a20f907582800c2040,34,0xae71298228457105070aaa142e2ac0af284d9093018c898e8b620b3a564436315bb2b38564c5de95982b8455689b50972041c25b05dd95702ad855a09b58bf6⟩,
⟨5523,0x33a224b07c83ac1820a104801f40c2030,31,0x1cdc47383340a36150403d15d52b9600482ce905407c03fdc7fd95ba2b384850759136a0a0840c49d393c12afe55a85dd95702ad855a09b58635⟩,
⟨5527,0x8003f41f20eb0648304152099,3,0x490c8a11016⟩,
⟨5563,0xda969bf2ec24b0cd04001fa0f907583041520a104c82400c2030,8,0x1448573c507159716c23fd090a1031⟩,
⟨5570,0x67444960f907803ac1820b104c02400c2030,2,0xaf215dd⟩,
⟨5570,0x33a224b07c83c01d60c105882840c2030,24,0x20a856ec7fb8ffb2b843ca8a6214a02a8c32746669593216a3d208c0119b26d45580ab515702ad855a09b58cb3⟩,
⟨5563,0x67444960f9075830414209e04c82400c2030,43,0x1cdc035834403dc08bc13c011a0e421b1847395bb2bac415003d03e01fe83fdcadd0c4e24284da88189560274e4f6cabf8bbb0c6a4938666956a2940004466e1546193a564c65995702ad855a09b58eb2⟩,
⟨867,0x33a224b07c83ac1820b005082400c2030,46,0xaef86c6141c09e002781e100d61cdc19a007a07c0239c2ca0363092e11ec24d15e42b7600448478cdc29ac5280aa31224249c3274666959324283ac89b5050420624e9cabf956a177655c0ab6156826d632cc9020635⟩,
⟨5523,0xd64e6e8496160060828410007d0308140032010,11,0x16d41b38b150af617e82fc84d90bfa2f5c31a8bf6⟩,
⟨5563,0x34de24b07c83ac1600a9048821c0c2051,24,0x19d453e86e70a9f23ae37a48a10d4714dc28385550aac142e2ac053a0ae21d644d989b412b3177655c0ab61568⟩,
⟨5523,0xd64e6e849616006082840fa0710308140032010,2,0xac98bbd⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨5572,0xce8892c4621f808003e41e80eb06d83241700b0054821c0c203e0100064028005,33,0x4160aea200057680560a10198807301db01bc12e44178dce0d14326467511f622843ac89b51031056014109da13e82afe55a826c8b612ad855a09b58bf6⟩,
⟨867,0x19d107c83ac0c2040,67,0x569412f816204ce28d850715c409b224f45b08968206454dca6b14a02a8655189c59224249c327466695932b7603343630ce20024578c2ce95c820a83d107a30f3b07ca0d8cae106352b2248106598c4e24283ac89a593552ab44da881882b00a0825c8033820e2ac025b0a0394372afe55a85dd95702ad855a09b58bf6⟩,
⟨5521,0xce8892c1d607d03c81840a0030,28,0x165c2cd060e052417cc239c3d395e00f58313890a050420625140a2e957f2ad430ac9a593552ac02ef05dd95702ad855a09b58ccf⟩,
⟨5523,0x69bc4960eb04801e40c2051,18,0x42088382b5a2cd05370b6215580e185580a7407c04da09b50bbc177655c0ab61568⟩,
⟨5563,0x19d10fe06d81fa0eb06082c415209904381e40c205a,26,0x8e811b61b1e20946e70d95105e20e064c8841165c56b459a145d2afe55a8615934b26aa55805de0bbb2ae055b0ab4136b⟩,
⟨5570,0x1a42ce883ac100071034014009a030,12,0xf101cdc5f3075e0f4a31383d607a928a055fcab5136b⟩,
⟨5572,0xd64892c38019a08003f41f00eb06d036019a0c90608280132087,21,0xfd223ac42508219090206441c86cb0dea25d442bc90d121426aa489080595342a8c367c8188bf6⟩,
⟨5563,0x67444960f807583681920c105882a414009904381840a0030,46,0x3b0873717d61e2c60d8cd124a0571053615c211ce1490add94d529365314a4c94951afe55186cf8a0b24284d9c28210310f581ea45de14502afe30ac5dd934b26aa55806669591195a55c0ab615682ad44dac51e8bf6⟩,
⟨5572,0xce8892c1d60db03c81840a0030,35,0x1e1839b8aac0ec229b85f58838183857084208b2e11ce56b459a15d616c248509b4136a28ba1eb03d48bbc28a055fcab50c2b177655c0ab6156826d64d2c9aa9560⟩,
⟨5563,0xce8e5d84960f807583041620a004c82400c2030,26,0xae78a2a141c56ec36300a819c400481c3059d1d644f6cabf956a18562eec9a593552ac05710ac98cad2ae055b0ab4136b⟩,
⟨5573,0xce8e5dc4960eb03c81840a0030,35,0x1e1839b8aac0ec229b85f588381838210459715c22b5a2cd04738b62120848509b4136a28ba1eb03d48bbc28a055fcab50c2b177655c0ab6156826d64d2c9aa9560⟩,
⟨5563,0x33a224b07c03ac1820b105002400c2030,41,0x57515da11e0592033f165c13442fd05f90bfa01e859f03a8002456ec1c3059d2b8a564c759136a0a0840c45eb93a7286e5174abf956a18564d2c9aa9560177832b45dd95702ad855a09b58bf6⟩,
⟨1816,0x33a224b07c03c01d60c105882440c2030,51,0x44606bf12cb2a3853a05370d9f2b84338831008e70b3a404c30288b7091414905b10b61141c1b7c37e95e30e301b743630f53189c4850759136826d414108188bd727b650dcabf956a18564d2c9aa9560177832b45dd95702ad855a09b58bf6⟩,
⟨1816,0x19d112583e01e00eb06082c40c2030,43,0x29b80b78aac17d620e01a98c1c108217e8597007a2b5a2cd000905fd070c167431a95c50f5856ecac987181d644da05eb93a7286e5140a2e957f2ad430ac9a593552ac02ef06568bbb2ae055b0ab4136b⟩,
⟨5563,0xce8892c1d60c1058028013209003c81840b4030,36,0x102c36b44178c99141628384208b2e2b9e56b459a145d1778571067106c6015000482ce8eb218562eecab8156c2ad04d2c9aa9560070c5714ac993db2afe55a89b58bf6⟩,
⟨5563,0x67441d60a004c82400c2040,66,0x41c0a6e11222ab049607a619a224f4928095912b45354a4c8d7f1a1e57085a408e70a5a1490298852f2b7634ac90a136726d014108188bd7286e51c45de071800ce57109120ccd2b22338889906c6015000482ce8eb218562eec9a593552ac00e18ae2959312e4083865683632ae055b0ab413db2afe55a89b5896c⟩,
⟨5581,0x69bc4960f807582600d006102800c0022005,29,0x57515da11e0592033f09a217e82fc807a165c14b41d40b3e26d414108188bd7274e50dca2e957f2ad42ef06568bbb2ae055b0ab40bf6⟩,
⟨5523,0x19d107582400c2040,59,0x5718991082f16f221042fc8b2e2a8a2d50ad68b34293e52742fe8ff40c6a56ec69595cd0d8c02a06710012070c167466695c52b885644ac992141d644d949b4103117ae4f6ca1b945d2afe55a8615934b26aa55805de0cad177655c0ab6156826d61c601b1896c041c019c4b90bf6⟩,
⟨5563,0xce883ac14009904381840b4040,35,0x56f44178c990c06210459706c62b5a2cd038a8c4e20622f5ca2e957f2ad430ac9a593552ac02ef06568bbb2ae055b0ab4136b0e300d8c4b6020e00ce25c86929593⟩,
⟨5521,0x67441d60a004c81840a0040,54,0xa4694981c0a386c6a28d940b2815705318f6314d82838ae10a2a1690239c29685240a3c15e8add8d2519c4167466695c52b224850759136a0a0840c45eb94372afe55a8615934b26aa55805de0cad177655c0ab6156826d61c601b1896c041c019c4b91593⟩,
⟨1539,0x33a20eb05002640c2040,34,0x2ce8ce216c4180c59a15bc116e1b1842086df107029b85560ab014e85644759136826d455805de0cad177655c0ab6156826d61c601b1896c041c019c4b91593⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨1539,0x19d107582800c2040,61,0x7a6155849405370ccd2b84576050b8a0e2b86571869315aa19c40048473859d16a81b18417883808f6125c24c048a0dfa210425f0b2e116e2cf830192141d644da0aad136a0a0840c4a2e957f2ad430ac9a593552ac02ef06568bbb2ae055b0ab4136b0e300d8c4b6020e00ce25c8ac98bf6⟩,
⟨867,0xce883ac0c2040,19,0x12f845b95c8167c3d107a30f3b0c06564c6568363177655c0ab6156812d84dac9b50972⟩,
⟨1539,0x1a6fce8092c1f20f007583041620a004c82400c2059,29,0x10690ab81f20ae58c9d2a8c36745070a24169048508188b63263e0048671059d1d6455c0ab61568278255fcab503862aae55642770cb3⟩,
⟨1539,0x1a6fce8092c1f20f007583041620a004c82400c2030,32,0x20d215703e415cb193a55186ce8a0b141c573c301921420624c7c0090ce20b3a3ac8abe15692ae055b0ab413c12afe55a81c315572ab213b86598bf6⟩,
⟨1539,0x1a6f07c83ac1820a004c82400c2040,52,0xd2e56e03bb8a0e24620cd0512095a12b201e8ad00e7820d205e41ce055c0a8a5754ae595e2177a566030191802336019c1070b63263e239c482897224280048671059d1d644e9c9e094372afe55a81f003862aae55641b18bbb2ae055b0ab4100c⟩,
⟨1816,0x334424b0d883e41e40da0500264110087,6,0x2488db6292e5304a5f84ee⟩,
⟨5521,0xd37e7404960eb0480184060029,22,0x41c06f3008a093c13c0721189c4da0009059d1d644e9c9ed957f2ad42eecab8156c2ad00e18aab9559⟩,
⟨1539,0xd3783e41d60a004c82400c2040,41,0xd1021e04e346e415b822845728ac706c71e5a1c606960a0b141c1e8c46d8603201846008cd921426ce40c4033931f120a33882ce95572ab23ac8ab61568274e55fcab5159106c608384b90bf6⟩,
⟨5523,0x34de24b07581e40c205a01d00c0022005,43,0x14141ce0395277017e81528ab90f0c4b2c5560a6e0ec205bc41c0beb1082307045a8b2e0f521eb059a0bbc185631389a5935526d00ac02820bd72af855a4a1b945028ba55fcab503e0177655c0ab61568⟩,
⟨5560,0x1a6fce8092c1f40980480184060005,14,0x228838009a051c24d156c2ad04e9cabf956a070c555caac8bf6⟩,
⟨5563,0x6a744cc24b07d034419204c,4,0x25964a245370a6c⟩,
⟨5564,0x348017007582000e2068028013406000f,8,0xe901dd83af03470f521eb08c0119b⟩,
⟨5572,0x3901c407403901b00d70688324110087,5,0x125924c439046f512f0⟩,
⟨5573,0x35939d012586c41f20eb06c0324152099,32,0x23a84e347be91fd25f24ba8ae20d2023ae344ca9b94e529b252eca4b952f29885304a5f934b26aa4d9c98f900c1a5633882ce95572ab23ac88a10bf6⟩,
⟨5581,0x1ac907403681b00c905c02dc1600a904c823810e006,13,0xfb325d438486f51499033252f4a5c90031b2a37386958bf6⟩,
⟨5583,0x69004cc24b0b803ac100071034014006000f,7,0xd549658aac14dc56f03d61368⟩,
⟨5593,0x35939d012588c01fc0f907a03ac1d00d806482e016c088,17,0x15c423a834807be953429d053709a5935526ce4c7c671059d2aae556475911d7⟩,
⟨5595,0x4620e806c03241700b00548264114087,7,0x38487dc0d991ae633a8a4d0d2b⟩,
⟨1539,0x1a6f07582400c2040,63,0x4e348fe95d91efa4be497515c41a4054e8a7414dc2bb6475cae68f2d2b8a45086958a0b141c1b1c3d1835611b601e880006352018180cadc0cad2b2656441f003862300466c90a134b26ce4da0033820e16c64c7c482897219c4004c009059d2aae55641b18eb2274e55fcab50bbb2ae055b0ab40bf6⟩,
⟨5521,0x34dfa42ce8099c4600f907583a01b40c906082c413209103e81840a0030,48,0xefe21481b80be60eca2fe43d7072615782df0a5391b60f4c3344a4a900a1b2a47986d811d7107031389a5935526ce55f0ab4945028e255fcab503e51e7a2ef45dd95702ad855305550d7e202c33882ce95572ab23ac8a741568⟩,
⟨5521,0x34df9d012583e41d60e8064830416209904881840a0030,29,0xf63256e3480ac892cb1afc4da04738905193a32ccab8156c2ad0575c8060d2529d0367480b1031263e485079e8ce20b3a555caac8eb2⟩,
⟨5521,0x1a6fce8092c1f20eb064830416209904881840a0030,42,0x5370aac23ae2ae88f30be619a22a0c3d395d10f521eb06191591189c4da0a28157f2ad449285de8c9d1966575c8060d25177655c0ab615682a98367480b1031263e485079e8ce20b3a555caac8eb2⟩,
⟨5523,0xd4e87381d60c9048821c0c2051,11,0x2a7c6f48d4715542ac0571136625662eecab8156c⟩,
⟨5519,0xd3783e41d60c906082640c2040,44,0xf5c2af05418cd1155429b092795862b0e563cac8959329f412346ce901624280838a28157f2ad40f942770bbd193a32ccaeb900c263e3cf4692860319c41674aab955906c63ac88188972177655c0ab61568⟩,
⟨5519,0x69bc1f20eb06082640c2040,39,0x588acc8a24146c285c507158f193a31389a5935516a82d8c009157c2ad2501cabf956a177655c0ab615681966575c806131f1e7a34943018ce20b3a555caac83631d6440c44b90bf6⟩,
⟨5521,0xd64899c2020f907803ac1c00da06483001520a004d8264122087,34,0x6a20d45206441a096492ea247c22a48f4938d1a2043a48780d1623ae20e0aeb900c1a4a5440aa8958e1afc4508a7414a7293652546bf8d9d24284d9c80b0bf6⟩,
⟨5521,0x359224b07c83c01d60e006d03241800a90500264122087,16,0x1ec64adc6901591259635f88a115ca26d0349480614e81b3a40588189214⟩,
⟨5560,0x1a6fd20092c1d607101b80c0052005,29,0x91d02b00b743b087480eec19b002b004c17d6048c12786380de646008cd934b26aa55f0ab495702ad855a09ed957f2ad41c84627011a⟩,
⟨5560,0x34dfa4012586c01f20f007583801b40c9060028013209104381c4060005,14,0xa4b8db02b8620b041c15b80d8e444cac89180233655b0ab40d25⟩,
⟨5578,0x1babd4e87f03340f90758368136091047821c0f807203881a00a0030,17,0x7a6271e33586390aaa2064351c6a2921426ce4d949b415772ae055b06598ccd⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨5597,0x22906302dc152099047022010e006,3,0x6706ca8dce⟩,
⟨5598,0xd37899849610107e83e41d6071034014008e030,11,0x2ab053707a60f424e3c66b0c4e26d05140abf956a⟩,
⟨5598,0xd37892c1f20f407583681b00b1054828013209104381f00e2068028011c060006,33,0xcfb2064441463910202bbc475caee95ca29365260a4a8d7f2a74343c90a136726ca4da064215772ae055b0ab40cb32bae4030692903113f43334ab50bf6⟩,
⟨5601,0x1ac907c83681b2099,4,0x25d4406880e0bf6⟩,
⟨303,0x34de0f907582640c2040,55,0x56c4ad395de2bc23334acc86c702c40598512012f146c285c50715b811b6563c38c0cb3189c48509a5935526ce2f5c033820e120a2d505b1931f12e4004c0090c842af855a4a03957f2ad42eecab8156c2ad00f9479e8d250c0633882ce95572ab20d8c7590bf6⟩,
⟨5519,0x4cc24b07d01c40c2051,4,0x155829b85580a74⟩,
⟨303,0x1a6f07582640c2040,52,0xa22157056485fa14c62ae47b412cb155829b853607a702de2fac60e07ac2b1e20e04208b2e2b5a2cd05de0c2b195a04bc9a5935526d014105eb820e16c625c8009059d2aae55641b18eb22af855a4a1b945028ba55fcab50bbb2ae055b0ab40603⟩,
⟨5553,0x36479d0075830417e0b703e01e00c205f,4,0xb2c16e48480c9b⟩,
⟨5560,0x34840eb05b02a006c028,7,0x1a5c3a588340ed846008cd86cc⟩,
⟨3008,0x34de0f907582a00c2040,46,0x2fd15b1178056e04b2924e1e96481046d86c726ca2f5c4738905242850dcabf956a0c0612c0af1820e09b212685b18ccf2b1e20e00a38cb32716565009780120b3a555caac83631d642eecab8156c2ad025c89b40bf6⟩,
⟨5598,0x34de08003881a80b005002480c003200a,2,0x12a8267⟩,
⟨5602,0x8003f41f20eb07403701b00b8,7,0x47f4a9b954326444d949b4138b⟩,
⟨5604,0xd37e7404960fd07c83ac1520800308140060019,37,0xdb15da151459185b919a24e3caf1114225302838aef0b790bf217e862702b00a082f5c98f80120b3a555caac8eb2286e55fcab50bbb2ae012c026c8b632ad855a08998bf6⟩,
⟨3185,0xd6484001fe0f907a03ac1c00da06482dc15209b048821c0f8072,22,0x8420d7e2652424863894e62a8e5430a9b95382a6a47d88a1129826cc4da0abb9570196644cc8f88bf6⟩,
⟨5605,0x34de0eb03881680b00500248064014005,16,0x2b4a097c0b10267146c31389a593552af855a4ab8156c2ad0501cabf956a⟩,
⟨1539,0x1a6f07c83ac0c2040,48,0x1058236c63895df19a22ef866b15e417804e2c8c0119b242840c45eb820e263e2414671156a1908180c6679594141c5794ac78838028e4da026c849a025e2eecab8156c2ad000482ce95572ab23ac85b18363056014104b90bf6⟩,
⟨303,0xd3783ac0c2040,16,0x17781344656860309b212680978bbb2ae055b0ab4155916c60d8c4b90bf6⟩,
⟨1539,0x674049612808803e812006803080c0052005,9,0x8380de601140518278070c555caac811a⟩,
⟨3008,0x6dfb647a4007e03ac10007d03881a00a0030,15,0x1dd83c4074817c61d943d387a90f5831388c0119b26965140abf9578⟩,
⟨3185,0xd64e9033a024b07c83ac1820990388184060029,42,0xac0c0517fe01585f5823b0c701bcc41c158f17802ef464e924a2bae3494301872627b64e9cabe157f18f455e0644157026964d549b3936820624c7c6710cb32408400008d00120b3a555caac8eb2⟩,
⟨5599,0x1b23d2067404960f907583041320900388184060029,37,0x7760e9019b0aea80a4193a1bccaa308381b3a40580228a0d04f01e8c1c31180233648509b4136e20624c7c0090ce20b3a555caac8eb219664000ab60c71274e4f6cabf9578⟩,
⟨5606,0x348017007582000fe07d03881a00a0030,8,0xe901dd83b2878b0f521eb08c0119b⟩,
⟨5607,0x6c8f591a40ce803e41d60da064830416e0a004d82641220710308140060029,38,0x5bd0c7e18fa2adc55e0c7a155255f06a987261864579866891e62a98367480b121426964d549b3956626dc5140a38957f2af02ef464e95d71a4a33882ce95572ab23ac89020cb3⟩,
⟨5608,0x3647ac8d2067404ce0f907583681820a004d82641220710308140060029,19,0x8ec3838054141a579c37991d710704db808d00120b3a555caac8eb22ad84f6cabf9578⟩,
⟨5609,0x348017009403ac16c08003e81c40d005001c00c0052005,6,0x3a406740eca048c3d49180⟩,
⟨5607,0x3647a6ece8092c1f20eb06483041320710308140060029,46,0x5b38a7d150631f85370c7a259655f06a98726186457a437988312bce40589a5935526ce4da000913db28a055fcabc124a177a3274aeb8d2519c41674aab95591d64481065995e82bbe31c480008e62428241498f9031⟩,
⟨5607,0x1b23d3767404960f907583041320710308140060029,40,0xe901dd83b286780f521eb0117870700a82834af3918023364db808d00122ad831c49ed94502afe55e05de8c9d2bae3494aef88e62428241498f8ce20b3a555caac8eb2240840008188cb3⟩,
⟨5599,0xd91e9bb3a024b07c83ac1820990388184060029,31,0x53e87848d9d202c37a46a38a0d15522ab050b8ab015c4579caef9366256655989b71031263e33882ce95572ab23ac8800156c18e2239890a0905⟩,
⟨5607,0x6ea748012907f03ac10007d03881a00a0030,5,0x15e6289833409eb93db⟩,
⟨5608,0x69033a024b07f03ac12008003e81c80e20680308140060029,15,0x33403d693a70c06579c9b400120b3a555caac8eb218f655acab3136e⟩,
⟨5610,0x1b5007581c40d2029,9,0xbea0e361c7c9a593552adc55acab3136e⟩,
⟨5608,0xf9075832415009904801840a0040,51,0x180c9ed93a7199857a0af5157b26fa0eac9278cd60dbc3ca892507182a8c34b06ce901626ce4da08188067263e0048671059d2aae556475908e6120a400063d8c862bbe1b0890a119b23001518659896f26da04bc1b1820e12e455acab3136e⟩,
⟨5611,0x12603780d804e006,3,0x64433c0685⟩,
⟨5608,0x7c83ac15009904801840a0040,51,0x32705df0bbd0f5857ac41586f3045e08eca2713d7279e4e949d193a1274e1c1c3d18a0d2bd009e01c30013023400482ce95572ab23ac8ab60c7111cc241463d8c862bbe1b0890a119b23001518659896f26da04bc1b1820e12e455acab3136e⟩,
⟨5609,0x6eaf4801fe07c83ac18208003e81c40d005001c00c0052005,7,0x479866895e92bcc51409ed957f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨5612,0xda804a01d608003e81c40d005001b80c0052005,17,0x144c0c861ea46028bff17d4015831c823b26964d54ab7156b2acc4db808d06f3⟩,
⟨5613,0xd2007f81f20eb06082000fa071034014007403701800a4014005,23,0x1e201518bea0eca2ffc3d487ac28984f5c9eb15ec2af64df4af486f3189c4d2c9aa93672adc55acab3136e⟩,
⟨5614,0x3757a4007f03ac10007d03881a00a0030,4,0x2bcc5140668957f⟩,
⟨5615,0x36a1a400b803ac10007d03881a00a0030,16,0xeec1e203a40bea0eca2ffc3d487ac2300466c9a593552adc55acab3136e⟩,
⟨5616,0x36a020910284a01d607d03881a007403801800a4014005,19,0x19086028bff17d419b415102de00ac0130091823b189c4d2c9aa956e2ad655989b7011a⟩,
⟨2926,0x6b235379a2060826412c09104401f40c205d,4,0xab841a42bd8b6e⟩,
⟨5607,0x1a6ece8092c1f20eb064830413209104001f40e20680308140060029,69,0x109825d240c870f0f071c0837a46a392cb1ec629b85358a83121c2db846b08cc2be05194a25944a2bde55ec9be95ee2936579ca4a91e61b60365441588382bda5530a7d048d1b3a40588c0119b26ce4d989b412b320620ac0282131f00244810277100018e2239890a090518f63218aef956b2acc4db86928ce20b3a555caac8eb2⟩,
⟨5613,0x1bd704001c80e206a03401900a00300148090010006,10,0x5ee93d00d0a57ac37987ac045e08eca2813db⟩,
⟨5607,0xd3767404960f9075830413209104001f40e20680308140060029,46,0x16f0075054409683368683045e500c9eb944c289651285f515ef2af64df4abf95ed027e015050695e7189c4d2c9aa93672adc0ac02820013023400482ce95572ab23ac8ab60c7111cc48504828c862bbe55acab3136e⟩,
⟨5617,0x6d4348012807581c40da06801b80c0052005,17,0x7480eec1d843360bea024618e4379918023364d2c9aa956e2ad655989b7011a⟩,
⟨5618,0x6d404cc24b0b803ac10007f03881a00a0030,14,0x53707a515582fa855e0c1b26964d549b4156e2ad655989b707ac⟩,
⟨5607,0x1f20eb04c82441000680308140080029,54,0x686949a100855308f891e223cc493c66215f2105620e0af887a92af651409ed937d19983334af3918023364d9c00908e62428241463d8c862bbe1518659820e2ad655989b7124a2bae349498f8ce20b3a555caac8eb2240840001b1903112e425bc097936d⟩,
⟨939,0x1f20eb05b82a01320910348184080037,58,0x6eb0e0e1f924be48e90d101140435ca6291b5236c0eaca4b1495201436c06ca934b240834946190d9d202c2834383956c18e223984829031263e4000671059d2aae55647590c792af657a89b38c862bbe1b0890a119b23001518659896f26da04bc1b1820e12e455acab3136e⟩,
⟨5619,0x4fc26612585f02f417007d02000fa071030814009e030,8,0x15082af05b307ae14fa2a0c95b8a6e⟩,
⟨939,0x7c83ac15009904001840a0040,60,0x756475c41c15f315524b2c6668d5318f25180a251464202c55ec5ef0bdc141a57a838d871f0e0e30c8af38c4e26ce4da0ab60c7111cc241464315df0d8448508cd91800a8c32cc107156b2acc4db892515d71a4a57a098f8ce20b3a555caac8eb2240840001b1903112e425bc097936d⟩,
⟨5607,0x1bd7da869001d607101b80c0052005,25,0x2dd0e9024743bb01580cd801580260bea024608ecaf886390de646008cd934b26aa55b8ab5956626dc04689ed95ea⟩,
⟨939,0x3e41d60a804c81840a0040,53,0xd0d29342010aa611f123c4479841595e72af64df46620ccc199a2ef85de8cd607564928aeb8d252bd04d9c818931f002433882ce95572ab23ac847309052408400063d8c862bbe1b0890a119b23001518659896f26da04bc1b1820e12e455acab3136e⟩,
⟨939,0x1f20eb05402640c2040,43,0x53e87848d9d202c37a46a38a0d15522ab01c30a1715600f8057103ab2ad831c4361118023364d98959956626dc40c4107131f19c41674aab95591d64239890a09050a8c32cc800096f025e4db44b90363⟩,
⟨3185,0x37560f9075826410007d03401840a0040,39,0x3eec4b20e7429ac55308f111e623ae29b855607860eec1d2054187650f521eb092794502bdc55fc8c0119b1d644da010708e6242824149020546196640004b7812f26da25c81b183ab⟩,
⟨5599,0x6a734819d012584702200f9075830415209904801f40c2030,31,0x51fcae814961cea53a0a6e048f1f6241a48a10d9d202c157050695cb0f460e1890a136e20624c7c009120409dc40006958ce20b3a555caac8eb2⟩,
⟨5608,0xbf03e41d60b704c824410007f0338184080037,38,0x2dc88520a8a24f42bf89592b7e534c8748d7f1ef236a06dc8da9206248102a30cb32b1c400098f8ce20b3a555caac8eb226ce1afc39583ab12de4db4473012f242824141b18972⟩,
⟨5561,0x24b0cc83f81d60da06082d81600a90500264122087,3,0x56e4adf9031⟩,
⟨5619,0x6c8b58f9a212586601f20da0500264110087,4,0x25d236d424884ee⟩,
⟨3185,0xf9075826410007d03401840a0040,62,0x9b188161c6057a06e715b92be62fa8668013f249e2834acf07190d7e0f94aef93a5277851aca27144b28945140af7956c2af655c0aba937d2af031c49a593552adc55acab3136e041c00484731214120a1518659872b1a5656381d5900012de04bc9b6931f12e433882ce95572ab20d8c7591367⟩,
⟨5608,0x1a400ff03f01f20eb06c03241820b7054828013208703e01c40de06d,21,0x7610d242fa83c58c1b198856d48f3134b26aa1cacaba956e2af64df4666956b2acc4db89b39142⟩,
⟨5608,0xd2067404960f9075830415209904802000f807103401840a0030,44,0xa8a0e701ca807a2b9e475caf40a0d0f460e18009156c2ae04e9caa394951ef25268af98c9d19664d9c3d607a928a03330aba8ccd2adc55acab3136e2494575c695931f19c41674aab95591d6448108001031⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨3185,0x7c83ac13208003401840a0040,54,0x3a407610eec2fa83c58c1b1988493cacf06bf2bd01ea43d61450199855ecaba937d199a31c48c0119b26964d549b3956e2ad655989b7020e11cc4850482854619661cac92515d71a560eac98f8ce20b3a555caac8eb2240840001b1903112e425bc097936d⟩,
⟨5608,0x6f5f4819d012583ac0fa0710308140060011,17,0x7a06680e703bb05450e90572caea93c1274e46008cd80120b3a555caac8eb2⟩,
⟨1992,0x6bd33a024b11807203881b60ce06301f20f007583a01920c105b82a413209004001f40c2050,37,0x5f60af60e54a190b1c0ab84ef08f495d00f903f2487311b5236c345880515b51b2a3738ab5956626dc2f5c90204ee1a5656388000ce20b3a3ac81c315572ab23de49b3931f⟩,
⟨5620,0x6b204cc24b0e403ac1d00d8064822010e04c,8,0x1c8837a49658a6e14d64da0ab3136e⟩,
⟨5621,0x6b204cc24b0e403ac1d00d8064822010e04e,8,0x1c8837a495b8aa915584da0ab3136e⟩,
⟨5622,0x36a1a4007582000fa07103781b00d205c02780c0018005,18,0xa34890b05b81d683a407760f0c04805f50c172300466c9a593552adc55acab3136e⟩,
⟨1992,0x1a40ce8092c1f20f0075830415209904802000fa07103481840a0030,51,0x577c9d293bc289c512c3d715f62bea29f4541806c2be8475c3e40a0d1ef25398a6c14a228fe531451b949a29305258a4a956c2af657cc5a9957026fa55e0abf95e8070c4d9cab5956626dc2d8c98f8012200034ac671059d2aae55647590c32⟩,
⟨5599,0x3e41d60e804c82440c2040,31,0x3844adc8dce1b323ee09278e301b90567835f88e624282414902072b1a5656381d5900012de04bc9b6931f12e433882ce95572ab20d8c7591367⟩,
⟨5622,0x67404960f907583a01920c105b82a413209004001f00c2050,65,0x57314d617f8ae9839525d240c82ae11e92ba03f245be90e6236a46d86620d16201456d48f30d951b9c48505eb958e070c55c0a1b8ccc2aea3334ab7124a294e5314a4d950c2a8e5254a3f94a229b05258a7314981ef25268af98c9d1966575c90210311a564000671059d2aae3ac8aac956b2acc4db89b3931f⟩,
⟨5623,0x1a4007f03f01d608003e01c40c2050027813406e030,19,0x1dd83a4077f0ebc21383d70ab7157833108c0119b28a03330aba8ccd2adc55acab3136e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<88 then (if page<44 then (if page<22 then (if page<11 then (if page<5 then (if page<2 then (if page<1 then 0x7a00f001d803a007200e001b8036006a00d025b0033006400c4018002f005c00b4016002b005400a40140027004c00940120023004400847c20020003e007800e801c0036006800c8018002e005800a0013182400480088010001e0038006800c001600280048008000e001800280040004000c0008000 else 0xf801ec03d007900f001dc03b007500e801cc039007100e001bc037006d00d801ac035006900d001980328064002a018c031006100c0017c02f005d2be0017002d95e500b4016402c005700ac015402a005300a40144028004f009c0134026004b009401240240047008c011402180420082010001f803e) else (if page<3 then 0x17602e805c80b8016c02d405a00b3016402c405800af015c575405680ac015602a8054958a0150029c05300a50148028c05100a10140027c04f009d0138026c04d15cb0132026004b8096012a0250049809201220240047808e011a0230045808a011202200438086010a02100418082010201fc03f007d else (if page<4 then 0x1f803ec07d00f901f003dc07b00f501e803cc07900f101e003bc07700ed01d803ac07500e901d0039c07300e501c8038c07100e101c0037806e80db01b4036406c00d701ac035406e00d401a6034806880d0019e033806680cc0196032806480c8018e031806280c40186030806080c0017e02f805e80bc else 0x27004dc09b0135026804cc09901310c0604c0ac4812e025a04b0512812a2bd2579caf895ec025204a00938126024a049009181220242048008f811e023a047008d811a0232046008b8116022a0450089811202220440087810e021a042c0850108020e04180828104020604080808d52020003fc07f00fd))) else (if page<8 then (if page<6 then 0x2e656540b8817002de05b80b6816c02d405a40b415d802ce05980b2958b02c8058cacc816202c205800af815e02ba05700ad815a02b256940ac015702ac05540aa015302a405440a8014f029c05340a6014b029405240a40147028c05140a20143028405040a00f88027e04f809e813c02763e4409d0139 else (if page<7 then 0x35e06b80d681ac035606a80d481a8034e06980d281a4034606880d095cd0340067caee819e033a06700cd819a033206600cb8196032a06500c995eb032406440c8018f031c06340c6018b031406240c40187030c06140c20183030406040c0017f2bda05f80be817c02f605e80bc817702d605d40ba1594 else 0x3de07b80f681ec03d607a80f481e803ce07980f281e403c607880f081e003be07780ee81dc03b607680ec81d803ae07580ea81d403a607480e881d0039e07380e681cc039607280e481c8038e07180e281c4038607080e081c0037e06f80de81bc037606e80dc81b8036e06d80da81b4036606c80d881b0)) else (if page<9 then 0x46008bc117022d045808ac11502290450089c11302250448088c11102210440087c10f021d0438086c10d02190430085c10b02150428084c10902110420083c106820c041608281048208040e0818102820404060808100820003fe07f80fe81fc03f607e80fc81f803ee07d80fa81f403e607c80f881f0 else (if page<10 then 0x4dc09b4136026b04d409a4134026704cc0994132026304c45608130825f04bc097412e025b04b4096412c0f851f20095c12b025504a8094c129025104a0093c127024d0498092c12502490490091c12302450488090c1210241048008fc11f023d047808ec11d0239047008dc11b0235046808cc1190231 else 0x55a0ab015582aa05520aa015382a6054a0a9015182a205420a8014f829e2bbc0a7414e029b05340a6414c0297052c0a5414a029305240a44148028f051c0a34146028b05140a241440287050c0a14142028305040a04140027f04fc09f413e027b04f409e413c027704ec09d413a027304e409c4138026f)))) else (if page<16 then (if page<13 then (if page<12 then 0x5da0bb017582ea05d00b9c17302e505c80b8c17102e105c00b7c16f02dd05b80b6c16d02d905b00b5c16b0f8605aa0b5016982d205a00b4416782ce059a0b3016582ca05920b2016382c6058a0b1016182c205820b0015f82be057a0ae415e02bb05740ae015b82b6056a0ad015982b205620ac015782ae else 0x65a0cb0195832a06520ca01938326064a0c90191832206420c8018f831e063a0c7018d831a06320c6018b8316062a0c50189831206220c40187830e061a0c30185830a06120c201838306060a0c10181830206020c0017f82fe05fa0bf017d82fa05f20be017b82f605ea0bd017982f205e20bc017782ee) else (if page<14 then 0x6d80dac1b5036906d00d9c1b3036506c80d881b0836006be0d781ae835c06b60d681ac835806ae0d581aa835406a60d481a88350069e0d381a6834c06960d281a483482b9e56f01a38346068a0d101a1834206820d0019f833e067a0cf019d833a06720ce019b8336066a0cd0199833206620cc0197832e else (if page<15 then 0x7460e8817483a107400e7c1cf039d07380e6c1cd039907300e5c1cb039507284dbc1c9839207220e401c7838e071a0e301c5838a07123e341c403872b741c64adb8386070a0e101c1838207020e001bf85e306fc0df41be037b2b1856741bd037906f00ddc1bb037506e80dcc1b9037106e00dbc1b7036d else 0x7c00f7c1ef03dd07b80f6c1ed03d907b00f5c1eb03d507a80f4c1e903d107a00f3c1e71592079a0f301e583ca07920f201e383c6078a0f101e195e807840f041e003bf077c0ef41de03bb07740ee41dc0f93076e0ed81da83b407660ec81d883b0075e0eb81d683ac0f920ea81d483a8074e0e981d283a4))) else (if page<19 then (if page<17 then 0x840107c20f041d0838106c20d04190830105c20b04150828104c20904110820103c207040d0818102c20504090810101c20304050808100c201040108000ffc1ff03fd07f80fec1fd03f907f00fdc1fb03f507e80fcc1f903f107e00fbc1f703ed07d80fac1f503e907d00f9c1f303e507c80f8c1f103e1 else (if page<18 then 0x8be117822e845c08b6116822c845808ae115822a845408a611482288450089e1138226844c089611282248448088e11182228444088611082208440087e10f821e843c087610e821c8438086e10d821a8434086610c87c70431086010bc217042d085810ac21504290850109c21304250848108c2110421 else 0x93c127424e049b0934126424c0497092c572024a8494092612482488490091e1238246848b091412242440487090c1214242048309041204240047f08fc11f423e047b08f411e423c047708ec11d423a047308e411c4238046f08dc11b4236046b08d411a4234046708cc1194232046308c4118423005e2)) else (if page<20 then 0x2b42134426b84d609aa135026984d209a0133c26704cd0998132c26504c90990131c26304c50988130c26104c1098012fc25f04bd2b6012f025d84ba1f1812e425c04b70c62579025a84b40966578c26d04b2096212c025784ae095a12b025584aa095212a02538109094c129425204a309441284250049f else (if page<21 then 0xa2a145028985120a221440287850e0a1a1430285850a0a12142028385060a0a141028185020a02140027f84fe09fa13f027d84fa09f213e027b84f609ea13d027984f209e213c027784ee09da13b027584ea09d213a027384e609ca139027104e11f16138026f84de09ba137026d84d904c0567c26c15c7 else 0xaaa15502a985520aa215402a7854e0a9a15302a5854a0a9215202a385450a88150c2a105410a8014fc29f053d0a7814ec29d05390a7014dc29b05350a6814cc29905310a6014bc297052d0a5814ac29505290a50149c29305250a48148c29105210a4056cc28f851e0a3a147028d851a0a32146028b8516))))) else (if page<33 then (if page<27 then (if page<24 then (if page<23 then 0xb2c16542ca05930b2416442c8058f0b1c16342c6058b0b1416242c405870b0c16142c205830b0416042c0057f0afc15f42be057b0af415e42bc05770aec15d42ba05730ae415c42b8056f0adc15b42b6056a0ad215a02b385660aca15902b185620ac215802af855e0aba15702ad855a0ab215602ab8556 else 0xba617482e885d00b9e17382e685cc0b9617282e485c80b8e17182e285c41fec170c2e105c10b8016fc2df05bd0b7816ec7c785ba0b7216e02db85b60b6a16d02d985b20b6216c02d785ae0b5a16b02d590060b5416a42d405a70b4c16942d205a30b4416842d0059f0b3c16702cd859a0b3257242cc0597) else (if page<25 then 0xc28184c30906110c20183c307060d0c18182c30506090c10181c30306050c08180830086000bfe17f82fe85fc0bf656802fd05f90bf017dc2fb05f50be83e242f9959a152e2be42f805ef0bda17b02f585ea0bd217a02f385e60bca17902f085e00bbe17782ee85dc0bb617682ec85d80bae17582ea85d4 else (if page<26 then 0xcaa195032986520ca21940327864e0c9a1930325864a0c92192032386460c8a191032186420c82190031f863e0c7a18f031d95d20c7418e431c06370c6c18d431a06330c6418c0317862e0c5a18b0315862a0c5218a031386260c4a189031186220c42188030f861e0c3a187030d861a0c32185c30b0615 else 0xd2a1a5034986920d221a40347868e0d1a1a30345868a0d121a2034386860d0a1a1034186820d021a0033f867e0cfa19f033d867a0cf219e033b86760cea19d033986720ce219c0337866e0cda19b0335866a0cd219a033386660cca199033186620cc2198032f865e0cba197032d865a0cb2196032b8656))) else (if page<30 then (if page<28 then 0xda81b4c36906d10da01b3c36706cd0d981b2c36506c90d901b1c36306c50d881b0c36106c10d801afc35f06bd0d781aec35d06b90d701adc35b06b50d681acc35906b10d601abc35706ad0d581aac35506a90d501a9c35306a50d481a8c35106a10d4056e034f869e0d3a1a7034d869a0d321a6034b8696 else (if page<29 then 0xe261c4838887102b641c3c387070d0e181c2c38507090e101c1c38307050e081c0c38107010e001bfc37f06fd0df81bec37d06f90df01bdc37b06f50de81bcc37906f10de0566c37786ee0dda1bb037586ea0dd21ba037386e60dca1b9037186e20dc21b8036f86dd0db81b6c36d06d90db01b5c36b06d5 else 0xea81d4c3a907510ea01d3c3a7074d0e981d2c3a507490e901d1c3a307450e881d0c3a107410e801cfc39f073d0e781cec39d07390e701cdc39b07350e681ccc39907310e601cbc397072d0e581cac39507290e501c9caf507260e4a1c9039187220e421c8038f871e0e3a1c7038d871a0e2e1c5838a8714)) else (if page<31 then 0xf261e483c887902bee1e3c3c7078d0f181e2c3c507890f101e1c3c307850f081e0c3c107810f001dfc3bf077d0ef81dec3bd07790ef01ddc3bb07750ee81dcc3b907710ee01dbc3b7076d0ed81dac3b507690ed01d9c3b307650ec81d8c3b107610ec01d7c3af075d0eb81d6c3ad07590eb01d5c3ab0755 else (if page<32 then 0xf8e1f183e287c40f861f083e087c00f7e1ef83de87bc0f761ee83dc87b80f6e1ed8ad207b50f681ecc3d9159c0f621ec03d787ae2be45780af795ee178057983d695ca0f581eac3d507a90f5057443d387c80f4c57083d287a40f461e883d087a00f3e1e783ce879c0f361e683cc87980f2e1e583ca8794 else 0x100856b84018802100220003ff87fe0ffa1ff03fd87fa0ff21fe03fb87f60fea1fd03f987f20fe21fc03f787ee0fda1fb03f587ea0fd21fa03f387e60fca1f90ad587cd0fc61f883f087e00fbe1f783ee87dc0fb61f683ec87d81f241f5c3eb07d50fa81f4c3e907d10fa01f3c3e700df0f981f2c3e5020e)))) else (if page<38 then (if page<35 then (if page<34 then 0x1082210041f883e107a20f041d883a2b5e20e441c0837106c20d441a0833106420c4418082f105c20b4416082b105420a44140827104c2094412082310442084410081f103c207440e081b1034206440c0817102c205440a081310242044408080f101c56f440695c61018202c40508091010201c4030805 else 0x10fc21f443e087b10f421e443c087710ec21d443a087310e421c4438086f10dc21b4436086b2b0021a8434886810ce2198432886410c62188430886010be217842e885c10b6216842c9585128c216042b885610aa2150429885210a22140427884e109a2130425884a109221204238846108a21104218842) else (if page<36 then 0x117a22f045d88ba117222e045b95ad116c22d445a08b3116422c445808af115c22b445608ab115422a445408a7114c229445208a311442284450089f113c227444e089b1134226444c0897112c225444a089311242244448088f111c2234446088b111422244440887110c2214442088311042204440087f else (if page<37 then 0x11f623e847c88f811ee23d8abc88f511e823cc47908f111e023bc47708ed11d823ac47508e911d0239c47308e511c8238c47108e111c0237c46f08dd11b8236c46d08d911b0235c46b08d511a8234c46908d111a0233c46708cd1198232c46508c91f14232046388c6118a231046188c21182230045f88be else 0x127624e849c8938126e24d849a8934126624c84988930125e24b8496892c125624a84948928124e24984928924124624884908920123e247848e891c1236246848c8918122e245848a8914122624484888910121e2438486890c121624284848907120c241448215d612062408480890011fe23f847e88fc))) else (if page<41 then (if page<39 then 0x12de25b84b6896c12d625a84b4896812ce25984b2896412c625884b0896012be25784ae895c12b625684ac895812ae25584aa89540dbc254c4a9095112a0253c4a7159e129a25304a595cc2b5212304a515aa128e25144a2012f06c6019c4a403ab2bbe56882a309421282250049f893e18e2560449e893c else (if page<40 then 0x135426a44d409a7134c26944d209a3134426844d0099f133c26744ce099b133426644cc0997132c2654040010c132801104c98992132226404c7898e131a26307c3898b131426244c40987130c26144c20983130426044c0097f12fc25f44be097b164a25e84bc897812ee25d84ba897412e625c84b88970 else 0x13d427a44f409e713cc27944f209e313c427844f009df13bc27744ee09db13b427644ec09d713ac27544ea09d313a427444e809cf139c27344e609cb139427244e409c7138c27144e209c3138427044e009bf137c26f44de09bb137426e44dc09b7136c26d44da09b3136426c44d809af135c26b44d609ab)) else (if page<42 then 0x145628a85148a28144e28985120a23144428845100a1f143c287450e0a1b1434286450c0a17142c285450a0a13142428445080a0f141c28345060a0b141428245040a07140c28145020a031404280450009ff13fc27f44fe09fb13f427e44fc09f713ec27d44fa09f313e427c44f809ef13dc27b44f609eb else (if page<43 then 0x2b7629a85348a6814ce29985328a6414c629885308a6014be297852e8a5c14b6296852c8a5814ae295852a8a532be829485288a50149e29385268a4c149629285248a48148e29185228a44148629085208a40147e28f851e8a3c147628e851c8a38146e28d851a8a34146628c85188a30145e28b85168a2c else 0x15542aa45540aa7154c2a945520aa315442a845500a9f153c2a7454e0a9b153457d454c8a98152c2a5454a0a9315242a445480a8f151c2a345460a8b15142a245440a87150c2a145420a8315042a045400a7f14fc29f453e0a7b14f429e453c0a7714ec29d453a0a7314e429c45380a6f14dc29b45360a6b)))))) else (if page<66 then (if page<55 then (if page<49 then (if page<46 then (if page<45 then 0x15cc2b9405b8ae315c42b845700adf15bc2b7456e0adb15b42b6456c159315ae563c56b15da15aa2b505698ad215a22b405678ace159a2b305658aca2bec2b245640ac7158c2b145620ac315842b045600abf157c2af455e0abb15742ae455c0ab7156c2ad455a0ab315642ac45580aaf155c2ab45560aab else 0x164e2c988930b2416462c885908b20163e2c7858e8b1c16362c6858c8b18162e2c5858a8b1416262c485888b10161e2c385868b0c16162c285848b08160e2c185828b0416062c085808b0015fe2bf857e8afc15f62be857c0af715ec2bd457a0af315e42bc45780aef15dc2bb45760aeb15d42ba45740ae7) else (if page<47 then 0x16d02d9c5b30b6516c82d8c5b10b6116c02d7c5af0b5d16b82d6c5ad0b5916b02d5c5ab0b5516a82d4c5a90b50169e2d385a68b4c16962d285a48b48168e2d185a28b4416862d085a08b40167e2cf859e8b3c16762ce859c8b38166e2cd859a8b3416662cc85988b30165e2cb85968b2c16562ca85948b28 else (if page<48 then 0x174e2e985d28ba417462e885d08ba0173e2e785ce8b9c17342e6c5cc8b98172e2e585ca8b9417262e485c88b90171e2e385c68b8c17162e285c48b88170e2e185c28b8417062e085c08b8016fe2df85be8b7c16f656c45bd0b7916f02ddc5bb0b7516e82dcc5b90b7116e02dbc5b70b6d16d82dac5b50b69 else 0x17c62f885f08be017be2f785ee8bdc17b62f685ec8bd817ae2f585ea8bd417a62f485e88bd0179e2f385e68bcc17962f285e48bc802f02f1c5e315d0178a2f105e18bc217822efc6ed8bbe177a2ef05dd8bba09c605c85dc8bb8176e2ed85da8bb417662ec85d88bb0175e2eb85d68bac17562ea85d48ba8))) else (if page<52 then (if page<50 then 0x184c30946120c221842308060f8c1e183a307060d8c1a1832306060b8c16182a30506098c111820303c6070c0d1818302c6050c091810301c6030c051808300c6010c0118002ffc5ff0bfd17f82fec5fd0bf917f02fdc5fa8bf417e62fc85f88bf017de2fb85f68bec17d62fa85f48be817ce2f985f28be4 else (if page<51 then 0x18ca31906318c6218c2318062f8c5e18ba317062d8c5a18b2316062b8c5618aa31506298c5218a231406278c4e189a31306258c4a1892311c6240c46188a31106218c421882310061f8c3e187a30f061d8c3a187230e061b8c36186a30d06198c322b5830c46180c2f185c30b46160c2b185430a46140c27 else 0x194a32906510ca11940327c64f0c9d1938326c64d0c991930325c64b0c951928324c6490c911920323c6470c8d1918322c6450c891910321c6430c851908320c6410c81190031fc63f0c7d18f831ec63d0c7918f031dc63b0c7518e631d06390c702b4e56986378c6e18da31b06358c6a18d231a06338c66)) else (if page<53 then 0x19c6338866e090814a82b904a4894319b6336866c8cd819ae335866a8cd419a633486688cd0199e33386668ccc1996332866495981990331c6630cc51988330c6610cc1198032fc65f0cbd197832ec65d0cb9197032dc65b0cb5196832cc6590cb1196032bc6570cad195832ac6550ca91950329c6518ca6 else (if page<54 then 0x1a30345c68b15d31a2a345068995f30e3034486888d102bae343c6870d0d1a18342c6da0d0a1a123420ae195962b0c561c6838d061a0a34106818d021a023400adb0cff19fc33f467e0cfb19f433e467c0cf7184633d867a8cf419e633c86788cf019de33b86768cec19d633746748cde19ce33986728ce4 else 0x1aaa35506a995bf1aa235406a78d4e1a9a35306a58d4a1a9235206a38d461a8a35106a18d421a82350069f8d3e1a7a34f069d8d3a1a7234e069b8d361a6a34d069995db1a6434c46980d2f1a5c34b46960d2b1a5434a46940d271a4c34946920d231a445710aea0d211a40347c68f0d1d1a38346c68d0d19)))) else (if page<60 then (if page<57 then (if page<56 then 0x1b2436446c80d8f1b1c36346c60d8b1b1436246c40d871b0c36146c20d831b0435f86be8d7c1af635e86bc8d781aee35d86ba8d742b4635c86b88d701ade35b86b68d6c2b8035acae70d6a1ad235a06b38d661aca35906b18d621ac235806af8d5e1aba35706ad8d5a2b223564ada0b512b7235606ab8d56 else 0x1b9a37306e58dca1b9237206e38dc61b8a37106e18dc21b8237006df8dbe1b0036f46de0dbb2b1036e86dc8db81b6e36d86da8db31b6436c46d80daf1b5c36b46d60dab2b1c35fc6d515841b5236a0ada8da71b4c36946d20da31b4436846d00d9f1b3c36746ce0d9b1b3436646cc0d971b2c36546ca0d93) else (if page<58 then 0x1c18382c7050e091c10381c7030e051c08380c7010e011c0037fc6ff0dfd1bf837ec6fd0df91bf037dc6fb0df51be856406f98df21be237c06f78dee1bda37b06f58dea1bd237a06f38de61bca37906f18de21bc237806ef8dde1bba37706c08dda1bb237606eb8dd61baa37506e98dd21ba237406e78dce else (if page<59 then 0x1c9239207238e461c8a39107218e421c82390071f8e3e2bb238f471e0e3b1c7438e471c0e371c6c38d471a0e331c6438c47180e2f1c5c38b47160e2b1c5438a47140e271c4c38947120e231c44384071095dc1c4056f870f8e1e1c3a387070d8e1a1c32386070b8e161c2a38507098e121c22383c7070e0d else 0x1d103a1c7430ce81cf83a147420cea1d063a086b98e7b1cf43a04ac68e791cf03a0073b8e761cea39d07398e721ce239c07378e6e1cda39b07358e6a1cd239a07338e661cca39907318e621cc2398072f8e5e1cba397072d8e5a1cb2396072b8e561caa39507298e521ca239407278e4e1c9a39307258e4a))) else (if page<63 then (if page<61 then 0x1d903b1c7630ec51d883b0c7610ec11d803afc75f0ebd1d783aec75d0eb91d703adc75b0eb51d683acc7590eb11d603abc7570ead1d583aac7550ea91d503a9c7530ea51d483a8c7510ea11d403a7c74f0e9d1d383a6c74d0e991d303a5c74b0e951d283a4c7490e911d203a3c7470e8d1d183a2c7450e89 else (if page<62 then 0x1e103c1c7830f051e083c0c7810f011e003bfc77f0efd19c03bf077d8efa1df23bdc77b0ef51de83bcc7790ef11de03bbc7770eed1dd83bac7750ee91dd03b9c7730ee51dc83b8c7710ee11dc03b7c76f0edd1db83b6c76d0ed91db03b5c76b0ed51da83b4c7690ed11da03b3c7670ecd1d983b2c7650ec9 else 0x2b823d1c7a30f451e883d0c7a10f411e803cfc79f0f3d1e783cec79d0f391e703cdcac18f361e6a3cd07990f311e603cbc7970f2d1e583cac7950f291e503c9c7930f251e483c8c7910f211e403c7c78f0f1d1e383c6c78d0f191e303c5c78b0f151e283c4c7890f111e203c3c7870f0d1e183c2c7850f09)) else (if page<64 then 0x1f4c3e947d20fa31f443e847d00f9f1f3c3e747ce0f9b1f343e647cc0f971f2c3e547b98f721f283dc47b80f6f1edc3db47b60f6b1ed43da47b40f671ecc3d947b20f631ec23d807af8f5e1eba3d707ad8f5a1eb23d607ab8f561eaa3d507a98f521ea23d407a78f4e1e663d347a60f4b1e943d247a415a8 else (if page<65 then 0x1fc83f8c7f10fe11fc03f7c7ef0fdd1fb83f6c7ed0fd91fb03f5c7eb0fd51fa83f4c7e90fd11fa03f3c7e70fcd1f983dd47e58fca1f923f207e38fc61f8a3f107e18f741f843f047e00fbf1f7c3ef47de0fbb1f743ee47dc0fb71f6c3ed47da0fb31f643ec47d80faf1f5c3eb47d60fab1f543ea47d40fa7 else 0x203e4078af08f79203a3de080e101b2034406480c1017202c405480a101320243ddc73e90112020403c807100d2018402c80510092010401cae29597200a40108019002200240007ff8ffe1ffa3ff07fd8ffa1ff23fe07fb8ff51fe83fcc7f90ff11fe03fbc7f70fed1fd83fac7f50fe91fd03f9c7f30fe5))))) else (if page<77 then (if page<71 then (if page<68 then (if page<67 then 0x20be417882e905c20b6416882c905820ae415882a905420a641488289050209e4138826904c209641288249048208e41188229044208641088209040207e40f881e903c207640e881c9038206e40d881a9034206640c88189030205e40b8816902c205640a88149028204e40988129024204640888109020 else 0xad63df084d909a2132426084b9096212a4250849909221224240847908e211a4230845908a211242208439086210a4210841908219be4204840107f20fc41f483e107b20f441e483c107720ec41d483a107320e441c4838106f20dc41b4836106b20d441a483410671ef44198832906420c641888309060) else (if page<69 then 0x21b6436886c90d821ae435886a90d421a6434886890d0219e433886690cc2196432886490c8218e431886290c42186430886090c0217e42f885e90bc217642e885c90b8216e42d885a90b4216642c885890b0215e42b885690ac215642a885490a8214e429885290a42146428885090a0213e427884e909c else (if page<70 then 0x2234446488c1117222c445488a111322244444888110f221c4434886110b221444248841107220c441488211032204440488010ff21fc43f487e10fb21f443e487c10f721ec3df887a90f421e643c887890f021de43b887690ec21d643a887490e821ce439887290e421c6438887090e021be437886e90dc else 0x22b245608ab915622aa45508a9915222a245408a7914e229a45308a5914a229245208a39146228a45108a191422282450089f913e227a44f089d913a227244e089b9136226a44d08999132226244c0897912e225a44b0895912a225244a08938e7f224a44908918e7e22444484890111f223c447488e111b))) else (if page<74 then (if page<72 then 0x233246608cb9196232a46508c99192232246408c7918e231a46308c5918a231246208c39186230a46108c19182230246008bf917e22fa45f08bd917a22f245e08bb917622ea45d08b9917222e245c08b7916e22da45b08b5916a22d245a08b3916622ca45908b1916222c245808af915e22ba45708ad915a else (if page<73 then 0x1f0047608eb91d623aa47508e991d223a247408e791ce239a47308e591ca239247208e391c6238a47108e191c2238247008df91be237a46f08dd91ba237246e08db91b6236a46d08d991b2236246c08d791ae235a46b08d591aa235246a08d391a6234a46908d191a2234246808cf919e233a46708cd919a else 0x24244844908120f241c4834906120b241448249041207240c481490212032404480490011ff23fc47f48fe11fb23f4578867091f91eec47e08fb91f623ea47d08f98f621efa47c88f891f023de47b88f691ec23d647a88f491e823ce47988f291e423c647888f091e023be47788ee91dc23b647688ec8f81)) else (if page<75 then 0x24a44944928124f249c4934926124b249449249241247248c4914922124324844904920123f247c48f491e123b247448e491c1237246c48d491a1233246448c4918122f245c48b4916122b245448a49141227244c4894912122324444884910121f243c487490e121b2434486490c1217242c485490a1213 else (if page<76 then 0x25244a44948128f251c4a34946128b25144a249441287250c4a14942128325044a04940127f24fc49f493e127b24f449e493c127724ec49d493a127324e449c4938126f24dc49b4936126b24d449a4934126724cc4994932126324c44984930125f24bc497492e125b24b4496492c125724ac495492a1253 else 0x25a04b3c96712cd25984b2c96512c925904b1c96312c525884b0c96112c125804afc95f12bd25784aec95d12b925704adc95b12b525684acc95912b125604abc95712ad25584aac95512a925504a9c95312a525484a8c95112a125404a7c94f129d25384a6c94d129925303be094b8f82252c4a5494a1293)))) else (if page<82 then (if page<79 then (if page<78 then 0x26104c1c983130526084c0c981130126004bfc97f12fd25f84bec7bd92fa25f24be097b92f625ea4bd097992f225e24bc097792ee25da4bb07c192eb25d44ba40bb0618025617c82f885ee25d04b9c97312e525c84b8c97112e125c04b7c96f12dd25b84b6c96d12d925b04b5c96b12d525a84b4c96912d1 else 0x268e4d189a2934426864d089a09340267e4cf899e933c26764ce899c9338266e4cd899a933426664cc89989330265e4cb8996932c26564ca89949328264e4c98992932426464c889909320263e4c7898e931c26364c6898c9318262e4c5898a931426264c489889310261e4c38986930c26164c289848f7f) else (if page<80 then 0x27104e1c9c3138527084e0c9c1138127004dfc9bf137d26f84dec9bd137926f04ddc9bb137526e84dcc9b9137126e04db89b6936c26d64da89b4936826ce4d989b2936426c64d889b0936026be4d789ae935c26b64d689ac935826ae4d589aa935426a64d489a89350269e4d389a6934c26964d289a49348 else (if page<81 then 0x27904f1c9e313c527884f0c9e113c127804efc9df13bd27784eec9dd13b927704edc9db13b527684ecc9d913b127604ebc9d713ad27584eac9d513a927504e9c9d313a527484e8c9d113a127404e7c9cf139d27384e6c9cd139927304e5c9cb139527284e4c9c9139127204e3c9c7138d27184e2c9c51389 else 0x2810501ca0314052808500ca01140128004ffc9ff13fd27f84fec9fd13f927f04fdc9fb13f527e84fcc9f913f127e04fbc9f713ed27d84fac9f513e927d04f9c9f313e527c84f8c9f113e127c04f7c9ef13dd27b84f6c9ed13d927b04f5c9eb13d527a84f4c9e913d127a04f3c9e713cd27984f2c9e513c9))) else (if page<85 then (if page<83 then 0x2890511ca2314452888510ca211441288050fca1f143d287850eca1d1439287050dca1b1435286850cca191431286050bca17142d285850aca1514292850509ca1314252848508ca1114212840507ca0f141d2838506ca0d14192830505ca0b14152828504ca0914112820503ca07140d2818502ca051409 else (if page<84 then 0x2910521ca4314852908520ca411481290051fca3f147d28f851eca3d147928f051dca3b147528e851cca39147128e051bca37146d28d851aca35146928d0519ca33146528c8518ca31146128c0517ca2f145d28b8516ca2d145928b0515ca2b145528a8514ca29145128a0513ca27144d2898512ca251449 else 0x2990531ca6314c52988530ca6114c1298052fca5f14bd297852eca5d14b9297052dca5b14b5296852cca5914b1296052bca5714ad295852aca5514a92950529ca5314a52948528ca5114a12940527ca4f149d2938526ca4d14992930525ca4b14952928524ca4914912920523ca47148d2918522ca451489)) else (if page<86 then 0x2a10541ca8315052a08540ca8115012a0053fca7f14fd29f853eca7d14f929f053dca7b14f529e853cca7914f129e053bca7714ed29d853aca7514e929d0539ca7314e529c8538ca7114e129c0537ca6f14dd29b8536ca6d14d929b0535ca6b14d529a8534ca6914d129a0533ca6714cd2998532ca6514c9 else (if page<87 then 0x2a90551caa315452a88550caa115412a8054fca9f153d2a7854eca9d15392a7054dca9b15352a6854cca9915312a6054bca97152d2a5854aca9515292a50549ca9315252a48548ca9115212a40547ca8f151d2a38546ca8d15192a30545ca8b15152a28544ca8915112a20543ca87150d2a18542ca851509 else 0x2afe55f8abe957c2af655e85fb15782aee55d8aba95742ae655c8ab895702ade55b8ab6956c2ad655a8ab495682ace5598ab295642ac65588ab095602abe5578aae955c2ab65568aac95582aae1674aab15552aa8554caa915512aa0553caa7154d2a98552caa51549))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 56, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<5624) : wantedMask i=outRhs i := by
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
theorem exactCore (f : Nat → Bool) (h : ∀ j<5504, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Bank21293) j)) : ∀ i<5624, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  exact U25CarryPilot.exactCore
