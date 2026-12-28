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
    let pair : Nat × Nat := if page<88 then (if page<44 then (if page<22 then (if page<11 then (if page<5 then (if page<2 then (if page<1 then (0x3383224f1329100421080201af143c031e0502318a018040200404318a0180411f1805032eea1b02bb166a40201018090230dd59304f0908030d02160a02070802022a0a09030909032eab028b30027e4f0908100904019d0c40030d0315070201c02018030431e902fc6b3f050c070907090302b301c020190611060201e01807030e050203c4041c190c050230e002cb20510f072907033782082913040332dc01c0160a10010e070303c520020518031d0704042901030612050602eb3487290c1001020c08031b02a201d920010f040b080332dc01cf0220040a09070203cd08180808080408080214111c030c05045b33a10401a4040c030306090236ee04350321050336f22d0803041d06030403211403091807032f8d02b449082f290810080431c1490829063107091409032ed802a148496f09010211090302bd33d2205b39050401af260a0c1a05042d33cf01800e140d2507053793010603d5010603d1010603cd010603c9010603c5010603c0201008040303120b050b0305040309010205020034e8010131be018602010183010101e0100807040201f008040341050104b43284380c0228060103ad010503a9010503a038040321050102e9019e2e31e1180809372024190b0131cc201805057a041408011001d0010f0c010209040c0a0101c020100f040201c0201c030905011001d70a0e10080706080101c02010080705060137a4010232c20102018501020402040300,538) else (0x3801a80208349910102510080729080401c020100304019f2127090f050308042511070504030c09030425040c030309070133e5040801c80402380102202002021801023001031010020208010233d21c030c0d1c018f070333e5091728030185060333e50642030e7706033c01031c01030c0402022eea1b02d101e9020208070103db2fb103a310542018070230a402e1018021120e150808021b02bb1601b11910060404b5328a431d14040f070301b333990f1119074f3128090432dc507f071a050630fa01b608043607050401060a0403b031021005080603260a09081505040c080703120504039b0832080705100305070a0106010132c70401dd3d6e0c092e0208071f0c0202a101a9163201071003130902318c7c043718082512080233847a1702080730070301b718082804037131e601832718100f050801061ad20202061ad102023c01022ed903b308670403202002021c0102300103101002020c0102380103180103080802020404020101cf140d0305018732ff01e0030701a708020e020806042d33d901e003071b028301ce1210010707410902328604083404173907022eea1b02bb166a2f3128080236d7032404280503031c0c1025050230ff01f00708063b582008043485120807110f060304872f8603b24028070603048631d0090e29018410042103050b00,499)) else (if page<3 then (0x1a708020707020f070301e0100b030401e001100a0438060201d709100f0533060233d43003040c1406032d01f92fd601b0301c0606780b0a030199070f0918050433ef0f07120f083007022f8502b301804020050332b102b121780e0802100f11270b0231b83720206901260702329837060220504907033192743b18191f060236da0c44030336da0c35030436e605300f1c050201c027020431c61b213807180818080302ea6018072612060334a83d7249040401af1138030402a301af1237040401c1300707040336f22d08030418060201f008070315050201c03008070513060201c30419100403600197080c04320f070333b62f09172803462007090f0b02318a7b085d0118060332dc01af180f0a110603318a0180600117050401c10619030520401f09080f1110010e0a0232d05c643e0d0502019f1c44030333af01fc0d375b20060401c01b0204019f300c24040337241b0a0e0c06031008070520070603019f1c4103040332d001db1012040401e101061c0e1b010205033a03d61a02010c060204b52ebc1c03a90188050302eb308503bf67040435aa08385030050401c01728030332c202e901bd0226050302a72801980f040602a728019f083005230703180d04081d0b0603318a01e11806040301e535b1020533b10280240304338d03d8380319010408080271018007071206060201872d02a52d32a8045c350803378a042510030c0601071c0d0709031f0a080133a155081311033c070236ef100807290f0309050900,560) else (if page<4 then (0x160a08781f050332d37128072105043384502047091728070201f92f8503ea0921050301e302a42f8502d80192200a1e080233ac303817141406022f8502b301b7092f05032d33fb01b73018050333ac095d190302021108032d33fb01b345040401c137020436a05f210707050332c401e70a08040401f1070106040371412317040401c126140410050232d5504f1f01390603019f3029030301b501cb318a3e126e19070402d001072d02a5318a01cf0821060301b55b01f72f8502eb018821070401c001200304018e320f1217050336de24190a12050302ff30f9310197380504018e322f030432f004b7020504a80f070907050201c02117030404b532ae380505120106080204872f8503ea0c38050336fb0417030436f60c14030402d2318a2501aa082406032d3488713e2e020208070c0a0330a1028b30027e4f210304140a012f9002f8041f14240f1a13090101b55b01f72f8502eb018146021209010601900a060107010612210a02318a01801f221622090702328a5d030117010207080201db100e01020304070201c00f111f0311060101b11ac6020201b31ac50202328804018303024001023001020801020410020133cd0411076e08100202420a0233f20c0a080302020807350a0201852f34bd0265020c35010301230c0236da0107038c180206039b142904061e060201b35d33d5020a0204260c022c01021d1f030205061d1402019c0b08042a05075b33ae1b027c0f10230204010902180e020f0385070f121c04010509150b0204b531eb1f241c1c0401170c0a0230b503953302030520030f09012f30871b028301804e121001460c050c00,607) else (0x1b7280818040201b530a502f16011012f070331b87a064017090f070201c11e020401ef010801bd2001b60812080712080334e56b0708190f080a0e090201892d31ba1d03ca074907032f8502a318166a2807310803338d03ca0f0a0e2906035b30fc02cd027c071f020f090430a403e10207070a071908035623018703045b34b8020634a83d01a2030501c01f0811040302eb30c202850e2a41030c091818080c030187029032d57a3a0504029032983d7a040531070434a83d6b030c0918190707240b0130a402df3a0302040c343001110b022d33f901df120e050301af1138030430fc0190084f1105042f34ab0d01b3040530fc01900858040501c03008070321060101b11ab6020201b31ab502024001022d33a901f807213306022d33d901f0080724060220010232a96e0c09040208010204200201038c090309031c2507020c038408020b02151e13090236da28020636fa081904060e060202850804032d0807051f0901319179261811082107022d01f931866f1c042c251c0902318a6f20022f201807024330df7a064021060331850185241802021c0401170a0230a102bb01802f04052f853f02fc26091819100802318a018040200f090602328a0e1808060c17110705041b0c01318a0180370a1621011a080133d16116380402318a0180410e0824060201895b33c9021c601f0938090336da250335040301bb140c21040332a55940241b091803080232e14e01fc024201810301170102180c01039538040612030315080133b10b184f180741070231b8019f181804030189018734c8020606171108033001cf12120c30060201e0130c032d14050700,609)))) else (if page<8 then (if page<6 then (0x123c05385b050101f92f8502cf026227100953090101b3018733bd145324500701018933a31812025a180408490a0136de080c030336da150318040236e3130903084806012d2d2e2d3284141101f807030c1217780e0236da0c0c030336e30305071c050233a34c030c1018060202a531e66e1c0711060231d802da062a240441070301b52d33d0040194050401b32e2d33f25a1c0907032d32bb14020268144c0102150707020f0f02028e33bc0408550f15010b070a0201b55b33e76001021c090b04440b01018733f20c0709090f0242090101e0100807040301d709100b040341070101e1338440432105021010020218010308040c04090503080802021c01030c01030404020234851011020240060136e308040321050203a4180403113f0601318a1f0e124137060331865b20081c1c20070231865b20083d1b060231865b200838061a07025b02a7318a0180082f0719080202a72ed802d10e0b0a020c2f410a03318a018008380403318a6f20022f17060232b20608380801020c08025b01f92f8502b301804f06032f8502b30180400f083c070132ee152a1110030459080231d00807062a111007080a473b0c0132d458062208381e35080131b87a06085905025b01f92f8503b3372a060201f92f8503b3370921060231b87a0640170a32070136da0c090324090603038c0c090329050436f210020510038c1c09031904062d090101f730cf018010313706023192740c2f180503030c0903150719070232c62f08060201a008112b090132f003e707181805032d5b2d32d357204039080433e701f00f0a373c0f0d0f09030714040b0d050301e30d080720050232f003a6410714241824050900,623) else (if page<7 then (0x1e0102300103101002020e010238010318010308080202060202012f33fb42027c30080721090236d1010703930107038b01070387010702ff402010080601070800021e0a07070709010e0a0a0233e10e020f11010707100b070b0202d219200704130603019b01ad02082908080806080a0302e30f0e100b050402eb010702e7010702e3010702df010702da010702d72010030502b31822120607030808040a160a060a0503060101810a0101e0100807040201e0100e030301e018020401f008060141050101b739020301bb350f030201c0300807040230030606040201c0300e030301c038020401f008060121050131f5150f111509016918090132ac2a56402a15090810090a0201c0201807040201c0201e030301c038020401e018060111050102d75028060105040612100a011001d0100e010504060a090101c020100f040201c0201e030301c030020401e0100e01090501042c040802051d04080101c02010080703060136d70e01070204142007051c0b023796020f0705040502050c0a0230b630024e304f0504081002120c030201de020e020d0504080210260201c60109060802010d0f0b1024020206120035bf0104123c01980301123a02050193050102cb0f0611110818220182090101e132f6040b0f23180712166c0b01018701e132f6106c0c0b610801019f2f8502cf026227105c050900,510) else (0x1c00f18090f0306070130e60180402010050303d730dd2702065a1e0809340d140c023487320631070185060433f701c31d251008060201b828100f3a08670704019f28082104042d31fd018e11411e010925410a0501c020020501c11f10030432ac3050018404090f0f0803080e0a0711050401c10629010e05030a764019120f05070401c02011040a05030801d808070a04020503050a0201c0201f030401c030020501e0100f030204060101e0100f06030501018e322117070503018e32201801060f0208090010100202180802021e01030e0103060240030132c56801fe060c01860130050207220c0120010230100202380103080802023e01030e0103060220030101c0380705090a1807015b33e76001271d03010e090102160d0102b201c30c111f05020180780705091006021001e10707090712070130010220200202100102380103180802023e01031e0103060210030101bd12020601c30c111e01090f070101c02018030401e10e0907050d0601082f01802908110608080201e1170705030a0601380102180102300103101002020801023e01031e01030e020803010401013e02070300,430))) else (if page<9 then (0x1c31c110f040401c038020501f0080703021c0601338e610f070918190f190901318a0180370c14210602318a7b083d2018060204e12fda01bc241c030904101f030e20100e0235ab021c29371807060b1401040e0d04192603020c050502eb33b5373f0a050632db01913f030707070504180a01318a01800d3339050234880180570a180502348801804f200901170701328a183f0a07110603318a018060011701021508012ee91d02b2776226060234a6019d1a3a0e050334a6019d1a3a070710070232f004aa0d070907060235f6562a2a18050302b301c02018040431a702b301cf20090106110801338d03944f1e120e13070201b22c03010e050e070201c0201807040301d72404030e050101c11e1907140d06012f339177330214300f0a1f1f120e150e02318a01804020180503329302ad48086007090c08022ed802b2018038280504318a01804020190503318a0180570a180b060231b8414010462806031e625f19070519070310570a4f270a0e050b090334a9780a021c172107042d33af01bb25040501c020020501c11f18030402bf01c329040807090704018a45181e0513060536d608490705050543380510030407070301b70a3803044601ed01a61129050502b301c0020602cf040806105a1006020e0220190d04517f050c100106070301d90719040205060201b2101707110c020203090201c0201f030401c038020501e0180703020c060101e001180605050301d7190f03023306022d31d301b81f09100f3a08670a036001970809073206046001900f091f1a0f0f080201b7308503f50d290408070c0c090b0101e019040205050707010a290609060516070201c020100f0306080700,626) else (if page<10 then (0x231ab11e0206050120100f077d0502400103200402020202040301201f020231e8470204300103610104100f0109040061480c0305073507420f0f410c0101e0100807040301bd01d60107120906033e090132d20180610f080c06021b02834e019207090f070333fe0712030501e010020501e10f0807040301e010090605050201e0100f030401e018020501f0080703023c060132d32603486705023488018037071939060131b80180370c1d30060102e931c3113f78050201892d35a10f0415060533ef0f020734b96a0e010712060536d70f0a0f080719280801348701bf02080720060201e1170106051b060201af1435030330a402a301be0230050402a301c0012f0807060202339f38018a2e0b060332ff01b808030421060101c0300807031e0601329702a80402019720060233ae29018803057131e601832718050301b1102f030435ad7e12070920060f080301af12300e04030e724f29070509070301c027020501c126020533df01dd0206348301b90206348f01ad020601a7080623040501af300206348f01b011070811060401c001060f03020430050501c1010633c6404510052f060531d0172945040e042e0805348701b52c030534a83501aa110405180703020c0806042e34fd061e5a180e051e07070b0301e70a080605050201c0300f03021c080700,495) else (0x1fc030909040101c020100f060501040101020b020001cb30f7010b091102013c1f0437370d01032119040f24060103af010503aa010503a7010503a20105039f0105039b0105300c0222203006040385012120040c0222080136ef1008071108071f0801594016290702081001150a0133ef0f071208071917080201c0330507040201e233cd11018a0719060435af7229091724040f08012e2ed802b2770940172d080202cf019807051c1c041807050a0b0101f008070302130602379903041701020c070236fb1b0a17030408070a0900018001011010020218010308084003012001035919fa02045b19f91e023e050120043c030134ef71370301048220020238082003011e1ab802031e1ab7020340010308021e030102021c030101cb2fa1018801b60832010701970902103002022020020204a2010320100202380103180810030140010308020e030136cc4d1f0203040d0701420103083802022020020204a201032018020230010310100202018d333f03033001031008080301400103200103211ab21e0206090600,400))))) else (if page<16 then (if page<13 then (if page<12 then (0x33d1611b0c0402027e6010020d0603018060100c03050302b301dd031d020906022d32cf7b08382522070332d16b10086d120603018060100f04040180601c030502b301f0020601807002065101801f030601e0100c03030638070134b00f15036410080102040517210d0130e3039d2b070a020a0702038c0c41030436eb010603ad010603a8010603a5010603a00106039d01060398300c030918060133af02a0071504403b0908030904140d01348401bb0b152411060101c0201c03030e0601048931e1045c41050331b47e02611b0c06025b651b1014050335ea01072d358d5b045c41060401c13b020401c11a21030401c020020501cf1c02181c050401eb021804140403070301e11b020532d07477110102060302fb5e020702ae01aa1c0218021a0201090a0201c0201f030401fc0303060402048731e304253741080408090135cb0c080a0e0513070233ad32370722154e040106080b0202ae01817e03043a03d4020802b101dd021a0201090305090101c020100f040301e00709070803020c080034e3010134e1010133b0010132bd0101049201010180010160010140010130010124010136b84423030122010110010101fc03040e040101e01e01090b0b0600,456) else (0x2b770040a01030607020180600d120404018060100f04040180601e0305018070020601e0100e01050438070136e60a290f061b060136e9010603ab010603a6010603a30106039e01060397300e010918060131b201803d0a19071712080160673701111027070460673701111f18070435ad4737120d23060501c7081107170111070101c0201e01050c060101c01d0a1701060b070101c0201e010905022f864503c7041a010306080201c03e020501e01e01050408060101c00f14100c050230b801c020100906030e080001800101700103101002027c01031c01030c044003010180010320023e030120083803012f8502b3018040202b060133b1040c04080601290f0a5a0b024001021001020420020102a432a3020208180201318a6120105e0913070110300202201010030132880c065d0c06060240010320010304020e03014008080301043c020220200202201c020230010310100202300103100c04030101c020100c030501400103019d3382152904032001031002020d0400018060100c03033e07012d32cf0180610f18380c0800,407)) else (if page<14 then (0x328f200183030234ae03100f040230a20390030710041559060a0e0b0131e1010431c320200185040231f9200183030301c0201f03020c06011731c2202066200b07012eef02ea40090180050202a52dfe03a203043180202071040230a302f32f090c0e6e070201c0201f0306050220200185030331b11041030531b1210f051c156f070301c0201f05040301c03f020501e01f02051a061903020408070131e120018c051005000180010160200202700103101002027e01031e01030e024003010180010320010310043c0301018001032001031001030208020204043803012fda1b01db01856b0f091820090231d001856b0f0918031d2109014001021001020220020108180201103002022020020208180202201010030140010320010302040c0301200802020404080301202002022d31fd019f411e0109670803201e02021010020230010332ac01c03f0a07110603100103020e020f040030ff01f00f0504384c0614090233a16a060e060502018060100e01053c070130b71b01fd542c5d0310180902018060100e0109380e0800,404) else (if page<15 then (0x2001031010100301048931a2070e0a18081809071226410d0201f82eac028a183d0b603f08062f34b80183180f090807080330b61801a83f0a0806090f09010180403f0a071106020180403f121005024001032002020222022a0d092641010e090103db2f8502af5b045c44070201c00f3003061b06020180403f090b100602348f69671d07050240010320040c03012f8603a9043c1236060201d110061830050201e00718032d050232ac0180403f0502210702018d33170a1e05022f8504aa02034001032008020235e6030704030a0603020602020401030201914d030a12020408090101bd12111f09050236cc4d031c0207050701018d3320180705031108002eef038a200804022eab02d20e221905052eab02e003100f110807090701890b0131e601022f31b9018003012f851a02c739081f7a070131ad3f017904012ed2181b516a018f202011280a022f8501bb01af141d100603318a1c03110c03090418780a012eea1b01bb019619312801770901019f5a2eab02ca080e2b1007093f510c012eea0198340a01960c0d110303100a2927140f0201e0100f03023c060101e01f020501f00f03020438060131d015130f0809081759090232ee1522081107311721300a0134c4500a26262a060104872f8603a9096127060101c0300f03021c060130e901d501b7070929060908190a01019e2f85038a100189050230a3038a10206905023381107613040201c0300f030301c0350204020a02290a090602338110018303042eef038a10086f0c060401c03f020501f00f03020418100700,580) else (0x101040030120010310023e03012001031004020202023c03015b01f730f00180600102250f09021b03d12903032001031008020202060202040438030132f91b3708213037070101ff060a20040231860553281817060232c51b02ce7c10201030080132ae552b1828442b070133c401032e338006127705027131e67a03033392023b400402202002023392026b0303339867020333b54a02033010020233b2126e030332914f02047032d63737040334ab0104019d339007092005010397702f8502e06e0c101120090201f00f05051e1906022f86028b3025018a20090808024330b70180403f0a071f080140010310021e03011b01db767a0f05043b080240010310041c03012f8502b36120105e060230861b02d8018230180602028a60601f2612060234e901033392027b0303400103100103019d3397020408783e0908050233d701e52d07070502020602020404020233f8482a0186040433f801ee030704031807014337400917050136f018110e010915070130a402cf7c0f0709310705130a01432eac03ea030331d9023b03032eef03b337400402103002022f85048a020330b801c03f03550503202010110400,436)))) else (if page<19 then (if page<17 then (0x3e01637090401380802010402060301308601e01c157205023c0102380802020404020140020215040001872d0187019e2d5b2fce01af490722730c0101b52d33d00401940914070236e3010603a4010603a10106039c01060399010603950106039018040311050236e313090308093007013585064d2d3c0424070136e4010534d437020432fc7d0334040407061b1c0414060203953802020212060201872d34e248030203300f090336e3010603a5010603a00106039c01060399010603950106039038020507050307121c04060e090236960a3e050c270a0e0803070801101d0a09070302eb308503f30c2711070510090132ac245c5f081a070107100a024c3303020202020608040c3303020406020c040c0a012ed802b201803f102a0602318a018708022f21180b0801038c0441060e07060236fc1d03030533a40287018c1c021602010912030b0201bb061f1c040433af01fc020a14247e031b0102090c0136e339031409070601601f0302041724070301c01b21030401c0201c0303060601018d2a183004022d31c2018d6001980708074a090301e32d34c70711480603019f222017070502402817050518060301c02117010605060101be1d021c010207070201c0201807030214070034843b040201ca05010180010104892fd901c91f07020305070f1a19274f0e011b02d1018903031b03d1092004021b02d101991040110600,522) else (if page<18 then (0x2e2ed7028b01c03f090810090901200103081808030130a102d82a281009600c05090140010320010302040403012d31aa02d423180601500803201e02023808020201c03e01050c0187060338010318010302060217040036e1010603a20106039f0106039a01060397010603920106038f1806011130060136a136072101190707020180350b350406060236f00906011c030121080135901b7e070708120705019907120f1a0706034001883601051c1e060418600b05018040380601051c070132f11b03d21230070713080132b6018078030312060201804137030401a907030e2a0706030180403806040401c03b0301110502018040380704040180403e0305018078020601c0380601050c10070136f0290601050207050e090101a320020532e102c901881e040501c1021d1e040361241d02011b060336fc010801be0108241d02010912060301bd12110f0f01090701038e2316020109120102070a0101c0201e010504060134c612640a230e10070260019807120f38060332d42501b22107050201c02018030403018e301d1f0204031608000180010131b81a1603071007080a720a016001010801020440020128010124010135ad7e0711312206011e010110150200,458) else (0x1c021180204050101bd120e0a1701050119090030a201a21001c0012e01910701338801b71811180301850701328a010231e101022d31df02022eef02f04303022eef03902303022eef01052eac03ad0204018005012ed702f4407f04012f8501b301c01709220579080133a5200e127105012ed701b3019f22371806022f8501b301c01709220e700801308a01c020180316060231b0180202021c18030c0a0a022f8501ba01b9170732016f080101b501b52eef02f210694807012eef03b33d43040101e0180703023c060101e0180711040201e01f020501f80703020c3006012ffa1001c0171803100f460902308a7c4420180a0f2b1b09022eea01ce7c442030012c1a290a0130a303a3170861050203903807030e1006013288010431db047c0302308601052fdb01fc156f040201c0201f0302040601329f035d2004025b028f31e1102e050531d90c0804030c1f7d0804329f010631dc037a0201031807000180010103f0010201b201cf29071111600701200102080102024002011030020104a82802012d32cf01f8071110202108014331d9066104024040020278010338082003010180010340010308041c030104c0010201c03807019004020180010340010308100202040c1003012f8501eb01e01f0908032d080201b55b33e7630c10070208140b1109170e00,495))) else (if page<20 then (0x33d1010732f70d6b0f17023f070120010308023e030101ff030e13040220010308043c03010233cf019e01053b060101f8010612040301f807030f1e0502359901032d34ee02032001030801035b34ef02045b34ed020434c2060180030403931801100402020e0202040c30030134b80a087804030a0851271f28060132f9033047201b25070132ac01b0103f03020221080133ae06126f040203b2524103024001020820020102d22f8502e06b0711072a080233ae21060c026418070434b3770e19194107110e230a0201ff050d1e12050201f631b2018d02082623070802021e020134a21709200180101807013298710b052057060201b531d702e02a1050310702019f2f8502ce040e42291f1120170b015001a807120f0f20070201872d31bc03a6483818070210010230a402e07a41040335bc03072a071006010830481f07120f070133ac019f020232ef400202083802022f85048a02032eef03bb4f0303202002022018080301348859104e21200602318a018d330f080a17070202be2e32cb437a160707016001980703152a0603348801b70723180502018040350a05130602081801c0030340010320020603010a08781f2305060140010320040202358f022e200a170304190900,463) else (if page<21 then (0x20200202600103201e02023285432d020f05023c01031c0402027c01033c01031c020203012d01ca31dc610403018040201e0402018931bc206f1005024331dc020431df407d03030180403c0303018060020401c0201c02011b060004b1010101c0201c03040201c0201e030301c03c02010181050136dd0106039e0106039b010603920106038f0106038b1c02011130060136dd0106039f0106039a01060396010603920106038f0106038b3c02052f35830672031c061d020109180c012cd6067a06040101bd0a020601c007160a170105070102831e1e031b03031a0800018001012f2f2d33e10264070807510a012d32cf01f80711014e070101fb0411074805012e2d33e701870402028e2f32f5306f05025a3385014050050230f501ff061337232d070234f901032d34ce020334817a2003022f33f1027304032d32ab01f8035448060332f94d4503031808020235b2050199030332d451020434c6126e03035d33e7671f0403038c071803035b34e802040d0b7f030433a56707030334b113370346060140080133ab01800d6b010e193f190900,409) else (0x1e01c03030e050201e01c0309040301e01f020501fc0303060830060101f731b70180240401319c1b0180061e050131b60401830303039d0106039801060394010603900106038d010603883c03030e10060131b7186806120c06011a0109090c0506012f8504ad02022eef0390019d03024331b62001830402309001c0013e0908100182080231f920087b040231d9401003033299080873040230a3039f1b0271050231d03f0505071a060a6809022eac03e0020302f0704d03023e02b13c021f023e030914021c0c0003af01020102040e101b250702202002023c01031c0402023e01031e010302020180030120010201fe010908130502040102024002010180601f06030835070110300201338f6007050c0c0402060c290b0101fc03041e1a26060101f731b724015b25060101fc0309191f21060140010201fe0102071823060201fc03091821050240010331f81a2503050a2c200802042002010818020103da31d511501b01242a080233846b01020c10071f0a160a0131df403a20200606014001032ed801ae01cf111c0c393c080220200202600103201c02023e01031e02040301018040201c030501403e021b0400,438)))))) else (if page<33 then (if page<27 then (if page<24 then (if page<23 then (0x32b20102328701021732850180030130b201c01d0a170604780801338201be054a73050130b201bd0624210870070130b201bd0624170613070230b201c3242604032f861902b1490710040b080330b201c31d28050a06022f8601a101f20710040b09080330c001cf111f0504016908012f02bb432eac02eb018006022f02bb2eef02eb255b42070101e01e01050438060101e01f020501fe0105040830060101c03e01050418060101c03e01050c050201c03f020501fe0105040810060134ae010433a5018903100f1e06000180010102bb01f830f603040e0f02053604021b610e012d33ad01fc0c0344060433af01fc0c0f384c06031c0440030103f0010220010304023e030134af01ff12160402200103040838030120010304100202020e020208083003014001020420020136d703221d031e0601018633ac28083820011a08012f85028b01c7182009081308011010020101cf102003060f060202a13e3a7a0e0c0601202004030134885828086c0403070104ac010201c03f1468040233c20180550b1f09083108026003031903061a031c0902038d02420418050236d7251d0e040301c03f0306081106024001032002021d04003286010231dd01022d31db0180030130861001a12f1c060604740901308601e01c06010d060231a24206081006060870090101e01c030306381c0700,502) else (0x35af010734b07d0207359815019b0306048931a2070e0327602003060a030180403f05040401807f020601c03f0302040503028a6060450308060232ac0180403f0a050335aa08380180040501c10e300505050301c03f0604040332e15201ff050c313942040107100c010180403f0504090f0701019d319101804044040c0c080130851c02d85b570503702f85028b556b3f18070232d4018018071110200f080201c10e3005050e060235ad7c07122603070707090a0132ac0180403f0908090708011801b70a062003150306200a00018001013281080872040132c51c02cc01934c05015b33c5086d040335d81e3847040333dd2219100f09012608031e0240030120010302043c0301200103020838030120010302100202040c0202080830030135ad01930a20220501318a02880206010f5507033e022003012d31ab727e0f090731012f01090f290e0234e8437e0a080d060332e102c90188030535ad01850e0a231f060135f7661f1a0605020204020235b2024037031c23031c0901011a020b1a1b060101ff0608221805024001030208020234e8437e0f040635ab027c040b0a0623080335ad01840c171907060201ff021606260418070101091b1d02010913080132ee10317f050c110701400103021002020808100301202002030102a62ed701eb753b100f11011e09380c020180601f090906290702019d3191018040480810011f0900,524)) else (if page<25 then (0x20202003010180010340021e0301018001034004020202021c03010180010340081803010180010340100202020e0202040c0202080810030130b858681709270a2620110f210c0001f831c010010608061103030b01a90c0102860180600f10063b070101b5328d01800f4011072039090132e8750b3010030c0a071f03060c025f30700504030180601f030204380701018732f304180a08027c08020180601f03020c060201eb01e01f06040332e14c02850e0b601f05010b0a0203db30b201a01e221e060c0e1f0a0401f92f8501eb01e0031c0907030180601f030605030180601f05040401807f020601e01f0302040806020180601f0505073007010180601f060b01022d08011b01eb667a01021c09010e0a022d33e9601f030e06032d01f92fd6026a740c061633111f0c050729100132e90180630c1009080927090131d702da063a1918060431d702e053081028172108010180400b34031e060135ec10102638051c070135f760031c060b12070401b55b33e7600324100b02011b0b0132ac01c708300302021a080135f7630c1009031403060902713191552b400f060432ac018047083505030180403f030204180701018040013e0505060202bf338b21101109050917350a0433b301ff2121361030050401170b0135f7630c10061d02010a110a0130e701a52024291320401f09080f110d020180403f030401c7041c18030e06020180470830050c060235aa01072d34e93f081801a0060430a1028b01c00305702f85028b556b05052ed7028b655b040535af3c403f0404018040033c0905032d34e93f08380180060535b03b450a3003060810200a00,608) else (if page<26 then (0x32936e0c090401400102380102040802013c0102380802020404020140020225040037040c04080703020c640a0136de0d07030403941503180425060101892d32d901f0080741010a0c0b220c0235ba044045040434e04d0190030536e3010603a4010603a00106039d0106039901060395010603900804032120060136d703110403101918080101b532c601801805190e2a03130a0136fe041904060e0601028f2d328b01e0100f030617350c03090d01338d03ca0711132c060202cd3e0503300a0e07022fd30282030e2a410f2120090334a908067211050501b70a020501c0013003045601a801180920070707050a0101c030080703022407000180010101f83197053d027b06016a0101432eac03b3370402328a082f030231e40718050c2d4007010180010320023e0301018001032001032f8501cd01ff140a04060202023c030101800103200802020206020204043803010180010320100202020e0202040c020208083003014331d9025b040232b206020332860104329c020457040232b20e0203328a084f030240400202432eac03ea03032e2ed802df0b0a023b3808033280180817080a262020210a00,434) else (0x2f3290102065050230d61001c02008040c0711015b0b023291186814040232ff0105713290020532d13010018304037132a97a03033381102063040333c6010532a96e0c030301c0300f0302042807000180010103f05002013c1a9802023c1a970202100102080102024002012020020101fe0118092017060140400202780103380810030104b401020180010340010308040c0301041ad00202041acf0202400102100102300802020208020143329235018d04023b1a9602043d1a95043c040201ff050d0f2f050230100202300e02023808020238010308060202019d329b7c0e0302270700432ce70180030136e1050a180623060136e1010603a20106039e0106039b010603970106038f080601212006010180403803055b339301c11b011b0601050c0a012f048530a03835542f070401c0032d0807032607000180010150010135af7c1546040108010204400201202002011801011401010e250200,353)))) else (if page<30 then (if page<28 then (0x4330e570503807051b1424120b0201af14240a0805024001031002060301400103100404290400018731fa100189040133c4010232d40102019d01032d32a90202329301023383010332d5010331e643020201b430a302f5022c05027132a3020430a3039d020433b40c02040180050133bb010332cf40020332ff1020030231ac01c03f03021c0f690801339001c00f210f0366070133c61d020232a020020330c101f007080663060132ee070404063b2662080131c401c335030431ab01cf2911040532ec030c0c092004080a1e600b0131c401b70c240a30060231c401f1070c1c050330d002c42107170504339421070c04071107033288380401050203190c015f0b0132ff1046030233c60103339801030390133d03021d2043030102d3329010043d050302d33290102021093f070101f0080703040602060103023c07015a33a026182f1029070101f0080721040201f00f020501f80703021c20060132ec3f05050710010302134c130c0133ab070977040231fa10100265050233c6224c12040132d7350e72040233b80e6e040e050132cf3010018304022e6f30a901c01f083a07032e319601c01f19290603339701046f32aa20590605014531fa02042f31e030100185050232d201042f32a5047c04280600,473) else (if page<29 then (0x2e237003022d5b34a2160a6821070234af0206066407070206120a0234b96a070708040e0702056b070916022f070135e301032d35b8020302be32f4020431d9018f020334a8080187030334e501045b34b80182030310010308010301e334dd02043485010433d701800601200502021e0202041c020236d30c20030101e334d7060103021c1f08012d33a901f807051c1718080130cb01f00f050418161108014001020810020133cb04080664061018200f0a0133a538065404022d33a901f80721050301f807120f21050201f80106210f12060234a5146a07070c25070334a5146a0721050434b96a07070812170a0802020e020101803d1229070509070133b55a020233cd010332d501047131e67a4004020838020233fd010332d501aa020301b532f2112a0180050333eb4002033010020233ae30500f040234a7112a0180040434a7112a2957060a070233fb010432ca37020302fa21300303019d3390020433de4f0709040230080803012f31bc02fc6b0749060230a402a301af0f211906020230e001ef0830183806711305200c032f34b86b07211711070201852f34bd022d370742080336d70106038d01065001a8071230050336a03707142e05035001af1206200a0707290900,463) else (0x2c1ad802052c1ad70e023e05023c0102301002022c1ad802052c1ad73e020e05020c0402015b01b531c43801800a2e080a0224030f3e0e0201f0030c031f0619030801022d02002fb30390018f030133ab040f0182040132d001022d32a5020245328f01800301030c0c0920020a0222025e0b0101f00c030938050101f00c0321040201f00f020401fc030918200501019d3290040183040232857502050e050134ab0104019d3390020432fa02080b040132857c040a04013592051a40050501349001020187338d02027131e601bd03027131e030100183050201cb2ed803ad700402338f0818630402318001c03f0505170f5112090234b20103019d339702033381010333e351020332910180060c040271329b02043285018008022c0500018001015b34b377030334e57202032f34bd026b10050234dd0182020334e57a02032f34bd027304030808020233a75e020333d70671030401b63383224f0f050333fe070140040110010308023e03010233d70a027a050431d0172945040e01033d090110010308043c030101b432bb0718040301b432c20810040332ee1007295709060333ef070f020705035b32d101f80712060731290900,443))) else (if page<31 then (0x48931e1045c20030607021c028a01c12e1305040180403f03020408070132e15201ff212136103a080232c202116b040b10110102160b02018041023c04032d33ab0801f10608210f0a090201b50c1e250507300700018001010e024003013c0101100103020838030110010302200202081820030101f00c03211d05013001023e021003010c010101fe0126020818060240010302080803013e010201fe01051c2d0502301002020e022f03003390010232d301024332d102024332cf0180030132bf0e28200a18060232d83107070907050d59090101f00e010938050101f00e0121040201f00f020401fe01091820050134ab040f0301338a010432c901044532c7087804023397022051040201c03e010504082e070033d40101018001012e33d301840602066a030308450b0131ba021e7404020c044003013e010132c2140202100103040838030101f0030c03061823070110010304200202081820030101891ac60202018b1ac50202400102300102041002010e010132c9018002022f976e01b60a460a660a092d0a00,399) else (if page<32 then (0x1800103400103018701e332bb0e161a020e080134b96b06030507012b0d0901018001034004020202020c03011001ec030a033406022f33a70196026502030902330a0201b532ee020406020c64080631050b0d01012e2d2d34a02020501917060a0c0135b208061032301e20080201f831ce184f040333fb0104019d32e0020433c637300709050101800103400808030103db2fa002ef0a0e092007111020070c012fa002f40517090c54070234a217092048380a063109002d2e31d902d10e340e2851090101f00f0302043806012f8602d20e5308131c310801338509104011070f112909015b33b301866a0708060433b301866a0906031e070201f00f03021c050231ea1b01db01856b010e07047131e60207029031d00185030702eb32c21303075b01e332c4116b03060531d001856b01020c06040192020b0305028e31a16201a10e113f0a02080b0a01090e0301f00f020501f106080306050301e332d76f043c55060401f00f05030401ff030204040332f37c010e070218070235af7c0f0903150602702f8502d209052a18100910030c08081120100135ad7e0f0918011f07017131e66b0f0918060301f00f090315031d070101f00f06220402702f8502bb255b2f181908011b01db762b4f0f030621090231ff01f00f0702180306170901019e31cf1623087f060201811e213f040201ff030607110f060201ff060a030401ff050407180811070102bd2f32fe050408010906121d0504181010100132f10e061c4e220e12080201b432f10e061c4e1f030f090333856a010e130e01110e09012f86028a019f08191f2907025a2eac028b55018a2009070230e201a404183f0504018041023c030608300800,628) else (0xa350307170b0e070332ee08080511191107090f0a470a0d01712fb203957c040201b430a302f520601c04360800018001014201014001010a010101a50102400102040802010601014040020201c1370721210502780103380802020404020103df010303da010303d6010303d3010303cf010303cb040333040003ad041d03040236d703041e040536d70108038c030919040536da1e04030536d822021d0201090701452d99067a060501595b33c64048090f081d010405320d000180010133be02047704012fa002ba3505050e096f08012fa0018801a708380a0e07052ee902e73f110709071256090131de01f00708061a40070110023e03011004020202023c03011008020202060202040438030102d231da0c290505174827090110200202021e0202041c02020818020201d301fe0108100a0620080101ea01807f0603081f07012fa002ba0c29030205175f0902404002027131e67a03033392023b030333983702032f8a02c930080c33060301ca2fce01fb070d2806031030020231f201d429020c0c24070231d802ca0f063b381720080234ac0c2905051748070335aa1030030534a21729482117100701018a210f310400,441))))) else (if page<38 then (if page<35 then (if page<34 then (0x400102080102780602030133ad02820b062a0a370711300a0201b533a9771030050434a20f01072969060334a2100729571220070233ab018d6b07210f11070202bd019e31d0152a0908180709270918080e0201805f100c030137070004b1010133b601023388010232cb01024332c902024332c70202019d329b02023383010371010431e6350202019d329704018004017132c30408780501338a010433b404080276050101b430bd02ca3b030271070101c0380601050c70070132f91b1e0a071063070101c0380601051c060231b601c3390212050301c0380711040301c03e020601f80601050c050302bb0e31030601c80f2c0707070310080231b601f51209040431b601f5150305318a01f8100206010f60080131b601c03828015f060101b12a070e03100603101a070707030d070408102b071105060198083b070e030607030e520b0101c0380601052b060201c03b03011c14060201a33f070710050302b803152a040501cb38071704041e21070704053f070304090712070201b7182906012106037a01c0043b0a080f0f080201c038072808050201c038072e020502090206050b1f0a0707090502110d032e213e0801b6030702151906040401090107080805090151170101b52d31a402a4400a070721010e02410d0171329b4b35040133f501fe01050c1016061c280a0101f8060121040201f807020401fe011110200501010d1806130505070a10560b02070f02270302050707220a030a35030205051219470a360b00,558) else (0x1f80711010f05025b32cf01f807110e02210801080103022002021010020201f80711070a050201f8030421040301f807111001200601368036110b1f050134b201802202490b0c1c0803039803041f0404039807051a02041d07015b32cf01f80708171107022d33a901f803052f33a9019202640721070301ff050d0f0f12060135ad01850e2a0402018d1210301907112708022e121058111f06022d33a50601f90608131d08022f85028b01c0031c041c070234a20f0e23482106032d33a901ff03052f33ab018d720819060334a20f31480f12060334a217294804052d33a901f80711050433d801857a080905042f33ab01f8030734b96a070f0405019907070804052f33ab01ff08070210070334a5146a07130e060301e332cf018078180e0217080234ad01807e1514050335ad01930a0a1605023485018006731e0c14070234b96a070f120f060301ff081a0e080a0601612601a61a1905020201070c0407590e025b2e34a1162a110710202118090c017132f24c0302400103083802023e0208030134e8437e06040501fe0105090a29060201fe010e0a09050335ab02116b040b0d0620090235aa2020500a0c1d070201fe0111170811060235ab02116b0f040f110f070a0135aa103048040536d802041e1d0205070101ff020c0a2c050204010235901b027c0e050534b96b020b0135060301b55b34c80216062507032e35ab027c040635aa404107040536d701061e1f05035934d202116b0708161a030201040d01067e7b06110703041c0403370c00,568)) else (if page<36 then (0x2b11801880f0210060201f807050d040332fa01f807080a050301d201ff050c010f060234b96a070807040e070201ff030e030d05022f8602e072081009060233846b07081705035b32cf7a027c071107042f5a34c9070f020e070334c90711010d0220070101f807050c111f060101f807030e131d060101990707080120060234860188056b07051c070301f807140d0f11060134a20f0e03206917090801039a02060105080404080414080c01010605060709061a06090101b630871c0382480304110f1d0103380d0003af01023808020206020180030140010308047c030102a3140d21070772070140010308100202040c700301029c07050c310707056d09010f02a0080205181e05130b620b0140010308010302200202041c02021010600301348d402056040233a538020332fc5110030332fc5a070654050102a620202108060150080132f102040d234806022e2d34a220204149070101b633c906067b050201b72d33e810560503060240030134b306090840191633080132f102047818050235ad027c071131060108010302103003012d34b96b060807042f080135aa01062d34b1771030050435aa202048040335ad01062d34b17a027c07060301f902042104022d35a402052f34bd0265060819070234ab086521040334b3066a030533a73d0b070f12060201f80106111021370700,505) else (if page<37 then (0x7e010302024003013001012f02bb2eef02eb01802506010401030220020231b2018d0208260620070101cd01fe01020c13070b11090101fe011110031a06070134e46a02140505013c01023e0204030101fe0102071820060201fe011110031d03070102010132e102ca20081c0c1007110107071e0d032f33ff018406720311111f090201b331ab72027c0f103131021c0b045b32c90201fd02071523080332e102ca2008281007110107071e1d0d035b30fd02c9170971171b02013b0b00338901022d338702022d338501800301019d329002080b1161070101d001fc020141050101807c03030301807e020401fc020121040201807f06081320060135af027a0212060a0219070a0133832b0180030233ac01043381067a030232fb4071060401019d329b096c02053a07000180010171329b0e2f4005013c010135aa08385632050108100202020e30030108200202021e2003015a318c224048050240400202380802010180020603010439020035af7c07030e050201f80703020c30060132fe20044d07142d070134c907050c070722070130d002b118394f21060201f80703021c050201f807061b040230fd02b11809060188060330fd02b1180f72070f07032f35a30703050706035b30fd02b11801910612070201f80705030401ff03020c040301ff060b030333ab018e6a070a071020380900,506) else (0x2043c030103f001020404380301040c0202080830030133ad01fe061329430603041c020208180202101020030130a103a20266040240400202023e023f0400592dd90180030101fe0105040830060101fe01090b2d050101fe01050418050201fe01050c040301fe0109030401ff05040810050201fe0114030335ad7d080e040335ad01880b0d2005010601f8010612050406080a09061a060101fe0111150219060101fe01020f130c113e080031ae01c03e0101820501018001015a3291041040050104023e0301380101020e3003015b31d902c91771030c2d080132df02ce0183030e2b06011010200301404002023c040201702f8502e001aa0403018001034002023d04002f33ff0184067203030e080201fc0303060830060101fc0303090c29060101fc0303011d050201fc03030618050201fc0309030401ff03060810050233a7018a08010564030506080e0b0201fc030c0c0920060101fc01020918011f070135af01910f0719050136d701020702191d023c0900348301012f850102432eac049003012eef02f001a003010180010132cf301076040132ff10086e040132ff102003022eef02ea40105605017132c650030131b001d9070907030c0a4c09017c04403b0400,461)))) else (if page<41 then (if page<39 then (0x2f32ff0202019d3291020231fb010231e60103318c2b0180030131b7057b030133ac067a030101c03f020601df200302040870070131fb146c0301030306082b0306070301c03f030204050301fd0f0729050202180802030306082b030717080232ee03040e3b050301f103122a11050301c03f030e040302a4070f1019070a0703030603052b05052d3001c00f0504270908042f30ff01c044040501c03f05030501ff030204040402a4161019070208070306051c170a050426019a2619070201071009020301050a0e1b07070401fd16290502110960080134a2070e221917060233cb080202030306082b031e07080202a4161019070a150259090130f301f9261907050501991629050202180f080230fe01c03f1c080c060232ee152a1107100851080132ec30140c0718034e08015d01c0112e090810164a090131ad01d00a0e040501d0030e030601c02619070307070306180a0231d20201be02201f060332ec490e101148060102e608080511190a0707090f0b0330a202d308030619030b0a470a0101ff030204083006013291552b03013384010331e6010306018a020201b534a2070e22194f07020e430f3804020e034f0830050201b532ee15231810082017090273080f21040101ff03020418050201ff03020c040301ff0306030401ff0504081020060134e40565021405010e5219180711100701018934a21533081708141c1809400c000180010132e15201f807141c12783f0900,543) else (if page<40 then (0x35b2185f04040202023c030133af02910a441c08060202060202040438030131d2403302330501019e5b318b224018060234a50477100402020e0202040c0202080802025b2d33e0450183030507022d33ab02062d33a901ff03020330070135af7c070e040235af01052ff602cf7c0c092a060101ff03050c2405016a200202021e0202041c02020818020231d702cb0f0673050331d802ca0f0652211707021010020202ca0709053a18290f20090135af7c0d17040201fc0309081005020389030b0602040a070201fc0311030401ff040d07091b060101ff0c0c0a040201ff110704061a0601019c2ee902fd09202048070235af7d0c120818060134a70c066a04042f31bc02e70f063b072108062f01b530bd02c6330807090711010707210e0201b533a97c018304045c32fc01857304052f34a3152d023c0707042d33a901f9030533d801857406040435ab027e05040401fb0411030301f807050c04032f33ab01f8070a071007020199070f02020e060234a7126a07070e0c070232fb02b00f060a3137180803018d7206120917060101ff05030911050201a00f02070a050234ad01800184010b100716080103880c11030d13060135af018912140c050101b430a402e07218050333d85101930418050233846e041f11050201f708061b0708060133ef070f02101106410800048a0101338301022d33810180400400,514) else (0x100e020231cf01e35d3d040318010308080202180103080103020602470400018060100e010504460800018001012d31f102bc0324293b24080134b9063107440502100102080102042002010b040c04110501200102080102041002016020020270010310100202100802027c01031c01030c0408030101800206030110100202100c020218010308080202180103080103040404030101d127020301e0100804030501200103100103080202450400070708120f1907051d430a01018060100c030306070101d70a0f09040301d7091001080605070101e01008070302440700038a01800201019e31cf1623087f060140027e03014004020202027c030140080202020678030140100202020e0202040c0202080870030140200202021e0202041c0202081802021010600301140d021518101207020e01cf22050405050401460a012d018834a50477050233d410644004015b34b60864023e410700,350))) else (if page<42 then (0x31d101fb073509570603180802022eea01ce7c73222c02070233d413018603035b34d002045b34ce1f0303348e070110040102d32e901b02e05b28100f080101f80712060a050220010308020e03013680361c0d040120010308040c03011b02d10189030330891b5101f94050060331fa01e30d501d200602081802021b02d10199030310100202100103080808030120010310020603012001031004020202020449040033d2010233a701022f33a50180030133a106122a6f050101b533950140040201b5339301053b050233a1063c1e51050132f91b213f040232f91b322e0402338c08402130050101f0080703040602060103021c0701124026131805010b060140390612070101e0180703040612060103020c070131fe01e0030d500126100909013386204039060501018a308d02d0072a10050a0306013b0c0233fc054039040301e0100f0302044807000180010110010208010202200201200102080102021002016020020270010310100202100802027e02080301018001032001031004040301101002470400,398) else (if page<43 then (0x30b71b02d12908050201e10f070503047d070102c50f080403057c07012d31cf01e0100c06060301e0100c03030678070101e00b060b0309294f080131fc01e10a44040331fa0201de100216270c0802121b033004084507012d31cf4001a01c0606181c440a0101e0100c03033e060201e41b020502850808080403053c080231fa0201de10021606030201de10020d050401e0100c0309050301e0100f030501e01c020601f00c03030638060201e7090c03041c21070202af0c0a0c03091f1940090102c5080403053d060201e0100f09393f06010f0c031d100f0505080230e21b018301dd03100f41013b0a01181b03d12e040101f00c03091805011802ec019a14040101e01c0303060806012d33ba100183040233fa010433cd027e024c050001800101181b02d1018d22050120010120010204010202100201602004030101f00c03030160200202700103101002020c0202030101f00e020201fc02014b0400018001012d35a8020334e501045b34b8720303432f1003022d35b0020334e57a02032f34bd027304030808020201e333d7060180040333f60f0203038c07080120050133c8160a08711f060110010308021e030110010308041c0301101010490400,454) else (0x33cf01022d33cd0180030101e0100e0105047807010b0d06010701093048090101e0100e01053c060231cf01e30d18040331a902af100414050331f801e0100e0a050301e0100e0109050301ed060b010207060301e0100f030501e01e020601f00e0105043806020f03060a0e01051a22400a0101cf0e10110144060202bf080601073d3d070101f00e01054102060230e21b018301dd03100f41080333bc061103080e01050416100f0901390a0101f00e010918050101e01e010504084e070003b20102039a010202fd0102101002021c01030c040180030110027e0301200103100103040878030101cb04111c03094707012001031001030440020208384003012e52020201ad4f032e04010c0420030110010304081803016001031010020233af01fc0f0c295b06031c041003015b34a70c76011d0f070120010304020e030120010304080803012d31cd01e010143c1d200802600103041c020210100202700103100103040c0403012001031002024d0400181b02d101ae040133fa010233d101022d33cf01804c0400,398))))))) else (if page<66 then (if page<55 then (if page<49 then (if page<46 then (if page<45 then (0x397010403930104180402621805035d33e701800604025407000180010130b71b02d12e5b050230b71b02fd540920060110021e03011004020202021c03011008020202060202040418030133a30467030233f83e2f030231cf01e322380a260602602002021b02d1018903035b31dd01e0100f0a060431d501e0100f410116070310101003010180010320020e0301181b03d11d0402018001032004020202020c030101800103200802020206020204040851040001f00f0302041806012f8502d20e031f080a0e100910041b110e010180601f0302040850080003af0102101002021e01030e020180030120010310047c0301200103100103020878030120010310010302404003010e022003011001030208180301600103101002021e0210030120010302040c03012001030208080301600103021e020210100202700103100103020e024f040004b1010133f801804e0300,342) else (0x80103021010030135ad7e06010b0d0a07011801021e020803010401011e0102180802020602570300349c01022d33f302022d33f10180030135cd69020235c838020335e818361c040101e333cf01800e14050101f806011110050132f37c150a0b05015b34cc1c040756060001800101080102042002011e01011010020135aa0838560a0c06011801021c04080301060101018219d60209018219d52002085806021e09021c010233c801890d120402180802020404020102550200349e01022d33f502022d33f3018003012d33e8086124050104030b0103120601039c0105039801050394010503910105038d01050388040311100501359c01022d34f102023499018502022f33ce180801830502349e01045b33f302042f33f1027e04022f319702b10d0102070702070f43300d0201e134e40f0302329401e01f0908032d013f0a0a0235c601035b34ef02035b34ed020302e015027a040303a6010403a30104039e0104039b180402540500,368)) else (if page<47 then (0x32e102c9087f0618060135af7c06030301fc03030e10050135af7c150f5c05002d34ee02012f850102432eac03f00301018001012eef039060030130a302da40084e05012f33ce20403e05017c04020202022003011801011c01021e020403011e01021c04020202025b0300022d5a34c704022d349d02022d349b02022d34990180030101d001fc020401807c02012105012f35831e621e050102e0150261190501022d358918740c06012d43328f0629110709070f0307070f090710012f349502042f3493067a065a06000180010108021e03010804020202021c030108100202020e0202040c10030101b52eef0383303705026020020234817a020301b52eef03b31f040308180803010180010320020603011c03ed0202018001032004020202020403015b33e7671f04025b34ce020433f61807015905002d2ec5018003012f8602b2771039050133832e23571905012d5b34a22068040b1208012e2360030201f807030e1005012f2ec1047c040232f3710b071d045807000180010106022003011c01d201f906051d06011c570200,403) else (if page<48 then (0x3010d0b03020c070301e01f0306040401e01f05030501ff030204083006020705050806052407021404060b0708214008015b31e901e01f09040430013f0a0102ad0c130903080c243d090101e01f06030835060246019a1f07020902131a050a0201e01f03060833023b08015b33ed014039050102a80e1109040430093709011503020401070a260a360a0101e01f0903082d0f31080101ff03063803020a02022d0a015b31e920281001971009201803040e2b0e010703090804291807020505073106112807015b33ca2304120c180712090201a001901f090f19100f08035001901f090f1913020a0a270b0134c20103135a26030130fc02d30e0a6818060134c201035d33e76d030234f00667030234c45a1313040132eb0e3249040301ff0302040810060134c45a1b0b040135a90f0829490602060a090106045a1c040435c00a6e080402046008000180010102041c0301040418030102100202040c02020808100301602002022d01cb31f80f0b1e07030f090401cd30b201e01e0a050a080803021e020202d331e52a02083b0417025f0a0001fe01050408105e07000180010159328101a30455030c1420090104021e030104080202020618030104100202020e02020808100301602002022d01f9308601e01c0c06052d31ff01e01c0309031408032d01f931e1280305090b0803041c0403011c03eb0202018001032001035b01f92f8503ce1c02025d0800,531) else (0x5b34bf7a030334b90140310e050303a6010403a20104039f0104039b0104039701040393010434b9780204080402720805035d34b10c740604026408000386010202ea0180020120027e03012004020202027c03012008020202060202040478030120100202020e0202040c02020808700301023e0202043c02020838020210304003016c01d00b08090304020734330b0131d802d9060a3117083008012a01b607090f05061f090f0a0202e022022a0d090602018304281001a103100f0d1c03040908012610012d018834a5047720060102021c030135ab027b08040202060202040418030130a402d11e1b050408101f100a022f8502cd02030e221907090807110f0d02020e0202040c0202080810030134b87b020234b8010402cb1502040f0673080f0501048931e1043d0403028e33ac04402d150a070108650a17096106001c03ea020134c001022d349702022d349502025b33e902025b33e70202338f010234af01035d33d413018004012905110179050101e01f030204087007015b33ef02045b33ed011069050101e01f03020438060201e01f03020c3040600800,418)))) else (if page<52 then (if page<50 then (0x38c070107016906006f2ee50202592ee3018068040001b733d4018c03010180010106021003010c01015b33d90180030234a9080672080906010801020e020803010401010e01020808020206026703005935bb02012d01b634e1030101e333d4018d030134e601022d34bd02022d34bb018003015b34b20701206306010d6e08030234ab0e6f060f05012d32ab01ff101117500407090103ac31d90e720e05022f35aa020434b971040b046606000180010101e333dd01403113060133da01fc06021c20470702080102041002010e0101048931c5080854080c07012d31ab01f00f0a0631331009020801020c040803010601016f19e802077119e7086806020e07020c010208080202040402010265020034e801022d34bf02022d34bd018003012d34b640310a0e060103860d01020b0501339e427d06040135e601022d35bd02022d35bb020234dd018d02023384018502022f34bd02042f34bb027e04022f34b00840430502318b075e20040231d901801203023485010333df010433d40901800402640600,393) else (if page<51 then (0x5b34b1020201e333d7018003015b34b9014039050131d70e2a0a171a16070132eb0e1220490502052a0a39020408070101b732eb404906027007000180010102040c0301040408030101e32d33ba02402e0602020e026f04000180010104020e0301040802020206080301040c0403011002026d04003481010133d30101019d32e6020132d001012f34b0018803010180010133d010205e04017132a30241040132ff10083e040133e3010232c620020133e8010204b431f01b0301100101080101040101026b02005935b702012d34e702022d34e502022d34e30180030134b10107018934af0801403106080801358a010434e101042f34df02042f34dd02042d358b02067a05025d34b701202039060234a908067204035d31f102be0801403108080234b108012057050334b10801710602066a0800018001012e34b7112307070907120e100b0108020e03010804020202020c030101e532fa2b5704022d35aa02032d35a802032f34bd026b04030808080301100206030110040202020204690400,389) else (0x34a301021211051e1b01230a01338701f80d124821060134a30e08120f12070721100a0132b101980102120a200325090301e3328601e70121180712080234ff0d12291807050d0f090134a30312110614041e20060a0132a702912a4504022d35be020634b8010633de2a0a3902047807000180010132c401b11e01c0171810120e09020206027704000180010134fe023e030234fe10304c04012f358306750805010402060301040102023e3c020402040701080202750400432fc9018003015b2fab067a0674060035db010135d9010135ad010134ff010134d6010101e301025b01022d34d4020133fc0101018001012f34b8780301018933e17303012e35a267030103dd2ed803914604010801010401010273020001e134d50201358d01022d358b02022d35890180030102983f0402142404081e09012f3583018003023585067a030232cd02b00e0a0707041e4009022d34ba40310402338101fc0608064f21070334fd0106050911033c021d0a0301f92f8502cb0309093b0710090633e401990309093308070907080a0b04067210000180010102020c030132ad181b02ff4b080602020602020404020235b07a0602087106002d34e102022d34df02025b010334b30180700300,461))) else (if page<53 then (0x1e0100e0109050131be010203a7010203a30102039f0102039b010203970102039304020101c020100f040201c02018030301c030020401e0100807030501020d23080709020302110201860c00018001012d35ab066d0a0181060030810180020131d302040539040e280180090001807f020035ad01022d35ab01807e04000180010101ff413b027d050035af01022d35ad018003012d33ad01fc0c092f060233af01fc0d261140060133af01fc0d024431060130a402d20e2a111024070133af01fc0d12251f210701338702a40d261f131f0701338f029c0d262d07030e0c090135d8010435ab027e027c05000384010202ec010202cf01020202018003010240400301018119d60205018319d504027c0406017c01030202027b040001fc020121600501181b02ff52040101fc020141040201fc03020401fe01212040050102ff330d103505011b6b01e01f05043813137a0a00018001011c03c908030102020479040035b00102358701022d3585020234ab0102018934a90180030101b633cf067a040101e3319702b00a02030732080233b2010632ab01f80d1b040332a601fd0c03071220070232822901f80a1c02021e40090134a3030a03181c040c34780a00,454) else (if page<54 then (0x319601e704050807060301f107030421050201c0310e051c0502162a01a016080602020108040b07170e040a3505040107070901170a022202af11010f3f06031001b01020010e1007035b02a52ed701b3019f1f06052ed7019a01b807183a06045b32af01b70723170707030703021a040803020c0e021e1a070502840e1122040602d7021e0218050501b5338310110f02080703060502110d0201e11707050c050201e019060533050330a201b101dc1d04040f061c030601af121f03052f8501bb019f2404062f8501bb01c0031d05051b2702b903081b018a01d61111050601c10602062f8501bb01c3041905052eea1b516a018f1030110805018d0401a229040d100f0803141104080703090c080302ca4603071001030b0803308d02d70208319501cf0a201005050a01b60a20030d050a08031612170307071007080401d12804030904030808031001d010080a0706032e07090b020f05050f08071b08080806080c02319601f00807180207070211190e0703060111080312200601060b06035602eb0e0109100604029f1e170b180601020708060b0205170303010d040101870900359a010133e6010103ac318b65030101e0100807040201e0100e030301f008060141050101c0300807040201c0380601210501038215020101c0201807040201c0201e030301c038020401e01806011105013f0505071001091008011c110803052d34da1207070906031e190703060f0b070102f9080703020c08070202df100e0109060a070101c020100f040201c0201e010901860600,576) else (0x802a9092a190b04070302ca460307110303070331e80e0209060f021d080401ae112a070904010208031a1f050108050202d307060b1719071107090202e02902030517030403050a0b0138010201c03806010523060220200202180102300103101002020801023e01031e01030e0208030101c0200717011106020b029d07050c140e0a04060c02080e0e020e2306070b05021e190713040302b62611070c040308080201af181910040401c02007090f05030c2808030507080703200b020702b63707040507030503070a0101c9040b18090f03010609013801a81b04050330070301c020020501af18191004041c140c0309040f07030c018f20310b05030c08030289083007080505070104010102c9100f110807100f03090102b30806015e05023e0102221ab60203221ab50203202002021e0102300103101002020e01022d1ac602042f1ac5040c0402380103180103080802020602020101b7010901a70802040c040b07030401dc02082f01b1040c01060807032d2f2d31ff01e010060530e31b018301dd030e060601c1030b020807060301e01008010641060201b728080a0e05037501a8070708021007050106120f28050401910e0121160a06042d32fb01c0300807210101870900,465))))) else (if page<60 then (if page<57 then (if page<56 then (0x1b718290601051c070201b001c33c03044902b304022d0e060301b001c03f0509050301f9070f02101a070707130a02029e152c070e040f070218070804111f06031f0804111b05040804240804030f07010185019f07183a0504019f2237030407111335040407050a21040501b201bf1029040401c02018030401e10e090705050202a937040c0c0703020d090101e010090604031b01830401ca22040807040401ec0405030338070202aa0e3a080403029e18290e011e060232c503020c1005042d01e332be071f022f07032fd81b4f01fd020903090c20130b0301c0013707040301f10a0418040202ac03300f09050330e31b02d20e1111190703150a0202bc010838019f091004063801a807090f05053801ab0d0b04191007030f05230305190f20030433ab04060e040401b201ae030e110506190f020610090603060d0b041907090f070201c31a0a18040301c0200709010e0602028809100f19130603019f1034100403019f241d0305043401ac0c04040719100904018d01a63003070907030c09022d02e303180404038907030e0901030b08020c0804030c0a1507030a01b60d040f0a10050a0902510291100f30050301af121f17040302d9082003050f06130f19050508060a201110060430fe02d209050b06110917090502e120020602e0030e020f1108070602ca03050e111a0907080601b2019b1311190b060709070a0302ca3f0502030710010609030185019f07180439060401d70a1a04080a01870700,554) else (0x60220030102ba0503071e23060234a307070404060c0f12110a022d32f901df030508020e0208071907031f0a0101c0300807051d060102ba1509011127060201b001c33203040c12200a180502010c15270e0a060201c0350a050c07060201c00f1107170118070101c020020501c007191e01051307010708061b073006025b319702bc0c0c02020f080401ff0a0e0a07052b0702019f180c1428050207080622081117070202d108061230050334a20f061111081107080301f107030410050201f10707050b050201c80718013905036001980711103806030185019f071804360603019f2435030330fe5a028006030e020f2909036001980711102006041c0c110c180503019f30020501b718020501cf1811030501c00f1203041e01a2013707170603070806030e2a10070301b00718310404019801a618022f050402c9310e030402bf0611020f0811070502fa010602ee0106100f12030633941702080406380707070404121e0307020509070301b718240507050201b7182903040609060b1e050401c227200117010607020a07070507040602319802c611110826060302b81f020f08071f070302b81f020f0f1a05020802041724030112060130010220200202100102380103180802023e01031e010306021003010711010f1a07051c0f01870a00,490)) else (if page<58 then (0x31d527074d40018f21090f0702130c0a0e030283111e0f01090509080131b713172403010306080901019f2808210404019f1031030501c00106020b01091820060501c31d100f040301c30429030c05030401ab02020829060602d40420030602ec01070291040c040b050301d6070d130a150a070302f40403090403080306090101c020100f04031907100502050305080201c0201f030401c030020501e0100f03042c0b05030c05040c141c0309030302040901210612060e050201c0300f0603050101a701073011031c070202cb07111017110709160902318e0d1a0a0e0a0e070201880a00018419d40201018419d3020110100202180103080802021e01032419d202052419d1041c04030e010306024003015501d6010709090f070301e0100807053d060102a40b071e12050202aa110601210f30070101cf10190601052b070102b6010702af050901211728070101f709190f0818060202bd1008071905032001c01807051406032d32fb01df03052d34ad08071e050501c31c1108040331c401b60a1f040508020e02080712070433f4070e11111101070709022601ca0f071008071b0509022d32f901b7390b0422070120010201e0100f051d05023010020238010308080202221ab60203221ab502033e01030e022001870400,482) else (if page<59 then (0x401d10b100f050301cf14100c04030198070812040501e0100807040301e70c08030401e010090204050301b1040c040803033e080101e010080705050201e0100f030401e018020501f0080703023c0601060b100f030e30070101f92f851b02b205050903100f11022e0d01018101d0140d2f0502061b0f031d050231f002d6020807110f070202a501075001a8071110050407140d2804030291010f0807190603019d30a901c0290502080703018801b60802310504019f082112070721070101a708120807031f1f080108062a030401b7280818040301c0010507060b380404060b10030503110d280404061b0f190404040309040b031607042d34a10721210707031e090101c030080705050201c0300f030401f0080703021c0601182703020c07050418090101d9080106050913070132d801e00e0b06052b070201e1061206031d06035001af12062011071008020198019f05020a0e112908031b6b1801ce120703021303260b03028f432eac01b301c0200604019801a60a0e02080711180903432eac01b301c020011707110901321404030a04100701050304030e0504029c0312131c041f070301a201b20e310e030d070301c0010507061b3804041807080429050434a3070708021021170804029c3f030e1007060301d72404030302e9600301030e060138060107070310010d090101c020180705050201c0201f030401e0180703020c060101e007090f040401b1040c040b03350702019101ac142803050f0901880900,559) else (0x1e130f6028f210807020f080202bb010602ac07300908050202be1e190303028918070514050301e130be02e81108071f070107062a030502c91f1907040301cd022e02080205031c090102b82b0c091b050102c9300205080403210406090c0318090c0807051a0a011a02b118270405018b01c007111017110709160a0102bc1d3807040201e9201803040f060101051923040c020c0105040c0c0102d9010601e9010601c52018030402fa0e0907050a060102b329070920050202d9081808100708070801070c02ab08010526040a0406180c0202ca0711101a011d010909032d02df041a01030608080202b329030d120207050304018a0b0010100202180103080840030108023e03012001031001030804020202023c030120200202380820030108021e03014001030804020202021c03011030020220100202380810030140020e03014004020202020c030108380202202002022001030818020230010310100202300103100808030102b30806011f2018070201c02010080705012002060301400103200402020202040301019710102026020189070002b20b100f033e01880700,424)))) else (if page<63 then (if page<61 then (0x2c0010602bd010602b8010602b5010602b0300c030918060101c007191c03050201ae0201e01505020111080101c0201c03040d3807030603030e080103121e2d040401c020020501c11f1c0309050201c0201f030401e01c03030608060101c020010f010e05070101c007190718050301c020100f040301e0070907080302018c080033e10101019d32c6020132b0010101fc02017004016001014001010105041802011d330801300101240101220101019f1e2a030301bd0327030334a307180a20180602019f1e301214050101bb05201f0402019f340205061d1e01021206011001010105041b2418060301be40020401e0071701060e060102bc23081601070d070101e01e01090b050101c0201f09090501019f10410303019f1031030401c020020401c7010501af1819100f050234c12a071001020c070201cf0828080706060104010102018b020002bb0729070927060113029d0e0107021807052d01f00f0901170313080313029d0e01071d040f0a260a0102b329040f04022101fd020903070e200e240a0102ba2902080b050202c7010502c2010502bf010502ba010502b7010502b3300c0222018a0600,435) else (if page<62 then (0x1b001f0020601e0100e01050438070102b20e33030502c3010602be010602bb010602b6010602b2010602af30020502b80a290e010918070101c0201e01050c060101c02002050183019f0d1e161e010908022d02bf043a010306070201c0201f030401c03e020501e01e010504080601141d0b05030c03018e0800101002021b02d1092004031c01030c0440030120010310023e030120010310010304080202020638030170018c030c060a312308014001021001020420020101c00b10081c05010818020110300202201002023c0410030101c020100f040101bb0c2406040240010320010302b13c060510050304020e0301400802020206080301043c020220200202201c020230100202300103100103040c020202bf0409131112050504090101a11f3c030201c0201c030201c030020301e010020301e7090c030401400103200103100202018d04007e01e0110b0309060201e0100c03030638070102c5300c030918018c0700,364) else (0x2eea1b02e003100f1907090f0a0140010320020e0301400103200402021c0308042905031c030809081c030c080101d70907110f0a10050a090101e71803022b050201c00f300302041f070201fb04030d040232af0103400103200802020206020204010301ae0201db120f0104070202ed060a0303050231f20197019b050e03080105020f0b06011c0f0301c020190602080601328302ec12020705060101b71811180705030191080001e0100f03023c060101e0100f0306050201e0100f05040301e01f020501f00f03020438060101c0300f03021c060101c0300f0306050201c0300f05040301c03f020501f00f03020418060102ea32f91b3711050101c0201f03020c060101c0201f09040201c03f020501e01f0302040806011c0103071101020408031c0407110303010306090102e0100c03030604019008001e01030e0240030120010310010302043c03012008380301400102100102022002010818020140010320010302040c030120080202040408030120200202201e020230010310100202300103100e02030101c020100e01018f060001e015020701053c070101b001e01e01050438018e0800,433))) else (if page<64 then (0x524201bd030e3111100101950a0002bc010602b9010602b4010602b1010602ad010602a81804031130060102b9370414040202bd010602b8010602b4010602b1010602ad010602a83804060e1006016a4402019a1f0504081103021a0c0301bb14200d0309060101c020020501cf111c03030606010284010601c80e113a0705060101c02018070302019407001b02cc020c04031b02d10920040210010301f00f03020310060202b8050a100840060120010310023e03012001031004020202023c030102ee050a1008053b070120010310080202020602020404380301050407200302042708012020020232fd0103018731fa0203301020030101f0030c091b1d1f070140010310021e030101f00f03060734060201f0030c091f1c060240010310041c030107140d0f0818060240010310080202071101061805042f8502d307060b171907080202060202040418030102b10d02082019170701062219070315060131ef400202103002022f85038a020320200202200103101010030101f92eea1b02d20e221907090f01910b00,400) else (if page<65 then (0x40010308100202040c1003012020020233b50103200103081802023e02080301400103200103020404030120200202201e020238080202380103180602030101a33d020401c0201806010197060002ba010602b7010602b2010602af010602aa010602a718020507030e0a06011107020b02a60417060402040e300a0101050418060111082809014201b607031e1a0711080201c0380601050c0602080708012b07050903100a0102b30428070e03010f080102a7050901070801112008080b0101050c0d23050501c0201e010504060102b70318071105030f02ab041404060b032d09020711133507050202cb281703210503221a02010306120102040301960c0060010108010204400201103002012801012401011e01011001013801023c0408030140010304020603013c0102380802020404020102c841020302dd010402d9010402d4010402d1010402cd010402c83804030202c833060303050140010308020201950400,361) else (0x349101031808020233d01f020302b7071803035b33e6020402ab11070140050120010308023e030120010308043c030101f80703052805023499010320010308010334c601045b33ef020401b53393020402be010502af1801100402020e0202040c30030132d801e00e0a07052b070101fb04031520050201ff030528082806014001020820020102b007070a0e23060201f807051d200502021e02010201f6020104180b150b1d0a0101f92f85019a01b80e130f20080203040e220818060210010202ca0f0622190710070101c01f1907030d060131ef400202083802022f85038a0203202002022018020233ab1010080401400103200206030131d902cd041820240602018b0201c03d0502040602110a02400103200404030101b90720030401c01907190602060101bb061f1f03010199070001e0180703023c060101e0180711040201e01f020501f80703020c30060102b93807030e10060102ae37041408050201c0201f030204019807002001020801020240020110300201380820030140010308041c01970400,397)))))) else (if page<77 then (if page<71 then (if page<68 then (if page<67 then (0x3ac01022001030202019d030001e01c03030638060101e01c03030e050201e01c0309040301e01f020501fc0303060830060102a8010602a53c03030e1006012eae0103432eac03ad02019c05006d01fe0160040120010201fc031111040201fc030c0c0a0502040102024002015b33ec04033b050110010202af1c020930050101fe01091b040301fe01180c1d230601400102040102022002010818020101b90719071906060120200202201c020201fe01144a04033e01031e0204030101b001c01b21040201b001c0201c03050120200202201e02022d01fc03090341030907090201fc030a5204033c01031c0402023c01031c0202030101b001c0201e040201b001e0020401c0201c0201019b060003b1010102b6010602b3010602ae010602aa010602a7010602a31c02011130060102b7010602b2010602ae010602aa010602a7010602a33c0205029e241d020109180701221d030608110203019a090001f807030213050202b703040107094807015b31d101f807050c0e4101990900,386) else (0x2a20d130b0402029d01060e110635070120010302100202040c0202080830030101e0110806050429070101e00502170128060102ea2102023e0220030102041c030101fe01060e3405024001030208180301018b01c03f05040811070140010302100202080810030133ab02130d040120200202021e02019f040001e01e01050438060101e01e01050c050201e01e0109040301e01f020501fe0105040830060101c5020c1418050201e31c09080f210601232001de01051a06040216200b0101c03e01050418060101c03e01050c050201c03f020501fe0105040810019e070001fc0309080b050201fc03120a4405011c0440030101fc030c0c093f060102f0010220010304023e03015b33e8040739050101fc0303250402200103040838030101fc03121e040220010304100202020e0202080830030102b11c0308042c060103031e04031127070101ff120a202405014001020420020101ff1216191f050103901e020101f90309020c0c0429080201fc03181028050210100201202004030103120a0704021321080260019c03091f280d070201bb06200304018101c11d03160503019d0800,427)) else (if page<69 then (0x2cd010402c8010402c5010402c1010402bd010402b8380403040140010308020201a5040002bc010602b8010602b5010602b1010602ad010602a80804032120060102b30c090304190c18080102cc010602bc0c041904060e070102b00c0305070c10190c0901010e09181908060301c0300107010605070101b70927090f050301c0300807030201a4070002be32f952030120023e030102023c03011c02f102022008020202060202040438030120100202020e0202040c020208083003012f8502ea0203202020030140021e03014004020202021c030140100202020e0202040c020208081001a1040001e01f03020408300701018b01c31c2003060602018b01c03f0302040602018b01c03f060318060104111017030e06020703021c1703020c0802018b01c03f03051b02da060a20050501c0011f1f05050401c03f02060f06032704060306071808030204080902060e13170a07100701040708012805052d34a6042117030e070909011a02b1010b1f14050202140401a00c001e0240030102f0010220010302043c0301200103020838019f0400,410) else (if page<70 then (0x1004020201c0012f0107030401a9080001f0080703023c060101f0080721040201f00807031e050201f00f020501f80703021c20060101c0300f03020401a807001001020801020240020120200201380810030140010308040c0301400102100102300802020208020130100202300e02023801030808020231990103380103080602030101c03008060101a7060002ba010602b6010602b3010602af010602aa010602a708060121050202a609050a1e0320070102ba0e0118061a09070102a3030e1028050302f506220304061b071904030711101b0d050302b30802022e0807070201b70a2f0b040301c0300803040301a6070034fb01015001010801020440020120010201f00c020301f8040320040101ff110709171c060118010114010101f8010611311206010e010102b00d23100c0501400102380102040802010c1ad802020c1ad702023c0102380802020404020102b4450301a50400,349) else (0x2d34a81003022d34b00203080802025b34aa0f030334aa070803035b34b2020402be010502ab01070140050110010308023e03014519d202034719d1020310010308043c030101e5020809073006012d2f2d31cf01f80706032d32ab01f8010605032d32ab01f8030421060201ff03020c10050201f807140d2f050131d101f8070f12012e07012d34ba02032d34b8020310010308010334b1010502be010502b7010502ab0801200402021e0202041c020201f8070315040301ff03021318050202c007100c20050101f708062a04020c030507150c031808012e30c1028a02280f11070133b301024001020810020101fd070f040e200f070132ab01f807070812210702020e02016f31e0400302083802026f329002033010020233ab0104019d329007090402300808030101f00f062204032e308d02c91f04030c030c180419060201f10711010609171108025001a8070a07012f08080230bb02c91f120707060101f00f0302073606027d19d202037f19d1020340010310020603017d19d202037f19d1020340040401a90400,400)))) else (if page<74 then (if page<72 then (0x208380301100103022002020818200301300102551a820204571a814003033e021003010c010101ff050108040301fe010504053a060240010302080803013e0102301002020e0201af030001f00e010938050101f00e0121040201f00f020401fe010918200501019d3290040f04016f32c30c030101c03e0105040801ae07006f32d202010c044003013e010101fc0303150402100103040838030101fc030903152f060101f00f030618230601100103042002020818200301400102300102041002010e01013c010237199202053919910208360502301002020c04020101f00f0c15071906020703050c1518080308010201ad020001f00c030938050101fc03090731050101f00c020401f9030321040201f00f020401fc03091820050102a1030a0334050202b30a17101010060133ab02080b0401339001026f32a3020201f72eac039d03022f851a02c73c040202d90804020e0226070233b20103019d32970c0201ac050002b007030202084107012d34aa104001a90500,381) else (if page<73 then (0x2b007070a07070220080201f80705130a1f0101b7080003b1010101f806011130050101f8060121040201f807020401fe0111102001b6060042010140010101fc03123804012501f8070315072707010a010140010204080201380802020404020102f7010302f2010302ee010302eb010302e7010302e3040301b3040002c950020110023e03011004020202023c03011008020202060202040438030110200202021e0202041c02020818200301018731ca0203103010030140020e03014004020202020c030102060801b1040001f00f030204050201f00f060338050101f10608050537060101f00f03021c050201f00f061b04025b32b301f1020c09060301f00f0306040301f00f05030401ff030204040302aa010832b301f001020b01070218090201f00f050517050201060809010f082008010c060a14040201ff05040118021d070101f00f062204027601f0060903061f070201f00f0302071c060201f00f0a1806050201f00f0c18041901b00700441a940202441a9302020e024003013c010110083801af0400,398) else (0x401030220020201fc03110b0620060102f520080e04013c01023e02040301040201bb03006d01fc03030301fc0201212005014e0201fc01040d2b0701ba09003c0101020e300301021e02021010200301380802010401b902002501f807030202010732090101f80703020c30060101f80703021c050201f807061b04022d2f2d31cf01f80711070301f80705030401ff03020c040331d101f801060f0210070201f80711030d050203040e030c0406022d32fa01a907070a0e0220090101f90605130a1f060102b007070a0707041e080101f80711070c050201f807031e031d060101f80703022b050202b00703040809060301f10707080405060301f80714041805020b02a50703040810070302b70302020a0e1111080101ff0819030c080901b80800060240030101f80304030e31060108010302103003012d32ab01f80711050332ab01f8070708021007025b31d101f807110e0221080108010302200202101020030101ff140e0e12050101ff06020402040e2a04020106050913170a0701083802023e0208030101fe0105011b20060202040b10061a060201fe01051c0719060201fe0105012a1107070140010302040403014c0401fb030b0a26070309014001020802020102b007070a0e02200101b70900,473))) else (if page<75 then (0x7e01e0100c030306070101e0100807030201c4070002023c0301020602020404380301020e0202040c0202080830030101ff040e2a0401021e0202041c020208180202101020030101fc030315091b060101fb04031e040203040e031017060101dd041e0504080d01c10800038a010101ff0302040830060101ff03020418050201ff03020c040301ff0306030401ff050408102001c0070002043c030102080202040438030102100202040c0202080830030102200202041c0202081802021010200301023e0201bf040001fe0105040830060101fe01050418050201fe01050c040301fe0109030401ff05040810200601010501030e0a061a080101fe01141419050132a401fe01140a0d1601be080004023e0301380101020e300301021e2003013c04020140020201bd040001fc0303060830060101fc03030e0729060101fc0303011d050201fc03030618050201fc0309030401ff03060810050201ff040d030401ff0405080b0520070101fc031216040201fc0303190c1906011401eb0a0a0d03110c01bc09002f850102432eac03900301020240030130010102f02001bb0300,422) else (if page<76 then (0x2ec092003020818020210100202100103080808030120010310020603012001031004020202020401c9040001f0080703021c060101d00d0502080514070101e0180703020c060101e0100f03020401c807001001020801020220020101ed12060a1805012001020801020210020110100202100802021e01030e02080301200103100404030110100202100e020218010308080202180103080103020602030101e01008060101c706001001020801020420020120010208010204100201181b02d129040201d31008080c050110100202100802021c01030c0408030101e00711030201e01008070401200103100206030110100202100c020218010308080202180103080103040404030101e0100c030201e018020301f0080403040120010310010308020201c50400,300) else (0x208080301021e020210100202100103020e0201cf040003b1010101f00e010918050101e01e0105040801ce07000c04200301100103040818030101fc03030e0b140601101002021c0410030120010304020e03012001030408080301041c020210100202100103040c04030101f00f05040118060220010310020201cd0400181b02d12e040101f00c030918050102a4030a070c14060101e01c0303060801cc070020010120010204010202100201101004030101f00c030301101002020c0103020202030101f00e020201fc020101cb040034d301032d34aa1003022d34b202032d34b002030808020234aa0708030302be010502ab01070120050110010308021e030110010308041c030101ff0305101805012d33ce20030210100202180802025b33d01f030302b7071803035b33e8020402af11070110050120010308020e030120010308040c01c90400,335))))) else (if page<82 then (if page<79 then (if page<78 then (0x1f807030e1005015201ff050c010f01d8070006022003011c0101080103021010030101f8071101060a06011801021e020803010401011e010218080202060201d7030001f8060111100501040b040c0401d60600080102042002011e0101101002011801021c040803010601011c010218080202040402010201d5020002b4010502b0010502ac010502a504031110050102b118050604012d33f302025b33ef02035b33ed020302be010402bb010402b6010402b3010402af010402ab18040201d405000390010210021e03011004020202021c030110080202020602020404180301101010030103a0010220020e03012004020202020c0301200802020206020204040801d1040001f00f030204050201f00f06031801d006000e0220030110010302081803011e0210030120010302040c030120080801cf0400,317) else (0x201e5020034a40d01020b050134e601022d34bd02022d34bb02022d5c01b532fa0c05025b34b9020334b1010402be010402ba010402b7010402b3010402af010402ab08040201e4050002021c0301020602020404180301020e0202040c020208081001e104001c02ea020101ff030204081001e0070002041c030102080202040418030102100202040c0202080810030101f8060111070501021e0201df040001fe010504081001de070004021e0301020618030104100202020e100301041c04030120020201dd040001fc03030e1001dc060001e133ec020131a901022f85010203ab0103432eac02f0030102022003011801011c01021e020403011e01021c040202020201db03005001fc020121050130f201fd07030e070701da080008021e03010804020202021c030108100202020e0202040c100301081808030120020603012004020202020403015b33d018030302a40711070101d90600,350)) else (if page<80 then (0x34db01015b34b0020134ad010133ff010133d60101018901025b01022d33d402010801010401010201f302002d01b633d501f2040002020c03010206020204040801f1040002040c0301020802020404080301121ac60203121ac5100302020e0201ef040004020e03010206080301040c04030110020201ed04003381010132d3010132960101019d31e6020131d001015b03db30de03011001010801010401010201eb020034e901ea020008020e03010804020202020c0301080808030110020603011004020202020403015b34aa08030302b7010502a40701070101e9060006021003010c01010801020e020803010401010e010208080202060201e703005b34b6040301e60500080102041002010e01010801020c040803010601010c010208080202040401e50300,300) else (if page<81 then (0x35b8010101fa010101f6010101f1010101ed010101e9010101e6029f020035ba010101fc010101f8010101f3010101ef010101ec010101e7029d020001fe010101fa010101f5010101f1010101ee010101ea029b020035be01010280010101fc010101f7010101f4010101ef010101eb029902000282010101fe010101f9010101f6010101f1010101ee0297020035c6010102880101028401010280010101fb010101f7010101f302910200028a0101028601010282010101fd010101f9010101f6028f0200028c01010284010101ff010101fc010101f7028d020002900101028801010284010101ff010101fb0289020002020201fb040002020401f90400020404030102060201f7040004020603010404020108020201f5040035b501f30200,290) else (0x1ba02cb0200358e010101cf010101cc010101c8010101c4010101bf010101bb02c9020001d1010101ce010101ca010101c6010101c1010101be02c7020001d0010101cc010101c8010101c4010101bf02c502003596010101d8010101d3010101cf010101cb010101c7010101c302c1020001da010101d5010101d1010101cd010101c9010101c602bf020035a0010101e2010101dd010101d9010101d6010101d1010101ce02b7020001e8010101e3010101e0010101db010101d7010101d302b1020035ae010101f0010101eb010101e8010101e4010101df010101db02a9020001f2010101ed010101ea010101e6010101e1010101de02a7020001f8010101f4010101ef010101eb010101e7010101e302a10200,278)))) else (if page<85 then (if page<83 then (0x1a5010101a20101019d010101990101019602ef020001ab010101a7010101a40101019f0101019c0101019702ed020001af010101ab010101a8010101a40101019f0101019b02e9020034f6010101b7010101b4010101af010101ab010101a7010101a302e1020001b9010101ad010101a9010101a602df020001bb010101b8010101b3010101af010101ac010101a702dd020001bf010101bc010101b7010101b4010101af010101ab02d9020001c4010101c0010101bb010101b7010101b302d102003588010101c9010101c6010101c2010101bd010101b9010101b602cf0200358a010101cb010101c8010101c4010101bf010101bc010101b702cd020001cd010101ca010101c6010101c1010101be02cb0200,278) else (if page<84 then (0x19e0101019a01010195010101910101018e038f020001a4010101a00101019c01010197010101940101018f038d020001a8010101a4010101a00101019c0101019701010193038902000197010101930101018f0101018b01010187010101830381020034d80101019901010195010101910101018d010101890101018602ff020034da0101019b01010197010101930101018f0101018c0101018702fd0200019d0101019901010195010101910101018e0101018a02fb020034de0101019f0101019b01010197010101940101018f0101018b02f9020001a10101019d0101019901010196010101910101018e02f7020034e6010101a7010101a3010101a00101019b010101970101019302f1020001a902ef0200,278) else (0x7101016e01016901016603b70200018001017b01017801017301016f01016b03b102000188010101830101018001017c01017701017303a90200018a010101850101018201017e01017901017603a7020001900101018c010101870101018301017f01017b03a1020001920101018e01010189010101850101018101017e039f02000194010101900101018b010101870101018401017f039d02000196010101920101018d010101890101018601010182039b02000198010101940101018f0101018c010101870101018303990200019a010101910101018e01010189010101860397020001a00101019c01010198010101930101018f0101018b0391020001a2038f0200,261))) else (if page<86 then (0x4701014401013f03dd02005701015401014f01014c01014701014303d902005f01015c01015801015301014b03d102006101015e01015a01015501015101014e03cf02006301016001015c01015701015401014f03cd02006501016201015e01015901015601015203cb02006701016401016001015c01015701015303c902006901016601016201015e01015901015603c702006b01016801016401016001015c01015703c502007001016b01016701016301015f01015b03c102007201016d01016901016501016101015e03bf02007a01017503b70200,216) else (if page<87 then (0x2101011e03ff02003301012f01012b01012701012401011f03fd02003501013101012d01012901012601012203fb02003701013301012f01012c01012701012303f902003901013501013101012e01012901012603f702003f01013b01013801013301012f01012b03f102004101013d01013a01013501013101012e03ef02004301013f01013c01013701013401012f03ed02004701014301014001013c01013701013303e902004f01014c01014701014301013f01013b03e102005101014901014501014101013e03df02005301015001014b03dd0200,216) else (0x2b37ab02002b36ff02002b36fd02002b36d302002b36d102002b36cf020036a50100018701015901012b36a3020002018702012b36a102002b35f702002b35f502005f35f202005901012b35c902005901012b35c702002b359d02002b359b020002bb0101029001012d01012b34ef02002d34ed02002b34c302002b34c1020041348102004133ff02004133fd020003820101019b01012b33d1020001b301014301011533bb02001533a502002d33a302002b32f902002b32f702002d32c902002b2ff10200152df702001804e702002d2ff404cb03003504ca02002f01012701012301011f01011b048102003101012d01012901012503ff0200,251)))))))) else (0,0)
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
theorem bankInEq : bankIn = Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975 := (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975).symm
def seedValue (i : Nat) : Nat := bankIn (if i<5624 then i else 0)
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
theorem seedInit (f : Nat → Bool) (h : ∀ j<5624, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975) j)) : Good4 f s0 := by
      apply init4
      apply buildClaims
      intro i
      unfold seedValue
      rw [bankInEq]
      split
      · exact h _ (by assumption)
      · exact h 0 (by decide)
def p1 : List Q7RupNew.Step := [
⟨1979,0x3e41d609904001840a0040,60,0x26bc4df49b7937f24d44af03dd8aee154e21b891e8b1f14c441f0ad8155d15165444a88150f2bc857cc6bc15e827e833e069487d4131632304c193df2bc657789f3098e100024a4940894a1312343895b8d731b2826309cb8d3e2b9c573cae88f2924e241684c79091138426fc4c813e5⟩,
⟨2004,0x3645ac70fc04001fe0f907403681b00b8,5,0x135e26fa4dbc9bf926a⟩,
⟨2435,0x1f20eb04c82040c2040,52,0x13381ba83e78a6223501f5083e15b0283c5444a8815e41a3e34a06bc15e82bda33e06948c18182e34c89ef95e62bc657789f3080012524a044a509891a1c1d5895b8d731b2826309cb8d3e2b9c573cae88f2924e241684c79091138426fc4c813e5⟩,
⟨1979,0xf907582640c2040,37,0xdb115fe36985310e291c040e7891e839c07122cb85360b0507fe2cec3dd89831c361d584c6105a27be4f809f31397138434f8ae715cf2ba2263c79489bf13204f944c48d0e⟩,
⟨2435,0x1baad2067404960eb04001f40e206102800c0052019,22,0xa6214280fc203e43a885142be62ea89fa15f027be578caef13e618662ee89cb80122b9c573cae88f29⟩,
⟨2397,0xd2067404960eb04c02000fa0710308140060029,50,0x4ae87e40c541a8823d87a10ae01dcc2cc87850856335461f8745168a08f412500f50066099c01e14c7295c5148a1595f7130632a08f3120127864f7caf195de27cc30cc5dd04d2019a047000915ce2b9e135c13b8f29058414b825d95d1⟩,
⟨2435,0x358e12907003680b40380100064028008,8,0xa282ea810c15f0285257dca281452⟩,
⟨2443,0x1fa0f907583a01b00c1,2,0x95812bb⟩,
⟨2397,0x69033a024b07c83ac1820980388184060029,37,0x95d182e34a44c58ba0165c0860072142b2bee31bcaf987511918092807a898304ee135c08e13e02bc657789f302c20a5c30cc5dd139709a4033425d80122b9c573cae88f29⟩,
⟨2442,0x1bab07c83ac10007d03401840a0040,51,0x2b0c58088750f6203a83d0898a0a041dcc7e2038e15b01e401ce03890fb01f6c95e03e0298e1f80afb91e624024f80af195de27cc30cc5dd00122b9c573c79484d209765744379895d0f7626246870929250225284df93e5131e20004e10990⟩,
⟨2442,0x7c83ac10007d03401840a0040,36,0xbbe2d142b80b650b48189431214ac298a1f8428a15f317544fd0af8098a27be578caef13e6186620005dd139712522640940894a1384262468704d209761eecae8898f⟩,
⟨910,0x7e03e41d60c90400184080010,22,0x95e0c19071c1bcc1c4895d0f7626246870929250225284000fc40738573cae889bf13204f944e1098f⟩,
⟨382,0xdeb83e41d608003e81840a0040,40,0x41411ec13c057014c41690af206250c4805f8281038e07c052b8a1593e027cc0b082970c3310002ee84948990250225284e109891a1c134806684bb0f760048ae715cf2ba2263c7948d2b⟩,
⟨2444,0xce8092c23208003e81840b00500180080022005,13,0x3510ae0189403e809c2954506ca199427285050982970c33⟩,
⟨382,0x3e41d608003e81840a0040,53,0x47b0ae0189404e14ab2866506ca0c803b10ea08280f5898c009c10101c70a6215161450af215f3175457a09fa15f02bee05f84c50d2b27be4f80af195de27cc0b082970c3310002ee89cb89c21312343826900cd09761eec00915ce2b9e57444c78f29⟩,
⟨2442,0x3f41f20eb06d03241820a9,9,0x135a26064c0495811a827be4aecadd12b7⟩,
⟨2444,0x674049611808803ac12005802800c0040019,13,0x875007607ac027039c27c00b0829700122b9c573cae88f29⟩,
⟨2847,0x6eac1f20eb03e01840a0040,31,0x26c43750fc4131814084c512bb2856507869495f727cc2ee89cb84d209765744379895d0f7626246870929250225284df93e5131e20004e10990⟩,
⟨3097,0x3e41d60c904001840a0040,37,0x98c080850aca0f038e1a50262826906f312ba26246870929250225284df93e510002640af695e60a282ea89cb8bba2bc657789f315f0163e05f825d87bb2ba2263c61989c2⟩,
⟨3183,0x6ea76a026612584441d60c105b82000f807803881a00a0030,5,0x7e3298a33dca0e141e⟩,
⟨5624,0x6f5f645ac7ce8092c100061028006402e005,9,0x62501b252b8269051417544e5c5dd0c33⟩,
⟨382,0x1f20eb04001840a0040,60,0x13624aec69415f80dd43f104c60c6f10d021d410500e8151609e05310b8918321450af215f3175457a0af693f42be02c7c0bf11e624024f7caf315e32bbc4f98161052e18662ee89cb84d2019a12ec00915ce2b9e5744794895d0f7626246870929250225284df899027ca263c40009c2⟩,
⟨382,0xf907582000c2040,33,0x38e13142988af2015010ea2cb853603ff02fc4f809f3139700245738ae795d11e521bcc4ae87bb131234384949281129426fc9f2898f100027084c815f1⟩,
⟨910,0xf907583240c2040,32,0x131a136c694098a272e12ecae886f312ba1eec4949281129426fc9f2898f100027084c80d322be057b458f8c17165605f84c48d0e2bcc578caef13e6⟩,
⟨382,0x7c83ac0c2040,57,0xb45092205900b6026f28fc33dc434020a01d02a2c13c0a6217120e3828a15e42be62ea8af415ed27e857c058f8b2b1830305c0bf00cd09a412ec3dd89891a1c4798900928127be5798af195de27cc0b082970c3317744e5c4e100122b9c573cae8898f1e5226fc4c813e5⟩,
⟨910,0x19d0125858023811004001f40c205802800c0022005,8,0x6a201f431283b70ae002702970c33⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s1 : Store4 := (Q7RupNew.run 7 s0 p1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok1 : (Q7RupNew.run 7 s0 p1).1 = true := by rfl
def p2 : List Q7RupNew.Step := [
⟨911,0xdd5ed436440eb06482c015209903c8184080010,31,0x21d444b8d69071e543870d0d7220de416894093df21224e5c5c68bba1384578caef13e6233026fc4c813e51b2e34f8ae70f290738573cae8898f⟩,
⟨1979,0x75832410007d03801840a0040,40,0x80c57e027280cd09a412ec1c78389071c1bcc661873b19aa52b8a1c142b283c2e3467095f71312330065f13df2bc657789f3098e10002ee84e100122b9c573cae8898f1e5226fc4c813e5⟩,
⟨2199,0x6eaf647a4007c03ac10007d0388140060029,9,0xcd519b01f7c487074f0e5034209ef8d2b⟩,
⟨2397,0x36a1a400b803ac10007d0388140060029,2,0x3f08751⟩,
⟨2445,0xdd5e9001f00eb04001f40e206102d0140060029,16,0x12061d3c3940cec171a3418af9895d112e4f7caf195de27cc531ca6a15f7⟩,
⟨2847,0x674049617007583241820b0054826412208804001f40f207103081640a0030,25,0xad815801f606b30c8c168c12b46e28b7816be2e8094095de27cc2ee89cb8d3e2b9c573cae88f291f88146083315f1⟩,
⟨3097,0xd91e9002f00eb04001f40f207103401600a0030,6,0x66a8cd80fbe2e189ef8d2b⟩,
⟨2847,0xd91e9033a024b0bc05c01f00eb06483041600a904c82000fa0710308140060010,22,0x5d28cd520d641b0afa039d1908323060c8b1f1a104f0c9e693df17740e647948fc40738573cae89066⟩,
⟨2847,0x69033a024b0bc05c01f00eb06483041600a904c82000fa0710308140060010,24,0x15b02b003ec0d66191812b46e2906f2bd02c7c8330518250257789f313971a7c57381cc8f291f880e70ae795d1⟩,
⟨2847,0x3757a6ece8092c1f00eb064830410007d03881840a0030,31,0x15c02f205a40c4c1894312050309a412ec58f83890de626347e2039907380f80a6a14c7295c57dc6198bba1a7c5738ae795d11e5224a4940894a⟩,
⟨3097,0xda869001d608003e81e40e807102c0140060029,6,0xa68090329861d3c394095d⟩,
⟨3183,0x1b5007581e40e2069,9,0xc4618aa31c89e193cd2bcc578caef13e6⟩,
⟨1979,0x3ac19208003e81840a0040,58,0x70f106f20b4214c1c48868097633d01c708be0a2a2e18a0e14ac29a050cca6294c329841f8463786f3183257cc5c68cee27e82e98af80b1f0f76479890093df19385798af195de27cc32a04000bba272e004869f15ce2b9e574479489bf27ca24a44c812811294263c4e1017e⟩,
⟨2434,0x3ac10007d03801840a0040,62,0x67a084a170c21a04c10d8e1f88246c54788b109760e241ce06f311e2330c5310104071c1cec66a95e429a852b8a1c141e19d82e3467095e82bee26246600cbe23cc480494093c3279a4f7caf315e32bbc4f988488c33131c20005dd09c2002434f8ae715cf2ba2263c79489bf13204f940bf07bb⟩,
⟨2445,0xdd583ac10007d03401840a0040,57,0xcf4121c384c43f923d10ea2b0c94f0b0113381ec425d87a10a2a1dcc6830ad80f2057cc3ec07db0fc21f808f3120127be4f80af195de27cc34f8ae70f291a56531ca6a06f3071226340bf0bba1f880e701f015f7130424a4940894a1000573cae889bf13204f944e1098f⟩,
⟨2847,0x1f00eb06401e00e2069,11,0x298854595e42be657a06830d0827be578caef13e6⟩,
⟨2847,0xf807583200e2069,14,0x66a8c3f19c657a0af20a6218aa2a246390b1f19504f0c9ef93e6⟩,
⟨1979,0x1d608003e81840a0040,45,0xa4e02d82e18a3d14d01870051ca6194c114c41f84af215f3171a57a067113f4174c57c04c68b1f13041eec9ef8c9c2bcc578caef13e6195020005dd139700245738ae795d11e5224a44c812811294263c4e1017e⟩,
⟨2434,0xd9167404960fd07b03ac1920c105b82a4132036,25,0x121c246c2188430953c2a1856f470f08501ae43808837905a25024f9884893972330365c7200d3e2b9c573cae88f29⟩,
⟨2445,0x37afb22d3767404960fd07583241820a904001e40d0061,25,0x40b019a134825d898210d033d045f0b8623cc480494080122b9c573cae88f2917544e5c5c68bba2bc657789f314d4⟩,
⟨3097,0x6bd334424b0fe072038819c0c605801fa0eb07403601920bc050026412008804001840b0050,20,0x26e02d68945059e17a018901d8058618400e709ee93e02bc657789f30c331a7c5738ae78f29⟩,
⟨3097,0x1b22d20674049616007e83ac1d00c906082a413208003081600a0028,28,0x1bb61ba860c951929ec5434ade955f2aa638686b9106f20b44a049ef93e621222ea89cb8bba252246606cb8d3e2b9c573cae88f29⟩,
⟨3547,0x6f5f645ac7ce8092c1000790308140032005,8,0x80c1394afc00cd09a42e345dd142b⟩,
⟨5625,0x37afb22d3767404960fd075832418208003c81840a0028,20,0x191830644c68929250225285c68bba295c1bcc25d8ddb00245738ae78f292bc657789f315d1⟩,
⟨5626,0x1d608003801840a0040,60,0x1094267067a08680dd42e1845887cf151e2988afc8d9420b412ec6ed86f319861cec66a95e429a850785c68ce12bd034a4afb8989198032f88f3120127864f349ef95e62bc657789f31091186626384000bba002434f8ae715cf2ba23ca44df93e512522640940894a131e27080bf07bb⟩,
⟨5627,0xdd5ed43645a6ece8092c1fa0eb06483041000710308140060029,36,0x9b612ec6b40e1f2226492895e8d2d24821f8c6c80fc410d021d409b812e0ea2479890093df27c04e5c0090d3e2b9c573cae88f2912524a044a5141e28a4531cafb9291⟩,
⟨5628,0x19d01258184042011,3,0x15c01db83b0⟩,
⟨5629,0x6c8b48024b11805c01fa0eb06d03241520a004c821c100071034014006000f,18,0x7ff132f258e4dc0806135e1b583900560123d06b40d6c1b515e32bbc57a083793e6⟩,
⟨2886,0xd6481680ac054,2,0x5a315f1⟩,
⟨3084,0x6bdc1c0060,2,0x60615f1⟩,
⟨2978,0x1af507003680c005a,2,0x5d115f1⟩,
⟨2987,0x6bdc1b405a,2,0x5d595f1⟩,
⟨1265,0x1ac902d0164092019,2,0x27895f1⟩,
⟨2045,0xd4ee6e80fe07102d810407e031,2,0x3fe95f1⟩,
⟨1459,0x6bd737597712583800c001e,2,0x2d995f1⟩,
⟨1749,0x67441820b104881c00ce028,2,0x36a95f1⟩,
⟨3082,0x6b241c0060,2,0x60515f1⟩,
⟨3040,0x7002180d6060,2,0x5f015f1⟩,
⟨3078,0xd6383cc1c0060,2,0x60315f1⟩,
⟨3192,0xd6483c00e0067,2,0x63c15f1⟩,
⟨1750,0x67441820b105681c00ce028,2,0x36b15f1⟩,
⟨3045,0xd6383800e6060,2,0x5f295f1⟩,
⟨2364,0x35eb9ba12583800c003b,2,0x49e15f1⟩,
⟨1458,0x6bd737424b07002ec0c001e,2,0x2d915f1⟩,
⟨1856,0xd6485e010007903381840b4029,2,0x3a015f1⟩,
⟨1286,0x358e0e003c81680b2019,2,0x28315f1⟩,
⟨2876,0x358e0e003001680ac054,2,0x59e15f1⟩,
⟨909,0x1c00900430180074010,2,0x1c695f1⟩,
⟨3043,0x7002180e6060,2,0x5f195f1⟩,
⟨381,0x6f5f53a0e006601e40aa005,2,0xbe95f1⟩,
⟨614,0x33760f807382a0060008,2,0x13315f1⟩,
⟨4959,0xd6483681ac0d4,2,0x9af95f1⟩,
⟨380,0x35360f8070033819807202d015809c005,2,0xbe15f1⟩,
⟨2683,0x1ac903c81680b2049,2,0x53d95f1⟩,
⟨198,0x1bd7d6383c81e00e607203801740ae05602000fe07d030010407c03c01b80c4028005,2,0x6315f1⟩,
⟨1281,0x7983801520a603001680b2019,2,0x28095f1⟩,
⟨2892,0x1ac906b03500ac054,2,0x5a615f1⟩,
⟨3055,0x35921e00e006603100f107083601700a004e8264116060,2,0x5f795f1⟩,
⟨4993,0x1ac907c83841b40d9,2,0x9c095f1⟩,
⟨4208,0x1ac906d0364192099,2,0x83815f1⟩,
⟨2656,0x1a6f06d0364132048,2,0x53015f1⟩,
⟨3075,0x1ac906d0364192060,2,0x60195f1⟩,
⟨4311,0x1ac907083741ac09d,2,0x86b95f1⟩,
⟨2925,0x1ac903e81840ba056,2,0x5b695f1⟩,
⟨5089,0x6dff2920eb,2,0x9f095f1⟩,
⟨318,0x1a6f12503640f206803380e0052005,2,0x9f15f1⟩,
⟨1675,0x359213603a81680b203e01c00dc064026,2,0x34595f1⟩,
⟨4871,0x1ac907c83681b20c9,2,0x98395f1⟩,
⟨4869,0x1ac907083681b20c9,2,0x98295f1⟩,
⟨3065,0x35921e008003841b00d4068028013e060,2,0x5fc95f1⟩,
⟨1284,0x1ac903081680b2019,2,0x28215f1⟩,
⟨4224,0xd6487e02000f907a03a01b4099,2,0x84015f1⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s2 : Store4 := (Q7RupNew.run 7 s1 p2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok2 : (Q7RupNew.run 7 s1 p2).1 = true := by rfl
def p3 : List Q7RupNew.Step := [
⟨4691,0xd6487e02000f907403681b00b7,2,0x92995f1⟩,
⟨347,0x1ac9cd104601300900308168082005,2,0xad95f1⟩,
⟨342,0xd64e74049611804c0124082005,2,0xab15f1⟩,
⟨369,0x1bd7d7b6b241ae07d0308160092005,2,0xb895f1⟩,
⟨336,0x6b273a024b04c018406e005,2,0xa815f1⟩,
⟨1179,0x1ac9cdd036419209b00f0070036018,2,0x24d95f1⟩,
⟨2358,0xc002b015008003b,2,0x49b15f1⟩,
⟨2436,0xc005d81580a8040,2,0x4c215f1⟩,
⟨1196,0x69bf37424b06c83240c0018,2,0x25615f1⟩,
⟨3008,0x6b273a024b03e81840be05d,2,0x5e015f1⟩,
⟨4269,0x1ac906e83641ac09b,2,0x85695f1⟩,
⟨5617,0x37afbaa075832415209904001840a0040,56,0x2494347c4310e021c801f8c67a086910ea2e1845f098d29a8531c40009290f762eb064e0ca8171a2ee863795f327e8341caf315e32bbc05f8afd153c2a1838689ef8d7220de57c09f3139721224a0482d0d971a7c57388e3120123cc3ca48cc0920132025284c789c2⟩,
⟨2434,0x6c8b4819d012585e01fa0eb064830415209904001e40d0058,11,0x260867a0869170c22f88f312012bc657789f30bba⟩,
⟨5630,0x19d012584400c2050018004401c005,2,0x3e95fc⟩,
⟨2434,0x1baa075832415209904001840a0040,66,0x5888d2c15fc4a784d48d67221e0e241ce15fe2bfa1f6ca0d94c429a226089488d282be25530a880e1a095a35c8837905a0a3020008488929250200483dd8bac193832a09cb95e8171a57c05dd0c6f2be64fd09ef8d072bcc578caef13e602fc57e83ab0d971a7c57388e3120123cc3ca48cc0920132025284c789c2⟩,
⟨5617,0xce865d84cc24b07d026012006102c00e0060005,8,0x283650a002300b7009c0e7025d95d1⟩,
⟨1474,0xdd503ac1920a904001840a0040,64,0x295853142e107e30b7e34b0879129e1352265c6b40fc41f9a57c49488e401a5021a443a84e51bb6138c26904bb130446606cb93e010005744490092912944a040090d3e2b9c47184c8120123cc3ca43dd8bac193832a09cb95e8171a57c05dd098f138431bcaf993f427be341caf315e32bbc4f980bf15fa⟩,
⟨2434,0x1b2207582401000790340184080029,26,0x43a88be008c5344a0e144f28a002ac144839c27c0200000915ce238c264090091e61e522e345dd098f1384578caef13e6⟩,
⟨5617,0x1ac8133092c39019007583a01b00c90500244110087,11,0x39b46dc0adb1d7839647ee1326154e4f8099d0dee⟩,
⟨5631,0x36a1b22d2003ac10007903881680b005001b80c0052005,10,0x3ec012d2988513ca6888be2bc657789f30c6f⟩,
⟨5632,0x36459d0133092c1f00f007583241820b80540264122087,17,0x117d2be2564caaf84ad1ae441bc28c128127864f349f31091272e57a06c80fc4⟩,
⟨1474,0x6ea81d60c904001840a0040,49,0x24a1306134814980cd09765800920886910ea57fc4c1072802381bb42e1098e100030ccae89397124024a44a51281002434f8ae711c6132048048f30f29171a57c05dd098f138431bcaf993f427be341caf315e32bbc4f980bf15fa⟩,
⟨5633,0x6ea81d609004001840a0040,45,0xa4d188c1f6c13a004c298a51e8028141c28340e703e793c3279a2000494894a25020048ae711c6132048048f30f29171a2ee84c789c218de57cc9fa13df1a0e5798af195de02fc57e853105c227cc5790af415f0⟩,
⟨2019,0x6ea76a1a4012584041f00f007583801820b0054828013208704001f00f207102c014006c030,17,0xd2c0fc64af4a620d2829a253505c30cf4109421a443a91e6240242446378d94⟩,
⟨2019,0x3753b50d3703e01e00eb07002a414009904882000f807903901c40b00500248100074030,36,0xf180ad062707b61a581f603ed92bd298834a0a6894ce29a822c43f1899c1f9a32a09e193cd2bcc578caef13e6059c248049492811a7c57388e309c2240247987948c6f⟩,
⟨1474,0x37540eb04001840a0040,61,0xc46149a1f6c0a0816c298651f0a27145004941ca002a811c0dda1f8cb00905a0976298808205c218de5790af98b8d2bd04fd05d60d0719c457c094093c3279a4f7c64e15e62bc657789f30ca8131c20000bf0c332ba24e5c5dd09201294263c00915ce238c26404e1120123cc3ca43dd95fa⟩,
⟨2019,0x1b22075832410007903401840a0040,34,0xb00106610ea260825d88be131a57e46ed8b8d2bc657789f3098e02fc57445dd09201294263c0090d3e2b9c47184c809c2240247987948d290f765350afb85c2⟩,
⟨2434,0x3ac1920a904c824010007903401840a0040,73,0xe5b1f004bd857f0b0f187e33542160ac000a255b85ba81fe034c36b018d078c0f0804747010e4010fe22e83b9923d2b9621d43d0835b06b40d641b5007d2bf80e7065413c327be4f7899115de27cc2eac5dd139712524a0400a0012283c53503ed87d8100057e8a6395f70b841f8c6cb8d3e2b9c471890091e61e52466082d0920132025284e1098f⟩,
⟨2445,0x1babd91e9004960fe07582000f20710340140060005,30,0x213044210fe20e466b887519aa2b0c61f87890f181e1008e87730f422c0463a87b60fa634b465411e624024f0c9ef93e00fb61f60a6395f7⟩,
⟨2460,0xd3704001d60c10548264122040,2,0x7e6899c⟩,
⟨2434,0x1d60c9054826410007903401840a0040,23,0x26704c112bd131a1f8cafd00122b9c471890091e61e5224a49408800124026404a5098f138434a42e107bb⟩,
⟨2434,0xeb06482a410007903401840a0040,41,0x83e10ee3f107e6898c09ca134828504bb130446606cb898e02fc57449cb8d3e283c50acafb92bd131a1f8cafd00122b9c471890091e61e5224a49408800124026404a5098f138434a42e107bb⟩,
⟨2019,0x75832410007903401840a0040,40,0x19aa30fc216078c0f081dcc3d080510d441abc125065f0e50047037689820fc61f603ed8ca827864f7c40009291294263c94080122b9c47184c809c22402479879495fa28a4531cafb85c2⟩,
⟨2434,0x1d60c904c82000f206102c0140080011,55,0x387883708591c32390070210f210d216fc43f8351121018942970c33272e24a4a5714d41918365c37692811a7c335461f8c5518e44f0c65415f90e9e1f8cafd0d290f764f7c82d0920129401f4afe098f002457388e30990138448048f30f29283c57dc2e10800⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s3 : Store4 := (Q7RupNew.run 7 s2 p3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok3 : (Q7RupNew.run 7 s2 p3).1 = true := by rfl
def p4 : List Q7RupNew.Step := [
⟨5633,0x69003320eb074030415209f04b022010e036,6,0x42c90f21c8021a48f31201⟩,
⟨2434,0xeb064826412008003c81840a0040,84,0x21e41a307ba035606b02f703d0862a0ee614fc2ca042c10fe580402a01f71c0201b406710920b0c3080a8c94f62a245478a86950c2abe554c70d0d72174026081b5007d2bf80e70400052e212230ccae8939712520048a0f145f295c4a446460d971a7c57388e30f2923301bb4940920123cc336041c8cd5187e315463913c3195057e43a787e32bf457dc69485c20f764f7c82d0920132025284e1098f⟩,
⟨2434,0x75832413208003c81840a0040,41,0xb4420d841ac6e28fcd130441689cb8bba1a7c57388e30f29191846603769281240247985b48b8019aa30fc62a8c72278632a0afc874f0fc657e8afb8d290b841eec490094a1320263c4e113df⟩,
⟨2019,0x3ac19208003c81840a0040,27,0x2420272850a0976260866a8c3f2bf23154639074f0fc632a09e193df2ba224804c8094a131e2708afd0d290f765350afb85c2⟩,
⟨2434,0x3ac12008003c81840a0040,37,0xb6a12162d1843f88ba10ea0d6caf2007d2bf829881ce07cf27cc20005dd09291294263c94080122b9c47184c809c224024798794941e298e5350afb85c2163e1f8cafd017e⟩,
⟨2122,0x7582a413208003c81840a0040,44,0x19e821284348b86117c2e344c692bd1338578caef13e6131c20008488c33177424a494080121a521eeca6a15f70b842c7c3f195fa02fc3f107e689201294263c6c789821a7c57388e30990138448048f30f29⟩,
⟨2434,0x7583201000790388184080019,16,0x2bc813fc082050a02fc30cc5dd098f002457388e30990138448048f30f29⟩,
⟨2019,0x1d608003c81840a0040,48,0x19aa30fc67195e80f1857903b98a620f42015435106af0494197c394011c0dda212825d89820fb01f6c58f87e319504f0c9ef93e6100005f8ae889291294263c94080122b9c47184c809c22402479879495fa28a4531cafb85c2⟩,
⟨2122,0x6bd03f80fd07582f00ba059,10,0x9b80b5a25142d785e813dd27c0578caef13e6⟩,
⟨2445,0x1c80cc83a01c80d806b8324110087,3,0x3af06c48e5c⟩,
⟨2884,0x7583a019209904001840a0040,54,0x1ce83892bf818845ba098d109430649e18c33125252b8afb929117542ee870d155f2b7a35c88379397212241686cb8d3e2b9c471879491980dda57ec69487bb1a1057cc68307e302fc4f7caf195de27cc1708afd0800250248048f30920132025284c789c2⟩,
⟨2884,0x3ac19209904001840a0040,54,0x3e98afe257a359c4ce0389073857f8afe8c8c168812b46b9106f20b41460848939712520048a0f14c72bee57a06cb8d3e2b9c471879491980dda57ec69487bb1a1057cc68307e302fc4f7caf195de27cc1708afd0800250248048f30920132025284c789c2⟩,
⟨1243,0x1d60c904001840a0040,59,0x43c84d485bf1ad017907e2086910ea18944c604db01d4134828a04bb168846606cb86ed2bf6200061995d112524a040090d3e2b9c471890091e61e5257e8a0f142b295c57dc9488d290b841eec4900990129457a05d50d08272e2ee84c789c22be634183f1817e27be578caef13e6⟩,
⟨2884,0x6d434800eb03f81c40de06d,14,0x3c60773188c1e8463a87b623cc48049e193cd2bcc578caef13e6⟩,
⟨2167,0xdd5ec882000eb05482440c2040,31,0x145043b84de097620f84ce0fcd1b1e4660af195de27cc26380bf0c332ba234f8ae711c6240247987948baa272e2ee87e20920132025284e1098f⟩,
⟨1243,0xeb04001840a0040,57,0x78c031a1a88357818b047c0154096811c0dda21dc95e8d2d16881f3c3ec07db14c42c7c26d95e42be63384af40d061a101f8ca639452283c34a4afb85c22bf41eec65413df2bc657789f3080002fc0b3849009291294263c9408014002457388e30990138448048f30f29⟩,
⟨1474,0x3ac1920a903c81840a0040,61,0x116a131a36b0886935d2a984a1ca8815bd2abe38686b9106f20b412ec1b5098c00fa57f0948942b283c0e7069495f710ee34b465f0cc018362e5460e0c1625024f0c9ef95e32bbc4f984c70800212230ccae89397002434c826d8d971a7c57388e3120123cc3ca48cc0920132025284c789c2⟩,
⟨1979,0x36459d012584001fe0fd07583801920c1054826411c087,23,0x45a84c68dac221a4d74aa612872a2056f4aaf8e1a1ae441bc82d128127864f7c9f31091272e365c8cc1291⟩,
⟨1474,0x1d60c905481840a0040,45,0x98c0a2812ec3dd836a00fa57f06968d29073850aca0f0c18182e21dc5d515f71312342068385c22bcc578caef13e6100005f861995d1272e2ee8490094a131e004869f15ce238c26404e1120123cc3ca469904db⟩,
⟨1979,0x3ac1920a804081e40c2040,51,0x30d433088fa10ea1accb00106602520e7025d8754015803e466194d428a450ac66a95f719c232f86600728172a305865413c327be5798af195de27cc2638400017e2ba224804a5098f1a7c04703769281002457388e30990138448048f30f29⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s4 : Store4 := (Q7RupNew.run 7 s3 p4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok4 : (Q7RupNew.run 7 s3 p4).1 = true := by rfl
def p5 : List Q7RupNew.Step := [
⟨1474,0xeb06481840a0040,51,0x145007c84bb2c0049044348875026e04b83a8945228565078af98baa2bee34184c48d081a0e1eec37685c227be4f80af315e32bbc4f984c7080002fc30ccae8939717742480494894a131e4a040090d3e2b9c47184c809c22402479879484db⟩,
⟨2019,0x1d60a903801840a0040,23,0x1f3c531141e2bc857dc43b95e8197c3300af195de27cc263840009291294263c4e10990250234c826d85c2⟩,
⟨2019,0xeb05481840a0040,26,0x53107cf2bc8507843b95e82bee34206838c160fc65798af195de27cc20000bf09291294263c4e10990250234c826d85c2⟩,
⟨3097,0xeb03c81840a0040,25,0x2b1151a2988af215f72bd032f86600728172a3058af195de27cc263840002ce09b6170837687e3250248048f30990⟩,
⟨1243,0x7581840a0040,67,0x3808430153c097648e0aa404d70d6826d4889824a047c4928920805510d23f109488a62025c04dc6968d292bc85148a0f15f3163e306060b95e82bee34184c48d081a0e306408e06ed0fc6170869904db27be4f749f015e62bc657789f3080002fc574449009291294263c94080121a7c57388e30990138448048f30f29⟩,
⟨1474,0x1a9bce8092c3200d006482c0140091044021c09c04c,3,0x2a806b38d6a⟩,
⟨2019,0xd9183ac1920a904001e40c2040,49,0x4c911a816fc25d924a21e438584cc15030b8439007e2123d10ea0e241ce14d428562cb81ff8ac9160a57dc66015f02bde4f7c9f015e32bbc4f984c7017e2ba224804a5098f1676136c3ab0d971a7c57388e30990138448048f30f29⟩,
⟨3097,0x6b201d60c90388184080028,29,0x156c2a022bd05968fc41b62396c1c4839c15fc0ffc58293de264457789f309201294263c69f15ce238c26404e1120123cc3ca459d84db⟩,
⟨3104,0x75832415208003c8184080011,47,0x557c75d0e1920de416864600b7117c21fc72d923d10ea2b0057f040007f60ff49f013971240252800904db1b2e34f8ae711c6132048048f30f29171a2ee84c789c228565350afb8cbe183257a03f187562bc657789f3098e⟩,
⟨911,0x3ac1920a904001e40c2040,52,0x2a643a947200d69191821a443a840b01d4134806684bb071e3f101c4839c184057dc6618cbe183233546708b8d175457a03f193df2bc657789f3098e186657449cb8bba124024a44a5098f250200483ab0d971a7c57388e30990138448048f30f29⟩,
⟨911,0x1d60c905482000c2040,7,0x3064af409891a100e3c3ab017e⟩,
⟨2019,0x6c8c1d608003c8184080029,28,0x19ae335448695f40d661c2409494d428a42cb83a795f7198057c09ef93e0131c200000915ce238c26404e1120123cc3ca426d8728⟩,
⟨1251,0x1d60c904001e40c2040,50,0x6b9106f2ae212ec57a124109c63f106d88e5b247a21d41cc839c15fc2cb83a783ff160a1cec5c695e80fc64f789f013222bc657789f3098e212257449cb8bba124025284c78d3e2b9c47184e10f291676136c376838f250248048f30990⟩,
⟨911,0xeb06482000c2040,32,0x25c21d4af98b2e2bee34184c48d0709c61bb41c793df27c05798af195de27cc20000bf09291294263c94080122b9c47184c809c22402479879484db⟩,
⟨1251,0x3ac15208003c81c40c2040,34,0xa818d6a1c2c363c7e20ac1097648f41c4839c14c4260859703ff14d82b249f013e62ba224804a5098f1a7c57388e30990138448048f30f291676136c1c78756⟩,
⟨1251,0x1d60a904001e40c2040,29,0x875116229b46618a6229a83354af215f719c22e34af40cbe1980138c9e193cd27be4f80af315e32bbc4f984c70bba131e270826d838f⟩,
⟨382,0xeb06401e00c2040,9,0xa622bc829b0af409891a104f980bf04db⟩,
⟨382,0x7582000c2040,23,0x29b0531073b2bc82e34af407e30dda138c0bf038f23cc480494095e32bbc4f984c709901774263c4e104db⟩,
⟨911,0x7583240c2040,47,0x444c70f905a016e492843f923d10ea10001ce087723301eec9ef93e0272e004869f15ce238c48048f30f291a642c8c660142b2bee34b460e12911a52306c4c48cbe165605f826d95e32bbc4f984c70920132025284c789c2⟩,
⟨382,0x3ac0c2040,46,0x125005502381bb443f887710ea1f3c5478a6d14c40e3c6619452283c3354af215f719c257a04c48cbe19802cac699017e09b60048ae70929238c25284c8098f100026384e111e624024a0479493df27c0578caef13e6⟩,
⟨911,0xd20674049614007581e40e2061,10,0x2b805c30b2a181440511e6240227b4488817e⟩,
⟨911,0x674049614007581e40e2061,10,0x47c0b8c12520e3c4a50bba250227b4488817e⟩,
⟨1243,0x359226612588a43900eb06d03601a00c905882a412c08e044021c098006,7,0x396c0d5133a22d42b0c6c393e0⟩,
⟨1243,0x1b2312583ac1920a903c81c40c2050,66,0x9978abe26be36b0720123d09b636bc7009092156e37347ee15042a242b04a87950c2ad6557c3e90e1a1ae400504058d3e00240e704950d292b9c0f0032f0ed420be153c2aa8bb90c522ee0af20b9617182e80af00c8411f24f8caec038f212214b89408f2927864f349ef93e213da24440bf146c295c5384afb95f0⟩,
⟨1251,0x1babcd109984940eb05c028010007302c8104030011,19,0x5444ade84af21ba4ad42c309e501342e489d594382bee4ab80090d3e2b9c573c7948ba0⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s5 : Store4 := (Q7RupNew.run 7 s4 p5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok5 : (Q7RupNew.run 7 s4 p5).1 = true := by rfl
def p6 : List Q7RupNew.Step := [
⟨1979,0x3647a6ecd109281d60c9054828013208003c81c40d2059020808002200f,58,0x5887831a521af0947834a22a82bf86be8e5b2a66069c5058a0d2b7a543ca8609291c2a386470f0e021c8017d091e887509c6338c66a8c3f18aa31c86460ca825024f0c9ef93dd27c057789f3075628d857dcaf81198255c00500090d971a7c5738ae78f2907cc0da828c0ba0⟩,
⟨1251,0x1b23cd109984940eb05c028010007903881bc0d00590280104030011,30,0x63b0c47121c1f5486615b92a1a12bcafa058619aa02682718b9227564f0c9e693df122250e0afb95f0255c004869f15ce2b9e3ca41f30ba0⟩,
⟨1979,0x1b23d3767401d60c905482640f207103081640a0011,58,0x87f92870b7e4a6c95e92910b9a26046968d290bf217d405887830ee656e4adf07a12a1a54304948e1e0be848f443a84e306b21f283dd8ba023cc480494093df27bc4f80a639198255c34f803e83c000245738ae795d11e52507828c07c328d857dcaf804db13da24441f3017e⟩,
⟨2019,0xd9183ac0f207103081600a0030,16,0xf94274464215f419aa24209e193cd27be27b4488817e298e5350afb95f0⟩,
⟨1979,0x6c8f4dd9d0075832415207903881840a0011,7,0x12ec3dd850a0fc60f980bf15d1⟩,
⟨2048,0x4940e806c03241520a004c8244114087,12,0x1ca4540c7ef0de02756557c91e8d9c1c2a46607e692ae⟩,
⟨2167,0x6eac4cc1fc07d03b01c20d8064830416e0b0054828013208704001e40d0038,12,0x251e4ad48a69154121c38a467a153310a0543c4758e20⟩,
⟨2297,0x35919a20fe04701fa0eb07083040c2020,15,0x42056005862668433095a93dd27c057789f3017e00245738ae78f29⟩,
⟨2434,0x6c8f4800fc07582000e206802e0140082030,6,0x66a87df13ca34a49ef95f0⟩,
⟨2434,0xd91e9bb34426607583241520a004c82440f207103081640a0030,47,0x39707db8b4c259e4a1847c9334256a4a444c109290be821a043b95bd2abe554c6e30fde0ca42e489d591e624024a049e193dd27c027b4488817e287051b0afb95f01f9a4ab85af8b78191820005d00d3e2b9c573c26d8f29⟩,
⟨2441,0x6eac1fe0e006082f016e0b0054828013208704001e40d0038,9,0x90e19e84af4709910d24944660aa50e16⟩,
⟨2434,0x6c8f4dd9a207583241520a004c82440f207103081640a0030,49,0xcd5187e338c4f70afe18ea23503e98d2d131245347148d672a66540ca878e161c3c30d091e887513041f2865413c327be578caef13e613da3438488817e2bde531ca6a15f72be0365c7e692ae191820005d00d3e2b9c573c26d8f29⟩,
⟨2446,0x1b2307e03c81c808003c81c40d406802e0104078037,11,0x30fc66a88cd129e27944870d2912225384afb95f0⟩,
⟨2447,0x6c8f4dd9a213309281d60c9054828013209103c81c40c205901f00f0076020,41,0x415019c2d182c308f921982638417886810ee56f46e30fde17244eac65411e624024a049e193df27ba4f804f6891102fc50e0afb95f000243f349570b5f16f032304000ba01a7c5738ae78f29⟩,
⟨2434,0xd91e9bb3a00eb06482a413207903881840b2050,54,0x588896e16182bf86968cf41ace2d184c48e132a06220c5088a121c2c30d040e123d10ea263c49487ff0c6e20283fd8982191820005bc0b5f1740479890092812bbc4f984f6891102fc53a0afb95f01b2e34f8ae70f291f9a4ab826d8fb407381eecae795d1⟩,
⟨1979,0x6c8f4dd9d0075832415209903c81c40c2050,36,0xfda21a04ed08a3190857d066a87e3121026087da0ca823cc480494093c3279a4f7c4f6891102fc5350afb95f02330365c69f15ce1e523f341ce07bb2b9e574495704db⟩,
⟨1979,0x3647a6ece803ac1920a903c81c40c2050,45,0x9d7256a49289d58d2910d021d44e988a3190857d01730cd51a5a013448405000430134828500cd09761eec65411e624024a049e193cd27be27b4687091102fc50aca6a15f72be04ab826d80122b9c573cae88f29⟩,
⟨2434,0xd91e7401d60c905482640f207103081640a0011,61,0x10c925223b943ea85bf189049281a40b0f0fa62bfc72d81a726ba56e8a88950c1b58069870f0e021c8048f4271836a0f9401f41f303c025024f7c4f6941e298e466000a0d971a7c578064215f42bc24f0c9e6851817402ee00ae0b8c0f760048ae715cf1e5205f895704db2ba250e0afb95f0⟩,
⟨2447,0x3757a6f0fe03d01d60e106082f00e2068030814009e030,13,0x7d5251e312095b0b0f0fa61f289ee93e013da05f8a6395f7⟩,
⟨2448,0x36479d013303ac1920a905002440f207103081640a0018,54,0x56080810a8e155c19687ff131e40448a691541d3816fc6da836a15fe37586d48d6c2a665410adc95192a1e54347ef0b940ca412909d5817e287050fcafb95f0233000486cb8d3e2b9c573cae88f292bc03210afa15e127864f345d00b8c0f763f3495704db⟩,
⟨2434,0x6c8f3a00eb06482a413207903881840b2050,56,0x162225b844988d41a5a2624585114d15fe38a46b395332a06543c70b0e1e186848f443a89901f9a0e704c1015c17182e809ef95e32bbc4f984f68d0e122205f8af7943829d057dcaf812ae09b600486cb8d3e2b9c573cae88f292bc03210afa15e10f764f0c9e68518⟩,
⟨2434,0x36479d0075832415209903c81c40c2050,47,0x56e4947950d252212909828d29171033c443a880e1770274c48188a30fc623e04c1051819504f749f009ed122205f8a1c14ae29a857dcaf81198255c136c6cb8d3e2b9c573cae88f292bc8578064215f42bc21eec9e193cd⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s6 : Store4 := (Q7RupNew.run 7 s5 p6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok6 : (Q7RupNew.run 7 s5 p6).1 = true := by rfl
def p7 : List Q7RupNew.Step := [
⟨1979,0x1b23ce803ac1920a903c81c40c2050,72,0x202037487f7909d2ab85540a8e95172a0c437087b15ba2b7a16184eb928f260a0b801730b8819e23f787e68d2d1a5220385dc004d12061f8c0ac85000556145427f821809a4142806684bb13043210afa15e42bc257803dd8d3e00240b2cae715cf2ba232a09408f2927864f349ee93e013da3438488817e285650e0a5714d42bee57c095704db⟩,
⟨2434,0x1b23cd109984940eb05c028012008003c81c40de06802c8140082018,3,0xe7027195cf⟩,
⟨2448,0x19d108003f41d60e106482f81700a9050026410e036,10,0x91b08602b7254f0a86950c1c043900710086c⟩,
⟨2448,0x674734614008003f41d60e106482f81700a9050026410e08003881a00a004101c00c005c020,20,0x1c2016f4a8885cd2b7a17e499a078315821d883e9092a0be8264094093dd27c04f88af013e3⟩,
⟨2522,0xdd5e9bc1f80eb04001e40e206f0340140070030,4,0x18ec312048707d5⟩,
⟨2448,0x33a39a30a004001fa0eb07083241700a9050026410e08003881a00a004101c00c005c020,8,0xec424a83c189310bf226044c81281⟩,
⟨2434,0x6c8c4cc0eb06482a4140099048021c0f207103081640a0030,44,0x2ade570457e93a119e8396c97c934313dc2bfc6968c480f621ed83d98990256a27684c107ca27bc4f8099109ed122205f8a3614c729a857dcaf81198255c3210aec13c3279a57809f187bb0a3019489d584db⟩,
⟨2167,0x375626607d03b01c20d8064830416e0b0054828013208704001e40d0038,3,0x56f443b8e17⟩,
⟨2448,0x6a772ee1fc08e03f41d60e10608184040005,11,0x4205608584266843309ee93e02ba44f880bf12b5⟩,
⟨3097,0x4620e106c03241700b00548280132087,7,0x381874e0e8d1c2254d4a888ed4⟩,
⟨2434,0x364626607583241520a004c824010e07903881840b2050,36,0x132056f44c70c1910d821dc1ce03e60ff620804c1065217244eac65413df27ba4f804f6891102fc50e0afb95f023304ab826d8c842bb04f0c9e695e027c61eec5d00011⟩,
⟨3104,0x7f036c17807e83ac1820b805b82c414c09604001e40d0041,12,0x121a33d06789023251e48d85060a0d27ba4f804889291⟩,
⟨3465,0xdd5edf74de1fc0db03ac1c00c105b82a414009904381e40e2068030814006e030,24,0x189027b863a88d41a5a2624610129113b41f289ef95e32bbc4f984f68d0e122205f8a6394d42bee46607200e02⟩,
⟨2348,0x1b2307583241520a004c824010e07903881840b2050,33,0x883125824a83ff880b0ff620806c495b92a785434a860e1e186848f443a8982250227b40bf15ef2be04ab826d8c842bb04f0c9e68ed417402e309f187bb⟩,
⟨2348,0xd9183ac1920a904c824010e07903881840b2050,47,0x18281f6090d12540e7024685d30b0811585d785a10c5417342f0923d10ea16f49d5905502b84164828865e1258004494095d227c427b4488817e287050fca3614ae29a857dcaf812ae09b63210aec13c3279a2e309f187bb⟩,
⟨2434,0x3f819807e83ac1c20d806082e0132088,8,0x20304a3c74292b520b24f749f01291⟩,
⟨5625,0x45019807903681b00b805b8280132088,5,0x135b201840cc7428e8d⟩,
⟨2348,0x6c8c1d60c9054826412007903881840b2050,49,0xb4c20664a1c7478a092bf248f49d58982252227683e503e62a1856f01cd8d3b1a7034f069f092c1e524f7cae815d227c427b4488817e298e57dcaf81198255c136c64215d827864f34af215e01da82e805af8b7817702e309f187bb⟩,
⟨2447,0xd9189981d60c9054826410e07903881840b2050,47,0x4a3c95a898e0ff6263c8a691541d3836d457f8da91ad854cca82150f1c3456f44360c1910ee2e489d58ca827be4f749f009ed122205f8af81198190857609e193cd2bc03b505d00bb817184f8c3dd8fcd1f6424b095704db⟩,
⟨2447,0x6c8c1d60c9054826410e07903881840b2050,38,0x49808831254453440587fb1c523624a99953c2b7a543ca860e171c3c30d091e8875131e4a044f6817e2bde57c064215d827864f3476a0ba017184f8c3dd8fcd1f6424b095704db⟩,
⟨2348,0x36460eb06482a413207903881840b2050,28,0x1d38353880895f91d0a5430a9a152e1a7634e069e098f1f643f344960bb817182e809008f29279a4f7c8cc12ae09b64f8c3dd8ed4⟩,
⟨2348,0x1b23075832415209903c81c40c2050,43,0x56f09478d3c252221dc82c93051a522e20678886c10ea20804070bb813a6240c45187e311f024b06540f2927ba4f804f6891102fc52b8a6a15f72be04ab826d8c842bb04f0c9e695e12bc857809f187bb⟩,
⟨2447,0x24a0db06703340dc06d02f81780ba05c02dc14c0a5050027410e036,6,0x84e8e041fde2180808914a⟩,
⟨3465,0x24a11286703340eb06e03681780b7050027412e087,8,0x20203fbc9ad109d1c0e381094093df⟩,
⟨3465,0x6eaf53b9a3125089444019e0ce06681d60e106e03681920bc05b82a414009d048023811008703881a00c20500180080022006,15,0x44147ba10f20fa616f457f83b51cb606a06c48e4027c427b40bf12ae⟩,
⟨3465,0x6eaf3a224a07e83ac1c20da06c03241520a004c02400e206803081700ac05402800c0040018,58,0x9bb8d2d169844542fa8abe25ee1e0c56087620fa424a82fa086c1b125630ab4951d2a2e548cadc95bc2b7656e8ade90dc219812841ac836a013401f41ce128113da5078a1c146c2bc8578025d89f927c634f800a00122b9c12e4ae913e21e521f28a6395f702fc4a4495a92ae⟩,
⟨3727,0x6a743f811c07e83ac1c20c104c0184040018,15,0x42056084a1266843309ee93e002fc0048ae704b92ba44f8879492b5⟩,
⟨3465,0xd9189981d60c905482800f207103081640a0030,64,0x1fe2437080884a11d3816286da89810b7a44306eb0da92b185534a9a951d2a2e5418ade15bd1d1e3f787e68d89256a4a444ed07ca250227b44889438298e57dcaf81198255c3210aec13c3279a57805d00b5f16f012ec5dc0b8c13f205f89f187bb1a7c573825c850a125857489f10f29172419489d584db⟩,
⟨5626,0xbe02000fa07902e016c07803b,2,0x49d0954⟩,
⟨3465,0x6c8c4cc0eb06482a414007903881840b2050,47,0x151019685bd06d437586d495062b7a3a3c69495fa1fbc24a81ce07ff10160f983fd88201b122e503290b9227564a044f6817e287050fca7095f72be04ab826d95e017184f8c3dd84bb1a7c573825c850a125857489f10f29⟩,
⟨3727,0x37579d113389283f80eb03c81c40d006102800c0022005,33,0x128f19e24af44868d2d12fc17d42fc87830ec424a81ac85f800fa0f0094093dd27c05078a3614d410ea30d094889da0f94531cafb93e3122227b40bf12ae⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s7 : Store4 := (Q7RupNew.run 7 s6 p7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok7 : (Q7RupNew.run 7 s6 p7).1 = true := by rfl
def p8 : List Q7RupNew.Step := [
⟨5627,0x3757b7dd3783f81d607903881bc082037,12,0x189027b863a88d41a5a4f7caf195de27cc3438a6a15f7⟩,
⟨5629,0x37579d1cbb099c4941fc07f83ac1520a003c81c40d006102b01500a0030,29,0x12972b7c2d30aa41287221a3f341ce0e8f23305790af000122b9c3ca461a1291249448f495e92ae13b41f28a6395f727c624444f6817e⟩,
⟨5629,0x6c8c1d60c905482800f207103081640a0030,65,0xe5b15fe06a0587836a189001f41e009ee0738238067a0fcd253a4430adf154d2b7256e0ade95fd257a4928afd929113b41f289ef13e013da2444af7941e298e5350afb95f023304ab826d8c842bb04f0c9e695e016be2de04fc817e27c61eec00a001210ea390091e8d891a7c573825c850a125857489f10f29⟩,
⟨3465,0x36460eb06482a414007903881840b2050,40,0x26b44a1c94b95b92b7c5524aa51548221a49289488d2d1a52220c441061712541ffc31b880b0ff62080afe8c34247a21d46c4928127be27b40bf15f72be0466095704db17702e309f187bb⟩,
⟨5629,0x11c07583841820a104c01840b6018,16,0x82616602de80d1094243b0862017e09760048ae704b92ba44f88794865e⟩,
⟨3727,0x6eaf3a224a0fe03ac14209803c81c40d006102d8140060018,37,0x5bd082616607de80d109420e708698e8f09760048ae704b92ba44f887948a09275627683e514c715821f4849505f8122257f495714380cbc51b0afb928113da05f8af013e3⟩,
⟨3727,0x36460eb06482a40f207103081640a0030,68,0xb42128431510ce26b42f708aa129725363a70adf15352b7456e0ade8e8f15821f4849515fb0bf01f2894093df27bc4f804f689112bde51b0a5714c723303210aec13c3279a57805d00bb813f219785040a05141205f843a8e40247a4eacafe8d8917184f8c3dd92ae287057dcaf804db1a7c573825c850a125857489f10f29⟩,
⟨2348,0x1b23075832415207903881840b2050,32,0x82a034425088371f7624a81ce07ff10160f9874795fd0cbc362400915ce09722e3028512811e5257489f1017e287057dcaf812ae09b64f8c3dd892c⟩,
⟨1243,0xd9183ac1920a903c81c40c2050,34,0x92509d71a5a4a4463d0d2917103194436080e13a6240c48288a30fc623e049615e119084f8caec07bb255c136ca6a14ae2bee57c065413c3279a27b4488817e⟩,
⟨1979,0xdd5ec884cc0eb06482e011007903881840b2030,47,0x4cb855f1296256c4bdc6968ac013022ecc4aa0ad813c833b04ad85ff1a5223e4adc95672b7c5434a86065209482e489d589ed122205f86a915cf2ba22e8028512ae17742e34af195de27cc4f8caf015e42bd050e0a7095f7⟩,
⟨2348,0xfd07d03b01d00d8064830416e0a9050026410e041,12,0x251e45505068d7d1c2a365cadc950d2a66543c70f1291⟩,
⟨3465,0xdd583f41d60c905482800f207103081640a0030,57,0x3c0073818a86b38bd015fc2ec094507d31a5a45504c48e9c18403230496129127ba4f804f6891102fc4ab85dd0b8d2bc657789f314ae29a857dc61a0e021c8054f0a8615b92a1a5410a99950f1c3c48f43dd905f1b2e2e806a915cf09761428ae893e32bc05790af404db⟩,
⟨1979,0x6eac1d60c905482800f207103081640a0030,58,0x6e68fcd1fdc40283df839c0b0c18f81e005910c542b005d88ad812a827905d70cec12b634a46c495042a325448a87950d2a18387861a123d0f765384a5715f7250227b4488817e1b2e3548ae78ba01770417c25d850a2ba24ab85dd0b8d2bc657789f313e32bc05790af404db⟩,
⟨3465,0x1b220fe03f41d60e106d03601920c105c0264110061,28,0x25a03ad472e155d2a9e30a89af150f2a1a4e6899a128613044f0c9ee93e02bc657789f30d522b9e57449f195e02bc857a094892b5⟩,
⟨3727,0x1b2211883ac1b40d805c0280132088,17,0x135e1c0640307468eed2a223ca4af195de27cc3548ae795d127c65780af215e8⟩,
⟨5629,0x133066417c0b705802a4132087,11,0x45284300e291c803808475905f2a785430a99950f⟩,
⟨5632,0x12508c044219e0cd03d81d60de06e03681b00d006482f81780a004e8264120087,18,0x80e0abe1b702b9c7ba0e011e92427479a8e092014479894093df255c55aca7b1519⟩,
⟨5632,0x334424a118088433c19a07f03d81d60de06e03681b00d006482f81780a004c824010e07203881700ac05402080dc060020,19,0x34b0a1c05f505bc01b404d00ce0b301618b00039c19ac578caef13e600245738ae78f29⟩,
⟨5632,0x34dc26612508c02020f807583681b00c9054828013208703901c40c205c02b0150060020,42,0x7ad0ebb1c12407084e8db81b6437586d08da92c0048f043415fd18584ad86188c32141a284450911e624024a049e6817e2ba24f8c6cb92ae2abe56aca8f15122a1853d8a8695042a1e38689ef93ab⟩,
⟨5634,0x364423010e84001fe0f407583a41c20d806482f814c09604a0240110061,25,0x1a725843e087ff13431860441494d929624024f789f00d5200280048ae715cf2ba24f8caf015e42bd03ca4ae194fb⟩,
⟨5634,0x6c8846019908003e01d60e106c03241820bc05b82c41520a004c81c40d006102800d8060020,42,0x3ee8d2c1a4e507803e836a1b584dc8b011238202421804310859073828307e693cd02fc335867095e32bbc4f9800915ce1e52365c82f95ab2b7a54f0a860e021c803548ae795d127c65780af215e8⟩,
⟨5635,0x26607583241780b705482800f207103081640a0030,59,0x34a0a360cee0bf224344af05fe19e82604429910c2c0423ac64e15e6195027b4488817e19ac31bcaf993f40f765530a880e1a27be3624ade92ae2c0019489d58b921d1e417c6cb8bba17702e3425d850a16f02d7c5d00d522b9e57449f195e02bc857a067084db2bc657789f30d0e⟩,
⟨5636,0x8c02000ff07c03ac17c0b6,8,0x24724a5c94e93cd27bc4f80ad595c3⟩,
⟨5637,0x37afba9da869b81fc0fc07581c40d006102800dc060020,12,0x1a3e1f845a209290fb01f282fa14c728d84a044f6817e⟩,
⟨5638,0x1ba9da869b81fc0fc07581e40e206102800dc060020,12,0x121a17f8469089319d834b0694160513da24440bf0c6f⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s8 : Store4 := (Q7RupNew.run 7 s7 p8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok8 : (Q7RupNew.run 7 s7 p8).1 = true := by rfl
def p9 : List Q7RupNew.Step := [
⟨5639,0xd9107382200ff0758384192050018008003e011,21,0xaf31cb64be49a18afe06900da803e93222bbc4f986a900122b9c573cae893e32bc05790af40f29⟩,
⟨5640,0x37afac80e606701d60e105e028012809104001780b805b028011007c030010007c01c00c,14,0x17b0ab90a8e155c2c3032d0b14522ca1f95d117744f8caf015e4⟩,
⟨5635,0x13303ac1920bc05482800f207103081640a0030,83,0x155419694dc2872519ca3305f912b634a0b040a3720223edc74e03251b7036d41b50da11b520e70b0385bf0bfa43d850609812c085818434160323cc480494089ed122205f866b15f327e81eecaaf956b2ae25464a8695042a66543c70d13df17283624ade92ae2c0019489d58b921d1e417c6cb8bba17702e3425d850a16f02d7c5d00d522b9e57449f195e02bc857a067084db2bc657789f30d0e⟩,
⟨5632,0x9981d60c905482800f207103081640a0030,51,0x581843416041c522840505914d2c0658006c4865217244eac8f31201250205f86870cd619c22d7c5bc12ae177457cc9fa07bb2b7a54cca878e1a1d1e417c6cb8ba017702e34af195de27cc4f7c6a915cf09761428ae893e32bc05790af404db⟩,
⟨5635,0xdd484441fc08003c81d80d005902080dc060020,10,0x305090d112651a8a680d2c28385068a0f0911⟩,
⟨5639,0x3753ac80fe07d832010107e83dc1e80eb070032414c0a0044021c0f207103401840b605902800dc060020,45,0xb1112dc538869614a8295c18a82e68b0a0b7e2bf86d78d67073801f4b01836a1b582f409b9128a257a4f349ee93e02bbc4f984f68d0e00245738ae78f2909761428ae88a11141a4ab85dd13e32bc057900bf0cf4⟩,
⟨5640,0x3753b50d3703f01d607d03c81d80e206102800dc060020,13,0x9290fc22220a6205fe29a22434676128113da24440bf0c6f⟩,
⟨5641,0xd646a6c1e80d5064828013209604401840ba05b,4,0x15803a2c5678bd0⟩,
⟨5639,0x8083ac1920a905001e40e206102c8140060020,69,0xafe1c1e2c3c2df8c460b9a27b83e505f929a8531ca360d282c104ea04af16062c0e33d08aa0e131c52283450913c3279a57984f6891102fc335867092ae177431bcaf993f40f7656acade95042a66543c70d0e8f20be365c5d00bb8171a578caef13e627be12ec28508751868390091e96001aa4573cae893e32bc05790af404db⟩,
⟨5635,0x1b2208003f41d60da064830417c0b7054828013208003c81a00b205002080dc060020,43,0x1f4b01836a073833d094b8dac1f9a408c9af110c246c4a1c9488cd619c2578caef13e60024573879495bd2b8654f0a86154c2a203868747905f1b2e2e809ef8e021c803548ae795d127c65780af215e8⟩,
⟨5635,0x75832417c0a905001e40e206102c8140060020,56,0x19e25824486862a29a852b8694160826bc2f7067a129725364a74b03160327bc4f804f6891102fc335867092ae177431bcaf993f40f764f7cae18e8f20be2ee05c695e32bbc4f985d00d9710ea30d0701123d2c003548ae784bb0a1457449f195e02bc857a026d9607⟩,
⟨1979,0x3ac1920a905001e40e206102c8140060020,46,0x94791542c0c38a49250a0c1420580cb0393dd27c005f866b0ce1255c2ee8af993f40f7656f4a99950f1c343a3c82f8d9717402ee05c695e32bbc4f989ef8d522b9e12ec28515d127c65780af215e809b621d491e9600⟩,
⟨1979,0x1d60c905482800f207103081640a0030,41,0x12e21ab037586d788001f9a16fc1ce05c307801eec720123d2c005410a878e1a1d1e3ca49ef817e1b2e3548ae78ba01770417c25d850a2ba24ab85dd0b8d2bc657789f313e32bc05790af404db⟩,
⟨1979,0xeb06482a40f207103081640a0030,26,0xa19946702b81f0c3dd89ed122205f800915ce2b9e3ca425d850a2ba24ab85dd0b8d2bc657789f313e32bc05790af404db⟩,
⟨5632,0x1b220fe07d82020fd07c03dc1e80eb07003241780a604c82440c205e02d8140076020,24,0x287c52b449c862a1b582f409b9128a257a4f349ee93e013da05f86a915cf2ba24ab85dd0fb427c65780af215e8⟩,
⟨1358,0x6c882020f707583601920b705802a413209103c81840b605001f00f0076020,57,0xbaf0c541490a570d282c001474441882f1868153843015fd14243270af30ca813da05f86870cd619c2578c9570bba2b5656f4a9e150c16142bf86b395042bbc4f987010e40229445508a68e292a66543c70d0e8f20be365c5dc13df1aa4573cae88fb427c65780af215e8⟩,
⟨1358,0x36440eb06c032416e0a904c82440f206102d8140076031,50,0x9680f661f6e36e088a93a31b4236a47ef124a2756443040e054e103c453471493c3279a343841007fb0c6e1ffc9570bba02fc554caaf958d2b565410a99950f2a98544070d0e8f20be365c5dc13df1aa4573cae88fb427c65780af215e8⟩,
⟨1979,0x75832415207903881840b2050,62,0x28e8d282bee1510a1f85bf127237586d48fde1b1220bc9d58868247a1538a82150f1c3456f47478fb412520e703ff880a07cc1fec41007bb255c417c5dd0bb809762e342850ba023cc480494093df1938579865409ed02fc343866b0ce12bc657789f30d971aa4573cae893e32bc05790af404db⟩,
⟨5632,0xd9109981f00eb064830416e0b105482801320710308140060020,23,0x5808646151110b2388083908eb2756365c50a0e021c803548ae795d127c65780af215e8141a2830505817e⟩,
⟨5634,0x2000fd07583801b00c906082dc1520a004c81e40e206102d014006e020,27,0x1890a560bd029a44e6845f15b9191854344960e1e27ba4f80af195de27cc27b40bf0d522b9e57449f195e02bc857a026d87bb⟩,
⟨5635,0x1d60e003081700b00500100074022005,6,0xa1b94ad013418904f6817e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s9 : Store4 := (Q7RupNew.run 7 s8 p9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok9 : (Q7RupNew.run 7 s8 p9).1 = true := by rfl
def p10 : List Q7RupNew.Step := [
⟨5634,0x2000fd07583801920c105b82a414009904801e40e206102d014006e020,35,0x2ad497e0f472ad23864a7d15bb2b7a2b009cd059c17a0580c2c301852c0447989ee93e0264457789f30d520024573879487bb0738573cae893e32bc05790af404db⟩,
⟨5639,0x6b1c2c208003c81c80e206a02d0160082037,8,0x113c534063f95f7295452a0a570d0e⟩,
⟨5642,0xdd4eb202000fc07583601920be05b828013208703c81c40c205f02800dc060020,20,0x2be64fd0b030d2d25362f54adf150c1c3c4f7c9ef13e02bc657789f313e32bc057907010bdc⟩,
⟨5634,0x3ac1920c105b82c41520a004c81e40e206102d0140060020,43,0x31bc45715f329a84fd06940d290b4816180c2960a0c481894b03960219504f7c4f68cd619c2578caef13e61aa40048ae715cf2ba24f8caf015e42bd03ca43dd8fcd141a28300bf08751868580026d8d0e⟩,
⟨2348,0x3f810007e83ac1c00d806483041780b7054828013207903881840a0020,24,0x29585348312090317a033c4646139a251e24b09ee93e013da24440bf0d522b9e57449f195e02bc857a026d87bb⟩,
⟨2348,0x1d60c906082dc1620a905002640f20710308140060020,41,0x9d329a031fc69414aa295052b8312960a125856f4747906f1770580861a08752c00282c5060a0d195027b40bf0d0e19ac3384af195de27cc365c6a915cf2ba24f8caf015e42bd0136c3dd905f⟩,
⟨5634,0x3f81d60e006482f816e0b0054828013207903881840a0020,34,0x3128bd5295834b0a6914d4170c323070a906c26e44f344f6817e1a1c335867095e32bbc4f983dd8e022b56385c67a0e131aa4573cae893e32bc05790af404db⟩,
⟨5640,0x6ea74dc0ff07e03ac1c00c105e02dc1600a9050026410e07903b01c40d006102c0140060020,17,0x16082be634a09fa14d413122e189ef95e32bbc4f984f6891110ea4eac50a017e⟩,
⟨5640,0x4041d60e0064830416e0a905002640f20710308140060020,37,0xc691a52242466a14ce2be631fc6378c722c104af4b010cf41c2628445090ca827be27b4687091102fc335867095e32bbc4f986a915cf2ba24f8caf015e42bd0136c3dd892c⟩,
⟨5642,0x7a82dc1600a90500264110087,8,0x2a2054d06f80e9c2030455082f8e40⟩,
⟨5643,0x3f810007e83d01d60c1,4,0x251e4a449ee93e0⟩,
⟨5638,0x1ba9d3703f81f80eb03c81c40c205802800dc060020,10,0xaf993f42c0c23209ef95e32bbc4f984f6817e⟩,
⟨5644,0x5e82dc1600a90500264110087,8,0x2a2054d06f80e9c2028453482f8e40⟩,
⟨5640,0x1d60e0064830416e0a905002640f20710308140060020,31,0x5818886960b10ea58209d58cd619c2578caef13e60f76417c50a017e2b7a385caa50e162c1458304960d971aa4573cae893e32bc05790af404db⟩,
⟨2348,0xeb064830416e0a905002640f20710308140060020,37,0x5fe170c33d0b058c8c10a628484c08e1511d657f4710107218685820b0515bd1c2e24b04f6891102fc335867095e32bbc4f986cb8d522b9e57449f195e02bc857a026d87bb⟩,
⟨2348,0x7583241820b7054828013207903881840a0030,32,0x25c406b4320150f1b5e20007e681851b8016fc1ce05860b860f002c8892c1b2e354800a00122b9c573cae893e32bc05790af404db1e52417c50a017e⟩,
⟨3465,0xd9107f02000fd07583841920c105c0264110061,6,0x9c7939a1b124f749f01072⟩,
⟨5640,0x364423107583841920a9050026410007902c010406e030,33,0x14d0117c51a064605890b9a3a742df8e060b0c2ee07080e8d095e384474795352a22578caef13e61222365c6a915cf2ba24f8caf015e42bd0146082f9072⟩,
⟨5645,0x3753a6e08083ac1c20c103c81c40c205802800dc060020,3,0x581895a92b6⟩,
⟨5646,0xd9108c01d60c906082e016c09904401e40e206102c0140060020,38,0x6230c5f117e240c63795f327e817f82ff89812c0858186c4960d27864f349ef95e613da34384888cd619c2578caef13e610d0479894095e02bc857a090093ab247a28500bf15bd⟩,
⟨2348,0x3ac1920c1054828013207903881840a0030,28,0xc803f787e6839c07805838b0413ab10d048f449611e624024a044f68d971aa4573cae893e32bc05790af404db0f76417c50a017e⟩,
⟨1358,0xeb07003601920c105b82a414009903c81c40c2050,49,0xd28178a535031208be2c0e32302a7080019503ca44f68cd619c2578caef13e60f760e701f309291014479890092811c044af4b0108ea10ea2078b060d971c2e18dc40e13ab142805f84100d522b9e57449f195e02bc857a026d892c⟩,
⟨1358,0x7583801920c105b82a414009903c81c40c2050,39,0x18942f216070b6c2ee0837854e11d421d49d58ca813da3384af195de27cc1eec50a063707380f980bf0e022a40385840f160c1b2e385c410092c1aa4573cae893e32bc05790af404db⟩,
⟨1358,0x3ac1920c105b82a414009903c81c40c2050,56,0x125a5370a710d2813a8533ca6714d41b122e189250a12191857f46f00e2020e430d02a70cf4103c540cade955f2c18385870b89ed19ac3384af195de27cc365c6a907bb20be20803fd87ff07380f98ae795d127c624a4405092c23cc48040bf15e02bc857a026d9281⟩,
⟨3465,0x6c883f80fd07583841920c105c0264110061,2,0x6c492b5⟩,
⟨5634,0xd9103f01d607f03c81a00c205801f00f0076037,16,0x125a5370a710d28299e5338a6a08d2118027b40bf0cd619c2578caef13e6⟩,
⟨5646,0xd9105e01f80eb03c81a00c205e02c014007c03c01d80dc04001f,14,0x5d786220a4852b82a209d9117c5798af195de27cc27b40bf082f⟩,
⟨1358,0x1d60c906082a414009903c81c40c2050,73,0x46b10ec11f84668b45187020940a50cec0298516469414d029a6533ca6714d42c1c17902df90f62c084ad84ea16021b123230ade8800183241c841793ab10d048f42a7092907381ffc31b880a07cc1fec410092c19504798900928113da34384888cd619c2578caef13e6002457387948d971aa4573cae893e32bc05790af404db0f76417c50a017e⟩,
⟨1358,0xeb064830415209903c81c40c2050,37,0x5df0c4a2d14b03859e0b4221d4b0185bf07384eac2c310551f684164828865e0a9c285065409ed02fc3384af195de27cc0048ae715cf2ba24f8caf015e42bd0136c79487bb⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s10 : Store4 := (Q7RupNew.run 7 s9 p10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok10 : (Q7RupNew.run 7 s9 p10).1 = true := by rfl
def p11 : List Q7RupNew.Step := [
⟨2348,0x1a6e12583ac0f207203881840b0050,35,0x311863b0c5f2be61f284818b8627e82028a6214d018fe57dc494946928d05198a36094a071e32a08f3120125024f0c9e693df2bcc578caef13e613da24440bf13e3⟩,
⟨5646,0x11904001e40e40710350160082037,3,0x31fc4509425⟩,
⟨5647,0xce808701fa0eb064830417c0a9053028013e09d04b024410e01e,27,0x3dbc7ac1521251406a88aa12e21d4a3a702da0dd62b7054c0a8093dd27c0365c00a00122b9c573cae88f2923303f346d790ca⟩,
⟨5647,0x1b2207e83ac1c00c906082dc1520a004f827412201e,34,0xadc92872a924d7888692bd1cb8375c6ab01a72a3c583caf195de27cc365c00a00122b9c3ca48cc0e401f9a38108790daf1aa4573cae893e32bc05790af410ca⟩,
⟨5648,0x6ea41f80eb03c81d80e206102c00f8060020,13,0xc6f2be62e189fa05fe0bfe4f7caf195de27cc27b4488817e⟩,
⟨5648,0xeb07003241520a003c81c40c2050,51,0x52b84070d28168a33b05b502aa0ff65840b0784960918373c2040406081405380ac960e247a21d49d58ca8250227b4488817e19ac0b386a900cd00245738ae78f2909a412ec2a712ae12581eec67095e32bbc4f98ae893e32bc05790af404db⟩,
⟨5649,0x11907581e40e407103081600a0030,13,0xc76170c1f284e814d2298831fca149428284a32a04f6817e⟩,
⟨5650,0x6b201fa0eb07083241820b005482980f207203881a40c2020,12,0x11f256f4a190ef818fe32306540f292ba24f8caf015e4⟩,
⟨5651,0x6b203f80fd075838418207903401840b0020,17,0x90329a033c4a1a128f11f24f749f009ed122205f8ae893e32bc0579094892b5⟩,
⟨5650,0x1ac808c03f41d60e1064830416e0a9050026010e07903901c40c2058,57,0xf5a2664374888a930226cc4e8c9b90475249445282df910c1d3837586d0958c2ab85540ad3154d29f454d4aa095062b7856e8adc15bd2c2658487ef0fcd080c05648f313c3279a3438488817e1b2e466006680122b9c573c79484d2097657449f195e02bc8390094892b5⟩,
⟨5650,0xd6403f41d60e1064830416e0a9050026010e07903901c40c2058,32,0x253a4928adf0d2c19e856e063d0b862c262740a690c7f28525094a159612256a32a09ef13e013da05f866b15e32bbc4f9826904bb2ba24f8caf015e4⟩,
⟨5652,0xcd103ac1820b105482600f207203881840b0050,9,0x1592c223f34410017e00245738ae78f29⟩,
⟨5653,0x3a01c20d806482c01520a60500244114087,6,0x6f015032abe394877c0fde⟩,
⟨5654,0x66881f80eb07083241600a9053028012208703c81c80e2069030816003200a,14,0x156058619a80614af9961518de32309ef817e00245738ae78f29⟩,
⟨5655,0x2f00fc07581e40e206803081600a0030,22,0x62315f318ec4fd03e50d2918be531c4e9890313b22e189e193cd27be5798af195de27cc27b4488817e⟩,
⟨5656,0x1d60c905b82a414007903881840a0030,48,0x106a107c2140cec12b234a02ff14cf29a8585cb0b02ae02b2584465409ed122205f866b02ce019a0048ae70f2909a412ecb0a0e4011d630d0b0916100a9c4ab849607bb1aa4573cae893e32bc0579067095e32bbc4f98af404db⟩,
⟨5657,0x364417807f03f01d607903401840b005001f00f0076020,18,0x3110823176020e8a5708f712062764af309ed122227500bf0cd619c2578caef13e6⟩,
⟨5657,0x36440fe07e03ac0f207103401840b005001f00f0076020,27,0x311863d09552be624b449f13f429b8538869415f7299e5338a6a161913a84f0c9e693df2bcc27b40bf0cd619c2578caef13e6⟩,
⟨5658,0x6c842f010007f83f01f40ee05f02dc14c08003c81a00b004101b0080032014,11,0x2188aa084972b86101894e942b19e827645c30911⟩,
⟨5650,0xeb06482dc1520a003c81c40c2050,78,0x55c95670b0c2b48a9e82d712a621802a608361076125c026841f080c08601570cec28525370a198d2829a4533ca6a161a24944ad8b0c961612520e703ff880a07cc1fecb0c161211d6390065411e624024a049ef13e02bcc27b4488817e19ac0b386a91198019a0048ae715cf1e52134825d96140a9c4ab849607bb2ba24f8caf015e42bd0338426d95e32bbc4f9861a1610⟩,
⟨5654,0x92843a1fc07e83ac1c20a004f825811c061,9,0xf7218604e3c866139a256a4f749f012ae⟩,
⟨5638,0xdd4e9b84600fc07583841820b604f81e40e206102c0140060020,9,0x10f62c085818b068d0e10d047989409201⟩,
⟨5638,0x7583241520a003c81c40c2050,65,0x10f62c084ad84420d28168a33b05b5041f105e24a440507fb2c0c5858adc95062a04540424b8dd61b5e3f7820302ae081405380ac960e10d05848b080ca823cc480494089ed1a1c24440bf0cd6059c354806680122b9c573c79484d2097658502a712ae12581eecae893e32bc05790af40ce109b6578caef13e6⟩,
⟨1243,0x3ac1920a903c81c40c2050,33,0xfc607384eac1f308752c2258381559606019a12ec2a712ae12581eec00915ce2b9e57449f182ce2bc0579067095e809b632a079495e32bbc4f984f6817e⟩,
⟨1358,0xdd5ec8843a0eb070032414c0a004c825811c088030816c0a0020,30,0x9b80d292c122eb83150b0a15fc396c9af01a71b58578caef13e613da05f86a9001400245738ae795d127c65780af215e81e522ee0a5715f7⟩,
⟨1358,0x3ac1c00c906082a414007903081640a0011,49,0x883125220701f487fb104001f41b5054e07804798900928113da0048ae70f29171a21d4701150c283c57dc65f0ea62a66543c70f04bb0a142e806cb8e40247a4eac50a017e1aa4573cae893e32bc05790af40c152bc657789f304db⟩,
⟨1358,0x1d60e006483041520a003c81840b2050,61,0xb10186a25b862f8893121a34b446a0b0a13122bf8645960c1ace3f341ce054e29d05350afb8cc3197c32fc75315332a08543c70f0ca8278657984f68d0e1222335467093df1b2e2e8025d850a17702e34af195de27cc21d4720123d275628500bf0d522b9e57449f195e02bc857a060a84db⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s11 : Store4 := (Q7RupNew.run 7 s10 p11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok11 : (Q7RupNew.run 7 s10 p11).1 = true := by rfl
def p12 : List Q7RupNew.Step := [
⟨1979,0xeb06483041520a104c81c00c205b,23,0x57dc65f14381c5605705048a052bc657789f3017e1aa40048ae715cf2ba24f8caf015e42bd030547948bb8⟩,
⟨3627,0xd6389983fc19907e03e81dc0e1064830416e0a904c821c10007903801700b6041,23,0x24386460cf410b24a7492512b61a5a2538676095b29c234a4afb8cbe1b0823ac7200e021222365ca99950f⟩,
⟨5638,0x23007e03e01d60c105b02c415207003080e0060020,20,0x112634b42ff9604197c283050691912bc657789f3017e10d0479894095e02bc857a060a9201⟩,
⟨5641,0x7c03ac1c20da06c03241820b6054828013207003080e0060020,30,0xb0212b61a5a224c4c085ff197c3860b0315e32bbc4f980bf0d892b7a3a3c8cc0d971aa4573cae893e310d0479894095e02bc857a060a9201⟩,
⟨5645,0x1bd704001f40f205b01f00f0076037,2,0x413882f⟩,
⟨1358,0x7583241820a903c81840b2050,68,0x65a16fc1ab90f60f4258103b992b60efa34b449489e40aaa222867614e1287e583469495f7197c38603ff87fb104058244340e2b1b122e505c8865218683868ae195bd0a9c3a3c3dd8bb809762e342850ba023cc480494093df27bc4f80af195de27cc27b4687091102fc365c6a915cf2ba24f8caf015e42bd0305426d9198⟩,
⟨2186,0xfd07583801820b1054828013207903801840b0050,37,0xe19191856f445f139a175a2f40312862429a852b81e015f7073832f85068fcd23224f749f015e32bbc4f984f68d522b9e57449f195e02bc857a060a8875247a4eac50a017e⟩,
⟨2186,0xfd07583801820a9050026411007903801840b0050,43,0x322c5c3137629a84dc8afb88d41c26330c65f0cbf257a284895c960b2b7a56acb050e1711144f34af309ed1a1c335467095e32bbc4f989ef8d522b9e57449f195e02bc857a060a8875247a4eac50a017e⟩,
⟨3627,0x4ce0fc07583041620a903c81c00c2058,26,0x4bf09090bfe33b0a6a03c01a5257dc1ce0cbe1f9a464441015e32bbc4f984f6891102fc573cae893e32bc05790af40c15⟩,
⟨5641,0x10107c03dc1e20e6064830416e0b00548280132087,7,0x41b09b90e152574469cad58e17⟩,
⟨5641,0x1ac708083f01cc0c906082dc1600a9050026410e08003c81c00b0041,12,0x121233b0a6a0d292bee32f8b048cf41c2628486870911⟩,
⟨3627,0x1d60e006483041520a004c81e40c2050,32,0x119032f8886905e2c125528b060e161c5622289e695e32bbc4f984f68d971aa4573cae893e32bc05790af40c1509b646602a70875247a4eac50a017e⟩,
⟨1979,0xeb07003241820a904c81e40c2050,38,0x31294ae0bbe57dc5a28cbe0b3c580c2df905e073816183dd905514123ed050290510cbc38acaf195de27cc27b400915ce2b9e57449f195e02bc857a060a84db1e5228500bf054e⟩,
⟨3627,0x2660bc03841920be05b82a414009904382000f2058,12,0x19e821885c3153c1918543042c8e2011d639007010d97⟩,
⟨3627,0x3ac1c20c906082c415209903c81c00c2058,37,0xd892c0c56f4b0408681c5653501e015f7073832f85060fcd232220808f312012502578caef13e613da3438488817e1b2e3548ae795d127c65780af215e8182a466061a1059⟩,
⟨5638,0x9981f80eb070832416e0b0054828013208704001e40e0038,14,0x4870cf4197c3230429915b1c2a38804758e402bc657789f31072⟩,
⟨5638,0x6eac1d60e1064830415209903c81c00c2058,59,0x2dd05d509df26ee4e4462a13a1186a33d047f09091172274c676105e29c253504640d29119257dc65413c327bc4f80af30cd519c2578caef13e627be2850ae188682c0c3624ade8c1920e446606cb8e2b20b230d06a915cf2ba24f8c48889ed02fc479894095e02bc857a060a9201⟩,
⟨1979,0x7583241820a904c81e40c2050,24,0x2566482465f16062b4a3064715907220b21eecaf195de27cc3548ae795d127c65780af215e8182a136c8cc054e⟩,
⟨3627,0x197607583041620a904c01c00b0041,4,0x7380fc47e69191⟩,
⟨5640,0x1b2208c03f41d60e006483041520a004c0160082020,22,0xb078dcf081005380ac92811aa4033425d80122b9c573cae893e32bc05790af40f2910ea48f49d58a14⟩,
⟨682,0x6eac4ce0fc04001e40b0041010006402800a,7,0xaa8676095b285634a4afb8911⟩,
⟨5641,0x19a212503c41d60c905802a414c09804001e40b0041,17,0x1209120c56940ac8ef81f8e469c65413df2bc657789f3091100245738ae78f29⟩,
⟨682,0x1b2207583801920c105482601000790380160082020,30,0xb04038c28560aa8afb83f1197c5824720123d10ea4eacaf195de27cc0b386a90a14019a12ec00915ce1e5238acae795d127c65780af215e8⟩,
⟨5647,0x37ae0fd07583241820a905001e40c2050,58,0x5b50903168a32302ac86221df00cb408685dd130236d41b505bf15fc44306d48dd61ace5534a8315bd1fbc23e40ac94d4295c50fca1c142b2bc657789f30911002457387948d971aa4466071595cf25224ad415504d2097657449f195e02bc857a03dd854e182a136c4f6817e⟩,
⟨4619,0xfd07583241820a905001e40c2050,37,0x12cf25ae55407298efb2b44463490592fd234e32f8afb960f256a3ca49e193e02bc657789f30d521c56573c15504d2097657449f195e02bc857a03dd854e182a136c4f6817e⟩,
⟨5647,0x3757a6e07e03ac1c20c905802a414009804381e40c2058,36,0x1c8021a0b0a8489191824242130185080c0ab80ac851519d8256c2c314d4285634a415615f723cc480494089ed122205f816700cd00245738ae78f2909a412ecae893e3⟩,
⟨4619,0x7583241820a905001e40c2050,47,0xb82c30688009c50980c28a371dea0e700ac8e531df656946ef118d25664bf48d38cbe2c1e482c9ee93e02bc657789f30d520024573879491981c56573c15504d2097657449f195e02bc857a03dd854e182a136c4f6817e⟩,
⟨1358,0x3ac1920c105481e40c2050,26,0x729918d07e20e707e30c261412482c1550e2b09a412ec3dd854e27c027b40bf0d522b9e57449f195e02bc857a060a84db⟩,
⟨1979,0xd20674049614007581e40c2030,7,0x170c2b806050b2a27b4488817e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s12 : Store4 := (Q7RupNew.run 7 s11 p12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok12 : (Q7RupNew.run 7 s11 p12).1 = true := by rfl
def p13 : List Q7RupNew.Step := [
⟨4493,0x73039019907583601920b105481e40c2050,52,0x157c4be0560059c17a015c0310809e07802dd09af039c131a1bac8d38cbe295857dca35146c0f7620809e189ed02fc1d5800915ce1e52365c6a915cf2ba230cc5d51397171a2ee8af195de27cc24a44a512ae0a9c4f8caf015e42bd0305426d9281⟩,
⟨4619,0x6f5f64424b07583241600a905002640f2061,38,0x45f0875191835a41ce839c07d21eeca6a146c23cc48044f6817e171a2ee8af195de12522528a870e1a1ae442449408d9720be41bc9f3139727be3548ae795d127c65780af215e8⟩,
⟨4493,0x7583241520a004c81e40c2050,38,0x91e92ff1c2a48408d38cbe2bee482c8c68e1a2b4a55acaaf8d7225024f7c9ee93de27c0578caef0d971aa4573cae8909120be41bc9cb92ae0a9c4f8caf015e42bd0305426d93e6⟩,
⟨4493,0x3ac1920a904c81e40c2050,55,0x37e49b80ac01a502d685e80108012c1678b018e01286615c02df946728d802783dd83e907383ed032f118d20be479890089ed02fc33586708d5200245738ae795d11e5230cc5d51397171a2ee8af195de27cc24a44a512ae0a9c4f8caf015e42bd0305426d9281⟩,
⟨1243,0x1d60c905481e40c2050,31,0x3f2c30d8cbe2bee18686ed84d2097646345c68bba18664ab82a700122b9c573cae893e32bc05790af40c1509b6343879495e32bbc4f984f6817e⟩,
⟨1358,0x7e035010007c83601920b805b82a4110087,4,0x22a835f493511a8⟩,
⟨3547,0x6eaf59022911088741d60e006483041620a9050026410e0800388140082020,50,0x8648d2921fe355805887831ee83b9435e05bf06940d2057f0e5b035a24a41b505f800fa51b0a0f15f725023ca49ef95de27cc1d5876a08201418282c43f08751c04390091e93ab14280050008951e2b720e70ae795d127c65780af20fcd⟩,
⟨3547,0xeb07003601920c105882a414009904381c40c2050,33,0xd071bb60f001ce15cf2ba24f8caf015e42bd034202a715b02a665440a87950d2a183878af315e32bbc4f984f684db23303b507e68a0d247a4eac50a017e⟩,
⟨3547,0x7583801b00c906082c41520a004c81c40c2050,36,0xbfe1734af1160b0b7a4f8c80c10302ba23a1474683c02b9e5430ade039b2b9c34e069e0d3e1bb621f891e887527563ca4ae815d227c428508cc0ed410403f34506817e⟩,
⟨957,0x6eaf34410007c83ac1c20c906082a4140099048021c0c2020,3,0xe701de95cf⟩,
⟨4493,0x4cc0e8070832417c0b70548280132087,6,0x42c8e401c0438804758ed4⟩,
⟨5648,0x6eaf64610007583841920c105f02a4140099048021c0e206102e0140060020,36,0xfc81e4063887620fc41ea449505ff0be821f8436118d2ba20ef462395f4129e256c66a8d2913ca41808d40d0825024f0c9e693df13da05f826d8c3428d8531ca7095f7⟩,
⟨5648,0x6eac1d60d806483041620a9050026410e07103081700a0020,38,0x44985ff1a5a3624b0215bd1dda402843f058610d00268b00039c077a573cae893e32bc05790af41610287057dc8f3120125023ca48cc0ed410403f345068a0c02fc30d06ed8011⟩,
⟨5649,0xd9166882000f907583841b00c905f02e016c0a90500274132087,18,0x91d129623402634ae195b12b56557c7768df4095e402879493c3279a146076a11a8⟩,
⟨5648,0x1d60d806483041620a9050026410e07103081700a0020,53,0x2ee0f201af03d4892900a80ecc2fa01f728d4506c6941436286a50e004d006d0b301618b08887e073821a0ae7918d2ba241808d413e32bda341caf815e22c2000448f3120125025798af195de27cc27b43ab04db233020807e68a0d141805f861a0ddb⟩,
⟨5650,0x3ac1920c105882a414009903881840b2050,28,0x24d446a068415e82bc857809f190182ba23a14ae7950c2b60573869c0d3c1a7c58405c886521bb62834794817e09b6466076a0ba0⟩,
⟨858,0x1ac810e87303181700a004401d60e9064829812c090044021c100071028010406e020,25,0xab625844b881ad01a712520da82fa007d07cc0e708f3128127ba4c88aef13e60028004464615cf2ba24f8caf015e4⟩,
⟨3029,0x3757ac80fe04041fa0f407583801b00c906082f014009904381840a0020,22,0x5ea862a1a5a2f4095e928a27ba4f80aef13e613da380891e93ab142852b8afb93e32bc05790509017e⟩,
⟨3029,0x8083c01d60e006c03241820b0054828013209104381840a0020,51,0x2ea82dc0b7416141790310862a24a42f1c9d50d2917aa384c50909ed2c185828a90151a2b745718a5715f71a0e5798af190111c5254cca878e1e2ba24f8caf015e415fc359c76a15031c2c57a068411a81c2a48f49d58a1402fc136caef13e6⟩,
⟨858,0x1d60e006c03241820b0054828013208703881840a0020,48,0x2c0a2070886960b17aa0d684f69198199221d4b06160a1da8380872014f72a9455a0add0e161918543070f0d0b2be634189ef941e28d8531cafb8d072bcc578caef13e627c65780af215e81a1046a070a923d275628500bf04db⟩,
⟨858,0xeb07003601920c105802a414009904381c40c2050,26,0x9710d581b5e19002df839c0b860f001ad15cf2ba24f8caf015e42bd034208d40e401c2a136c8cc0ed4247a4eac50a017e⟩,
⟨858,0x7583801b00c906082c01520a004c81c40c2050,18,0x74e101111b83a14746950c2a6834e069e035a247a21d49d58f29142805f88cc0ed4⟩,
⟨3029,0x1f20e106c03241820b00548280132087,10,0xa8815341c4638e895a114e235056c460c9198⟩,
⟨5652,0x6eac4cc0e1064830416e0b0054828013208704001c40ce05e,12,0x18ea25b8696924a130233d0afe88531c4023aca7415f7⟩,
⟨5656,0xbf02000fe0710338178082037,2,0x4480893⟩,
⟨5657,0x6c882f811e075838413c091047821c0fa06102c80f8076037,20,0x16c215405a2832d066424e41b515e32bbc4f984f6817e0ca42e445ca05bf27c65780af215e8⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s13 : Store4 := (Q7RupNew.run 7 s12 p13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok13 : (Q7RupNew.run 7 s12 p13).1 = true := by rfl
def p14 : List Q7RupNew.Step := [
⟨5652,0xeb07083241820b0054828013208703c01c40c2059,66,0x35f15322a1c540c6d4961912521e881ce080a0f4c1df01f305ff21ec2604b0212b61a5a586043f08682c28573c62315d1129e4f8caee895b2bc034a4af214e829c250fcaf98d892bd057dc6830d081a0e2f54ade8c1923cc480494093c3279a4f7caf315e32bbc4f984f6817e0eac466076a0ba0186819485c88b94⟩,
⟨5650,0x1d60c906082a414009903881840b2050,25,0x15e81a1057908d415e01d3c4f8c80895d11d0a573ca8615342b9c34e069e0d3e2c280d68b090f2909b6466076a0ba0⟩,
⟨5652,0x8003e41b00c905c02c01520a604c8258114087,10,0x74210182a2049a8a9a15b120ba36708d40ed4⟩,
⟨5657,0x4940f8075828413209003c01c40c2038,19,0xe701f315cf0f8657449f195e02bc851b0af415f71a10341caf315e32bbc4f984f6817e⟩,
⟨5652,0x4001f20d806482e016e0b00548264114087,3,0x58507200e02⟩,
⟨5650,0xeb064830415209903881840b2050,23,0x3ab8a9a15b01a7858508d4161910fc48f443a93ab1f64282450290592c243ca426d8a1402fc466076a0ba0⟩,
⟨5658,0x7583041620a904c81e00e0061,14,0x66809e6197e28348c893df2bcc28500bf0ce1182a578caef13e6⟩,
⟨5659,0x1d60e906482a40f0070,9,0xcbf1a0c469c8d413df2bcc578caef13e6⟩,
⟨5660,0x12503ac1b00c906082c01520a004c821c0f0070,14,0x82f12b3197e34185ea93ab247a38549ef95e62bc657789f3161b⟩,
⟨2536,0x7583241820a904c81840b2050,31,0x3340b0a0cbf247a27a09d58a0920b25870b0d0d522b9e57449f195e02bc83384af40c152c242e8079493df2bcc578caef13e609b628500bf1198⟩,
⟨5650,0x6eaf64419907c03ac1c20c906082e016c0b104c82200c2020,20,0x112617fc6968d892c0856e4a88950d10402834506087e10d0479894095e02bc857a0900817e⟩,
⟨5632,0x3e01d60d806483041620a904c821c0c2050,41,0x5cd076616fc2c30e10095e584843f08682c000f001ce15cf2ba24f8caf015e428d857a0afb8d081a0e479890092812bcc578caef13e613da466028c0ed410403f3461a0ddb140a05f8b0d04db⟩,
⟨957,0x1bab08003e41d60e1064830416c0a905002641200870388184060011,20,0xec41ea449505ff0be821f843615d1077a02c41e0128113da0044a3615f712b634a4830017e⟩,
⟨5661,0xdd583ac1b00c906082c415209904381840a0020,44,0x26ba42587768df41c1240282de8b830b0817345b685a417a017fcb080f2927be57489f111981a52418043f086c2bc857809f195d12b9e0e701de918d2350283061a16001bb6586826d8a05141a05f84100fcd⟩,
⟨957,0x6eac1d60d806483041620a904c821c0c2050,38,0x931898d212c557c7cc8eed1c20380480505bd0b08170c2c8961d2b9e0e701de8f2927864f7cae913e223303b504100fcd141a282c8c691a82c00283061a0ddb2c34136c502817e⟩,
⟨957,0x1d60d806483041620a904c821c0c2050,56,0x1ddc38042df8d1f0b9a17d41d982d328d850e069405a42c2001b40670598078016181ce16112b9e21f8ae8886827c657b4af815e2077a463483011a82c0030d06ed91e624024a0479493e02bcc578caef13e613da28508cc08201f9a28345060a0502fc586826d8011⟩,
⟨957,0xeb06483041620a904c821c0c2050,49,0x15bc211e4e685ee0d2905a62f40312809600da580c067039c0c821618ae795d127c65780af214ae287041bcaf415f71a10341c839906c20d6296c0c283bd00224f749f013222bcc578caef13e613da2a4426d8a1413d03f34506817e⟩,
⟨957,0x7583241820b105482640c2050,26,0x80c0e8524d446a08398d082bd05790af013e32ba2573ca8615b02b9c34e069e0d3e077a28145068f2902fc136c8cc0ed4⟩,
⟨3547,0x4cc0d806482f816e0b00548280132087,2,0x70f15fd⟩,
⟨4192,0x1b50d9085f82f80e607202000fe07d03880f0076037,4,0x12aa311849f0889⟩,
⟨5632,0x1babda869b82020eb07083601920c105802a414009904381f40e2061,34,0x1ce0640078017d4405092920c021a06ed8d2d18584ad850911e624024a049e193cd2bcc578caef13e613da466061a146c29c253a0afb895b02fc573cae893e3⟩,
⟨3547,0x3ac1b00c906082dc1520a004c821c0c2050,49,0x7e1101424a44968d2d19e849284c08c8c10a6376c70a8e1e11d64798900928113da30d0af98d0627be531ca7094e82bee5780af215e812b634a46c48d081da856f460c91981a0e2f541ad161c14280ef4af315e32bbc4f9826d817e⟩,
⟨5635,0x1bd7d3702e815c0ac04001f40e204101b8080022005,11,0x1e8449487a90ee617d02fc80b107cc51b04ad887e⟩,
⟨5648,0x36a1a6e0b805001d608003e81c40d005002080dc060020,4,0x12521f842fa1281⟩,
⟨3547,0x3ac1b00c906082a414009904381840a0020,66,0x55c858615a4169031105e40b7e43d8b020d2d20c024a44051610191820001ce16031e524f0c9e689ed13d00044ab5946c295c531ca7094e82bee256cae795d127c658006948d891da856f460c91982be634189ef8d072bcc578caef13e610d0376c8f312812bc05790af40d0817aa0d68b0e0a1402fc0ef426d9201⟩,
⟨3547,0x1d60d806483041520a004c821c0c2050,20,0xc803f781ce03c01bb6573cae893e32bc05790af40d0817aa0d68b0e04db142805f88cc03bd⟩,
⟨2536,0xeb06483041520a004c821c0c2050,43,0x34a494505a417a018902c306412ba24f8caf015bd2bc852b8b050e172c1857a0afb923d1a10341c9d5907320d841ac52d81851bb64f749f015e62bc657789f309ed1522136c50a017e1da827a01de8011⟩,
⟨3547,0x4940f807803ac14209904801e00c2038,8,0x197e586468313df2bcc578caef13e6⟩,
⟨2536,0x7583241820a904c821c0c2050,18,0xb0a10731bb621f891e887520bc4eac7d90a0920b227a079484db142805f88cc03bd⟩,
⟨858,0x3ac1920c105482640c2050,25,0x35a2568282475711a820e6305068415e82bc857809f195d12b9e54d0ad815ce1a7834f84f403bd1da83ca40bf04db⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s14 : Store4 := (Q7RupNew.run 7 s13 p14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok14 : (Q7RupNew.run 7 s13 p14).1 = true := by rfl
def p15 : List Q7RupNew.Step := [
⟨957,0x3757ac8075838019a0c906082c413a0880438184058028010006402200f,37,0xe5b03582bf8ade834a21a61af02ff84dc1252124091e85f82756479894095de27cc27b450a0820141a0050a29146c2bc057901b5049704120138066801109c805f8a1595f7⟩,
⟨957,0x1f00eb06c03241820b1054821c0c2050,63,0x440084e850d222a3ce079d15892a3a545cab3956b156a434497b83bd15801618037806d00dc0c945dc01f7168a01f402704fc09f20e700ac865a0976573cae893e32bc05790a15941e2bd057acafb8d081a0e4a049ee93222bcc578caef13e60eac136c50a035a10403f345068a05141605f80088d97⟩,
⟨2536,0x66884ce14008c02601200800388104078005,4,0x1180e7025d95cf⟩,
⟨3547,0x6eaf3a224a07e03ac1c007103080c0022005,20,0xf4424a83d487720bf017fc05883c023cc480494089ed10fc21d49d5946c2bee256c694817e⟩,
⟨3547,0xd9183f01d60e006082c413009003c0184050005,35,0xbc03c80054009a0e0c104892a0f5212402fc05ff099c033425c839c1bb657444f4095b28d850ac69495f7182857c094095d227c427b4410087e10ea4eac50a017e⟩,
⟨5632,0x1babd3703f01740ae05602000e204101b8080022005,3,0x580c69495f7⟩,
⟨5649,0x6f5f6440f907583a01c00d806483041700b1053026012008804381840a0028,47,0x396c57f01ac0694490035e0bb812522d14702006e06d417e0133803c02a207dc03e946c2856507894093df2bc657789f309ed1040283400a123d10fc21d49d58a1402fc196802704bb00220e70ae795d127c65780af215e8⟩,
⟨100,0x1a6e0a003ac1c00c1058826012007103080f0050005,24,0xdc1af003205cd0f5224a4a1405f90bf027a094089ed104021f843a93ab142805f825d865a0738573cae893e3⟩,
⟨5652,0xd9105042000f907583a01c00d805f02e016e0a004c024010e07d030814006e030,37,0xdae17b8548c3151240175c2ee01b50b4500fa099c01e01512958506ca13946a28d251a09ef95e32bbc4f984f6887e02fc196802704bb00220e70ae795d127c65780af215e8⟩,
⟨5649,0x1d60e006c03241820b1054821c0c2050,37,0xcbe00c857dcb0a095b1a505844af00cd62bc83384af40ddb1c8048f443a93ab2bc657789f3075609b628508cc035a104046447e68a0d141828140bf00111b2e262c8d403bd⟩,
⟨5652,0x6eaf4dc0fc07c83ac1b00c105882601200710308140050005,44,0x249833c46968421106a24d0a100929032e1af003b0868069c0d6010481f700fa02c4b0004fc0bfe013827200cd0738056432d04bb2b9e57449f191e624024a044f68820141a0050a0f142b2bee256c694817e⟩,
⟨5657,0x1a9dcd1047022010007c83ac1d00e106c03241780b8050026012007d0308140060005,23,0x40609350f352b5c5474ab4156b156a434497b8ac100de0c942c301f7012c01381ce065a0976573c9ee9322⟩,
⟨5661,0x353b9bacd183a01c20d806482dc14c08804380bc02200f,13,0x155a034e361472d92f91c082bfc2de834a068c0050008836a⟩,
⟨5662,0x10007f83e41d60e1064830416e0a9,5,0x15ae2b8046809271259⟩,
⟨5663,0x6dfb6460e404001fc0fa07103501a408203b,12,0x12e431cc63a8c3f12aa24d049f14e129d057dcaf8095b⟩,
⟨5664,0x37afa9dd2166eb3460e807083601920c105b82c414c08804381f40e205001e00a0040011,8,0x2c3a1aec03e80b110400044a0f15d1⟩,
⟨5664,0x1b2307583601920c105b82c415208703881840a0020,52,0x12aa31204be0c710fc81e401c187ad0bfe139025c839c2c4024a8b0f87d61a5a58787200ca825024f0cae913e213da365ca6394e112b65784b0c95e02c281d58a1c141e2bee34a4af8098b2c2246a01de801114162814506817e1f9a20801ad1198⟩,
⟨5657,0xd9183ac1b00c906082c415208703881840a0020,56,0x1722253c0f58c48009a31c425c82f00fc80e703c800b1023a1d883f107a9125417fc2fa087e10d858809408f292ba44f884f68060285651b0a6394e112b65744b0c95e02c281d58a1c141e2bee34a4af8098b2c2246a01de801114162814506817e1f9a20801ad1198⟩,
⟨5664,0xeb04c02400c2021,7,0xe7025c83c0099c57489f1017e⟩,
⟨2447,0x6f5f64424a08003e41d60e8070836017c0bc05c02dc1520a004c022010e06102800c0040011,37,0xd7d131e54d4a8e95172a8248fc8688bb8158016185a2806f00da099c01e01f72856507894093df2bc657789f304e402fc013825d95d127c65780af215e8002223ac61a0e40⟩,
⟨5665,0x19a2070826012007d038818407803801800b4040005,9,0x2ee00441e40037011d009c12ec1ce15cf⟩,
⟨5666,0x6ea73440fc07582600fe06102800f006c0300178080022005,19,0x65c104803c284e507c1a3146828cc01f42fc85fd0f5a27b400a00cd09c805f802704bb⟩,
⟨5666,0x3ac1b00c906082dc1620a904381c40c2050,64,0x126e2d145ca0c4e04ce00f00ac8955284e5370a71146828ce51982fc8934127c24a435e16222c42256c6960d28131e5878475928113da1d5850a1198104028345060a051416365c4c591a8077a30d0b088cd619c2578caef13e609c805f802704bb00220e70ae795d127c65780af215e82c3258801ad0fcd⟩,
⟨5667,0x6f5f591a9bcd103b01d00e106c03281920c105d02c411008704001400820370140080022008,25,0x155c1b0a55a057f0ab50694434497b86bc15801618494806f00da01b819285f403ee01f4a36141e10400044af015e4⟩,
⟨5668,0xdd4eb204fc0fc07583a01c20d8064822010e06102800e006e0300178080022008,25,0x156c2ab43dfc87e0d851cb62a8857f05bf00de0d281a3036a03ee01f42fe87a9264457789f3017e00224f8caf015e4⟩,
⟨5657,0x1d60d806483041620a904381c40c2050,80,0xa3c159049d0eee092e2d14696015104ce082410e1060284e5370a2c94e228d0519ca33082f0be8222049486bc2c4858844ad8d282c4621a0b11004e09c803341ce15f30976573c9fa15d12c284f8caf00cd62bc83384af4161923cc48049408f2927864f349ef93dd27c04c88af315e32bbc4f984f687562b9228504100a0d141828140bf16201f9a0d680088d972c22262c8d403bd⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s15 : Store4 := (Q7RupNew.run 7 s14 p15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok15 : (Q7RupNew.run 7 s14 p15).1 = true := by rfl
def p16 : List Q7RupNew.Step := [
⟨957,0xeb06c03241820b1054821c0c2050,43,0x21a0b11898f009c0e7025d95cf2ba24f8caf015e42bee57a065f0c152c3246a0b0883bd23cc480494093dd2644578caef13e613da1d5850a1198104046445068a0c140a282c0bf16201f9a0d680088d97⟩,
⟨2447,0x7c03ac13009003c0160082005,14,0x9f195d12bc00564af2142b2bd057dc6840d072bcc578caef13e6⟩,
⟨5649,0x1b2307583801b20c1058826012008703c01840a0028,33,0xaff2bc038d09f185bd17b85744a918b0c0bc618940af95bd19ec52b8a1592b71a5657dc6ed95f027c427b45060a052c40263c5d00011247a4eac50a017e⟩,
⟨100,0x3ac1c00d906082c415209804381e00c2050,20,0x1c560190a350598285216180ac95cf2ba24f8caf015e42bd058440bf07561f9a2e800c28011⟩,
⟨100,0x7583241820b1054821c0c2050,10,0x9840064131e2e801de801102fc136c1ad0fcd⟩,
⟨957,0x6eac4ce1fe07c83ac18207102080f0060020,7,0x34b492705f5247a21d4a3615f7⟩,
⟨5649,0x668c33c0eb070835017c0a0030814007e0300100064022005,25,0x11001ee82d302de849709f20d381b502170412023803e804e019a4f88272017e2bc85780a0f142b2bee57889f195d1⟩,
⟨459,0xcd187381d60e106481840a00300100064022007,22,0x57d90fc25f22bfc0e2036a0b7a08000e581b927bc4c889f104e402fc5780a0f142b2bee57889f195d1⟩,
⟨100,0x3ac1920c105882a40c2050,51,0x5844000126203964eac1de85ff12b64adc8d402be19f03050684141e2bd057dcaf215e22bc04f8c27215d10972573cab6951f2b8456f0ad8039b2b9c34e469e0d3e00c858805028a0c141a3f344100f292ba057489f104db142805f88cc035a⟩,
⟨140,0x1ac813385c028011808803ac1b00c906082a410e0710308140040011,42,0xab70f801ca44bd872d8c8c15fc1f281a5035915801e84037836a0ee624a40fb807d0f0624c41f3008c23cc480494093de264457789f309ed2b9228500bf0064009c12ecae893e32bc057901ad0011⟩,
⟨459,0x1f00eb07003241820a9048021c0c2050,54,0x7728d56040c4ae850495302abe30487528ef8197e586c046004e0738381087b84bb2b9e0544ae893e32bc05790a63946c285650785d015e82bee263c6830d081a0e4a0479493df2bcc578caef13e609b601900088d972c400d6843a8e40247a4eac50a017e⟩,
⟨5649,0x36462670fe03f81d60c104c02401000780388104040005,28,0x194033449504b92bb01d881ce15d10f4c1df01f309e80bf2224ca36142b12b634b4afb8cf82be04a049e193cd2ba44f8843f0875⟩,
⟨140,0x6f5f59026708803ac1b00c906082a410e0710308140040011,4,0x118531ca36142b⟩,
⟨140,0x3ac1c00d8064830415209004381c40c2050,53,0x62a17602eb8a56021528d417e44ad8d2c1a50023003b01f70bfa0f98046804e019a0e7025d95cf2ba24f8caf00cd62bc83384af416112bc657789f309ed09b60044b10035a10fc21d495b95bd249c570c77c11a81e520190720123d275628500bf01cb⟩,
⟨5657,0x24a0ff03f01f20f0075838013009003801840a0005,23,0x2eb83140b4509f813e40ac84bb2ba24f8caf0142b2bc834a4afb95e8197c3054af195de27cc27b40bf1620⟩,
⟨140,0xeb07003241820a9048021c0c2050,46,0xa3503b3011a50a41ce058602be12ecae795d127c6578066b15e4030a3384af4008c2c22586492712b72b8656f477c0ea72350072c720087e247a21d49d58f292bc657789f309ed09b628500bf00640022365cb10035a⟩,
⟨459,0x1f00eb064830415209004381c40c2050,61,0xe4010d03a70b00101111f23cd4ade15352a3a55a8ab58ab521a24bdc56010ca00de0c942c301f701340f98048804e073812ecae795d127c65780af21438283c2e44af415f7131e342068391e624024a049ee93222bcc578caef13e613da136c50a017e233001900088d972c400d6861a008c⟩,
⟨5649,0x6eaf3441c007c83ac1d00e106082e016009804801c40c2005,22,0x88610ca130216182fe009a07cc02445c884e40738056425d95cf142805f8b100c34256850aca1c15f7⟩,
⟨5657,0x1b23cd183e41d60e1064830416e0a904382000fa071028010402200f,27,0x587c49507d60ec434b4b0e961e1c8032a094093c327c4365c95a098b261046a0af015e127c657441f300b10022256cafb95f0⟩,
⟨5657,0x6c8c1d60c906082a412008703881840a0011,38,0x3b10358125417fc2fa087e10d8586403e80b107cc4a044f696201316256c67c04db2b7405f8a0f146c2bee5744b0895f02a943abc9840d97256846a00e5808c002201901ad1198⟩,
⟨5661,0x1babcd183e41d60e1064830416e0b0054821c08203f,17,0x5bd21d817608860d2d22b2587872013e22330552875793081b2e4ad08d40981⟩,
⟨5661,0xdd5e68c1f20eb07083241820b0054821c0e206101e00e0060020,24,0x220a4a6c2de8d2d0b9a17d4436161d130217fc9ef13e027c405f84c595c01d5e4c206cb92b4235051b0afb95d1⟩,
⟨5662,0x36a5b2307c83ac1c20c906082dc1600a904382000fa07101f00f0076031,20,0x12e433d03fb937f127c56c46968ef82c3c390079493c3279a46a098412b429c253a0afb95f0⟩,
⟨5666,0xff07001fe0f907583a01c20c105f02c01520a0,13,0x12631dea4e448a692972536443079493df27bc4f808cc12b4⟩,
⟨5667,0x37afac9cdd668f2ee09e04c018407c03c01d80dc040005,9,0x4540a0812382de8113285612e4ae9082f⟩,
⟨5657,0x36460eb064830415209004381c40c2050,50,0xb1110f621d8588c69680ca10d85878495080b0ffe587406684e409720e70b0c95e42bc04f8caec15d12c22256cafb8cf82be04a049e193cd2ba44f884f6817e09b64660008962006b45528add15c01d5e4c206cb92b4011801908d401cb⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s16 : Store4 := (Q7RupNew.run 7 s15 p16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok16 : (Q7RupNew.run 7 s15 p16).1 = true := by rfl
def p17 : List Q7RupNew.Step := [
⟨5661,0x1d60c906082dc15209004381c40c2050,49,0x7d28360d20a1405ba15fc02387040db81cb61434750137624c44900ad88ef81c803ca49e193df2bc657789f3119800225880a900eaf2610365c95a008c00c846a00e595eb09760d681f3039c2b9e57449f195e02bc857a0b0c817e⟩,
⟨5662,0x6f5f4dc0ba05702b010005002080dc06002e0100044010005,8,0xf421dcc494806e0be807dca36141e⟩,
⟨459,0xeb064830415209004381c40c2050,71,0x15b469600a0016a4180036942729b853880fb946828ce51982fe85f4111024a43d087732c42256c694161e2c4821a0b0e95f307cc4fd002704e40738584425d95cf2ba24f8caf00cd62bc83384af416192a943abc4c592b4261046a00e591e624024a049e193cd27be5798af195de27cc27b48cc15c9142805f803200111b2e58801ad008c⟩,
⟨5649,0x3c41d60e106081e00e0061,2,0x60912b3⟩,
⟨140,0x7583241820a9048021c0c2050,75,0x404477a85832b621590935052419e220e84a9893a12520fa42ff8981221843284ad85862a945468a7b8d29168a0268757898b01225384a1c12b409f813e45c88ba02bee33401f88cbe197e5844272039c0976573cae893e32bc0579067095e82c3630540e58c34011858808f3120125023ca49ef95e62bc657789f309ed09b628500bf119806b401900088d97⟩,
⟨459,0x7203200e806c03341920b00500244110087,4,0x1b703af073c0fdc⟩,
⟨1582,0x3e01d60e807003601920c1054821c0c2050,54,0x5ee0dae21ee36bc317014e0b0c140c08406201580072ca82951e2a6854c0aaf8afe1d4a3be06ec8f2913da01900088d971c8048f4a159438295c0e30afb8d072bcc578caef13e610ea4eac50a017e0808023026904bb2ba20d689f195e02bc857a068404db⟩,
⟨5657,0x7c03ac1c00c906082a410e07103401840a0030,66,0x87f90e61ace4a1c94b929b2a0a56e4adf15832a985524aa40bb82218140c95e924a2c104a446968d29168858403ec07ca27bc4f808cc00641b2e48f4af98d0627be50aca63838c0808023049485f810fc21d49d589ed09a412ecae8835a27c651b0afb8d072bcc578caef13e6142805f8af015e42bd0342026d9281⟩,
⟨5661,0xce8099c2300eb06c83041520a004c024410e041,9,0xdcf029c06145d012811428004443a923d⟩,
⟨5665,0x6f5c1c008003f81840b605001f00f0076020,5,0x62a10462ec0a570837⟩,
⟨5667,0xfd07c03ac1c00c906082a410e06102800f807803b,59,0x43fc8730d6721924a5c94d95052b7256f8ac1954c2a92552088612bd249434b4b108586082a2ee0281960825224f7c9ef13e013da46600320d97247a50ac1c615f71a0e5798af195de27cc21d49d58a1402fc101004604d2019a12ecae893e32bc05790af40d0809b60d680088837⟩,
⟨1152,0x1f00eb07003241820a904381c40c2050,44,0x80c1200281860d1a52588c49487ff10141fecb0c8c8c0c5c587406684d209760e30ae893e32bc05790a1595e82bee342068391e624024a04af315e32bbc4f9826d835a00221010046087e10ea4eac50a017e⟩,
⟨1582,0xdd5e6884ce0fc04c01fc0e606102080f0040005,9,0xc213ba335c91e887e10ea57dc06684bb⟩,
⟨1582,0xd91e9073442670e403f01f20eb0740380192098048821c0fe07d03881840a0020,33,0xb6d0c5422345860b1115fe5790af00929019457d066a862e1bdc03340af84bb25024f0c9e693df13da004443f095b285652b8a7415f72be0224c0bf0875⟩,
⟨1582,0x36461fe0fe07201f20eb07403801920c104c024410e07803881840a0020,34,0x624014d2c3e222441b892a2bc2202c9f195d10c5c20281de94e812b634b4afb8cf82be032a08f3120125024f0c4f6801110fc21d495b924e247a4eac50a017e⟩,
⟨5657,0xdd5eb204941c80c803f81f80f907583a01c00c9058026012208804381840a0020,26,0x3150ad216182b0057f01cb1ace057c1c614ae285634b469495f72bbc4f984f6817e0022101043a93ab2ba24f8caf015e4⟩,
⟨5667,0x364416007583800c205c02d0140040019,9,0xb4509f2188431215e32bbc4f984f6817e⟩,
⟨5668,0x1bd7d91092839019007f03f01f20eb07403801920b004c024411008703881840a0020,35,0x22345888893168a347c5668ad22c4618805600afe0396359c0af838c29d052b8a1589ed02fc004420208752756335867095e32bbc4f9825d95d127c65780af215e8⟩,
⟨5669,0x3ac1c007f03e81c40c205002780dc060020,17,0xbca0c541f904b794ac29885388a35146928cc17d44f6895b112605f85888b0c⟩,
⟨5670,0xd9103ac1c007f03e81c40c205002780dc040019,27,0x2d145d704fc09f218a831294ac29cc25bc49f0929101458945860b1123cc480494095e32bbc4f984f695e02bc857a0449817e⟩,
⟨1582,0x1fe0fe073839019007c83ac1d00e00648304160098048822010e07803881840a0020,30,0x57a0fdd1b62396c57f16261a5834a0b1204bb2ba24f8caf00cd62bc83384af4062e27bc4c88af195de27cc21d495b924e247a4eac50a017e⟩,
⟨1152,0xeb07003241820a904381c40c2050,37,0xd561c0843dc6d785bd094212ec2e184ce0b2219783171505249c54d0a9815c32b7a55c4aaf8ea51df046a02400f292ba44f8826d835a00c8365c0460e40247a4eac50a017e⟩,
⟨1152,0x7583801920c1054821c0c2050,41,0x4bb099c5744b0c93e32a0a493895b95e02a68570cade955f2bc833407528ef819c257a065f0cbf2c3630542400fc71c8048f49d58f2927be5798af195de27cc136c50a017e06b401906cb808c⟩,
⟨1582,0x4620e807083241600a90500244114087,4,0x1b6a36a477c1506⟩,
⟨5653,0x1d00e106c03241600a90500244114087,6,0x7240e822c2a365caaf862e⟩,
⟨1582,0x1babd6403ac1d00e106483041600a9048821c0c2019,20,0xb0c0ab00c28ba02c2a23e4ade862e1e5205f803000111f8650e0afb95d109a44f8caf015e4⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s17 : Store4 := (Q7RupNew.run 7 s16 p17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok17 : (Q7RupNew.run 7 s16 p17).1 = true := by rfl
def p18 : List Q7RupNew.Step := [
⟨5657,0x3757ac807e83ac1c20c906082c015209104381c40c2019,49,0xb1112dc34b467a124a08ea21a0195832c2294179074e09810b7e2bf86da836a221837586b60da92a9a54d4aa095062b7a23e495a929123cc480494095de27cc27b40bf11981b2e3f0c7ef1438287e53a0afb95d109a44f8caf015e4⟩,
⟨5668,0xda86c8846017c0b8047023010007f83ac1c20be04c02440fa07103401840a0005,38,0x56c0b2015722c3c2c30c46082627805a2810d15fc16fc5b61343220a4a5894d95c32ad64f0c9e693de27c05798af195de27cc27b426900cd097657449f195e02bc857a04ad817e⟩,
⟨5668,0x6d4364417c0b804702300ff07583841820b705802a414c09804882200fa07103401840a0005,10,0x8a6910c1d385534a9a962424944ad88cc0fc3⟩,
⟨5670,0x3757b5007e03ac0fe07103401840a0030,14,0x6230c750faa1f289e193cd2bcc578caef13e613da05f8a6395f7⟩,
⟨5670,0xdd5ed4364426607e03ac18207f03881a00c2050,36,0x16d62d144a98bb0178625bc5bf8c75188c2554496893e12521ffc405162623cc480494093c3279a5798af195de27cc27b450a14e129d057dcaf015e42bd0256c694817e⟩,
⟨5668,0x36a1b220be05c023811807f83ac1c20c105b82c0152098048822010e07d03881a00c2050,3,0x58907200011⟩,
⟨5671,0x13605b019c08203e01b80c803e019,5,0x6b008b6131c23984e4⟩,
⟨5657,0xf807583241820a904381c40c2050,65,0x16042a0c43d86eb05bf2c4e3118064882f12521ffc405161010d0589095b0d2d2c4c256c694961923cc480494093c3279a27b46cb8c341f863f78af98d0627be50aca1c145f28d8531ca7095f709a413900bf00cd0022323031704bb2ba24f8caf015e406b457a06840d072bcc578caef13e609b612000460064⟩,
⟨5657,0x7c03ac1920c1054821c0c2050,20,0x2c36586431704bb2ba24f8caf015e42bd0342068395e62bc657789f304db06b401900460480⟩,
⟨140,0x3ac1920c1054821c0c2050,9,0x1615261046a0b0c8fc3090002307948064⟩,
⟨1152,0x33a21fe07c83ac1c00c103e81c40c2020,21,0x5240a9424f83068837125434b440587ff249c0ef491e93ab250227b450a15f72bc44f8c4ad817e⟩,
⟨100,0x1d60c906082a40c2050,60,0xb080ab48620bb8057c0f988861240073645cc6a70ecd252844a8757137f24d4453895a130809004adc8d40cf818283420a0f15e82bee5790af115e027c61338ae884b92b9e5708aa615342a5c56f0ad815ce1a7a34f069f008c00c80d688cc12011e524f349ef95d02ba44f880bf04db⟩,
⟨140,0x7c03ac1920a9048021c0c2050,55,0x4dc06fc8d2915802d685e800960210167804d0e020ae021a025d835010fc139048d807d0c1618141f483c012522ea81ce094a17744e5cae891c627c65780af2146c28705078af415f71a10341c8f3120125025798af195de27cc27b40bf04db0a5c4ab80320011⟩,
⟨685,0x359026612587202380eb0740360192088043818404001e,8,0xae04f8c08415e0154e57900bf0011⟩,
⟨858,0xdeb86c41f20eb06482a41320870308140060011,28,0x10fc21b01ef1061055a0d40305807d078027b40bf052e255c0190008941e287051b0aae123d1af254c88398d9723504664a871538⟩,
⟨858,0x36460eb06482c4152099048021c0c2050,29,0x87e10d81f08ae895cf07380d686bc95322a1c54e07d2082023cc48040bf12ae00c8365c8cc91a820e602306648c1409b651b0afb95f0⟩,
⟨4193,0x11803e41e40e0064830016e0b00548264120087,22,0x9ae910424a23e78934900a2018406074215282a2054d07528e151c8038089570d97233246a083995b1⟩,
⟨5657,0xce8072028011c07583a01b00c906002d811008703080c004001e,20,0x10d0578043f0abf0bf604202cc0d870ae04e5c8f3120125024f804f6817e00220ab491e92ae⟩,
⟨5657,0xe4050023811007583a01b00c906002d811008703881840a0011,14,0x43f086c07bc58641a8060b00fa0f981e009ed02fc14b89570011⟩,
⟨858,0x1b230758324152099048021c0c2050,34,0x3e1087e101621b049515d11292573c1ce161920c2557c6ce035a28d850e0a0f15f7182857c09408f2927be4f880bf04db18664ab80320d97233246a0839808c⟩,
⟨5657,0x22507403601700b70548264110087,3,0x35e4a99150e⟩,
⟨5668,0xdebeb201f20eb06482dc15209904381840a0011,37,0x15352abe35e4156885910ea260443f03500c16181403e946c287050784f6852e0022365c8cc91a820e60f001f4892912944f8c95700642bc05790940920123cc05f87010e40⟩,
⟨5670,0x6c884cc24b0e403ac1d00d80680324110087,17,0x12c726bc4c9872e133a1d7839646c293e02bc657789f3139727c65780af215e8⟩,
⟨5672,0x23107403601700b70548264110087,3,0x35e4a9a9511⟩,
⟨5668,0x1d60c905b82c4152099048021c0c2050,51,0x50cca3380960f74161843a8c212c4c3af0aaf96281a5834a0b12122227e44fc44f48fa42a70586426d80111b2e46648d410730118335867095e32bbc4f98ae883c007d224a44a513e325020e708e315e02bc857a01ad12ae00c848048f3017e⟩,
⟨685,0x359026612587202380eb0740360192088043818402200f,5,0x348055a2bb81e0017e⟩,
⟨2537,0xeb06482c4152099048021c0c2050,63,0x3e0057f0b0118420d202c30570012c34a09f892ff13d23e90ab6153b2ab4557c156836a00fa506ca19946928ce51b0302887e10d048f4b1213de27c04c884f684db0022365c8d410730118335867095e32bbc4f98ae883c007d224a44a513e325020e708e315e02bc857a01ad12ae00c848048f3017e⟩,
⟨685,0x758324152099048021c0c2050,41,0x7d055a506ca19946928ce181443f0868247a4184aaf8d9c13d20fa41e00929073825288e313e32bc05790af4035a20e6479890092811e524f7c4f6817e18664ab803200111b2e46648d4008c⟩,
⟨858,0x34dc24b0a003ac13009004001c4082020,13,0x60509c80f9849484bb07382528ae891c627c647989009281⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s18 : Store4 := (Q7RupNew.run 7 s17 p18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok18 : (Q7RupNew.run 7 s17 p18).1 = true := by rfl
def p19 : List Q7RupNew.Step := [
⟨2024,0x1babcd188c01f20eb07403601920c005c026012008804381c40c2030,42,0x24c810809c82afc3098d870f0644103b105bd10ea1eb42ec08931a5a50189351402125434a42a687e80c164a049f013e20a5c424400894382bc857801ad146c2bee588095709ed02fc5744aaf95b1⟩,
⟨2537,0x67444960eb04801c4082031,7,0x2524495039c10160f9894093e2⟩,
⟨2024,0x6eaf34623007c83ac1d00c906002e0130090044021c0e2061,16,0x73802389ca84b8260c2e803f413df27c40044a1595f713d25744957017e⟩,
⟨140,0xd9183ac1920a9048021c0c2050,40,0x7381f081ef087e10d839007528fa42a7654d43f409e92ba2056caf215e006b418a4a57146c2856507866495f7182857c08f3120113da05f826d92ae00c800446cb919923500230b1002ad⟩,
⟨140,0x3ac1920a9048021c0c2050,22,0x28a0baa09762ee89cb95d127c65780af2061a2bd00230b1002ad2bc657789f309ed02fc30cc9570064⟩,
⟨685,0x6b204961c80c805001d60e806c0324132091044021c0c2030,16,0xae0170c2c8860510fc21d4af889291f6825289f195e02bc84a044f6817e⟩,
⟨858,0xd64e7401f20f007583801920c00548264122087,4,0x1b8e3ed09cb92ae⟩,
⟨990,0x33a2140075830010007102080fc06e020,10,0x3c187620c261ea443f092a0a9a14b89571281⟩,
⟨2024,0xce885001d60e806c030016e0a904c822010e0800388104060020,13,0x153c10c054c08090d791d0821641ef09810c16417c7010e40⟩,
⟨2024,0x14007c83ac1920c005b82a413209104381c40c2030,22,0x6e385490cbc1fa01ad02ad2a06557cb0c962827c427b40bf052e212230cc9570d9720be46a08398cc9⟩,
⟨2798,0x69b849614007582d80c2030,14,0x2b805c30b221814494887e129421a09f191e624024a044f6817e⟩,
⟨3105,0x33a2140075830010007102080dc060020,2,0x1ef060b⟩,
⟨2024,0xa003e41d60c906002a413209104381c40c2030,18,0x6e385490cbc3084436035a2bc8578057707e827c427b40bf052e212230cc9570cc9⟩,
⟨3527,0x24b07583a01b00c905b82a413209104381c4082031,14,0x495080b12903ed07d615141c2a586494093e22122365c82f8820⟩,
⟨2024,0x36460eb0648300152099048821c0f0061,31,0x39b86dc0adb2a063af072c8e521fb84c98561923d1b8e4ce86f7155f1b3820803f4146c20e646a0afb8c141a1057c079493e002fc4ab86cb905f⟩,
⟨3527,0x36a1a6e0a003ac1800b1054824410007103781b4082020,27,0x2c3c5808c4615861e303c488750ebe21f83d706050c164f0c9e693e02bcc578caef13e610144798900892912944f8c9571281⟩,
⟨4193,0x19d01258184082021,3,0x15c02e18591⟩,
⟨5668,0x7c03ac1920a904c821c0c2050,59,0x216c714887e1302371c302860b0fb01f287200e0219182bb8156880a298e51b065f95f32bee341868391e624025798af195de13da24a44a50ddd2abe54f0a8615042a66543c70d0d722502365c848905f1f684f7c83793e6272e41849f195e02bc857a03f4008c09b64ab8032017e⟩,
⟨685,0x3ac1920a904c821c0c2050,66,0x42512ab0c4a1884a0214ac229a35d0a350d7d161037d09b7900c055a48f45ba135e15fc2080af8898d1b7a0e788d4162420c254cca82150f1c345720ade955f1bba35c85d5106f1f682ee89cb91c627c65780af215e80fd0417c8f3120125024f0c9ef95e32bbc4f984f6817e09b6424461992ae00c8365c202008c⟩,
⟨1283,0x12583e01d609803c01840a0005,24,0x80c57e028180cd09c812ec8308bba2ba24f8caf015e4285657a0afb8d081a0e5798af195de27cc27b40bf0c33⟩,
⟨1242,0x37579d007c83ac1800a904c01840a0030,15,0x136849486030c0a139025d90611294574494089ed02fc4ab8a3615f7⟩,
⟨2024,0x1bd7d6489984961c807583a01b00c904c0244110087030814007e020,23,0x18942a305040a6412e06c38fdc02104c98561933a1bdc4f809f1052e212230cc00894380c5252b84f6817e⟩,
⟨2024,0x1b23d6483ac1b00c905b82a410e06102800fc06c020,51,0x2dd45d58621215c2f4094512ab2808381c4330860229a45508a50d7d0a9c571cad815b92a6a5504aae955e2ab6557c3f413dd27c042446198d97011846648d40503055a00446648c1409b618a4a5715f72be04ab803209ed02fc21d44c08e40⟩,
⟨1242,0x1b2307583241520870308140060020,32,0xa8c16f4882062502be4c1c5d007e810d8182c61093e213da05f82970c33182850aca3614ae2bee5790af013e309b457c02818011255c136c1568064⟩,
⟨2024,0x24b07582600c2021,8,0x932170c267059127c405f82971091⟩,
⟨2122,0x34839fdce8092c1f20eb06482c0152098048821c0c202e,14,0x7200de30f2e21d40a815e42bc024a4495094a272e48049408011⟩,
⟨1242,0x6c8c1d60c9054821c0c2050,34,0x272061109381534498892a101621283b9880a0f4c1df041004da28d857dc60a15f023cc480494093e213da05f829710910118140c00884db0fd00ab49570064⟩,
⟨2122,0x1b2212585041d60610280080032014,28,0xb3c2d142b8049308f61894b1184062958509ca35146813da14b8272017e0a282ea85dd139727c65780af215e82bc657789f30c33⟩,
⟨3555,0x1bd7d91092c1d60610280080032005,19,0x1018afc142b13da13900bf00cd0a282ea85dd139727c65780af215e82bc657789f30c33⟩,
⟨140,0x1d60c9054821c0c2050,45,0x15a2242039487ef8cbe2bee378c40508200c0a212898500cd09c824a45d504bb12942ee89cb95d127c65780af215e809b41fa08d40503055a023000891e624024a049ee93de2bc657789f309ed02fc136c9570064⟩,
⟨100,0xeb06482a40c2050,60,0x207e3a1092d901122a83a7882e8fa41f583a5025c891309c821b03e10c211016332498311a823323050684146c2bd057dcaf215e22bc024a8ae88642238c4e544a495cf2a2a5430a9d15342b9c34f469d8d381a7834f80461091255c019026d91e624024a0479493df2ba44f884f6817e⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s19 : Store4 := (Q7RupNew.run 7 s18 p19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok19 : (Q7RupNew.run 7 s18 p19).1 = true := by rfl
def p20 : List Q7RupNew.Step := [
⟨140,0xdd5e7404960f907583241320870308140060011,35,0x37e45ad8ac12bc85008af0059e17a034a41f78e010134042004b05980b7e15c01a8007d00c80044297141e28702eac9cb8bba0c1641844f68a1402fc51b0afb9067⟩,
⟨685,0x1a6ece8092c2800eb0540200082020,7,0x17bc49486ed23cc4804940894a⟩,
⟨1242,0x353b9d012586642380eb06482c0140091044021c0c203f,14,0x2b801080b9a2b0443a8d661ad25410a87150f00224e5c830817e⟩,
⟨140,0x36479d012583ac19209904381840a0030,34,0x9af8e2509621368af215e0055a45e06bb8fb407380230684060b2b9e0e3c83093972ba2479890093df13da019050a017e0a3036546648c15287051b0afb95f0⟩,
⟨140,0x1b2312583ac19209904381840a0030,31,0x24a83b104110f18316c62406a20d5e014432f87d80f940978393874b02381bc49f1808c19504a044f6817e00c800442970c1528a4531cafb95f0⟩,
⟨140,0xd91892c1d60c904c821c0c2050,15,0x24a83d1094a0d821bc438987a60ef8023060a91e624024a040bf0064⟩,
⟨1242,0xda86c882f016007583800f206102d0140052020,14,0x5a28b7c16d42e1848186250ea82e34af195de27cc27b4393817e⟩,
⟨301,0x6d4348017009404981d60710308140052005,12,0x34004b432f87d80f941d444f6801402381c9c38b017e⟩,
⟨1243,0x24b10284a022006a02800e80700300148080022005,8,0xdc0ad00fb8356014e0a2403e8060⟩,
⟨140,0x92c1d60c904c821c0c2050,79,0x2b0056912c70c544d6072c8b0c131a5430aaf8afe1af035c86de8fdf1f680e7026d8d281a584fc49f913d8197c304c09690671a0e1368af993f42958506ca6214d0289c5118afb946a28d251a0a33146c0e2c0ab4494906f0e4e41844a50bba272e574437691c627c6578066b15e419c257a00460d9519504798900928127864f7caf315e32bbc4f984f6817e00c800448488c33⟩,
⟨1242,0x37af9d012583ac1500610180080032014,13,0x5042bc81018af0047f055a51b0a1589ed2ba22ee8272017e⟩,
⟨1283,0x37559d012583ac1500610280080032014,6,0x42502ad2be057884f6817e⟩,
⟨1242,0xce8092c1d60a804c01840a0005,20,0xd821e8838987a60ef8305426d0de32bee140c066892a09762528ae891e624024a040bf07e8⟩,
⟨140,0x4960eb064821c0c2050,42,0xc6878309381a8835785fb09ac308432f87ca0e261d4060a94c728d85148af415f72bc81c9c08e15e22bc01bc49f195d809b41fa00460a14212214b865413c3279a4f884f6817e00c800500300011⟩,
⟨1242,0xd9183c81c807103681a80cc04101c00b4048014,7,0x335461f842c0f181e0cafb95f0⟩,
⟨1283,0x6c8f4dc24a07581e40c205001800a4040005,37,0xc5f187e109866a8835085817e449889290f421dcc26d00510d44197c12507d80f9404d83a787e319504798900928127864f7c4f68c1528a451b0a6395f72be00470393817e⟩,
⟨2122,0x6f5f4dc0ba05702b010006a02801040740300148080022005,15,0x634037161e03ee09201ab00a7009e01f400a0060283c514808e0727⟩,
⟨2323,0x1b23d6469033440eb06482dc140099048821c0f006102800f0060029,31,0x335461f874913ca253c3f00bc519f04adc92715b92b7c5434a860e021c4232a09e193df2bbc4f984f6817e255c02306ca8c1529c257dcaf80d08⟩,
⟨3092,0x3647ac8d3767401d60c904c821c0c205001d00c005a020,40,0x2a3c54307ba0e10220a36bc70085bf1a5a173444993ab0f3248f448989810bf21e0c3bb07c30e4e51b0281808c12520e7042506ed00c857dcaf8001113da05f8940920123cc32a0ae795d1⟩,
⟨2323,0xd91eb234819a2075832416e0a004c824410e0780308140060029,10,0x67c15b912b654344898e2102fc4ab80460d08⟩,
⟨2323,0x1b23d6469bb3a00eb064826410e06102800e8060020,38,0x64605fc2568197c3d493ab0d3c21c091e89130f421dcc60a12ae28a404703e1872728d83420281808c12520e7042506ed00c857dcaf8001113da05f8940920123cc32a0ae795d1⟩,
⟨2323,0xd91e9bb3a00eb064826410e06102800e8060020,35,0x1dcc3d084da0d440144357865f04941f603e507502be833546718913125232a09e193cd27be27b460a9452298e57dcaf8011c00221c9c376928124024798032017e⟩,
⟨2323,0x6c8f4dd9d007583241320870308140060020,28,0x2b7c4938a860d2d1c4224d043405f90be824c44898d080a061f0c39386ed23cc480494089ed02fc019000892ae011851b0afb95f0⟩,
⟨949,0x1b23ce803ac1920b704c824010e06102800e4060020,64,0x76a069c2dd11730b0c0da8886009600fa3e841ce11e62402019000a00112b9e57446ca8cc9283c50e0afb8e022a3c54e4a87954c19f049009ef951126fe4a509350c8c0fac34b492715be2a1857c095b95b92a1a30544f68913195041ccad815101c42416483312b4275621d443f12ae01183420488817e⟩,
⟨949,0xd91e7401d60c905b826410e06102800e4060020,43,0x21807240a0c1d0437801da923824d432303eb0d2d256e4938ad8155d2a0856e4adf153c2a20543ca86950c1c04388465409ed1b2a4198af80c15122641cc82c92b4275621d443f12ae01183420488817e⟩,
⟨949,0x6c8f3a00eb064826410e06102800e4060020,14,0x3cc06c10f581e0849506ca076a21f839391e624024a040bf0064⟩,
⟨3092,0xd91e9083fc1fc07c83ac1820b705401840700300140080022005,16,0xf441b043d680b20bfe34b467c12b7249c34388f3120102fc3054afb95f0⟩,
⟨3555,0x1b52d91e90b3440eb0648280132087030814007003601800a0040011,28,0xf94138c64207e31a103050adc95be2a1a543071013ab0d9421d49e193cd13da05f803200110a304198957008c182a531cafb95f0⟩,
⟨3092,0x1b23d2103e41d60c906082dc1500a004c821c0c203801800a0040011,7,0x3050adc95be2a1a54307108011⟩,
⟨5624,0x1b23cd104001f20eb06081840a003801800bc04000f,10,0x64605fc0f940d601ac817e182a531cafb95f0⟩,
⟨3092,0x3647ac9d2166881f20eb0648280132087030814007003701800a0040011,33,0x151119f856f4696898119f034a42fa85f901621e0c36087a22bf04ad09d5923d182834388f3120113da05f803212ae01183054a36007d00225078afb95f0⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s20 : Store4 := (Q7RupNew.run 7 s19 p20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok20 : (Q7RupNew.run 7 s19 p20).1 = true := by rfl
def p21 : List Q7RupNew.Step := [
⟨3092,0xd91e9bf4859a20758324140099048021c0c205001c00c0050020,46,0x7d09539221a543c70f8e1e257a4a4461a123d2bf627682718bb80f942e305d00c840fc6342060a0de30738479890093c3279a4f7c4f6817e00c8573c28c1066255c0230af78cc9182a531cafb95f02bc85780afa15e1⟩,
⟨3324,0x1b23ce803e41d60c905b82641220870308140060020,37,0x12b4247e4eac2dc0c8c077a17603eb095b0bfe34b467c12b7249c56e4adf151e2a225434a860e2119504f7c83312ae182a244c3e183b528d857dcaf8008c13da05f86871073⟩,
⟨3555,0xdd5e7403320f9075838418206101c00dc060020,17,0x1105253616fc69685cd112626042ff92b72b7256f8a86950c27bc4f800bf12b4⟩,
⟨3324,0x1b23d2167401f20eb064826410e06102800c0050020,27,0x16242e685bf0b0c38402578de327561b2891e8cfc20e6019028c1066255c30503e1946c2bee57c004609ed02fc0ed448995d1⟩,
⟨5667,0x6eaf53a19907e83e01d60da06c03241820a8048822010e08003881a00a0030,18,0x95e87d3250e2bfc9af8dee131a45f4ac8955d2b72543ca8693c3279a3324af21291⟩,
⟨3092,0xd91e90b3a00eb064826410e06102800c0050020,37,0x123d09483878b1189da17701f285c60ba019081f8c6840cfc18284f0c9e680642ba214606ca9066255c3054a1c14c72bc057d0af089130f860ed4a3615f72be002304f6817e⟩,
⟨2323,0x6c8f3a00eb064826410e06102800e8060020,47,0x1a9421305930b30161855b8fdc158206343ea8ad618b6136862406af0d4401441ce065f04941f603e500af0e96047060a092a19504a049e193df13da05f800a00600022573cae88c1528a451b0a6395f72be0578048983b5⟩,
⟨949,0x36479d007583241320870308140060020,26,0xadf150c2536384088292b60b7e34b42e90934130217e42fc093112261f0c1da93de27c027b40bf12ae011851b0afb95f0⟩,
⟨2323,0xd91e9bc1d607d030814009a030,14,0x6388c480fb01f904f10ad215b027b40bf0c15298e5384afb95f0⟩,
⟨3092,0x3647a6fce803ac19209904381840a0030,50,0x9bb16230c82321086612b7219233e069489132be82b04af095e027864f344f68064182a1efc31f15f00c7256f4776900a1e5239dca82150f095e146083312ae011806140088daf07380f00ae785bf0b8619782c30591076a05f8ae88d95⟩,
⟨3324,0x6c8f4801fe0fe06701f20eb06082f014009d04a02440c205001c00c0052005,23,0x279466a8bc6187e1d203a28749025e33e095b8d0e19504f0c9e693df2bc657789f309ed02fc57c06648c15⟩,
⟨2199,0x3647a40ce803ac19209904381840a0030,50,0x32090c90ca434a44c687e3112e45f46840cfc27864f344f68d95199230541ce03c02b9e1efc31f15f00c7212bc28c0eeb2abe564cade95c31dda402879481850b0c16440bf15d1002219781da9066255c02303768c14250248048f30064⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
def s21 : Store4 := (Q7RupNew.run 7 s20 p21).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem ok21 : (Q7RupNew.run 7 s20 p21).1 = true := by rfl
def outRef : Nat → Nat := fun i : Nat => let page:=i/64; let w : Nat := if page<89 then (if page<44 then (if page<22 then (if page<11 then (if page<5 then (if page<2 then (if page<1 then 0x7c00f401e003b007400e401c0037006c00d401a0033006400c4018161e005e00b8016802c005600a80148028004e00980128024004600880108020003e007800e801c0036006800c8018002e005800a8014002600480088010001e0038006800c001600280048008000e00180028004000600080008000 else 0xfe01f803e807c00f601e803c807800ee01d803a807400e601c8038807000de01b8036806c00d601a8034806800ce0198032806300c40184030005f00bc017402e005b00b4016402c005700ac015402a005300a40144028004f009c0134026004b009401240240047008c0114022004300840104020003f) else (if page<3 then 0x17402e405c00b7016c02d405a038e016602c805880b0015e02b805680ac015602a805480a8014e0298b001603014a0290051884a09b6028805080a0013e027804e809c0136026804c8098012e025804a8094012602480488090011e0238046808b011402240440087010c0214042008301040204aff0080 else (if page<4 then 0x1f403e407c00f701ec03d407a00f301e403c407800ef01dc03b407600eb01d403a407400e701cc039407200e301c4038407000df01bc037406e00db01b4036406c00d701ac035406a00d301a4034406800cf019c033406600cb0194032406400c7018c031406200c30184030406000bf017c02f405e00bb else 0x26c04d409a0133026404c4098012f025c04b0aff8ddb2c2804ac09501290250049c09301250248048c09101210240047c08f011d0238046c08d01190230045c4c80116022a04500898112022204400878503021c0434086010b021404240840107020c041408201030204040408000ff01fc03f407e00fb))) else (if page<8 then (if page<6 then 0x2e605c80b8817002de05b80b6816c02d605a80b4816802ce05980b2816402c605880b0816002be05780ae815c02b605680ac8158131e055c0ab015502a8054c4f4015202a205400a7814e029a05300a5814a029205200a38146025a05140a20143028405040a0013f027c04f409e013b027404e409c0137 else (if page<7 then 0x36806cc0d901b1036006bc0d701ad035806ac0d501a90350069c0d301a50348068c0d101a10340067c0cf019d0338066c0cd01990330065c0cb01950328064c0c901910320063c0c7018d0318062c0c501890310061c0c301850308060c0c10181030005fc0be817c02f605e80bc817802ee05d80ba8174 else 0x3ea07d00f981f203e207c00f781ee03da07b00f581ea03d207a00f381e603ca07900f181e203c207800ef81de03ba07700ed81da03b207600eb81d603aa07500e981d203a207400e781ce039a07300e501c90390071c0e301c50388070c0e101c1038006fc0df01bd037806ec0dd01b9037006dc0db01b5)) else (if page<9 then 0x46808cc1190231046008bc117022d045808ac11502290450089c11302250448088c11102210440087c10f021d0438086c10d02191306086010b8216042a0850109821204220840107820e041a0830105820a041208201038206040a08101018202040208000ff81fe03fa07f00fd81fa03f207e00fb81f6 else (if page<10 then 0x4e809cc139027104e009bc137026d04d809ac135026904d0099c133026504c8098c131026104c0097c12f025d04b8096c12d025904b0095c12b025504a8094c129025104a0093c127024d0498092c12502490490091c12302450488090c1210241048008fc11f023d047808ec11d0239047008dc11b0235 else 0x56c0ad415a02b305640ac415802af055c0ab015582a905500a9c15302a505480a8c15102a105400a7c14f029d05380a6c14d029905300a5c14b029505280a4c149029105200a3c147028d05180a2c145028905100a1c143028505080a0c1410281050009fc13f027d04f809ec13d027904f009dc13b0275)))) else (if page<16 then (if page<13 then (if page<12 then 0x5ec0bd417a02f305e40bc417802ef05dc0bb417602eb05d40ba417402e705cc0b9417202e305c40b8417002df05bc0b7416e02db05b40b6416c02d705ac0b5416a02d305a40b4416802cf059c0b3416602cb05940b2416402c7058c0b1416202c305840b0416002bf057c0af415e02bb05740ae415c02b7 else 0x66c0cd419a033306640cc4198032f065c0cb4196032b06540ca41940327064c0c94192032306440c84190031f063c0c7418e031b06340c6418c0317062c0c5418a031306240c44188030f061c0c34186030b06140c241840307060c0c14182030306040c0418002ff05fc0bf417e02fb05f40be417c02f7) else (if page<14 then 0x6ec0dd41ba037306e40dc41b8036f06dc0db41b6036b06d40da41b4036706cc0d941b2036306c40d841b0035f06bc0d741ae035b06b20d601ab83562bf00d541aa035306a40d441a8034f069c0d341a6034b06940d241a40347068c0d141a2034306840d041a0033f067c0cf419e033b06740ce419c0337 else (if page<15 then 0x7700edc1db03b407660ec81d883b0075e0eb81d683ac07560ea81d483a8074e0e981d283a40746138c1d103a107400e7c1cf039d07380e6c1cd039907300e5c1cb039507280e4c1c9039107200e341c6038b07140e241c40387070c0e141c2038307040e041c0037f06fc0df41be037b06f40de41bc0377 else 0x7f20fe01fb83f607ea0fd01f983f207e20fc01f783ee07da0fb01f583ea07d20fa01f383e607ca0f901f183e207c20f801ef83dd07b80f6c1ed03d907b00f5c1eb03d507a80f4c1e903d107a00f3c1e703cd07980f2c1e503c907900f1cafe03c6078a0f101e183c207820f001df83be07780eec1dd03b9))) else (if page<19 then (if page<17 then 0x87010dc21b0435086810cc2190431086010bc217042d085810ac21504290850109c21304250848108c21104210840107c26d041e083a107020d841a0832106020b8416082a1050209841208221040207840e081a1030205840a081210202038406080a10102018402080210001ff83fe07fa0ff01fd83fa else (if page<18 then 0x8f011dc23b047508e811cc239047108e011bc237046d08d811ac235046908d0119c233046508c8118c231046108c0117c22f045d08b8116c22d045908b0115c22b045508a8114c229045108a0113c227044d0898112c22504490890111c22304450888110c2210441088010fc21f043d087810ec21d0439 else 0x97212e025b84b6096a12d025984b2096212c025784ae095a12b025584aa095212a025384a6094a129025184a20942128024f849e093a127024d849a0932126024b8496092a1250249849209221240247848e091a1230245848a091212202438486090a12102418482090211fc23f047d08f811ec23d0479)) else (if page<20 then 0x9f413e427c04f709ec13d427a04f309e413c427804ef09dc13b427604eb09d413a427404e709cc139427204e209c2138026f84de09ba137026c84d809ae135826a84d409a6134826884d0099e133826684cc099613284c604c90990131cb1384c6098a131026184c20982130025f84be097a12f025d84ba else (if page<21 then 0xa7414e429c05370a6c14d429a05330a6414c4298052f0a5c14b4296052b0a5414a429405270a4c149429205230a441484290051f0a3c147428e051b0a34146428c05170a2c18b828a85140a26144828885100a1e1438286850c0a16142828485080a0e141828285040a04140428004ff09fc13f427e04fb else 0xaf615e82bc85780aee15d82ba85740ae615c82b885700ade15b82b6856c0ad615a82b485680ace15982b285640ac615882b085600abe15782ae855c0ab615682ac85580aae15582aa85540aa615482a885500a9e15342a6054b0a9415242a405470a8c15142a205430a8415042a0053f0a7c14f429e053b))))) else (if page<33 then (if page<27 then (if page<24 then (if page<23 then 0xb7616e82dc85b80b6e16d82da85b40b6616c82d885b00b5e16b82d685ac0b5616a82d485a80b4e16982d285a40b4616882d085a00b3e16782ce859c0b3616682cc85980b2e16582ca85940b2616482c885900b1e16382c6858c0b1616282c485880b0e16182c285840b0616082c085800afe15f82be857c else 0x2c0a58942fb8c212c2017d82fa85f41bc617cc2f905f10be017bc2f705ed0bd817ac2f505e90bd0179c2f305e50bc8178c2f105e10bc0177c2ef05dd0bb8176c2ed05d90bb0175c2eb05d50ba8174c2e905d10ba0173c2e705cd0b98172c2e505c90b90171c2e305c50b88170c2e085c00b7e16f82de85bc) else (if page<25 then 0xc5e584c316862c0c5618a831486280c4e189831286240c46188831086200c3e187830e861c055a371cb04061b0c340aa830c86182c42185c30b06150c28184c309061107bc1840307860e0c1a0ed4306060b0c140ef430486080c0e181830286040c06180830086000bfe17f82fe85fc0bf617e82fc85f8 else (if page<26 then 0xcd219a033386660cca199033186620cc2198032f865e0cba197032d87e80cb4588032c86580cae195832a86540ca6194832886500c9e1938326864c0c96192832486480c8e191832286440c86418432106410c8018fc31f063d0c7818ec31d06390c7018dc31b06350c6818cc319063111f258482400630 else 0xd521aa035386a60d4a1a9035186a20d421a8034f869e0d3a1a7034d869a0d321a6034b86960d2a1a5034986920d221a40347868e0d1a1a30345868a0d121a2034386860d0a1a1034186820d021a0033f867e0cfa19f033d867a0cf219e033b86760cea19d033986720ce219c0337866e0cda19b0335866a))) else (if page<30 then (if page<28 then 0xdd21ba037386e60dca1b9037186e20dc21b8036f86de0dba1b7036d86da0db21b6036b86d60daa1b5036986d20da21b4036786ce0d9a1b3036586ca0d921b2036386c60d8a1b1036186c20d821b0035f86be0d7a1af035d86ba0d721ae035b86b60d6a1ad035986b20d621ac035786ae0d5a1ab035586aa else (if page<29 then 0xe501c9c39307250e481c8c39107210e401c7c38f071d0e381c6c38d07190e301c5c38b07150e281c4c38907110e201c3c387070d0e181c2c385070912ba1c2038387060e0a1c1038187020e021c0037f86fe0dfa1bf037d86fa0df21be037b86f60dea1bd037986f20de21bc037786ee0dda1bb037586ea else 0xed01d9c3b307650ec81d8c3b107610ec01d7c3af075d0eb81d6c3ad07590eb01d5c3ab07550ea81d4c3a907510ea01d3c3a7074d0e981d2c3a507490e901d1c3a307450e881d0c3a107410e801cfc39f073d0e781cec39d07390e701cdc39b07350e681ccc39907310e601cbc397072d0e581cac3950729)) else (if page<31 then 0xf501e9c3d307a50f481e8c3d107a10f401e7c3cf079d0f381e6c3cd07990f301e5c3cb07950f281e4c3c907910f201e3c3c7078d0f181e2c3c507890f101e1c3c307850f081e0c3c107810f001dfc3bf077d0ef81dec3bd07790ef01ddc3bb07750ee81dcc3b907710ee01dbc3b7076d0ed81dac3b50769 else (if page<32 then 0xfca1f903f107e10fc01f7c3ef07dd0fb81f6c3ed07d90fb01f5c3eb07d51828225c3f196170fa61f483e889130fa01f3c3e707cd0f981f2c3e507c90f901f1c3e307c50f881f0c4ed07c20f821f003df87be0f7a1ef03dd07b90f701edc3db07b50f681ecc3d907b10f601ebc3d707ad0f581eac3d507a9 else 0x1048208c41108211040207c40f081d1038206c40d08191030205c40b08151028204c40908111020203c407080d1018202c40508091010201c4f48806100a2010401880210021ffc3ff07fd0ff81fec3fd07f90ff01fdc3fb07f50fe81fcc3f907f10fe01fbc3f707ed0fd81fac3f507e915dc1eec3f387e6)))) else (if page<38 then (if page<35 then (if page<34 then 0x10c8218c431086110c0217c42f085d10b8216c42d085910b0215c42b085510a8214c429085110a0213c427084d1098212cb0088491090211c42308451088210c4210841108020fc41f083d107820ec41d0839107020dc41b0835106820cc4190831106020bc417082d105820ac41508291050209c4130825 else 0x11442284450089f2c0e227844e889c1136226844c8898112c225444a089311242244448088f111c2234446098e111622244441060110e2218442888411062208b0696021102220043f887e10fa21f043d887a10f221e043b087510e821cc439087110e021bc437086d10d821ac435086910d0219c4330865) else (if page<36 then 0x11be237846e88dc11b6236846c88d811ae235846a88d411a6234846888d0119e233846688cc1196232846488c8118e231846288c41186230846088c0117e22f845e88bc117622e845c88b8116e22d845a88b4116622c845888b02bf622bc45708ad1158586045588aa115222a0453960e114c229445208a3 else (if page<37 then 0x123e247848e891c1236246848c8918122e245848a891412242444488090f10ee2624487090d1218242c48509091210241c48309051208240c4810901120023fc47f08fd11f823ec47d08f811ee23d847a88f411e623c847888f011de23b847688ec11d623a847488e811ce239847288e411c6238847088e0 else 0x12be25784ae095b12b425644ac095712ac25544aa095312a425444a8094f129c25344a6094b129425244a40947128c25144a20943128425044a0093f127c24f449e093b127424e449c161f126e24d849a8934126624c84988930125e57e8497092d125624a84948928124e24984928924124624884908920))) else (if page<41 then (if page<39 then 0x1350269c4d309a51348268c4d109a11340267c4cf099d1338266c4cd09991330265c4cb09951328264c4c9099102fc26204c38986130a26104c0898012fe25f84be897c12f625e84bc897812ee25d84ba897412e625c84b8897012de25b84b6896c12d625a84b4896812ce25984b2896412c625884b08960 else (if page<40 then 0x13ce27984f289e413c627884f089e013be27784ee89dc2c12276c71589d913b0275c4eb09d513a8274c4e909d113a0273c4e709cd1398272c4e509c91390271c4e309c51388270c4e109c1138026fc4df09bd137826ec4dd09b9137026dc4db09b5136826cc4d909b1136026bc4d709ad135826ac4d509a9 else 0x144e28985128a24144628885108a20143e287850e8a1c1436286850c8a18142e285850a8a14142628485088a10141e28385068a0c141628285048a08140e28185028a042c3a280c5010a01140027fc4ff09fd13f827ec4fd09f913f027dc4fb09f513e827cc4f909f113e027bc61009ee13da27b04f589ea)) else (if page<42 then 0x14ce29985328a6414c629885308a6014be297852e8a5c14b6296852c8a5814ae295852a8a5414a629485288a50149e29385268a4c149629285248a48148e29185228a44148629085208a40147e28f851e8a3c147628e851c8a38146e28d851a8a34146628c85188a30145e28b85168a2c145628a85148a28 else (if page<43 then 0x154c2a945520aa315442a8455005c2153e2a7854e8a9c15362a6854c8a98152e2a5854a8a9415262a485488a90151e2a385468a8c15162a285448a88150e2a185428a8415062a085408a8014fe29f853e8a7c14f629e853c8a7814ee29d853a8a7414e629c85388a7014de29b85368a6c14d629a85348a68 else 0x15cc2b945720ae315c42b845700adf15bc2b7456e0adb15b42b6456c0ad715ac2b5456a0ad315a42b445680acf159c2b345660acb15942b245640ac7158c2b145620ac315842b045600abf157c2af455e0abb15742ae455c0ab7156c2ad455a0ab315642ac45580aaf155c2ab45560aab15542aa45540aa7)))))) else (if page<66 then (if page<55 then (if page<49 then (if page<46 then (if page<45 then 0x16482c8c5910b2116400190046092c11142c7858e8b1c16362c6858c8b18162e2c5858a8b1416262c485888b10161e2c385868b0c16162c285848b08160e2c185828b0416062c085808b0015fe2bf857e8afc15f62be857c8af815ee2bd857a8af415e62bc85788af015de2bb45760aeb15d42ba45740ae7 else 0x16ca2d905b18b6216c22d805af8b5e16ba2d705ad8b5a16b22d605ab8b5616aa2d505a98b5216a22d405a78b4e169a2d305a58b4a16922d205a38b46168a2d0c5a10b4116802cfc59f0b3d16782cec59d0b3916702cdc59b0b3516682ccc5990b3116602cbc5970b2d16582cac5950b2916502c9c5930b25) else (if page<47 then 0x17462e885d08ba0173e2e785ce8b9c17362e685cc8b98172e2e585ca8b9417262e485c88b90171e2e385c68b8c17162e285c48b88170e2e18b079606170a2e105c18b8217022e005bf8b7e16fa2df05bd8b7a16f22de05bb8b7616ea2dd05b98b7216e22dc05b78b6e16da2db05b58b6a16d22da05b38b66 else (if page<48 then 0x17c82f8c5f10be117c02f7c5ef0bdd17b82f6c5ed0bd917b02f5c5eb0bd417a62f485e88bd0179e2f385e68bcc17962f285e48bc8178e2f185e28bc417862f085e08bc0177e2ef85de8bbc17762ee85dc8bb8176e2ed85da8bb417662ec85d88bb0175e2eb85d68bac17562ea85d48ba8174e2e985d28ba4 else 0x2c2c36246110c1f183c482c60e8c1c1836306860c0c17071e305860a8c1318245844b0d0c111820303c6070c0d1818302c6050c091810301c6030c051808300c6010c0118002ffc5ff0bfd17f82fec5fd0bf917f02fdc5fb0bf517e82fcc5f90bf117e02fbc5f70bed17d82fac5f50be917d02f9c5f30be5))) else (if page<52 then (if page<50 then 0x18c431846300c5f18bc317462e0c5b18b4316462c0c5718ac315462a0c5318a431446280c4f189c31346260c4b189431246240c47188c31146220c43188431046200c3f187c30f461e0c3b187430e461c0c37186c30d461a0c33186430c46180c2f185c30b46160c2b185430a46140c27184c30946120c23 else (if page<51 then 0x1942328064f8c9e193a327064d8c9a1932326064b8c96192a32506498c92192232406478c8e191a32306458c8a191232206438b1f190c32146378c84190632086408c8018fe31f863e8c7c18f631e863c8c7818ee31d863a8c7418e631c86388c7018dc31b46360c6b18d431a46340c6718cc31946320c63 else 0x19bc337466e0cdb19b4336466c0cd719ac335466a0cd319a433446680ccf199c33346660ccb199433246640cc7198c33146620cc3198433046600cbf197c32f465e0cbb2c36587065d0cb9197032dc65b0cb5196832cc6590cb1196032bc6570b44195a32b06558caa195232a06538ca6194a32906518ca2)) else (if page<53 then 0x1a3e347868e8d1c1a36346868c8d181a2e345868a8d141a2634486888d101a1e34386868d0c1a1634286848d081a0e34186828d041a0634086808d0019fe33f867e8cfb19f433e467c0cf719ec33d467a0cf319e433c46780cef19dc33b46760ceb19d433a46740ce719cc33946720ce319c433846700cdf else (if page<54 then 0x1abe35786ae8d5c1ab635686ac8d581aae35586aa8d541aa635486a88d501a9e35386a68d4c1a9635286a48d481a8e35186a28d441a8635086a08d401a7e34f869e8d3c1a7634e869c8d381a6e34d869a8d341a6634c86988d301a5e34b86968d2c1a5634a86948d281a4e34986928d241a4634886908d20 else 0x1b2e36586ca8d941b2636486c88d901b1e36386c6898d1b18362c6c50d882c4c361c6c30d851b0815386c18d821b0236006bf8d7e1afa35f06bd8d7a2c5058646bc8d781aee35d8b05160c1aea35d06b98d721ae235c06b795f11adc35b46b60d6b1ad435a46b40d671acc072c6b28d641ac635886b08d60)))) else (if page<60 then (if page<57 then (if page<56 then 0x1baa37506e98dd21ba237406e78dce1b9a37306e5835a1b9437246e40dc61b8a37106e18dc21b8237006df8dbe1b7a36f06dd8dba1b7236e06db8db61b6a36d06d98db21b6236c06d78dae1b5a36b06d58daa1b5236a06d38da61b4a36906d18da21b4236806cf8d9e1b3a3670b0a88001b3636686cc8d98 else 0x1c2e385870a8e141c2638487088e101c1e38387068e0c1c1638287048e081c0e38187028e041c0638087008e001bfe37f86fe8dfc1bf637e86fc8df81bee37d86fa8df41be637c86f88df01bde37b86f68dec1bd637a86f48de81bce37986f28de41bc437846f00ddf1bbc37746ee0dda1bb237606eb8dd6) else (if page<58 then 0x1ca8394c7290e511ca0393c7270e4d1c98392c7250e491c90391c7230e451c88390c7210e411c8038fc71f0e3d1c7838ec71d0e391c7038dc71b0e351c6838cc7190e311c6038bc7170e2d1c5857f47150e291c50389c7130e251c48388c7110e211c40387c70f0e1d1c38386c70d0e19231a2f5470c0c19 else (if page<59 then 0x1d1e3a4c74915f91d223a407470e8d1d183a2c7450e891d103a1c7430e851d083a0c7410e811d0039fc73f0e7d1cf839ec73d0e791cf039dc73b0e751ce839cc7390e711ce039bc7370e6d1cd839ac7350e691cd0399c7330e651cc8398c7310e611cc0397c72f0e5d1cb8396c72d0e591cb0395c72b0e55 else 0x1da43b447680ecf1d9c3b347660ecb1d943b247640ec71d8c3b147620ec31d843b047600ebf1d7c3af475e0ebb1d743ae475c0eb71d6c3ad475a0eb31d643ac47580eaf1d5c3ab47560eab1d543aa47540ea71d4c3a947520ea31d443a847500e9f1d3c3a7474e0e9b1d343a644c10e981d2e3a5874a8e94))) else (if page<63 then (if page<61 then 0x1e243c447880f0f1e1c3c347860f0b1e143c247840f071e0c3c147820f031e043c047800eff1dfc3bf477e0efb1df43be477c0ef71dec3bd477a0ef31de43bc47780eef1ddc3bb47760eeb1dd43ba47740ee71dcc3b947720ee31dc43b847700edf1dbc3b7476e0edb1db43b6476c0ed71dac3b5476a0ed3 else (if page<62 then 0x1ea43d447a80f4f1e9c3d347a60f4b1e943d247a40f471e8c3d147a20f431e843d047a00f3f1e7c3cf479e0f3b1e743ce479c0f371e6c3cd479a0f331e643cc47980f2f1e5c3cb47960f2b1e543ca47940f271e4c3c947920f231e443c847900f1f1e3c3c7478e0f1b1e343c6478c0f171e2c3c5478a0f13 else 0x1f243e447c80f8f1f1c3e347c60f8b1f143e247c40f871f0c3e147c20f831f043e047c00f7f1efc3df47be0f7b1ef43de47bc0f771eec3dd47ba0f731ee43dc47b80f6f1edc3db47b60f6b1ed43da47b40f671ecc3d947b20f631ec43d847b00f5f1ebc3d747ae0f5b1eb43d647ac0f571eac3d547aa0f53)) else (if page<64 then 0x1fa43f447e80fcf1f9c3f347e60fcb1f943f247e40fc71f8c3f147e20fc31f843f047e00fbf1f7c3ef47de0fbb1f743ee47dc0fb71f6c3ed47da0fb31f643ec47d80faf1f5c3eb47d60fab1f543ea47d40fa71f4c3e947d20fa31f443e847d00f9f1f3c3e747ce0f9b1f343e647cc0f971f2c3e547ca0f93 else (if page<65 then 0x20244044808100f201c4034806100b201440248041007200c40148021003200440048000fff1ffc3ff47fe0ffb1ff43fe47fc0ff71fec3fd47fa0ff31fe43fc47f80fef1fdc3fb47f60feb1fd43fa47f40fe71fcc3f947f20fe31fc43f847f00fdf1fbc3f747ee0fdb1fb43f647ec0fd71fac3f547ea0fd3 else 0x20a44144828104f209c4134826104b209441248241047208c4114822104320844104820103f207c40f481e103b207440e481c1037206c40d481a1033206440c4818102f205c40b4816102b205440a48141027204c4094812102320444084810101f203c407480e101b2034406480c1017202c405480a1013))))) else (if page<77 then (if page<71 then (if page<68 then (if page<67 then 0x2128424c84910912120423c847108d2118422c84510892110421c84310852108420c8411081210041fc83f107d20f841ec83d107920f041dc83b107520e841cc839107120e041bc837106d20d841ac835106920d0419c833106520c8418c831105f20bc417482e105b20b4416482c105720ac415482a1053 else 0x21a8434c86910d121a0433c86710cd2198432c86510c92190431c86310c52188430c86110c1218042fc85f10bd217842ec85d10b9217042dc85b10b5216842cc85910b1216042bc85710ad215842ac85510a92150429c85310a52148428c85110a12140427c84f109d2138426c84d10992130425c84b1095) else (if page<69 then 0x222644488889110221e4438886910c2216442888491082c44441c88311052208440c8811101220043fc87f10fd21f843ec87d10f921f043dc87b10f521e843cc87910f121e043bc87710ed21d843ac87510e921d0439c87310e521c8438c87110e121c0437c86f10dd21b8436c86d10d921b0435c86b10d5 else (if page<70 then 0x22a645488a89150229e45388a6914c229645288a49148228e45188a29144228645088a09140227e44f889e913c227644e889c9138226e44d889a9134226644c88989130225e44b8896912c225644a88949128224e44988929124224644888909120223e447888e911c2236446888c9118222e445888a9114 else 0x2328464c8c911912320463c8c7118c231646288c49188230e46188c29184230646088c0918022fe45f88be917c22f645e88bc917822ee45d88ba917422e645c88b8917022de45b88b6916c22d645a88b4916822ce45988b2916422c645888b0916022be45788ae915c22b645688ac915822ae45588aa9154))) else (if page<74 then (if page<72 then 0x23a647488e891d0239e47388e691cc239647288e491c8238e47188e291c4238647088e091c0237e46f88de91bc237646e88dc91b8236e46d88da91b4236646c88d891b0235e46b88d691ac235646a88d491a8234e46988d291a4234646888d091a0233e46788ce898a2338466c8cd11992330465c8cb1195 else (if page<73 then 0x2428484c90912112420483c907120d241848289049208240e4818902920424064808900920023fe47f88fe91fc23f647e88fc91f823ee47d88fa91f423e647c88f891f023de47b88f691ec23d647a88f491e823ce47988f291e423c647888f091e023be47788ee91dc23b647688ec91d823ae47588ea91d4 else 0x24a649489289250249e4938926924c249649289249248248e49189229244248649089209240247e48f891e923c247648e891c9604247048dc91b1235246848cc9191231246048bc917122d245848ac91512292450489c91312252448488c91112212440487c90f121d2438486c90d12192430485c90b1215)) else (if page<75 then 0x25244a44948128f251c4a34946128b25144a249441287250c4a14942128325044a04940127f24fc49f493e127b24f449e493c127724ec49d493a127324e449c4938126f24dc49b4936126b24d449a4934126724cc1f50932926424c64988930926024be497892e925c24b6496892c925824ae495892a9254 else (if page<76 then 0x25a04b3c96712cd25984b2c96512c925904b1c96312c525884b0c96112c125804afc95f12bd25784aec95d12b925704adcb0592b6256a4ad095992b225624ac04c592af255c4ab495612ab25544aa495412a7254c4a9495212a325444a84950129f253c4a7494e129b25344a6494c1297252c4a5494a1293 else 0x26204c3c987130d26184c2c985130926104c1c983130526084c0c981130126004bfc97f12fd25f84bec97d12f925f04bdc97b12f525e84bcc97912f125e04bbc97712ed25d84bac97512e925d04b9c97312e525c84b8c97112e125c04b7c96f12dd25b84b6c96d12d925b04b5c96b12d525a84b4c96912d1)))) else (if page<83 then (if page<80 then (if page<78 then 0x26a04d3c9a7134d26984d2c9a5134926904d1c9a3134526884d0c9a1134126804cfc99f133d26784cec99d133926704cdc99b133526684ccc999133126604cbc997132d26584cac995132926504c9c993132526484c8c991132126404c7c98f131d26384c6c98d131926304c5c98b131526284c4c9891311 else (if page<79 then 0x27204e3c9c7138d27184e2c9c5138927104e1c9c3138527084e0c9c1138127004dfc9bf137d26f84dec9bd137926f04ddc9bb137526e84dcc9b9137126e04dbc9b7136d26d84dac9b5136926d04d9c9b3136526c84d8c9b1136126c04d7c9af135d26b84d6c9ad135926b04d5c9ab135526a84d4c9a91351 else 0x27a04f3c9e713cd27984f2c9e513c927904f1c9e313c527884f0c9e113c127804efc9df13bd27784eec9dd13b927704edc9db13b527684ecc9d913b127604ebc9d713ad27584eac9d513a927504e9c9d313a527484e8c9d113a127404e7c9cf139d27384e6c9cd139927304e5c9cb139527284e4c9c91391)) else (if page<81 then 0x2820503ca07140d2818502ca0514092810501ca0314052808500ca01140128004ffc9ff13fd27f84fec9fd13f927f04fdc9fb13f527e84fcc9f913f127e04fbc9f713ed27d84fac9f513e927d04f9c9f313e527c84f8c9f113e127c04f7c9ef13dd27b84f6c9ed13d927b04f5c9eb13d527a84f4c9e913d1 else (if page<82 then 0x28a0513ca27144d2898512ca2514492890511ca2314452888510ca211441288050fca1f143d287850eca1d1439287050dca1b1435286850cca191431286050bca17142d285850aca1514292850509ca1314252848508ca1114212840507ca0f141d2838506ca0d14192830505ca0b14152828504ca091411 else 0x2920523ca47148d2918522ca4514892910521ca4314852908520ca411481290051fca3f147d28f851eca3d147928f051dca3b147528e851cca39147128e051bca37146d28d851aca35146928d0519ca33146528c8518ca31146128c0517ca2f145d28b8516ca2d145928b0515ca2b145528a8514ca291451))) else (if page<86 then (if page<84 then 0x29a0533ca6714cd2998532ca6514c92990531ca6314c52988530ca6114c1298052fca5f14bd297852eca5d14b9297052dca5b14b5296852cca5914b1296052bca5714ad295852aca5514a92950529ca5314a52948528ca5114a12940527ca4f149d2938526ca4d14992930525ca4b14952928524ca491491 else (if page<85 then 0x2a20543ca87150d2a18542ca8515092a10541ca8315052a08540ca8115012a0053fca7f14fd29f853eca7d14f929f053dca7b14f529e853cca7914f129e053bca7714ed29d853aca7514e929d0539ca7314e529c8538ca7114e129c0537ca6f14dd29b8536ca6d14d929b0535ca6b14d529a8534ca6914d1 else 0x2aa0553caa7154d2a98552caa515492a90551caa315452a88550caa115412a8054fca9f153d2a7854eca9d15392a7054dca9b15352a6854cca9915312a6054bca97152d2a5854aca9515292a50549ca9315252a48548ca9115212a40547ca8f151d2a38546ca8d15192a30545ca8b15152a28544ca891511)) else (if page<87 then 0x2b20563cac7158d2b18562cac515892b10561cac315852b08560cac115812b0055fcabf157d2af855ecabd15792af055dcabb15752ae855ccab915712ae055bcab7156d2ad855acab515692ad0559cab315652ac8558cab115612ac0557caaf155d2ab8556caad15592ab0555caab15552aa8554caa91551 else (if page<88 then 0x2ba0573cae715cd2b98572cae515c92b90571cae315c52b88570cae115c12b8056fcadf15bd2b7856ecadd15b92b7056dcadb15b52b6856ccad915b12b6056bcad715ad2b5856acad515a92b50569cad315a52b48568cad115a12b40567cacf159d2b38566cacd15992b30565cacb15952b28564cac91591 else 0xafb95f62bea57d0af995f22be057bcaf715ed2bd857acaf515e92bd0579caf315e52bc8578caf115e12bc0577caef15dd2bb8576caed15d92bb0575caeb15d52ba8574cae915d1))))))) else 0; (w >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573) i
def outRhs (i : Nat) : Nat := get4 s21 (outRef i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg128 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg192 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg256 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg320 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg384 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg448 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg512 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg576 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg640 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg704 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg768 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg832 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg896 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg960 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1024 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1088 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1152 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1216 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1280 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1344 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1408 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1472 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1536 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1600 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1664 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1728 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1792 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1856 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1920 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg1984 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2048 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2112 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2176 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2240 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2304 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2368 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2432 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2496 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2560 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2624 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2688 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2752 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2816 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2880 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg2944 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3008 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3072 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3136 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3200 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3264 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3328 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3392 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3456 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3520 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3584 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3648 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3712 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3776 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3840 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3904 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg3968 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4032 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4096 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4160 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4224 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4288 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4352 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4416 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4480 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4544 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4608 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4672 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4736 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4800 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4864 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4928 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg4992 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5056 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5120 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5184 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5248 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5312 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5376 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5440 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5504 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5568 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outPg5632 : ∀ i : Fin 38, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.u25Bank22573]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem outEq (i : Nat) (hi : i<5670) : wantedMask i=outRhs i := by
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
theorem exactCore (f : Nat → Bool) (h : ∀ j<5624, Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Bank21975) j)) : ∀ i<5670, Replay.Sat f (wantedMask i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  exact U25CarryPilot.exactCore
